#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/Support/Alignment.h"
#include "llvm/Transforms/Utils/ModuleUtils.h"

#include <cstdint>
#include <vector>

using namespace llvm;

namespace kiwi_llvm {

namespace {

struct StringTarget {
  GlobalVariable *GV;
  uint64_t Len;
  uint64_t Key0;
  uint64_t Step;
};

static bool isNonCapturingStdlibName(StringRef Name) {
  return Name == "strlen" || Name == "strcmp" || Name == "strncmp" || Name == "memcmp" ||
         Name == "printf" || Name == "fprintf" || Name == "puts" || Name == "fputs" ||
         Name == "snprintf" || Name == "sprintf";
}

static bool canUseStackDecryption(GlobalVariable *GV, const PassConfig &Cfg, uint64_t Len) {
  if (!Cfg.stackStrings || Len > 256 || GV->use_empty()) return false;

  bool HasAtLeastOneCall = false;
  for (const Use &U : GV->uses()) {
    const auto *CI = dyn_cast<CallInst>(U.getUser());
    if (!CI || CI->isMustTailCall() || CI->isInlineAsm()) return false;

    const Function *Caller = CI->getFunction();
    if (!Caller || !Cfg.shouldObfuscateFunction(*Caller)) return false;

    unsigned OpIdx = U.getOperandNo();
    if (OpIdx >= CI->arg_size()) return false;

    const Function *Callee = CI->getCalledFunction();
    bool SafeArg = false;
    if (Callee && isNonCapturingStdlibName(Callee->getName())) {
      SafeArg = true;
    } else if (CI->doesNotCapture(OpIdx)) {
      SafeArg = true;
    }
    if (!SafeArg) return false;
    HasAtLeastOneCall = true;
  }
  return HasAtLeastOneCall;
}

static void classifyUsers(const Value *V, const PassConfig &Cfg,
                          SmallPtrSetImpl<const Value *> &Visited, bool &UsedByProtected,
                          bool &UsedByTargetFn, bool &UsedByExplicitExclude) {
  if (!Visited.insert(V).second) return;
  for (const User *U : V->users()) {
    if (auto *I = dyn_cast<Instruction>(U)) {
      const Function *ParentFn = I->getFunction();
      if (ParentFn) {
        if (Cfg.annotatedExclude.count(ParentFn)) {
          UsedByExplicitExclude = true;
        }
        if (Cfg.shouldObfuscateFunction(*ParentFn)) {
          UsedByTargetFn = true;
        }
      }
    } else if (auto *GV = dyn_cast<GlobalVariable>(U)) {
      if (Cfg.protectedGlobals.count(GV) || GV->getName().starts_with("llvm.")) {
        UsedByProtected = true;
        return;
      }
      classifyUsers(GV, Cfg, Visited, UsedByProtected, UsedByTargetFn, UsedByExplicitExclude);
    } else if (auto *C = dyn_cast<Constant>(U)) {
      classifyUsers(C, Cfg, Visited, UsedByProtected, UsedByTargetFn, UsedByExplicitExclude);
    }
  }
}

static Function *createInPlaceDecryptHelper(Module &M, StringRef Suffix) {
  LLVMContext &Ctx = M.getContext();
  Type *VoidTy = Type::getVoidTy(Ctx);
  Type *PtrTy = PointerType::getUnqual(Ctx);
  Type *I8 = Type::getInt8Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);

  FunctionType *FTy = FunctionType::get(VoidTy, {PtrTy, I64, I64, I64}, false);
  Function *Fn = Function::Create(FTy, GlobalValue::InternalLinkage,
                                  ("__kiwi_str_dec_" + Suffix).str(), &M);
  Fn->addFnAttr(Attribute::NoInline);
  Fn->addFnAttr("kiwi.obfuscated");

  auto ArgIt = Fn->arg_begin();
  Argument *BufArg = &*ArgIt++;
  Argument *LenArg = &*ArgIt++;
  Argument *KeyArg = &*ArgIt++;
  Argument *StepArg = &*ArgIt++;

  BasicBlock *EntryBB = BasicBlock::Create(Ctx, "entry", Fn);
  BasicBlock *LoopHdr = BasicBlock::Create(Ctx, "loop.hdr", Fn);
  BasicBlock *LoopBody = BasicBlock::Create(Ctx, "loop.body", Fn);
  BasicBlock *ExitBB = BasicBlock::Create(Ctx, "exit", Fn);

  IRBuilder<> EB(EntryBB);
  EB.CreateBr(LoopHdr);

  IRBuilder<> HB(LoopHdr);
  PHINode *IdxPhi = HB.CreatePHI(I64, 2, "i");
  PHINode *StPhi = HB.CreatePHI(I64, 2, "st");
  IdxPhi->addIncoming(ConstantInt::get(I64, 0), EntryBB);
  StPhi->addIncoming(KeyArg, EntryBB);
  HB.CreateCondBr(HB.CreateICmpULT(IdxPhi, LenArg, "cond"), LoopBody, ExitBB);

  IRBuilder<> BB(LoopBody);
  Value *M0 = BB.CreateXor(StPhi, BB.CreateLShr(StPhi, ConstantInt::get(I64, 8), "s1"), "m0");
  Value *M1 = BB.CreateXor(M0, BB.CreateLShr(StPhi, ConstantInt::get(I64, 16), "s2"), "m1");
  Value *Mask = BB.CreateTrunc(M1, I8, "mask");

  Value *ElemPtr = BB.CreateInBoundsGEP(I8, BufArg, IdxPhi, "p");
  LoadInst *Cur = BB.CreateLoad(I8, ElemPtr, true, "cur");
  BB.CreateStore(BB.CreateXor(Cur, Mask, "dec"), ElemPtr, true);

  Value *StNext = BB.CreateXor(BB.CreateAdd(StPhi, StepArg, "st.add"),
                               BB.CreateLShr(StPhi, ConstantInt::get(I64, 7), "st.shr"), "st.next");
  Value *IdxNext = BB.CreateAdd(IdxPhi, ConstantInt::get(I64, 1), "i.next");
  IdxPhi->addIncoming(IdxNext, LoopBody);
  StPhi->addIncoming(StNext, LoopBody);
  BB.CreateBr(LoopHdr);

  IRBuilder<> XB(ExitBB);
  XB.CreateRetVoid();
  return Fn;
}

static Function *createCopyDecryptHelper(Module &M, StringRef Suffix) {
  LLVMContext &Ctx = M.getContext();
  Type *VoidTy = Type::getVoidTy(Ctx);
  Type *PtrTy = PointerType::getUnqual(Ctx);
  Type *I8 = Type::getInt8Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);

  FunctionType *FTy = FunctionType::get(VoidTy, {PtrTy, PtrTy, I64, I64, I64}, false);
  Function *Fn = Function::Create(FTy, GlobalValue::InternalLinkage,
                                  ("__kiwi_str_stack_dec_" + Suffix).str(), &M);
  Fn->addFnAttr(Attribute::NoInline);
  Fn->addFnAttr("kiwi.obfuscated");

  auto ArgIt = Fn->arg_begin();
  Argument *DstArg = &*ArgIt++;
  Argument *SrcArg = &*ArgIt++;
  Argument *LenArg = &*ArgIt++;
  Argument *KeyArg = &*ArgIt++;
  Argument *StepArg = &*ArgIt++;

  BasicBlock *EntryBB = BasicBlock::Create(Ctx, "entry", Fn);
  BasicBlock *LoopHdr = BasicBlock::Create(Ctx, "loop.hdr", Fn);
  BasicBlock *LoopBody = BasicBlock::Create(Ctx, "loop.body", Fn);
  BasicBlock *ExitBB = BasicBlock::Create(Ctx, "exit", Fn);

  IRBuilder<> EB(EntryBB);
  EB.CreateBr(LoopHdr);

  IRBuilder<> HB(LoopHdr);
  PHINode *IdxPhi = HB.CreatePHI(I64, 2, "i");
  PHINode *StPhi = HB.CreatePHI(I64, 2, "st");
  IdxPhi->addIncoming(ConstantInt::get(I64, 0), EntryBB);
  StPhi->addIncoming(KeyArg, EntryBB);
  HB.CreateCondBr(HB.CreateICmpULT(IdxPhi, LenArg, "cond"), LoopBody, ExitBB);

  IRBuilder<> BB(LoopBody);
  Value *M0 = BB.CreateXor(StPhi, BB.CreateLShr(StPhi, ConstantInt::get(I64, 8), "s1"), "m0");
  Value *M1 = BB.CreateXor(M0, BB.CreateLShr(StPhi, ConstantInt::get(I64, 16), "s2"), "m1");
  Value *Mask = BB.CreateTrunc(M1, I8, "mask");

  Value *SrcPtr = BB.CreateInBoundsGEP(I8, SrcArg, IdxPhi, "sp");
  Value *DstPtr = BB.CreateInBoundsGEP(I8, DstArg, IdxPhi, "dp");
  LoadInst *Cur = BB.CreateLoad(I8, SrcPtr, true, "cur");
  BB.CreateStore(BB.CreateXor(Cur, Mask, "dec"), DstPtr, true);

  Value *StNext = BB.CreateXor(BB.CreateAdd(StPhi, StepArg, "st.add"),
                               BB.CreateLShr(StPhi, ConstantInt::get(I64, 7), "st.shr"), "st.next");
  Value *IdxNext = BB.CreateAdd(IdxPhi, ConstantInt::get(I64, 1), "i.next");
  IdxPhi->addIncoming(IdxNext, LoopBody);
  StPhi->addIncoming(StNext, LoopBody);
  BB.CreateBr(LoopHdr);

  IRBuilder<> XB(ExitBB);
  XB.CreateRetVoid();
  return Fn;
}

static Function *createWipeHelper(Module &M, StringRef Suffix) {
  LLVMContext &Ctx = M.getContext();
  Type *VoidTy = Type::getVoidTy(Ctx);
  Type *PtrTy = PointerType::getUnqual(Ctx);
  Type *I8 = Type::getInt8Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);

  FunctionType *FTy = FunctionType::get(VoidTy, {PtrTy, I64}, false);
  Function *Fn = Function::Create(FTy, GlobalValue::InternalLinkage,
                                  ("__kiwi_str_wipe_" + Suffix).str(), &M);
  Fn->addFnAttr(Attribute::NoInline);
  Fn->addFnAttr("kiwi.obfuscated");

  auto ArgIt = Fn->arg_begin();
  Argument *BufArg = &*ArgIt++;
  Argument *LenArg = &*ArgIt++;

  BasicBlock *EntryBB = BasicBlock::Create(Ctx, "entry", Fn);
  BasicBlock *LoopHdr = BasicBlock::Create(Ctx, "loop.hdr", Fn);
  BasicBlock *LoopBody = BasicBlock::Create(Ctx, "loop.body", Fn);
  BasicBlock *ExitBB = BasicBlock::Create(Ctx, "exit", Fn);

  IRBuilder<> EB(EntryBB);
  EB.CreateBr(LoopHdr);

  IRBuilder<> HB(LoopHdr);
  PHINode *IdxPhi = HB.CreatePHI(I64, 2, "i");
  IdxPhi->addIncoming(ConstantInt::get(I64, 0), EntryBB);
  HB.CreateCondBr(HB.CreateICmpULT(IdxPhi, LenArg, "cond"), LoopBody, ExitBB);

  IRBuilder<> BB(LoopBody);
  Value *Ptr = BB.CreateInBoundsGEP(I8, BufArg, IdxPhi, "wp");
  BB.CreateStore(ConstantInt::get(I8, 0), Ptr, true);
  Value *IdxNext = BB.CreateAdd(IdxPhi, ConstantInt::get(I64, 1), "i.next");
  IdxPhi->addIncoming(IdxNext, LoopBody);
  BB.CreateBr(LoopHdr);

  IRBuilder<> XB(ExitBB);
  XB.CreateRetVoid();
  return Fn;
}

}

StringEncryptResult runStringEncryption(Module &M, const PassConfig &Cfg, std::mt19937_64 &rng) {
  LLVMContext &Ctx = M.getContext();
  std::vector<StringTarget> StackTargets;
  std::vector<StringTarget> CtorTargets;

  for (GlobalVariable &GV : M.globals()) {
    if (!GV.hasInitializer() || !GV.isConstant()) continue;
    if (!GV.hasLocalLinkage()) continue;
    if (GV.hasSection() || GV.hasComdat() || GV.isThreadLocal() || GV.isExternallyInitialized())
      continue;
    if (GV.getAddressSpace() != 0) continue;
    if (Cfg.protectedGlobals.count(&GV)) continue;

    StringRef Name = GV.getName();
    if (Name.starts_with("llvm.") || Name.starts_with(".llvm.") || Name.starts_with("kw.")) {
      continue;
    }

    auto *ArrTy = dyn_cast<ArrayType>(GV.getValueType());
    if (!ArrTy || !ArrTy->getElementType()->isIntegerTy(8)) continue;

    auto *CDS = dyn_cast<ConstantDataSequential>(GV.getInitializer());
    if (!CDS || !CDS->isCString()) continue;

    StringRef Raw = CDS->getRawDataValues();
    if (Raw.size() != ArrTy->getNumElements()) continue;
    if (Raw.size() < static_cast<size_t>(Cfg.minStringLen) + 1 || Raw.size() > 4096) continue;

    SmallPtrSet<const Value *, 32> Visited;
    bool UsedByProtected = false;
    bool UsedByTargetFn = false;
    bool UsedByExplicitExclude = false;
    classifyUsers(&GV, Cfg, Visited, UsedByProtected, UsedByTargetFn, UsedByExplicitExclude);
    if (UsedByProtected) continue;

    if (!Cfg.encryptAllStrings) {
      if (Cfg.mode == TargetMode::All) {
        if (UsedByExplicitExclude && !UsedByTargetFn) continue;
      } else {
        if (!UsedByTargetFn) continue;
      }
    }

    uint64_t Key0 = nextRand(rng) | 1ULL;
    uint64_t Step = (nextRand(rng) | 1ULL) ^ 0x9E3779B97F4A7C15ULL;

    std::vector<uint8_t> Enc(Raw.size());
    uint64_t State = Key0;
    for (size_t i = 0; i < Raw.size(); ++i) {
      uint8_t Mask = static_cast<uint8_t>((State ^ (State >> 8) ^ (State >> 16)) & 0xFFu);
      Enc[i] = static_cast<uint8_t>(Raw[i]) ^ Mask;
      State = (State + Step) ^ (State >> 7);
    }

    bool UseStack = canUseStackDecryption(&GV, Cfg, static_cast<uint64_t>(Raw.size()));
    GV.setInitializer(ConstantDataArray::get(Ctx, ArrayRef<uint8_t>(Enc)));
    GV.setUnnamedAddr(GlobalValue::UnnamedAddr::None);

    if (UseStack) {
      StackTargets.push_back({&GV, static_cast<uint64_t>(Raw.size()), Key0, Step});
    } else {
      GV.setConstant(false);
      CtorTargets.push_back({&GV, static_cast<uint64_t>(Raw.size()), Key0, Step});
    }
  }

  StringEncryptResult Result{};
  if (StackTargets.empty() && CtorTargets.empty()) return Result;

  std::string Suffix = toHex64(nextRand(rng));
  Type *VoidTy = Type::getVoidTy(Ctx);
  Type *I8 = Type::getInt8Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);

  uint64_t MasterKey = nextRand(rng) | 1ULL;
  GlobalVariable *MasterGV = getOrCreateObfGlobal(M, I64, MasterKey, "kw.llvm.str.master");

  if (!StackTargets.empty()) {
    Function *StackDec = createCopyDecryptHelper(M, Suffix);
    Function *WipeFn = createWipeHelper(M, Suffix);

    for (const StringTarget &T : StackTargets) {
      std::vector<CallInst *> CallSites;
      SmallPtrSet<CallInst *, 16> SeenCalls;
      for (User *U : T.GV->users()) {
        if (auto *CI = dyn_cast<CallInst>(U)) {
          if (SeenCalls.insert(CI).second) {
            CallSites.push_back(CI);
          }
        }
      }

      ArrayType *BufTy = ArrayType::get(I8, T.Len);
      for (CallInst *CI : CallSites) {
        Function *Caller = CI->getFunction();
        IRBuilder<> EntryB(&Caller->getEntryBlock(), Caller->getEntryBlock().getFirstInsertionPt());
        AllocaInst *StackBuf = EntryB.CreateAlloca(BufTy, nullptr, "kw.str.buf");
        StackBuf->setAlignment(Align(1));

        IRBuilder<> PreB(CI);
        LoadInst *RawMaster = PreB.CreateLoad(I64, MasterGV, true, "kw.str.m");
        Value *BarMaster = insertOpaqueBarrier(PreB, M, RawMaster, "kw.str.mb");
        Value *KeyVal = PreB.CreateXor(BarMaster, ConstantInt::get(I64, T.Key0 ^ MasterKey), "k");
        Value *StepVal = PreB.CreateXor(BarMaster, ConstantInt::get(I64, T.Step ^ MasterKey), "s");
        PreB.CreateCall(StackDec, {StackBuf, T.GV, ConstantInt::get(I64, T.Len), KeyVal, StepVal});

        CI->setTailCallKind(CallInst::TCK_None);
        for (unsigned idx = 0; idx < CI->arg_size(); ++idx) {
          if (CI->getArgOperand(idx) == T.GV) {
            CI->setArgOperand(idx, StackBuf);
          }
        }

        if (Instruction *NextInst = CI->getNextNode()) {
          IRBuilder<> PostB(NextInst);
          PostB.CreateCall(WipeFn, {StackBuf, ConstantInt::get(I64, T.Len)});
        }
      }
      ++Result.stackEncrypted;
    }
  }

  if (!CtorTargets.empty()) {
    auto *OnceGV = new GlobalVariable(M, I8, false, GlobalValue::InternalLinkage,
                                      ConstantInt::get(I8, 0), "kw.str.once." + Suffix);
    OnceGV->setAlignment(Align(1));

    Function *DecHelper = createInPlaceDecryptHelper(M, Suffix);

    FunctionType *InitFTy = FunctionType::get(VoidTy, false);
    Function *InitFn = Function::Create(InitFTy, GlobalValue::InternalLinkage,
                                        "__kiwi_str_init_" + Suffix, &M);
    InitFn->addFnAttr(Attribute::NoInline);
    InitFn->addFnAttr("kiwi.obfuscated");

    BasicBlock *EntryBB = BasicBlock::Create(Ctx, "entry", InitFn);
    BasicBlock *DoneBB = BasicBlock::Create(Ctx, "done", InitFn);
    BasicBlock *RunBB = BasicBlock::Create(Ctx, "decrypt", InitFn);

    IRBuilder<> EB(EntryBB);
    LoadInst *Flag = EB.CreateLoad(I8, OnceGV, true, "once");
    EB.CreateCondBr(EB.CreateICmpNE(Flag, ConstantInt::get(I8, 0), "already"), DoneBB, RunBB);

    IRBuilder<> RB(RunBB);
    RB.CreateStore(ConstantInt::get(I8, 1), OnceGV, true);
    LoadInst *RawMaster = RB.CreateLoad(I64, MasterGV, true, "master");
    Value *BarMaster = insertOpaqueBarrier(RB, M, RawMaster, "master.bar");

    for (const StringTarget &T : CtorTargets) {
      Value *KeyVal = RB.CreateXor(BarMaster, ConstantInt::get(I64, T.Key0 ^ MasterKey), "k");
      Value *StepVal = RB.CreateXor(BarMaster, ConstantInt::get(I64, T.Step ^ MasterKey), "s");
      RB.CreateCall(DecHelper, {T.GV, ConstantInt::get(I64, T.Len), KeyVal, StepVal});
    }
    RB.CreateBr(DoneBB);

    IRBuilder<> DB(DoneBB);
    DB.CreateRetVoid();

    appendToGlobalCtors(M, InitFn, 101);
    Result.ctorEncrypted = static_cast<unsigned>(CtorTargets.size());
  }

  return Result;
}

}
