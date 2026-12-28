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

static Function *createDecryptHelper(Module &M, StringRef Suffix) {
  LLVMContext &Ctx = M.getContext();
  Type *VoidTy = Type::getVoidTy(Ctx);
  Type *PtrTy = PointerType::getUnqual(Ctx);
  Type *I8 = Type::getInt8Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);

  FunctionType *FTy = FunctionType::get(VoidTy, {PtrTy, I64, I64, I64}, /*isVarArg=*/false);
  Function *Fn = Function::Create(FTy, GlobalValue::InternalLinkage,
                                  ("__kiwi_str_dec_" + Suffix).str(), &M);
  Fn->addFnAttr(Attribute::NoInline);
  Fn->addFnAttr("kiwi.obfuscated");

  auto ArgIt = Fn->arg_begin();
  Argument *BufArg = &*ArgIt++;
  Argument *LenArg = &*ArgIt++;
  Argument *KeyArg = &*ArgIt++;
  Argument *StepArg = &*ArgIt++;
  BufArg->setName("buf");
  LenArg->setName("len");
  KeyArg->setName("key");
  StepArg->setName("step");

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
  Value *Cond = HB.CreateICmpULT(IdxPhi, LenArg, "cond");
  HB.CreateCondBr(Cond, LoopBody, ExitBB);

  IRBuilder<> BB(LoopBody);
  Value *S1 = BB.CreateLShr(StPhi, ConstantInt::get(I64, 8), "s1");
  Value *S2 = BB.CreateLShr(StPhi, ConstantInt::get(I64, 16), "s2");
  Value *M0 = BB.CreateXor(StPhi, S1, "m0");
  Value *M1 = BB.CreateXor(M0, S2, "m1");
  Value *Mask = BB.CreateTrunc(M1, I8, "mask");

  Value *ElemPtr = BB.CreateInBoundsGEP(I8, BufArg, IdxPhi, "p");
  LoadInst *Cur = BB.CreateLoad(I8, ElemPtr, /*isVolatile=*/true, "cur");
  Value *Dec = BB.CreateXor(Cur, Mask, "dec");
  BB.CreateStore(Dec, ElemPtr, /*isVolatile=*/true);

  Value *StAdd = BB.CreateAdd(StPhi, StepArg, "st.add");
  Value *StShr = BB.CreateLShr(StPhi, ConstantInt::get(I64, 7), "st.shr");
  Value *StNext = BB.CreateXor(StAdd, StShr, "st.next");
  Value *IdxNext = BB.CreateAdd(IdxPhi, ConstantInt::get(I64, 1), "i.next");

  IdxPhi->addIncoming(IdxNext, LoopBody);
  StPhi->addIncoming(StNext, LoopBody);
  BB.CreateBr(LoopHdr);

  IRBuilder<> XB(ExitBB);
  XB.CreateRetVoid();

  return Fn;
}

} // namespace

unsigned runStringEncryption(Module &M, const PassConfig &Cfg, std::mt19937_64 &rng) {
  LLVMContext &Ctx = M.getContext();
  std::vector<StringTarget> Targets;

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

    GV.setInitializer(ConstantDataArray::get(Ctx, ArrayRef<uint8_t>(Enc)));
    GV.setConstant(false);
    GV.setUnnamedAddr(GlobalValue::UnnamedAddr::None);

    Targets.push_back({&GV, static_cast<uint64_t>(Raw.size()), Key0, Step});
  }

  if (Targets.empty()) return 0;

  std::string Suffix = toHex64(nextRand(rng));
  Type *VoidTy = Type::getVoidTy(Ctx);
  Type *I8 = Type::getInt8Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);

  auto *OnceGV = new GlobalVariable(M, I8, /*isConstant=*/false, GlobalValue::InternalLinkage,
                                    ConstantInt::get(I8, 0), "kw.str.once." + Suffix);
  OnceGV->setAlignment(Align(1));

  uint64_t MasterKey = nextRand(rng) | 1ULL;
  GlobalVariable *MasterGV = getOrCreateObfGlobal(M, I64, MasterKey, "kw.llvm.str.master");

  Function *DecHelper = createDecryptHelper(M, Suffix);

  FunctionType *InitFTy = FunctionType::get(VoidTy, /*isVarArg=*/false);
  Function *InitFn = Function::Create(InitFTy, GlobalValue::InternalLinkage,
                                      "__kiwi_str_init_" + Suffix, &M);
  InitFn->addFnAttr(Attribute::NoInline);
  InitFn->addFnAttr("kiwi.obfuscated");

  BasicBlock *EntryBB = BasicBlock::Create(Ctx, "entry", InitFn);
  BasicBlock *DoneBB = BasicBlock::Create(Ctx, "done", InitFn);
  BasicBlock *RunBB = BasicBlock::Create(Ctx, "decrypt", InitFn);

  IRBuilder<> EB(EntryBB);
  LoadInst *Flag = EB.CreateLoad(I8, OnceGV, /*isVolatile=*/true, "once");
  Value *Already = EB.CreateICmpNE(Flag, ConstantInt::get(I8, 0), "already");
  EB.CreateCondBr(Already, DoneBB, RunBB);

  IRBuilder<> RB(RunBB);
  RB.CreateStore(ConstantInt::get(I8, 1), OnceGV, /*isVolatile=*/true);
  LoadInst *RawMaster = RB.CreateLoad(I64, MasterGV, /*isVolatile=*/true, "master");
  Value *BarMaster = insertOpaqueBarrier(RB, M, RawMaster, "master.bar");

  for (const StringTarget &T : Targets) {
    Value *KeyVal = RB.CreateXor(BarMaster, ConstantInt::get(I64, T.Key0 ^ MasterKey), "k");
    Value *StepVal = RB.CreateXor(BarMaster, ConstantInt::get(I64, T.Step ^ MasterKey), "s");
    RB.CreateCall(DecHelper, {T.GV, ConstantInt::get(I64, T.Len), KeyVal, StepVal});
  }
  RB.CreateBr(DoneBB);

  IRBuilder<> DB(DoneBB);
  DB.CreateRetVoid();

  // Priority 101 runs before default C++ global constructors (65535) and main().
  appendToGlobalCtors(M, InitFn, /*Priority=*/101);

  return static_cast<unsigned>(Targets.size());
}

} // namespace kiwi_llvm
