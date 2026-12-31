#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/IR/CallingConv.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/DebugInfo.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/Support/Alignment.h"
#include "llvm/Transforms/Utils/Cloning.h"
#include "llvm/Transforms/Utils/ValueMapper.h"

#include <algorithm>
#include <cstdint>
#include <string>
#include <vector>

using namespace llvm;

namespace kiwi_llvm {

namespace {

static bool isOnlyAnnotationGlobalUser(const User *U, SmallPtrSetImpl<const Value *> &Visited) {
  if (!Visited.insert(U).second) return true;
  if (auto *GV = dyn_cast<GlobalVariable>(U)) {
    return GV->getName() == "llvm.global.annotations";
  }
  if (isa<Constant>(U)) {
    if (U->use_empty()) return true;
    for (const User *Sub : U->users()) {
      if (!isOnlyAnnotationGlobalUser(Sub, Visited)) return false;
    }
    return true;
  }
  return false;
}

static bool isMergeSafeType(Type *Ty, const DataLayout &DL) {
  if (!Ty) return false;
  if (Ty->isVoidTy()) return true;
  if (!Ty->isSized()) return false;
  if (Ty->isIntegerTy()) {
    unsigned W = Ty->getIntegerBitWidth();
    return W >= 1 && W <= 64;
  }
  uint64_t Sz = 0;
  if (Ty->isPointerTy()) {
    return extractFixedSizeVal(DL.getTypeAllocSize(Ty), Sz) && Sz <= 8;
  }
  if (Ty->isFloatTy() || Ty->isDoubleTy()) {
    return extractFixedSizeVal(DL.getTypeAllocSize(Ty), Sz) && Sz <= 8;
  }
  return false;
}

static bool isEligibleForMerge(Function &F, const Module &M) {
  if (F.isDeclaration() || F.empty() || F.isVarArg() || !F.hasLocalLinkage()) return false;
  if (F.hasComdat() || F.hasSection()) return false;
  if (F.hasFnAttribute(Attribute::Naked) || F.hasFnAttribute(Attribute::AlwaysInline) ||
      F.hasFnAttribute(Attribute::NoDuplicate) || F.hasFnAttribute(Attribute::Convergent) ||
      F.hasFnAttribute(Attribute::ReturnsTwice)) {
    return false;
  }
  if (F.arg_size() > 8) return false;

  const DataLayout &DL = M.getDataLayout();
  if (!isMergeSafeType(F.getReturnType(), DL)) return false;
  for (const Argument &Arg : F.args()) {
    if (!isMergeSafeType(Arg.getType(), DL)) return false;
    if (Arg.hasByValAttr() || Arg.hasStructRetAttr() || Arg.hasAttribute(Attribute::InAlloca) ||
        Arg.hasAttribute(Attribute::Preallocated) || Arg.hasAttribute(Attribute::SwiftError) ||
        Arg.hasAttribute(Attribute::SwiftAsync)) {
      return false;
    }
  }

  unsigned DirectCallCount = 0;
  for (const Use &U : F.uses()) {
    const User *Usr = U.getUser();
    if (auto *CI = dyn_cast<CallInst>(Usr)) {
      if (CI->getCalledFunction() != &F) return false;
      if (&U != &CI->getCalledOperandUse()) return false;
      if (CI->isMustTailCall() || CI->hasFnAttr(Attribute::ReturnsTwice) ||
          CI->countOperandBundlesOfType(LLVMContext::OB_preallocated) > 0) {
        return false;
      }
      if (CI->getCallingConv() != F.getCallingConv()) return false;
      ++DirectCallCount;
    } else {
      SmallPtrSet<const Value *, 16> Vis;
      if (!isOnlyAnnotationGlobalUser(Usr, Vis)) return false;
    }
  }
  if (DirectCallCount == 0) return false;

  bool DummyMod = false;
  if (!prepareAndValidateForCFG(F, DummyMod)) return false;

  return true;
}

struct MergedMemberInfo {
  Function *OrigFn = nullptr;
  uint64_t RawSelector = 0;
  std::vector<unsigned> ArgSlots;
  std::vector<uint64_t> ArgKeys;
  unsigned RetSlot = 0;
  uint64_t RetKey = 0;
};

static Value *packValToI64(IRBuilder<> &B, Value *V, uint64_t Key) {
  Type *I64 = Type::getInt64Ty(B.getContext());
  Type *Ty = V->getType();
  if (Ty->isPointerTy()) {
    return V;
  }
  Value *As64 = nullptr;
  if (Ty->isIntegerTy()) {
    As64 = (Ty == I64) ? V : B.CreateZExt(V, I64, "kw.mg.z");
  } else if (Ty->isFloatTy()) {
    Value *I32V = B.CreateBitCast(V, Type::getInt32Ty(B.getContext()), "kw.mg.f32");
    As64 = B.CreateZExt(I32V, I64, "kw.mg.f64");
  } else {
    As64 = B.CreateBitCast(V, I64, "kw.mg.d64");
  }
  return B.CreateXor(As64, ConstantInt::get(I64, Key), "kw.mg.enc");
}

static Value *unpackValFromFrame(IRBuilder<> &B, Value *SlotPtr, Type *Ty, uint64_t Key) {
  Type *I64 = Type::getInt64Ty(B.getContext());
  if (Ty->isPointerTy()) {
    return B.CreateLoad(Ty, SlotPtr, "kw.mg.lp");
  }
  Value *Raw64 = B.CreateLoad(I64, SlotPtr, "kw.mg.l64");
  Value *Dec64 = B.CreateXor(Raw64, ConstantInt::get(I64, Key), "kw.mg.dec");
  if (Ty->isIntegerTy()) {
    return (Ty == I64) ? Dec64 : B.CreateTrunc(Dec64, Ty, "kw.mg.tr");
  }
  if (Ty->isFloatTy()) {
    Value *I32V = B.CreateTrunc(Dec64, Type::getInt32Ty(B.getContext()), "kw.mg.ft");
    return B.CreateBitCast(I32V, Ty, "kw.mg.fb");
  }
  return B.CreateBitCast(Dec64, Ty, "kw.mg.db");
}

}

MergeResult runFunctionMerge(Module &M, const PassConfig &Cfg, bool IgnoreFunctionOverrides,
                             const std::vector<Function *> &InitialFunctions, RuntimeKeyPool &Pool,
                             std::mt19937_64 &rng) {
  MergeResult Result{};
  std::vector<Function *> Eligible;

  for (Function *F : InitialFunctions) {
    if (!F || !Cfg.shouldObfuscateFunction(*F)) continue;
    PassMask Active = IgnoreFunctionOverrides ? Cfg.passes : Cfg.effectivePassesFor(*F);
    if (!Active.merge || Active.vm) continue;
    if (isEligibleForMerge(*F, M)) {
      Eligible.push_back(F);
    }
  }

  if (Eligible.size() < 2) return Result;

  ensureRuntimeKeyPool(M, Pool, rng);
  LLVMContext &Ctx = M.getContext();
  Type *VoidTy = Type::getVoidTy(Ctx);
  Type *I8 = Type::getInt8Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);
  Type *PtrTy = PointerType::getUnqual(Ctx);

  constexpr size_t kMaxGroupSize = 6;
  size_t Cursor = 0;

  while (Cursor + 1 < Eligible.size()) {
    size_t Remaining = Eligible.size() - Cursor;
    size_t GroupSize = std::min(Remaining, kMaxGroupSize);
    if (Remaining - GroupSize == 1 && GroupSize > 2) {
      --GroupSize;
    }

    std::vector<MergedMemberInfo> Group;
    Group.reserve(GroupSize);
    unsigned MaxSlots = 2;

    for (size_t k = 0; k < GroupSize; ++k) {
      Function *Fn = Eligible[Cursor + k];
      unsigned Need = static_cast<unsigned>(Fn->arg_size()) + (Fn->getReturnType()->isVoidTy() ? 0u : 1u);
      if (Need + 2 > MaxSlots) MaxSlots = Need + 2;
      MergedMemberInfo Info;
      Info.OrigFn = Fn;
      Info.RawSelector = (nextRand(rng) | 1ULL);
      Group.push_back(std::move(Info));
    }

    for (size_t i = 0; i < Group.size(); ++i) {
      for (size_t j = 0; j < i; ++j) {
        while (Group[i].RawSelector == Group[j].RawSelector) {
          Group[i].RawSelector = (nextRand(rng) | 1ULL);
        }
      }
      std::vector<unsigned> Perm(MaxSlots);
      for (unsigned s = 0; s < MaxSlots; ++s) Perm[s] = s;
      for (unsigned s = MaxSlots - 1; s > 0; --s) {
        unsigned r = static_cast<unsigned>(nextRand(rng) % (s + 1));
        std::swap(Perm[s], Perm[r]);
      }
      unsigned PIdx = 0;
      for (unsigned a = 0; a < Group[i].OrigFn->arg_size(); ++a) {
        Group[i].ArgSlots.push_back(Perm[PIdx++]);
        Group[i].ArgKeys.push_back(nextRand(rng) | 1ULL);
      }
      if (!Group[i].OrigFn->getReturnType()->isVoidTy()) {
        Group[i].RetSlot = Perm[PIdx++];
        Group[i].RetKey = nextRand(rng) | 1ULL;
      }
    }

    unsigned FrameBytes = MaxSlots * 8u;
    ArrayType *FrameTy = ArrayType::get(I8, FrameBytes);
    unsigned SelPoolSlotA = static_cast<unsigned>(nextRand(rng) % RuntimeKeyPool::kNumSlots);
    unsigned SelPoolSlotB =
        (SelPoolSlotA + 1u + static_cast<unsigned>(nextRand(rng) % (RuntimeKeyPool::kNumSlots - 1u))) %
        RuntimeKeyPool::kNumSlots;
    uint64_t SelPoolValA = Pool.Values[SelPoolSlotA];
    uint64_t SelPoolValB = Pool.Values[SelPoolSlotB];

    FunctionType *SuperFTy = FunctionType::get(VoidTy, {I64, PtrTy}, false);
    std::string SuperName = "kw.merged." + toHex64(nextRand(rng));
    Function *SuperFn = Function::Create(SuperFTy, GlobalValue::InternalLinkage, SuperName, &M);
    SuperFn->setCallingConv(CallingConv::Fast);
    SuperFn->addFnAttr(Attribute::NoInline);

    Argument *EncSelArg = SuperFn->getArg(0);
    Argument *FrameArg = SuperFn->getArg(1);

    BasicBlock *EntryBB = BasicBlock::Create(Ctx, "entry", SuperFn);
    BasicBlock *DefaultBB = BasicBlock::Create(Ctx, "default", SuperFn);
    new UnreachableInst(Ctx, DefaultBB);

    IRBuilder<> EB(EntryBB);
    Value *PoolKey = loadKeyPoolSlot(EB, M, Pool, SelPoolSlotB, "kw.mg.kp");
    Value *DecSel = EB.CreateXor(EncSelArg, PoolKey, "kw.mg.sel");
    SwitchInst *DispSw = EB.CreateSwitch(DecSel, DefaultBB, static_cast<unsigned>(Group.size()));

    for (size_t k = 0; k < Group.size(); ++k) {
      MergedMemberInfo &MI = Group[k];
      Function *Orig = MI.OrigFn;

      BasicBlock *ThunkBB = BasicBlock::Create(Ctx, "kw.mg.thunk", SuperFn);
      DispSw->addCase(cast<ConstantInt>(ConstantInt::get(I64, MI.RawSelector)), ThunkBB);

      ValueToValueMapTy VMap;
      IRBuilder<> TB(ThunkBB);
      for (unsigned a = 0; a < Orig->arg_size(); ++a) {
        Argument *OrigArg = Orig->getArg(a);
        Value *SlotPtr = TB.CreateInBoundsGEP(
            I8, FrameArg, ConstantInt::get(I64, MI.ArgSlots[a] * 8u), "kw.mg.ap");
        Value *Loaded = unpackValFromFrame(TB, SlotPtr, OrigArg->getType(), MI.ArgKeys[a]);
        VMap[OrigArg] = Loaded;
      }

      SmallVector<ReturnInst *, 8> Returns;
      std::string Suffix = ".m" + std::to_string(k);
      CloneFunctionInto(SuperFn, Orig, VMap, CloneFunctionChangeType::LocalChangesOnly, Returns,
                        Suffix.c_str());

      stripDebugInfo(*SuperFn);
      SuperFn->setAttributes(AttributeList());
      SuperFn->setCallingConv(CallingConv::Fast);
      SuperFn->addFnAttr(Attribute::NoInline);
      if (Group[0].OrigFn->hasFnAttribute("target-cpu")) {
        SuperFn->addFnAttr(Group[0].OrigFn->getFnAttribute("target-cpu"));
      }
      if (Group[0].OrigFn->hasFnAttribute("target-features")) {
        SuperFn->addFnAttr(Group[0].OrigFn->getFnAttribute("target-features"));
      }

      BasicBlock *ClonedEntry = cast<BasicBlock>(VMap[&Orig->getEntryBlock()]);
      std::vector<AllocaInst *> ToHoist;
      for (Instruction &I : *ClonedEntry) {
        if (auto *AI = dyn_cast<AllocaInst>(&I)) {
          if (AI->isStaticAlloca()) {
            ToHoist.push_back(AI);
          }
        }
      }
      for (AllocaInst *AI : ToHoist) {
        AI->moveBefore(*EntryBB, EntryBB->getFirstInsertionPt());
      }

      TB.CreateBr(ClonedEntry);

      for (ReturnInst *RI : Returns) {
        IRBuilder<> RB(RI);
        if (Value *RV = RI->getReturnValue()) {
          Value *RetPtr = RB.CreateInBoundsGEP(
              I8, FrameArg, ConstantInt::get(I64, MI.RetSlot * 8u), "kw.mg.rp");
          Value *Packed = packValToI64(RB, RV, MI.RetKey);
          RB.CreateStore(Packed, RetPtr);
        }
        RB.CreateRetVoid();
        RI->eraseFromParent();
      }
    }

    auto rewriteCallSite = [&](CallInst *CI, const MergedMemberInfo &MI) {
      Function *Caller = CI->getFunction();
      IRBuilder<> EntryB(&Caller->getEntryBlock(), Caller->getEntryBlock().getFirstInsertionPt());
      AllocaInst *Frame = EntryB.CreateAlloca(FrameTy, nullptr, "kw.mg.frame");
      Frame->setAlignment(Align(16));

      IRBuilder<> CB(CI);
      for (unsigned a = 0; a < MI.ArgSlots.size(); ++a) {
        Value *ArgV = CI->getArgOperand(a);
        Value *SlotPtr = CB.CreateInBoundsGEP(
            I8, Frame, ConstantInt::get(I64, MI.ArgSlots[a] * 8u), "kw.mg.ca");
        Value *Packed = packValToI64(CB, ArgV, MI.ArgKeys[a]);
        CB.CreateStore(Packed, SlotPtr);
      }

      Value *PoolK = loadKeyPoolSlot(CB, M, Pool, SelPoolSlotA, "kw.mg.ckp");
      Value *EncSel = CB.CreateXor(
          PoolK, ConstantInt::get(I64, MI.RawSelector ^ SelPoolValA ^ SelPoolValB), "kw.mg.csel");
      CallInst *NewCall = CB.CreateCall(SuperFn, {EncSel, Frame});
      NewCall->setCallingConv(CallingConv::Fast);

      if (!CI->getType()->isVoidTy()) {
        Value *RetPtr = CB.CreateInBoundsGEP(
            I8, Frame, ConstantInt::get(I64, MI.RetSlot * 8u), "kw.mg.crp");
        Value *RetVal = unpackValFromFrame(CB, RetPtr, CI->getType(), MI.RetKey);
        CI->replaceAllUsesWith(RetVal);
      }
      CI->eraseFromParent();
    };

    for (const MergedMemberInfo &MI : Group) {
      std::vector<CallInst *> CallSites;
      for (User *U : MI.OrigFn->users()) {
        if (auto *CI = dyn_cast<CallInst>(U)) {
          if (CI->getCalledFunction() == MI.OrigFn) {
            CallSites.push_back(CI);
          }
        }
      }
      for (CallInst *CI : CallSites) {
        rewriteCallSite(CI, MI);
      }

      if (MI.OrigFn->use_empty()) {
        MI.OrigFn->eraseFromParent();
      } else {
        stripDebugInfo(*MI.OrigFn);
        SmallVector<BasicBlock *, 16> OldBBs;
        for (BasicBlock &OldBB : *MI.OrigFn) OldBBs.push_back(&OldBB);
        for (BasicBlock *OldBB : OldBBs) OldBB->dropAllReferences();
        for (BasicBlock *OldBB : OldBBs) OldBB->eraseFromParent();
        MI.OrigFn->removeFnAttr(Attribute::Memory);
        MI.OrigFn->removeFnAttr(Attribute::NoSync);
        MI.OrigFn->removeFnAttr(Attribute::Speculatable);
        BasicBlock *StubBB = BasicBlock::Create(Ctx, "entry", MI.OrigFn);
        IRBuilder<> SB(StubBB);
        AllocaInst *Frame = SB.CreateAlloca(FrameTy, nullptr, "kw.mg.sframe");
        Frame->setAlignment(Align(16));
        for (unsigned a = 0; a < MI.OrigFn->arg_size(); ++a) {
          Value *SlotPtr = SB.CreateInBoundsGEP(
              I8, Frame, ConstantInt::get(I64, MI.ArgSlots[a] * 8u), "kw.mg.sa");
          Value *Packed = packValToI64(SB, MI.OrigFn->getArg(a), MI.ArgKeys[a]);
          SB.CreateStore(Packed, SlotPtr);
        }
        Value *PoolK = loadKeyPoolSlot(SB, M, Pool, SelPoolSlotA, "kw.mg.skp");
        Value *EncSel = SB.CreateXor(
            PoolK, ConstantInt::get(I64, MI.RawSelector ^ SelPoolValA ^ SelPoolValB), "kw.mg.ssel");
        CallInst *StubCall = SB.CreateCall(SuperFn, {EncSel, Frame});
        StubCall->setCallingConv(CallingConv::Fast);
        if (MI.OrigFn->getReturnType()->isVoidTy()) {
          SB.CreateRetVoid();
        } else {
          Value *RetPtr = SB.CreateInBoundsGEP(
              I8, Frame, ConstantInt::get(I64, MI.RetSlot * 8u), "kw.mg.srp");
          SB.CreateRet(unpackValFromFrame(SB, RetPtr, MI.OrigFn->getReturnType(), MI.RetKey));
        }
        MI.OrigFn->addFnAttr("kiwi.obfuscated");
      }
      ++Result.functionsMerged;
    }

    Result.mergedSuperFunctions.push_back(SuperFn);
    Cursor += GroupSize;
  }

  return Result;
}

}
