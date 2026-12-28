#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/IR/Constants.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"

#include <vector>

using namespace llvm;

namespace kiwi_llvm {

namespace {

static Value *emitCompactZero(IRBuilder<> &B, Module &M, GlobalVariable *SeedGV,
                              GlobalVariable *SaltGV, Type *TargetTy, unsigned variant) {
  Type *I64 = Type::getInt64Ty(M.getContext());
  Value *Z64 = nullptr;
  if ((variant & 1u) == 0) {
    LoadInst *X = B.CreateLoad(I64, SeedGV, true, "kw.cmp.x");
    Value *X1 = insertOpaqueBarrier(B, M, X, "kw.cmp.x1");
    Value *X2 = insertOpaqueBarrier(B, M, X, "kw.cmp.x2");
    Value *XSq = insertOpaqueBarrier(B, M, B.CreateMul(X1, X1, "kw.cmp.sq"), "kw.cmp.sqb");
    Z64 = B.CreateAnd(B.CreateAdd(XSq, X2, "kw.cmp.sum"), ConstantInt::get(I64, 1), "kw.cmp.z0");
  } else {
    LoadInst *Y = B.CreateLoad(I64, SaltGV, true, "kw.cmp.y");
    Value *Odd = B.CreateOr(Y, ConstantInt::get(I64, 1), "kw.cmp.odd");
    Value *U1 = insertOpaqueBarrier(B, M, Odd, "kw.cmp.u1");
    Value *U2 = insertOpaqueBarrier(B, M, Odd, "kw.cmp.u2");
    Value *SqSub = B.CreateSub(B.CreateMul(U1, U2, "kw.cmp.usq"), ConstantInt::get(I64, 1),
                               "kw.cmp.usub");
    Z64 = B.CreateAnd(SqSub, ConstantInt::get(I64, 7), "kw.cmp.z1");
  }
  if (TargetTy == I64) return Z64;
  return B.CreateTrunc(Z64, TargetTy, "kw.cmp.zt");
}

}

unsigned runCompareObfuscation(Function &F, Module &M, GlobalVariable *OpaqueSeedGV,
                               GlobalVariable *OpaqueSaltGV, GlobalVariable *ConstShareGV,
                               uint64_t ShareInit64, unsigned maxSites, std::mt19937_64 &rng) {
  if (maxSites == 0) return 0;

  std::vector<ICmpInst *> worklist;
  worklist.reserve(maxSites);

  for (BasicBlock &BB : F) {
    for (Instruction &I : BB) {
      if (worklist.size() >= maxSites) break;
      auto *Cmp = dyn_cast<ICmpInst>(&I);
      if (!Cmp) continue;
      if (Cmp->getName().starts_with("kw.")) continue;
      auto Pred = Cmp->getPredicate();
      if (Pred != ICmpInst::ICMP_EQ && Pred != ICmpInst::ICMP_NE) continue;

      Value *LHS = Cmp->getOperand(0);
      Value *RHS = Cmp->getOperand(1);
      if (isa<UndefValue>(LHS) || isa<UndefValue>(RHS)) continue;
      Type *OpTy = LHS->getType();
      if (!OpTy->isIntegerTy()) continue;
      unsigned Bits = OpTy->getIntegerBitWidth();
      if (Bits != 16 && Bits != 32 && Bits != 64) continue;

      worklist.push_back(Cmp);
    }
  }

  Type *I64 = Type::getInt64Ty(F.getContext());
  unsigned Rewritten = 0;

  for (ICmpInst *Cmp : worklist) {
    IRBuilder<> B(Cmp);
    Value *LHS = Cmp->getOperand(0);
    Value *RHS = Cmp->getOperand(1);
    Type *Ty = LHS->getType();
    unsigned Bits = Ty->getIntegerBitWidth();
    uint64_t Mask = (Bits == 64) ? 0xFFFFFFFFFFFFFFFFULL : ((1ULL << Bits) - 1ULL);
    uint64_t OddA = (nextRand(rng) | 1ULL) & Mask;
    auto Pred = Cmp->getPredicate();
    unsigned Mode = static_cast<unsigned>(nextRand(rng) % 3u);

    Value *ZeroInv =
        emitCompactZero(B, M, OpaqueSeedGV, OpaqueSaltGV, Ty, static_cast<unsigned>(nextRand(rng)));
    Value *NewCmp = nullptr;

    if (Mode == 0) {
      Value *Diff = B.CreateXor(LHS, RHS, "kw.cmp.d");
      Value *Scaled = B.CreateMul(Diff, ConstantInt::get(Ty, OddA), "kw.cmp.sc");
      Value *Masked = B.CreateOr(Scaled, ZeroInv, "kw.cmp.mk");
      NewCmp = B.CreateICmp(Pred, Masked, ConstantInt::get(Ty, 0), "kw.cmp.r0");
    } else if (Mode == 1) {
      Value *D1 = B.CreateSub(LHS, RHS, "kw.cmp.d1");
      Value *D2 = B.CreateSub(RHS, LHS, "kw.cmp.d2");
      Value *Comb = B.CreateMul(B.CreateOr(D1, D2, "kw.cmp.or"), ConstantInt::get(Ty, OddA),
                                "kw.cmp.cb");
      Value *Masked = B.CreateXor(Comb, ZeroInv, "kw.cmp.mk");
      NewCmp = B.CreateICmp(Pred, Masked, ConstantInt::get(Ty, 0), "kw.cmp.r1");
    } else {
      uint64_t TargetC = (nextRand(rng) | 1ULL) & Mask;
      uint64_t ShareNum = ShareInit64 & Mask;
      uint64_t EncC = (TargetC ^ ShareNum) & Mask;
      LoadInst *RawShare = B.CreateLoad(I64, ConstShareGV, true, "kw.cmp.sh");
      Value *BarShare = insertOpaqueBarrier(B, M, RawShare, "kw.cmp.sbar");
      Value *ShareVal = (Bits == 64) ? BarShare : B.CreateTrunc(BarShare, Ty, "kw.cmp.st");
      Value *DynTarget = B.CreateXor(ShareVal, ConstantInt::get(Ty, EncC), "kw.cmp.tgt");
      Value *Diff = B.CreateXor(LHS, RHS, "kw.cmp.dx");
      Value *Scaled = B.CreateMul(Diff, ConstantInt::get(Ty, OddA), "kw.cmp.ds");
      Value *Shifted = B.CreateAdd(Scaled, ConstantInt::get(Ty, TargetC), "kw.cmp.shf");
      Value *MaskedTarget = B.CreateXor(DynTarget, ZeroInv, "kw.cmp.mt");
      NewCmp = B.CreateICmp(Pred, Shifted, MaskedTarget, "kw.cmp.r2");
    }

    Cmp->replaceAllUsesWith(NewCmp);
    Cmp->eraseFromParent();
    ++Rewritten;
  }

  return Rewritten;
}

}
