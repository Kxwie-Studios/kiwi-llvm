#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/IR/Constants.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"

#include <vector>

using namespace llvm;

namespace kiwi_llvm {

namespace {

static Value *emitOrderBorrowBit(IRBuilder<> &B, Module &M, Value *A, Value *C, bool IsSigned) {
  Type *Ty = A->getType();
  unsigned Bits = Ty->getIntegerBitWidth();
  Value *ABar = insertOpaqueBarrier(B, M, A, "kw.cmp.oa");
  Value *CBar = insertOpaqueBarrier(B, M, C, "kw.cmp.ob");
  Value *Diff = B.CreateSub(ABar, CBar, "kw.cmp.sub");
  Value *XorAC = B.CreateXor(ABar, CBar, "kw.cmp.xac");
  Value *Ref = IsSigned ? ABar : CBar;
  Value *XorDR = B.CreateXor(Diff, Ref, "kw.cmp.xdr");
  Value *AndTerm = B.CreateAnd(XorAC, XorDR, "kw.cmp.and");
  Value *MsbWord = insertOpaqueBarrier(B, M, B.CreateXor(Diff, AndTerm, "kw.cmp.msb"), "kw.cmp.mb");
  return B.CreateLShr(MsbWord, ConstantInt::get(Ty, Bits - 1), "kw.cmp.bit");
}

}

unsigned runCompareObfuscation(Function &F, Module &M, RuntimeKeyPool &Pool, bool AllowPoolKeys,
                               unsigned maxSites, std::mt19937_64 &rng) {
  if (maxSites == 0) return 0;

  std::vector<ICmpInst *> worklist;
  worklist.reserve(maxSites);

  for (BasicBlock &BB : F) {
    for (Instruction &I : BB) {
      if (worklist.size() >= maxSites) break;
      auto *Cmp = dyn_cast<ICmpInst>(&I);
      if (!Cmp) continue;
      if (Cmp->getName().starts_with("kw.")) continue;

      Value *LHS = Cmp->getOperand(0);
      Value *RHS = Cmp->getOperand(1);
      if (isa<UndefValue>(LHS) || isa<UndefValue>(RHS)) continue;
      Type *OpTy = LHS->getType();
      if (!OpTy->isIntegerTy()) continue;
      unsigned Bits = OpTy->getIntegerBitWidth();
      if (Bits != 8 && Bits != 16 && Bits != 32 && Bits != 64) continue;

      worklist.push_back(Cmp);
    }
  }

  unsigned Rewritten = 0;

  for (ICmpInst *Cmp : worklist) {
    IRBuilder<> B(Cmp);
    Value *LHS = Cmp->getOperand(0);
    Value *RHS = Cmp->getOperand(1);
    Type *Ty = LHS->getType();
    unsigned Bits = Ty->getIntegerBitWidth();
    uint64_t Mask = (Bits == 64) ? ~0ULL : ((1ULL << Bits) - 1ULL);
    auto Pred = Cmp->getPredicate();
    Value *NewCmp = nullptr;

    if (Pred == ICmpInst::ICMP_EQ || Pred == ICmpInst::ICMP_NE) {
      ConstantInt *ConstOp = dyn_cast<ConstantInt>(RHS);
      Value *VarOp = LHS;
      if (!ConstOp) {
        ConstOp = dyn_cast<ConstantInt>(LHS);
        VarOp = RHS;
      }

      if (ConstOp) {
        BijectionParams BP = makeBijectionParams(Bits, rng);
        uint64_t TargetHash = evalBijectiveHash(ConstOp->getZExtValue(), BP);
        Value *VarHash = emitBijectiveHash(B, M, VarOp, BP, true, "kw.cmp.bh");

        Value *DynTarget = nullptr;
        if (AllowPoolKeys) {
          unsigned PoolSlot = static_cast<unsigned>(nextRand(rng) % RuntimeKeyPool::kNumSlots);
          uint64_t PoolVal = Pool.Values[PoolSlot] & Mask;
          uint64_t EncHash = (TargetHash ^ PoolVal) & Mask;
          Value *K64 = loadKeyPoolSlot(B, M, Pool, PoolSlot, "kw.cmp.kp");
          Value *KT = (Bits == 64) ? K64 : B.CreateTrunc(K64, Ty, "kw.cmp.kt");
          DynTarget = B.CreateXor(KT, ConstantInt::get(Ty, EncHash), "kw.cmp.tgt");
        } else {
          DynTarget =
              insertOpaqueBarrier(B, M, ConstantInt::get(Ty, TargetHash), "kw.cmp.tgt");
        }
        NewCmp = B.CreateICmp(Pred, VarHash, DynTarget, "kw.cmp.eqc");
      } else if ((nextRand(rng) & 1ULL) == 0) {
        BijectionParams BP = makeBijectionParams(Bits, rng);
        Value *HL = emitBijectiveHash(B, M, LHS, BP, true, "kw.cmp.hl");
        Value *HR = emitBijectiveHash(B, M, RHS, BP, true, "kw.cmp.hr");
        NewCmp = B.CreateICmp(Pred, HL, HR, "kw.cmp.eqv");
      } else {
        uint64_t OddA = (nextRand(rng) | 1ULL) & Mask;
        Value *Diff = B.CreateXor(LHS, RHS, "kw.cmp.dx");
        Value *Scaled = B.CreateMul(Diff, ConstantInt::get(Ty, OddA), "kw.cmp.ds");
        if (AllowPoolKeys) {
          unsigned PoolSlot = static_cast<unsigned>(nextRand(rng) % RuntimeKeyPool::kNumSlots);
          uint64_t PoolVal = Pool.Values[PoolSlot] & Mask;
          uint64_t TargetC = (nextRand(rng) | 1ULL) & Mask;
          uint64_t EncC = (TargetC ^ PoolVal) & Mask;
          Value *K64 = loadKeyPoolSlot(B, M, Pool, PoolSlot, "kw.cmp.kp");
          Value *KT = (Bits == 64) ? K64 : B.CreateTrunc(K64, Ty, "kw.cmp.kt");
          Value *DynTarget = B.CreateXor(KT, ConstantInt::get(Ty, EncC), "kw.cmp.dt");
          Value *Shifted = B.CreateAdd(Scaled, ConstantInt::get(Ty, TargetC), "kw.cmp.sh");
          NewCmp = B.CreateICmp(Pred, Shifted, DynTarget, "kw.cmp.eqs");
        } else {
          NewCmp = B.CreateICmp(Pred, Scaled, ConstantInt::get(Ty, 0), "kw.cmp.eqz");
        }
      }
    } else {
      bool IsSigned = (Pred == ICmpInst::ICMP_SLT || Pred == ICmpInst::ICMP_SLE ||
                       Pred == ICmpInst::ICMP_SGT || Pred == ICmpInst::ICMP_SGE);
      bool SwapOps = (Pred == ICmpInst::ICMP_UGT || Pred == ICmpInst::ICMP_ULE ||
                      Pred == ICmpInst::ICMP_SGT || Pred == ICmpInst::ICMP_SLE);
      bool InvertBit = (Pred == ICmpInst::ICMP_UGE || Pred == ICmpInst::ICMP_ULE ||
                        Pred == ICmpInst::ICMP_SGE || Pred == ICmpInst::ICMP_SLE);

      Value *A = SwapOps ? RHS : LHS;
      Value *C = SwapOps ? LHS : RHS;
      Value *BorrowBit = emitOrderBorrowBit(B, M, A, C, IsSigned);
      NewCmp = InvertBit ? B.CreateICmpEQ(BorrowBit, ConstantInt::get(Ty, 0), "kw.cmp.ord")
                         : B.CreateICmpNE(BorrowBit, ConstantInt::get(Ty, 0), "kw.cmp.ord");
    }

    if (NewCmp) {
      Cmp->replaceAllUsesWith(NewCmp);
      Cmp->eraseFromParent();
      ++Rewritten;
    }
  }

  return Rewritten;
}

}
