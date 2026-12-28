#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/IR/Constants.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"

#include <vector>

using namespace llvm;

namespace kiwi_llvm {

namespace {

static Value *wrapAffine(IRBuilder<> &B, Value *Val, std::mt19937_64 &rng) {
  Type *Ty = Val->getType();
  unsigned Bits = Ty->getIntegerBitWidth();
  if (Bits < 8 || Bits > 64) return Val;
  uint64_t A = nextRand(rng) | 1ULL;
  uint64_t InvA = modInv64(A);
  uint64_t BConst = nextRand(rng);
  Value *Enc = B.CreateAdd(B.CreateMul(Val, ConstantInt::get(Ty, A), "kw.mba.am"),
                           ConstantInt::get(Ty, BConst), "kw.mba.ae");
  Value *Unb = B.CreateSub(Enc, ConstantInt::get(Ty, BConst), "kw.mba.au");
  return B.CreateMul(Unb, ConstantInt::get(Ty, InvA), "kw.mba.ad");
}

}

unsigned runMbaSubstitution(Function &F, unsigned densityPct, unsigned depth,
                            std::mt19937_64 &rng) {
  if (densityPct == 0 || depth == 0) return 0;

  constexpr unsigned kMaxSubsPerFunction = 640;
  unsigned TotalSubs = 0;

  for (unsigned round = 0; round < depth && TotalSubs < kMaxSubsPerFunction; ++round) {
    std::vector<BinaryOperator *> worklist;
    for (BasicBlock &BB : F) {
      for (Instruction &I : BB) {
        if (TotalSubs + worklist.size() >= kMaxSubsPerFunction) break;
        auto *BO = dyn_cast<BinaryOperator>(&I);
        if (!BO) continue;
        if (!BO->getType()->isIntegerTy() || BO->getType()->isIntegerTy(1)) continue;

        auto Op = BO->getOpcode();
        if (Op != Instruction::Add && Op != Instruction::Sub && Op != Instruction::Xor &&
            Op != Instruction::And && Op != Instruction::Or) {
          continue;
        }

        if (round == 0) {
          bool isObfOp = BO->getName().starts_with("kw.");
          if (isObfOp || (nextRand(rng) % 100ULL) < densityPct) {
            worklist.push_back(BO);
          }
        } else {
          if (BO->getName().starts_with("kw.mba.") && (nextRand(rng) % 100ULL) < 35) {
            worklist.push_back(BO);
          }
        }
      }
    }

    for (BinaryOperator *BO : worklist) {
      IRBuilder<> B(BO);
      Value *LHS = BO->getOperand(0);
      Value *RHS = BO->getOperand(1);
      Type *Ty = BO->getType();
      Value *Replacement = nullptr;

      switch (BO->getOpcode()) {
      case Instruction::Add: {
        unsigned v = static_cast<unsigned>(nextRand(rng) % 6u);
        if (v == 0) {
          Value *XorV = B.CreateXor(LHS, RHS, "kw.mba.x");
          Value *AndV = B.CreateAnd(LHS, RHS, "kw.mba.a");
          Value *ShlV = B.CreateShl(AndV, ConstantInt::get(Ty, 1), "kw.mba.s");
          Replacement = B.CreateAdd(XorV, ShlV, "kw.mba.add0");
        } else if (v == 1) {
          Value *OrV = B.CreateOr(LHS, RHS, "kw.mba.o");
          Value *AndV = B.CreateAnd(LHS, RHS, "kw.mba.a");
          Replacement = B.CreateAdd(OrV, AndV, "kw.mba.add1");
        } else if (v == 2) {
          Value *OrV = B.CreateOr(LHS, RHS, "kw.mba.o");
          Value *ShlV = B.CreateShl(OrV, ConstantInt::get(Ty, 1), "kw.mba.s");
          Value *XorV = B.CreateXor(LHS, RHS, "kw.mba.x");
          Replacement = B.CreateSub(ShlV, XorV, "kw.mba.add2");
        } else if (v == 3) {
          Value *NotR = B.CreateNot(RHS, "kw.mba.not");
          Value *Diff1 = B.CreateSub(LHS, NotR, "kw.mba.d1");
          Replacement = B.CreateSub(Diff1, ConstantInt::get(Ty, 1), "kw.mba.add3");
        } else if (v == 4) {
          Value *NotR = B.CreateNot(RHS, "kw.mba.not");
          Value *XNot = B.CreateXor(LHS, NotR, "kw.mba.xn");
          Value *OrV = B.CreateOr(LHS, RHS, "kw.mba.o");
          Value *ShlV = B.CreateShl(OrV, ConstantInt::get(Ty, 1), "kw.mba.s");
          Value *Sum = B.CreateAdd(XNot, ShlV, "kw.mba.sum");
          Replacement = B.CreateAdd(Sum, ConstantInt::get(Ty, 1), "kw.mba.add4");
        } else {
          Value *XorV = B.CreateXor(LHS, RHS, "kw.mba.x");
          Value *AndV = B.CreateAnd(LHS, RHS, "kw.mba.a");
          Value *Raw = B.CreateAdd(XorV, B.CreateShl(AndV, ConstantInt::get(Ty, 1), "kw.mba.s"),
                                   "kw.mba.add5");
          Replacement = wrapAffine(B, Raw, rng);
        }
        break;
      }
      case Instruction::Sub: {
        unsigned v = static_cast<unsigned>(nextRand(rng) % 5u);
        if (v == 0) {
          Value *NotR = B.CreateNot(RHS, "kw.mba.not");
          Value *Sum1 = B.CreateAdd(LHS, NotR, "kw.mba.s1");
          Replacement = B.CreateAdd(Sum1, ConstantInt::get(Ty, 1), "kw.mba.sub0");
        } else if (v == 1) {
          Value *XorV = B.CreateXor(LHS, RHS, "kw.mba.x");
          Value *NotL = B.CreateNot(LHS, "kw.mba.nl");
          Value *AndV = B.CreateAnd(NotL, RHS, "kw.mba.a");
          Value *ShlV = B.CreateShl(AndV, ConstantInt::get(Ty, 1), "kw.mba.s");
          Replacement = B.CreateSub(XorV, ShlV, "kw.mba.sub1");
        } else if (v == 2) {
          Value *NotR = B.CreateNot(RHS, "kw.mba.nr");
          Value *NotL = B.CreateNot(LHS, "kw.mba.nl");
          Value *LTerm = B.CreateAnd(LHS, NotR, "kw.mba.lt");
          Value *RTerm = B.CreateAnd(NotL, RHS, "kw.mba.rt");
          Replacement = B.CreateSub(LTerm, RTerm, "kw.mba.sub2");
        } else if (v == 3) {
          Value *NotR = B.CreateNot(RHS, "kw.mba.nr");
          Value *OnlyL = B.CreateAnd(LHS, NotR, "kw.mba.ol");
          Value *ShlV = B.CreateShl(OnlyL, ConstantInt::get(Ty, 1), "kw.mba.s");
          Value *XorV = B.CreateXor(LHS, RHS, "kw.mba.x");
          Replacement = B.CreateSub(ShlV, XorV, "kw.mba.sub3");
        } else {
          Value *NotR = B.CreateNot(RHS, "kw.mba.not");
          Value *Raw = B.CreateAdd(B.CreateAdd(LHS, NotR, "kw.mba.s1"),
                                   ConstantInt::get(Ty, 1), "kw.mba.sub4");
          Replacement = wrapAffine(B, Raw, rng);
        }
        break;
      }
      case Instruction::Xor: {
        unsigned v = static_cast<unsigned>(nextRand(rng) % 5u);
        if (v == 0) {
          Value *OrV = B.CreateOr(LHS, RHS, "kw.mba.o");
          Value *AndV = B.CreateAnd(LHS, RHS, "kw.mba.a");
          Replacement = B.CreateSub(OrV, AndV, "kw.mba.xor0");
        } else if (v == 1) {
          Value *SumV = B.CreateAdd(LHS, RHS, "kw.mba.sum");
          Value *AndV = B.CreateAnd(LHS, RHS, "kw.mba.a");
          Value *ShlV = B.CreateShl(AndV, ConstantInt::get(Ty, 1), "kw.mba.s");
          Replacement = B.CreateSub(SumV, ShlV, "kw.mba.xor1");
        } else if (v == 2) {
          Value *NotL = B.CreateNot(LHS, "kw.mba.nl");
          Value *NotR = B.CreateNot(RHS, "kw.mba.nr");
          Value *T1 = B.CreateAnd(NotL, RHS, "kw.mba.t1");
          Value *T2 = B.CreateAnd(LHS, NotR, "kw.mba.t2");
          Replacement = B.CreateOr(T1, T2, "kw.mba.xor2");
        } else if (v == 3) {
          Value *NotL = B.CreateNot(LHS, "kw.mba.nl");
          Value *NotR = B.CreateNot(RHS, "kw.mba.nr");
          Value *T1 = B.CreateAnd(NotL, RHS, "kw.mba.t1");
          Value *T2 = B.CreateAnd(LHS, NotR, "kw.mba.t2");
          Replacement = B.CreateAdd(T1, T2, "kw.mba.xor3");
        } else {
          Value *Raw = B.CreateSub(B.CreateOr(LHS, RHS, "kw.mba.o"),
                                   B.CreateAnd(LHS, RHS, "kw.mba.a"), "kw.mba.xor4");
          Replacement = wrapAffine(B, Raw, rng);
        }
        break;
      }
      case Instruction::And: {
        unsigned v = static_cast<unsigned>(nextRand(rng) % 4u);
        if (v == 0) {
          Value *OrV = B.CreateOr(LHS, RHS, "kw.mba.o");
          Value *XorV = B.CreateXor(LHS, RHS, "kw.mba.x");
          Replacement = B.CreateSub(OrV, XorV, "kw.mba.and0");
        } else if (v == 1) {
          Value *SumV = B.CreateAdd(LHS, RHS, "kw.mba.sum");
          Value *OrV = B.CreateOr(LHS, RHS, "kw.mba.o");
          Replacement = B.CreateSub(SumV, OrV, "kw.mba.and1");
        } else if (v == 2) {
          Value *NotL = B.CreateNot(LHS, "kw.mba.nl");
          Value *NotR = B.CreateNot(RHS, "kw.mba.nr");
          Value *OrV = B.CreateOr(NotL, NotR, "kw.mba.o");
          Replacement = B.CreateNot(OrV, "kw.mba.and2");
        } else {
          Value *NotL = B.CreateNot(LHS, "kw.mba.nl");
          Value *OrV = B.CreateOr(NotL, RHS, "kw.mba.o");
          Replacement = B.CreateSub(OrV, NotL, "kw.mba.and3");
        }
        break;
      }
      case Instruction::Or: {
        unsigned v = static_cast<unsigned>(nextRand(rng) % 4u);
        if (v == 0) {
          Value *XorV = B.CreateXor(LHS, RHS, "kw.mba.x");
          Value *AndV = B.CreateAnd(LHS, RHS, "kw.mba.a");
          Replacement = B.CreateAdd(XorV, AndV, "kw.mba.or0");
        } else if (v == 1) {
          Value *SumV = B.CreateAdd(LHS, RHS, "kw.mba.sum");
          Value *AndV = B.CreateAnd(LHS, RHS, "kw.mba.a");
          Replacement = B.CreateSub(SumV, AndV, "kw.mba.or1");
        } else if (v == 2) {
          Value *NotR = B.CreateNot(RHS, "kw.mba.nr");
          Value *OnlyL = B.CreateAnd(LHS, NotR, "kw.mba.ol");
          Replacement = B.CreateAdd(OnlyL, RHS, "kw.mba.or2");
        } else {
          Value *NotL = B.CreateNot(LHS, "kw.mba.nl");
          Value *NotR = B.CreateNot(RHS, "kw.mba.nr");
          Value *AndV = B.CreateAnd(NotL, NotR, "kw.mba.a");
          Replacement = B.CreateNot(AndV, "kw.mba.or3");
        }
        break;
      }
      default:
        break;
      }

      if (Replacement) {
        BO->replaceAllUsesWith(Replacement);
        BO->eraseFromParent();
        ++TotalSubs;
      }
    }
  }

  return TotalSubs;
}

}
