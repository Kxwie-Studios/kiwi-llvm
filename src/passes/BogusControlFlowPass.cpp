#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/IR/Constants.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/Transforms/Utils/Cloning.h"
#include "llvm/Transforms/Utils/Local.h"
#include "llvm/Transforms/Utils/ValueMapper.h"

#include <vector>

using namespace llvm;

namespace kiwi_llvm {

// Builds an always-true two-term algebraic invariant opaque predicate anchored by
// volatile globals + inline-asm compiler barriers:
//   t1 = (barrier(x1 * x1) + x2) & 1 == 0          (x^2 + x is always even)
//   t2 = ((u1 * u2) - 1) & 7         == 0          ((2k+1)^2 - 1 == 0 mod 8)
//   cond = (t1 | t2) == 0 (polarity randomized with swapped targets)
unsigned runBogusControlFlow(Function &F, Module &M, GlobalVariable *OpaqueSeedGV,
                             GlobalVariable *OpaqueSaltGV, unsigned bcfProb,
                             std::mt19937_64 &rng) {
  if (bcfProb == 0) return 0;

  std::vector<BasicBlock *> candidates;
  std::vector<BasicBlock *> origBlocks;
  for (BasicBlock &BB : F) {
    if (&BB == &F.getEntryBlock() || BB.isEHPad() || BB.hasAddressTaken()) continue;
    if (BB.size() < 2) continue;
    candidates.push_back(&BB);
    if ((nextRand(rng) % 100ULL) < bcfProb) {
      origBlocks.push_back(&BB);
    }
  }
  if (origBlocks.empty() && !candidates.empty()) {
    origBlocks.push_back(candidates[nextRand(rng) % candidates.size()]);
  }

  LLVMContext &Ctx = F.getContext();
  Type *I64 = Type::getInt64Ty(Ctx);
  unsigned Added = 0;

  for (BasicBlock *BB : origBlocks) {
    Instruction *SplitPt = getFirstNonPHIOrDbgOrLifetimeInst(BB);
    if (!SplitPt || SplitPt == BB->getTerminator()) continue;

    BasicBlock *BodyBB = BB->splitBasicBlock(SplitPt, "kw.bcf.body");
    BasicBlock *TailBB = BodyBB->splitBasicBlock(BodyBB->getTerminator(), "kw.bcf.tail");

    std::vector<Instruction *> escapingDefs;
    for (Instruction &BI : *BodyBB) {
      if (BI.isTerminator() || BI.getType()->isVoidTy() || isa<AllocaInst>(&BI) ||
          BI.getType()->isTokenTy()) {
        continue;
      }
      bool escapes = false;
      for (User *U : BI.users()) {
        if (auto *UI = dyn_cast<Instruction>(U)) {
          if (UI->getParent() != BodyBB) {
            escapes = true;
            break;
          }
        }
      }
      if (escapes) {
        escapingDefs.push_back(&BI);
      }
    }
    for (Instruction *Def : escapingDefs) {
      DemoteRegToStack(*Def, /*VolatileLoads=*/false);
    }

    bool bodyIsPure = true;
    for (Instruction &BI : *BodyBB) {
      if (BI.isTerminator()) continue;
      if (!isPureCloneableInstruction(BI)) {
        bodyIsPure = false;
        break;
      }
    }

    ValueToValueMapTy VMap;
    BasicBlock *JunkBB = nullptr;
    if (bodyIsPure) {
      JunkBB = CloneBasicBlock(BodyBB, VMap, ".kw.bcf.junk", &F);
      for (Instruction &JI : *JunkBB) {
        RemapInstruction(&JI, VMap, RF_NoModuleLevelChanges | RF_IgnoreMissingLocals);
      }
      JunkBB->getTerminator()->eraseFromParent();
    } else {
      JunkBB = BasicBlock::Create(Ctx, "kw.bcf.junk", &F, TailBB);
      IRBuilder<> CloneB(JunkBB);
      for (Instruction &BI : *BodyBB) {
        if (BI.isTerminator() || !isPureCloneableInstruction(BI)) continue;
        bool opsAvailable = true;
        for (const Use &U : BI.operands()) {
          if (auto *OpI = dyn_cast<Instruction>(U.get())) {
            if (OpI->getParent() == BodyBB && !VMap.count(OpI)) {
              opsAvailable = false;
              break;
            }
          }
        }
        if (!opsAvailable) continue;
        Instruction *CloneI = BI.clone();
        if (BI.hasName()) {
          CloneI->setName(BI.getName() + ".kw.junk");
        }
        CloneB.Insert(CloneI);
        VMap[&BI] = CloneI;
        RemapInstruction(CloneI, VMap, RF_NoModuleLevelChanges | RF_IgnoreMissingLocals);
      }
    }

    for (Instruction &JI : *JunkBB) {
      if (auto *BO = dyn_cast<BinaryOperator>(&JI)) {
        auto Op = BO->getOpcode();
        if (Op == Instruction::Add || Op == Instruction::Sub || Op == Instruction::Xor ||
            Op == Instruction::And || Op == Instruction::Or || Op == Instruction::Mul) {
          if (BO->getType()->isIntegerTy() && !BO->getType()->isIntegerTy(1)) {
            for (unsigned idx = 0; idx < BO->getNumOperands(); ++idx) {
              if (auto *CI = dyn_cast<ConstantInt>(BO->getOperand(idx))) {
                uint64_t mask = nextRand(rng) | 1ULL;
                APInt mutated =
                    CI->getValue() ^ APInt(CI->getBitWidth(), mask, /*isSigned=*/false);
                BO->setOperand(idx, ConstantInt::get(CI->getType(), mutated));
              }
            }
          }
        }
      }
    }

    {
      IRBuilder<> JB(JunkBB);
      LoadInst *JA = JB.CreateLoad(I64, OpaqueSeedGV, /*isVolatile=*/true, "kw.junk.a");
      LoadInst *JBVal = JB.CreateLoad(I64, OpaqueSaltGV, /*isVolatile=*/true, "kw.junk.b");
      Value *C1 = ConstantInt::get(I64, nextRand(rng) | 1ULL);
      Value *C2 = ConstantInt::get(I64, nextRand(rng) | 1ULL);
      Value *Xor1 = JB.CreateXor(JA, C1, "kw.junk.x1");
      Value *And1 = JB.CreateAnd(JA, JBVal, "kw.junk.a1");
      Value *Shl1 = JB.CreateShl(And1, ConstantInt::get(I64, 1), "kw.junk.s1");
      Value *Mba1 = JB.CreateAdd(Xor1, Shl1, "kw.junk.m1");
      Value *Sub1 = JB.CreateSub(Mba1, C2, "kw.junk.sub");
      (void)insertOpaqueBarrier(JB, M, Sub1, "kw.junk.sink");
      JB.CreateBr(TailBB);
    }

    BB->getTerminator()->eraseFromParent();
    IRBuilder<> B(BB);

    LoadInst *X = B.CreateLoad(I64, OpaqueSeedGV, /*isVolatile=*/true, "kw.op.x");
    Value *X1 = insertOpaqueBarrier(B, M, X, "kw.op.x1");
    Value *X2 = insertOpaqueBarrier(B, M, X, "kw.op.x2");
    Value *XSq = B.CreateMul(X1, X1, "kw.op.xsq");
    Value *XSqBar = insertOpaqueBarrier(B, M, XSq, "kw.op.xsqb");
    Value *SumEven = B.CreateAdd(XSqBar, X2, "kw.op.sum");
    Value *Term1 = B.CreateAnd(SumEven, ConstantInt::get(I64, 1), "kw.op.t1");

    LoadInst *Y = B.CreateLoad(I64, OpaqueSaltGV, /*isVolatile=*/true, "kw.op.y");
    Value *YOdd = B.CreateOr(Y, ConstantInt::get(I64, 1), "kw.op.odd");
    Value *U1 = insertOpaqueBarrier(B, M, YOdd, "kw.op.u1");
    Value *U2 = insertOpaqueBarrier(B, M, YOdd, "kw.op.u2");
    Value *USq = B.CreateMul(U1, U2, "kw.op.usq");
    Value *USqSub1 = B.CreateSub(USq, ConstantInt::get(I64, 1), "kw.op.usub");
    Value *Term2 = B.CreateAnd(USqSub1, ConstantInt::get(I64, 7), "kw.op.t2");

    Value *Combined = B.CreateOr(Term1, Term2, "kw.op.comb");
    if ((nextRand(rng) & 1) == 0) {
      Value *Cond = B.CreateICmpEQ(Combined, ConstantInt::get(I64, 0), "kw.op.true");
      B.CreateCondBr(Cond, BodyBB, JunkBB);
    } else {
      Value *Cond = B.CreateICmpNE(Combined, ConstantInt::get(I64, 0), "kw.op.false");
      B.CreateCondBr(Cond, JunkBB, BodyBB);
    }
    ++Added;
  }

  return Added;
}

} // namespace kiwi_llvm
