#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/Analysis/LoopInfo.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/Transforms/Utils/Cloning.h"
#include "llvm/Transforms/Utils/Local.h"
#include "llvm/Transforms/Utils/ValueMapper.h"

#include <vector>

using namespace llvm;

namespace kiwi_llvm {

namespace {

static Value *emitZeroInvariant(IRBuilder<> &B, Module &M, GlobalVariable *SeedGV,
                                GlobalVariable *SaltGV, unsigned family) {
  Type *I64 = Type::getInt64Ty(M.getContext());

  switch (family % 4u) {
  case 0: {
    LoadInst *X = B.CreateLoad(I64, SeedGV, true, "kw.op.x");
    Value *X1 = insertOpaqueBarrier(B, M, X, "kw.op.x1");
    Value *X2 = insertOpaqueBarrier(B, M, X, "kw.op.x2");
    Value *XSq = insertOpaqueBarrier(B, M, B.CreateMul(X1, X1, "kw.op.xsq"), "kw.op.xsqb");
    Value *SumEven = B.CreateAdd(XSq, X2, "kw.op.sum");
    return B.CreateAnd(SumEven, ConstantInt::get(I64, 1), "kw.op.t0");
  }
  case 1: {
    LoadInst *Y = B.CreateLoad(I64, SaltGV, true, "kw.op.y");
    Value *YOdd = B.CreateOr(Y, ConstantInt::get(I64, 1), "kw.op.odd");
    Value *U1 = insertOpaqueBarrier(B, M, YOdd, "kw.op.u1");
    Value *U2 = insertOpaqueBarrier(B, M, YOdd, "kw.op.u2");
    Value *USq = B.CreateMul(U1, U2, "kw.op.usq");
    Value *USub = B.CreateSub(USq, ConstantInt::get(I64, 1), "kw.op.usub");
    return B.CreateAnd(USub, ConstantInt::get(I64, 7), "kw.op.t1");
  }
  case 2: {
    LoadInst *A = B.CreateLoad(I64, SeedGV, true, "kw.op.a");
    LoadInst *C = B.CreateLoad(I64, SaltGV, true, "kw.op.b");
    Value *A1 = insertOpaqueBarrier(B, M, A, "kw.op.a1");
    Value *C1 = insertOpaqueBarrier(B, M, C, "kw.op.b1");
    Value *A2 = insertOpaqueBarrier(B, M, A, "kw.op.a2");
    Value *C2 = insertOpaqueBarrier(B, M, C, "kw.op.b2");
    Value *XorV = B.CreateXor(A1, C1, "kw.op.mx");
    Value *AndV = B.CreateAnd(A1, C1, "kw.op.ma");
    Value *MbaSum = B.CreateAdd(XorV, B.CreateShl(AndV, ConstantInt::get(I64, 1), "kw.op.ms"),
                                "kw.op.msum");
    Value *RealSum = B.CreateAdd(A2, C2, "kw.op.rsum");
    return B.CreateSub(MbaSum, RealSum, "kw.op.t2");
  }
  default: {
    LoadInst *Y = B.CreateLoad(I64, SeedGV, true, "kw.op.qy");
    LoadInst *Z = B.CreateLoad(I64, SaltGV, true, "kw.op.qz");
    Value *Y1 = insertOpaqueBarrier(B, M, Y, "kw.op.qy1");
    Value *Z1 = insertOpaqueBarrier(B, M, Z, "kw.op.qz1");
    Value *LHS = B.CreateSub(B.CreateMul(ConstantInt::get(I64, 7), B.CreateMul(Y1, Y1, "kw.op.yy"),
                                         "kw.op.7yy"),
                             ConstantInt::get(I64, 1), "kw.op.qlhs");
    Value *RHS = B.CreateMul(Z1, Z1, "kw.op.qrhs");
    Value *IsEq = B.CreateICmpEQ(LHS, RHS, "kw.op.qeq");
    return B.CreateZExt(IsEq, I64, "kw.op.t3");
  }
  }
}

}

unsigned runBogusControlFlow(Function &F, Module &M, GlobalVariable *OpaqueSeedGV,
                             GlobalVariable *OpaqueSaltGV, unsigned bcfProb,
                             unsigned maxLoopDepth, std::mt19937_64 &rng) {
  if (bcfProb == 0) return 0;

  DominatorTree DT(F);
  LoopInfo LI(DT);

  std::vector<BasicBlock *> candidates;
  std::vector<BasicBlock *> origBlocks;
  for (BasicBlock &BB : F) {
    if (&BB == &F.getEntryBlock() || BB.isEHPad() || BB.hasAddressTaken()) continue;
    if (BB.size() < 2) continue;
    if (LI.getLoopDepth(&BB) > maxLoopDepth) continue;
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

    std::vector<Instruction *> pureBeforeDemote;
    bool bodyIsPure = true;
    for (Instruction &BI : *BodyBB) {
      if (BI.isTerminator()) continue;
      if (isPureCloneableInstruction(BI)) {
        pureBeforeDemote.push_back(&BI);
      } else {
        bodyIsPure = false;
      }
    }

    ValueToValueMapTy VMap;
    BasicBlock *JunkBB = BasicBlock::Create(Ctx, "kw.bcf.junk", &F, TailBB);
    std::vector<Value *> junkOutputs;
    {
      IRBuilder<> CloneB(JunkBB);
      if (bodyIsPure && !pureBeforeDemote.empty()) {
        for (Instruction *BI : pureBeforeDemote) {
          Instruction *CloneI = BI->clone();
          if (BI->hasName()) {
            CloneI->setName(BI->getName() + ".kw.junk");
          }
          CloneB.Insert(CloneI);
          VMap[BI] = CloneI;
          RemapInstruction(CloneI, VMap, RF_NoModuleLevelChanges | RF_IgnoreMissingLocals);
          if (CloneI->getType()->isIntegerTy() && CloneI->getType()->getIntegerBitWidth() <= 64) {
            junkOutputs.push_back(CloneI);
          }
        }
      } else {
        for (Instruction *BI : pureBeforeDemote) {
          bool opsAvailable = true;
          for (const Use &U : BI->operands()) {
            if (auto *OpI = dyn_cast<Instruction>(U.get())) {
              if (OpI->getParent() == BodyBB && !VMap.count(OpI)) {
                opsAvailable = false;
                break;
              }
            }
          }
          if (!opsAvailable) continue;
          Instruction *CloneI = BI->clone();
          if (BI->hasName()) {
            CloneI->setName(BI->getName() + ".kw.junk");
          }
          CloneB.Insert(CloneI);
          VMap[BI] = CloneI;
          RemapInstruction(CloneI, VMap, RF_NoModuleLevelChanges | RF_IgnoreMissingLocals);
          if (CloneI->getType()->isIntegerTy() && CloneI->getType()->getIntegerBitWidth() <= 64) {
            junkOutputs.push_back(CloneI);
          }
        }
      }
    }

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
      DemoteRegToStack(*Def, false);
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
                APInt mutated = CI->getValue() ^ APInt(CI->getBitWidth(), mask, false);
                BO->setOperand(idx, ConstantInt::get(CI->getType(), mutated));
              }
            }
          }
        }
      }
    }

    {
      IRBuilder<> JB(JunkBB);
      LoadInst *JA = JB.CreateLoad(I64, OpaqueSeedGV, true, "kw.junk.a");
      LoadInst *JBVal = JB.CreateLoad(I64, OpaqueSaltGV, true, "kw.junk.b");
      Value *C1 = ConstantInt::get(I64, nextRand(rng) | 1ULL);
      Value *C2 = ConstantInt::get(I64, nextRand(rng) | 1ULL);
      Value *Xor1 = JB.CreateXor(JA, C1, "kw.junk.x1");
      Value *And1 = JB.CreateAnd(JA, JBVal, "kw.junk.a1");
      Value *Shl1 = JB.CreateShl(And1, ConstantInt::get(I64, 1), "kw.junk.s1");
      Value *Acc = JB.CreateSub(JB.CreateAdd(Xor1, Shl1, "kw.junk.m1"), C2, "kw.junk.sub");
      for (Value *JV : junkOutputs) {
        Value *Ext = JV->getType()->getIntegerBitWidth() < 64
                         ? JB.CreateZExt(JV, I64, "kw.junk.zext")
                         : JV;
        Acc = JB.CreateXor(Acc, Ext, "kw.junk.fold");
      }
      (void)insertOpaqueBarrier(JB, M, Acc, "kw.junk.sink");
      JB.CreateBr(TailBB);
    }

    BB->getTerminator()->eraseFromParent();
    IRBuilder<> B(BB);

    unsigned f1 = static_cast<unsigned>(nextRand(rng) % 4u);
    unsigned f2 = (f1 + 1u + static_cast<unsigned>(nextRand(rng) % 3u)) % 4u;
    Value *Term1 = emitZeroInvariant(B, M, OpaqueSeedGV, OpaqueSaltGV, f1);
    Value *Term2 = emitZeroInvariant(B, M, OpaqueSeedGV, OpaqueSaltGV, f2);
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

}
