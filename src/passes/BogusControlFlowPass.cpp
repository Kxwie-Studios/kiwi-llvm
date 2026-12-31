#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/Analysis/LoopInfo.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/Transforms/Utils/Cloning.h"
#include "llvm/Transforms/Utils/Local.h"
#include "llvm/Transforms/Utils/ValueMapper.h"

#include <vector>

using namespace llvm;

namespace kiwi_llvm {

namespace {

static bool canDualCloneBody(BasicBlock *BodyBB) {
  if (BodyBB->size() < 2 || BodyBB->size() > 96) return false;
  bool HasTransformableOp = false;
  for (Instruction &I : *BodyBB) {
    if (I.isTerminator()) continue;
    if (I.isLifetimeStartOrEnd() || I.isDebugOrPseudoInst()) continue;
    if (isa<AllocaInst>(&I) || isa<PHINode>(&I) || I.isEHPad()) {
      return false;
    }
    if (auto *CB = dyn_cast<CallBase>(&I)) {
      if (CB->isInlineAsm() || CB->hasFnAttr(Attribute::NoDuplicate) ||
          CB->hasFnAttr(Attribute::Convergent) || CB->hasFnAttr(Attribute::ReturnsTwice) ||
          CB->isMustTailCall()) {
        return false;
      }
      if (auto *II = dyn_cast<IntrinsicInst>(CB)) {
        auto ID = II->getIntrinsicID();
        if (ID == Intrinsic::stacksave || ID == Intrinsic::stackrestore ||
            ID == Intrinsic::vastart || ID == Intrinsic::vaend || ID == Intrinsic::vacopy) {
          return false;
        }
      }
    }
    if (auto *BO = dyn_cast<BinaryOperator>(&I)) {
      if (BO->getType()->isIntegerTy() && !BO->getType()->isIntegerTy(1)) {
        HasTransformableOp = true;
      }
    } else if (isa<ICmpInst>(&I) || isa<SelectInst>(&I) || isa<StoreInst>(&I)) {
      HasTransformableOp = true;
    }
  }
  return HasTransformableOp;
}

static void diversifyClonedBlock(BasicBlock *CloneBB, Module &M, AllocaInst *ScratchSlot,
                                 std::mt19937_64 &rng) {
  std::vector<BinaryOperator *> Ops;
  for (Instruction &I : *CloneBB) {
    auto *BO = dyn_cast<BinaryOperator>(&I);
    if (!BO) continue;
    if (BO->getOperand(0) == BO || BO->getOperand(1) == BO) continue;
    Type *Ty = BO->getType();
    if (!Ty->isIntegerTy() || Ty->isIntegerTy(1) || Ty->getIntegerBitWidth() > 64) continue;
    if (isa<UndefValue>(BO->getOperand(0)) || isa<UndefValue>(BO->getOperand(1))) continue;
    auto Op = BO->getOpcode();
    if (Op == Instruction::Add || Op == Instruction::Sub || Op == Instruction::Xor ||
        Op == Instruction::And || Op == Instruction::Or) {
      Ops.push_back(BO);
    }
  }

  Type *I64 = Type::getInt64Ty(M.getContext());
  for (BinaryOperator *BO : Ops) {
    IRBuilder<> B(BO);
    Value *L = BO->getOperand(0);
    Value *R = BO->getOperand(1);
    Type *Ty = BO->getType();
    auto bounceHalf = [&](Value *Half, const Twine &Tag) -> Value * {
      if (ScratchSlot) {
        uint64_t Mask = nextRand(rng) | 1ULL;
        Value *V64 = (Ty == I64) ? Half : B.CreateZExt(Half, I64, "kw.cl.z64");
        B.CreateStore(B.CreateXor(V64, ConstantInt::get(I64, Mask), "kw.cl.me"), ScratchSlot, true);
        Value *Loaded = B.CreateXor(B.CreateLoad(I64, ScratchSlot, true, "kw.cl.ml"),
                                    ConstantInt::get(I64, Mask), "kw.cl.md");
        Value *Out = (Ty == I64) ? Loaded : B.CreateTrunc(Loaded, Ty, "kw.cl.tr");
        return insertOpaqueBarrier(B, M, Out, Tag);
      }
      return insertOpaqueBarrier(B, M, Half, Tag);
    };
    Value *Rep = nullptr;
    switch (BO->getOpcode()) {
    case Instruction::Add: {
      if ((nextRand(rng) & 1ULL) == 0) {
        Value *OrV = B.CreateOr(L, R, "kw.cl.o");
        Value *AndV = B.CreateAnd(L, R, "kw.cl.a");
        Rep = B.CreateAdd(bounceHalf(OrV, "kw.cl.ob"), AndV, "kw.cl.add");
      } else {
        Value *XorV = B.CreateXor(L, R, "kw.cl.x");
        Value *AndV = B.CreateShl(B.CreateAnd(L, R, "kw.cl.a"), ConstantInt::get(Ty, 1), "kw.cl.s");
        Rep = B.CreateAdd(bounceHalf(XorV, "kw.cl.xb"), AndV, "kw.cl.add");
      }
      break;
    }
    case Instruction::Sub: {
      Value *NotR = B.CreateNot(R, "kw.cl.nr");
      Value *S1 = B.CreateAdd(L, bounceHalf(NotR, "kw.cl.nrb"), "kw.cl.s1");
      Rep = B.CreateAdd(S1, ConstantInt::get(Ty, 1), "kw.cl.sub");
      break;
    }
    case Instruction::Xor: {
      Value *OrV = B.CreateOr(L, R, "kw.cl.o");
      Value *AndV = B.CreateAnd(L, R, "kw.cl.a");
      Rep = B.CreateSub(bounceHalf(OrV, "kw.cl.ob"), AndV, "kw.cl.xor");
      break;
    }
    case Instruction::And: {
      Value *OrV = B.CreateOr(L, R, "kw.cl.o");
      Value *XorV = B.CreateXor(L, R, "kw.cl.x");
      Rep = B.CreateSub(bounceHalf(OrV, "kw.cl.ob"), XorV, "kw.cl.and");
      break;
    }
    case Instruction::Or: {
      Value *XorV = B.CreateXor(L, R, "kw.cl.x");
      Value *AndV = B.CreateAnd(L, R, "kw.cl.a");
      Rep = B.CreateAdd(bounceHalf(XorV, "kw.cl.xb"), AndV, "kw.cl.or");
      break;
    }
    default:
      break;
    }
    if (Rep) {
      BO->replaceAllUsesWith(Rep);
      BO->eraseFromParent();
    }
  }
}

}

unsigned runBogusControlFlow(Function &F, Module &M, RuntimeKeyPool &Pool, bool AllowPoolKeys,
                             unsigned bcfProb, unsigned bcfCloneProb, unsigned maxLoopDepth,
                             std::mt19937_64 &rng, bool AllowAddressTaken) {
  if (bcfProb == 0) return 0;

  DominatorTree DT(F);
  LoopInfo LI(DT);

  std::vector<BasicBlock *> candidates;
  std::vector<BasicBlock *> origBlocks;
  for (BasicBlock &BB : F) {
    if (!DT.isReachableFromEntry(&BB)) continue;
    if (BB.isEHPad()) continue;
    if (!AllowAddressTaken && BB.hasAddressTaken()) continue;
    if (isa<IndirectBrInst>(BB.getTerminator())) continue;
    if (BB.size() < 2) continue;
    if (LI.getLoopDepth(&BB) > maxLoopDepth) continue;
    if (&BB == &F.getEntryBlock()) {
      Instruction *FirstNonAlloca = nullptr;
      for (Instruction &I : BB) {
        if (isa<AllocaInst>(&I) || isa<PHINode>(&I) || I.isLifetimeStartOrEnd() ||
            I.isDebugOrPseudoInst()) {
          continue;
        }
        FirstNonAlloca = &I;
        break;
      }
      if (!FirstNonAlloca || FirstNonAlloca == BB.getTerminator()) continue;
    }
    candidates.push_back(&BB);
    if ((nextRand(rng) % 100ULL) < bcfProb) {
      origBlocks.push_back(&BB);
    }
  }
  if (origBlocks.empty() && !candidates.empty()) {
    origBlocks.push_back(candidates[nextRand(rng) % candidates.size()]);
  }
  if (origBlocks.empty()) return 0;

  LLVMContext &Ctx = F.getContext();
  Type *I64 = Type::getInt64Ty(Ctx);
  unsigned Added = 0;

  BasicBlock &Entry = F.getEntryBlock();
  AllocaInst *ShadowSlot = nullptr;
  auto ensureShadowSlot = [&]() -> AllocaInst * {
    if (!ShadowSlot) {
      IRBuilder<> EB(&Entry, Entry.getFirstInsertionPt());
      ShadowSlot = EB.CreateAlloca(I64, nullptr, "kw.bcf.shadow");
    }
    return ShadowSlot;
  };

  for (BasicBlock *BB : origBlocks) {
    Instruction *SplitPt = nullptr;
    if (BB == &F.getEntryBlock()) {
      for (Instruction &I : *BB) {
        if (isa<AllocaInst>(&I) || isa<PHINode>(&I) || I.isLifetimeStartOrEnd() ||
            I.isDebugOrPseudoInst()) {
          continue;
        }
        SplitPt = &I;
        break;
      }
    } else {
      SplitPt = getFirstNonPHIOrDbgOrLifetimeInst(BB);
    }
    if (!SplitPt || SplitPt == BB->getTerminator()) continue;

    BasicBlock *BodyBB = BB->splitBasicBlock(SplitPt, "kw.bcf.body");
    BasicBlock *TailBB = BodyBB->splitBasicBlock(BodyBB->getTerminator(), "kw.bcf.tail");

    bool TryDualClone = (bcfCloneProb > 0) && ((nextRand(rng) % 100ULL) < bcfCloneProb) &&
                        canDualCloneBody(BodyBB);

    if (TryDualClone) {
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
        if (escapes) escapingDefs.push_back(&BI);
      }
      for (Instruction *Def : escapingDefs) {
        DemoteRegToStack(*Def, false);
      }

      BasicBlock *CloneBB = BasicBlock::Create(Ctx, "kw.bcf.clone", &F, TailBB);
      ValueToValueMapTy VMap;
      IRBuilder<> CB(CloneBB);
      for (Instruction &BI : *BodyBB) {
        if (BI.isTerminator() || BI.isLifetimeStartOrEnd() || BI.isDebugOrPseudoInst()) continue;
        Instruction *CI = BI.clone();
        if (BI.hasName()) {
          CI->setName(BI.getName() + ".kw.c");
        }
        CB.Insert(CI);
        VMap[&BI] = CI;
        RemapInstruction(CI, VMap, RF_NoModuleLevelChanges | RF_IgnoreMissingLocals);
      }
      CB.CreateBr(TailBB);
      diversifyClonedBlock(CloneBB, M, ensureShadowSlot(), rng);

      BB->getTerminator()->eraseFromParent();
      IRBuilder<> B(BB);
      Value *LiveV = harvestLiveInt64(B, M, F, BB, &DT, &Pool, AllowPoolKeys, rng);
      unsigned BitShift = static_cast<unsigned>(nextRand(rng) % 16u);
      Value *Shifted =
          BitShift ? B.CreateLShr(LiveV, ConstantInt::get(I64, BitShift), "kw.bcf.ls") : LiveV;
      Value *Bit = B.CreateAnd(Shifted, ConstantInt::get(I64, 1), "kw.bcf.bit");
      Value *Cond = B.CreateICmpEQ(Bit, ConstantInt::get(I64, 0), "kw.bcf.livecond");
      B.CreateCondBr(Cond, BodyBB, CloneBB);
      ++Added;
      continue;
    }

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
          CloneI->dropPoisonGeneratingFlags();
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
          CloneI->dropPoisonGeneratingFlags();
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

    std::vector<AllocaInst *> demotedIntSlots;
    for (Instruction *Def : escapingDefs) {
      AllocaInst *Slot = DemoteRegToStack(*Def, false);
      if (Slot && Slot->getAllocatedType()->isIntegerTy()) {
        unsigned W = Slot->getAllocatedType()->getIntegerBitWidth();
        if (W >= 8 && W <= 64 && demotedIntSlots.size() < 2) {
          demotedIntSlots.push_back(Slot);
        }
      }
    }

    for (Instruction &JI : *JunkBB) {
      JI.dropPoisonGeneratingFlags();
      if (auto *BO = dyn_cast<BinaryOperator>(&JI)) {
        auto Op = BO->getOpcode();
        if (Op == Instruction::Add || Op == Instruction::Sub || Op == Instruction::Xor ||
            Op == Instruction::And || Op == Instruction::Or || Op == Instruction::Mul) {
          if (BO->getType()->isIntegerTy() && !BO->getType()->isIntegerTy(1)) {
            for (unsigned idx = 0; idx < BO->getNumOperands(); ++idx) {
              if (auto *CI = dyn_cast<ConstantInt>(BO->getOperand(idx))) {
                unsigned bw = CI->getBitWidth();
                uint64_t mask = nextRand(rng) | 1ULL;
                if (bw < 64) {
                  mask &= (1ULL << bw) - 1ULL;
                }
                APInt mutated = CI->getValue() ^ APInt(bw, mask, false);
                BO->setOperand(idx, ConstantInt::get(CI->getType(), mutated));
              }
            }
          }
        }
      }
    }

    {
      IRBuilder<> JB(JunkBB);
      Value *JA = harvestLiveInt64(JB, M, F, BB, &DT, &Pool, AllowPoolKeys, rng);
      Value *C1 = ConstantInt::get(I64, nextRand(rng) | 1ULL);
      Value *C2 = ConstantInt::get(I64, nextRand(rng) | 1ULL);
      Value *Acc = JB.CreateSub(
          JB.CreateAdd(JB.CreateXor(JA, C1, "kw.junk.x1"),
                       JB.CreateMul(JA, ConstantInt::get(I64, (nextRand(rng) | 1ULL)), "kw.junk.m"),
                       "kw.junk.a1"),
          C2, "kw.junk.sub");
      uint64_t FoldMul = nextRand(rng) | 1ULL;
      for (Value *JV : junkOutputs) {
        Value *Ext = JV->getType()->getIntegerBitWidth() < 64
                         ? JB.CreateZExt(JV, I64, "kw.junk.zext")
                         : JV;
        Acc = JB.CreateXor(JB.CreateMul(Acc, ConstantInt::get(I64, FoldMul), "kw.junk.fm"), Ext,
                           "kw.junk.fold");
      }
      Value *SinkVal = insertOpaqueBarrier(JB, M, Acc, "kw.junk.sink");
      JB.CreateStore(SinkVal, ensureShadowSlot(), true);
      for (AllocaInst *DSlot : demotedIntSlots) {
        Type *STy = DSlot->getAllocatedType();
        Value *FakeVal = (STy == I64) ? SinkVal : JB.CreateTrunc(SinkVal, STy, "kw.junk.dt");
        JB.CreateStore(FakeVal, DSlot);
      }
      JB.CreateBr(TailBB);
    }

    BB->getTerminator()->eraseFromParent();
    IRBuilder<> B(BB);
    Value *AlwaysTrue = emitBijectionOpaqueTrue(B, M, F, BB, &DT, &Pool, AllowPoolKeys, rng);

    if ((nextRand(rng) & 1ULL) == 0) {
      B.CreateCondBr(AlwaysTrue, BodyBB, JunkBB);
    } else {
      Value *AlwaysFalse = B.CreateNot(AlwaysTrue, "kw.op.false");
      B.CreateCondBr(AlwaysFalse, JunkBB, BodyBB);
    }
    ++Added;
  }

  return Added;
}

}
