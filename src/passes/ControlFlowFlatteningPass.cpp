#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/ADT/DenseMap.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/Transforms/Utils/Local.h"

#include <vector>

using namespace llvm;

namespace kiwi_llvm {

bool runControlFlowFlattening(Function &F, Module &M, GlobalVariable *OpaqueSeedGV,
                              std::mt19937_64 &rng) {
  if (F.size() <= 2) return false;

  for (BasicBlock &BB : F) {
    if (BB.isEHPad() || BB.hasAddressTaken()) return false;
    Instruction *Term = BB.getTerminator();
    if (!Term) return false;
    if (!isa<BranchInst>(Term) && !isa<SwitchInst>(Term) && !isa<ReturnInst>(Term) &&
        !isa<UnreachableInst>(Term)) {
      return false;
    }
  }

  BasicBlock *Entry = &F.getEntryBlock();

  Instruction *LastAlloca = nullptr;
  for (Instruction &I : *Entry) {
    if (isa<AllocaInst>(&I)) {
      LastAlloca = &I;
    }
  }
  Instruction *EntrySplit =
      LastAlloca ? LastAlloca->getNextNode() : getFirstNonPHIOrDbgOrLifetimeInst(Entry);
  if (EntrySplit && EntrySplit != Entry->getTerminator()) {
    Entry->splitBasicBlock(EntrySplit, "kw.cff.entrybody");
  }

  Instruction *EntryTermCheck = Entry->getTerminator();
  if (!isa<BranchInst>(EntryTermCheck) && !isa<SwitchInst>(EntryTermCheck)) return false;

  std::vector<PHINode *> phis;
  for (BasicBlock &BB : F) {
    for (Instruction &I : BB) {
      if (auto *PN = dyn_cast<PHINode>(&I)) {
        if (PN->getType()->isTokenTy()) return false;
        phis.push_back(PN);
      }
    }
  }
  for (PHINode *PN : phis) {
    DemotePHIToStack(PN);
  }

  std::vector<Instruction *> crossBlockRegs;
  for (BasicBlock &BB : F) {
    if (&BB == Entry) continue;
    for (Instruction &I : BB) {
      if (I.isTerminator() || I.getType()->isVoidTy() || isa<AllocaInst>(&I) ||
          I.getType()->isTokenTy()) {
        continue;
      }
      bool escapes = false;
      for (User *U : I.users()) {
        if (auto *UI = dyn_cast<Instruction>(U)) {
          if (UI->getParent() != &BB) {
            escapes = true;
            break;
          }
        }
      }
      if (escapes) {
        crossBlockRegs.push_back(&I);
      }
    }
  }
  for (Instruction *Reg : crossBlockRegs) {
    DemoteRegToStack(*Reg, /*VolatileLoads=*/false);
  }

  std::vector<BasicBlock *> origBBs;
  for (BasicBlock &BB : F) {
    if (&BB == Entry) continue;
    origBBs.push_back(&BB);
  }
  if (origBBs.size() < 2) return false;

  DenseMap<BasicBlock *, uint32_t> stateMap;
  stateMap.reserve(static_cast<unsigned>(origBBs.size()));

  auto isFlattenedTarget = [&](BasicBlock *Target) -> bool {
    for (BasicBlock *B : origBBs) {
      if (B == Target) return true;
    }
    return false;
  };

  Instruction *EntryTerm = Entry->getTerminator();
  for (unsigned s = 0; s < EntryTerm->getNumSuccessors(); ++s) {
    if (!isFlattenedTarget(EntryTerm->getSuccessor(s))) return false;
  }
  for (BasicBlock *BB : origBBs) {
    Instruction *Term = BB->getTerminator();
    if (isa<BranchInst>(Term) || isa<SwitchInst>(Term)) {
      for (unsigned s = 0; s < Term->getNumSuccessors(); ++s) {
        if (!isFlattenedTarget(Term->getSuccessor(s))) return false;
      }
    }
  }

  std::vector<uint32_t> stateIds;
  stateIds.reserve(origBBs.size());
  for (size_t i = 0; i < origBBs.size(); ++i) {
    uint32_t cand = 0;
    bool unique = false;
    while (!unique) {
      cand = static_cast<uint32_t>(nextRand(rng) | 1u);
      unique = (cand != 0);
      for (uint32_t existing : stateIds) {
        if (existing == cand) {
          unique = false;
          break;
        }
      }
    }
    stateIds.push_back(cand);
    stateMap[origBBs[i]] = cand;
  }

  LLVMContext &Ctx = F.getContext();
  IntegerType *I32 = Type::getInt32Ty(Ctx);
  IntegerType *I64 = Type::getInt64Ty(Ctx);

  const unsigned DispatchRot = 1u + static_cast<unsigned>(nextRand(rng) % 31u);
  const uint32_t DispatchMaskConst = static_cast<uint32_t>(nextRand(rng) | 1u);

  IRBuilder<> EntryB(Entry, Entry->getFirstInsertionPt());
  AllocaInst *StateVar = EntryB.CreateAlloca(I32, nullptr, "kw.cff.state");
  AllocaInst *KeyVar = EntryB.CreateAlloca(I32, nullptr, "kw.cff.key");

  BasicBlock *LoopEntry = BasicBlock::Create(Ctx, "kw.cff.dispatch", &F, origBBs.front());
  BasicBlock *LoopEnd = BasicBlock::Create(Ctx, "kw.cff.latch", &F);
  BasicBlock *DefaultBB = BasicBlock::Create(Ctx, "kw.cff.default", &F);
  BranchInst::Create(LoopEntry, DefaultBB);
  BranchInst::Create(LoopEntry, LoopEnd);

  auto emitEncryptedStateStore = [&](IRBuilder<> &B, Value *TargetId, Value *ActiveKey) {
    Value *Mask = B.CreateXor(createRotl32(B, ActiveKey, DispatchRot),
                              ConstantInt::get(I32, DispatchMaskConst), "kw.cff.mask");
    Value *Xored = B.CreateXor(TargetId, Mask, "kw.cff.sx");
    Value *EncState = B.CreateAdd(Xored, ActiveKey, "kw.cff.enc");
    B.CreateStore(EncState, StateVar, /*isVolatile=*/true);
  };

  auto rewriteTerminator = [&](BasicBlock *BB, Instruction *Term, Value *ActiveKey,
                               BasicBlock *NextLoopBB) {
    if (auto *Br = dyn_cast<BranchInst>(Term)) {
      IRBuilder<> B(Br);
      Value *TargetId = nullptr;
      if (Br->isUnconditional()) {
        TargetId = ConstantInt::get(I32, stateMap[Br->getSuccessor(0)]);
      } else {
        TargetId = B.CreateSelect(Br->getCondition(),
                                  ConstantInt::get(I32, stateMap[Br->getSuccessor(0)]),
                                  ConstantInt::get(I32, stateMap[Br->getSuccessor(1)]),
                                  "kw.cff.bsel");
      }
      emitEncryptedStateStore(B, TargetId, ActiveKey);
      Br->eraseFromParent();
      BranchInst::Create(NextLoopBB, BB);
    } else if (auto *SwInst = dyn_cast<SwitchInst>(Term)) {
      if (SwInst->getNumCases() <= 64) {
        IRBuilder<> B(SwInst);
        Value *Cond = SwInst->getCondition();
        Value *TargetId = ConstantInt::get(I32, stateMap[SwInst->getDefaultDest()]);
        for (auto Case : SwInst->cases()) {
          Value *Eq = B.CreateICmpEQ(Cond, Case.getCaseValue(), "kw.cff.sweq");
          Value *CaseState = ConstantInt::get(I32, stateMap[Case.getCaseSuccessor()]);
          TargetId = B.CreateSelect(Eq, CaseState, TargetId, "kw.cff.swsel");
        }
        emitEncryptedStateStore(B, TargetId, ActiveKey);
        SwInst->eraseFromParent();
        BranchInst::Create(NextLoopBB, BB);
      } else {
        DenseMap<BasicBlock *, BasicBlock *> trampolines;
        auto getTrampoline = [&](BasicBlock *Dest) -> BasicBlock * {
          auto It = trampolines.find(Dest);
          if (It != trampolines.end()) return It->second;
          BasicBlock *Tramp = BasicBlock::Create(Ctx, "kw.cff.tramp", &F, LoopEnd);
          IRBuilder<> TB(Tramp);
          LoadInst *TrampKey = TB.CreateLoad(I32, KeyVar, /*isVolatile=*/true, "kw.cff.tkey");
          emitEncryptedStateStore(TB, ConstantInt::get(I32, stateMap[Dest]), TrampKey);
          TB.CreateBr(NextLoopBB);
          trampolines[Dest] = Tramp;
          return Tramp;
        };
        SwInst->setDefaultDest(getTrampoline(SwInst->getDefaultDest()));
        for (auto Case : SwInst->cases()) {
          Case.setSuccessor(getTrampoline(Case.getCaseSuccessor()));
        }
      }
    }
  };

  {
    IRBuilder<> InitB(EntryTerm);
    LoadInst *Seed64 = InitB.CreateLoad(I64, OpaqueSeedGV, /*isVolatile=*/true, "kw.cff.seed");
    Value *SeedBar = insertOpaqueBarrier(InitB, M, Seed64, "kw.cff.sbar");
    Value *Seed32 = InitB.CreateTrunc(SeedBar, I32, "kw.cff.s32");
    uint32_t EntrySalt = static_cast<uint32_t>(nextRand(rng) | 1u);
    Value *InitKey = InitB.CreateXor(Seed32, ConstantInt::get(I32, EntrySalt), "kw.cff.ikey");
    InitB.CreateStore(InitKey, KeyVar, /*isVolatile=*/true);
    rewriteTerminator(Entry, EntryTerm, InitKey, LoopEntry);
  }

  IRBuilder<> DispB(LoopEntry);
  LoadInst *EncState = DispB.CreateLoad(I32, StateVar, /*isVolatile=*/true, "kw.cff.enc");
  LoadInst *CurKey = DispB.CreateLoad(I32, KeyVar, /*isVolatile=*/true, "kw.cff.key");
  Value *DecMask = DispB.CreateXor(createRotl32(DispB, CurKey, DispatchRot),
                                   ConstantInt::get(I32, DispatchMaskConst), "kw.cff.dmask");
  Value *Unadded = DispB.CreateSub(EncState, CurKey, "kw.cff.unadd");
  Value *DecState = DispB.CreateXor(Unadded, DecMask, "kw.cff.dec");
  SwitchInst *Sw = DispB.CreateSwitch(DecState, DefaultBB, static_cast<unsigned>(origBBs.size()));

  for (size_t i = 0; i < origBBs.size(); ++i) {
    BasicBlock *BB = origBBs[i];
    BB->moveBefore(LoopEnd);
    Sw->addCase(ConstantInt::get(I32, stateIds[i]), BB);

    Instruction *Term = BB->getTerminator();
    if (isa<BranchInst>(Term) || isa<SwitchInst>(Term)) {
      IRBuilder<> KB(Term);
      uint32_t BlockAddSalt = static_cast<uint32_t>(nextRand(rng) | 1u);
      unsigned BlockRot = 1u + static_cast<unsigned>(nextRand(rng) % 31u);
      uint32_t BlockXorSalt = static_cast<uint32_t>(nextRand(rng) | 1u);

      LoadInst *PrevKey = KB.CreateLoad(I32, KeyVar, /*isVolatile=*/true, "kw.cff.pkey");
      Value *KAdd = KB.CreateAdd(PrevKey, ConstantInt::get(I32, BlockAddSalt), "kw.cff.kadd");
      Value *KRot = createRotl32(KB, KAdd, BlockRot);
      Value *NextKey = KB.CreateXor(KRot, ConstantInt::get(I32, BlockXorSalt), "kw.cff.nkey");
      KB.CreateStore(NextKey, KeyVar, /*isVolatile=*/true);

      rewriteTerminator(BB, Term, NextKey, LoopEnd);
    }
  }

  return true;
}

} // namespace kiwi_llvm
