#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/Support/Alignment.h"
#include "llvm/Transforms/Utils/Local.h"

#include <algorithm>
#include <vector>

using namespace llvm;

namespace kiwi_llvm {

namespace {

static uint32_t modInv32(uint32_t oddVal) {
  return static_cast<uint32_t>(modInv64(oddVal));
}

static void encodeSpillAlloca(AllocaInst *Slot, Module &M, RuntimeKeyPool &Pool,
                              bool AllowPoolKeys, std::mt19937_64 &rng) {
  Type *Ty = Slot->getAllocatedType();
  if (!Ty->isIntegerTy()) return;
  unsigned Bits = Ty->getIntegerBitWidth();
  if (Bits != 8 && Bits != 16 && Bits != 32 && Bits != 64) return;

  SmallVector<LoadInst *, 16> Loads;
  SmallVector<StoreInst *, 16> Stores;
  for (User *U : Slot->users()) {
    if (auto *LI = dyn_cast<LoadInst>(U)) {
      if (LI->getPointerOperand() != Slot || LI->getType() != Ty) return;
      Loads.push_back(LI);
    } else if (auto *SI = dyn_cast<StoreInst>(U)) {
      if (SI->getPointerOperand() != Slot || SI->getValueOperand()->getType() != Ty) return;
      Stores.push_back(SI);
    } else {
      return;
    }
  }
  if (Loads.empty() || Stores.empty()) return;

  uint64_t Mask = (Bits == 64) ? ~0ULL : ((1ULL << Bits) - 1ULL);
  uint64_t Salt = (nextRand(rng) | 1ULL) & Mask;
  unsigned PoolSlot = static_cast<unsigned>(nextRand(rng) % RuntimeKeyPool::kNumSlots);

  auto buildKey = [&](IRBuilder<> &B) -> Value * {
    if (AllowPoolKeys) {
      Value *K64 = loadKeyPoolSlot(B, M, Pool, PoolSlot, "kw.sp.k");
      Value *KT = (Bits == 64) ? K64 : B.CreateTrunc(K64, Ty, "kw.sp.kt");
      return B.CreateXor(KT, ConstantInt::get(Ty, Salt), "kw.sp.key");
    }
    return insertOpaqueBarrier(B, M, ConstantInt::get(Ty, Salt), "kw.sp.key");
  };

  for (StoreInst *SI : Stores) {
    IRBuilder<> B(SI);
    Value *Key = buildKey(B);
    Value *Enc = B.CreateXor(SI->getValueOperand(), Key, "kw.sp.enc");
    SI->setOperand(0, Enc);
  }

  for (LoadInst *LI : Loads) {
    Instruction *NextI = LI->getNextNode();
    if (!NextI) continue;
    IRBuilder<> B(NextI);
    Value *Key = buildKey(B);
    Value *Dec = B.CreateXor(LI, Key, "kw.sp.dec");
    LI->replaceAllUsesWith(Dec);
    cast<Instruction>(Dec)->setOperand(0, LI);
  }
}

}

bool runControlFlowFlattening(Function &F, Module &M, RuntimeKeyPool &Pool, bool AllowPoolKeys,
                              unsigned decoyStates, std::mt19937_64 &rng) {
  if (F.size() <= 1) return false;

  BasicBlock *Entry = &F.getEntryBlock();

  for (BasicBlock &BB : F) {
    if (BB.isEHPad() || BB.hasAddressTaken()) return false;
    Instruction *Term = BB.getTerminator();
    if (!Term) return false;
    if (!isa<BranchInst>(Term) && !isa<SwitchInst>(Term) && !isa<ReturnInst>(Term) &&
        !isa<UnreachableInst>(Term)) {
      return false;
    }
    for (unsigned s = 0; s < Term->getNumSuccessors(); ++s) {
      if (Term->getSuccessor(s) == Entry) return false;
    }
    for (Instruction &I : BB) {
      if (auto *PN = dyn_cast<PHINode>(&I)) {
        if (PN->getType()->isTokenTy()) return false;
      }
    }
  }

  Instruction *LastAlloca = nullptr;
  for (Instruction &I : *Entry) {
    if (isa<AllocaInst>(&I)) {
      LastAlloca = &I;
    }
  }
  Instruction *EntrySplit =
      LastAlloca ? LastAlloca->getNextNode() : getFirstNonPHIOrDbgOrLifetimeInst(Entry);
  bool WillSplitEntry = (EntrySplit && EntrySplit != Entry->getTerminator());

  Instruction *OrigEntryTerm = Entry->getTerminator();
  if (!WillSplitEntry && !isa<BranchInst>(OrigEntryTerm) && !isa<SwitchInst>(OrigEntryTerm)) {
    return false;
  }

  size_t PlannedNonEntryCount = (F.size() - 1) + (WillSplitEntry ? 1 : 0);
  if (PlannedNonEntryCount < 2) return false;

  if (WillSplitEntry) {
    Entry->splitBasicBlock(EntrySplit, "kw.cff.entrybody");
  }

  std::vector<AllocaInst *> demotedAllocas;

  std::vector<PHINode *> phis;
  for (BasicBlock &BB : F) {
    for (Instruction &I : BB) {
      if (auto *PN = dyn_cast<PHINode>(&I)) {
        phis.push_back(PN);
      }
    }
  }
  for (PHINode *PN : phis) {
    if (AllocaInst *A = DemotePHIToStack(PN)) {
      demotedAllocas.push_back(A);
    }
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
    if (AllocaInst *A = DemoteRegToStack(*Reg, false)) {
      demotedAllocas.push_back(A);
    }
  }

  std::vector<AllocaInst *> decodableIntSpills;
  for (AllocaInst *A : demotedAllocas) {
    if (A->getAllocatedType()->isIntegerTy()) {
      unsigned W = A->getAllocatedType()->getIntegerBitWidth();
      if (W == 8 || W == 16 || W == 32 || W == 64) {
        encodeSpillAlloca(A, M, Pool, AllowPoolKeys, rng);
        decodableIntSpills.push_back(A);
      }
    }
  }

  std::vector<BasicBlock *> origBBs;
  for (BasicBlock &BB : F) {
    if (&BB == Entry) continue;
    origBBs.push_back(&BB);
  }

  LLVMContext &Ctx = F.getContext();
  IntegerType *I32 = Type::getInt32Ty(Ctx);
  IntegerType *I64 = Type::getInt64Ty(Ctx);

  ArrayType *ShadowArrTy = ArrayType::get(I64, 4);
  IRBuilder<> EntryB(Entry, Entry->getFirstInsertionPt());
  AllocaInst *StateVar = EntryB.CreateAlloca(I32, nullptr, "kw.cff.state");
  AllocaInst *PathAcc = EntryB.CreateAlloca(I64, nullptr, "kw.cff.pacc");
  AllocaInst *ShadowSlot = EntryB.CreateAlloca(ShadowArrTy, nullptr, "kw.cff.shadow");
  ShadowSlot->setAlignment(Align(16));

  std::vector<BasicBlock *> decoyBBs;
  decoyBBs.reserve(decoyStates);
  for (unsigned d = 0; d < decoyStates; ++d) {
    decoyBBs.push_back(BasicBlock::Create(Ctx, "kw.cff.decoy", &F));
  }

  std::vector<BasicBlock *> allBlocks;
  allBlocks.reserve(origBBs.size() + decoyBBs.size());
  for (BasicBlock *BB : origBBs) allBlocks.push_back(BB);
  for (BasicBlock *DBB : decoyBBs) allBlocks.push_back(DBB);

  const uint32_t TotalSlots = static_cast<uint32_t>(allBlocks.size());
  std::vector<uint32_t> slotOrder(TotalSlots);
  for (uint32_t i = 0; i < TotalSlots; ++i) slotOrder[i] = i;
  for (uint32_t i = TotalSlots - 1; i > 0; --i) {
    uint32_t j = static_cast<uint32_t>(nextRand(rng) % (i + 1));
    std::swap(slotOrder[i], slotOrder[j]);
  }

  const unsigned StatePoolSlot = static_cast<unsigned>(nextRand(rng) % RuntimeKeyPool::kNumSlots);
  const uint32_t PoolKey32 =
      AllowPoolKeys ? static_cast<uint32_t>(Pool.Values[StatePoolSlot]) : 0u;
  const uint32_t StateMul = static_cast<uint32_t>(nextRand(rng) | 1u);
  const uint32_t StateInv = modInv32(StateMul);
  const uint32_t StateOff = static_cast<uint32_t>(nextRand(rng) | 1u);

  DenseMap<BasicBlock *, uint32_t> stateIdMap;
  stateIdMap.reserve(TotalSlots);
  std::vector<BasicBlock *> blockAtSlot(TotalSlots, nullptr);

  for (uint32_t i = 0; i < TotalSlots; ++i) {
    uint32_t Slot = slotOrder[i];
    blockAtSlot[Slot] = allBlocks[i];
    uint32_t StateId = (Slot * StateMul + StateOff) ^ PoolKey32;
    stateIdMap[allBlocks[i]] = StateId;
  }

  bool UseIbrHubs = supportsBlockAddressTable(M, F) && TotalSlots >= 2;
  unsigned NumHubs = (TotalSlots >= 4) ? (2u + static_cast<unsigned>(nextRand(rng) % 2u)) : 2u;

  std::vector<BasicBlock *> Hubs;
  Hubs.reserve(NumHubs);
  BasicBlock *DefaultTrapBB = nullptr;
  if (!UseIbrHubs) {
    DefaultTrapBB = BasicBlock::Create(Ctx, "kw.cff.default", &F);
    new UnreachableInst(Ctx, DefaultTrapBB);
  }

  Value *Zero64 = ConstantInt::get(I64, 0);

  auto emitSplitXor32 = [&](IRBuilder<> &B, Value *A, Value *C, Value *IdxSeed) -> Value * {
    uint64_t SlotSalt = nextRand(rng) | 1ULL;
    uint32_t MemMask = static_cast<uint32_t>(nextRand(rng) | 1u);
    unsigned Var = static_cast<unsigned>(nextRand(rng) % 4u);
    unsigned Sh = 1u + static_cast<unsigned>(nextRand(rng) % 17u);
    Value *Seed64 =
        (IdxSeed->getType() == I64) ? IdxSeed : B.CreateZExt(IdxSeed, I64, "kw.cff.sz");
    Value *SlotMix = (Var & 1u)
                         ? B.CreateAdd(B.CreateLShr(Seed64, ConstantInt::get(I64, Sh), "kw.cff.sr"),
                                       ConstantInt::get(I64, SlotSalt), "kw.cff.sx")
                         : B.CreateXor(Seed64, ConstantInt::get(I64, SlotSalt), "kw.cff.sx");
    Value *Slot = B.CreateAnd(SlotMix, ConstantInt::get(I64, 3), "kw.cff.sl");
    Value *MPtr = B.CreateInBoundsGEP(ShadowArrTy, ShadowSlot, {Zero64, Slot}, "kw.cff.mp");
    if (Var == 0u) {
      Value *OrV = B.CreateOr(A, C, "kw.cff.xo");
      Value *Enc64 = B.CreateZExt(B.CreateXor(OrV, ConstantInt::get(I32, MemMask), "kw.cff.xm"), I64,
                                  "kw.cff.xz");
      B.CreateStore(Enc64, MPtr, true);
      Value *Rel32 = B.CreateXor(
          B.CreateTrunc(B.CreateLoad(I64, MPtr, true, "kw.cff.xl"), I32, "kw.cff.xt"),
          ConstantInt::get(I32, MemMask), "kw.cff.xd");
      return B.CreateSub(Rel32, B.CreateAnd(A, C, "kw.cff.xa"), "kw.cff.xr");
    } else if (Var == 1u) {
      Value *SumV = B.CreateAdd(A, C, "kw.cff.xs");
      Value *Enc64 = B.CreateZExt(B.CreateAdd(SumV, ConstantInt::get(I32, MemMask), "kw.cff.xm"), I64,
                                  "kw.cff.xz");
      B.CreateStore(Enc64, MPtr, true);
      Value *Rel32 = B.CreateSub(
          B.CreateTrunc(B.CreateLoad(I64, MPtr, true, "kw.cff.xl"), I32, "kw.cff.xt"),
          ConstantInt::get(I32, MemMask), "kw.cff.xd");
      Value *And2 = B.CreateShl(B.CreateAnd(A, C, "kw.cff.xa"), ConstantInt::get(I32, 1), "kw.cff.x2");
      return B.CreateSub(Rel32, And2, "kw.cff.xr");
    } else if (Var == 2u) {
      Value *Part1 = B.CreateAnd(A, B.CreateNot(C, "kw.cff.nc"), "kw.cff.p1");
      Value *Enc64 = B.CreateZExt(B.CreateXor(Part1, ConstantInt::get(I32, MemMask), "kw.cff.xm"), I64,
                                  "kw.cff.xz");
      B.CreateStore(Enc64, MPtr, true);
      Value *Rel32 = B.CreateXor(
          B.CreateTrunc(B.CreateLoad(I64, MPtr, true, "kw.cff.xl"), I32, "kw.cff.xt"),
          ConstantInt::get(I32, MemMask), "kw.cff.xd");
      Value *Part2 = B.CreateAnd(B.CreateNot(A, "kw.cff.na"), C, "kw.cff.p2");
      return B.CreateOr(Rel32, Part2, "kw.cff.xr");
    } else {
      Value *Part1 = B.CreateAnd(B.CreateNot(A, "kw.cff.na"), C, "kw.cff.p1");
      Value *Enc64 = B.CreateZExt(B.CreateSub(Part1, ConstantInt::get(I32, MemMask), "kw.cff.xm"), I64,
                                  "kw.cff.xz");
      B.CreateStore(Enc64, MPtr, true);
      Value *Rel32 = B.CreateAdd(
          B.CreateTrunc(B.CreateLoad(I64, MPtr, true, "kw.cff.xl"), I32, "kw.cff.xt"),
          ConstantInt::get(I32, MemMask), "kw.cff.xd");
      Value *Part2 = B.CreateAnd(A, B.CreateNot(C, "kw.cff.nc"), "kw.cff.p2");
      return B.CreateAdd(Rel32, Part2, "kw.cff.xr");
    }
  };

  for (unsigned h = 0; h < NumHubs; ++h) {
    BasicBlock *Hub = BasicBlock::Create(Ctx, "kw.cff.dispatch", &F, origBBs.front());
    Hubs.push_back(Hub);

    IRBuilder<> DB(Hub);
    LoadInst *RawState = DB.CreateLoad(I32, StateVar, true, "kw.cff.cur");
    Value *CurMasked = insertOpaqueBarrier(DB, M, RawState, "kw.cff.cbar");
    LoadInst *CurPath = DB.CreateLoad(I64, PathAcc, true, "kw.cff.pcur");
    Value *CurPath32 = DB.CreateTrunc(CurPath, I32, "kw.cff.p32");
    Value *CurState = emitSplitXor32(DB, CurMasked, CurPath32, CurPath);

    Value *Unmasked = CurState;
    Value *PoolK32 = nullptr;
    if (AllowPoolKeys) {
      Value *K64 = loadKeyPoolSlot(DB, M, Pool, StatePoolSlot, "kw.cff.kp");
      PoolK32 = DB.CreateTrunc(K64, I32, "kw.cff.k32");
      Unmasked = DB.CreateXor(CurState, PoolK32, "kw.cff.um");
    }

    Value *SlotIdx = DB.CreateMul(DB.CreateSub(Unmasked, ConstantInt::get(I32, StateOff),
                                               "kw.cff.sub"),
                                  ConstantInt::get(I32, StateInv), "kw.cff.slot");

    if (UseIbrHubs) {
      uint32_t Pow2Slots = 1u;
      while (Pow2Slots < TotalSlots) {
        Pow2Slots <<= 1u;
      }
      uint32_t Pow2Mask = Pow2Slots - 1u;
      uint32_t HubPermP = static_cast<uint32_t>(nextRand(rng) | 1u);
      uint32_t HubPermOff = static_cast<uint32_t>(nextRand(rng) & Pow2Mask);
      uint32_t HubSalt32 = static_cast<uint32_t>(nextRand(rng) | 1u);
      uint32_t HubMask32 = PoolKey32 + HubSalt32;

      Type *I8 = Type::getInt8Ty(Ctx);
      BasicBlock *AnchorBB = origBBs[0];
      Constant *AnchorAddr = BlockAddress::get(&F, AnchorBB);
      Constant *AnchorInt64 = ConstantExpr::getPtrToInt(AnchorAddr, I64);
      BasicBlock *PadFallback = decoyBBs.empty() ? origBBs[0] : decoyBBs[0];

      std::vector<Constant *> TableElems(Pow2Slots, nullptr);
      for (uint32_t s = 0; s < Pow2Slots; ++s) {
        uint32_t PermPos = ((s * HubPermP) + HubPermOff) & Pow2Mask;
        BasicBlock *TargetBB = (s < TotalSlots) ? blockAtSlot[s] : PadFallback;
        Constant *DstInt64 = ConstantExpr::getPtrToInt(BlockAddress::get(&F, TargetBB), I64);
        Constant *Diff32 = ConstantExpr::getTrunc(ConstantExpr::getSub(DstInt64, AnchorInt64), I32);
        TableElems[PermPos] = ConstantExpr::getAdd(Diff32, ConstantInt::get(I32, HubMask32));
      }

      ArrayType *ArrTy = ArrayType::get(I32, Pow2Slots);
      std::string TblName =
          "kw.cff.hub." + toHex64(fnv1a64(F.getName()) ^ nextRand(rng) ^ h);
      auto *TableGV = new GlobalVariable(M, ArrTy, true, GlobalValue::InternalLinkage,
                                         ConstantArray::get(ArrTy, TableElems), TblName);
      TableGV->setAlignment(Align(4));

      Value *PermIdx = DB.CreateAnd(
          DB.CreateAdd(DB.CreateMul(SlotIdx, ConstantInt::get(I32, HubPermP), "kw.cff.pm"),
                       ConstantInt::get(I32, HubPermOff), "kw.cff.po"),
          ConstantInt::get(I32, Pow2Mask), "kw.cff.pi");
      Value *Idx64 = DB.CreateZExt(PermIdx, I64, "kw.cff.i64");
      Value *SlotPtr = DB.CreateInBoundsGEP(ArrTy, TableGV, {Zero64, Idx64}, "kw.cff.tp");
      LoadInst *EncOff32 = DB.CreateLoad(I32, SlotPtr, "kw.cff.eoff");
      Value *HubUnmask32 = ConstantInt::get(I32, HubSalt32);
      if (AllowPoolKeys && PoolK32) {
        HubUnmask32 = DB.CreateAdd(PoolK32, HubUnmask32, "kw.cff.hkm");
      } else {
        HubUnmask32 = insertOpaqueBarrier(DB, M, HubUnmask32, "kw.cff.hkb");
      }
      Value *Off32 = DB.CreateSub(EncOff32, HubUnmask32, "kw.cff.off32");
      Value *Off64 = DB.CreateSExt(Off32, I64, "kw.cff.off64");
      Value *AnchorBar = insertOpaqueBarrier(DB, M, AnchorAddr, "kw.cff.anc");
      Value *TargetAddr = DB.CreateGEP(I8, AnchorBar, Off64, "kw.cff.dst");
      IndirectBrInst *IBR = DB.CreateIndirectBr(TargetAddr, TotalSlots);
      for (uint32_t s = 0; s < TotalSlots; ++s) {
        IBR->addDestination(blockAtSlot[s]);
      }
    } else {
      SwitchInst *Sw = DB.CreateSwitch(SlotIdx, DefaultTrapBB, TotalSlots);
      for (uint32_t s = 0; s < TotalSlots; ++s) {
        Sw->addCase(ConstantInt::get(I32, s), blockAtSlot[s]);
      }
    }
  }

  auto stepPathAndMask = [&](IRBuilder<> &B, Value *NextRaw) -> Value * {
    LoadInst *OldP = B.CreateLoad(I64, PathAcc, true, "kw.cff.op");
    uint64_t PSalt = nextRand(rng) | 1ULL;
    uint64_t PMul = nextRand(rng) | 1ULL;
    unsigned PRot = 7u + static_cast<unsigned>(nextRand(rng) % 45u);
    Value *NewP = emitSBoxArxStep64(B, M, OldP, ConstantInt::get(I64, PSalt), Pool, PMul, PRot,
                                    "kw.cff.np");
    B.CreateStore(NewP, PathAcc, true);
    Value *NewP32 = B.CreateTrunc(NewP, I32, "kw.cff.np32");
    return emitSplitXor32(B, NextRaw, NewP32, NewP);
  };

  auto loadUnmaskedCur = [&](IRBuilder<> &B) -> Value * {
    LoadInst *RawCur = B.CreateLoad(I32, StateVar, true, "kw.cff.cs");
    Value *CurM = insertOpaqueBarrier(B, M, RawCur, "kw.cff.cb");
    LoadInst *OldP = B.CreateLoad(I64, PathAcc, true, "kw.cff.cp");
    Value *OldP32 = B.CreateTrunc(OldP, I32, "kw.cff.cp32");
    return B.CreateXor(CurM, OldP32, "kw.cff.cu");
  };

  auto emitDiffUncond = [&](IRBuilder<> &B, uint32_t CurId, uint32_t NextId) {
    Value *Cur = loadUnmaskedCur(B);
    uint32_t OddM = static_cast<uint32_t>((nextRand(rng) | 1ULL));
    uint32_t XorC = static_cast<uint32_t>(nextRand(rng) | 1ULL);
    unsigned Form = static_cast<unsigned>(nextRand(rng) % 4u);
    Value *NextV = nullptr;
    if (Form == 0u) {
      uint32_t AddC = (NextId ^ XorC) - (CurId * OddM);
      Value *MulV = B.CreateMul(Cur, ConstantInt::get(I32, OddM), "kw.cff.dm");
      Value *AddV = B.CreateAdd(MulV, ConstantInt::get(I32, AddC), "kw.cff.da");
      NextV = B.CreateXor(AddV, ConstantInt::get(I32, XorC), "kw.cff.dn");
    } else if (Form == 1u) {
      uint32_t AddC = NextId - ((CurId ^ XorC) * OddM);
      Value *Xed = B.CreateXor(Cur, ConstantInt::get(I32, XorC), "kw.cff.dx");
      Value *MulV = B.CreateMul(Xed, ConstantInt::get(I32, OddM), "kw.cff.dm");
      NextV = B.CreateAdd(MulV, ConstantInt::get(I32, AddC), "kw.cff.dn");
    } else if (Form == 2u) {
      uint32_t SubC = (CurId * OddM) - (NextId ^ XorC);
      Value *MulV = B.CreateMul(Cur, ConstantInt::get(I32, OddM), "kw.cff.dm");
      Value *SubV = B.CreateSub(MulV, ConstantInt::get(I32, SubC), "kw.cff.ds");
      NextV = B.CreateXor(SubV, ConstantInt::get(I32, XorC), "kw.cff.dn");
    } else {
      uint32_t X2 = static_cast<uint32_t>(nextRand(rng) | 1ULL);
      uint32_t AddC = (NextId ^ X2) - ((CurId ^ XorC) * OddM);
      Value *X1 = B.CreateXor(Cur, ConstantInt::get(I32, XorC), "kw.cff.dx");
      Value *MulV = B.CreateMul(X1, ConstantInt::get(I32, OddM), "kw.cff.dm");
      Value *AddV = B.CreateAdd(MulV, ConstantInt::get(I32, AddC), "kw.cff.da");
      NextV = B.CreateXor(AddV, ConstantInt::get(I32, X2), "kw.cff.dn");
    }
    B.CreateStore(stepPathAndMask(B, NextV), StateVar, true);
  };

  auto emitDiffCond = [&](IRBuilder<> &B, Value *Cond, uint32_t CurId, uint32_t TrueId,
                          uint32_t FalseId) {
    Value *Cur = loadUnmaskedCur(B);
    uint32_t OddM = static_cast<uint32_t>((nextRand(rng) | 1ULL));
    uint32_t XorC = static_cast<uint32_t>(nextRand(rng) | 1ULL);
    uint32_t DJ = (TrueId ^ XorC) - (CurId * OddM);
    uint32_t DK = (FalseId ^ XorC) - (CurId * OddM);

    Value *Mask = B.CreateSExt(Cond, I32, "kw.cff.bm");
    Value *Delta = B.CreateXor(
        ConstantInt::get(I32, DK),
        B.CreateAnd(Mask, ConstantInt::get(I32, DJ ^ DK), "kw.cff.ba"), "kw.cff.bd");
    Value *MulV = B.CreateMul(Cur, ConstantInt::get(I32, OddM), "kw.cff.dm");
    Value *NextV = B.CreateXor(B.CreateAdd(MulV, Delta, "kw.cff.da"),
                               ConstantInt::get(I32, XorC), "kw.cff.dn");
    B.CreateStore(stepPathAndMask(B, NextV), StateVar, true);
  };

  auto emitEntryStateInit = [&](IRBuilder<> &B, Value *TargetState) {
    Value *P0 = emitArgEntangledSeed64(B, M, F, Pool, AllowPoolKeys, rng, "kw.cff.p0");
    B.CreateStore(P0, PathAcc, true);
    Value *P0_32 = B.CreateTrunc(P0, I32, "kw.cff.p032");
    Value *PathMasked = B.CreateXor(TargetState, P0_32, "kw.cff.pm");
    if (AllowPoolKeys) {
      unsigned ESlot = static_cast<unsigned>(nextRand(rng) % RuntimeKeyPool::kNumSlots);
      uint32_t EK = static_cast<uint32_t>(Pool.Values[ESlot]);
      Value *K32 = B.CreateTrunc(loadKeyPoolSlot(B, M, Pool, ESlot, "kw.cff.ek"), I32, "kw.cff.ek32");
      Value *Blinded = B.CreateXor(B.CreateXor(PathMasked, ConstantInt::get(I32, EK), "kw.cff.es"),
                                   K32, "kw.cff.ev");
      B.CreateStore(Blinded, StateVar, true);
    } else {
      B.CreateStore(insertOpaqueBarrier(B, M, PathMasked, "kw.cff.ev"), StateVar, true);
    }
  };

  Instruction *EntryTerm = Entry->getTerminator();
  {
    IRBuilder<> InitB(EntryTerm);
    Value *Shadow0 = InitB.CreateInBoundsGEP(ShadowArrTy, ShadowSlot, {Zero64, Zero64}, "kw.cff.s0");
    InitB.CreateStore(ConstantInt::get(I64, 0), Shadow0);
    if (auto *Br = dyn_cast<BranchInst>(EntryTerm)) {
      Value *InitId = nullptr;
      if (Br->isUnconditional()) {
        InitId = ConstantInt::get(I32, stateIdMap[Br->getSuccessor(0)]);
      } else {
        uint32_t Id0 = stateIdMap[Br->getSuccessor(0)];
        uint32_t Id1 = stateIdMap[Br->getSuccessor(1)];
        Value *M32 = InitB.CreateSExt(Br->getCondition(), I32, "kw.cff.em");
        InitId = InitB.CreateXor(
            ConstantInt::get(I32, Id1),
            InitB.CreateAnd(M32, ConstantInt::get(I32, Id0 ^ Id1), "kw.cff.ea"), "kw.cff.ei");
      }
      emitEntryStateInit(InitB, InitId);
      Br->eraseFromParent();
      BranchInst::Create(Hubs[0], Entry);
    } else if (auto *Sw = dyn_cast<SwitchInst>(EntryTerm)) {
      Value *Cond = Sw->getCondition();
      Value *CurIdV = ConstantInt::get(I32, stateIdMap[Sw->getDefaultDest()]);
      for (auto Case : Sw->cases()) {
        Value *Eq = InitB.CreateICmpEQ(Cond, Case.getCaseValue(), "kw.cff.esw");
        Value *M32 = InitB.CreateSExt(Eq, I32, "kw.cff.eswm");
        Value *CId = ConstantInt::get(I32, stateIdMap[Case.getCaseSuccessor()]);
        CurIdV = InitB.CreateXor(
            CurIdV, InitB.CreateAnd(M32, InitB.CreateXor(CurIdV, CId, "kw.cff.eswx"), "kw.cff.eswa"),
            "kw.cff.esws");
      }
      emitEntryStateInit(InitB, CurIdV);
      Sw->eraseFromParent();
      BranchInst::Create(Hubs[0], Entry);
    }
  }

  std::vector<BasicBlock *> wireableRealBlocks;

  for (BasicBlock *BB : origBBs) {
    uint32_t CurId = stateIdMap[BB];
    BasicBlock *TargetHub = Hubs[nextRand(rng) % NumHubs];
    Instruction *Term = BB->getTerminator();

    if (auto *Br = dyn_cast<BranchInst>(Term)) {
      IRBuilder<> B(Br);
      if (Br->isUnconditional()) {
        emitDiffUncond(B, CurId, stateIdMap[Br->getSuccessor(0)]);
      } else {
        emitDiffCond(B, Br->getCondition(), CurId, stateIdMap[Br->getSuccessor(0)],
                     stateIdMap[Br->getSuccessor(1)]);
      }
      Br->eraseFromParent();
      BranchInst::Create(TargetHub, BB);
      wireableRealBlocks.push_back(BB);
    } else if (auto *SwInst = dyn_cast<SwitchInst>(Term)) {
      if (SwInst->getNumCases() <= 64) {
        IRBuilder<> B(SwInst);
        Value *Cur = loadUnmaskedCur(B);
        uint32_t OddM = static_cast<uint32_t>((nextRand(rng) | 1ULL));
        uint32_t XorC = static_cast<uint32_t>(nextRand(rng) | 1ULL);
        uint32_t DefDelta = (stateIdMap[SwInst->getDefaultDest()] ^ XorC) - (CurId * OddM);
        Value *Delta = ConstantInt::get(I32, DefDelta);
        Value *Cond = SwInst->getCondition();
        for (auto Case : SwInst->cases()) {
          uint32_t CaseDelta = (stateIdMap[Case.getCaseSuccessor()] ^ XorC) - (CurId * OddM);
          Value *Eq = B.CreateICmpEQ(Cond, Case.getCaseValue(), "kw.cff.sweq");
          Value *M32 = B.CreateSExt(Eq, I32, "kw.cff.swm");
          Delta = B.CreateXor(
              Delta,
              B.CreateAnd(M32, B.CreateXor(Delta, ConstantInt::get(I32, CaseDelta), "kw.cff.swx"),
                          "kw.cff.swa"),
              "kw.cff.swd");
        }
        Value *NextV = B.CreateXor(
            B.CreateAdd(B.CreateMul(Cur, ConstantInt::get(I32, OddM), "kw.cff.dm"), Delta,
                        "kw.cff.da"),
            ConstantInt::get(I32, XorC), "kw.cff.dn");
        B.CreateStore(stepPathAndMask(B, NextV), StateVar, true);
        SwInst->eraseFromParent();
        BranchInst::Create(TargetHub, BB);
        wireableRealBlocks.push_back(BB);
      } else {
        DenseMap<BasicBlock *, BasicBlock *> trampolines;
        auto getTrampoline = [&](BasicBlock *Dest) -> BasicBlock * {
          auto It = trampolines.find(Dest);
          if (It != trampolines.end()) return It->second;
          BasicBlock *Tramp = BasicBlock::Create(Ctx, "kw.cff.tramp", &F);
          IRBuilder<> TB(Tramp);
          emitDiffUncond(TB, CurId, stateIdMap[Dest]);
          TB.CreateBr(TargetHub);
          trampolines[Dest] = Tramp;
          return Tramp;
        };
        SwInst->setDefaultDest(getTrampoline(SwInst->getDefaultDest()));
        for (auto Case : SwInst->cases()) {
          Case.setSuccessor(getTrampoline(Case.getCaseSuccessor()));
        }
      }
    }
  }

  for (size_t d = 0; d < decoyBBs.size(); ++d) {
    BasicBlock *DecoyBB = decoyBBs[d];
    uint32_t DecoyId = stateIdMap[DecoyBB];
    BasicBlock *TargetHub = Hubs[nextRand(rng) % NumHubs];

    IRBuilder<> DB(DecoyBB);
    Value *LiveV = harvestLiveInt64(DB, M, F, nullptr, nullptr, &Pool, AllowPoolKeys, rng);
    Value *Mix = DB.CreateXor(
        DB.CreateMul(LiveV, ConstantInt::get(I64, (nextRand(rng) | 1ULL)), "kw.decoy.m"),
        ConstantInt::get(I64, nextRand(rng) | 1ULL), "kw.decoy.x");
    Value *BarMix = insertOpaqueBarrier(DB, M, Mix, "kw.decoy.sink");
    Value *DecoyShadow =
        DB.CreateInBoundsGEP(ShadowArrTy, ShadowSlot, {Zero64, Zero64}, "kw.decoy.sp");
    DB.CreateStore(BarMix, DecoyShadow, true);

    unsigned Writes = 0;
    for (AllocaInst *SpillA : decodableIntSpills) {
      if (Writes >= 2) break;
      Type *STy = SpillA->getAllocatedType();
      Value *FakeVal = (STy == I64) ? BarMix : DB.CreateTrunc(BarMix, STy, "kw.decoy.st");
      DB.CreateStore(FakeVal, SpillA);
      ++Writes;
    }

    uint32_t BogusNext = stateIdMap[origBBs[nextRand(rng) % origBBs.size()]];
    emitDiffUncond(DB, DecoyId, BogusNext);
    DB.CreateBr(TargetHub);
  }

  if (!wireableRealBlocks.empty() && !decoyBBs.empty()) {
    for (size_t d = 0; d < decoyBBs.size(); ++d) {
      BasicBlock *HostBB = wireableRealBlocks[d % wireableRealBlocks.size()];
      auto *UncondBr = dyn_cast<BranchInst>(HostBB->getTerminator());
      if (!UncondBr || !UncondBr->isUnconditional()) continue;
      BasicBlock *RealHub = UncondBr->getSuccessor(0);
      UncondBr->eraseFromParent();

      IRBuilder<> WB(HostBB);
      Value *AlwaysTrue = emitBijectionOpaqueTrue(WB, M, F, nullptr, nullptr, &Pool, AllowPoolKeys,
                                                  rng);
      if ((nextRand(rng) & 1ULL) == 0) {
        WB.CreateCondBr(AlwaysTrue, RealHub, decoyBBs[d]);
      } else {
        WB.CreateCondBr(WB.CreateNot(AlwaysTrue, "kw.cff.df"), decoyBBs[d], RealHub);
      }
    }
  }

  return true;
}

}
