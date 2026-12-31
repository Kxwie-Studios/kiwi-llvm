#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/Support/Alignment.h"

#include <algorithm>
#include <vector>

using namespace llvm;

namespace kiwi_llvm {

namespace {

static Value *bounceIbr32(IRBuilder<> &B, Module &M, Value *V, Value *IdxSeed,
                          AllocaInst *Scratch, std::mt19937_64 &rng) {
  if (!Scratch) return insertOpaqueBarrier(B, M, V, "kw.ibr.bar");
  Type *I32 = V->getType();
  Type *I64 = Type::getInt64Ty(M.getContext());
  ArrayType *ArrTy = ArrayType::get(I64, 4);
  uint64_t SlotSalt = nextRand(rng) | 1ULL;
  uint32_t MemMask = static_cast<uint32_t>(nextRand(rng) | 1u);
  Value *Seed64 = B.CreateZExt(IdxSeed, I64, "kw.ibr.sz");
  Value *Slot = B.CreateAnd(B.CreateXor(Seed64, ConstantInt::get(I64, SlotSalt), "kw.ibr.sx"),
                            ConstantInt::get(I64, 3), "kw.ibr.sl");
  Value *MPtr = B.CreateInBoundsGEP(ArrTy, Scratch, {ConstantInt::get(I64, 0), Slot}, "kw.ibr.mp");
  Value *Enc64 = B.CreateZExt(B.CreateXor(V, ConstantInt::get(I32, MemMask), "kw.ibr.xm"), I64,
                              "kw.ibr.xz");
  B.CreateStore(Enc64, MPtr, true);
  Value *Rel32 = B.CreateXor(
      B.CreateTrunc(B.CreateLoad(I64, MPtr, true, "kw.ibr.xl"), I32, "kw.ibr.xt"),
      ConstantInt::get(I32, MemMask), "kw.ibr.xd");
  return insertOpaqueBarrier(B, M, Rel32, "kw.ibr.bar");
}

static Value *emitMbaXor32(IRBuilder<> &B, Module &M, Value *A, Value *C, AllocaInst *Scratch,
                           std::mt19937_64 &rng) {
  Type *I32 = A->getType();
  if ((nextRand(rng) & 1ULL) == 0) {
    Value *OrV = bounceIbr32(B, M, B.CreateOr(A, C, "kw.ibr.o"), C, Scratch, rng);
    return B.CreateSub(OrV, B.CreateAnd(A, C, "kw.ibr.a"), "kw.ibr.idx");
  }
  Value *Sum = bounceIbr32(B, M, B.CreateAdd(A, C, "kw.ibr.s"), C, Scratch, rng);
  Value *TwoAnd = B.CreateShl(B.CreateAnd(A, C, "kw.ibr.a"), ConstantInt::get(I32, 1), "kw.ibr.sh");
  return B.CreateSub(Sum, TwoAnd, "kw.ibr.idx");
}

}

unsigned runIndirectBranching(Function &F, Module &M, RuntimeKeyPool &Pool, std::mt19937_64 &rng) {
  if (!supportsBlockAddressTable(M, F)) return 0;

  BasicBlock *Entry = &F.getEntryBlock();

  std::vector<BranchInst *> Branches;
  std::vector<SwitchInst *> Switches;
  SmallPtrSet<BasicBlock *, 32> TargetSet;
  std::vector<BasicBlock *> Targets;

  for (BasicBlock &BB : F) {
    if (BB.isEHPad()) continue;
    Instruction *Term = BB.getTerminator();
    if (auto *Br = dyn_cast<BranchInst>(Term)) {
      bool Eligible = true;
      for (unsigned i = 0; i < Br->getNumSuccessors(); ++i) {
        BasicBlock *Succ = Br->getSuccessor(i);
        if (Succ == Entry || Succ->isEHPad()) {
          Eligible = false;
          break;
        }
      }
      if (!Eligible) continue;
      Branches.push_back(Br);
      for (unsigned i = 0; i < Br->getNumSuccessors(); ++i) {
        BasicBlock *Succ = Br->getSuccessor(i);
        if (TargetSet.insert(Succ).second) {
          Targets.push_back(Succ);
        }
      }
    } else if (auto *Sw = dyn_cast<SwitchInst>(Term)) {
      if (Sw->getNumCases() > 128) continue;
      BasicBlock *Def = Sw->getDefaultDest();
      if (Def == Entry || Def->isEHPad()) continue;
      bool Eligible = true;
      for (auto Case : Sw->cases()) {
        BasicBlock *Succ = Case.getCaseSuccessor();
        if (Succ == Entry || Succ->isEHPad()) {
          Eligible = false;
          break;
        }
      }
      if (!Eligible) continue;
      Switches.push_back(Sw);
      if (TargetSet.insert(Def).second) Targets.push_back(Def);
      for (auto Case : Sw->cases()) {
        BasicBlock *Succ = Case.getCaseSuccessor();
        if (TargetSet.insert(Succ).second) Targets.push_back(Succ);
      }
    }
  }

  if ((Branches.empty() && Switches.empty()) || Targets.size() < 2) return 0;

  LLVMContext &Ctx = F.getContext();
  Type *I8 = Type::getInt8Ty(Ctx);
  Type *I32 = Type::getInt32Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);

  BasicBlock *AnchorBB = Targets[0];
  BasicBlock *TrapBB = BasicBlock::Create(Ctx, "kw.ibr.trap", &F);
  new UnreachableInst(Ctx, TrapBB);
  Targets.push_back(TrapBB);

  for (size_t i = Targets.size() - 1; i > 0; --i) {
    size_t j = static_cast<size_t>(nextRand(rng) % (i + 1));
    std::swap(Targets[i], Targets[j]);
  }

  unsigned TblPoolSlot = static_cast<unsigned>(nextRand(rng) % RuntimeKeyPool::kNumSlots);
  uint32_t TblBaseKey32 = static_cast<uint32_t>(Pool.Values[TblPoolSlot]);
  uint32_t TblSalt32 = static_cast<uint32_t>(nextRand(rng) | 1u);
  uint32_t TblMask32 = TblBaseKey32 + TblSalt32;

  Constant *AnchorAddr = BlockAddress::get(&F, AnchorBB);
  Constant *AnchorInt64 = ConstantExpr::getPtrToInt(AnchorAddr, I64);

  DenseMap<BasicBlock *, uint32_t> IndexMap;
  IndexMap.reserve(static_cast<unsigned>(Targets.size()));
  std::vector<Constant *> TableElems;
  TableElems.reserve(Targets.size());

  for (size_t i = 0; i < Targets.size(); ++i) {
    IndexMap[Targets[i]] = static_cast<uint32_t>(i);
    Constant *DstInt64 = ConstantExpr::getPtrToInt(BlockAddress::get(&F, Targets[i]), I64);
    Constant *Diff64 = ConstantExpr::getSub(DstInt64, AnchorInt64);
    Constant *Diff32 = ConstantExpr::getTrunc(Diff64, I32);
    TableElems.push_back(ConstantExpr::getAdd(Diff32, ConstantInt::get(I32, TblMask32)));
  }

  ArrayType *ArrTy = ArrayType::get(I32, TableElems.size());
  Constant *ArrInit = ConstantArray::get(ArrTy, TableElems);
  std::string TableName = "kw.ibr.tbl." + toHex64(fnv1a64(F.getName()) ^ nextRand(rng));
  auto *TableGV =
      new GlobalVariable(M, ArrTy, true, GlobalValue::InternalLinkage, ArrInit, TableName);
  TableGV->setAlignment(Align(4));

  AllocaInst *IbrScratch = nullptr;
  if (!F.isPresplitCoroutine()) {
    IRBuilder<> EB(Entry, Entry->getFirstInsertionPt());
    IbrScratch = EB.CreateAlloca(ArrayType::get(I64, 4), nullptr, "kw.ibr.mem");
    IbrScratch->setAlignment(Align(16));
  }

  Value *Zero64 = ConstantInt::get(I64, 0);
  unsigned Converted = 0;

  for (BranchInst *Br : Branches) {
    BasicBlock *ParentBB = Br->getParent();
    IRBuilder<> B(Br);
    unsigned PoolSlot = TblPoolSlot;
    uint32_t BaseKey32 = TblBaseKey32;
    uint32_t SiteSalt = static_cast<uint32_t>(nextRand(rng) | 1u);
    uint32_t Mask32 = BaseKey32 + SiteSalt;

    Value *BarKey = loadKeyPoolSlot(B, M, Pool, PoolSlot, "kw.ibr.kp");
    Value *Key32 = B.CreateTrunc(BarKey, I32, "kw.ibr.k32");
    Value *KeyMixed = B.CreateAdd(Key32, ConstantInt::get(I32, SiteSalt), "kw.ibr.kmix");

    BasicBlock *Succ0 = Br->getSuccessor(0);
    BasicBlock *Succ1 = Br->isConditional() ? Br->getSuccessor(1) : nullptr;
    bool DistinctCond = Br->isConditional() && (Succ0 != Succ1);

    if (Br->isConditional() && Succ0 == Succ1) {
      Succ0->removePredecessor(ParentBB, true);
    }

    Value *EncIdx = nullptr;
    if (DistinctCond) {
      uint32_t Enc0 = IndexMap[Succ0] ^ Mask32;
      uint32_t Enc1 = IndexMap[Succ1] ^ Mask32;
      Value *M32 = B.CreateSExt(Br->getCondition(), I32, "kw.ibr.bm");
      EncIdx = B.CreateXor(ConstantInt::get(I32, Enc1),
                           B.CreateAnd(M32, ConstantInt::get(I32, Enc0 ^ Enc1), "kw.ibr.ba"),
                           "kw.ibr.enc");
    } else {
      uint32_t Enc0 = IndexMap[Succ0] ^ Mask32;
      EncIdx = ConstantInt::get(I32, Enc0);
    }

    Value *RealIdx = emitMbaXor32(B, M, EncIdx, KeyMixed, IbrScratch, rng);
    Value *Idx64 = B.CreateZExt(RealIdx, I64, "kw.ibr.idx64");
    Value *SlotPtr = B.CreateInBoundsGEP(ArrTy, TableGV, {Zero64, Idx64}, "kw.ibr.slot");
    LoadInst *EncOff32 = B.CreateLoad(I32, SlotPtr, "kw.ibr.eoff");
    Value *TblK32 = B.CreateAdd(Key32, ConstantInt::get(I32, TblSalt32), "kw.ibr.tkm");
    Value *Off32 = B.CreateSub(EncOff32, TblK32, "kw.ibr.off32");
    Value *Off64 = B.CreateSExt(Off32, I64, "kw.ibr.off64");
    Value *AnchorBar = insertOpaqueBarrier(B, M, AnchorAddr, "kw.ibr.anc");
    Value *TargetAddr = B.CreateGEP(I8, AnchorBar, Off64, "kw.ibr.dst");

    IndirectBrInst *IBR = B.CreateIndirectBr(TargetAddr, 2);
    if (DistinctCond) {
      IBR->addDestination(Succ0);
      IBR->addDestination(Succ1);
    } else {
      IBR->addDestination(Succ0);
      IBR->addDestination(TrapBB);
    }

    Br->eraseFromParent();
    ++Converted;
  }

  for (SwitchInst *Sw : Switches) {
    BasicBlock *ParentBB = Sw->getParent();
    IRBuilder<> B(Sw);
    unsigned PoolSlot = TblPoolSlot;
    uint32_t BaseKey32 = TblBaseKey32;
    uint32_t SiteSalt = static_cast<uint32_t>(nextRand(rng) | 1u);
    uint32_t Mask32 = BaseKey32 + SiteSalt;

    Value *BarKey = loadKeyPoolSlot(B, M, Pool, PoolSlot, "kw.ibr.kp");
    Value *Key32 = B.CreateTrunc(BarKey, I32, "kw.ibr.k32");
    Value *KeyMixed = B.CreateAdd(Key32, ConstantInt::get(I32, SiteSalt), "kw.ibr.kmix");

    DenseMap<BasicBlock *, unsigned> SuccCounts;
    std::vector<BasicBlock *> UniqueSuccs;
    auto countSucc = [&](BasicBlock *Dest) {
      unsigned &C = SuccCounts[Dest];
      if (C == 0) UniqueSuccs.push_back(Dest);
      ++C;
    };
    countSucc(Sw->getDefaultDest());
    for (auto Case : Sw->cases()) {
      countSucc(Case.getCaseSuccessor());
    }

    for (BasicBlock *Dest : UniqueSuccs) {
      unsigned C = SuccCounts[Dest];
      for (unsigned k = 1; k < C; ++k) {
        Dest->removePredecessor(ParentBB, true);
      }
    }

    Value *Cond = Sw->getCondition();
    Value *EncIdx = ConstantInt::get(I32, IndexMap[Sw->getDefaultDest()] ^ Mask32);
    for (auto Case : Sw->cases()) {
      uint32_t CaseEnc = IndexMap[Case.getCaseSuccessor()] ^ Mask32;
      Value *Eq = B.CreateICmpEQ(Cond, Case.getCaseValue(), "kw.ibr.sweq");
      Value *M32 = B.CreateSExt(Eq, I32, "kw.ibr.swm");
      EncIdx = B.CreateXor(
          EncIdx,
          B.CreateAnd(M32, B.CreateXor(EncIdx, ConstantInt::get(I32, CaseEnc), "kw.ibr.swx"),
                      "kw.ibr.swa"),
          "kw.ibr.sws");
    }

    Value *RealIdx = emitMbaXor32(B, M, EncIdx, KeyMixed, IbrScratch, rng);
    Value *Idx64 = B.CreateZExt(RealIdx, I64, "kw.ibr.idx64");
    Value *SlotPtr = B.CreateInBoundsGEP(ArrTy, TableGV, {Zero64, Idx64}, "kw.ibr.slot");
    LoadInst *EncOff32 = B.CreateLoad(I32, SlotPtr, "kw.ibr.eoff");
    Value *TblK32 = B.CreateAdd(Key32, ConstantInt::get(I32, TblSalt32), "kw.ibr.tkm");
    Value *Off32 = B.CreateSub(EncOff32, TblK32, "kw.ibr.off32");
    Value *Off64 = B.CreateSExt(Off32, I64, "kw.ibr.off64");
    Value *AnchorBar = insertOpaqueBarrier(B, M, AnchorAddr, "kw.ibr.anc");
    Value *TargetAddr = B.CreateGEP(I8, AnchorBar, Off64, "kw.ibr.dst");

    IndirectBrInst *IBR =
        B.CreateIndirectBr(TargetAddr, static_cast<unsigned>(UniqueSuccs.size() + 1));
    for (BasicBlock *Dest : UniqueSuccs) {
      IBR->addDestination(Dest);
    }
    if (UniqueSuccs.size() == 1) {
      IBR->addDestination(TrapBB);
    }

    Sw->eraseFromParent();
    ++Converted;
  }

  return Converted;
}

}
