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

// PIC/PIE-safe indirect branching: stores per-function BlockAddress entries in a shuffled
// internal jump table and computes each branch's table index at runtime through a volatile
// key + inline-asm barrier, preserving exact IR CFG predecessor/successor edges so PHIs
// and SSA dominance stay valid even when run standalone without CFF.
unsigned runIndirectBranching(Function &F, Module &M, GlobalVariable *IbrKeyGV,
                              uint64_t IbrKeyInit, std::mt19937_64 &rng) {
  if (F.hasComdat() || !F.hasExactDefinition()) return 0;

  BasicBlock *Entry = &F.getEntryBlock();

  std::vector<BranchInst *> Branches;
  SmallPtrSet<BasicBlock *, 32> TargetSet;
  std::vector<BasicBlock *> Targets;

  for (BasicBlock &BB : F) {
    if (BB.isEHPad()) continue;
    auto *Br = dyn_cast<BranchInst>(BB.getTerminator());
    if (!Br) continue;

    bool Eligible = true;
    for (unsigned i = 0; i < Br->getNumSuccessors(); ++i) {
      BasicBlock *Succ = Br->getSuccessor(i);
      // LLVM forbids taking blockaddress of a function's entry block or EH pads.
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
  }

  if (Branches.empty() || Targets.size() < 2) return 0;

  LLVMContext &Ctx = F.getContext();
  Type *I32 = Type::getInt32Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);

  // Add a decoy unreachable block as a second destination for unconditional indirectbr
  // sites so CodeGen cannot collapse single-successor indirectbr back to a direct jump.
  BasicBlock *TrapBB = BasicBlock::Create(Ctx, "kw.ibr.trap", &F);
  new UnreachableInst(Ctx, TrapBB);
  Targets.push_back(TrapBB);

  // Shuffle jump table slots deterministically.
  for (size_t i = Targets.size() - 1; i > 0; --i) {
    size_t j = static_cast<size_t>(nextRand(rng) % (i + 1));
    std::swap(Targets[i], Targets[j]);
  }

  DenseMap<BasicBlock *, uint32_t> IndexMap;
  IndexMap.reserve(static_cast<unsigned>(Targets.size()));
  std::vector<Constant *> TableElems;
  TableElems.reserve(Targets.size());

  Type *PtrTy = BlockAddress::get(&F, Targets[0])->getType();
  for (size_t i = 0; i < Targets.size(); ++i) {
    IndexMap[Targets[i]] = static_cast<uint32_t>(i);
    TableElems.push_back(BlockAddress::get(&F, Targets[i]));
  }

  ArrayType *ArrTy = ArrayType::get(PtrTy, TableElems.size());
  Constant *ArrInit = ConstantArray::get(ArrTy, TableElems);
  std::string TableName = "kw.ibr.tbl." + toHex64(fnv1a64(F.getName()) ^ nextRand(rng));
  auto *TableGV = new GlobalVariable(M, ArrTy, /*isConstant=*/false, GlobalValue::InternalLinkage,
                                     ArrInit, TableName);
  TableGV->setAlignment(Align(8));

  uint32_t BaseKey32 = static_cast<uint32_t>(IbrKeyInit);
  Value *Zero64 = ConstantInt::get(I64, 0);
  unsigned Converted = 0;

  for (BranchInst *Br : Branches) {
    IRBuilder<> B(Br);
    uint32_t SiteSalt = static_cast<uint32_t>(nextRand(rng) | 1u);
    uint32_t Mask32 = BaseKey32 + SiteSalt;

    LoadInst *RawKey = B.CreateLoad(I64, IbrKeyGV, /*isVolatile=*/true, "kw.ibr.k64");
    Value *BarKey = insertOpaqueBarrier(B, M, RawKey, "kw.ibr.kbar");
    Value *Key32 = B.CreateTrunc(BarKey, I32, "kw.ibr.k32");
    Value *KeyMixed = B.CreateAdd(Key32, ConstantInt::get(I32, SiteSalt), "kw.ibr.kmix");

    BasicBlock *Succ0 = Br->getSuccessor(0);
    BasicBlock *Succ1 = Br->isConditional() ? Br->getSuccessor(1) : nullptr;
    bool DistinctCond = Br->isConditional() && (Succ0 != Succ1);

    Value *EncIdx = nullptr;
    if (DistinctCond) {
      uint32_t Enc0 = IndexMap[Succ0] ^ Mask32;
      uint32_t Enc1 = IndexMap[Succ1] ^ Mask32;
      EncIdx = B.CreateSelect(Br->getCondition(), ConstantInt::get(I32, Enc0),
                              ConstantInt::get(I32, Enc1), "kw.ibr.sel");
    } else {
      uint32_t Enc0 = IndexMap[Succ0] ^ Mask32;
      EncIdx = ConstantInt::get(I32, Enc0);
    }

    Value *RealIdx = B.CreateXor(EncIdx, KeyMixed, "kw.ibr.idx");
    Value *Idx64 = B.CreateZExt(RealIdx, I64, "kw.ibr.idx64");
    Value *SlotPtr = B.CreateInBoundsGEP(ArrTy, TableGV, {Zero64, Idx64}, "kw.ibr.slot");
    LoadInst *TargetAddr = B.CreateLoad(PtrTy, SlotPtr, "kw.ibr.dst");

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

  return Converted;
}

} // namespace kiwi_llvm
