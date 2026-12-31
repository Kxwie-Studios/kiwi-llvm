#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/IR/CallingConv.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/Support/Alignment.h"

#include <algorithm>
#include <vector>

using namespace llvm;

namespace kiwi_llvm {

unsigned runIndirectCalls(Module &M, const std::vector<Function *> &Targets, RuntimeKeyPool &Pool,
                          SmallPtrSetImpl<Function *> &ModifiedFns, std::mt19937_64 &rng) {
  std::vector<CallInst *> CallSites;
  SmallPtrSet<Function *, 32> CalleeSet;
  std::vector<Function *> Callees;

  for (Function *F : Targets) {
    if (!F || F->isDeclaration() || F->empty()) continue;
    for (BasicBlock &BB : *F) {
      for (Instruction &I : BB) {
        auto *CI = dyn_cast<CallInst>(&I);
        if (!CI || CI->isInlineAsm() || CI->isMustTailCall()) continue;
        if (CI->getCallingConv() == CallingConv::AnyReg) continue;
        if (CI->getFunctionType()->isVarArg()) continue;
        if (CI->hasFnAttr(Attribute::NoDuplicate) || CI->hasFnAttr(Attribute::Convergent) ||
            CI->hasFnAttr(Attribute::ReturnsTwice)) {
          continue;
        }
        Function *Callee = CI->getCalledFunction();
        if (!Callee || Callee->isIntrinsic() || Callee->isVarArg()) continue;
        if (Callee->getName().starts_with("__kiwi_") || Callee->getName().starts_with("llvm.")) {
          continue;
        }
        if (Callee->hasDLLImportStorageClass() || Callee->hasFnAttribute(Attribute::NoDuplicate) ||
            Callee->hasFnAttribute(Attribute::Convergent) ||
            Callee->hasFnAttribute(Attribute::ReturnsTwice)) {
          continue;
        }
        if (CI->countOperandBundlesOfType(LLVMContext::OB_preallocated) > 0) continue;

        CallSites.push_back(CI);
        if (CalleeSet.insert(Callee).second) {
          Callees.push_back(Callee);
        }
      }
    }
  }

  if (CallSites.empty() || Callees.empty()) return 0;

  for (size_t i = Callees.size() - 1; i > 0; --i) {
    size_t j = static_cast<size_t>(nextRand(rng) % (i + 1));
    std::swap(Callees[i], Callees[j]);
  }

  LLVMContext &Ctx = M.getContext();
  Type *I32 = Type::getInt32Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);
  unsigned ProgAS = M.getDataLayout().getProgramAddressSpace();
  Type *PtrTy = PointerType::get(Ctx, ProgAS);

  DenseMap<Function *, uint32_t> IndexMap;
  IndexMap.reserve(static_cast<unsigned>(Callees.size()));
  std::vector<Constant *> DummyElems;
  DummyElems.reserve(Callees.size());

  for (size_t i = 0; i < Callees.size(); ++i) {
    IndexMap[Callees[i]] = static_cast<uint32_t>(i);
    DummyElems.push_back(ConstantInt::get(I64, nextRand(rng) | 1ULL));
  }

  unsigned TblPoolSlot = static_cast<unsigned>(nextRand(rng) % RuntimeKeyPool::kNumSlots);
  uint64_t TblSalt64 = nextRand(rng) | 1ULL;
  uint64_t TblStep64 = nextRand(rng) | 1ULL;

  ArrayType *ArrTy = ArrayType::get(I64, DummyElems.size());
  Constant *ArrInit = ConstantArray::get(ArrTy, DummyElems);
  std::string TableName = "kw.icall.tbl." + toHex64(nextRand(rng));
  auto *TableGV =
      new GlobalVariable(M, ArrTy, false, GlobalValue::InternalLinkage, ArrInit, TableName);
  TableGV->setAlignment(Align(8));

  Value *Zero64 = ConstantInt::get(I64, 0);
  if (Pool.ReleaseBB) {
    IRBuilder<> RB(Pool.ReleaseBB, Pool.ReleaseBB->getFirstInsertionPt());
    Value *TblKey = loadKeyPoolSlot(RB, M, Pool, TblPoolSlot, "kw.ic.tk");
    for (size_t i = 0; i < Callees.size(); ++i) {
      Value *Addr64 = RB.CreatePtrToInt(Callees[i], I64, "kw.ic.p2i");
      uint64_t SlotSalt = TblSalt64 + static_cast<uint64_t>(i) * TblStep64;
      Value *Mask = RB.CreateXor(TblKey, ConstantInt::get(I64, SlotSalt), "kw.ic.mk");
      Value *Enc = RB.CreateXor(Addr64, Mask, "kw.ic.enc");
      Value *SlotPtr =
          RB.CreateInBoundsGEP(ArrTy, TableGV, {Zero64, ConstantInt::get(I64, i)}, "kw.ic.ip");
      RB.CreateStore(Enc, SlotPtr, true);
    }
  } else {
    return 0;
  }

  ArrayType *ScratchArrTy = ArrayType::get(I64, 4);
  DenseMap<Function *, AllocaInst *> FnScratch;
  unsigned Rewritten = 0;

  for (CallInst *CI : CallSites) {
    Function *Callee = CI->getCalledFunction();
    auto It = IndexMap.find(Callee);
    if (It == IndexMap.end()) continue;

    Function *Caller = CI->getFunction();
    AllocaInst *Scratch = nullptr;
    auto SIt = FnScratch.find(Caller);
    if (SIt != FnScratch.end()) {
      Scratch = SIt->second;
    } else if (Caller && !Caller->empty() && !Caller->isPresplitCoroutine()) {
      BasicBlock &Entry = Caller->getEntryBlock();
      IRBuilder<> EB(&Entry, Entry.getFirstInsertionPt());
      Scratch = EB.CreateAlloca(ScratchArrTy, nullptr, "kw.ic.mem");
      Scratch->setAlignment(Align(16));
      FnScratch[Caller] = Scratch;
    }

    IRBuilder<> B(CI);
    unsigned PoolSlot = static_cast<unsigned>(nextRand(rng) % RuntimeKeyPool::kNumSlots);
    uint32_t BaseKey32 = static_cast<uint32_t>(Pool.Values[PoolSlot]);
    uint32_t SiteSalt = static_cast<uint32_t>(nextRand(rng) | 1u);
    uint32_t EncIdx = It->second ^ (BaseKey32 + SiteSalt);

    Value *BarKey = loadKeyPoolSlot(B, M, Pool, PoolSlot, "kw.ic.kp");
    Value *Key32 = B.CreateTrunc(BarKey, I32, "kw.ic.k32");
    Value *KeyMix = B.CreateAdd(Key32, ConstantInt::get(I32, SiteSalt), "kw.ic.kmix");
    Value *EncC = ConstantInt::get(I32, EncIdx);
    Value *OrV = B.CreateOr(EncC, KeyMix, "kw.ic.o");
    if (Scratch) {
      uint64_t SlotSalt = nextRand(rng) | 1ULL;
      uint32_t MemMask = static_cast<uint32_t>(nextRand(rng) | 1u);
      Value *Slot = B.CreateAnd(B.CreateXor(BarKey, ConstantInt::get(I64, SlotSalt), "kw.ic.sx"),
                                ConstantInt::get(I64, 3), "kw.ic.sl");
      Value *MPtr = B.CreateInBoundsGEP(ScratchArrTy, Scratch, {Zero64, Slot}, "kw.ic.mp");
      Value *Enc64 = B.CreateZExt(B.CreateXor(OrV, ConstantInt::get(I32, MemMask), "kw.ic.xm"), I64,
                                  "kw.ic.xz");
      B.CreateStore(Enc64, MPtr, true);
      OrV = B.CreateXor(B.CreateTrunc(B.CreateLoad(I64, MPtr, true, "kw.ic.xl"), I32, "kw.ic.xt"),
                        ConstantInt::get(I32, MemMask), "kw.ic.xd");
    }
    Value *RealIdx = B.CreateSub(OrV, B.CreateAnd(EncC, KeyMix, "kw.ic.a"), "kw.ic.idx");
    Value *Idx64 = B.CreateZExt(RealIdx, I64, "kw.ic.idx64");
    Value *SlotPtr = B.CreateInBoundsGEP(ArrTy, TableGV, {Zero64, Idx64}, "kw.ic.slot");
    LoadInst *EncPtr = B.CreateLoad(I64, SlotPtr, true, "kw.ic.efn");
    Value *TblKey = loadKeyPoolSlot(B, M, Pool, TblPoolSlot, "kw.ic.tk");
    Value *SlotSalt = B.CreateAdd(ConstantInt::get(I64, TblSalt64),
                                  B.CreateMul(Idx64, ConstantInt::get(I64, TblStep64), "kw.ic.st"),
                                  "kw.ic.ss");
    Value *RawAddr = B.CreateXor(EncPtr, B.CreateXor(TblKey, SlotSalt, "kw.ic.um"), "kw.ic.raw");
    Value *FnPtr = B.CreateIntToPtr(RawAddr, PtrTy, "kw.ic.fn");
    Value *BarFn = insertOpaqueBarrier(B, M, FnPtr, "kw.ic.fnbar");

    CI->setCalledOperand(BarFn);
    ModifiedFns.insert(CI->getFunction());
    ++Rewritten;
  }

  return Rewritten;
}

}
