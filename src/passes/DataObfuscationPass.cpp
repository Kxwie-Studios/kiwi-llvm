#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/GetElementPtrTypeIterator.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Operator.h"
#include "llvm/Support/Alignment.h"

#include <algorithm>
#include <cstdint>
#include <string>
#include <vector>

using namespace llvm;

namespace kiwi_llvm {

namespace {

struct SplitTablePair {
  GlobalVariable *GVA = nullptr;
  GlobalVariable *GVB = nullptr;
  ArrayType *ArrTy = nullptr;
  Type *ElemTy = nullptr;
  uint64_t N = 0;
  uint64_t PaddedN = 0;
  uint64_t MulA = 1;
  uint64_t OffA = 0;
  uint64_t MulB = 1;
  uint64_t OffB = 0;
  uint64_t IdxMul = 1;
  uint64_t Salt = 0;
  uint64_t MixMul = 1;
  unsigned ShiftA = 17;
  unsigned ShiftB = 23;
  unsigned PoolSlot = 0;
};

struct DataLoadSite {
  LoadInst *LI = nullptr;
  Value *DynIdx = nullptr;
  int64_t ConstElemIdx = 0;
  unsigned FieldIdx = 0;
};

static bool isSupportedIntElem(Type *Ty) {
  if (!Ty || !Ty->isIntegerTy()) return false;
  unsigned W = Ty->getIntegerBitWidth();
  return W == 8 || W == 16 || W == 32 || W == 64;
}

static bool extractIntConstant(const Constant *C, uint64_t &Out) {
  if (auto *CI = dyn_cast<ConstantInt>(C)) {
    Out = CI->getZExtValue();
    return true;
  }
  if (isa<ConstantAggregateZero>(C)) {
    Out = 0;
    return true;
  }
  return false;
}

static bool extractArrayOfInts(const Constant *Init, ArrayType *ArrTy,
                               std::vector<uint64_t> &OutVals) {
  uint64_t N = ArrTy->getNumElements();
  OutVals.assign(N, 0);
  if (isa<ConstantAggregateZero>(Init)) return true;
  if (auto *CDS = dyn_cast<ConstantDataSequential>(Init)) {
    if (CDS->getNumElements() != N) return false;
    for (uint64_t i = 0; i < N; ++i) {
      OutVals[i] = CDS->getElementAsInteger(static_cast<unsigned>(i));
    }
    return true;
  }
  if (auto *CA = dyn_cast<ConstantArray>(Init)) {
    if (CA->getNumOperands() != N) return false;
    for (uint64_t i = 0; i < N; ++i) {
      if (!extractIntConstant(CA->getOperand(static_cast<unsigned>(i)), OutVals[i])) return false;
    }
    return true;
  }
  return false;
}

static bool extractArrayOfIntStructs(const Constant *Init, ArrayType *ArrTy, StructType *STy,
                                     std::vector<std::vector<uint64_t>> &FieldColumns) {
  uint64_t N = ArrTy->getNumElements();
  unsigned NumFields = STy->getNumElements();
  FieldColumns.assign(NumFields, std::vector<uint64_t>(N, 0));
  if (isa<ConstantAggregateZero>(Init)) return true;
  auto *CA = dyn_cast<ConstantArray>(Init);
  if (!CA || CA->getNumOperands() != N) return false;
  for (uint64_t i = 0; i < N; ++i) {
    const Constant *Elem = CA->getOperand(static_cast<unsigned>(i));
    if (isa<ConstantAggregateZero>(Elem)) continue;
    auto *CS = dyn_cast<ConstantStruct>(Elem);
    if (!CS || CS->getNumOperands() != NumFields) return false;
    for (unsigned f = 0; f < NumFields; ++f) {
      if (!extractIntConstant(CS->getOperand(f), FieldColumns[f][i])) return false;
    }
  }
  return true;
}

static bool extractByteGepScaledIdx(Value *ByteIdx, uint64_t Stride, Value *&OutIdx) {
  if (Stride == 1) {
    OutIdx = ByteIdx;
    return true;
  }
  auto *BO = dyn_cast<BinaryOperator>(ByteIdx);
  if (!BO) return false;
  if (BO->getOpcode() == Instruction::Shl) {
    if (auto *ShC = dyn_cast<ConstantInt>(BO->getOperand(1))) {
      uint64_t Sh = ShC->getZExtValue();
      if (Sh < 64 && (1ULL << Sh) == Stride) {
        OutIdx = BO->getOperand(0);
        return true;
      }
    }
  } else if (BO->getOpcode() == Instruction::Mul) {
    if (auto *MC = dyn_cast<ConstantInt>(BO->getOperand(1))) {
      if (MC->getZExtValue() == Stride) {
        OutIdx = BO->getOperand(0);
        return true;
      }
    }
    if (auto *MC = dyn_cast<ConstantInt>(BO->getOperand(0))) {
      if (MC->getZExtValue() == Stride) {
        OutIdx = BO->getOperand(1);
        return true;
      }
    }
  }
  return false;
}

static bool stepDataGep(const GEPOperator *GEP, const DataLayout &DL, uint64_t ElemStride,
                        Value *&DynIdxInOut, int64_t &ConstBytesInOut) {
  for (gep_type_iterator GTI = gep_type_begin(GEP), GTE = gep_type_end(GEP); GTI != GTE; ++GTI) {
    Value *IdxV = GTI.getOperand();
    if (StructType *ST = GTI.getStructTypeOrNull()) {
      auto *CI = dyn_cast<ConstantInt>(IdxV);
      if (!CI) return false;
      uint64_t FieldOff = 0;
      if (!extractFixedSizeVal(DL.getStructLayout(ST)->getElementOffset(CI->getZExtValue()),
                               FieldOff)) {
        return false;
      }
      ConstBytesInOut += static_cast<int64_t>(FieldOff);
    } else {
      uint64_t Step = 0;
      if (!extractFixedSizeVal(DL.getTypeAllocSize(GTI.getIndexedType()), Step)) return false;
      if (auto *CI = dyn_cast<ConstantInt>(IdxV)) {
        ConstBytesInOut += CI->getSExtValue() * static_cast<int64_t>(Step);
      } else {
        if (DynIdxInOut != nullptr) return false;
        if (Step == ElemStride) {
          DynIdxInOut = IdxV;
        } else if (Step == 1) {
          Value *Unscaled = nullptr;
          if (!extractByteGepScaledIdx(IdxV, ElemStride, Unscaled)) return false;
          DynIdxInOut = Unscaled;
        } else {
          return false;
        }
      }
    }
  }
  return true;
}

static bool analyzeDataTableUsers(GlobalVariable *GV, const Module &M, const PassConfig &Cfg,
                                  bool IgnoreOverrides, uint64_t NumElems, Type *ElemOrStructTy,
                                  bool IsStructArray, std::vector<DataLoadSite> &OutLoads,
                                  std::vector<Instruction *> &OutCleanup) {
  const DataLayout &DL = M.getDataLayout();
  uint64_t Stride = 0;
  if (!extractFixedSizeVal(DL.getTypeAllocSize(ElemOrStructTy), Stride) || Stride == 0)
    return false;

  StructType *STy = IsStructArray ? cast<StructType>(ElemOrStructTy) : nullptr;
  const StructLayout *SL = IsStructArray ? DL.getStructLayout(STy) : nullptr;

  struct Item {
    Value *V;
    Value *DynIdx;
    int64_t ConstBytes;
  };

  SmallVector<Item, 32> Worklist;
  SmallPtrSet<Value *, 32> Seen;
  Worklist.push_back({GV, nullptr, 0});
  Seen.insert(GV);

  while (!Worklist.empty()) {
    Item Cur = Worklist.pop_back_val();
    for (User *U : Cur.V->users()) {
      if (auto *LI = dyn_cast<LoadInst>(U)) {
        Function *Fn = LI->getFunction();
        if (!Fn || !Cfg.shouldObfuscateFunction(*Fn)) return false;
        if (!IgnoreOverrides && !Cfg.effectivePassesFor(*Fn).data) return false;
        if (LI->isAtomic()) return false;
        if (Cur.ConstBytes < 0) return false;

        int64_t ElemOff = Cur.ConstBytes / static_cast<int64_t>(Stride);
        int64_t RemBytes = Cur.ConstBytes % static_cast<int64_t>(Stride);
        if (!Cur.DynIdx && (ElemOff < 0 || static_cast<uint64_t>(ElemOff) >= NumElems)) {
          return false;
        }

        if (!IsStructArray) {
          if (RemBytes != 0 || LI->getType() != ElemOrStructTy) return false;
          OutLoads.push_back({LI, Cur.DynIdx, ElemOff, 0});
        } else {
          bool MatchedField = false;
          for (unsigned f = 0; f < STy->getNumElements(); ++f) {
            uint64_t FOff = 0;
            if (extractFixedSizeVal(SL->getElementOffset(f), FOff) &&
                static_cast<int64_t>(FOff) == RemBytes && STy->getElementType(f) == LI->getType()) {
              OutLoads.push_back({LI, Cur.DynIdx, ElemOff, f});
              MatchedField = true;
              break;
            }
          }
          if (!MatchedField) return false;
        }
      } else if (auto *GEP = dyn_cast<GEPOperator>(U)) {
        if (auto *I = dyn_cast<Instruction>(GEP)) {
          Function *Fn = I->getFunction();
          if (!Fn || !Cfg.shouldObfuscateFunction(*Fn)) return false;
          if (!IgnoreOverrides && !Cfg.effectivePassesFor(*Fn).data) return false;
        }
        Value *NextDyn = Cur.DynIdx;
        int64_t NextBytes = Cur.ConstBytes;
        if (!stepDataGep(GEP, DL, Stride, NextDyn, NextBytes)) return false;
        if (Seen.insert(GEP).second) {
          if (auto *I = dyn_cast<Instruction>(GEP)) OutCleanup.push_back(I);
          Worklist.push_back({GEP, NextDyn, NextBytes});
        }
      } else if (auto *BC = dyn_cast<BitCastOperator>(U)) {
        if (auto *I = dyn_cast<Instruction>(BC)) {
          Function *Fn = I->getFunction();
          if (!Fn || !Cfg.shouldObfuscateFunction(*Fn)) return false;
          if (!IgnoreOverrides && !Cfg.effectivePassesFor(*Fn).data) return false;
        }
        if (Seen.insert(BC).second) {
          if (auto *I = dyn_cast<Instruction>(BC)) OutCleanup.push_back(I);
          Worklist.push_back({BC, Cur.DynIdx, Cur.ConstBytes});
        }
      } else {
        return false;
      }
    }
  }

  return !OutLoads.empty();
}

static SplitTablePair createSplitPermutedTables(Module &M, Type *ElemTy,
                                                const std::vector<uint64_t> &Plain,
                                                RuntimeKeyPool &Pool, StringRef Tag,
                                                std::mt19937_64 &rng) {
  unsigned Bits = ElemTy->getIntegerBitWidth();
  uint64_t Mask = (Bits == 64) ? ~0ULL : ((1ULL << Bits) - 1ULL);
  uint64_t N = Plain.size();
  uint64_t ExtraSpan = std::max<uint64_t>(8ULL, std::min<uint64_t>(N / 2ULL, 64ULL));
  uint64_t Extra = 4ULL + (nextRand(rng) % ExtraSpan);
  uint64_t PaddedN = N + Extra;

  SplitTablePair Pair;
  Pair.ElemTy = ElemTy;
  Pair.ArrTy = ArrayType::get(ElemTy, PaddedN);
  Pair.N = N;
  Pair.PaddedN = PaddedN;
  Pair.MulA = pickCoprime(PaddedN, rng);
  Pair.OffA = nextRand(rng) % PaddedN;
  Pair.MulB = pickCoprime(PaddedN, rng);
  Pair.OffB = nextRand(rng) % PaddedN;
  if (PaddedN > 1 && Pair.MulA == Pair.MulB && Pair.OffA == Pair.OffB) {
    Pair.OffB = (Pair.OffB + 1) % PaddedN;
  }
  Pair.PoolSlot = static_cast<unsigned>(nextRand(rng) % RuntimeKeyPool::kNumSlots);
  Pair.IdxMul = nextRand(rng) | 1ULL;
  Pair.Salt = nextRand(rng) | 1ULL;
  Pair.MixMul = nextRand(rng) | 1ULL;
  Pair.ShiftA = 13u + static_cast<unsigned>(nextRand(rng) % 17u);
  Pair.ShiftB = 17u + static_cast<unsigned>(nextRand(rng) % 19u);

  uint64_t Key64 = Pool.Values[Pair.PoolSlot];
  std::vector<Constant *> ElemsA(PaddedN, nullptr);
  std::vector<Constant *> ElemsB(PaddedN, nullptr);
  for (uint64_t k = 0; k < PaddedN; ++k) {
    ElemsA[k] = ConstantInt::get(ElemTy, nextRand(rng) & Mask);
    ElemsB[k] = ConstantInt::get(ElemTy, nextRand(rng) & Mask);
  }

  for (uint64_t i = 0; i < N; ++i) {
    uint64_t SlotA = (i * Pair.MulA + Pair.OffA) % PaddedN;
    uint64_t SlotB = (i * Pair.MulB + Pair.OffB) % PaddedN;
    uint64_t ShareA = nextRand(rng) & Mask;
    uint64_t H = ((i * Pair.IdxMul) + Pair.Salt) ^ Key64;
    H ^= (H >> Pair.ShiftA);
    H *= Pair.MixMul;
    H ^= (H >> Pair.ShiftB);
    uint64_t Mix = H & Mask;
    uint64_t ShareB = (Plain[i] ^ ShareA ^ Mix) & Mask;
    ElemsA[SlotA] = ConstantInt::get(ElemTy, ShareA);
    ElemsB[SlotB] = ConstantInt::get(ElemTy, ShareB);
  }

  Pair.GVA = new GlobalVariable(M, Pair.ArrTy, true, GlobalValue::InternalLinkage,
                                ConstantArray::get(Pair.ArrTy, ElemsA),
                                ("kw.data.a." + Tag).str());
  Pair.GVB = new GlobalVariable(M, Pair.ArrTy, true, GlobalValue::InternalLinkage,
                                ConstantArray::get(Pair.ArrTy, ElemsB),
                                ("kw.data.b." + Tag).str());
  Pair.GVA->setAlignment(Align(8));
  Pair.GVB->setAlignment(Align(8));
  return Pair;
}

static void rewriteDataLoad(const DataLoadSite &Site, const SplitTablePair &Pair, Module &M,
                            RuntimeKeyPool &Pool) {
  LLVMContext &Ctx = M.getContext();
  Type *I64 = Type::getInt64Ty(Ctx);
  unsigned Bits = Pair.ElemTy->getIntegerBitWidth();
  Value *Zero64 = ConstantInt::get(I64, 0);

  IRBuilder<> B(Site.LI);
  Value *Idx64 = nullptr;
  if (Site.DynIdx) {
    Idx64 = B.CreateSExtOrTrunc(Site.DynIdx, I64, "kw.dt.i");
    if (Site.ConstElemIdx != 0) {
      Idx64 = B.CreateAdd(Idx64, ConstantInt::get(I64, Site.ConstElemIdx), "kw.dt.io");
    }
  } else {
    Idx64 = ConstantInt::get(I64, Site.ConstElemIdx);
  }

  Value *SlotA = B.CreateURem(
      B.CreateAdd(B.CreateMul(Idx64, ConstantInt::get(I64, Pair.MulA), "kw.dt.ma"),
                  ConstantInt::get(I64, Pair.OffA), "kw.dt.oa"),
      ConstantInt::get(I64, Pair.PaddedN), "kw.dt.sa");
  Value *SlotB = B.CreateURem(
      B.CreateAdd(B.CreateMul(Idx64, ConstantInt::get(I64, Pair.MulB), "kw.dt.mb"),
                  ConstantInt::get(I64, Pair.OffB), "kw.dt.ob"),
      ConstantInt::get(I64, Pair.PaddedN), "kw.dt.sb");

  Value *PtrA = B.CreateInBoundsGEP(Pair.ArrTy, Pair.GVA, {Zero64, SlotA}, "kw.dt.pa");
  Value *PtrB = B.CreateInBoundsGEP(Pair.ArrTy, Pair.GVB, {Zero64, SlotB}, "kw.dt.pb");
  LoadInst *ValA = B.CreateLoad(Pair.ElemTy, PtrA, Site.LI->isVolatile(), "kw.dt.va");
  LoadInst *ValB = B.CreateLoad(Pair.ElemTy, PtrB, Site.LI->isVolatile(), "kw.dt.vb");

  Value *Key64 = loadKeyPoolSlot(B, M, Pool, Pair.PoolSlot, "kw.dt.kp");
  Value *H0 = B.CreateXor(
      B.CreateAdd(B.CreateMul(Idx64, ConstantInt::get(I64, Pair.IdxMul), "kw.dt.im"),
                  ConstantInt::get(I64, Pair.Salt), "kw.dt.s0"),
      Key64, "kw.dt.h0");
  Value *H1 = B.CreateXor(H0, B.CreateLShr(H0, ConstantInt::get(I64, Pair.ShiftA), "kw.dt.s1"),
                          "kw.dt.h1");
  Value *H2 = B.CreateMul(H1, ConstantInt::get(I64, Pair.MixMul), "kw.dt.h2");
  Value *H3 = B.CreateXor(H2, B.CreateLShr(H2, ConstantInt::get(I64, Pair.ShiftB), "kw.dt.s2"),
                          "kw.dt.h");
  Value *HBar = insertOpaqueBarrier(B, M, H3, "kw.dt.hb");
  Value *Mix = (Bits == 64) ? HBar : B.CreateTrunc(HBar, Pair.ElemTy, "kw.dt.mx");
  Value *Plain = B.CreateXor(B.CreateXor(ValA, ValB, "kw.dt.ab"), Mix, "kw.dt.val");

  Site.LI->replaceAllUsesWith(Plain);
  Site.LI->eraseFromParent();
}

}

unsigned runDataObfuscation(Module &M, const PassConfig &Cfg, bool IgnoreFunctionOverrides,
                            RuntimeKeyPool &Pool, std::mt19937_64 &rng) {
  std::vector<GlobalVariable *> Candidates;
  for (GlobalVariable &GV : M.globals()) {
    Candidates.push_back(&GV);
  }

  unsigned Obfuscated = 0;
  std::string Suffix = toHex64(nextRand(rng)).substr(0, 8);
  unsigned TableCounter = 0;

  for (GlobalVariable *GV : Candidates) {
    if (!GV->hasInitializer() || !GV->isConstant() || !GV->hasLocalLinkage()) continue;
    if (GV->hasSection() || GV->hasComdat() || GV->isThreadLocal() || GV->isExternallyInitialized())
      continue;
    if (GV->getAddressSpace() != 0 || GV->use_empty()) continue;
    if (Cfg.protectedGlobals.count(GV)) continue;

    StringRef Name = GV->getName();
    if (Name.starts_with("llvm.") || Name.starts_with(".llvm.") || Name.starts_with("kw.")) {
      continue;
    }

    auto *ArrTy = dyn_cast<ArrayType>(GV->getValueType());
    if (!ArrTy) continue;
    uint64_t N = ArrTy->getNumElements();
    Type *ElemTy = ArrTy->getElementType();

    if (isSupportedIntElem(ElemTy)) {
      if (N < 2 || N > 4096) continue;
      std::vector<uint64_t> Plain;
      if (!extractArrayOfInts(GV->getInitializer(), ArrTy, Plain)) continue;

      std::vector<DataLoadSite> Loads;
      std::vector<Instruction *> Cleanup;
      if (!analyzeDataTableUsers(GV, M, Cfg, IgnoreFunctionOverrides, N, ElemTy, false, Loads,
                                 Cleanup)) {
        continue;
      }

      ensureRuntimeKeyPool(M, Pool, rng);
      std::string Tag = Suffix + "." + std::to_string(TableCounter++);
      SplitTablePair Pair = createSplitPermutedTables(M, ElemTy, Plain, Pool, Tag, rng);

      for (const DataLoadSite &Site : Loads) {
        rewriteDataLoad(Site, Pair, M, Pool);
      }
      for (auto It = Cleanup.rbegin(); It != Cleanup.rend(); ++It) {
        if ((*It)->use_empty()) (*It)->eraseFromParent();
      }
      GV->removeDeadConstantUsers();
      if (GV->use_empty()) {
        GV->eraseFromParent();
      }
      ++Obfuscated;
    } else if (auto *STy = dyn_cast<StructType>(ElemTy)) {
      unsigned NumFields = STy->getNumElements();
      if (N < 2 || N > 1024 || NumFields < 2 || NumFields > 16) continue;
      bool AllIntFields = true;
      for (unsigned f = 0; f < NumFields; ++f) {
        if (!isSupportedIntElem(STy->getElementType(f))) {
          AllIntFields = false;
          break;
        }
      }
      if (!AllIntFields) continue;

      std::vector<std::vector<uint64_t>> FieldCols;
      if (!extractArrayOfIntStructs(GV->getInitializer(), ArrTy, STy, FieldCols)) continue;

      std::vector<DataLoadSite> Loads;
      std::vector<Instruction *> Cleanup;
      if (!analyzeDataTableUsers(GV, M, Cfg, IgnoreFunctionOverrides, N, STy, true, Loads,
                                 Cleanup)) {
        continue;
      }

      ensureRuntimeKeyPool(M, Pool, rng);
      std::vector<SplitTablePair> FieldPairs(NumFields);
      std::vector<bool> FieldUsed(NumFields, false);
      for (const DataLoadSite &Site : Loads) {
        FieldUsed[Site.FieldIdx] = true;
      }

      unsigned BaseIdx = TableCounter++;
      for (unsigned f = 0; f < NumFields; ++f) {
        if (!FieldUsed[f]) continue;
        std::string Tag = Suffix + "." + std::to_string(BaseIdx) + ".f" + std::to_string(f);
        FieldPairs[f] =
            createSplitPermutedTables(M, STy->getElementType(f), FieldCols[f], Pool, Tag, rng);
      }

      for (const DataLoadSite &Site : Loads) {
        rewriteDataLoad(Site, FieldPairs[Site.FieldIdx], M, Pool);
      }
      for (auto It = Cleanup.rbegin(); It != Cleanup.rend(); ++It) {
        if ((*It)->use_empty()) (*It)->eraseFromParent();
      }
      GV->removeDeadConstantUsers();
      if (GV->use_empty()) {
        GV->eraseFromParent();
      }
      ++Obfuscated;
    }
  }

  return Obfuscated;
}

}
