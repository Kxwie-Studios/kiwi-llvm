#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/GetElementPtrTypeIterator.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Operator.h"
#include "llvm/Support/Alignment.h"
#include "llvm/Transforms/Utils/ModuleUtils.h"

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>

using namespace llvm;

namespace kiwi_llvm {

namespace {

enum class StringKind {
  CString,
  ByteString,
  PackedStructString,
  Utf16CString,
};

struct StringCipherSpec {
  unsigned variant = 0;
  unsigned rounds = 1;
  unsigned shiftA = 8;
  unsigned shiftB = 16;
  unsigned shiftStep = 7;
  uint64_t mixMul = 1;
  uint64_t idxMul = 1;
};

struct CtorStringTarget {
  GlobalVariable *GV;
  uint64_t ByteLen;
  uint64_t Key0;
  uint64_t Step;
  unsigned PoolSlot;
};

struct PerLoadSite {
  LoadInst *LI;
  Value *DynIdx;
  int64_t ConstElemIdx;
};

static StringCipherSpec makeCipherSpec(std::mt19937_64 &rng) {
  StringCipherSpec S;
  S.variant = static_cast<unsigned>(nextRand(rng) % 3u);
  S.rounds = 1u + static_cast<unsigned>(nextRand(rng) % 2u);
  S.shiftA = 5u + static_cast<unsigned>(nextRand(rng) % 9u);
  S.shiftB = 14u + static_cast<unsigned>(nextRand(rng) % 12u);
  S.shiftStep = 3u + static_cast<unsigned>(nextRand(rng) % 9u);
  S.mixMul = ((nextRand(rng) ^ 0xBF58476D1CE4E5B9ULL) | 1ULL);
  S.idxMul = ((nextRand(rng) & 0xFEULL) | 1ULL);
  return S;
}

static uint64_t advanceStringCipher(uint64_t State, uint64_t Step, const StringCipherSpec &S) {
  for (unsigned r = 0; r < S.rounds; ++r) {
    if (S.variant == 0) {
      State = (State + Step) ^ (State >> S.shiftStep);
    } else if (S.variant == 1) {
      uint64_t A = State * S.mixMul + Step;
      State = A ^ (A >> S.shiftStep);
    } else {
      uint64_t X = State ^ Step;
      uint64_t Rot = (X << S.shiftStep) | (X >> (64u - S.shiftStep));
      State = Rot + S.mixMul;
    }
  }
  return State;
}

static Value *emitAdvanceStringCipher(IRBuilder<> &BB, Value *St, Value *StepArg,
                                      const StringCipherSpec &S) {
  Type *I64 = St->getType();
  Value *Cur = St;
  for (unsigned r = 0; r < S.rounds; ++r) {
    if (S.variant == 0) {
      Cur = BB.CreateXor(BB.CreateAdd(Cur, StepArg, "st.add"),
                         BB.CreateLShr(Cur, ConstantInt::get(I64, S.shiftStep), "st.shr"),
                         "st.next");
    } else if (S.variant == 1) {
      Value *P = BB.CreateMul(Cur, ConstantInt::get(I64, S.mixMul), "st.mul");
      Value *A = BB.CreateAdd(P, StepArg, "st.add");
      Cur = BB.CreateXor(A, BB.CreateLShr(A, ConstantInt::get(I64, S.shiftStep), "st.shr"),
                         "st.next");
    } else {
      Value *X = BB.CreateXor(Cur, StepArg, "st.x");
      Value *L = BB.CreateShl(X, ConstantInt::get(I64, S.shiftStep), "st.rl");
      Value *R = BB.CreateLShr(X, ConstantInt::get(I64, 64u - S.shiftStep), "st.rr");
      Cur = BB.CreateAdd(BB.CreateOr(L, R, "st.rot"), ConstantInt::get(I64, S.mixMul), "st.next");
    }
  }
  return Cur;
}

static bool isNonCapturingStdlibName(StringRef Name) {
  return Name == "strlen" || Name == "strnlen" || Name == "strcmp" || Name == "strncmp" ||
         Name == "memcmp" || Name == "bcmp" || Name == "printf" || Name == "fprintf" ||
         Name == "puts" || Name == "fputs" || Name == "snprintf" || Name == "sprintf" ||
         Name == "vsnprintf" || Name == "fwrite" || Name == "write";
}

static bool isMostlyPrintableUtf8(StringRef Raw) {
  if (Raw.empty()) return false;
  size_t Printable = 0;
  for (unsigned char C : Raw) {
    if (C == 0) return false;
    if ((C >= 0x20 && C <= 0x7E) || C == '\t' || C == '\n' || C == '\r') {
      ++Printable;
    } else if (C >= 0x80) {
      ++Printable;
    }
  }
  return (Printable * 100) >= (Raw.size() * 85);
}

static bool isPrintableUtf16CString(const ConstantDataSequential *CDS, unsigned minLen) {
  unsigned N = CDS->getNumElements();
  if (N < minLen + 1 || N > 2048) return false;
  if (CDS->getElementAsInteger(N - 1) != 0) return false;
  unsigned Printable = 0;
  for (unsigned i = 0; i + 1 < N; ++i) {
    uint64_t Ch = CDS->getElementAsInteger(i);
    if (Ch == 0) return false;
    if ((Ch >= 0x20 && Ch <= 0x7E) || Ch == '\t' || Ch == '\n' || Ch == '\r' ||
        (Ch >= 0x00A0 && Ch <= 0xD7FF)) {
      ++Printable;
    }
  }
  return (Printable * 100) >= ((N - 1) * 85);
}

static void classifyUsers(const Value *V, const PassConfig &Cfg, bool IgnoreOverrides,
                          SmallPtrSetImpl<const Value *> &Visited, bool &UsedByProtected,
                          bool &UsedByTargetFn, bool &UsedByExplicitExclude) {
  if (!Visited.insert(V).second) return;
  for (const User *U : V->users()) {
    if (auto *I = dyn_cast<Instruction>(U)) {
      const Function *ParentFn = I->getFunction();
      if (ParentFn) {
        if (Cfg.isExcludedFunction(*ParentFn)) {
          UsedByExplicitExclude = true;
        }
        if (Cfg.shouldObfuscateFunction(*ParentFn)) {
          if (IgnoreOverrides || Cfg.effectivePassesFor(*ParentFn).str) {
            UsedByTargetFn = true;
          } else {
            UsedByExplicitExclude = true;
          }
        }
      }
    } else if (auto *GV = dyn_cast<GlobalVariable>(U)) {
      if (Cfg.protectedGlobals.count(GV) || GV->getName().starts_with("llvm.") ||
          GV->hasSection()) {
        UsedByProtected = true;
        return;
      }
      classifyUsers(GV, Cfg, IgnoreOverrides, Visited, UsedByProtected, UsedByTargetFn,
                    UsedByExplicitExclude);
    } else if (auto *C = dyn_cast<Constant>(U)) {
      classifyUsers(C, Cfg, IgnoreOverrides, Visited, UsedByProtected, UsedByTargetFn,
                    UsedByExplicitExclude);
    }
  }
}

static bool extractGepLinearStep(const GEPOperator *GEP, const DataLayout &DL,
                                 uint64_t ElemStride, Value *&DynIdxInOut,
                                 int64_t &ConstBytesInOut) {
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
        } else if (Step == 1 && ElemStride == 2) {
          if (auto *BO = dyn_cast<BinaryOperator>(IdxV)) {
            if (BO->getOpcode() == Instruction::Shl) {
              if (auto *ShC = dyn_cast<ConstantInt>(BO->getOperand(1))) {
                if (ShC->getZExtValue() == 1) {
                  DynIdxInOut = BO->getOperand(0);
                  continue;
                }
              }
            }
          }
          return false;
        } else {
          return false;
        }
      }
    }
  }
  return true;
}

static bool analyzePerLoadMode(GlobalVariable *GV, const Module &M, const PassConfig &Cfg,
                               bool IgnoreOverrides, uint64_t NumElems, Type *ElemTy,
                               std::vector<PerLoadSite> &OutLoads,
                               std::vector<Instruction *> &OutCleanup) {
  if (NumElems < 2 || NumElems > 1024 || GV->use_empty()) return false;
  const DataLayout &DL = M.getDataLayout();
  uint64_t ElemStride = 0;
  if (!extractFixedSizeVal(DL.getTypeAllocSize(ElemTy), ElemStride) || ElemStride == 0)
    return false;

  struct WorkItem {
    Value *Val;
    Value *DynIdx;
    int64_t ConstBytes;
  };

  SmallVector<WorkItem, 32> Worklist;
  SmallPtrSet<Value *, 32> Seen;
  Worklist.push_back({GV, nullptr, 0});
  Seen.insert(GV);

  while (!Worklist.empty()) {
    WorkItem Cur = Worklist.pop_back_val();
    for (User *U : Cur.Val->users()) {
      if (auto *LI = dyn_cast<LoadInst>(U)) {
        Function *Fn = LI->getFunction();
        if (!Fn || !Cfg.shouldObfuscateFunction(*Fn)) return false;
        if (!IgnoreOverrides && !Cfg.effectivePassesFor(*Fn).str) return false;
        if (LI->getType() != ElemTy || LI->isAtomic()) return false;
        if (Cur.ConstBytes < 0 || (Cur.ConstBytes % static_cast<int64_t>(ElemStride)) != 0)
          return false;
        int64_t ElemOff = Cur.ConstBytes / static_cast<int64_t>(ElemStride);
        if (!Cur.DynIdx && (ElemOff < 0 || static_cast<uint64_t>(ElemOff) >= NumElems))
          return false;
        OutLoads.push_back({LI, Cur.DynIdx, ElemOff});
      } else if (auto *GEP = dyn_cast<GEPOperator>(U)) {
        if (auto *I = dyn_cast<Instruction>(GEP)) {
          Function *Fn = I->getFunction();
          if (!Fn || !Cfg.shouldObfuscateFunction(*Fn)) return false;
          if (!IgnoreOverrides && !Cfg.effectivePassesFor(*Fn).str) return false;
        }
        Value *NextDyn = Cur.DynIdx;
        int64_t NextOff = Cur.ConstBytes;
        if (!extractGepLinearStep(GEP, DL, ElemStride, NextDyn, NextOff)) return false;
        if (Seen.insert(GEP).second) {
          if (auto *I = dyn_cast<Instruction>(GEP)) OutCleanup.push_back(I);
          Worklist.push_back({GEP, NextDyn, NextOff});
        }
      } else if (auto *BC = dyn_cast<BitCastOperator>(U)) {
        if (auto *I = dyn_cast<Instruction>(BC)) {
          Function *Fn = I->getFunction();
          if (!Fn || !Cfg.shouldObfuscateFunction(*Fn)) return false;
          if (!IgnoreOverrides && !Cfg.effectivePassesFor(*Fn).str) return false;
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

struct FunctionStackPlan {
  Function *Fn = nullptr;
  bool DirectCallsOnly = true;
  std::vector<CallInst *> DirectCalls;
};

static bool analyzeNonEscapingStackUses(GlobalVariable *GV, const Module &M, const PassConfig &Cfg,
                                        bool IgnoreOverrides, uint64_t ByteLen,
                                        std::vector<FunctionStackPlan> &OutPlans) {
  if (!Cfg.stackStrings || ByteLen > 1024 || GV->use_empty()) return false;
  if (M.getDataLayout().getAllocaAddrSpace() != 0) return false;

  SmallVector<const Use *, 64> Worklist;
  SmallPtrSet<const Value *, 32> DerivedSet;
  SmallVector<const ICmpInst *, 16> PtrCmps;
  DenseMap<Function *, FunctionStackPlan> Plans;
  SmallVector<Function *, 8> FnOrder;

  DerivedSet.insert(GV);
  for (const Use &U : GV->uses()) {
    Worklist.push_back(&U);
  }

  auto registerFn = [&](Function *Fn) -> FunctionStackPlan * {
    if (!Fn || !Cfg.shouldObfuscateFunction(*Fn)) return nullptr;
    if (!IgnoreOverrides && !Cfg.effectivePassesFor(*Fn).str) return nullptr;
    if (Fn->isPresplitCoroutine() || Fn->hasFnAttribute(Attribute::Naked)) return nullptr;
    auto It = Plans.find(Fn);
    if (It == Plans.end()) {
      FnOrder.push_back(Fn);
      auto &Plan = Plans[Fn];
      Plan.Fn = Fn;
      return &Plan;
    }
    return &It->second;
  };

  while (!Worklist.empty()) {
    const Use *U = Worklist.pop_back_val();
    const User *Usr = U->getUser();

    if (auto *CE = dyn_cast<ConstantExpr>(Usr)) {
      unsigned Op = CE->getOpcode();
      if (Op != Instruction::GetElementPtr && Op != Instruction::BitCast) return false;
      if (DerivedSet.insert(CE).second) {
        for (const Use &CU : CE->uses()) {
          Worklist.push_back(&CU);
        }
      }
      continue;
    }

    auto *I = dyn_cast<Instruction>(Usr);
    if (!I) return false;

    Function *Fn = const_cast<Function *>(I->getFunction());
    FunctionStackPlan *Plan = registerFn(Fn);
    if (!Plan) return false;

    if (isa<GetElementPtrInst>(I) || isa<BitCastInst>(I) || isa<FreezeInst>(I)) {
      Plan->DirectCallsOnly = false;
      if (DerivedSet.insert(I).second) {
        for (const Use &IU : I->uses()) Worklist.push_back(&IU);
      }
    } else if (isa<PHINode>(I)) {
      if (isa<ConstantExpr>(U->get())) return false;
      Plan->DirectCallsOnly = false;
      if (DerivedSet.insert(I).second) {
        for (const Use &IU : I->uses()) Worklist.push_back(&IU);
      }
    } else if (auto *SI = dyn_cast<SelectInst>(I)) {
      if (U->getOperandNo() == 0) return false;
      Plan->DirectCallsOnly = false;
      if (DerivedSet.insert(SI).second) {
        for (const Use &IU : SI->uses()) Worklist.push_back(&IU);
      }
    } else if (isa<LoadInst>(I)) {
      Plan->DirectCallsOnly = false;
    } else if (auto *Cmp = dyn_cast<ICmpInst>(I)) {
      Plan->DirectCallsOnly = false;
      PtrCmps.push_back(Cmp);
    } else if (isa<MemTransferInst>(I)) {
      if (U->getOperandNo() != 1) return false;
      Plan->DirectCallsOnly = false;
    } else if (auto *CI = dyn_cast<CallInst>(I)) {
      if (CI->isMustTailCall() || CI->isInlineAsm()) return false;
      unsigned OpIdx = U->getOperandNo();
      if (OpIdx >= CI->arg_size()) return false;
      const Function *Callee = CI->getCalledFunction();
      if (Callee && Callee->isIntrinsic()) {
        auto ID = Callee->getIntrinsicID();
        if (ID != Intrinsic::lifetime_start && ID != Intrinsic::lifetime_end &&
            ID != Intrinsic::invariant_start && ID != Intrinsic::objectsize) {
          return false;
        }
        Plan->DirectCallsOnly = false;
      } else {
        bool SafeArg = CI->doesNotCapture(OpIdx) ||
                       (Callee && isNonCapturingStdlibName(Callee->getName()));
        if (!SafeArg) return false;
        if (U->get() == GV) {
          if (std::find(Plan->DirectCalls.begin(), Plan->DirectCalls.end(),
                        const_cast<CallInst *>(CI)) == Plan->DirectCalls.end()) {
            Plan->DirectCalls.push_back(const_cast<CallInst *>(CI));
          }
        } else {
          Plan->DirectCallsOnly = false;
        }
      }
    } else {
      return false;
    }
  }

  for (const ICmpInst *Cmp : PtrCmps) {
    const Value *Op0 = Cmp->getOperand(0);
    const Value *Op1 = Cmp->getOperand(1);
    bool Ok0 = DerivedSet.count(Op0) || isa<ConstantPointerNull>(Op0);
    bool Ok1 = DerivedSet.count(Op1) || isa<ConstantPointerNull>(Op1);
    if (!Ok0 || !Ok1) return false;
  }

  if (FnOrder.empty()) return false;
  for (Function *Fn : FnOrder) {
    OutPlans.push_back(std::move(Plans[Fn]));
  }
  return true;
}

static Value *materializeConstExprWithBuf(ConstantExpr *CE, GlobalVariable *GV, Value *Buf,
                                          Instruction *InsertBefore) {
  SmallVector<Value *, 8> NewOps;
  for (unsigned i = 0; i < CE->getNumOperands(); ++i) {
    Value *Op = CE->getOperand(i);
    if (Op == GV) {
      NewOps.push_back(Buf);
    } else if (auto *SubCE = dyn_cast<ConstantExpr>(Op)) {
      NewOps.push_back(materializeConstExprWithBuf(SubCE, GV, Buf, InsertBefore));
    } else {
      NewOps.push_back(Op);
    }
  }
  IRBuilder<> B(InsertBefore);
  if (auto *GEP = dyn_cast<GEPOperator>(CE)) {
    SmallVector<Value *, 8> Idxs(NewOps.begin() + 1, NewOps.end());
    return GEP->isInBounds()
               ? B.CreateInBoundsGEP(GEP->getSourceElementType(), NewOps[0], Idxs, "kw.sb.gep")
               : B.CreateGEP(GEP->getSourceElementType(), NewOps[0], Idxs, "kw.sb.gep");
  }
  if (CE->getOpcode() == Instruction::BitCast) {
    return B.CreateBitCast(NewOps[0], CE->getType(), "kw.sb.bc");
  }
  return Buf;
}

static void emitInlineDecryptLoop(Instruction *InsertBefore, Module &M, Value *DstBuf,
                                  GlobalVariable *SrcGV, uint64_t ByteLen, uint64_t Key0,
                                  uint64_t Step, unsigned PoolSlot, RuntimeKeyPool &Pool,
                                  const StringCipherSpec &Spec) {
  LLVMContext &Ctx = M.getContext();
  Type *I8 = Type::getInt8Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);

  BasicBlock *PreBB = InsertBefore->getParent();
  Function *Fn = PreBB->getParent();
  BasicBlock *ContBB = PreBB->splitBasicBlock(InsertBefore, "kw.sdec.cont");
  BasicBlock *LoopHdr = BasicBlock::Create(Ctx, "kw.sdec.hdr", Fn, ContBB);
  BasicBlock *LoopBody = BasicBlock::Create(Ctx, "kw.sdec.body", Fn, ContBB);

  PreBB->getTerminator()->eraseFromParent();
  IRBuilder<> PB(PreBB);
  uint64_t PoolVal = Pool.Values[PoolSlot];
  Value *KeyPool = loadKeyPoolSlot(PB, M, Pool, PoolSlot, "kw.sd.kp");
  Value *InitKey = PB.CreateXor(KeyPool, ConstantInt::get(I64, Key0 ^ PoolVal), "kw.sd.k0");
  Value *StepVal = PB.CreateXor(KeyPool, ConstantInt::get(I64, Step ^ PoolVal), "kw.sd.st");
  PB.CreateBr(LoopHdr);

  IRBuilder<> HB(LoopHdr);
  PHINode *IdxPhi = HB.CreatePHI(I64, 2, "kw.sd.i");
  PHINode *StPhi = HB.CreatePHI(I64, 2, "kw.sd.s");
  IdxPhi->addIncoming(ConstantInt::get(I64, 0), PreBB);
  StPhi->addIncoming(InitKey, PreBB);
  HB.CreateCondBr(HB.CreateICmpULT(IdxPhi, ConstantInt::get(I64, ByteLen), "kw.sd.c"), LoopBody,
                  ContBB);

  IRBuilder<> BB(LoopBody);
  Value *M0 =
      BB.CreateXor(StPhi, BB.CreateLShr(StPhi, ConstantInt::get(I64, Spec.shiftA), "s1"), "m0");
  Value *M1 =
      BB.CreateXor(M0, BB.CreateLShr(StPhi, ConstantInt::get(I64, Spec.shiftB), "s2"), "m1");
  Value *IdxMix = BB.CreateMul(IdxPhi, ConstantInt::get(I64, Spec.idxMul), "im");
  Value *Mask = BB.CreateTrunc(BB.CreateAdd(M1, IdxMix, "m2"), I8, "mask");

  Value *SrcPtr = BB.CreateInBoundsGEP(I8, SrcGV, IdxPhi, "sp");
  Value *DstPtr = BB.CreateInBoundsGEP(I8, DstBuf, IdxPhi, "dp");
  LoadInst *Cur = BB.CreateLoad(I8, SrcPtr, true, "cur");
  BB.CreateStore(BB.CreateXor(Cur, Mask, "dec"), DstPtr, true);

  Value *StNext = emitAdvanceStringCipher(BB, StPhi, StepVal, Spec);
  Value *IdxNext = BB.CreateAdd(IdxPhi, ConstantInt::get(I64, 1), "i.next");
  IdxPhi->addIncoming(IdxNext, LoopBody);
  StPhi->addIncoming(StNext, LoopBody);
  BB.CreateBr(LoopHdr);
}

static void emitInlineNoiseWipeLoop(Instruction *InsertBefore, Module &M, Value *Buf,
                                    uint64_t ByteLen, unsigned PoolSlot, RuntimeKeyPool &Pool,
                                    std::mt19937_64 &rng) {
  LLVMContext &Ctx = M.getContext();
  Type *I8 = Type::getInt8Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);

  BasicBlock *PreBB = InsertBefore->getParent();
  Function *Fn = PreBB->getParent();
  BasicBlock *ContBB = PreBB->splitBasicBlock(InsertBefore, "kw.swipe.cont");
  BasicBlock *LoopHdr = BasicBlock::Create(Ctx, "kw.swipe.hdr", Fn, ContBB);
  BasicBlock *LoopBody = BasicBlock::Create(Ctx, "kw.swipe.body", Fn, ContBB);

  uint64_t WipeSeed = nextRand(rng) | 1ULL;
  uint64_t WipeMul = (nextRand(rng) ^ 0xBF58476D1CE4E5B9ULL) | 1ULL;
  uint64_t WipeAdd = (nextRand(rng) ^ 0x9E3779B97F4A7C15ULL) | 1ULL;

  PreBB->getTerminator()->eraseFromParent();
  IRBuilder<> PB(PreBB);
  Value *KeyPool = loadKeyPoolSlot(PB, M, Pool, PoolSlot, "kw.sw.kp");
  Value *InitNoise = PB.CreateXor(KeyPool, ConstantInt::get(I64, WipeSeed), "kw.sw.s0");
  PB.CreateBr(LoopHdr);

  IRBuilder<> HB(LoopHdr);
  PHINode *IdxPhi = HB.CreatePHI(I64, 2, "kw.sw.i");
  PHINode *PrngPhi = HB.CreatePHI(I64, 2, "kw.sw.r");
  IdxPhi->addIncoming(ConstantInt::get(I64, 0), PreBB);
  PrngPhi->addIncoming(InitNoise, PreBB);
  HB.CreateCondBr(HB.CreateICmpULT(IdxPhi, ConstantInt::get(I64, ByteLen), "kw.sw.c"), LoopBody,
                  ContBB);

  IRBuilder<> BB(LoopBody);
  Value *Prod = BB.CreateMul(PrngPhi, ConstantInt::get(I64, WipeMul), "kw.sw.m");
  Value *NextR = BB.CreateAdd(
      BB.CreateXor(Prod, BB.CreateLShr(Prod, ConstantInt::get(I64, 13), "kw.sw.sh"), "kw.sw.x"),
      ConstantInt::get(I64, WipeAdd), "kw.sw.rn");
  Value *NoiseByte = BB.CreateTrunc(NextR, I8, "kw.sw.b");
  Value *Ptr = BB.CreateInBoundsGEP(I8, Buf, IdxPhi, "kw.sw.p");
  BB.CreateStore(NoiseByte, Ptr, true);

  Value *IdxNext = BB.CreateAdd(IdxPhi, ConstantInt::get(I64, 1), "kw.sw.in");
  IdxPhi->addIncoming(IdxNext, LoopBody);
  PrngPhi->addIncoming(NextR, LoopBody);
  BB.CreateBr(LoopHdr);
}

static Function *createInPlaceDecryptHelper(Module &M, StringRef Suffix,
                                            const StringCipherSpec &Spec) {
  LLVMContext &Ctx = M.getContext();
  Type *VoidTy = Type::getVoidTy(Ctx);
  Type *PtrTy = PointerType::getUnqual(Ctx);
  Type *I8 = Type::getInt8Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);

  FunctionType *FTy = FunctionType::get(VoidTy, {PtrTy, I64, I64, I64}, false);
  Function *Fn = Function::Create(FTy, GlobalValue::InternalLinkage,
                                  ("__kiwi_str_dec_" + Suffix).str(), &M);
  Fn->addFnAttr(Attribute::NoInline);

  auto ArgIt = Fn->arg_begin();
  Argument *BufArg = &*ArgIt++;
  Argument *LenArg = &*ArgIt++;
  Argument *KeyArg = &*ArgIt++;
  Argument *StepArg = &*ArgIt++;

  BasicBlock *EntryBB = BasicBlock::Create(Ctx, "entry", Fn);
  BasicBlock *LoopHdr = BasicBlock::Create(Ctx, "loop.hdr", Fn);
  BasicBlock *LoopBody = BasicBlock::Create(Ctx, "loop.body", Fn);
  BasicBlock *ExitBB = BasicBlock::Create(Ctx, "exit", Fn);

  IRBuilder<> EB(EntryBB);
  EB.CreateBr(LoopHdr);

  IRBuilder<> HB(LoopHdr);
  PHINode *IdxPhi = HB.CreatePHI(I64, 2, "i");
  PHINode *StPhi = HB.CreatePHI(I64, 2, "st");
  IdxPhi->addIncoming(ConstantInt::get(I64, 0), EntryBB);
  StPhi->addIncoming(KeyArg, EntryBB);
  HB.CreateCondBr(HB.CreateICmpULT(IdxPhi, LenArg, "cond"), LoopBody, ExitBB);

  IRBuilder<> BB(LoopBody);
  Value *M0 =
      BB.CreateXor(StPhi, BB.CreateLShr(StPhi, ConstantInt::get(I64, Spec.shiftA), "s1"), "m0");
  Value *M1 =
      BB.CreateXor(M0, BB.CreateLShr(StPhi, ConstantInt::get(I64, Spec.shiftB), "s2"), "m1");
  Value *IdxMix = BB.CreateMul(IdxPhi, ConstantInt::get(I64, Spec.idxMul), "im");
  Value *Mask = BB.CreateTrunc(BB.CreateAdd(M1, IdxMix, "m2"), I8, "mask");

  Value *ElemPtr = BB.CreateInBoundsGEP(I8, BufArg, IdxPhi, "p");
  LoadInst *Cur = BB.CreateLoad(I8, ElemPtr, true, "cur");
  BB.CreateStore(BB.CreateXor(Cur, Mask, "dec"), ElemPtr, true);

  Value *StNext = emitAdvanceStringCipher(BB, StPhi, StepArg, Spec);
  Value *IdxNext = BB.CreateAdd(IdxPhi, ConstantInt::get(I64, 1), "i.next");
  IdxPhi->addIncoming(IdxNext, LoopBody);
  StPhi->addIncoming(StNext, LoopBody);
  BB.CreateBr(LoopHdr);

  IRBuilder<> XB(ExitBB);
  XB.CreateRetVoid();
  return Fn;
}

static void replaceGlobalUsesInFunction(Function *Fn, GlobalVariable *GV, Value *Buf) {
  SmallVector<Instruction *, 32> ToRewrite;
  for (BasicBlock &BB : *Fn) {
    for (Instruction &I : BB) {
      for (unsigned i = 0; i < I.getNumOperands(); ++i) {
        Value *Op = I.getOperand(i);
        if (Op == GV) {
          ToRewrite.push_back(&I);
          break;
        }
        if (auto *CE = dyn_cast<ConstantExpr>(Op)) {
          SmallVector<const Constant *, 8> Stack;
          SmallPtrSet<const Constant *, 8> Vis;
          Stack.push_back(CE);
          bool MentionsGV = false;
          while (!Stack.empty()) {
            const Constant *C = Stack.pop_back_val();
            if (!Vis.insert(C).second) continue;
            if (C == GV) {
              MentionsGV = true;
              break;
            }
            for (const Use &CU : C->operands()) {
              if (auto *Sub = dyn_cast<Constant>(CU.get())) Stack.push_back(Sub);
            }
          }
          if (MentionsGV) {
            ToRewrite.push_back(&I);
            break;
          }
        }
      }
    }
  }

  for (Instruction *I : ToRewrite) {
    for (unsigned i = 0; i < I->getNumOperands(); ++i) {
      Value *Op = I->getOperand(i);
      if (Op == GV) {
        I->setOperand(i, Buf);
      } else if (auto *CE = dyn_cast<ConstantExpr>(Op)) {
        SmallVector<const Constant *, 8> Stack;
        SmallPtrSet<const Constant *, 8> Vis;
        Stack.push_back(CE);
        bool MentionsGV = false;
        while (!Stack.empty()) {
          const Constant *C = Stack.pop_back_val();
          if (!Vis.insert(C).second) continue;
          if (C == GV) {
            MentionsGV = true;
            break;
          }
          for (const Use &CU : C->operands()) {
            if (auto *Sub = dyn_cast<Constant>(CU.get())) Stack.push_back(Sub);
          }
        }
        if (MentionsGV) {
          Value *Mat = materializeConstExprWithBuf(CE, GV, Buf, I);
          I->setOperand(i, Mat);
        }
      }
    }
  }
}

}

StringEncryptResult runStringEncryption(Module &M, const PassConfig &Cfg,
                                        bool IgnoreFunctionOverrides, RuntimeKeyPool &Pool,
                                        std::mt19937_64 &rng) {
  LLVMContext &Ctx = M.getContext();
  Type *VoidTy = Type::getVoidTy(Ctx);
  Type *I8 = Type::getInt8Ty(Ctx);
  Type *I16 = Type::getInt16Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);

  StringEncryptResult Result{};
  std::vector<CtorStringTarget> CtorTargets;
  std::string Suffix = toHex64(nextRand(rng));
  StringCipherSpec CtorSpec = makeCipherSpec(rng);
  unsigned RenamedIdx = 0;

  std::vector<GlobalVariable *> CandidateGVs;
  for (GlobalVariable &GV : M.globals()) {
    CandidateGVs.push_back(&GV);
  }

  for (GlobalVariable *GVPtr : CandidateGVs) {
    GlobalVariable &GV = *GVPtr;
    if (!GV.hasInitializer() || !GV.isConstant()) continue;
    if (!GV.hasLocalLinkage()) continue;
    if (GV.hasSection() || GV.hasComdat() || GV.isThreadLocal() || GV.isExternallyInitialized())
      continue;
    if (GV.getAddressSpace() != 0) continue;
    if (Cfg.protectedGlobals.count(&GV)) continue;

    StringRef Name = GV.getName();
    if (Name.starts_with("llvm.") || Name.starts_with(".llvm.") || Name.starts_with("kw.")) {
      continue;
    }

    StringKind Kind = StringKind::CString;
    StringRef RawBytes;
    StructType *PackedStructTy = nullptr;
    bool Matched = false;

    if (auto *ArrTy = dyn_cast<ArrayType>(GV.getValueType())) {
      if (ArrTy->getElementType()->isIntegerTy(8)) {
        auto *CDS = dyn_cast<ConstantDataSequential>(GV.getInitializer());
        if (CDS && CDS->getRawDataValues().size() == ArrTy->getNumElements()) {
          StringRef Raw = CDS->getRawDataValues();
          if (CDS->isCString()) {
            if (Raw.size() >= static_cast<size_t>(Cfg.minStringLen) + 1 && Raw.size() <= 4096) {
              Kind = StringKind::CString;
              RawBytes = Raw;
              Matched = true;
            }
          } else if (CDS->isString()) {
            if (Raw.size() >= static_cast<size_t>(Cfg.minStringLen) && Raw.size() <= 4096 &&
                isMostlyPrintableUtf8(Raw)) {
              Kind = StringKind::ByteString;
              RawBytes = Raw;
              Matched = true;
            }
          }
        }
      } else if (ArrTy->getElementType()->isIntegerTy(16)) {
        auto *CDS = dyn_cast<ConstantDataSequential>(GV.getInitializer());
        if (CDS && isPrintableUtf16CString(CDS, Cfg.minStringLen)) {
          Kind = StringKind::Utf16CString;
          RawBytes = CDS->getRawDataValues();
          Matched = true;
        }
      }
    } else if (auto *STy = dyn_cast<StructType>(GV.getValueType())) {
      if (STy->getNumElements() == 1) {
        if (auto *FieldArrTy = dyn_cast<ArrayType>(STy->getElementType(0))) {
          if (FieldArrTy->getElementType()->isIntegerTy(8)) {
            if (auto *CS = dyn_cast<ConstantStruct>(GV.getInitializer())) {
              if (auto *CDS = dyn_cast<ConstantDataSequential>(CS->getOperand(0))) {
                StringRef Raw = CDS->getRawDataValues();
                if (Raw.size() == FieldArrTy->getNumElements() &&
                    Raw.size() >= static_cast<size_t>(Cfg.minStringLen) && Raw.size() <= 4096 &&
                    (CDS->isCString() || (CDS->isString() && isMostlyPrintableUtf8(Raw)))) {
                  Kind = StringKind::PackedStructString;
                  RawBytes = Raw;
                  PackedStructTy = STy;
                  Matched = true;
                }
              }
            }
          }
        }
      }
    }

    if (!Matched) continue;

    SmallPtrSet<const Value *, 32> Visited;
    bool UsedByProtected = false;
    bool UsedByTargetFn = false;
    bool UsedByExplicitExclude = false;
    classifyUsers(&GV, Cfg, IgnoreFunctionOverrides, Visited, UsedByProtected, UsedByTargetFn,
                  UsedByExplicitExclude);
    if (UsedByProtected) continue;

    if (!Cfg.encryptAllStrings) {
      if (Cfg.mode == TargetMode::All && Cfg.passes.str) {
        if (UsedByExplicitExclude && !UsedByTargetFn) continue;
      } else {
        if (!UsedByTargetFn) continue;
      }
    }

    ensureRuntimeKeyPool(M, Pool, rng);
    unsigned PoolSlot = static_cast<unsigned>(nextRand(rng) % RuntimeKeyPool::kNumSlots);
    uint64_t PoolKey = Pool.Values[PoolSlot];

    Type *ElemTy = (Kind == StringKind::Utf16CString) ? I16 : I8;
    uint64_t ElemBytes = (Kind == StringKind::Utf16CString) ? 2ULL : 1ULL;
    uint64_t NumElems = static_cast<uint64_t>(RawBytes.size()) / ElemBytes;

    std::vector<PerLoadSite> LoadSites;
    std::vector<Instruction *> CleanupInsts;
    if (Cfg.stackStrings &&
        analyzePerLoadMode(&GV, M, Cfg, IgnoreFunctionOverrides, NumElems, ElemTy, LoadSites,
                           CleanupInsts)) {
      uint64_t PermP = pickCoprime(NumElems, rng);
      uint64_t PermOff = nextRand(rng) % NumElems;
      uint64_t Salt64 = nextRand(rng) | 1ULL;
      uint64_t IdxMul = (nextRand(rng) ^ 0x9E3779B97F4A7C15ULL) | 1ULL;

      if (Kind == StringKind::Utf16CString) {
        std::vector<uint16_t> Plain16(NumElems);
        std::memcpy(Plain16.data(), RawBytes.data(), RawBytes.size());
        std::vector<uint16_t> Enc16(NumElems, 0);
        for (uint64_t i = 0; i < NumElems; ++i) {
          uint64_t Slot = (i * PermP + PermOff) % NumElems;
          uint64_t H = (PoolKey ^ Salt64) + (i * IdxMul);
          H ^= (H >> 17);
          Enc16[Slot] = static_cast<uint16_t>(Plain16[i] ^ (H & 0xFFFFu));
        }
        GV.setInitializer(ConstantDataArray::get(Ctx, ArrayRef<uint16_t>(Enc16)));
      } else {
        std::vector<uint8_t> Enc8(NumElems, 0);
        for (uint64_t i = 0; i < NumElems; ++i) {
          uint64_t Slot = (i * PermP + PermOff) % NumElems;
          uint64_t H = (PoolKey ^ Salt64) + (i * IdxMul);
          H ^= (H >> 17);
          Enc8[Slot] = static_cast<uint8_t>(static_cast<uint8_t>(RawBytes[i]) ^ (H & 0xFFu));
        }
        if (Kind == StringKind::PackedStructString) {
          Constant *EncArr = ConstantDataArray::get(Ctx, ArrayRef<uint8_t>(Enc8));
          GV.setInitializer(ConstantStruct::get(PackedStructTy, {EncArr}));
        } else {
          GV.setInitializer(ConstantDataArray::get(Ctx, ArrayRef<uint8_t>(Enc8)));
        }
      }

      GV.setUnnamedAddr(GlobalValue::UnnamedAddr::None);
      GV.setName("kw.str.p." + Suffix.substr(0, 8) + "." + std::to_string(RenamedIdx++));

      for (const PerLoadSite &Site : LoadSites) {
        IRBuilder<> B(Site.LI);
        Value *Idx64 = nullptr;
        if (Site.DynIdx) {
          Idx64 = B.CreateSExtOrTrunc(Site.DynIdx, I64, "kw.sp.i");
          if (Site.ConstElemIdx != 0) {
            Idx64 = B.CreateAdd(Idx64, ConstantInt::get(I64, Site.ConstElemIdx), "kw.sp.io");
          }
        } else {
          Idx64 = ConstantInt::get(I64, Site.ConstElemIdx);
        }
        Value *PermIdx = B.CreateURem(
            B.CreateAdd(B.CreateMul(Idx64, ConstantInt::get(I64, PermP), "kw.sp.pm"),
                        ConstantInt::get(I64, PermOff), "kw.sp.po"),
            ConstantInt::get(I64, NumElems), "kw.sp.pi");
        Value *ElemPtr = B.CreateInBoundsGEP(ElemTy, &GV, PermIdx, "kw.sp.ptr");
        LoadInst *EncVal = B.CreateLoad(ElemTy, ElemPtr, Site.LI->isVolatile(), "kw.sp.enc");
        EncVal->setAlignment(Site.LI->getAlign());

        Value *Key64 = loadKeyPoolSlot(B, M, Pool, PoolSlot, "kw.sp.k");
        Value *H = B.CreateAdd(B.CreateXor(Key64, ConstantInt::get(I64, Salt64), "kw.sp.ks"),
                               B.CreateMul(Idx64, ConstantInt::get(I64, IdxMul), "kw.sp.im"),
                               "kw.sp.h");
        Value *H2 = B.CreateXor(H, B.CreateLShr(H, ConstantInt::get(I64, 17), "kw.sp.hs"),
                                "kw.sp.h2");
        Value *Mask = B.CreateTrunc(H2, ElemTy, "kw.sp.m");
        Value *Dec = B.CreateXor(EncVal, Mask, "kw.sp.dec");

        Site.LI->replaceAllUsesWith(Dec);
        Site.LI->eraseFromParent();
      }

      for (auto It = CleanupInsts.rbegin(); It != CleanupInsts.rend(); ++It) {
        if ((*It)->use_empty()) {
          (*It)->eraseFromParent();
        }
      }
      ++Result.perLoadEncrypted;
      continue;
    }

    std::vector<FunctionStackPlan> StackPlans;
    bool UseStack = analyzeNonEscapingStackUses(&GV, M, Cfg, IgnoreFunctionOverrides,
                                                static_cast<uint64_t>(RawBytes.size()), StackPlans);

    StringCipherSpec SiteSpec = UseStack ? makeCipherSpec(rng) : CtorSpec;
    uint64_t Key0 = nextRand(rng) | 1ULL;
    uint64_t Step = (nextRand(rng) | 1ULL) ^ 0x9E3779B97F4A7C15ULL;

    std::vector<uint8_t> Enc(RawBytes.size());
    uint64_t State = Key0;
    for (size_t i = 0; i < RawBytes.size(); ++i) {
      uint64_t RawMask = (State ^ (State >> SiteSpec.shiftA) ^ (State >> SiteSpec.shiftB)) +
                         (static_cast<uint64_t>(i) * SiteSpec.idxMul);
      uint8_t Mask = static_cast<uint8_t>(RawMask & 0xFFu);
      Enc[i] = static_cast<uint8_t>(RawBytes[i]) ^ Mask;
      State = advanceStringCipher(State, Step, SiteSpec);
    }

    if (Kind == StringKind::Utf16CString) {
      std::vector<uint16_t> Enc16(Enc.size() / 2);
      std::memcpy(Enc16.data(), Enc.data(), Enc.size());
      GV.setInitializer(ConstantDataArray::get(Ctx, ArrayRef<uint16_t>(Enc16)));
    } else if (Kind == StringKind::PackedStructString) {
      Constant *EncArr = ConstantDataArray::get(Ctx, ArrayRef<uint8_t>(Enc));
      GV.setInitializer(ConstantStruct::get(PackedStructTy, {EncArr}));
    } else {
      GV.setInitializer(ConstantDataArray::get(Ctx, ArrayRef<uint8_t>(Enc)));
    }

    GV.setUnnamedAddr(GlobalValue::UnnamedAddr::None);
    GV.setName("kw.str." + Suffix.substr(0, 8) + "." + std::to_string(RenamedIdx++));

    if (UseStack) {
      ArrayType *BufTy = ArrayType::get(I8, RawBytes.size());
      Align ReqAlign = std::max(Align(16), GV.getAlign().valueOrOne());

      for (FunctionStackPlan &Plan : StackPlans) {
        Function *Fn = Plan.Fn;
        IRBuilder<> EntryB(&Fn->getEntryBlock(), Fn->getEntryBlock().getFirstInsertionPt());
        AllocaInst *StackBuf = EntryB.CreateAlloca(BufTy, nullptr, "kw.str.buf");
        StackBuf->setAlignment(ReqAlign);

        if (Plan.DirectCallsOnly && !Plan.DirectCalls.empty()) {
          for (CallInst *CI : Plan.DirectCalls) {
            emitInlineDecryptLoop(CI, M, StackBuf, &GV, static_cast<uint64_t>(RawBytes.size()),
                                  Key0, Step, PoolSlot, Pool, SiteSpec);
            CI->setTailCallKind(CallInst::TCK_None);
            for (unsigned idx = 0; idx < CI->arg_size(); ++idx) {
              if (CI->getArgOperand(idx) == &GV) {
                CI->setArgOperand(idx, StackBuf);
              }
            }
            if (Instruction *NextInst = CI->getNextNode()) {
              emitInlineNoiseWipeLoop(NextInst, M, StackBuf,
                                      static_cast<uint64_t>(RawBytes.size()), PoolSlot, Pool, rng);
            }
          }
        } else {
          replaceGlobalUsesInFunction(Fn, &GV, StackBuf);
          for (BasicBlock &FBB : *Fn) {
            for (Instruction &FI : FBB) {
              if (auto *FCI = dyn_cast<CallInst>(&FI)) {
                if (!FCI->isMustTailCall()) {
                  FCI->setTailCallKind(CallInst::TCK_None);
                }
              }
            }
          }

          BasicBlock &Entry = Fn->getEntryBlock();
          Instruction *DecryptPt = nullptr;
          for (Instruction &I : Entry) {
            if (isa<AllocaInst>(&I) || isa<PHINode>(&I)) continue;
            DecryptPt = &I;
            break;
          }
          if (DecryptPt) {
            emitInlineDecryptLoop(DecryptPt, M, StackBuf, &GV,
                                  static_cast<uint64_t>(RawBytes.size()), Key0, Step, PoolSlot,
                                  Pool, SiteSpec);
          }

          std::vector<Instruction *> Exits;
          for (BasicBlock &BB : *Fn) {
            Instruction *T = BB.getTerminator();
            if (isa<ReturnInst>(T) || isa<ResumeInst>(T)) {
              Exits.push_back(T);
            }
          }
          for (Instruction *ExitI : Exits) {
            emitInlineNoiseWipeLoop(ExitI, M, StackBuf, static_cast<uint64_t>(RawBytes.size()),
                                    PoolSlot, Pool, rng);
          }
        }
      }
      ++Result.stackEncrypted;
    } else {
      GV.setConstant(false);
      CtorTargets.push_back(
          {&GV, static_cast<uint64_t>(RawBytes.size()), Key0, Step, PoolSlot});
    }
  }

  if (!CtorTargets.empty()) {
    ensureRuntimeKeyPool(M, Pool, rng);
    auto *OnceGV = new GlobalVariable(M, I8, false, GlobalValue::InternalLinkage,
                                      ConstantInt::get(I8, 0), "kw.str.once." + Suffix);
    OnceGV->setAlignment(Align(1));

    Function *DecHelper = createInPlaceDecryptHelper(M, Suffix, CtorSpec);
    Result.decryptHelpers.push_back(DecHelper);

    FunctionType *InitFTy = FunctionType::get(VoidTy, false);
    Function *InitFn = Function::Create(InitFTy, GlobalValue::InternalLinkage,
                                        "__kiwi_str_init_" + Suffix, &M);
    InitFn->addFnAttr(Attribute::NoInline);
    Result.decryptHelpers.push_back(InitFn);

    BasicBlock *EntryBB = BasicBlock::Create(Ctx, "entry", InitFn);
    BasicBlock *TryLockBB = BasicBlock::Create(Ctx, "trylock", InitFn);
    BasicBlock *RunBB = BasicBlock::Create(Ctx, "decrypt", InitFn);
    BasicBlock *SpinBB = BasicBlock::Create(Ctx, "spin", InitFn);
    BasicBlock *DoneBB = BasicBlock::Create(Ctx, "done", InitFn);

    IRBuilder<> EB(EntryBB);
    LoadInst *InitSt = EB.CreateLoad(I8, OnceGV, "st");
    InitSt->setAtomic(AtomicOrdering::Acquire);
    InitSt->setAlignment(Align(1));
    EB.CreateCondBr(EB.CreateICmpEQ(InitSt, ConstantInt::get(I8, 2), "is_done"), DoneBB,
                    TryLockBB);

    IRBuilder<> TB(TryLockBB);
    AtomicCmpXchgInst *CX = TB.CreateAtomicCmpXchg(
        OnceGV, ConstantInt::get(I8, 0), ConstantInt::get(I8, 1), MaybeAlign(1),
        AtomicOrdering::AcquireRelease, AtomicOrdering::Acquire);
    Value *Won = TB.CreateExtractValue(CX, 1, "won");
    TB.CreateCondBr(Won, RunBB, SpinBB);

    IRBuilder<> RB(RunBB);
    for (const CtorStringTarget &T : CtorTargets) {
      uint64_t PoolVal = Pool.Values[T.PoolSlot];
      Value *KeyPool = loadKeyPoolSlot(RB, M, Pool, T.PoolSlot, "kp");
      Value *KeyVal = RB.CreateXor(KeyPool, ConstantInt::get(I64, T.Key0 ^ PoolVal), "k");
      Value *StepVal = RB.CreateXor(KeyPool, ConstantInt::get(I64, T.Step ^ PoolVal), "s");
      RB.CreateCall(DecHelper, {T.GV, ConstantInt::get(I64, T.ByteLen), KeyVal, StepVal});
    }
    StoreInst *DoneSt = RB.CreateStore(ConstantInt::get(I8, 2), OnceGV);
    DoneSt->setAtomic(AtomicOrdering::Release);
    DoneSt->setAlignment(Align(1));
    RB.CreateBr(DoneBB);

    IRBuilder<> SB(SpinBB);
    LoadInst *SpinSt = SB.CreateLoad(I8, OnceGV, "spin.st");
    SpinSt->setAtomic(AtomicOrdering::Acquire);
    SpinSt->setAlignment(Align(1));
    SB.CreateCondBr(SB.CreateICmpEQ(SpinSt, ConstantInt::get(I8, 2), "spin.done"), DoneBB, SpinBB);

    IRBuilder<> DB(DoneBB);
    DB.CreateRetVoid();

    appendToGlobalCtors(M, InitFn, 101);
    Result.ctorEncrypted = static_cast<unsigned>(CtorTargets.size());
  }

  return Result;
}

}
