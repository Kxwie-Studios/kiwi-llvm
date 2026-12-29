#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DerivedTypes.h"
#include "llvm/IR/InlineAsm.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/Support/Alignment.h"
#include "llvm/Transforms/Utils/BasicBlockUtils.h"
#include "llvm/Transforms/Utils/ModuleUtils.h"
#if LLVM_VERSION_MAJOR >= 17
#include "llvm/TargetParser/Triple.h"
#else
#include "llvm/ADT/Triple.h"
#endif

#include <cstdio>
#include <vector>

using namespace llvm;

namespace kiwi_llvm {

uint64_t nextRand(std::mt19937_64 &rng) { return rng(); }

uint64_t splitmix64(uint64_t x) {
  x += 0x9E3779B97F4A7C15ULL;
  x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL;
  x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL;
  x ^= (x >> 31);
  return x ? x : 0x9E3779B97F4A7C15ULL;
}

uint64_t fnv1a64(StringRef S) {
  uint64_t h = 0xCBF29CE484222325ULL;
  for (unsigned char c : S) {
    h ^= static_cast<uint64_t>(c);
    h *= 0x100000001B3ULL;
  }
  return h;
}

uint64_t modInv64(uint64_t oddVal) {
  uint64_t inv = 1;
  for (int i = 0; i < 6; ++i) {
    inv *= 2ULL - oddVal * inv;
  }
  return inv;
}

std::string toHex64(uint64_t v) {
  char buf[17];
  std::snprintf(buf, sizeof(buf), "%016llx", static_cast<unsigned long long>(v));
  return std::string(buf);
}

StringRef moduleBasename(const Module &M) {
  StringRef Src = M.getSourceFileName();
  if (Src.empty()) {
    Src = M.getModuleIdentifier();
  }
  size_t Pos = Src.find_last_of("/\\");
  if (Pos != StringRef::npos && Pos + 1 < Src.size()) {
    return Src.substr(Pos + 1);
  }
  return Src;
}

bool supportsRegAsmBarrier(const Module &M) {
  Triple TT(M.getTargetTriple());
  return TT.getArch() == Triple::x86_64 || TT.isAArch64() || TT.isRISCV64();
}

static bool isLegalSimdIntVector(FixedVectorType *FVTy, unsigned &TotalBitsOut) {
  if (!FVTy || !FVTy->getElementType()->isIntegerTy()) return false;
  unsigned ElemBits = FVTy->getElementType()->getIntegerBitWidth();
  if (ElemBits != 8 && ElemBits != 16 && ElemBits != 32 && ElemBits != 64) {
    return false;
  }
  TotalBitsOut = FVTy->getNumElements() * ElemBits;
  return TotalBitsOut == 64 || TotalBitsOut == 128;
}

static const char *asmConstraintForType(const Module &M, Type *Ty) {
  if (!Ty) return nullptr;
  Triple TT(M.getTargetTriple());
  bool IsX64 = TT.getArch() == Triple::x86_64;
  bool IsArm64 = TT.isAArch64();
  bool IsRiscv64 = TT.isRISCV64();
  if (!IsX64 && !IsArm64 && !IsRiscv64) {
    return nullptr;
  }
  if (Ty->isPointerTy()) {
    return "=r,0";
  }
  if (Ty->isIntegerTy()) {
    unsigned Bits = Ty->getIntegerBitWidth();
    unsigned PtrBits = M.getDataLayout().getPointerSizeInBits(0);
    if (PtrBits == 0) PtrBits = 64;
    return (Bits >= 8 && Bits <= PtrBits) ? "=r,0" : nullptr;
  }
  if (auto *FVTy = dyn_cast<FixedVectorType>(Ty)) {
    unsigned TotalBits = 0;
    if (isLegalSimdIntVector(FVTy, TotalBits)) {
      // On x86_64, the 'x' constraint maps to VR128 (SSE2 XMM registers), so
      // only 128-bit integer vectors (<16xi8>/<8xi16>/<4xi32>/<2xi64>) can be
      // allocated directly. 64-bit vectors are handled in insertOpaqueBarrier
      // via an i64 bitcast through "=r,0".
      if (IsX64) return (TotalBits == 128) ? "=x,0" : nullptr;
      if (IsArm64) return "=w,0";
    }
  }
  return nullptr;
}

bool supportsRegAsmBarrierForType(const Module &M, Type *Ty) {
  if (asmConstraintForType(M, Ty) != nullptr) return true;
  Triple TT(M.getTargetTriple());
  if (TT.getArch() == Triple::x86_64) {
    if (auto *FVTy = dyn_cast_or_null<FixedVectorType>(Ty)) {
      unsigned TotalBits = 0;
      return isLegalSimdIntVector(FVTy, TotalBits) && TotalBits == 64;
    }
  }
  return false;
}

Value *insertOpaqueBarrier(IRBuilder<> &B, Module &M, Value *V, const Twine &Name) {
  Type *Ty = V->getType();
  Triple TT(M.getTargetTriple());
  if (TT.getArch() == Triple::x86_64) {
    if (auto *FVTy = dyn_cast<FixedVectorType>(Ty)) {
      unsigned TotalBits = 0;
      if (isLegalSimdIntVector(FVTy, TotalBits) && TotalBits == 64) {
        Type *I64 = Type::getInt64Ty(M.getContext());
        Value *AsInt = B.CreateBitCast(V, I64, Name + ".i64");
        FunctionType *AsmTy = FunctionType::get(I64, {I64}, false);
        InlineAsm *IA = InlineAsm::get(AsmTy, "", "=r,0", true);
        Value *Bar = B.CreateCall(AsmTy, IA, {AsInt}, Name + ".bar");
        return B.CreateBitCast(Bar, Ty, Name);
      }
      // Guard against functions compiled with -sse/-sse2 target-features.
      if (BasicBlock *BB = B.GetInsertBlock()) {
        if (Function *Fn = BB->getParent()) {
          if (Fn->hasFnAttribute("target-features")) {
            StringRef Feats = Fn->getFnAttribute("target-features").getValueAsString();
            if (Feats.contains("-sse2") || Feats.contains("-sse,") || Feats.ends_with("-sse")) {
              return V;
            }
          }
        }
      }
    }
  }
  const char *Constraint = asmConstraintForType(M, Ty);
  if (!Constraint) {
    return V;
  }
  FunctionType *AsmTy = FunctionType::get(Ty, {Ty}, false);
  InlineAsm *IA = InlineAsm::get(AsmTy, "", Constraint, true);
  return B.CreateCall(AsmTy, IA, {V}, Name);
}

static uint64_t rotl64Host(uint64_t v, unsigned r) {
  r &= 63u;
  return r ? ((v << r) | (v >> (64u - r))) : v;
}

static Value *createRotr64(IRBuilder<> &B, Value *V, unsigned r) {
  r &= 63u;
  if (r == 0) return V;
  Type *I64 = V->getType();
  Value *R = B.CreateLShr(V, ConstantInt::get(I64, r), "kw.rr.r");
  Value *L = B.CreateShl(V, ConstantInt::get(I64, 64u - r), "kw.rr.l");
  return B.CreateOr(R, L, "kw.rr.o");
}

GlobalVariable *getOrCreateObfGlobal(Module &M, Type *Ty, uint64_t InitVal, StringRef Prefix) {
  uint64_t Tag = splitmix64(InitVal ^ fnv1a64(Prefix) ^ 0xA5B4C3D2E1F01234ULL);
  std::string Name = (Prefix + "." + toHex64(Tag)).str();
  if (auto *Existing = M.getNamedGlobal(Name)) {
    if (Existing->getValueType() == Ty && Existing->hasInternalLinkage()) {
      return Existing;
    }
    Tag = splitmix64(Tag ^ 0x517CC1B727220A95ULL);
    Name = (Prefix + "." + toHex64(Tag)).str();
  }
  auto *GV = new GlobalVariable(M, Ty, false, GlobalValue::InternalLinkage,
                                ConstantInt::get(Ty, InitVal), Name);
  GV->setAlignment(Align(8));
  return GV;
}

GlobalVariable *getOrCreateRuntimeKeyGlobal(Module &M, Type *Ty, uint64_t TargetVal,
                                            StringRef Prefix,
                                            std::vector<RuntimeKeySlot> &KeySlots,
                                            std::mt19937_64 &rng) {
  uint64_t DummyVal = nextRand(rng) | 1ULL;
  if (DummyVal == TargetVal) {
    DummyVal ^= 0xA5A55A5A3C3CC3C3ULL;
  }
  uint64_t Tag = splitmix64(TargetVal ^ fnv1a64(Prefix) ^ 0xC6A4A7935BD1E995ULL);
  std::string Name = (Prefix + "." + toHex64(Tag)).str();
  while (M.getNamedGlobal(Name)) {
    Tag = splitmix64(Tag ^ 0x517CC1B727220A95ULL);
    Name = (Prefix + "." + toHex64(Tag)).str();
  }
  auto *GV = new GlobalVariable(M, Ty, false, GlobalValue::InternalLinkage,
                                ConstantInt::get(Ty, DummyVal), Name);
  GV->setAlignment(Align(8));
  KeySlots.push_back({GV, TargetVal});
  return GV;
}

Function *emitRuntimeKeyInit(Module &M, const std::vector<RuntimeKeySlot> &KeySlots,
                             std::mt19937_64 &rng) {
  if (KeySlots.empty()) return nullptr;
  LLVMContext &Ctx = M.getContext();
  Type *VoidTy = Type::getVoidTy(Ctx);
  Type *I8 = Type::getInt8Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);
  std::string Suffix = toHex64(nextRand(rng));

  auto *OnceGV = new GlobalVariable(M, I8, false, GlobalValue::InternalLinkage,
                                    ConstantInt::get(I8, 0), "kw.key.once." + Suffix);
  OnceGV->setAlignment(Align(1));

  FunctionType *InitFTy = FunctionType::get(VoidTy, false);
  Function *InitFn = Function::Create(InitFTy, GlobalValue::InternalLinkage,
                                      "__kiwi_key_init_" + Suffix, &M);
  InitFn->addFnAttr(Attribute::NoInline);
  InitFn->addFnAttr("kiwi.obfuscated");

  BasicBlock *EntryBB = BasicBlock::Create(Ctx, "entry", InitFn);
  BasicBlock *TryLockBB = BasicBlock::Create(Ctx, "trylock", InitFn);
  BasicBlock *RunBB = BasicBlock::Create(Ctx, "derive", InitFn);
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
  for (const RuntimeKeySlot &Slot : KeySlots) {
    uint64_t V = Slot.TargetVal;
    unsigned Form = static_cast<unsigned>(nextRand(rng) % 3u);
    Value *Derived = nullptr;
    if (Form == 0) {
      unsigned R = 5u + static_cast<unsigned>(nextRand(rng) % 53u);
      uint64_t S1 = nextRand(rng) | 1ULL;
      uint64_t S2 = nextRand(rng) | 1ULL;
      uint64_t S0 = rotl64Host(V ^ S2, R) ^ S1;
      Value *B0 = insertOpaqueBarrier(RB, M, ConstantInt::get(I64, S0), "kw.ks0");
      Value *B1 = insertOpaqueBarrier(RB, M, ConstantInt::get(I64, S1), "kw.ks1");
      Value *X = RB.CreateXor(B0, B1, "kw.kx");
      Derived = RB.CreateXor(createRotr64(RB, X, R), ConstantInt::get(I64, S2), "kw.kd");
    } else if (Form == 1) {
      uint64_t Mul = nextRand(rng) | 1ULL;
      uint64_t Inv = modInv64(Mul);
      uint64_t S1 = nextRand(rng) | 1ULL;
      uint64_t S2 = nextRand(rng) | 1ULL;
      uint64_t S0 = (V ^ S1) * Mul + S2;
      Value *B0 = insertOpaqueBarrier(RB, M, ConstantInt::get(I64, S0), "kw.ks0");
      Value *B2 = insertOpaqueBarrier(RB, M, ConstantInt::get(I64, S2), "kw.ks2");
      Value *Diff = RB.CreateSub(B0, B2, "kw.ksub");
      Value *Prod = RB.CreateMul(Diff, ConstantInt::get(I64, Inv), "kw.kmul");
      Derived = RB.CreateXor(Prod, ConstantInt::get(I64, S1), "kw.kd");
    } else {
      unsigned R = 5u + static_cast<unsigned>(nextRand(rng) % 53u);
      uint64_t S1 = nextRand(rng) | 1ULL;
      uint64_t S2 = nextRand(rng) | 1ULL;
      uint64_t S0 = (rotl64Host(V, R) + S1) ^ S2;
      Value *B0 = insertOpaqueBarrier(RB, M, ConstantInt::get(I64, S0), "kw.ks0");
      Value *B1 = insertOpaqueBarrier(RB, M, ConstantInt::get(I64, S1), "kw.ks1");
      Value *X = RB.CreateSub(RB.CreateXor(B0, ConstantInt::get(I64, S2), "kw.kx"), B1, "kw.ksub");
      Derived = createRotr64(RB, X, R);
    }
    if (Slot.GV->getValueType() != I64) {
      Derived = RB.CreateTruncOrBitCast(Derived, Slot.GV->getValueType(), "kw.kcast");
    }
    RB.CreateStore(Derived, Slot.GV, true);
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

  appendToGlobalCtors(M, InitFn, 100);
  return InitFn;
}

Value *createRotl32(IRBuilder<> &B, Value *V, unsigned Shift) {
  Shift &= 31u;
  if (Shift == 0) return V;
  Type *I32 = V->getType();
  Value *L = B.CreateShl(V, ConstantInt::get(I32, Shift), "kw.rl.l");
  Value *R = B.CreateLShr(V, ConstantInt::get(I32, 32u - Shift), "kw.rl.r");
  return B.CreateOr(L, R, "kw.rl.o");
}

bool isBlockInCycle(const BasicBlock *Target) {
  SmallPtrSet<const BasicBlock *, 32> Visited;
  SmallVector<const BasicBlock *, 32> Worklist;
  const Instruction *Term = Target->getTerminator();
  if (!Term) return false;
  for (unsigned i = 0; i < Term->getNumSuccessors(); ++i) {
    const BasicBlock *Succ = Term->getSuccessor(i);
    if (Succ == Target) return true;
    if (Visited.insert(Succ).second) {
      Worklist.push_back(Succ);
    }
  }
  while (!Worklist.empty()) {
    const BasicBlock *Cur = Worklist.pop_back_val();
    const Instruction *CurTerm = Cur->getTerminator();
    if (!CurTerm) continue;
    for (unsigned i = 0; i < CurTerm->getNumSuccessors(); ++i) {
      const BasicBlock *Succ = CurTerm->getSuccessor(i);
      if (Succ == Target) return true;
      if (Visited.insert(Succ).second) {
        Worklist.push_back(Succ);
      }
    }
  }
  return false;
}

static bool isUnsafeTypeForDemotion(Type *Ty) {
  if (!Ty || Ty->isVoidTy()) return false;
  if (Ty->isTokenTy() || Ty->isTargetExtTy() || !Ty->isSized()) return true;
  return false;
}

bool prepareAndValidateForCFG(Function &F, bool &OutModified) {
  if (F.isDeclaration() || F.empty()) return false;
  if (F.isPresplitCoroutine()) return false;

  for (const Argument &Arg : F.args()) {
    if (Arg.hasAttribute(Attribute::SwiftError) || Arg.hasAttribute(Attribute::SwiftAsync) ||
        Arg.hasAttribute(Attribute::InAlloca) || Arg.hasAttribute(Attribute::Preallocated)) {
      return false;
    }
    if (isUnsafeTypeForDemotion(Arg.getType())) return false;
  }

  for (BasicBlock &BB : F) {
    if (BB.isEHPad() || BB.hasAddressTaken()) return false;
    const Instruction *Term = BB.getTerminator();
    if (!Term) return false;
    if (isa<InvokeInst>(Term) || isa<CallBrInst>(Term) || isa<CatchSwitchInst>(Term) ||
        isa<CatchReturnInst>(Term) || isa<CleanupReturnInst>(Term) ||
        isa<IndirectBrInst>(Term) || isa<ResumeInst>(Term)) {
      return false;
    }
    for (Instruction &I : BB) {
      if (I.isEHPad() || isUnsafeTypeForDemotion(I.getType())) return false;
      for (const Use &U : I.operands()) {
        if (isUnsafeTypeForDemotion(U->getType())) return false;
      }
      if (auto *CB = dyn_cast<CallBase>(&I)) {
        if (isa<InvokeInst>(CB) || isa<CallBrInst>(CB)) return false;
        if (CB->isMustTailCall() || CB->hasFnAttr(Attribute::ReturnsTwice)) return false;
        if (CB->countOperandBundlesOfType(LLVMContext::OB_preallocated) > 0) return false;
        for (unsigned idx = 0; idx < CB->arg_size(); ++idx) {
          if (CB->paramHasAttr(idx, Attribute::InAlloca) ||
              CB->paramHasAttr(idx, Attribute::Preallocated) ||
              CB->paramHasAttr(idx, Attribute::SwiftError) ||
              CB->paramHasAttr(idx, Attribute::SwiftAsync)) {
            return false;
          }
        }
        if (auto *II = dyn_cast<IntrinsicInst>(CB)) {
          auto ID = II->getIntrinsicID();
          if (ID == Intrinsic::stacksave || ID == Intrinsic::stackrestore ||
              ID == Intrinsic::experimental_deoptimize) {
            return false;
          }
        }
      }
      if (auto *AI = dyn_cast<AllocaInst>(&I)) {
        if (AI->isUsedWithInAlloca() || AI->isSwiftError()) return false;
      }
    }
  }

  if (EliminateUnreachableBlocks(F)) {
    OutModified = true;
  }

  BasicBlock &Entry = F.getEntryBlock();
  std::vector<AllocaInst *> safeHoistAllocas;

  for (BasicBlock &BB : F) {
    bool seenNonAllocaInEntry = false;
    for (Instruction &I : BB) {
      if (auto *AI = dyn_cast<AllocaInst>(&I)) {
        if (&BB != &Entry) {
          if (!isa<ConstantInt>(AI->getArraySize()) || isBlockInCycle(&BB)) {
            return false;
          }
          safeHoistAllocas.push_back(AI);
        } else if (seenNonAllocaInEntry) {
          if (AI->isStaticAlloca()) {
            safeHoistAllocas.push_back(AI);
          } else {
            return false;
          }
        }
      } else if (&BB == &Entry && !isa<PHINode>(&I)) {
        seenNonAllocaInEntry = true;
      }
    }
  }

  for (AllocaInst *AI : safeHoistAllocas) {
    AI->moveBefore(Entry, Entry.getFirstInsertionPt());
    OutModified = true;
  }

  return true;
}

bool isPureCloneableInstruction(const Instruction &I) {
  if (I.isTerminator() || I.isEHPad() || I.mayHaveSideEffects() || I.mayReadFromMemory()) {
    return false;
  }
  if (isa<CallBase>(&I) || isa<StoreInst>(&I) || isa<AllocaInst>(&I) ||
      isa<AtomicRMWInst>(&I) || isa<AtomicCmpXchgInst>(&I) || isa<FenceInst>(&I) ||
      isa<PHINode>(&I) || isa<VAArgInst>(&I)) {
    return false;
  }
  if (isUnsafeTypeForDemotion(I.getType())) return false;
  return true;
}

}
