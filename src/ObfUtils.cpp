#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/InlineAsm.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/Support/Alignment.h"
#include "llvm/Transforms/Utils/BasicBlockUtils.h"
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

bool supportsRegAsmBarrierForType(const Module &M, Type *Ty) {
  if (!Ty) return false;
  Triple TT(M.getTargetTriple());
  if (TT.getArch() != Triple::x86_64 && !TT.isAArch64() && !TT.isRISCV64()) {
    return false;
  }
  if (Ty->isPointerTy()) {
    return true;
  }
  if (!Ty->isIntegerTy()) {
    return false;
  }
  unsigned Bits = Ty->getIntegerBitWidth();
  unsigned PtrBits = M.getDataLayout().getPointerSizeInBits(0);
  if (PtrBits == 0) PtrBits = 64;
  return Bits >= 8 && Bits <= PtrBits;
}

Value *insertOpaqueBarrier(IRBuilder<> &B, Module &M, Value *V, const Twine &Name) {
  Type *Ty = V->getType();
  if (!supportsRegAsmBarrierForType(M, Ty)) {
    return V;
  }
  FunctionType *AsmTy = FunctionType::get(Ty, {Ty}, false);
  InlineAsm *IA = InlineAsm::get(AsmTy, "", "=r,0", true);
  return B.CreateCall(AsmTy, IA, {V}, Name);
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
