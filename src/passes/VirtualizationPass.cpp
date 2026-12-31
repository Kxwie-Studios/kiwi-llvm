#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/IR/CallingConv.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/DebugInfo.h"
#include "llvm/IR/GetElementPtrTypeIterator.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Operator.h"
#include "llvm/Support/Alignment.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

using namespace llvm;

namespace kiwi_llvm {

namespace {

enum VmOp : uint8_t {
  VM_LOAD_IMM = 0,
  VM_MOV_REG,
  VM_MOV_PTR,
  VM_ADD,
  VM_SUB,
  VM_MUL,
  VM_UDIV,
  VM_SDIV,
  VM_UREM,
  VM_SREM,
  VM_XOR,
  VM_AND,
  VM_OR,
  VM_SHL,
  VM_LSHR,
  VM_ASHR,
  VM_ZEXT,
  VM_SEXT,
  VM_TRUNC,
  VM_ICMP,
  VM_ICMP_PTR,
  VM_SELECT_REG,
  VM_SELECT_PTR,
  VM_LOAD8,
  VM_LOAD16,
  VM_LOAD32,
  VM_LOAD64,
  VM_LOAD_PTR,
  VM_STORE8,
  VM_STORE16,
  VM_STORE32,
  VM_STORE64,
  VM_STORE_PTR,
  VM_GEP_PTR,
  VM_JMP,
  VM_JZ,
  VM_JNZ,
  VM_RET,
  VM_CALL_HOST,
  VM_ADD_MUL,
  VM_XOR_ROTL,
  VM_LOAD_XOR,
  VM_NUM_OPS
};

static constexpr unsigned kTableSlots = 64;

static int widthCodeForType(Type *Ty) {
  if (!Ty || !Ty->isIntegerTy()) return -1;
  switch (Ty->getIntegerBitWidth()) {
  case 1: return 0;
  case 8: return 1;
  case 16: return 2;
  case 32: return 3;
  case 64: return 4;
  default: return -1;
  }
}

static bool isVmPtrType(Type *Ty) {
  if (!Ty || !Ty->isPointerTy()) return false;
  return cast<PointerType>(Ty)->getAddressSpace() == 0;
}

static bool isVmScalarType(Type *Ty) {
  return widthCodeForType(Ty) >= 0 || isVmPtrType(Ty);
}

static bool isVmReturnType(Type *Ty) {
  return Ty->isVoidTy() || isVmScalarType(Ty);
}

static int icmpPredCode(ICmpInst::Predicate P) {
  switch (P) {
  case ICmpInst::ICMP_EQ: return 0;
  case ICmpInst::ICMP_NE: return 1;
  case ICmpInst::ICMP_ULT: return 2;
  case ICmpInst::ICMP_ULE: return 3;
  case ICmpInst::ICMP_UGT: return 4;
  case ICmpInst::ICMP_UGE: return 5;
  case ICmpInst::ICMP_SLT: return 6;
  case ICmpInst::ICMP_SLE: return 7;
  case ICmpInst::ICMP_SGT: return 8;
  case ICmpInst::ICMP_SGE: return 9;
  default: return -1;
  }
}

static bool isSupportedConstPtr(const Constant *C, SmallPtrSetImpl<const Constant *> &Vis) {
  if (!C || !Vis.insert(C).second) return true;
  if (isa<ConstantPointerNull>(C) || isa<UndefValue>(C) || isa<GlobalValue>(C)) return true;
  if (auto *CE = dyn_cast<ConstantExpr>(C)) {
    unsigned Op = CE->getOpcode();
    if (Op == Instruction::GetElementPtr || Op == Instruction::BitCast) {
      return isSupportedConstPtr(CE->getOperand(0), Vis);
    }
    return false;
  }
  return false;
}

static bool isSupportedVmValue(const Value *V) {
  if (isa<Instruction>(V) || isa<Argument>(V)) return isVmScalarType(V->getType());
  if (isa<UndefValue>(V) || isa<ConstantInt>(V) || isa<ConstantPointerNull>(V)) {
    return isVmScalarType(V->getType());
  }
  if (auto *C = dyn_cast<Constant>(V)) {
    if (isVmPtrType(C->getType())) {
      SmallPtrSet<const Constant *, 16> Vis;
      return isSupportedConstPtr(C, Vis);
    }
  }
  return false;
}

static bool isIgnoredIntrinsic(const Instruction &I) {
  if (I.isDebugOrPseudoInst() || I.isLifetimeStartOrEnd()) return true;
  if (auto *II = dyn_cast<IntrinsicInst>(&I)) {
    auto ID = II->getIntrinsicID();
    if (ID == Intrinsic::assume || ID == Intrinsic::invariant_start ||
        ID == Intrinsic::invariant_end) {
      return true;
    }
  }
  return false;
}

static bool isRotateFunnelShift(const Instruction &I) {
  auto *II = dyn_cast<IntrinsicInst>(&I);
  if (!II) return false;
  auto ID = II->getIntrinsicID();
  if (ID != Intrinsic::fshl && ID != Intrinsic::fshr) return false;
  Type *Ty = II->getType();
  if (!Ty->isIntegerTy(32) && !Ty->isIntegerTy(64)) return false;
  return II->getArgOperand(0) == II->getArgOperand(1);
}

static bool canVirtualizeFunction(Function &F, const Module &M) {
  if (F.isDeclaration() || F.empty() || F.isVarArg()) return false;
  if (F.isPresplitCoroutine() || F.hasFnAttribute(Attribute::Naked)) return false;
  if (F.hasFnAttribute("kiwi.obfuscated")) return false;
  if (F.arg_size() > 16 || !isVmReturnType(F.getReturnType())) return false;

  for (const Argument &Arg : F.args()) {
    if (!isVmScalarType(Arg.getType())) return false;
    if (Arg.hasByValAttr() || Arg.hasStructRetAttr() || Arg.hasAttribute(Attribute::InAlloca) ||
        Arg.hasAttribute(Attribute::Preallocated) || Arg.hasAttribute(Attribute::SwiftError) ||
        Arg.hasAttribute(Attribute::SwiftAsync)) {
      return false;
    }
  }

  const DataLayout &DL = M.getDataLayout();
  unsigned TotalInsts = 0;

  for (BasicBlock &BB : F) {
    if (BB.isEHPad() || BB.hasAddressTaken()) return false;
    const Instruction *Term = BB.getTerminator();
    if (!Term) return false;

    for (Instruction &I : BB) {
      if (isIgnoredIntrinsic(I)) continue;
      for (const Use &U : I.operands()) {
        if (U.get() == &I) return false;
      }
      ++TotalInsts;
      if (TotalInsts > 2000) return false;

      if (auto *AI = dyn_cast<AllocaInst>(&I)) {
        if (&BB != &F.getEntryBlock() || !AI->isStaticAlloca()) return false;
        if (AI->getAddressSpace() != 0 || AI->isUsedWithInAlloca() || AI->isSwiftError())
          return false;
        uint64_t AllocSz = 0;
        if (!AI->getAllocatedType()->isSized() ||
            !extractFixedSizeVal(DL.getTypeAllocSize(AI->getAllocatedType()), AllocSz) ||
            AllocSz > 4096)
          return false;
        continue;
      }

      if (auto *PN = dyn_cast<PHINode>(&I)) {
        if (!isVmScalarType(PN->getType())) return false;
        for (unsigned k = 0; k < PN->getNumIncomingValues(); ++k) {
          if (!isSupportedVmValue(PN->getIncomingValue(k))) return false;
        }
        continue;
      }

      if (auto *BO = dyn_cast<BinaryOperator>(&I)) {
        if (widthCodeForType(BO->getType()) < 0) return false;
        switch (BO->getOpcode()) {
        case Instruction::Add:
        case Instruction::Sub:
        case Instruction::Mul:
        case Instruction::UDiv:
        case Instruction::SDiv:
        case Instruction::URem:
        case Instruction::SRem:
        case Instruction::Xor:
        case Instruction::And:
        case Instruction::Or:
        case Instruction::Shl:
        case Instruction::LShr:
        case Instruction::AShr:
          break;
        default:
          return false;
        }
        if (!isSupportedVmValue(BO->getOperand(0)) || !isSupportedVmValue(BO->getOperand(1)))
          return false;
        continue;
      }

      if (auto *CI = dyn_cast<CastInst>(&I)) {
        unsigned Op = CI->getOpcode();
        if (Op == Instruction::ZExt || Op == Instruction::SExt || Op == Instruction::Trunc) {
          if (widthCodeForType(CI->getSrcTy()) < 0 || widthCodeForType(CI->getDestTy()) < 0)
            return false;
          if (!isSupportedVmValue(CI->getOperand(0))) return false;
          continue;
        }
        if (Op == Instruction::BitCast && isVmPtrType(CI->getSrcTy()) &&
            isVmPtrType(CI->getDestTy())) {
          if (!isSupportedVmValue(CI->getOperand(0))) return false;
          continue;
        }
        return false;
      }

      if (auto *FI = dyn_cast<FreezeInst>(&I)) {
        if (!isVmScalarType(FI->getType()) || !isSupportedVmValue(FI->getOperand(0))) return false;
        continue;
      }

      if (auto *Cmp = dyn_cast<ICmpInst>(&I)) {
        Value *L = Cmp->getOperand(0);
        Value *R = Cmp->getOperand(1);
        if (!isSupportedVmValue(L) || !isSupportedVmValue(R)) return false;
        if (isVmPtrType(L->getType())) {
          auto P = Cmp->getPredicate();
          if (P != ICmpInst::ICMP_EQ && P != ICmpInst::ICMP_NE) return false;
        } else if (widthCodeForType(L->getType()) < 0 || icmpPredCode(Cmp->getPredicate()) < 0) {
          return false;
        }
        continue;
      }

      if (auto *SI = dyn_cast<SelectInst>(&I)) {
        if (!isVmScalarType(SI->getType()) || !SI->getCondition()->getType()->isIntegerTy(1))
          return false;
        if (!isSupportedVmValue(SI->getCondition()) || !isSupportedVmValue(SI->getTrueValue()) ||
            !isSupportedVmValue(SI->getFalseValue())) {
          return false;
        }
        continue;
      }

      if (auto *LI = dyn_cast<LoadInst>(&I)) {
        if (LI->isAtomic() || !isVmPtrType(LI->getPointerOperand()->getType())) return false;
        if (!isVmScalarType(LI->getType()) || !isSupportedVmValue(LI->getPointerOperand()))
          return false;
        continue;
      }

      if (auto *SI = dyn_cast<StoreInst>(&I)) {
        if (SI->isAtomic() || !isVmPtrType(SI->getPointerOperand()->getType())) return false;
        if (!isVmScalarType(SI->getValueOperand()->getType())) return false;
        if (!isSupportedVmValue(SI->getPointerOperand()) ||
            !isSupportedVmValue(SI->getValueOperand())) {
          return false;
        }
        continue;
      }

      if (auto *GEP = dyn_cast<GetElementPtrInst>(&I)) {
        if (GEP->getType()->isVectorTy() || !isVmPtrType(GEP->getType()) ||
            !isVmPtrType(GEP->getPointerOperand()->getType()) ||
            !isSupportedVmValue(GEP->getPointerOperand())) {
          return false;
        }
        for (gep_type_iterator GTI = gep_type_begin(GEP), GTE = gep_type_end(GEP); GTI != GTE;
             ++GTI) {
          Value *Idx = GTI.getOperand();
          if (GTI.getStructTypeOrNull()) {
            if (!isa<ConstantInt>(Idx)) return false;
          } else {
            if (!isSupportedVmValue(Idx) || widthCodeForType(Idx->getType()) < 0) return false;
          }
        }
        continue;
      }

      if (auto *Br = dyn_cast<BranchInst>(&I)) {
        if (Br->isConditional() && !isSupportedVmValue(Br->getCondition())) return false;
        continue;
      }

      if (auto *Sw = dyn_cast<SwitchInst>(&I)) {
        if (Sw->getNumCases() > 64 || widthCodeForType(Sw->getCondition()->getType()) < 0 ||
            !isSupportedVmValue(Sw->getCondition())) {
          return false;
        }
        continue;
      }

      if (auto *RI = dyn_cast<ReturnInst>(&I)) {
        if (Value *RV = RI->getReturnValue()) {
          if (!isSupportedVmValue(RV)) return false;
        }
        continue;
      }

      if (isa<UnreachableInst>(&I)) continue;

      if (auto *CI = dyn_cast<CallInst>(&I)) {
        if (isRotateFunnelShift(I)) {
          if (!isSupportedVmValue(CI->getArgOperand(0)) ||
              !isSupportedVmValue(CI->getArgOperand(2))) {
            return false;
          }
          continue;
        }
        if (CI->isInlineAsm() || CI->isMustTailCall() || CI->getFunctionType()->isVarArg())
          return false;
        if (CI->hasFnAttr(Attribute::ReturnsTwice) ||
            CI->countOperandBundlesOfType(LLVMContext::OB_preallocated) > 0) {
          return false;
        }
        Function *Callee = CI->getCalledFunction();
        if (!Callee || Callee->isIntrinsic() || Callee->isVarArg()) return false;
        if (CI->getFunctionType() != Callee->getFunctionType()) return false;
        if (CI->arg_size() > 8 || !isVmReturnType(CI->getType())) return false;
        for (unsigned a = 0; a < CI->arg_size(); ++a) {
          if (!isSupportedVmValue(CI->getArgOperand(a))) return false;
          if (CI->paramHasAttr(a, Attribute::ByVal) ||
              CI->paramHasAttr(a, Attribute::StructRet) ||
              CI->paramHasAttr(a, Attribute::InAlloca) ||
              CI->paramHasAttr(a, Attribute::Preallocated) ||
              CI->paramHasAttr(a, Attribute::SwiftError) ||
              CI->paramHasAttr(a, Attribute::SwiftAsync)) {
            return false;
          }
        }
        continue;
      }

      return false;
    }
  }

  return TotalInsts >= 3;
}

struct HostCallTarget {
  Function *Callee;
  CallingConv::ID CC;
  bool operator==(const HostCallTarget &O) const { return Callee == O.Callee && CC == O.CC; }
};

struct AllocaSpec {
  Type *AllocTy;
  Align Alignment;
  uint64_t ArrayCount;
  uint8_t PtrSlot;
};

struct VmCipherKey {
  unsigned poolSlot = 0;
  uint64_t poolVal = 0;
  uint64_t salt = 0;
  uint64_t mulPC = 1;
  uint64_t mulPrev = 1;
  uint64_t mixMul = 1;
  unsigned rotA = 13;
  unsigned shiftB = 19;
  uint8_t ivByte = 0x5A;
};

static uint64_t rotl64Val(uint64_t v, unsigned r) {
  r &= 63u;
  return r ? ((v << r) | (v >> (64u - r))) : v;
}

static uint8_t evalVmCipherByte(const VmCipherKey &K, uint64_t pc, uint8_t prevEnc) {
  uint64_t v = (K.poolVal ^ K.salt) + (pc * K.mulPC) + (static_cast<uint64_t>(prevEnc) * K.mulPrev);
  v ^= rotl64Val(v, K.rotA);
  v *= K.mixMul;
  return static_cast<uint8_t>(((v >> K.shiftB) ^ v) & 0xFFu);
}

static Value *emitVmWidthMask(IRBuilder<> &B, Value *Wc8) {
  Type *I8 = Type::getInt8Ty(B.getContext());
  Type *I64 = Type::getInt64Ty(B.getContext());
  Value *M = ConstantInt::get(I64, ~0ULL);
  M = B.CreateSelect(B.CreateICmpEQ(Wc8, ConstantInt::get(I8, 3)),
                     ConstantInt::get(I64, 0xFFFFFFFFULL), M);
  M = B.CreateSelect(B.CreateICmpEQ(Wc8, ConstantInt::get(I8, 2)),
                     ConstantInt::get(I64, 0xFFFFULL), M);
  M = B.CreateSelect(B.CreateICmpEQ(Wc8, ConstantInt::get(I8, 1)),
                     ConstantInt::get(I64, 0xFFULL), M);
  M = B.CreateSelect(B.CreateICmpEQ(Wc8, ConstantInt::get(I8, 0)), ConstantInt::get(I64, 1ULL), M);
  return M;
}

static Value *emitVmSignShift(IRBuilder<> &B, Value *Wc8) {
  Type *I8 = Type::getInt8Ty(B.getContext());
  Type *I64 = Type::getInt64Ty(B.getContext());
  Value *S = ConstantInt::get(I64, 0ULL);
  S = B.CreateSelect(B.CreateICmpEQ(Wc8, ConstantInt::get(I8, 3)), ConstantInt::get(I64, 32ULL), S);
  S = B.CreateSelect(B.CreateICmpEQ(Wc8, ConstantInt::get(I8, 2)), ConstantInt::get(I64, 48ULL), S);
  S = B.CreateSelect(B.CreateICmpEQ(Wc8, ConstantInt::get(I8, 1)), ConstantInt::get(I64, 56ULL), S);
  S = B.CreateSelect(B.CreateICmpEQ(Wc8, ConstantInt::get(I8, 0)), ConstantInt::get(I64, 63ULL), S);
  return S;
}

static Value *emitSignExtWc(IRBuilder<> &B, Value *Val64, Value *Wc8) {
  Value *Sh = emitVmSignShift(B, Wc8);
  return B.CreateAShr(B.CreateShl(Val64, Sh, "vm.sxl"), Sh, "vm.sxa");
}

struct PhysHandlerSpec {
  VmOp LogicalOp;
  uint8_t Variant;
  uint8_t PhysCode;
};

struct CompiledVmUnit {
  std::vector<uint8_t> RawCode;
  std::vector<uint64_t> ImmPool;
  std::vector<HostCallTarget> HostCalls;
  std::vector<AllocaSpec> Allocas;
  std::vector<std::pair<Constant *, uint8_t>> GlobalPtrs;
  std::vector<std::pair<unsigned, uint8_t>> IntArgSlots;
  std::vector<std::pair<unsigned, uint8_t>> PtrArgSlots;
  std::vector<PhysHandlerSpec> PhysHandlers;
  std::array<SmallVector<uint8_t, 3>, VM_NUM_OPS> OpAliases{};
  unsigned NumVRegs = 0;
  unsigned NumVPtrs = 0;
};

static uint8_t aliasCountForOp(VmOp Op) {
  switch (Op) {
  case VM_LOAD_IMM:
  case VM_ADD:
  case VM_SUB:
  case VM_MUL:
  case VM_XOR:
    return 3;
  case VM_MOV_REG:
  case VM_AND:
  case VM_OR:
  case VM_ICMP:
    return 2;
  default:
    return 1;
  }
}

static bool compileFunctionToBytecode(Function &F, const Module &M, CompiledVmUnit &Unit,
                                      std::mt19937_64 &rng) {
  const DataLayout &DL = M.getDataLayout();

  std::vector<uint8_t> SlotPool(kTableSlots);
  for (unsigned i = 0; i < kTableSlots; ++i) SlotPool[i] = static_cast<uint8_t>(i);
  for (unsigned i = kTableSlots - 1; i > 0; --i) {
    unsigned j = static_cast<unsigned>(nextRand(rng) % (i + 1));
    std::swap(SlotPool[i], SlotPool[j]);
  }
  unsigned SlotCursor = 0;
  Unit.PhysHandlers.clear();
  for (unsigned op = 0; op < VM_NUM_OPS; ++op) {
    Unit.OpAliases[op].clear();
    uint8_t Count = aliasCountForOp(static_cast<VmOp>(op));
    for (uint8_t v = 0; v < Count; ++v) {
      uint8_t PCode = SlotPool[SlotCursor++];
      Unit.OpAliases[op].push_back(PCode);
      Unit.PhysHandlers.push_back({static_cast<VmOp>(op), v, PCode});
    }
  }

  DenseMap<const Value *, uint8_t> RegMap;
  DenseMap<const Value *, uint8_t> PtrMap;
  DenseMap<uint64_t, uint16_t> ImmMap;
  DenseMap<const Constant *, uint8_t> ConstPtrMap;

  unsigned NextReg = 0;
  unsigned NextPtr = 1;

  auto allocReg = [&](const Value *V) -> int {
    if (NextReg >= 236) return -1;
    uint8_t id = static_cast<uint8_t>(NextReg++);
    if (V) RegMap[V] = id;
    return id;
  };
  auto allocPtr = [&](const Value *V) -> int {
    if (NextPtr >= 250) return -1;
    uint8_t id = static_cast<uint8_t>(NextPtr++);
    if (V) PtrMap[V] = id;
    return id;
  };

  auto internImm = [&](uint64_t Val) -> int {
    auto It = ImmMap.find(Val);
    if (It != ImmMap.end()) return It->second;
    if (Unit.ImmPool.size() >= 60000) return -1;
    uint16_t Idx = static_cast<uint16_t>(Unit.ImmPool.size());
    Unit.ImmPool.push_back(Val);
    ImmMap[Val] = Idx;
    return Idx;
  };

  auto internConstPtr = [&](Constant *C) -> int {
    if (isa<ConstantPointerNull>(C) || isa<UndefValue>(C)) return 0;
    auto It = ConstPtrMap.find(C);
    if (It != ConstPtrMap.end()) return It->second;
    int id = allocPtr(nullptr);
    if (id < 0) return -1;
    ConstPtrMap[C] = static_cast<uint8_t>(id);
    Unit.GlobalPtrs.push_back({C, static_cast<uint8_t>(id)});
    return id;
  };

  auto internHostCall = [&](Function *Callee, CallingConv::ID CC) -> int {
    HostCallTarget T{Callee, CC};
    for (size_t i = 0; i < Unit.HostCalls.size(); ++i) {
      if (Unit.HostCalls[i] == T) return static_cast<int>(i);
    }
    if (Unit.HostCalls.size() >= 250) return -1;
    Unit.HostCalls.push_back(T);
    return static_cast<int>(Unit.HostCalls.size() - 1);
  };

  for (unsigned a = 0; a < F.arg_size(); ++a) {
    Argument *Arg = F.getArg(a);
    if (isVmPtrType(Arg->getType())) {
      int s = allocPtr(Arg);
      if (s < 0) return false;
      Unit.PtrArgSlots.push_back({a, static_cast<uint8_t>(s)});
    } else {
      int s = allocReg(Arg);
      if (s < 0) return false;
      Unit.IntArgSlots.push_back({a, static_cast<uint8_t>(s)});
    }
  }

  DenseMap<const Instruction *, Instruction *> FusedProducer;
  SmallPtrSet<const Instruction *, 32> SkippedFused;

  for (BasicBlock &BB : F) {
    for (Instruction &I : BB) {
      if (isIgnoredIntrinsic(I)) continue;
      if (auto *Mul = dyn_cast<BinaryOperator>(&I)) {
        if (Mul->getOpcode() == Instruction::Mul) {
          for (unsigned side = 0; side < 2; ++side) {
            if (auto *Add = dyn_cast<BinaryOperator>(Mul->getOperand(side))) {
              if (Add->getOpcode() == Instruction::Add && Add->getParent() == &BB &&
                  Add->hasOneUse() && !SkippedFused.count(Add)) {
                FusedProducer[Mul] = Add;
                SkippedFused.insert(Add);
                break;
              }
            }
          }
        } else if (Mul->getOpcode() == Instruction::Xor) {
          for (unsigned side = 0; side < 2; ++side) {
            if (auto *LI = dyn_cast<LoadInst>(Mul->getOperand(side))) {
              if (LI->getParent() == &BB && LI->hasOneUse() && !LI->isVolatile() &&
                  !SkippedFused.count(LI) && widthCodeForType(LI->getType()) >= 1) {
                bool SafeWindow = true;
                for (Instruction *Cur = LI->getNextNode(); Cur && Cur != Mul;
                     Cur = Cur->getNextNode()) {
                  if (Cur->mayWriteToMemory()) {
                    SafeWindow = false;
                    break;
                  }
                }
                if (SafeWindow) {
                  FusedProducer[Mul] = LI;
                  SkippedFused.insert(LI);
                  break;
                }
              }
            }
          }
        }
      } else if (isRotateFunnelShift(I)) {
        auto *II = cast<IntrinsicInst>(&I);
        if (II->getIntrinsicID() == Intrinsic::fshl) {
          if (auto *XorI = dyn_cast<BinaryOperator>(II->getArgOperand(0))) {
            if (XorI->getOpcode() == Instruction::Xor && XorI->getParent() == &BB &&
                XorI->getNumUses() == 2 && II->getArgOperand(2) != XorI &&
                !SkippedFused.count(XorI)) {
              bool OnlyThisII = true;
              for (User *U : XorI->users()) {
                if (U != II) {
                  OnlyThisII = false;
                  break;
                }
              }
              if (OnlyThisII) {
                FusedProducer[II] = XorI;
                SkippedFused.insert(XorI);
              }
            }
          }
        }
      }
    }
  }

  unsigned MaxIntPhis = 0;
  unsigned MaxPtrPhis = 0;
  for (BasicBlock &BB : F) {
    unsigned IP = 0, PP = 0;
    for (Instruction &I : BB) {
      if (isIgnoredIntrinsic(I) || SkippedFused.count(&I)) continue;
      if (auto *PN = dyn_cast<PHINode>(&I)) {
        if (isVmPtrType(PN->getType())) {
          ++PP;
          if (allocPtr(PN) < 0) return false;
        } else {
          ++IP;
          if (allocReg(PN) < 0) return false;
        }
      } else if (auto *AI = dyn_cast<AllocaInst>(&I)) {
        int s = allocPtr(AI);
        if (s < 0) return false;
        uint64_t Cnt = 1;
        if (auto *CI = dyn_cast<ConstantInt>(AI->getArraySize())) {
          Cnt = CI->getZExtValue();
        }
        Unit.Allocas.push_back({AI->getAllocatedType(), AI->getAlign(), Cnt,
                                static_cast<uint8_t>(s)});
      } else if (!I.getType()->isVoidTy()) {
        if (isVmPtrType(I.getType())) {
          if (allocPtr(&I) < 0) return false;
        } else {
          if (allocReg(&I) < 0) return false;
        }
      }
    }
    MaxIntPhis = std::max(MaxIntPhis, IP);
    MaxPtrPhis = std::max(MaxPtrPhis, PP);
  }

  if (NextReg + MaxIntPhis + 4 > 250 || NextPtr + MaxPtrPhis + 2 > 250) return false;

  const uint8_t ScratchR0 = static_cast<uint8_t>(NextReg++);
  const uint8_t ScratchR1 = static_cast<uint8_t>(NextReg++);
  const uint8_t ScratchR2 = static_cast<uint8_t>(NextReg++);
  const uint8_t ScratchR3 = static_cast<uint8_t>(NextReg++);
  const uint8_t PhiRegBase = static_cast<uint8_t>(NextReg);
  NextReg += MaxIntPhis;

  const uint8_t PhiPtrBase = static_cast<uint8_t>(NextPtr);
  NextPtr += MaxPtrPhis;

  Unit.NumVRegs = std::max(NextReg, 4u);
  Unit.NumVPtrs = std::max(NextPtr, 2u);

  std::vector<uint8_t> &Code = Unit.RawCode;
  Code.clear();
  Code.push_back(0);

  auto emitU8 = [&](uint8_t b) { Code.push_back(b); };
  auto emitOp = [&](VmOp op) {
    const auto &Al = Unit.OpAliases[op];
    Code.push_back(Al[nextRand(rng) % Al.size()]);
  };
  auto emitU16 = [&](uint16_t v) {
    Code.push_back(static_cast<uint8_t>(v & 0xFFu));
    Code.push_back(static_cast<uint8_t>((v >> 8) & 0xFFu));
  };

  struct JumpPatch {
    size_t Offset;
    BasicBlock *Target;
  };
  std::vector<JumpPatch> Patches;
  DenseMap<BasicBlock *, uint16_t> BlockOffsets;

  auto emitLoadImm = [&](uint8_t dst, uint64_t val) -> bool {
    int idx = internImm(val);
    if (idx < 0) return false;
    emitOp(VM_LOAD_IMM);
    emitU8(dst);
    emitU16(static_cast<uint16_t>(idx));
    return true;
  };

  auto materializeInt = [&](Value *V, uint8_t scratch) -> int {
    if (auto *CI = dyn_cast<ConstantInt>(V)) {
      if (!emitLoadImm(scratch, CI->getZExtValue())) return -1;
      return scratch;
    }
    if (isa<UndefValue>(V)) {
      if (!emitLoadImm(scratch, 0)) return -1;
      return scratch;
    }
    auto It = RegMap.find(V);
    if (It == RegMap.end()) return -1;
    return It->second;
  };

  auto materializePtr = [&](Value *V) -> int {
    if (auto *C = dyn_cast<Constant>(V)) {
      return internConstPtr(C);
    }
    auto It = PtrMap.find(V);
    if (It == PtrMap.end()) return -1;
    return It->second;
  };

  auto emitPhiCopies = [&](BasicBlock *FromBB, BasicBlock *ToBB) -> bool {
    SmallVector<std::pair<uint8_t, uint8_t>, 8> IntMoves;
    SmallVector<std::pair<uint8_t, uint8_t>, 8> PtrMoves;
    unsigned IntTmpIdx = 0;
    unsigned PtrTmpIdx = 0;

    for (PHINode &PN : ToBB->phis()) {
      Value *InV = PN.getIncomingValueForBlock(FromBB);
      if (isVmPtrType(PN.getType())) {
        int Src = materializePtr(InV);
        if (Src < 0) return false;
        uint8_t Tmp = static_cast<uint8_t>(PhiPtrBase + PtrTmpIdx++);
        emitOp(VM_MOV_PTR);
        emitU8(Tmp);
        emitU8(static_cast<uint8_t>(Src));
        PtrMoves.push_back({PtrMap[&PN], Tmp});
      } else {
        int Src = materializeInt(InV, ScratchR0);
        if (Src < 0) return false;
        uint8_t Tmp = static_cast<uint8_t>(PhiRegBase + IntTmpIdx++);
        emitOp(VM_MOV_REG);
        emitU8(Tmp);
        emitU8(static_cast<uint8_t>(Src));
        IntMoves.push_back({RegMap[&PN], Tmp});
      }
    }

    for (auto [Dst, Tmp] : IntMoves) {
      emitOp(VM_MOV_REG);
      emitU8(Dst);
      emitU8(Tmp);
    }
    for (auto [Dst, Tmp] : PtrMoves) {
      emitOp(VM_MOV_PTR);
      emitU8(Dst);
      emitU8(Tmp);
    }
    return true;
  };

  auto emitJumpTo = [&](BasicBlock *FromBB, BasicBlock *ToBB) -> bool {
    if (!emitPhiCopies(FromBB, ToBB)) return false;
    emitOp(VM_JMP);
    Patches.push_back({Code.size(), ToBB});
    emitU16(0);
    return true;
  };

  for (BasicBlock &BB : F) {
    if (Code.size() >= 60000) return false;
    BlockOffsets[&BB] = static_cast<uint16_t>(Code.size());

    for (Instruction &I : BB) {
      if (isIgnoredIntrinsic(I) || isa<PHINode>(&I) || isa<AllocaInst>(&I) ||
          SkippedFused.count(&I)) {
        continue;
      }
      if (Code.size() >= 60000) return false;

      if (auto *BO = dyn_cast<BinaryOperator>(&I)) {
        uint8_t Dst = RegMap[BO];
        uint8_t Wc = static_cast<uint8_t>(widthCodeForType(BO->getType()));

        if (auto Fit = FusedProducer.find(BO); Fit != FusedProducer.end()) {
          if (BO->getOpcode() == Instruction::Mul) {
            auto *AddI = cast<BinaryOperator>(Fit->second);
            Value *OtherC = (BO->getOperand(0) == AddI) ? BO->getOperand(1) : BO->getOperand(0);
            int RA = materializeInt(AddI->getOperand(0), ScratchR0);
            int RB = materializeInt(AddI->getOperand(1), ScratchR1);
            int RC = materializeInt(OtherC, ScratchR2);
            if (RA < 0 || RB < 0 || RC < 0) return false;
            emitOp(VM_ADD_MUL);
            emitU8(Dst);
            emitU8(static_cast<uint8_t>(RA));
            emitU8(static_cast<uint8_t>(RB));
            emitU8(static_cast<uint8_t>(RC));
            emitU8(Wc);
            continue;
          }
          if (BO->getOpcode() == Instruction::Xor) {
            auto *LI = cast<LoadInst>(Fit->second);
            Value *OtherB = (BO->getOperand(0) == LI) ? BO->getOperand(1) : BO->getOperand(0);
            int RP = materializePtr(LI->getPointerOperand());
            int RB = materializeInt(OtherB, ScratchR0);
            if (RP < 0 || RB < 0) return false;
            emitOp(VM_LOAD_XOR);
            emitU8(Dst);
            emitU8(static_cast<uint8_t>(RP));
            emitU8(static_cast<uint8_t>(RB));
            emitU8(Wc);
            continue;
          }
        }

        int RL = materializeInt(BO->getOperand(0), ScratchR0);
        int RR = materializeInt(BO->getOperand(1), ScratchR1);
        if (RL < 0 || RR < 0) return false;
        VmOp Op = VM_ADD;
        switch (BO->getOpcode()) {
        case Instruction::Add: Op = VM_ADD; break;
        case Instruction::Sub: Op = VM_SUB; break;
        case Instruction::Mul: Op = VM_MUL; break;
        case Instruction::UDiv: Op = VM_UDIV; break;
        case Instruction::SDiv: Op = VM_SDIV; break;
        case Instruction::URem: Op = VM_UREM; break;
        case Instruction::SRem: Op = VM_SREM; break;
        case Instruction::Xor: Op = VM_XOR; break;
        case Instruction::And: Op = VM_AND; break;
        case Instruction::Or: Op = VM_OR; break;
        case Instruction::Shl: Op = VM_SHL; break;
        case Instruction::LShr: Op = VM_LSHR; break;
        case Instruction::AShr: Op = VM_ASHR; break;
        default: return false;
        }
        emitOp(Op);
        emitU8(Dst);
        emitU8(static_cast<uint8_t>(RL));
        emitU8(static_cast<uint8_t>(RR));
        emitU8(Wc);
        continue;
      }

      if (auto *CI = dyn_cast<CastInst>(&I)) {
        if (CI->getOpcode() == Instruction::BitCast) {
          int SP = materializePtr(CI->getOperand(0));
          if (SP < 0) return false;
          emitOp(VM_MOV_PTR);
          emitU8(PtrMap[CI]);
          emitU8(static_cast<uint8_t>(SP));
          continue;
        }
        int SR = materializeInt(CI->getOperand(0), ScratchR0);
        if (SR < 0) return false;
        uint8_t Dst = RegMap[CI];
        uint8_t SrcWc = static_cast<uint8_t>(widthCodeForType(CI->getSrcTy()));
        uint8_t DstWc = static_cast<uint8_t>(widthCodeForType(CI->getDestTy()));
        if (CI->getOpcode() == Instruction::ZExt) {
          emitOp(VM_ZEXT);
          emitU8(Dst);
          emitU8(static_cast<uint8_t>(SR));
          emitU8(SrcWc);
          emitU8(DstWc);
        } else if (CI->getOpcode() == Instruction::SExt) {
          emitOp(VM_SEXT);
          emitU8(Dst);
          emitU8(static_cast<uint8_t>(SR));
          emitU8(SrcWc);
          emitU8(DstWc);
        } else {
          emitOp(VM_TRUNC);
          emitU8(Dst);
          emitU8(static_cast<uint8_t>(SR));
          emitU8(DstWc);
        }
        continue;
      }

      if (auto *FI = dyn_cast<FreezeInst>(&I)) {
        if (isVmPtrType(FI->getType())) {
          int SP = materializePtr(FI->getOperand(0));
          if (SP < 0) return false;
          emitOp(VM_MOV_PTR);
          emitU8(PtrMap[FI]);
          emitU8(static_cast<uint8_t>(SP));
        } else {
          int SR = materializeInt(FI->getOperand(0), ScratchR0);
          if (SR < 0) return false;
          emitOp(VM_MOV_REG);
          emitU8(RegMap[FI]);
          emitU8(static_cast<uint8_t>(SR));
        }
        continue;
      }

      if (auto *Cmp = dyn_cast<ICmpInst>(&I)) {
        uint8_t Dst = RegMap[Cmp];
        Value *L = Cmp->getOperand(0);
        Value *R = Cmp->getOperand(1);
        if (isVmPtrType(L->getType())) {
          int PL = materializePtr(L);
          int PR = materializePtr(R);
          if (PL < 0 || PR < 0) return false;
          emitOp(VM_ICMP_PTR);
          emitU8(Dst);
          emitU8(static_cast<uint8_t>(PL));
          emitU8(static_cast<uint8_t>(PR));
          emitU8(Cmp->getPredicate() == ICmpInst::ICMP_NE ? 1 : 0);
        } else {
          int RL = materializeInt(L, ScratchR0);
          int RR = materializeInt(R, ScratchR1);
          if (RL < 0 || RR < 0) return false;
          emitOp(VM_ICMP);
          emitU8(Dst);
          emitU8(static_cast<uint8_t>(RL));
          emitU8(static_cast<uint8_t>(RR));
          emitU8(static_cast<uint8_t>(icmpPredCode(Cmp->getPredicate())));
          emitU8(static_cast<uint8_t>(widthCodeForType(L->getType())));
        }
        continue;
      }

      if (auto *SI = dyn_cast<SelectInst>(&I)) {
        int RC = materializeInt(SI->getCondition(), ScratchR0);
        if (RC < 0) return false;
        if (isVmPtrType(SI->getType())) {
          int PT = materializePtr(SI->getTrueValue());
          int PF = materializePtr(SI->getFalseValue());
          if (PT < 0 || PF < 0) return false;
          emitOp(VM_SELECT_PTR);
          emitU8(PtrMap[SI]);
          emitU8(static_cast<uint8_t>(RC));
          emitU8(static_cast<uint8_t>(PT));
          emitU8(static_cast<uint8_t>(PF));
        } else {
          int RT = materializeInt(SI->getTrueValue(), ScratchR1);
          int RF = materializeInt(SI->getFalseValue(), ScratchR2);
          if (RT < 0 || RF < 0) return false;
          emitOp(VM_SELECT_REG);
          emitU8(RegMap[SI]);
          emitU8(static_cast<uint8_t>(RC));
          emitU8(static_cast<uint8_t>(RT));
          emitU8(static_cast<uint8_t>(RF));
        }
        continue;
      }

      if (auto *LI = dyn_cast<LoadInst>(&I)) {
        int RP = materializePtr(LI->getPointerOperand());
        if (RP < 0) return false;
        if (isVmPtrType(LI->getType())) {
          emitOp(VM_LOAD_PTR);
          emitU8(PtrMap[LI]);
          emitU8(static_cast<uint8_t>(RP));
        } else {
          uint8_t Dst = RegMap[LI];
          int Wc = widthCodeForType(LI->getType());
          VmOp LOp = (Wc <= 1) ? VM_LOAD8 : (Wc == 2 ? VM_LOAD16 : (Wc == 3 ? VM_LOAD32 : VM_LOAD64));
          emitOp(LOp);
          emitU8(Dst);
          emitU8(static_cast<uint8_t>(RP));
          if (Wc == 0) {
            emitOp(VM_TRUNC);
            emitU8(Dst);
            emitU8(Dst);
            emitU8(0);
          }
        }
        continue;
      }

      if (auto *SI = dyn_cast<StoreInst>(&I)) {
        int RP = materializePtr(SI->getPointerOperand());
        if (RP < 0) return false;
        if (isVmPtrType(SI->getValueOperand()->getType())) {
          int VP = materializePtr(SI->getValueOperand());
          if (VP < 0) return false;
          emitOp(VM_STORE_PTR);
          emitU8(static_cast<uint8_t>(RP));
          emitU8(static_cast<uint8_t>(VP));
        } else {
          int VR = materializeInt(SI->getValueOperand(), ScratchR0);
          if (VR < 0) return false;
          int Wc = widthCodeForType(SI->getValueOperand()->getType());
          VmOp SOp = (Wc <= 1) ? VM_STORE8
                               : (Wc == 2 ? VM_STORE16 : (Wc == 3 ? VM_STORE32 : VM_STORE64));
          emitOp(SOp);
          emitU8(static_cast<uint8_t>(RP));
          emitU8(static_cast<uint8_t>(VR));
        }
        continue;
      }

      if (auto *GEP = dyn_cast<GetElementPtrInst>(&I)) {
        int BaseP = materializePtr(GEP->getPointerOperand());
        if (BaseP < 0) return false;

        int64_t ConstOff = 0;
        bool HasAcc = false;
        for (gep_type_iterator GTI = gep_type_begin(GEP), GTE = gep_type_end(GEP); GTI != GTE;
             ++GTI) {
          Value *IdxV = GTI.getOperand();
          if (StructType *ST = GTI.getStructTypeOrNull()) {
            uint64_t FieldOff = 0;
            if (!extractFixedSizeVal(
                    DL.getStructLayout(ST)->getElementOffset(cast<ConstantInt>(IdxV)->getZExtValue()),
                    FieldOff)) {
              return false;
            }
            ConstOff += static_cast<int64_t>(FieldOff);
          } else {
            uint64_t ElemSzU = 0;
            if (!extractFixedSizeVal(DL.getTypeAllocSize(GTI.getIndexedType()), ElemSzU))
              return false;
            int64_t ElemSz = static_cast<int64_t>(ElemSzU);
            if (auto *CI = dyn_cast<ConstantInt>(IdxV)) {
              ConstOff += CI->getSExtValue() * ElemSz;
            } else {
              int IR = materializeInt(IdxV, ScratchR1);
              if (IR < 0) return false;
              uint8_t SrcWc = static_cast<uint8_t>(widthCodeForType(IdxV->getType()));
              emitOp(VM_SEXT);
              emitU8(ScratchR1);
              emitU8(static_cast<uint8_t>(IR));
              emitU8(SrcWc);
              emitU8(4);
              if (ElemSz != 1) {
                if (!emitLoadImm(ScratchR2, static_cast<uint64_t>(ElemSz))) return false;
                emitOp(VM_MUL);
                emitU8(ScratchR1);
                emitU8(ScratchR1);
                emitU8(ScratchR2);
                emitU8(4);
              }
              if (!HasAcc) {
                emitOp(VM_MOV_REG);
                emitU8(ScratchR0);
                emitU8(ScratchR1);
                HasAcc = true;
              } else {
                emitOp(VM_ADD);
                emitU8(ScratchR0);
                emitU8(ScratchR0);
                emitU8(ScratchR1);
                emitU8(4);
              }
            }
          }
        }

        if (!HasAcc) {
          if (!emitLoadImm(ScratchR0, static_cast<uint64_t>(ConstOff))) return false;
        } else if (ConstOff != 0) {
          if (!emitLoadImm(ScratchR1, static_cast<uint64_t>(ConstOff))) return false;
          emitOp(VM_ADD);
          emitU8(ScratchR0);
          emitU8(ScratchR0);
          emitU8(ScratchR1);
          emitU8(4);
        }

        emitOp(VM_GEP_PTR);
        emitU8(PtrMap[GEP]);
        emitU8(static_cast<uint8_t>(BaseP));
        emitU8(ScratchR0);
        continue;
      }

      if (auto *CI = dyn_cast<CallInst>(&I)) {
        if (isRotateFunnelShift(I)) {
          auto *II = cast<IntrinsicInst>(CI);
          uint8_t Dst = RegMap[II];
          uint8_t Wc = static_cast<uint8_t>(widthCodeForType(II->getType()));
          unsigned Bits = II->getType()->getIntegerBitWidth();

          int RShift = materializeInt(II->getArgOperand(2), ScratchR2);
          if (RShift < 0) return false;
          if (II->getIntrinsicID() == Intrinsic::fshr) {
            if (!emitLoadImm(ScratchR3, Bits)) return false;
            emitOp(VM_SUB);
            emitU8(ScratchR2);
            emitU8(ScratchR3);
            emitU8(static_cast<uint8_t>(RShift));
            emitU8(Wc);
            RShift = ScratchR2;
          }

          if (auto Fit = FusedProducer.find(II); Fit != FusedProducer.end()) {
            auto *XorI = cast<BinaryOperator>(Fit->second);
            int RA = materializeInt(XorI->getOperand(0), ScratchR0);
            int RB = materializeInt(XorI->getOperand(1), ScratchR1);
            if (RA < 0 || RB < 0) return false;
            emitOp(VM_XOR_ROTL);
            emitU8(Dst);
            emitU8(static_cast<uint8_t>(RA));
            emitU8(static_cast<uint8_t>(RB));
            emitU8(static_cast<uint8_t>(RShift));
            emitU8(Wc);
          } else {
            int RA = materializeInt(II->getArgOperand(0), ScratchR0);
            if (RA < 0) return false;
            if (!emitLoadImm(ScratchR1, 0)) return false;
            emitOp(VM_XOR_ROTL);
            emitU8(Dst);
            emitU8(static_cast<uint8_t>(RA));
            emitU8(ScratchR1);
            emitU8(static_cast<uint8_t>(RShift));
            emitU8(Wc);
          }
          continue;
        }

        Function *Callee = CI->getCalledFunction();
        int Cid = internHostCall(Callee, CI->getCallingConv());
        if (Cid < 0) return false;

        SmallVector<uint8_t, 8> ArgSlots;
        unsigned ConstScratchUsed = 0;
        for (unsigned a = 0; a < CI->arg_size(); ++a) {
          Value *ArgV = CI->getArgOperand(a);
          if (isVmPtrType(ArgV->getType())) {
            int PS = materializePtr(ArgV);
            if (PS < 0) return false;
            ArgSlots.push_back(static_cast<uint8_t>(PS));
          } else if (isa<ConstantInt>(ArgV) || isa<UndefValue>(ArgV)) {
            if (ConstScratchUsed >= 4) return false;
            uint8_t Sc = static_cast<uint8_t>(ScratchR0 + ConstScratchUsed++);
            int RS = materializeInt(ArgV, Sc);
            if (RS < 0) return false;
            ArgSlots.push_back(static_cast<uint8_t>(RS));
          } else {
            int RS = materializeInt(ArgV, ScratchR0);
            if (RS < 0) return false;
            ArgSlots.push_back(static_cast<uint8_t>(RS));
          }
        }

        uint8_t DstSlot = 0;
        if (!CI->getType()->isVoidTy()) {
          DstSlot = isVmPtrType(CI->getType()) ? PtrMap[CI] : RegMap[CI];
        }

        emitOp(VM_CALL_HOST);
        emitU8(static_cast<uint8_t>(Cid));
        emitU8(DstSlot);
        emitU8(static_cast<uint8_t>(ArgSlots.size()));
        for (uint8_t S : ArgSlots) emitU8(S);
        continue;
      }

      if (auto *Br = dyn_cast<BranchInst>(&I)) {
        if (Br->isUnconditional()) {
          if (!emitJumpTo(&BB, Br->getSuccessor(0))) return false;
        } else {
          int RC = materializeInt(Br->getCondition(), ScratchR0);
          if (RC < 0) return false;
          BasicBlock *TrueBB = Br->getSuccessor(0);
          BasicBlock *FalseBB = Br->getSuccessor(1);
          bool TrueHasPhi = !TrueBB->empty() && isa<PHINode>(TrueBB->front());
          bool FalseHasPhi = !FalseBB->empty() && isa<PHINode>(FalseBB->front());

          if (!TrueHasPhi && !FalseHasPhi) {
            emitOp(VM_JNZ);
            emitU8(static_cast<uint8_t>(RC));
            Patches.push_back({Code.size(), TrueBB});
            emitU16(0);
            emitOp(VM_JMP);
            Patches.push_back({Code.size(), FalseBB});
            emitU16(0);
          } else {
            emitOp(VM_JZ);
            emitU8(static_cast<uint8_t>(RC));
            size_t SkipTruePatch = Code.size();
            emitU16(0);

            if (!emitJumpTo(&BB, TrueBB)) return false;

            uint16_t FalseStart = static_cast<uint16_t>(Code.size());
            Code[SkipTruePatch] = static_cast<uint8_t>(FalseStart & 0xFFu);
            Code[SkipTruePatch + 1] = static_cast<uint8_t>((FalseStart >> 8) & 0xFFu);

            if (!emitJumpTo(&BB, FalseBB)) return false;
          }
        }
        continue;
      }

      if (auto *Sw = dyn_cast<SwitchInst>(&I)) {
        int RCond = materializeInt(Sw->getCondition(), ScratchR2);
        if (RCond < 0) return false;
        uint8_t Wc = static_cast<uint8_t>(widthCodeForType(Sw->getCondition()->getType()));
        for (auto Case : Sw->cases()) {
          if (!emitLoadImm(ScratchR1, Case.getCaseValue()->getZExtValue())) return false;
          emitOp(VM_ICMP);
          emitU8(ScratchR0);
          emitU8(static_cast<uint8_t>(RCond));
          emitU8(ScratchR1);
          emitU8(0);
          emitU8(Wc);

          BasicBlock *Dest = Case.getCaseSuccessor();
          if (Dest->empty() || !isa<PHINode>(Dest->front())) {
            emitOp(VM_JNZ);
            emitU8(ScratchR0);
            Patches.push_back({Code.size(), Dest});
            emitU16(0);
          } else {
            emitOp(VM_JZ);
            emitU8(ScratchR0);
            size_t SkipCase = Code.size();
            emitU16(0);
            if (!emitJumpTo(&BB, Dest)) return false;
            uint16_t NextPos = static_cast<uint16_t>(Code.size());
            Code[SkipCase] = static_cast<uint8_t>(NextPos & 0xFFu);
            Code[SkipCase + 1] = static_cast<uint8_t>((NextPos >> 8) & 0xFFu);
          }
        }
        if (!emitJumpTo(&BB, Sw->getDefaultDest())) return false;
        continue;
      }

      if (auto *RI = dyn_cast<ReturnInst>(&I)) {
        if (Value *RV = RI->getReturnValue()) {
          if (isVmPtrType(RV->getType())) {
            int RP = materializePtr(RV);
            if (RP < 0) return false;
            emitOp(VM_RET);
            emitU8(2);
            emitU8(static_cast<uint8_t>(RP));
          } else {
            int RR = materializeInt(RV, ScratchR0);
            if (RR < 0) return false;
            emitOp(VM_RET);
            emitU8(1);
            emitU8(static_cast<uint8_t>(RR));
          }
        } else {
          emitOp(VM_RET);
          emitU8(0);
          emitU8(0);
        }
        continue;
      }

      if (isa<UnreachableInst>(&I)) {
        emitOp(VM_RET);
        emitU8(0);
        emitU8(0);
        continue;
      }
    }
  }

  if (Code.size() >= 60000 || NextPtr > 250 || NextReg > 250) return false;

  Unit.NumVRegs = std::max(NextReg, 4u);
  Unit.NumVPtrs = std::max(NextPtr, 2u);

  for (const JumpPatch &P : Patches) {
    uint16_t TargetOff = BlockOffsets[P.Target];
    Code[P.Offset] = static_cast<uint8_t>(TargetOff & 0xFFu);
    Code[P.Offset + 1] = static_cast<uint8_t>((TargetOff >> 8) & 0xFFu);
  }

  return true;
}

static Function *buildVmInterpreter(Module &M, const CompiledVmUnit &Unit, RuntimeKeyPool &Pool,
                                    std::mt19937_64 &rng) {
  LLVMContext &Ctx = M.getContext();
  Type *VoidTy = Type::getVoidTy(Ctx);
  Type *I8 = Type::getInt8Ty(Ctx);
  Type *I16 = Type::getInt16Ty(Ctx);
  Type *I32 = Type::getInt32Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);
  Type *PtrTy = PointerType::getUnqual(Ctx);

  std::string Suffix = toHex64(nextRand(rng)).substr(0, 12);

  VmCipherKey CK;
  CK.poolSlot = static_cast<unsigned>(nextRand(rng) % RuntimeKeyPool::kNumSlots);
  CK.poolVal = Pool.Values[CK.poolSlot];
  CK.salt = nextRand(rng) | 1ULL;
  CK.mulPC = nextRand(rng) | 1ULL;
  CK.mulPrev = nextRand(rng) | 1ULL;
  CK.mixMul = nextRand(rng) | 1ULL;
  CK.rotA = 5u + static_cast<unsigned>(nextRand(rng) % 23u);
  CK.shiftB = 13u + static_cast<unsigned>(nextRand(rng) % 21u);
  CK.ivByte = static_cast<uint8_t>(nextRand(rng) | 1u);

  std::vector<uint8_t> EncCode(Unit.RawCode.size(), 0);
  EncCode[0] = CK.ivByte;
  for (size_t pc = 1; pc < Unit.RawCode.size(); ++pc) {
    uint8_t KByte = evalVmCipherByte(CK, pc, EncCode[pc - 1]);
    EncCode[pc] = Unit.RawCode[pc] ^ KByte;
  }

  ArrayType *CodeArrTy = ArrayType::get(I8, EncCode.size());
  auto *CodeGV = new GlobalVariable(M, CodeArrTy, true, GlobalValue::InternalLinkage,
                                    ConstantDataArray::get(Ctx, ArrayRef<uint8_t>(EncCode)),
                                    "kw.vm.code." + Suffix);
  CodeGV->setAlignment(Align(16));

  unsigned ImmPoolSlot = static_cast<unsigned>(nextRand(rng) % RuntimeKeyPool::kNumSlots);
  uint64_t ImmPoolKey = Pool.Values[ImmPoolSlot];
  uint64_t ImmMul = nextRand(rng) | 1ULL;
  uint64_t ImmSalt = nextRand(rng) | 1ULL;

  std::vector<uint64_t> EncImms(std::max<size_t>(1, Unit.ImmPool.size()), 0);
  for (size_t i = 0; i < Unit.ImmPool.size(); ++i) {
    EncImms[i] = Unit.ImmPool[i] ^ (ImmPoolKey ^ ImmSalt) ^ (static_cast<uint64_t>(i) * ImmMul);
  }
  ArrayType *ImmArrTy = ArrayType::get(I64, EncImms.size());
  auto *ImmGV = new GlobalVariable(M, ImmArrTy, true, GlobalValue::InternalLinkage,
                                   ConstantDataArray::get(Ctx, ArrayRef<uint64_t>(EncImms)),
                                   "kw.vm.imm." + Suffix);
  ImmGV->setAlignment(Align(16));

  FunctionType *VmFTy = FunctionType::get(VoidTy, {PtrTy, PtrTy, PtrTy, PtrTy}, false);
  Function *VmFn =
      Function::Create(VmFTy, GlobalValue::InternalLinkage, "kw.vm.exec." + Suffix, &M);
  VmFn->setCallingConv(CallingConv::Fast);
  VmFn->addFnAttr(Attribute::NoInline);

  Argument *VRegsArg = VmFn->getArg(0);
  Argument *VPtrsArg = VmFn->getArg(1);
  Argument *RetIntArg = VmFn->getArg(2);
  Argument *RetPtrArg = VmFn->getArg(3);

  BasicBlock *EntryBB = BasicBlock::Create(Ctx, "entry", VmFn);
  BasicBlock *RInitHdr = BasicBlock::Create(Ctx, "kw.vm.rinit.hdr", VmFn);
  BasicBlock *RInitBody = BasicBlock::Create(Ctx, "kw.vm.rinit.body", VmFn);
  std::array<BasicBlock *, 3> DispBBs = {
      BasicBlock::Create(Ctx, "kw.vm.disp.0", VmFn),
      BasicBlock::Create(Ctx, "kw.vm.disp.1", VmFn),
      BasicBlock::Create(Ctx, "kw.vm.disp.2", VmFn),
  };
  BasicBlock *ExitBB = BasicBlock::Create(Ctx, "vm.exit", VmFn);
  BasicBlock *TrapBB = BasicBlock::Create(Ctx, "vm.trap", VmFn);
  new UnreachableInst(Ctx, TrapBB);

  const size_t NumPhys = Unit.PhysHandlers.size();
  std::vector<BasicBlock *> HandlerBBs(NumPhys, nullptr);
  for (size_t h = 0; h < NumPhys; ++h) {
    const PhysHandlerSpec &Spec = Unit.PhysHandlers[h];
    HandlerBBs[h] = BasicBlock::Create(
        Ctx,
        "vm.h." + std::to_string(static_cast<unsigned>(Spec.LogicalOp)) + "." +
            std::to_string(static_cast<unsigned>(Spec.Variant)),
        VmFn);
  }

  const uint64_t RegInitSalt = nextRand(rng) | 1ULL;
  const uint64_t RegInitStep = nextRand(rng) | 1ULL;
  const uint64_t RegKeyMul = nextRand(rng) | 1ULL;
  const uint64_t RegKeyAdd = nextRand(rng) | 1ULL;
  const uint64_t RegPcMix = nextRand(rng) | 1ULL;
  const uint64_t EncMulMix = nextRand(rng) | 1ULL;
  const uint64_t SAccMul = nextRand(rng) | 1ULL;
  const unsigned SAccRot = 7u + static_cast<unsigned>(nextRand(rng) % 45u);

  ArrayType *VRegKeyArrTy = ArrayType::get(I64, Unit.NumVRegs);

  IRBuilder<> EB(EntryBB);
  AllocaInst *PcVar = EB.CreateAlloca(I32, nullptr, "vm.pc");
  AllocaInst *CallArgsSlot = EB.CreateAlloca(ArrayType::get(I8, 8), nullptr, "vm.cargs");
  AllocaInst *VRegKeys = EB.CreateAlloca(VRegKeyArrTy, nullptr, "kw.vm.rkeys");
  VRegKeys->setAlignment(Align(16));
  ArrayType *VmScratchTy = ArrayType::get(I64, 4);
  AllocaInst *VmMbaScratch = EB.CreateAlloca(VmScratchTy, nullptr, "kw.vm.mscratch");
  VmMbaScratch->setAlignment(Align(16));
  AllocaInst *LastMaskVar = EB.CreateAlloca(I64, nullptr, "kw.vm.lmask");
  AllocaInst *VmStateAcc = EB.CreateAlloca(I64, nullptr, "kw.vm.sacc");
  Value *CodeKey = loadKeyPoolSlot(EB, M, Pool, CK.poolSlot, "vm.ck");
  Value *ImmKey = loadKeyPoolSlot(EB, M, Pool, ImmPoolSlot, "vm.ik");

  Value *ArgSeed = EB.CreateAdd(EB.CreateXor(CodeKey, ImmKey, "vm.rk.x"),
                                ConstantInt::get(I64, RegInitSalt), "vm.rk.seed0");
  for (auto [ArgIdx, Slot] : Unit.IntArgSlots) {
    (void)ArgIdx;
    Value *APtr = EB.CreateInBoundsGEP(I64, VRegsArg, ConstantInt::get(I64, Slot), "vm.ap");
    Value *AVal = EB.CreateLoad(I64, APtr, "vm.av");
    ArgSeed = EB.CreateAdd(
        EB.CreateMul(EB.CreateXor(ArgSeed, AVal, "vm.ax"),
                     ConstantInt::get(I64, nextRand(rng) | 1ULL), "vm.am"),
        ConstantInt::get(I64, nextRand(rng) | 1ULL), "vm.aa");
  }
  for (unsigned r = 0; r < 4; ++r) {
    ArgSeed = emitSBoxArxStep64(EB, M, ArgSeed, ConstantInt::get(I64, nextRand(rng) | 1ULL), Pool,
                                nextRand(rng) | 1ULL,
                                7u + static_cast<unsigned>(nextRand(rng) % 45u),
                                "vm.as" + std::to_string(r));
  }

  Value *EncMul = EB.CreateOr(
      EB.CreateXor(EB.CreateMul(ArgSeed, ConstantInt::get(I64, EncMulMix), "vm.emm"), CodeKey,
                   "vm.emx"),
      ConstantInt::get(I64, 1), "vm.emul");
  Value *EncInv = ConstantInt::get(I64, 1);
  for (unsigned step = 0; step < 6; ++step) {
    Value *Term = EB.CreateSub(ConstantInt::get(I64, 2), EB.CreateMul(EncMul, EncInv, "vm.im"),
                               "vm.is");
    EncInv = EB.CreateMul(EncInv, Term, "vm.inv");
  }
  EncInv = insertOpaqueBarrier(EB, M, EncInv, "vm.einv");

  EB.CreateStore(ConstantInt::get(I32, 1), PcVar);
  EB.CreateStore(ArgSeed, LastMaskVar);
  EB.CreateStore(ArgSeed, VmStateAcc, true);
  EB.CreateBr(RInitHdr);

  {
    IRBuilder<> RH(RInitHdr);
    PHINode *Idx = RH.CreatePHI(I64, 2, "rk.i");
    Idx->addIncoming(ConstantInt::get(I64, 0), EntryBB);
    RH.CreateCondBr(RH.CreateICmpULT(Idx, ConstantInt::get(I64, Unit.NumVRegs)), RInitBody,
                    DispBBs[0]);

    IRBuilder<> RB(RInitBody);
    Value *Rk = RB.CreateAdd(
        RB.CreateMul(
            RB.CreateAdd(ArgSeed, RB.CreateMul(Idx, ConstantInt::get(I64, RegInitStep), "rk.s"),
                         "rk.b"),
            ConstantInt::get(I64, RegKeyMul), "rk.m"),
        ConstantInt::get(I64, RegKeyAdd), "rk.v");
    Value *KPtr =
        RB.CreateInBoundsGEP(VRegKeyArrTy, VRegKeys, {ConstantInt::get(I64, 0), Idx}, "rk.kp");
    RB.CreateStore(Rk, KPtr);
    Value *RPtr = RB.CreateInBoundsGEP(I64, VRegsArg, Idx, "rk.rp");
    Value *RawV = RB.CreateLoad(I64, RPtr, "rk.rv");
    RB.CreateStore(RB.CreateAdd(RB.CreateMul(RawV, EncMul, "rk.em"), Rk, "rk.ev"), RPtr);
    Idx->addIncoming(RB.CreateAdd(Idx, ConstantInt::get(I64, 1)), RInitBody);
    RB.CreateBr(RInitHdr);
  }

  auto emitFetchU8 = [&](IRBuilder<> &B) -> Value * {
    Value *Pc32 = B.CreateLoad(I32, PcVar, "pc");
    Value *Pc64 = B.CreateZExt(Pc32, I64, "pc64");
    Value *Prev64 = B.CreateSub(Pc64, ConstantInt::get(I64, 1), "ppc");
    Value *CurPtr = B.CreateInBoundsGEP(I8, CodeGV, Pc64, "cp");
    Value *PrevPtr = B.CreateInBoundsGEP(I8, CodeGV, Prev64, "pp");
    Value *CurEnc = B.CreateLoad(I8, CurPtr, "ce");
    Value *PrevEnc = B.CreateLoad(I8, PrevPtr, "pe");
    Value *PrevZ = B.CreateZExt(PrevEnc, I64, "pez");
    Value *Base = B.CreateXor(CodeKey, ConstantInt::get(I64, CK.salt), "kb");
    Value *M1 = B.CreateMul(Pc64, ConstantInt::get(I64, CK.mulPC), "mp");
    Value *M2 = B.CreateMul(PrevZ, ConstantInt::get(I64, CK.mulPrev), "mr");
    Value *V0 = B.CreateAdd(B.CreateAdd(Base, M1, "s1"), M2, "s2");
    Value *V1 = B.CreateXor(V0, createRotl64(B, V0, CK.rotA), "vr");
    Value *V2 = B.CreateMul(V1, ConstantInt::get(I64, CK.mixMul), "vm");
    Value *V3 = B.CreateXor(B.CreateLShr(V2, ConstantInt::get(I64, CK.shiftB), "vs"), V2, "vx");
    Value *KByte = B.CreateTrunc(V3, I8, "kb8");
    Value *Plain = B.CreateXor(CurEnc, KByte, "fb");
    B.CreateStore(B.CreateAdd(Pc32, ConstantInt::get(I32, 1), "pcn"), PcVar);
    return Plain;
  };

  auto emitFetchU16 = [&](IRBuilder<> &B) -> Value * {
    Value *Lo = B.CreateZExt(emitFetchU8(B), I32, "u16.lo");
    Value *Hi = B.CreateShl(B.CreateZExt(emitFetchU8(B), I32, "u16.hi"), ConstantInt::get(I32, 8),
                            "u16.sh");
    return B.CreateOr(Lo, Hi, "u16");
  };

  auto stepStateAcc = [&](IRBuilder<> &B, Value *Salt64) -> Value * {
    Value *OldS = B.CreateLoad(I64, VmStateAcc, true, "sa.old");
    Value *Pc64 = B.CreateZExt(B.CreateLoad(I32, PcVar, "sa.pc"), I64, "sa.pc64");
    Value *MixSalt = B.CreateXor(Salt64, B.CreateMul(Pc64, ConstantInt::get(I64, RegPcMix), "sa.pm"),
                                 "sa.ms");
    Value *NewS = emitSBoxArxStep64(B, M, OldS, MixSalt, Pool, SAccMul, SAccRot, "sa.nx");
    B.CreateStore(NewS, VmStateAcc, true);
    B.CreateStore(NewS, LastMaskVar);
    return NewS;
  };

  auto loadVReg = [&](IRBuilder<> &B, Value *Idx8) -> Value * {
    Value *Idx64 = B.CreateZExt(Idx8, I64, "ri");
    Value *Ptr = B.CreateInBoundsGEP(I64, VRegsArg, Idx64, "rp");
    Value *KPtr =
        B.CreateInBoundsGEP(VRegKeyArrTy, VRegKeys, {ConstantInt::get(I64, 0), Idx64}, "rkp");
    Value *EncV = B.CreateLoad(I64, Ptr, "rev");
    Value *BiasV = B.CreateLoad(I64, KPtr, "rkv");
    return B.CreateMul(B.CreateSub(EncV, BiasV, "rd"), EncInv, "rv");
  };
  auto storeVReg = [&](IRBuilder<> &B, Value *Idx8, Value *Val64) {
    Value *Idx64 = B.CreateZExt(Idx8, I64, "wi");
    Value *Ptr = B.CreateInBoundsGEP(I64, VRegsArg, Idx64, "wp");
    Value *KPtr =
        B.CreateInBoundsGEP(VRegKeyArrTy, VRegKeys, {ConstantInt::get(I64, 0), Idx64}, "wkp");
    Value *NewS = stepStateAcc(
        B, B.CreateAdd(B.CreateMul(Idx64, ConstantInt::get(I64, RegInitStep), "wsi"),
                       ConstantInt::get(I64, RegKeyAdd), "wsa"));
    Value *NewB = B.CreateAdd(B.CreateMul(NewS, ConstantInt::get(I64, RegKeyMul), "wkm"),
                              ConstantInt::get(I64, RegKeyAdd), "wnk");
    B.CreateStore(NewB, KPtr);
    B.CreateStore(B.CreateAdd(B.CreateMul(Val64, EncMul, "wem"), NewB, "wev"), Ptr);
  };
  auto loadVPtr = [&](IRBuilder<> &B, Value *Idx8) -> Value * {
    Value *Idx64 = B.CreateZExt(Idx8, I64, "pi");
    Value *Ptr = B.CreateInBoundsGEP(PtrTy, VPtrsArg, Idx64, "pp");
    return B.CreateLoad(PtrTy, Ptr, "pv");
  };
  auto storeVPtr = [&](IRBuilder<> &B, Value *Idx8, Value *PtrVal) {
    Value *Idx64 = B.CreateZExt(Idx8, I64, "pwi");
    Value *Ptr = B.CreateInBoundsGEP(PtrTy, VPtrsArg, Idx64, "pwp");
    B.CreateStore(PtrVal, Ptr);
  };

  bool UseThreadedIbr = supportsBlockAddressTable(M, *VmFn);
  auto buildDispatchHub = [&](BasicBlock *HubBB, unsigned HubId) {
    IRBuilder<> DB(HubBB);
    Value *OpRaw = emitFetchU8(DB);
    Value *OpIdx = DB.CreateZExt(DB.CreateAnd(OpRaw, ConstantInt::get(I8, kTableSlots - 1), "opm"),
                                 I64, "opi");
    if (UseThreadedIbr) {
      uint64_t PermP = pickCoprime(kTableSlots, rng);
      uint64_t PermOff = nextRand(rng) % kTableSlots;
      Type *BATy = BlockAddress::get(VmFn, HandlerBBs[0])->getType();
      std::vector<Constant *> Elems(kTableSlots, BlockAddress::get(VmFn, TrapBB));
      for (size_t h = 0; h < NumPhys; ++h) {
        uint64_t Slot = (static_cast<uint64_t>(Unit.PhysHandlers[h].PhysCode) * PermP + PermOff) &
                        (kTableSlots - 1);
        Elems[Slot] = BlockAddress::get(VmFn, HandlerBBs[h]);
      }
      ArrayType *TblTy = ArrayType::get(BATy, kTableSlots);
      auto *TblGV = new GlobalVariable(M, TblTy, true, GlobalValue::InternalLinkage,
                                       ConstantArray::get(TblTy, Elems),
                                       "kw.vm.tbl." + Suffix + "." + std::to_string(HubId));
      TblGV->setAlignment(Align(8));

      Value *PermIdx = DB.CreateAnd(
          DB.CreateAdd(DB.CreateMul(OpIdx, ConstantInt::get(I64, PermP), "pm"),
                       ConstantInt::get(I64, PermOff), "po"),
          ConstantInt::get(I64, kTableSlots - 1), "pi");
      Value *SlotPtr =
          DB.CreateInBoundsGEP(TblTy, TblGV, {ConstantInt::get(I64, 0), PermIdx}, "tp");
      Value *Target = DB.CreateLoad(BATy, SlotPtr, "dst");
      IndirectBrInst *IBR = DB.CreateIndirectBr(Target, static_cast<unsigned>(NumPhys) + 1);
      for (size_t h = 0; h < NumPhys; ++h) {
        IBR->addDestination(HandlerBBs[h]);
      }
      IBR->addDestination(TrapBB);
    } else {
      SwitchInst *Sw = DB.CreateSwitch(OpIdx, TrapBB, static_cast<unsigned>(NumPhys));
      for (size_t h = 0; h < NumPhys; ++h) {
        Sw->addCase(cast<ConstantInt>(ConstantInt::get(I64, Unit.PhysHandlers[h].PhysCode)),
                    HandlerBBs[h]);
      }
    }
  };

  for (unsigned hub = 0; hub < 3; ++hub) {
    buildDispatchHub(DispBBs[hub], hub);
  }

  auto emitNextDisp = [&](IRBuilder<> &B, size_t HIdx) {
    unsigned HubA = static_cast<unsigned>(HIdx % 3u);
    unsigned HubB = static_cast<unsigned>((HIdx + 1u + (nextRand(rng) % 2u)) % 3u);
    uint32_t HSalt = static_cast<uint32_t>(nextRand(rng) | 1ULL);
    unsigned HShift = static_cast<unsigned>(nextRand(rng) % 16u);
    Value *Pc32 = B.CreateLoad(I32, PcVar, "hd.pc");
    Value *Lm32 = B.CreateTrunc(B.CreateLoad(I64, LastMaskVar, "hd.lm"), I32, "hd.l32");
    Value *Mix = B.CreateXor(B.CreateXor(Pc32, Lm32, "hd.x1"), ConstantInt::get(I32, HSalt),
                             "hd.x2");
    Value *Sh = HShift ? B.CreateLShr(Mix, ConstantInt::get(I32, HShift), "hd.sh") : Mix;
    Value *PickB = B.CreateICmpNE(B.CreateAnd(Sh, ConstantInt::get(I32, 1), "hd.b"),
                                  ConstantInt::get(I32, 0), "hd.s");
    B.CreateCondBr(PickB, DispBBs[HubB], DispBBs[HubA]);
  };

  auto buildHomomorphicBinOp = [&](BasicBlock *BB, size_t HIdx, uint64_t OpSalt,
                                   auto &&HomComputeFn) {
    IRBuilder<> B(BB);
    Value *Dst = emitFetchU8(B);
    Value *RA = emitFetchU8(B);
    Value *RB = emitFetchU8(B);
    Value *Wc = emitFetchU8(B);
    Value *RA64 = B.CreateZExt(RA, I64, "ha.i");
    Value *RB64 = B.CreateZExt(RB, I64, "hb.i");
    Value *EA = B.CreateLoad(I64, B.CreateInBoundsGEP(I64, VRegsArg, RA64), "ha.e");
    Value *BA = B.CreateLoad(
        I64, B.CreateInBoundsGEP(VRegKeyArrTy, VRegKeys, {ConstantInt::get(I64, 0), RA64}),
        "ha.b");
    Value *EB = B.CreateLoad(I64, B.CreateInBoundsGEP(I64, VRegsArg, RB64), "hb.e");
    Value *BBias = B.CreateLoad(
        I64, B.CreateInBoundsGEP(VRegKeyArrTy, VRegKeys, {ConstantInt::get(I64, 0), RB64}),
        "hb.b");
    Value *NewS = stepStateAcc(B, ConstantInt::get(I64, OpSalt));
    Value *NewB = B.CreateAdd(B.CreateMul(NewS, ConstantInt::get(I64, RegKeyMul), "hn.m"),
                              ConstantInt::get(I64, RegKeyAdd), "hn.b");
    Value *EncRes = HomComputeFn(B, EA, BA, EB, BBias, NewB);

    BasicBlock *Fast64BB = BasicBlock::Create(Ctx, "vm.h64." + std::to_string(HIdx), VmFn);
    BasicBlock *NarrowBB = BasicBlock::Create(Ctx, "vm.hnw." + std::to_string(HIdx), VmFn);
    B.CreateCondBr(B.CreateICmpEQ(Wc, ConstantInt::get(I8, 4), "h.is64"), Fast64BB, NarrowBB);

    IRBuilder<> FB(Fast64BB);
    Value *DstF = FB.CreateZExt(Dst, I64, "hf.d");
    FB.CreateStore(NewB,
                   FB.CreateInBoundsGEP(VRegKeyArrTy, VRegKeys, {ConstantInt::get(I64, 0), DstF}));
    FB.CreateStore(EncRes, FB.CreateInBoundsGEP(I64, VRegsArg, DstF));
    emitNextDisp(FB, HIdx);

    IRBuilder<> NB(NarrowBB);
    Value *PlainR = NB.CreateMul(NB.CreateSub(EncRes, NewB, "hn.d"), EncInv, "hn.p");
    Value *MaskedR = NB.CreateAnd(PlainR, emitVmWidthMask(NB, Wc), "hn.m");
    Value *ReEnc = NB.CreateAdd(NB.CreateMul(MaskedR, EncMul, "hn.rm"), NewB, "hn.re");
    Value *DstN = NB.CreateZExt(Dst, I64, "hn.ds");
    NB.CreateStore(NewB,
                   NB.CreateInBoundsGEP(VRegKeyArrTy, VRegKeys, {ConstantInt::get(I64, 0), DstN}));
    NB.CreateStore(ReEnc, NB.CreateInBoundsGEP(I64, VRegsArg, DstN));
    emitNextDisp(NB, HIdx);
  };

  auto buildBinOpInto = [&](BasicBlock *BB, size_t HIdx, auto &&ComputeFn) {
    IRBuilder<> B(BB);
    Value *Dst = emitFetchU8(B);
    Value *RA = emitFetchU8(B);
    Value *RB = emitFetchU8(B);
    Value *Wc = emitFetchU8(B);
    Value *VA = loadVReg(B, RA);
    Value *VB = loadVReg(B, RB);
    Value *Res = ComputeFn(B, VA, VB, Wc);
    Value *Masked = B.CreateAnd(Res, emitVmWidthMask(B, Wc), "bm");
    storeVReg(B, Dst, Masked);
    emitNextDisp(B, HIdx);
  };

  auto buildLoadInto = [&](BasicBlock *BB, size_t HIdx, Type *LoadTy) {
    IRBuilder<> B(BB);
    Value *Dst = emitFetchU8(B);
    Value *PtrIdx = emitFetchU8(B);
    Value *Addr = loadVPtr(B, PtrIdx);
    LoadInst *LV = B.CreateLoad(LoadTy, Addr, "vml");
    LV->setAlignment(Align(1));
    Value *V64 = (LoadTy == I64) ? static_cast<Value *>(LV) : B.CreateZExt(LV, I64);
    storeVReg(B, Dst, V64);
    emitNextDisp(B, HIdx);
  };

  auto buildStoreInto = [&](BasicBlock *BB, size_t HIdx, Type *StoreTy) {
    IRBuilder<> B(BB);
    Value *PtrIdx = emitFetchU8(B);
    Value *ValIdx = emitFetchU8(B);
    Value *Addr = loadVPtr(B, PtrIdx);
    Value *V64 = loadVReg(B, ValIdx);
    Value *SV = (StoreTy == I64) ? V64 : B.CreateTrunc(V64, StoreTy);
    StoreInst *SI = B.CreateStore(SV, Addr);
    SI->setAlignment(Align(1));
    emitNextDisp(B, HIdx);
  };

  for (size_t h = 0; h < NumPhys; ++h) {
    const PhysHandlerSpec &Spec = Unit.PhysHandlers[h];
    BasicBlock *HBB = HandlerBBs[h];
    uint8_t Var = Spec.Variant;

    switch (Spec.LogicalOp) {
    case VM_LOAD_IMM: {
      IRBuilder<> B(HBB);
      Value *Dst = emitFetchU8(B);
      Value *Idx64 = B.CreateZExt(emitFetchU16(B), I64, "immi");
      Value *Ptr = B.CreateInBoundsGEP(ImmArrTy, ImmGV, {ConstantInt::get(I64, 0), Idx64}, "ip");
      Value *Enc = B.CreateLoad(I64, Ptr, "ie");
      Value *IdxTerm = B.CreateMul(Idx64, ConstantInt::get(I64, ImmMul), "im");
      Value *Mix = nullptr;
      if (Var == 0) {
        Mix = B.CreateXor(B.CreateXor(ImmKey, ConstantInt::get(I64, ImmSalt), "ik1"), IdxTerm,
                          "imx");
      } else if (Var == 1) {
        Value *KI = insertOpaqueBarrier(B, M, B.CreateXor(ImmKey, IdxTerm, "ik1"), "ikb");
        Mix = B.CreateXor(KI, ConstantInt::get(I64, ImmSalt), "imx");
      } else {
        uint64_t KOff = nextRand(rng) | 1ULL;
        Value *KShift = insertOpaqueBarrier(
            B, M, B.CreateAdd(ImmKey, ConstantInt::get(I64, KOff), "iks"), "ikb");
        Value *KRec = B.CreateSub(KShift, ConstantInt::get(I64, KOff), "ikr");
        Mix = B.CreateXor(B.CreateXor(KRec, IdxTerm, "ik1"), ConstantInt::get(I64, ImmSalt),
                          "imx");
      }
      storeVReg(B, Dst, B.CreateXor(Enc, Mix, "iv"));
      emitNextDisp(B, h);
      break;
    }
    case VM_MOV_REG: {
      IRBuilder<> B(HBB);
      Value *Dst = emitFetchU8(B);
      Value *Src = emitFetchU8(B);
      Value *Val = loadVReg(B, Src);
      if (Var == 1) {
        uint64_t Mk = nextRand(rng) | 1ULL;
        Value *B1 = insertOpaqueBarrier(B, M, B.CreateXor(Val, ConstantInt::get(I64, Mk), "mv1"),
                                        "mvb");
        Val = B.CreateXor(B1, ConstantInt::get(I64, Mk), "mv2");
      }
      storeVReg(B, Dst, Val);
      emitNextDisp(B, h);
      break;
    }
    case VM_MOV_PTR: {
      IRBuilder<> B(HBB);
      Value *Dst = emitFetchU8(B);
      Value *Src = emitFetchU8(B);
      storeVPtr(B, Dst, loadVPtr(B, Src));
      emitNextDisp(B, h);
      break;
    }
    case VM_ADD: {
      uint64_t OpSalt = nextRand(rng) | 1ULL;
      if (Var == 0) {
        buildHomomorphicBinOp(
            HBB, h, OpSalt,
            [](IRBuilder<> &B, Value *EA, Value *BA, Value *EB, Value *BBias, Value *NewB) {
              Value *SumE = B.CreateAdd(EA, EB, "ha0.s");
              Value *Adj = B.CreateSub(B.CreateSub(NewB, BA, "ha0.b1"), BBias, "ha0.b2");
              return B.CreateAdd(SumE, Adj, "ha0.r");
            });
      } else if (Var == 1) {
        buildHomomorphicBinOp(
            HBB, h, OpSalt,
            [&](IRBuilder<> &B, Value *EA, Value *BA, Value *EB, Value *BBias, Value *NewB) {
              Value *TA = insertOpaqueBarrier(B, M, B.CreateSub(EA, BA, "ha1.a"), "ha1.ba");
              Value *TB = insertOpaqueBarrier(B, M, B.CreateSub(EB, BBias, "ha1.b"), "ha1.bb");
              return B.CreateAdd(B.CreateAdd(TA, TB, "ha1.s"), NewB, "ha1.r");
            });
      } else {
        buildHomomorphicBinOp(
            HBB, h, OpSalt,
            [&](IRBuilder<> &B, Value *EA, Value *BA, Value *EB, Value *BBias, Value *NewB) {
              Value *L = insertOpaqueBarrier(
                  B, M, B.CreateAdd(EA, B.CreateSub(NewB, BA, "ha2.nb"), "ha2.l"), "ha2.lb");
              Value *R = B.CreateSub(EB, BBias, "ha2.r");
              return B.CreateAdd(L, R, "ha2.out");
            });
      }
      break;
    }
    case VM_SUB: {
      uint64_t OpSalt = nextRand(rng) | 1ULL;
      if (Var == 0) {
        buildHomomorphicBinOp(
            HBB, h, OpSalt,
            [](IRBuilder<> &B, Value *EA, Value *BA, Value *EB, Value *BBias, Value *NewB) {
              Value *DiffE = B.CreateSub(EA, EB, "hs0.d");
              Value *Adj = B.CreateAdd(B.CreateSub(NewB, BA, "hs0.b1"), BBias, "hs0.b2");
              return B.CreateAdd(DiffE, Adj, "hs0.r");
            });
      } else if (Var == 1) {
        buildHomomorphicBinOp(
            HBB, h, OpSalt,
            [&](IRBuilder<> &B, Value *EA, Value *BA, Value *EB, Value *BBias, Value *NewB) {
              Value *TA = insertOpaqueBarrier(B, M, B.CreateSub(EA, BA, "hs1.a"), "hs1.ba");
              Value *TB = insertOpaqueBarrier(B, M, B.CreateSub(EB, BBias, "hs1.b"), "hs1.bb");
              return B.CreateAdd(B.CreateSub(TA, TB, "hs1.d"), NewB, "hs1.r");
            });
      } else {
        buildHomomorphicBinOp(
            HBB, h, OpSalt,
            [&](IRBuilder<> &B, Value *EA, Value *BA, Value *EB, Value *BBias, Value *NewB) {
              Value *L = insertOpaqueBarrier(
                  B, M, B.CreateAdd(EA, B.CreateSub(NewB, BA, "hs2.nb"), "hs2.l"), "hs2.lb");
              Value *R = B.CreateSub(EB, BBias, "hs2.r");
              return B.CreateSub(L, R, "hs2.out");
            });
      }
      break;
    }
    case VM_MUL: {
      uint64_t OpSalt = nextRand(rng) | 1ULL;
      if (Var == 0) {
        buildHomomorphicBinOp(
            HBB, h, OpSalt,
            [&](IRBuilder<> &B, Value *EA, Value *BA, Value *EB, Value *BBias, Value *NewB) {
              Value *TA = insertOpaqueBarrier(B, M, B.CreateSub(EA, BA, "hm0.a"), "hm0.ba");
              Value *TB = insertOpaqueBarrier(B, M, B.CreateSub(EB, BBias, "hm0.b"), "hm0.bb");
              return B.CreateAdd(B.CreateMul(B.CreateMul(TA, TB, "hm0.p"), EncInv, "hm0.i"), NewB,
                                 "hm0.r");
            });
      } else if (Var == 1) {
        uint64_t K1 = nextRand(rng) | 1ULL;
        buildHomomorphicBinOp(
            HBB, h, OpSalt,
            [&, K1](IRBuilder<> &B, Value *EA, Value *BA, Value *EB, Value *BBias, Value *NewB) {
              Value *TA = B.CreateSub(EA, BA, "hm1.a");
              Value *TB = B.CreateSub(EB, BBias, "hm1.b");
              Value *TAB = insertOpaqueBarrier(
                  B, M, B.CreateAdd(TA, ConstantInt::get(I64, K1), "hm1.k"), "hm1.kb");
              Value *Prod = B.CreateSub(B.CreateMul(TAB, TB, "hm1.p"),
                                        B.CreateMul(ConstantInt::get(I64, K1), TB, "hm1.c"),
                                        "hm1.q");
              return B.CreateAdd(B.CreateMul(Prod, EncInv, "hm1.i"), NewB, "hm1.r");
            });
      } else {
        uint64_t K1 = nextRand(rng) | 1ULL;
        uint64_t K2 = nextRand(rng) | 1ULL;
        uint64_t K12 = K1 * K2;
        buildHomomorphicBinOp(
            HBB, h, OpSalt,
            [&, K1, K2, K12](IRBuilder<> &B, Value *EA, Value *BA, Value *EB, Value *BBias,
                             Value *NewB) {
              Value *TA = B.CreateSub(EA, BA, "hm2.a");
              Value *TB = B.CreateSub(EB, BBias, "hm2.b");
              Value *TAB = insertOpaqueBarrier(
                  B, M, B.CreateAdd(TA, ConstantInt::get(I64, K1), "hm2.ka"), "hm2.ba");
              Value *TBB = insertOpaqueBarrier(
                  B, M, B.CreateAdd(TB, ConstantInt::get(I64, K2), "hm2.kb"), "hm2.bb");
              Value *P = B.CreateMul(TAB, TBB, "hm2.p");
              Value *S1 =
                  B.CreateSub(P, B.CreateMul(ConstantInt::get(I64, K1), TB, "hm2.c1"), "hm2.s1");
              Value *S2 =
                  B.CreateSub(S1, B.CreateMul(ConstantInt::get(I64, K2), TA, "hm2.c2"), "hm2.s2");
              Value *Prod = B.CreateSub(S2, ConstantInt::get(I64, K12), "hm2.q");
              return B.CreateAdd(B.CreateMul(Prod, EncInv, "hm2.i"), NewB, "hm2.r");
            });
      }
      break;
    }
    case VM_UDIV:
      buildBinOpInto(HBB, h, [&](IRBuilder<> &B, Value *A, Value *C, Value *) {
        Value *SafeC = B.CreateSelect(B.CreateICmpEQ(C, ConstantInt::get(I64, 0)),
                                      ConstantInt::get(I64, 1), C);
        return B.CreateUDiv(A, SafeC);
      });
      break;
    case VM_SDIV:
      buildBinOpInto(HBB, h, [&](IRBuilder<> &B, Value *A, Value *C, Value *Wc) {
        Value *SA = emitSignExtWc(B, A, Wc);
        Value *SC = emitSignExtWc(B, C, Wc);
        Value *IsZero = B.CreateICmpEQ(SC, ConstantInt::get(I64, 0));
        Value *IsMinDiv = B.CreateAnd(B.CreateICmpEQ(SA, ConstantInt::get(I64, 1ULL << 63)),
                                      B.CreateICmpEQ(SC, ConstantInt::get(I64, ~0ULL)));
        Value *SafeC = B.CreateSelect(B.CreateOr(IsZero, IsMinDiv), ConstantInt::get(I64, 1), SC);
        return B.CreateSDiv(SA, SafeC);
      });
      break;
    case VM_UREM:
      buildBinOpInto(HBB, h, [&](IRBuilder<> &B, Value *A, Value *C, Value *) {
        Value *SafeC = B.CreateSelect(B.CreateICmpEQ(C, ConstantInt::get(I64, 0)),
                                      ConstantInt::get(I64, 1), C);
        return B.CreateURem(A, SafeC);
      });
      break;
    case VM_SREM:
      buildBinOpInto(HBB, h, [&](IRBuilder<> &B, Value *A, Value *C, Value *Wc) {
        Value *SA = emitSignExtWc(B, A, Wc);
        Value *SC = emitSignExtWc(B, C, Wc);
        Value *IsZero = B.CreateICmpEQ(SC, ConstantInt::get(I64, 0));
        Value *IsMinDiv = B.CreateAnd(B.CreateICmpEQ(SA, ConstantInt::get(I64, 1ULL << 63)),
                                      B.CreateICmpEQ(SC, ConstantInt::get(I64, ~0ULL)));
        Value *SafeC = B.CreateSelect(B.CreateOr(IsZero, IsMinDiv), ConstantInt::get(I64, 1), SC);
        return B.CreateSRem(SA, SafeC);
      });
      break;
    case VM_XOR:
      if (Var == 0) {
        buildBinOpInto(HBB, h, [](IRBuilder<> &B, Value *A, Value *C, Value *) {
          return B.CreateXor(A, C);
        });
      } else if (Var == 1) {
        uint64_t S1 = nextRand(rng) | 1ULL;
        uint64_t M1 = nextRand(rng) | 1ULL;
        buildBinOpInto(HBB, h, [&, S1, M1](IRBuilder<> &B, Value *A, Value *C, Value *) {
          Value *Slot = B.CreateAnd(B.CreateXor(C, ConstantInt::get(I64, S1), "x1s"),
                                    ConstantInt::get(I64, 3), "x1i");
          Value *MPtr =
              B.CreateInBoundsGEP(VmScratchTy, VmMbaScratch, {ConstantInt::get(I64, 0), Slot}, "x1p");
          B.CreateStore(B.CreateXor(B.CreateOr(A, C, "x1o"), ConstantInt::get(I64, M1), "x1e"),
                        MPtr, true);
          Value *O = B.CreateXor(B.CreateLoad(I64, MPtr, true, "x1l"), ConstantInt::get(I64, M1),
                                 "x1b");
          return B.CreateSub(O, B.CreateAnd(A, C, "x1a"), "x1r");
        });
      } else {
        uint64_t S2 = nextRand(rng) | 1ULL;
        uint64_t M2 = nextRand(rng) | 1ULL;
        buildBinOpInto(HBB, h, [&, S2, M2](IRBuilder<> &B, Value *A, Value *C, Value *) {
          Value *Slot = B.CreateAnd(B.CreateXor(C, ConstantInt::get(I64, S2), "x2sl"),
                                    ConstantInt::get(I64, 3), "x2i");
          Value *MPtr =
              B.CreateInBoundsGEP(VmScratchTy, VmMbaScratch, {ConstantInt::get(I64, 0), Slot}, "x2p");
          B.CreateStore(B.CreateXor(B.CreateAdd(A, C, "x2s"), ConstantInt::get(I64, M2), "x2e"),
                        MPtr, true);
          Value *S = B.CreateXor(B.CreateLoad(I64, MPtr, true, "x2l"), ConstantInt::get(I64, M2),
                                 "x2b");
          Value *D = B.CreateShl(B.CreateAnd(A, C, "x2a"), ConstantInt::get(I64, 1), "x2d");
          return B.CreateSub(S, D, "x2r");
        });
      }
      break;
    case VM_AND:
      if (Var == 0) {
        buildBinOpInto(HBB, h, [](IRBuilder<> &B, Value *A, Value *C, Value *) {
          return B.CreateAnd(A, C);
        });
      } else {
        uint64_t Sn = nextRand(rng) | 1ULL;
        uint64_t Mn = nextRand(rng) | 1ULL;
        buildBinOpInto(HBB, h, [&, Sn, Mn](IRBuilder<> &B, Value *A, Value *C, Value *) {
          Value *Slot = B.CreateAnd(B.CreateXor(C, ConstantInt::get(I64, Sn), "n1sl"),
                                    ConstantInt::get(I64, 3), "n1i");
          Value *MPtr =
              B.CreateInBoundsGEP(VmScratchTy, VmMbaScratch, {ConstantInt::get(I64, 0), Slot}, "n1p");
          B.CreateStore(B.CreateXor(B.CreateAdd(A, C, "n1s"), ConstantInt::get(I64, Mn), "n1e"),
                        MPtr, true);
          Value *S = B.CreateXor(B.CreateLoad(I64, MPtr, true, "n1l"), ConstantInt::get(I64, Mn),
                                 "n1b");
          return B.CreateSub(S, B.CreateOr(A, C, "n1o"), "n1r");
        });
      }
      break;
    case VM_OR:
      if (Var == 0) {
        buildBinOpInto(HBB, h, [](IRBuilder<> &B, Value *A, Value *C, Value *) {
          return B.CreateOr(A, C);
        });
      } else {
        uint64_t So = nextRand(rng) | 1ULL;
        uint64_t Mo = nextRand(rng) | 1ULL;
        buildBinOpInto(HBB, h, [&, So, Mo](IRBuilder<> &B, Value *A, Value *C, Value *) {
          Value *Slot = B.CreateAnd(B.CreateXor(C, ConstantInt::get(I64, So), "o1sl"),
                                    ConstantInt::get(I64, 3), "o1i");
          Value *MPtr =
              B.CreateInBoundsGEP(VmScratchTy, VmMbaScratch, {ConstantInt::get(I64, 0), Slot}, "o1p");
          B.CreateStore(B.CreateXor(B.CreateXor(A, C, "o1x"), ConstantInt::get(I64, Mo), "o1e"),
                        MPtr, true);
          Value *X = B.CreateXor(B.CreateLoad(I64, MPtr, true, "o1l"), ConstantInt::get(I64, Mo),
                                 "o1b");
          return B.CreateAdd(X, B.CreateAnd(A, C, "o1a"), "o1r");
        });
      }
      break;
    case VM_SHL:
      buildBinOpInto(HBB, h, [&](IRBuilder<> &B, Value *A, Value *C, Value *) {
        return B.CreateShl(A, B.CreateAnd(C, ConstantInt::get(I64, 63)));
      });
      break;
    case VM_LSHR:
      buildBinOpInto(HBB, h, [&](IRBuilder<> &B, Value *A, Value *C, Value *) {
        return B.CreateLShr(A, B.CreateAnd(C, ConstantInt::get(I64, 63)));
      });
      break;
    case VM_ASHR:
      buildBinOpInto(HBB, h, [&](IRBuilder<> &B, Value *A, Value *C, Value *Wc) {
        Value *SA = emitSignExtWc(B, A, Wc);
        return B.CreateAShr(SA, B.CreateAnd(C, ConstantInt::get(I64, 63)));
      });
      break;
    case VM_ZEXT: {
      IRBuilder<> B(HBB);
      Value *Dst = emitFetchU8(B);
      Value *Src = emitFetchU8(B);
      Value *SrcWc = emitFetchU8(B);
      (void)emitFetchU8(B);
      Value *V = B.CreateAnd(loadVReg(B, Src), emitVmWidthMask(B, SrcWc));
      storeVReg(B, Dst, V);
      emitNextDisp(B, h);
      break;
    }
    case VM_SEXT: {
      IRBuilder<> B(HBB);
      Value *Dst = emitFetchU8(B);
      Value *Src = emitFetchU8(B);
      Value *SrcWc = emitFetchU8(B);
      Value *DstWc = emitFetchU8(B);
      Value *SX = emitSignExtWc(B, loadVReg(B, Src), SrcWc);
      storeVReg(B, Dst, B.CreateAnd(SX, emitVmWidthMask(B, DstWc)));
      emitNextDisp(B, h);
      break;
    }
    case VM_TRUNC: {
      IRBuilder<> B(HBB);
      Value *Dst = emitFetchU8(B);
      Value *Src = emitFetchU8(B);
      Value *DstWc = emitFetchU8(B);
      storeVReg(B, Dst, B.CreateAnd(loadVReg(B, Src), emitVmWidthMask(B, DstWc)));
      emitNextDisp(B, h);
      break;
    }
    case VM_ICMP: {
      IRBuilder<> B(HBB);
      Value *Dst = emitFetchU8(B);
      Value *RA = emitFetchU8(B);
      Value *RB = emitFetchU8(B);
      Value *Pred = emitFetchU8(B);
      Value *Wc = emitFetchU8(B);
      Value *Mask = emitVmWidthMask(B, Wc);
      Value *UA = B.CreateAnd(loadVReg(B, RA), Mask);
      Value *UB = B.CreateAnd(loadVReg(B, RB), Mask);
      Value *SA = emitSignExtWc(B, UA, Wc);
      Value *SB = emitSignExtWc(B, UB, Wc);

      Value *R = ConstantInt::getFalse(Ctx);
      if (Var == 0) {
        R = B.CreateSelect(B.CreateICmpEQ(Pred, ConstantInt::get(I8, 0)), B.CreateICmpEQ(UA, UB), R);
        R = B.CreateSelect(B.CreateICmpEQ(Pred, ConstantInt::get(I8, 1)), B.CreateICmpNE(UA, UB), R);
        R = B.CreateSelect(B.CreateICmpEQ(Pred, ConstantInt::get(I8, 2)), B.CreateICmpULT(UA, UB), R);
        R = B.CreateSelect(B.CreateICmpEQ(Pred, ConstantInt::get(I8, 3)), B.CreateICmpULE(UA, UB), R);
        R = B.CreateSelect(B.CreateICmpEQ(Pred, ConstantInt::get(I8, 4)), B.CreateICmpUGT(UA, UB), R);
        R = B.CreateSelect(B.CreateICmpEQ(Pred, ConstantInt::get(I8, 5)), B.CreateICmpUGE(UA, UB), R);
        R = B.CreateSelect(B.CreateICmpEQ(Pred, ConstantInt::get(I8, 6)), B.CreateICmpSLT(SA, SB), R);
        R = B.CreateSelect(B.CreateICmpEQ(Pred, ConstantInt::get(I8, 7)), B.CreateICmpSLE(SA, SB), R);
        R = B.CreateSelect(B.CreateICmpEQ(Pred, ConstantInt::get(I8, 8)), B.CreateICmpSGT(SA, SB), R);
        R = B.CreateSelect(B.CreateICmpEQ(Pred, ConstantInt::get(I8, 9)), B.CreateICmpSGE(SA, SB), R);
      } else {
        R = B.CreateSelect(B.CreateICmpEQ(Pred, ConstantInt::get(I8, 9)), B.CreateICmpSGE(SA, SB), R);
        R = B.CreateSelect(B.CreateICmpEQ(Pred, ConstantInt::get(I8, 8)), B.CreateICmpSGT(SA, SB), R);
        R = B.CreateSelect(B.CreateICmpEQ(Pred, ConstantInt::get(I8, 7)), B.CreateICmpSLE(SA, SB), R);
        R = B.CreateSelect(B.CreateICmpEQ(Pred, ConstantInt::get(I8, 6)), B.CreateICmpSLT(SA, SB), R);
        R = B.CreateSelect(B.CreateICmpEQ(Pred, ConstantInt::get(I8, 5)), B.CreateICmpUGE(UA, UB), R);
        R = B.CreateSelect(B.CreateICmpEQ(Pred, ConstantInt::get(I8, 4)), B.CreateICmpUGT(UA, UB), R);
        R = B.CreateSelect(B.CreateICmpEQ(Pred, ConstantInt::get(I8, 3)), B.CreateICmpULE(UA, UB), R);
        R = B.CreateSelect(B.CreateICmpEQ(Pred, ConstantInt::get(I8, 2)), B.CreateICmpULT(UA, UB), R);
        R = B.CreateSelect(B.CreateICmpEQ(Pred, ConstantInt::get(I8, 1)), B.CreateICmpNE(UA, UB), R);
        R = B.CreateSelect(B.CreateICmpEQ(Pred, ConstantInt::get(I8, 0)), B.CreateICmpEQ(UA, UB), R);
      }
      storeVReg(B, Dst, B.CreateZExt(R, I64));
      emitNextDisp(B, h);
      break;
    }
    case VM_ICMP_PTR: {
      IRBuilder<> B(HBB);
      Value *Dst = emitFetchU8(B);
      Value *PA = emitFetchU8(B);
      Value *PB = emitFetchU8(B);
      Value *IsNe = emitFetchU8(B);
      Value *A = loadVPtr(B, PA);
      Value *C = loadVPtr(B, PB);
      Value *Eq = B.CreateICmpEQ(A, C);
      Value *Res =
          B.CreateSelect(B.CreateICmpNE(IsNe, ConstantInt::get(I8, 0)), B.CreateNot(Eq), Eq);
      storeVReg(B, Dst, B.CreateZExt(Res, I64));
      emitNextDisp(B, h);
      break;
    }
    case VM_SELECT_REG: {
      IRBuilder<> B(HBB);
      Value *Dst = emitFetchU8(B);
      Value *CondR = emitFetchU8(B);
      Value *TR = emitFetchU8(B);
      Value *FR = emitFetchU8(B);
      Value *Cond = B.CreateICmpNE(B.CreateAnd(loadVReg(B, CondR), ConstantInt::get(I64, 1)),
                                   ConstantInt::get(I64, 0));
      storeVReg(B, Dst, B.CreateSelect(Cond, loadVReg(B, TR), loadVReg(B, FR)));
      emitNextDisp(B, h);
      break;
    }
    case VM_SELECT_PTR: {
      IRBuilder<> B(HBB);
      Value *Dst = emitFetchU8(B);
      Value *CondR = emitFetchU8(B);
      Value *TP = emitFetchU8(B);
      Value *FP = emitFetchU8(B);
      Value *Cond = B.CreateICmpNE(B.CreateAnd(loadVReg(B, CondR), ConstantInt::get(I64, 1)),
                                   ConstantInt::get(I64, 0));
      storeVPtr(B, Dst, B.CreateSelect(Cond, loadVPtr(B, TP), loadVPtr(B, FP)));
      emitNextDisp(B, h);
      break;
    }
    case VM_LOAD8:
      buildLoadInto(HBB, h, I8);
      break;
    case VM_LOAD16:
      buildLoadInto(HBB, h, I16);
      break;
    case VM_LOAD32:
      buildLoadInto(HBB, h, I32);
      break;
    case VM_LOAD64:
      buildLoadInto(HBB, h, I64);
      break;
    case VM_LOAD_PTR: {
      IRBuilder<> B(HBB);
      Value *Dst = emitFetchU8(B);
      Value *Src = emitFetchU8(B);
      LoadInst *LV = B.CreateLoad(PtrTy, loadVPtr(B, Src), "vmlp");
      LV->setAlignment(Align(1));
      storeVPtr(B, Dst, LV);
      emitNextDisp(B, h);
      break;
    }
    case VM_STORE8:
      buildStoreInto(HBB, h, I8);
      break;
    case VM_STORE16:
      buildStoreInto(HBB, h, I16);
      break;
    case VM_STORE32:
      buildStoreInto(HBB, h, I32);
      break;
    case VM_STORE64:
      buildStoreInto(HBB, h, I64);
      break;
    case VM_STORE_PTR: {
      IRBuilder<> B(HBB);
      Value *DstPtrIdx = emitFetchU8(B);
      Value *ValPtrIdx = emitFetchU8(B);
      StoreInst *SI = B.CreateStore(loadVPtr(B, ValPtrIdx), loadVPtr(B, DstPtrIdx));
      SI->setAlignment(Align(1));
      emitNextDisp(B, h);
      break;
    }
    case VM_GEP_PTR: {
      IRBuilder<> B(HBB);
      Value *DstP = emitFetchU8(B);
      Value *BaseP = emitFetchU8(B);
      Value *OffR = emitFetchU8(B);
      Value *ResP = B.CreateGEP(I8, loadVPtr(B, BaseP), loadVReg(B, OffR), "vm.gep");
      storeVPtr(B, DstP, ResP);
      emitNextDisp(B, h);
      break;
    }
    case VM_JMP: {
      IRBuilder<> B(HBB);
      Value *Tgt = emitFetchU16(B);
      B.CreateStore(Tgt, PcVar);
      emitNextDisp(B, h);
      break;
    }
    case VM_JZ: {
      IRBuilder<> B(HBB);
      Value *CondR = emitFetchU8(B);
      Value *Tgt = emitFetchU16(B);
      Value *CurPc = B.CreateLoad(I32, PcVar);
      Value *IsZero = B.CreateICmpEQ(B.CreateAnd(loadVReg(B, CondR), ConstantInt::get(I64, 1)),
                                     ConstantInt::get(I64, 0));
      B.CreateStore(B.CreateSelect(IsZero, Tgt, CurPc), PcVar);
      emitNextDisp(B, h);
      break;
    }
    case VM_JNZ: {
      IRBuilder<> B(HBB);
      Value *CondR = emitFetchU8(B);
      Value *Tgt = emitFetchU16(B);
      Value *CurPc = B.CreateLoad(I32, PcVar);
      Value *IsNZ = B.CreateICmpNE(B.CreateAnd(loadVReg(B, CondR), ConstantInt::get(I64, 1)),
                                   ConstantInt::get(I64, 0));
      B.CreateStore(B.CreateSelect(IsNZ, Tgt, CurPc), PcVar);
      emitNextDisp(B, h);
      break;
    }
    case VM_RET: {
      BasicBlock *RetIntBB = BasicBlock::Create(Ctx, "vm.ret.int", VmFn);
      BasicBlock *RetPtrBB = BasicBlock::Create(Ctx, "vm.ret.ptr", VmFn);
      IRBuilder<> B(HBB);
      Value *Mode = emitFetchU8(B);
      Value *Slot = emitFetchU8(B);
      SwitchInst *Sw = B.CreateSwitch(Mode, ExitBB, 2);
      Sw->addCase(cast<ConstantInt>(ConstantInt::get(I8, 1)), RetIntBB);
      Sw->addCase(cast<ConstantInt>(ConstantInt::get(I8, 2)), RetPtrBB);

      IRBuilder<> IB(RetIntBB);
      IB.CreateStore(loadVReg(IB, Slot), RetIntArg);
      IB.CreateBr(ExitBB);

      IRBuilder<> PB(RetPtrBB);
      PB.CreateStore(loadVPtr(PB, Slot), RetPtrArg);
      PB.CreateBr(ExitBB);
      break;
    }
    case VM_CALL_HOST: {
      if (Unit.HostCalls.empty()) {
        IRBuilder<> B(HBB);
        B.CreateBr(TrapBB);
      } else {
        BasicBlock *ReadLoopHdr = BasicBlock::Create(Ctx, "vm.call.rd.hdr", VmFn);
        BasicBlock *ReadLoopBody = BasicBlock::Create(Ctx, "vm.call.rd.body", VmFn);
        BasicBlock *CallDispatch = BasicBlock::Create(Ctx, "vm.call.disp", VmFn);

        IRBuilder<> HB(HBB);
        Value *Cid = emitFetchU8(HB);
        Value *DstSlot = emitFetchU8(HB);
        Value *ArgCnt = emitFetchU8(HB);
        HB.CreateBr(ReadLoopHdr);

        IRBuilder<> LH(ReadLoopHdr);
        PHINode *Idx = LH.CreatePHI(I8, 2, "ci");
        Idx->addIncoming(ConstantInt::get(I8, 0), HBB);
        LH.CreateCondBr(LH.CreateICmpULT(Idx, ArgCnt), ReadLoopBody, CallDispatch);

        IRBuilder<> LB(ReadLoopBody);
        Value *SlotB = emitFetchU8(LB);
        Value *SlotPtr = LB.CreateInBoundsGEP(
            ArrayType::get(I8, 8), CallArgsSlot,
            {ConstantInt::get(I64, 0), LB.CreateZExt(Idx, I64)});
        LB.CreateStore(SlotB, SlotPtr);
        Idx->addIncoming(LB.CreateAdd(Idx, ConstantInt::get(I8, 1)), ReadLoopBody);
        LB.CreateBr(ReadLoopHdr);

        IRBuilder<> CD(CallDispatch);
        SwitchInst *Sw =
            CD.CreateSwitch(Cid, TrapBB, static_cast<unsigned>(Unit.HostCalls.size()));

        for (size_t i = 0; i < Unit.HostCalls.size(); ++i) {
          BasicBlock *CaseBB = BasicBlock::Create(Ctx, "vm.call.c" + std::to_string(i), VmFn);
          Sw->addCase(cast<ConstantInt>(ConstantInt::get(I8, static_cast<uint8_t>(i))), CaseBB);
          IRBuilder<> CB(CaseBB);

          Function *Callee = Unit.HostCalls[i].Callee;
          FunctionType *FTy = Callee->getFunctionType();
          SmallVector<Value *, 8> CallArgs;
          for (unsigned a = 0; a < FTy->getNumParams(); ++a) {
            Value *ArgSlotPtr = CB.CreateInBoundsGEP(
                ArrayType::get(I8, 8), CallArgsSlot,
                {ConstantInt::get(I64, 0), ConstantInt::get(I64, a)});
            Value *ASlot = CB.CreateLoad(I8, ArgSlotPtr);
            Type *PTy = FTy->getParamType(a);
            if (isVmPtrType(PTy)) {
              CallArgs.push_back(loadVPtr(CB, ASlot));
            } else {
              Value *V64 = loadVReg(CB, ASlot);
              CallArgs.push_back((PTy == I64) ? V64 : CB.CreateTrunc(V64, PTy));
            }
          }
          CallInst *CI = CB.CreateCall(FTy, Callee, CallArgs);
          CI->setCallingConv(Unit.HostCalls[i].CC);
          Type *RetTy = FTy->getReturnType();
          if (isVmPtrType(RetTy)) {
            storeVPtr(CB, DstSlot, CI);
          } else if (!RetTy->isVoidTy()) {
            Value *V64 = (RetTy == I64) ? static_cast<Value *>(CI) : CB.CreateZExt(CI, I64);
            storeVReg(CB, DstSlot, V64);
          }
          emitNextDisp(CB, h);
        }
      }
      break;
    }
    case VM_ADD_MUL: {
      IRBuilder<> B(HBB);
      Value *Dst = emitFetchU8(B);
      Value *RA = emitFetchU8(B);
      Value *RB = emitFetchU8(B);
      Value *RC = emitFetchU8(B);
      Value *Wc = emitFetchU8(B);
      Value *Sum = B.CreateAdd(loadVReg(B, RA), loadVReg(B, RB), "am.s");
      Value *Prod = B.CreateMul(Sum, loadVReg(B, RC), "am.p");
      storeVReg(B, Dst, B.CreateAnd(Prod, emitVmWidthMask(B, Wc), "am.m"));
      emitNextDisp(B, h);
      break;
    }
    case VM_XOR_ROTL: {
      IRBuilder<> B(HBB);
      Value *Dst = emitFetchU8(B);
      Value *RA = emitFetchU8(B);
      Value *RB = emitFetchU8(B);
      Value *RR = emitFetchU8(B);
      Value *Wc = emitFetchU8(B);
      Value *Mask = emitVmWidthMask(B, Wc);
      Value *Bits = B.CreateSelect(B.CreateICmpEQ(Wc, ConstantInt::get(I8, 3)),
                                   ConstantInt::get(I64, 32), ConstantInt::get(I64, 64));
      Value *BitsM1 = B.CreateSub(Bits, ConstantInt::get(I64, 1));
      Value *X = B.CreateAnd(B.CreateXor(loadVReg(B, RA), loadVReg(B, RB)), Mask);
      Value *RMod = B.CreateAnd(loadVReg(B, RR), BitsM1);
      Value *Comp = B.CreateAnd(B.CreateSub(Bits, RMod), BitsM1);
      Value *Rot = B.CreateOr(B.CreateShl(X, RMod), B.CreateLShr(X, Comp));
      storeVReg(B, Dst, B.CreateAnd(Rot, Mask));
      emitNextDisp(B, h);
      break;
    }
    case VM_LOAD_XOR: {
      IRBuilder<> B(HBB);
      Value *Dst = emitFetchU8(B);
      Value *PtrIdx = emitFetchU8(B);
      Value *RB = emitFetchU8(B);
      Value *Wc = emitFetchU8(B);
      Value *Addr = loadVPtr(B, PtrIdx);
      Value *VB = loadVReg(B, RB);

      BasicBlock *L8BB = BasicBlock::Create(Ctx, "vm.lx.8", VmFn);
      BasicBlock *L16BB = BasicBlock::Create(Ctx, "vm.lx.16", VmFn);
      BasicBlock *L32BB = BasicBlock::Create(Ctx, "vm.lx.32", VmFn);
      BasicBlock *L64BB = BasicBlock::Create(Ctx, "vm.lx.64", VmFn);
      BasicBlock *JoinBB = BasicBlock::Create(Ctx, "vm.lx.join", VmFn);

      SwitchInst *Sw = B.CreateSwitch(Wc, L64BB, 3);
      Sw->addCase(cast<ConstantInt>(ConstantInt::get(I8, 1)), L8BB);
      Sw->addCase(cast<ConstantInt>(ConstantInt::get(I8, 2)), L16BB);
      Sw->addCase(cast<ConstantInt>(ConstantInt::get(I8, 3)), L32BB);

      auto makeCase = [&](BasicBlock *BB, Type *Ty) -> Value * {
        IRBuilder<> CB(BB);
        LoadInst *LI = CB.CreateLoad(Ty, Addr);
        LI->setAlignment(Align(1));
        Value *V64 = (Ty == I64) ? static_cast<Value *>(LI) : CB.CreateZExt(LI, I64);
        CB.CreateBr(JoinBB);
        return V64;
      };
      Value *V8 = makeCase(L8BB, I8);
      Value *V16 = makeCase(L16BB, I16);
      Value *V32 = makeCase(L32BB, I32);
      Value *V64 = makeCase(L64BB, I64);

      IRBuilder<> JB(JoinBB);
      PHINode *Loaded = JB.CreatePHI(I64, 4, "lx.v");
      Loaded->addIncoming(V8, L8BB);
      Loaded->addIncoming(V16, L16BB);
      Loaded->addIncoming(V32, L32BB);
      Loaded->addIncoming(V64, L64BB);
      storeVReg(JB, Dst, JB.CreateAnd(JB.CreateXor(Loaded, VB), emitVmWidthMask(JB, Wc)));
      emitNextDisp(JB, h);
      break;
    }
    default: {
      IRBuilder<> B(HBB);
      B.CreateBr(TrapBB);
      break;
    }
    }
  }

  IRBuilder<> XB(ExitBB);
  XB.CreateRetVoid();

  return VmFn;
}

static void replaceWithVmStub(Function &F, Function *VmFn, const CompiledVmUnit &Unit) {
  LLVMContext &Ctx = F.getContext();
  Type *I64 = Type::getInt64Ty(Ctx);
  Type *PtrTy = PointerType::getUnqual(Ctx);

  stripDebugInfo(F);
  SmallVector<BasicBlock *, 32> OldBBs;
  for (BasicBlock &BB : F) OldBBs.push_back(&BB);
  for (BasicBlock *BB : OldBBs) BB->dropAllReferences();
  for (BasicBlock *BB : OldBBs) BB->eraseFromParent();

  F.removeFnAttr(Attribute::Memory);
  F.removeFnAttr(Attribute::NoSync);
  F.removeFnAttr(Attribute::Speculatable);

  BasicBlock *Entry = BasicBlock::Create(Ctx, "entry", &F);
  IRBuilder<> B(Entry);

  ArrayType *VRegArrTy = ArrayType::get(I64, Unit.NumVRegs);
  ArrayType *VPtrArrTy = ArrayType::get(PtrTy, Unit.NumVPtrs);
  AllocaInst *VRegs = B.CreateAlloca(VRegArrTy, nullptr, "kw.vm.regs");
  VRegs->setAlignment(Align(16));
  AllocaInst *VPtrs = B.CreateAlloca(VPtrArrTy, nullptr, "kw.vm.ptrs");
  VPtrs->setAlignment(Align(16));

  Type *RetTy = F.getReturnType();
  AllocaInst *RetPtrAlloca = nullptr;
  AllocaInst *RetIntAlloca = nullptr;
  if (isVmPtrType(RetTy)) {
    RetPtrAlloca = B.CreateAlloca(PtrTy, nullptr, "kw.vm.retp");
    RetPtrAlloca->setAlignment(Align(8));
  } else if (!RetTy->isVoidTy()) {
    RetIntAlloca = B.CreateAlloca(I64, nullptr, "kw.vm.reti");
    RetIntAlloca->setAlignment(Align(8));
  }

  SmallVector<std::pair<AllocaInst *, uint8_t>, 8> LocalAllocas;
  for (const AllocaSpec &AS : Unit.Allocas) {
    Value *ArrCnt = (AS.ArrayCount == 1) ? nullptr : ConstantInt::get(I64, AS.ArrayCount);
    AllocaInst *LocalA = B.CreateAlloca(AS.AllocTy, ArrCnt, "kw.vm.loc");
    LocalA->setAlignment(AS.Alignment);
    LocalAllocas.push_back({LocalA, AS.PtrSlot});
  }

  Value *RetIntSlot = ConstantPointerNull::get(cast<PointerType>(PtrTy));
  Value *RetPtrSlot = ConstantPointerNull::get(cast<PointerType>(PtrTy));
  if (RetPtrAlloca) {
    B.CreateStore(ConstantPointerNull::get(cast<PointerType>(PtrTy)), RetPtrAlloca);
    RetPtrSlot = RetPtrAlloca;
  } else if (RetIntAlloca) {
    B.CreateStore(ConstantInt::get(I64, 0), RetIntAlloca);
    RetIntSlot = RetIntAlloca;
  }

  Value *Zero64 = ConstantInt::get(I64, 0);
  B.CreateMemSet(VRegs, ConstantInt::get(Type::getInt8Ty(Ctx), 0),
                 static_cast<uint64_t>(Unit.NumVRegs) * 8ULL, Align(16));
  B.CreateStore(ConstantPointerNull::get(cast<PointerType>(PtrTy)),
                B.CreateInBoundsGEP(VPtrArrTy, VPtrs, {Zero64, Zero64}));

  for (auto [LocalA, Slot] : LocalAllocas) {
    Value *SlotP = B.CreateInBoundsGEP(VPtrArrTy, VPtrs, {Zero64, ConstantInt::get(I64, Slot)});
    B.CreateStore(LocalA, SlotP);
  }

  for (auto [C, Slot] : Unit.GlobalPtrs) {
    Value *SlotP = B.CreateInBoundsGEP(VPtrArrTy, VPtrs, {Zero64, ConstantInt::get(I64, Slot)});
    B.CreateStore(C, SlotP);
  }

  for (auto [ArgIdx, Slot] : Unit.IntArgSlots) {
    Value *ArgV = F.getArg(ArgIdx);
    Value *V64 = (ArgV->getType() == I64) ? ArgV : B.CreateZExt(ArgV, I64);
    Value *SlotP = B.CreateInBoundsGEP(VRegArrTy, VRegs, {Zero64, ConstantInt::get(I64, Slot)});
    B.CreateStore(V64, SlotP);
  }

  for (auto [ArgIdx, Slot] : Unit.PtrArgSlots) {
    Value *SlotP = B.CreateInBoundsGEP(VPtrArrTy, VPtrs, {Zero64, ConstantInt::get(I64, Slot)});
    B.CreateStore(F.getArg(ArgIdx), SlotP);
  }

  CallInst *Call = B.CreateCall(VmFn, {VRegs, VPtrs, RetIntSlot, RetPtrSlot});
  Call->setCallingConv(CallingConv::Fast);

  if (RetTy->isVoidTy()) {
    B.CreateRetVoid();
  } else if (isVmPtrType(RetTy)) {
    B.CreateRet(B.CreateLoad(RetTy, RetPtrSlot));
  } else {
    Value *R64 = B.CreateLoad(I64, RetIntSlot);
    B.CreateRet((RetTy == I64) ? R64 : B.CreateTrunc(R64, RetTy));
  }
}

}

VmResult runVirtualization(Module &M, const PassConfig &Cfg, bool IgnoreFunctionOverrides,
                           const std::vector<Function *> &Candidates, RuntimeKeyPool &Pool,
                           std::mt19937_64 &rng) {
  VmResult Result{};

  for (Function *F : Candidates) {
    if (!F || !Cfg.shouldObfuscateFunction(*F)) continue;
    PassMask Active = IgnoreFunctionOverrides ? Cfg.passes : Cfg.effectivePassesFor(*F);
    if (!Active.vm) continue;
    if (!canVirtualizeFunction(*F, M)) continue;

    std::mt19937_64 funcRng(splitmix64(Cfg.seed ^ fnv1a64(F->getName()) ^ 0x564D323030ULL));
    CompiledVmUnit Unit;
    if (!compileFunctionToBytecode(*F, M, Unit, funcRng)) continue;

    ensureRuntimeKeyPool(M, Pool, rng);
    Function *VmFn = buildVmInterpreter(M, Unit, Pool, funcRng);
    replaceWithVmStub(*F, VmFn, Unit);
    F->addFnAttr("kiwi.obfuscated");

    Result.vmInterpreters.push_back(VmFn);
    ++Result.functionsVirtualized;
  }

  return Result;
}

}
