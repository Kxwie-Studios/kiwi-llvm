#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/IR/Constants.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"

#include <vector>

using namespace llvm;

namespace kiwi_llvm {

unsigned runConstantBlinding(Function &F, Module &M, RuntimeKeyPool &Pool, unsigned maxSites,
                             std::mt19937_64 &rng) {
  if (maxSites == 0) return 0;

  struct Site {
    Instruction *Inst;
    unsigned OpIdx;
    ConstantInt *CI;
  };

  std::vector<Site> userSites;
  std::vector<Site> obfSites;

  auto considerOperand = [&](Instruction &I, unsigned idx, bool isObf, bool isShiftAmt) {
    auto *CI = dyn_cast<ConstantInt>(I.getOperand(idx));
    if (!CI) return;
    Type *Ty = CI->getType();
    if (!Ty->isIntegerTy(8) && !Ty->isIntegerTy(16) && !Ty->isIntegerTy(32) && !Ty->isIntegerTy(64))
      return;
    uint64_t val = CI->getZExtValue();
    if (isShiftAmt) {
      unsigned Bits = Ty->getIntegerBitWidth();
      if (val < 1ULL || val >= Bits) return;
    } else {
      if (CI->isZero() || CI->isOne() || CI->isAllOnesValue() || CI->isMinusOne()) return;
      if (val < 2ULL) return;
    }
    if (isObf) {
      obfSites.push_back({&I, idx, CI});
    } else {
      userSites.push_back({&I, idx, CI});
    }
  };

  for (BasicBlock &BB : F) {
    for (Instruction &I : BB) {
      bool isObf = I.getName().starts_with("kw.");

      if (auto *BO = dyn_cast<BinaryOperator>(&I)) {
        auto Op = BO->getOpcode();
        if (Op == Instruction::Add || Op == Instruction::Sub || Op == Instruction::Xor ||
            Op == Instruction::And || Op == Instruction::Or || Op == Instruction::Mul) {
          for (unsigned idx = 0; idx < I.getNumOperands(); ++idx) {
            considerOperand(I, idx, isObf, false);
          }
        } else if (Op == Instruction::Shl || Op == Instruction::LShr || Op == Instruction::AShr) {
          considerOperand(I, 0, isObf, false);
          considerOperand(I, 1, isObf, true);
        }
      } else if (isa<ICmpInst>(&I)) {
        for (unsigned idx = 0; idx < I.getNumOperands(); ++idx) {
          considerOperand(I, idx, isObf, false);
        }
      } else if (isa<SelectInst>(&I)) {
        considerOperand(I, 1, isObf, false);
        considerOperand(I, 2, isObf, false);
      } else if (isa<StoreInst>(&I)) {
        considerOperand(I, 0, isObf, false);
      } else if (auto *RI = dyn_cast<ReturnInst>(&I)) {
        if (RI->getReturnValue()) {
          considerOperand(I, 0, isObf, false);
        }
      } else if (auto *CI = dyn_cast<CallInst>(&I)) {
        if (CI->isInlineAsm()) continue;
        Function *Callee = CI->getCalledFunction();
        if (Callee && (Callee->isIntrinsic() || Callee->getName().starts_with("__kiwi_"))) {
          continue;
        }
        for (unsigned idx = 0; idx < CI->arg_size(); ++idx) {
          if (CI->paramHasAttr(idx, Attribute::ImmArg)) continue;
          considerOperand(I, idx, isObf, false);
        }
      }
    }
  }

  std::vector<Site> worklist;
  worklist.reserve(maxSites);
  for (const Site &S : userSites) {
    if (worklist.size() >= maxSites) break;
    worklist.push_back(S);
  }
  for (const Site &S : obfSites) {
    if (worklist.size() >= maxSites) break;
    worklist.push_back(S);
  }

  for (const Site &S : worklist) {
    IRBuilder<> B(S.Inst);
    Type *Ty = S.CI->getType();
    unsigned Bits = Ty->getIntegerBitWidth();

    unsigned PoolSlot = static_cast<unsigned>(nextRand(rng) % RuntimeKeyPool::kNumSlots);
    Value *BarShare64 = loadKeyPoolSlot(B, M, Pool, PoolSlot, "kw.cb.kp");
    Value *ShareVal = (Bits == 64) ? BarShare64 : B.CreateTrunc(BarShare64, Ty, "kw.cb.st");

    uint64_t mask = (Bits == 64) ? 0xFFFFFFFFFFFFFFFFULL : ((1ULL << Bits) - 1ULL);
    uint64_t shareNum = Pool.Values[PoolSlot] & mask;
    uint64_t cVal = S.CI->getZExtValue() & mask;
    uint64_t siteSalt = (nextRand(rng) | 1ULL) & mask;
    unsigned variant = static_cast<unsigned>(nextRand(rng) % 4u);

    Value *Decoded = nullptr;
    if (variant == 0) {
      uint64_t mixed = (shareNum + siteSalt) & mask;
      uint64_t encoded = (cVal ^ mixed) & mask;
      Value *Key = B.CreateAdd(ShareVal, ConstantInt::get(Ty, siteSalt), "kw.cb.k");
      Decoded = B.CreateXor(Key, ConstantInt::get(Ty, encoded), "kw.cb.v");
    } else if (variant == 1) {
      uint64_t mixed = (shareNum ^ siteSalt) & mask;
      uint64_t encoded = (cVal + mixed) & mask;
      Value *Key = B.CreateXor(ShareVal, ConstantInt::get(Ty, siteSalt), "kw.cb.k");
      Decoded = B.CreateSub(ConstantInt::get(Ty, encoded), Key, "kw.cb.v");
    } else if (variant == 2) {
      uint64_t mixed = (shareNum ^ siteSalt) & mask;
      uint64_t encoded = (cVal - mixed) & mask;
      Value *Key = B.CreateXor(ShareVal, ConstantInt::get(Ty, siteSalt), "kw.cb.k");
      Decoded = B.CreateAdd(Key, ConstantInt::get(Ty, encoded), "kw.cb.v");
    } else {
      uint64_t mulA = (nextRand(rng) | 1ULL) & mask;
      uint64_t invA = modInv64(mulA) & mask;
      uint64_t encC = ((cVal * mulA) + shareNum) & mask;
      Value *SubV = B.CreateSub(ConstantInt::get(Ty, encC), ShareVal, "kw.cb.asub");
      Decoded = B.CreateMul(SubV, ConstantInt::get(Ty, invA), "kw.cb.v");
    }

    S.Inst->setOperand(S.OpIdx, Decoded);
  }

  return static_cast<unsigned>(worklist.size());
}

}
