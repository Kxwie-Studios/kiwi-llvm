#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/IR/Constants.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"

#include <vector>

using namespace llvm;

namespace kiwi_llvm {

unsigned runConstantBlinding(Function &F, Module &M, GlobalVariable *ConstShareGV,
                             uint64_t ShareInit64, unsigned maxSites, std::mt19937_64 &rng) {
  if (maxSites == 0) return 0;

  struct Site {
    Instruction *Inst;
    unsigned OpIdx;
    ConstantInt *CI;
  };

  std::vector<Site> worklist;
  worklist.reserve(maxSites);

  for (BasicBlock &BB : F) {
    for (Instruction &I : BB) {
      if (worklist.size() >= maxSites) break;

      bool eligible = false;
      if (auto *BO = dyn_cast<BinaryOperator>(&I)) {
        auto Op = BO->getOpcode();
        if (Op == Instruction::Add || Op == Instruction::Sub || Op == Instruction::Xor ||
            Op == Instruction::And || Op == Instruction::Or || Op == Instruction::Mul) {
          eligible = true;
        }
      } else if (isa<ICmpInst>(&I)) {
        eligible = true;
      }

      if (!eligible) continue;

      for (unsigned idx = 0; idx < I.getNumOperands(); ++idx) {
        if (worklist.size() >= maxSites) break;
        if (auto *CI = dyn_cast<ConstantInt>(I.getOperand(idx))) {
          Type *Ty = CI->getType();
          if (!Ty->isIntegerTy(32) && !Ty->isIntegerTy(64)) continue;
          if (CI->isZero() || CI->isOne() || CI->isAllOnesValue() || CI->isMinusOne()) continue;
          uint64_t val = CI->getZExtValue();
          if (val < 16ULL) continue;
          worklist.push_back({&I, idx, CI});
        }
      }
    }
  }

  Type *I64 = Type::getInt64Ty(F.getContext());
  Type *I32 = Type::getInt32Ty(F.getContext());

  for (const Site &S : worklist) {
    IRBuilder<> B(S.Inst);
    Type *Ty = S.CI->getType();
    bool is32 = Ty->isIntegerTy(32);

    LoadInst *RawShare = B.CreateLoad(I64, ConstShareGV, true, "kw.cb.sh");
    Value *BarShare64 = insertOpaqueBarrier(B, M, RawShare, "kw.cb.bar");
    Value *ShareVal = is32 ? B.CreateTrunc(BarShare64, I32, "kw.cb.s32") : BarShare64;

    uint64_t mask = is32 ? 0xFFFFFFFFULL : 0xFFFFFFFFFFFFFFFFULL;
    uint64_t shareNum = ShareInit64 & mask;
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
