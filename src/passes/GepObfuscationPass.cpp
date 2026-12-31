#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/ADT/APInt.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"

#include <vector>

using namespace llvm;

namespace kiwi_llvm {

unsigned runGepObfuscation(Function &F, Module &M, RuntimeKeyPool &Pool, unsigned maxSites,
                           std::mt19937_64 &rng) {
  if (maxSites == 0) return 0;

  const DataLayout &DL = M.getDataLayout();
  LLVMContext &Ctx = F.getContext();
  Type *I8 = Type::getInt8Ty(Ctx);

  struct GepSite {
    GetElementPtrInst *Gep;
    int64_t ByteOffset;
    unsigned IndexBits;
  };

  std::vector<GepSite> userSites;
  std::vector<GepSite> obfSites;

  for (BasicBlock &BB : F) {
    for (Instruction &I : BB) {
      auto *GEP = dyn_cast<GetElementPtrInst>(&I);
      if (!GEP || GEP->getType()->isVectorTy()) continue;
      Value *BasePtr = GEP->getPointerOperand();
      if (BasePtr->getType()->isVectorTy()) continue;
      if (BasePtr == Pool.PoolGV || BasePtr == Pool.SeedTableGV || BasePtr == Pool.SBoxS0GV ||
          BasePtr == Pool.SBoxS1GV)
        continue;

      unsigned IdxBits = DL.getIndexTypeSizeInBits(BasePtr->getType());
      if (IdxBits != 32 && IdxBits != 64) continue;

      APInt Offset(IdxBits, 0, true);
      if (!GEP->accumulateConstantOffset(DL, Offset)) continue;
      if (Offset.isZero()) continue;

      int64_t ByteOff = Offset.getSExtValue();
      if (GEP->getName().starts_with("kw.")) {
        obfSites.push_back({GEP, ByteOff, IdxBits});
      } else {
        userSites.push_back({GEP, ByteOff, IdxBits});
      }
    }
  }

  std::vector<GepSite> worklist;
  worklist.reserve(maxSites);
  for (const GepSite &S : userSites) {
    if (worklist.size() >= maxSites) break;
    worklist.push_back(S);
  }
  for (const GepSite &S : obfSites) {
    if (worklist.size() >= maxSites) break;
    worklist.push_back(S);
  }

  unsigned Rewritten = 0;
  for (const GepSite &S : worklist) {
    IRBuilder<> B(S.Gep);
    Type *IdxTy = IntegerType::get(Ctx, S.IndexBits);
    uint64_t Mask = (S.IndexBits == 32) ? 0xFFFFFFFFULL : 0xFFFFFFFFFFFFFFFFULL;
    uint64_t RawOff = static_cast<uint64_t>(S.ByteOffset) & Mask;
    unsigned PoolSlot = static_cast<unsigned>(nextRand(rng) % RuntimeKeyPool::kNumSlots);
    uint64_t ShareNum = Pool.Values[PoolSlot] & Mask;

    Value *BarShare64 = loadKeyPoolSlot(B, M, Pool, PoolSlot, "kw.gep.kp");
    Value *ShareVal = (S.IndexBits == 32) ? B.CreateTrunc(BarShare64, IdxTy, "kw.gep.s32")
                                          : BarShare64;

    Value *DecodedOff = nullptr;
    if ((nextRand(rng) & 1ULL) == 0) {
      uint64_t MulA = (nextRand(rng) | 1ULL) & Mask;
      uint64_t InvA = modInv64(MulA) & Mask;
      uint64_t EncOff = ((RawOff * MulA) + ShareNum) & Mask;
      Value *SubV = B.CreateSub(ConstantInt::get(IdxTy, EncOff), ShareVal, "kw.gep.sub");
      DecodedOff = B.CreateMul(SubV, ConstantInt::get(IdxTy, InvA), "kw.gep.off");
    } else {
      uint64_t Salt = (nextRand(rng) | 1ULL) & Mask;
      uint64_t Mixed = (ShareNum + Salt) & Mask;
      uint64_t EncOff = (RawOff ^ Mixed) & Mask;
      Value *Key = B.CreateAdd(ShareVal, ConstantInt::get(IdxTy, Salt), "kw.gep.k");
      DecodedOff = B.CreateXor(Key, ConstantInt::get(IdxTy, EncOff), "kw.gep.off");
    }

    Value *BasePtr = S.Gep->getPointerOperand();
    Value *NewGep = S.Gep->isInBounds()
                        ? B.CreateInBoundsGEP(I8, BasePtr, DecodedOff, "kw.gep.ptr")
                        : B.CreateGEP(I8, BasePtr, DecodedOff, "kw.gep.ptr");
    S.Gep->replaceAllUsesWith(NewGep);
    S.Gep->eraseFromParent();
    ++Rewritten;
  }

  return Rewritten;
}

}
