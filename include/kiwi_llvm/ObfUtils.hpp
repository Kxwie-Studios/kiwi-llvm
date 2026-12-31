#pragma once

#include "llvm/Config/llvm-config.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/ADT/Twine.h"
#include "llvm/IR/BasicBlock.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/GlobalVariable.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instruction.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Value.h"

#include <array>
#include <cstdint>
#include <random>
#include <string>
#include <type_traits>
#include <vector>

namespace kiwi_llvm {

uint64_t nextRand(std::mt19937_64 &rng);
uint64_t splitmix64(uint64_t x);
uint64_t fnv1a64(llvm::StringRef S);
uint64_t modInv64(uint64_t oddVal);
uint64_t gcd64(uint64_t a, uint64_t b);
uint64_t pickCoprime(uint64_t modN, std::mt19937_64 &rng);
std::string toHex64(uint64_t v);
llvm::StringRef moduleBasename(const llvm::Module &M);

template <typename BBType = llvm::BasicBlock>
inline llvm::Instruction *getFirstNonPHIOrDbgOrLifetimeInst(BBType *BB) {
  auto SplitRes = BB->getFirstNonPHIOrDbgOrLifetime();
  using ResT = decltype(SplitRes);
  if constexpr (std::is_pointer_v<ResT>) {
    return SplitRes;
  } else {
    typename BBType::iterator SplitIt = SplitRes;
    if (SplitIt == BB->end()) return nullptr;
    return &*SplitIt;
  }
}

template <typename T>
inline bool extractFixedSizeVal(const T &V, uint64_t &Out) {
  if constexpr (std::is_integral_v<std::decay_t<T>>) {
    Out = static_cast<uint64_t>(V);
    return true;
  } else {
    if (V.isScalable()) return false;
    Out = V.getFixedValue();
    return true;
  }
}

bool supportsRegAsmBarrier(const llvm::Module &M);
bool supportsRegAsmBarrierForType(const llvm::Module &M, llvm::Type *Ty);
bool supportsBlockAddressTable(const llvm::Module &M, const llvm::Function &F);

llvm::Value *insertOpaqueBarrier(llvm::IRBuilder<> &B, llvm::Module &M, llvm::Value *V,
                                 const llvm::Twine &Name = "kw.bar");

struct RuntimeKeyPool {
  static constexpr unsigned kNumSlots = 16;
  llvm::GlobalVariable *PoolGV = nullptr;
  llvm::GlobalVariable *OnceGV = nullptr;
  llvm::GlobalVariable *SeedTableGV = nullptr;
  llvm::GlobalVariable *SBoxS0GV = nullptr;
  llvm::GlobalVariable *SBoxS1GV = nullptr;
  llvm::Function *InitFn = nullptr;
  llvm::BasicBlock *ReleaseBB = nullptr;
  std::array<uint64_t, kNumSlots> Values{};
  std::array<uint8_t, 256> SBoxVals{};
  bool Used = false;
};

void ensureRuntimeKeyPool(llvm::Module &M, RuntimeKeyPool &Pool, std::mt19937_64 &rng);

llvm::Value *loadKeyPoolSlot(llvm::IRBuilder<> &B, llvm::Module &M, RuntimeKeyPool &Pool,
                             unsigned SlotIdx, const llvm::Twine &Name = "kw.kp");

llvm::Value *emitSBoxArxStep64(llvm::IRBuilder<> &B, llvm::Module &M, llvm::Value *State64,
                               llvm::Value *Salt64, RuntimeKeyPool &Pool, uint64_t Mul,
                               unsigned Rot, const llvm::Twine &Name = "kw.sb");

llvm::Value *emitArgEntangledSeed64(llvm::IRBuilder<> &B, llvm::Module &M, llvm::Function &F,
                                    RuntimeKeyPool &Pool, bool AllowPoolKeys,
                                    std::mt19937_64 &rng, const llvm::Twine &Name = "kw.aseed");

void collectKeyPoolReaderFunctions(const RuntimeKeyPool &Pool,
                                   llvm::SmallPtrSetImpl<llvm::Function *> &Out);

void injectLazyPoolInit(llvm::Function &F, RuntimeKeyPool &Pool);
void attachCtorPoolInit(llvm::Module &M, RuntimeKeyPool &Pool);

struct BijectionParams {
  unsigned bits = 64;
  unsigned r1 = 17;
  unsigned r2 = 29;
  unsigned r3 = 23;
  uint64_t m1 = 1;
  uint64_t m2 = 1;
  uint64_t c1 = 0;
  uint64_t c2 = 0;
};

BijectionParams makeBijectionParams(unsigned Bits, std::mt19937_64 &rng);
uint64_t evalBijectiveHash(uint64_t X, const BijectionParams &P);
llvm::Value *emitBijectiveHash(llvm::IRBuilder<> &B, llvm::Module &M, llvm::Value *X,
                               const BijectionParams &P, bool WithBarrier = true,
                               const llvm::Twine &Name = "kw.bh");

llvm::Value *harvestLiveInt64(llvm::IRBuilder<> &B, llvm::Module &M, llvm::Function &F,
                              llvm::BasicBlock *InsertBB, const llvm::DominatorTree *DT,
                              RuntimeKeyPool *Pool, bool AllowPoolKeys, std::mt19937_64 &rng);

llvm::Value *emitBijectionOpaqueTrue(llvm::IRBuilder<> &B, llvm::Module &M, llvm::Function &F,
                                     llvm::BasicBlock *InsertBB, const llvm::DominatorTree *DT,
                                     RuntimeKeyPool *Pool, bool AllowPoolKeys,
                                     std::mt19937_64 &rng);

llvm::Value *createRotl32(llvm::IRBuilder<> &B, llvm::Value *V, unsigned Shift);
llvm::Value *createRotl64(llvm::IRBuilder<> &B, llvm::Value *V, unsigned Shift);
llvm::Value *createRotr64(llvm::IRBuilder<> &B, llvm::Value *V, unsigned Shift);

bool isBlockInCycle(const llvm::BasicBlock *Target);
bool prepareAndValidateForCFG(llvm::Function &F, bool &OutModified);
bool isPureCloneableInstruction(const llvm::Instruction &I);

}
