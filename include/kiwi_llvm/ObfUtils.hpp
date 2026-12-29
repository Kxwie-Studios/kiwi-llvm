#pragma once

#include "llvm/Config/llvm-config.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/ADT/Twine.h"
#include "llvm/IR/BasicBlock.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/GlobalVariable.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instruction.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Value.h"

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

bool supportsRegAsmBarrier(const llvm::Module &M);
bool supportsRegAsmBarrierForType(const llvm::Module &M, llvm::Type *Ty);

llvm::Value *insertOpaqueBarrier(llvm::IRBuilder<> &B, llvm::Module &M, llvm::Value *V,
                                 const llvm::Twine &Name = "kw.bar");

struct RuntimeKeySlot {
  llvm::GlobalVariable *GV = nullptr;
  uint64_t TargetVal = 0;
};

llvm::GlobalVariable *getOrCreateObfGlobal(llvm::Module &M, llvm::Type *Ty, uint64_t InitVal,
                                           llvm::StringRef Prefix);

llvm::GlobalVariable *getOrCreateRuntimeKeyGlobal(llvm::Module &M, llvm::Type *Ty,
                                                  uint64_t TargetVal, llvm::StringRef Prefix,
                                                  std::vector<RuntimeKeySlot> &KeySlots,
                                                  std::mt19937_64 &rng);

llvm::Function *emitRuntimeKeyInit(llvm::Module &M,
                                   const std::vector<RuntimeKeySlot> &KeySlots,
                                   std::mt19937_64 &rng);

llvm::Value *createRotl32(llvm::IRBuilder<> &B, llvm::Value *V, unsigned Shift);

bool isBlockInCycle(const llvm::BasicBlock *Target);

bool prepareAndValidateForCFG(llvm::Function &F, bool &OutModified);

bool isPureCloneableInstruction(const llvm::Instruction &I);

}
