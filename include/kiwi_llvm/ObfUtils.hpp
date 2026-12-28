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

namespace kiwi_llvm {

uint64_t nextRand(std::mt19937_64 &rng);
uint64_t splitmix64(uint64_t x);
uint64_t fnv1a64(llvm::StringRef S);
std::string toHex64(uint64_t v);

// LLVM 18/19/20/21 compatibility helper: handles both Instruction* (LLVM <= 18)
// and BasicBlock::iterator (LLVM 19+) return types of getFirstNonPHIOrDbgOrLifetime().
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

// Inline-asm compiler barrier (`asm "" : "+r"(x)` -> `"=r,0"`).
// Emits zero machine instructions while blocking InstCombine, computeKnownBits,
// ScalarEvolution, and DAGCombiner from folding invariants across it.
llvm::Value *insertOpaqueBarrier(llvm::IRBuilder<> &B, llvm::Module &M, llvm::Value *V,
                                 const llvm::Twine &Name = "kw.bar");

// Creates a non-constant LinkOnceAny global (with COFF Comdat::Any on Windows) whose
// name encodes its initializer so LTO/COMDAT folding cannot pair mismatched shares.
llvm::GlobalVariable *getOrCreateObfGlobal(llvm::Module &M, llvm::Type *Ty, uint64_t InitVal,
                                           llvm::StringRef Prefix);

llvm::Value *createRotl32(llvm::IRBuilder<> &B, llvm::Value *V, unsigned Shift);

bool isBlockInCycle(const llvm::BasicBlock *Target);

// Validates that F is free of EH pads, InvokeInst, CallBrInst, TokenTy, musttail,
// inalloca, stacksave/stackrestore, and non-hoistable dynamic allocas.
// Hoists safe static allocas into Entry before returning true.
bool prepareAndValidateForCFG(llvm::Function &F);

bool isPureCloneableInstruction(const llvm::Instruction &I);

} // namespace kiwi_llvm
