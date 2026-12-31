#pragma once

#include "kiwi_llvm/ObfUtils.hpp"
#include "kiwi_llvm/PassConfig.hpp"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/Module.h"

#include <cstdint>
#include <random>
#include <vector>

namespace kiwi_llvm {

unsigned runBasicBlockSplitting(llvm::Function &F, unsigned maxSplits, std::mt19937_64 &rng);

StringEncryptResult runStringEncryption(llvm::Module &M, const PassConfig &Cfg,
                                        bool IgnoreFunctionOverrides, RuntimeKeyPool &Pool,
                                        std::mt19937_64 &rng);

unsigned runDataObfuscation(llvm::Module &M, const PassConfig &Cfg, bool IgnoreFunctionOverrides,
                            RuntimeKeyPool &Pool, std::mt19937_64 &rng);

MergeResult runFunctionMerge(llvm::Module &M, const PassConfig &Cfg, bool IgnoreFunctionOverrides,
                             const std::vector<llvm::Function *> &InitialFunctions,
                             RuntimeKeyPool &Pool, std::mt19937_64 &rng);

VmResult runVirtualization(llvm::Module &M, const PassConfig &Cfg, bool IgnoreFunctionOverrides,
                           const std::vector<llvm::Function *> &Candidates, RuntimeKeyPool &Pool,
                           std::mt19937_64 &rng);

unsigned runAntiDecompiler(llvm::Function &F, llvm::Module &M, RuntimeKeyPool &Pool,
                           bool AllowPoolKeys, std::mt19937_64 &rng);

unsigned runBogusControlFlow(llvm::Function &F, llvm::Module &M, RuntimeKeyPool &Pool,
                             bool AllowPoolKeys, unsigned bcfProb, unsigned bcfCloneProb,
                             unsigned maxLoopDepth, std::mt19937_64 &rng,
                             bool AllowAddressTaken = false);

bool runControlFlowFlattening(llvm::Function &F, llvm::Module &M, RuntimeKeyPool &Pool,
                              bool AllowPoolKeys, unsigned decoyStates, std::mt19937_64 &rng);

unsigned runIndirectBranching(llvm::Function &F, llvm::Module &M, RuntimeKeyPool &Pool,
                              std::mt19937_64 &rng);

unsigned runIndirectCalls(llvm::Module &M, const std::vector<llvm::Function *> &Targets,
                          RuntimeKeyPool &Pool,
                          llvm::SmallPtrSetImpl<llvm::Function *> &ModifiedFns,
                          std::mt19937_64 &rng);

unsigned runGepObfuscation(llvm::Function &F, llvm::Module &M, RuntimeKeyPool &Pool,
                           unsigned maxSites, std::mt19937_64 &rng);

unsigned runCompareObfuscation(llvm::Function &F, llvm::Module &M, RuntimeKeyPool &Pool,
                               bool AllowPoolKeys, unsigned maxSites, std::mt19937_64 &rng);

unsigned runConstantBlinding(llvm::Function &F, llvm::Module &M, RuntimeKeyPool &Pool,
                             unsigned maxSites, std::mt19937_64 &rng,
                             bool userLargeOnly = false);

unsigned runMbaSubstitution(llvm::Function &F, llvm::Module &M, unsigned densityPct,
                            unsigned depth, std::mt19937_64 &rng,
                            RuntimeKeyPool *Pool = nullptr, bool AllowPoolKeys = false);

}
