#pragma once

#include "kiwi_llvm/ObfUtils.hpp"
#include "kiwi_llvm/PassConfig.hpp"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/GlobalVariable.h"
#include "llvm/IR/Module.h"

#include <cstdint>
#include <random>
#include <vector>

namespace kiwi_llvm {

unsigned runBasicBlockSplitting(llvm::Function &F, unsigned maxSplits, std::mt19937_64 &rng);

StringEncryptResult runStringEncryption(llvm::Module &M, const PassConfig &Cfg,
                                        bool IgnoreFunctionOverrides,
                                        std::vector<RuntimeKeySlot> &KeySlots,
                                        std::mt19937_64 &rng);

unsigned runBogusControlFlow(llvm::Function &F, llvm::Module &M,
                             llvm::GlobalVariable *OpaqueSeedGV,
                             llvm::GlobalVariable *OpaqueSaltGV, unsigned bcfProb,
                             unsigned maxLoopDepth, std::mt19937_64 &rng);

bool runControlFlowFlattening(llvm::Function &F, llvm::Module &M,
                              llvm::GlobalVariable *OpaqueSeedGV,
                              llvm::GlobalVariable *OpaqueSaltGV, unsigned decoyStates,
                              std::mt19937_64 &rng);

unsigned runIndirectBranching(llvm::Function &F, llvm::Module &M,
                              llvm::GlobalVariable *IbrKeyGV, uint64_t IbrKeyInit,
                              std::mt19937_64 &rng);

unsigned runIndirectCalls(llvm::Module &M, const std::vector<llvm::Function *> &Targets,
                          llvm::GlobalVariable *IcallKeyGV, uint64_t IcallKeyInit,
                          llvm::SmallPtrSetImpl<llvm::Function *> &ModifiedFns,
                          std::mt19937_64 &rng);

unsigned runGepObfuscation(llvm::Function &F, llvm::Module &M,
                           llvm::GlobalVariable *ConstShareGV, uint64_t ShareInit64,
                           unsigned maxSites, std::mt19937_64 &rng);

unsigned runCompareObfuscation(llvm::Function &F, llvm::Module &M,
                               llvm::GlobalVariable *OpaqueSeedGV,
                               llvm::GlobalVariable *OpaqueSaltGV,
                               llvm::GlobalVariable *ConstShareGV, uint64_t ShareInit64,
                               unsigned maxSites, std::mt19937_64 &rng);

unsigned runConstantBlinding(llvm::Function &F, llvm::Module &M,
                             llvm::GlobalVariable *ConstShareGV, uint64_t ShareInit64,
                             unsigned maxSites, std::mt19937_64 &rng);

unsigned runMbaSubstitution(llvm::Function &F, llvm::Module &M, unsigned densityPct,
                            unsigned depth, std::mt19937_64 &rng);

}
