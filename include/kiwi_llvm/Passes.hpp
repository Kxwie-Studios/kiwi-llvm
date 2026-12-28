#pragma once

#include "kiwi_llvm/PassConfig.hpp"
#include "llvm/IR/Function.h"
#include "llvm/IR/GlobalVariable.h"
#include "llvm/IR/Module.h"

#include <cstdint>
#include <random>
#include <vector>

namespace kiwi_llvm {

unsigned runBasicBlockSplitting(llvm::Function &F, unsigned maxSplits, std::mt19937_64 &rng);

StringEncryptResult runStringEncryption(llvm::Module &M, const PassConfig &Cfg,
                                        std::mt19937_64 &rng);

unsigned runBogusControlFlow(llvm::Function &F, llvm::Module &M,
                             llvm::GlobalVariable *OpaqueSeedGV,
                             llvm::GlobalVariable *OpaqueSaltGV, unsigned bcfProb,
                             std::mt19937_64 &rng);

bool runControlFlowFlattening(llvm::Function &F, llvm::Module &M,
                              llvm::GlobalVariable *OpaqueSeedGV,
                              llvm::GlobalVariable *OpaqueSaltGV, unsigned decoyStates,
                              std::mt19937_64 &rng);

unsigned runIndirectBranching(llvm::Function &F, llvm::Module &M,
                              llvm::GlobalVariable *IbrKeyGV, uint64_t IbrKeyInit,
                              std::mt19937_64 &rng);

unsigned runIndirectCalls(llvm::Module &M, const std::vector<llvm::Function *> &Targets,
                          llvm::GlobalVariable *IcallKeyGV, uint64_t IcallKeyInit,
                          std::mt19937_64 &rng);

unsigned runConstantBlinding(llvm::Function &F, llvm::Module &M,
                             llvm::GlobalVariable *ConstShareGV, uint64_t ShareInit64,
                             unsigned maxSites, std::mt19937_64 &rng);

unsigned runMbaSubstitution(llvm::Function &F, unsigned densityPct, unsigned depth,
                            std::mt19937_64 &rng);

}
