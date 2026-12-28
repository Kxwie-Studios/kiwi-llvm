#pragma once

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/GlobalVariable.h"
#include "llvm/IR/Module.h"

#include <cstdint>
#include <string>
#include <vector>

namespace kiwi_llvm {

enum class TargetMode {
  All,       // Obfuscate all eligible user functions (skipping kiwi_noobf & runtime helpers)
  Annotated, // Obfuscate only functions marked __attribute__((annotate("kiwi_obf")))
  Filter,    // Obfuscate only functions matching KIWI_LLVM_INCLUDE patterns
};

struct PassMask {
  bool split = true;
  bool str = true;
  bool bcf = true;
  bool cff = true;
  bool ibr = true;
  bool constBlind = true;
  bool mba = true;

  bool anyFunctionPass() const {
    return split || bcf || cff || ibr || constBlind || mba;
  }
};

struct PassConfig {
  uint64_t seed = 0;
  bool deterministicSeed = false;

  TargetMode mode = TargetMode::All;
  PassMask passes;

  unsigned splitCount = 2;      // Max splits per eligible basic block
  unsigned bcfProb = 55;        // Percentage (0..100) of non-entry blocks guarded by BCF
  unsigned mbaDensity = 70;     // Percentage (0..100) of user BinaryOperators substituted
  unsigned mbaDepth = 1;        // 1 = standard, 2 = nested MBA on strong preset
  unsigned maxConstSites = 96;  // Max constant-blinding sites per function
  unsigned minStringLen = 4;    // Minimum C-string length (excluding null) to encrypt
  bool encryptAllStrings = false;
  bool skipO0 = false;
  bool printStats = false;

  std::vector<std::string> includePatterns;
  std::vector<std::string> excludePatterns;

  // Populated per-module from llvm.global.annotations.
  llvm::SmallPtrSet<const llvm::Function *, 32> annotatedInclude;
  llvm::SmallPtrSet<const llvm::Function *, 32> annotatedExclude;
  llvm::DenseMap<const llvm::Function *, PassMask> functionPassOverrides;
  llvm::SmallPtrSet<const llvm::GlobalVariable *, 32> protectedGlobals;

  static PassConfig fromEnvironment(const llvm::Module &M);
  void scanModuleAnnotations(const llvm::Module &M);

  bool shouldObfuscateFunction(const llvm::Function &F) const;
  PassMask effectivePassesFor(const llvm::Function &F) const;
};

struct PassStats {
  unsigned functionsVisited = 0;
  unsigned functionsObfuscated = 0;
  unsigned blocksSplit = 0;
  unsigned stringsEncrypted = 0;
  unsigned bcfBlocksAdded = 0;
  unsigned functionsFlattened = 0;
  unsigned indirectBranches = 0;
  unsigned constantsBlinded = 0;
  unsigned mbaSubstitutions = 0;

  void print(llvm::StringRef ModuleId) const;
};

PassMask parsePassList(llvm::StringRef Spec);

} // namespace kiwi_llvm
