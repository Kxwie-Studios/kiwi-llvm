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
  All,
  Annotated,
  Filter,
};

struct PassMask {
  bool split = true;
  bool str = true;
  bool data = true;
  bool merge = true;
  bool vm = false;
  bool antidecomp = true;
  bool bcf = true;
  bool cff = true;
  bool ibr = true;
  bool icall = true;
  bool gep = true;
  bool cmp = true;
  bool constBlind = true;
  bool mba = true;

  bool anyFunctionPass() const {
    return split || antidecomp || bcf || cff || ibr || icall || gep || cmp || constBlind || mba ||
           vm;
  }
};

struct PassConfig {
  uint64_t seed = 0;
  bool deterministicSeed = false;

  TargetMode mode = TargetMode::All;
  PassMask passes;

  unsigned splitCount = 2;
  unsigned bcfProb = 55;
  unsigned bcfCloneProb = 35;
  unsigned bcfMaxLoopDepth = 1;
  unsigned cffDecoyStates = 3;
  unsigned mbaDensity = 70;
  unsigned mbaDepth = 1;
  unsigned maxConstSites = 112;
  unsigned maxGepSites = 64;
  unsigned maxCmpSites = 64;
  unsigned minStringLen = 4;
  bool stackStrings = true;
  bool encryptAllStrings = false;
  bool lazyInit = true;
  bool allowInline = false;
  bool skipO0 = false;
  bool atO0 = false;
  bool printStats = false;
  std::string reportPath;

  std::vector<std::string> includePatterns;
  std::vector<std::string> excludePatterns;

  llvm::SmallPtrSet<const llvm::Function *, 32> annotatedInclude;
  llvm::SmallPtrSet<const llvm::Function *, 32> annotatedExclude;
  llvm::DenseMap<const llvm::Function *, PassMask> functionPassOverrides;
  llvm::SmallPtrSet<const llvm::GlobalVariable *, 32> protectedGlobals;

  static PassConfig fromEnvironment(const llvm::Module &M, bool AtO0 = false);
  void scanModuleAnnotations(const llvm::Module &M);

  bool isExcludedFunction(const llvm::Function &F) const;
  bool shouldObfuscateFunction(const llvm::Function &F) const;
  PassMask effectivePassesFor(const llvm::Function &F) const;
};

struct StringEncryptResult {
  unsigned perLoadEncrypted = 0;
  unsigned stackEncrypted = 0;
  unsigned ctorEncrypted = 0;
  std::vector<llvm::Function *> decryptHelpers;

  unsigned total() const { return perLoadEncrypted + stackEncrypted + ctorEncrypted; }
};

struct MergeResult {
  unsigned functionsMerged = 0;
  std::vector<llvm::Function *> mergedSuperFunctions;
};

struct VmResult {
  unsigned functionsVirtualized = 0;
  std::vector<llvm::Function *> vmInterpreters;
};

struct PassStats {
  uint64_t seed = 0;
  unsigned functionsVisited = 0;
  unsigned functionsObfuscated = 0;
  unsigned blocksBefore = 0;
  unsigned blocksAfter = 0;
  unsigned instsBefore = 0;
  unsigned instsAfter = 0;
  unsigned blocksSplit = 0;
  unsigned stringsPerLoad = 0;
  unsigned stringsStack = 0;
  unsigned stringsCtor = 0;
  unsigned dataTablesObfuscated = 0;
  unsigned functionsMerged = 0;
  unsigned functionsVirtualized = 0;
  unsigned antiDecompApplied = 0;
  unsigned bcfBlocksAdded = 0;
  unsigned functionsFlattened = 0;
  unsigned indirectBranches = 0;
  unsigned indirectCalls = 0;
  unsigned gepsObfuscated = 0;
  unsigned cmpsObfuscated = 0;
  unsigned constantsBlinded = 0;
  unsigned mbaSubstitutions = 0;

  void print(llvm::StringRef ModuleId) const;
  void writeJsonReport(llvm::StringRef Path, llvm::StringRef ModuleId) const;
};

PassMask parsePassList(llvm::StringRef Spec);
bool parseBoolEnvFlag(const char *Name, bool DefaultVal);

}
