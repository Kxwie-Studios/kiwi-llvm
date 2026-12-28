#include "kiwi_llvm/PassConfig.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/ADT/SmallVector.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/GlobalVariable.h"
#include "llvm/Support/raw_ostream.h"

#include <algorithm>
#include <cctype>
#include <cstdlib>
#include <random>

using namespace llvm;

namespace kiwi_llvm {

namespace {

static std::string toLowerTrim(StringRef S) {
  S = S.trim();
  std::string Out;
  Out.reserve(S.size());
  for (char C : S) {
    Out.push_back(static_cast<char>(std::tolower(static_cast<unsigned char>(C))));
  }
  return Out;
}

static bool parseUnsignedEnv(const char *Name, unsigned &Out, unsigned MinVal, unsigned MaxVal) {
  const char *Raw = std::getenv(Name);
  if (!Raw || Raw[0] == '\0') return false;
  char *End = nullptr;
  unsigned long V = std::strtoul(Raw, &End, 10);
  if (End == Raw || *End != '\0') return false;
  if (V < MinVal) V = MinVal;
  if (V > MaxVal) V = MaxVal;
  Out = static_cast<unsigned>(V);
  return true;
}

static bool parseBoolEnv(const char *Name, bool DefaultVal) {
  const char *Raw = std::getenv(Name);
  if (!Raw || Raw[0] == '\0') return DefaultVal;
  std::string V = toLowerTrim(Raw);
  if (V == "1" || V == "true" || V == "yes" || V == "on") return true;
  if (V == "0" || V == "false" || V == "no" || V == "off") return false;
  return DefaultVal;
}

static std::vector<std::string> splitCsvEnv(const char *Name) {
  std::vector<std::string> Out;
  const char *Raw = std::getenv(Name);
  if (!Raw || Raw[0] == '\0') return Out;
  SmallVector<StringRef, 16> Parts;
  StringRef(Raw).split(Parts, ',', -1, /*KeepEmpty=*/false);
  for (StringRef P : Parts) {
    StringRef Trimmed = P.trim();
    if (!Trimmed.empty()) {
      Out.push_back(Trimmed.str());
    }
  }
  return Out;
}

// Simple wildcard matcher supporting '*' (matches any substring) or substring match
// when no '*' is present.
static bool matchesPattern(StringRef Text, StringRef Pattern) {
  if (Pattern.empty()) return false;
  if (!Pattern.contains('*')) {
    return Text.contains(Pattern);
  }
  size_t ti = 0, pi = 0;
  size_t starIdx = StringRef::npos;
  size_t matchIdx = 0;
  while (ti < Text.size()) {
    if (pi < Pattern.size() && Pattern[pi] == Text[ti]) {
      ++ti;
      ++pi;
    } else if (pi < Pattern.size() && Pattern[pi] == '*') {
      starIdx = pi++;
      matchIdx = ti;
    } else if (starIdx != StringRef::npos) {
      pi = starIdx + 1;
      ti = ++matchIdx;
    } else {
      return false;
    }
  }
  while (pi < Pattern.size() && Pattern[pi] == '*') {
    ++pi;
  }
  return pi == Pattern.size();
}

static void collectReferencedGlobals(const Constant *C,
                                     SmallPtrSetImpl<const GlobalVariable *> &Out,
                                     SmallPtrSetImpl<const Constant *> &Visited) {
  if (!C || !Visited.insert(C).second) return;
  if (auto *GV = dyn_cast<GlobalVariable>(C)) {
    Out.insert(GV);
    return;
  }
  for (const Use &U : C->operands()) {
    if (auto *SubC = dyn_cast<Constant>(U.get())) {
      collectReferencedGlobals(SubC, Out, Visited);
    }
  }
}

static bool isRuntimeOrCompilerHelper(StringRef Name) {
  if (Name.starts_with("__kiwi_") || Name.starts_with("llvm.") ||
      Name.starts_with("__sanitizer") || Name.starts_with("__asan") ||
      Name.starts_with("__ubsan") || Name.starts_with("__msan") ||
      Name.starts_with("__tsan") || Name.starts_with("__gcov") ||
      Name.starts_with("__llvm_") || Name.starts_with("__cxa_") ||
      Name.starts_with("_GLOBAL__sub_I_") || Name.starts_with("__cxx_global_var_init")) {
    return true;
  }
  if (Name.contains("drop_in_place")) return true;
  return false;
}

} // namespace

PassMask parsePassList(StringRef Spec) {
  PassMask M{};
  M.split = false;
  M.str = false;
  M.bcf = false;
  M.cff = false;
  M.ibr = false;
  M.constBlind = false;
  M.mba = false;

  SmallVector<StringRef, 16> Parts;
  Spec.split(Parts, ',', -1, /*KeepEmpty=*/false);
  for (StringRef Raw : Parts) {
    std::string Tok = toLowerTrim(Raw);
    if (Tok == "all") {
      M.split = M.str = M.bcf = M.cff = M.ibr = M.constBlind = M.mba = true;
    } else if (Tok == "none") {
      M.split = M.str = M.bcf = M.cff = M.ibr = M.constBlind = M.mba = false;
    } else if (Tok == "split" || Tok == "bbsplit") {
      M.split = true;
    } else if (Tok == "str" || Tok == "string" || Tok == "strings") {
      M.str = true;
    } else if (Tok == "bcf" || Tok == "bogus") {
      M.bcf = true;
    } else if (Tok == "cff" || Tok == "fla" || Tok == "flatten") {
      M.cff = true;
    } else if (Tok == "ibr" || Tok == "indbr" || Tok == "indirect") {
      M.ibr = true;
    } else if (Tok == "const" || Tok == "constblind" || Tok == "cb") {
      M.constBlind = true;
    } else if (Tok == "mba" || Tok == "sub") {
      M.mba = true;
    }
  }
  return M;
}

PassConfig PassConfig::fromEnvironment(const Module &M) {
  PassConfig Cfg;

  // Deterministic seed support: KIWI_LLVM_SEED (with KIWI_OLLVM_SEED fallback).
  const char *SeedEnv = std::getenv("KIWI_LLVM_SEED");
  if (!SeedEnv || SeedEnv[0] == '\0') {
    SeedEnv = std::getenv("KIWI_OLLVM_SEED");
  }
  uint64_t IdHash = fnv1a64(M.getModuleIdentifier());
  if (SeedEnv && SeedEnv[0] != '\0') {
    Cfg.deterministicSeed = true;
    Cfg.seed = splitmix64(fnv1a64(SeedEnv) ^ IdHash ^ 0x4B575F4C4C564D31ULL);
  } else {
    std::random_device rd;
    uint64_t R = (static_cast<uint64_t>(rd()) << 32) ^ static_cast<uint64_t>(rd());
    Cfg.seed = splitmix64(R ^ IdHash ^ fnv1a64(M.getName()));
  }

  // Preset baseline.
  if (const char *PresetEnv = std::getenv("KIWI_LLVM_PRESET")) {
    std::string P = toLowerTrim(PresetEnv);
    if (P == "light") {
      Cfg.passes = parsePassList("const,mba");
      Cfg.mbaDensity = 50;
      Cfg.mbaDepth = 1;
      Cfg.maxConstSites = 48;
    } else if (P == "strong") {
      Cfg.passes = parsePassList("all");
      Cfg.splitCount = 3;
      Cfg.bcfProb = 85;
      Cfg.mbaDensity = 100;
      Cfg.mbaDepth = 2;
      Cfg.maxConstSites = 160;
    } else {
      Cfg.passes = parsePassList("all");
    }
  }

  // Explicit pass override.
  if (const char *PassesEnv = std::getenv("KIWI_LLVM_PASSES")) {
    if (PassesEnv[0] != '\0') {
      Cfg.passes = parsePassList(PassesEnv);
    }
  }

  // Target selection mode & patterns.
  Cfg.includePatterns = splitCsvEnv("KIWI_LLVM_INCLUDE");
  Cfg.excludePatterns = splitCsvEnv("KIWI_LLVM_EXCLUDE");

  if (const char *ModeEnv = std::getenv("KIWI_LLVM_MODE")) {
    std::string ModeStr = toLowerTrim(ModeEnv);
    if (ModeStr == "annotated" || ModeStr == "attr") {
      Cfg.mode = TargetMode::Annotated;
    } else if (ModeStr == "filter") {
      Cfg.mode = TargetMode::Filter;
    } else {
      Cfg.mode = TargetMode::All;
    }
  } else if (!Cfg.includePatterns.empty()) {
    Cfg.mode = TargetMode::Filter;
  }

  parseUnsignedEnv("KIWI_LLVM_SPLIT_NUM", Cfg.splitCount, 1, 8);
  parseUnsignedEnv("KIWI_LLVM_BCF_PROB", Cfg.bcfProb, 0, 100);
  parseUnsignedEnv("KIWI_LLVM_MBA_DENSITY", Cfg.mbaDensity, 0, 100);
  parseUnsignedEnv("KIWI_LLVM_MBA_DEPTH", Cfg.mbaDepth, 1, 2);
  parseUnsignedEnv("KIWI_LLVM_MAX_CONST", Cfg.maxConstSites, 0, 512);
  parseUnsignedEnv("KIWI_LLVM_STR_MIN_LEN", Cfg.minStringLen, 1, 256);

  Cfg.encryptAllStrings = parseBoolEnv("KIWI_LLVM_STR_ALL", false);
  Cfg.skipO0 = parseBoolEnv("KIWI_LLVM_SKIP_O0", false);
  Cfg.printStats = parseBoolEnv("KIWI_LLVM_STATS", false);

  Cfg.scanModuleAnnotations(M);
  return Cfg;
}

void PassConfig::scanModuleAnnotations(const Module &M) {
  SmallPtrSet<const Constant *, 32> Visited;

  auto protectMetaGlobal = [&](StringRef Name) {
    if (const GlobalVariable *GV = M.getNamedGlobal(Name)) {
      protectedGlobals.insert(GV);
      if (GV->hasInitializer()) {
        collectReferencedGlobals(GV->getInitializer(), protectedGlobals, Visited);
      }
    }
  };

  protectMetaGlobal("llvm.used");
  protectMetaGlobal("llvm.compiler.used");
  protectMetaGlobal("llvm.global.annotations");

  const GlobalVariable *GA = M.getNamedGlobal("llvm.global.annotations");
  if (!GA || !GA->hasInitializer()) return;
  const auto *CA = dyn_cast<ConstantArray>(GA->getInitializer());
  if (!CA) return;

  for (unsigned i = 0; i < CA->getNumOperands(); ++i) {
    const auto *CS = dyn_cast<ConstantStruct>(CA->getOperand(i));
    if (!CS || CS->getNumOperands() < 2) continue;

    const Value *TargetVal = CS->getOperand(0)->stripPointerCasts();
    const auto *Fn = dyn_cast<Function>(TargetVal);
    if (!Fn) continue;

    const Value *AnnPtr = CS->getOperand(1)->stripPointerCasts();
    const auto *AnnGV = dyn_cast<GlobalVariable>(AnnPtr);
    if (!AnnGV || !AnnGV->hasInitializer()) continue;

    const auto *CDS = dyn_cast<ConstantDataSequential>(AnnGV->getInitializer());
    if (!CDS || !CDS->isCString()) continue;

    StringRef Tag = CDS->getAsCString().trim();
    if (Tag == "kiwi_noobf" || Tag == "noobf") {
      annotatedExclude.insert(Fn);
    } else if (Tag == "kiwi_obf" || Tag == "obf") {
      annotatedInclude.insert(Fn);
    } else if (Tag.starts_with("kiwi_obf:")) {
      annotatedInclude.insert(Fn);
      functionPassOverrides[Fn] = parsePassList(Tag.drop_front(9));
    }
  }
}

bool PassConfig::shouldObfuscateFunction(const Function &F) const {
  if (F.isDeclaration() || F.empty() || F.isIntrinsic()) return false;
  if (F.hasAvailableExternallyLinkage()) return false;
  if (F.hasFnAttribute(Attribute::Naked) || F.hasFnAttribute(Attribute::OptimizeNone)) {
    return false;
  }
  if (F.hasFnAttribute("kiwi.obfuscated")) return false;
  if (isRuntimeOrCompilerHelper(F.getName())) return false;

  if (annotatedExclude.count(&F)) return false;
  if (annotatedInclude.count(&F)) return true;

  for (const std::string &Pat : excludePatterns) {
    if (matchesPattern(F.getName(), Pat)) return false;
  }

  switch (mode) {
  case TargetMode::Annotated:
    return false;
  case TargetMode::Filter:
    for (const std::string &Pat : includePatterns) {
      if (matchesPattern(F.getName(), Pat)) return true;
    }
    return false;
  case TargetMode::All:
    return true;
  }
  return false;
}

PassMask PassConfig::effectivePassesFor(const Function &F) const {
  auto It = functionPassOverrides.find(&F);
  if (It != functionPassOverrides.end()) {
    return It->second;
  }
  return passes;
}

void PassStats::print(StringRef ModuleId) const {
  errs() << "[kiwi-llvm] module=" << ModuleId
         << " funcs=" << functionsObfuscated << "/" << functionsVisited
         << " split=" << blocksSplit
         << " str=" << stringsEncrypted
         << " bcf=" << bcfBlocksAdded
         << " cff=" << functionsFlattened
         << " ibr=" << indirectBranches
         << " const=" << constantsBlinded
         << " mba=" << mbaSubstitutions << "\n";
}

} // namespace kiwi_llvm
