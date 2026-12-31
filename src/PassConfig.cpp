#include "kiwi_llvm/PassConfig.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/ADT/SmallVector.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/GlobalVariable.h"
#include "llvm/Support/raw_ostream.h"

#include <algorithm>
#include <cctype>
#include <cstdlib>
#include <fstream>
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

static std::vector<std::string> splitCsvEnv(const char *Name) {
  std::vector<std::string> Out;
  const char *Raw = std::getenv(Name);
  if (!Raw || Raw[0] == '\0') return Out;
  SmallVector<StringRef, 16> Parts;
  StringRef(Raw).split(Parts, ',', -1, false);
  for (StringRef P : Parts) {
    StringRef Trimmed = P.trim();
    if (!Trimmed.empty()) {
      Out.push_back(Trimmed.str());
    }
  }
  return Out;
}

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
  if (Name.starts_with("__kiwi_") || Name.starts_with("kw.") || Name.starts_with("llvm.") ||
      Name.starts_with("__sanitizer") || Name.starts_with("__asan") ||
      Name.starts_with("__ubsan") || Name.starts_with("__msan") ||
      Name.starts_with("__tsan") || Name.starts_with("__gcov") ||
      Name.starts_with("__llvm_") || Name.starts_with("__cxa_") ||
      Name.starts_with("__clang_call_terminate") || Name.starts_with("_Unwind_") ||
      Name.starts_with("__gxx_personality_") || Name.starts_with("rust_eh_personality") ||
      Name.starts_with("rust_begin_unwind") || Name.starts_with("__rust_") ||
      Name.starts_with("_GLOBAL__sub_I_") || Name.starts_with("__cxx_global_var_init")) {
    return true;
  }
  if (Name.contains("drop_in_place")) return true;
  return false;
}

static std::string escapeJson(StringRef S) {
  std::string Out;
  Out.reserve(S.size() + 8);
  for (char C : S) {
    if (C == '"' || C == '\\') {
      Out.push_back('\\');
      Out.push_back(C);
    } else if (C == '\n') {
      Out += "\\n";
    } else if (C == '\r') {
      Out += "\\r";
    } else if (static_cast<unsigned char>(C) >= 0x20) {
      Out.push_back(C);
    }
  }
  return Out;
}

static std::string sanitizeFileToken(StringRef S) {
  std::string Out;
  Out.reserve(S.size());
  for (char C : S) {
    if (std::isalnum(static_cast<unsigned char>(C)) || C == '-' || C == '_') {
      Out.push_back(C);
    } else {
      Out.push_back('_');
    }
  }
  if (Out.empty()) return "module";
  return Out;
}

}

bool parseBoolEnvFlag(const char *Name, bool DefaultVal) {
  const char *Raw = std::getenv(Name);
  if (!Raw || Raw[0] == '\0') return DefaultVal;
  std::string V = toLowerTrim(Raw);
  if (V == "1" || V == "true" || V == "yes" || V == "on") return true;
  if (V == "0" || V == "false" || V == "no" || V == "off") return false;
  return DefaultVal;
}

PassMask parsePassList(StringRef Spec) {
  PassMask M{};
  M.split = false;
  M.str = false;
  M.data = false;
  M.merge = false;
  M.vm = false;
  M.antidecomp = false;
  M.bcf = false;
  M.cff = false;
  M.ibr = false;
  M.icall = false;
  M.gep = false;
  M.cmp = false;
  M.constBlind = false;
  M.mba = false;

  SmallVector<StringRef, 16> Parts;
  Spec.split(Parts, ',', -1, false);
  for (StringRef Raw : Parts) {
    std::string Tok = toLowerTrim(Raw);
    if (Tok == "all") {
      M.split = M.str = M.data = M.merge = M.antidecomp = M.bcf = M.cff = M.ibr = M.icall =
          M.gep = M.cmp = M.constBlind = M.mba = true;
    } else if (Tok == "max") {
      M.split = M.str = M.data = M.merge = M.vm = M.antidecomp = M.bcf = M.cff = M.ibr =
          M.icall = M.gep = M.cmp = M.constBlind = M.mba = true;
    } else if (Tok == "none") {
      M.split = M.str = M.data = M.merge = M.vm = M.antidecomp = M.bcf = M.cff = M.ibr =
          M.icall = M.gep = M.cmp = M.constBlind = M.mba = false;
    } else if (Tok == "split" || Tok == "bbsplit") {
      M.split = true;
    } else if (Tok == "str" || Tok == "string" || Tok == "strings") {
      M.str = true;
    } else if (Tok == "data" || Tok == "table" || Tok == "tables") {
      M.data = true;
    } else if (Tok == "merge" || Tok == "fnmerge") {
      M.merge = true;
    } else if (Tok == "vm" || Tok == "virt" || Tok == "virtualize") {
      M.vm = true;
    } else if (Tok == "antidecomp" || Tok == "frame" || Tok == "anti") {
      M.antidecomp = true;
    } else if (Tok == "bcf" || Tok == "bogus") {
      M.bcf = true;
    } else if (Tok == "cff" || Tok == "fla" || Tok == "flatten") {
      M.cff = true;
    } else if (Tok == "ibr" || Tok == "indbr" || Tok == "indirect") {
      M.ibr = true;
    } else if (Tok == "icall" || Tok == "indcall") {
      M.icall = true;
    } else if (Tok == "gep" || Tok == "offset") {
      M.gep = true;
    } else if (Tok == "cmp" || Tok == "icmp" || Tok == "compare") {
      M.cmp = true;
    } else if (Tok == "const" || Tok == "constblind" || Tok == "cb") {
      M.constBlind = true;
    } else if (Tok == "mba" || Tok == "sub") {
      M.mba = true;
    }
  }
  return M;
}

PassConfig PassConfig::fromEnvironment(const Module &M, bool AtO0) {
  PassConfig Cfg;
  Cfg.atO0 = AtO0;

  const char *SeedEnv = std::getenv("KIWI_LLVM_SEED");
  if (!SeedEnv || SeedEnv[0] == '\0') {
    SeedEnv = std::getenv("KIWI_OLLVM_SEED");
  }
  uint64_t IdHash = fnv1a64(moduleBasename(M));
  if (SeedEnv && SeedEnv[0] != '\0') {
    Cfg.deterministicSeed = true;
    Cfg.seed = splitmix64(fnv1a64(SeedEnv) ^ IdHash ^ 0x4B575F4C4C564D32ULL);
  } else {
    std::random_device rd;
    uint64_t R = (static_cast<uint64_t>(rd()) << 32) ^ static_cast<uint64_t>(rd());
    Cfg.seed = splitmix64(R ^ IdHash ^ fnv1a64(M.getName()));
  }

  if (const char *PresetEnv = std::getenv("KIWI_LLVM_PRESET")) {
    std::string P = toLowerTrim(PresetEnv);
    if (P == "light") {
      Cfg.passes = parsePassList("data,gep,cmp,const,mba");
      Cfg.mbaDensity = 50;
      Cfg.mbaDepth = 1;
      Cfg.maxConstSites = 48;
      Cfg.maxGepSites = 32;
      Cfg.maxCmpSites = 32;
      Cfg.cffDecoyStates = 0;
    } else if (P == "balanced") {
      Cfg.passes = parsePassList("split,str,data,bcf,cff,ibr,icall,gep,cmp,const,mba");
      Cfg.splitCount = 2;
      Cfg.bcfProb = 30;
      Cfg.bcfCloneProb = 20;
      Cfg.bcfMaxLoopDepth = 0;
      Cfg.cffDecoyStates = 2;
      Cfg.mbaDensity = 60;
      Cfg.mbaDepth = 1;
      Cfg.maxConstSites = 64;
      Cfg.maxGepSites = 48;
      Cfg.maxCmpSites = 48;
    } else if (P == "strong") {
      Cfg.passes = parsePassList("all");
      Cfg.splitCount = 3;
      Cfg.bcfProb = 85;
      Cfg.bcfCloneProb = 50;
      Cfg.bcfMaxLoopDepth = 4;
      Cfg.cffDecoyStates = 5;
      Cfg.mbaDensity = 100;
      Cfg.mbaDepth = 2;
      Cfg.maxConstSites = 192;
      Cfg.maxGepSites = 128;
      Cfg.maxCmpSites = 128;
    } else if (P == "max" || P == "vm") {
      Cfg.passes = parsePassList("max");
      Cfg.splitCount = 3;
      Cfg.bcfProb = 85;
      Cfg.bcfCloneProb = 50;
      Cfg.bcfMaxLoopDepth = 4;
      Cfg.cffDecoyStates = 5;
      Cfg.mbaDensity = 100;
      Cfg.mbaDepth = 2;
      Cfg.maxConstSites = 192;
      Cfg.maxGepSites = 128;
      Cfg.maxCmpSites = 128;
    } else {
      Cfg.passes = parsePassList("all");
    }
  }

  if (const char *PassesEnv = std::getenv("KIWI_LLVM_PASSES")) {
    if (PassesEnv[0] != '\0') {
      Cfg.passes = parsePassList(PassesEnv);
    }
  }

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

  if (const char *StrModeEnv = std::getenv("KIWI_LLVM_STR_MODE")) {
    std::string S = toLowerTrim(StrModeEnv);
    if (S == "ctor" || S == "global") {
      Cfg.stackStrings = false;
    } else if (S == "stack" || S == "hybrid") {
      Cfg.stackStrings = true;
    }
  }

  parseUnsignedEnv("KIWI_LLVM_SPLIT_NUM", Cfg.splitCount, 1, 8);
  parseUnsignedEnv("KIWI_LLVM_BCF_PROB", Cfg.bcfProb, 0, 100);
  parseUnsignedEnv("KIWI_LLVM_BCF_CLONE_PROB", Cfg.bcfCloneProb, 0, 100);
  parseUnsignedEnv("KIWI_LLVM_BCF_MAX_LOOP_DEPTH", Cfg.bcfMaxLoopDepth, 0, 16);
  parseUnsignedEnv("KIWI_LLVM_CFF_DECOYS", Cfg.cffDecoyStates, 0, 12);
  parseUnsignedEnv("KIWI_LLVM_MBA_DENSITY", Cfg.mbaDensity, 0, 100);
  parseUnsignedEnv("KIWI_LLVM_MBA_DEPTH", Cfg.mbaDepth, 1, 3);
  parseUnsignedEnv("KIWI_LLVM_MAX_CONST", Cfg.maxConstSites, 0, 512);
  parseUnsignedEnv("KIWI_LLVM_MAX_GEP", Cfg.maxGepSites, 0, 512);
  parseUnsignedEnv("KIWI_LLVM_MAX_CMP", Cfg.maxCmpSites, 0, 512);
  parseUnsignedEnv("KIWI_LLVM_STR_MIN_LEN", Cfg.minStringLen, 1, 256);

  Cfg.encryptAllStrings = parseBoolEnvFlag("KIWI_LLVM_STR_ALL", false);
  Cfg.lazyInit = parseBoolEnvFlag("KIWI_LLVM_LAZY_INIT", true);
  Cfg.allowInline = parseBoolEnvFlag("KIWI_LLVM_ALLOW_INLINE", false);
  Cfg.skipO0 = parseBoolEnvFlag("KIWI_LLVM_SKIP_O0", false);
  Cfg.printStats = parseBoolEnvFlag("KIWI_LLVM_STATS", false);

  if (const char *RepEnv = std::getenv("KIWI_LLVM_REPORT")) {
    if (RepEnv[0] != '\0') {
      Cfg.reportPath = RepEnv;
    }
  }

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

bool PassConfig::isExcludedFunction(const Function &F) const {
  if (annotatedExclude.count(&F)) return true;
  if (annotatedInclude.count(&F)) return false;
  for (const std::string &Pat : excludePatterns) {
    if (matchesPattern(F.getName(), Pat)) return true;
  }
  return false;
}

bool PassConfig::shouldObfuscateFunction(const Function &F) const {
  if (F.isDeclaration() || F.empty() || F.isIntrinsic()) return false;
  if (F.hasAvailableExternallyLinkage()) return false;
  if (F.hasFnAttribute(Attribute::Naked)) return false;
  if (F.hasFnAttribute(Attribute::OptimizeNone)) {
    bool AllowOptNone = (atO0 && !skipO0) || annotatedInclude.count(&F) > 0;
    if (!AllowOptNone) return false;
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
         << " bb=" << blocksBefore << "->" << blocksAfter
         << " inst=" << instsBefore << "->" << instsAfter
         << " split=" << blocksSplit
         << " str=" << stringsPerLoad << "p+" << stringsStack << "s+" << stringsCtor << "c"
         << " data=" << dataTablesObfuscated
         << " merge=" << functionsMerged
         << " vm=" << functionsVirtualized
         << " anti=" << antiDecompApplied
         << " bcf=" << bcfBlocksAdded
         << " cff=" << functionsFlattened
         << " ibr=" << indirectBranches
         << " icall=" << indirectCalls
         << " gep=" << gepsObfuscated
         << " cmp=" << cmpsObfuscated
         << " const=" << constantsBlinded
         << " mba=" << mbaSubstitutions << "\n";
}

void PassStats::writeJsonReport(StringRef Path, StringRef ModuleId) const {
  bool IsJsonl = Path.ends_with(".jsonl") || Path.ends_with(".ndjson");
  bool IsDir = Path.ends_with("/") || Path.ends_with("\\");

  std::string FinalPath = Path.str();
  if (IsDir) {
    FinalPath += sanitizeFileToken(ModuleId) + "_" + toHex64(seed).substr(0, 8) + ".json";
  }

  std::ofstream Out(FinalPath, IsJsonl ? (std::ios::out | std::ios::app)
                                       : (std::ios::out | std::ios::trunc));
  if (!Out.is_open()) return;

  if (IsJsonl) {
    Out << "{\"module\":\"" << escapeJson(ModuleId)
        << "\",\"seed\":\"0x" << toHex64(seed)
        << "\",\"functions_visited\":" << functionsVisited
        << ",\"functions_obfuscated\":" << functionsObfuscated
        << ",\"blocks_before\":" << blocksBefore
        << ",\"blocks_after\":" << blocksAfter
        << ",\"instructions_before\":" << instsBefore
        << ",\"instructions_after\":" << instsAfter
        << ",\"blocks_split\":" << blocksSplit
        << ",\"strings_per_load\":" << stringsPerLoad
        << ",\"strings_stack\":" << stringsStack
        << ",\"strings_ctor\":" << stringsCtor
        << ",\"data_tables_obfuscated\":" << dataTablesObfuscated
        << ",\"functions_merged\":" << functionsMerged
        << ",\"functions_virtualized\":" << functionsVirtualized
        << ",\"antidecomp_applied\":" << antiDecompApplied
        << ",\"bcf_blocks\":" << bcfBlocksAdded
        << ",\"functions_flattened\":" << functionsFlattened
        << ",\"indirect_branches\":" << indirectBranches
        << ",\"indirect_calls\":" << indirectCalls
        << ",\"geps_obfuscated\":" << gepsObfuscated
        << ",\"cmps_obfuscated\":" << cmpsObfuscated
        << ",\"constants_blinded\":" << constantsBlinded
        << ",\"mba_substitutions\":" << mbaSubstitutions << "}\n";
    return;
  }

  Out << "{\n"
      << "  \"module\": \"" << escapeJson(ModuleId) << "\",\n"
      << "  \"seed\": \"0x" << toHex64(seed) << "\",\n"
      << "  \"functions_visited\": " << functionsVisited << ",\n"
      << "  \"functions_obfuscated\": " << functionsObfuscated << ",\n"
      << "  \"blocks_before\": " << blocksBefore << ",\n"
      << "  \"blocks_after\": " << blocksAfter << ",\n"
      << "  \"instructions_before\": " << instsBefore << ",\n"
      << "  \"instructions_after\": " << instsAfter << ",\n"
      << "  \"blocks_split\": " << blocksSplit << ",\n"
      << "  \"strings_per_load\": " << stringsPerLoad << ",\n"
      << "  \"strings_stack\": " << stringsStack << ",\n"
      << "  \"strings_ctor\": " << stringsCtor << ",\n"
      << "  \"data_tables_obfuscated\": " << dataTablesObfuscated << ",\n"
      << "  \"functions_merged\": " << functionsMerged << ",\n"
      << "  \"functions_virtualized\": " << functionsVirtualized << ",\n"
      << "  \"antidecomp_applied\": " << antiDecompApplied << ",\n"
      << "  \"bcf_blocks\": " << bcfBlocksAdded << ",\n"
      << "  \"functions_flattened\": " << functionsFlattened << ",\n"
      << "  \"indirect_branches\": " << indirectBranches << ",\n"
      << "  \"indirect_calls\": " << indirectCalls << ",\n"
      << "  \"geps_obfuscated\": " << gepsObfuscated << ",\n"
      << "  \"cmps_obfuscated\": " << cmpsObfuscated << ",\n"
      << "  \"constants_blinded\": " << constantsBlinded << ",\n"
      << "  \"mba_substitutions\": " << mbaSubstitutions << "\n"
      << "}\n";
}

}
