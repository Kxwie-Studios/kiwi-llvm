#include "kiwi_llvm/ObfUtils.hpp"
#include "kiwi_llvm/PassConfig.hpp"
#include "kiwi_llvm/Passes.hpp"

#include "llvm/Config/llvm-config.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/PassManager.h"
#include "llvm/Passes/PassBuilder.h"
#if __has_include("llvm/Plugins/PassPlugin.h")
#include "llvm/Plugins/PassPlugin.h"
#else
#include "llvm/Passes/PassPlugin.h"
#endif

#include <optional>
#include <random>
#include <vector>

using namespace llvm;
using namespace kiwi_llvm;

namespace {

static void countIrSize(const Function &F, unsigned &Blocks, unsigned &Insts) {
  for (const BasicBlock &BB : F) {
    ++Blocks;
    Insts += static_cast<unsigned>(BB.size());
  }
}

struct KiwiLlvmModulePass : public PassInfoMixin<KiwiLlvmModulePass> {
  std::optional<PassMask> OverrideMask;

  KiwiLlvmModulePass() = default;
  explicit KiwiLlvmModulePass(PassMask Mask) : OverrideMask(Mask) {}

  PreservedAnalyses run(Module &M, ModuleAnalysisManager &) {
    PassConfig Cfg = PassConfig::fromEnvironment(M);
    if (OverrideMask.has_value()) {
      Cfg.passes = *OverrideMask;
    }

    std::mt19937_64 modRng(Cfg.seed);
    PassStats Stats{};
    Stats.seed = Cfg.seed;

    std::vector<Function *> InitialFunctions;
    for (Function &F : M) {
      if (!F.isDeclaration() && !F.empty()) {
        InitialFunctions.push_back(&F);
      }
    }

    bool Modified = false;

    if (Cfg.passes.str) {
      StringEncryptResult StrRes = runStringEncryption(M, Cfg, modRng);
      Stats.stringsStack += StrRes.stackEncrypted;
      Stats.stringsCtor += StrRes.ctorEncrypted;
      if (StrRes.total() > 0) Modified = true;
    }

    Type *I64 = Type::getInt64Ty(M.getContext());
    const uint64_t opaqueSeedInit = nextRand(modRng) | 1ULL;
    const uint64_t opaqueSaltInit = nextRand(modRng) | 1ULL;
    const uint64_t ibrKeyInit = nextRand(modRng) | 1ULL;
    const uint64_t icallKeyInit = nextRand(modRng) | 1ULL;
    const uint64_t constShareInit = nextRand(modRng) | 1ULL;

    GlobalVariable *OpaqueSeedGV = nullptr;
    GlobalVariable *OpaqueSaltGV = nullptr;
    GlobalVariable *IbrKeyGV = nullptr;
    GlobalVariable *IcallKeyGV = nullptr;
    GlobalVariable *ConstShareGV = nullptr;

    auto ensureGlobals = [&]() {
      if (!OpaqueSeedGV) {
        OpaqueSeedGV = getOrCreateObfGlobal(M, I64, opaqueSeedInit, "kw.llvm.opaque.seed");
        OpaqueSaltGV = getOrCreateObfGlobal(M, I64, opaqueSaltInit, "kw.llvm.opaque.salt");
        IbrKeyGV = getOrCreateObfGlobal(M, I64, ibrKeyInit, "kw.llvm.ibr.key");
        IcallKeyGV = getOrCreateObfGlobal(M, I64, icallKeyInit, "kw.llvm.icall.key");
        ConstShareGV = getOrCreateObfGlobal(M, I64, constShareInit, "kw.llvm.const.share");
      }
    };

    std::vector<Function *> IndirectCallTargets;

    for (Function *FPtr : InitialFunctions) {
      Function &F = *FPtr;
      ++Stats.functionsVisited;

      if (!Cfg.shouldObfuscateFunction(F)) continue;
      PassMask Active = OverrideMask.has_value() ? *OverrideMask : Cfg.effectivePassesFor(F);
      if (!Active.anyFunctionPass()) continue;

      ensureGlobals();
      countIrSize(F, Stats.blocksBefore, Stats.instsBefore);
      std::mt19937_64 funcRng(splitmix64(Cfg.seed ^ fnv1a64(F.getName())));

      bool FuncModified = false;

      if (Active.icall) {
        IndirectCallTargets.push_back(&F);
      }

      bool CfgSafe = (Active.split || Active.bcf || Active.cff || Active.ibr) &&
                     prepareAndValidateForCFG(F);

      if (CfgSafe) {
        if (Active.split) {
          unsigned Splits = runBasicBlockSplitting(F, Cfg.splitCount, funcRng);
          Stats.blocksSplit += Splits;
          if (Splits > 0) FuncModified = true;
        }
        if (Active.bcf) {
          unsigned Added =
              runBogusControlFlow(F, M, OpaqueSeedGV, OpaqueSaltGV, Cfg.bcfProb, funcRng);
          Stats.bcfBlocksAdded += Added;
          if (Added > 0) FuncModified = true;
        }
        if (Active.cff) {
          if (runControlFlowFlattening(F, M, OpaqueSeedGV, OpaqueSaltGV, Cfg.cffDecoyStates,
                                       funcRng)) {
            ++Stats.functionsFlattened;
            FuncModified = true;
          }
        }
        if (Active.ibr) {
          unsigned Converted = runIndirectBranching(F, M, IbrKeyGV, ibrKeyInit, funcRng);
          Stats.indirectBranches += Converted;
          if (Converted > 0) FuncModified = true;
        }
      }

      if (Active.constBlind && Cfg.maxConstSites > 0) {
        unsigned Blinded = runConstantBlinding(F, M, ConstShareGV, constShareInit,
                                               Cfg.maxConstSites, funcRng);
        Stats.constantsBlinded += Blinded;
        if (Blinded > 0) FuncModified = true;
      }

      if (Active.mba && Cfg.mbaDensity > 0) {
        unsigned Subs = runMbaSubstitution(F, Cfg.mbaDensity, Cfg.mbaDepth, funcRng);
        Stats.mbaSubstitutions += Subs;
        if (Subs > 0) FuncModified = true;
      }

      countIrSize(F, Stats.blocksAfter, Stats.instsAfter);

      if (FuncModified) {
        F.addFnAttr("kiwi.obfuscated");
        ++Stats.functionsObfuscated;
        Modified = true;
      }
    }

    if (!IndirectCallTargets.empty()) {
      ensureGlobals();
      unsigned Rewritten =
          runIndirectCalls(M, IndirectCallTargets, IcallKeyGV, icallKeyInit, modRng);
      Stats.indirectCalls += Rewritten;
      if (Rewritten > 0) Modified = true;
    }

    if (Cfg.printStats) {
      Stats.print(M.getModuleIdentifier());
    }
    if (!Cfg.reportPath.empty()) {
      Stats.writeJsonReport(Cfg.reportPath, M.getModuleIdentifier());
    }

    return Modified ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }
};

static bool registerNamedPass(StringRef Name, ModulePassManager &MPM) {
  if (Name == "kiwi-obf") {
    MPM.addPass(KiwiLlvmModulePass());
    return true;
  }
  if (Name == "kiwi-split") {
    MPM.addPass(KiwiLlvmModulePass(parsePassList("split")));
    return true;
  }
  if (Name == "kiwi-str") {
    MPM.addPass(KiwiLlvmModulePass(parsePassList("str")));
    return true;
  }
  if (Name == "kiwi-bcf") {
    MPM.addPass(KiwiLlvmModulePass(parsePassList("bcf")));
    return true;
  }
  if (Name == "kiwi-cff") {
    MPM.addPass(KiwiLlvmModulePass(parsePassList("cff")));
    return true;
  }
  if (Name == "kiwi-ibr") {
    MPM.addPass(KiwiLlvmModulePass(parsePassList("ibr")));
    return true;
  }
  if (Name == "kiwi-icall") {
    MPM.addPass(KiwiLlvmModulePass(parsePassList("icall")));
    return true;
  }
  if (Name == "kiwi-const") {
    MPM.addPass(KiwiLlvmModulePass(parsePassList("const")));
    return true;
  }
  if (Name == "kiwi-mba") {
    MPM.addPass(KiwiLlvmModulePass(parsePassList("mba")));
    return true;
  }
  return false;
}

static bool shouldSkipO0() {
  const char *Raw = std::getenv("KIWI_LLVM_SKIP_O0");
  return Raw && Raw[0] == '1';
}

}

#if defined(_WIN32)
#define KIWI_PLUGIN_EXPORT __declspec(dllexport)
#else
#define KIWI_PLUGIN_EXPORT LLVM_ATTRIBUTE_WEAK
#endif

extern "C" KIWI_PLUGIN_EXPORT ::llvm::PassPluginLibraryInfo llvmGetPassPluginInfo() {
  return {LLVM_PLUGIN_API_VERSION, "KiwiLlvmPass", "v1.0.0", [](PassBuilder &PB) {
            PB.registerPipelineParsingCallback(
                [](StringRef Name, ModulePassManager &MPM,
                   ArrayRef<PassBuilder::PipelineElement>) {
                  return registerNamedPass(Name, MPM);
                });

#if LLVM_VERSION_MAJOR >= 20
            PB.registerOptimizerLastEPCallback(
                [](ModulePassManager &MPM, OptimizationLevel Level,
                   ThinOrFullLTOPhase Phase) {
                  if (Level == OptimizationLevel::O0 && shouldSkipO0()) return;
                  if (Phase != ThinOrFullLTOPhase::FullLTOPreLink &&
                      Phase != ThinOrFullLTOPhase::ThinLTOPreLink) {
                    MPM.addPass(KiwiLlvmModulePass());
                  }
                });
#else
            PB.registerOptimizerLastEPCallback(
                [](ModulePassManager &MPM, OptimizationLevel Level) {
                  if (Level == OptimizationLevel::O0 && shouldSkipO0()) return;
                  MPM.addPass(KiwiLlvmModulePass());
                });
#endif

            PB.registerFullLinkTimeOptimizationLastEPCallback(
                [](ModulePassManager &MPM, OptimizationLevel Level) {
                  if (Level == OptimizationLevel::O0 && shouldSkipO0()) return;
                  MPM.addPass(KiwiLlvmModulePass());
                });
          }};
}
