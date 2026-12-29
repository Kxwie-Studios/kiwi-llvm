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

#ifndef KIWI_LLVM_VERSION
#define KIWI_LLVM_VERSION "v1.2.0"
#endif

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
  bool AtO0 = false;
  bool ExplicitNamed = false;

  KiwiLlvmModulePass() = default;
  explicit KiwiLlvmModulePass(bool IsO0) : AtO0(IsO0) {}
  KiwiLlvmModulePass(bool IsO0, bool IsExplicit) : AtO0(IsO0), ExplicitNamed(IsExplicit) {}
  explicit KiwiLlvmModulePass(PassMask Mask) : OverrideMask(Mask), ExplicitNamed(true) {}

  PreservedAnalyses run(Module &M, ModuleAnalysisManager &) {
    if (!ExplicitNamed && !OverrideMask.has_value() && M.getNamedMetadata("kiwi.llvm.done")) {
      return PreservedAnalyses::all();
    }

    PassConfig Cfg = PassConfig::fromEnvironment(M, AtO0);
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
    std::vector<RuntimeKeySlot> KeySlots;
    StringEncryptResult StrRes{};

    bool AnyStrEnabled = Cfg.passes.str;
    if (!OverrideMask.has_value() && !AnyStrEnabled) {
      for (const auto &KV : Cfg.functionPassOverrides) {
        if (KV.second.str) {
          AnyStrEnabled = true;
          break;
        }
      }
    }

    if (AnyStrEnabled) {
      StrRes = runStringEncryption(M, Cfg, OverrideMask.has_value(), KeySlots, modRng);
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
        OpaqueSeedGV = getOrCreateRuntimeKeyGlobal(M, I64, opaqueSeedInit, "kw.llvm.opaque.seed",
                                                   KeySlots, modRng);
        OpaqueSaltGV = getOrCreateRuntimeKeyGlobal(M, I64, opaqueSaltInit, "kw.llvm.opaque.salt",
                                                   KeySlots, modRng);
        IbrKeyGV = getOrCreateRuntimeKeyGlobal(M, I64, ibrKeyInit, "kw.llvm.ibr.key", KeySlots,
                                               modRng);
        IcallKeyGV = getOrCreateRuntimeKeyGlobal(M, I64, icallKeyInit, "kw.llvm.icall.key",
                                                 KeySlots, modRng);
        ConstShareGV = getOrCreateRuntimeKeyGlobal(M, I64, constShareInit, "kw.llvm.const.share",
                                                   KeySlots, modRng);
      }
    };

    struct TargetEntry {
      Function *Fn;
      PassMask Active;
      bool Modified;
    };

    std::vector<TargetEntry> Eligible;
    std::vector<Function *> IndirectCallTargets;

    for (Function *FPtr : InitialFunctions) {
      Function &F = *FPtr;
      ++Stats.functionsVisited;

      if (!Cfg.shouldObfuscateFunction(F)) continue;
      PassMask Active = OverrideMask.has_value() ? *OverrideMask : Cfg.effectivePassesFor(F);
      if (!Active.anyFunctionPass()) continue;

      ensureGlobals();
      countIrSize(F, Stats.blocksBefore, Stats.instsBefore);
      Eligible.push_back({&F, Active, false});
      if (Active.icall) {
        IndirectCallTargets.push_back(&F);
      }
    }

    if (!OverrideMask.has_value() && !StrRes.decryptHelpers.empty()) {
      PassMask HelperMask = Cfg.passes;
      HelperMask.str = false;
      HelperMask.icall = false;
      HelperMask.ibr = false;
      HelperMask.gep = false;
      if (HelperMask.anyFunctionPass()) {
        ensureGlobals();
        for (Function *HF : StrRes.decryptHelpers) {
          countIrSize(*HF, Stats.blocksBefore, Stats.instsBefore);
          Eligible.push_back({HF, HelperMask, false});
        }
      } else {
        for (Function *HF : StrRes.decryptHelpers) {
          HF->addFnAttr("kiwi.obfuscated");
        }
      }
    } else {
      for (Function *HF : StrRes.decryptHelpers) {
        HF->addFnAttr("kiwi.obfuscated");
      }
    }

    for (TargetEntry &Entry : Eligible) {
      Function &F = *Entry.Fn;
      const PassMask &Active = Entry.Active;
      std::mt19937_64 funcRng(splitmix64(Cfg.seed ^ fnv1a64(F.getName())));

      bool CfgPrepModified = false;
      bool CfgSafe = (Active.split || Active.bcf || Active.cff || Active.ibr) &&
                     prepareAndValidateForCFG(F, CfgPrepModified);
      if (CfgPrepModified) {
        Entry.Modified = true;
        Modified = true;
      }

      if (CfgSafe) {
        if (Active.split) {
          unsigned Splits = runBasicBlockSplitting(F, Cfg.splitCount, funcRng);
          Stats.blocksSplit += Splits;
          if (Splits > 0) Entry.Modified = true;
        }
        if (Active.bcf) {
          unsigned Added = runBogusControlFlow(F, M, OpaqueSeedGV, OpaqueSaltGV, Cfg.bcfProb,
                                               Cfg.bcfMaxLoopDepth, funcRng);
          Stats.bcfBlocksAdded += Added;
          if (Added > 0) Entry.Modified = true;
        }
        if (Active.cff) {
          if (runControlFlowFlattening(F, M, OpaqueSeedGV, OpaqueSaltGV, Cfg.cffDecoyStates,
                                       funcRng)) {
            ++Stats.functionsFlattened;
            Entry.Modified = true;
          }
        }
        if (Active.ibr) {
          unsigned Converted = runIndirectBranching(F, M, IbrKeyGV, ibrKeyInit, funcRng);
          Stats.indirectBranches += Converted;
          if (Converted > 0) Entry.Modified = true;
        }
      }
    }

    if (!IndirectCallTargets.empty()) {
      ensureGlobals();
      SmallPtrSet<Function *, 32> IcallModified;
      unsigned Rewritten = runIndirectCalls(M, IndirectCallTargets, IcallKeyGV, icallKeyInit,
                                            IcallModified, modRng);
      Stats.indirectCalls += Rewritten;
      for (TargetEntry &Entry : Eligible) {
        if (IcallModified.count(Entry.Fn)) {
          Entry.Modified = true;
        }
      }
    }

    for (TargetEntry &Entry : Eligible) {
      Function &F = *Entry.Fn;
      const PassMask &Active = Entry.Active;
      std::mt19937_64 funcRng(
          splitmix64(Cfg.seed ^ fnv1a64(F.getName()) ^ 0xD1B54A32D192ED03ULL));

      if (Active.gep && Cfg.maxGepSites > 0) {
        unsigned Geps = runGepObfuscation(F, M, ConstShareGV, constShareInit, Cfg.maxGepSites,
                                          funcRng);
        Stats.gepsObfuscated += Geps;
        if (Geps > 0) Entry.Modified = true;
      }

      if (Active.cmp && Cfg.maxCmpSites > 0) {
        unsigned Cmps = runCompareObfuscation(F, M, OpaqueSeedGV, OpaqueSaltGV, ConstShareGV,
                                              constShareInit, Cfg.maxCmpSites, funcRng);
        Stats.cmpsObfuscated += Cmps;
        if (Cmps > 0) Entry.Modified = true;
      }

      if (Active.constBlind && Cfg.maxConstSites > 0) {
        unsigned Blinded = runConstantBlinding(F, M, ConstShareGV, constShareInit,
                                               Cfg.maxConstSites, funcRng);
        Stats.constantsBlinded += Blinded;
        if (Blinded > 0) Entry.Modified = true;
      }

      if (Active.mba && Cfg.mbaDensity > 0) {
        unsigned Subs = runMbaSubstitution(F, M, Cfg.mbaDensity, Cfg.mbaDepth, funcRng);
        Stats.mbaSubstitutions += Subs;
        if (Subs > 0) Entry.Modified = true;
      }

      countIrSize(F, Stats.blocksAfter, Stats.instsAfter);

      if (Entry.Modified) {
        F.addFnAttr("kiwi.obfuscated");
        ++Stats.functionsObfuscated;
        Modified = true;
      }
    }

    if (!KeySlots.empty()) {
      emitRuntimeKeyInit(M, KeySlots, modRng);
      Modified = true;
    }

    if (Modified && !ExplicitNamed && !OverrideMask.has_value()) {
      M.getOrInsertNamedMetadata("kiwi.llvm.done");
    }

    if (Cfg.printStats) {
      Stats.print(moduleBasename(M));
    }
    if (!Cfg.reportPath.empty()) {
      Stats.writeJsonReport(Cfg.reportPath, moduleBasename(M));
    }

    return Modified ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }
};

static bool registerNamedPass(StringRef Name, ModulePassManager &MPM) {
  if (Name == "kiwi-obf") {
    MPM.addPass(KiwiLlvmModulePass(false, true));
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
  if (Name == "kiwi-gep") {
    MPM.addPass(KiwiLlvmModulePass(parsePassList("gep")));
    return true;
  }
  if (Name == "kiwi-cmp") {
    MPM.addPass(KiwiLlvmModulePass(parsePassList("cmp")));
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
  return parseBoolEnvFlag("KIWI_LLVM_SKIP_O0", false);
}

}

#if defined(_WIN32)
#define KIWI_PLUGIN_EXPORT __declspec(dllexport)
#else
#define KIWI_PLUGIN_EXPORT __attribute__((visibility("default"))) LLVM_ATTRIBUTE_WEAK
#endif

extern "C" KIWI_PLUGIN_EXPORT ::llvm::PassPluginLibraryInfo llvmGetPassPluginInfo() {
  return {LLVM_PLUGIN_API_VERSION, "KiwiLlvmPass", KIWI_LLVM_VERSION, [](PassBuilder &PB) {
            PB.registerPipelineParsingCallback(
                [](StringRef Name, ModulePassManager &MPM,
                   ArrayRef<PassBuilder::PipelineElement>) {
                  return registerNamedPass(Name, MPM);
                });

#if LLVM_VERSION_MAJOR >= 20
            PB.registerOptimizerLastEPCallback(
                [](ModulePassManager &MPM, OptimizationLevel Level,
                   ThinOrFullLTOPhase Phase) {
                  bool IsO0 = (Level == OptimizationLevel::O0);
                  if (IsO0 && shouldSkipO0()) return;
                  if (Phase != ThinOrFullLTOPhase::FullLTOPreLink &&
                      Phase != ThinOrFullLTOPhase::ThinLTOPreLink) {
                    MPM.addPass(KiwiLlvmModulePass(IsO0));
                  }
                });
#else
            PB.registerOptimizerLastEPCallback(
                [](ModulePassManager &MPM, OptimizationLevel Level) {
                  bool IsO0 = (Level == OptimizationLevel::O0);
                  if (IsO0 && shouldSkipO0()) return;
                  MPM.addPass(KiwiLlvmModulePass(IsO0));
                });
#endif

            PB.registerFullLinkTimeOptimizationLastEPCallback(
                [](ModulePassManager &MPM, OptimizationLevel Level) {
                  bool IsO0 = (Level == OptimizationLevel::O0);
                  if (IsO0 && shouldSkipO0()) return;
                  MPM.addPass(KiwiLlvmModulePass(IsO0));
                });
          }};
}
