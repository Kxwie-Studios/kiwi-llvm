#include "kiwi_llvm/ObfUtils.hpp"
#include "kiwi_llvm/PassConfig.hpp"
#include "kiwi_llvm/Passes.hpp"

#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/Config/llvm-config.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/PassManager.h"
#include "llvm/Passes/PassBuilder.h"
#if __has_include("llvm/Plugins/PassPlugin.h")
#include "llvm/Plugins/PassPlugin.h"
#else
#include "llvm/Passes/PassPlugin.h"
#endif

#include <algorithm>
#include <optional>
#include <random>
#include <vector>

#ifndef KIWI_LLVM_VERSION
#define KIWI_LLVM_VERSION "v2.3.0"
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

struct KiwiAntiInlinePass : public PassInfoMixin<KiwiAntiInlinePass> {
  PreservedAnalyses run(Module &M, ModuleAnalysisManager &) {
    if (parseBoolEnvFlag("KIWI_LLVM_ALLOW_INLINE", false)) {
      return PreservedAnalyses::all();
    }
    PassConfig Cfg;
    Cfg.scanModuleAnnotations(M);
    bool Changed = false;
    for (const Function *CF : Cfg.annotatedInclude) {
      auto *F = const_cast<Function *>(CF);
      if (!F || F->isDeclaration() || F->empty()) continue;
      if (F->hasLocalLinkage() && !F->hasFnAttribute(Attribute::AlwaysInline) &&
          !F->hasFnAttribute(Attribute::NoInline)) {
        F->addFnAttr(Attribute::NoInline);
        Changed = true;
      }
    }
    return Changed ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }
};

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

    RuntimeKeyPool Pool{};
    bool Modified = false;

    auto anyPassEnabled = [&](auto MemberPtr) -> bool {
      if (Cfg.passes.*MemberPtr) return true;
      if (OverrideMask.has_value()) return false;
      for (const auto &KV : Cfg.functionPassOverrides) {
        if (KV.second.*MemberPtr) return true;
      }
      return false;
    };

    std::vector<Function *> InitialFunctions;
    for (Function &F : M) {
      if (!F.isDeclaration() && !F.empty()) {
        InitialFunctions.push_back(&F);
      }
    }

    StringEncryptResult StrRes{};
    if (anyPassEnabled(&PassMask::str)) {
      StrRes = runStringEncryption(M, Cfg, OverrideMask.has_value(), Pool, modRng);
      Stats.stringsPerLoad += StrRes.perLoadEncrypted;
      Stats.stringsStack += StrRes.stackEncrypted;
      Stats.stringsCtor += StrRes.ctorEncrypted;
      if (StrRes.total() > 0) Modified = true;
    }

    if (anyPassEnabled(&PassMask::data)) {
      unsigned DataTables = runDataObfuscation(M, Cfg, OverrideMask.has_value(), Pool, modRng);
      Stats.dataTablesObfuscated += DataTables;
      if (DataTables > 0) Modified = true;
    }

    VmResult VmRes{};
    if (anyPassEnabled(&PassMask::vm)) {
      VmRes = runVirtualization(M, Cfg, OverrideMask.has_value(), InitialFunctions, Pool, modRng);
      Stats.functionsVirtualized += VmRes.functionsVirtualized;
      if (VmRes.functionsVirtualized > 0) {
        Stats.functionsObfuscated += VmRes.functionsVirtualized;
        Modified = true;
      }
    }

    MergeResult MergeRes{};
    if (anyPassEnabled(&PassMask::merge)) {
      std::vector<Function *> LiveForMerge;
      for (Function &F : M) {
        if (!F.isDeclaration() && !F.empty()) {
          LiveForMerge.push_back(&F);
        }
      }
      MergeRes = runFunctionMerge(M, Cfg, OverrideMask.has_value(), LiveForMerge, Pool, modRng);
      Stats.functionsMerged += MergeRes.functionsMerged;
      if (MergeRes.functionsMerged > 0) {
        Modified = true;
      }
    }

    SmallPtrSet<Function *, 32> SpecialGenerated;
    if (Pool.InitFn) SpecialGenerated.insert(Pool.InitFn);
    for (Function *HF : StrRes.decryptHelpers) SpecialGenerated.insert(HF);
    for (Function *VF : VmRes.vmInterpreters) SpecialGenerated.insert(VF);
    for (Function *MF : MergeRes.mergedSuperFunctions) SpecialGenerated.insert(MF);

    struct TargetEntry {
      Function *Fn;
      PassMask Active;
      bool Modified;
      bool AllowPoolKeys;
      bool IsVmInterp;
    };

    std::vector<TargetEntry> Eligible;
    std::vector<Function *> IndirectCallTargets;

    for (Function &F : M) {
      if (F.isDeclaration() || F.empty()) continue;
      if (SpecialGenerated.count(&F)) continue;
      ++Stats.functionsVisited;

      if (!Cfg.shouldObfuscateFunction(F)) continue;
      PassMask Active = OverrideMask.has_value() ? *OverrideMask : Cfg.effectivePassesFor(F);
      Active.str = false;
      Active.data = false;
      Active.merge = false;
      Active.vm = false;
      if (!Active.anyFunctionPass()) continue;

      if (Active.bcf || Active.cff || Active.ibr || Active.icall || Active.antidecomp ||
          Active.gep || Active.cmp || Active.constBlind || Active.mba) {
        ensureRuntimeKeyPool(M, Pool, modRng);
      }

      countIrSize(F, Stats.blocksBefore, Stats.instsBefore);
      Eligible.push_back({&F, Active, false, true, false});
      if (Active.icall) {
        IndirectCallTargets.push_back(&F);
      }
    }

    for (Function *MF : MergeRes.mergedSuperFunctions) {
      PassMask SuperMask = OverrideMask.has_value() ? *OverrideMask : Cfg.passes;
      SuperMask.str = false;
      SuperMask.data = false;
      SuperMask.merge = false;
      SuperMask.vm = false;
      if (SuperMask.anyFunctionPass()) {
        ensureRuntimeKeyPool(M, Pool, modRng);
        countIrSize(*MF, Stats.blocksBefore, Stats.instsBefore);
        Eligible.push_back({MF, SuperMask, true, true, false});
        if (SuperMask.icall) {
          IndirectCallTargets.push_back(MF);
        }
      } else {
        MF->addFnAttr("kiwi.obfuscated");
        ++Stats.functionsObfuscated;
      }
    }

    for (Function *VF : VmRes.vmInterpreters) {
      PassMask VmMask{};
      VmMask.split = false;
      VmMask.str = false;
      VmMask.data = false;
      VmMask.merge = false;
      VmMask.vm = false;
      VmMask.antidecomp = false;
      VmMask.cff = false;
      VmMask.ibr = false;
      VmMask.icall = false;
      VmMask.cmp = false;
      VmMask.bcf = true;
      VmMask.gep = true;
      VmMask.constBlind = true;
      VmMask.mba = true;
      ensureRuntimeKeyPool(M, Pool, modRng);
      countIrSize(*VF, Stats.blocksBefore, Stats.instsBefore);
      Eligible.push_back({VF, VmMask, true, true, true});
    }

    if (!OverrideMask.has_value() && !StrRes.decryptHelpers.empty()) {
      PassMask HelperMask = Cfg.passes;
      HelperMask.str = false;
      HelperMask.data = false;
      HelperMask.merge = false;
      HelperMask.vm = false;
      HelperMask.antidecomp = false;
      HelperMask.icall = false;
      HelperMask.ibr = false;
      HelperMask.gep = false;
      if (HelperMask.anyFunctionPass()) {
        ensureRuntimeKeyPool(M, Pool, modRng);
        for (Function *HF : StrRes.decryptHelpers) {
          countIrSize(*HF, Stats.blocksBefore, Stats.instsBefore);
          Eligible.push_back({HF, HelperMask, false, true, false});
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

    unsigned UserMdKind = M.getContext().getMDKindID("kw.u");
    MDNode *UserMdTag = MDNode::get(M.getContext(), {});
    for (TargetEntry &Entry : Eligible) {
      if (Entry.IsVmInterp) continue;
      for (BasicBlock &BB : *Entry.Fn) {
        for (Instruction &I : BB) {
          if (isa<BinaryOperator>(I) || isa<SelectInst>(I) || isa<GetElementPtrInst>(I)) {
            I.setMetadata(UserMdKind, UserMdTag);
          }
        }
      }
    }

    for (TargetEntry &Entry : Eligible) {
      Function &F = *Entry.Fn;
      const PassMask &Active = Entry.Active;
      std::mt19937_64 funcRng(splitmix64(Cfg.seed ^ fnv1a64(F.getName())));

      if (Entry.IsVmInterp) {
        if (Active.bcf) {
          unsigned VmBcfProb = std::max(25u, std::min(Cfg.bcfProb, 45u));
          unsigned Added = runBogusControlFlow(F, M, Pool, true, VmBcfProb, 0, 2, funcRng, true);
          Stats.bcfBlocksAdded += Added;
          if (Added > 0) Entry.Modified = true;
        }
        continue;
      }

      bool CfgPrepModified = false;
      if (Active.constBlind && Cfg.maxConstSites > 0) {
        unsigned PreBlinded = runConstantBlinding(F, M, Pool, Cfg.maxConstSites, funcRng, true);
        Stats.constantsBlinded += PreBlinded;
        if (PreBlinded > 0) Entry.Modified = true;
      }
      bool CfgSafe = (Active.split || Active.antidecomp || Active.bcf || Active.cff || Active.ibr) &&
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
        if (Active.antidecomp) {
          unsigned Anti = runAntiDecompiler(F, M, Pool, Entry.AllowPoolKeys, funcRng);
          Stats.antiDecompApplied += Anti;
          if (Anti > 0) Entry.Modified = true;
        }
        if (Active.bcf) {
          unsigned Added = runBogusControlFlow(F, M, Pool, Entry.AllowPoolKeys, Cfg.bcfProb,
                                               Cfg.bcfCloneProb, Cfg.bcfMaxLoopDepth, funcRng);
          Stats.bcfBlocksAdded += Added;
          if (Added > 0) Entry.Modified = true;
        }
        if (Active.cff) {
          if (runControlFlowFlattening(F, M, Pool, Entry.AllowPoolKeys, Cfg.cffDecoyStates,
                                       funcRng)) {
            ++Stats.functionsFlattened;
            Entry.Modified = true;
          }
        }
        if (Active.ibr) {
          unsigned Converted = runIndirectBranching(F, M, Pool, funcRng);
          Stats.indirectBranches += Converted;
          if (Converted > 0) Entry.Modified = true;
        }
      } else if (Active.antidecomp) {
        unsigned Anti = runAntiDecompiler(F, M, Pool, Entry.AllowPoolKeys, funcRng);
        Stats.antiDecompApplied += Anti;
        if (Anti > 0) Entry.Modified = true;
      }
    }

    if (!IndirectCallTargets.empty()) {
      ensureRuntimeKeyPool(M, Pool, modRng);
      SmallPtrSet<Function *, 32> IcallModified;
      unsigned Rewritten = runIndirectCalls(M, IndirectCallTargets, Pool, IcallModified, modRng);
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
        unsigned Geps = runGepObfuscation(F, M, Pool, Cfg.maxGepSites, funcRng);
        Stats.gepsObfuscated += Geps;
        if (Geps > 0) Entry.Modified = true;
      }

      if (Active.cmp && Cfg.maxCmpSites > 0) {
        unsigned Cmps =
            runCompareObfuscation(F, M, Pool, Entry.AllowPoolKeys, Cfg.maxCmpSites, funcRng);
        Stats.cmpsObfuscated += Cmps;
        if (Cmps > 0) Entry.Modified = true;
      }

      if (Active.constBlind && Cfg.maxConstSites > 0) {
        unsigned Blinded = runConstantBlinding(F, M, Pool, Cfg.maxConstSites, funcRng);
        Stats.constantsBlinded += Blinded;
        if (Blinded > 0) Entry.Modified = true;
      }

      if (Active.mba && Cfg.mbaDensity > 0) {
        unsigned MbaDens = Entry.IsVmInterp ? std::min(Cfg.mbaDensity, 55u) : Cfg.mbaDensity;
        unsigned MbaDep = Entry.IsVmInterp ? 1u : Cfg.mbaDepth;
        unsigned Subs =
            runMbaSubstitution(F, M, MbaDens, MbaDep, funcRng, &Pool, Entry.AllowPoolKeys);
        Stats.mbaSubstitutions += Subs;
        if (Subs > 0) Entry.Modified = true;
      }

      unsigned NoMbaMdKind = M.getContext().getMDKindID("kw.nomba");
      for (BasicBlock &BB : F) {
        for (Instruction &I : BB) {
          if (I.getMetadata(UserMdKind)) {
            I.setMetadata(UserMdKind, nullptr);
          }
          if (I.getMetadata(NoMbaMdKind)) {
            I.setMetadata(NoMbaMdKind, nullptr);
          }
        }
      }

      countIrSize(F, Stats.blocksAfter, Stats.instsAfter);

      if (Entry.Modified) {
        F.addFnAttr("kiwi.obfuscated");
        ++Stats.functionsObfuscated;
        Modified = true;
      }
    }

    if (Pool.PoolGV) {
      if (!Pool.Used) {
        if (Pool.InitFn && Pool.InitFn->use_empty()) {
          Pool.InitFn->eraseFromParent();
          Pool.InitFn = nullptr;
        }
        if (Pool.PoolGV && Pool.PoolGV->use_empty()) {
          Pool.PoolGV->eraseFromParent();
          Pool.PoolGV = nullptr;
        }
        if (Pool.OnceGV && Pool.OnceGV->use_empty()) {
          Pool.OnceGV->eraseFromParent();
          Pool.OnceGV = nullptr;
        }
        if (Pool.SeedTableGV && Pool.SeedTableGV->use_empty()) {
          Pool.SeedTableGV->eraseFromParent();
          Pool.SeedTableGV = nullptr;
        }
        if (Pool.SBoxS0GV && Pool.SBoxS0GV->use_empty()) {
          Pool.SBoxS0GV->eraseFromParent();
          Pool.SBoxS0GV = nullptr;
        }
        if (Pool.SBoxS1GV && Pool.SBoxS1GV->use_empty()) {
          Pool.SBoxS1GV->eraseFromParent();
          Pool.SBoxS1GV = nullptr;
        }
      } else {
        if (Pool.InitFn && !OverrideMask.has_value()) {
          Function &KdfFn = *Pool.InitFn;
          std::mt19937_64 kdfRng(splitmix64(Cfg.seed ^ 0x4B44465F4F4246ULL));
          bool KdfPrep = false;
          if (prepareAndValidateForCFG(KdfFn, KdfPrep)) {
            if (Cfg.passes.split) {
              Stats.blocksSplit += runBasicBlockSplitting(KdfFn, 2, kdfRng);
            }
            if (Cfg.passes.bcf) {
              Stats.bcfBlocksAdded +=
                  runBogusControlFlow(KdfFn, M, Pool, false, std::min(Cfg.bcfProb, 45u), 0, 0,
                                      kdfRng);
            }
            if (Cfg.passes.cff) {
              if (runControlFlowFlattening(KdfFn, M, Pool, false,
                                           std::min(Cfg.cffDecoyStates, 2u), kdfRng)) {
                ++Stats.functionsFlattened;
              }
            }
          }
          if (Cfg.passes.cmp && Cfg.maxCmpSites > 0) {
            Stats.cmpsObfuscated += runCompareObfuscation(KdfFn, M, Pool, false, 32, kdfRng);
          }
          if (Cfg.passes.mba && Cfg.mbaDensity > 0) {
            Stats.mbaSubstitutions +=
                runMbaSubstitution(KdfFn, M, std::min(Cfg.mbaDensity, 60u), 1, kdfRng, &Pool,
                                   false);
          }
          KdfFn.addFnAttr("kiwi.obfuscated");
        } else if (Pool.InitFn) {
          Pool.InitFn->addFnAttr("kiwi.obfuscated");
        }

        if (Cfg.lazyInit) {
          SmallPtrSet<Function *, 32> Readers;
          collectKeyPoolReaderFunctions(Pool, Readers);
          if (Readers.empty()) {
            attachCtorPoolInit(M, Pool);
          } else {
            for (Function &Fn : M) {
              if (Readers.count(&Fn)) {
                injectLazyPoolInit(Fn, Pool);
              }
            }
          }
        } else {
          attachCtorPoolInit(M, Pool);
        }
        Modified = true;
      }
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
  if (Name == "kiwi-data") {
    MPM.addPass(KiwiLlvmModulePass(parsePassList("data")));
    return true;
  }
  if (Name == "kiwi-merge") {
    MPM.addPass(KiwiLlvmModulePass(parsePassList("merge")));
    return true;
  }
  if (Name == "kiwi-vm") {
    MPM.addPass(KiwiLlvmModulePass(parsePassList("vm")));
    return true;
  }
  if (Name == "kiwi-antidecomp") {
    MPM.addPass(KiwiLlvmModulePass(parsePassList("antidecomp")));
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

            PB.registerPipelineStartEPCallback(
                [](ModulePassManager &MPM, OptimizationLevel Level) {
                  bool IsO0 = (Level == OptimizationLevel::O0);
                  if (IsO0 && shouldSkipO0()) return;
                  MPM.addPass(KiwiAntiInlinePass());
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
