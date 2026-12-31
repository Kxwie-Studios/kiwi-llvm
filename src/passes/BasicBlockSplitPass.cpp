#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/IR/BasicBlock.h"
#include "llvm/IR/Instructions.h"

#include <algorithm>
#include <vector>

using namespace llvm;

namespace kiwi_llvm {

unsigned runBasicBlockSplitting(Function &F, unsigned maxSplits, std::mt19937_64 &rng) {
  if (maxSplits == 0) return 0;

  std::vector<BasicBlock *> InitialBlocks;
  for (BasicBlock &BB : F) {
    if (!BB.isEHPad() && !BB.hasAddressTaken()) {
      InitialBlocks.push_back(&BB);
    }
  }

  unsigned TotalSplits = 0;

  for (BasicBlock *BB : InitialBlocks) {
    std::vector<Instruction *> Candidates;
    for (Instruction &I : *BB) {
      if (I.isTerminator()) break;
      if (isa<PHINode>(&I) || isa<AllocaInst>(&I)) continue;
      if (I.isDebugOrPseudoInst() || I.isLifetimeStartOrEnd()) continue;
      Candidates.push_back(&I);
    }

    if (Candidates.size() < 2) continue;

    unsigned Allowed = static_cast<unsigned>(Candidates.size() - 1);
    unsigned NumSplits = std::min(maxSplits, Allowed);
    if (NumSplits == 0) continue;

    std::vector<size_t> SplitIndices;
    SplitIndices.reserve(NumSplits);
    size_t Stride = Candidates.size() / (NumSplits + 1);
    if (Stride < 1) Stride = 1;

    size_t Cursor = Stride;
    for (unsigned s = 0; s < NumSplits && Cursor < Candidates.size(); ++s) {
      size_t Jitter = (Stride > 2) ? static_cast<size_t>(nextRand(rng) % (Stride - 1)) : 0;
      size_t Idx = std::min(Cursor + Jitter, Candidates.size() - 1);
      if (Idx == 0) Idx = 1;
      if (Idx >= Candidates.size()) break;
      if (SplitIndices.empty() || Idx > SplitIndices.back()) {
        SplitIndices.push_back(Idx);
      }
      Cursor = Idx + Stride;
    }

    for (auto It = SplitIndices.rbegin(); It != SplitIndices.rend(); ++It) {
      Instruction *SplitInst = Candidates[*It];
      if (SplitInst->getParent() == BB && SplitInst != BB->getTerminator()) {
        BB->splitBasicBlock(SplitInst, "kw.split");
        ++TotalSplits;
      }
    }
  }

  return TotalSplits;
}

}
