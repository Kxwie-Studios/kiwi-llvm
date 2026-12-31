#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/ADT/SmallVector.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/Support/Alignment.h"

#include <algorithm>
#include <cstdint>
#include <vector>

using namespace llvm;

namespace kiwi_llvm {

namespace {

static Function *getOrCreateFrameSink(Module &M, std::mt19937_64 &rng) {
  for (Function &Fn : M) {
    if (Fn.getName().starts_with("__kiwi_frame_sink_")) {
      return &Fn;
    }
  }
  LLVMContext &Ctx = M.getContext();
  FunctionType *FTy = FunctionType::get(Type::getVoidTy(Ctx), {PointerType::getUnqual(Ctx)}, false);
  Function *Sink = Function::Create(FTy, GlobalValue::InternalLinkage,
                                    "__kiwi_frame_sink_" + toHex64(nextRand(rng)).substr(0, 8), &M);
  Sink->addFnAttr(Attribute::NoInline);
  Sink->addFnAttr("kiwi.obfuscated");
  BasicBlock *BB = BasicBlock::Create(Ctx, "entry", Sink);
  IRBuilder<> B(BB);
  (void)insertOpaqueBarrier(B, M, Sink->getArg(0), "kw.fsink");
  B.CreateRetVoid();
  return Sink;
}

static unsigned packStackFrame(Function &F, Module &M, RuntimeKeyPool &Pool, bool AllowPoolKeys,
                               std::mt19937_64 &rng) {
  if (F.isPresplitCoroutine() || F.hasFnAttribute(Attribute::Naked)) return 0;

  for (BasicBlock &BB : F) {
    if (BB.isEHPad() || BB.hasAddressTaken()) return 0;
    const Instruction *Term = BB.getTerminator();
    if (!Term || isa<IndirectBrInst>(Term) || isa<InvokeInst>(Term) || isa<CallBrInst>(Term)) {
      return 0;
    }
    for (Instruction &I : BB) {
      if (auto *CB = dyn_cast<CallBase>(&I)) {
        if (CB->hasFnAttr(Attribute::ReturnsTwice)) return 0;
      }
    }
  }

  BasicBlock &Entry = F.getEntryBlock();
  const DataLayout &DL = M.getDataLayout();

  struct PackSlot {
    AllocaInst *AI;
    uint64_t Size;
    uint64_t AlignVal;
    uint64_t Offset;
  };

  std::vector<PackSlot> Slots;
  for (Instruction &I : Entry) {
    auto *AI = dyn_cast<AllocaInst>(&I);
    if (!AI || !AI->isStaticAlloca() || AI->isArrayAllocation()) continue;
    if (AI->isUsedWithInAlloca() || AI->isSwiftError() || AI->getAddressSpace() != 0) continue;
    if (AI->getName().starts_with("kw.")) continue;
    Type *AllocTy = AI->getAllocatedType();
    if (!AllocTy->isSized()) continue;
    uint64_t Sz = 0;
    if (!extractFixedSizeVal(DL.getTypeAllocSize(AllocTy), Sz) || Sz == 0 || Sz > 64) continue;
    uint64_t Al = std::max<uint64_t>(AI->getAlign().value(), DL.getABITypeAlign(AllocTy).value());
    if (Al > 16) continue;
    if (AI->use_empty()) continue;
    Slots.push_back({AI, Sz, Al, 0});
  }

  if (Slots.empty()) return 0;

  struct FrameItem {
    int slotIdx;
    uint64_t size;
    uint64_t alignVal;
    uint64_t offset;
  };

  std::vector<FrameItem> Items;
  for (size_t i = 0; i < Slots.size(); ++i) {
    Items.push_back({static_cast<int>(i), Slots[i].Size, Slots[i].AlignVal, 0});
  }
  unsigned NumDecoys = 2u + static_cast<unsigned>(nextRand(rng) % 2u);
  for (unsigned d = 0; d < NumDecoys; ++d) {
    Items.push_back({-1, 8, 8, 0});
  }

  for (size_t i = Items.size() - 1; i > 0; --i) {
    size_t j = static_cast<size_t>(nextRand(rng) % (i + 1));
    std::swap(Items[i], Items[j]);
  }

  uint64_t Cursor = 0;
  for (FrameItem &It : Items) {
    uint64_t A = std::max<uint64_t>(1, It.alignVal);
    Cursor = (Cursor + A - 1) & ~(A - 1);
    It.offset = Cursor;
    if (It.slotIdx >= 0) {
      Slots[static_cast<size_t>(It.slotIdx)].Offset = Cursor;
    }
    Cursor += It.size;
  }
  uint64_t TotalBytes = (Cursor + 15ULL) & ~15ULL;

  LLVMContext &Ctx = M.getContext();
  Type *I8 = Type::getInt8Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);
  ArrayType *FrameTy = ArrayType::get(I8, TotalBytes);

  IRBuilder<> EntryTop(&Entry, Entry.getFirstInsertionPt());
  AllocaInst *Frame = EntryTop.CreateAlloca(FrameTy, nullptr, "kw.ad.frame");
  Frame->setAlignment(Align(16));

  std::vector<AllocaInst *> EntryStaticAllocas;
  for (Instruction &I : Entry) {
    if (auto *AI = dyn_cast<AllocaInst>(&I)) {
      if (AI->isStaticAlloca()) {
        EntryStaticAllocas.push_back(AI);
      }
    }
  }
  for (AllocaInst *AI : EntryStaticAllocas) {
    if (AI != &*Entry.getFirstInsertionPt()) {
      AI->moveBefore(Entry, Entry.getFirstInsertionPt());
    }
  }

  Instruction *FirstNonAlloca = nullptr;
  for (Instruction &I : Entry) {
    if (!isa<AllocaInst>(&I) && !isa<PHINode>(&I)) {
      FirstNonAlloca = &I;
      break;
    }
  }
  if (!FirstNonAlloca) return 0;

  BasicBlock *ContBB = Entry.splitBasicBlock(FirstNonAlloca, "kw.ad.cont");
  BasicBlock *DeadSinkBB = BasicBlock::Create(Ctx, "kw.ad.dead", &F, ContBB);
  Entry.getTerminator()->eraseFromParent();

  {
    IRBuilder<> EB(&Entry);
    Value *AlwaysTrue = emitBijectionOpaqueTrue(EB, M, F, nullptr, nullptr, &Pool, AllowPoolKeys,
                                                rng);
    EB.CreateCondBr(AlwaysTrue, ContBB, DeadSinkBB);
  }
  {
    IRBuilder<> DB(DeadSinkBB);
    Function *SinkFn = getOrCreateFrameSink(M, rng);
    DB.CreateCall(SinkFn, {Frame});
    DB.CreateBr(ContBB);
  }

  auto makeBlindedFramePtr = [&](IRBuilder<> &B, uint64_t ByteOff) -> Value * {
    Value *OffVal = nullptr;
    if (AllowPoolKeys) {
      unsigned PoolSlot = static_cast<unsigned>(nextRand(rng) % RuntimeKeyPool::kNumSlots);
      uint64_t PoolVal = Pool.Values[PoolSlot];
      Value *K64 = loadKeyPoolSlot(B, M, Pool, PoolSlot, "kw.ad.kp");
      OffVal = B.CreateXor(K64, ConstantInt::get(I64, ByteOff ^ PoolVal), "kw.ad.off");
    } else {
      OffVal = insertOpaqueBarrier(B, M, ConstantInt::get(I64, ByteOff), "kw.ad.off");
    }
    return B.CreateInBoundsGEP(I8, Frame, OffVal, "kw.ad.ptr");
  };

  Instruction *ContFirst = getFirstNonPHIOrDbgOrLifetimeInst(ContBB);
  if (!ContFirst) ContFirst = ContBB->getTerminator();

  for (const PackSlot &Slot : Slots) {
    SmallVector<Instruction *, 8> LifetimeToDrop;
    SmallVector<Instruction *, 16> DirectMemUsers;
    for (User *U : Slot.AI->users()) {
      if (auto *II = dyn_cast<IntrinsicInst>(U)) {
        if (II->isLifetimeStartOrEnd()) {
          LifetimeToDrop.push_back(II);
          continue;
        }
      }
      if (auto *LI = dyn_cast<LoadInst>(U)) {
        if (LI->getPointerOperand() == Slot.AI && DirectMemUsers.size() < 12) {
          DirectMemUsers.push_back(LI);
        }
      } else if (auto *SI = dyn_cast<StoreInst>(U)) {
        if (SI->getPointerOperand() == Slot.AI && DirectMemUsers.size() < 12) {
          DirectMemUsers.push_back(SI);
        }
      }
    }
    for (Instruction *LTI : LifetimeToDrop) {
      LTI->eraseFromParent();
    }

    for (Instruction *MemI : DirectMemUsers) {
      IRBuilder<> MB(MemI);
      Value *SitePtr = makeBlindedFramePtr(MB, Slot.Offset);
      if (auto *LI = dyn_cast<LoadInst>(MemI)) {
        LI->setOperand(0, SitePtr);
      } else if (auto *SI = dyn_cast<StoreInst>(MemI)) {
        SI->setOperand(1, SitePtr);
      }
    }

    if (!Slot.AI->use_empty()) {
      IRBuilder<> CB(ContFirst);
      Value *BasePtr = makeBlindedFramePtr(CB, Slot.Offset);
      Slot.AI->replaceAllUsesWith(BasePtr);
    }
    Slot.AI->eraseFromParent();
  }

  return static_cast<unsigned>(Slots.size());
}

static Value *emitBrokenRotate(IRBuilder<> &B, Module &M, Value *X, Value *ShiftAmt, bool IsLeft,
                               RuntimeKeyPool &Pool, bool AllowPoolKeys, std::mt19937_64 &rng) {
  Type *Ty = X->getType();
  unsigned Bits = Ty->getIntegerBitWidth();
  Value *XBar = insertOpaqueBarrier(B, M, X, "kw.rot.x");

  if (auto *CI = dyn_cast<ConstantInt>(ShiftAmt)) {
    unsigned N = static_cast<unsigned>(CI->getZExtValue()) & (Bits - 1u);
    if (N == 0) return X;
    unsigned Comp = Bits - N;

    Value *PartA = nullptr;
    if (N >= 2) {
      unsigned K1 = 1u + static_cast<unsigned>(nextRand(rng) % (N - 1u));
      unsigned K2 = N - K1;
      Value *Step1 = IsLeft ? B.CreateShl(XBar, ConstantInt::get(Ty, K1), "kw.rot.s1")
                            : B.CreateLShr(XBar, ConstantInt::get(Ty, K1), "kw.rot.s1");
      Step1 = insertOpaqueBarrier(B, M, Step1, "kw.rot.b1");
      PartA = IsLeft ? B.CreateShl(Step1, ConstantInt::get(Ty, K2), "kw.rot.s2")
                     : B.CreateLShr(Step1, ConstantInt::get(Ty, K2), "kw.rot.s2");
    } else {
      PartA = IsLeft ? B.CreateShl(XBar, ConstantInt::get(Ty, N), "kw.rot.sa")
                     : B.CreateLShr(XBar, ConstantInt::get(Ty, N), "kw.rot.sa");
    }
    PartA = insertOpaqueBarrier(B, M, PartA, "kw.rot.pa");

    Value *CompAmt = ConstantInt::get(Ty, Comp);
    if (AllowPoolKeys) {
      unsigned PoolSlot = static_cast<unsigned>(nextRand(rng) % RuntimeKeyPool::kNumSlots);
      uint64_t Mask = (Bits == 64) ? ~0ULL : ((1ULL << Bits) - 1ULL);
      uint64_t PoolVal = Pool.Values[PoolSlot] & Mask;
      Value *K64 = loadKeyPoolSlot(B, M, Pool, PoolSlot, "kw.rot.kp");
      Value *KT = (Bits == 64) ? K64 : B.CreateTrunc(K64, Ty, "kw.rot.kt");
      CompAmt = B.CreateXor(KT, ConstantInt::get(Ty, Comp ^ PoolVal), "kw.rot.ca");
    }
    Value *PartB = IsLeft ? B.CreateLShr(XBar, CompAmt, "kw.rot.sb")
                          : B.CreateShl(XBar, CompAmt, "kw.rot.sb");
    PartB = insertOpaqueBarrier(B, M, PartB, "kw.rot.pb");

    if ((nextRand(rng) & 1ULL) == 0) {
      return B.CreateAdd(PartA, PartB, "kw.rot.res");
    }
    return B.CreateXor(PartA, PartB, "kw.rot.res");
  }

  Value *MaskC = ConstantInt::get(Ty, Bits - 1u);
  Value *SL = B.CreateAnd(ShiftAmt, MaskC, "kw.rot.sl");
  Value *SR = B.CreateAnd(B.CreateSub(ConstantInt::get(Ty, Bits), SL, "kw.rot.sub"), MaskC,
                          "kw.rot.sr");
  Value *PartA = IsLeft ? B.CreateShl(XBar, SL, "kw.rot.da") : B.CreateLShr(XBar, SL, "kw.rot.da");
  Value *PartB = IsLeft ? B.CreateLShr(XBar, SR, "kw.rot.db") : B.CreateShl(XBar, SR, "kw.rot.db");
  PartA = insertOpaqueBarrier(B, M, PartA, "kw.rot.ba");
  PartB = insertOpaqueBarrier(B, M, PartB, "kw.rot.bb");
  return B.CreateOr(PartA, PartB, "kw.rot.res");
}

static unsigned breakRotateIdioms(Function &F, Module &M, RuntimeKeyPool &Pool, bool AllowPoolKeys,
                                  std::mt19937_64 &rng) {
  unsigned Broken = 0;

  std::vector<IntrinsicInst *> FunnelShifts;
  std::vector<BinaryOperator *> ManualRotates;

  for (BasicBlock &BB : F) {
    for (Instruction &I : BB) {
      if (auto *II = dyn_cast<IntrinsicInst>(&I)) {
        auto ID = II->getIntrinsicID();
        if (ID == Intrinsic::fshl || ID == Intrinsic::fshr) {
          Type *Ty = II->getType();
          if (Ty->isIntegerTy() && (Ty->isIntegerTy(32) || Ty->isIntegerTy(64)) &&
              II->getArgOperand(0) == II->getArgOperand(1)) {
            FunnelShifts.push_back(II);
          }
        }
      } else if (auto *BO = dyn_cast<BinaryOperator>(&I)) {
        if (BO->getName().starts_with("kw.")) continue;
        if (BO->getOpcode() != Instruction::Or && BO->getOpcode() != Instruction::Xor &&
            BO->getOpcode() != Instruction::Add) {
          continue;
        }
        Type *Ty = BO->getType();
        if (!Ty->isIntegerTy(32) && !Ty->isIntegerTy(64)) continue;
        auto *L = dyn_cast<BinaryOperator>(BO->getOperand(0));
        auto *R = dyn_cast<BinaryOperator>(BO->getOperand(1));
        if (!L || !R) continue;
        bool MatchLR =
            (L->getOpcode() == Instruction::Shl && R->getOpcode() == Instruction::LShr) ||
            (L->getOpcode() == Instruction::LShr && R->getOpcode() == Instruction::Shl);
        if (!MatchLR || L->getOperand(0) != R->getOperand(0)) continue;
        auto *CL = dyn_cast<ConstantInt>(L->getOperand(1));
        auto *CR = dyn_cast<ConstantInt>(R->getOperand(1));
        if (CL && CR && (CL->getZExtValue() + CR->getZExtValue() == Ty->getIntegerBitWidth())) {
          ManualRotates.push_back(BO);
        }
      }
    }
  }

  for (IntrinsicInst *II : FunnelShifts) {
    IRBuilder<> B(II);
    bool IsLeft = (II->getIntrinsicID() == Intrinsic::fshl);
    Value *Rep = emitBrokenRotate(B, M, II->getArgOperand(0), II->getArgOperand(2), IsLeft, Pool,
                                  AllowPoolKeys, rng);
    II->replaceAllUsesWith(Rep);
    II->eraseFromParent();
    ++Broken;
  }

  for (BinaryOperator *BO : ManualRotates) {
    auto *L = cast<BinaryOperator>(BO->getOperand(0));
    auto *R = cast<BinaryOperator>(BO->getOperand(1));
    bool LeftIsShl = (L->getOpcode() == Instruction::Shl);
    Value *Src = L->getOperand(0);
    Value *Amt = LeftIsShl ? L->getOperand(1) : R->getOperand(1);
    IRBuilder<> B(BO);
    Value *Rep = emitBrokenRotate(B, M, Src, Amt, true, Pool, AllowPoolKeys, rng);
    BO->replaceAllUsesWith(Rep);
    BO->eraseFromParent();
    if (L->use_empty()) L->eraseFromParent();
    if (R->use_empty()) R->eraseFromParent();
    ++Broken;
  }

  return Broken;
}

}

unsigned runAntiDecompiler(Function &F, Module &M, RuntimeKeyPool &Pool, bool AllowPoolKeys,
                           std::mt19937_64 &rng) {
  unsigned Changes = 0;
  Changes += packStackFrame(F, M, Pool, AllowPoolKeys, rng);
  Changes += breakRotateIdioms(F, M, Pool, AllowPoolKeys, rng);
  return Changes;
}

}
