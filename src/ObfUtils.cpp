#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DerivedTypes.h"
#include "llvm/IR/InlineAsm.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/Support/Alignment.h"
#include "llvm/Transforms/Utils/BasicBlockUtils.h"
#include "llvm/Transforms/Utils/ModuleUtils.h"
#if LLVM_VERSION_MAJOR >= 17
#include "llvm/TargetParser/Triple.h"
#else
#include "llvm/ADT/Triple.h"
#endif

#include <algorithm>
#include <cstdio>
#include <vector>

using namespace llvm;

namespace kiwi_llvm {

uint64_t nextRand(std::mt19937_64 &rng) { return rng(); }

uint64_t splitmix64(uint64_t x) {
  x += 0x9E3779B97F4A7C15ULL;
  x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL;
  x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL;
  x ^= (x >> 31);
  return x ? x : 0x9E3779B97F4A7C15ULL;
}

uint64_t fnv1a64(StringRef S) {
  uint64_t h = 0xCBF29CE484222325ULL;
  for (unsigned char c : S) {
    h ^= static_cast<uint64_t>(c);
    h *= 0x100000001B3ULL;
  }
  return h;
}

uint64_t modInv64(uint64_t oddVal) {
  uint64_t inv = 1;
  for (int i = 0; i < 6; ++i) {
    inv *= 2ULL - oddVal * inv;
  }
  return inv;
}

uint64_t gcd64(uint64_t a, uint64_t b) {
  while (b != 0) {
    uint64_t t = a % b;
    a = b;
    b = t;
  }
  return a;
}

uint64_t pickCoprime(uint64_t modN, std::mt19937_64 &rng) {
  if (modN <= 1) return 1;
  for (unsigned attempt = 0; attempt < 64; ++attempt) {
    uint64_t cand = (nextRand(rng) % (modN - 1)) + 1;
    if (gcd64(cand, modN) == 1) {
      if (modN > 2 && cand == 1) continue;
      return cand;
    }
  }
  for (uint64_t cand = modN - 1; cand >= 1; --cand) {
    if (gcd64(cand, modN) == 1) return cand;
  }
  return 1;
}

std::string toHex64(uint64_t v) {
  char buf[17];
  std::snprintf(buf, sizeof(buf), "%016llx", static_cast<unsigned long long>(v));
  return std::string(buf);
}

StringRef moduleBasename(const Module &M) {
  StringRef Src = M.getSourceFileName();
  if (Src.empty()) {
    Src = M.getModuleIdentifier();
  }
  size_t Pos = Src.find_last_of("/\\");
  if (Pos != StringRef::npos && Pos + 1 < Src.size()) {
    return Src.substr(Pos + 1);
  }
  return Src;
}

bool supportsRegAsmBarrier(const Module &M) {
  Triple TT(M.getTargetTriple());
  return TT.getArch() == Triple::x86_64 || TT.isAArch64() || TT.isRISCV64();
}

bool supportsBlockAddressTable(const Module &M, const Function &F) {
  Triple TT(M.getTargetTriple());
  if (TT.isWasm() || TT.isBPF() || TT.isNVPTX() || TT.isAMDGPU()) return false;
  if (F.hasComdat() || !F.hasExactDefinition()) return false;
  return true;
}

static bool isLegalSimdIntVector(FixedVectorType *FVTy, unsigned &TotalBitsOut) {
  if (!FVTy || !FVTy->getElementType()->isIntegerTy()) return false;
  unsigned ElemBits = FVTy->getElementType()->getIntegerBitWidth();
  if (ElemBits != 8 && ElemBits != 16 && ElemBits != 32 && ElemBits != 64) {
    return false;
  }
  TotalBitsOut = FVTy->getNumElements() * ElemBits;
  return TotalBitsOut == 64 || TotalBitsOut == 128;
}

static const char *asmConstraintForType(const Module &M, Type *Ty) {
  if (!Ty) return nullptr;
  Triple TT(M.getTargetTriple());
  bool IsX64 = TT.getArch() == Triple::x86_64;
  bool IsArm64 = TT.isAArch64();
  bool IsRiscv64 = TT.isRISCV64();
  if (!IsX64 && !IsArm64 && !IsRiscv64) {
    return nullptr;
  }
  if (Ty->isPointerTy()) {
    return "=r,0";
  }
  if (Ty->isIntegerTy()) {
    unsigned Bits = Ty->getIntegerBitWidth();
    unsigned PtrBits = M.getDataLayout().getPointerSizeInBits(0);
    if (PtrBits == 0) PtrBits = 64;
    return (Bits >= 8 && Bits <= PtrBits) ? "=r,0" : nullptr;
  }
  if (auto *FVTy = dyn_cast<FixedVectorType>(Ty)) {
    unsigned TotalBits = 0;
    if (isLegalSimdIntVector(FVTy, TotalBits)) {
      if (IsX64) return (TotalBits == 128) ? "=x,0" : nullptr;
      if (IsArm64) return "=w,0";
    }
  }
  return nullptr;
}

bool supportsRegAsmBarrierForType(const Module &M, Type *Ty) {
  if (asmConstraintForType(M, Ty) != nullptr) return true;
  Triple TT(M.getTargetTriple());
  if (TT.getArch() == Triple::x86_64) {
    if (auto *FVTy = dyn_cast_or_null<FixedVectorType>(Ty)) {
      unsigned TotalBits = 0;
      return isLegalSimdIntVector(FVTy, TotalBits) && TotalBits == 64;
    }
  }
  return false;
}

Value *insertOpaqueBarrier(IRBuilder<> &B, Module &M, Value *V, const Twine &Name) {
  Type *Ty = V->getType();
  Triple TT(M.getTargetTriple());
  if (TT.getArch() == Triple::x86_64) {
    if (auto *FVTy = dyn_cast<FixedVectorType>(Ty)) {
      unsigned TotalBits = 0;
      if (isLegalSimdIntVector(FVTy, TotalBits) && TotalBits == 64) {
        Type *I64 = Type::getInt64Ty(M.getContext());
        Value *AsInt = B.CreateBitCast(V, I64, Name + ".i64");
        FunctionType *AsmTy = FunctionType::get(I64, {I64}, false);
        InlineAsm *IA = InlineAsm::get(AsmTy, "", "=r,0", true);
        Value *Bar = B.CreateCall(AsmTy, IA, {AsInt}, Name + ".bar");
        return B.CreateBitCast(Bar, Ty, Name);
      }
      if (BasicBlock *BB = B.GetInsertBlock()) {
        if (Function *Fn = BB->getParent()) {
          if (Fn->hasFnAttribute("target-features")) {
            StringRef Feats = Fn->getFnAttribute("target-features").getValueAsString();
            if (Feats.contains("-sse2") || Feats.contains("-sse,") || Feats.ends_with("-sse")) {
              return V;
            }
          }
        }
      }
    }
  }
  const char *Constraint = asmConstraintForType(M, Ty);
  if (!Constraint) {
    return V;
  }
  FunctionType *AsmTy = FunctionType::get(Ty, {Ty}, false);
  InlineAsm *IA = InlineAsm::get(AsmTy, "", Constraint, true);
  return B.CreateCall(AsmTy, IA, {V}, Name);
}

static uint64_t rotl64Host(uint64_t v, unsigned r) {
  r &= 63u;
  return r ? ((v << r) | (v >> (64u - r))) : v;
}

Value *createRotl32(IRBuilder<> &B, Value *V, unsigned Shift) {
  Shift &= 31u;
  if (Shift == 0) return V;
  Type *I32 = V->getType();
  Value *L = B.CreateShl(V, ConstantInt::get(I32, Shift), "kw.rl.l");
  Value *R = B.CreateLShr(V, ConstantInt::get(I32, 32u - Shift), "kw.rl.r");
  return B.CreateOr(L, R, "kw.rl.o");
}

Value *createRotl64(IRBuilder<> &B, Value *V, unsigned Shift) {
  Shift &= 63u;
  if (Shift == 0) return V;
  Type *I64 = V->getType();
  Value *L = B.CreateShl(V, ConstantInt::get(I64, Shift), "kw.rl64.l");
  Value *R = B.CreateLShr(V, ConstantInt::get(I64, 64u - Shift), "kw.rl64.r");
  return B.CreateOr(L, R, "kw.rl64.o");
}

Value *createRotr64(IRBuilder<> &B, Value *V, unsigned Shift) {
  Shift &= 63u;
  if (Shift == 0) return V;
  Type *I64 = V->getType();
  Value *R = B.CreateLShr(V, ConstantInt::get(I64, Shift), "kw.rr64.r");
  Value *L = B.CreateShl(V, ConstantInt::get(I64, 64u - Shift), "kw.rr64.l");
  return B.CreateOr(R, L, "kw.rr64.o");
}

void ensureRuntimeKeyPool(Module &M, RuntimeKeyPool &Pool, std::mt19937_64 &rng) {
  if (Pool.PoolGV) return;

  LLVMContext &Ctx = M.getContext();
  Type *VoidTy = Type::getVoidTy(Ctx);
  Type *I8 = Type::getInt8Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);
  ArrayType *PoolArrTy = ArrayType::get(I64, RuntimeKeyPool::kNumSlots);
  ArrayType *SeedArrTy = ArrayType::get(I64, 32);

  std::string Suffix = toHex64(nextRand(rng));
  while (M.getNamedGlobal("kw.key.pool." + Suffix)) {
    Suffix = toHex64(nextRand(rng));
  }

  std::array<uint64_t, 32> Seeds{};
  std::vector<Constant *> SeedElems;
  SeedElems.reserve(32);
  for (unsigned i = 0; i < 32; ++i) {
    Seeds[i] = nextRand(rng) | 1ULL;
    SeedElems.push_back(ConstantInt::get(I64, Seeds[i]));
  }

  Pool.SeedTableGV = new GlobalVariable(M, SeedArrTy, true, GlobalValue::InternalLinkage,
                                        ConstantArray::get(SeedArrTy, SeedElems),
                                        "kw.kdf.seeds." + Suffix);
  Pool.SeedTableGV->setAlignment(Align(16));

  std::vector<Constant *> DummyElems;
  DummyElems.reserve(RuntimeKeyPool::kNumSlots);
  for (unsigned i = 0; i < RuntimeKeyPool::kNumSlots; ++i) {
    DummyElems.push_back(ConstantInt::get(I64, nextRand(rng) | 1ULL));
  }

  Pool.PoolGV = new GlobalVariable(M, PoolArrTy, false, GlobalValue::InternalLinkage,
                                   ConstantArray::get(PoolArrTy, DummyElems),
                                   "kw.key.pool." + Suffix);
  Pool.PoolGV->setAlignment(Align(16));

  Pool.OnceGV = new GlobalVariable(M, I8, false, GlobalValue::InternalLinkage,
                                   ConstantInt::get(I8, 0), "kw.key.once." + Suffix);
  Pool.OnceGV->setAlignment(Align(1));

  for (unsigned i = 0; i < 256; ++i) {
    Pool.SBoxVals[i] = static_cast<uint8_t>(i);
  }
  for (unsigned i = 255; i > 0; --i) {
    unsigned j = static_cast<unsigned>(nextRand(rng) % (i + 1u));
    std::swap(Pool.SBoxVals[i], Pool.SBoxVals[j]);
  }
  std::array<uint8_t, 256> SBoxShare0{};
  std::array<uint8_t, 256> SBoxShare1{};
  for (unsigned i = 0; i < 256; ++i) {
    uint8_t m = static_cast<uint8_t>(nextRand(rng) & 0xFFu);
    SBoxShare0[i] = m;
    SBoxShare1[i] = Pool.SBoxVals[i] ^ m;
  }
  ArrayType *SBoxArrTy = ArrayType::get(I8, 256);
  Pool.SBoxS0GV = new GlobalVariable(M, SBoxArrTy, true, GlobalValue::InternalLinkage,
                                     ConstantDataArray::get(Ctx, ArrayRef<uint8_t>(SBoxShare0)),
                                     "kw.sbox.s0." + Suffix);
  Pool.SBoxS0GV->setAlignment(Align(16));
  Pool.SBoxS1GV = new GlobalVariable(M, SBoxArrTy, true, GlobalValue::InternalLinkage,
                                     ConstantDataArray::get(Ctx, ArrayRef<uint8_t>(SBoxShare1)),
                                     "kw.sbox.s1." + Suffix);
  Pool.SBoxS1GV->setAlignment(Align(16));

  const uint64_t MixMul = nextRand(rng) | 1ULL;
  const uint64_t AddConst = nextRand(rng) | 1ULL;
  const uint64_t RoundMul = nextRand(rng) | 1ULL;
  const unsigned RotA = 7u + static_cast<unsigned>(nextRand(rng) % 23u);
  const unsigned RotB = 31u + static_cast<unsigned>(nextRand(rng) % 25u);
  const unsigned ShiftC = 17u + static_cast<unsigned>(nextRand(rng) % 19u);

  std::array<uint64_t, RuntimeKeyPool::kNumSlots> State{};
  for (unsigned i = 0; i < RuntimeKeyPool::kNumSlots; ++i) {
    State[i] = Seeds[i] ^ rotl64Host(Seeds[i + 16], RotA);
  }
  for (unsigned r = 0; r < 24; ++r) {
    for (unsigned i = 0; i < RuntimeKeyPool::kNumSlots; ++i) {
      uint64_t Prev = State[(i + 15u) & 15u];
      uint64_t Next = State[(i + 1u) & 15u];
      uint64_t SW = Seeds[(r * 7u + i) & 31u];
      uint64_t V = State[i] + Prev + SW + AddConst;
      V ^= rotl64Host(V, RotA);
      V *= MixMul;
      V ^= (V >> ShiftC) ^ Next;
      V = rotl64Host(V, RotB) + (static_cast<uint64_t>(r) * RoundMul);
      State[i] = V;
    }
  }
  for (unsigned i = 0; i < RuntimeKeyPool::kNumSlots; ++i) {
    State[i] |= 1ULL;
    Pool.Values[i] = State[i];
  }

  FunctionType *InitFTy = FunctionType::get(VoidTy, false);
  Function *InitFn = Function::Create(InitFTy, GlobalValue::InternalLinkage,
                                      "__kiwi_key_init_" + Suffix, &M);
  InitFn->addFnAttr(Attribute::NoInline);
  InitFn->addFnAttr(Attribute::NoUnwind);
  Pool.InitFn = InitFn;

  BasicBlock *EntryBB = BasicBlock::Create(Ctx, "entry", InitFn);
  BasicBlock *TryLockBB = BasicBlock::Create(Ctx, "trylock", InitFn);
  BasicBlock *InitLoopHdr = BasicBlock::Create(Ctx, "kdf.init.hdr", InitFn);
  BasicBlock *InitLoopBody = BasicBlock::Create(Ctx, "kdf.init.body", InitFn);
  BasicBlock *RoundHdr = BasicBlock::Create(Ctx, "kdf.round.hdr", InitFn);
  BasicBlock *SlotHdr = BasicBlock::Create(Ctx, "kdf.slot.hdr", InitFn);
  BasicBlock *SlotBody = BasicBlock::Create(Ctx, "kdf.slot.body", InitFn);
  BasicBlock *RoundLatch = BasicBlock::Create(Ctx, "kdf.round.latch", InitFn);
  BasicBlock *CommitHdr = BasicBlock::Create(Ctx, "kdf.commit.hdr", InitFn);
  BasicBlock *CommitBody = BasicBlock::Create(Ctx, "kdf.commit.body", InitFn);
  BasicBlock *ReleaseBB = BasicBlock::Create(Ctx, "kdf.release", InitFn);
  Pool.ReleaseBB = ReleaseBB;
  BasicBlock *SpinBB = BasicBlock::Create(Ctx, "spin", InitFn);
  BasicBlock *DoneBB = BasicBlock::Create(Ctx, "done", InitFn);

  Value *Zero64 = ConstantInt::get(I64, 0);

  IRBuilder<> EB(EntryBB);
  AllocaInst *LocalState = EB.CreateAlloca(PoolArrTy, nullptr, "kw.kdf.st");
  LocalState->setAlignment(Align(16));
  LoadInst *InitSt = EB.CreateLoad(I8, Pool.OnceGV, "st");
  InitSt->setAtomic(AtomicOrdering::Acquire);
  InitSt->setAlignment(Align(1));
  EB.CreateCondBr(EB.CreateICmpEQ(InitSt, ConstantInt::get(I8, 2), "is_done"), DoneBB, TryLockBB);

  IRBuilder<> TB(TryLockBB);
  AtomicCmpXchgInst *CX = TB.CreateAtomicCmpXchg(
      Pool.OnceGV, ConstantInt::get(I8, 0), ConstantInt::get(I8, 1), MaybeAlign(1),
      AtomicOrdering::AcquireRelease, AtomicOrdering::Acquire);
  Value *Won = TB.CreateExtractValue(CX, 1, "won");
  TB.CreateCondBr(Won, InitLoopHdr, SpinBB);

  IRBuilder<> IHB(InitLoopHdr);
  PHINode *InitIdx = IHB.CreatePHI(I64, 2, "ii");
  InitIdx->addIncoming(Zero64, TryLockBB);
  IHB.CreateCondBr(IHB.CreateICmpULT(InitIdx, ConstantInt::get(I64, 16), "ic"), InitLoopBody,
                   RoundHdr);

  IRBuilder<> IBB(InitLoopBody);
  Value *S0Ptr = IBB.CreateInBoundsGEP(SeedArrTy, Pool.SeedTableGV, {Zero64, InitIdx}, "s0p");
  LoadInst *S0Raw = IBB.CreateLoad(I64, S0Ptr, true, "s0r");
  Value *S0 = insertOpaqueBarrier(IBB, M, S0Raw, "s0b");
  Value *Idx16 = IBB.CreateAdd(InitIdx, ConstantInt::get(I64, 16), "i16");
  Value *S1Ptr = IBB.CreateInBoundsGEP(SeedArrTy, Pool.SeedTableGV, {Zero64, Idx16}, "s1p");
  LoadInst *S1Raw = IBB.CreateLoad(I64, S1Ptr, true, "s1r");
  Value *InitVal = IBB.CreateXor(S0, createRotl64(IBB, S1Raw, RotA), "iv");
  Value *DstInitPtr = IBB.CreateInBoundsGEP(PoolArrTy, LocalState, {Zero64, InitIdx}, "lip");
  IBB.CreateStore(InitVal, DstInitPtr);
  Value *InitNext = IBB.CreateAdd(InitIdx, ConstantInt::get(I64, 1), "inext");
  InitIdx->addIncoming(InitNext, InitLoopBody);
  IBB.CreateBr(InitLoopHdr);

  IRBuilder<> RHB(RoundHdr);
  PHINode *RoundIdx = RHB.CreatePHI(I64, 2, "r");
  RoundIdx->addIncoming(Zero64, InitLoopHdr);
  RHB.CreateCondBr(RHB.CreateICmpULT(RoundIdx, ConstantInt::get(I64, 24), "rc"), SlotHdr,
                   CommitHdr);

  IRBuilder<> SHB(SlotHdr);
  PHINode *SlotIdx = SHB.CreatePHI(I64, 2, "s");
  SlotIdx->addIncoming(Zero64, RoundHdr);
  SHB.CreateCondBr(SHB.CreateICmpULT(SlotIdx, ConstantInt::get(I64, 16), "sc"), SlotBody,
                   RoundLatch);

  IRBuilder<> SBB(SlotBody);
  Value *PrevIdx = SBB.CreateAnd(SBB.CreateAdd(SlotIdx, ConstantInt::get(I64, 15), "pa"),
                                 ConstantInt::get(I64, 15), "pi");
  Value *NextIdx = SBB.CreateAnd(SBB.CreateAdd(SlotIdx, ConstantInt::get(I64, 1), "na"),
                                 ConstantInt::get(I64, 15), "ni");
  Value *SeedIdx = SBB.CreateAnd(
      SBB.CreateAdd(SBB.CreateMul(RoundIdx, ConstantInt::get(I64, 7), "r7"), SlotIdx, "r7s"),
      ConstantInt::get(I64, 31), "si");

  Value *CurPtr = SBB.CreateInBoundsGEP(PoolArrTy, LocalState, {Zero64, SlotIdx}, "cp");
  Value *PrevPtr = SBB.CreateInBoundsGEP(PoolArrTy, LocalState, {Zero64, PrevIdx}, "pp");
  Value *NextPtr = SBB.CreateInBoundsGEP(PoolArrTy, LocalState, {Zero64, NextIdx}, "np");
  Value *SWPtr = SBB.CreateInBoundsGEP(SeedArrTy, Pool.SeedTableGV, {Zero64, SeedIdx}, "swp");

  Value *CurV = SBB.CreateLoad(I64, CurPtr, "cv");
  Value *PrevV = SBB.CreateLoad(I64, PrevPtr, "pv");
  Value *NextV = SBB.CreateLoad(I64, NextPtr, "nv");
  LoadInst *SWV = SBB.CreateLoad(I64, SWPtr, true, "swv");

  Value *V0 = SBB.CreateAdd(SBB.CreateAdd(SBB.CreateAdd(CurV, PrevV, "a0"), SWV, "a1"),
                            ConstantInt::get(I64, AddConst), "v0");
  Value *V1 = SBB.CreateXor(V0, createRotl64(SBB, V0, RotA), "v1");
  Value *V2 = SBB.CreateMul(V1, ConstantInt::get(I64, MixMul), "v2");
  Value *V3 = SBB.CreateXor(
      V2, SBB.CreateXor(SBB.CreateLShr(V2, ConstantInt::get(I64, ShiftC), "shr"), NextV, "xn"),
      "v3");
  Value *RoundTag = SBB.CreateMul(RoundIdx, ConstantInt::get(I64, RoundMul), "rt");
  Value *V4 = SBB.CreateAdd(createRotl64(SBB, V3, RotB), RoundTag, "v4");
  SBB.CreateStore(V4, CurPtr);

  Value *SlotNext = SBB.CreateAdd(SlotIdx, ConstantInt::get(I64, 1), "snext");
  SlotIdx->addIncoming(SlotNext, SlotBody);
  SBB.CreateBr(SlotHdr);

  IRBuilder<> RLB(RoundLatch);
  Value *RoundNext = RLB.CreateAdd(RoundIdx, ConstantInt::get(I64, 1), "rnext");
  RoundIdx->addIncoming(RoundNext, RoundLatch);
  RLB.CreateBr(RoundHdr);

  IRBuilder<> CHB(CommitHdr);
  PHINode *CommitIdx = CHB.CreatePHI(I64, 2, "ci");
  CommitIdx->addIncoming(Zero64, RoundHdr);
  CHB.CreateCondBr(CHB.CreateICmpULT(CommitIdx, ConstantInt::get(I64, 16), "cc"), CommitBody,
                   ReleaseBB);

  IRBuilder<> CBB(CommitBody);
  Value *SrcCommitPtr = CBB.CreateInBoundsGEP(PoolArrTy, LocalState, {Zero64, CommitIdx}, "scp");
  Value *DstCommitPtr = CBB.CreateInBoundsGEP(PoolArrTy, Pool.PoolGV, {Zero64, CommitIdx}, "dcp");
  Value *FinalRaw = CBB.CreateLoad(I64, SrcCommitPtr, "fr");
  Value *FinalKey = CBB.CreateOr(FinalRaw, ConstantInt::get(I64, 1), "fk");
  CBB.CreateStore(FinalKey, DstCommitPtr, true);
  CBB.CreateStore(CBB.CreateXor(FinalRaw, ConstantInt::get(I64, AddConst), "wn"), SrcCommitPtr,
                  true);
  Value *CommitNext = CBB.CreateAdd(CommitIdx, ConstantInt::get(I64, 1), "cnext");
  CommitIdx->addIncoming(CommitNext, CommitBody);
  CBB.CreateBr(CommitHdr);

  IRBuilder<> RelB(ReleaseBB);
  StoreInst *DoneSt = RelB.CreateStore(ConstantInt::get(I8, 2), Pool.OnceGV);
  DoneSt->setAtomic(AtomicOrdering::Release);
  DoneSt->setAlignment(Align(1));
  RelB.CreateBr(DoneBB);

  IRBuilder<> SB(SpinBB);
  LoadInst *SpinSt = SB.CreateLoad(I8, Pool.OnceGV, "spin.st");
  SpinSt->setAtomic(AtomicOrdering::Acquire);
  SpinSt->setAlignment(Align(1));
  SB.CreateCondBr(SB.CreateICmpEQ(SpinSt, ConstantInt::get(I8, 2), "spin.done"), DoneBB, SpinBB);

  IRBuilder<> DB(DoneBB);
  DB.CreateRetVoid();
}

Value *loadKeyPoolSlot(IRBuilder<> &B, Module &M, RuntimeKeyPool &Pool, unsigned SlotIdx,
                       const Twine &Name) {
  Pool.Used = true;
  SlotIdx &= (RuntimeKeyPool::kNumSlots - 1u);
  LLVMContext &Ctx = M.getContext();
  Type *I64 = Type::getInt64Ty(Ctx);
  ArrayType *PoolArrTy = ArrayType::get(I64, RuntimeKeyPool::kNumSlots);
  Value *Ptr = B.CreateInBoundsGEP(
      PoolArrTy, Pool.PoolGV, {ConstantInt::get(I64, 0), ConstantInt::get(I64, SlotIdx)},
      Name + ".p");
  LoadInst *Raw = B.CreateLoad(I64, Ptr, true, Name + ".r");
  return insertOpaqueBarrier(B, M, Raw, Name);
}

Value *emitSBoxArxStep64(IRBuilder<> &B, Module &M, Value *State64, Value *Salt64,
                         RuntimeKeyPool &Pool, uint64_t Mul, unsigned Rot, const Twine &Name) {
  LLVMContext &Ctx = M.getContext();
  Type *I8 = Type::getInt8Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);
  ArrayType *SBoxArrTy = ArrayType::get(I8, 256);
  Value *Zero64 = ConstantInt::get(I64, 0);

  Value *V0 = B.CreateMul(B.CreateAdd(State64, Salt64, Name + ".a"),
                          ConstantInt::get(I64, Mul | 1ULL), Name + ".m");
  Value *V1 = B.CreateXor(V0, createRotl64(B, V0, (Rot % 53u) + 5u), Name + ".r");

  if (!Pool.SBoxS0GV || !Pool.SBoxS1GV) {
    return insertOpaqueBarrier(
        B, M, B.CreateXor(V1, B.CreateLShr(V1, ConstantInt::get(I64, 19), Name + ".s"), Name + ".x"),
        Name);
  }

  Value *Idx0 = B.CreateAnd(V1, ConstantInt::get(I64, 0xFFu), Name + ".i0");
  Value *Idx1 = B.CreateAnd(B.CreateLShr(V1, ConstantInt::get(I64, 24), Name + ".hi"),
                            ConstantInt::get(I64, 0xFFu), Name + ".i1");

  Value *B0A = B.CreateLoad(
      I8, B.CreateInBoundsGEP(SBoxArrTy, Pool.SBoxS0GV, {Zero64, Idx0}, Name + ".p0a"),
      Name + ".a0");
  Value *B0B = B.CreateLoad(
      I8, B.CreateInBoundsGEP(SBoxArrTy, Pool.SBoxS1GV, {Zero64, Idx0}, Name + ".p0b"),
      Name + ".b0");
  Value *S0 = B.CreateZExt(B.CreateXor(B0A, B0B, Name + ".s0"), I64, Name + ".z0");

  Value *B1A = B.CreateLoad(
      I8, B.CreateInBoundsGEP(SBoxArrTy, Pool.SBoxS0GV, {Zero64, Idx1}, Name + ".p1a"),
      Name + ".a1");
  Value *B1B = B.CreateLoad(
      I8, B.CreateInBoundsGEP(SBoxArrTy, Pool.SBoxS1GV, {Zero64, Idx1}, Name + ".p1b"),
      Name + ".b1");
  Value *S1 = B.CreateZExt(B.CreateXor(B1A, B1B, Name + ".s1"), I64, Name + ".z1");

  Value *Fold = B.CreateXor(B.CreateShl(S0, ConstantInt::get(I64, 11), Name + ".l0"),
                            B.CreateShl(S1, ConstantInt::get(I64, 43), Name + ".l1"), Name + ".f");
  Value *Out = B.CreateXor(
      B.CreateXor(V1, B.CreateLShr(V1, ConstantInt::get(I64, 19), Name + ".sh"), Name + ".x1"),
      Fold, Name + ".x2");
  return insertOpaqueBarrier(B, M, Out, Name);
}

Value *emitArgEntangledSeed64(IRBuilder<> &B, Module &M, Function &F, RuntimeKeyPool &Pool,
                              bool AllowPoolKeys, std::mt19937_64 &rng, const Twine &Name) {
  LLVMContext &Ctx = M.getContext();
  Type *I64 = Type::getInt64Ty(Ctx);

  Value *Acc = nullptr;
  if (AllowPoolKeys && Pool.PoolGV) {
    unsigned Slot = static_cast<unsigned>(nextRand(rng) % RuntimeKeyPool::kNumSlots);
    Acc = loadKeyPoolSlot(B, M, Pool, Slot, Name + ".kp");
  } else if (Pool.SeedTableGV) {
    ArrayType *SeedArrTy = ArrayType::get(I64, 32);
    unsigned Slot = static_cast<unsigned>(nextRand(rng) % 32u);
    Value *Ptr = B.CreateInBoundsGEP(
        SeedArrTy, Pool.SeedTableGV, {ConstantInt::get(I64, 0), ConstantInt::get(I64, Slot)},
        Name + ".sp");
    Acc = insertOpaqueBarrier(B, M, B.CreateLoad(I64, Ptr, true, Name + ".sr"), Name + ".sb");
  } else {
    Acc = insertOpaqueBarrier(B, M, ConstantInt::get(I64, nextRand(rng) | 1ULL), Name + ".c0");
  }

  for (Argument &Arg : F.args()) {
    Type *ATy = Arg.getType();
    if (!ATy->isIntegerTy()) continue;
    unsigned W = ATy->getIntegerBitWidth();
    if (W == 0 || W > 64) continue;
    Value *A64 = (W == 64) ? static_cast<Value *>(&Arg) : B.CreateZExt(&Arg, I64, Name + ".ae");
    Acc = B.CreateAdd(B.CreateMul(B.CreateXor(Acc, A64, Name + ".ax"),
                                  ConstantInt::get(I64, nextRand(rng) | 1ULL), Name + ".am"),
                      ConstantInt::get(I64, nextRand(rng) | 1ULL), Name + ".aa");
  }

  for (unsigned r = 0; r < 4; ++r) {
    uint64_t Salt = nextRand(rng) | 1ULL;
    uint64_t Mul = nextRand(rng) | 1ULL;
    unsigned Rot = 7u + static_cast<unsigned>(nextRand(rng) % 45u);
    Acc = emitSBoxArxStep64(B, M, Acc, ConstantInt::get(I64, Salt), Pool, Mul, Rot,
                            Name + ".r" + Twine(r));
  }
  return Acc;
}

static void collectPoolReadersRec(const Value *V, const Function *SkipFn,
                                  SmallPtrSetImpl<const Value *> &Visited,
                                  SmallPtrSetImpl<Function *> &Out) {
  if (!V || !Visited.insert(V).second) return;
  for (const User *U : V->users()) {
    if (auto *I = dyn_cast<Instruction>(U)) {
      Function *Fn = const_cast<Function *>(I->getFunction());
      if (Fn && Fn != SkipFn) {
        Out.insert(Fn);
      }
    } else if (auto *C = dyn_cast<Constant>(U)) {
      collectPoolReadersRec(C, SkipFn, Visited, Out);
    }
  }
}

void collectKeyPoolReaderFunctions(const RuntimeKeyPool &Pool, SmallPtrSetImpl<Function *> &Out) {
  if (!Pool.PoolGV) return;
  SmallPtrSet<const Value *, 32> Visited;
  collectPoolReadersRec(Pool.PoolGV, Pool.InitFn, Visited, Out);
}

void injectLazyPoolInit(Function &F, RuntimeKeyPool &Pool) {
  if (!Pool.InitFn || !Pool.OnceGV || &F == Pool.InitFn) return;
  if (F.isDeclaration() || F.empty() || F.hasFnAttribute(Attribute::Naked)) return;

  F.removeFnAttr(Attribute::Memory);
  F.removeFnAttr(Attribute::NoSync);
  F.removeFnAttr(Attribute::Speculatable);

  BasicBlock &Entry = F.getEntryBlock();
  std::vector<AllocaInst *> StaticAllocas;
  for (Instruction &I : Entry) {
    if (auto *AI = dyn_cast<AllocaInst>(&I)) {
      if (AI->isStaticAlloca()) {
        StaticAllocas.push_back(AI);
      }
    }
  }
  for (AllocaInst *AI : StaticAllocas) {
    if (AI != &*Entry.getFirstInsertionPt()) {
      AI->moveBefore(Entry, Entry.getFirstInsertionPt());
    }
  }

  Instruction *SplitPt = nullptr;
  for (Instruction &I : Entry) {
    if (isa<AllocaInst>(&I) || isa<PHINode>(&I)) continue;
    SplitPt = &I;
    break;
  }
  if (!SplitPt) return;

  if (F.isPresplitCoroutine()) {
    IRBuilder<> CB(SplitPt);
    CB.CreateCall(Pool.InitFn);
    return;
  }

  LLVMContext &Ctx = F.getContext();
  Type *I8 = Type::getInt8Ty(Ctx);
  BasicBlock *ContBB = Entry.splitBasicBlock(SplitPt, "kw.lazy.cont");
  BasicBlock *SlowBB = BasicBlock::Create(Ctx, "kw.lazy.init", &F, ContBB);

  Entry.getTerminator()->eraseFromParent();
  IRBuilder<> EB(&Entry);
  LoadInst *St = EB.CreateLoad(I8, Pool.OnceGV, "kw.lazy.st");
  St->setAtomic(AtomicOrdering::Acquire);
  St->setAlignment(Align(1));
  Value *Ready = EB.CreateICmpEQ(St, ConstantInt::get(I8, 2), "kw.lazy.ok");
  EB.CreateCondBr(Ready, ContBB, SlowBB);

  IRBuilder<> SB(SlowBB);
  SB.CreateCall(Pool.InitFn);
  SB.CreateBr(ContBB);
}

void attachCtorPoolInit(Module &M, RuntimeKeyPool &Pool) {
  if (!Pool.InitFn) return;
  appendToGlobalCtors(M, Pool.InitFn, 100);
}

BijectionParams makeBijectionParams(unsigned Bits, std::mt19937_64 &rng) {
  BijectionParams P;
  P.bits = Bits;
  uint64_t Mask = (Bits == 64) ? ~0ULL : ((1ULL << Bits) - 1ULL);
  unsigned MinShift = std::max(1u, Bits / 4u);
  unsigned Span = std::max(1u, Bits / 4u);
  P.r1 = MinShift + static_cast<unsigned>(nextRand(rng) % Span);
  P.r2 = MinShift + static_cast<unsigned>(nextRand(rng) % Span);
  P.r3 = MinShift + static_cast<unsigned>(nextRand(rng) % Span);
  if (Span > 1 && P.r2 == P.r1) {
    P.r2 = MinShift + ((P.r1 - MinShift + 1u) % Span);
  }
  P.m1 = (nextRand(rng) | 1ULL) & Mask;
  P.m2 = (nextRand(rng) | 1ULL) & Mask;
  if (P.m1 == 1 && Bits >= 8) P.m1 = 0x5Du & Mask;
  if (P.m2 == 1 && Bits >= 8) P.m2 = 0xA3u & Mask;
  P.c1 = (nextRand(rng) | 1ULL) & Mask;
  P.c2 = (nextRand(rng) | 1ULL) & Mask;
  return P;
}

uint64_t evalBijectiveHash(uint64_t X, const BijectionParams &P) {
  uint64_t Mask = (P.bits == 64) ? ~0ULL : ((1ULL << P.bits) - 1ULL);
  uint64_t V = X & Mask;
  V = (((V ^ (V >> P.r1)) * P.m1) + P.c1) & Mask;
  V = (((V ^ (V >> P.r2)) * P.m2) + P.c2) & Mask;
  V = (V ^ (V >> P.r3)) & Mask;
  return V;
}

Value *emitBijectiveHash(IRBuilder<> &B, Module &M, Value *X, const BijectionParams &P,
                         bool WithBarrier, const Twine &Name) {
  Type *Ty = X->getType();
  Value *V = WithBarrier ? insertOpaqueBarrier(B, M, X, Name + ".b0") : X;

  Value *X1 = B.CreateXor(V, B.CreateLShr(V, ConstantInt::get(Ty, P.r1), Name + ".s1"),
                          Name + ".x1");
  Value *M1 = B.CreateMul(X1, ConstantInt::get(Ty, P.m1), Name + ".m1");
  Value *A1 = B.CreateAdd(M1, ConstantInt::get(Ty, P.c1), Name + ".a1");
  if (WithBarrier) {
    A1 = insertOpaqueBarrier(B, M, A1, Name + ".b1");
  }

  Value *X2 = B.CreateXor(A1, B.CreateLShr(A1, ConstantInt::get(Ty, P.r2), Name + ".s2"),
                          Name + ".x2");
  Value *M2 = B.CreateMul(X2, ConstantInt::get(Ty, P.m2), Name + ".m2");
  Value *A2 = B.CreateAdd(M2, ConstantInt::get(Ty, P.c2), Name + ".a2");
  return B.CreateXor(A2, B.CreateLShr(A2, ConstantInt::get(Ty, P.r3), Name + ".s3"), Name);
}

Value *harvestLiveInt64(IRBuilder<> &B, Module &M, Function &F, BasicBlock *InsertBB,
                        const DominatorTree *DT, RuntimeKeyPool *Pool, bool AllowPoolKeys,
                        std::mt19937_64 &rng) {
  LLVMContext &Ctx = M.getContext();
  Type *I64 = Type::getInt64Ty(Ctx);

  SmallVector<Value *, 16> LiveCands;
  for (Argument &Arg : F.args()) {
    Type *ATy = Arg.getType();
    if (ATy->isIntegerTy()) {
      unsigned Bits = ATy->getIntegerBitWidth();
      if (Bits >= 8 && Bits <= 64) {
        LiveCands.push_back(&Arg);
      }
    }
  }

  if (DT && InsertBB && LiveCands.size() < 8) {
    if (const DomTreeNode *InsertNode = DT->getNode(InsertBB)) {
      for (BasicBlock &BB : F) {
        if (&BB == InsertBB) continue;
        const DomTreeNode *BBNode = DT->getNode(&BB);
        if (!BBNode || !DT->properlyDominates(BBNode, InsertNode)) continue;
        for (Instruction &I : BB) {
          if (I.isTerminator() || isa<InvokeInst>(&I) || isa<CallBrInst>(&I)) continue;
          if (I.getName().starts_with("kw.")) continue;
          Type *ITy = I.getType();
          if (!ITy->isIntegerTy()) continue;
          unsigned Bits = ITy->getIntegerBitWidth();
          if (Bits < 8 || Bits > 64) continue;
          LiveCands.push_back(&I);
          if (LiveCands.size() >= 16) break;
        }
        if (LiveCands.size() >= 16) break;
      }
    }
  }

  Value *BaseVal = nullptr;
  if (!LiveCands.empty()) {
    Value *Picked = LiveCands[nextRand(rng) % LiveCands.size()];
    if (Picked->getType() == I64) {
      BaseVal = Picked;
    } else {
      BaseVal = B.CreateZExt(Picked, I64, "kw.live.ext");
    }
  }

  if (Pool && Pool->PoolGV && AllowPoolKeys) {
    unsigned Slot = static_cast<unsigned>(nextRand(rng) % RuntimeKeyPool::kNumSlots);
    Value *K = loadKeyPoolSlot(B, M, *Pool, Slot, "kw.live.k");
    if (BaseVal) {
      return B.CreateXor(BaseVal, K, "kw.live.v");
    }
    return K;
  }

  if (BaseVal) {
    return insertOpaqueBarrier(B, M, BaseVal, "kw.live.vb");
  }

  if (Pool && Pool->SeedTableGV) {
    ArrayType *SeedArrTy = ArrayType::get(I64, 32);
    unsigned Slot = static_cast<unsigned>(nextRand(rng) % 32u);
    Value *Ptr = B.CreateInBoundsGEP(
        SeedArrTy, Pool->SeedTableGV, {ConstantInt::get(I64, 0), ConstantInt::get(I64, Slot)},
        "kw.live.np");
    LoadInst *Raw = B.CreateLoad(I64, Ptr, true, "kw.live.nr");
    return insertOpaqueBarrier(B, M, Raw, "kw.live.nb");
  }

  return insertOpaqueBarrier(B, M, ConstantInt::get(I64, nextRand(rng) | 1ULL), "kw.live.fb");
}

static Value *emitFeistel64(IRBuilder<> &B, Module &M, Value *X, const uint32_t Muls[4],
                            const uint32_t Keys[4], const unsigned Shifts[4],
                            const Twine &Name) {
  LLVMContext &Ctx = M.getContext();
  Type *I32 = Type::getInt32Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);

  Value *V = insertOpaqueBarrier(B, M, X, Name + ".in");
  Value *L = B.CreateTrunc(V, I32, Name + ".l0");
  Value *R = B.CreateTrunc(B.CreateLShr(V, ConstantInt::get(I64, 32), Name + ".hi"), I32,
                           Name + ".r0");

  for (unsigned r = 0; r < 4; ++r) {
    Value *P = B.CreateAdd(B.CreateMul(R, ConstantInt::get(I32, Muls[r]), Name + ".fm"),
                           ConstantInt::get(I32, Keys[r]), Name + ".fa");
    Value *FOut = B.CreateXor(P, B.CreateLShr(P, ConstantInt::get(I32, Shifts[r]), Name + ".fs"),
                              Name + ".fo");
    Value *NextR = B.CreateXor(L, FOut, Name + ".nr");
    if (r == 1) {
      NextR = insertOpaqueBarrier(B, M, NextR, Name + ".mb");
    }
    L = R;
    R = NextR;
  }

  Value *Lo64 = B.CreateZExt(L, I64, Name + ".lo64");
  Value *Hi64 = B.CreateShl(B.CreateZExt(R, I64, Name + ".hi64"), ConstantInt::get(I64, 32),
                            Name + ".sh");
  return B.CreateOr(Lo64, Hi64, Name);
}

static Value *emitFeistel64Twin(IRBuilder<> &B, Module &M, Value *X, const uint32_t Muls[4],
                                const uint32_t Keys[4], const unsigned Shifts[4],
                                const uint32_t RBlinds[4], uint32_t DeltaL, const Twine &Name) {
  LLVMContext &Ctx = M.getContext();
  Type *I32 = Type::getInt32Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);

  Value *V = insertOpaqueBarrier(B, M, X, Name + ".in");
  Value *L = B.CreateTrunc(V, I32, Name + ".l0");
  Value *R = B.CreateTrunc(B.CreateLShr(V, ConstantInt::get(I64, 32), Name + ".hi"), I32,
                           Name + ".r0");

  for (unsigned r = 0; r < 4; ++r) {
    uint32_t AltKey = static_cast<uint32_t>(Keys[r] - RBlinds[r] * Muls[r]);
    Value *RSh = B.CreateAdd(R, ConstantInt::get(I32, RBlinds[r]), Name + ".rb");
    Value *P = B.CreateAdd(B.CreateMul(RSh, ConstantInt::get(I32, Muls[r]), Name + ".fm"),
                           ConstantInt::get(I32, AltKey), Name + ".fa");
    Value *FOut = B.CreateXor(P, B.CreateLShr(P, ConstantInt::get(I32, Shifts[r]), Name + ".fs"),
                              Name + ".fo");
    Value *NextR = nullptr;
    if (r == 0) {
      Value *FAdj = B.CreateXor(FOut, ConstantInt::get(I32, DeltaL), Name + ".fd");
      NextR = insertOpaqueBarrier(B, M, B.CreateXor(L, FAdj, Name + ".nr"), Name + ".r0b");
    } else {
      NextR = B.CreateXor(L, FOut, Name + ".nr");
      if (r == 2) {
        NextR = insertOpaqueBarrier(B, M, NextR, Name + ".mb");
      }
    }
    L = R;
    R = NextR;
  }

  Value *Lo64 = B.CreateZExt(L, I64, Name + ".lo64");
  Value *Hi64 = B.CreateShl(B.CreateZExt(R, I64, Name + ".hi64"), ConstantInt::get(I64, 32),
                            Name + ".sh");
  return B.CreateOr(Lo64, Hi64, Name);
}

static Value *emitSBoxSubByte64(IRBuilder<> &B, Module &M, Value *V, unsigned BytePos,
                                RuntimeKeyPool &Pool, const Twine &Name) {
  LLVMContext &Ctx = M.getContext();
  Type *I8 = Type::getInt8Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);
  ArrayType *SBoxArrTy = ArrayType::get(I8, 256);
  Value *Zero64 = ConstantInt::get(I64, 0);
  unsigned Shift = (BytePos & 7u) * 8u;
  unsigned NoMbaMd = Ctx.getMDKindID("kw.nomba");
  MDNode *EmptyMd = MDNode::get(Ctx, {});
  Value *RawB = Shift ? B.CreateLShr(V, ConstantInt::get(I64, Shift), Name + ".sh") : V;
  Value *Idx = B.CreateAnd(RawB, ConstantInt::get(I64, 0xFF), Name + ".idx");
  if (auto *II = dyn_cast<Instruction>(Idx)) II->setMetadata(NoMbaMd, EmptyMd);
  Value *P0 = B.CreateInBoundsGEP(SBoxArrTy, Pool.SBoxS0GV, {Zero64, Idx}, Name + ".p0");
  Value *P1 = B.CreateInBoundsGEP(SBoxArrTy, Pool.SBoxS1GV, {Zero64, Idx}, Name + ".p1");
  Value *S0 = B.CreateLoad(I8, P0, Name + ".s0");
  Value *S1 = B.CreateLoad(I8, P1, Name + ".s1");
  Value *XorS = B.CreateXor(S0, S1, Name + ".sx");
  if (auto *XI = dyn_cast<Instruction>(XorS)) XI->setMetadata(NoMbaMd, EmptyMd);
  Value *Sub = B.CreateZExt(XorS, I64, Name + ".sz");
  uint64_t ClearMask = ~(0xFFULL << Shift);
  Value *Cleared = B.CreateAnd(V, ConstantInt::get(I64, ClearMask), Name + ".clr");
  if (auto *CI = dyn_cast<Instruction>(Cleared)) CI->setMetadata(NoMbaMd, EmptyMd);
  Value *Placed = Shift ? B.CreateShl(Sub, ConstantInt::get(I64, Shift), Name + ".pl") : Sub;
  Value *Merged = B.CreateOr(Cleared, Placed, Name);
  if (auto *MI = dyn_cast<Instruction>(Merged)) MI->setMetadata(NoMbaMd, EmptyMd);
  return Merged;
}

static Value *emitSBoxSpnBijection64(IRBuilder<> &B, Module &M, Value *X, RuntimeKeyPool &Pool,
                                     uint64_t M1, uint64_t K1, unsigned Sh1, uint64_t M2,
                                     uint64_t K2, unsigned Sh2, const unsigned BytePos[4],
                                     unsigned Variant, const Twine &Name) {
  Type *I64 = Type::getInt64Ty(M.getContext());
  Value *V = insertOpaqueBarrier(B, M, X, Name + ".in");
  if ((Variant & 1u) == 0u) {
    V = B.CreateAdd(B.CreateMul(V, ConstantInt::get(I64, M1 | 1ULL), Name + ".m1"),
                    ConstantInt::get(I64, K1), Name + ".k1");
  } else {
    V = B.CreateXor(B.CreateMul(V, ConstantInt::get(I64, M1 | 1ULL), Name + ".m1"),
                    ConstantInt::get(I64, K1), Name + ".k1");
  }
  V = emitSBoxSubByte64(B, M, V, BytePos[0], Pool, Name + ".sb0");
  V = emitSBoxSubByte64(B, M, V, BytePos[1], Pool, Name + ".sb1");
  if ((Variant & 2u) == 0u) {
    V = B.CreateXor(V, B.CreateLShr(V, ConstantInt::get(I64, Sh1), Name + ".sr1"), Name + ".x1");
  } else {
    V = B.CreateXor(V, createRotl64(B, V, Sh1), Name + ".x1");
  }
  V = insertOpaqueBarrier(B, M, V, Name + ".mb");
  if ((Variant & 4u) == 0u) {
    V = B.CreateAdd(B.CreateMul(V, ConstantInt::get(I64, M2 | 1ULL), Name + ".m2"),
                    ConstantInt::get(I64, K2), Name + ".k2");
  } else {
    V = B.CreateSub(B.CreateMul(V, ConstantInt::get(I64, M2 | 1ULL), Name + ".m2"),
                    ConstantInt::get(I64, K2), Name + ".k2");
  }
  V = emitSBoxSubByte64(B, M, V, BytePos[2], Pool, Name + ".sb2");
  V = emitSBoxSubByte64(B, M, V, BytePos[3], Pool, Name + ".sb3");
  V = B.CreateXor(V, B.CreateLShr(V, ConstantInt::get(I64, Sh2), Name + ".sr2"), Name + ".x2");
  return insertOpaqueBarrier(B, M, V, Name);
}

Value *emitBijectionOpaqueTrue(IRBuilder<> &B, Module &M, Function &F, BasicBlock *InsertBB,
                               const DominatorTree *DT, RuntimeKeyPool *Pool, bool AllowPoolKeys,
                               std::mt19937_64 &rng) {
  Type *I64 = Type::getInt64Ty(M.getContext());
  Value *V = harvestLiveInt64(B, M, F, InsertBB, DT, Pool, AllowPoolKeys, rng);

  bool HasSBox = Pool && Pool->SBoxS0GV && Pool->SBoxS1GV;
  unsigned Family = HasSBox ? static_cast<unsigned>(nextRand(rng) % 3u)
                            : (1u + static_cast<unsigned>(nextRand(rng) % 2u));

  if (Family == 0) {
    uint64_t A0 = nextRand(rng) | 1ULL;
    uint64_t A1 = nextRand(rng) | 1ULL;
    uint64_t D = nextRand(rng) | 1ULL;
    uint64_t B0 = A0 + A1 * D;
    uint64_t M1 = nextRand(rng) | 1ULL;
    uint64_t K1 = nextRand(rng) | 1ULL;
    uint64_t M2 = nextRand(rng) | 1ULL;
    uint64_t K2 = nextRand(rng) | 1ULL;
    unsigned Sh1 = 13u + static_cast<unsigned>(nextRand(rng) % 15u);
    unsigned Sh2 = 17u + static_cast<unsigned>(nextRand(rng) % 17u);
    unsigned BytePos[4] = {
        static_cast<unsigned>(nextRand(rng) & 7u),
        static_cast<unsigned>(nextRand(rng) & 7u),
        static_cast<unsigned>(nextRand(rng) & 7u),
        static_cast<unsigned>(nextRand(rng) & 7u),
    };
    if (BytePos[1] == BytePos[0]) BytePos[1] = (BytePos[0] + 3u) & 7u;
    if (BytePos[3] == BytePos[2]) BytePos[3] = (BytePos[2] + 5u) & 7u;
    unsigned Variant = static_cast<unsigned>(nextRand(rng) & 7u);

    Value *V1 = insertOpaqueBarrier(B, M, V, "kw.op.sp1.v");
    Value *P1 = B.CreateAdd(B.CreateMul(V1, ConstantInt::get(I64, A1), "kw.op.sp1.m"),
                            ConstantInt::get(I64, A0), "kw.op.sp1.p");
    Value *H1 = emitSBoxSpnBijection64(B, M, P1, *Pool, M1, K1, Sh1, M2, K2, Sh2, BytePos,
                                       Variant, "kw.op.sp1");

    Value *V2 = insertOpaqueBarrier(B, M, V, "kw.op.sp2.v");
    Value *P2 = B.CreateAdd(B.CreateMul(V2, ConstantInt::get(I64, A1), "kw.op.sp2.m"),
                            ConstantInt::get(I64, B0), "kw.op.sp2.p");
    Value *H2 = emitSBoxSpnBijection64(B, M, P2, *Pool, M1, K1, Sh1, M2, K2, Sh2, BytePos,
                                       Variant, "kw.op.sp2");
    return B.CreateICmpNE(H1, H2, "kw.op.sboxspn");
  }

  if (Family == 1) {
    uint64_t A0 = nextRand(rng) | 1ULL;
    uint64_t A1 = nextRand(rng) | 1ULL;
    uint64_t A2 = (nextRand(rng) & ~1ULL) | 2ULL;
    uint64_t A3 = (nextRand(rng) & ~1ULL) | 2ULL;
    uint64_t D = nextRand(rng) | 1ULL;
    uint64_t D2 = D * D;
    uint64_t D3 = D2 * D;
    uint64_t B0 = A0 + A1 * D + A2 * D2 + A3 * D3;
    uint64_t B1 = A1 + 2ULL * A2 * D + 3ULL * A3 * D2;
    uint64_t B2 = A2 + 3ULL * A3 * D;
    uint64_t C3A = nextRand(rng) | 1ULL;
    uint64_t C3B = A3 - C3A;
    uint64_t Blind = nextRand(rng) | 1ULL;

    Value *V1 = insertOpaqueBarrier(B, M, V, "kw.op.rp1.v");
    Value *P1 = B.CreateAdd(B.CreateMul(V1, ConstantInt::get(I64, A3), "kw.op.rp1.m3"),
                            ConstantInt::get(I64, A2), "kw.op.rp1.a2");
    Value *P2 = insertOpaqueBarrier(
        B, M,
        B.CreateAdd(B.CreateMul(P1, V1, "kw.op.rp1.m2"), ConstantInt::get(I64, A1), "kw.op.rp1.a1"),
        "kw.op.rp1.b");
    Value *H1 = B.CreateAdd(B.CreateMul(P2, V1, "kw.op.rp1.m1"), ConstantInt::get(I64, A0),
                            "kw.op.rp1");

    Value *V2 = insertOpaqueBarrier(B, M, V, "kw.op.rp2.v");
    Value *X2 = B.CreateMul(V2, V2, "kw.op.rp2.x2");
    Value *X3 = insertOpaqueBarrier(B, M, B.CreateMul(X2, V2, "kw.op.rp2.x3"), "kw.op.rp2.b");
    Value *Quad = B.CreateMul(
        B.CreateAdd(B.CreateMul(V2, ConstantInt::get(I64, B2), "kw.op.rp2.m2"),
                    ConstantInt::get(I64, B1), "kw.op.rp2.a1"),
        V2, "kw.op.rp2.qd");
    Value *QHi = B.CreateAdd(
        B.CreateAdd(B.CreateMul(X3, ConstantInt::get(I64, C3A), "kw.op.rp2.ca"), Quad,
                    "kw.op.rp2.s1"),
        ConstantInt::get(I64, B0 + Blind), "kw.op.rp2.hi");
    Value *QLo = B.CreateSub(B.CreateMul(X3, ConstantInt::get(I64, C3B), "kw.op.rp2.cb"),
                             ConstantInt::get(I64, Blind), "kw.op.rp2.lo");
    Value *H2 = B.CreateAdd(QHi, QLo, "kw.op.rp2");
    return B.CreateICmpNE(H1, H2, "kw.op.rivest");
  }

  uint32_t Muls[4];
  uint32_t Keys[4];
  uint32_t RBlinds[4];
  unsigned Shifts[4];
  for (unsigned r = 0; r < 4; ++r) {
    Muls[r] = static_cast<uint32_t>(nextRand(rng) | 1ULL);
    Keys[r] = static_cast<uint32_t>(nextRand(rng) | 1ULL);
    RBlinds[r] = static_cast<uint32_t>(nextRand(rng) | 1ULL);
    Shifts[r] = 11u + static_cast<unsigned>(nextRand(rng) % 11u);
  }
  uint32_t DeltaL = static_cast<uint32_t>(nextRand(rng) | 1ULL);
  Value *F1 = emitFeistel64(B, M, V, Muls, Keys, Shifts, "kw.op.f1");
  Value *F2 = emitFeistel64Twin(B, M, V, Muls, Keys, Shifts, RBlinds, DeltaL, "kw.op.f2");
  return B.CreateICmpNE(F1, F2, "kw.op.feistel");
}

bool isBlockInCycle(const BasicBlock *Target) {
  SmallPtrSet<const BasicBlock *, 32> Visited;
  SmallVector<const BasicBlock *, 32> Worklist;
  const Instruction *Term = Target->getTerminator();
  if (!Term) return false;
  for (unsigned i = 0; i < Term->getNumSuccessors(); ++i) {
    const BasicBlock *Succ = Term->getSuccessor(i);
    if (Succ == Target) return true;
    if (Visited.insert(Succ).second) {
      Worklist.push_back(Succ);
    }
  }
  while (!Worklist.empty()) {
    const BasicBlock *Cur = Worklist.pop_back_val();
    const Instruction *CurTerm = Cur->getTerminator();
    if (!CurTerm) continue;
    for (unsigned i = 0; i < CurTerm->getNumSuccessors(); ++i) {
      const BasicBlock *Succ = CurTerm->getSuccessor(i);
      if (Succ == Target) return true;
      if (Visited.insert(Succ).second) {
        Worklist.push_back(Succ);
      }
    }
  }
  return false;
}

static bool isUnsafeTypeForDemotion(Type *Ty) {
  if (!Ty || Ty->isVoidTy() || Ty->isLabelTy() || Ty->isMetadataTy() || Ty->isFunctionTy()) {
    return false;
  }
  if (Ty->isTokenTy() || Ty->isTargetExtTy() || !Ty->isSized()) return true;
  return false;
}

bool prepareAndValidateForCFG(Function &F, bool &OutModified) {
  if (F.isDeclaration() || F.empty()) return false;
  if (F.isPresplitCoroutine()) return false;

  for (const Argument &Arg : F.args()) {
    if (Arg.hasAttribute(Attribute::SwiftError) || Arg.hasAttribute(Attribute::SwiftAsync) ||
        Arg.hasAttribute(Attribute::InAlloca) || Arg.hasAttribute(Attribute::Preallocated)) {
      return false;
    }
    if (isUnsafeTypeForDemotion(Arg.getType())) return false;
  }

  for (BasicBlock &BB : F) {
    if (BB.isEHPad() || BB.hasAddressTaken()) return false;
    const Instruction *Term = BB.getTerminator();
    if (!Term) return false;
    if (isa<InvokeInst>(Term) || isa<CallBrInst>(Term) || isa<CatchSwitchInst>(Term) ||
        isa<CatchReturnInst>(Term) || isa<CleanupReturnInst>(Term) ||
        isa<IndirectBrInst>(Term) || isa<ResumeInst>(Term)) {
      return false;
    }
    for (Instruction &I : BB) {
      if (I.isEHPad() || isUnsafeTypeForDemotion(I.getType())) return false;
      for (const Use &U : I.operands()) {
        if (isUnsafeTypeForDemotion(U->getType())) return false;
      }
      if (auto *CB = dyn_cast<CallBase>(&I)) {
        if (isa<InvokeInst>(CB) || isa<CallBrInst>(CB)) return false;
        if (CB->isMustTailCall() || CB->hasFnAttr(Attribute::ReturnsTwice)) return false;
        if (CB->countOperandBundlesOfType(LLVMContext::OB_preallocated) > 0) return false;
        for (unsigned idx = 0; idx < CB->arg_size(); ++idx) {
          if (CB->paramHasAttr(idx, Attribute::InAlloca) ||
              CB->paramHasAttr(idx, Attribute::Preallocated) ||
              CB->paramHasAttr(idx, Attribute::SwiftError) ||
              CB->paramHasAttr(idx, Attribute::SwiftAsync)) {
            return false;
          }
        }
        if (auto *II = dyn_cast<IntrinsicInst>(CB)) {
          auto ID = II->getIntrinsicID();
          if (ID == Intrinsic::stacksave || ID == Intrinsic::stackrestore ||
              ID == Intrinsic::experimental_deoptimize) {
            return false;
          }
        }
      }
      if (auto *AI = dyn_cast<AllocaInst>(&I)) {
        if (AI->isUsedWithInAlloca() || AI->isSwiftError()) return false;
      }
    }
  }

  if (EliminateUnreachableBlocks(F)) {
    OutModified = true;
  }

  BasicBlock &Entry = F.getEntryBlock();
  std::vector<AllocaInst *> safeHoistAllocas;

  for (BasicBlock &BB : F) {
    bool seenNonAllocaInEntry = false;
    for (Instruction &I : BB) {
      if (auto *AI = dyn_cast<AllocaInst>(&I)) {
        if (&BB != &Entry) {
          if (!isa<ConstantInt>(AI->getArraySize()) || isBlockInCycle(&BB)) {
            return false;
          }
          safeHoistAllocas.push_back(AI);
        } else if (seenNonAllocaInEntry) {
          if (AI->isStaticAlloca()) {
            safeHoistAllocas.push_back(AI);
          } else {
            return false;
          }
        }
      } else if (&BB == &Entry && !isa<PHINode>(&I)) {
        seenNonAllocaInEntry = true;
      }
    }
  }

  for (AllocaInst *AI : safeHoistAllocas) {
    AI->moveBefore(Entry, Entry.getFirstInsertionPt());
    OutModified = true;
  }

  return true;
}

bool isPureCloneableInstruction(const Instruction &I) {
  if (I.isTerminator() || I.isEHPad() || I.mayHaveSideEffects() || I.mayReadFromMemory()) {
    return false;
  }
  if (isa<CallBase>(&I) || isa<StoreInst>(&I) || isa<AllocaInst>(&I) ||
      isa<AtomicRMWInst>(&I) || isa<AtomicCmpXchgInst>(&I) || isa<FenceInst>(&I) ||
      isa<PHINode>(&I) || isa<VAArgInst>(&I)) {
    return false;
  }
  if (isUnsafeTypeForDemotion(I.getType())) return false;
  return true;
}

}
