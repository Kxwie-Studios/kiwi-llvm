#include "kiwi_llvm/Passes.hpp"
#include "kiwi_llvm/ObfUtils.hpp"

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DerivedTypes.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>

using namespace llvm;

namespace kiwi_llvm {

namespace {

static constexpr unsigned kNumCompoundExprs = 14;

static int evalCompoundBit(unsigned Id, int x, int y, int z) {
  switch (Id) {
  case 0: return x ^ y ^ z;
  case 1: return x ^ z;
  case 2: return y ^ z;
  case 3: return y | z;
  case 4: return x | z;
  case 5: return x | y | z;
  case 6: return y & (1 ^ z);
  case 7: return x & (1 ^ z);
  case 8: return (x | z) & y;
  case 9: return (x & y) | z;
  case 10: return (x | y) ^ z;
  case 11: return (x & (1 ^ z)) | (y & z);
  case 12: return (x & z) | (y & (1 ^ z));
  default: return (x | y) & z;
  }
}

static Value *emitCompoundExpr(IRBuilder<> &B, unsigned Id, Value *X, Value *Y, Value *Z) {
  switch (Id) {
  case 0:
    return B.CreateXor(B.CreateXor(X, Y, "kw.m3.xy"), Z, "kw.m3.e0");
  case 1:
    return B.CreateXor(X, Z, "kw.m3.e1");
  case 2:
    return B.CreateXor(Y, Z, "kw.m3.e2");
  case 3:
    return B.CreateOr(Y, Z, "kw.m3.e3");
  case 4:
    return B.CreateOr(X, Z, "kw.m3.e4");
  case 5:
    return B.CreateOr(B.CreateOr(X, Y, "kw.m3.oy"), Z, "kw.m3.e5");
  case 6:
    return B.CreateAnd(Y, B.CreateNot(Z, "kw.m3.nz"), "kw.m3.e6");
  case 7:
    return B.CreateAnd(X, B.CreateNot(Z, "kw.m3.nz"), "kw.m3.e7");
  case 8:
    return B.CreateAnd(B.CreateOr(X, Z, "kw.m3.oz"), Y, "kw.m3.e8");
  case 9:
    return B.CreateOr(B.CreateAnd(X, Y, "kw.m3.ay"), Z, "kw.m3.e9");
  case 10:
    return B.CreateXor(B.CreateOr(X, Y, "kw.m3.oy"), Z, "kw.m3.e10");
  case 11:
    return B.CreateOr(B.CreateAnd(X, B.CreateNot(Z, "kw.m3.nz"), "kw.m3.a"),
                      B.CreateAnd(Y, Z, "kw.m3.b"), "kw.m3.e11");
  case 12:
    return B.CreateOr(B.CreateAnd(X, Z, "kw.m3.a"),
                      B.CreateAnd(Y, B.CreateNot(Z, "kw.m3.nz"), "kw.m3.b"), "kw.m3.e12");
  default:
    return B.CreateAnd(B.CreateOr(X, Y, "kw.m3.oy"), Z, "kw.m3.e13");
  }
}

static Value *emitBasisTerm(IRBuilder<> &B, unsigned BasisIdx, Value *X, Value *Y, Value *Z) {
  Type *Ty = X->getType();
  switch (BasisIdx) {
  case 0:
    return Constant::getAllOnesValue(Ty);
  case 1:
    return Z;
  case 2:
    return Y;
  case 3:
    return B.CreateAnd(Y, Z, "kw.m3.b3");
  case 4:
    return X;
  case 5:
    return B.CreateAnd(X, Z, "kw.m3.b5");
  case 6:
    return B.CreateAnd(X, Y, "kw.m3.b6");
  default:
    return B.CreateAnd(B.CreateAnd(X, Y, "kw.m3.b7a"), Z, "kw.m3.b7");
  }
}

static Value *bounceThroughScratch(IRBuilder<> &B, Module &M, Value *Val, Value *IdxSeed,
                                   AllocaInst *MbaScratch, std::mt19937_64 &rng) {
  Type *Ty = Val->getType();
  if (!MbaScratch || Ty->isVectorTy() || !Ty->isIntegerTy() || Ty->getIntegerBitWidth() > 64) {
    return insertOpaqueBarrier(B, M, Val, "kw.m3.bar");
  }
  Type *I64 = Type::getInt64Ty(M.getContext());
  ArrayType *ScratchTy = ArrayType::get(I64, 4);
  Value *Seed64 = nullptr;
  if (IdxSeed && !IdxSeed->getType()->isVectorTy() && IdxSeed->getType()->isIntegerTy() &&
      IdxSeed->getType()->getIntegerBitWidth() <= 64) {
    Seed64 = (IdxSeed->getType() == I64) ? IdxSeed : B.CreateZExt(IdxSeed, I64, "kw.m3.z64");
  } else {
    Seed64 = (Ty == I64) ? Val : B.CreateZExt(Val, I64, "kw.m3.z64");
  }
  uint64_t SlotSalt = nextRand(rng) | 1ULL;
  uint64_t MemMask = nextRand(rng) | 1ULL;
  uint64_t SeedMul = (nextRand(rng) | 1ULL) | 0x10001ULL;
  unsigned S1 = 5u + static_cast<unsigned>(nextRand(rng) % 21u);
  unsigned Variant = static_cast<unsigned>(nextRand(rng) % 6u);
  Value *Val64 = (Ty == I64) ? Val : B.CreateZExt(Val, I64, "kw.m3.a64");
  bool UseAddMask = (Variant & 1u) != 0u;
  Value *DynMask = B.CreateMul(
      B.CreateXor(Seed64, ConstantInt::get(I64, MemMask), "kw.m3.dk1"),
      B.CreateOr(Seed64, ConstantInt::get(I64, 1ULL), "kw.m3.dk2"), "kw.m3.dm0");
  Value *EncMem = UseAddMask ? B.CreateAdd(Val64, DynMask, "kw.m3.em")
                             : B.CreateXor(Val64, DynMask, "kw.m3.em");
  Value *SeedSh = B.CreateLShr(Seed64, ConstantInt::get(I64, S1), "kw.m3.sr");
  Value *Mix = nullptr;
  switch (Variant) {
  case 0:
    Mix = B.CreateXor(SeedSh, ConstantInt::get(I64, SlotSalt), "kw.m3.mx");
    break;
  case 1:
    Mix = B.CreateAdd(B.CreateMul(SeedSh, ConstantInt::get(I64, SeedMul), "kw.m3.sm"),
                      ConstantInt::get(I64, SlotSalt), "kw.m3.mx");
    break;
  case 2:
    Mix = B.CreateXor(B.CreateLShr(EncMem, ConstantInt::get(I64, S1), "kw.m3.vs"),
                      B.CreateAdd(SeedSh, ConstantInt::get(I64, SlotSalt), "kw.m3.sa"), "kw.m3.mx");
    break;
  case 3:
    Mix = B.CreateSub(B.CreateMul(Seed64, ConstantInt::get(I64, SeedMul), "kw.m3.sm"),
                      B.CreateLShr(EncMem, ConstantInt::get(I64, S1), "kw.m3.vs"), "kw.m3.mx");
    break;
  case 4:
    Mix = B.CreateAdd(B.CreateLShr(EncMem, ConstantInt::get(I64, S1), "kw.m3.vs"),
                      B.CreateXor(SeedSh, ConstantInt::get(I64, SlotSalt), "kw.m3.sx"), "kw.m3.mx");
    break;
  default:
    Mix = B.CreateLShr(B.CreateAdd(B.CreateMul(Seed64, ConstantInt::get(I64, SeedMul), "kw.m3.sm"),
                                   ConstantInt::get(I64, SlotSalt), "kw.m3.ss"),
                       ConstantInt::get(I64, S1), "kw.m3.mx");
    break;
  }
  Value *Slot = B.CreateAnd(Mix, ConstantInt::get(I64, 3), "kw.m3.sl");
  Value *MPtr =
      B.CreateInBoundsGEP(ScratchTy, MbaScratch, {ConstantInt::get(I64, 0), Slot}, "kw.m3.mp");
  B.CreateStore(EncMem, MPtr, true);
  Value *RelMem = B.CreateLoad(I64, MPtr, true, "kw.m3.lm");
  Value *Dec64 = UseAddMask ? B.CreateSub(RelMem, DynMask, "kw.m3.dm")
                            : B.CreateXor(RelMem, DynMask, "kw.m3.dm");
  Value *Out = (Ty == I64) ? Dec64 : B.CreateTrunc(Dec64, Ty, "kw.m3.tr");
  return insertOpaqueBarrier(B, M, Out, "kw.m3.bar");
}

static Value *emitSynthesized3VarMba(IRBuilder<> &B, Module &M, unsigned Opcode, Value *X, Value *Y,
                                     Value *Z, AllocaInst *MbaScratch, std::mt19937_64 &rng) {
  if (isa<ConstantInt>(X) || isa<ConstantInt>(Y)) return nullptr;
  std::array<int, 8> Target{};
  for (int r = 0; r < 8; ++r) {
    int xv = (r >> 2) & 1;
    int yv = (r >> 1) & 1;
    switch (Opcode) {
    case Instruction::Add:
      Target[r] = xv + yv;
      break;
    case Instruction::Sub:
      Target[r] = xv - yv;
      break;
    case Instruction::Xor:
      Target[r] = xv ^ yv;
      break;
    case Instruction::And:
      Target[r] = xv & yv;
      break;
    case Instruction::Or:
      Target[r] = xv | yv;
      break;
    default:
      return nullptr;
    }
  }

  struct ChosenTerm {
    bool isCompound;
    unsigned idx;
    int coeff;
  };

  auto evalSliceTable = [](const std::vector<ChosenTerm> &Seq, size_t startIdx,
                           size_t endIdx) -> std::array<int, 8> {
    std::array<int, 8> Out{};
    for (int r = 0; r < 8; ++r) {
      int xv = (r >> 2) & 1;
      int yv = (r >> 1) & 1;
      int zv = r & 1;
      int s = 0;
      for (size_t k = startIdx; k <= endIdx && k < Seq.size(); ++k) {
        const ChosenTerm &T = Seq[k];
        int bit = 0;
        if (T.isCompound) {
          bit = evalCompoundBit(T.idx, xv, yv, zv);
        } else {
          switch (T.idx) {
          case 0: bit = 1; break;
          case 1: bit = zv; break;
          case 2: bit = yv; break;
          case 3: bit = yv & zv; break;
          case 4: bit = xv; break;
          case 5: bit = xv & zv; break;
          case 6: bit = xv & yv; break;
          default: bit = xv & yv & zv; break;
          }
        }
        s += T.coeff * bit;
      }
      Out[r] = s;
    }
    return Out;
  };

  auto matchesElem2Var = [](const std::array<int, 8> &Tbl) -> bool {
    bool AllConst = true;
    for (int r = 1; r < 8; ++r) {
      if (Tbl[r] != Tbl[0]) {
        AllConst = false;
        break;
      }
    }
    if (AllConst) return true;
    for (int v = 0; v < 3; ++v) {
      for (int kind = 0; kind < 3; ++kind) {
        bool Eq = true;
        for (int r = 0; r < 8; ++r) {
          int bit = (v == 0) ? ((r >> 2) & 1) : ((v == 1) ? ((r >> 1) & 1) : (r & 1));
          int ev = (kind == 0) ? bit : ((kind == 1) ? -bit : (1 - bit));
          if (Tbl[r] != ev) {
            Eq = false;
            break;
          }
        }
        if (Eq) return true;
      }
    }
    for (int p = 0; p < 3; ++p) {
      for (int op = 0; op < 6; ++op) {
        bool AllEq = true;
        for (int r = 0; r < 8; ++r) {
          int xv = (r >> 2) & 1;
          int yv = (r >> 1) & 1;
          int zv = r & 1;
          int a = (p == 0) ? xv : ((p == 1) ? xv : yv);
          int b = (p == 0) ? yv : ((p == 1) ? zv : zv);
          int ev = 0;
          switch (op) {
          case 0: ev = a + b; break;
          case 1: ev = a - b; break;
          case 2: ev = b - a; break;
          case 3: ev = a ^ b; break;
          case 4: ev = a & b; break;
          default: ev = a | b; break;
          }
          if (Tbl[r] != ev) {
            AllEq = false;
            break;
          }
        }
        if (AllEq) return true;
      }
    }
    return false;
  };

  auto hasAll3Vars = [](const std::array<int, 8> &T) -> bool {
    bool DepZ = false;
    bool DepY = false;
    bool DepX = false;
    for (int xy = 0; xy < 4; ++xy) {
      if (T[xy * 2] != T[xy * 2 + 1]) DepZ = true;
    }
    for (int xz = 0; xz < 4; ++xz) {
      int r0 = ((xz & 2) << 1) | (xz & 1);
      if (T[r0] != T[r0 | 2]) DepY = true;
    }
    for (int yz = 0; yz < 4; ++yz) {
      if (T[yz] != T[yz | 4]) DepX = true;
    }
    return DepX && DepY && DepZ;
  };

  auto countMobius = [](const std::array<int, 8> &T) -> unsigned {
    int m0 = T[0];
    int m1 = T[1] - T[0];
    int m2 = T[2] - T[0];
    int m3 = T[3] - T[2] - T[1] + T[0];
    int m4 = T[4] - T[0];
    int m5 = T[5] - T[4] - T[1] + T[0];
    int m6 = T[6] - T[4] - T[2] + T[0];
    int m7 = T[7] - T[6] - T[5] - T[3] + T[4] + T[2] + T[1] - T[0];
    unsigned cnt = 0;
    for (int v : {m0, m1, m2, m3, m4, m5, m6, m7}) {
      if (v != 0) ++cnt;
    }
    return cnt;
  };

  auto termUsesZ = [&](const ChosenTerm &T) -> bool {
    if (!T.isCompound) {
      return (T.idx & 1u) != 0u;
    }
    for (int xy = 0; xy < 4; ++xy) {
      int xv = (xy >> 1) & 1;
      int yv = xy & 1;
      if (evalCompoundBit(T.idx, xv, yv, 0) != evalCompoundBit(T.idx, xv, yv, 1)) {
        return true;
      }
    }
    return false;
  };

  auto evalSingleTermTable = [&](const ChosenTerm &T) -> std::array<int, 8> {
    std::array<int, 8> Out{};
    for (int r = 0; r < 8; ++r) {
      int xv = (r >> 2) & 1;
      int yv = (r >> 1) & 1;
      int zv = r & 1;
      int bit = 0;
      if (T.isCompound) {
        bit = evalCompoundBit(T.idx, xv, yv, zv);
      } else {
        switch (T.idx) {
        case 0: bit = 1; break;
        case 1: bit = zv; break;
        case 2: bit = yv; break;
        case 3: bit = yv & zv; break;
        case 4: bit = xv; break;
        case 5: bit = xv & zv; break;
        case 6: bit = xv & yv; break;
        default: bit = xv & yv & zv; break;
        }
      }
      Out[r] = T.coeff * bit;
    }
    return Out;
  };

  auto matchesElemOrNeg = [&](const std::array<int, 8> &T) -> bool {
    if (matchesElem2Var(T)) return true;
    std::array<int, 8> Neg{};
    for (int r = 0; r < 8; ++r) Neg[r] = -T[r];
    return matchesElem2Var(Neg);
  };

  auto splitHidesBothHalves = [&](const std::vector<ChosenTerm> &Seq, size_t splitEnd) -> bool {
    if (splitEnd + 1 >= Seq.size()) return false;
    if (!termUsesZ(Seq[0])) return false;
    std::array<int, 8> Pre = evalSliceTable(Seq, 0, splitEnd);
    std::array<int, 8> Post = evalSliceTable(Seq, splitEnd + 1, Seq.size() - 1);
    if (!hasAll3Vars(Pre) || !hasAll3Vars(Post)) return false;
    if (countMobius(Pre) < 6u || countMobius(Post) < 6u) return false;
    for (size_t k = 1; k <= splitEnd; ++k) {
      std::array<int, 8> Sub = evalSliceTable(Seq, 0, k);
      if (matchesElemOrNeg(Sub)) return false;
      if (hasAll3Vars(Sub) && countMobius(Sub) < 6u) return false;
      if (k >= 2 && !hasAll3Vars(Sub)) return false;
    }
    for (size_t k = splitEnd + 1; k < Seq.size(); ++k) {
      std::array<int, 8> Sub = evalSliceTable(Seq, splitEnd + 1, k);
      if (matchesElemOrNeg(Sub)) return false;
      if (hasAll3Vars(Sub) && countMobius(Sub) < 6u) return false;
      if (k >= splitEnd + 2 && !hasAll3Vars(Sub)) return false;
    }
    auto checkHalfPairs = [&](size_t lo, size_t hi) -> bool {
      for (size_t a = lo; a < hi; ++a) {
        std::array<int, 8> Ta = evalSingleTermTable(Seq[a]);
        for (size_t b = a + 1; b <= hi; ++b) {
          std::array<int, 8> Tb = evalSingleTermTable(Seq[b]);
          std::array<int, 8> Pair{};
          for (int r = 0; r < 8; ++r) Pair[r] = Ta[r] + Tb[r];
          if (matchesElemOrNeg(Pair)) return false;
        }
      }
      return true;
    };
    if (!checkHalfPairs(0, splitEnd) || !checkHalfPairs(splitEnd + 1, Seq.size() - 1)) {
      return false;
    }
    return true;
  };

  std::vector<ChosenTerm> BestTerms;
  size_t BarrierIdx = 0;
  for (unsigned attempt = 0; attempt < 64 && BestTerms.empty(); ++attempt) {
    std::array<int, 8> Rem = Target;
    std::vector<ChosenTerm> Terms;

    unsigned NumPick = 2u + static_cast<unsigned>(nextRand(rng) % 2u);
    SmallVector<unsigned, 4> UsedComp;
    for (unsigned k = 0; k < NumPick; ++k) {
      unsigned EIdx = static_cast<unsigned>(nextRand(rng) % kNumCompoundExprs);
      if (std::find(UsedComp.begin(), UsedComp.end(), EIdx) != UsedComp.end()) continue;
      UsedComp.push_back(EIdx);
      int Coeff = ((nextRand(rng) & 1ULL) == 0) ? 1 : -1;
      if ((nextRand(rng) % 4ULL) == 0) Coeff *= 2;
      Terms.push_back({true, EIdx, Coeff});
      for (int r = 0; r < 8; ++r) {
        int xv = (r >> 2) & 1;
        int yv = (r >> 1) & 1;
        int zv = r & 1;
        Rem[r] -= Coeff * evalCompoundBit(EIdx, xv, yv, zv);
      }
    }

    int a0 = Rem[0];
    int a1 = Rem[1] - Rem[0];
    int a2 = Rem[2] - Rem[0];
    int a3 = Rem[3] - Rem[2] - Rem[1] + Rem[0];
    int a4 = Rem[4] - Rem[0];
    int a5 = Rem[5] - Rem[4] - Rem[1] + Rem[0];
    int a6 = Rem[6] - Rem[4] - Rem[2] + Rem[0];
    int a7 = Rem[7] - Rem[6] - Rem[5] - Rem[3] + Rem[4] + Rem[2] + Rem[1] - Rem[0];
    std::array<int, 8> Alpha = {a0, a1, a2, a3, a4, a5, a6, a7};

    for (unsigned j = 0; j < 8; ++j) {
      if (Alpha[j] != 0) {
        Terms.push_back({false, j, Alpha[j]});
      }
    }

    if (Terms.size() < 5 || Terms.size() > 9) continue;

    bool Valid = true;
    for (int r = 0; r < 8; ++r) {
      int Sum = 0;
      int xv = (r >> 2) & 1;
      int yv = (r >> 1) & 1;
      int zv = r & 1;
      for (const ChosenTerm &T : Terms) {
        int bit = 0;
        if (T.isCompound) {
          bit = evalCompoundBit(T.idx, xv, yv, zv);
        } else {
          switch (T.idx) {
          case 0: bit = 1; break;
          case 1: bit = zv; break;
          case 2: bit = yv; break;
          case 3: bit = yv & zv; break;
          case 4: bit = xv; break;
          case 5: bit = xv & zv; break;
          case 6: bit = xv & yv; break;
          default: bit = xv & yv & zv; break;
          }
        }
        Sum += T.coeff * bit;
      }
      if (Sum != Target[r]) {
        Valid = false;
        break;
      }
    }
    if (!Valid) continue;

    size_t SplitIdx = (Terms.size() - 1) / 2;
    for (unsigned shuf = 0; shuf < 64; ++shuf) {
      for (size_t i = Terms.size() - 1; i > 0; --i) {
        size_t j = static_cast<size_t>(nextRand(rng) % (i + 1));
        std::swap(Terms[i], Terms[j]);
      }
      if (splitHidesBothHalves(Terms, SplitIdx)) {
        BestTerms = std::move(Terms);
        BarrierIdx = SplitIdx;
        break;
      }
    }
  }

  if (BestTerms.empty()) return nullptr;

  Type *Ty = X->getType();

  unsigned QForm = static_cast<unsigned>(nextRand(rng) % 4u);
  bool QFlipSign = (nextRand(rng) & 1ULL) != 0ULL;
  auto buildNonlinearBias = [&](bool AltForm) -> Value * {
    Value *XIn = AltForm ? insertOpaqueBarrier(B, M, X, "kw.m3.qx") : X;
    Value *YIn = AltForm ? insertOpaqueBarrier(B, M, Y, "kw.m3.qy") : Y;
    Value *ZIn = AltForm ? insertOpaqueBarrier(B, M, Z, "kw.m3.qz") : Z;
    Value *U = nullptr;
    Value *V = nullptr;
    switch (QForm) {
    case 0:
      U = B.CreateXor(XIn, ZIn, "kw.m3.qu");
      V = U;
      break;
    case 1:
      U = B.CreateOr(XIn, ZIn, "kw.m3.qu");
      V = B.CreateXor(YIn, ZIn, "kw.m3.qv");
      break;
    case 2:
      U = B.CreateXor(XIn, YIn, "kw.m3.qu");
      V = B.CreateOr(XIn, ZIn, "kw.m3.qv");
      break;
    default:
      U = B.CreateAdd(XIn, ZIn, "kw.m3.qu");
      V = B.CreateOr(YIn, ConstantInt::get(Ty, 1), "kw.m3.qv");
      break;
    }
    return B.CreateMul(U, V, "kw.m3.q");
  };

  auto emitRange = [&](size_t lo, size_t hi, Value *HeadBias, bool SubBias) -> Value * {
    Value *Acc = SubBias ? B.CreateNeg(HeadBias, "kw.m3.qn") : HeadBias;
    for (size_t i = lo; i <= hi && i < BestTerms.size(); ++i) {
      const ChosenTerm &T = BestTerms[i];
      Value *TermVal = T.isCompound ? emitCompoundExpr(B, T.idx, X, Y, Z)
                                    : emitBasisTerm(B, T.idx, X, Y, Z);
      int c = T.coeff;
      if (c == 1) {
        Acc = B.CreateAdd(Acc, TermVal, "kw.m3.add");
      } else if (c == -1) {
        Acc = B.CreateSub(Acc, TermVal, "kw.m3.sub");
      } else if (c == 2) {
        Acc = B.CreateAdd(Acc, B.CreateShl(TermVal, ConstantInt::get(Ty, 1), "kw.m3.sh2"),
                          "kw.m3.a2");
      } else if (c == -2) {
        Acc = B.CreateSub(Acc, B.CreateShl(TermVal, ConstantInt::get(Ty, 1), "kw.m3.sh2"),
                          "kw.m3.s2");
      } else if (c > 0) {
        Acc = B.CreateAdd(
            Acc, B.CreateMul(TermVal, ConstantInt::get(Ty, static_cast<uint64_t>(c)), "kw.m3.cm"),
            "kw.m3.ap");
      } else {
        Acc = B.CreateSub(
            Acc, B.CreateMul(TermVal, ConstantInt::get(Ty, static_cast<uint64_t>(-c)), "kw.m3.cm"),
            "kw.m3.sm");
      }
    }
    return Acc;
  };

  Value *QPre = buildNonlinearBias(false);
  Value *Pre = emitRange(0, BarrierIdx, QPre, QFlipSign);
  Value *PreB = bounceThroughScratch(B, M, Pre, Z, MbaScratch, rng);
  Value *QPost = buildNonlinearBias(true);
  Value *Post = emitRange(BarrierIdx + 1, BestTerms.size() - 1, QPost, !QFlipSign);
  Value *PostB = bounceThroughScratch(B, M, Post, X, MbaScratch, rng);
  return B.CreateAdd(PreB, PostB, "kw.m3.fin");
}

static Value *harvestDominatingZ(IRBuilder<> &B, Module &M, Function &F, BasicBlock *CurBB,
                                 const DominatorTree &DT, Type *TargetTy, Value *Avoid0,
                                 Value *Avoid1, RuntimeKeyPool *Pool, bool AllowPoolKeys,
                                 std::mt19937_64 &rng) {
  SmallVector<Value *, 16> Cands;
  bool IsVec = TargetTy->isVectorTy();

  for (Argument &Arg : F.args()) {
    if (&Arg == Avoid0 || &Arg == Avoid1) continue;
    if (IsVec) {
      if (Arg.getType() == TargetTy) Cands.push_back(&Arg);
    } else if (Arg.getType()->isIntegerTy()) {
      unsigned W = Arg.getType()->getIntegerBitWidth();
      if (W >= 8 && W <= 64) Cands.push_back(&Arg);
    }
  }

  if (const DomTreeNode *CurNode = DT.getNode(CurBB)) {
    for (BasicBlock &BB : F) {
      if (&BB == CurBB) continue;
      const DomTreeNode *BBNode = DT.getNode(&BB);
      if (!BBNode || !DT.properlyDominates(BBNode, CurNode)) continue;
      for (Instruction &I : BB) {
        if (&I == Avoid0 || &I == Avoid1) continue;
        if (I.isTerminator() || isa<InvokeInst>(&I) || isa<CallBrInst>(&I)) continue;
        if (I.getName().starts_with("kw.")) continue;
        if (IsVec) {
          if (I.getType() == TargetTy) Cands.push_back(&I);
        } else if (I.getType()->isIntegerTy()) {
          unsigned W = I.getType()->getIntegerBitWidth();
          if (W >= 8 && W <= 64) Cands.push_back(&I);
        }
        if (Cands.size() >= 16) break;
      }
      if (Cands.size() >= 16) break;
    }
  }

  Value *BaseZ = nullptr;
  if (!Cands.empty()) {
    Value *Picked = Cands[nextRand(rng) % Cands.size()];
    if (Picked->getType() == TargetTy) {
      BaseZ = Picked;
    } else if (!IsVec && Picked->getType()->isIntegerTy() && TargetTy->isIntegerTy()) {
      BaseZ = B.CreateZExtOrTrunc(Picked, TargetTy, "kw.m3.z");
    }
  }

  if (!IsVec && Pool && Pool->PoolGV && AllowPoolKeys && TargetTy->isIntegerTy()) {
    unsigned W = TargetTy->getIntegerBitWidth();
    if (W >= 8 && W <= 64 && (!BaseZ || (nextRand(rng) % 10ULL) < 7ULL)) {
      unsigned Slot = static_cast<unsigned>(nextRand(rng) % RuntimeKeyPool::kNumSlots);
      Value *K64 = loadKeyPoolSlot(B, M, *Pool, Slot, "kw.m3.kp");
      Value *KT = (W == 64) ? K64 : B.CreateTrunc(K64, TargetTy, "kw.m3.kt");
      if (BaseZ) {
        return B.CreateXor(BaseZ, KT, "kw.m3.zk");
      }
      return KT;
    }
  }

  return BaseZ;
}

struct FullQuadKey {
  unsigned bits;
  uint64_t a0;
  uint64_t a1;
  uint64_t invA1;
  uint64_t a2;
  uint64_t twoA2;
};

static FullQuadKey makeFullQuadKey(unsigned Bits, std::mt19937_64 &rng) {
  uint64_t Mask = (Bits == 64) ? ~0ULL : ((1ULL << Bits) - 1ULL);
  FullQuadKey K{};
  K.bits = Bits;
  K.a0 = (nextRand(rng) | 1ULL) & Mask;
  K.a1 = (nextRand(rng) | 1ULL) & Mask;
  K.invA1 = modInv64(K.a1) & Mask;
  K.a2 = ((nextRand(rng) & ~3ULL) | 4ULL) & Mask;
  K.twoA2 = (K.a2 << 1) & Mask;
  return K;
}

static Value *encodeFullQuad(IRBuilder<> &B, Module &M, Value *X, const FullQuadKey &K) {
  Type *Ty = X->getType();
  Value *Inner = B.CreateAdd(ConstantInt::get(Ty, K.a1),
                             B.CreateMul(X, ConstantInt::get(Ty, K.a2), "kw.fq.m2"), "kw.fq.i");
  Value *Enc = B.CreateAdd(ConstantInt::get(Ty, K.a0), B.CreateMul(X, Inner, "kw.fq.m1"),
                           "kw.fq.e");
  return insertOpaqueBarrier(B, M, Enc, "kw.fq.eb");
}

static Value *decodeFullQuad(IRBuilder<> &B, Module &M, Value *Y, const FullQuadKey &K,
                             AllocaInst *MbaScratch, std::mt19937_64 &rng) {
  Type *Ty = Y->getType();
  Constant *CA0 = ConstantInt::get(Ty, K.a0);
  Constant *CA1 = ConstantInt::get(Ty, K.a1);
  Constant *CA2 = ConstantInt::get(Ty, K.a2);
  Constant *C2A2 = ConstantInt::get(Ty, K.twoA2);
  Constant *CInvA1 = ConstantInt::get(Ty, K.invA1);
  Constant *CTwo = ConstantInt::get(Ty, 2);

  Value *U = B.CreateMul(B.CreateSub(Y, CA0, "kw.fq.du"), CInvA1, "kw.fq.u0");
  Value *V = CInvA1;
  unsigned Steps = (K.bits <= 16) ? 3u : ((K.bits <= 32) ? 4u : 5u);
  for (unsigned s = 0; s < Steps; ++s) {
    Value *Df = B.CreateAdd(CA1, B.CreateMul(C2A2, U, "kw.fq.dm"), "kw.fq.df");
    Value *DfV = B.CreateMul(Df, V, "kw.fq.dv");
    V = B.CreateMul(V, B.CreateSub(CTwo, DfV, "kw.fq.vr"), "kw.fq.v");
    Value *Pu = B.CreateAdd(CA0, B.CreateMul(U, B.CreateAdd(CA1, B.CreateMul(U, CA2, "kw.fq.p2"),
                                                            "kw.fq.p1"),
                                             "kw.fq.p0"),
                            "kw.fq.pu");
    Value *Err = B.CreateSub(Pu, Y, "kw.fq.err");
    U = B.CreateSub(U, B.CreateMul(Err, V, "kw.fq.corr"), "kw.fq.u");
    if (s == Steps / 2u) {
      U = bounceThroughScratch(B, M, U, Y, MbaScratch, rng);
    }
  }
  return U;
}

struct ArxBijectionKey {
  unsigned shift1;
  unsigned shift2;
  uint64_t mul1;
  uint64_t invMul1;
  uint64_t add1;
  uint64_t mul2;
  uint64_t invMul2;
  uint64_t add2;
};

static ArxBijectionKey makeArxBijectionKey(unsigned Bits, std::mt19937_64 &rng) {
  uint64_t Mask = (Bits == 64) ? ~0ULL : ((1ULL << Bits) - 1ULL);
  unsigned Half = Bits / 2u;
  unsigned Extra = std::max(1u, Bits / 4u);
  ArxBijectionKey K{};
  K.shift1 = Half + static_cast<unsigned>(nextRand(rng) % Extra);
  K.shift2 = Half + static_cast<unsigned>(nextRand(rng) % Extra);
  if (Extra > 1 && K.shift2 == K.shift1) {
    K.shift2 = Half + ((K.shift1 - Half + 1u) % Extra);
  }
  K.mul1 = (nextRand(rng) | 1ULL) & Mask;
  K.invMul1 = modInv64(K.mul1) & Mask;
  K.add1 = (nextRand(rng) | 1ULL) & Mask;
  K.mul2 = (nextRand(rng) | 1ULL) & Mask;
  K.invMul2 = modInv64(K.mul2) & Mask;
  K.add2 = (nextRand(rng) | 1ULL) & Mask;
  return K;
}

static Value *encodeArxBijection(IRBuilder<> &B, Module &M, Value *X, const ArxBijectionKey &K) {
  Type *Ty = X->getType();
  Value *X1 = B.CreateXor(X, B.CreateLShr(X, ConstantInt::get(Ty, K.shift1), "kw.ax.s1"),
                          "kw.ax.x1");
  Value *R1 = insertOpaqueBarrier(
      B, M,
      B.CreateAdd(B.CreateMul(X1, ConstantInt::get(Ty, K.mul1), "kw.ax.m1"),
                  ConstantInt::get(Ty, K.add1), "kw.ax.r1"),
      "kw.ax.b1");
  Value *X2 = B.CreateXor(R1, B.CreateLShr(R1, ConstantInt::get(Ty, K.shift2), "kw.ax.s2"),
                          "kw.ax.x2");
  Value *Enc = B.CreateAdd(B.CreateMul(X2, ConstantInt::get(Ty, K.mul2), "kw.ax.m2"),
                           ConstantInt::get(Ty, K.add2), "kw.ax.e");
  return insertOpaqueBarrier(B, M, Enc, "kw.ax.eb");
}

static Value *decodeArxBijection(IRBuilder<> &B, Value *Y, const ArxBijectionKey &K) {
  Type *Ty = Y->getType();
  Value *U2 = B.CreateMul(B.CreateSub(Y, ConstantInt::get(Ty, K.add2), "kw.ax.du2"),
                          ConstantInt::get(Ty, K.invMul2), "kw.ax.u2");
  Value *R1 = B.CreateXor(U2, B.CreateLShr(U2, ConstantInt::get(Ty, K.shift2), "kw.ax.ds2"),
                          "kw.ax.dr1");
  Value *U1 = B.CreateMul(B.CreateSub(R1, ConstantInt::get(Ty, K.add1), "kw.ax.du1"),
                          ConstantInt::get(Ty, K.invMul1), "kw.ax.u1");
  return B.CreateXor(U1, B.CreateLShr(U1, ConstantInt::get(Ty, K.shift1), "kw.ax.ds1"), "kw.ax.d");
}

static unsigned encodePersistentChains(Function &F, Module &M, unsigned densityPct,
                                       const DominatorTree &DT, AllocaInst *MbaScratch,
                                       unsigned UserMdKind, bool HasUserTags,
                                       std::mt19937_64 &rng) {
  unsigned EncodedOps = 0;

  auto isUserCandidate = [&](const Instruction *I) -> bool {
    if (HasUserTags) return I->getMetadata(UserMdKind) != nullptr;
    return !I->getName().starts_with("kw.");
  };

  struct PlannedChain {
    SmallVector<BinaryOperator *, 6> Ops;
    Type *Ty = nullptr;
    unsigned Bits = 0;
    bool IsAddSub = false;
  };

  std::vector<PlannedChain> Planned;
  SmallPtrSet<Instruction *, 32> Consumed;

  for (BasicBlock &BB : F) {
    if (!DT.isReachableFromEntry(&BB)) continue;
    SmallVector<BinaryOperator *, 32> Candidates;
    for (Instruction &I : BB) {
      if (auto *BO = dyn_cast<BinaryOperator>(&I)) {
        Candidates.push_back(BO);
      }
    }

    for (BinaryOperator *Start : Candidates) {
      if (Consumed.count(Start)) continue;
      if (!isUserCandidate(Start)) continue;
      if (Start->getOperand(0) == Start || Start->getOperand(1) == Start) continue;
      Type *Ty = Start->getType();
      if (!Ty->isIntegerTy()) continue;
      unsigned Bits = Ty->getIntegerBitWidth();
      if (Bits != 16 && Bits != 32 && Bits != 64) continue;
      if (isa<UndefValue>(Start->getOperand(0)) || isa<UndefValue>(Start->getOperand(1))) continue;

      unsigned Op0 = Start->getOpcode();
      bool IsAddSub = (Op0 == Instruction::Add || Op0 == Instruction::Sub);
      bool IsXor = (Op0 == Instruction::Xor);
      if (!IsAddSub && !IsXor) continue;
      if ((nextRand(rng) % 100ULL) >= densityPct) continue;

      SmallVector<BinaryOperator *, 6> Chain;
      SmallPtrSet<BinaryOperator *, 8> InChain;
      Chain.push_back(Start);
      InChain.insert(Start);
      BinaryOperator *Cur = Start;

      while (Chain.size() < 5 && Cur->hasOneUse()) {
        auto *NextBO = dyn_cast<BinaryOperator>(*Cur->user_begin());
        if (!NextBO || NextBO->getParent() != &BB || Consumed.count(NextBO) ||
            InChain.count(NextBO) || !isUserCandidate(NextBO)) {
          break;
        }
        if (NextBO->getOperand(0) == NextBO || NextBO->getOperand(1) == NextBO) break;
        if (NextBO->getType() != Ty) break;
        if (isa<UndefValue>(NextBO->getOperand(0)) || isa<UndefValue>(NextBO->getOperand(1))) break;
        unsigned NOp = NextBO->getOpcode();
        if (IsAddSub && (NOp != Instruction::Add && NOp != Instruction::Sub)) break;
        if (IsXor && NOp != Instruction::Xor) break;
        Chain.push_back(NextBO);
        InChain.insert(NextBO);
        Cur = NextBO;
      }

      if (Chain.size() < 2) continue;
      for (BinaryOperator *BO : Chain) Consumed.insert(BO);
      Planned.push_back({std::move(Chain), Ty, Bits, IsAddSub});
    }
  }

  for (PlannedChain &PC : Planned) {
    SmallVector<BinaryOperator *, 6> &Chain = PC.Ops;
    Type *Ty = PC.Ty;
    unsigned Bits = PC.Bits;
    bool IsAddSub = PC.IsAddSub;
    uint64_t Mask = (Bits == 64) ? ~0ULL : ((1ULL << Bits) - 1ULL);

    if (IsAddSub) {
      uint64_t AffA = (nextRand(rng) | 1ULL) & Mask;
      uint64_t InvA = modInv64(AffA) & Mask;
      uint64_t AffB = (nextRand(rng) | 1ULL) & Mask;
      Constant *CA = ConstantInt::get(Ty, AffA);
      Constant *CInvA = ConstantInt::get(Ty, InvA);
      Constant *CB = ConstantInt::get(Ty, AffB);

      bool UseQuadBoundary = (nextRand(rng) & 1ULL) == 0;
      FullQuadKey QKey = makeFullQuadKey(Bits, rng);
      ArxBijectionKey AKey = makeArxBijectionKey(Bits, rng);
      uint64_t MaskSalt = (nextRand(rng) | 1ULL) & Mask;

      auto encInput = [&](IRBuilder<> &B, Value *V) -> Value * {
        Value *E = B.CreateAdd(B.CreateMul(V, CA, "kw.ch.am"), CB, "kw.ch.ae");
        if (!isa<ConstantInt>(V)) {
          return bounceThroughScratch(B, M, E, V, MbaScratch, rng);
        }
        return insertOpaqueBarrier(B, M, E, "kw.ch.ab");
      };

      Value *EncPrev = nullptr;
      Value *EncodedMask = nullptr;
      bool MaskSignPos = true;

      for (size_t idx = 0; idx < Chain.size(); ++idx) {
        BinaryOperator *BO = Chain[idx];
        IRBuilder<> B(BO);
        Value *L = BO->getOperand(0);
        Value *R = BO->getOperand(1);
        Value *EL = nullptr;
        Value *ER = nullptr;
        bool PrevOnRight = false;

        if (idx == 0) {
          Value *LiveMask = B.CreateXor(L, ConstantInt::get(Ty, MaskSalt), "kw.ch.lm");
          EncodedMask = UseQuadBoundary ? encodeFullQuad(B, M, LiveMask, QKey)
                                        : encodeArxBijection(B, M, LiveMask, AKey);
          EL = B.CreateAdd(encInput(B, L), LiveMask, "kw.ch.elm");
          ER = encInput(B, R);
        } else {
          BinaryOperator *PrevBO = Chain[idx - 1];
          if (L == PrevBO) {
            EL = EncPrev;
            ER = encInput(B, R);
          } else {
            EL = encInput(B, L);
            ER = EncPrev;
            PrevOnRight = true;
          }
        }

        if (BO->getOpcode() == Instruction::Add) {
          EncPrev = B.CreateSub(B.CreateAdd(EL, ER, "kw.ch.s"), CB, "kw.ch.ea");
        } else {
          EncPrev = B.CreateAdd(B.CreateSub(EL, ER, "kw.ch.d"), CB, "kw.ch.es");
          if (PrevOnRight) {
            MaskSignPos = !MaskSignPos;
          }
        }
        if (idx + 1 < Chain.size()) {
          EncPrev = bounceThroughScratch(B, M, EncPrev, L, MbaScratch, rng);
        }
      }

      BinaryOperator *Sink = Chain.back();
      IRBuilder<> SB(Sink);
      Value *BouncedMask = bounceThroughScratch(SB, M, EncodedMask, EncPrev, MbaScratch, rng);
      Value *RecMask = UseQuadBoundary ? decodeFullQuad(SB, M, BouncedMask, QKey, MbaScratch, rng)
                                       : decodeArxBijection(SB, BouncedMask, AKey);
      Value *BouncedEnc = bounceThroughScratch(SB, M, EncPrev, RecMask, MbaScratch, rng);
      Value *Unmasked = MaskSignPos ? SB.CreateSub(BouncedEnc, RecMask, "kw.ch.um")
                                    : SB.CreateAdd(BouncedEnc, RecMask, "kw.ch.um");
      Value *Decoded =
          SB.CreateMul(SB.CreateSub(Unmasked, CB, "kw.ch.du"), CInvA, "kw.ch.dec");
      Sink->replaceAllUsesWith(Decoded);
      for (auto It = Chain.rbegin(); It != Chain.rend(); ++It) {
        if ((*It)->use_empty()) (*It)->eraseFromParent();
      }
      EncodedOps += static_cast<unsigned>(Chain.size());
    } else {
      auto splitVal = [&](IRBuilder<> &B, Value *V) -> std::pair<Value *, Value *> {
        uint64_t RMask = (nextRand(rng) | 1ULL) & Mask;
        Value *S1 = insertOpaqueBarrier(B, M, ConstantInt::get(Ty, RMask), "kw.sh.r");
        Value *S0 = insertOpaqueBarrier(B, M, B.CreateXor(V, S1, "kw.sh.x"), "kw.sh.s0");
        return {S0, S1};
      };

      std::pair<Value *, Value *> CurShare{nullptr, nullptr};
      for (size_t idx = 0; idx < Chain.size(); ++idx) {
        BinaryOperator *BO = Chain[idx];
        IRBuilder<> B(BO);
        Value *L = BO->getOperand(0);
        Value *R = BO->getOperand(1);
        std::pair<Value *, Value *> LS, RS;
        if (idx == 0) {
          LS = splitVal(B, L);
          RS = splitVal(B, R);
        } else {
          BinaryOperator *PrevBO = Chain[idx - 1];
          if (L == PrevBO) {
            LS = CurShare;
            RS = splitVal(B, R);
          } else {
            LS = splitVal(B, L);
            RS = CurShare;
          }
        }
        Value *N0 = B.CreateXor(LS.first, RS.first, "kw.sh.n0");
        Value *N1 = B.CreateXor(LS.second, RS.second, "kw.sh.n1");
        CurShare = {N0, N1};
      }

      BinaryOperator *Sink = Chain.back();
      IRBuilder<> SB(Sink);
      Value *Bounced0 = bounceThroughScratch(SB, M, CurShare.first, CurShare.second, MbaScratch, rng);
      Value *Decoded = SB.CreateXor(Bounced0, CurShare.second, "kw.sh.dec");
      Sink->replaceAllUsesWith(Decoded);
      for (auto It = Chain.rbegin(); It != Chain.rend(); ++It) {
        if ((*It)->use_empty()) (*It)->eraseFromParent();
      }
      EncodedOps += static_cast<unsigned>(Chain.size());
    }
  }

  return EncodedOps;
}

}

unsigned runMbaSubstitution(Function &F, Module &M, unsigned densityPct, unsigned depth,
                            std::mt19937_64 &rng, RuntimeKeyPool *Pool, bool AllowPoolKeys) {
  if (densityPct == 0 || depth == 0) return 0;

  constexpr unsigned kMaxSubsPerFunction = 768;
  unsigned TotalSubs = 0;

  DominatorTree DT(F);

  unsigned UserMdKind = M.getContext().getMDKindID("kw.u");
  unsigned NoMbaMdKind = M.getContext().getMDKindID("kw.nomba");
  bool HasUserTags = false;
  SmallPtrSet<Instruction *, 32> PreMbaOps;
  for (BasicBlock &BB : F) {
    for (Instruction &I : BB) {
      if (I.getMetadata(UserMdKind) != nullptr) {
        HasUserTags = true;
      }
      if (isa<BinaryOperator>(I)) {
        PreMbaOps.insert(&I);
      }
    }
  }

  auto isUserOp = [&](const Instruction &I) -> bool {
    if (HasUserTags) return I.getMetadata(UserMdKind) != nullptr;
    return !I.getName().starts_with("kw.");
  };

  AllocaInst *MbaScratch = nullptr;
  auto ensureMbaScratch = [&]() -> AllocaInst * {
    if (MbaScratch || F.empty() || F.isPresplitCoroutine()) return MbaScratch;
    BasicBlock &Entry = F.getEntryBlock();
    IRBuilder<> EB(&Entry, Entry.getFirstInsertionPt());
    Type *I64 = Type::getInt64Ty(M.getContext());
    MbaScratch = EB.CreateAlloca(ArrayType::get(I64, 4), nullptr, "kw.m3.mem");
    MbaScratch->setAlignment(Align(16));
    return MbaScratch;
  };

  TotalSubs += encodePersistentChains(F, M, std::min(densityPct, 75u), DT, ensureMbaScratch(),
                                      UserMdKind, HasUserTags, rng);

  {
    std::vector<SelectInst *> Selects;
    std::vector<BinaryOperator *> ConstMuls;
    std::vector<GetElementPtrInst *> DynGeps;

    for (BasicBlock &BB : F) {
      if (!DT.isReachableFromEntry(&BB)) continue;
      for (Instruction &I : BB) {
        if (!isUserOp(I)) continue;
        if (auto *SI = dyn_cast<SelectInst>(&I)) {
          Type *Ty = SI->getType();
          if (Ty->isIntegerTy() && !Ty->isIntegerTy(1) && Ty->getIntegerBitWidth() <= 64 &&
              SI->getCondition() != SI && SI->getTrueValue() != SI && SI->getFalseValue() != SI &&
              !isa<UndefValue>(SI->getTrueValue()) && !isa<UndefValue>(SI->getFalseValue()) &&
              (nextRand(rng) % 100ULL) < densityPct) {
            Selects.push_back(SI);
          }
        } else if (auto *BO = dyn_cast<BinaryOperator>(&I)) {
          if (BO->getOpcode() == Instruction::Mul && BO->getOperand(0) != BO &&
              BO->getOperand(1) != BO && BO->getType()->isIntegerTy() &&
              !BO->getType()->isIntegerTy(1) && BO->getType()->getIntegerBitWidth() <= 64 &&
              (nextRand(rng) % 100ULL) < densityPct) {
            if (auto *CI = dyn_cast<ConstantInt>(BO->getOperand(1))) {
              if (!CI->isZero() && !CI->isOne() && !CI->isMinusOne()) {
                ConstMuls.push_back(BO);
              }
            }
          }
        } else if (auto *GEP = dyn_cast<GetElementPtrInst>(&I)) {
          if (!GEP->getType()->isVectorTy() && GEP->getNumIndices() == 1 &&
              GEP->getPointerOperand() != GEP &&
              (nextRand(rng) % 100ULL) < std::min(densityPct, 50u)) {
            Value *Idx = *GEP->idx_begin();
            if (Idx != GEP && !isa<ConstantInt>(Idx) && Idx->getType()->isIntegerTy() &&
                Idx->getType()->getIntegerBitWidth() >= 32 &&
                Idx->getType()->getIntegerBitWidth() <= 64) {
              DynGeps.push_back(GEP);
            }
          }
        }
      }
    }

    for (SelectInst *SI : Selects) {
      if (TotalSubs >= kMaxSubsPerFunction) break;
      IRBuilder<> B(SI);
      Type *Ty = SI->getType();
      Value *Cond = SI->getCondition();
      Value *A = SI->getTrueValue();
      Value *C = SI->getFalseValue();
      Value *Mask = bounceThroughScratch(B, M, B.CreateSExt(Cond, Ty, "kw.mba.sm"), C,
                                         ensureMbaScratch(), rng);
      Value *Diff = B.CreateXor(A, C, "kw.mba.sx");
      Value *Rep = B.CreateXor(C, B.CreateAnd(Mask, Diff, "kw.mba.sa"), "kw.mba.sel");
      SI->replaceAllUsesWith(Rep);
      SI->eraseFromParent();
      ++TotalSubs;
    }

    for (BinaryOperator *Mul : ConstMuls) {
      if (TotalSubs >= kMaxSubsPerFunction) break;
      IRBuilder<> B(Mul);
      Type *Ty = Mul->getType();
      unsigned Bits = Ty->getIntegerBitWidth();
      uint64_t Mask = (Bits == 64) ? ~0ULL : ((1ULL << Bits) - 1ULL);
      uint64_t CVal = cast<ConstantInt>(Mul->getOperand(1))->getZExtValue() & Mask;
      uint64_t C1 = (nextRand(rng) | 1ULL) & Mask;
      if (C1 == 0 || C1 == CVal) C1 = (CVal ^ 0x5Au) & Mask;
      uint64_t C2 = (CVal - C1) & Mask;
      if (C1 == 0 || C2 == 0) continue;

      Value *X = Mul->getOperand(0);
      Value *P1 = B.CreateMul(X, ConstantInt::get(Ty, C1), "kw.mba.m1");
      Value *P1Bar = bounceThroughScratch(B, M, P1, X, ensureMbaScratch(), rng);
      Value *P2 = B.CreateMul(X, ConstantInt::get(Ty, C2), "kw.mba.m2");
      Value *Sum = B.CreateAdd(P1Bar, P2, "kw.mba.msum");
      Mul->replaceAllUsesWith(Sum);
      Mul->eraseFromParent();
      ++TotalSubs;
    }

    unsigned GepBudget = 24;
    for (GetElementPtrInst *GEP : DynGeps) {
      if (TotalSubs >= kMaxSubsPerFunction || GepBudget == 0) break;
      IRBuilder<> B(GEP);
      Value *Idx = *GEP->idx_begin();
      Value *Z = harvestDominatingZ(B, M, F, GEP->getParent(), DT, Idx->getType(), Idx, nullptr,
                                    Pool, AllowPoolKeys, rng);
      if (!Z) continue;
      Value *ObfIdx = emitSynthesized3VarMba(B, M, Instruction::Add, Idx,
                                             ConstantInt::get(Idx->getType(), 0), Z,
                                             ensureMbaScratch(), rng);
      if (ObfIdx) {
        GEP->setOperand(1, ObfIdx);
        ++TotalSubs;
        --GepBudget;
      }
    }
  }

  SmallPtrSet<Instruction *, 32> PreRound0Snapshot;
  for (BasicBlock &BB : F) {
    for (Instruction &I : BB) {
      if (isa<BinaryOperator>(I)) {
        PreRound0Snapshot.insert(&I);
      }
    }
  }

  for (unsigned round = 0; round < depth && TotalSubs < kMaxSubsPerFunction; ++round) {
    std::vector<BinaryOperator *> userOps;
    std::vector<BinaryOperator *> obfOps;

    for (BasicBlock &BB : F) {
      if (!DT.isReachableFromEntry(&BB)) continue;
      for (Instruction &I : BB) {
        auto *BO = dyn_cast<BinaryOperator>(&I);
        if (!BO) continue;
        if (BO->getOperand(0) == BO || BO->getOperand(1) == BO) continue;
        Type *Ty = BO->getType();
        if (!Ty->isIntOrIntVectorTy() || isa<ScalableVectorType>(Ty)) continue;
        unsigned ScalarBits = Ty->getScalarSizeInBits();
        if (ScalarBits < 8 || ScalarBits > 64) continue;

        if (isa<UndefValue>(BO->getOperand(0)) || isa<UndefValue>(BO->getOperand(1))) {
          continue;
        }

        auto Op = BO->getOpcode();
        if (Op != Instruction::Add && Op != Instruction::Sub && Op != Instruction::Xor &&
            Op != Instruction::And && Op != Instruction::Or) {
          continue;
        }

        if (round == 0) {
          if (!PreMbaOps.count(BO)) continue;
          if (BO->getMetadata(NoMbaMdKind) != nullptr) continue;
          if (isUserOp(*BO)) {
            if ((nextRand(rng) % 100ULL) < densityPct) {
              userOps.push_back(BO);
            }
          } else {
            unsigned ObfProb = (densityPct >= 90u) ? 20u : std::max(6u, densityPct / 8u);
            if ((nextRand(rng) % 100ULL) < ObfProb) {
              obfOps.push_back(BO);
            }
          }
        } else {
          unsigned NestedProb = (round == 1) ? 10u : 6u;
          bool isMbaBorn = !PreRound0Snapshot.count(BO) ||
                           BO->getName().starts_with("kw.mba.") ||
                           BO->getName().starts_with("kw.m3.");
          if (isMbaBorn && (nextRand(rng) % 100ULL) < NestedProb) {
            obfOps.push_back(BO);
          }
        }
      }
    }

    std::vector<BinaryOperator *> worklist;
    unsigned Budget = kMaxSubsPerFunction - TotalSubs;
    worklist.reserve(Budget);
    for (BinaryOperator *BO : userOps) {
      if (worklist.size() >= Budget) break;
      worklist.push_back(BO);
    }
    unsigned ObfCap = (round == 0)
                          ? ((densityPct >= 90u) ? 96u : 64u)
                          : ((round == 1) ? 36u : 24u);
    unsigned ObfAdded = 0;
    for (BinaryOperator *BO : obfOps) {
      if (worklist.size() >= Budget || ObfAdded >= ObfCap) break;
      worklist.push_back(BO);
      ++ObfAdded;
    }

    for (BinaryOperator *BO : worklist) {
      IRBuilder<> B(BO);
      Value *LHS = BO->getOperand(0);
      Value *RHS = BO->getOperand(1);
      Type *Ty = BO->getType();
      Value *Replacement = nullptr;

      bool Try3Var = (round == 0 && (nextRand(rng) % 100ULL) < 75ULL);
      if (Try3Var) {
        Value *Z = harvestDominatingZ(B, M, F, BO->getParent(), DT, Ty, LHS, RHS, Pool,
                                      AllowPoolKeys, rng);
        if (Z) {
          AllocaInst *Scratch = Ty->isVectorTy() ? nullptr : ensureMbaScratch();
          Replacement = emitSynthesized3VarMba(B, M, BO->getOpcode(), LHS, RHS, Z, Scratch, rng);
        }
      }

      if (!Replacement) {
        AllocaInst *Scratch = Ty->isVectorTy() ? nullptr : ensureMbaScratch();
        auto bar = [&](Value *V, const Twine &N) -> Value * {
          if (Scratch && !Ty->isVectorTy() && Ty->isIntegerTy() && Ty->getIntegerBitWidth() <= 64) {
            return bounceThroughScratch(B, M, V, RHS, Scratch, rng);
          }
          return insertOpaqueBarrier(B, M, V, N);
        };
        if (round >= 1 && !isa<ConstantInt>(LHS)) {
          LHS = bar(LHS, "kw.mba.rl");
        }
        switch (BO->getOpcode()) {
        case Instruction::Add: {
          unsigned v = static_cast<unsigned>(nextRand(rng) % 3u);
          if (v == 0) {
            Value *XorV = B.CreateXor(LHS, RHS, "kw.mba.x");
            Value *AndV = B.CreateAnd(LHS, RHS, "kw.mba.a");
            Value *ShlV = B.CreateShl(AndV, ConstantInt::get(Ty, 1), "kw.mba.s");
            Replacement = B.CreateAdd(bar(XorV, "kw.mba.b"), ShlV, "kw.mba.add0");
          } else if (v == 1) {
            Value *OrV = B.CreateOr(LHS, RHS, "kw.mba.o");
            Value *AndV = B.CreateAnd(LHS, RHS, "kw.mba.a");
            Replacement = B.CreateAdd(bar(OrV, "kw.mba.b"), AndV, "kw.mba.add1");
          } else {
            Value *OrV = B.CreateOr(LHS, RHS, "kw.mba.o");
            Value *ShlV = B.CreateShl(OrV, ConstantInt::get(Ty, 1), "kw.mba.s");
            Value *XorV = B.CreateXor(LHS, RHS, "kw.mba.x");
            Replacement = B.CreateSub(bar(ShlV, "kw.mba.b"), XorV, "kw.mba.add2");
          }
          break;
        }
        case Instruction::Sub: {
          unsigned v = static_cast<unsigned>(nextRand(rng) % 3u);
          if (v == 0) {
            Value *XorV = B.CreateXor(LHS, RHS, "kw.mba.x");
            Value *NotL = B.CreateNot(LHS, "kw.mba.nl");
            Value *AndV = B.CreateAnd(NotL, RHS, "kw.mba.a");
            Value *ShlV = B.CreateShl(AndV, ConstantInt::get(Ty, 1), "kw.mba.s");
            Replacement = B.CreateSub(bar(XorV, "kw.mba.b"), ShlV, "kw.mba.sub1");
          } else if (v == 1) {
            Value *NotR = B.CreateNot(RHS, "kw.mba.nr");
            Value *NotL = B.CreateNot(LHS, "kw.mba.nl");
            Value *LTerm = B.CreateAnd(LHS, NotR, "kw.mba.lt");
            Value *RTerm = B.CreateAnd(NotL, RHS, "kw.mba.rt");
            Replacement = B.CreateSub(bar(LTerm, "kw.mba.b"), RTerm, "kw.mba.sub2");
          } else {
            Value *NotR = B.CreateNot(RHS, "kw.mba.nr");
            Value *OnlyL = B.CreateAnd(LHS, NotR, "kw.mba.ol");
            Value *ShlV = B.CreateShl(OnlyL, ConstantInt::get(Ty, 1), "kw.mba.s");
            Value *XorV = B.CreateXor(LHS, RHS, "kw.mba.x");
            Replacement = B.CreateSub(bar(ShlV, "kw.mba.b"), XorV, "kw.mba.sub3");
          }
          break;
        }
        case Instruction::Xor: {
          unsigned v = static_cast<unsigned>(nextRand(rng) % 4u);
          if (v == 0) {
            Value *OrV = B.CreateOr(LHS, RHS, "kw.mba.o");
            Value *AndV = B.CreateAnd(LHS, RHS, "kw.mba.a");
            Replacement = B.CreateSub(bar(OrV, "kw.mba.b"), AndV, "kw.mba.xor0");
          } else if (v == 1) {
            Value *SumV = B.CreateAdd(LHS, RHS, "kw.mba.sum");
            Value *AndV = B.CreateAnd(LHS, RHS, "kw.mba.a");
            Value *ShlV = B.CreateShl(AndV, ConstantInt::get(Ty, 1), "kw.mba.s");
            Replacement = B.CreateSub(bar(SumV, "kw.mba.b"), ShlV, "kw.mba.xor1");
          } else if (v == 2) {
            Value *NotL = B.CreateNot(LHS, "kw.mba.nl");
            Value *NotR = B.CreateNot(RHS, "kw.mba.nr");
            Value *T1 = B.CreateAnd(NotL, RHS, "kw.mba.t1");
            Value *T2 = B.CreateAnd(LHS, NotR, "kw.mba.t2");
            Replacement = B.CreateOr(bar(T1, "kw.mba.b"), T2, "kw.mba.xor2");
          } else {
            Value *NotL = B.CreateNot(LHS, "kw.mba.nl");
            Value *NotR = B.CreateNot(RHS, "kw.mba.nr");
            Value *T1 = B.CreateAnd(NotL, RHS, "kw.mba.t1");
            Value *T2 = B.CreateAnd(LHS, NotR, "kw.mba.t2");
            Replacement = B.CreateAdd(bar(T1, "kw.mba.b"), T2, "kw.mba.xor3");
          }
          break;
        }
        case Instruction::And: {
          unsigned v = static_cast<unsigned>(nextRand(rng) % 4u);
          if (v == 0) {
            Value *OrV = B.CreateOr(LHS, RHS, "kw.mba.o");
            Value *XorV = B.CreateXor(LHS, RHS, "kw.mba.x");
            Replacement = B.CreateSub(bar(OrV, "kw.mba.b"), XorV, "kw.mba.and0");
          } else if (v == 1) {
            Value *SumV = B.CreateAdd(LHS, RHS, "kw.mba.sum");
            Value *OrV = B.CreateOr(LHS, RHS, "kw.mba.o");
            Replacement = B.CreateSub(bar(SumV, "kw.mba.b"), OrV, "kw.mba.and1");
          } else if (v == 2) {
            Value *NotL = B.CreateNot(LHS, "kw.mba.nl");
            Value *NotR = B.CreateNot(RHS, "kw.mba.nr");
            Value *OrV = B.CreateOr(NotL, NotR, "kw.mba.o");
            Replacement = B.CreateNot(bar(OrV, "kw.mba.b"), "kw.mba.and2");
          } else {
            Value *NotL = B.CreateNot(LHS, "kw.mba.nl");
            Value *OrV = B.CreateOr(NotL, RHS, "kw.mba.o");
            Replacement = B.CreateSub(bar(OrV, "kw.mba.b"), NotL, "kw.mba.and3");
          }
          break;
        }
        case Instruction::Or: {
          unsigned v = static_cast<unsigned>(nextRand(rng) % 4u);
          if (v == 0) {
            Value *XorV = B.CreateXor(LHS, RHS, "kw.mba.x");
            Value *AndV = B.CreateAnd(LHS, RHS, "kw.mba.a");
            Replacement = B.CreateAdd(bar(XorV, "kw.mba.b"), AndV, "kw.mba.or0");
          } else if (v == 1) {
            Value *SumV = B.CreateAdd(LHS, RHS, "kw.mba.sum");
            Value *AndV = B.CreateAnd(LHS, RHS, "kw.mba.a");
            Replacement = B.CreateSub(bar(SumV, "kw.mba.b"), AndV, "kw.mba.or1");
          } else if (v == 2) {
            Value *NotR = B.CreateNot(RHS, "kw.mba.nr");
            Value *OnlyL = B.CreateAnd(LHS, NotR, "kw.mba.ol");
            Replacement = B.CreateAdd(bar(OnlyL, "kw.mba.b"), RHS, "kw.mba.or2");
          } else {
            Value *NotL = B.CreateNot(LHS, "kw.mba.nl");
            Value *NotR = B.CreateNot(RHS, "kw.mba.nr");
            Value *AndV = B.CreateAnd(NotL, NotR, "kw.mba.a");
            Replacement = B.CreateNot(bar(AndV, "kw.mba.b"), "kw.mba.or3");
          }
          break;
        }
        default:
          break;
        }
      }

      if (Replacement) {
        BO->replaceAllUsesWith(Replacement);
        BO->eraseFromParent();
        ++TotalSubs;
      }
    }
  }

  return TotalSubs;
}

}
