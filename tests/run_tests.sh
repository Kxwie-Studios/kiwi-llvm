#!/usr/bin/env bash
set -euo pipefail

PLUGIN="${1:?usage: run_tests.sh <path/to/libKiwiLlvmPass.so|.dylib> [clang] [clang++] [opt]}"
CLANG="${2:-clang}"
CLANGXX="${3:-clang++}"
OPT="${4:-opt}"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMPDIR="$(mktemp -d)"
trap 'rm -rf "$TMPDIR"' EXIT

echo "=== kiwi-llvm v1.2.0 verification suite ==="
echo "plugin : $PLUGIN"
echo "clang  : $($CLANG --version | head -n 1)"
echo "opt    : $($OPT --version | head -n 1)"

"$CLANG" -O2 -fPIE "$SCRIPT_DIR/test_suite.c" -o "$TMPDIR/c_base"
"$CLANGXX" -O2 -fPIE -pthread -std=c++17 "$SCRIPT_DIR/test_cpp.cpp" -o "$TMPDIR/cpp_base"
"$TMPDIR/c_base" > "$TMPDIR/c_base.out"
"$TMPDIR/cpp_base" > "$TMPDIR/cpp_base.out"

"$CLANG" -O2 -S -emit-llvm "$SCRIPT_DIR/test_suite.c" -o "$TMPDIR/c_base.ll"
"$CLANGXX" -O2 -S -emit-llvm -std=c++17 "$SCRIPT_DIR/test_cpp.cpp" -o "$TMPDIR/cpp_base.ll"

for pass in kiwi-obf kiwi-split kiwi-str kiwi-bcf kiwi-cff kiwi-ibr kiwi-icall kiwi-gep kiwi-cmp kiwi-const kiwi-mba; do
  echo "[verify] opt -passes=\"verify,${pass},verify\" (C & C++)"
  KIWI_LLVM_SEED=202604 "$OPT" -load-pass-plugin="$PLUGIN" \
    -passes="verify,${pass},verify" -S "$TMPDIR/c_base.ll" -o "$TMPDIR/c_${pass}.ll"
  KIWI_LLVM_SEED=202604 "$OPT" -load-pass-plugin="$PLUGIN" \
    -passes="verify,${pass},verify" -S "$TMPDIR/cpp_base.ll" -o "$TMPDIR/cpp_${pass}.ll"
done

grep -q "kw.cff.dispatch" "$TMPDIR/c_kiwi-obf.ll"
grep -q "kw.cff.decoy" "$TMPDIR/c_kiwi-obf.ll"
grep -q "indirectbr " "$TMPDIR/c_kiwi-obf.ll"
grep -q "kw.icall.tbl." "$TMPDIR/c_kiwi-obf.ll"
grep -q "kw.gep.ptr" "$TMPDIR/c_kiwi-obf.ll"
grep -q "kw.cmp." "$TMPDIR/c_kiwi-obf.ll"
grep -q "kw.mba." "$TMPDIR/c_kiwi-obf.ll"
grep -q "kw.mba.pbar" "$TMPDIR/c_kiwi-obf.ll"
grep -q "__kiwi_str_stack_dec_" "$TMPDIR/c_kiwi-obf.ll"
grep -q "__kiwi_str_wipe_" "$TMPDIR/c_kiwi-obf.ll"
grep -q "__kiwi_key_init_" "$TMPDIR/c_kiwi-obf.ll"
grep -q "__kiwi_str_init_" "$TMPDIR/cpp_kiwi-obf.ll"
grep -q "__kiwi_key_init_" "$TMPDIR/cpp_kiwi-obf.ll"
grep -q "cmpxchg" "$TMPDIR/cpp_kiwi-obf.ll"
KIWI_LLVM_SEED=202604 KIWI_LLVM_STR_MODE=ctor "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-str,verify" -S "$TMPDIR/c_base.ll" -o "$TMPDIR/c_str_ctor.ll"
grep -q "__kiwi_str_init_" "$TMPDIR/c_str_ctor.ll"
grep -q "__kiwi_key_init_" "$TMPDIR/c_str_ctor.ll"

TRIPLE_LINE="$(grep -m 1 '^target triple =' "$TMPDIR/c_base.ll" || true)"
cat > "$TMPDIR/simd_ir.ll" << EOF
${TRIPLE_LINE}
define <4 x i32> @simd_poly_test(<4 x i32> %a, <4 x i32> %b) {
entry:
  %v0 = add <4 x i32> %a, %b
  %v1 = xor <4 x i32> %v0, %a
  %v2 = sub <4 x i32> %v1, %b
  %v3 = and <4 x i32> %v2, %v0
  %v4 = or <4 x i32> %v3, %v1
  %v5 = add <4 x i32> %v4, %v2
  %v6 = xor <4 x i32> %v5, %v3
  %v7 = sub <4 x i32> %v6, %v4
  %v8 = add <4 x i32> %v7, %v5
  %v9 = xor <4 x i32> %v8, %v6
  ret <4 x i32> %v9
}
EOF
KIWI_LLVM_SEED=202604 KIWI_LLVM_MBA_DENSITY=100 "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-mba,verify" -S "$TMPDIR/simd_ir.ll" -o "$TMPDIR/simd_mba.ll"
grep -qE '"=(x|w),0"' "$TMPDIR/simd_mba.ll"
echo "[ok] IR verified for all 10 passes (runtime key ctor, SIMD barriers, CFF+decoys, IBR, ICall, GEP, CMP, poly-MBA, stack-wipe + atomic ctor strings)"

KIWI_LLVM_SEED=202604 "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-obf,verify,kiwi-obf,verify" -S "$TMPDIR/c_base.ll" -o "$TMPDIR/c_idem.ll"
KIWI_LLVM_SEED=202604 "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-str,verify,kiwi-str,verify" -S "$TMPDIR/c_base.ll" -o "$TMPDIR/c_str_idem.ll"
"$CLANG" -O2 -fPIE "$TMPDIR/c_str_idem.ll" -o "$TMPDIR/c_str_idem_bin"
"$TMPDIR/c_str_idem_bin" > "$TMPDIR/c_str_idem.out"
diff -u "$TMPDIR/c_base.out" "$TMPDIR/c_str_idem.out"
echo "[ok] Double-run idempotency passed"

cat > "$TMPDIR/edge_ir.ll" << 'EOF'
define i32 @dup_br_phi(i1 %c, i32 %a, i32 %b) {
entry:
  br i1 %c, label %mid, label %alt
alt:
  br label %merge
mid:
  br i1 %c, label %merge, label %merge
merge:
  %p = phi i32 [ %a, %alt ], [ %b, %mid ], [ %b, %mid ]
  ret i32 %p
}

define i32 @unreach_self_use(i32 %x) {
entry:
  %c = icmp eq i32 %x, 0
  br i1 %c, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
dead:
  %bad = add i32 %bad, 1
  br label %dead
}

define i32 @undef_mba(i32 %x) {
entry:
  %z = and i32 undef, 0
  %r = add i32 %x, %z
  ret i32 %r
}

define void @swifterr_fn(ptr swifterror %err) {
entry:
  br label %exit
exit:
  ret void
}
EOF

KIWI_LLVM_SEED=202604 "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-ibr,verify" -S "$TMPDIR/edge_ir.ll" -o "$TMPDIR/edge_ibr.ll"
KIWI_LLVM_SEED=202604 "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-cff,verify" -S "$TMPDIR/edge_ir.ll" -o "$TMPDIR/edge_cff.ll"
KIWI_LLVM_SEED=202604 "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-mba,verify" -S "$TMPDIR/edge_ir.ll" -o "$TMPDIR/edge_mba.ll"
KIWI_LLVM_SEED=202604 "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-obf,verify" -S "$TMPDIR/edge_ir.ll" -o "$TMPDIR/edge_obf.ll"
echo "[ok] Synthetic IR edge cases (dup-br PHI, unreachable self-use, undef MBA, swifterror) passed"

mkdir -p "$TMPDIR/dir_a" "$TMPDIR/dir_b"
cp "$TMPDIR/c_base.ll" "$TMPDIR/dir_a/unit.ll"
cp "$TMPDIR/c_base.ll" "$TMPDIR/dir_b/unit.ll"

KIWI_LLVM_SEED=202604 KIWI_LLVM_REPORT="$TMPDIR/report.json" "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-obf,verify" -S "$TMPDIR/dir_a/unit.ll" -o "$TMPDIR/det_a.ll"
KIWI_LLVM_SEED=202604 KIWI_LLVM_REPORT="$TMPDIR/multi.jsonl" "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-obf,verify" -S "$TMPDIR/dir_b/unit.ll" -o "$TMPDIR/det_b.ll"
KIWI_LLVM_SEED=999999 KIWI_LLVM_REPORT="$TMPDIR/multi.jsonl" "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-obf,verify" -S "$TMPDIR/dir_a/unit.ll" -o "$TMPDIR/det_c.ll"

grep -q '"indirect_calls":' "$TMPDIR/report.json"
grep -q '"geps_obfuscated":' "$TMPDIR/report.json"
grep -q '"cmps_obfuscated":' "$TMPDIR/report.json"
grep -q '"strings_stack":' "$TMPDIR/report.json"
if [ "$(wc -l < "$TMPDIR/multi.jsonl" | tr -d ' ')" -ne 2 ]; then
  echo "FAIL: JSONL multi-TU report expected 2 lines" >&2
  exit 1
fi
grep -v '^; ModuleID' "$TMPDIR/det_a.ll" > "$TMPDIR/det_a.norm.ll"
grep -v '^; ModuleID' "$TMPDIR/det_b.ll" > "$TMPDIR/det_b.norm.ll"
grep -v '^; ModuleID' "$TMPDIR/det_c.ll" > "$TMPDIR/det_c.norm.ll"
cmp -s "$TMPDIR/det_a.norm.ll" "$TMPDIR/det_b.norm.ll"
if cmp -s "$TMPDIR/det_a.norm.ll" "$TMPDIR/det_c.norm.ll"; then
  echo "FAIL: distinct KIWI_LLVM_SEED values produced identical IR" >&2
  exit 1
fi
echo "[ok] Cross-directory KIWI_LLVM_SEED determinism and JSON/JSONL reports verified"

KIWI_LLVM_SEED=202604 KIWI_LLVM_REPORT="$TMPDIR/icall_only.json" "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-icall,verify" -S "$TMPDIR/c_base.ll" -o "$TMPDIR/c_icall_only.ll"
if grep -q '"functions_obfuscated": 0,' "$TMPDIR/icall_only.json"; then
  echo "FAIL: kiwi-icall standalone reported functions_obfuscated=0" >&2
  exit 1
fi
echo "[ok] kiwi-icall standalone accounting verified"

cat > "$TMPDIR/shared_lib.c" << 'EOF'
#include <stdint.h>
__attribute__((visibility("default"), noinline))
uint64_t exported_mix(uint64_t a, uint64_t b) {
  uint64_t r = a ^ 0x13579BDF2468ACE0ULL;
  for (int i = 0; i < 8; ++i) {
    if ((r & 1ULL) != 0) r = (r + b) * 0x100000001B3ULL;
    else r = (r ^ b) + 0x9E3779B97F4A7C15ULL;
  }
  return r;
}
EOF
KIWI_LLVM_SEED=202604 "$CLANG" -O2 -fPIC -shared -fpass-plugin="$PLUGIN" \
  "$TMPDIR/shared_lib.c" -o "$TMPDIR/libtest_obf.so"
if command -v nm >/dev/null 2>&1; then
  if nm -g "$TMPDIR/libtest_obf.so" 2>/dev/null | grep -q "kw\.llvm\."; then
    echo "FAIL: internal kw.llvm.* symbol leaked into shared library exports" >&2
    exit 1
  fi
fi
echo "[ok] Shared library (-fPIC -shared) internal symbol hiding verified"

for preset in light balanced standard strong; do
  echo "[run] C preset=${preset} (-O2 -fPIE)"
  KIWI_LLVM_SEED=202604 KIWI_LLVM_PRESET="$preset" KIWI_LLVM_STATS=1 \
    "$CLANG" -O2 -fPIE -fpass-plugin="$PLUGIN" "$SCRIPT_DIR/test_suite.c" -o "$TMPDIR/c_${preset}"
  "$TMPDIR/c_${preset}" > "$TMPDIR/c_${preset}.out"
  diff -u "$TMPDIR/c_base.out" "$TMPDIR/c_${preset}.out"
done

echo "[run] C mode=annotated"
KIWI_LLVM_SEED=202604 KIWI_LLVM_MODE=annotated KIWI_LLVM_STATS=1 \
  "$CLANG" -O2 -fPIE -fpass-plugin="$PLUGIN" "$SCRIPT_DIR/test_suite.c" -o "$TMPDIR/c_annot"
"$TMPDIR/c_annot" > "$TMPDIR/c_annot.out"
diff -u "$TMPDIR/c_base.out" "$TMPDIR/c_annot.out"

echo "[run] C++ preset=balanced, standard & strong"
for preset in balanced standard strong; do
  KIWI_LLVM_SEED=202604 KIWI_LLVM_PRESET="$preset" KIWI_LLVM_STATS=1 \
    "$CLANGXX" -O2 -fPIE -pthread -std=c++17 -fpass-plugin="$PLUGIN" "$SCRIPT_DIR/test_cpp.cpp" -o "$TMPDIR/cpp_${preset}"
  "$TMPDIR/cpp_${preset}" > "$TMPDIR/cpp_${preset}.out"
  diff -u "$TMPDIR/cpp_base.out" "$TMPDIR/cpp_${preset}.out"
done

for secret in KIWI_LLVM_SECRET_TOKEN_9421 KIWI_ALIGNED_32BYTE_STACK_SECRET_9911 KIWI_STAGE_ALPHA_7710 KIWI_STAGE_BETA_8820; do
  if grep -aFq "$secret" "$TMPDIR/c_strong"; then
    echo "FAIL: plaintext string '$secret' leaked into obfuscated C binary" >&2
    exit 1
  fi
done
if python3 -c "import sys; d=open(sys.argv[1],'rb').read(); sys.exit(0 if 'KIWI_UTF16_SECRET_5519'.encode('utf-16le') not in d else 1)" "$TMPDIR/c_strong"; then
  true
else
  echo "FAIL: UTF-16LE secret leaked into obfuscated C binary" >&2
  exit 1
fi
if grep -aFq "KIWI_CPP_GLOBAL_CTOR_SECRET_4412" "$TMPDIR/cpp_strong"; then
  echo "FAIL: plaintext string 'KIWI_CPP_GLOBAL_CTOR_SECRET_4412' leaked into obfuscated C++ binary" >&2
  exit 1
fi
echo "[ok] All C, aligned-stack, UTF-16LE, and C++ secret strings encrypted"

KIWI_LLVM_SEED=202604 KIWI_LLVM_REPORT="$TMPDIR/o0_on.json" "$CLANG" -O0 -fpass-plugin="$PLUGIN" \
  "$SCRIPT_DIR/test_suite.c" -o "$TMPDIR/c_o0"
"$TMPDIR/c_o0" > "$TMPDIR/c_o0.out"
diff -u "$TMPDIR/c_base.out" "$TMPDIR/c_o0.out"
if grep -q '"functions_obfuscated": 0,' "$TMPDIR/o0_on.json"; then
  echo "FAIL: -O0 with KIWI_LLVM_SKIP_O0=0 obfuscated zero functions" >&2
  exit 1
fi
if grep -aFq "KIWI_LLVM_SECRET_TOKEN_9421" "$TMPDIR/c_o0"; then
  echo "FAIL: -O0 leaked plaintext secret string" >&2
  exit 1
fi

KIWI_LLVM_SEED=202604 KIWI_LLVM_SKIP_O0=true KIWI_LLVM_REPORT="$TMPDIR/o0_skip.json" \
  "$CLANG" -O0 -fpass-plugin="$PLUGIN" "$SCRIPT_DIR/test_suite.c" -o "$TMPDIR/c_o0_skip"
if [ -f "$TMPDIR/o0_skip.json" ]; then
  echo "FAIL: -O0 with KIWI_LLVM_SKIP_O0=true should not have run plugin" >&2
  exit 1
fi
echo "[ok] -O0 pass execution and KIWI_LLVM_SKIP_O0=true verified"

if [ "$(uname -s)" = "Linux" ] && command -v lld >/dev/null 2>&1; then
  echo "[run] C Full LTO & ThinLTO (-flto / -flto=thin)"
  for lto_flag in -flto -flto=thin; do
    tag="${lto_flag#-}"
    tag="${tag/=/-}"
    KIWI_LLVM_SEED=202604 KIWI_LLVM_PRESET=balanced \
      "$CLANG" -O2 -fPIE "$lto_flag" -fuse-ld=lld -fpass-plugin="$PLUGIN" \
      "$SCRIPT_DIR/test_suite.c" -o "$TMPDIR/c_${tag}"
    "$TMPDIR/c_${tag}" > "$TMPDIR/c_${tag}.out"
    diff -u "$TMPDIR/c_base.out" "$TMPDIR/c_${tag}.out"
    if grep -aFq "KIWI_LLVM_SECRET_TOKEN_9421" "$TMPDIR/c_${tag}"; then
      echo "FAIL: ${lto_flag} leaked plaintext secret string" >&2
      exit 1
    fi
  done
  echo "[ok] Full LTO and ThinLTO builds verified"
fi

if command -v rustc >/dev/null 2>&1; then
  CLANG_MAJOR="$("$CLANG" --version | grep -oE '[0-9]+\.[0-9]+\.[0-9]+' | head -n 1 | cut -d. -f1)"
  RUST_LLVM_MAJOR="$(rustc -vV | awk '/LLVM version:/ {print $3}' | cut -d. -f1)"
  if [ -n "$CLANG_MAJOR" ] && [ "$CLANG_MAJOR" = "$RUST_LLVM_MAJOR" ] && rustc -Z help >/dev/null 2>&1; then
    echo "[run] Nightly Rust -Z llvm-plugins smoke test (LLVM ${RUST_LLVM_MAJOR})"
    rustc -O "$SCRIPT_DIR/test_rust.rs" -o "$TMPDIR/rust_base"
    "$TMPDIR/rust_base" > "$TMPDIR/rust_base.out"
    KIWI_LLVM_SEED=202604 KIWI_LLVM_PRESET=balanced \
      rustc -O -Z "llvm-plugins=$(realpath "$PLUGIN")" "$SCRIPT_DIR/test_rust.rs" -o "$TMPDIR/rust_obf"
    "$TMPDIR/rust_obf" > "$TMPDIR/rust_obf.out"
    diff -u "$TMPDIR/rust_base.out" "$TMPDIR/rust_obf.out"
    if grep -aFq "KIWI_RUST_SECRET_TOKEN_7331" "$TMPDIR/rust_obf"; then
      echo "FAIL: Rust obfuscated binary leaked plaintext secret" >&2
      exit 1
    fi
    echo "[ok] Rust llvm-plugins smoke test verified"
  fi
fi

echo "=== ALL KIWI-LLVM v1.2.0 TESTS PASSED ==="
