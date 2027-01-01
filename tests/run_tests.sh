#!/usr/bin/env bash
set -euo pipefail

PLUGIN="${1:?usage: run_tests.sh <path/to/libKiwiLlvmPass.so|.dylib> [clang] [clang++] [opt]}"
CLANG="${2:-clang}"
CLANGXX="${3:-clang++}"
OPT="${4:-opt}"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMPDIR="$(mktemp -d)"
trap 'rm -rf "$TMPDIR"' EXIT

echo "=== kiwi-llvm v2.4.0 verification suite ==="
echo "plugin : $PLUGIN"
echo "clang  : $($CLANG --version | head -n 1)"
echo "opt    : $($OPT --version | head -n 1)"

"$CLANG" -O2 -fPIE "$SCRIPT_DIR/test_suite.c" -o "$TMPDIR/c_base"
"$CLANGXX" -O2 -fPIE -pthread -std=c++17 "$SCRIPT_DIR/test_cpp.cpp" -o "$TMPDIR/cpp_base"
"$TMPDIR/c_base" > "$TMPDIR/c_base.out"
"$TMPDIR/cpp_base" > "$TMPDIR/cpp_base.out"

"$CLANG" -O2 -S -emit-llvm "$SCRIPT_DIR/test_suite.c" -o "$TMPDIR/c_base.ll"
"$CLANGXX" -O2 -S -emit-llvm -std=c++17 "$SCRIPT_DIR/test_cpp.cpp" -o "$TMPDIR/cpp_base.ll"

for pass in kiwi-obf kiwi-split kiwi-str kiwi-data kiwi-merge kiwi-vm kiwi-antidecomp kiwi-bcf kiwi-cff kiwi-ibr kiwi-icall kiwi-gep kiwi-cmp kiwi-const kiwi-mba; do
  echo "[verify] opt -passes=\"verify,${pass},verify\" (C & C++)"
  KIWI_LLVM_SEED=202604 "$OPT" -load-pass-plugin="$PLUGIN" \
    -passes="verify,${pass},verify" -S "$TMPDIR/c_base.ll" -o "$TMPDIR/c_${pass}.ll"
  KIWI_LLVM_SEED=202604 "$OPT" -load-pass-plugin="$PLUGIN" \
    -passes="verify,${pass},verify" -S "$TMPDIR/cpp_base.ll" -o "$TMPDIR/cpp_${pass}.ll"
done

assert_grep() {
  local pat="$1"
  local file="$2"
  if ! grep -q "$pat" "$file"; then
    echo "FAIL: expected pattern '$pat' not found in $file" >&2
    exit 1
  fi
}

assert_grep "kw.key.pool." "$TMPDIR/c_kiwi-obf.ll"
assert_grep "kw.sbox.s0." "$TMPDIR/c_kiwi-obf.ll"
assert_grep "kw.kdf.seeds." "$TMPDIR/c_kiwi-obf.ll"
assert_grep "kw.lazy.init" "$TMPDIR/c_kiwi-obf.ll"
assert_grep "kw.cff.dispatch" "$TMPDIR/c_kiwi-obf.ll"
assert_grep "kw.cff.pacc" "$TMPDIR/c_kiwi-obf.ll"
assert_grep "kw.cff.hub." "$TMPDIR/c_kiwi-obf.ll"
assert_grep "kw.cff.decoy" "$TMPDIR/c_kiwi-obf.ll"
assert_grep "indirectbr " "$TMPDIR/c_kiwi-obf.ll"
assert_grep "kw.icall.tbl." "$TMPDIR/c_kiwi-obf.ll"
assert_grep "kw.gep.ptr" "$TMPDIR/c_kiwi-obf.ll"
assert_grep "kw.cmp." "$TMPDIR/c_kiwi-obf.ll"
assert_grep "kw.mba." "$TMPDIR/c_kiwi-obf.ll"
assert_grep "kw.m3.mem" "$TMPDIR/c_kiwi-mba.ll"
assert_grep "kw.data.a." "$TMPDIR/c_kiwi-data.ll"
assert_grep "kw.data.b." "$TMPDIR/c_kiwi-data.ll"
assert_grep "kw.dt.h" "$TMPDIR/c_kiwi-data.ll"
assert_grep "kw.merged." "$TMPDIR/c_kiwi-merge.ll"
assert_grep "kw.ad.frame" "$TMPDIR/c_kiwi-antidecomp.ll"
assert_grep "kw.vm.exec." "$TMPDIR/c_kiwi-vm.ll"
assert_grep "kw.vm.code." "$TMPDIR/c_kiwi-vm.ll"
assert_grep "kw.vm.disp.2" "$TMPDIR/c_kiwi-vm.ll"
assert_grep "kw.vm.rkeys" "$TMPDIR/c_kiwi-vm.ll"
assert_grep "kw.vm.sacc" "$TMPDIR/c_kiwi-vm.ll"
if grep -qE "kw\.op\.(v2|fv2)" "$TMPDIR/c_kiwi-obf.ll" "$TMPDIR/c_kiwi-bcf.ll"; then
  echo "FAIL: legacy symmetric XOR opaque twin pattern detected in IR" >&2
  exit 1
fi
if ! grep -qE "kw\.op\.(sboxspn|rivest|feistel)" "$TMPDIR/c_kiwi-bcf.ll"; then
  echo "FAIL: asymmetric disguised-twin opaque predicate missing in BCF IR" >&2
  exit 1
fi
assert_grep "kw.sp.pi" "$TMPDIR/c_kiwi-str.ll"
assert_grep "kw.sdec.body" "$TMPDIR/c_kiwi-str.ll"
assert_grep "kw.swipe.body" "$TMPDIR/c_kiwi-str.ll"
if grep -q "__kiwi_str_stack_dec_" "$TMPDIR/c_kiwi-str.ll"; then
  echo "FAIL: legacy hookable __kiwi_str_stack_dec_ helper should not be emitted in v2" >&2
  exit 1
fi
assert_grep "__kiwi_key_init_" "$TMPDIR/c_kiwi-obf.ll"
assert_grep "__kiwi_str_init_" "$TMPDIR/cpp_kiwi-obf.ll"
assert_grep "cmpxchg" "$TMPDIR/cpp_kiwi-obf.ll"

KIWI_LLVM_SEED=202604 KIWI_LLVM_LAZY_INIT=0 "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-const,verify" -S "$TMPDIR/c_base.ll" -o "$TMPDIR/c_ctor_key.ll"
assert_grep "llvm.global_ctors" "$TMPDIR/c_ctor_key.ll"
assert_grep "__kiwi_key_init_" "$TMPDIR/c_ctor_key.ll"

KIWI_LLVM_SEED=202604 KIWI_LLVM_PASSES=none "$CLANG" -O2 -S -emit-llvm \
  -fpass-plugin="$PLUGIN" "$SCRIPT_DIR/test_suite.c" -o "$TMPDIR/c_anti_inline.ll"
assert_grep "define internal .*@mix_lane(" "$TMPDIR/c_anti_inline.ll"
assert_grep "define internal .*@ks_word(" "$TMPDIR/c_anti_inline.ll"

KIWI_LLVM_SEED=202604 KIWI_LLVM_BCF_CLONE_PROB=100 "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-bcf,verify" -S "$TMPDIR/c_base.ll" -o "$TMPDIR/c_bcf_clone.ll"
assert_grep "kw.bcf.clone" "$TMPDIR/c_bcf_clone.ll"

KIWI_LLVM_SEED=202604 KIWI_LLVM_STR_MODE=ctor "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-str,verify" -S "$TMPDIR/c_base.ll" -o "$TMPDIR/c_str_ctor.ll"
assert_grep "__kiwi_str_init_" "$TMPDIR/c_str_ctor.ll"
assert_grep "__kiwi_key_init_" "$TMPDIR/c_str_ctor.ll"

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
echo "[ok] IR verified for all 14 passes (16-slot lazy KDF pool, data split/SoA, merge, VM, antidecomp, CFFv2, BCFv2, StrV2, MBAv3, SIMD)"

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

for p in kiwi-ibr kiwi-cff kiwi-mba kiwi-vm kiwi-antidecomp kiwi-obf; do
  KIWI_LLVM_SEED=202604 "$OPT" -load-pass-plugin="$PLUGIN" \
    -passes="verify,${p},verify" -S "$TMPDIR/edge_ir.ll" -o "$TMPDIR/edge_${p}.ll"
done
echo "[ok] Synthetic IR edge cases passed"

mkdir -p "$TMPDIR/dir_a" "$TMPDIR/dir_b"
cp "$TMPDIR/c_base.ll" "$TMPDIR/dir_a/unit.ll"
cp "$TMPDIR/c_base.ll" "$TMPDIR/dir_b/unit.ll"

KIWI_LLVM_SEED=202604 KIWI_LLVM_REPORT="$TMPDIR/report.json" "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-obf,verify" -S "$TMPDIR/dir_a/unit.ll" -o "$TMPDIR/det_a.ll"
KIWI_LLVM_SEED=202604 KIWI_LLVM_REPORT="$TMPDIR/multi.jsonl" "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-obf,verify" -S "$TMPDIR/dir_b/unit.ll" -o "$TMPDIR/det_b.ll"
KIWI_LLVM_SEED=999999 KIWI_LLVM_REPORT="$TMPDIR/multi.jsonl" "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-obf,verify" -S "$TMPDIR/dir_a/unit.ll" -o "$TMPDIR/det_c.ll"

assert_grep '"indirect_calls":' "$TMPDIR/report.json"
assert_grep '"data_tables_obfuscated":' "$TMPDIR/report.json"
assert_grep '"functions_merged":' "$TMPDIR/report.json"
assert_grep '"antidecomp_applied":' "$TMPDIR/report.json"
assert_grep '"strings_per_load":' "$TMPDIR/report.json"
if [ "$(wc -l < "$TMPDIR/multi.jsonl" | tr -d ' ')" -ne 2 ]; then
  echo "FAIL: JSONL multi-TU report expected 2 lines" >&2
  exit 1
fi
grep -v '^; ModuleID' "$TMPDIR/det_a.ll" > "$TMPDIR/det_a.norm.ll"
grep -v '^; ModuleID' "$TMPDIR/det_b.ll" > "$TMPDIR/det_b.norm.ll"
grep -v '^; ModuleID' "$TMPDIR/det_c.ll" > "$TMPDIR/det_c.norm.ll"
if ! cmp -s "$TMPDIR/det_a.norm.ll" "$TMPDIR/det_b.norm.ll"; then
  echo "FAIL: same KIWI_LLVM_SEED across directories produced differing IR:" >&2
  diff -u "$TMPDIR/det_a.norm.ll" "$TMPDIR/det_b.norm.ll" | grep -E '^(---|\+\+\+|@@|[+-]define |[+-]  |[+-][a-zA-Z0-9_.%]+:)' | grep -v '; preds =' | head -n 60 >&2
  exit 1
fi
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
  if nm -g "$TMPDIR/libtest_obf.so" 2>/dev/null | grep -q "kw\."; then
    echo "FAIL: internal kw.* symbol leaked into shared library exports" >&2
    exit 1
  fi
fi
echo "[ok] Shared library (-fPIC -shared) internal symbol hiding verified"

for preset in light balanced standard strong max; do
  echo "[run] C preset=${preset} (-O2 -fPIE)"
  KIWI_LLVM_SEED=202604 KIWI_LLVM_PRESET="$preset" KIWI_LLVM_STATS=1 \
    "$CLANG" -O2 -fPIE -fpass-plugin="$PLUGIN" "$SCRIPT_DIR/test_suite.c" -o "$TMPDIR/c_${preset}"
  "$TMPDIR/c_${preset}" > "$TMPDIR/c_${preset}.out"
  diff -u "$TMPDIR/c_base.out" "$TMPDIR/c_${preset}.out"
done

for pass in data merge antidecomp vm; do
  echo "[run] C standalone pass=${pass} (-O2 -fPIE)"
  KIWI_LLVM_SEED=202604 KIWI_LLVM_PASSES="$pass" \
    "$CLANG" -O2 -fPIE -fpass-plugin="$PLUGIN" "$SCRIPT_DIR/test_suite.c" -o "$TMPDIR/c_only_${pass}"
  "$TMPDIR/c_only_${pass}" > "$TMPDIR/c_only_${pass}.out"
  diff -u "$TMPDIR/c_base.out" "$TMPDIR/c_only_${pass}.out"
done

echo "[run] C mode=annotated"
KIWI_LLVM_SEED=202604 KIWI_LLVM_MODE=annotated KIWI_LLVM_STATS=1 \
  "$CLANG" -O2 -fPIE -fpass-plugin="$PLUGIN" "$SCRIPT_DIR/test_suite.c" -o "$TMPDIR/c_annot"
"$TMPDIR/c_annot" > "$TMPDIR/c_annot.out"
diff -u "$TMPDIR/c_base.out" "$TMPDIR/c_annot.out"

echo "[run] C++ presets=balanced, standard, strong, max"
for preset in balanced standard strong max; do
  KIWI_LLVM_SEED=202604 KIWI_LLVM_PRESET="$preset" KIWI_LLVM_STATS=1 \
    "$CLANGXX" -O2 -fPIE -pthread -std=c++17 -fpass-plugin="$PLUGIN" "$SCRIPT_DIR/test_cpp.cpp" -o "$TMPDIR/cpp_${preset}"
  "$TMPDIR/cpp_${preset}" > "$TMPDIR/cpp_${preset}.out"
  diff -u "$TMPDIR/cpp_base.out" "$TMPDIR/cpp_${preset}.out"
done

for secret in KIWI_LLVM_SECRET_TOKEN_9421 KIWI_ALIGNED_32BYTE_STACK_SECRET_9911 KIWI_STAGE_ALPHA_7710 KIWI_STAGE_BETA_8820 KIWI_LOOP_PERLOAD_DOMAIN_3141; do
  if grep -aFq "$secret" "$TMPDIR/c_strong"; then
    echo "FAIL: plaintext string '$secret' leaked into obfuscated C binary" >&2
    exit 1
  fi
done
python3 - "$TMPDIR/c_strong" << 'PY'
import struct, sys
data = open(sys.argv[1], "rb").read()
if "KIWI_UTF16_SECRET_5519".encode("utf-16le") in data:
    sys.exit("FAIL: UTF-16LE secret leaked into obfuscated C binary")
targets_bytes = struct.pack("<4I", 0x7A4E21C3, 0x9B15D067, 0x3C8F4A2D, 0xE62091B5)
if targets_bytes in data:
    sys.exit("FAIL: plaintext TARGETS[] table leaked into obfuscated C binary")
rounds_bytes = struct.pack("<4I", 0x6A09E667, 0xBB67AE85, 7, 0x3C6EF372)
if rounds_bytes in data:
    sys.exit("FAIL: plaintext ROUNDS[] struct table leaked into obfuscated C binary")
flag_bytes = bytes([0x00, 0x05, 0x11, 0x76, 0x91, 0xA8, 0x03, 0xE3,
                    0x19, 0x00, 0x5D, 0x0B, 0x84, 0x9E, 0x07, 0xD2])
if flag_bytes in data:
    sys.exit("FAIL: plaintext FLAG_CT[] table leaked into obfuscated C binary")
PY
if grep -aFq "KIWI_CPP_GLOBAL_CTOR_SECRET_4412" "$TMPDIR/cpp_strong"; then
  echo "FAIL: plaintext string 'KIWI_CPP_GLOBAL_CTOR_SECRET_4412' leaked into obfuscated C++ binary" >&2
  exit 1
fi
echo "[ok] All C/C++ strings (per-load, stack, UTF-16LE, ctor) and constant tables (ROUNDS/TARGETS/FLAG_CT) encrypted"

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

echo "=== ALL KIWI-LLVM v2.4.0 TESTS PASSED ==="
