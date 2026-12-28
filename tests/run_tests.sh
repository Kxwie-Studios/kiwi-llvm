#!/usr/bin/env bash
set -euo pipefail

PLUGIN="${1:?usage: run_tests.sh <path/to/libKiwiLlvmPass.so|.dylib> [clang] [clang++] [opt]}"
CLANG="${2:-clang}"
CLANGXX="${3:-clang++}"
OPT="${4:-opt}"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMPDIR="$(mktemp -d)"
trap 'rm -rf "$TMPDIR"' EXIT

echo "=== kiwi-llvm verification suite ==="
echo "plugin : $PLUGIN"
echo "clang  : $($CLANG --version | head -n 1)"
echo "opt    : $($OPT --version | head -n 1)"

"$CLANG" -O2 -fPIE "$SCRIPT_DIR/test_suite.c" -o "$TMPDIR/c_base"
"$CLANGXX" -O2 -fPIE -std=c++17 "$SCRIPT_DIR/test_cpp.cpp" -o "$TMPDIR/cpp_base"
"$TMPDIR/c_base" > "$TMPDIR/c_base.out"
"$TMPDIR/cpp_base" > "$TMPDIR/cpp_base.out"

"$CLANG" -O2 -S -emit-llvm "$SCRIPT_DIR/test_suite.c" -o "$TMPDIR/c_base.ll"
"$CLANGXX" -O2 -S -emit-llvm -std=c++17 "$SCRIPT_DIR/test_cpp.cpp" -o "$TMPDIR/cpp_base.ll"

for pass in kiwi-obf kiwi-split kiwi-str kiwi-bcf kiwi-cff kiwi-ibr kiwi-icall kiwi-const kiwi-mba; do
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
grep -q "kw.mba." "$TMPDIR/c_kiwi-obf.ll"
grep -q "__kiwi_str_stack_dec_" "$TMPDIR/c_kiwi-obf.ll"
grep -q "__kiwi_str_wipe_" "$TMPDIR/c_kiwi-obf.ll"
grep -q "__kiwi_str_init_" "$TMPDIR/cpp_kiwi-obf.ll"
KIWI_LLVM_SEED=202604 KIWI_LLVM_STR_MODE=ctor "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-str,verify" -S "$TMPDIR/c_base.ll" -o "$TMPDIR/c_str_ctor.ll"
grep -q "__kiwi_str_init_" "$TMPDIR/c_str_ctor.ll"
echo "[ok] IR contains CFF+decoys, indirectbr, indirect call table, MBA, stack-wipe strings, and ctor strings"

KIWI_LLVM_SEED=202604 KIWI_LLVM_REPORT="$TMPDIR/report.json" "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-obf,verify" -S "$TMPDIR/c_base.ll" -o "$TMPDIR/det_a.ll"
KIWI_LLVM_SEED=202604 "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-obf,verify" -S "$TMPDIR/c_base.ll" -o "$TMPDIR/det_b.ll"
KIWI_LLVM_SEED=999999 "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes="verify,kiwi-obf,verify" -S "$TMPDIR/c_base.ll" -o "$TMPDIR/det_c.ll"

grep -q '"indirect_calls":' "$TMPDIR/report.json"
grep -q '"strings_stack":' "$TMPDIR/report.json"
cmp -s "$TMPDIR/det_a.ll" "$TMPDIR/det_b.ll"
if cmp -s "$TMPDIR/det_a.ll" "$TMPDIR/det_c.ll"; then
  echo "FAIL: distinct KIWI_LLVM_SEED values produced identical IR" >&2
  exit 1
fi
echo "[ok] KIWI_LLVM_SEED determinism and JSON report verified"

for preset in light standard strong; do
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

echo "[run] C++ preset=standard & strong"
for preset in standard strong; do
  KIWI_LLVM_SEED=202604 KIWI_LLVM_PRESET="$preset" KIWI_LLVM_STATS=1 \
    "$CLANGXX" -O2 -fPIE -std=c++17 -fpass-plugin="$PLUGIN" "$SCRIPT_DIR/test_cpp.cpp" -o "$TMPDIR/cpp_${preset}"
  "$TMPDIR/cpp_${preset}" > "$TMPDIR/cpp_${preset}.out"
  diff -u "$TMPDIR/cpp_base.out" "$TMPDIR/cpp_${preset}.out"
done

for secret in KIWI_LLVM_SECRET_TOKEN_9421 KIWI_STAGE_ALPHA_7710 KIWI_STAGE_BETA_8820; do
  if grep -aFq "$secret" "$TMPDIR/c_strong"; then
    echo "FAIL: plaintext string '$secret' leaked into obfuscated C binary" >&2
    exit 1
  fi
done
if grep -aFq "KIWI_CPP_GLOBAL_CTOR_SECRET_4412" "$TMPDIR/cpp_strong"; then
  echo "FAIL: plaintext string 'KIWI_CPP_GLOBAL_CTOR_SECRET_4412' leaked into obfuscated C++ binary" >&2
  exit 1
fi
echo "[ok] All secret strings encrypted in C and C++ binaries"

KIWI_LLVM_SEED=202604 "$CLANG" -O0 -fpass-plugin="$PLUGIN" "$SCRIPT_DIR/test_suite.c" -o "$TMPDIR/c_o0"
"$TMPDIR/c_o0" > "$TMPDIR/c_o0.out"
diff -u "$TMPDIR/c_base.out" "$TMPDIR/c_o0.out"
echo "[ok] -O0 pass execution passed"

echo "=== ALL KIWI-LLVM TESTS PASSED ==="
