#!/usr/bin/env bash
set -euo pipefail

PLUGIN="${1:?usage: benchmark.sh <path/to/libKiwiLlvmPass.so|.dylib> [clang]}"
CLANG="${2:-clang}"
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
TMPDIR="$(mktemp -d)"
trap 'rm -rf "$TMPDIR"' EXIT

"$CLANG" -O2 -fPIE "$ROOT_DIR/tests/test_suite.c" -o "$TMPDIR/base"
"$CLANG" -O2 -fPIE "$ROOT_DIR/tests/bench_kernel.c" -o "$TMPDIR/kernel_base"
BASE_SIZE="$(wc -c < "$TMPDIR/base" | tr -d ' ')"
read -r BASE_NS BASE_HASH <<< "$("$TMPDIR/kernel_base")"

printf "%-10s %10s %8s %10s %10s %10s %8s %8s\n" \
  "preset" "bytes" "ratio" "bb_delta" "inst_delta" "ns_per_op" "slowdown" "leaks"
printf "%-10s %10s %8s %10s %10s %10s %8s %8s\n" \
  "baseline" "$BASE_SIZE" "1.00x" "-" "-" "$BASE_NS" "1.00x" "yes"

for preset in light balanced standard strong max; do
  OUT="$TMPDIR/bin_${preset}"
  KOUT="$TMPDIR/kernel_${preset}"
  REP="$TMPDIR/rep_${preset}.json"
  KIWI_LLVM_SEED=202604 KIWI_LLVM_PRESET="$preset" KIWI_LLVM_REPORT="$REP" \
    "$CLANG" -O2 -fPIE -fpass-plugin="$PLUGIN" "$ROOT_DIR/tests/test_suite.c" -o "$OUT"
  KIWI_LLVM_SEED=202604 KIWI_LLVM_PRESET="$preset" \
    "$CLANG" -O2 -fPIE -fpass-plugin="$PLUGIN" "$ROOT_DIR/tests/bench_kernel.c" -o "$KOUT"
  read -r CUR_NS CUR_HASH <<< "$("$KOUT")"
  if [ "$CUR_HASH" != "$BASE_HASH" ]; then
    echo "FAIL: benchmark kernel checksum mismatch on preset=$preset ($CUR_HASH vs $BASE_HASH)" >&2
    exit 1
  fi
  SZ="$(wc -c < "$OUT" | tr -d ' ')"
  RATIO="$(python3 -c "print(f'{int($SZ)/int($BASE_SIZE):.2f}x')")"
  SLOW="$(python3 -c "print(f'{float($CUR_NS)/max(float($BASE_NS), 0.01):.2f}x')")"
  BB_D="$(python3 -c "import json; d=json.load(open('$REP')); print(f\"{d['blocks_before']}->{d['blocks_after']}\")")"
  IN_D="$(python3 -c "import json; d=json.load(open('$REP')); print(f\"{d['instructions_before']}->{d['instructions_after']}\")")"
  LEAK="no"
  if grep -aFq "KIWI_LLVM_SECRET_TOKEN_9421" "$OUT"; then
    LEAK="yes"
  fi
  printf "%-10s %10s %8s %10s %10s %10s %8s %8s\n" \
    "$preset" "$SZ" "$RATIO" "$BB_D" "$IN_D" "$CUR_NS" "$SLOW" "$LEAK"
done
