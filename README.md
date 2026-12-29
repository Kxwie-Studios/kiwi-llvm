<div align="center">
  <img src="./logo.svg" width="80" height="80" alt="kiwi-llvm logo" />
  <h1>kiwi-llvm</h1>
  <p><strong>Modular LLVM 18-23 New Pass Manager obfuscation plugin for C, C++, and Rust</strong></p>
  <p>
    <a href="https://github.com/Kxwie-Studios/kiwi-llvm/releases/latest"><img src="https://img.shields.io/github/v/release/Kxwie-Studios/kiwi-llvm?style=flat-square" alt="Release" /></a>
    <a href="https://github.com/Kxwie-Studios/kiwi-llvm/actions"><img src="https://img.shields.io/github/actions/workflow/status/Kxwie-Studios/kiwi-llvm/ci.yml?branch=main&style=flat-square" alt="CI" /></a>
    <a href="#build"><img src="https://img.shields.io/badge/LLVM-18%20|%2019%20|%2020%20|%2023-informational?style=flat-square" alt="LLVM 18-23" /></a>
    <a href="./LICENSE"><img src="https://img.shields.io/badge/license-MIT-lightgrey?style=flat-square" alt="License: MIT" /></a>
  </p>
  <p>
    Out-of-tree C++17 LLVM IR obfuscation plugin with ten composable passes: hybrid stack-wipe and atomic-ctor string encryption (C, UTF-16, and Rust slices), basic block splitting, loop-aware bogus control flow, ARX-keyed control-flow flattening with decoy states, PIC/PIE-safe indirect branches, runtime-blinded indirect call tables, provenance-safe GEP offset blinding, comparison obfuscation, constant blinding, and nonlinear polynomial MBA substitution.
  </p>
  <p>
    <a href="https://github.com/Kxwie-Studios/kiwi-llvm/releases/latest">Releases</a> ·
    <a href="./CHANGELOG.md">Changelog</a> ·
    <a href="./SECURITY.md">Security</a>
  </p>
</div>

## Pipeline

Passes run in a fixed order so later stages also rewrite IR introduced by earlier passes:

| Pass | Flag / `opt` name | What it does |
| --- | --- | --- |
| Hybrid string encryption | `str` / `kiwi-str` | Decrypts non-escaping C-strings onto an aligned stack buffer at each callsite and wipes the stack with volatile stores right after the call, using per-module randomized stream-cipher topologies, shifts, and round counts. Escaping literals, UTF-16 `u"..."` strings, and Rust `&'static str` byte arrays / packed structs use an atomic 3-state `cmpxchg` `llvm.global_ctors` hook, and decryptor helpers run through downstream obfuscation passes. |
| Basic block splitting | `split` / `kiwi-split` | Breaks linear non-EH blocks into randomized sub-blocks so single-block functions get CFG structure before flattening. |
| Bogus control flow | `bcf` / `kiwi-bcf` | Combines two independent algebraic invariants per guard across four wrapping-safe families behind inline-asm register barriers, folds cloned junk ops into the barrier sink so MachineDCE cannot drop them, and respects `KIWI_LLVM_BCF_MAX_LOOP_DEPTH`. |
| Control-flow flattening | `cff` / `kiwi-cff` | Replaces branches and switches with a `SwitchInst` dispatcher keyed by a rolling ARX/XOR state key and padded with unreachable decoy states. Eliminates unreachable blocks before flattening so SSA dominance stays valid. |
| Indirect branching | `ibr` / `kiwi-ibr` | Rewrites direct `br` terminators into `indirectbr` loads from a constant `.data.rel.ro` shuffled `blockaddress` table with runtime-masked indices. Safe under `-fPIC` and `-fPIE`. |
| Indirect calls | `icall` / `kiwi-icall` | Routes direct non-intrinsic calls through a constant shuffled per-module function pointer table indexed with runtime-blinded XOR masks before GEP, compare, constant, and MBA passes run. |
| GEP offset blinding | `gep` / `kiwi-gep` | Lowers constant struct and array `getelementptr` offsets into provenance-safe byte-level `getelementptr i8` with runtime-blinded affine offsets behind an opaque barrier. |
| Comparison obfuscation | `cmp` / `kiwi-cmp` | Rewrites `icmp eq`/`ne` on 16/32/64-bit integers via invertible odd-multiplier zero tests and shifted runtime-blinded comparison targets mixed with opaque zero invariants. |
| Constant blinding | `const` / `kiwi-const` | Splits 16/32/64-bit immediates in arithmetic, compares, selects, stores, returns, and non-intrinsic call arguments against an internal runtime share using XOR/Add/Sub or affine encoding (`a*c + share`, decoded by `a^-1 mod 2^w`). |
| Polynomial MBA v2 | `mba` / `kiwi-mba` | Runs last on user and injected arithmetic across scalar and fixed SIMD integer vectors (`<N x i32>`, `<N x i64>`), pairing linear MBA identities with invertible quadratic permutation polynomials `P(x) = a0 + a1*x + (c*2^(w/2))*x^2` behind scalar (`=r,0`) and 64/128-bit SIMD (`=x,0` / `=w,0`) opaque barriers. |

Functions containing C++ exception pads (`invoke`/`landingpad`), `callbr`, `musttail`, `swifterror`, `inalloca`, presplit coroutines, or non-hoistable dynamic allocas skip CFG passes cleanly and still receive indirect calls, GEP/compare obfuscation, constant blinding, and MBA. Internal runtime keys are initialized to random noise in `.data` and derived at startup by a priority-100 atomic `llvm.global_ctors` schedule (`__kiwi_key_init_*`), using `InternalLinkage` with hashed symbol suffixes so shared libraries (`-fPIC -shared`) export zero `kw.llvm.*` symbols. Full LTO (`-flto`) and ThinLTO (`-flto=thin`) are supported without double-obfuscation.

## Usage

### Clang (C and C++)

```bash
KIWI_LLVM_SEED=202604 KIWI_LLVM_PRESET=strong KIWI_LLVM_REPORT=obf-metrics.json \
  clang -O2 -fPIE -fpass-plugin=./build/libKiwiLlvmPass.so app.c -o app
```

### `opt` (standalone IR pipeline)

```bash
KIWI_LLVM_SEED=202604 opt -load-pass-plugin=./build/libKiwiLlvmPass.so \
  -passes="verify,kiwi-obf,verify" -S input.ll -o output.ll
```

Individual passes can be invoked by name: `kiwi-split`, `kiwi-str`, `kiwi-bcf`, `kiwi-cff`, `kiwi-ibr`, `kiwi-icall`, `kiwi-gep`, `kiwi-cmp`, `kiwi-const`, and `kiwi-mba`.

### Nightly Rust

```bash
KIWI_LLVM_SEED=202604 KIWI_LLVM_INCLUDE=verify_license,decrypt_payload \
  RUSTFLAGS="-Z llvm-plugins=/abs/path/libKiwiLlvmPass.so" \
  cargo +nightly build --release
```

### Per-function annotations

```c
__attribute__((annotate("kiwi_obf")))
uint32_t verify_token(const uint8_t *buf, size_t len) { ... }

__attribute__((annotate("kiwi_obf:cff,icall,gep,cmp,mba")))
uint64_t hot_state_step(uint64_t x) { ... }

__attribute__((annotate("kiwi_noobf")))
void diagnostic_log(const char *msg) { ... }
```

## Configuration

| Variable | Default | Description |
| --- | --- | --- |
| `KIWI_LLVM_SEED` | random | Fixed string seed for reproducible builds across directories (also reads `KIWI_OLLVM_SEED`). |
| `KIWI_LLVM_PRESET` | `standard` | `light` (`gep,cmp,const,mba`), `balanced` (all 10 passes with loop-depth-0 BCF cap), `standard` (all 10 passes), or `strong` (higher BCF prob, 5 CFF decoys, nested depth-2 MBA). |
| `KIWI_LLVM_PASSES` | preset | Comma-separated pass list (`split,str,bcf,cff,ibr,icall,gep,cmp,const,mba`, `all`, or `none`). |
| `KIWI_LLVM_MODE` | `all` | `all`, `annotated`, or `filter` (auto-enabled when `KIWI_LLVM_INCLUDE` is set). |
| `KIWI_LLVM_STR_MODE` | `stack` | `stack` (ephemeral stack decrypt + volatile wipe with ctor fallback) or `ctor` (startup ctor only). |
| `KIWI_LLVM_SKIP_O0` | `0` | Skip automatic `-O0` obfuscation when set to `1`/`true`/`yes`/`on`. |
| `KIWI_LLVM_INCLUDE` | empty | Comma-separated substring or `*` glob patterns to obfuscate. |
| `KIWI_LLVM_EXCLUDE` | empty | Comma-separated substring or `*` glob patterns to skip. |
| `KIWI_LLVM_SPLIT_NUM` | `2` | Maximum splits per eligible basic block (`1..8`). |
| `KIWI_LLVM_BCF_PROB` | `55` | Percentage of eligible blocks guarded by BCF (`0..100`). |
| `KIWI_LLVM_BCF_MAX_LOOP_DEPTH` | `1` | Skip BCF inside loops deeper than this nesting depth (`0..16`). |
| `KIWI_LLVM_CFF_DECOYS` | `3` | Unreachable decoy switch states added to flattened dispatchers (`0..12`). |
| `KIWI_LLVM_MAX_GEP` | `64` | Maximum constant GEP sites obfuscated per function (`0..512`). |
| `KIWI_LLVM_MAX_CMP` | `64` | Maximum `icmp eq`/`ne` sites obfuscated per function (`0..512`). |
| `KIWI_LLVM_MAX_CONST` | `96` | Maximum constant sites blinded per function (`0..512`). |
| `KIWI_LLVM_MBA_DENSITY` | `70` | Percentage of user binary ops rewritten by MBA (`0..100`). |
| `KIWI_LLVM_MBA_DEPTH` | `1` | MBA substitution rounds (`1` or `2`). |
| `KIWI_LLVM_STATS` | `0` | Print per-module pass counts and BB/instruction growth to stderr when set to `1`. |
| `KIWI_LLVM_REPORT` | empty | Write metrics JSON to a file, append per-TU lines when ending in `.jsonl`, or write per-module files into a directory ending in `/`. |

## Benchmark

Measured with `bash scripts/benchmark.sh` on Ubuntu 24.04 x86_64 with Clang 20 (`-O2 -fPIE`, `KIWI_LLVM_SEED=202604`, 400k-iteration compute kernel):

| Preset | Binary size | Size ratio | BB delta | IR instructions | Runtime (`ns/op`) | Slowdown | Secret leaks |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `baseline` | `16,816 B` | `1.00x` | `-` | `-` | `9.35 ns` | `1.00x` | yes |
| `light` | `33,648 B` | `2.00x` | `131 -> 131` | `680 -> 3,862` | `19.79 ns` | `2.12x` | yes (`str` off) |
| `balanced` | `58,656 B` | `3.49x` | `135 -> 186` | `836 -> 10,123` | `18.29 ns` | `1.96x` | no |
| `standard` | `70,944 B` | `4.22x` | `135 -> 190` | `836 -> 12,704` | `19.29 ns` | `2.06x` | no |
| `strong` | `95,520 B` | `5.68x` | `135 -> 207` | `836 -> 18,918` | `25.63 ns` | `2.74x` | no |

## Build

Requires CMake 3.20+, Ninja or Make, and LLVM development headers (`18` through `23`).

```bash
cmake -S . -B build -G Ninja \
  -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_C_COMPILER=clang-20 \
  -DCMAKE_CXX_COMPILER=clang++-20 \
  -DLLVM_DIR=/usr/lib/llvm-20/lib/cmake/llvm
cmake --build build -j

bash tests/run_tests.sh build/libKiwiLlvmPass.so clang-20 clang++-20 opt-20
bash scripts/benchmark.sh build/libKiwiLlvmPass.so clang-20
```

## License

MIT, see [LICENSE](LICENSE).
