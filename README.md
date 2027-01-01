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
    Out-of-tree C++17 LLVM IR obfuscation plugin with fourteen composable passes: lazy 24-round ARX key-pool derivation paired with a 2-share masked 256-byte S-box, 3-mode string encryption, 2-share split and AoS-to-SoA data table obfuscation, function merging, encoded-domain bytecode virtualization with input-entangled S-box-ARX state evolution, pure-IR anti-decompiler stack packing, basic block splitting, bijection and dual-clone bogus control flow, input-entangled differential multi-hub indirect-branch control-flow flattening, indirect branches and calls, provenance-safe GEP offset blinding, full 10-predicate comparison obfuscation, key-pool constant blinding, and aliased-memory 3-variable synthesized MBA with persistent encoded chains.
  </p>
  <p>
    <a href="https://github.com/Kxwie-Studios/kiwi-llvm/releases/latest">Releases</a> ·
    <a href="./CHANGELOG.md">Changelog</a> ·
    <a href="./SECURITY.md">Security</a>
  </p>
</div>

## Pipeline

An early `registerPipelineStartEPCallback` pass marks internal `kiwi_obf`-annotated functions `noinline` (unless `KIWI_LLVM_ALLOW_INLINE=1`) so `-O2` does not inline away `icall`, `merge`, or `vm` targets. The main module pipeline then runs passes in a fixed order so later passes also transform IR injected by earlier stages:

| Pass | Flag / `opt` name | What it does |
| --- | --- | --- |
| String encryption v2 | `str` / `kiwi-str` | Uses an intra-procedural `Use` worklist up to 1024 bytes for C, UTF-16 `u"..."`, and Rust strings. Pure `GEP -> Load` strings decode individual bytes inline from index-permuted tables so plaintext never sits contiguously in memory. Callsite-bounded strings decrypt via inlined per-site loops and wipe stack buffers with volatile PRNG noise. Escaping globals fall back to an obfuscated atomic `cmpxchg` constructor. |
| Constant data obfuscation | `data` / `kiwi-data` | Splits internal constant integer arrays into two decoy-padded permuted tables reconstructed inline with a 64-bit ARX-Mul mask against a key-pool slot, and shreds constant integer-struct arrays from AoS into separate split-SoA per-field arrays. |
| Bytecode virtualization | `vm` / `kiwi-vm` | Compiles eligible non-EH, non-vararg functions into a per-function shuffled bytecode ISA with 56 multi-alias handler blocks across 64 dispatch slots, rolling-key encoded `i64` registers (`kw.vm.rkeys`) rotated under an input-entangled 256-byte S-box-ARX accumulator (`kw.vm.sacc`), provenance-safe `ptr` registers (zero `ptrtoint`), encoded-domain ALU aliases that compute without materializing plaintext operands, fused superinstructions (`ADD_MUL`, `XOR_ROTL`, `LOAD_XOR`), encrypted immediate pools, rolling PC and previous-byte ARX bytecode encryption, and 3 independently permuted `indirectbr` hubs routed dynamically by live PC, `sacc`, and register mask state. Generated interpreters run through `bcf`, `gep`, `const`, and `mba`. |
| Function merging | `merge` / `kiwi-merge` | Folds internal non-vararg, non-address-taken, non-EH functions into unified `fastcc` super-functions with shuffled encoded argument frames so downstream flattening interleaves their blocks inside one dispatcher. |
| Basic block splitting | `split` / `kiwi-split` | Breaks non-EH blocks with at least two candidate instructions (including entry blocks after static allocas) so small helpers get CFG structure before BCF and CFF. |
| Anti-decompiler | `antidecomp` / `kiwi-antidecomp` | Packs eligible static local allocas and decoy slots into one flat `[N x i8]` frame accessed through blinded byte GEPs with an opaque dead-sink call, and breaks `fshl`/`fshr`/manual rotate idioms. |
| Bogus control flow v2 | `bcf` / `kiwi-bcf` | Guards blocks with 3-family polymorphic opaque predicates (randomized 2-share 256-byte `.rodata` S-box SPN across 8 round variants, asymmetric disguised-twin 64-bit Rivest degree-3 polynomials, and round-0 absorbed 4-round Feistel bijections) with zero `v ^ c` twin signatures, plus side-effecting junk blocks and 50/50 live dual-cloned diversified paths (`KIWI_LLVM_BCF_CLONE_PROB`). |
| Control-flow flattening v2 | `cff` / `kiwi-cff` | Flattens branches and switches using 4-variant polymorphic differential state updates masked against an input-entangled 64-bit S-box-ARX path accumulator (`kw.cff.pacc`) stepped on every transition, 2 to 3 shuffled power-of-2 hubs with key-masked 32-bit anchor-relative `indirectbr` offset tables (zero raw pointers or `.reloc` entries), XOR-encoded demoted stack spills, and opaque-wired side-effecting decoys. |
| Indirect branching v2 | `ibr` / `kiwi-ibr` | Rewrites remaining `br` and `switch` terminators into `indirectbr` loads from shuffled key-masked 32-bit anchor-relative offset tables indexed with key-pool and MBA expressions (zero raw code pointers on disk). |
| Indirect calls | `icall` / `kiwi-icall` | Routes direct non-intrinsic calls through an encrypted `.data` table populated at key-pool initialization (`ReleaseBB`) and decoded via key-pool slots and MBA XOR expressions, leaving zero plaintext callee pointers in `.rdata` or `.reloc`. |
| GEP offset blinding | `gep` / `kiwi-gep` | Lowers constant struct and array `getelementptr` offsets into provenance-safe `getelementptr i8` with affine or XOR offsets blinded against random key-pool slots. |
| Comparison obfuscation v2 | `cmp` / `kiwi-cmp` | Rewrites all 10 `icmp` predicates across `i8`, `i16`, `i32`, and `i64`: `eq`/`ne` against constants compile into bijective-hash compares `P(a) == P(C)` so target literals disappear, and ordering predicates lower into borrow-bit arithmetic fed into MBA. |
| Constant blinding v2 | `const` / `kiwi-const` | Blinds `i8`/`i16`/`i32`/`i64` immediates (`>= 2`) and shift counts in arithmetic, compares, selects, stores, returns, and call arguments against random key-pool slots. |
| MBA v3 | `mba` / `kiwi-mba` | Runs last on scalar and fixed SIMD integer ops (`depth 1..3`), combining live key-pool coupled 3-variable truth-table synthesized identities (`>= 6` Mobius terms per half + head-coupled degree-2 nonlinear biases) with 6-variant polymorphic dynamically masked volatile 4-slot stack scratchpad bounces (`kw.m3.mem`), persistent cross-instruction affine and 2-share encoded chains (with full-width Hensel-Newton invertible quadratic polynomials and 2-round ARX bijections), constant multiply splitting, branchless `select` lowering, and dynamic GEP index obfuscation. |

Runtime keys live in a 16-slot `InternalLinkage` pool (`kw.key.pool.*`) initialized to dummy noise in `.data` and derived by an obfuscated 24-round ARX KDF (`__kiwi_key_init_*`) using a 3-state atomic `cmpxchg` lock. By default (`KIWI_LLVM_LAZY_INIT=1`), readers trigger initialization lazily on function entry so breaking at `main` only sees dummy noise in `.data`. Setting `KIWI_LLVM_LAZY_INIT=0` switches back to a priority-100 `.init_array` constructor. Shared libraries (`-fPIC -shared`) export zero `kw.*` symbols, C++ exception pads skip CFG passes cleanly, and Full LTO (`-flto`) and ThinLTO (`-flto=thin`) avoid double-obfuscation via a module metadata sentinel.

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

Individual passes can be invoked by name: `kiwi-split`, `kiwi-str`, `kiwi-data`, `kiwi-merge`, `kiwi-vm`, `kiwi-antidecomp`, `kiwi-bcf`, `kiwi-cff`, `kiwi-ibr`, `kiwi-icall`, `kiwi-gep`, `kiwi-cmp`, `kiwi-const`, and `kiwi-mba`.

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

__attribute__((annotate("kiwi_obf:vm")))
uint64_t license_core(uint64_t seed, int32_t rounds) { ... }

__attribute__((annotate("kiwi_obf:cff,icall,gep,cmp,mba")))
uint64_t hot_state_step(uint64_t x) { ... }

__attribute__((annotate("kiwi_noobf")))
void diagnostic_log(const char *msg) { ... }
```

## Configuration

| Variable | Default | Description |
| --- | --- | --- |
| `KIWI_LLVM_SEED` | random | Fixed string seed for reproducible builds across directories (also reads `KIWI_OLLVM_SEED`). |
| `KIWI_LLVM_PRESET` | `standard` | `light` (`data,gep,cmp,const,mba`), `balanced` (`split,str,data,bcf,cff,ibr,icall,gep,cmp,const,mba` with loop-depth-0 BCF), `standard` (13 passes including `merge` and `antidecomp`), `strong` (higher BCF/clone probability, 5 CFF decoys, depth-2 MBA), or `max` / `vm` (`strong` + `vm`). |
| `KIWI_LLVM_PASSES` | preset | Comma-separated pass list (`split,str,data,merge,vm,antidecomp,bcf,cff,ibr,icall,gep,cmp,const,mba`, `all`, `max`, or `none`). |
| `KIWI_LLVM_MODE` | `all` | `all`, `annotated`, or `filter` (auto-enabled when `KIWI_LLVM_INCLUDE` is set). |
| `KIWI_LLVM_LAZY_INIT` | `1` | Initialize the 16-slot key pool lazily on function entry (`1`) or via priority-100 `.init_array` (`0`). |
| `KIWI_LLVM_ALLOW_INLINE` | `0` | Skip early `noinline` marking of internal `kiwi_obf` functions when set to `1`. |
| `KIWI_LLVM_STR_MODE` | `stack` | `stack` (per-load permuted + inline stack decrypt/wipe with ctor fallback) or `ctor` (startup ctor only). |
| `KIWI_LLVM_SKIP_O0` | `0` | Skip automatic `-O0` obfuscation when set to `1`/`true`/`yes`/`on`. |
| `KIWI_LLVM_INCLUDE` | empty | Comma-separated substring or `*` glob patterns to obfuscate. |
| `KIWI_LLVM_EXCLUDE` | empty | Comma-separated substring or `*` glob patterns to skip. |
| `KIWI_LLVM_SPLIT_NUM` | `2` | Maximum splits per eligible basic block (`1..8`). |
| `KIWI_LLVM_BCF_PROB` | `55` | Percentage of eligible blocks guarded by BCF (`0..100`). |
| `KIWI_LLVM_BCF_CLONE_PROB` | `35` | Percentage of BCF blocks emitted as 50/50 dual-encoded live cloned paths (`0..100`). |
| `KIWI_LLVM_BCF_MAX_LOOP_DEPTH` | `1` | Skip BCF inside loops deeper than this nesting depth (`0..16`). |
| `KIWI_LLVM_CFF_DECOYS` | `3` | Side-effecting decoy states wired into flattened dispatchers (`0..12`). |
| `KIWI_LLVM_MAX_GEP` | `64` | Maximum constant GEP sites obfuscated per function (`0..512`). |
| `KIWI_LLVM_MAX_CMP` | `64` | Maximum `icmp` sites obfuscated per function (`0..512`). |
| `KIWI_LLVM_MAX_CONST` | `112` | Maximum constant sites blinded per function (`0..512`). |
| `KIWI_LLVM_MBA_DENSITY` | `70` | Percentage of user binary ops rewritten by MBA (`0..100`). |
| `KIWI_LLVM_MBA_DEPTH` | `1` | MBA substitution rounds (`1..3`). |
| `KIWI_LLVM_STATS` | `0` | Print per-module pass counts and BB/instruction growth to stderr when set to `1`. |
| `KIWI_LLVM_REPORT` | empty | Write metrics JSON to a file, append per-TU lines when ending in `.jsonl`, or write per-module files into a directory ending in `/`. |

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

## Benchmark (Linux x86_64, Clang 20.1.8, `-O2 -fPIE`, `KIWI_LLVM_SEED=202604`)

Measured on `tests/test_suite.c` (binary size, IR delta, secret leakage) and `tests/bench_kernel.c` (per-iteration latency):

| Preset | Bytes | Size ratio | BB delta | Inst delta | ns / op | Slowdown | Secret leak |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `baseline` | 21,216 | 1.00x | - | - | 9.33 | 1.00x | yes |
| `light` | 284,888 | 13.43x | 233 -> 351 | 10,300 -> 65,377 | 147.84 | 15.85x | yes |
| `balanced` | 1,040,792 | 49.06x | 359 -> 1,038 | 11,226 -> 234,958 | 1,277.29 | 136.90x | no |
| `standard` | 1,244,184 | 58.64x | 374 -> 1,806 | 11,705 -> 262,614 | 849.72 | 91.07x | no |
| `strong` | 1,788,952 | 84.32x | 374 -> 2,685 | 11,705 -> 378,211 | 1,678.22 | 179.87x | no |
| `max` | 2,409,656 | 113.58x | 865 -> 3,516 | 62,270 -> 501,566 | 3,488.90 | 373.94x | no |

## License

MIT, see [LICENSE](LICENSE).
