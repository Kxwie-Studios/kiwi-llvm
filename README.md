<div align="center">
  <img src="./logo.svg" width="80" height="80" alt="kiwi-llvm logo" />
  <h1>kiwi-llvm</h1>
  <p><strong>Modular LLVM 18-21 New Pass Manager obfuscation plugin for C, C++, and Rust</strong></p>
  <p>
    <a href="https://github.com/Kxwie-Studios/kiwi-llvm/releases/latest"><img src="https://img.shields.io/github/v/release/Kxwie-Studios/kiwi-llvm?style=flat-square" alt="Release" /></a>
    <a href="https://github.com/Kxwie-Studios/kiwi-llvm/actions"><img src="https://img.shields.io/github/actions/workflow/status/Kxwie-Studios/kiwi-llvm/ci.yml?branch=main&style=flat-square" alt="CI" /></a>
    <a href="#build"><img src="https://img.shields.io/badge/LLVM-18%20|%2019%20|%2020%20|%2021-informational?style=flat-square" alt="LLVM 18-21" /></a>
    <a href="./LICENSE"><img src="https://img.shields.io/badge/license-MIT-lightgrey?style=flat-square" alt="License: MIT" /></a>
  </p>
  <p>
    Out-of-tree C++17 LLVM IR obfuscation pass plugin with seven composable passes: basic block splitting, startup string encryption, asm-barrier bogus control flow, ARX-keyed control-flow flattening, PIC/PIE-safe indirect branching, volatile constant blinding, and multi-variant MBA substitution.
  </p>
  <p>
    <a href="https://github.com/Kxwie-Studios/kiwi-llvm/releases/latest">Releases</a> ·
    <a href="./CHANGELOG.md">Changelog</a> ·
    <a href="./SECURITY.md">Security</a>
  </p>
</div>

## Pipeline

Passes run in a fixed order so later passes harden IR introduced by earlier ones:

| Pass | Flag / `opt` name | What it does |
| --- | --- | --- |
| String encryption | `str` / `kiwi-str` | Encrypts local C-string globals with a per-string ARX keystream and registers a priority-101 constructor (`llvm.global_ctors`) that decrypts in place before C++ static initializers and `main()`. |
| Basic block splitting | `split` / `kiwi-split` | Breaks linear non-EH blocks into randomized sub-blocks so single-block routines gain CFG structure before flattening. |
| Bogus control flow | `bcf` / `kiwi-bcf` | Inserts two-term algebraic opaque predicates (`(x^2 + x) & 1 == 0` and `((2k+1)^2 - 1) & 7 == 0`) behind inline-asm register barriers, cloning only pure instructions into decoy blocks. |
| Control-flow flattening | `cff` / `kiwi-cff` | Replaces branches and switches with a `SwitchInst` dispatcher driven by a per-transition rolling ARX/XOR state key. |
| Indirect branching | `ibr` / `kiwi-ibr` | Rewrites direct `br` terminators into `indirectbr` loads from a shuffled per-function `blockaddress` table using runtime-decrypted indices. Safe under `-fPIC` and `-fPIE`. |
| Constant blinding | `const` / `kiwi-const` | Splits non-trivial 32-bit and 64-bit integer immediates against a volatile runtime global share and asm barrier. |
| MBA substitution | `mba` / `kiwi-mba` | Runs last. Rewrites integer `Add`, `Sub`, `Xor`, `And`, and `Or` ops (including injected BCF, CFF, and IBR math) with randomized linear Mixed Boolean-Arithmetic identities over `Z / 2^w Z`. |

Functions with C++ exception pads (`invoke`/`landingpad`), `callbr`, `musttail`, `inalloca`, or non-hoistable dynamic allocas skip CFG passes cleanly and still receive constant blinding and MBA.

## Usage

### Clang (C and C++)

```bash
KIWI_LLVM_SEED=202604 KIWI_LLVM_PRESET=strong \
  clang -O2 -fPIE -fpass-plugin=./build/libKiwiLlvmPass.so app.c -o app
```

### `opt` (standalone IR pipeline)

```bash
KIWI_LLVM_SEED=202604 opt -load-pass-plugin=./build/libKiwiLlvmPass.so \
  -passes="verify,kiwi-obf,verify" -S input.ll -o output.ll
```

Individual passes can be run by name: `kiwi-split`, `kiwi-str`, `kiwi-bcf`, `kiwi-cff`, `kiwi-ibr`, `kiwi-const`, and `kiwi-mba`.

### Nightly Rust

Match the LLVM major version bundled by your nightly `rustc` (`rustc -vV`):

```bash
KIWI_LLVM_SEED=202604 KIWI_LLVM_INCLUDE=verify_license,decrypt_payload \
  RUSTFLAGS="-Z llvm-plugins=/abs/path/libKiwiLlvmPass.so" \
  cargo +nightly build --release
```

### Per-function annotations

```c
__attribute__((annotate("kiwi_obf")))
uint32_t verify_token(const uint8_t *buf, size_t len) { ... }

__attribute__((annotate("kiwi_obf:cff,mba")))
uint64_t hot_state_step(uint64_t x) { ... }

__attribute__((annotate("kiwi_noobf")))
void diagnostic_log(const char *msg) { ... }
```

Set `KIWI_LLVM_MODE=annotated` to touch only annotated functions.

## Configuration

| Variable | Default | Description |
| --- | --- | --- |
| `KIWI_LLVM_SEED` | random | Fixed string seed for reproducible builds (also reads `KIWI_OLLVM_SEED`). |
| `KIWI_LLVM_PRESET` | `standard` | `light` (`const,mba`), `standard` (all 7 passes), or `strong` (higher BCF probability, nested depth-2 MBA, 3 splits). |
| `KIWI_LLVM_PASSES` | preset | Comma-separated pass list (`split,str,bcf,cff,ibr,const,mba`, `all`, or `none`). |
| `KIWI_LLVM_MODE` | `all` | `all`, `annotated`, or `filter` (auto-enabled when `KIWI_LLVM_INCLUDE` is set). |
| `KIWI_LLVM_INCLUDE` | empty | Comma-separated substring or `*` glob patterns to obfuscate. |
| `KIWI_LLVM_EXCLUDE` | empty | Comma-separated substring or `*` glob patterns to skip. |
| `KIWI_LLVM_SPLIT_NUM` | `2` | Maximum splits per eligible basic block (`1..8`). |
| `KIWI_LLVM_BCF_PROB` | `55` | Percentage of non-entry blocks guarded by BCF (`0..100`). |
| `KIWI_LLVM_MBA_DENSITY` | `70` | Percentage of user binary ops rewritten by MBA (`0..100`). |
| `KIWI_LLVM_MBA_DEPTH` | `1` | MBA substitution rounds (`1` or `2`). |
| `KIWI_LLVM_STATS` | `0` | Print per-module pass counts to stderr when set to `1`. |
| `KIWI_LLVM_SKIP_O0` | `0` | Skip plugin execution when compiling at `-O0`. |

## Build

Requires CMake 3.20+, Ninja or Make, and LLVM development headers (`18`, `19`, `20`, or `21`).

```bash
# Linux (Ubuntu/Debian with llvm-20-dev)
cmake -S . -B build -G Ninja \
  -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_CXX_COMPILER=clang++-20 \
  -DLLVM_DIR=/usr/lib/llvm-20/lib/cmake/llvm
cmake --build build -j

# Run IR verifier + C/C++ functional + string erasure + determinism suite
bash tests/run_tests.sh build/libKiwiLlvmPass.so clang-20 clang++-20 opt-20
```

On Windows, link against an LLVM built with `-DLLVM_LINK_LLVM_DYLIB=ON` or `-DLLVM_EXPORT_SYMBOLS_FOR_PLUGINS=ON` (`-DKIWI_LLVM_PLUGIN_HOST_LIB=path/to/opt.lib`) to avoid duplicate `PassRegistry` singletons.

## License

MIT, see [LICENSE](LICENSE).
