# Changelog

## v1.2.0

- Replaced static plaintext `.data` key globals with a priority-100 atomic `llvm.global_ctors` key-schedule constructor (`__kiwi_key_init_*`) that derives all internal keys (`opaque.seed`, `opaque.salt`, `ibr.key`, `icall.key`, `const.share`, `str.master`) at runtime from 3-share rotate/affine formulas behind opaque inline-asm barriers.
- Randomized string stream-cipher topologies, shift triples, odd multipliers, index mixing, and round counts per module, and routed generated `__kiwi_str_stack_dec_*` / `__kiwi_str_dec_*` helpers through downstream obfuscation passes (`split`, `bcf`, `cff`, `cmp`, `const`, `mba`).
- Added 64/128-bit fixed SIMD integer vector barriers (`=x,0` on x86_64 SSE2 and `=w,0` on AArch64 NEON) so LLVM InstCombine cannot simplify polynomial MBA identities on SIMD vectors.
- Guarded automatic pipeline execution with a `kiwi.llvm.done` module metadata sentinel to prevent double-obfuscation across LTO PreLink/PostLink phases on LLVM 18/19 and 20+, and added Full LTO (`-flto`) and ThinLTO (`-flto=thin`) plus matching-LLVM Rust smoke tests to `tests/run_tests.sh`.
- Extended `scripts/benchmark.sh` with a monotonic-clock compute kernel (`tests/bench_kernel.c`) reporting runtime latency (`ns/op` and slowdown) alongside binary size and IR growth.
- Serialized GitHub Release creation in `.github/workflows/release.yml` (`prepare-release` before parallel `publish-linux` and `publish-macos` `--clobber` uploads) and aligned macOS release runner to `macos-14`.

## v1.1.0

- Added provenance-safe GEP struct/array offset blinding (`gep` / `kiwi-gep`) and affine/shifted comparison obfuscation (`cmp` / `kiwi-cmp`), bringing the pipeline to 10 passes.
- Upgraded MBA to v2 with invertible quadratic permutation polynomials (`P(x) = a0 + a1*x + (c*2^(w/2))*x^2`) behind opaque barriers, fixed SIMD integer vector support, `undef`/`poison` safety, and user-first budgeting.
- Expanded string encryption to cover UTF-16 `u"..."` literals, Rust non-NUL `&'static str` byte arrays and packed `<{ [N x i8] }>` structs, preserved `>=16`-byte stack buffer alignment, added 3-state atomic `cmpxchg` ctor synchronization, and tagged encrypted globals for double-run idempotency.
- Fixed internal runtime globals leaking keys into `.dynsym` (`InternalLinkage` + hashed suffix), restricted inline-asm barriers to 64-bit register widths, fixed `-O0` (`optnone`) handling and `KIWI_LLVM_SKIP_O0` bool parsing, fixed `IndirectBranchPass` duplicate-target `PHINode` edge removal and constant `.data.rel.ro` jump/call tables, eliminated unreachable blocks before CFF, and reordered `icall` ahead of `gep`/`cmp`/`const`/`mba`.
- Added `balanced` preset, loop-depth BCF throttling (`KIWI_LLVM_BCF_MAX_LOOP_DEPTH`), cross-directory basename seed determinism, multi-TU JSONL/directory reports, `scripts/benchmark.sh`, and expanded IR edge-case + multithreaded C++ tests.

## v1.0.0

- Modular LLVM 18-23 New Pass Manager obfuscation plugin (`libKiwiLlvmPass`) with eight composable passes: `split`, `str`, `bcf`, `cff`, `ibr`, `icall`, `const`, and `mba`.
- Hybrid string encryption with callsite stack decryption + volatile wipe for non-escaping literals and priority-101 `llvm.global_ctors` fallback.
- Four wrapping-safe algebraic opaque predicate families in BCF, decoy switch states in ARX-keyed CFF, PIC/PIE-safe indirect branches and indirect call tables, affine constant blinding, and affine-wrapped MBA.
- Annotation/glob targeting (`kiwi_obf`, `kiwi_obf:<passes>`, `kiwi_noobf`), deterministic seeding (`KIWI_LLVM_SEED`), stderr telemetry (`KIWI_LLVM_STATS`), and JSON metrics output (`KIWI_LLVM_REPORT`).
