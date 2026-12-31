# Changelog

## v2.2.0

- Fixed an LLVM 23 `X86AsmPrinter` segfault (`0xC0000005` via `MO_CImmediate` on `IMUL32rri`/`ADD32ri`) in `BogusControlFlowPass` caused by `APInt(bitWidth, val, false)` leaving unmasked upper 32 bits in `APInt::U.VAL` under NDEBUG builds; switched to `implicitTrunc = true` and dropped poison-generating flags (`nsw`/`nuw`/`exact`) in synthesized junk blocks.
- Upgraded `emitBijectionOpaqueTrue` in `ObfUtils` to a 2-round 2-share 256-byte `.rodata` S-box SPN bijection (`emitSBoxSpnBijection64`), eliminating pure-bitvector Z3 opaque predicate reductions when `RuntimeKeyPool` is active.
- Eliminated binary-level pure-SSA SiMBA collapses across all passes by splitting linear MBA expressions across indexed volatile `[4 x i64]` stack scratchpads in `ControlFlowFlatteningPass`, `IndirectBranchPass`, `IndirectCallPass`, `BogusControlFlowPass`, `VirtualizationPass`, and `MbaSubstitutionPass` (including partial-prefix non-elementary validation in 3-variable MBA synthesis and scratchpad barriers between persistent-chain ARX encode/decode pairs), dropping strict dataflow-aware SiMBA collapses to `0/7079` across `light`, `balanced`, `standard`, `strong`, and `max` presets while cutting `standard` latency to `593 ns/op` and `strong` to `925 ns/op`.

## v2.1.0

- Added a per-module 2-share masked 256-byte Fisher-Yates S-box (`kw.sbox.s0.*`, `kw.sbox.s1.*`) and `emitSBoxArxStep64` / `emitArgEntangledSeed64` in `ObfUtils` so CFF (`kw.cff.pacc`) and VM (`kw.vm.sacc`) state accumulators seed from live function arguments across 4 nonlinear S-box-ARX rounds and step on every block transition or VM dispatch.
- Upgraded `VirtualizationPass` (`kiwi-vm`) to stateful encoded-domain ALU execution (`ADD`, `SUB`, `XOR`, `AND`, `OR` aliases operating directly under per-step S-box-ARX register keys without materializing plaintext operands or results in registers).
- Upgraded `MbaSubstitutionPass` (`kiwi-mba`) to bounce scalar 3-variable synthesized MBA intermediates through a function-entry volatile `[4 x i64]` stack scratchpad (`kw.m3.mem`) with dynamic masked slot indexing to break pure-SSA linear MBA simplifiers.
- Fixed an ABA pointer-reuse nondeterminism bug in `MbaSubstitutionPass::encodePersistentChains` on macOS ARM64 LLVM 23 by separating chain discovery from instruction erasure, fixed `GepObfuscationPass` to skip S-box globals, named `emitSBoxArxStep64` GEP nodes, and migrated macOS CI and release runners from `macos-14` to `macos-15` (verified green on Linux LLVM 18, 19, 20 and macOS ARM64 Homebrew LLVM 23.1.7).

## v2.0.0

- Replaced the 6 single runtime key globals and priority-100 `.init_array` bottleneck with a 16-slot key pool (`kw.key.pool.*`), a 32-word `.rodata` seed table, and a 24-round ARX KDF with per-module randomized round multipliers (zero textbook SplitMix64 or golden-ratio constants) inside an atomic 3-state `cmpxchg` initializer that runs through downstream obfuscation passes (`split`, `bcf`, `cff`, `cmp`, `mba`). Added `KIWI_LLVM_LAZY_INIT=1` (on by default) to trigger key derivation lazily on function entry instead of before `main`, with `KIWI_LLVM_LAZY_INIT=0` restoring `.init_array` startup initialization.
- Added an early `registerPipelineStartEPCallback` anti-inlining pass that marks internal `kiwi_obf`-annotated functions `noinline` before `-O2` inlines away `icall`, `merge`, and `vm` targets (configurable via `KIWI_LLVM_ALLOW_INLINE=1`).
- Upgraded `StringEncryptionPass` with a self-contained intra-procedural `Use` worklist up to 1024 bytes covering C strings, UTF-16 `u"..."`, and Rust slices/packed structs across three modes: per-load inline permuted byte decoding (no contiguous plaintext buffer anywhere in memory), inlined per-callsite polymorphic stack decryption followed by volatile PRNG noise wipes, and obfuscated ctor decryption for escaping globals.
- Added `DataObfuscationPass` (`data` / `kiwi-data`) to split constant integer arrays into decoy-padded 2-share permuted tables masked with a 64-bit ARX-Mul hash coupled to key-pool slots, and shred constant integer-struct arrays from AoS into split-SoA per-field tables.
- Added `FunctionMergePass` (`merge` / `kiwi-merge`) to fold internal non-vararg, non-address-taken, non-EH functions into unified `fastcc` super-functions with shuffled encoded argument frames before flattening.
- Added `AntiDecompilerPass` (`antidecomp` / `kiwi-antidecomp`) for pure-IR aliased stack-frame packing with opaque dead-sink calls and rotate-idiom breaking (`llvm.fshl`/`llvm.fshr` and shift-or patterns).
- Added `VirtualizationPass` (`vm` / `kiwi-vm`) compiling eligible functions into a per-function shuffled bytecode ISA with 56 distinct multi-alias handler blocks across 64 slots, rolling-key encoded `i64` registers (`kw.vm.rkeys`) paired with provenance-safe `ptr` registers, fused superinstructions (`ADD_MUL`, `XOR_ROTL`, `LOAD_XOR`), encrypted immediate pools, rolling PC and previous-byte ARX bytecode encryption, and 3 independently permuted `indirectbr` hubs routed dynamically by live PC and register mask state. Generated interpreters run through `bcf`, `gep`, `const`, and `mba`.
- Upgraded `ControlFlowFlatteningPass` to differential state transitions (eliminating key cancellation and plain `select` targets), multi-hub threaded `indirectbr` dispatch, XOR-encoded demoted stack spills, and opaque-wired side-effecting decoys. Lowered `BasicBlockSplitPass` threshold to `< 2` instructions and extended `IndirectBranchPass` to cover `SwitchInst` with MBA-masked indices.
- Upgraded `BogusControlFlowPass` to asymmetric disguised-twin 64-bit Rivest degree-3 polynomial (Horner vs split blinded monomial) and round-0 absorbed 4-round Feistel opaque predicates with zero `v ^ c` twin signatures, 50/50 dual-encoded live cloned paths (`KIWI_LLVM_BCF_CLONE_PROB`), and side-effecting junk blocks. Extended `CompareObfuscationPass` to `i8`/`i16`/`i32`/`i64` and all 10 `icmp` predicates using bijective-hash constant compares and borrow-bit arithmetic.
- Upgraded `MbaSubstitutionPass` to live key-pool coupled 3-variable truth-table synthesized identities, persistent cross-instruction affine and 2-share encoded chains with full-width Hensel-Newton invertible quadratic polynomials and 2-round ARX bijections, constant multiply splitting, branchless `select` lowering, and dynamic GEP index obfuscation up to depth 3. Extended `ConstantBlindingPass` to `i8`, small constants (`>= 2`), and shift amounts using random key-pool slots.
- Added the `max` / `vm` preset and expanded `tests/run_tests.sh` and `scripts/benchmark.sh` to verify all 14 passes individually and end-to-end, including zero plaintext string and constant-table leaks (`ROUNDS[]`, `TARGETS[]`, `FLAG_CT[]`).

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
