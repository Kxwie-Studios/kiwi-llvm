# Changelog

## v1.0.0

- Initial release of the modular LLVM 18-21 New Pass Manager obfuscation plugin (`libKiwiLlvmPass`).
- Added seven composable passes: `split`, `str`, `bcf`, `cff`, `ibr`, `const`, and `mba`.
- Added `__attribute__((annotate("kiwi_obf")))`, `kiwi_obf:<passes>`, `kiwi_noobf`, glob include/exclude filters, deterministic seeding (`KIWI_LLVM_SEED`), and `light`/`standard`/`strong` presets.
- Added automated IR Verifier, C/C++ parity, exception unwinding, priority-101 global constructor string encryption, and seed-determinism tests across Linux LLVM 18/19/20 and macOS ARM64.
