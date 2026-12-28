# Changelog

## v1.0.0

- Modular LLVM 18-21 New Pass Manager obfuscation plugin (`libKiwiLlvmPass`) with eight composable passes: `split`, `str`, `bcf`, `cff`, `ibr`, `icall`, `const`, and `mba`.
- Hybrid string encryption with callsite stack decryption + volatile wipe for non-escaping literals and priority-101 `llvm.global_ctors` fallback.
- Four wrapping-safe algebraic opaque predicate families in BCF, decoy switch states in ARX-keyed CFF, PIC/PIE-safe indirect branches and indirect call tables, affine constant blinding, and affine-wrapped MBA.
- Annotation/glob targeting (`kiwi_obf`, `kiwi_obf:<passes>`, `kiwi_noobf`), deterministic seeding (`KIWI_LLVM_SEED`), stderr telemetry (`KIWI_LLVM_STATS`), and JSON metrics output (`KIWI_LLVM_REPORT`).
