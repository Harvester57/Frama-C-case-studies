# Deterministic WP Proof Scripts (`wp_scripts/`)

This directory supports deterministic `-wp-script batch` replay for [mlkem1024-case-study](../README.md) whenever any translation unit declares WP `ProofStrategy` definitions.

## Automated Replay Policy

1. All four core FIPS 203 ML-KEM-1024 C99 translation units ([mlkem1024_ntt.c](../c/mlkem1024_ntt.c), [mlkem1024_codec.c](../c/mlkem1024_codec.c), [mlkem1024_pke.c](../c/mlkem1024_pke.c), and [mlkem1024_kem.c](../c/mlkem1024_kem.c)) are verified modularly under `-wp -wp-rte -wp-cache none` with `-cpp-extra-args="-I${SHA3_C_DIR}"` (linking the verified FIPS 202 Keccak/SHA-3/SHAKE contracts in [sha3_keccak_spec.h](../../sha3-kdf-case-study/c/sha3_keccak_spec.h)) and all 12 canonical Rocq-proved `.mlw` theories overlaid from [canonical_mlw](https://github.com/Harvester57/Frama-C-verification/tree/main/wp-why3-proofcheck/mlw_sync/canonical_mlw) into a staged writable `-wp-share`.
2. Proof obligations discharge automatically via WP Qed + Alt-Ergo + CVC5 + Z3 using closed zero-axiom ACSL contracts, requiring zero hand-edited proof scripts.
3. [run_wp_replay.sh](../scripts/run_wp_replay.sh) enforces strict 2-stage separation whenever a TU declares `ProofStrategy` or pins scripts under `wp_scripts/<tu>/`: Stage 1 runs pure Qed `-wp-prover tip -wp-script update` and Stage 2 runs full-TU `-wp-script batch -wp-prover script,alt-ergo,z3,cvc5` (never mixing `tip` and SMT solvers in a single pass), followed by an isolated `-wp-smoke-tests` vacuity pass (`alt-ergo,cvc5`) and fail-closed `WP_UNSOUND` diagnostic auditing.
