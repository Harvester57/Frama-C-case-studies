# Deterministic WP Proof Scripts (`wp_scripts/`)

This directory supports deterministic `-wp-script batch` replay for [sha3-kdf-case-study](../README.md) whenever any translation unit declares WP `ProofStrategy` definitions.

## Automated Replay Policy

1. All three core SHA-3 / SHAKE / SHA-384 / HMAC / HKDF C99 translation units ([sha3_keccak.c](../c/sha3_keccak.c), [sha384_core.c](../c/sha384_core.c), and [hmac_hkdf.c](../c/hmac_hkdf.c)) are verified modularly under `-wp -wp-rte -wp-cache none` with all 12 canonical Rocq-proved `.mlw` theories overlaid from [canonical_mlw](https://github.com/Harvester57/Frama-C-verification/tree/main/wp-why3-proofcheck/mlw_sync/canonical_mlw) into a staged writable `-wp-share`.
2. Proof obligations discharge automatically via WP Qed + Alt-Ergo + CVC5 + Z3 using closed zero-axiom ACSL contracts, requiring zero hand-edited proof scripts.
3. [run_wp_replay.sh](../scripts/run_wp_replay.sh) enforces strict 2-stage separation whenever a TU declares `ProofStrategy` or pins scripts under `wp_scripts/<tu>/`: Stage 1 runs pure Qed `-wp-prover tip -wp-script update` and Stage 2 runs full-TU `-wp-script batch -wp-prover script,alt-ergo,z3,cvc5` (never mixing `tip` and SMT solvers in a single pass), followed by an isolated `-wp-smoke-tests` vacuity pass (`alt-ergo,cvc5`) and fail-closed `WP_UNSOUND` diagnostic auditing.
