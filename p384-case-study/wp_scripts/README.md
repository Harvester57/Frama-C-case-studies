# Deterministic WP Proof Scripts (`wp_scripts/`)

This directory supports deterministic `-wp-script batch` replay for [p384-case-study](../README.md) whenever any translation unit declares WP `ProofStrategy` definitions.

## Automated Replay Policy

1. All four core P-384 C99 translation units ([p384_field.c](../c/p384_field.c), [p384_scalar.c](../c/p384_scalar.c), [p384_curve.c](../c/p384_curve.c), and [p384_ecdsa.c](../c/p384_ecdsa.c)) are verified modularly under `-wp -wp-rte -wp-cache none` with all 12 canonical Rocq-proved `.mlw` theories overlaid from [canonical_mlw](https://github.com/Harvester57/Frama-C-verification/tree/main/wp-why3-proofcheck/mlw_sync/canonical_mlw) into a staged writable `-wp-share`.
2. Every proof obligation across Layers 1, 2, and 3 discharges automatically via WP Qed + Alt-Ergo 2.6.4 + CVC5 1.1.2 + Z3 4.13.3 using explicit ghost witnesses and closed zero-axiom ACSL contracts, requiring zero hand-edited proof scripts.
3. [run_wp_replay.sh](../scripts/run_wp_replay.sh) enforces strict 2-stage separation whenever a TU declares `ProofStrategy` or pins scripts under `wp_scripts/<tu>/`: Stage 1 runs pure Qed `-wp-prover tip -wp-script update` and Stage 2 runs full-TU `-wp-script batch -wp-prover script,alt-ergo,z3,cvc5` (never mixing `tip` and SMT solvers in a single pass).
