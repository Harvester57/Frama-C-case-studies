# Deterministic WP Proof Scripts (`wp_scripts/`)

This directory supports deterministic `-wp-script batch` replay for the declarative Qed `ProofStrategy` obligations in [ccsds_gf256.c](../c/ccsds_gf256.c) across the CCSDS 131.0-B-5 / 132.0-B-3 / 133.0-B-2 verification suite.

## Strategy-to-Batch Replay Workflow

1. All 4 core translation units ([ccsds_gf256.c](../c/ccsds_gf256.c), [ccsds_rs255.c](../c/ccsds_rs255.c), [ccsds_sync_crc.c](../c/ccsds_sync_crc.c), and [ccsds_packet.c](../c/ccsds_packet.c)) are verified with all 12 canonical Rocq-proved `.mlw` theories overlaid into `-wp-share` and `-wp-cache none`.
2. Any translation unit declaring pure kernel-Qed `ProofStrategy` tactics (specifically `ccsds_gf_inv`, `ccsds_conv_to_dual`, and `ccsds_dual_to_conv` in [ccsds_gf256.c](../c/ccsds_gf256.c) using `Wp.range` over `0..255` + `Wp.unfold` + `Wp.compute`) executes in strict 2-stage mode inside [run_wp_replay.sh](../scripts/run_wp_replay.sh):
   - **Stage 1**: `-wp-strategy-engine -wp-auto-depth 30 -wp-fct ccsds_gf_inv,ccsds_conv_to_dual,ccsds_dual_to_conv -wp-script update -wp-prover tip -wp-cache none` (pure Qed, zero SMT calls).
   - **Stage 2**: Full-TU `-wp -wp-rte -wp-script batch -wp-prover script,alt-ergo,z3,cvc5 -wp-cache none`.
3. Translation units without `ProofStrategy` blocks discharge directly under `-wp -wp-rte -wp-prover alt-ergo,z3,cvc5 -wp-cache none`.
4. Every translation unit is additionally audited by a fail-closed `WP_UNSOUND_RE` diagnostic scan and an isolated Stage 3 `-wp-smoke-tests` vacuity pass (`alt-ergo,cvc5`).
5. To materialize and pin generated script files under `wp_scripts/<stem>/script/`, run `WP_SAVE_SCRIPTS=1 bash scripts/run_wp_replay.sh`.
