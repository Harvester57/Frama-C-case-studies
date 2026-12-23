# Deterministic WP Proof Scripts (`wp_scripts/`)

This directory supports deterministic `-wp-script batch` replay for any translation unit in [ccsds-sdls-ep-case-study](../README.md) that uses declarative `ProofStrategy` definitions.

## Replay Workflow

1. All 4 core ISO C99 translation units ([sdls_sa.c](../c/sdls_sa.c), [sdls_frame.c](../c/sdls_frame.c), [sdls_ep.c](../c/sdls_ep.c), and [sdls_link.c](../c/sdls_link.c)) are verified with closed zero-axiom ACSL contracts ([sdls_sa_spec.h](../c/sdls_sa_spec.h), [sdls_frame_spec.h](../c/sdls_frame_spec.h), [sdls_ep_spec.h](../c/sdls_ep_spec.h), and [sdls_link_spec.h](../c/sdls_link_spec.h)) against read-only sibling headers from [aes256-gcm-case-study](../../aes256-gcm-case-study/README.md) and [ccsds-rs255-case-study](../../ccsds-rs255-case-study/README.md).
2. [run_wp_replay.sh](../scripts/run_wp_replay.sh) overlays all 12/12 canonical Rocq-proved `frama_c_wp/*.mlw` theories into a writable temporary `-wp-share` directory, enforces `-wp-cache none`, and runs `-wp -wp-rte -wp-prover alt-ergo,z3,cvc5` across all 4 translation units.
3. If any translation unit contains `ProofStrategy` annotations, [run_wp_replay.sh](../scripts/run_wp_replay.sh) enforces the mandatory 2-stage replay (Stage 1 pure Qed `-wp-prover tip -wp-script update`, followed by Stage 2 `-wp-script batch -wp-prover script,alt-ergo,z3,cvc5`), never mixing `tip` with SMT solvers in one invocation.
4. Every translation unit is additionally audited by a fail-closed `WP_UNSOUND` diagnostic gate and an isolated Stage 3 `-wp-smoke-tests -wp-prover alt-ergo,cvc5` vacuity pass.
