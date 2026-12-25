# Deterministic WP Proof Scripts (`wp_scripts/`)

This directory supports deterministic `-wp-script batch` replay for any translation unit in [anssi-x509-case-study](../README.md) that uses declarative `ProofStrategy` definitions.

## Replay Workflow

1. All 5 upstream ANSSI ISO C99 translation units ([x509-utils.c](../c/x509-utils.c), [x509-common.c](../c/x509-common.c), [x509-crl-parser.c](../c/x509-crl-parser.c), [x509-cert-parser.c](../c/x509-cert-parser.c), and [x509-parser.c](../c/x509-parser.c)) are verified together with closed zero-axiom ACSL contracts ([x509-utils.h](../c/x509-utils.h), [x509-common.h](../c/x509-common.h), [x509-crl-parser.h](../c/x509-crl-parser.h), [x509-cert-parser.h](../c/x509-cert-parser.h), and [x509-parser.h](../c/x509-parser.h)) with strict Eva/WP isolation (`eva_wp_chaining: false`).
2. [run_wp_replay.sh](../scripts/run_wp_replay.sh) overlays all 12/12 canonical Rocq-proved `frama_c_wp/*.mlw` theories into a writable temporary `-wp-share` directory, enforces `-wp-no-init-const` and `-wp-cache none`, and runs `-wp -wp-rte -wp-prover alt-ergo,cvc5` (`0` Z3 `4.13.3` goals) across all 5 hardened ANSSI library translation units together.
3. Every run is audited by a fail-closed `WP_UNSOUND` diagnostic gate (zero `[wp:unsupported:union]`, zero `Memory model hypotheses`, zero `pedantic-assigns`), exact goal accounting (`len(goals) + Terminating + Unreachable == log_total`), and an isolated Stage 3 `-wp-smoke-tests -wp-smoke-timeout 5 -wp-prover alt-ergo,cvc5` vacuity pass across all 9 public API entry points (`73 / 73` passed), and cross-replayed on upstream Frama-C (`FRAMA_C_BIN=frama-c`) with bit-identical goal counts.
