# Deterministic WP Proof Scripts (`wp_scripts/`)

This directory supports deterministic `-wp-script batch` replay for any translation unit in [tls13-cnsa2-case-study](../README.md) that uses declarative `ProofStrategy` definitions.

## Replay Workflow

1. All 4 core ISO C99 translation units ([tls13_wire.c](../c/tls13_wire.c), [tls13_state.c](../c/tls13_state.c), [tls13_client.c](../c/tls13_client.c), and [tls13_server.c](../c/tls13_server.c)) are verified with closed zero-axiom ACSL contracts ([tls13_wire_spec.h](../c/tls13_wire_spec.h), [tls13_state_spec.h](../c/tls13_state_spec.h), [tls13_client_spec.h](../c/tls13_client_spec.h), and [tls13_server_spec.h](../c/tls13_server_spec.h)) against read-only sibling headers from [p384-case-study](../../p384-case-study/README.md), [sha3-kdf-case-study](../../sha3-kdf-case-study/README.md), [mlkem1024-case-study](../../mlkem1024-case-study/README.md), [secp384r1-mlkem1024-case-study](../../secp384r1-mlkem1024-case-study/README.md), [aes256-gcm-case-study](../../aes256-gcm-case-study/README.md), and [mldsa87-case-study](../../mldsa87-case-study/README.md).
2. [run_wp_replay.sh](../scripts/run_wp_replay.sh) overlays all 12/12 canonical Rocq-proved `frama_c_wp/*.mlw` theories into a writable temporary `-wp-share` directory, enforces `-wp-cache none`, and runs `-wp -wp-rte -wp-prover alt-ergo,z3,cvc5` across all 4 translation units.
3. If any translation unit contains `ProofStrategy` annotations, [run_wp_replay.sh](../scripts/run_wp_replay.sh) enforces the mandatory 2-stage replay (Stage 1 pure Qed `-wp-prover tip -wp-script update`, followed by Stage 2 `-wp-script batch -wp-prover script,alt-ergo,z3,cvc5`), never mixing `tip` with SMT solvers in one invocation.
4. Every translation unit is additionally audited by a fail-closed `WP_UNSOUND` diagnostic gate and an isolated Stage 3 `-wp-smoke-tests -wp-prover alt-ergo,cvc5` vacuity pass.
