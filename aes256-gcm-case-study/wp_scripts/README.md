# Deterministic WP Proof Scripts (`wp_scripts/`)

This directory supports deterministic `-wp-script batch` replay for the constant-time algebraic S-Box and $\mathrm{GF}(2^8)$ inversion functions (`aes256_gf_inv_ct`, `aes256_sbox_ct`, and `aes256_inv_sbox_ct`) in [aes256_block.c](../c/aes256_block.c).

## Strategy-to-Batch Replay Workflow

1. All non-strategy functions across [aes256_block.c](../c/aes256_block.c), [ghash_gf128.c](../c/ghash_gf128.c), [aes256_gcm.c](../c/aes256_gcm.c), and [tls13_record_aead.c](../c/tls13_record_aead.c) discharge automatically via WP Qed + Alt-Ergo + Z3 + CVC5 without proof scripts.
2. For the constant-time $\mathrm{GF}(2^8)$ inversion and S-Box equivalence functions in [aes256_block.c](../c/aes256_block.c), pure kernel-Qed `ProofStrategy` definitions use built-in `Wp.range` (`0..255`), `Wp.unfold`, and `Wp.compute` with `-wp-auto-depth 30` and zero SMT calls.
3. [run_wp_replay.sh](../scripts/run_wp_replay.sh) enforces the mandatory 2-stage replay (never mixing `-wp-prover tip` with SMT solvers in one invocation): Stage 1 runs `-wp-strategy-engine -wp-prover tip -wp-script update` on the strategy-backed functions (or loads pinned scripts from `wp_scripts/script/` if present), then Stage 2 runs full-TU `-wp -wp-rte -wp-script batch -wp-prover script,alt-ergo,z3,cvc5 -wp-cache none`.
4. To materialize and pin generated JSON proof scripts inside `wp_scripts/script/`, run `WP_SAVE_SCRIPTS=1 bash scripts/run_wp_replay.sh`.
