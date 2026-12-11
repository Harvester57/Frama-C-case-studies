# Deterministic WP Proof Scripts (`wp_scripts/`)

This directory supports deterministic `-wp-script batch` replay for the constant-time algebraic S-Box and $\mathrm{GF}(2^8)$ inversion functions (`aes_gf_inv_ct`, `aes_sbox_ct`, and `aes_inv_sbox_ct`) in [aes128.c](../c/aes128.c).

## Strategy-to-Batch Replay Workflow

1. Every non-CT function in [aes128.c](../c/aes128.c) (all 13 encryption functions, all 12 decryption functions, `aes_xtime_ct`, `aes_gf_mul_bit_ct`, `aes_gf_mul_step_ct`, `aes_gf_mul_ct`, and all 10 CT block/round wrappers) discharges automatically via WP Qed + Alt-Ergo 2.6.4 + CVC5 1.1.2 + Z3 4.13.3 without proof scripts.
2. For `aes_gf_inv_ct`, `aes_sbox_ct`, and `aes_inv_sbox_ct`, [aes128.c](../c/aes128.c) declares pure kernel-Qed `ProofStrategy` definitions (`FoldGFMul`, `EnumInv`, `EnumSBox`, `EnumInvSBox`) using built-in `Wp.range` (`0..255`), `Wp.unfold`, and `Wp.compute`.
3. [run_wp_replay.sh](../scripts/run_wp_replay.sh) executes these declarative strategies deterministically in Stage 1 (`-wp-strategy-engine -wp-prover tip`, 774/774 subgoals closed by Qed with zero SMT calls and zero interactive edits), then replays the complete file in Stage 2 under `-wp-script batch -wp-prover script,alt-ergo,z3,cvc5`.
4. To materialize and pin the generated JSON script files inside `wp_scripts/script/`, run `WP_SAVE_SCRIPTS=1 bash scripts/run_wp_replay.sh`.
