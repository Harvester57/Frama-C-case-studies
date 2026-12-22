# Deterministic WP Proof Scripts (`wp_scripts/`)

This directory supports deterministic `-wp-script batch` replay for [ecgdsa-case-study](../README.md) whenever any translation unit declares WP `ProofStrategy` definitions.

## Automated Replay Policy

1. All eight core dual-curve RFC 5639 (`brainpoolP256r1` + `brainpoolP384r1`) / BSI TR-03111 v2.10 ECGDSA C99 translation units are verified modularly under `-wp -wp-rte -wp-cache none` with all 12 canonical Rocq-proved `.mlw` theories overlaid from [canonical_mlw](https://github.com/Harvester57/Frama-C-verification/tree/main/wp-why3-proofcheck/mlw_sync/canonical_mlw) into a staged writable `-wp-share`:
   - `brainpoolP256r1` (8x32-bit limbs, SHA-256): [bp256_field.c](../c/bp256_field.c), [bp256_scalar.c](../c/bp256_scalar.c), [bp256_curve.c](../c/bp256_curve.c), and [bp256_ecgdsa.c](../c/bp256_ecgdsa.c).
   - `brainpoolP384r1` (12x32-bit limbs, SHA-384): [bp384_field.c](../c/bp384_field.c), [bp384_scalar.c](../c/bp384_scalar.c), [bp384_curve.c](../c/bp384_curve.c), and [bp384_ecgdsa.c](../c/bp384_ecgdsa.c).
2. Every proof obligation across Layers 1, 2, and 3 for both curves discharges automatically via WP Qed + Alt-Ergo 2.6.4 + CVC5 1.1.2 + Z3 4.13.3 using explicit ghost witnesses and closed zero-axiom ACSL contracts, requiring zero hand-edited proof scripts.
3. [run_wp_replay.sh](../scripts/run_wp_replay.sh) enforces strict 2-stage separation whenever a TU declares `ProofStrategy` or pins scripts under `wp_scripts/<tu>/`: Stage 1 runs pure Qed `-wp-prover tip -wp-script update` and Stage 2 runs full-TU `-wp-script batch -wp-prover script,alt-ergo,z3,cvc5` (never mixing `tip` and SMT solvers in a single pass), followed by a fail-closed `WP_UNSOUND` diagnostic scan and an isolated `-wp-smoke-tests` vacuity pass using Alt-Ergo + CVC5.

## Dual-Curve Offline Replay Commands

Inside the offline `framac-certc:local` container (`--network=none`, with [canonical_mlw](https://github.com/Harvester57/Frama-C-verification/tree/main/wp-why3-proofcheck/mlw_sync/canonical_mlw) staged at `/tmp/work/wp_mlw/canonical_mlw` or via `WP_CANONICAL_MLW`):

```bash
# Verified Frama-C 35.0 fork replay across all 8 core C TUs (4 BP256 + 4 BP384):
bash scripts/run_wp_replay.sh reports/wp_replay_report.json

# Upstream Frama-C 35.0 cross-replay across all 8 core C TUs:
FRAMA_C_BIN=frama-c bash scripts/run_wp_replay.sh reports/wp_upstream_cross_replay_report.json
```
