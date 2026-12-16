---
name: framac-wp-case-study
description: >-
  Engineering workflow and toolchain cheatsheet for verified C99 + closed ACSL +
  Rocq 9.2 + Frama-C 35.0 WP/RTE + CompCert 3.18 + fc-certc case studies (such as
  FIPS or NSA Foundation cryptographic algorithms). Use when building, debugging,
  or replaying WP proof strategies, canonical .mlw overlays, constant-time C
  equivalences, or 3-architecture CompCert/fc-certc certifications.
---

# Frama-C WP, Rocq, CompCert & `fc-certc` Case Study Guide

Use this runbook when constructing or debugging end-to-end formally verified C99 case studies inside `framac-certc:local` and `framac-dropin-src:local` (`--network=none` + `docker cp`).

## 1. Closed ACSL & Frama-C 35.0 Syntax

1. **Struct-by-value logic constructors**: Frama-C 35.0 rejects `{ .f = v }` aggregate field literals in ACSL (`unsupported aggregated field construct`). Construct struct values via functional update on an input struct:
   ```c
   logic my_word_t MakeWord(my_word_t base, integer b0, integer b1) =
     { base \with .b0 = (uint8_t)b0, .b1 = (uint8_t)b1 };
   ```
2. **Comments inside ACSL**: Never place `/* ... */` inside `/*@ ... */` blocks (breaks `-pp-annot` preprocessing); use `//` comments instead.
3. **Zero-axiom discipline**: Keep every logic function closed (balanced binary decision trees for finite lookup tables, explicit arithmetic/bitwise formulas). Avoid `axiom`/`axiomatic` blocks.
4. **Ghost "lemma functions" in vanilla ACSL** (adapted from VerKer / Volkov-Mandrykin-Efremov):
   - Unproved ACSL `lemma` declarations can still be assumed as hypotheses for downstream goals, and custom `axiom`s silently expand the TCB.
   - For inductive or relational properties that SMT solvers cannot close automatically (e.g., over null-terminated strings, memory slices, or recursive definitions), write ordinary `/*@ ghost ... */` C helper functions with `terminates \true; assigns \nothing;` (plus `decreases` or `loop variant`), let WP prove their contracts, and instantiate them at use sites via `//@ ghost helper(...);`.
5. **Dual WP + E-ACSL specification pattern**:
   - Define pure ACSL logic functions for pure C helpers when composability in caller contracts matters, and pair them with redundant first-order functional `ensures` clauses whenever runtime assertion checking with E-ACSL is also desired (recursive/axiomatic logic functions are not directly translatable by E-ACSL).

## 2. Discharging Finite-Domain & Constant-Time Bitwise Proofs in WP

1. **Avoid exponential `\let` blowup**: Why3 `cbits` (`lxor`, `land`, `lsl`, `lsr`) uses quantified bit axioms that SMT solvers cannot evaluate over deep call chains even on ground inputs. When unfolding in WP Qed, multi-use `\let` variables duplicate exponentially. Use **linear single-use Horner folds** (with helper ops inlined inside the logic function) so one `Wp.unfold` collapses a concrete call to an integer constant in Qed.
2. **Declarative `ProofStrategy` (`-wp-strategy-engine`)**:
   - Patterns in `\ingoal(...)` / `\incontext(...)` must use Qed's internal logic names (`L_<ACSLName>`, not `<ACSLName>`), and pattern variables are bare lowercase identifiers (`x`, not `$x`).
   - Use `Wp.range` (`\param("inf", 0), \param("sup", 255)`) + `Wp.unfold` + `Wp.compute` with `-wp-auto-depth 30` to close 256-case byte equivalences purely in Qed with zero SMT calls.
3. **Mandatory 2-Stage Replay (Never Mix `tip` + SMT in One Pass)**:
   - Running `-wp-prover tip,alt-ergo,z3,cvc5` invokes SMT solvers across strategy subgoals and can stall for >300s.
   - **Stage 1**: Run `-wp-fct <strategy_fcts> -wp-prover tip -wp-script update -wp-session <dir>` (pure Qed, fast).
   - **Stage 2**: Run full-file `-wp -wp-rte -wp-script batch -wp-prover script,alt-ergo,z3,cvc5 -wp-session <dir> -wp-report-json <out.json>` so every function in the TU is checked in one unified report.
   - Always pass `-wp-cache none` during certification runs.

## 3. Canonical Proved `.mlw` Overlay & Verdict Auditing

1. Stage a writable copy of `$(opam exec -- <fc_bin> -print-share-path)/wp`, overwrite `why3/frama_c_wp/*.mlw` with `wp-why3-proofcheck/mlw_sync/canonical_mlw/*.mlw`, and pass `-wp-share <staged_dir>`.
2. Never trust exit codes alone: parse `-wp-report-json` for per-goal `verdict`/`status` (assert 0 non-valid goals) and cross-check `Proved goals: N / N` and per-prover lines from the WP log (`results`/`provers` fields in JSON).
3. Cross-replay the identical script on `framac-dropin-src:local` with `FRAMA_C_BIN=frama-c` and assert identical total/valid goal counts.
4. **Fail-closed `WP_UNSOUND` diagnostic gate & `-wp-smoke-tests` vacuity pass**:
   - Before accepting `Proved goals: N / N`, scan WP logs and fail closed on any soundness-degrading diagnostic: `might be unsound`, `not yet supported (skipped)`, `Missing RTE guards`, `annot:missing-spec`, `interpreted as reads nothing`, `using unguarded behavior assigns`, `using complete behaviors assigns`, or `Memory model hypotheses for function`.
   - Run an isolated `-wp-smoke-tests` vacuity pass (separate from canonical goal counting) and fail closed if any smoke goal fails (detects contradictory preconditions, unreachable postconditions, or inconsistent axioms).
5. **Strict Eva / WP isolation & WP session cache hygiene**:
   - Never chain `-eva` over a synthetic harness into `-wp`: WP skips properties Eva already marked `Valid` under the harness's restricted inputs. Run Eva and WP in separate invocations.
   - During certification, pass `-wp-cache none`. If a workflow uses `-wp-cache` for fast regression replay, never commit cached timeouts (`"verdict"` other than `"valid"`), generate per-file caches per file (cache keys depend on analysis context), and mark session cache directories `-diff linguist-generated=true` in `.gitattributes`.

## 4. CompCert 3.18 3-Arch Parity & `fc-certc` Bridge

1. **Struct passing in CompCert 3.18**: Pass `-fstruct-passing` to `ccomp`, `ccomp-aarch64`, and `ccomp-riscv64` when compiling struct-by-value parameters/returns.
2. **QEMU user-mode execution**: Run cross binaries with `qemu-aarch64 -L /usr/aarch64-linux-gnu` and `qemu-riscv64 -L /usr/riscv64-linux-gnu`, and verify ELF `e_machine` headers via `readelf -h`.
3. **`fc-certc` companion harness rules**:
   - Build `cil-clight-bridge/fc_certc/_bin` via `build_tools.sh` inside `framac-certc:local`.
   - Avoid short-circuit `||`/`&&` inside `if` statements within loops (split into separate `if` statements to satisfy `CilClightBridge_core` control-flow normalization and prevent `ControlFlowMismatch`).
   - Zero-initialize large local scratch arrays (e.g., expanded key schedules) and pass `--slevel 256` so Eva clears all `\initialized` alarms cleanly.
   - When reading `fc-certc` JSON certificates, check `compcert_compilation.qemu_execution.digest` (falling back to direct execution under QEMU/native if needed).

## 5. Rocq 9.2 Timeout & Tactic Hygiene

1. Always guard container Rocq/WP commands with `timeout -k 10 <seconds>` (not bare `timeout`) so `dune` and `rocqworker` are force-killed if they ignore `SIGTERM`.
2. When `valid_byte` is defined as `0 <= x < 256` (a conjunction), never run `repeat split` on `valid_word`/`valid_block` goals (it splits `valid_byte` too); use explicit `split; [| split; [| split]]`.
3. Never run `try (vm_compute; reflexivity)` across side goals that contain free variables or uninstantiated evars; restrict `vm_compute` strictly to closed constant equality subgoals.

## 6. External Tooling Reference (`extricate` & Why3 Z3 `5.x` Detection)

1. **`extricate` (`https://github.com/evdenis/spec-utils/`, `GPL-2.0`, Perl):** Useful as an external, out-of-tree slicer when extracting a standalone C function and its transitive dependencies from a Linux kernel Kbuild tree for reproducers or benchmark studies. Do not vendor it into this repository (keep in-repo slicers in zero-dependency Python, such as `realworld-benchmark/harnesses/sqlite/build_sqlite_slice.py`).
2. **Why3 `1.8.2` + Z3 `5.x` prover detection:** Why3 `1.8.2` caps Z3 recognition at `^4\.13\.[0-9]+$`. When upgrading Z3 to `5.x` in a container image, use `wp-why3-proofcheck/verker_stress/why3_prover_patch.py` to idempotently add `version_ok  = "^5\.[0-9]+\.[0-9]+$"` to `provers-detection-data.conf` before `why3 config detect`.
