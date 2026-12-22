# Formally Verified BSI TR-03111 v2.10 ECGDSA / RFC 5639 Dual-Curve Case Study (`ecgdsa-case-study/`)

An open-source, strictly offline, end-to-end formally verified ISO C99 implementation of Elliptic Curve German Digital Signature Algorithm (ECGDSA, BSI TR-03111 Version 2.10) covering both RFC 5639 `brainpoolP256r1` (256-bit, SHA-256) and `brainpoolP384r1` (384-bit, SHA-384) general-$a$ elliptic curves, backed by Rocq 9.2 mathematical proofs, Frama-C 35.0 WP + RTE deductive verification over canonical Rocq-proved `.mlw` theories, adversarial mutant rejection, and CompCert 3.18 / `fc-certc` 3-architecture binary certification.

## Normative Specification Anchors

All domain constants, Montgomery Bezout witnesses, constructive primality certificate trees, cubic no-2-torsion inverse witnesses, and deterministic ECGDSA known-answer tests are pinned in two manifests:

- **`brainpoolP256r1` (RFC 5639 Section 3.4, SHA-256)**: [TR03111_RFC5639_MANIFEST.json](./reference/TR03111_RFC5639_MANIFEST.json) (SHA-256 `18fe28fc0e8b5f901d3e90c6f635e9e724c16b586aaa1bd75812eb694740f4cc`), general short Weierstrass $y^2 = x^3 + ax + b \pmod{p}$ with $a \neq -3$, $p \equiv 3 \pmod{4}$, cofactor $h = 1$, 32-byte field/scalar codecs, 33-byte compressed (`0x02`/`0x03`) and 65-byte uncompressed (`0x04`) point codecs, and 64-byte plain `R||S` signature encoding.
- **`brainpoolP384r1` (RFC 5639 Section 3.6, SHA-384)**: [TR03111_RFC5639_BP384_MANIFEST.json](./reference/TR03111_RFC5639_BP384_MANIFEST.json) (SHA-256 `1ee8480392445b541a8c5bd5b4369bd15adf53fcee1b118aa08c190408548756`), general short Weierstrass $y^2 = x^3 + ax + b \pmod{p}$ with $a \neq -3$, $p \equiv 3 \pmod{4}$, cofactor $h = 1$, 48-byte field/scalar codecs, 49-byte compressed (`0x02`/`0x03`) and 97-byte uncompressed (`0x04`) point codecs, and 96-byte plain `R||S` signature encoding.
- **Signature Standard**: BSI TR-03111 Version 2.10 (2018-06-01), Sections 3.2.1 (uncompressed point codec), 3.2.2 (compressed point codec), 4.1.3 (key generation $P'_A = [d_A^{-1} \bmod n]G$), 4.2.2 (inversion-free signing $s = (kr - e)d_A \bmod n$ and verification), and 5.2.1.2 (plain `R||S` signature encoding).

---

## Architecture & Verification Stack Summary

| Dimension | Specification / Implementation Detail |
| --- | --- |
| **C99 Arithmetic Representation** | Pure ISO C99, little-endian `uint32_t` limbs (`8 x uint32_t` for `brainpoolP256r1`, $R = 2^{256}$; `12 x uint32_t` for `brainpoolP384r1`, $R = 2^{384}$) with `uint64_t` intermediate products (zero `__uint128_t`, pure by-value structs, `assigns \nothing`, CompCert 3.18 safe across `x86_64`, `aarch64`, and `riscv64`) |
| **Layer 1: Field & Scalar Arithmetic** | [bp256_types.h](./c/bp256_types.h), [bp256_field_spec.h](./c/bp256_field_spec.h), [bp256_field.c](./c/bp256_field.c), [bp256_scalar.c](./c/bp256_scalar.c) (`BP256_P_M0INV = 0xcefd89b9`, `BP256_N_M0INV = 0xcbb40ee9`, 254-bit `mod_sqrt`, 32-byte codecs) and [bp384_types.h](./c/bp384_types.h), [bp384_field_spec.h](./c/bp384_field_spec.h), [bp384_field.c](./c/bp384_field.c), [bp384_scalar.c](./c/bp384_scalar.c) (`BP384_P_M0INV = 0xea9ec825`, `BP384_N_M0INV = 0x5cb5bb93`, 382-bit `mod_sqrt`, 13-limb `bp384_u416_t` `mul3`, 48-byte codecs) |
| **Layer 2: General-$a$ Curve Routines** | [bp256_curve_spec.h](./c/bp256_curve_spec.h), [bp256_curve.c](./c/bp256_curve.c) (257-step 3k-NAF/Solinas, 256-step RCB Alg 1 CT, 33/65-byte codecs) and [bp384_curve_spec.h](./c/bp384_curve_spec.h), [bp384_curve.c](./c/bp384_curve.c) (385-step 3k-NAF/Solinas, 384-step RCB Alg 1 CT, 49/97-byte codecs): arbitrary-$a$ Jacobian doubling ($M = 3X^2 + aZ^4$), Jacobian addition, and Renes-Costello-Batina 2016 Algorithm 1 complete homogeneous addition |
| **Layer 3: BSI TR-03111 ECGDSA** | [bp256_ecgdsa_spec.h](./c/bp256_ecgdsa_spec.h), [bp256_ecgdsa.c](./c/bp256_ecgdsa.c), [bp256_kat_harness.c](./c/bp256_kat_harness.c), [bp256_certc_harness.c](./c/bp256_certc_harness.c) and [bp384_ecgdsa_spec.h](./c/bp384_ecgdsa_spec.h), [bp384_ecgdsa.c](./c/bp384_ecgdsa.c), [bp384_kat_harness.c](./c/bp384_kat_harness.c), [bp384_certc_harness.c](./c/bp384_certc_harness.c): `public_key`, `public_key_ct`, `sign`, `sign_ct`, `verify`, and plain `R||S` codecs (`64`-byte / `96`-byte) |
| **Closed Zero-Axiom ACSL** | Zero `axiom`/`axiomatic` blocks across all 6 ACSL headers ([bp256_field_spec.h](./c/bp256_field_spec.h), [bp256_curve_spec.h](./c/bp256_curve_spec.h), [bp256_ecgdsa_spec.h](./c/bp256_ecgdsa_spec.h), [bp384_field_spec.h](./c/bp384_field_spec.h), [bp384_curve_spec.h](./c/bp384_curve_spec.h), [bp384_ecgdsa_spec.h](./c/bp384_ecgdsa_spec.h)); concrete Bezout witness identities eliminate axioms in Montgomery reduction |
| **Rocq 9.2 Mathematical Proofs** | 11 Track B modules (`Stdlib` + `Flocq` + `coq-compcert.3.18`, strict `-w +deprecated,-deprecated-transitive-library-file`), **171 Theorems** and **291 Lemmas**, **170 / 170** audited headline theorems (`101` BP256 + `69` BP384) `Closed under the global context` (`0 Admitted`, `0` custom axioms, `0` deprecation warnings) |
| **Deductive Verifier TCB** | Open-source **Rocq-verified Frama-C 35.0 fork** (`frama-c-verified`) + **12 / 12 canonical Rocq-proved `.mlw` WP theories** overlaid from [canonical_mlw](https://github.com/Harvester57/Frama-C-verification/tree/main/wp-why3-proofcheck/mlw_sync/canonical_mlw) + cross-replayed on upstream `frama-c` |
| **WP + RTE Proof Obligations** | **9,969 / 9,969 JSON goals (`10,053 / 10,053` log goals) 100% `Valid`**, `0` unsound diagnostics, and **1,715 / 1,715 `-wp-smoke-tests` passed** (`WP_STRICT_HARDENING=1`) across all 8 core C translation units (`4` BP256 + `4` BP384) in `752.798s` on `frama-c-verified` and identically (`9,969 / 9,969` JSON, `10,053 / 10,053` log, `0` unsound, `1,715 / 1,715` smoke, `746.440s`) on upstream `frama-c` |
| **Compiler Gap (C to ELF)** | **CompCert 3.18** (`ccomp`, `ccomp-aarch64`, `ccomp-riscv64`) + `gcc`/`clang` **14-build parity matrix** (`7` BP256 digest `9f0f6e63` + `7` BP384 digest `d9c37494`) across `x86_64`, `aarch64`, and `riscv64` + **6 / 6 `fc-certc` Assurance Certificates** (`46/46` certified Eva functions per target, `0` alarms, BP256 digest `1ea2a396`, BP384 digest `38329585`) |
| **Adversarial Controls** | **16 / 16 single-defect C mutants** (`8` BP256 + `8` BP384) rejected by both Frama-C WP (`16 / 16`) and KAT harnesses (`16 / 16`) + **16 Rocq negative-witness theorems** ([BP256NegativeWitnesses.v](./rocq/BP256NegativeWitnesses.v) + [BP384NegativeWitnesses.v](./rocq/BP384NegativeWitnesses.v)) |
| **Full Offline Certification Time** | **1,715.056 seconds** fully unattended, strictly offline (`--network=none`) across all 6 pillars (including `-wp-smoke-tests` vacuity pass) |

---

## Pillar-by-Pillar Verified Metrics

### Pillar 1: Dual-Curve Normative Manifests, 4-Way Sync, & Python ACSL Evaluators

Executed via [check_spec_sync.py](./scripts/check_spec_sync.py) (report: [spec_sync_report.json](./reports/spec_sync_report.json)):

- **`brainpoolP256r1` manifest & certificates**: Verifies all RFC 5639 Section 3.4 constants, 4 Montgomery Bezout identities (`BP256_P_M0INV = 0xcefd89b9`, `BP256_N_M0INV = 0xcbb40ee9`), cubic no-2-torsion inverse witness `H_NO2TOR` in $\mathbb{F}_p[x]/(x^3 + ax + b)$, and both pure-Pocklington primality certificate trees (`BP256_P`: 13 nodes, leaves `[37, 277]`; `BP256_N`: 9 nodes, leaf `[659]`).
- **`brainpoolP384r1` manifest & certificates**: Verifies all RFC 5639 Section 3.6 constants, 4 Montgomery Bezout identities (`BP384_P_M0INV = 0xea9ec825`, `BP384_N_M0INV = 0x5cb5bb93`), cubic no-2-torsion inverse witness `H_NO2TOR_384` in $\mathbb{F}_p[x]/(x^3 + ax + b)$, and both ECPP + Pocklington primality certificate trees (`BP384_P`: 16 nodes including 4 Goldwasser-Kilian ECPP steps, leaves `[17, 7, 179, 13]`, max leaf 179; `BP384_N`: 12 nodes including 3 Goldwasser-Kilian ECPP steps, leaves `[839, 223]`, max leaf 839).
- **Dual-curve 4-way synchronization** across Manifest, ACSL, C99, and Rocq for both curves:
  - Domain constants `P`, `N`, `A`, `B`, `B3`, `GX`, `GY`, and `SQRT_EXP`.
  - Uniform CIOS Montgomery constants (`R`, `P_M0INV`, `N_M0INV`, `R mod M`, `R^2 mod M`, `R^-1 mod M`, and all 4 Bezout witnesses per curve).
  - `H_NO2TOR` / `H_NO2TOR_384` synchronized between manifests and [BP256Prime.v](./rocq/BP256Prime.v) / [BP384Prime.v](./rocq/BP384Prime.v).
  - Deterministic `KAT1` synchronized across manifests, [BP256EcgdsaProof.v](./rocq/BP256EcgdsaProof.v) / [BP384EcgdsaProof.v](./rocq/BP384EcgdsaProof.v), and [bp256_kat_harness.c](./c/bp256_kat_harness.c) / [bp384_kat_harness.c](./c/bp384_kat_harness.c).
- **Independent Python ACSL evaluators (`BP256AcslEvaluator` & `BP384AcslEvaluator`)**: For each curve, verifies `G` on curve, `[N]G = O`, 16 RCB Algorithm 1 affine and scaled-projective completeness checks, 3 deterministic SHA-256 / SHA-384 KATs (covering both `0x02`/`0x03` compressed tags and `digest >= n` modular reduction), 10 negative verify edge cases, 10 edge-case scalar parity checks, 12 compress/decompress round-trips, and 12 deterministic sign/verify round-trips.

### Pillar 2: Rocq 9.2 Mathematical, Limb, General-$a$ Group-Law, RCB-CT, & Dual-Curve ECGDSA Proofs

Verified via [rocq/verify.sh](./rocq/verify.sh) (`The Rocq Prover, version 9.2.1`, `rocq-stdlib.9.2.0`, `coq-compcert.3.18`, Track B, strict `-w +deprecated,-deprecated-transitive-library-file` in [rocq/dune](./rocq/dune); report: [rocq_report.json](./reports/rocq_report.json)):

- **Build time**: `642.331s`
- **Holes / Axioms**: `0 Admitted`, `0` custom axioms, **171 Theorems** and **291 Lemmas** across 11 `.v` files, with **170 / 170** audited headline theorems (`101` BP256 + `69` BP384) reporting `Closed under the global context` in [Audit.v](./rocq/Audit.v).
- **Modules**:
  - [BP256Field.v](./rocq/BP256Field.v) (27 theorems, 29 lemmas): 8 x 32-bit CompCert `Int.int`/`Int64.int` limb value projections, carry/borrow propagation, uniform CIOS Montgomery reduction soundness for `BP256_P` and `BP256_N`, concrete Bezout witness identities, `fe_div2_limbs_sound`, and 32-byte big-endian `I2OS`/`OS2I` soundness.
  - [BP256Prime.v](./rocq/BP256Prime.v) (19 theorems, 57 lemmas): Constructive Pocklington primality certificates (`bp256_p_prime`, `bp256_n_prime`), constructive Fermat's Little Theorem (`fermat_little_theorem`, `fp_inv_correct`, `fn_inv_correct`), `bp256_p_mod_4`, `bp256_non_singular`, `bp256_no_2_torsion`, `G_on_curve_eq`, and universal `mp_mod_sqrt_correct`.
  - [BP384Field.v](./rocq/BP384Field.v) (23 theorems, 8 lemmas): 12 x 32-bit CompCert `Int.int`/`Int64.int` limb arithmetic and CIOS Montgomery soundness for `BP384_MOD` and `N384_MOD` ($R = 2^{384}$), concrete Bezout witnesses, `fe384_div2_limbs_sound`, and 48-byte big-endian `I2OS_384`/`OS2I` soundness.
  - [BP384Prime.v](./rocq/BP384Prime.v) (14 theorems, 49 lemmas): Constructive zero-axiom Goldwasser-Kilian ECPP theorem (`ecpp_prime`) + ECPP/Pocklington primality proofs (`bp384_p_prime`, `bp384_n_prime`), `fp384_inv_correct`, `fn384_inv_correct`, `bp384_p_mod_4`, `bp384_non_singular`, `bp384_no_2_torsion`, `G384_on_curve_eq`, and universal 382-bit `mp_mod_sqrt_384_correct`.
  - [EcGroupLaw.v](./rocq/EcGroupLaw.v) (15 theorems, 50 lemmas): Generalized arbitrary-$a$ short Weierstrass affine group law (closure, identity, inverse, commutativity, associativity, scalar addition/multiplication homomorphisms, and modular order reduction).
  - [EcJacobian.v](./rocq/EcJacobian.v) (15 theorems, 47 lemmas): Soundness of arbitrary-$a$ Jacobian doubling ($M = 3X^2 + aZ^4$) and addition, 257-step and 385-step 3k-NAF (`ec_mult_naf_sound`, `ec_mult_naf_384_sound`), 257-step and 385-step Solinas twin-mult (`ec_twin_mult_sound`, `ec_twin_mult_384_sound`), arbitrary-$a$ Renes-Costello-Batina 2016 Algorithm 1 complete homogeneous addition (`ec_rcb_add_sound`), and 256-step / 384-step constant-time scalar multiplication (`ec_mult_ct_sound`, `ec_mult_ct_384_sound`).
  - [BP256EcgdsaProof.v](./rocq/BP256EcgdsaProof.v) (21 theorems, 16 lemmas) & [BP384EcgdsaProof.v](./rocq/BP384EcgdsaProof.v) (21 theorems, 23 lemmas): Generator order (`G_order_n`, `G384_order_n`), universal compressed/uncompressed/plain-sig codec round-trips, CT equivalence, universal ECGDSA sign/verify soundness (`sign` and `sign_ct`), and concrete KAT1/KAT2/KAT3 theorems for both curves.
  - [BP256NegativeWitnesses.v](./rocq/BP256NegativeWitnesses.v) (8 theorems, 5 lemmas) & [BP384NegativeWitnesses.v](./rocq/BP384NegativeWitnesses.v) (8 theorems, 7 lemmas): 16 concrete negative-witness refutations (`r = 0`, `s = 0`, `r >= n`, `s >= n`, `d = 0` keygen, wrong curve parameter `a = -3`, swapped `+e` signing formula, and tampered signatures for both curves).

### Pillar 3: Verified Frama-C 35.0 WP + RTE Replay & Upstream Cross-Replay (8 Core C TUs)

Executed via [run_wp_replay.sh](./scripts/run_wp_replay.sh) across all 8 core C translation units with 12/12 canonical Rocq-proved `.mlw` theories overlaid into `-wp-share` ([wp_scripts/README.md](./wp_scripts/README.md)):

| Environment | Binary | Canonical `.mlw` | JSON Goals Valid | Total Log Goals | Unsound / Smoke | Breakdown | Time | Report |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Verified Fork (`framac-certc:local`) | `frama-c-verified` | 12 / 12 | **9,969 / 9,969** (`0` non-valid) | **10,053 / 10,053** | `0` unsound, **1,715 / 1,715** smoke | Terminating: 42, Unreachable: 42, Qed: 6309, Alt-Ergo: 2321, CVC5: 1072, Z3: 267 | 752.798s | [wp_replay_report.json](./reports/wp_replay_report.json) |
| Upstream (`framac-dropin-src:local`) | `frama-c` | 12 / 12 | **9,969 / 9,969** (`0` non-valid) | **10,053 / 10,053** | `0` unsound, **1,715 / 1,715** smoke | Terminating: 42, Unreachable: 42, Qed: 6309, Alt-Ergo: 2328, CVC5: 1066, Z3: 266 | 746.440s | [wp_upstream_cross_replay_report.json](./reports/wp_upstream_cross_replay_report.json) |

Per-translation-unit breakdown (`frama-c-verified`):

| Translation Unit | Curve | JSON Goals Valid | Total Log Goals | Unsound / Smoke | Time |
| --- | --- | --- | --- | --- | --- |
| [bp256_field.c](./c/bp256_field.c) | `brainpoolP256r1` | 1,826 / 1,826 | 1,846 / 1,846 | `0` / 252 / 252 | 92.402s |
| [bp256_scalar.c](./c/bp256_scalar.c) | `brainpoolP256r1` | 1,448 / 1,448 | 1,464 / 1,464 | `0` / 194 / 194 | 73.364s |
| [bp256_curve.c](./c/bp256_curve.c) | `brainpoolP256r1` | 1,250 / 1,250 | 1,256 / 1,256 | `0` / 368 / 368 | 51.429s |
| [bp256_ecgdsa.c](./c/bp256_ecgdsa.c) | `brainpoolP256r1` | 415 / 415 | 415 / 415 | `0` / 43 / 43 | 17.075s |
| [bp384_field.c](./c/bp384_field.c) | `brainpoolP384r1` | 1,885 / 1,885 | 1,905 / 1,905 | `0` / 253 / 253 | 98.854s |
| [bp384_scalar.c](./c/bp384_scalar.c) | `brainpoolP384r1` | 1,480 / 1,480 | 1,496 / 1,496 | `0` / 194 / 194 | 76.067s |
| [bp384_curve.c](./c/bp384_curve.c) | `brainpoolP384r1` | 1,250 / 1,250 | 1,256 / 1,256 | `0` / 368 / 368 | 45.956s |
| [bp384_ecgdsa.c](./c/bp384_ecgdsa.c) | `brainpoolP384r1` | 415 / 415 | 415 / 415 | `0` / 43 / 43 | 14.177s |

### Pillar 4: Adversarial 16-Mutant Fail-Closed Rejection Suite (`8` BP256 + `8` BP384)

Executed via [run_mutants.py](./scripts/run_mutants.py) in isolated temporary directories (`135.837s`; report: [mutants_report.json](./reports/mutants_report.json)):

| Mutant ID | Curve | Injected Single Defect | Target File & Function | WP Rejected | KAT Rejected |
| --- | --- | --- | --- | --- | --- |
| `mut_carry_drop` | `brainpoolP256r1` | Dropped carry update (`carry = 0ULL`) | [bp256_field.c](./c/bp256_field.c):`bp256_fe_add` | Rejected (`1/114` non-valid) | Rejected (`rc=10`) |
| `mut_mont_m0inv` | `brainpoolP256r1` | Corrupted `BP256_P_M0INV` -> `BP256_P_M0INV + 1U` | [bp256_field.c](./c/bp256_field.c):`fe_mont_q` | Rejected (`1/6` non-valid) | Rejected (`rc=10`) |
| `mut_sqrt_exp` | `brainpoolP256r1` | Off-by-one square-root loop bound (`254` -> `253`) | [bp256_field.c](./c/bp256_field.c):`bp256_fe_mod_sqrt` | Rejected (`1/67` non-valid) | Rejected (`rc=12`) |
| `mut_wrong_a` | `brainpoolP256r1` | Curve parameter `bp256_fe_a()` -> `bp256_fe_one()` | [bp256_curve.c](./c/bp256_curve.c):`bp256_ec_is_point_affine` | Rejected (`1/35` non-valid) | Rejected (`rc=10`) |
| `mut_double_a_term` | `brainpoolP256r1` | Dropped `A * Z^4` term (`bp256_fe_a()` -> `bp256_fe_zero()`) | [bp256_curve.c](./c/bp256_curve.c):`bp256_ec_double` | Rejected (`2/112` non-valid) | Rejected (`rc=12`) |
| `mut_ecgdsa_sign_plus_e` | `brainpoolP256r1` | Flipped `- e` to `+ e` in `s = (k*r - e)*d mod n` | [bp256_ecgdsa.c](./c/bp256_ecgdsa.c):`bp256_ecgdsa_sign` | Rejected (`1/78` non-valid) | Rejected (`rc=12`) |
| `mut_ecgdsa_pubkey_no_inv` | `brainpoolP256r1` | Omitted `d^-1 mod n` inversion in keygen `P'_A = [d^-1]G` | [bp256_ecgdsa.c](./c/bp256_ecgdsa.c):`bp256_ecgdsa_public_key` | Rejected (`3/26` non-valid) | Rejected (`rc=12`) |
| `mut_verify_skip_rs_zero` | `brainpoolP256r1` | Fail-open zero-signature guard (`return 0U` -> `return 1U`) | [bp256_ecgdsa.c](./c/bp256_ecgdsa.c):`bp256_ecgdsa_verify` | Rejected (`1/65` non-valid) | Rejected (`rc=37`) |
| `mut_bp384_carry_drop` | `brainpoolP384r1` | Dropped carry update (`carry = 0ULL`) | [bp384_field.c](./c/bp384_field.c):`bp384_fe_add` | Rejected (`1/114` non-valid) | Rejected (`rc=9`) |
| `mut_bp384_mont_m0inv` | `brainpoolP384r1` | Corrupted `BP384_P_M0INV` -> `BP384_P_M0INV + 1U` | [bp384_field.c](./c/bp384_field.c):`fe_mont_q` | Rejected (`1/6` non-valid) | Rejected (`rc=8`) |
| `mut_bp384_sqrt_exp` | `brainpoolP384r1` | Off-by-one square-root loop bound (`382` -> `381`) | [bp384_field.c](./c/bp384_field.c):`bp384_fe_mod_sqrt` | Rejected (`1/71` non-valid) | Rejected (`rc=12`) |
| `mut_bp384_wrong_a` | `brainpoolP384r1` | Curve parameter `bp384_fe_a()` -> `bp384_fe_one()` | [bp384_curve.c](./c/bp384_curve.c):`bp384_ec_is_point_affine` | Rejected (`1/35` non-valid) | Rejected (`rc=10`) |
| `mut_bp384_double_a_term` | `brainpoolP384r1` | Dropped `A * Z^4` term (`bp384_fe_a()` -> `bp384_fe_zero()`) | [bp384_curve.c](./c/bp384_curve.c):`bp384_ec_double` | Rejected (`2/112` non-valid) | Rejected (`rc=12`) |
| `mut_bp384_ecgdsa_sign_plus_e` | `brainpoolP384r1` | Flipped `- e` to `+ e` in `s = (k*r - e)*d mod n` | [bp384_ecgdsa.c](./c/bp384_ecgdsa.c):`bp384_ecgdsa_sign` | Rejected (`1/78` non-valid) | Rejected (`rc=12`) |
| `mut_bp384_ecgdsa_pubkey_no_inv` | `brainpoolP384r1` | Omitted `d^-1 mod n` inversion in keygen `P'_A = [d^-1]G` | [bp384_ecgdsa.c](./c/bp384_ecgdsa.c):`bp384_ecgdsa_public_key` | Rejected (`3/26` non-valid) | Rejected (`rc=12`) |
| `mut_bp384_verify_skip_rs_zero` | `brainpoolP384r1` | Fail-open zero-signature guard (`return 0U` -> `return 1U`) | [bp384_ecgdsa.c](./c/bp384_ecgdsa.c):`bp384_ecgdsa_verify` | Rejected (`1/65` non-valid) | Rejected (`rc=37`) |

### Pillar 5: CompCert 3.18 3-Architecture Certification (14 Builds & 6 `fc-certc` Assurance Certificates)

Executed via [run_compcert_cert.py](./scripts/run_compcert_cert.py) (`148.950s`; report: [compcert_cert_report.json](./reports/compcert_cert_report.json)):

- **Direct CompCert 3.18 + Oracle 14-Build Parity Matrix**:
  - `brainpoolP256r1` (`7 / 7`: [bp256_field.c](./c/bp256_field.c), [bp256_scalar.c](./c/bp256_scalar.c), [bp256_curve.c](./c/bp256_curve.c), [bp256_ecgdsa.c](./c/bp256_ecgdsa.c), [bp256_kat_harness.c](./c/bp256_kat_harness.c)): `ccomp`/`gcc`/`clang` (`x86_64`, `EM_X86_64`), `ccomp-aarch64`/`aarch64-linux-gnu-gcc` (`aarch64`, `EM_AARCH64` via `qemu-aarch64`), `ccomp-riscv64`/`riscv64-linux-gnu-gcc` (`riscv64`, `EM_RISCV` via `qemu-riscv64`) -> `7 / 7` exit `0`, bit-exact KAT digest `9f0f6e63`.
  - `brainpoolP384r1` (`7 / 7`: [bp384_field.c](./c/bp384_field.c), [bp384_scalar.c](./c/bp384_scalar.c), [bp384_curve.c](./c/bp384_curve.c), [bp384_ecgdsa.c](./c/bp384_ecgdsa.c), [bp384_kat_harness.c](./c/bp384_kat_harness.c)): same 7 compiler/target configurations (`-fstruct-passing -O2`) -> `7 / 7` exit `0`, bit-exact KAT digest `d9c37494`.
- **`fc-certc` Translation Validation & 6 Assurance Certificates**:
  - `brainpoolP256r1` ([bp256_certc_harness.c](./c/bp256_certc_harness.c)):
    - `x86_64-linux`: `status=certified`, `bridge=ok`, `CertifiedEvaChecker` `46/46` functions, `0` alarms, digest `1ea2a396` ([JSON](./reports/certs/bp256_certc_x86_64_linux.cert.json), [HTML](./reports/certs/bp256_certc_x86_64_linux.cert.html))
    - `aarch64-linux`: `status=certified`, `bridge=ok`, `CertifiedEvaChecker` `46/46` functions, `0` alarms, digest `1ea2a396` ([JSON](./reports/certs/bp256_certc_aarch64_linux.cert.json), [HTML](./reports/certs/bp256_certc_aarch64_linux.cert.html))
    - `riscv64-linux`: `status=certified`, `bridge=ok`, `CertifiedEvaChecker` `46/46` functions, `0` alarms, digest `1ea2a396` ([JSON](./reports/certs/bp256_certc_riscv64_linux.cert.json), [HTML](./reports/certs/bp256_certc_riscv64_linux.cert.html))
  - `brainpoolP384r1` ([bp384_certc_harness.c](./c/bp384_certc_harness.c)):
    - `x86_64-linux`: `status=certified`, `bridge=ok`, `CertifiedEvaChecker` `46/46` functions, `0` alarms, digest `38329585` ([JSON](./reports/certs/bp384_certc_x86_64_linux.cert.json), [HTML](./reports/certs/bp384_certc_x86_64_linux.cert.html))
    - `aarch64-linux`: `status=certified`, `bridge=ok`, `CertifiedEvaChecker` `46/46` functions, `0` alarms, digest `38329585` ([JSON](./reports/certs/bp384_certc_aarch64_linux.cert.json), [HTML](./reports/certs/bp384_certc_aarch64_linux.cert.html))
    - `riscv64-linux`: `status=certified`, `bridge=ok`, `CertifiedEvaChecker` `46/46` functions, `0` alarms, digest `38329585` ([JSON](./reports/certs/bp384_certc_riscv64_linux.cert.json), [HTML](./reports/certs/bp384_certc_riscv64_linux.cert.html))

---

## Offline Reproduction Commands

All Docker certification runs use `--network=none` + `docker cp` (never `-v` bind mounts on OneDrive).

### 1. Full 6-Pillar Offline Certification (`framac-certc:local`)

```powershell
$cid = docker create --network=none framac-certc:local bash -lc 'mkdir -p /tmp/work/wp-why3-proofcheck/mlw_sync && cp -r /tmp/ecgdsa-case-study /tmp/work/ecgdsa-case-study && cp -r /tmp/canonical_mlw /tmp/work/wp-why3-proofcheck/mlw_sync/canonical_mlw && cp -r /tmp/cil-clight-bridge /tmp/work/cil-clight-bridge && chmod -R u+w /tmp/work && bash /tmp/work/ecgdsa-case-study/scripts/run_all_offline.sh'
docker cp ecgdsa-case-study "${cid}:/tmp/ecgdsa-case-study"
docker cp wp-why3-proofcheck/mlw_sync/canonical_mlw "${cid}:/tmp/canonical_mlw"
docker cp cil-clight-bridge "${cid}:/tmp/cil-clight-bridge"
docker start -a $cid
docker cp "${cid}:/tmp/work/ecgdsa-case-study/reports/." ecgdsa-case-study/reports
docker rm -f $cid
```

### 2. Upstream Frama-C WP Cross-Replay (`framac-dropin-src:local`)

```powershell
$cid = docker create --network=none framac-dropin-src:local bash -lc 'mkdir -p /tmp/work/wp-why3-proofcheck/mlw_sync && cp -r /tmp/ecgdsa-case-study /tmp/work/ecgdsa-case-study && cp -r /tmp/canonical_mlw /tmp/work/wp-why3-proofcheck/mlw_sync/canonical_mlw && chmod -R u+w /tmp/work && FRAMA_C_BIN=frama-c bash /tmp/work/ecgdsa-case-study/scripts/run_wp_replay.sh /tmp/work/wp_upstream_cross_replay_report.json'
docker cp ecgdsa-case-study "${cid}:/tmp/ecgdsa-case-study"
docker cp wp-why3-proofcheck/mlw_sync/canonical_mlw "${cid}:/tmp/canonical_mlw"
docker start -a $cid
docker cp "${cid}:/tmp/work/wp_upstream_cross_replay_report.json" ecgdsa-case-study/reports/
docker rm -f $cid
```

### 3. Host Verification, Lint, and Type Gates

```powershell
$env:PYTHONIOENCODING="utf-8"
python ecgdsa-case-study/scripts/check_spec_sync.py --verify-sums
python -m pytest ecgdsa-case-study/tests
ruff check ecgdsa-case-study
ruff format --check ecgdsa-case-study
mypy ecgdsa-case-study/scripts ecgdsa-case-study/tests
```

Master aggregated report: [ecgdsa_case_study_report.json](./reports/ecgdsa_case_study_report.json) and artifact checksums: [SHA256SUMS.json](./reports/SHA256SUMS.json).
