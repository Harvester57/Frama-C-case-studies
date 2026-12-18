# Formally Verified BSI TR-03111 v2.0 ECGDSA / RFC 5639 brainpoolP256r1 Case Study (`ecgdsa-case-study/`)

An open-source, strictly offline, end-to-end formally verified ISO C99 implementation of Elliptic Curve German Digital Signature Algorithm (ECGDSA, BSI TR-03111 Version 2.0) over the RFC 5639 `brainpoolP256r1` general-$a$ elliptic curve, backed by Rocq 9.2 mathematical proofs, Frama-C 35.0 WP + RTE deductive verification over canonical Rocq-proved `.mlw` theories, adversarial mutant rejection, and CompCert 3.18 / `fc-certc` 3-architecture binary certification.

## Normative Specification Anchor

All `brainpoolP256r1` curve parameters, Montgomery Bezout witnesses, constructive primality certificate trees, cubic no-2-torsion inverse witness, and deterministic SHA-256 ECGDSA known-answer tests are pinned in [TR03111_RFC5639_MANIFEST.json](./reference/TR03111_RFC5639_MANIFEST.json):

- **Curve Standard**: RFC 5639 Section 3.4 `brainpoolP256r1` (general short Weierstrass $y^2 = x^3 + ax + b \pmod{p}$ with $a \neq -3$, $p \equiv 3 \pmod{4}$, cofactor $h = 1$)
- **Signature Standard**: BSI TR-03111 Version 2.0 (2012-06-28), Sections 3.2.1 (point codecs), 4.1.3 (key generation $P'_A = [d_A^{-1} \bmod n]G$), 4.2.2 (inversion-free signing $s = (kr - e)d_A \bmod n$ and verification), and 5.2.1.2 (64-byte plain `R||S` signature encoding)
- **Manifest SHA-256**: `c875a795262f07530d743aa62e7a291f28fec1c6b2fa91960f941b921f119e67`

---

## Architecture & Verification Stack Summary

| Dimension | Specification / Implementation Detail |
| --- | --- |
| **C99 Arithmetic Representation** | Pure ISO C99, 8 x `uint32_t` little-endian limbs with `uint64_t` intermediate products (zero `__uint128_t`, pure by-value structs, `assigns \nothing`, CompCert 3.18 safe across `x86_64`, `aarch64`, and `riscv64`) |
| **Layer 1: Field & Scalar Arithmetic** | [bp256_types.h](./c/bp256_types.h), [bp256_field_spec.h](./c/bp256_field_spec.h), [bp256_field.c](./c/bp256_field.c), [bp256_scalar.c](./c/bp256_scalar.c): uniform CIOS Montgomery multiplication over $\mathbb{F}_p$ (`BP256_P_M0INV = 0xcefd89b9`) and $\mathbb{F}_n$ (`BP256_N_M0INV = 0xcbb40ee9`), 256-bit Fermat inversion, 254-bit modular square root (`BP256_SQRT_EXP = (p + 1) / 4`), branchless masked `bp256_fe_cmov`, and 32-byte big-endian `I2OS`/`OS2I`/`FE2OS`/`OS2FE` codecs |
| **Layer 2: General-$a$ Curve Routines** | [bp256_curve_spec.h](./c/bp256_curve_spec.h), [bp256_curve.c](./c/bp256_curve.c): arbitrary-$a$ Jacobian doubling ($M = 3X^2 + aZ^4$), Jacobian addition, 257-step 3k-NAF `bp256_ec_mult`, 257-step Solinas twin-multiplication `bp256_ec_twin_mult`, Renes-Costello-Batina 2016 Algorithm 1 complete homogeneous addition (`bp256_ec_rcb_add`), fixed 256-step branchless `bp256_ec_mult_ct`, plus 33-byte compressed (`0x02`/`0x03`) and 65-byte uncompressed (`0x04`) point codecs |
| **Layer 3: BSI TR-03111 ECGDSA** | [bp256_ecgdsa_spec.h](./c/bp256_ecgdsa_spec.h), [bp256_ecgdsa.c](./c/bp256_ecgdsa.c): `bp256_ecgdsa_public_key`, `bp256_ecgdsa_public_key_ct`, `bp256_ecgdsa_sign`, `bp256_ecgdsa_sign_ct`, `bp256_ecgdsa_verify`, and 64-byte plain `R||S` signature codecs, plus KAT harness [bp256_kat_harness.c](./c/bp256_kat_harness.c) and pointer/array `fc-certc` companion [bp256_certc_harness.c](./c/bp256_certc_harness.c) |
| **Closed Zero-Axiom ACSL** | Zero `axiom`/`axiomatic` blocks across [bp256_field_spec.h](./c/bp256_field_spec.h), [bp256_curve_spec.h](./c/bp256_curve_spec.h), and [bp256_ecgdsa_spec.h](./c/bp256_ecgdsa_spec.h); concrete Bezout witness identities eliminate axioms in Montgomery reduction |
| **Rocq 9.2 Mathematical Proofs** | 7 Track B modules (`Stdlib` + `Flocq` + `coq-compcert.3.18`, strict `-w +deprecated,-deprecated-transitive-library-file`), **102 Theorems** and **200 Lemmas**, **101 / 101** headline theorems `Closed under the global context` (`0 Admitted`, `0` custom axioms, `0` deprecation warnings) |
| **Deductive Verifier TCB** | Open-source **Rocq-verified Frama-C 35.0 fork** (`frama-c-verified`) + **12 / 12 canonical Rocq-proved `.mlw` WP theories** overlaid from [canonical_mlw](https://github.com/Harvester57/Frama-C-verification/tree/main/wp-why3-proofcheck/mlw_sync/canonical_mlw) + cross-replayed on upstream `frama-c` |
| **WP + RTE Proof Obligations** | **4,939 / 4,939 JSON goals (`4,981 / 4,981` log goals) 100% `Valid`**, `0` unsound diagnostics, and **857 / 857 `-wp-smoke-tests` passed** (`WP_STRICT_HARDENING=1`) across all 4 core C translation units in `360.929s` on `frama-c-verified` and identically (`4,939 / 4,939` JSON, `4,981 / 4,981` log, `0` unsound, `857 / 857` smoke, `414.467s`) on upstream `frama-c` |
| **Compiler Gap (C to ELF)** | **CompCert 3.18** (`ccomp`, `ccomp-aarch64`, `ccomp-riscv64`) + `gcc`/`clang` 7-build parity matrix across `x86_64`, `aarch64`, and `riscv64` with 7/7 identical KAT digest `9f0f6e63` + **3/3 `fc-certc` Assurance Certificates** (`46/46` certified Eva functions, `0` alarms, digest `1ea2a396`) |
| **Adversarial Controls** | **8/8 single-defect C mutants** rejected by both Frama-C WP (`8/8`) and KAT harness (`8/8`) + **8 Rocq negative-witness theorems** ([BP256NegativeWitnesses.v](./rocq/BP256NegativeWitnesses.v)) |
| **Full Offline Certification Time** | **883.938 seconds** fully unattended, strictly offline (`--network=none`) across all 6 pillars (including `-wp-smoke-tests` vacuity pass) |

---

## Pillar-by-Pillar Verified Metrics

### Pillar 1: Normative Manifest, 4-Way Sync, & Python ACSL Evaluator

Executed via [check_spec_sync.py](./scripts/check_spec_sync.py) (report: [spec_sync_report.json](./reports/spec_sync_report.json)):

- **Manifest & certificates**: Verifies all RFC 5639 Section 3.4 constants, 4 Montgomery Bezout identities (`BP256_P_M0INV = 0xcefd89b9`, `BP256_N_M0INV = 0xcbb40ee9`), cubic no-2-torsion inverse witness `H_NO2TOR` in $\mathbb{F}_p[x]/(x^3 + ax + b)$, and both pure-Pocklington primality certificate trees (`BP256_P`: 13 nodes, leaves `[37, 277]`; `BP256_N`: 9 nodes, leaf `[659]`).
- **4-way synchronization** across Manifest, ACSL, C99, and Rocq:
  - Domain constants `BP256_P`, `BP256_N`, `BP256_A`, `BP256_B`, `BP256_B3`, `BP256_GX`, `BP256_GY`, and `BP256_SQRT_EXP`.
  - Uniform CIOS Montgomery constants (`R = 2^256`, `BP256_P_M0INV`, `BP256_N_M0INV`, `R mod M`, `R^2 mod M`, `R^-1 mod M`, and all 4 Bezout witnesses).
  - `H_NO2TOR` synchronized between [TR03111_RFC5639_MANIFEST.json](./reference/TR03111_RFC5639_MANIFEST.json) and [BP256Prime.v](./rocq/BP256Prime.v).
  - Deterministic `KAT1` synchronized across Manifest, [BP256EcgdsaProof.v](./rocq/BP256EcgdsaProof.v), and [bp256_kat_harness.c](./c/bp256_kat_harness.c).
- **Independent Python ACSL evaluator**: Verifies `G` on curve, `[BP256_N]G = O`, 16 RCB Algorithm 1 affine and scaled-projective completeness checks, 3 deterministic SHA-256 KATs (covering both `0x02`/`0x03` compressed tags and `digest >= n` modular reduction), 10 negative verify edge cases, 10 edge-case scalar parity checks, 12 compress/decompress round-trips, and 12 deterministic sign/verify round-trips.

### Pillar 2: Rocq 9.2 Mathematical, Limb, General-$a$ Group-Law, RCB-CT, & ECGDSA Proofs

Verified via [rocq/verify.sh](./rocq/verify.sh) (`The Rocq Prover, version 9.2.1`, `rocq-stdlib.9.2.0`, `coq-compcert.3.18`, Track B, strict `-w +deprecated,-deprecated-transitive-library-file` in [rocq/dune](./rocq/dune); report: [rocq_report.json](./reports/rocq_report.json)):

- **Build time**: `365.67s`
- **Holes / Axioms**: `0 Admitted`, `0` custom axioms, **102 Theorems** and **200 Lemmas** across 7 `.v` files, with **101 / 101** audited headline theorems reporting `Closed under the global context` in [Audit.v](./rocq/Audit.v).
- **Modules**:
  - [BP256Field.v](./rocq/BP256Field.v) (27 theorems, 29 lemmas): 8 x 32-bit CompCert `Int.int`/`Int64.int` limb value projections, carry/borrow propagation, uniform CIOS Montgomery reduction soundness for both `BP256_P` and `BP256_N`, concrete Bezout witness identities, `fe_div2_limbs_sound`, and 32-byte big-endian `I2OS`/`OS2I` soundness.
  - [BP256Prime.v](./rocq/BP256Prime.v) (19 theorems, 57 lemmas): Constructive Pocklington primality certificates (`bp256_p_prime`, `bp256_n_prime`), constructive Fermat's Little Theorem (`fermat_little_theorem`, `fp_inv_correct`, `fn_inv_correct`), `bp256_p_mod_4`, `bp256_non_singular`, `bp256_no_2_torsion`, `G_on_curve_eq`, and universal `mp_mod_sqrt_correct`.
  - [EcGroupLaw.v](./rocq/EcGroupLaw.v) (15 theorems, 50 lemmas): Generalized arbitrary-$a$ short Weierstrass affine group law (closure, identity, inverse, commutativity, associativity, scalar addition/multiplication homomorphisms, and modular order reduction).
  - [EcJacobian.v](./rocq/EcJacobian.v) (12 theorems, 43 lemmas): Soundness of arbitrary-$a$ Jacobian doubling ($M = 3X^2 + aZ^4$) and addition, 257-step 3k-NAF `ec_mult_naf_sound`, 257-step Solinas `ec_twin_mult_sound`, arbitrary-$a$ Renes-Costello-Batina 2016 Algorithm 1 complete homogeneous addition (`ec_rcb_add_sound`), and 256-step constant-time `ec_mult_ct_sound`.
  - [BP256EcgdsaProof.v](./rocq/BP256EcgdsaProof.v) (21 theorems, 16 lemmas): `G_on_curve`, `G_order_n` (`[BP256_N]G = O`), universal `decompress_correct`, `uncompressed_roundtrip_correct`, `plain_sig_roundtrip_correct`, CT equivalence (`ecgdsa_public_key_ct_equiv`, `ecgdsa_sign_ct_equiv`), universal `ecgdsa_sign_verify_sound` and `ecgdsa_sign_ct_verify_sound`, and concrete KAT1/KAT2/KAT3 theorems.
  - [BP256NegativeWitnesses.v](./rocq/BP256NegativeWitnesses.v) (8 theorems, 5 lemmas): Concrete negative-witness refutations for `r = 0`, `s = 0`, `r >= n`, `s >= n`, `d = 0` keygen, wrong curve parameter `a = -3`, swapped `+e` signing formula, and tampered signatures.

### Pillar 3: Verified Frama-C 35.0 WP + RTE Replay & Upstream Cross-Replay

Executed via [run_wp_replay.sh](./scripts/run_wp_replay.sh) across all 4 core C translation units with 12/12 canonical Rocq-proved `.mlw` theories overlaid into `-wp-share` ([wp_scripts/README.md](./wp_scripts/README.md)):

| Environment | Binary | Canonical `.mlw` | JSON Goals Valid | Total Log Goals | Unsound / Smoke | Breakdown | Time | Report |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Verified Fork (`framac-certc:local`) | `frama-c-verified` | 12 / 12 | **4,939 / 4,939** (`0` non-valid) | **4,981 / 4,981** | `0` unsound, **857 / 857** smoke | Terminating: 21, Unreachable: 21, Qed: 3150, Alt-Ergo: 1134, CVC5: 527, Z3: 128 | 360.929s | [wp_replay_report.json](./reports/wp_replay_report.json) |
| Upstream (`framac-dropin-src:local`) | `frama-c` | 12 / 12 | **4,939 / 4,939** (`0` non-valid) | **4,981 / 4,981** | `0` unsound, **857 / 857** smoke | Terminating: 21, Unreachable: 21, Qed: 3150, Alt-Ergo: 1134, CVC5: 528, Z3: 127 | 414.467s | [wp_upstream_cross_replay_report.json](./reports/wp_upstream_cross_replay_report.json) |

Per-translation-unit breakdown (`frama-c-verified`):

| Translation Unit | JSON Goals Valid | Total Log Goals | Unsound / Smoke | Time |
| --- | --- | --- | --- | --- |
| [bp256_field.c](./c/bp256_field.c) | 1,826 / 1,826 | 1,846 / 1,846 | `0` / 252 / 252 | 95.116s |
| [bp256_scalar.c](./c/bp256_scalar.c) | 1,448 / 1,448 | 1,464 / 1,464 | `0` / 194 / 194 | 71.377s |
| [bp256_curve.c](./c/bp256_curve.c) | 1,250 / 1,250 | 1,256 / 1,256 | `0` / 368 / 368 | 45.178s |
| [bp256_ecgdsa.c](./c/bp256_ecgdsa.c) | 415 / 415 | 415 / 415 | `0` / 43 / 43 | 13.776s |

### Pillar 4: Adversarial 8-Mutant Fail-Closed Rejection Suite

Executed via [run_mutants.py](./scripts/run_mutants.py) in isolated temporary directories (`68.056s`; report: [mutants_report.json](./reports/mutants_report.json)):

| Mutant ID | Injected Single Defect | Target File & Function | WP Rejected | KAT Rejected |
| --- | --- | --- | --- | --- |
| `mut_carry_drop` | Dropped carry update (`carry = 0ULL`) | [bp256_field.c](./c/bp256_field.c):`bp256_fe_add` | Rejected (`1/114` non-valid) | Rejected (`rc=10`) |
| `mut_mont_m0inv` | Corrupted `BP256_P_M0INV` -> `BP256_P_M0INV + 1U` | [bp256_field.c](./c/bp256_field.c):`fe_mont_q` | Rejected (`1/6` non-valid) | Rejected (`rc=10`) |
| `mut_sqrt_exp` | Off-by-one square-root loop bound (`254` -> `253`) | [bp256_field.c](./c/bp256_field.c):`bp256_fe_mod_sqrt` | Rejected (`1/67` non-valid) | Rejected (`rc=12`) |
| `mut_wrong_a` | Curve parameter `bp256_fe_a()` -> `bp256_fe_one()` | [bp256_curve.c](./c/bp256_curve.c):`bp256_ec_is_point_affine` | Rejected (`1/35` non-valid) | Rejected (`rc=10`) |
| `mut_double_a_term` | Dropped `A * Z^4` term (`bp256_fe_a()` -> `bp256_fe_zero()`) | [bp256_curve.c](./c/bp256_curve.c):`bp256_ec_double` | Rejected (`2/112` non-valid) | Rejected (`rc=12`) |
| `mut_ecgdsa_sign_plus_e` | Flipped `- e` to `+ e` in `s = (k*r - e)*d mod n` | [bp256_ecgdsa.c](./c/bp256_ecgdsa.c):`bp256_ecgdsa_sign` | Rejected (`1/78` non-valid) | Rejected (`rc=12`) |
| `mut_ecgdsa_pubkey_no_inv` | Omitted `d^-1 mod n` inversion in keygen `P'_A = [d^-1]G` | [bp256_ecgdsa.c](./c/bp256_ecgdsa.c):`bp256_ecgdsa_public_key` | Rejected (`3/26` non-valid) | Rejected (`rc=12`) |
| `mut_verify_skip_rs_zero` | Fail-open zero-signature guard (`return 0U` -> `return 1U`) | [bp256_ecgdsa.c](./c/bp256_ecgdsa.c):`bp256_ecgdsa_verify` | Rejected (`1/65` non-valid) | Rejected (`rc=37`) |

### Pillar 5: CompCert 3.18 3-Architecture Certification & `fc-certc` Assurance Certificates

Executed via [run_compcert_cert.py](./scripts/run_compcert_cert.py) (`60.651s`; report: [compcert_cert_report.json](./reports/compcert_cert_report.json)):

- **Direct CompCert 3.18 + Oracle 7-Build Matrix** ([bp256_field.c](./c/bp256_field.c), [bp256_scalar.c](./c/bp256_scalar.c), [bp256_curve.c](./c/bp256_curve.c), [bp256_ecgdsa.c](./c/bp256_ecgdsa.c), [bp256_kat_harness.c](./c/bp256_kat_harness.c)):
  - `x86_64-linux`: `ccomp -fstruct-passing -O2`, `gcc -O2`, `clang -O2` -> ELF `EM_X86_64`, exit `0`, digest `9f0f6e63`
  - `aarch64-linux`: `ccomp-aarch64 -fstruct-passing -O2`, `aarch64-linux-gnu-gcc -O2` (via `qemu-aarch64`) -> ELF `EM_AARCH64`, exit `0`, digest `9f0f6e63`
  - `riscv64-linux`: `ccomp-riscv64 -fstruct-passing -O2`, `riscv64-linux-gnu-gcc -O2` (via `qemu-riscv64`) -> ELF `EM_RISCV`, exit `0`, digest `9f0f6e63`
- **`fc-certc` Translation Validation & Assurance Certificates** ([bp256_certc_harness.c](./c/bp256_certc_harness.c)):
  - `x86_64-linux`: `status=certified`, `bridge=ok`, `CertifiedEvaChecker` `46/46` functions, `0` alarms, digest `1ea2a396` ([JSON](./reports/certs/bp256_certc_x86_64_linux.cert.json), [HTML](./reports/certs/bp256_certc_x86_64_linux.cert.html))
  - `aarch64-linux`: `status=certified`, `bridge=ok`, `CertifiedEvaChecker` `46/46` functions, `0` alarms, digest `1ea2a396` ([JSON](./reports/certs/bp256_certc_aarch64_linux.cert.json), [HTML](./reports/certs/bp256_certc_aarch64_linux.cert.html))
  - `riscv64-linux`: `status=certified`, `bridge=ok`, `CertifiedEvaChecker` `46/46` functions, `0` alarms, digest `1ea2a396` ([JSON](./reports/certs/bp256_certc_riscv64_linux.cert.json), [HTML](./reports/certs/bp256_certc_riscv64_linux.cert.html))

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
