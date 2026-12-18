# Formally Verified NIST P-384 / FIPS 186-5 ECDSA Case Study (`p384-case-study/`)

An open-source, strictly offline, end-to-end formally verified ISO C99 implementation of NIST P-384 (`secp384r1`) elliptic curve arithmetic and pre-hashed FIPS 186-5 ECDSA signing and verification, anchored to NSA's public Foundation Cryptol specification and backed by Rocq 9.2 mathematical proofs, Frama-C 35.0 WP + RTE deductive verification over canonical Rocq-proved `.mlw` theories, adversarial mutant rejection, and CompCert 3.18 / `fc-certc` 3-architecture binary certification.

## Reference Provenance Anchor

All P-384 curve parameters, modular square-root addition chain steps, Jacobian routines 2.2.1-2.2.12, ECDSA signing/verification formulas, and NIST CAVP test vectors trace back to the pinned upstream NSA Foundation Cryptol repository:

- **Upstream**: `https://github.com/NationalSecurityAgency/Foundation`
- **Branch / Commit**: `main` (`470fd9bf109e5d6efe4d721bc1da618d67642bc9`, 2026-11-19)
- **Snapshot Manifest**: [FOUNDATION_MANIFEST.json](./reference/FOUNDATION_MANIFEST.json) (8 Apache-2.0 / U.S. Government public-domain Cryptol and license files retained offline under [reference/foundation_cryptol/](./reference/foundation_cryptol/LICENSE))
- **Core Cryptol Modules**: [p384.cry](./reference/foundation_cryptol/algorithms/ECDSA/p384.cry), [Routines.cry](./reference/foundation_cryptol/algorithms/ECDSA/Routines.cry), [ECDSA.cry](./reference/foundation_cryptol/algorithms/ECDSA/ECDSA.cry), and [tests/p384.cry](./reference/foundation_cryptol/algorithms/ECDSA/tests/p384.cry)

---

## Architecture & Verification Stack Summary

| Dimension | Specification / Implementation Detail |
| --- | --- |
| **C99 Arithmetic Representation** | Pure ISO C99, 12 x `uint32_t` little-endian limbs with `uint64_t` intermediate products (zero `__uint128_t`, pure by-value structs, `assigns \nothing`, CompCert 3.18 safe across `x86_64`, `aarch64`, and `riscv64`) |
| **Layer 1: Field & Scalar Arithmetic** | [p384_types.h](./c/p384_types.h), [p384_field_spec.h](./c/p384_field_spec.h), [p384_field.c](./c/p384_field.c), [p384_scalar.c](./c/p384_scalar.c): uniform CIOS Montgomery multiplication over $\mathbb{F}_p$ (`P384_P_M0INV = 1`) and $\mathbb{F}_n$ (`P384_N_M0INV = 0xe88fdc45`), Fermat inversion, exact 16-step `mp_mod_sqrt` addition chain, branchless masked `p384_fe_cmov`, and 48-byte big-endian codecs |
| **Layer 2: Elliptic Curve Routines** | [p384_curve_spec.h](./c/p384_curve_spec.h), [p384_curve.c](./c/p384_curve.c): all 12 Foundation routines 2.2.1-2.2.12 (`projectify`, `affinify`, SEC 1 `compress`/`decompress`, `is_point_affine`, `double`, `add`, `full_add`, `full_sub`, 3k-NAF `ec_mult`, Solinas `twin_F` + `ec_twin_mult`) plus Renes-Costello-Batina 2016 Algorithm 4 complete homogeneous addition (`p384_ec_rcb_add`) and fixed 384-step branchless `p384_ec_mult_ct` |
| **Layer 3: Pre-Hashed FIPS 186-5 ECDSA** | [p384_ecdsa_spec.h](./c/p384_ecdsa_spec.h), [p384_ecdsa.c](./c/p384_ecdsa.c): `p384_private_to_public`, `p384_private_to_public_ct`, `p384_ecdsa_sign_digest`, `p384_ecdsa_sign_digest_ct`, and `p384_ecdsa_verify_digest`, plus KAT harness [p384_kat_harness.c](./c/p384_kat_harness.c) and pointer/array `fc-certc` companion [p384_certc_harness.c](./c/p384_certc_harness.c) |
| **Closed Zero-Axiom ACSL** | Zero `axiom`/`axiomatic` blocks across [p384_field_spec.h](./c/p384_field_spec.h), [p384_curve_spec.h](./c/p384_curve_spec.h), and [p384_ecdsa_spec.h](./c/p384_ecdsa_spec.h); concrete Bezout witness identities eliminate axioms in Montgomery reduction |
| **Rocq 9.2 Mathematical Proofs** | 7 Track B modules (`Stdlib` + `Flocq` + `coq-compcert.3.18`, strict `-w +deprecated,-deprecated-transitive-library-file`), **75 / 75** headline theorems `Closed under the global context` (`0 Admitted`, `0` custom axioms, `0` deprecation warnings) |
| **Deductive Verifier TCB** | Open-source **Rocq-verified Frama-C 35.0 fork** (`frama-c-verified`) + **12 / 12 canonical Rocq-proved `.mlw` WP theories** overlaid from [canonical_mlw](https://github.com/Harvester57/Frama-C-verification/tree/main/wp-why3-proofcheck/mlw_sync/canonical_mlw) + cross-replayed on upstream `frama-c` |
| **WP + RTE Proof Obligations** | **4,624 / 4,624 JSON goals (`4,668 / 4,668` log goals) 100% `Valid`**, `0` unsound diagnostics, and **922 / 922 `-wp-smoke-tests` passed** (`WP_STRICT_HARDENING=1`) across all 4 core C translation units in `471.8s` on `frama-c-verified` and identically (`4,624 / 4,624` JSON, `4,668 / 4,668` log, `0` unsound, `922 / 922` smoke, `390.0s`) on upstream `frama-c` |
| **Compiler Gap (C to ELF)** | **CompCert 3.18** (`ccomp`, `ccomp-aarch64`, `ccomp-riscv64`) + `gcc`/`clang` 7-build parity matrix across `x86_64`, `aarch64`, and `riscv64` with 7/7 identical KAT digest `5e457424` + **3/3 `fc-certc` Assurance Certificates** (digest `8e0e354e`) |
| **Adversarial Controls** | **7/7 single-defect C mutants** rejected by both Frama-C WP (`7/7`) and KAT harness (`7/7`) + **6 Rocq negative-witness theorems** ([P384NegativeWitnesses.v](./rocq/P384NegativeWitnesses.v)) |
| **Full Offline Certification Time** | **1,063.9 seconds** fully unattended, strictly offline (`--network=none`) across all 6 pillars (including `-wp-smoke-tests` vacuity pass) |

---

## Pillar-by-Pillar Verified Metrics

### Pillar 1: Reference Provenance, 4-Way Sync, & Python ACSL Evaluator

Executed via [check_spec_sync.py](./scripts/check_spec_sync.py) (report: [spec_sync_report.json](./reports/spec_sync_report.json)):

- **Manifest integrity**: Verifies commit `470fd9bf109e5d6efe4d721bc1da618d67642bc9` and SHA-256 + byte size of all 8 retained files in [FOUNDATION_MANIFEST.json](./reference/FOUNDATION_MANIFEST.json).
- **4-way synchronization** across Cryptol, ACSL, C99, and Rocq:
  - Domain constants `P384`, `N384`, `B384`, `3 * B384 mod P384`, `GX384`, `GY384`, and `SQRT_EXP = (P384 + 1) / 4`.
  - Uniform CIOS Montgomery constants (`P384_P_M0INV = 1`, `P384_N_M0INV = 0xe88fdc45`, `R mod M`, `R^2 mod M`, and all 4 Bezout witnesses).
  - Exact 16-step `mp_mod_sqrt` addition chain squaring schedule `[2, 5, 5, 15, 2, 28, 60, 120, 15, 33, 64, 30]`.
  - Exact 32-entry Solinas twin-multiplication `F(t)` lookup table (`0 <= t < 32`).
  - Foundation [tests/p384.cry](./reference/foundation_cryptol/algorithms/ECDSA/tests/p384.cry) KAT vector (including `hashlib.sha384(M) = 31a452d6164d904bb5724c878280231eae705c29ce9d4bc7d58e020e1085f17eebcc1a38f0ed0bf2b344d81fbd896825`) synchronized across Cryptol, [P384EcdsaProof.v](./rocq/P384EcdsaProof.v), and [p384_kat_harness.c](./c/p384_kat_harness.c).
- **Independent Python ACSL evaluator**: Verifies `G` on curve, `[N384]G = O`, Foundation KAT (standard + CT pubkey/sign/verify), 8 negative verify edge cases, 10 edge-case scalar parity checks across `EC_Mult`/`EC_MultCT`/`EC_TwinMult`, 12 SEC 1 compress/decompress round-trips, and 12 deterministic sign/verify round-trips.

### Pillar 2: Rocq 9.2 Mathematical, Limb, Group-Law, RCB-CT, & ECDSA Proofs

Verified via [rocq/verify.sh](./rocq/verify.sh) (`rocq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-compcert.3.18`, Track B, strict `-w +deprecated,-deprecated-transitive-library-file` in [rocq/dune](./rocq/dune); report: [rocq_report.json](./reports/rocq_report.json)):

- **Build time**: `416.59s`
- **Holes / Axioms**: `0 Admitted`, `0` custom axioms, **75 / 75** audited theorems report `Closed under the global context` in [Audit.v](./rocq/Audit.v).
- **Modules and audited theorems**:
  - [P384Field.v](./rocq/P384Field.v) (24 theorems): 12 x 32-bit CompCert `Int.int` limb value projections, carry/borrow propagation, uniform CIOS Montgomery reduction soundness for both `P384` and `N384`, concrete Bezout witness identities, and `fe_div2_limbs_sound`.
  - [P384Prime.v](./rocq/P384Prime.v) (11 theorems): Constructive Pocklington primality certificates (`p384_prime`, `n384_prime`), constructive Fermat's Little Theorem (`fermat_little_theorem`, `fp_inv_correct`, `fn_inv_correct`), `p384_mod_4`, `p384_non_singular`, `p384_no_2_torsion`, `G_on_curve_eq`, and 16-step `mp_mod_sqrt_chain_eq_pow` / `mp_mod_sqrt_correct`.
  - [EcGroupLaw.v](./rocq/EcGroupLaw.v) (10 theorems): Generic $a = -3$ short Weierstrass affine group law (closure, identity, inverse, commutativity, associativity, scalar addition/homomorphism, and modular order reduction).
  - [EcJacobian.v](./rocq/EcJacobian.v) (12 theorems): Soundness of Jacobian `projectify`, `affinify`, `double`, `add`, `full_add`, `full_sub`, 3k-NAF `ec_mult`, Solinas `ec_twin_mult`, Jacobian-to-homogeneous conversions, Renes-Costello-Batina 2016 Algorithm 4 complete homogeneous addition (`ec_rcb_add_sound`), and branchless `ec_mult_ct_sound`.
  - [P384EcdsaProof.v](./rocq/P384EcdsaProof.v) (12 theorems): `G_on_curve`, `G_order_n` (`[N384]G = O`), universal SEC 1 `decompress_correct`, universal `ecdsa_sign_verify_sound` and `ecdsa_sign_ct_verify_sound`, CT equivalence (`ecdsa_public_key_ct_equiv`, `ecdsa_sign_ct_equiv`), and all 5 concrete Foundation `tests/p384.cry` KAT theorems.
  - [P384NegativeWitnesses.v](./rocq/P384NegativeWitnesses.v) (6 theorems): Concrete negative-witness refutations for skipped `r`/`s` bounds, wrong curve `b`, bad `ec_double` constant, broken `mp_mod_sqrt` step, off-by-one `ec_mult` bit, and dropped limb carry.

### Pillar 3: Verified Frama-C 35.0 WP + RTE Replay & Upstream Cross-Replay

Executed via [run_wp_replay.sh](./scripts/run_wp_replay.sh) across all 4 core C translation units with 12/12 canonical Rocq-proved `.mlw` theories overlaid into `-wp-share` ([wp_scripts/README.md](./wp_scripts/README.md)):

| Environment | Binary | Canonical `.mlw` | JSON Goals Valid | Total Log Goals | Unsound / Smoke | Breakdown | Time | Report |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Verified Fork (`framac-certc:local`) | `frama-c-verified` | 12 / 12 | **4,624 / 4,624** (`0` non-valid) | **4,668 / 4,668** | `0` unsound, **922 / 922** smoke | Terminating: 22, Unreachable: 22, Qed: 2910, Alt-Ergo: 1043, CVC5: 522, Z3: 149 | 471.8s | [wp_replay_report.json](./reports/wp_replay_report.json) |
| Upstream (`framac-dropin-src:local`) | `frama-c` | 12 / 12 | **4,624 / 4,624** (`0` non-valid) | **4,668 / 4,668** | `0` unsound, **922 / 922** smoke | Terminating: 22, Unreachable: 22, Qed: 2910, Alt-Ergo: 1046, CVC5: 521, Z3: 147 | 390.0s | [wp_upstream_cross_replay_report.json](./reports/wp_upstream_cross_replay_report.json) |

Per-translation-unit breakdown (`frama-c-verified`):

| Translation Unit | JSON Goals Valid | Total Log Goals | Unsound / Smoke | Time |
| --- | --- | --- | --- | --- |
| [p384_field.c](./c/p384_field.c) | 1,816 / 1,816 | 1,836 / 1,836 | `0` / 296 / 296 | 142.3s |
| [p384_scalar.c](./c/p384_scalar.c) | 1,454 / 1,454 | 1,470 / 1,470 | `0` / 194 / 194 | 95.4s |
| [p384_curve.c](./c/p384_curve.c) | 1,092 / 1,092 | 1,098 / 1,098 | `0` / 340 / 340 | 47.1s |
| [p384_ecdsa.c](./c/p384_ecdsa.c) | 262 / 262 | 264 / 264 | `0` / 92 / 92 | 9.5s |

### Pillar 4: Adversarial 7-Mutant Fail-Closed Rejection Suite

Executed via [run_mutants.py](./scripts/run_mutants.py) in isolated temporary directories ([mutants_report.json](./reports/mutants_report.json)):

| Mutant ID | Injected Single Defect | Target File & Function | WP Rejected | KAT Rejected |
| --- | --- | --- | --- | --- |
| `mut_carry_drop` | Dropped carry update (`carry = 0ULL`) | [p384_field.c](./c/p384_field.c):`p384_fe_add` | Rejected (`1/114` non-valid) | Rejected (`rc=10`) |
| `mut_mont_m0inv` | Corrupted `P384_P_M0INV` -> `P384_P_M0INV + 1U` | [p384_field.c](./c/p384_field.c):`p384_fe_mont_mul` | Rejected (`1/159` non-valid) | Rejected (`rc=10`) |
| `mut_sqrt_step` | Final squaring count `30U` -> `29U` | [p384_field.c](./c/p384_field.c):`p384_fe_mod_sqrt` | Rejected (`1/99` non-valid) | Rejected (`rc=20`) |
| `mut_wrong_b_or_G` | Curve parameter `p384_fe_b()` -> `p384_fe_one()` | [p384_curve.c](./c/p384_curve.c):`p384_ec_is_point_affine` | Rejected (`1/38` non-valid) | Rejected (`rc=10`) |
| `mut_double_const` | Slope coefficient `3*r10` -> `2*r10` | [p384_curve.c](./c/p384_curve.c):`p384_ec_double` | Rejected (`1/104` non-valid) | Rejected (`rc=13`) |
| `mut_mult_off_by_one` | 3k-NAF loop bound `385U` -> `384U` | [p384_curve.c](./c/p384_curve.c):`p384_ec_mult` | Rejected (`3/68` non-valid) | Rejected (`rc=13`) |
| `mut_verify_skip_rs_zero` | Fail-open `r == 0 || s == 0` guard (`return 0U` -> `return 1U`) | [p384_ecdsa.c](./c/p384_ecdsa.c):`p384_ecdsa_verify_digest` | Rejected (`1/55` non-valid) | Rejected (`rc=37`) |

### Pillar 5: CompCert 3.18 3-Architecture Certification & `fc-certc` Assurance Certificates

Executed via [run_compcert_cert.py](./scripts/run_compcert_cert.py) ([compcert_cert_report.json](./reports/compcert_cert_report.json)):

- **Direct CompCert 3.18 + Oracle 7-Build Matrix** ([p384_field.c](./c/p384_field.c), [p384_scalar.c](./c/p384_scalar.c), [p384_curve.c](./c/p384_curve.c), [p384_ecdsa.c](./c/p384_ecdsa.c), [p384_kat_harness.c](./c/p384_kat_harness.c)):
  - `x86_64-linux`: `ccomp -fstruct-passing -O2`, `gcc -O2`, `clang -O2` -> ELF `EM_X86_64`, exit `0`, digest `5e457424`
  - `aarch64-linux`: `ccomp-aarch64 -fstruct-passing -O2`, `aarch64-linux-gnu-gcc -O2` (via `qemu-aarch64`) -> ELF `EM_AARCH64`, exit `0`, digest `5e457424`
  - `riscv64-linux`: `ccomp-riscv64 -fstruct-passing -O2`, `riscv64-linux-gnu-gcc -O2` (via `qemu-riscv64`) -> ELF `EM_RISCV`, exit `0`, digest `5e457424`
- **`fc-certc` Translation Validation & Assurance Certificates** ([p384_certc_harness.c](./c/p384_certc_harness.c)):
  - `x86_64-linux`: `status=certified`, `bridge=ok`, `CertifiedEvaChecker` `44/44` functions, digest `8e0e354e` ([JSON](./reports/certs/p384_certc_x86_64_linux.cert.json), [HTML](./reports/certs/p384_certc_x86_64_linux.cert.html))
  - `aarch64-linux`: `status=certified`, `bridge=ok`, `CertifiedEvaChecker` `44/44` functions, digest `8e0e354e` ([JSON](./reports/certs/p384_certc_aarch64_linux.cert.json), [HTML](./reports/certs/p384_certc_aarch64_linux.cert.html))
  - `riscv64-linux`: `status=certified`, `bridge=ok`, `CertifiedEvaChecker` `44/44` functions, digest `8e0e354e` ([JSON](./reports/certs/p384_certc_riscv64_linux.cert.json), [HTML](./reports/certs/p384_certc_riscv64_linux.cert.html))

---

## Offline Reproduction Commands

All Docker certification runs use `--network=none` + `docker cp` (never `-v` bind mounts on OneDrive).

### 1. Full 6-Pillar Offline Certification (`framac-certc:local`)

```powershell
$cid = docker create --network=none framac-certc:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/p384 /tmp/work/p384 && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && cp -r /tmp/bridge /tmp/work/cil-clight-bridge && chmod -R u+w /tmp/work && bash /tmp/work/p384/scripts/run_all_offline.sh'
docker cp p384-case-study "${cid}:/tmp/p384"
docker cp wp-why3-proofcheck/mlw_sync "${cid}:/tmp/wp_mlw"
docker cp cil-clight-bridge "${cid}:/tmp/bridge"
docker start -a $cid
docker cp "${cid}:/tmp/work/p384/reports" p384-case-study/
docker rm -f $cid
```

### 2. Upstream Frama-C WP Cross-Replay (`framac-dropin-src:local`)

```powershell
$cid = docker create --network=none framac-dropin-src:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/p384 /tmp/work/p384 && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && chmod -R u+w /tmp/work && FRAMA_C_BIN=frama-c bash /tmp/work/p384/scripts/run_wp_replay.sh /tmp/work/wp_upstream_cross_replay_report.json'
docker cp p384-case-study "${cid}:/tmp/p384"
docker cp wp-why3-proofcheck/mlw_sync "${cid}:/tmp/wp_mlw"
docker start -a $cid
docker cp "${cid}:/tmp/work/wp_upstream_cross_replay_report.json" p384-case-study/reports/
docker rm -f $cid
```

### 3. Host Verification, Lint, and Type Gates

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest p384-case-study/tests
ruff check p384-case-study
ruff format --check p384-case-study
mypy p384-case-study/scripts p384-case-study/tests
```

Master aggregated report: [p384_case_study_report.json](./reports/p384_case_study_report.json) and artifact checksums: [SHA256SUMS.json](./reports/SHA256SUMS.json).
