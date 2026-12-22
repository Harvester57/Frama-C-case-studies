# Formally Verified CNSA 2.0 FIPS 204 ML-DSA-87 Case Study (`mldsa87-case-study/`)

An open-source, strictly offline, end-to-end formally verified ISO C99 implementation of NIST FIPS 204 ML-DSA-87 (the CNSA 2.0 post-quantum digital signature scheme, parameter set `k = 8`, `l = 7`, `n = 256`, `q = 8380417`, `d = 13`, `tau = 60`, `gamma_1 = 2^19`, `gamma_2 = (q - 1) / 32 = 261888`, `eta = 2`, `beta = 120`, `omega = 75`) -- directly composing Case Study #3's verified FIPS 202 SHA-3/SHAKE sponge ([sha3-kdf-case-study](../sha3-kdf-case-study/README.md)), anchored to official NIST ACVP FIPS 204 test vectors and Galois Cryptol FIPS 204 reference specifications, backed by Rocq 9.2 Track B mathematical proofs (`Mldsa87Verified` importing `Sha3KdfVerified.KeccakSpec`), Frama-C 35.0 WP + RTE deductive verification over all 12 canonical Rocq-proved `.mlw` theories, an 8-mutant adversarial rejection suite, and CompCert 3.18 / `fc-certc` 3-architecture binary certification.

## Reference Provenance Anchors

- **NIST ACVP FIPS 204 Upstream**: `https://github.com/usnistgov/ACVP-Server`
  - **Pinned Commit**: `3adf0837732eab0f801b387692b2db2166687208` (`3adf0837`)
  - **Curated Manifest**: [NIST_FIPS204_ACVP_MANIFEST.json](./reference/NIST_FIPS204_ACVP_MANIFEST.json) (24 official ML-DSA-87 vectors across `keyGen` [4], `sigGen_det` [4, including multi-rejection `kappa = 84`], `sigGen_hedged` [2], `sigGen_external_mu` [2], `sigVer_valid` [4], and `sigVer_invalid` [8], pinning SHA-256 checksums of all 6 raw ACVP JSON files, all 4 linked Case Study #3 SHA-3/Keccak files, and all 5 BSD-3-Clause Galois Cryptol ML-DSA reference files)
- **Galois Cryptol FIPS 204 Reference**: `https://github.com/GaloisInc/cryptol-specs` (`BSD-3-Clause`, pinned commit `8b74f5fc2b77fc7bbb587ba2217990b1963e9d6c`, [LICENSE](./reference/galois_mldsa_cryptol/LICENSE), [ML_DSA_87.cry](./reference/galois_mldsa_cryptol/ML_DSA_87.cry))
- **Cross-Case-Study Verified SHA-3/SHAKE Primitives**:
  - C99 headers and implementation: [sha3_kdf_types.h](../sha3-kdf-case-study/c/sha3_kdf_types.h), [sha3_keccak_spec.h](../sha3-kdf-case-study/c/sha3_keccak_spec.h), [sha3_keccak.c](../sha3-kdf-case-study/c/sha3_keccak.c)
  - Rocq 9.2 specification: [KeccakSpec.v](../sha3-kdf-case-study/rocq/KeccakSpec.v)

---

## Architecture & Verification Stack Summary

| Dimension | Specification / Implementation Detail |
| --- | --- |
| **C99 Core & Types** | [mldsa87_types.h](./c/mldsa87_types.h): Pure ISO C99, zero `__uint128_t`/`__int128`, zero dynamic allocation, zero pointer-aliasing casts, UB-free signed Montgomery (`QINV_U32 = 58728449U`) and `reduce32` reduction, division-free branchless `Power2Round` and `Decompose` (`MLDSA_DECOMPOSE_MUL = 1025`), `size_t` public message/context lengths (`MLDSA_MAX_MSG_LEN = 65536`), runtime `NULL` pointer guards, and CompCert 3.18 portability across `x86_64`, `aarch64`, and `riscv64` |
| **Layer 1: Field, Hints & NTT** | [mldsa87_ntt_spec.h](./c/mldsa87_ntt_spec.h), [mldsa87_ntt.c](./c/mldsa87_ntt.c): Closed 256-leaf balanced binary decision tree `MldsaZetaMont`, Montgomery/`reduce32`/canonical freeze, branchless `Power2Round`, `Decompose`, `MakeHint`, `UseHint`, `mldsa_poly_check_norm`, and standard-domain FIPS 204 Algorithms 41-45 (`NTT`, `InvNTT`, `MultiplyNTT`) |
| **Layer 2: Codec & Samplers** | [mldsa87_codec_spec.h](./c/mldsa87_codec_spec.h), [mldsa87_codec.c](./c/mldsa87_codec.c): Bit-pack/unpack for `t1` (10-bit), `t0` (13-bit), branchless strict `eta2` (3-bit rejecting codes `> 4`), `w1` (4-bit), `z20` (20-bit), strict canonical `hint` (83B enforcing weight `<= 75`, strictly increasing indices, and zero padding), plus streaming `SHAKE128`/`SHAKE256` `RejNTTPoly`, division-free `RejBoundedPoly`, `ExpandMask`, and `SampleInBall` with secret stack scrubbing on all exit paths |
| **Layer 3: KeyGen & Core Primitives** | [mldsa87_keygen_spec.h](./c/mldsa87_keygen_spec.h), [mldsa87_keygen.c](./c/mldsa87_keygen.c): FIPS 204 `ML-DSA.KeyGen_internal` with `(k, l) = (8, 7)` domain separation, streaming `keccak_state_t` scrubbing of master seed `xi`, row-by-row `A_hat` streaming, matrix-vector NTT multiply (`dot7_at`), `pkEncode`/`pkDecode`/`skEncode`/`skDecode`, branchless `mldsa_ct_memeq`, and DSE-proof `volatile` `mldsa_secure_zero`/`mldsa_secure_zero_i32` |
| **Layer 4: Sign & Verify** | [mldsa87_sign_spec.h](./c/mldsa87_sign_spec.h), [mldsa87_sign.c](./c/mldsa87_sign.c): Pure FIPS 204 `ML-DSA.Sign`/`Verify` (prefix `0x00 \|\| ctx_len \|\| ctx \|\| M`, rejecting `ctx_len > 255` and `msg_len > 65536`), `Sign_internal`/`Verify_internal`, `externalMu` signing/verification, bounded rejection loop (`MLDSA_SIGN_MAX_ATTEMPTS = 1024`), non-short-circuiting branchless norm/hint checks, row-streaming `Verify`, and DSE-proof secret zeroization on all exit paths (including partial `sig` on failure) |
| **Harnesses** | [mldsa87_kat_harness.c](./c/mldsa87_kat_harness.c) (all 24 pinned NIST ACVP ML-DSA-87 vectors, targeted arithmetic/codec/strict-rejection sweeps, `SHA3-256` summary digest) and standalone single-TU companion [mldsa87_certc_harness.c](./c/mldsa87_certc_harness.c) (`fc-certc`) |
| **Closed Zero-Axiom ACSL** | Zero `axiom`/`axiomatic`/`admit`/`lemma` blocks across [mldsa87_ntt_spec.h](./c/mldsa87_ntt_spec.h), [mldsa87_codec_spec.h](./c/mldsa87_codec_spec.h), [mldsa87_keygen_spec.h](./c/mldsa87_keygen_spec.h), [mldsa87_sign_spec.h](./c/mldsa87_sign_spec.h), and all `c/*.c` files |
| **Rocq 9.2 Mathematical Proofs** | Track B `Mldsa87Verified` theory (`Stdlib` + `Flocq` + `coq-compcert.3.18` + `Sha3KdfVerified`, strict `-w +deprecated,-deprecated-transitive-library-file`), **68 / 68 theorems** (**10** negative witnesses), `0 Admitted`, `0` custom axioms, 100% `Closed under the global context` ([Audit.v](./rocq/Audit.v), [rocq_report.json](./reports/rocq_report.json)) |
| **WP + RTE Proof Obligations** | **3,983 / 3,983** JSON (**4,041 / 4,041** log) `Valid`, `12 / 12` canonical `.mlw`, `0` `WP_UNSOUND` diagnostics, and **966 / 966** `-wp-smoke-tests` passed across all 4 core C TUs on both `frama-c-verified` ([wp_replay_report.json](./reports/wp_replay_report.json)) and upstream `frama-c` ([wp_upstream_cross_replay_report.json](./reports/wp_upstream_cross_replay_report.json)) |
| **Adversarial Controls** | **8 / 8 core-routine C mutants** rejected by both Frama-C WP (`8 / 8`, with clean baseline verification at matching timeout) and the compiled KAT harness (`8 / 8`) + **10 Rocq protocol-routed negative-witness theorems** ([NegativeWitnesses.v](./rocq/NegativeWitnesses.v)) |
| **Compiler Gap (C to ELF)** | **CompCert 3.18** (`ccomp`, `ccomp-aarch64`, `ccomp-riscv64`) + `gcc`/`clang` **7 / 7** parity across `x86_64`, `aarch64`, `riscv64` with identical `SHA3-256` KAT digest `63e088eb496543f12eb1678bcb65f0764bbd473ce3858ac588d640c77a2724e9` + **3 / 3 `fc-certc` Assurance Certificates** (`status: certified`, `bridge_status: ok`, `0 / 0` Eva alarms, `25 / 34` `CertifiedEvaChecker`, digest `2d8f329d`) |
| **Full Offline Certification** | Unattended, strictly offline (`--network=none`) across all 6 pillars (`1313.199s`, [mldsa87_case_study_report.json](./reports/mldsa87_case_study_report.json)), pinned in [SHA256SUMS.json](./reports/SHA256SUMS.json) |

---

## Security Scope, Constant-Time Boundaries & API Guidance

- **Constant-Time Scope**:
  - Branchless / division-free primitives: Montgomery reduction, `reduce32`, `caddq`, `freeze`, `Power2Round`, `Decompose`, `MakeHint`, `UseHint`, `mldsa_poly_check_norm`, `mldsa_unpack_eta2`, `mldsa_ct_memeq`, `mldsa87_check_z_bound`, `sign_check_r0`, `sign_build_hints`, division-free `q5 = (z * 205U) / 1024U` in `mldsa_rej_bounded_poly` (verified to lower to shift/multiply in `objdump -d`), and non-short-circuiting check combination in `sign_try_attempt`.
  - Inherent FIPS 204 data-dependent control flow: rejection sampling in `RejNTTPoly`, `RejBoundedPoly`, `SampleInBall`, and the FIPS 204 signing rejection-loop attempt count (`kappa`) execute a data-dependent number of iterations by specification. This implementation does not claim fixed-time execution across those rejection loops.
- **DSE-Proof Secret Zeroization (CWE-14)**:
  - `mldsa_secure_zero`, `mldsa_secure_zero_i32`, and `sign_zero_keccak` perform byte/word writes through `volatile` pointers so optimizing compilers (`gcc -O2`, `clang -O2`, and `ccomp`) cannot eliminate the scrubbing stores (verified by inspecting `objdump -d` disassembly).
  - Secret stack buffers (`keccak_state_t`, squeeze buffers, `nonce_le`, `u[8]`, `signs`, and partial `sig` on signing failure) are scrubbed on both success and error exit paths. `mldsa87_keygen_internal` streams master seed `xi` via `shake256_init`/`keccak_absorb`/`keccak_finalize`/`keccak_squeeze` and scrubs the `keccak_state_t` immediately after squeezing.
- **Message-Length Limit (`MLDSA_MAX_MSG_LEN = 65536`) & `size_t` APIs**:
  - All public Layer 4 APIs (`mldsa87_compute_mu`, `mldsa87_sign`, `mldsa87_sign_internal`, `mldsa87_verify`, `mldsa87_verify_internal`) take `size_t msg_len` and `size_t ctx_len` (eliminating 64-bit modulo-`2^32` narrowing bugs) and validate bounds before absorbing.
  - Pure/internal message APIs reject `msg_len > MLDSA_MAX_MSG_LEN` (`65536` bytes) fail-closed with `-1` so WP bounded-memory predicates remain finite. Applications signing or verifying messages larger than `65,536` bytes should precompute `mu = SHAKE256(tr || 0x00 || ctx_len || ctx || M, 64)` via streaming SHAKE256 and invoke `mldsa87_sign_external_mu` / `mldsa87_verify_external_mu`.
- **FIPS 204 Section 6 Internal-API Warning**:
  - `mldsa87_keygen_internal`, `mldsa87_sign_internal`, `mldsa87_sign_internal_mu`, `mldsa87_verify_internal`, and `mldsa87_verify_internal_mu` are internal/ACVP entrypoints per FIPS 204 Section 6. Production callers should use the domain-separated pure APIs (`mldsa87_sign`, `mldsa87_verify`) or external-`mu` APIs (`mldsa87_sign_external_mu`, `mldsa87_verify_external_mu`) with fresh CSPRNG randomness for `xi` and `rnd`.
- **Null-Pointer Safety & Measured Stack Requirements**:
  - Public Layer 3/4 entrypoints perform fail-closed runtime `NULL` pointer checks and return `-1` on invalid inputs.
  - Measured `gcc -O2 -fstack-usage` (`x86_64-linux`) single-function frame sizes: `mldsa87_sign_internal_mu`: `118,800` bytes (holds the 8x7 `A_hat` matrix across rejection attempts), `mldsa87_keygen_internal`: `34,400` bytes (streams `A_hat` row-by-row), `mldsa87_verify_internal_mu`: `16,512` bytes (streams `A_hat` row-by-row and `t1` per-row). Size calling thread stacks with at least `160 KiB` headroom when invoking signing.

---

## Pillar-by-Pillar Verification Architecture

### Pillar 1: Reference Provenance, 5-Way Sync & Python FIPS 204 Evaluator

Executed via [check_spec_sync.py](./scripts/check_spec_sync.py) (report: [spec_sync_report.json](./reports/spec_sync_report.json)):

- Verifies [NIST_FIPS204_ACVP_MANIFEST.json](./reference/NIST_FIPS204_ACVP_MANIFEST.json) pinned to `usnistgov/ACVP-Server` commit `3adf0837732eab0f801b387692b2db2166687208` (`6 / 6` raw ACVP JSON SHA-256s), SHA-256 / byte sizes of all **4 / 4** linked Case Study #3 files (`sha3_kdf_types.h`, `sha3_keccak_spec.h`, `sha3_keccak.c`, `KeccakSpec.v`), and unconditionally verifies all **5 / 5** BSD-3-Clause Galois Cryptol reference files plus direct `ML_DSA_87.cry` parameter cross-checks.
- Runs an independent zero-dependency pure-Python FIPS 204 ML-DSA-87 evaluator across all **24 / 24** official ACVP vectors (`4` `keyGen`, `4` `sigGen_det` with max `kappa = 84`, `2` `sigGen_hedged`, `2` `sigGen_external_mu`, `4` `sigVer_valid`, `8` `sigVer_invalid`), plus round-trip, wrong-context, oversized `z`-norm, strict hint/`eta2` rejection, and Montgomery NTT parity checks.
- Exhaustively validates branchless `Power2Round` and division-free `Decompose` across all `8,380,417` points in `[0, q - 1]`, verifies `reduce32`/`mont_reduce`/`MakeHint`/`UseHint` boundaries, verifies all **24 / 24** embedded C KAT vectors and flags in [mldsa87_kat_harness.c](./c/mldsa87_kat_harness.c) byte-for-byte against the ACVP manifest, and enforces comment-stripped synchronization across all 15 C, ACSL, CertC, KAT, and Rocq files (`48` C macros, `26` Rocq scalars, `256` `ZETAS_STD`, `256` `ZETAS_MONT`, `256` ACSL `MldsaZetaMont`, `256` `CERTC_ZETAS_MONT`).

### Pillar 2: Rocq 9.2 Mathematical Proofs & Print Assumptions Audit

Verified via [rocq/verify.sh](./rocq/verify.sh) (Track B `Mldsa87Verified` importing `Sha3KdfVerified.KeccakSpec` in [rocq/dune](./rocq/dune); report: [rocq_report.json](./reports/rocq_report.json)):

- **Hardened audit invariant**: `68 / 68` audited theorems (`10` negative witnesses), `0 Admitted`, `0` custom axioms, 100% `Closed under the global context` in [Audit.v](./rocq/Audit.v) (`286.585s`). [rocq/verify.sh](./rocq/verify.sh) parses every `Theorem` across `Mldsa*.v` and `NegativeWitnesses.v`, enforces an exact 1-to-1 bijection with `Audit.v` and `EXPECTED_THEOREMS`, verifies `audit.log` contains only those 68 `"Closed under the global context"` lines, blocks unsafe commands (`Admitted`, `admit`, `Abort`, `Admit Obligations`, `Unset.*Checking`, `bypass_check`, unsafe `dune` flags, string-literal comment escapes), and audits `sha3/KeccakSpec.v` + `sha3/dune`.
- **Modules**:
  - [MldsaField.v](./rocq/MldsaField.v): named ML-DSA-87 parameters (referenced directly across all modules), primality of `q = 8380417`, `zeta = 1753` primitive 512th root of unity, Montgomery/`reduce32`/freeze soundness, branchless `Power2Round` and `Decompose` equivalence (normal and `r >= q - gamma2` corner case), and universal `MakeHint`/`UseHint` correctness.
  - [MldsaNtt.v](./rocq/MldsaNtt.v): 256-entry `zetas_std`/`zetas_mont` specs, NTT linearity, universal bijectivity (`invntt_ntt_id`, `ntt_invntt_id`), negacyclic convolution homomorphism, per-stage signed 32-bit overflow-freedom, C-aligned per-butterfly `reduce32` `ntt_mont_equiv_ntt`, `multiply_ntts_mont_equiv`, and `invntt_mont_equiv_invntt`.
  - [MldsaCodec.v](./rocq/MldsaCodec.v): round-trip bijectivity for `t1`, `t0`, `eta2` (with strict code `<= 4` biconditional `unpack_eta2_strict_iff`), `w1`, `z20`, and strict canonical `hint` encoding, plus fail-closed `option`-returning 128-block streaming samplers (`RejNTTPoly`, `RejBoundedPoly`, `ExpandMask`, and exact weight `tau = 60` for `SampleInBall`).
  - [MldsaSpec.v](./rocq/MldsaSpec.v): `ct_memeq_correct`, `sk_decode_encode_id`, universal end-to-end protocol linkage (`mldsa87_verify_accepts_valid_sig`, `mldsa87_keygen_sign_verify_sound`, `mldsa87_keygen_sign_pure_verify_pure_sound` over `1024`-attempt `sign_internal_mu_loop`), strict rejection theorems (oversized `z`, malformed hint, oversized context, wrong `c_tilde`), and 6 concrete official NIST ACVP KAT theorems via `vm_compute` including multi-rejection `sigGen` (`tc65`, `kappa = 7`, `mldsa87_acvp_siggen_det_multirej_kat`) and positive pure-mode `verify_pure` (`tc63`, `mldsa87_acvp_sigver_pure_valid_kat`).
  - [NegativeWitnesses.v](./rocq/NegativeWitnesses.v): 10 concrete refutations: `negative_witness_corrupted_qinv`, `negative_witness_corrupted_zeta`, `negative_witness_decompose_corner`, `negative_witness_dropped_power2round_bias`, `negative_witness_nonstrict_hint`, `negative_witness_wrong_kl_domain` (via `keygen_internal_with_kl`), `negative_witness_oversized_z_norm` (via `verify_internal_mu`), `negative_witness_corrupted_pure_prefix` (via `verify_pure`), `negative_witness_bad_eta2_code`, and `negative_witness_acvp_sigver_bad_hint` (via `verify_internal_mu`).

### Pillar 3: Verified Frama-C 35.0 WP + RTE Replay & Upstream Cross-Replay

Executed via [run_wp_replay.sh](./scripts/run_wp_replay.sh) over all 4 core C translation units with 12/12 canonical Rocq-proved `.mlw` theories overlaid into `-wp-share` ([wp_scripts/README.md](./wp_scripts/README.md)), `-wp-cache none`, fail-closed `WP_UNSOUND` scanning across both main and smoke logs, exact goal-count reconciliation (`log_total - len(goals) == Terminating + Unreachable` and `sum(prover_counts) == log_total`), and fail-closed enforcement of strict hardening + smoke passes:

- Verified fork (`framac-certc:local`, `frama-c-verified`): **3,983 / 3,983** JSON (**4,041 / 4,041** log), `0` `WP_UNSOUND`, **966 / 966** smoke tests ([wp_replay_report.json](./reports/wp_replay_report.json))
- Upstream cross-replay (`framac-dropin-src:local`, `frama-c`): **3,983 / 3,983** JSON (**4,041 / 4,041** log), `0` `WP_UNSOUND`, **966 / 966** smoke tests ([wp_upstream_cross_replay_report.json](./reports/wp_upstream_cross_replay_report.json))
- Per-TU breakdown (identical across both builds):
  - [mldsa87_ntt.c](./c/mldsa87_ntt.c): `603 / 603` JSON (`619 / 619` log), `0` unsound, `105 / 105` smoke
  - [mldsa87_codec.c](./c/mldsa87_codec.c): `1,095 / 1,095` JSON (`1,123 / 1,123` log), `0` unsound, `206 / 206` smoke
  - [mldsa87_keygen.c](./c/mldsa87_keygen.c): `1,066 / 1,066` JSON (`1,076 / 1,076` log), `0` unsound, `272 / 272` smoke
  - [mldsa87_sign.c](./c/mldsa87_sign.c): `1,219 / 1,219` JSON (`1,223 / 1,223` log), `0` unsound, `383 / 383` smoke
- **WP Proof Scope Distinction**:
  - *Deductive WP functional-correctness proofs*: scalar and polynomial Layer 1 arithmetic (`mldsa_mont_reduce`, `mldsa_reduce32`, `mldsa_caddq`, `mldsa_freeze`, `mldsa_zeta_mont_const`, `mldsa_power2round`, `mldsa_decompose`, `mldsa_make_hint`, `mldsa_use_hint`, `mldsa_poly_add`/`sub`/`shiftl`/`reduce`/`caddq`/`freeze`/`power2round`/`decompose`/`make_hint`/`use_hint`/`check_norm`/`pointwise_mul`/`pointwise_acc`); Layer 2 bit-exact pack/unpack (`t1`, `t0`, strict `eta2` biconditional, `w1`, `z20`, and canonical `hint` exact membership `<==>` + `MldsaValidHintEncoding`); Layer 3 `mldsa87_mat_vec_mul` exact mod-`q` inner product (`dot7_at`), `mldsa87_pack_pk`/`pack_sk`/`unpack_sk` byte equalities + strict `eta2` + zeroize-on-error, `mldsa_ct_memeq`, `mldsa_secure_zero`, `mldsa_secure_zero_i32`; and Layer 4 `mldsa87_compute_mu` success postcondition, `mldsa87_check_z_bound`, fail-closed rejection postconditions on `mldsa87_verify*` (invalid hints, oversized `z`, invalid `ctx_len`, `msg_len > MLDSA_MAX_MSG_LEN`, `NULL` pointers), and `ensures ... == 0` on all 5 `sign_zero_*` helpers.
  - *Deductive WP RTE / memory-safety / bounds / termination / zeroization proofs* (with full mathematical equivalence proved in Rocq 9.2 and differentially checked on all 24 official NIST ACVP KATs): `mldsa_ntt`, `mldsa_invntt`, streaming XOF samplers (`mldsa_rej_ntt_poly`, `mldsa_rej_bounded_poly`, `mldsa_expand_mask_poly`, `mldsa_sample_in_ball`), `mldsa87_keygen_internal`, `mldsa87_sign*`, and the positive cryptographic-equality acceptance branch of `mldsa87_verify*`.

### Pillar 4: Adversarial 8-Mutant Fail-Closed Rejection Suite

Executed via [run_mutants.py](./scripts/run_mutants.py) (report: [mutants_report.json](./reports/mutants_report.json)): **8 / 8** single-defect mutants directly inside core routines (`mut_mont_qinv`, `mut_zeta_table`, `mut_decompose_corner`, `mut_hint_drop_set`, `mut_eta2_strict_bypass`, `mut_mat_vec_mul_drop_term`, `mut_z_norm_bound`, `mut_verify_bypass_hint`) are rejected by both Frama-C WP (`8 / 8`, with fail-closed unmutated baseline validation at matching `-wp-timeout 20`, clean WP invocation, and `wp_goals_total > 0`) and the compiled C KAT harness (`8 / 8`, failing hard on any compilation failure).

### Pillar 5: CompCert 3.18 7-Build 3-Arch Parity & 3 / 3 `fc-certc` Assurance Certificates

Executed via [run_compcert_cert.py](./scripts/run_compcert_cert.py) (report: [compcert_cert_report.json](./reports/compcert_cert_report.json)):

- **7 / 7 compiler/architecture KAT builds** (`x86_64` `ccomp`/`gcc`/`clang`, `aarch64` `ccomp-aarch64`/`gcc` under QEMU, `riscv64` `ccomp-riscv64`/`gcc` under QEMU) linking all 4 ML-DSA-87 core TUs, [mldsa87_kat_harness.c](./c/mldsa87_kat_harness.c), and [sha3_keccak.c](../sha3-kdf-case-study/c/sha3_keccak.c) pass ELF `readelf -h` verification and emit identical 64-hex `SHA3-256` `KAT_SUMMARY_DIGEST` (`63e088eb496543f12eb1678bcb65f0764bbd473ce3858ac588d640c77a2724e9`).
- **3 / 3 `fc-certc` Assurance Certificates** (`x86_64-linux`, `aarch64-linux`, `riscv64-linux`, `--slevel 256`) on standalone single-TU companion harness [mldsa87_certc_harness.c](./c/mldsa87_certc_harness.c) achieve `status: certified`, `ub_and_spec_gate.gate_passed: true`, `0 / 0` Eva alarms (`alarms_unproved: 0`), `2 / 2` ACSL properties, `bridge_status: ok`, `34 / 34` functions validated by `CilClightBridge`, `25 / 34` functions certified by `CertifiedEvaChecker`, and identical digest `2d8f329d` across all 3 architectures ([x86_64](./reports/certs/mldsa87_certc_x86_64_linux.cert.json), [aarch64](./reports/certs/mldsa87_certc_aarch64_linux.cert.json), [riscv64](./reports/certs/mldsa87_certc_riscv64_linux.cert.json)).
- **Companion-harness scope**: [mldsa87_certc_harness.c](./c/mldsa87_certc_harness.c) mirrors the branchless field, NTT, codec, strict `eta2`/hint, and `volatile` zeroization primitives in a single TU suitable for `fc-certc` (`CilClightBridge` + `CertifiedEvaChecker`), while the full multi-TU SHAKE/KeyGen/Sign/Verify implementation is compiled and executed across all 3 architectures by CompCert 3.18 in the 7-build KAT parity matrix. Nine functions remain `outside_fragment` in `CertifiedEvaChecker` (while still validated by `CilClightBridge` and `0`-alarm Eva): `certc_secure_zero` (`VolatileMismatch`), `certc_invntt` (`ControlFlowMismatch`), `certc_zero_u8_x8`, `certc_pack_t0`, `certc_pack_eta2`, `certc_pack_z20` (`ControlFlowMismatch`), `certc_unpack_eta2_strict` (`TypeOrSignednessMismatch`), and `certc_unpack_hint_strict` / `main` (`UnresolvedExtern`).

### Pillar 6: Master Aggregation & Checksum Pinning

Executed via [run_all_offline.sh](./scripts/run_all_offline.sh): aggregates all 5 pillar reports into [mldsa87_case_study_report.json](./reports/mldsa87_case_study_report.json) and pins/verifies every tracked source, doc, test, script, and report artifact (including `wp_upstream_cross_replay_report.json` after Step 2) in [SHA256SUMS.json](./reports/SHA256SUMS.json).

---

## Offline Reproduction Commands

All Docker certification runs use `--network=none` + `docker cp` (never `-v` bind mounts on OneDrive).

### 1. Full 6-Pillar Offline Certification (`framac-certc:local`)

```powershell
$cid = docker create --network=none framac-certc:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/mldsa87 /tmp/work/mldsa87-case-study && cp -r /tmp/sha3kdf /tmp/work/sha3-kdf-case-study && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && cp -r /tmp/bridge /tmp/work/cil-clight-bridge && chmod -R u+w /tmp/work && timeout -k 10 2400 bash /tmp/work/mldsa87-case-study/scripts/run_all_offline.sh'
docker cp mldsa87-case-study "${cid}:/tmp/mldsa87"
docker cp sha3-kdf-case-study "${cid}:/tmp/sha3kdf"
docker cp ..\Frama-C-Verification\wp-why3-proofcheck\mlw_sync "${cid}:/tmp/wp_mlw"
docker cp ..\Frama-C-Verification\cil-clight-bridge "${cid}:/tmp/bridge"
docker start -a $cid
docker cp "${cid}:/tmp/work/mldsa87-case-study/reports" mldsa87-case-study/
docker rm -f $cid
```

### 2. Upstream Frama-C WP Cross-Replay (`framac-dropin-src:local`)

```powershell
$cid = docker create --network=none framac-dropin-src:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/mldsa87 /tmp/work/mldsa87-case-study && cp -r /tmp/sha3kdf /tmp/work/sha3-kdf-case-study && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && chmod -R u+w /tmp/work && FRAMA_C_BIN=frama-c timeout -k 10 1800 bash /tmp/work/mldsa87-case-study/scripts/run_wp_replay.sh /tmp/work/wp_upstream_cross_replay_report.json'
docker cp mldsa87-case-study "${cid}:/tmp/mldsa87"
docker cp sha3-kdf-case-study "${cid}:/tmp/sha3kdf"
docker cp ..\Frama-C-Verification\wp-why3-proofcheck\mlw_sync "${cid}:/tmp/wp_mlw"
docker start -a $cid
docker cp "${cid}:/tmp/work/wp_upstream_cross_replay_report.json" mldsa87-case-study/reports/
docker rm -f $cid
```

### 3. Re-Pin `SHA256SUMS.json` & Run Host Verification, Lint, and Type Gates

```powershell
$env:PYTHONIOENCODING="utf-8"
python mldsa87-case-study/scripts/check_spec_sync.py --write-sums
python mldsa87-case-study/scripts/check_spec_sync.py --verify-sums
python -m pytest mldsa87-case-study/tests -v
python -m ruff check mldsa87-case-study
python -m ruff format --check mldsa87-case-study
python -m mypy mldsa87-case-study/scripts mldsa87-case-study/tests
```
