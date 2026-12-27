# Upstream ANSSI `x509-parser` Frama-C 35.0 Hardening Diff Audit

This document categorizes every hardening change applied to the upstream ANSSI
`x509-parser` C99 codebase (pinned at commit
`6f3bae3c52989180df6af46da1acb0329315b82a`, see
[`./ANSSI_X509_MANIFEST.json`](./ANSSI_X509_MANIFEST.json) and
[`./LICENSE`](./LICENSE)) and documents the verified 6th WP translation unit
([`../c/x509-pki-bridge.h`](../c/x509-pki-bridge.h) /
[`../c/x509-pki-bridge.c`](../c/x509-pki-bridge.c)) added to compose the parser
with our verified NIST P-384 ECDSA and FIPS 180-4 SHA-384 C99 libraries. Together,
these changes achieve full, isolated Frama-C `35.0` WP + RTE certification across
all 6 translation units (`236 / 236` active non-ghost C functions) with zero
`WP_UNSOUND` diagnostics, zero Z3 goals, dual `-wp-smoke-tests` vacuity/dead-code
auditing, 15/15 non-RTE adversarial mutant rejection, full CompCert `3.18`
3-architecture compatibility, and 100% functional parity on all 33 curated
vectors.

## 1. Preserved Upstream Invariants & ABI Layout Change Notice

- All 5 public/configuration header files remain **byte-for-byte identical** to
  upstream `6f3bae3c52989180df6af46da1acb0329315b82a`:
  [`../c/x509-config.h`](../c/x509-config.h) (all 20 `TEMPORARY_LAXIST_*`
  defaults preserved verbatim), [`../c/x509-utils.h`](../c/x509-utils.h),
  [`../c/x509-crl-parser.h`](../c/x509-crl-parser.h),
  [`../c/x509-cert-parser.h`](../c/x509-cert-parser.h), and
  [`../c/x509-parser.h`](../c/x509-parser.h).
- [`./LICENSE`](./LICENSE) remains byte-for-byte identical to upstream.
- Every public function signature, enum constant value (23 locked enums), DER
  OID byte sequence (7 locked OIDs), and `cert_parsing_ctx` / `crl_parsing_ctx`
  member name is preserved verbatim (**source-level API compatibility**).
- **Important Binary ABI Layout Change (`union` -> `struct`)**: In
  [`../c/x509-common.h`](../c/x509-common.h), `spki_params` and `sig_params`
  were converted from C `union`s to C `struct`s with identical member names so
  Frama-C 35.0 WP's Typed memory model can prove all 6 translation units soundly
  with zero `[wp:unsupported:union]` caveats. This changes `sizeof` and member
  offsets inside both `cert_parsing_ctx` and `crl_parsing_ctx` (see
  Section 4.1.1 below). Callers are source-compatible without code edits, but
  **must compile against the hardened `c/x509-common.h` header rather than
  linking against object files compiled with upstream `x509-common.h`**.
- Multi-TU KAT harness parity
  ([`../c/anssi_x509_kat_harness.c`](../c/anssi_x509_kat_harness.c), 12 C TUs,
  33/33 vectors + verified P-384/SHA-384 PKI bridge checks) produces the
  identical transcript digest
  `KAT_SUMMARY_DIGEST=34c3b67a3edad0d26332a75608f9fc3c329e8375c894ab5e767e8d6daec88570`
  under `gcc -std=c99 -O0/-O2`, `clang -std=c99 -O0/-O2`, and CompCert `3.18`
  `ccomp` / `ccomp-aarch64` / `ccomp-riscv64` (`-fstruct-passing -O2`).

## 2. File-by-File Size Summary

### 2.1 Upstream ANSSI Files (11 Files: 5 Verbatim, 6 Hardened)

| File | Upstream LOC | Hardened LOC | Delta | Status |
|---|---:|---:|---:|---|
| [`../c/x509-config.h`](../c/x509-config.h) | 189 | 189 | 0 | Verbatim upstream |
| [`../c/x509-utils.h`](../c/x509-utils.h) | 56 | 56 | 0 | Verbatim upstream |
| [`../c/x509-crl-parser.h`](../c/x509-crl-parser.h) | 86 | 86 | 0 | Verbatim upstream |
| [`../c/x509-cert-parser.h`](../c/x509-cert-parser.h) | 127 | 127 | 0 | Verbatim upstream |
| [`../c/x509-parser.h`](../c/x509-parser.h) | 43 | 43 | 0 | Verbatim upstream |
| [`../c/x509-utils.c`](../c/x509-utils.c) | 48 | 47 | -1 | Hardened |
| [`../c/x509-common.h`](../c/x509-common.h) | 651 | 658 | +7 | Hardened |
| [`../c/x509-common.c`](../c/x509-common.c) | 7,425 | 8,162 | +737 | Hardened |
| [`../c/x509-crl-parser.c`](../c/x509-crl-parser.c) | 3,513 | 4,073 | +560 | Hardened |
| [`../c/x509-cert-parser.c`](../c/x509-cert-parser.c) | 7,248 | 8,230 | +982 | Hardened |
| [`../c/x509-parser.c`](../c/x509-parser.c) | 567 | 593 | +26 | Hardened |
| **Total (11 upstream files)** | **19,953** | **22,264** | **+2,311** | **6 hardened, 5 verbatim** |

### 2.2 Added Verified 6th WP Translation Unit (PKI Cryptographic Bridge)

| File | LOC | Role |
|---|---:|---|
| [`../c/x509-pki-bridge.h`](../c/x509-pki-bridge.h) | 209 | Closed zero-axiom ACSL specification & public API (6 public functions) |
| [`../c/x509-pki-bridge.c`](../c/x509-pki-bridge.c) | 424 | Verified ISO C99 bridge (6 public + 4 static helpers) composing ANSSI parser outputs with verified P-384 ECDSA and SHA-384 |

## 3. Before / After Frama-C 35.0 Diagnostic Audit

Measured across all 6 verified translation units (`5` hardened ANSSI TUs +
`x509-pki-bridge.c`) passed together to `frama-c-verified`
(`35.0~~dev (Bromine)`) with `-wp -wp-rte -wp-no-init-const`, 12/12 canonical
Rocq-proved `.mlw` theories overlaid into `-wp-share`, `-wp-cache none`, and
`-wp-prover alt-ergo,cvc5` (zero Z3 goals), with a broadened fail-closed
`WP_UNSOUND` diagnostic gate matching any `unsupported:` alongside
`Memory model hypotheses`, `pedantic-assigns`, `might be unsound`, and
`not yet supported`:

| Diagnostic Category | Upstream Baseline (`6f3bae3c`, 5 TUs) | Hardened (`frama-c-verified` & upstream `frama-c`, 6 TUs) | Root Cause & Resolution |
|---|---:|---:|---|
| `[wp:unsupported:union]` (`might be unsound`) | 300 | **0** | Converted `spki_params` and `sig_params` in [`../c/x509-common.h`](../c/x509-common.h) from `union` to `struct` with identical field names (see Section 4.1.1 for ABI impact). |
| `Memory model hypotheses for function` | 23 | **0** | Added `const * const` to static OID/algorithm tables, inlined `MAX_DER_OID_LEN` DER OID arrays, switched lookup accessors to `switch`-based dispatch, and removed unused pointer-array `\from` terms. |
| `[wp:pedantic-assigns]` | 24 | **0** | Added explicit `\from` dependencies on all `assigns` clauses returning derived values or pointers. |
| `\valid_function not yet implemented` | 7 | **0** | Guarded Eva-only `\valid_function(...)` annotations behind `#ifdef X509_EVA_PASS` while retaining WP `/*@ calls ...; */` and defensive handler-whitelist helpers. |
| Eva dummy `main` `incompatible-types-call` | 70 | **0** | Guarded upstream Eva harness `rand_buf_or_null` and `main` in [`../c/x509-parser.c`](../c/x509-parser.c) behind `#if defined(__FRAMAC__) && defined(X509_EVA_PASS)`. |
| Any `[wp:unsupported:*]` / `annot:missing-spec` / `Missing RTE guards` / `interpreted as reads nothing` | 0 | **0** | All 6 C TUs verified together (`236 / 236` active non-ghost functions with WP goals) with full `-wp-rte` and zero missing contracts. |
| **Total `WP_UNSOUND` diagnostics** | **424** | **0** | **100% eliminated** |

## 4. Categorized Hardening Diffs

### 4.1 Elimination of Frama-C 18 Caveats (Unions, Eva Chaining, Termination)

#### 4.1.1 Union-to-Struct Conversion & Binary ABI Layout Impact ([`../c/x509-common.h`](../c/x509-common.h))

- **Change**: Converted `typedef union { ... } spki_params;` (14 algorithm
  parameter structs) and `typedef union { ... } sig_params;` (15 signature
  parameter structs) in [`../c/x509-common.h`](../c/x509-common.h) to
  `typedef struct { ... } spki_params;` and
  `typedef struct { ... } sig_params;`, preserving every nested struct type and
  field name verbatim.
- **Verification Rationale**: Frama-C 35.0 WP's Typed memory model does not
  soundly model C `union` type-punning or overlapping fields and emits
  `[wp:unsupported:union]` ("might be unsound") warnings on every union access.
  Converting both types to `struct` eliminated all 300 `[wp:unsupported:union]`
  warnings (116 in `x509-common.c`, 2 in `x509-crl-parser.c`, 182 in
  `x509-cert-parser.c`) without switching to an unverified byte-level memory
  model.
- **Upstream Bug Exposed**: Separating overlapping union members immediately
  exposed and fixed an upstream assertion typo in
  `parse_x509_subjectPublicKeyInfo`
  ([`../c/x509-cert-parser.c`](../c/x509-cert-parser.c)): upstream checked
  `alg->parse_pubkey == parse_pubkey_ec ==> ctx->spki_alg_params.bign.curve_order_bit_len <= 571`
  instead of `parse_pubkey_bign` (masked upstream because `.bign` and
  `.ecpubkey` overlapped in the union).
- **Exact ABI Layout Delta (LP64 / ILP32 with 4-byte `enum`, `int`, `u32`)**:
  - `spki_params`: grows from `32` bytes (`union`, size of largest member
    `spki_dsa_params`) to `280` bytes (`struct`, sum of all 14 4-byte-aligned
    member structs) -- a **`+248`-byte** increase.
  - `sig_params`: grows from `20` bytes (`union`, size of largest member
    `sig_rsa_ssa_pss_params` including 2-byte tail padding) to `204` bytes
    (`struct`, sum of all 15 4-byte-aligned member structs) -- a **`+184`-byte**
    increase.
  - `cert_parsing_ctx` ([`../c/x509-cert-parser.h`](../c/x509-cert-parser.h)):
    embeds both `spki_alg_params` and `sig_alg_params`, growing by **`+432`
    bytes** (`+248` + `+184`, with zero additional alignment padding since both
    deltas are multiples of 8). Every member following `spki_alg_params`
    (extension flags/slices, `sig_alg_*`, `sig_alg_params`, `sig_start`,
    `sig_len`) has a shifted offset.
  - `crl_parsing_ctx` ([`../c/x509-crl-parser.h`](../c/x509-crl-parser.h)):
    embeds `sig_alg_params`, growing by **`+184` bytes** and shifting the
    offsets of trailing `sig_start` and `sig_len`.
- **Caller Compatibility Requirement**: Source code written against upstream
  `x509-cert-parser.h` / `x509-crl-parser.h` / `x509-parser.h` compiles without
  modification, because every public function signature and struct member name
  is unchanged. However, this is an **intentional binary ABI break**: all
  callers and libraries passing `cert_parsing_ctx *` or `crl_parsing_ctx *`
  **must be compiled against the hardened [`../c/x509-common.h`](../c/x509-common.h)**
  rather than mixing upstream-compiled and hardened-compiled object files.

#### 4.1.2 Strict Eva / WP Isolation (`#ifdef X509_EVA_PASS`)

- Guarded all ~114 Eva-only `\initialized(...)` assertions (7 blocks in
  `x509-common.c`, 41 blocks in `x509-crl-parser.c`, 66 blocks in
  `x509-cert-parser.c`) and all 7 `\valid_function(...)` annotations behind
  `#ifdef X509_EVA_PASS` without deleting them.
- Guarded upstream's synthetic Eva harness (`rand_buf_or_null` and `main`) in
  [`../c/x509-parser.c`](../c/x509-parser.c) behind
  `#if defined(__FRAMAC__) && defined(X509_EVA_PASS)`.
- An optional isolated Eva typecheck (`frama-c-verified -cpp-extra-args="-DX509_EVA_PASS" -typecheck ...`)
  remains available without ever chaining `-eva` into `-wp`.

#### 4.1.3 Total Termination & Non-Exit

- Added `terminates \true; exits \false;` to all verified library functions
  across all 6 C translation units (`x509-utils.c`, `x509-common.c`,
  `x509-crl-parser.c`, `x509-cert-parser.c`, `x509-parser.c`,
  `x509-pki-bridge.c`), discharging every loop variant and function termination
  obligation in WP (`53` `Terminating` goals).

#### 4.1.4 Const Table Hardening & `-wp-no-init-const` Compatibility

- Defined `MAX_DER_OID_LEN 16U`, `NUM_KNOWN_SIG_ALGS 59U`,
  `NUM_KNOWN_CURVES 44U`, `NUM_KNOWN_HASHES 34U` in
  [`../c/x509-common.h`](../c/x509-common.h) and `NUM_KNOWN_PUBKEY_ALGS 18U`,
  `NUM_KNOWN_GOST94_PARAMS 8U` in [`../c/x509-cert-parser.c`](../c/x509-cert-parser.c).
- Tightened pointer tables (`known_sig_algs`, `known_curves`, `known_hashes`,
  `known_pubkey_algs`, `known_gost_94_params`) to `const * const`, inlined
  `const u8 ...[MAX_DER_OID_LEN]` inside table structs (marking static OID
  arrays `ATTRIBUTE_UNUSED` for zero Clang `-Wunneeded-internal-declaration`
  warnings), and introduced `switch`-based table accessors (`get_known_*`)
  plus small pure handler-whitelist helpers (`is_valid_crl_ext_handler`,
  `is_valid_cert_ext_handler`, `is_valid_pubkey_alg_handlers`,
  `check_pubkey_alg_post`, `is_valid_sig_alg_parse_sig`,
  `is_valid_sig_alg_for_id`).
- Replaced `null_encoded_val` global lookup in `parse_null`
  ([`../c/x509-common.c`](../c/x509-common.c)) with direct byte checks
  `buf[0] != 0x05 || buf[1] != 0x00`.
- This enables sound `-wp-no-init-const` verification (strictly weaker
  hypotheses than `-wp-init-const`, avoiding Qed stalls across ~1,150 static
  const OID initializers) while keeping every indirect function call target
  and bounds invariant proved with zero `WP_UNSOUND` warnings.

### 4.2 Defensive `NULL` Guards, Contract Hygiene & Upstream Bug Fixes

Added missing defensive `NULL` guards, eliminated every unguarded `requires`
pointer dereference and vacuous `NULL` contract contradiction across all
annotated ANSSI functions, and fixed two genuine upstream logic/parsing bugs:

- **Guarded `requires` Dereferences (0 unguarded derefs)**:
  Guarded `ctx->` dereferences in `requires` clauses with `(ctx != NULL) ==>`
  in `parse_pubkey_ec`, `parse_pubkey_bign`, `parse_x509_signatureAlgorithm`,
  `parse_x509_signatureValue` ([`../c/x509-cert-parser.c`](../c/x509-cert-parser.c))
  and `parse_x509_crl_signatureAlgorithm`, `parse_x509_crl_signatureValue`
  ([`../c/x509-crl-parser.c`](../c/x509-crl-parser.c)), plus
  `(parsed_oid_list != NULL) ==>` in `parse_x509_cert_Extension`.
- **8 Vacuous `NULL` Contract Fixes & Missing `ctx == NULL` Guard in `x509-crl-parser.c`**:
  Resolved all 8 contradictory `requires \valid(p)` + `ensures (p == \null) ==> \result < 0`
  pairs in `parse_crl_ext_AKI`, `parse_crl_ext_CRLnum` (which also lacked a
  runtime `|| (ctx == NULL)` check in its C body, now added),
  `parse_crl_ext_FreshestCRL`, `parse_crl_ext_AIA`, `parse_x509_crl_Version`,
  `parse_x509_crl_revokedCertificates`, `parse_x509_TBSCertList`, and
  `parse_x509_crl_signatureValue`.
- **Upstream Explicit-`FALSE` `critical` Bug Fix (`parse_x509_cert_Extension`)**:
  In [`../c/x509-cert-parser.c`](../c/x509-cert-parser.c), fixed the
  `TEMPORARY_LAXIST_EXTENSION_CRITICAL_FLAG_BOOLEAN_EXPLICIT_FALSE` branch to
  assign `critical = (buf[2] == 0) ? 0 : 1;` instead of unconditionally marking
  an explicitly encoded `FALSE` (`01 01 00`) extension as `critical = 1`.
- **Upstream CRL Timestamp Population (`parse_x509_crl_updates` / `parse_x509_TBSCertList`)**:
  In [`../c/x509-crl-parser.c`](../c/x509-crl-parser.c), updated
  `parse_x509_crl_updates` to export `u64 *this_update_out, u64 *next_update_out`
  with `*this_update_out < *next_update_out` and populated `ctx->this_update`
  and `ctx->next_update` in `parse_x509_TBSCertList` (previously left zeroed
  upstream despite the fields existing in `crl_parsing_ctx`).
- **Additional Defensive `NULL` Guards**:
  - [`../c/x509-common.c`](../c/x509-common.c): `get_length` (`adv_len`, `eaten`),
    `parse_id_len` (`parsed`, `content_len`), `_extract_complex_tag`,
    `get_identifier`, `parse_explicit_id_len`, `_parse_arc`, `parse_OID`,
    `_parse_integer`, `parse_boolean`, `parse_UTCTime`, `parse_generalizedTime`,
    `parse_GeneralName`, `parse_GeneralNames`, `parse_Time` (fixing an upstream
    `NULL` dereference at `out: if (ret && eaten != NULL) *eaten = 0;`),
    `parse_DistributionPoint`, `parse_AccessDescription`,
    `parse_AttributeTypeAndValue`, `parse_RelativeDistinguishedName`,
    `parse_x509_Name`, `parse_DisplayText`, `sig_gost_extract_r_s`,
    `parse_sig_monkey`, plus `requires (params != NULL) ==> \valid(params);`
    on `parse_sig_ed448` / `parse_sig_ed25519`.
  - [`../c/x509-crl-parser.c`](../c/x509-crl-parser.c):
    `parse_crl_ext_DeltaCRL_indicator` (`ctx == NULL`),
    `parse_x509_crl_entry_Extension` and `parse_x509_crl_Extension`
    (`parsed_oid_list == NULL`, plus corrected array `\valid` / `\separated`
    bounds), `parse_x509_crl_revokedCertificates` (`\separated`),
    `parse_x509_TBSCertList` (`sig_alg == NULL`),
    `parse_crl_ext_szOID_CRL_SELF_CDP` (`ensures \result <= 0;`).
  - [`../c/x509-cert-parser.c`](../c/x509-cert-parser.c):
    `parse_pubkey_{ed25519,x25519,ed448,x448,gostr3410_2001,gostr3410_2012_256,gostr3410_2012_512}`
    (`ctx == NULL`), `parse_CPSuri`, `parse_NoticeReference`, `parse_UserNotice`,
    `parse_policyQualifierInfo`, `parse_PolicyInformation`, `parse_x509_Validity`,
    `parse_x509_subjectPublicKeyInfo`, `parse_x509_tbsCert_sig_AlgorithmIdentifier`,
    `parse_x509_pubkey_AlgorithmIdentifier`, `parse_x509_cert_Extension`
    (`parsed_oid_list == NULL`), `parse_x509_tbsCertificate` (`sig_alg == NULL`),
    `parse_x509_signatureValue` (`ctx == NULL`).
  - [`../c/x509-parser.c`](../c/x509-parser.c): `parse_x509_cert_relaxed` and
    `parse_x509_crl_relaxed` (`ctx == NULL || buf == NULL || len == 0 || eaten == NULL`).

### 4.3 Proof-Obligation Refactorings (Zero Runtime Behavior Change)

To keep Qed and SMT solving fast and deterministic across all `15,452` JSON
goals (`15,558` total log goals) in all 6 TUs:

- Replaced shift-based integer accumulation in `get_length`, `_extract_complex_tag`,
  and `_parse_arc` ([`../c/x509-common.c`](../c/x509-common.c)) with exact
  equivalent linear multiplication (`* 256U`, `* 65536U`, `* 16777216U`, `* 128U`)
  and case-split loop invariants.
- Split multi-conjunct digit assertions in `parse_UTCTime` and
  `parse_generalizedTime` into single-byte assertions.
- Added pointer-base invariants (`buf == cert + off` or
  `\base_addr(buf) == \base_addr(...)`) on `while (remain)` loops across
  `x509-common.c`, `x509-crl-parser.c`, and `x509-cert-parser.c` so WP tracks
  buffer separation from local out-parameters.
- Factored large monolithic blocks into small verified `static` helpers with
  identical semantics and zero public API change:
  - `_parse_rsassa_pss_mgf` in [`../c/x509-common.c`](../c/x509-common.c)
  - `parse_x509_crl_updates`, `finalize_tbs_crl_ctx`, and
    `is_valid_sig_alg_for_id` in [`../c/x509-crl-parser.c`](../c/x509-crl-parser.c)
  - `check_tbs_cert_consistency`, `finalize_tbs_cert_ctx`, and
    `is_valid_sig_alg_for_id` in [`../c/x509-cert-parser.c`](../c/x509-cert-parser.c)
- Tightened `assigns` / frame `ensures` on `parse_pubkey_dsa`,
  `parse_x509_signatureValue`, `parse_x509_crl_signatureValue`,
  `parse_x509_subjectPublicKeyInfo`, `parse_x509_cert_Extensions`, and CRL
  extension/revoked-certificate helpers so `ctx->tbs_sig_alg_start`,
  `ctx->tbs_sig_alg_len`, validity timestamps, and ECDSA `r_raw`/`s_raw`
  bounds are preserved cleanly across parsing stages.

### 4.4 Strengthened Closed Zero-Axiom Functional Postconditions

All contracts across all 6 TUs are strictly closed first-order ACSL (zero
`axiom`, zero `axiomatic`, zero `admit`, zero `lemma`, zero `{ .f = v }` struct
literals):

- `bufs_differ` ([`../c/x509-utils.c`](../c/x509-utils.c)): biconditional byte
  equality `(\result == 0) <==> (\forall integer i; 0 <= i < n ==> b1[i] == b2[i])`
  and `(\result == 1) <==> (\exists integer i; 0 <= i < n && b1[i] != b2[i])`.
- `get_length` ([`../c/x509-common.c`](../c/x509-common.c)): rejects indefinite
  length (`buf[0] != 0x80`), enforces exact canonical minimal DER encoding for
  short form (`buf[0] < 0x80`) and 1..4-byte long forms (`buf[0] == 0x81..0x84`),
  and enforces `*eaten + *adv_len <= len`.
- `parse_id_len` ([`../c/x509-common.c`](../c/x509-common.c)): enforces tag
  class (`((buf[0] >> 6) & 0x03) == exp_class`), short tag number
  (`exp_type <= 30 ==> (buf[0] & 0x1f) == exp_type`), non-indefinite/bounded
  length (`buf[1] != 0x80 && buf[1] <= 0x84`), and exact linear TLV length
  equations.
- `parse_boolean` ([`../c/x509-common.c`](../c/x509-common.c)): enforces exact
  canonical 3-byte DER BOOLEAN (`*eaten == 3 && len >= 3 && buf[0] == ASN1_TYPE_BOOLEAN && buf[1] == 0x01 && (buf[2] == 0x00 || buf[2] == 0xff)`),
  plus `eaten == \null` and `len < 3` rejection.
- `_parse_integer` / `parse_integer` / `parse_non_negative_integer`
  ([`../c/x509-common.c`](../c/x509-common.c)): enforces `*data_len >= 1`,
  canonical DER integer minimality (rejects leading `0x00 0x00..0x7f` and
  `0xff 0x80..0xff` when `*data_len > 1`), and non-negativity when requested.
- `find_curve_by_oid`, `sig_dsa_based_extract_r_s`, and `parse_sig_ecdsa`
  ([`../c/x509-common.c`](../c/x509-common.c)): enforce
  `CURVE_SECP384R1 ==> crv_order_bit_len == 384`, `*r_len >= 1 && *s_len >= 1`,
  and ECDSA `r_raw`/`s_raw` slice bounds `<= off + len`.
- `parse_x509_cert_Version`, `parse_x509_Validity`, `parse_pubkey_ec`,
  `parse_x509_tbsCertificate`, `parse_x509_signatureAlgorithm`, and
  `parse_x509_cert` ([`../c/x509-cert-parser.c`](../c/x509-cert-parser.c)):
  enforce `ctx->version == 2` (v3), strict validity ordering
  `ctx->not_before < ctx->not_after`, `tbs_sig_alg` slice containment inside
  `tbs`, exact full-buffer consumption (`ctx->sig_start + ctx->sig_len == len`),
  outer TLV wire-length equations (`cert[1] != 0x80 && cert[1] <= 0x84`),
  byte-for-byte equality between `tbsCertificate.signature` and outer
  `signatureAlgorithm`, and ECDSA `r_raw`/`s_raw` bounds `<= len`.
- `parse_x509_crl_updates`, `parse_x509_TBSCertList`,
  `parse_x509_crl_signatureAlgorithm`, and `parse_x509_crl`
  ([`../c/x509-crl-parser.c`](../c/x509-crl-parser.c)): enforce strict CRL
  update ordering (`ctx->this_update < ctx->next_update`), `tbs_sig_alg` slice
  containment inside `tbs`, exact full-buffer consumption
  (`ctx->sig_start + ctx->sig_len == len`), outer TLV wire-length equations
  (`crl[1] != 0x80 && crl[1] <= 0x84`), byte-for-byte equality between
  `tbsCertList.signature` and outer `signatureAlgorithm`, and ECDSA
  `r_raw`/`s_raw` bounds `<= len`.
- `parse_x509_cert_relaxed` / `parse_x509_crl_relaxed`
  ([`../c/x509-parser.c`](../c/x509-parser.c)): enforce `0 < *eaten <= len`,
  `ctx->sig_start + ctx->sig_len == *eaten`, exact outer DER TLV length
  equations for `*eaten`, `buf[1] != 0x80 && buf[1] <= 0x84`, `version == 2 && not_before < not_after`
  (cert), and `this_update < next_update` (CRL).
- `x509_p384_*` PKI bridge ([`../c/x509-pki-bridge.h`](../c/x509-pki-bridge.h)
  / [`../c/x509-pki-bridge.c`](../c/x509-pki-bridge.c)): 6 public + 4 static
  verified functions linking parsed ANSSI contexts directly to
  `fe_valid`/`fe_val`, `sc_valid`/`sc_val`, `pt_valid`, `EC_IsPointAffine`, and
  `ECDSA_Verify` from [`../../p384-case-study/c/p384_ecdsa_spec.h`](../../p384-case-study/c/p384_ecdsa_spec.h)
  and [`../../sha3-kdf-case-study/c/sha384_spec.h`](../../sha3-kdf-case-study/c/sha384_spec.h).

## 5. Verification Summary & 15-Mutant Sensitivity Matrix

### 5.1 Reproducible 6-TU WP Command (`framac-certc:local`, offline)

```bash
frama-c-verified \
  -cpp-extra-args="-I${P384_C_DIR} -I${SHA3_C_DIR}" \
  -wp -wp-rte -wp-no-init-const -wp-share "${WP_SHARE}" \
  -wp-par 8 -wp-prover alt-ergo,cvc5 -wp-timeout 10 -wp-cache none \
  -wp-report-json /tmp/work/full_wp.json \
  x509-utils.c x509-common.c x509-crl-parser.c x509-cert-parser.c x509-parser.c x509-pki-bridge.c
```

- **Main 6-TU WP + RTE Proof** (see [`../reports/wp_replay_report.json`](../reports/wp_replay_report.json)):
  `15,452 / 15,452` JSON goals proved (`Qed=12,100`, `Alt-Ergo 2.6.4=2,571`,
  `CVC5 1.1.2=781`, `0` Z3 `4.13.3` goals) plus `53` `Terminating` + `53`
  `Unreachable` = `15,558 / 15,558` exact log goals (`exact_goal_accounting_ok: true`),
  covering `236 / 236` active non-ghost C functions across all 6 translation
  units (`all_non_ghost_functions_have_goals: true`, `missing_function_goals: []`)
  with `0` `WP_UNSOUND` diagnostics. Identical goal counts and zero `WP_UNSOUND`
  diagnostics are cross-replayed on upstream Frama-C 35.0 (`FRAMA_C_BIN=frama-c`
  in `framac-dropin-src:local`).
- **Dual Isolated Smoke-Test Passes (`-wp-smoke-tests -wp-smoke-timeout 5`, `alt-ergo,cvc5`, `992 / 992` combined passed, `0` failed/doomed)**:
  - **Pass (a) Full-Codebase Vacuity (`-wp-smoke-tests -wp-no-smoke-dead-code`)**:
    `832 / 832` smoke goals passed across all 6 TUs (`228` functions emitting
    `default_requires` / `dead_call` / `dead_loop` vacuity checks across the
    `236`-function codebase; zero vacuous contracts or unreachable call sites).
    (Running `dead_code` globally across internal ANSSI helpers flags four
    upstream defensive-in-depth redundant checks such as `case 0:` after
    `if (b0 == 0x80)` in `get_length` and `if (adv_len > len)` after
    `get_length` in `parse_id_len`; Pass (b) enables full `dead_code` checking
    on every public API entry point.)
  - **Pass (b) Public API Full Smoke Pass (including `dead_code`)**:
    `160 / 160` smoke goals passed across all `15` public API entry points
    (`9` ANSSI parser entry points: `bufs_differ`, `parse_boolean`, `parse_null`,
    `parse_integer`, `parse_non_negative_integer`, `parse_x509_cert`,
    `parse_x509_crl`, `parse_x509_cert_relaxed`, `parse_x509_crl_relaxed`; plus
    `6` PKI bridge entry points: `x509_p384_parse_canonical_fe`,
    `x509_p384_parse_der_int_to_sc`, `x509_p384_extract_spki_point`,
    `x509_p384_verify_tbs_sig`, `x509_p384_verify_cert_sig`,
    `x509_p384_verify_crl_sig`).

### 5.2 Semantic Mutant WP Contract-Kill Verification (15/15 Killed)

After verifying `13 / 13` passing unmutated WP baselines under `alt-ergo,cvc5`
(`-wp-timeout 15`), every single-defect semantic mutant below was verified in
an isolated container copy to fail at least one **non-RTE** WP functional
contract/specification goal on its target function **and** fail at runtime in
the compiled 12-TU KAT harness (`15 / 15` non-RTE WP killed, `15 / 15` KAT
killed; see [`../reports/mutants_report.json`](../reports/mutants_report.json)):

| # | Mutant ID | File & Line | Target Function | Failed Non-RTE WP Goal(s) |
|---:|---|---|---|---|
| 1 | `mut_bufs_differ_skip_last` | [`../c/x509-utils.c`](../c/x509-utils.c) L39 | `bufs_differ` | `typed_bufs_differ_ensures_2`, `typed_bufs_differ_ensures_3` (2 ensures) |
| 2 | `mut_get_length_allow_indefinite` | [`../c/x509-common.c`](../c/x509-common.c) L747 | `get_length` | `typed_get_length_ensures_5_part1`, `typed_get_length_ensures_11_part1` (2 ensures) |
| 3 | `mut_get_length_allow_nonminimal_1b` | [`../c/x509-common.c`](../c/x509-common.c) L786 | `get_length` | `typed_get_length_assert_6` (1 assert) |
| 4 | `mut_get_length_allow_overflow` | [`../c/x509-common.c`](../c/x509-common.c) L853 | `get_length` | `typed_get_length_assert_12_part1..4` (4 asserts) |
| 5 | `mut_parse_id_len_skip_tag` | [`../c/x509-common.c`](../c/x509-common.c) L943 | `parse_id_len` | `typed_parse_id_len_ensures_6..10` (+3 more, 8 ensures) |
| 6 | `mut_parse_integer_nonminimal` | [`../c/x509-common.c`](../c/x509-common.c) L1385 | `_parse_integer` | `typed_parse_integer_ensures_4` (1 ensures) |
| 7 | `mut_cert_skip_trailing_check` | [`../c/x509-cert-parser.c`](../c/x509-cert-parser.c) L8144 | `parse_x509_cert` | `typed_parse_x509_cert_ensures_13`, `ensures_18..21` (+1 more, 6 ensures) |
| 8 | `mut_cert_skip_sig_alg_match` | [`../c/x509-cert-parser.c`](../c/x509-cert-parser.c) L7913 | `parse_x509_signatureAlgorithm` | `typed_parse_x509_signatureAlgorithm_assert` (1 assert) |
| 9 | `mut_crl_skip_trailing_check` | [`../c/x509-crl-parser.c`](../c/x509-crl-parser.c) L3983 | `parse_x509_crl` | `typed_parse_x509_crl_assert_3` (1 assert) |
| 10 | `mut_relaxed_bad_eaten` | [`../c/x509-parser.c`](../c/x509-parser.c) L66 | `parse_x509_cert_relaxed` | `typed_parse_x509_cert_relaxed_ensures_9..13` (+1 more, 6 ensures) |
| 11 | `mut_parse_boolean_allow_0x01` | [`../c/x509-common.c`](../c/x509-common.c) L1527 | `parse_boolean` | `typed_parse_boolean_ensures_3_part2` (1 ensures) |
| 12 | `mut_cert_allow_v2_version` | [`../c/x509-cert-parser.c`](../c/x509-cert-parser.c) L7666 | `parse_x509_tbsCertificate` | `typed_parse_x509_tbsCertificate_ensures_12` (1 ensures) |
| 13 | `mut_cert_skip_validity_order` | [`../c/x509-cert-parser.c`](../c/x509-cert-parser.c) L3737 | `parse_x509_Validity` | `typed_parse_x509_Validity_ensures_3` (1 ensures) |
| 14 | `mut_crl_skip_sig_alg_match` | [`../c/x509-crl-parser.c`](../c/x509-crl-parser.c) L3754 | `parse_x509_crl_signatureAlgorithm` | `typed_parse_x509_crl_signatureAlgorithm_assert` (1 assert) |
| 15 | `mut_pki_bridge_skip_on_curve` | [`../c/x509-pki-bridge.c`](../c/x509-pki-bridge.c) L294 | `x509_p384_extract_spki_point` | `typed_x509_p384_extract_spki_point_ensures_14` (1 ensures) |
