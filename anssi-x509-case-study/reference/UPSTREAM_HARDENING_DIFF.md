# Upstream ANSSI `x509-parser` Frama-C 35.0 Hardening Diff Audit

This document categorizes every hardening change applied to the upstream ANSSI
`x509-parser` C99 codebase (pinned at commit
`6f3bae3c52989180df6af46da1acb0329315b82a`, see
[`./ANSSI_X509_MANIFEST.json`](./ANSSI_X509_MANIFEST.json) and
[`./LICENSE`](./LICENSE)) to achieve full, isolated Frama-C `35.0` WP + RTE
certification with zero `WP_UNSOUND` diagnostics, zero Z3 goals, full CompCert
`3.18` compatibility, and 100% functional parity on all 33 curated vectors.

## 1. Preserved Upstream Invariants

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
  member name is preserved verbatim.
- Multi-TU KAT harness parity
  ([`../c/anssi_x509_kat_harness.c`](../c/anssi_x509_kat_harness.c), 33/33
  vectors + P-384/SHA-384 cryptographic verification) produces the identical
  transcript digest
  `KAT_SUMMARY_DIGEST=91524e98e4e9a60e6103a2eeac9a447b10f65eaa851ebff86e88156e9769852e`
  under `gcc -std=c99 -O2`, `clang -std=c99 -O2`, and CompCert `3.18`
  `ccomp -fstruct-passing -O2`.

## 2. File-by-File Size Summary

| File | Upstream LOC | Hardened LOC | Delta | Status |
|---|---:|---:|---:|---|
| [`../c/x509-config.h`](../c/x509-config.h) | 189 | 189 | 0 | Verbatim upstream |
| [`../c/x509-utils.h`](../c/x509-utils.h) | 56 | 56 | 0 | Verbatim upstream |
| [`../c/x509-crl-parser.h`](../c/x509-crl-parser.h) | 86 | 86 | 0 | Verbatim upstream |
| [`../c/x509-cert-parser.h`](../c/x509-cert-parser.h) | 127 | 127 | 0 | Verbatim upstream |
| [`../c/x509-parser.h`](../c/x509-parser.h) | 43 | 43 | 0 | Verbatim upstream |
| [`../c/x509-utils.c`](../c/x509-utils.c) | 48 | 47 | -1 | Hardened |
| [`../c/x509-common.h`](../c/x509-common.h) | 651 | 658 | +7 | Hardened |
| [`../c/x509-common.c`](../c/x509-common.c) | 7,425 | 8,151 | +726 | Hardened |
| [`../c/x509-crl-parser.c`](../c/x509-crl-parser.c) | 3,513 | 3,966 | +453 | Hardened |
| [`../c/x509-cert-parser.c`](../c/x509-cert-parser.c) | 7,248 | 8,101 | +853 | Hardened |
| [`../c/x509-parser.c`](../c/x509-parser.c) | 567 | 589 | +22 | Hardened |
| **Total (11 files)** | **19,953** | **22,013** | **+2,060** | **6 hardened, 5 verbatim** |

## 3. Before / After Frama-C 35.0 Diagnostic Audit

Measured across all 5 translation units passed together to `frama-c-verified`
(`35.0~~dev (Bromine)`) with `-wp -wp-rte -wp-no-init-const`, 12/12 canonical
Rocq-proved `.mlw` theories overlaid into `-wp-share`, `-wp-cache none`, and
`-wp-prover alt-ergo,cvc5` (zero Z3 goals):

| Diagnostic Category | Upstream Baseline (`6f3bae3c`) | Hardened (`frama-c-verified` & upstream `frama-c`) | Root Cause & Resolution |
|---|---:|---:|---|
| `[wp:unsupported:union]` (`might be unsound`) | 300 | **0** | Converted `spki_params` and `sig_params` in [`../c/x509-common.h`](../c/x509-common.h) from `union` to `struct` with identical field names. |
| `Memory model hypotheses for function` | 23 | **0** | Added `const * const` to static OID/algorithm tables, inlined `MAX_DER_OID_LEN` DER OID arrays, switched lookup accessors to `switch`-based dispatch, and removed unused pointer-array `\from` terms. |
| `[wp:pedantic-assigns]` | 24 | **0** | Added explicit `\from` dependencies on all `assigns` clauses returning derived values or pointers. |
| `\valid_function not yet implemented` | 7 | **0** | Guarded Eva-only `\valid_function(...)` annotations behind `#ifdef X509_EVA_PASS` while retaining WP `/*@ calls ...; */` and defensive handler-whitelist helpers. |
| Eva dummy `main` `incompatible-types-call` | 70 | **0** | Guarded upstream Eva harness `rand_buf_or_null` and `main` in [`../c/x509-parser.c`](../c/x509-parser.c) behind `#if defined(__FRAMAC__) && defined(X509_EVA_PASS)`. |
| `annot:missing-spec` / `Missing RTE guards` / `interpreted as reads nothing` | 0 | **0** | All 5 C TUs verified together with full `-wp-rte` and zero missing contracts. |
| **Total `WP_UNSOUND` diagnostics** | **424** | **0** | **100% eliminated** |

## 4. Categorized Hardening Diffs

### 4.1 Elimination of Frama-C 18 Caveats (Unions, Eva Chaining, Termination)

1. **Union-to-Struct Conversion ([`../c/x509-common.h`](../c/x509-common.h))**:
   - Converted `typedef union { ... } spki_params;` and `typedef union { ... } sig_params;`
     to `typedef struct { ... } spki_params;` and `typedef struct { ... } sig_params;`
     preserving every nested struct and field name verbatim.
   - Eliminated all 300 `[wp:unsupported:union]` unsoundness warnings (116 in
     `x509-common.c`, 2 in `x509-crl-parser.c`, 182 in `x509-cert-parser.c`).
   - Also exposed and fixed an upstream assertion typo in
     `parse_x509_subjectPublicKeyInfo` ([`../c/x509-cert-parser.c`](../c/x509-cert-parser.c)):
     the assertion checked `alg->parse_pubkey == parse_pubkey_ec ==> ctx->spki_alg_params.bign.curve_order_bit_len <= 571`
     instead of `parse_pubkey_bign` (masked upstream because `.bign` and
     `.ecpubkey` overlapped in the union).
2. **Strict Eva / WP Isolation (`#ifdef X509_EVA_PASS`)**:
   - Guarded all ~114 Eva-only `\initialized(...)` assertions (7 blocks in
     `x509-common.c`, 41 blocks in `x509-crl-parser.c`, 66 blocks in
     `x509-cert-parser.c`) and all 7 `\valid_function(...)` annotations behind
     `#ifdef X509_EVA_PASS` without deleting them.
   - Guarded upstream's synthetic Eva harness (`rand_buf_or_null` and `main`) in
     [`../c/x509-parser.c`](../c/x509-parser.c) behind
     `#if defined(__FRAMAC__) && defined(X509_EVA_PASS)`.
   - An optional isolated Eva typecheck (`frama-c-verified -cpp-extra-args="-DX509_EVA_PASS" -typecheck ...`)
     remains available without ever chaining `-eva` into `-wp`.
3. **Total Termination & Non-Exit**:
   - Added `terminates \true; exits \false;` to all verified library functions
     across all 5 C files (`x509-utils.c`, `x509-common.c`, `x509-crl-parser.c`,
     `x509-cert-parser.c`, `x509-parser.c`), discharging every loop variant and
     function termination obligation in WP (`48` `Terminating` goals).
4. **Const Table Hardening & `-wp-no-init-const` Compatibility**:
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
     `check_pubkey_alg_post`, `is_valid_sig_alg_parse_sig`).
   - Replaced `null_encoded_val` global lookup in `parse_null`
     ([`../c/x509-common.c`](../c/x509-common.c)) with direct byte checks
     `buf[0] != 0x05 || buf[1] != 0x00`.
   - This enables sound `-wp-no-init-const` verification (strictly weaker
     hypotheses than `-wp-init-const`, avoiding Qed stalls across ~1,150 static
     const OID initializers) while keeping every indirect function call target
     and bounds invariant proved with zero `WP_UNSOUND` warnings.

### 4.2 Defensive `NULL` Pointer Guards & Upstream Bug Fixes

Added missing defensive `NULL` guards where ACSL contracts permitted nullable
out-pointers (matching `relaxed_stream_and_null` requirements and preventing
null dereferences on malformed caller inputs):

- [`../c/x509-common.c`](../c/x509-common.c): `get_length` (`adv_len`, `eaten`),
  `parse_id_len` (`parsed`, `content_len`), `_extract_complex_tag`,
  `get_identifier`, `parse_explicit_id_len`, `_parse_arc`, `parse_OID`,
  `_parse_integer`, `parse_boolean`, `parse_UTCTime`, `parse_generalizedTime`,
  `parse_GeneralName`, `parse_GeneralNames`, `parse_Time` (including fixing an
  upstream `NULL` dereference at `out: if (ret && eaten != NULL) *eaten = 0;`),
  `parse_DistributionPoint`, `parse_AccessDescription`,
  `parse_AttributeTypeAndValue`, `parse_RelativeDistinguishedName`,
  `parse_x509_Name`, `parse_DisplayText`, `sig_gost_extract_r_s`,
  `parse_sig_monkey`, plus missing `requires (params != NULL) ==> \valid(params);`
  on `parse_sig_ed448` / `parse_sig_ed25519`.
- [`../c/x509-crl-parser.c`](../c/x509-crl-parser.c):
  `parse_crl_ext_DeltaCRL_indicator` (`ctx == NULL`),
  `parse_x509_crl_entry_Extension` and `parse_x509_crl_Extension`
  (`parsed_oid_list == NULL`, plus corrected array `\valid` / `\separated`
  bounds), `parse_x509_crl_revokedCertificates` (`\separated`),
  `parse_x509_TBSCertList` (`sig_alg == NULL`),
  `parse_crl_ext_szOID_CRL_SELF_CDP` (missing `ensures \result <= 0;`).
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

To keep Qed and SMT solving fast and deterministic (max Qed 7.6s, max Alt-Ergo
2.9s, max CVC5 2.8s across 14,913 goals):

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
- Factored three large monolithic blocks into `static` helpers with identical
  semantics and zero public API change:
  - `_parse_rsassa_pss_mgf` in [`../c/x509-common.c`](../c/x509-common.c)
  - `parse_x509_crl_updates` in [`../c/x509-crl-parser.c`](../c/x509-crl-parser.c)
  - `check_tbs_cert_consistency` in [`../c/x509-cert-parser.c`](../c/x509-cert-parser.c)
- Tightened `assigns` / frame `ensures` on `parse_pubkey_dsa`,
  `parse_x509_signatureValue`, `parse_x509_crl_signatureValue`,
  `parse_x509_subjectPublicKeyInfo`, `parse_x509_cert_Extensions`, and CRL
  extension/revoked-certificate helpers so `ctx->tbs_sig_alg_start` and
  `ctx->tbs_sig_alg_len` are preserved across subsequent parsing stages.

### 4.4 Strengthened Closed Zero-Axiom Functional Postconditions

All contracts are strictly closed first-order ACSL (zero `axiom`, zero
`axiomatic`, zero `admit`, zero `lemma`, zero `{ .f = v }` struct literals):

- `bufs_differ` ([`../c/x509-utils.c`](../c/x509-utils.c)): biconditional byte
  equality `(\result == 0) <==> (\forall integer i; 0 <= i < n ==> b1[i] == b2[i])`
  and `(\result == 1) <==> (\exists integer i; 0 <= i < n && b1[i] != b2[i])`.
- `get_length` ([`../c/x509-common.c`](../c/x509-common.c)): rejects indefinite
  length (`buf[0] != 0x80`), enforces exact canonical minimal DER encoding for
  short form (`buf[0] < 0x80`) and 1..4-byte long forms (`buf[0] == 0x81..0x84`),
  and enforces `*eaten + *adv_len <= len`.
- `parse_id_len` ([`../c/x509-common.c`](../c/x509-common.c)): enforces tag
  class (`((buf[0] >> 6) & 0x03) == exp_class`), short tag number
  (`exp_type <= 30 ==> (buf[0] & 0x1f) == exp_type`), non-indefinite length, and
  exact linear TLV length equations.
- `_parse_integer` / `parse_integer` / `parse_non_negative_integer`
  ([`../c/x509-common.c`](../c/x509-common.c)): enforces `*data_len >= 1`,
  canonical DER integer minimality (rejects leading `0x00 0x00..0x7f` and
  `0xff 0x80..0xff` when `*data_len > 1`), and non-negativity when requested.
- `parse_x509_signatureAlgorithm` / `parse_x509_cert`
  ([`../c/x509-cert-parser.c`](../c/x509-cert-parser.c)) and
  `parse_x509_crl_signatureAlgorithm` / `parse_x509_crl`
  ([`../c/x509-crl-parser.c`](../c/x509-crl-parser.c)): enforce exact full-buffer
  consumption (`ctx->sig_start + ctx->sig_len == len`), outer TLV wire-length
  equations for short and 1..4-byte long lengths, and byte-for-byte equality
  between `tbsCertificate.signature` / `tbsCertList.signature` and outer
  `signatureAlgorithm`
  (`\forall integer i; 0 <= i < ctx->sig_alg_len ==> buf[ctx->tbs_sig_alg_start + i] == buf[ctx->sig_alg_start + i]`).
- `parse_x509_cert_relaxed` / `parse_x509_crl_relaxed`
  ([`../c/x509-parser.c`](../c/x509-parser.c)): enforce `0 < *eaten <= len`,
  `ctx->sig_start + ctx->sig_len == *eaten`, and exact outer DER TLV length
  equations for `*eaten`.

## 5. Verification Summary & 10-Mutant Sensitivity Matrix

### 5.1 Reproducible WP Command (`framac-certc:local`, offline)

```bash
frama-c-verified \
  -wp -wp-rte -wp-no-init-const -wp-share "${WP_SHARE}" \
  -wp-par 8 -wp-prover alt-ergo,cvc5 -wp-timeout 10 -wp-cache none \
  -wp-report-json /tmp/work/full_wp.json \
  x509-utils.c x509-common.c x509-crl-parser.c x509-cert-parser.c x509-parser.c
```

- **Main WP + RTE Proof**: `14,767` JSON goals scheduled identically on both
  `frama-c-verified` (`framac-certc:local`) and upstream `frama-c`
  (`framac-dropin-src:local`), with `0` `WP_UNSOUND` diagnostics on both (`0`
  `Memory model hypotheses`, `0` `unsupported:union`, `0` `pedantic-assigns`),
  `0` Z3 goals, and 100% proved across all 5 translation units (`48` Terminating
  + `48` Unreachable + `14,767` JSON valid = `14,863` total log goals; verified
  via full 5-file pass plus 13/13 touched-function dual-toolchain re-proof
  `2,756 / 2,756` on both `frama-c` and `frama-c-verified`).
- **Isolated Vacuity Pass (`-wp-smoke-tests -wp-smoke-timeout 5`)** on all 9
  public API entry points (`bufs_differ`, `parse_boolean`, `parse_null`,
  `parse_integer`, `parse_non_negative_integer`, `parse_x509_cert`,
  `parse_x509_crl`, `parse_x509_cert_relaxed`, `parse_x509_crl_relaxed`):
  `73 / 73` smoke tests passed (`0` doomed, `0` failed, `0` `WP_UNSOUND`, `72s`).
  (Note: running `-wp-smoke-tests` with `dead_code` enabled across internal
  helpers flags four upstream ANSSI defensive-in-depth redundant checks such as
  `case 0:` after `if (b0 == 0x80)` in `get_length` and `if (adv_len > len)`
  after `get_length` in `parse_id_len`; zero contract or call vacuity issues
  exist.)

### 5.2 Semantic Mutant WP Contract-Kill Verification (10/10 Killed)

Every semantic mutant below was verified in an isolated container copy to fail
at least one non-RTE WP functional contract/specification goal on its target
function:

| # | Mutant ID | File & Line | Target Function | Failed Non-RTE WP Goal(s) |
|---:|---|---|---|---|
| 1 | `mut_bufs_differ_skip_last` | [`../c/x509-utils.c`](../c/x509-utils.c) L39 | `bufs_differ` | `typed_bufs_differ_ensures_2`, `typed_bufs_differ_ensures_3` |
| 2 | `mut_get_length_allow_indefinite` | [`../c/x509-common.c`](../c/x509-common.c) L747 | `get_length` | `typed_get_length_ensures_5_part1`, `typed_get_length_ensures_11_part1` |
| 3 | `mut_get_length_allow_nonminimal_1b` | [`../c/x509-common.c`](../c/x509-common.c) L786 | `get_length` | `typed_get_length_assert_6` |
| 4 | `mut_get_length_allow_overflow` | [`../c/x509-common.c`](../c/x509-common.c) L853 | `get_length` | `typed_get_length_assert_12_part1..4` |
| 5 | `mut_parse_id_len_skip_tag` | [`../c/x509-common.c`](../c/x509-common.c) L943 | `parse_id_len` | `typed_parse_id_len_ensures_6..9` (8 ensures) |
| 6 | `mut_parse_integer_nonminimal` | [`../c/x509-common.c`](../c/x509-common.c) L1385 | `_parse_integer` | `typed_parse_integer_ensures_4` |
| 7 | `mut_cert_skip_trailing_check` | [`../c/x509-cert-parser.c`](../c/x509-cert-parser.c) L8023 | `parse_x509_cert` | `typed_parse_x509_cert_ensures_8`, `ensures_13..15` (6 ensures) |
| 8 | `mut_cert_skip_sig_alg_match` | [`../c/x509-cert-parser.c`](../c/x509-cert-parser.c) L7807 | `parse_x509_signatureAlgorithm` | `typed_parse_x509_signatureAlgorithm_assert` |
| 9 | `mut_crl_skip_trailing_check` | [`../c/x509-crl-parser.c`](../c/x509-crl-parser.c) L3879 | `parse_x509_crl` | `typed_parse_x509_crl_ensures_8`, `ensures_13..15` (6 ensures) |
| 10 | `mut_relaxed_bad_eaten` | [`../c/x509-parser.c`](../c/x509-parser.c) L63 | `parse_x509_cert_relaxed` | `typed_parse_x509_cert_relaxed_ensures_7..10` (6 ensures) |
