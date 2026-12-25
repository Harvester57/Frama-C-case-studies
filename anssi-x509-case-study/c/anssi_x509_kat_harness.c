/*
 * anssi_x509_kat_harness.c -- Production multi-TU ISO C99 KAT, P-384/SHA-384
 * PKI bridge, and cross-architecture parity harness for Case Study #12:
 * ANSSI x509-parser Certification.
 *
 * Links all 5 ANSSI x509-parser library TUs plus read-only sibling
 * cryptographic C99 TUs:
 *   - anssi-x509-case-study/c/:
 *       x509-utils.c, x509-common.c, x509-crl-parser.c,
 *       x509-cert-parser.c, x509-parser.c
 *   - p384-case-study/c/:
 *       p384_field.c, p384_scalar.c, p384_curve.c, p384_ecdsa.c
 *   - sha3-kdf-case-study/c/:
 *       sha384_core.c
 *
 * Exercises all 33 curated vectors from reference/ANSSI_X509_MANIFEST.json:
 *   - der_primitives (12)
 *   - x509_certs_valid (4)
 *   - x509_certs_invalid (8)
 *   - x509_crls (5)
 *   - relaxed_stream_and_null (4)
 * plus end-to-end P-384 / SHA-384 cryptographic signature verification
 * (Root CA self-signed, Leaf CA-signed, both CRLs CA-signed, and negative
 * tamper checks) and mutant-sensitivity assertions covering all 10 planned
 * anti-theater mutants.
 *
 * Emits:
 *   KAT_SUMMARY_DIGEST=<64 lowercase hex chars>
 *   ALL_KATS_PASSED (33/33)
 * and exits 0 iff every check passes; on any mismatch prints
 *   KAT FAILURE: <detail>
 * to stderr and exits non-zero.
 */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "x509-utils.h"
#include "x509-common.h"
#include "x509-cert-parser.h"
#include "x509-crl-parser.h"
#include "x509-parser.h"

#include "p384_ecdsa_spec.h"
#include "sha384_spec.h"

/* --------------------------------------------------------------------------
 * Canonical Transcript Accumulator & Failure Helper
 * -------------------------------------------------------------------------- */
#define MAX_DER_BUF       1024U
#define MAX_TRANSCRIPT    16384U

static uint8_t  g_transcript[MAX_TRANSCRIPT];
static uint32_t g_transcript_len = 0U;
static uint32_t g_passed = 0U;

#define KAT_FAIL(msg)                                                        \
  do {                                                                       \
    fprintf(stderr, "KAT FAILURE: %s\n", (msg));                             \
    return 1;                                                                \
  } while (0)

#define KAT_CHECK(cond, msg)                                                 \
  do {                                                                       \
    if (!(cond)) {                                                           \
      fprintf(stderr, "KAT FAILURE: %s\n", (msg));                           \
      return 1;                                                              \
    }                                                                        \
  } while (0)

static int tr_append_bytes(const uint8_t *data, uint32_t len) {
  uint32_t i;
  if (len > MAX_TRANSCRIPT - g_transcript_len) {
    KAT_FAIL("transcript_overflow");
  }
  for (i = 0U; i < len; i++) {
    g_transcript[g_transcript_len + i] = data[i];
  }
  g_transcript_len += len;
  return 0;
}

static int tr_append_u32(uint32_t v) {
  uint8_t b[4];
  b[0] = (uint8_t)((v >> 24U) & 0xFFU);
  b[1] = (uint8_t)((v >> 16U) & 0xFFU);
  b[2] = (uint8_t)((v >> 8U) & 0xFFU);
  b[3] = (uint8_t)(v & 0xFFU);
  return tr_append_bytes(b, 4U);
}

static int tr_append_u64(uint64_t v) {
  uint8_t b[8];
  b[0] = (uint8_t)((v >> 56U) & 0xFFULL);
  b[1] = (uint8_t)((v >> 48U) & 0xFFULL);
  b[2] = (uint8_t)((v >> 40U) & 0xFFULL);
  b[3] = (uint8_t)((v >> 32U) & 0xFFULL);
  b[4] = (uint8_t)((v >> 24U) & 0xFFULL);
  b[5] = (uint8_t)((v >> 16U) & 0xFFULL);
  b[6] = (uint8_t)((v >> 8U) & 0xFFULL);
  b[7] = (uint8_t)(v & 0xFFULL);
  return tr_append_bytes(b, 8U);
}

/* Normalize line-encoded negative ANSSI error codes to -1 so digest is stable */
static uint32_t norm_rc(int rc) {
  if (rc < 0) {
    return 0xFFFFFFFFU;
  }
  return (uint32_t)rc;
}

static int tr_append_rc(int rc) {
  return tr_append_u32(norm_rc(rc));
}

/* --------------------------------------------------------------------------
 * Hex & Byte Utilities (Pure ISO C99)
 * -------------------------------------------------------------------------- */
static int hex_nibble(char c) {
  if (c >= '0' && c <= '9') {
    return (int)(c - '0');
  }
  if (c >= 'a' && c <= 'f') {
    return 10 + (int)(c - 'a');
  }
  if (c >= 'A' && c <= 'F') {
    return 10 + (int)(c - 'A');
  }
  return -1;
}

static int hex_decode_var(const char *hex, uint8_t *out, uint32_t max_len,
                          uint32_t *out_len) {
  size_t slen = strlen(hex);
  uint32_t n;
  uint32_t i;

  if ((slen & 1U) != 0U) {
    return -1;
  }
  n = (uint32_t)(slen / 2U);
  if (n > max_len) {
    return -1;
  }
  for (i = 0U; i < n; i++) {
    int hi = hex_nibble(hex[2U * i]);
    int lo = hex_nibble(hex[2U * i + 1U]);
    if (hi < 0 || lo < 0) {
      return -1;
    }
    out[i] = (uint8_t)((hi << 4) | lo);
  }
  *out_len = n;
  return 0;
}

static int bytes_eq(const uint8_t *a, const uint8_t *b, uint32_t len) {
  uint32_t i;
  for (i = 0U; i < len; i++) {
    if (a[i] != b[i]) {
      return 0;
    }
  }
  return 1;
}

static int bytes_eq_hex(const uint8_t *buf, uint32_t len, const char *hex) {
  uint32_t i;
  if (strlen(hex) != (size_t)len * 2U) {
    return 0;
  }
  for (i = 0U; i < len; i++) {
    int hi = hex_nibble(hex[2U * i]);
    int lo = hex_nibble(hex[2U * i + 1U]);
    if (hi < 0 || lo < 0) {
      return 0;
    }
    if (buf[i] != (uint8_t)((hi << 4) | lo)) {
      return 0;
    }
  }
  return 1;
}

/* --------------------------------------------------------------------------
 * P-384 / SHA-384 Bridge Helpers
 * -------------------------------------------------------------------------- */
static p384_bytes48_t make_bytes48(const uint8_t b[48]) {
  p384_bytes48_t out;
  uint32_t i;
  for (i = 0U; i < 48U; i++) {
    out.b[i] = b[i];
  }
  return out;
}

static int parse_canonical_p384_fe(const uint8_t in[48], p384_fe_t *out) {
  p384_bytes48_t b = make_bytes48(in);
  p384_fe_t fe = p384_fe_from_bytes(b);
  p384_bytes48_t rt = p384_fe_to_bytes(fe);
  if (!bytes_eq(rt.b, in, 48U)) {
    return -1;
  }
  *out = fe;
  return 0;
}

static int parse_der_int_to_p384_sc(const uint8_t *der, uint32_t der_len,
                                    uint32_t off, uint32_t len,
                                    p384_sc_t *out_sc, uint8_t out_be48[48]) {
  const uint8_t *p;
  uint32_t n;
  uint32_t i;
  p384_bytes48_t b;
  p384_sc_t sc;
  p384_bytes48_t rt;

  if (off > der_len || len > der_len - off || len == 0U || len > 49U) {
    return -1;
  }
  p = der + off;
  n = len;

  /* Strip canonical DER positive sign-padding 0x00 if present */
  if (n == 49U) {
    if (p[0] != 0x00U || (p[1] & 0x80U) == 0U) {
      return -1;
    }
    p++;
    n = 48U;
  } else if (n > 1U && p[0] == 0x00U) {
    if ((p[1] & 0x80U) == 0U) {
      return -1;
    }
    p++;
    n--;
  } else {
    if ((p[0] & 0x80U) != 0U) {
      return -1;
    }
  }

  if (n == 0U || n > 48U) {
    return -1;
  }
  for (i = 0U; i < 48U; i++) {
    out_be48[i] = 0U;
  }
  for (i = 0U; i < n; i++) {
    out_be48[48U - n + i] = p[i];
  }

  b = make_bytes48(out_be48);
  sc = p384_sc_from_bytes_mod_n(b);
  rt = p384_sc_to_bytes(sc);
  /* Enforce strict 0 < scalar < N384 (no silent wraparound) */
  if (!bytes_eq(rt.b, out_be48, 48U)) {
    return -1;
  }
  if (p384_sc_is_zero(sc) != 0U) {
    return -1;
  }
  *out_sc = sc;
  return 0;
}

static int extract_p384_spki_point(const uint8_t *der, uint32_t der_len,
                                   const cert_parsing_ctx *ctx,
                                   const char *expected_x_hex,
                                   const char *expected_y_hex,
                                   p384_point_t *out_Q) {
  uint32_t x_off = ctx->spki_alg_params.ecpubkey.ecc_raw_x_off;
  uint32_t x_len = ctx->spki_alg_params.ecpubkey.ecc_raw_x_len;
  uint32_t y_off = ctx->spki_alg_params.ecpubkey.ecc_raw_y_off;
  uint32_t y_len = ctx->spki_alg_params.ecpubkey.ecc_raw_y_len;
  p384_affine_t aff;

  KAT_CHECK(ctx->spki_alg == SPKI_ALG_ECPUBKEY, "spki_alg_ecpubkey");
  KAT_CHECK(ctx->spki_alg_params.ecpubkey.curve == CURVE_SECP384R1,
            "spki_curve_p384");
  KAT_CHECK(ctx->spki_alg_params.ecpubkey.curve_order_bit_len == 384U,
            "spki_order_384");
  KAT_CHECK(ctx->spki_alg_params.ecpubkey.compression == 0x04,
            "spki_uncompressed");
  KAT_CHECK(x_len == 48U && y_len == 48U, "spki_xy_len_48");
  KAT_CHECK(x_off > ctx->spki_pub_key_start && x_off <= der_len - 48U,
            "spki_x_bounds");
  KAT_CHECK(y_off == x_off + 48U && y_off <= der_len - 48U, "spki_y_bounds");
  KAT_CHECK(y_off + 48U == ctx->spki_pub_key_start + ctx->spki_pub_key_len,
            "spki_pubkey_slice_end");
  KAT_CHECK(der[x_off - 1U] == 0x04U, "spki_0x04_prefix");
  KAT_CHECK(bytes_eq_hex(der + x_off, 48U, expected_x_hex), "spki_x_hex");
  KAT_CHECK(bytes_eq_hex(der + y_off, 48U, expected_y_hex), "spki_y_hex");

  KAT_CHECK(parse_canonical_p384_fe(der + x_off, &aff.x) == 0,
            "spki_x_canonical");
  KAT_CHECK(parse_canonical_p384_fe(der + y_off, &aff.y) == 0,
            "spki_y_canonical");
  KAT_CHECK(p384_ec_is_point_affine(aff) == 1U, "spki_on_curve_p384");

  *out_Q = p384_ec_projectify(aff);
  return 0;
}

static int verify_p384_sha384_sig(const uint8_t *der, uint32_t der_len,
                                  uint32_t tbs_start, uint32_t tbs_len,
                                  uint32_t r_off, uint32_t r_len,
                                  uint32_t s_off, uint32_t s_len,
                                  p384_point_t Q,
                                  const char *expected_tbs_sha384_hex,
                                  const char *expected_r_hex,
                                  const char *expected_s_hex,
                                  const char *label) {
  uint8_t digest[48];
  uint8_t r_be48[48];
  uint8_t s_be48[48];
  p384_sig_t sig;
  p384_bytes48_t d48;
  uint32_t ok;

  if (tbs_start > der_len || tbs_len > der_len - tbs_start || tbs_len == 0U) {
    KAT_FAIL(label);
  }
  sha384_hash(der + tbs_start, tbs_len, digest);
  KAT_CHECK(bytes_eq_hex(digest, 48U, expected_tbs_sha384_hex), label);

  KAT_CHECK(parse_der_int_to_p384_sc(der, der_len, r_off, r_len, &sig.r,
                                     r_be48) == 0,
            label);
  KAT_CHECK(parse_der_int_to_p384_sc(der, der_len, s_off, s_len, &sig.s,
                                     s_be48) == 0,
            label);
  KAT_CHECK(bytes_eq_hex(r_be48, 48U, expected_r_hex), label);
  KAT_CHECK(bytes_eq_hex(s_be48, 48U, expected_s_hex), label);

  d48 = make_bytes48(digest);
  ok = p384_ecdsa_verify_digest(d48, sig, Q);
  KAT_CHECK(ok == 1U, label);

  if (tr_append_bytes(digest, 48U) != 0 || tr_append_u32(ok) != 0) {
    return 1;
  }
  return 0;
}

/* --------------------------------------------------------------------------
 * Curated Manifest Hex Vectors (reference/ANSSI_X509_MANIFEST.json)
 * -------------------------------------------------------------------------- */

/* Group 2: x509_certs_valid (4) */
static const char HEX_CERT_P384_CA[] =
    "3082020330820188a00302010202080102030405060708300a06082a8648ce3d"
    "0403033045310b300906035504061302465231193017060355040a1310414e53"
    "53492043617365205374756479311b301906035504031312434e534132205033"
    "383420526f6f74204341301e170d3235303130313030303030305a170d333530"
    "3130313030303030305a3045310b300906035504061302465231193017060355"
    "040a1310414e5353492043617365205374756479311b30190603550403131243"
    "4e534132205033383420526f6f742043413076301006072a8648ce3d02010605"
    "2b810400220362000497712fce5f3f83074710844006f44e07cb00b985862293"
    "75068a26a775abdf775ed9ca95ef45d2a2359bdd5e1d8757b699f5bf0cfb5d24"
    "41a2fb4b9236ea1fddecd2c8b17b0de25e18642d71aae096cf9d9fe65435ec49"
    "f0255b4dd9ade358b8a345304330120603551d130101ff040830060101ff0201"
    "01300e0603551d0f0101ff040403020106301d0603551d0e041604146e3e7605"
    "b4b2f3e9ec40d5d1d16554980e8c6c2d300a06082a8648ce3d04030303690030"
    "66023100f50fc86a5ec59be31c675dee62489bf5d0d7c54e66324df9b107b530"
    "244f1abdd5839b1abb48dc15c3c83999e3add955023100e7d75f096bdb1b1534"
    "eeee9bb79276a8931906f105873201c99217bc8a4be57a8cac4e2708cb580176"
    "00d25dc5cd75d7";

static const char HEX_CA_PUB_X[] =
    "97712fce5f3f83074710844006f44e07cb00b98586229375068a26a775abdf77"
    "5ed9ca95ef45d2a2359bdd5e1d8757b6";
static const char HEX_CA_PUB_Y[] =
    "99f5bf0cfb5d2441a2fb4b9236ea1fddecd2c8b17b0de25e18642d71aae096cf"
    "9d9fe65435ec49f0255b4dd9ade358b8";
static const char HEX_CA_SIG_R[] =
    "f50fc86a5ec59be31c675dee62489bf5d0d7c54e66324df9b107b530244f1abd"
    "d5839b1abb48dc15c3c83999e3add955";
static const char HEX_CA_SIG_S[] =
    "e7d75f096bdb1b1534eeee9bb79276a8931906f105873201c99217bc8a4be57a"
    "8cac4e2708cb58017600d25dc5cd75d7";
static const char HEX_CA_TBS_SHA384[] =
    "dd3f553ac2a4494ca6bcb7c548cdde96aa432f42ac33a67c492a0833beaca98f"
    "d27b2dbb00c455c0c402e77334d8fb3e";

static const char HEX_CERT_P384_LEAF[] =
    "30820233308201baa00302010202081122334455667788300a06082a8648ce3d"
    "0403033045310b300906035504061302465231193017060355040a1310414e53"
    "53492043617365205374756479311b301906035504031312434e534132205033"
    "383420526f6f74204341301e170d3235303630313030303030305a170d323830"
    "3630313030303030305a3047310b300906035504061302465231193017060355"
    "040a1310414e5353492043617365205374756479311d301b0603550403131463"
    "6e7361322d7365727665722e6578616d706c653076301006072a8648ce3d0201"
    "06052b8104002203620004147579b015aa75b318aba89ce2780dc127ed09f84c"
    "4389d93c01c38170d690ac3759eb810dc1eb4eb6bab974a45c9845bac18ee7ba"
    "5bd2b458d37d14fa0dc2b51005bde8d3ca3feebf7ff77e457ac854e559477a7f"
    "f699508f2e1a4b47d91d5ba3753073300c0603551d130101ff04023000300e06"
    "03551d0f0101ff04040302078030130603551d25040c300a06082b0601050507"
    "0301301d0603551d0e0416041444b67e5d13867d07e1c82d71d6dff9b53fcab8"
    "04301f0603551d230418301680146e3e7605b4b2f3e9ec40d5d1d16554980e8c"
    "6c2d300a06082a8648ce3d040303036700306402300dde03e1bb53a23e427668"
    "82fe310ebe68f73d2325027d821536913d79b696520b6612bf63393e165d9c37"
    "1d71cb163002303c26fb5295f319911138e30a22501109e6da9d1e90875f2379"
    "9ce6f7abf6b0b3601063184a0a2b70a2110a9e52f1d906";

static const char HEX_LEAF_PUB_X[] =
    "147579b015aa75b318aba89ce2780dc127ed09f84c4389d93c01c38170d690ac"
    "3759eb810dc1eb4eb6bab974a45c9845";
static const char HEX_LEAF_PUB_Y[] =
    "bac18ee7ba5bd2b458d37d14fa0dc2b51005bde8d3ca3feebf7ff77e457ac854"
    "e559477a7ff699508f2e1a4b47d91d5b";
static const char HEX_LEAF_SIG_R[] =
    "0dde03e1bb53a23e42766882fe310ebe68f73d2325027d821536913d79b69652"
    "0b6612bf63393e165d9c371d71cb1630";
static const char HEX_LEAF_SIG_S[] =
    "3c26fb5295f319911138e30a22501109e6da9d1e90875f23799ce6f7abf6b0b3"
    "601063184a0a2b70a2110a9e52f1d906";
static const char HEX_LEAF_TBS_SHA384[] =
    "55654b9b187a46576b8cb4a50d423f943e08a4291f058e9c8f4de080d02795cb"
    "e3c9fe6bf495251f49bf6ab2c9589515";

static const char HEX_CERT_P256[] =
    "308201413081e8a00302010202042a2b2c2d300a06082a8648ce3d0403023029"
    "310b3009060355040613024652311a301806035504031311703235362d6c6561"
    "662e6578616d706c65301e170d3235303130313030303030305a170d32373031"
    "30313030303030305a3029310b3009060355040613024652311a301806035504"
    "031311703235362d6c6561662e6578616d706c653059301306072a8648ce3d02"
    "0106082a8648ce3d03010703420004d17d301391d8166b287e7a003b3edd7caf"
    "46788a59da742d64f63d52163e67527b7163ac1a32eb3bb523b20d35a42eb917"
    "2e06b25c31382078b6f1f6028fd337300a06082a8648ce3d0403020348003045"
    "02205dd09b1deb8a8ee1a228cac173b0f3d36d7833d7eba7899ae2817889956b"
    "38b0022100d38a08aa45382472fd49cb10609e3b60340b2eafaa13bbaac73053"
    "d9ce34efa1";

static const char HEX_P256_PUB_X[] =
    "d17d301391d8166b287e7a003b3edd7caf46788a59da742d64f63d52163e6752";
static const char HEX_P256_PUB_Y[] =
    "7b7163ac1a32eb3bb523b20d35a42eb9172e06b25c31382078b6f1f6028fd337";

static const char HEX_CERT_ED25519[] =
    "308201073081baa003020102020431323334300506032b6570302c310b300906"
    "0355040613024652311d301b06035504031314656432353531392d6c6561662e"
    "6578616d706c65301e170d3235303130313030303030305a170d323730313031"
    "3030303030305a302c310b3009060355040613024652311d301b060355040313"
    "14656432353531392d6c6561662e6578616d706c65302a300506032b65700321"
    "00bfb570f238df55c97956f7087e84efc3a36a2dc9e3028cf1d8df094f35ab09"
    "45300506032b6570034100602b15d69b8f70613e8a190825fd7e607486587ebd"
    "9b7061cad151ecbb3c6d21272089621c3f7234cdadc5314aa4deaef82008db48"
    "a227cc200c3660e5499e75";

static const char HEX_ED25519_PUB[] =
    "bfb570f238df55c97956f7087e84efc3a36a2dc9e3028cf1d8df094f35ab0945";
static const char HEX_ED25519_SIG[] =
    "602b15d69b8f70613e8a190825fd7e607486587ebd9b7061cad151ecbb3c6d21"
    "272089621c3f7234cdadc5314aa4deaef82008db48a227cc200c3660e5499e75";

/* Group 3: x509_certs_invalid (8) */
static const char HEX_CERT_INV_TRAILING[] =
    "3082020330820188a00302010202080102030405060708300a06082a8648ce3d"
    "0403033045310b300906035504061302465231193017060355040a1310414e53"
    "53492043617365205374756479311b301906035504031312434e534132205033"
    "383420526f6f74204341301e170d3235303130313030303030305a170d333530"
    "3130313030303030305a3045310b300906035504061302465231193017060355"
    "040a1310414e5353492043617365205374756479311b30190603550403131243"
    "4e534132205033383420526f6f742043413076301006072a8648ce3d02010605"
    "2b810400220362000497712fce5f3f83074710844006f44e07cb00b985862293"
    "75068a26a775abdf775ed9ca95ef45d2a2359bdd5e1d8757b699f5bf0cfb5d24"
    "41a2fb4b9236ea1fddecd2c8b17b0de25e18642d71aae096cf9d9fe65435ec49"
    "f0255b4dd9ade358b8a345304330120603551d130101ff040830060101ff0201"
    "01300e0603551d0f0101ff040403020106301d0603551d0e041604146e3e7605"
    "b4b2f3e9ec40d5d1d16554980e8c6c2d300a06082a8648ce3d04030303690030"
    "66023100f50fc86a5ec59be31c675dee62489bf5d0d7c54e66324df9b107b530"
    "244f1abdd5839b1abb48dc15c3c83999e3add955023100e7d75f096bdb1b1534"
    "eeee9bb79276a8931906f105873201c99217bc8a4be57a8cac4e2708cb580176"
    "00d25dc5cd75d700";

static const char HEX_CERT_INV_VERSION_V2[] =
    "3082020330820188a00302010102080102030405060708300a06082a8648ce3d"
    "0403033045310b300906035504061302465231193017060355040a1310414e53"
    "53492043617365205374756479311b301906035504031312434e534132205033"
    "383420526f6f74204341301e170d3235303130313030303030305a170d333530"
    "3130313030303030305a3045310b300906035504061302465231193017060355"
    "040a1310414e5353492043617365205374756479311b30190603550403131243"
    "4e534132205033383420526f6f742043413076301006072a8648ce3d02010605"
    "2b810400220362000497712fce5f3f83074710844006f44e07cb00b985862293"
    "75068a26a775abdf775ed9ca95ef45d2a2359bdd5e1d8757b699f5bf0cfb5d24"
    "41a2fb4b9236ea1fddecd2c8b17b0de25e18642d71aae096cf9d9fe65435ec49"
    "f0255b4dd9ade358b8a345304330120603551d130101ff040830060101ff0201"
    "01300e0603551d0f0101ff040403020106301d0603551d0e041604146e3e7605"
    "b4b2f3e9ec40d5d1d16554980e8c6c2d300a06082a8648ce3d04030303690030"
    "66023100f50fc86a5ec59be31c675dee62489bf5d0d7c54e66324df9b107b530"
    "244f1abdd5839b1abb48dc15c3c83999e3add955023100e7d75f096bdb1b1534"
    "eeee9bb79276a8931906f105873201c99217bc8a4be57a8cac4e2708cb580176"
    "00d25dc5cd75d7";

static const char HEX_CERT_INV_SIGALG_MISMATCH[] =
    "3082020330820188a00302010202080102030405060708300a06082a8648ce3d"
    "0403033045310b300906035504061302465231193017060355040a1310414e53"
    "53492043617365205374756479311b301906035504031312434e534132205033"
    "383420526f6f74204341301e170d3235303130313030303030305a170d333530"
    "3130313030303030305a3045310b300906035504061302465231193017060355"
    "040a1310414e5353492043617365205374756479311b30190603550403131243"
    "4e534132205033383420526f6f742043413076301006072a8648ce3d02010605"
    "2b810400220362000497712fce5f3f83074710844006f44e07cb00b985862293"
    "75068a26a775abdf775ed9ca95ef45d2a2359bdd5e1d8757b699f5bf0cfb5d24"
    "41a2fb4b9236ea1fddecd2c8b17b0de25e18642d71aae096cf9d9fe65435ec49"
    "f0255b4dd9ade358b8a345304330120603551d130101ff040830060101ff0201"
    "01300e0603551d0f0101ff040403020106301d0603551d0e041604146e3e7605"
    "b4b2f3e9ec40d5d1d16554980e8c6c2d300a06082a8648ce3d04030203690030"
    "66023100f50fc86a5ec59be31c675dee62489bf5d0d7c54e66324df9b107b530"
    "244f1abdd5839b1abb48dc15c3c83999e3add955023100e7d75f096bdb1b1534"
    "eeee9bb79276a8931906f105873201c99217bc8a4be57a8cac4e2708cb580176"
    "00d25dc5cd75d7";

static const char HEX_CERT_INV_INDEF_LEN[] =
    "308030820188a00302010202080102030405060708300a06082a8648ce3d0403"
    "033045310b300906035504061302465231193017060355040a1310414e535349"
    "2043617365205374756479311b301906035504031312434e5341322050333834"
    "20526f6f74204341301e170d3235303130313030303030305a170d3335303130"
    "313030303030305a3045310b300906035504061302465231193017060355040a"
    "1310414e5353492043617365205374756479311b301906035504031312434e53"
    "4132205033383420526f6f742043413076301006072a8648ce3d020106052b81"
    "0400220362000497712fce5f3f83074710844006f44e07cb00b9858622937506"
    "8a26a775abdf775ed9ca95ef45d2a2359bdd5e1d8757b699f5bf0cfb5d2441a2"
    "fb4b9236ea1fddecd2c8b17b0de25e18642d71aae096cf9d9fe65435ec49f025"
    "5b4dd9ade358b8a345304330120603551d130101ff040830060101ff02010130"
    "0e0603551d0f0101ff040403020106301d0603551d0e041604146e3e7605b4b2"
    "f3e9ec40d5d1d16554980e8c6c2d300a06082a8648ce3d040303036900306602"
    "3100f50fc86a5ec59be31c675dee62489bf5d0d7c54e66324df9b107b530244f"
    "1abdd5839b1abb48dc15c3c83999e3add955023100e7d75f096bdb1b1534eeee"
    "9bb79276a8931906f105873201c99217bc8a4be57a8cac4e2708cb58017600d2"
    "5dc5cd75d70000";

static const char HEX_CERT_INV_NONMIN_LEN[] =
    "3082020430820189a0810302010202080102030405060708300a06082a8648ce"
    "3d0403033045310b300906035504061302465231193017060355040a1310414e"
    "5353492043617365205374756479311b301906035504031312434e5341322050"
    "33383420526f6f74204341301e170d3235303130313030303030305a170d3335"
    "303130313030303030305a3045310b3009060355040613024652311930170603"
    "55040a1310414e5353492043617365205374756479311b301906035504031312"
    "434e534132205033383420526f6f742043413076301006072a8648ce3d020106"
    "052b810400220362000497712fce5f3f83074710844006f44e07cb00b9858622"
    "9375068a26a775abdf775ed9ca95ef45d2a2359bdd5e1d8757b699f5bf0cfb5d"
    "2441a2fb4b9236ea1fddecd2c8b17b0de25e18642d71aae096cf9d9fe65435ec"
    "49f0255b4dd9ade358b8a345304330120603551d130101ff040830060101ff02"
    "0101300e0603551d0f0101ff040403020106301d0603551d0e041604146e3e76"
    "05b4b2f3e9ec40d5d1d16554980e8c6c2d300a06082a8648ce3d040303036900"
    "3066023100f50fc86a5ec59be31c675dee62489bf5d0d7c54e66324df9b107b5"
    "30244f1abdd5839b1abb48dc15c3c83999e3add955023100e7d75f096bdb1b15"
    "34eeee9bb79276a8931906f105873201c99217bc8a4be57a8cac4e2708cb5801"
    "7600d25dc5cd75d7";

static const char HEX_CERT_INV_TRUNCATED[] =
    "3082020330820188a00302010202080102030405060708300a06082a8648ce3d"
    "0403033045310b300906035504061302465231193017060355040a1310414e53"
    "53492043617365205374756479311b301906035504031312434e534132205033"
    "383420526f6f74204341301e170d3235303130313030303030305a170d333530"
    "3130313030303030305a3045310b300906035504061302465231193017060355"
    "040a1310414e5353492043617365205374756479311b30190603550403131243"
    "4e534132205033383420526f6f742043413076301006072a8648ce3d02010605"
    "2b810400220362000497712fce5f3f83074710844006f44e07cb00b985862293"
    "75068a26a775abdf775ed9ca95ef45d2a2359bdd5e1d8757b699f5bf0cfb5d24"
    "41a2fb4b9236ea1fddecd2c8b17b0de25e18642d71aae096cf9d9fe65435ec49"
    "f0255b4dd9ade358b8a345304330120603551d130101ff040830060101ff0201"
    "01300e0603551d0f0101ff040403020106301d0603551d0e041604146e3e7605"
    "b4b2f3e9ec40d5d1d16554980e8c6c2d300a06082a8648ce3d04030303690030"
    "66023100f50fc86a5ec59be31c675dee62489bf5d0d7c54e66324df9b107b530"
    "244f1abdd5839b1abb48dc15c3c83999e3add955023100e7d75f096bdb1b1534"
    "eeee9bb79276a8931906f105873201c99217bc8a4be57a8cac4e2708cb";

static const char HEX_CERT_INV_NONCANON_BOOL[] =
    "3082020330820188a00302010202080102030405060708300a06082a8648ce3d"
    "0403033045310b300906035504061302465231193017060355040a1310414e53"
    "53492043617365205374756479311b301906035504031312434e534132205033"
    "383420526f6f74204341301e170d3235303130313030303030305a170d333530"
    "3130313030303030305a3045310b300906035504061302465231193017060355"
    "040a1310414e5353492043617365205374756479311b30190603550403131243"
    "4e534132205033383420526f6f742043413076301006072a8648ce3d02010605"
    "2b810400220362000497712fce5f3f83074710844006f44e07cb00b985862293"
    "75068a26a775abdf775ed9ca95ef45d2a2359bdd5e1d8757b699f5bf0cfb5d24"
    "41a2fb4b9236ea1fddecd2c8b17b0de25e18642d71aae096cf9d9fe65435ec49"
    "f0255b4dd9ade358b8a345304330120603551d13010101040830060101ff0201"
    "01300e0603551d0f0101ff040403020106301d0603551d0e041604146e3e7605"
    "b4b2f3e9ec40d5d1d16554980e8c6c2d300a06082a8648ce3d04030303690030"
    "66023100f50fc86a5ec59be31c675dee62489bf5d0d7c54e66324df9b107b530"
    "244f1abdd5839b1abb48dc15c3c83999e3add955023100e7d75f096bdb1b1534"
    "eeee9bb79276a8931906f105873201c99217bc8a4be57a8cac4e2708cb580176"
    "00d25dc5cd75d7";

static const char HEX_CERT_INV_VALIDITY[] =
    "3082020330820188a00302010202080102030405060708300a06082a8648ce3d"
    "0403033045310b300906035504061302465231193017060355040a1310414e53"
    "53492043617365205374756479311b301906035504031312434e534132205033"
    "383420526f6f74204341301e170d3335303130313030303030305a170d323530"
    "3130313030303030305a3045310b300906035504061302465231193017060355"
    "040a1310414e5353492043617365205374756479311b30190603550403131243"
    "4e534132205033383420526f6f742043413076301006072a8648ce3d02010605"
    "2b810400220362000497712fce5f3f83074710844006f44e07cb00b985862293"
    "75068a26a775abdf775ed9ca95ef45d2a2359bdd5e1d8757b699f5bf0cfb5d24"
    "41a2fb4b9236ea1fddecd2c8b17b0de25e18642d71aae096cf9d9fe65435ec49"
    "f0255b4dd9ade358b8a345304330120603551d130101ff040830060101ff0201"
    "01300e0603551d0f0101ff040403020106301d0603551d0e041604146e3e7605"
    "b4b2f3e9ec40d5d1d16554980e8c6c2d300a06082a8648ce3d04030303690030"
    "66023100f50fc86a5ec59be31c675dee62489bf5d0d7c54e66324df9b107b530"
    "244f1abdd5839b1abb48dc15c3c83999e3add955023100e7d75f096bdb1b1534"
    "eeee9bb79276a8931906f105873201c99217bc8a4be57a8cac4e2708cb580176"
    "00d25dc5cd75d7";

/* Group 4: x509_crls (5) */
static const char HEX_CRL_VALID_WITH_REVOKED[] =
    "3082013b3081c2020101300a06082a8648ce3d0403033045310b300906035504"
    "061302465231193017060355040a1310414e5353492043617365205374756479"
    "311b301906035504031312434e534132205033383420526f6f74204341170d32"
    "36303230313030303030305a170d3236303330313030303030305a301b301902"
    "081122334455667788170d3236303131353132303030305aa02f302d301f0603"
    "551d230418301680146e3e7605b4b2f3e9ec40d5d1d16554980e8c6c2d300a06"
    "03551d14040302012a300a06082a8648ce3d0403030368003065023100be49ae"
    "bda2be0cae955fc92a72f708e46f73cca50f7a8ff2903ff0c3a1a613ebfb0ae7"
    "94ad05ada4df26e6360ed4fe81023053f319fa64d0374113a943a6b982da8af1"
    "1f1242fbd1058f3cb065197b4e4dc4ea1afd480d448de3d8fe4c90575d58e0";

static const char HEX_CRL1_SIG_R[] =
    "be49aebda2be0cae955fc92a72f708e46f73cca50f7a8ff2903ff0c3a1a613eb"
    "fb0ae794ad05ada4df26e6360ed4fe81";
static const char HEX_CRL1_SIG_S[] =
    "53f319fa64d0374113a943a6b982da8af11f1242fbd1058f3cb065197b4e4dc4"
    "ea1afd480d448de3d8fe4c90575d58e0";
static const char HEX_CRL1_TBS_SHA384[] =
    "95498c08e33b70d6badf89ef15e5fc919324436659a71b550ab553f5ae887052"
    "9c6fba8d58f1fe94783681f6df445db2";

static const char HEX_CRL_VALID_NO_REVOKED[] =
    "3082011e3081a5020101300a06082a8648ce3d0403033045310b300906035504"
    "061302465231193017060355040a1310414e5353492043617365205374756479"
    "311b301906035504031312434e534132205033383420526f6f74204341170d32"
    "36303230313030303030305a170d3236303330313030303030305aa02f302d30"
    "1f0603551d230418301680146e3e7605b4b2f3e9ec40d5d1d16554980e8c6c2d"
    "300a0603551d14040302012a300a06082a8648ce3d0403030368003065023023"
    "88f88c2fac2d105db4c4b075259a09acfc415b53122e5cd774352037d97d3eb5"
    "ee7770281ae9630f7d33706d98aa32023100aeb7d5279169a67c6ac7b43911ea"
    "4386795bb49e1459eab2ad6b30dba2ef1c6457bdd21e9c9b361ee5506d63c58c"
    "fd23";

static const char HEX_CRL2_SIG_R[] =
    "2388f88c2fac2d105db4c4b075259a09acfc415b53122e5cd774352037d97d3e"
    "b5ee7770281ae9630f7d33706d98aa32";
static const char HEX_CRL2_SIG_S[] =
    "aeb7d5279169a67c6ac7b43911ea4386795bb49e1459eab2ad6b30dba2ef1c64"
    "57bdd21e9c9b361ee5506d63c58cfd23";
static const char HEX_CRL2_TBS_SHA384[] =
    "a576c400637fc648f585a027c1ea351b246dd0dfd4a4c32f73b9df3b5bad9cbd"
    "5c4df64b64e6f695aea58ee3f9f63193";

static const char HEX_CRL_INV_TRAILING[] =
    "3082013b3081c2020101300a06082a8648ce3d0403033045310b300906035504"
    "061302465231193017060355040a1310414e5353492043617365205374756479"
    "311b301906035504031312434e534132205033383420526f6f74204341170d32"
    "36303230313030303030305a170d3236303330313030303030305a301b301902"
    "081122334455667788170d3236303131353132303030305aa02f302d301f0603"
    "551d230418301680146e3e7605b4b2f3e9ec40d5d1d16554980e8c6c2d300a06"
    "03551d14040302012a300a06082a8648ce3d0403030368003065023100be49ae"
    "bda2be0cae955fc92a72f708e46f73cca50f7a8ff2903ff0c3a1a613ebfb0ae7"
    "94ad05ada4df26e6360ed4fe81023053f319fa64d0374113a943a6b982da8af1"
    "1f1242fbd1058f3cb065197b4e4dc4ea1afd480d448de3d8fe4c90575d58e000";

static const char HEX_CRL_INV_SIGALG[] =
    "3082013b3081c2020101300a06082a8648ce3d0403033045310b300906035504"
    "061302465231193017060355040a1310414e5353492043617365205374756479"
    "311b301906035504031312434e534132205033383420526f6f74204341170d32"
    "36303230313030303030305a170d3236303330313030303030305a301b301902"
    "081122334455667788170d3236303131353132303030305aa02f302d301f0603"
    "551d230418301680146e3e7605b4b2f3e9ec40d5d1d16554980e8c6c2d300a06"
    "03551d14040302012a300a06082a8648ce3d0403020368003065023100be49ae"
    "bda2be0cae955fc92a72f708e46f73cca50f7a8ff2903ff0c3a1a613ebfb0ae7"
    "94ad05ada4df26e6360ed4fe81023053f319fa64d0374113a943a6b982da8af1"
    "1f1242fbd1058f3cb065197b4e4dc4ea1afd480d448de3d8fe4c90575d58e0";

static const char HEX_CRL_INV_VALIDITY[] =
    "3082011e3081a5020101300a06082a8648ce3d0403033045310b300906035504"
    "061302465231193017060355040a1310414e5353492043617365205374756479"
    "311b301906035504031312434e534132205033383420526f6f74204341170d32"
    "36303330313030303030305a170d3236303230313030303030305aa02f302d30"
    "1f0603551d230418301680146e3e7605b4b2f3e9ec40d5d1d16554980e8c6c2d"
    "300a0603551d14040302012a300a06082a8648ce3d0403030368003065023023"
    "88f88c2fac2d105db4c4b075259a09acfc415b53122e5cd774352037d97d3eb5"
    "ee7770281ae9630f7d33706d98aa32023100aeb7d5279169a67c6ac7b43911ea"
    "4386795bb49e1459eab2ad6b30dba2ef1c6457bdd21e9c9b361ee5506d63c58c"
    "fd23";

/* Group 5: relaxed_stream_and_null (4) */
static const char HEX_RELAXED_CERT[] =
    "3082020330820188a00302010202080102030405060708300a06082a8648ce3d"
    "0403033045310b300906035504061302465231193017060355040a1310414e53"
    "53492043617365205374756479311b301906035504031312434e534132205033"
    "383420526f6f74204341301e170d3235303130313030303030305a170d333530"
    "3130313030303030305a3045310b300906035504061302465231193017060355"
    "040a1310414e5353492043617365205374756479311b30190603550403131243"
    "4e534132205033383420526f6f742043413076301006072a8648ce3d02010605"
    "2b810400220362000497712fce5f3f83074710844006f44e07cb00b985862293"
    "75068a26a775abdf775ed9ca95ef45d2a2359bdd5e1d8757b699f5bf0cfb5d24"
    "41a2fb4b9236ea1fddecd2c8b17b0de25e18642d71aae096cf9d9fe65435ec49"
    "f0255b4dd9ade358b8a345304330120603551d130101ff040830060101ff0201"
    "01300e0603551d0f0101ff040403020106301d0603551d0e041604146e3e7605"
    "b4b2f3e9ec40d5d1d16554980e8c6c2d300a06082a8648ce3d04030303690030"
    "66023100f50fc86a5ec59be31c675dee62489bf5d0d7c54e66324df9b107b530"
    "244f1abdd5839b1abb48dc15c3c83999e3add955023100e7d75f096bdb1b1534"
    "eeee9bb79276a8931906f105873201c99217bc8a4be57a8cac4e2708cb580176"
    "00d25dc5cd75d7deadbeef";

static const char HEX_RELAXED_CRL[] =
    "3082013b3081c2020101300a06082a8648ce3d0403033045310b300906035504"
    "061302465231193017060355040a1310414e5353492043617365205374756479"
    "311b301906035504031312434e534132205033383420526f6f74204341170d32"
    "36303230313030303030305a170d3236303330313030303030305a301b301902"
    "081122334455667788170d3236303131353132303030305aa02f302d301f0603"
    "551d230418301680146e3e7605b4b2f3e9ec40d5d1d16554980e8c6c2d300a06"
    "03551d14040302012a300a06082a8648ce3d0403030368003065023100be49ae"
    "bda2be0cae955fc92a72f708e46f73cca50f7a8ff2903ff0c3a1a613ebfb0ae7"
    "94ad05ada4df26e6360ed4fe81023053f319fa64d0374113a943a6b982da8af1"
    "1f1242fbd1058f3cb065197b4e4dc4ea1afd480d448de3d8fe4c90575d58e0ca"
    "febabe";

/* --------------------------------------------------------------------------
 * Group 1: der_primitives (12 vectors)
 * -------------------------------------------------------------------------- */
static int test_group1_der_primitives(void) {
  u8 buf[300];
  u32 adv_len = 0U, eaten = 0U, parsed = 0U, clen = 0U, hdr_len = 0U, data_len = 0U;
  int rc;
  u32 i;

  /* 1. der_len_short_canonical: 0, 5, 127 */
  {
    const u8 c0[1] = { 0x00U };
    const u8 c1[6] = { 0x05U, 0x01U, 0x02U, 0x03U, 0x04U, 0x05U };

    rc = get_length(c0, 1U, &adv_len, &eaten);
    KAT_CHECK(rc == 0 && adv_len == 0U && eaten == 1U,
              "der_len_short_canonical_0");
    if (tr_append_rc(rc) || tr_append_u32(adv_len) || tr_append_u32(eaten)) {
      return 1;
    }

    rc = get_length(c1, 6U, &adv_len, &eaten);
    KAT_CHECK(rc == 0 && adv_len == 5U && eaten == 1U,
              "der_len_short_canonical_5");
    if (tr_append_rc(rc) || tr_append_u32(adv_len) || tr_append_u32(eaten)) {
      return 1;
    }

    buf[0] = 0x7FU;
    for (i = 1U; i <= 127U; i++) {
      buf[i] = 0xAAU;
    }
    rc = get_length(buf, 128U, &adv_len, &eaten);
    KAT_CHECK(rc == 0 && adv_len == 127U && eaten == 1U,
              "der_len_short_canonical_127");
    if (tr_append_rc(rc) || tr_append_u32(adv_len) || tr_append_u32(eaten)) {
      return 1;
    }
    g_passed++;
  }

  /* 2. der_len_long_1b_2b_canonical: 128 (0x81 0x80) and 256 (0x82 0x01 0x00) */
  {
    buf[0] = 0x81U;
    buf[1] = 0x80U;
    for (i = 2U; i < 130U; i++) {
      buf[i] = 0xBBU;
    }
    rc = get_length(buf, 130U, &adv_len, &eaten);
    KAT_CHECK(rc == 0 && adv_len == 128U && eaten == 2U,
              "der_len_long_1b_128");
    if (tr_append_rc(rc) || tr_append_u32(adv_len) || tr_append_u32(eaten)) {
      return 1;
    }

    buf[0] = 0x82U;
    buf[1] = 0x01U;
    buf[2] = 0x00U;
    for (i = 3U; i < 259U; i++) {
      buf[i] = 0xCCU;
    }
    rc = get_length(buf, 259U, &adv_len, &eaten);
    KAT_CHECK(rc == 0 && adv_len == 256U && eaten == 3U,
              "der_len_long_2b_256");
    if (tr_append_rc(rc) || tr_append_u32(adv_len) || tr_append_u32(eaten)) {
      return 1;
    }
    g_passed++;
  }

  /* 3. der_len_indefinite_rejected (catches mut_get_length_allow_indefinite) */
  {
    const u8 c_indef[3] = { 0x80U, 0x00U, 0x00U };
    rc = get_length(c_indef, 3U, &adv_len, &eaten);
    KAT_CHECK(rc < 0, "der_len_indefinite_rejected");
    if (tr_append_rc(rc)) {
      return 1;
    }
    g_passed++;
  }

  /* 4. der_len_nonminimal_1b_2b_3b_4b_rejected (catches mut_get_length_allow_nonminimal_1b) */
  {
    const u8 c3b[10] = { 0x83U, 0x00U, 0xFFU, 0xFFU, 0U, 0U, 0U, 0U, 0U, 0U };
    const u8 c4b[10] = { 0x84U, 0x00U, 0xFFU, 0xFFU, 0xFFU, 0U, 0U, 0U, 0U, 0U };

    memset(buf, 0, sizeof(buf));
    buf[0] = 0x81U;
    buf[1] = 0x7FU;
    rc = get_length(buf, 129U, &adv_len, &eaten);
    KAT_CHECK(rc < 0, "der_len_nonminimal_1b");
    if (tr_append_rc(rc)) {
      return 1;
    }

    memset(buf, 0, sizeof(buf));
    buf[0] = 0x82U;
    buf[1] = 0x00U;
    buf[2] = 0xFFU;
    rc = get_length(buf, 258U, &adv_len, &eaten);
    KAT_CHECK(rc < 0, "der_len_nonminimal_2b");
    if (tr_append_rc(rc)) {
      return 1;
    }

    rc = get_length(c3b, 10U, &adv_len, &eaten);
    KAT_CHECK(rc < 0, "der_len_nonminimal_3b");
    if (tr_append_rc(rc)) {
      return 1;
    }

    rc = get_length(c4b, 10U, &adv_len, &eaten);
    KAT_CHECK(rc < 0, "der_len_nonminimal_4b");
    if (tr_append_rc(rc)) {
      return 1;
    }
    g_passed++;
  }

  /* 5. der_len_overflow_and_5b_rejected (catches mut_get_length_allow_overflow) */
  {
    const u8 c5b[6] = { 0x85U, 0x01U, 0x00U, 0x00U, 0x00U, 0x00U };
    const u8 c_long_ovf[10] = { 0x81U, 0x80U, 0xBBU, 0xBBU, 0xBBU,
                                0xBBU, 0xBBU, 0xBBU, 0xBBU, 0xBBU };
    const u8 c_short_ovf[3] = { 0x05U, 0x01U, 0x02U };

    rc = get_length(c5b, 6U, &adv_len, &eaten);
    KAT_CHECK(rc < 0, "der_len_5b_rejected");
    if (tr_append_rc(rc)) {
      return 1;
    }

    rc = get_length(c_long_ovf, 10U, &adv_len, &eaten);
    KAT_CHECK(rc < 0, "der_len_long_overflow_rejected");
    if (tr_append_rc(rc)) {
      return 1;
    }

    rc = get_length(c_short_ovf, 3U, &adv_len, &eaten);
    KAT_CHECK(rc < 0, "der_len_short_overflow_rejected");
    if (tr_append_rc(rc)) {
      return 1;
    }
    g_passed++;
  }

  /* 6. der_id_len_valid_and_mismatch (catches mut_parse_id_len_skip_tag) */
  {
    const u8 seq3[5] = { 0x30U, 0x03U, 0x01U, 0x01U, 0xFFU };
    const u8 ctx0[5] = { 0xA0U, 0x03U, 0x02U, 0x01U, 0x02U };
    const u8 trunc[4] = { 0x30U, 0x03U, 0x01U, 0x01U };

    rc = parse_id_len(seq3, 5U, CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE,
                      &parsed, &clen);
    KAT_CHECK(rc == 0 && parsed == 2U && clen == 3U, "der_id_len_seq_ok");
    if (tr_append_rc(rc) || tr_append_u32(parsed) || tr_append_u32(clen)) {
      return 1;
    }

    rc = parse_id_len(ctx0, 5U, CLASS_CONTEXT_SPECIFIC, 0U, &parsed, &clen);
    KAT_CHECK(rc == 0 && parsed == 2U && clen == 3U, "der_id_len_ctx0_ok");
    if (tr_append_rc(rc) || tr_append_u32(parsed) || tr_append_u32(clen)) {
      return 1;
    }

    rc = parse_id_len(seq3, 5U, CLASS_UNIVERSAL, ASN1_TYPE_SET,
                      &parsed, &clen);
    KAT_CHECK(rc < 0, "der_id_len_wrong_type");
    if (tr_append_rc(rc)) {
      return 1;
    }

    rc = parse_id_len(seq3, 5U, CLASS_CONTEXT_SPECIFIC, ASN1_TYPE_SEQUENCE,
                      &parsed, &clen);
    KAT_CHECK(rc < 0, "der_id_len_wrong_class");
    if (tr_append_rc(rc)) {
      return 1;
    }

    rc = parse_id_len(trunc, 4U, CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE,
                      &parsed, &clen);
    KAT_CHECK(rc < 0, "der_id_len_truncated");
    if (tr_append_rc(rc)) {
      return 1;
    }
    g_passed++;
  }

  /* 7. der_integer_canonical_and_negative */
  {
    const u8 i0[3]    = { 0x02U, 0x01U, 0x00U };
    const u8 i127[3]  = { 0x02U, 0x01U, 0x7FU };
    const u8 i128[4]  = { 0x02U, 0x02U, 0x00U, 0x80U };
    const u8 ineg[3]  = { 0x02U, 0x01U, 0x80U };

    rc = parse_integer(i0, 3U, CLASS_UNIVERSAL, ASN1_TYPE_INTEGER,
                       &hdr_len, &data_len);
    KAT_CHECK(rc == 0 && hdr_len == 2U && data_len == 1U, "der_int_0");
    if (tr_append_rc(rc) || tr_append_u32(hdr_len) || tr_append_u32(data_len)) {
      return 1;
    }

    rc = parse_integer(i127, 3U, CLASS_UNIVERSAL, ASN1_TYPE_INTEGER,
                       &hdr_len, &data_len);
    KAT_CHECK(rc == 0 && hdr_len == 2U && data_len == 1U, "der_int_127");
    if (tr_append_rc(rc) || tr_append_u32(hdr_len) || tr_append_u32(data_len)) {
      return 1;
    }

    rc = parse_non_negative_integer(i128, 4U, CLASS_UNIVERSAL, ASN1_TYPE_INTEGER,
                                    &hdr_len, &data_len);
    KAT_CHECK(rc == 0 && hdr_len == 2U && data_len == 2U, "der_int_pos128");
    if (tr_append_rc(rc) || tr_append_u32(hdr_len) || tr_append_u32(data_len)) {
      return 1;
    }

    rc = parse_integer(ineg, 3U, CLASS_UNIVERSAL, ASN1_TYPE_INTEGER,
                       &hdr_len, &data_len);
    KAT_CHECK(rc == 0 && hdr_len == 2U && data_len == 1U, "der_int_neg128_signed");
    if (tr_append_rc(rc) || tr_append_u32(hdr_len) || tr_append_u32(data_len)) {
      return 1;
    }

    rc = parse_non_negative_integer(ineg, 3U, CLASS_UNIVERSAL, ASN1_TYPE_INTEGER,
                                    &hdr_len, &data_len);
    KAT_CHECK(rc < 0, "der_int_neg128_nonneg_rejected");
    if (tr_append_rc(rc)) {
      return 1;
    }
    g_passed++;
  }

  /* 8. der_integer_nonminimal_and_empty_rejected (catches mut_parse_integer_nonminimal) */
  {
    const u8 iempty[2] = { 0x02U, 0x00U };
    const u8 inonm0[4] = { 0x02U, 0x02U, 0x00U, 0x7FU };
    const u8 inonmf[4] = { 0x02U, 0x02U, 0xFFU, 0x80U };

    rc = parse_integer(iempty, 2U, CLASS_UNIVERSAL, ASN1_TYPE_INTEGER,
                       &hdr_len, &data_len);
    KAT_CHECK(rc < 0, "der_int_empty_rejected");
    if (tr_append_rc(rc)) {
      return 1;
    }

    rc = parse_integer(inonm0, 4U, CLASS_UNIVERSAL, ASN1_TYPE_INTEGER,
                       &hdr_len, &data_len);
    KAT_CHECK(rc < 0, "der_int_nonminimal_00_rejected");
    if (tr_append_rc(rc)) {
      return 1;
    }

    rc = parse_integer(inonmf, 4U, CLASS_UNIVERSAL, ASN1_TYPE_INTEGER,
                       &hdr_len, &data_len);
    KAT_CHECK(rc < 0, "der_int_nonminimal_ff_rejected");
    if (tr_append_rc(rc)) {
      return 1;
    }
    g_passed++;
  }

  /* 9. der_boolean_canonical_vs_noncanonical */
  {
    const u8 b_false[3] = { 0x01U, 0x01U, 0x00U };
    const u8 b_true[3]  = { 0x01U, 0x01U, 0xFFU };
    const u8 b_bad1[3]  = { 0x01U, 0x01U, 0x01U };
    const u8 b_bad42[3] = { 0x01U, 0x01U, 0x42U };
    const u8 b_short[2] = { 0x01U, 0x00U };

    rc = parse_boolean(b_false, 3U, &eaten);
    KAT_CHECK(rc == 0 && eaten == 3U, "der_bool_false");
    if (tr_append_rc(rc) || tr_append_u32(eaten)) {
      return 1;
    }

    rc = parse_boolean(b_true, 3U, &eaten);
    KAT_CHECK(rc == 0 && eaten == 3U, "der_bool_true");
    if (tr_append_rc(rc) || tr_append_u32(eaten)) {
      return 1;
    }

    rc = parse_boolean(b_bad1, 3U, &eaten);
    KAT_CHECK(rc < 0, "der_bool_01_rejected");
    if (tr_append_rc(rc)) {
      return 1;
    }

    rc = parse_boolean(b_bad42, 3U, &eaten);
    KAT_CHECK(rc < 0, "der_bool_42_rejected");
    if (tr_append_rc(rc)) {
      return 1;
    }

    rc = parse_boolean(b_short, 2U, &eaten);
    KAT_CHECK(rc < 0, "der_bool_short_rejected");
    if (tr_append_rc(rc)) {
      return 1;
    }
    g_passed++;
  }

  /* 10. der_null_exact_vs_bad */
  {
    const u8 n_ok[2]    = { 0x05U, 0x00U };
    const u8 n_len1[3]  = { 0x05U, 0x01U, 0x00U };
    const u8 n_trail[3] = { 0x05U, 0x00U, 0x00U };
    const u8 n_tag[2]   = { 0x04U, 0x00U };

    rc = parse_null(n_ok, 2U, &parsed);
    KAT_CHECK(rc == 0 && parsed == 2U, "der_null_ok");
    if (tr_append_rc(rc) || tr_append_u32(parsed)) {
      return 1;
    }

    rc = parse_null(n_len1, 3U, &parsed);
    KAT_CHECK(rc < 0, "der_null_len1_rejected");
    if (tr_append_rc(rc)) {
      return 1;
    }

    rc = parse_null(n_trail, 3U, &parsed);
    KAT_CHECK(rc < 0, "der_null_trailing_rejected");
    if (tr_append_rc(rc)) {
      return 1;
    }

    rc = parse_null(n_tag, 2U, &parsed);
    KAT_CHECK(rc < 0, "der_null_wrong_tag_rejected");
    if (tr_append_rc(rc)) {
      return 1;
    }
    g_passed++;
  }

  /* 11. utils_bufs_differ (catches mut_bufs_differ_skip_last) */
  {
    const u8 a[4]    = { 0x01U, 0x02U, 0x03U, 0x04U };
    const u8 eq[4]   = { 0x01U, 0x02U, 0x03U, 0x04U };
    const u8 d0[4]   = { 0x09U, 0x02U, 0x03U, 0x04U };
    const u8 d2[4]   = { 0x01U, 0x02U, 0x09U, 0x04U };
    const u8 d3[4]   = { 0x01U, 0x02U, 0x03U, 0x09U };

    rc = bufs_differ(a, eq, 4U);
    KAT_CHECK(rc == 0, "bufs_differ_equal");
    if (tr_append_rc(rc)) {
      return 1;
    }

    rc = bufs_differ(a, d0, 4U);
    KAT_CHECK(rc == 1, "bufs_differ_first");
    if (tr_append_rc(rc)) {
      return 1;
    }

    rc = bufs_differ(a, d2, 4U);
    KAT_CHECK(rc == 1, "bufs_differ_mid");
    if (tr_append_rc(rc)) {
      return 1;
    }

    rc = bufs_differ(a, d3, 4U);
    KAT_CHECK(rc == 1, "bufs_differ_last");
    if (tr_append_rc(rc)) {
      return 1;
    }

    rc = bufs_differ(a, d0, 0U);
    KAT_CHECK(rc == 0, "bufs_differ_zero");
    if (tr_append_rc(rc)) {
      return 1;
    }
    g_passed++;
  }

  /* 12. utils_time_comparable_u64 */
  {
    u64 t0 = time_components_to_comparable_u64(2025U, 1U, 1U, 0U, 0U, 0U);
    u64 t1 = time_components_to_comparable_u64(2025U, 1U, 1U, 0U, 0U, 1U);
    u64 t2 = time_components_to_comparable_u64(2025U, 12U, 31U, 23U, 59U, 59U);
    u64 t3 = time_components_to_comparable_u64(2030U, 6U, 15U, 12U, 30U, 45U);

    KAT_CHECK(t0 == 2226515357990912ULL, "time_u64_t0");
    KAT_CHECK(t1 == 2226515357990913ULL, "time_u64_t1");
    KAT_CHECK(t2 == 2226563107470139ULL, "time_u64_t2");
    KAT_CHECK(t3 == 2232034626641453ULL, "time_u64_t3");
    KAT_CHECK(t0 < t1 && t1 < t2 && t2 < t3, "time_u64_monotonic");
    if (tr_append_u64(t0) || tr_append_u64(t1) ||
        tr_append_u64(t2) || tr_append_u64(t3)) {
      return 1;
    }
    g_passed++;
  }

  return 0;
}

/* --------------------------------------------------------------------------
 * Group 2: x509_certs_valid (4 vectors) + P-384/SHA-384 Bridge + Tamper
 * -------------------------------------------------------------------------- */
static int record_cert_ctx(const cert_parsing_ctx *c) {
  if (tr_append_u32(c->tbs_start) || tr_append_u32(c->tbs_len) ||
      tr_append_u32((uint32_t)c->version) ||
      tr_append_u32(c->serial_start) || tr_append_u32(c->serial_len) ||
      tr_append_u32(c->tbs_sig_alg_start) || tr_append_u32(c->tbs_sig_alg_len) ||
      tr_append_u32(c->issuer_start) || tr_append_u32(c->issuer_len) ||
      tr_append_u64(c->not_before) || tr_append_u64(c->not_after) ||
      tr_append_u32(c->subject_start) || tr_append_u32(c->subject_len) ||
      tr_append_u32((uint32_t)c->subject_issuer_identical) ||
      tr_append_u32(c->spki_start) || tr_append_u32(c->spki_len) ||
      tr_append_u32(c->spki_pub_key_start) || tr_append_u32(c->spki_pub_key_len) ||
      tr_append_u32((uint32_t)c->spki_alg) ||
      tr_append_u32(c->sig_alg_start) || tr_append_u32(c->sig_alg_len) ||
      tr_append_u32((uint32_t)c->sig_alg) || tr_append_u32((uint32_t)c->hash_alg) ||
      tr_append_u32(c->sig_start) || tr_append_u32(c->sig_len) ||
      tr_append_u32((uint32_t)c->bc_critical) || tr_append_u32((uint32_t)c->ca_true) ||
      tr_append_u32((uint32_t)c->pathLenConstraint_set) ||
      tr_append_u32((uint32_t)c->has_keyUsage) ||
      tr_append_u32((uint32_t)c->keyCertSign_set) ||
      tr_append_u32((uint32_t)c->cRLSign_set) ||
      tr_append_u32((uint32_t)c->has_ski) ||
      tr_append_u32((uint32_t)c->has_eku) ||
      tr_append_u32((uint32_t)c->has_aki)) {
    return 1;
  }
  return 0;
}

static int test_group2_certs_valid(p384_point_t *out_root_Q) {
  u8 der[MAX_DER_BUF];
  u32 der_len = 0U;
  cert_parsing_ctx ctx;
  int rc;
  p384_point_t root_Q;
  p384_point_t leaf_Q;

  /* 13. cert_valid_ecdsa_p384_sha384_ca (519B, self-signed P-384/SHA-384) */
  {
    KAT_CHECK(hex_decode_var(HEX_CERT_P384_CA, der, MAX_DER_BUF, &der_len) == 0 &&
              der_len == 519U,
              "cert_p384_ca_decode");
    memset(&ctx, 0, sizeof(ctx));
    rc = parse_x509_cert(&ctx, der, der_len);
    KAT_CHECK(rc == 0, "cert_p384_ca_parse");
    KAT_CHECK(ctx.tbs_start == 4U && ctx.tbs_len == 396U, "cert_p384_ca_tbs");
    KAT_CHECK(ctx.version == 2U, "cert_p384_ca_ver");
    KAT_CHECK(ctx.serial_start == 15U && ctx.serial_len == 8U, "cert_p384_ca_serial");
    KAT_CHECK(ctx.tbs_sig_alg_start == 23U && ctx.tbs_sig_alg_len == 12U,
              "cert_p384_ca_tbs_sigalg");
    KAT_CHECK(ctx.issuer_start == 35U && ctx.issuer_len == 71U, "cert_p384_ca_issuer");
    KAT_CHECK(ctx.not_before == 2226515357990912ULL &&
              ctx.not_after == 2237510474268672ULL,
              "cert_p384_ca_validity");
    KAT_CHECK(ctx.subject_start == 138U && ctx.subject_len == 71U &&
              ctx.subject_issuer_identical == 1,
              "cert_p384_ca_subject");
    KAT_CHECK(ctx.spki_start == 209U && ctx.spki_len == 120U &&
              ctx.spki_pub_key_start == 229U && ctx.spki_pub_key_len == 100U &&
              ctx.spki_alg == SPKI_ALG_ECPUBKEY,
              "cert_p384_ca_spki");
    KAT_CHECK(ctx.spki_alg_params.ecpubkey.curve == CURVE_SECP384R1 &&
              ctx.spki_alg_params.ecpubkey.curve_order_bit_len == 384U &&
              ctx.spki_alg_params.ecpubkey.compression == 4 &&
              ctx.spki_alg_params.ecpubkey.ecc_raw_x_off == 233U &&
              ctx.spki_alg_params.ecpubkey.ecc_raw_x_len == 48U &&
              ctx.spki_alg_params.ecpubkey.ecc_raw_y_off == 281U &&
              ctx.spki_alg_params.ecpubkey.ecc_raw_y_len == 48U,
              "cert_p384_ca_ecpubkey");
    KAT_CHECK(ctx.sig_alg_start == 400U && ctx.sig_alg_len == 12U &&
              ctx.sig_alg == SIG_ALG_ECDSA && ctx.hash_alg == HASH_ALG_SHA384 &&
              ctx.sig_start == 412U && ctx.sig_len == 107U,
              "cert_p384_ca_sig");
    KAT_CHECK(ctx.sig_alg_params.ecdsa.r_raw_off == 419U &&
              ctx.sig_alg_params.ecdsa.r_raw_len == 49U &&
              ctx.sig_alg_params.ecdsa.s_raw_off == 470U &&
              ctx.sig_alg_params.ecdsa.s_raw_len == 49U,
              "cert_p384_ca_ecdsa_rs");
    KAT_CHECK(ctx.bc_critical == 1 && ctx.ca_true == 1 &&
              ctx.pathLenConstraint_set == 1 && ctx.has_keyUsage == 1 &&
              ctx.keyCertSign_set == 1 && ctx.cRLSign_set == 1 &&
              ctx.has_ski == 1 && ctx.has_eku == 0 && ctx.has_aki == 0,
              "cert_p384_ca_exts");

    if (extract_p384_spki_point(der, der_len, &ctx, HEX_CA_PUB_X, HEX_CA_PUB_Y,
                                &root_Q) != 0) {
      return 1;
    }
    if (verify_p384_sha384_sig(der, der_len, ctx.tbs_start, ctx.tbs_len,
                               ctx.sig_alg_params.ecdsa.r_raw_off,
                               ctx.sig_alg_params.ecdsa.r_raw_len,
                               ctx.sig_alg_params.ecdsa.s_raw_off,
                               ctx.sig_alg_params.ecdsa.s_raw_len,
                               root_Q, HEX_CA_TBS_SHA384, HEX_CA_SIG_R,
                               HEX_CA_SIG_S, "cert_p384_ca_ecdsa_verify") != 0) {
      return 1;
    }

    /* Negative tamper check 1: flip 1 bit in Root CA TBS -> verify must return 0 */
    {
      u8 bad_digest[48];
      u8 r_be48[48], s_be48[48];
      p384_sig_t sig;
      p384_bytes48_t d48;
      uint32_t bad_ok;

      der[ctx.tbs_start + 20U] ^= 0x01U;
      sha384_hash(der + ctx.tbs_start, ctx.tbs_len, bad_digest);
      der[ctx.tbs_start + 20U] ^= 0x01U;

      KAT_CHECK(parse_der_int_to_p384_sc(der, der_len,
                                         ctx.sig_alg_params.ecdsa.r_raw_off,
                                         ctx.sig_alg_params.ecdsa.r_raw_len,
                                         &sig.r, r_be48) == 0 &&
                parse_der_int_to_p384_sc(der, der_len,
                                         ctx.sig_alg_params.ecdsa.s_raw_off,
                                         ctx.sig_alg_params.ecdsa.s_raw_len,
                                         &sig.s, s_be48) == 0,
                "cert_p384_ca_tamper_rs");
      d48 = make_bytes48(bad_digest);
      bad_ok = p384_ecdsa_verify_digest(d48, sig, root_Q);
      KAT_CHECK(bad_ok == 0U, "cert_p384_ca_tamper_tbs_must_fail");
      if (tr_append_u32(bad_ok) != 0) {
        return 1;
      }
    }

    if (tr_append_rc(rc) || record_cert_ctx(&ctx)) {
      return 1;
    }
    *out_root_Q = root_Q;
    g_passed++;
  }

  /* 14. cert_valid_ecdsa_p384_sha384_leaf (567B, verified by Root CA SPKI) */
  {
    KAT_CHECK(hex_decode_var(HEX_CERT_P384_LEAF, der, MAX_DER_BUF, &der_len) == 0 &&
              der_len == 567U,
              "cert_p384_leaf_decode");
    memset(&ctx, 0, sizeof(ctx));
    rc = parse_x509_cert(&ctx, der, der_len);
    KAT_CHECK(rc == 0, "cert_p384_leaf_parse");
    KAT_CHECK(ctx.tbs_start == 4U && ctx.tbs_len == 446U, "cert_p384_leaf_tbs");
    KAT_CHECK(ctx.version == 2U, "cert_p384_leaf_ver");
    KAT_CHECK(ctx.serial_start == 15U && ctx.serial_len == 8U,
              "cert_p384_leaf_serial");
    KAT_CHECK(ctx.tbs_sig_alg_start == 23U && ctx.tbs_sig_alg_len == 12U,
              "cert_p384_leaf_tbs_sigalg");
    KAT_CHECK(ctx.issuer_start == 35U && ctx.issuer_len == 71U,
              "cert_p384_leaf_issuer");
    KAT_CHECK(ctx.not_before == 2226536832827392ULL &&
              ctx.not_after == 2229835367710720ULL,
              "cert_p384_leaf_validity");
    KAT_CHECK(ctx.subject_start == 138U && ctx.subject_len == 73U &&
              ctx.subject_issuer_identical == 0,
              "cert_p384_leaf_subject");
    KAT_CHECK(ctx.spki_start == 211U && ctx.spki_len == 120U &&
              ctx.spki_pub_key_start == 231U && ctx.spki_pub_key_len == 100U &&
              ctx.spki_alg == SPKI_ALG_ECPUBKEY,
              "cert_p384_leaf_spki");
    KAT_CHECK(ctx.spki_alg_params.ecpubkey.curve == CURVE_SECP384R1 &&
              ctx.spki_alg_params.ecpubkey.curve_order_bit_len == 384U &&
              ctx.spki_alg_params.ecpubkey.compression == 4 &&
              ctx.spki_alg_params.ecpubkey.ecc_raw_x_off == 235U &&
              ctx.spki_alg_params.ecpubkey.ecc_raw_x_len == 48U &&
              ctx.spki_alg_params.ecpubkey.ecc_raw_y_off == 283U &&
              ctx.spki_alg_params.ecpubkey.ecc_raw_y_len == 48U,
              "cert_p384_leaf_ecpubkey");
    KAT_CHECK(ctx.sig_alg_start == 450U && ctx.sig_alg_len == 12U &&
              ctx.sig_alg == SIG_ALG_ECDSA && ctx.hash_alg == HASH_ALG_SHA384 &&
              ctx.sig_start == 462U && ctx.sig_len == 105U,
              "cert_p384_leaf_sig");
    KAT_CHECK(ctx.sig_alg_params.ecdsa.r_raw_off == 469U &&
              ctx.sig_alg_params.ecdsa.r_raw_len == 48U &&
              ctx.sig_alg_params.ecdsa.s_raw_off == 519U &&
              ctx.sig_alg_params.ecdsa.s_raw_len == 48U,
              "cert_p384_leaf_ecdsa_rs");
    KAT_CHECK(ctx.bc_critical == 1 && ctx.ca_true == 0 &&
              ctx.pathLenConstraint_set == 0 && ctx.has_keyUsage == 1 &&
              ctx.keyCertSign_set == 0 && ctx.cRLSign_set == 0 &&
              ctx.has_ski == 1 && ctx.has_eku == 1 && ctx.has_aki == 1,
              "cert_p384_leaf_exts");

    /* Validate Leaf's own SPKI lies on P-384 */
    if (extract_p384_spki_point(der, der_len, &ctx, HEX_LEAF_PUB_X,
                                HEX_LEAF_PUB_Y, &leaf_Q) != 0) {
      return 1;
    }
    /* Verify Leaf signature against Root CA SPKI */
    if (verify_p384_sha384_sig(der, der_len, ctx.tbs_start, ctx.tbs_len,
                               ctx.sig_alg_params.ecdsa.r_raw_off,
                               ctx.sig_alg_params.ecdsa.r_raw_len,
                               ctx.sig_alg_params.ecdsa.s_raw_off,
                               ctx.sig_alg_params.ecdsa.s_raw_len,
                               root_Q, HEX_LEAF_TBS_SHA384, HEX_LEAF_SIG_R,
                               HEX_LEAF_SIG_S, "cert_p384_leaf_ecdsa_verify") != 0) {
      return 1;
    }

    /* Negative tamper check 2: flip 1 bit in Leaf sig.s and wrong-key check */
    {
      u8 digest[48];
      u8 r_be48[48], s_be48[48];
      p384_sig_t sig;
      p384_bytes48_t d48;
      uint32_t bad_sig_ok;
      uint32_t wrong_key_ok;

      sha384_hash(der + ctx.tbs_start, ctx.tbs_len, digest);
      d48 = make_bytes48(digest);
      KAT_CHECK(parse_der_int_to_p384_sc(der, der_len,
                                         ctx.sig_alg_params.ecdsa.r_raw_off,
                                         ctx.sig_alg_params.ecdsa.r_raw_len,
                                         &sig.r, r_be48) == 0 &&
                parse_der_int_to_p384_sc(der, der_len,
                                         ctx.sig_alg_params.ecdsa.s_raw_off,
                                         ctx.sig_alg_params.ecdsa.s_raw_len,
                                         &sig.s, s_be48) == 0,
                "cert_p384_leaf_tamper_rs");

      wrong_key_ok = p384_ecdsa_verify_digest(d48, sig, leaf_Q);
      KAT_CHECK(wrong_key_ok == 0U, "cert_p384_leaf_wrong_key_must_fail");

      sig.s = p384_sc_add(sig.s, p384_sc_one());
      bad_sig_ok = p384_ecdsa_verify_digest(d48, sig, root_Q);
      KAT_CHECK(bad_sig_ok == 0U, "cert_p384_leaf_tamper_sig_must_fail");
      if (tr_append_u32(wrong_key_ok) || tr_append_u32(bad_sig_ok)) {
        return 1;
      }
    }

    if (tr_append_rc(rc) || record_cert_ctx(&ctx)) {
      return 1;
    }
    g_passed++;
  }

  /* 15. cert_valid_ecdsa_p256_sha256 (325B) */
  {
    KAT_CHECK(hex_decode_var(HEX_CERT_P256, der, MAX_DER_BUF, &der_len) == 0 &&
              der_len == 325U,
              "cert_p256_decode");
    memset(&ctx, 0, sizeof(ctx));
    rc = parse_x509_cert(&ctx, der, der_len);
    KAT_CHECK(rc == 0, "cert_p256_parse");
    KAT_CHECK(ctx.tbs_start == 4U && ctx.tbs_len == 235U &&
              ctx.version == 2U && ctx.serial_start == 14U &&
              ctx.serial_len == 4U && ctx.tbs_sig_alg_start == 18U &&
              ctx.tbs_sig_alg_len == 12U && ctx.issuer_start == 30U &&
              ctx.issuer_len == 43U &&
              ctx.not_before == 2226515357990912ULL &&
              ctx.not_after == 2228714381246464ULL &&
              ctx.subject_start == 105U && ctx.subject_len == 43U &&
              ctx.subject_issuer_identical == 1,
              "cert_p256_core_fields");
    KAT_CHECK(ctx.spki_start == 148U && ctx.spki_len == 91U &&
              ctx.spki_pub_key_start == 171U && ctx.spki_pub_key_len == 68U &&
              ctx.spki_alg == SPKI_ALG_ECPUBKEY &&
              ctx.spki_alg_params.ecpubkey.curve == CURVE_SECP256R1 &&
              ctx.spki_alg_params.ecpubkey.curve_order_bit_len == 256U &&
              ctx.spki_alg_params.ecpubkey.compression == 4 &&
              ctx.spki_alg_params.ecpubkey.ecc_raw_x_off == 175U &&
              ctx.spki_alg_params.ecpubkey.ecc_raw_x_len == 32U &&
              ctx.spki_alg_params.ecpubkey.ecc_raw_y_off == 207U &&
              ctx.spki_alg_params.ecpubkey.ecc_raw_y_len == 32U,
              "cert_p256_spki");
    KAT_CHECK(bytes_eq_hex(der + 175U, 32U, HEX_P256_PUB_X) &&
              bytes_eq_hex(der + 207U, 32U, HEX_P256_PUB_Y),
              "cert_p256_xy_bytes");
    KAT_CHECK(ctx.sig_alg_start == 239U && ctx.sig_alg_len == 12U &&
              ctx.sig_alg == SIG_ALG_ECDSA && ctx.hash_alg == HASH_ALG_SHA256 &&
              ctx.sig_start == 251U && ctx.sig_len == 74U &&
              ctx.sig_alg_params.ecdsa.r_raw_off == 258U &&
              ctx.sig_alg_params.ecdsa.r_raw_len == 32U &&
              ctx.sig_alg_params.ecdsa.s_raw_off == 292U &&
              ctx.sig_alg_params.ecdsa.s_raw_len == 33U,
              "cert_p256_sig");
    KAT_CHECK(ctx.bc_critical == 0 && ctx.ca_true == 0 &&
              ctx.pathLenConstraint_set == 0 && ctx.has_keyUsage == 0 &&
              ctx.keyCertSign_set == 0 && ctx.cRLSign_set == 0 &&
              ctx.has_ski == 0 && ctx.has_eku == 0 && ctx.has_aki == 0,
              "cert_p256_exts");

    if (tr_append_rc(rc) || record_cert_ctx(&ctx)) {
      return 1;
    }
    g_passed++;
  }

  /* 16. cert_valid_ed25519 (267B) */
  {
    KAT_CHECK(hex_decode_var(HEX_CERT_ED25519, der, MAX_DER_BUF, &der_len) == 0 &&
              der_len == 267U,
              "cert_ed25519_decode");
    memset(&ctx, 0, sizeof(ctx));
    rc = parse_x509_cert(&ctx, der, der_len);
    KAT_CHECK(rc == 0, "cert_ed25519_parse");
    KAT_CHECK(ctx.tbs_start == 4U && ctx.tbs_len == 189U &&
              ctx.version == 2U && ctx.serial_start == 14U &&
              ctx.serial_len == 4U && ctx.tbs_sig_alg_start == 18U &&
              ctx.tbs_sig_alg_len == 7U && ctx.issuer_start == 25U &&
              ctx.issuer_len == 46U &&
              ctx.not_before == 2226515357990912ULL &&
              ctx.not_after == 2228714381246464ULL &&
              ctx.subject_start == 103U && ctx.subject_len == 46U &&
              ctx.subject_issuer_identical == 1,
              "cert_ed25519_core_fields");
    KAT_CHECK(ctx.spki_start == 149U && ctx.spki_len == 44U &&
              ctx.spki_pub_key_start == 158U && ctx.spki_pub_key_len == 35U &&
              ctx.spki_alg == SPKI_ALG_ED25519 &&
              ctx.spki_alg_params.ed25519.ed25519_raw_pub_off == 161U &&
              ctx.spki_alg_params.ed25519.ed25519_raw_pub_len == 32U,
              "cert_ed25519_spki");
    KAT_CHECK(bytes_eq_hex(der + 161U, 32U, HEX_ED25519_PUB),
              "cert_ed25519_pub_bytes");
    KAT_CHECK(ctx.sig_alg_start == 193U && ctx.sig_alg_len == 7U &&
              ctx.sig_alg == SIG_ALG_ED25519 && ctx.hash_alg == HASH_ALG_SHA512 &&
              ctx.sig_start == 200U && ctx.sig_len == 67U &&
              ctx.sig_alg_params.ed25519.r_raw_off == 203U &&
              ctx.sig_alg_params.ed25519.r_raw_len == 32U &&
              ctx.sig_alg_params.ed25519.s_raw_off == 235U &&
              ctx.sig_alg_params.ed25519.s_raw_len == 32U,
              "cert_ed25519_sig");
    KAT_CHECK(bytes_eq_hex(der + 203U, 64U, HEX_ED25519_SIG),
              "cert_ed25519_sig_bytes");
    KAT_CHECK(ctx.bc_critical == 0 && ctx.ca_true == 0 &&
              ctx.pathLenConstraint_set == 0 && ctx.has_keyUsage == 0 &&
              ctx.keyCertSign_set == 0 && ctx.cRLSign_set == 0 &&
              ctx.has_ski == 0 && ctx.has_eku == 0 && ctx.has_aki == 0,
              "cert_ed25519_exts");

    if (tr_append_rc(rc) || record_cert_ctx(&ctx)) {
      return 1;
    }
    g_passed++;
  }

  return 0;
}

/* --------------------------------------------------------------------------
 * Group 3: x509_certs_invalid (8 vectors)
 * -------------------------------------------------------------------------- */
static int check_invalid_cert(const char *hex, u32 expected_len,
                              const char *label) {
  u8 der[MAX_DER_BUF];
  u32 der_len = 0U;
  cert_parsing_ctx ctx;
  int rc;

  KAT_CHECK(hex_decode_var(hex, der, MAX_DER_BUF, &der_len) == 0 &&
            der_len == expected_len,
            label);
  memset(&ctx, 0, sizeof(ctx));
  rc = parse_x509_cert(&ctx, der, der_len);
  KAT_CHECK(rc < 0, label);
  if (tr_append_rc(rc)) {
    return 1;
  }
  g_passed++;
  return 0;
}

static int test_group3_certs_invalid(void) {
  /* 17. trailing bytes (catches mut_cert_skip_trailing_check) */
  if (check_invalid_cert(HEX_CERT_INV_TRAILING, 520U,
                         "cert_invalid_trailing_bytes") != 0) {
    return 1;
  }
  /* 18. version v2 */
  if (check_invalid_cert(HEX_CERT_INV_VERSION_V2, 519U,
                         "cert_invalid_version_v2") != 0) {
    return 1;
  }
  /* 19. sigAlg mismatch (catches mut_cert_skip_sig_alg_match) */
  if (check_invalid_cert(HEX_CERT_INV_SIGALG_MISMATCH, 519U,
                         "cert_invalid_sigalg_mismatch") != 0) {
    return 1;
  }
  /* 20. indefinite length 0x80 */
  if (check_invalid_cert(HEX_CERT_INV_INDEF_LEN, 519U,
                         "cert_invalid_indefinite_length") != 0) {
    return 1;
  }
  /* 21. non-minimal length 0x81 0x03 */
  if (check_invalid_cert(HEX_CERT_INV_NONMIN_LEN, 520U,
                         "cert_invalid_nonminimal_length") != 0) {
    return 1;
  }
  /* 22. truncated */
  if (check_invalid_cert(HEX_CERT_INV_TRUNCATED, 509U,
                         "cert_invalid_truncated") != 0) {
    return 1;
  }
  /* 23. non-canonical boolean 0x01 */
  if (check_invalid_cert(HEX_CERT_INV_NONCANON_BOOL, 519U,
                         "cert_invalid_noncanonical_boolean_ext") != 0) {
    return 1;
  }
  /* 24. inverted validity notBefore > notAfter */
  if (check_invalid_cert(HEX_CERT_INV_VALIDITY, 519U,
                         "cert_invalid_notbefore_after_notafter") != 0) {
    return 1;
  }
  return 0;
}

/* --------------------------------------------------------------------------
 * Group 4: x509_crls (5 vectors) + P-384/SHA-384 CRL Bridge + Tamper
 * -------------------------------------------------------------------------- */
static int record_crl_ctx(const crl_parsing_ctx *c) {
  if (tr_append_u32(c->tbs_start) || tr_append_u32(c->tbs_len) ||
      tr_append_u32((uint32_t)c->version) ||
      tr_append_u32(c->tbs_sig_alg_start) || tr_append_u32(c->tbs_sig_alg_len) ||
      tr_append_u32(c->issuer_start) || tr_append_u32(c->issuer_len) ||
      tr_append_u32((uint32_t)c->has_revoked_certs) ||
      tr_append_u32((uint32_t)c->has_aki) ||
      tr_append_u32((uint32_t)c->has_crlnumber) ||
      tr_append_u32(c->crlnumber_start) || tr_append_u32(c->crlnumber_len) ||
      tr_append_u32(c->sig_alg_start) || tr_append_u32(c->sig_alg_len) ||
      tr_append_u32((uint32_t)c->sig_alg) || tr_append_u32((uint32_t)c->hash_alg) ||
      tr_append_u32(c->sig_start) || tr_append_u32(c->sig_len)) {
    return 1;
  }
  return 0;
}

static int check_invalid_crl(const char *hex, u32 expected_len,
                             const char *label) {
  u8 der[MAX_DER_BUF];
  u32 der_len = 0U;
  crl_parsing_ctx ctx;
  int rc;

  KAT_CHECK(hex_decode_var(hex, der, MAX_DER_BUF, &der_len) == 0 &&
            der_len == expected_len,
            label);
  memset(&ctx, 0, sizeof(ctx));
  rc = parse_x509_crl(&ctx, der, der_len);
  KAT_CHECK(rc < 0, label);
  if (tr_append_rc(rc)) {
    return 1;
  }
  g_passed++;
  return 0;
}

static int test_group4_crls(p384_point_t root_Q) {
  u8 der[MAX_DER_BUF];
  u32 der_len = 0U;
  crl_parsing_ctx ctx;
  int rc;

  /* 25. crl_valid_v2_p384_with_revoked (319B) */
  {
    KAT_CHECK(hex_decode_var(HEX_CRL_VALID_WITH_REVOKED, der, MAX_DER_BUF,
                             &der_len) == 0 && der_len == 319U,
              "crl1_decode");
    memset(&ctx, 0, sizeof(ctx));
    rc = parse_x509_crl(&ctx, der, der_len);
    KAT_CHECK(rc == 0, "crl1_parse");
    KAT_CHECK(ctx.tbs_start == 4U && ctx.tbs_len == 197U &&
              ctx.version == 1U &&
              ctx.tbs_sig_alg_start == 10U && ctx.tbs_sig_alg_len == 12U &&
              ctx.issuer_start == 22U && ctx.issuer_len == 71U &&
              ctx.has_revoked_certs == 1 && ctx.has_aki == 1 &&
              ctx.has_crlnumber == 1 && ctx.crlnumber_start == 200U &&
              ctx.crlnumber_len == 1U &&
              ctx.sig_alg_start == 201U && ctx.sig_alg_len == 12U &&
              ctx.sig_alg == SIG_ALG_ECDSA && ctx.hash_alg == HASH_ALG_SHA384 &&
              ctx.sig_start == 213U && ctx.sig_len == 106U &&
              ctx.sig_alg_params.ecdsa.r_raw_off == 220U &&
              ctx.sig_alg_params.ecdsa.r_raw_len == 49U &&
              ctx.sig_alg_params.ecdsa.s_raw_off == 271U &&
              ctx.sig_alg_params.ecdsa.s_raw_len == 48U,
              "crl1_ctx_fields");

    if (verify_p384_sha384_sig(der, der_len, ctx.tbs_start, ctx.tbs_len,
                               ctx.sig_alg_params.ecdsa.r_raw_off,
                               ctx.sig_alg_params.ecdsa.r_raw_len,
                               ctx.sig_alg_params.ecdsa.s_raw_off,
                               ctx.sig_alg_params.ecdsa.s_raw_len,
                               root_Q, HEX_CRL1_TBS_SHA384, HEX_CRL1_SIG_R,
                               HEX_CRL1_SIG_S, "crl1_p384_verify") != 0) {
      return 1;
    }

    /* Negative tamper check 3: flip 1 bit in CRL TBS */
    {
      u8 bad_digest[48];
      u8 r_be48[48], s_be48[48];
      p384_sig_t sig;
      p384_bytes48_t d48;
      uint32_t bad_ok;

      der[ctx.tbs_start + 10U] ^= 0x80U;
      sha384_hash(der + ctx.tbs_start, ctx.tbs_len, bad_digest);
      der[ctx.tbs_start + 10U] ^= 0x80U;

      KAT_CHECK(parse_der_int_to_p384_sc(der, der_len,
                                         ctx.sig_alg_params.ecdsa.r_raw_off,
                                         ctx.sig_alg_params.ecdsa.r_raw_len,
                                         &sig.r, r_be48) == 0 &&
                parse_der_int_to_p384_sc(der, der_len,
                                         ctx.sig_alg_params.ecdsa.s_raw_off,
                                         ctx.sig_alg_params.ecdsa.s_raw_len,
                                         &sig.s, s_be48) == 0,
                "crl1_tamper_rs");
      d48 = make_bytes48(bad_digest);
      bad_ok = p384_ecdsa_verify_digest(d48, sig, root_Q);
      KAT_CHECK(bad_ok == 0U, "crl1_tamper_tbs_must_fail");
      if (tr_append_u32(bad_ok)) {
        return 1;
      }
    }

    if (tr_append_rc(rc) || record_crl_ctx(&ctx)) {
      return 1;
    }
    g_passed++;
  }

  /* 26. crl_valid_v2_p384_no_revoked (290B) */
  {
    KAT_CHECK(hex_decode_var(HEX_CRL_VALID_NO_REVOKED, der, MAX_DER_BUF,
                             &der_len) == 0 && der_len == 290U,
              "crl2_decode");
    memset(&ctx, 0, sizeof(ctx));
    rc = parse_x509_crl(&ctx, der, der_len);
    KAT_CHECK(rc == 0, "crl2_parse");
    KAT_CHECK(ctx.tbs_start == 4U && ctx.tbs_len == 168U &&
              ctx.version == 1U &&
              ctx.tbs_sig_alg_start == 10U && ctx.tbs_sig_alg_len == 12U &&
              ctx.issuer_start == 22U && ctx.issuer_len == 71U &&
              ctx.has_revoked_certs == 0 && ctx.has_aki == 1 &&
              ctx.has_crlnumber == 1 && ctx.crlnumber_start == 171U &&
              ctx.crlnumber_len == 1U &&
              ctx.sig_alg_start == 172U && ctx.sig_alg_len == 12U &&
              ctx.sig_alg == SIG_ALG_ECDSA && ctx.hash_alg == HASH_ALG_SHA384 &&
              ctx.sig_start == 184U && ctx.sig_len == 106U &&
              ctx.sig_alg_params.ecdsa.r_raw_off == 191U &&
              ctx.sig_alg_params.ecdsa.r_raw_len == 48U &&
              ctx.sig_alg_params.ecdsa.s_raw_off == 241U &&
              ctx.sig_alg_params.ecdsa.s_raw_len == 49U,
              "crl2_ctx_fields");

    if (verify_p384_sha384_sig(der, der_len, ctx.tbs_start, ctx.tbs_len,
                               ctx.sig_alg_params.ecdsa.r_raw_off,
                               ctx.sig_alg_params.ecdsa.r_raw_len,
                               ctx.sig_alg_params.ecdsa.s_raw_off,
                               ctx.sig_alg_params.ecdsa.s_raw_len,
                               root_Q, HEX_CRL2_TBS_SHA384, HEX_CRL2_SIG_R,
                               HEX_CRL2_SIG_S, "crl2_p384_verify") != 0) {
      return 1;
    }

    if (tr_append_rc(rc) || record_crl_ctx(&ctx)) {
      return 1;
    }
    g_passed++;
  }

  /* 27. crl_invalid_trailing_bytes (catches mut_crl_skip_trailing_check) */
  if (check_invalid_crl(HEX_CRL_INV_TRAILING, 320U,
                        "crl_invalid_trailing_bytes") != 0) {
    return 1;
  }
  /* 28. crl_invalid_sigalg_mismatch */
  if (check_invalid_crl(HEX_CRL_INV_SIGALG, 319U,
                        "crl_invalid_sigalg_mismatch") != 0) {
    return 1;
  }
  /* 29. crl_invalid_thisupdate_ge_nextupdate */
  if (check_invalid_crl(HEX_CRL_INV_VALIDITY, 290U,
                        "crl_invalid_thisupdate_ge_nextupdate") != 0) {
    return 1;
  }
  return 0;
}

/* --------------------------------------------------------------------------
 * Group 5: relaxed_stream_and_null (4 vectors)
 * -------------------------------------------------------------------------- */
static int test_group5_relaxed_and_null(void) {
  u8 der[MAX_DER_BUF];
  u32 der_len = 0U;
  cert_parsing_ctx cctx;
  crl_parsing_ctx rctx;
  u32 eaten = 0U, adv = 0U, parsed = 0U, clen = 0U;
  int rc;

  /* 30. relaxed_cert_with_trailing_bytes (catches mut_relaxed_bad_eaten) */
  {
    KAT_CHECK(hex_decode_var(HEX_RELAXED_CERT, der, MAX_DER_BUF, &der_len) == 0 &&
              der_len == 523U,
              "relaxed_cert_decode");
    memset(&cctx, 0, sizeof(cctx));
    eaten = 0U;
    rc = parse_x509_cert_relaxed(&cctx, der, der_len, &eaten);
    KAT_CHECK(rc == 0 && eaten == 519U, "relaxed_cert_eaten_519");
    KAT_CHECK(cctx.tbs_start == 4U && cctx.tbs_len == 396U &&
              cctx.sig_alg == SIG_ALG_ECDSA && cctx.hash_alg == HASH_ALG_SHA384,
              "relaxed_cert_ctx");
    if (tr_append_rc(rc) || tr_append_u32(eaten)) {
      return 1;
    }
    g_passed++;
  }

  /* 31. relaxed_crl_with_trailing_bytes (catches mut_relaxed_bad_eaten) */
  {
    KAT_CHECK(hex_decode_var(HEX_RELAXED_CRL, der, MAX_DER_BUF, &der_len) == 0 &&
              der_len == 323U,
              "relaxed_crl_decode");
    memset(&rctx, 0, sizeof(rctx));
    eaten = 0U;
    rc = parse_x509_crl_relaxed(&rctx, der, der_len, &eaten);
    KAT_CHECK(rc == 0 && eaten == 319U, "relaxed_crl_eaten_319");
    KAT_CHECK(rctx.tbs_start == 4U && rctx.tbs_len == 197U &&
              rctx.sig_alg == SIG_ALG_ECDSA && rctx.hash_alg == HASH_ALG_SHA384,
              "relaxed_crl_ctx");
    if (tr_append_rc(rc) || tr_append_u32(eaten)) {
      return 1;
    }
    g_passed++;
  }

  /* 32. relaxed_non_sequence_returns_1 */
  {
    const u8 non_seq[3] = { 0x02U, 0x01U, 0x00U };
    memset(&cctx, 0, sizeof(cctx));
    eaten = 0xDEADBEEFU;
    rc = parse_x509_cert_relaxed(&cctx, non_seq, 3U, &eaten);
    KAT_CHECK(rc == 1, "relaxed_cert_non_seq_rc_1");
    if (tr_append_rc(rc)) {
      return 1;
    }

    memset(&rctx, 0, sizeof(rctx));
    eaten = 0xDEADBEEFU;
    rc = parse_x509_crl_relaxed(&rctx, non_seq, 3U, &eaten);
    KAT_CHECK(rc == 1, "relaxed_crl_non_seq_rc_1");
    if (tr_append_rc(rc)) {
      return 1;
    }
    g_passed++;
  }

  /* 33. null_pointer_defensive_checks (all 17 manifest API calls) */
  {
    const u8 dummy[2] = { 0x30U, 0x00U };
    int rcs[17];
    u32 i;

    memset(&cctx, 0, sizeof(cctx));
    memset(&rctx, 0, sizeof(rctx));

    rcs[0]  = parse_x509_cert(NULL, dummy, 2U);
    rcs[1]  = parse_x509_cert(&cctx, NULL, 2U);
    rcs[2]  = parse_x509_cert(&cctx, dummy, 0U);
    rcs[3]  = parse_x509_crl(NULL, dummy, 2U);
    rcs[4]  = parse_x509_crl(&rctx, NULL, 2U);
    rcs[5]  = parse_x509_crl(&rctx, dummy, 0U);
    rcs[6]  = parse_x509_cert_relaxed(NULL, dummy, 2U, &eaten);
    rcs[7]  = parse_x509_cert_relaxed(&cctx, NULL, 2U, &eaten);
    rcs[8]  = parse_x509_cert_relaxed(&cctx, dummy, 0U, &eaten);
    rcs[9]  = parse_x509_cert_relaxed(&cctx, dummy, 2U, NULL);
    rcs[10] = parse_x509_crl_relaxed(NULL, dummy, 2U, &eaten);
    rcs[11] = parse_x509_crl_relaxed(&rctx, NULL, 2U, &eaten);
    rcs[12] = parse_x509_crl_relaxed(&rctx, dummy, 0U, &eaten);
    rcs[13] = parse_x509_crl_relaxed(&rctx, dummy, 2U, NULL);
    rcs[14] = get_length(NULL, 2U, &adv, &eaten);
    rcs[15] = get_length(dummy, 0U, &adv, &eaten);
    rcs[16] = parse_id_len(NULL, 2U, CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE,
                           &parsed, &clen);

    for (i = 0U; i < 17U; i++) {
      KAT_CHECK(rcs[i] < 0, "null_pointer_defensive_check");
      if (tr_append_rc(rcs[i])) {
        return 1;
      }
    }
    g_passed++;
  }

  return 0;
}

/* --------------------------------------------------------------------------
 * Hardening & Mutant-Sensitivity Invariants
 * -------------------------------------------------------------------------- */
static int test_hardening_invariants(void) {
  u8 der[MAX_DER_BUF];
  u32 der_len = 0U;
  cert_parsing_ctx cctx;
  crl_parsing_ctx rctx;
  int rc;

  /* (h1) Trailing byte INSIDE outer Certificate SEQUENCE (kills len != eaten bypass) */
  {
    KAT_CHECK(hex_decode_var(HEX_CERT_P384_CA, der, MAX_DER_BUF - 1U, &der_len) == 0 &&
              der_len == 519U,
              "hard_h1_decode");
    KAT_CHECK(der[0] == 0x30U && der[1] == 0x82U && der[2] == 0x02U && der[3] == 0x03U,
              "hard_h1_hdr");
    der[3] = 0x04U;
    der[519] = 0x00U;
    memset(&cctx, 0, sizeof(cctx));
    rc = parse_x509_cert(&cctx, der, 520U);
    KAT_CHECK(rc < 0, "hard_h1_cert_inner_trailing_rejected");
    if (tr_append_rc(rc)) {
      return 1;
    }
  }

  /* (h2) Trailing byte INSIDE outer CRL SEQUENCE (kills len != eaten bypass) */
  {
    KAT_CHECK(hex_decode_var(HEX_CRL_VALID_WITH_REVOKED, der, MAX_DER_BUF - 1U,
                             &der_len) == 0 && der_len == 319U,
              "hard_h2_decode");
    KAT_CHECK(der[0] == 0x30U && der[1] == 0x82U && der[2] == 0x01U && der[3] == 0x3BU,
              "hard_h2_hdr");
    der[3] = 0x3CU;
    der[319] = 0x00U;
    memset(&rctx, 0, sizeof(rctx));
    rc = parse_x509_crl(&rctx, der, 320U);
    KAT_CHECK(rc < 0, "hard_h2_crl_inner_trailing_rejected");
    if (tr_append_rc(rc)) {
      return 1;
    }
  }

  /* (h3) Non-minimal 1-byte length 0x81 0x00 rejected */
  {
    const u8 nm0[2] = { 0x81U, 0x00U };
    u32 adv = 0U, eaten = 0U;
    rc = get_length(nm0, 2U, &adv, &eaten);
    KAT_CHECK(rc < 0, "hard_h3_nonminimal_0x81_0x00");
    if (tr_append_rc(rc)) {
      return 1;
    }
  }

  return 0;
}

int main(void) {
  p384_point_t root_Q;
  uint8_t summary_sha384[48];
  uint32_t i;

  if (test_group1_der_primitives() != 0) {
    return 1;
  }
  if (test_group2_certs_valid(&root_Q) != 0) {
    return 1;
  }
  if (test_group3_certs_invalid() != 0) {
    return 1;
  }
  if (test_group4_crls(root_Q) != 0) {
    return 1;
  }
  if (test_group5_relaxed_and_null() != 0) {
    return 1;
  }
  if (test_hardening_invariants() != 0) {
    return 1;
  }

  if (g_passed != 33U) {
    fprintf(stderr, "KAT FAILURE: count mismatch %u != 33\n", (unsigned)g_passed);
    return 1;
  }

  sha384_hash(g_transcript, g_transcript_len, summary_sha384);
  printf("KAT_SUMMARY_DIGEST=");
  for (i = 0U; i < 32U; i++) {
    printf("%02x", (unsigned)summary_sha384[i]);
  }
  printf("\nALL_KATS_PASSED (%u/33)\n", (unsigned)g_passed);
  return 0;
}
