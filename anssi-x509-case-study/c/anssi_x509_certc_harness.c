/* fc-certc Translation-Validation & 3-Architecture Certification Harness for
 * Case Study #12: ANSSI x509-parser Certification (ITU-T X.690 DER + RFC 5280
 * X.509v3 Certificate & X.509v2 CRL Parsing).
 *
 * Standalone single-TU ISO C99 certification harness (explicitly distinct from
 * the 20k-LOC multi-TU ANSSI x509-parser production library in c/x509-*.c):
 *   - ZERO struct-by-value passing or returning (pointer/scalar parameters only),
 *   - ZERO 2D arrays (flat 1D buffers for CertifiedEvaLower),
 *   - ZERO short-circuit && / || inside if statements (split for CilClightBridge_core),
 *   - ZERO __uint128_t, ZERO dynamic allocation, ZERO pointer-aliasing casts,
 *   - Closed zero-axiom ACSL contracts (requires/ensures/assigns) checked by Eva,
 *   - Signed int32_t buffer lengths with explicit slice-bound guards so Rocq
 *     CertifiedEvaRelChecker certifies every helper, DER primitive, core X.509
 *     cert/CRL parser, relaxed wrapper, and main via PRRemGe/PRSubDef invariants,
 *   - Explicitly zero-initialized local scratch buffers for clean Eva (--slevel 256),
 *   - Mirrors strict DER length/tag/integer/boolean/NULL/UTCTime/bufs_differ codecs
 *     plus X.509v3 certificate & X.509v2 CRL outer SEQUENCE, version, trailing-byte,
 *     validity-order, extension-boolean, sigAlg-match, and relaxed-stream checks
 *     over concrete manifest DER vectors from reference/ANSSI_X509_MANIFEST.json,
 *   - Rocq CilClightBridge_core + CertifiedEvaRelChecker + CompCert 3.18 parity
 *     across x86_64-linux, aarch64-linux, and riscv64-linux.
 *
 * Emits: CERTC_DIGEST=<8-hex>
 */
#include <stdint.h>

/*@ assigns \nothing; */
extern int putchar(int c);

/* Pure scalar helpers verified by Rocq CertifiedEvaRelChecker post-fixpoint check */

/*@
  requires 0 <= hdr_len <= 1024;
  requires 0 <= content_len <= 65536;
  ensures 0 <= \result <= 66560;
*/
int32_t x509_tlv_total_bytes(int32_t hdr_len, int32_t content_len) {
  int32_t total = hdr_len + content_len;
  return total;
}

/*@
  requires 0 <= content_len <= 16777215;
  ensures 1 <= \result <= 4;
*/
int32_t x509_der_len_header_bytes(int32_t content_len) {
  if (content_len < 128) {
    return 1;
  }
  if (content_len < 256) {
    return 2;
  }
  if (content_len < 65536) {
    return 3;
  }
  return 4;
}

/*@
  requires 0 <= start_off <= 65536;
  requires 0 <= slice_len <= 65536;
  ensures 0 <= \result <= 131072;
*/
int32_t x509_slice_end_offset(int32_t start_off, int32_t slice_len) {
  int32_t end_off = start_off + slice_len;
  return end_off;
}

#define CERTC_CLASS_UNIVERSAL        0U
#define CERTC_CLASS_CONTEXT_SPECIFIC 2U

#define CERTC_ASN1_BOOLEAN           0x01U
#define CERTC_ASN1_INTEGER           0x02U
#define CERTC_ASN1_BIT_STRING        0x03U
#define CERTC_ASN1_OCTET_STRING      0x04U
#define CERTC_ASN1_NULL              0x05U
#define CERTC_ASN1_OID               0x06U
#define CERTC_ASN1_SEQUENCE          0x10U
#define CERTC_ASN1_UTCTIME           0x17U

typedef struct {
  uint32_t tbs_start;
  uint32_t tbs_len;
  uint32_t version;
  uint32_t serial_start;
  uint32_t serial_len;
  uint32_t tbs_sig_alg_start;
  uint32_t tbs_sig_alg_len;
  uint32_t issuer_start;
  uint32_t issuer_len;
  uint64_t not_before;
  uint64_t not_after;
  uint32_t subject_start;
  uint32_t subject_len;
  uint32_t subject_issuer_identical;
  uint32_t spki_start;
  uint32_t spki_len;
  uint32_t spki_pub_key_start;
  uint32_t spki_pub_key_len;
  uint32_t sig_alg_start;
  uint32_t sig_alg_len;
  uint32_t sig_start;
  uint32_t sig_len;
} certc_cert_summary_t;

typedef struct {
  uint32_t tbs_start;
  uint32_t tbs_len;
  uint32_t version;
  uint32_t tbs_sig_alg_start;
  uint32_t tbs_sig_alg_len;
  uint32_t issuer_start;
  uint32_t issuer_len;
  uint64_t this_update;
  uint64_t next_update;
  uint32_t has_revoked_certs;
  uint32_t sig_alg_start;
  uint32_t sig_alg_len;
  uint32_t sig_start;
  uint32_t sig_len;
} certc_crl_summary_t;

static const uint8_t VEC_CERT_P384_CA[519] = {
  0x30U, 0x82U, 0x02U, 0x03U, 0x30U, 0x82U, 0x01U, 0x88U, 0xA0U, 0x03U, 0x02U, 0x01U,
  0x02U, 0x02U, 0x08U, 0x01U, 0x02U, 0x03U, 0x04U, 0x05U, 0x06U, 0x07U, 0x08U, 0x30U,
  0x0AU, 0x06U, 0x08U, 0x2AU, 0x86U, 0x48U, 0xCEU, 0x3DU, 0x04U, 0x03U, 0x03U, 0x30U,
  0x45U, 0x31U, 0x0BU, 0x30U, 0x09U, 0x06U, 0x03U, 0x55U, 0x04U, 0x06U, 0x13U, 0x02U,
  0x46U, 0x52U, 0x31U, 0x19U, 0x30U, 0x17U, 0x06U, 0x03U, 0x55U, 0x04U, 0x0AU, 0x13U,
  0x10U, 0x41U, 0x4EU, 0x53U, 0x53U, 0x49U, 0x20U, 0x43U, 0x61U, 0x73U, 0x65U, 0x20U,
  0x53U, 0x74U, 0x75U, 0x64U, 0x79U, 0x31U, 0x1BU, 0x30U, 0x19U, 0x06U, 0x03U, 0x55U,
  0x04U, 0x03U, 0x13U, 0x12U, 0x43U, 0x4EU, 0x53U, 0x41U, 0x32U, 0x20U, 0x50U, 0x33U,
  0x38U, 0x34U, 0x20U, 0x52U, 0x6FU, 0x6FU, 0x74U, 0x20U, 0x43U, 0x41U, 0x30U, 0x1EU,
  0x17U, 0x0DU, 0x32U, 0x35U, 0x30U, 0x31U, 0x30U, 0x31U, 0x30U, 0x30U, 0x30U, 0x30U,
  0x30U, 0x30U, 0x5AU, 0x17U, 0x0DU, 0x33U, 0x35U, 0x30U, 0x31U, 0x30U, 0x31U, 0x30U,
  0x30U, 0x30U, 0x30U, 0x30U, 0x30U, 0x5AU, 0x30U, 0x45U, 0x31U, 0x0BU, 0x30U, 0x09U,
  0x06U, 0x03U, 0x55U, 0x04U, 0x06U, 0x13U, 0x02U, 0x46U, 0x52U, 0x31U, 0x19U, 0x30U,
  0x17U, 0x06U, 0x03U, 0x55U, 0x04U, 0x0AU, 0x13U, 0x10U, 0x41U, 0x4EU, 0x53U, 0x53U,
  0x49U, 0x20U, 0x43U, 0x61U, 0x73U, 0x65U, 0x20U, 0x53U, 0x74U, 0x75U, 0x64U, 0x79U,
  0x31U, 0x1BU, 0x30U, 0x19U, 0x06U, 0x03U, 0x55U, 0x04U, 0x03U, 0x13U, 0x12U, 0x43U,
  0x4EU, 0x53U, 0x41U, 0x32U, 0x20U, 0x50U, 0x33U, 0x38U, 0x34U, 0x20U, 0x52U, 0x6FU,
  0x6FU, 0x74U, 0x20U, 0x43U, 0x41U, 0x30U, 0x76U, 0x30U, 0x10U, 0x06U, 0x07U, 0x2AU,
  0x86U, 0x48U, 0xCEU, 0x3DU, 0x02U, 0x01U, 0x06U, 0x05U, 0x2BU, 0x81U, 0x04U, 0x00U,
  0x22U, 0x03U, 0x62U, 0x00U, 0x04U, 0x97U, 0x71U, 0x2FU, 0xCEU, 0x5FU, 0x3FU, 0x83U,
  0x07U, 0x47U, 0x10U, 0x84U, 0x40U, 0x06U, 0xF4U, 0x4EU, 0x07U, 0xCBU, 0x00U, 0xB9U,
  0x85U, 0x86U, 0x22U, 0x93U, 0x75U, 0x06U, 0x8AU, 0x26U, 0xA7U, 0x75U, 0xABU, 0xDFU,
  0x77U, 0x5EU, 0xD9U, 0xCAU, 0x95U, 0xEFU, 0x45U, 0xD2U, 0xA2U, 0x35U, 0x9BU, 0xDDU,
  0x5EU, 0x1DU, 0x87U, 0x57U, 0xB6U, 0x99U, 0xF5U, 0xBFU, 0x0CU, 0xFBU, 0x5DU, 0x24U,
  0x41U, 0xA2U, 0xFBU, 0x4BU, 0x92U, 0x36U, 0xEAU, 0x1FU, 0xDDU, 0xECU, 0xD2U, 0xC8U,
  0xB1U, 0x7BU, 0x0DU, 0xE2U, 0x5EU, 0x18U, 0x64U, 0x2DU, 0x71U, 0xAAU, 0xE0U, 0x96U,
  0xCFU, 0x9DU, 0x9FU, 0xE6U, 0x54U, 0x35U, 0xECU, 0x49U, 0xF0U, 0x25U, 0x5BU, 0x4DU,
  0xD9U, 0xADU, 0xE3U, 0x58U, 0xB8U, 0xA3U, 0x45U, 0x30U, 0x43U, 0x30U, 0x12U, 0x06U,
  0x03U, 0x55U, 0x1DU, 0x13U, 0x01U, 0x01U, 0xFFU, 0x04U, 0x08U, 0x30U, 0x06U, 0x01U,
  0x01U, 0xFFU, 0x02U, 0x01U, 0x01U, 0x30U, 0x0EU, 0x06U, 0x03U, 0x55U, 0x1DU, 0x0FU,
  0x01U, 0x01U, 0xFFU, 0x04U, 0x04U, 0x03U, 0x02U, 0x01U, 0x06U, 0x30U, 0x1DU, 0x06U,
  0x03U, 0x55U, 0x1DU, 0x0EU, 0x04U, 0x16U, 0x04U, 0x14U, 0x6EU, 0x3EU, 0x76U, 0x05U,
  0xB4U, 0xB2U, 0xF3U, 0xE9U, 0xECU, 0x40U, 0xD5U, 0xD1U, 0xD1U, 0x65U, 0x54U, 0x98U,
  0x0EU, 0x8CU, 0x6CU, 0x2DU, 0x30U, 0x0AU, 0x06U, 0x08U, 0x2AU, 0x86U, 0x48U, 0xCEU,
  0x3DU, 0x04U, 0x03U, 0x03U, 0x03U, 0x69U, 0x00U, 0x30U, 0x66U, 0x02U, 0x31U, 0x00U,
  0xF5U, 0x0FU, 0xC8U, 0x6AU, 0x5EU, 0xC5U, 0x9BU, 0xE3U, 0x1CU, 0x67U, 0x5DU, 0xEEU,
  0x62U, 0x48U, 0x9BU, 0xF5U, 0xD0U, 0xD7U, 0xC5U, 0x4EU, 0x66U, 0x32U, 0x4DU, 0xF9U,
  0xB1U, 0x07U, 0xB5U, 0x30U, 0x24U, 0x4FU, 0x1AU, 0xBDU, 0xD5U, 0x83U, 0x9BU, 0x1AU,
  0xBBU, 0x48U, 0xDCU, 0x15U, 0xC3U, 0xC8U, 0x39U, 0x99U, 0xE3U, 0xADU, 0xD9U, 0x55U,
  0x02U, 0x31U, 0x00U, 0xE7U, 0xD7U, 0x5FU, 0x09U, 0x6BU, 0xDBU, 0x1BU, 0x15U, 0x34U,
  0xEEU, 0xEEU, 0x9BU, 0xB7U, 0x92U, 0x76U, 0xA8U, 0x93U, 0x19U, 0x06U, 0xF1U, 0x05U,
  0x87U, 0x32U, 0x01U, 0xC9U, 0x92U, 0x17U, 0xBCU, 0x8AU, 0x4BU, 0xE5U, 0x7AU, 0x8CU,
  0xACU, 0x4EU, 0x27U, 0x08U, 0xCBU, 0x58U, 0x01U, 0x76U, 0x00U, 0xD2U, 0x5DU, 0xC5U,
  0xCDU, 0x75U, 0xD7U
};

static const uint8_t VEC_CERT_P384_LEAF[567] = {
  0x30U, 0x82U, 0x02U, 0x33U, 0x30U, 0x82U, 0x01U, 0xBAU, 0xA0U, 0x03U, 0x02U, 0x01U,
  0x02U, 0x02U, 0x08U, 0x11U, 0x22U, 0x33U, 0x44U, 0x55U, 0x66U, 0x77U, 0x88U, 0x30U,
  0x0AU, 0x06U, 0x08U, 0x2AU, 0x86U, 0x48U, 0xCEU, 0x3DU, 0x04U, 0x03U, 0x03U, 0x30U,
  0x45U, 0x31U, 0x0BU, 0x30U, 0x09U, 0x06U, 0x03U, 0x55U, 0x04U, 0x06U, 0x13U, 0x02U,
  0x46U, 0x52U, 0x31U, 0x19U, 0x30U, 0x17U, 0x06U, 0x03U, 0x55U, 0x04U, 0x0AU, 0x13U,
  0x10U, 0x41U, 0x4EU, 0x53U, 0x53U, 0x49U, 0x20U, 0x43U, 0x61U, 0x73U, 0x65U, 0x20U,
  0x53U, 0x74U, 0x75U, 0x64U, 0x79U, 0x31U, 0x1BU, 0x30U, 0x19U, 0x06U, 0x03U, 0x55U,
  0x04U, 0x03U, 0x13U, 0x12U, 0x43U, 0x4EU, 0x53U, 0x41U, 0x32U, 0x20U, 0x50U, 0x33U,
  0x38U, 0x34U, 0x20U, 0x52U, 0x6FU, 0x6FU, 0x74U, 0x20U, 0x43U, 0x41U, 0x30U, 0x1EU,
  0x17U, 0x0DU, 0x32U, 0x35U, 0x30U, 0x36U, 0x30U, 0x31U, 0x30U, 0x30U, 0x30U, 0x30U,
  0x30U, 0x30U, 0x5AU, 0x17U, 0x0DU, 0x32U, 0x38U, 0x30U, 0x36U, 0x30U, 0x31U, 0x30U,
  0x30U, 0x30U, 0x30U, 0x30U, 0x30U, 0x5AU, 0x30U, 0x47U, 0x31U, 0x0BU, 0x30U, 0x09U,
  0x06U, 0x03U, 0x55U, 0x04U, 0x06U, 0x13U, 0x02U, 0x46U, 0x52U, 0x31U, 0x19U, 0x30U,
  0x17U, 0x06U, 0x03U, 0x55U, 0x04U, 0x0AU, 0x13U, 0x10U, 0x41U, 0x4EU, 0x53U, 0x53U,
  0x49U, 0x20U, 0x43U, 0x61U, 0x73U, 0x65U, 0x20U, 0x53U, 0x74U, 0x75U, 0x64U, 0x79U,
  0x31U, 0x1DU, 0x30U, 0x1BU, 0x06U, 0x03U, 0x55U, 0x04U, 0x03U, 0x13U, 0x14U, 0x63U,
  0x6EU, 0x73U, 0x61U, 0x32U, 0x2DU, 0x73U, 0x65U, 0x72U, 0x76U, 0x65U, 0x72U, 0x2EU,
  0x65U, 0x78U, 0x61U, 0x6DU, 0x70U, 0x6CU, 0x65U, 0x30U, 0x76U, 0x30U, 0x10U, 0x06U,
  0x07U, 0x2AU, 0x86U, 0x48U, 0xCEU, 0x3DU, 0x02U, 0x01U, 0x06U, 0x05U, 0x2BU, 0x81U,
  0x04U, 0x00U, 0x22U, 0x03U, 0x62U, 0x00U, 0x04U, 0x14U, 0x75U, 0x79U, 0xB0U, 0x15U,
  0xAAU, 0x75U, 0xB3U, 0x18U, 0xABU, 0xA8U, 0x9CU, 0xE2U, 0x78U, 0x0DU, 0xC1U, 0x27U,
  0xEDU, 0x09U, 0xF8U, 0x4CU, 0x43U, 0x89U, 0xD9U, 0x3CU, 0x01U, 0xC3U, 0x81U, 0x70U,
  0xD6U, 0x90U, 0xACU, 0x37U, 0x59U, 0xEBU, 0x81U, 0x0DU, 0xC1U, 0xEBU, 0x4EU, 0xB6U,
  0xBAU, 0xB9U, 0x74U, 0xA4U, 0x5CU, 0x98U, 0x45U, 0xBAU, 0xC1U, 0x8EU, 0xE7U, 0xBAU,
  0x5BU, 0xD2U, 0xB4U, 0x58U, 0xD3U, 0x7DU, 0x14U, 0xFAU, 0x0DU, 0xC2U, 0xB5U, 0x10U,
  0x05U, 0xBDU, 0xE8U, 0xD3U, 0xCAU, 0x3FU, 0xEEU, 0xBFU, 0x7FU, 0xF7U, 0x7EU, 0x45U,
  0x7AU, 0xC8U, 0x54U, 0xE5U, 0x59U, 0x47U, 0x7AU, 0x7FU, 0xF6U, 0x99U, 0x50U, 0x8FU,
  0x2EU, 0x1AU, 0x4BU, 0x47U, 0xD9U, 0x1DU, 0x5BU, 0xA3U, 0x75U, 0x30U, 0x73U, 0x30U,
  0x0CU, 0x06U, 0x03U, 0x55U, 0x1DU, 0x13U, 0x01U, 0x01U, 0xFFU, 0x04U, 0x02U, 0x30U,
  0x00U, 0x30U, 0x0EU, 0x06U, 0x03U, 0x55U, 0x1DU, 0x0FU, 0x01U, 0x01U, 0xFFU, 0x04U,
  0x04U, 0x03U, 0x02U, 0x07U, 0x80U, 0x30U, 0x13U, 0x06U, 0x03U, 0x55U, 0x1DU, 0x25U,
  0x04U, 0x0CU, 0x30U, 0x0AU, 0x06U, 0x08U, 0x2BU, 0x06U, 0x01U, 0x05U, 0x05U, 0x07U,
  0x03U, 0x01U, 0x30U, 0x1DU, 0x06U, 0x03U, 0x55U, 0x1DU, 0x0EU, 0x04U, 0x16U, 0x04U,
  0x14U, 0x44U, 0xB6U, 0x7EU, 0x5DU, 0x13U, 0x86U, 0x7DU, 0x07U, 0xE1U, 0xC8U, 0x2DU,
  0x71U, 0xD6U, 0xDFU, 0xF9U, 0xB5U, 0x3FU, 0xCAU, 0xB8U, 0x04U, 0x30U, 0x1FU, 0x06U,
  0x03U, 0x55U, 0x1DU, 0x23U, 0x04U, 0x18U, 0x30U, 0x16U, 0x80U, 0x14U, 0x6EU, 0x3EU,
  0x76U, 0x05U, 0xB4U, 0xB2U, 0xF3U, 0xE9U, 0xECU, 0x40U, 0xD5U, 0xD1U, 0xD1U, 0x65U,
  0x54U, 0x98U, 0x0EU, 0x8CU, 0x6CU, 0x2DU, 0x30U, 0x0AU, 0x06U, 0x08U, 0x2AU, 0x86U,
  0x48U, 0xCEU, 0x3DU, 0x04U, 0x03U, 0x03U, 0x03U, 0x67U, 0x00U, 0x30U, 0x64U, 0x02U,
  0x30U, 0x0DU, 0xDEU, 0x03U, 0xE1U, 0xBBU, 0x53U, 0xA2U, 0x3EU, 0x42U, 0x76U, 0x68U,
  0x82U, 0xFEU, 0x31U, 0x0EU, 0xBEU, 0x68U, 0xF7U, 0x3DU, 0x23U, 0x25U, 0x02U, 0x7DU,
  0x82U, 0x15U, 0x36U, 0x91U, 0x3DU, 0x79U, 0xB6U, 0x96U, 0x52U, 0x0BU, 0x66U, 0x12U,
  0xBFU, 0x63U, 0x39U, 0x3EU, 0x16U, 0x5DU, 0x9CU, 0x37U, 0x1DU, 0x71U, 0xCBU, 0x16U,
  0x30U, 0x02U, 0x30U, 0x3CU, 0x26U, 0xFBU, 0x52U, 0x95U, 0xF3U, 0x19U, 0x91U, 0x11U,
  0x38U, 0xE3U, 0x0AU, 0x22U, 0x50U, 0x11U, 0x09U, 0xE6U, 0xDAU, 0x9DU, 0x1EU, 0x90U,
  0x87U, 0x5FU, 0x23U, 0x79U, 0x9CU, 0xE6U, 0xF7U, 0xABU, 0xF6U, 0xB0U, 0xB3U, 0x60U,
  0x10U, 0x63U, 0x18U, 0x4AU, 0x0AU, 0x2BU, 0x70U, 0xA2U, 0x11U, 0x0AU, 0x9EU, 0x52U,
  0xF1U, 0xD9U, 0x06U
};

static const uint8_t VEC_CRL_P384_REVOKED[319] = {
  0x30U, 0x82U, 0x01U, 0x3BU, 0x30U, 0x81U, 0xC2U, 0x02U, 0x01U, 0x01U, 0x30U, 0x0AU,
  0x06U, 0x08U, 0x2AU, 0x86U, 0x48U, 0xCEU, 0x3DU, 0x04U, 0x03U, 0x03U, 0x30U, 0x45U,
  0x31U, 0x0BU, 0x30U, 0x09U, 0x06U, 0x03U, 0x55U, 0x04U, 0x06U, 0x13U, 0x02U, 0x46U,
  0x52U, 0x31U, 0x19U, 0x30U, 0x17U, 0x06U, 0x03U, 0x55U, 0x04U, 0x0AU, 0x13U, 0x10U,
  0x41U, 0x4EU, 0x53U, 0x53U, 0x49U, 0x20U, 0x43U, 0x61U, 0x73U, 0x65U, 0x20U, 0x53U,
  0x74U, 0x75U, 0x64U, 0x79U, 0x31U, 0x1BU, 0x30U, 0x19U, 0x06U, 0x03U, 0x55U, 0x04U,
  0x03U, 0x13U, 0x12U, 0x43U, 0x4EU, 0x53U, 0x41U, 0x32U, 0x20U, 0x50U, 0x33U, 0x38U,
  0x34U, 0x20U, 0x52U, 0x6FU, 0x6FU, 0x74U, 0x20U, 0x43U, 0x41U, 0x17U, 0x0DU, 0x32U,
  0x36U, 0x30U, 0x32U, 0x30U, 0x31U, 0x30U, 0x30U, 0x30U, 0x30U, 0x30U, 0x30U, 0x5AU,
  0x17U, 0x0DU, 0x32U, 0x36U, 0x30U, 0x33U, 0x30U, 0x31U, 0x30U, 0x30U, 0x30U, 0x30U,
  0x30U, 0x30U, 0x5AU, 0x30U, 0x1BU, 0x30U, 0x19U, 0x02U, 0x08U, 0x11U, 0x22U, 0x33U,
  0x44U, 0x55U, 0x66U, 0x77U, 0x88U, 0x17U, 0x0DU, 0x32U, 0x36U, 0x30U, 0x31U, 0x31U,
  0x35U, 0x31U, 0x32U, 0x30U, 0x30U, 0x30U, 0x30U, 0x5AU, 0xA0U, 0x2FU, 0x30U, 0x2DU,
  0x30U, 0x1FU, 0x06U, 0x03U, 0x55U, 0x1DU, 0x23U, 0x04U, 0x18U, 0x30U, 0x16U, 0x80U,
  0x14U, 0x6EU, 0x3EU, 0x76U, 0x05U, 0xB4U, 0xB2U, 0xF3U, 0xE9U, 0xECU, 0x40U, 0xD5U,
  0xD1U, 0xD1U, 0x65U, 0x54U, 0x98U, 0x0EU, 0x8CU, 0x6CU, 0x2DU, 0x30U, 0x0AU, 0x06U,
  0x03U, 0x55U, 0x1DU, 0x14U, 0x04U, 0x03U, 0x02U, 0x01U, 0x2AU, 0x30U, 0x0AU, 0x06U,
  0x08U, 0x2AU, 0x86U, 0x48U, 0xCEU, 0x3DU, 0x04U, 0x03U, 0x03U, 0x03U, 0x68U, 0x00U,
  0x30U, 0x65U, 0x02U, 0x31U, 0x00U, 0xBEU, 0x49U, 0xAEU, 0xBDU, 0xA2U, 0xBEU, 0x0CU,
  0xAEU, 0x95U, 0x5FU, 0xC9U, 0x2AU, 0x72U, 0xF7U, 0x08U, 0xE4U, 0x6FU, 0x73U, 0xCCU,
  0xA5U, 0x0FU, 0x7AU, 0x8FU, 0xF2U, 0x90U, 0x3FU, 0xF0U, 0xC3U, 0xA1U, 0xA6U, 0x13U,
  0xEBU, 0xFBU, 0x0AU, 0xE7U, 0x94U, 0xADU, 0x05U, 0xADU, 0xA4U, 0xDFU, 0x26U, 0xE6U,
  0x36U, 0x0EU, 0xD4U, 0xFEU, 0x81U, 0x02U, 0x30U, 0x53U, 0xF3U, 0x19U, 0xFAU, 0x64U,
  0xD0U, 0x37U, 0x41U, 0x13U, 0xA9U, 0x43U, 0xA6U, 0xB9U, 0x82U, 0xDAU, 0x8AU, 0xF1U,
  0x1FU, 0x12U, 0x42U, 0xFBU, 0xD1U, 0x05U, 0x8FU, 0x3CU, 0xB0U, 0x65U, 0x19U, 0x7BU,
  0x4EU, 0x4DU, 0xC4U, 0xEAU, 0x1AU, 0xFDU, 0x48U, 0x0DU, 0x44U, 0x8DU, 0xE3U, 0xD8U,
  0xFEU, 0x4CU, 0x90U, 0x57U, 0x5DU, 0x58U, 0xE0U
};

static const uint8_t VEC_CRL_P384_NO_REVOKED[290] = {
  0x30U, 0x82U, 0x01U, 0x1EU, 0x30U, 0x81U, 0xA5U, 0x02U, 0x01U, 0x01U, 0x30U, 0x0AU,
  0x06U, 0x08U, 0x2AU, 0x86U, 0x48U, 0xCEU, 0x3DU, 0x04U, 0x03U, 0x03U, 0x30U, 0x45U,
  0x31U, 0x0BU, 0x30U, 0x09U, 0x06U, 0x03U, 0x55U, 0x04U, 0x06U, 0x13U, 0x02U, 0x46U,
  0x52U, 0x31U, 0x19U, 0x30U, 0x17U, 0x06U, 0x03U, 0x55U, 0x04U, 0x0AU, 0x13U, 0x10U,
  0x41U, 0x4EU, 0x53U, 0x53U, 0x49U, 0x20U, 0x43U, 0x61U, 0x73U, 0x65U, 0x20U, 0x53U,
  0x74U, 0x75U, 0x64U, 0x79U, 0x31U, 0x1BU, 0x30U, 0x19U, 0x06U, 0x03U, 0x55U, 0x04U,
  0x03U, 0x13U, 0x12U, 0x43U, 0x4EU, 0x53U, 0x41U, 0x32U, 0x20U, 0x50U, 0x33U, 0x38U,
  0x34U, 0x20U, 0x52U, 0x6FU, 0x6FU, 0x74U, 0x20U, 0x43U, 0x41U, 0x17U, 0x0DU, 0x32U,
  0x36U, 0x30U, 0x32U, 0x30U, 0x31U, 0x30U, 0x30U, 0x30U, 0x30U, 0x30U, 0x30U, 0x5AU,
  0x17U, 0x0DU, 0x32U, 0x36U, 0x30U, 0x33U, 0x30U, 0x31U, 0x30U, 0x30U, 0x30U, 0x30U,
  0x30U, 0x30U, 0x5AU, 0xA0U, 0x2FU, 0x30U, 0x2DU, 0x30U, 0x1FU, 0x06U, 0x03U, 0x55U,
  0x1DU, 0x23U, 0x04U, 0x18U, 0x30U, 0x16U, 0x80U, 0x14U, 0x6EU, 0x3EU, 0x76U, 0x05U,
  0xB4U, 0xB2U, 0xF3U, 0xE9U, 0xECU, 0x40U, 0xD5U, 0xD1U, 0xD1U, 0x65U, 0x54U, 0x98U,
  0x0EU, 0x8CU, 0x6CU, 0x2DU, 0x30U, 0x0AU, 0x06U, 0x03U, 0x55U, 0x1DU, 0x14U, 0x04U,
  0x03U, 0x02U, 0x01U, 0x2AU, 0x30U, 0x0AU, 0x06U, 0x08U, 0x2AU, 0x86U, 0x48U, 0xCEU,
  0x3DU, 0x04U, 0x03U, 0x03U, 0x03U, 0x68U, 0x00U, 0x30U, 0x65U, 0x02U, 0x30U, 0x23U,
  0x88U, 0xF8U, 0x8CU, 0x2FU, 0xACU, 0x2DU, 0x10U, 0x5DU, 0xB4U, 0xC4U, 0xB0U, 0x75U,
  0x25U, 0x9AU, 0x09U, 0xACU, 0xFCU, 0x41U, 0x5BU, 0x53U, 0x12U, 0x2EU, 0x5CU, 0xD7U,
  0x74U, 0x35U, 0x20U, 0x37U, 0xD9U, 0x7DU, 0x3EU, 0xB5U, 0xEEU, 0x77U, 0x70U, 0x28U,
  0x1AU, 0xE9U, 0x63U, 0x0FU, 0x7DU, 0x33U, 0x70U, 0x6DU, 0x98U, 0xAAU, 0x32U, 0x02U,
  0x31U, 0x00U, 0xAEU, 0xB7U, 0xD5U, 0x27U, 0x91U, 0x69U, 0xA6U, 0x7CU, 0x6AU, 0xC7U,
  0xB4U, 0x39U, 0x11U, 0xEAU, 0x43U, 0x86U, 0x79U, 0x5BU, 0xB4U, 0x9EU, 0x14U, 0x59U,
  0xEAU, 0xB2U, 0xADU, 0x6BU, 0x30U, 0xDBU, 0xA2U, 0xEFU, 0x1CU, 0x64U, 0x57U, 0xBDU,
  0xD2U, 0x1EU, 0x9CU, 0x9BU, 0x36U, 0x1EU, 0xE5U, 0x50U, 0x6DU, 0x63U, 0xC5U, 0x8CU,
  0xFDU, 0x23U
};

/*@
  requires 0 <= len <= 65536;
  requires len == 0 || \valid(buf + (0 .. len - 1));
*/
static void init_zero_bytes(uint8_t *buf, int32_t len) {
  int32_t i;
  for (i = 0; i < len; i = i + 1) {
    buf[i] = 0U;
  }
}

/*@
  requires 0 <= len <= 65536;
  requires len == 0 || \valid(dst + (0 .. len - 1));
  requires len == 0 || \valid_read(src + (0 .. len - 1));
*/
static void copy_bytes(uint8_t *dst, const uint8_t *src, int32_t len) {
  int32_t i;
  for (i = 0; i < len; i = i + 1) {
    dst[i] = src[i];
  }
}

/*@
  requires \valid(s);
  ensures s->tbs_start == 0U && s->tbs_len == 0U && s->version == 0U;
  ensures s->subject_issuer_identical == 0U;
*/
static void certc_cert_summary_init(certc_cert_summary_t *s) {
  s->tbs_start = 0U;
  s->tbs_len = 0U;
  s->version = 0U;
  s->serial_start = 0U;
  s->serial_len = 0U;
  s->tbs_sig_alg_start = 0U;
  s->tbs_sig_alg_len = 0U;
  s->issuer_start = 0U;
  s->issuer_len = 0U;
  s->not_before = 0ULL;
  s->not_after = 0ULL;
  s->subject_start = 0U;
  s->subject_len = 0U;
  s->subject_issuer_identical = 0U;
  s->spki_start = 0U;
  s->spki_len = 0U;
  s->spki_pub_key_start = 0U;
  s->spki_pub_key_len = 0U;
  s->sig_alg_start = 0U;
  s->sig_alg_len = 0U;
  s->sig_start = 0U;
  s->sig_len = 0U;
}

/*@
  requires \valid(s);
  ensures s->tbs_start == 0U && s->tbs_len == 0U && s->version == 0U;
  ensures s->has_revoked_certs == 0U;
*/
static void certc_crl_summary_init(certc_crl_summary_t *s) {
  s->tbs_start = 0U;
  s->tbs_len = 0U;
  s->version = 0U;
  s->tbs_sig_alg_start = 0U;
  s->tbs_sig_alg_len = 0U;
  s->issuer_start = 0U;
  s->issuer_len = 0U;
  s->this_update = 0ULL;
  s->next_update = 0ULL;
  s->has_revoked_certs = 0U;
  s->sig_alg_start = 0U;
  s->sig_alg_len = 0U;
  s->sig_start = 0U;
  s->sig_len = 0U;
}

/* =========================================================================
 * Layer 1: Core DER & Utility Primitives (mirroring x509-utils.c / x509-common.c)
 * ========================================================================= */

/*@
  requires 0 <= n <= 65536;
  requires n == 0 || \valid_read(b1 + (0 .. n - 1));
  requires n == 0 || \valid_read(b2 + (0 .. n - 1));
  ensures \result == 0 || \result == 1;
*/
static int32_t certc_bufs_differ(const uint8_t *b1, const uint8_t *b2, int32_t n) {
  int32_t i;
  for (i = 0; i < n; i = i + 1) {
    if (b1[i] != b2[i]) {
      return 1;
    }
  }
  return 0;
}

/*@
  requires 1950 <= year <= 2049;
  requires 1 <= month <= 12;
  requires 1 <= day <= 31;
  requires hour <= 23 && minute <= 59 && sec <= 59;
  ensures \result > 0ULL;
*/
static uint64_t certc_time_to_u64(uint16_t year, uint8_t month, uint8_t day,
                                  uint8_t hour, uint8_t minute, uint8_t sec) {
  uint64_t v = (uint64_t)sec;
  v = v + ((uint64_t)minute << 8U);
  v = v + ((uint64_t)hour << 16U);
  v = v + ((uint64_t)day << 24U);
  v = v + ((uint64_t)month << 32U);
  v = v + ((uint64_t)year << 40U);
  return v;
}

/*@
  requires 0 <= len <= 65536;
  requires len == 0 || \valid_read(buf + (0 .. len - 1));
  requires \valid(cls_out) && \valid(tag_out) && \valid(eaten_out);
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==> (*eaten_out == 1 && *cls_out <= 3U && *tag_out < 31U);
*/
static int32_t certc_get_identifier(const uint8_t *buf, int32_t len,
                                    uint32_t *cls_out, uint32_t *tag_out,
                                    int32_t *eaten_out) {
  uint8_t b0;
  uint32_t cls;
  uint32_t tag;

  if (len <= 0) {
    return -1;
  }
  b0 = buf[0];
  cls = ((uint32_t)b0 >> 6U) & 0x03U;
  tag = (uint32_t)b0 & 0x1FU;
  if (tag == 0x1FU) {
    return -1;
  }
  *cls_out = cls;
  *tag_out = tag;
  *eaten_out = 1;
  return 0;
}

/*@
  requires 0 <= len <= 65536;
  requires len == 0 || \valid_read(buf + (0 .. len - 1));
  requires \valid(adv_len_out) && \valid(eaten_out);
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==> (1 <= *eaten_out <= 5 && 0 <= *adv_len_out <= 65536);
*/
static int32_t certc_get_length(const uint8_t *buf, int32_t len,
                                int32_t *adv_len_out, int32_t *eaten_out) {
  uint8_t b0;
  int32_t len_len;
  uint32_t val;
  int32_t val_i;
  int32_t rbytes;
  uint32_t min_allowed;
  int32_t i;

  if (len <= 0) {
    return -1;
  }
  b0 = buf[0];
  if ((b0 & 0x80U) == 0U) {
    val_i = (int32_t)(b0 & 0x7FU);
    if (val_i > (len - 1)) {
      return -1;
    }
    *adv_len_out = val_i;
    *eaten_out = 1;
    return 0;
  }
  if (b0 == 0x80U) {
    return -1;
  }
  len_len = (int32_t)(b0 & 0x7FU);
  if (len_len <= 0) {
    return -1;
  }
  if (len_len > 4) {
    return -1;
  }
  rbytes = 1 + len_len;
  if (rbytes > len) {
    return -1;
  }
  val = 0U;
  for (i = 1; i < rbytes; i = i + 1) {
    val = (val << 8U) | (uint32_t)buf[i];
  }
  min_allowed = 0x80U;
  if (len_len == 2) {
    min_allowed = 0x100U;
  }
  if (len_len == 3) {
    min_allowed = 0x10000U;
  }
  if (len_len == 4) {
    min_allowed = 0x1000000U;
  }
  if (val < min_allowed) {
    return -1;
  }
  if (val > 65536U) {
    return -1;
  }
  val_i = (int32_t)val;
  if (val_i > (len - rbytes)) {
    return -1;
  }
  *adv_len_out = val_i;
  *eaten_out = rbytes;
  return 0;
}

/*@
  requires 0 <= len <= 65536;
  requires len == 0 || \valid_read(buf + (0 .. len - 1));
  requires \valid(parsed_out) && \valid(content_len_out);
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==> (2 <= *parsed_out <= 6 && 0 <= *content_len_out <= 65536);
*/
static int32_t certc_parse_id_len(const uint8_t *buf, int32_t len,
                                  uint32_t exp_class, uint32_t exp_type,
                                  int32_t *parsed_out, int32_t *content_len_out) {
  uint32_t cls_tmp = 0U;
  uint32_t tag_tmp = 0U;
  int32_t id_len_tmp = 0;
  int32_t adv_len_tmp = 0;
  int32_t l_len_tmp = 0;
  uint32_t cls = 0U;
  uint32_t tag = 0U;
  int32_t id_len = 0;
  int32_t adv_len = 0;
  int32_t l_len = 0;
  int32_t rem = 0;
  int32_t hdr = 0;
  const uint8_t *sub;
  int32_t rc;

  if (len <= 0) {
    return -1;
  }
  rc = certc_get_identifier(buf, len, &cls_tmp, &tag_tmp, &id_len_tmp);
  if (rc != 0) {
    return -1;
  }
  cls = cls_tmp;
  tag = tag_tmp;
  id_len = id_len_tmp;
  if (cls != exp_class) {
    return -1;
  }
  if (tag != exp_type) {
    return -1;
  }
  if (id_len <= 0) {
    return -1;
  }
  if (id_len >= len) {
    return -1;
  }
  rem = len - id_len;
  if (rem <= 0) {
    return -1;
  }
  sub = buf + id_len;
  rc = certc_get_length(sub, rem, &adv_len_tmp, &l_len_tmp);
  if (rc != 0) {
    return -1;
  }
  adv_len = adv_len_tmp;
  l_len = l_len_tmp;
  if (l_len <= 0) {
    return -1;
  }
  if (l_len > rem) {
    return -1;
  }
  if (adv_len < 0) {
    return -1;
  }
  if (adv_len > (rem - l_len)) {
    return -1;
  }
  hdr = id_len + l_len;
  *parsed_out = hdr;
  *content_len_out = adv_len;
  return 0;
}

/*@
  requires 0 <= len <= 65536;
  requires len == 0 || \valid_read(buf + (0 .. len - 1));
  requires \valid(hdr_len_out) && \valid(data_len_out);
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==> (2 <= *hdr_len_out <= 6 && 1 <= *data_len_out <= 65536);
*/
static int32_t certc_parse_integer(const uint8_t *buf, int32_t len,
                                   uint32_t exp_class, uint32_t exp_type,
                                   uint32_t non_negative,
                                   int32_t *hdr_len_out, int32_t *data_len_out) {
  int32_t hlen_tmp = 0;
  int32_t dlen_tmp = 0;
  int32_t hlen = 0;
  int32_t dlen = 0;
  int32_t rem = 0;
  int32_t rc;
  uint8_t b0;
  uint8_t b1;
  const uint8_t *data;

  if (len <= 0) {
    return -1;
  }
  rc = certc_parse_id_len(buf, len, exp_class, exp_type, &hlen_tmp, &dlen_tmp);
  if (rc != 0) {
    return -1;
  }
  hlen = hlen_tmp;
  dlen = dlen_tmp;
  if (hlen <= 0) {
    return -1;
  }
  if (hlen >= len) {
    return -1;
  }
  rem = len - hlen;
  if (dlen <= 0) {
    return -1;
  }
  if (dlen > rem) {
    return -1;
  }
  data = buf + hlen;
  b0 = data[0];
  if (dlen > 1) {
    b1 = data[1];
    if (b0 == 0x00U) {
      if ((b1 & 0x80U) == 0U) {
        return -1;
      }
    }
    if (b0 == 0xFFU) {
      if ((b1 & 0x80U) != 0U) {
        return -1;
      }
    }
  }
  if (non_negative != 0U) {
    if ((b0 & 0x80U) != 0U) {
      return -1;
    }
  }
  *hdr_len_out = hlen;
  *data_len_out = dlen;
  return 0;
}

/*@
  requires 0 <= len <= 65536;
  requires len == 0 || \valid_read(buf + (0 .. len - 1));
  requires \valid(eaten_out);
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==> *eaten_out == 3;
*/
static int32_t certc_parse_boolean(const uint8_t *buf, int32_t len, int32_t *eaten_out) {
  uint8_t v;
  if (len < 3) {
    return -1;
  }
  if (buf[0] != CERTC_ASN1_BOOLEAN) {
    return -1;
  }
  if (buf[1] != 0x01U) {
    return -1;
  }
  v = buf[2];
  if (v != 0x00U) {
    if (v != 0xFFU) {
      return -1;
    }
  }
  *eaten_out = 3;
  return 0;
}

/*@
  requires 0 <= len <= 65536;
  requires len == 0 || \valid_read(buf + (0 .. len - 1));
  requires \valid(parsed_out);
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==> *parsed_out == 2;
*/
static int32_t certc_parse_null(const uint8_t *buf, int32_t len, int32_t *parsed_out) {
  if (len != 2) {
    return -1;
  }
  if (buf[0] != CERTC_ASN1_NULL) {
    return -1;
  }
  if (buf[1] != 0x00U) {
    return -1;
  }
  *parsed_out = 2;
  return 0;
}

/*@
  requires \valid_read(p + (0 .. 1));
  requires \valid(val_out);
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==> *val_out <= 99U;
*/
static int32_t certc_parse_2digits(const uint8_t *p, uint32_t *val_out) {
  uint8_t d0 = p[0];
  uint8_t d1 = p[1];
  if (d0 < 0x30U) {
    return -1;
  }
  if (d0 > 0x39U) {
    return -1;
  }
  if (d1 < 0x30U) {
    return -1;
  }
  if (d1 > 0x39U) {
    return -1;
  }
  *val_out = (((uint32_t)d0 - 0x30U) * 10U) + ((uint32_t)d1 - 0x30U);
  return 0;
}

/*@
  requires 0 <= len <= 65536;
  requires len == 0 || \valid_read(buf + (0 .. len - 1));
  requires \valid(eaten_out) && \valid(ts_out);
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==> (*eaten_out == 15 && *ts_out > 0ULL);
*/
static int32_t certc_parse_utctime(const uint8_t *buf, int32_t len,
                                   int32_t *eaten_out, uint64_t *ts_out) {
  uint32_t yy = 0U;
  uint32_t mo = 0U;
  uint32_t dd = 0U;
  uint32_t hh = 0U;
  uint32_t mi = 0U;
  uint32_t ss = 0U;
  uint16_t year;

  if (len < 15) {
    return -1;
  }
  if (buf[0] != CERTC_ASN1_UTCTIME) {
    return -1;
  }
  if (buf[1] != 13U) {
    return -1;
  }
  if (buf[14] != 0x5AU) {
    return -1;
  }
  if (certc_parse_2digits(buf + 2, &yy) != 0) {
    return -1;
  }
  if (certc_parse_2digits(buf + 4, &mo) != 0) {
    return -1;
  }
  if (certc_parse_2digits(buf + 6, &dd) != 0) {
    return -1;
  }
  if (certc_parse_2digits(buf + 8, &hh) != 0) {
    return -1;
  }
  if (certc_parse_2digits(buf + 10, &mi) != 0) {
    return -1;
  }
  if (certc_parse_2digits(buf + 12, &ss) != 0) {
    return -1;
  }
  if (mo < 1U) {
    return -1;
  }
  if (mo > 12U) {
    return -1;
  }
  if (dd < 1U) {
    return -1;
  }
  if (dd > 31U) {
    return -1;
  }
  if (hh > 23U) {
    return -1;
  }
  if (mi > 59U) {
    return -1;
  }
  if (ss > 59U) {
    return -1;
  }
  if (yy >= 50U) {
    year = (uint16_t)(1900U + yy);
  } else {
    year = (uint16_t)(2000U + yy);
  }
  *ts_out = certc_time_to_u64(year, (uint8_t)mo, (uint8_t)dd,
                              (uint8_t)hh, (uint8_t)mi, (uint8_t)ss);
  *eaten_out = 15;
  return 0;
}

/* =========================================================================
 * Layer 2: X.509v3 Certificate & X.509v2 CRL Structural Core Parsers
 * ========================================================================= */

/*@
  requires 0 <= len <= 65536;
  requires len == 0 || \valid_read(buf + (0 .. len - 1));
  ensures \result == 0 || \result == -1;
*/
static int32_t certc_check_extensions_seq(const uint8_t *buf, int32_t len) {
  int32_t h_tmp = 0;
  int32_t d_tmp = 0;
  int32_t pos = 0;
  int32_t eh = 0;
  int32_t ed = 0;
  int32_t oh = 0;
  int32_t od = 0;
  int32_t be = 0;
  int32_t ovh = 0;
  int32_t ovd = 0;
  int32_t epos = 0;
  int32_t eend = 0;
  int32_t avail = 0;
  int32_t sub_len = 0;
  const uint8_t *sub;

  if (len <= 0) {
    return -1;
  }
  while (pos < len) {
    if (pos < 0) {
      return -1;
    }
    avail = len - pos;
    if (avail <= 0) {
      return -1;
    }
    sub = buf + pos;
    if (certc_parse_id_len(sub, avail, CERTC_CLASS_UNIVERSAL,
                           CERTC_ASN1_SEQUENCE, &h_tmp, &d_tmp) != 0) {
      return -1;
    }
    eh = h_tmp;
    ed = d_tmp;
    if (eh <= 0) {
      return -1;
    }
    if (eh > avail) {
      return -1;
    }
    if (ed < 0) {
      return -1;
    }
    if (ed > (avail - eh)) {
      return -1;
    }
    epos = pos + eh;
    if (epos < 0) {
      return -1;
    }
    if (epos >= len) {
      return -1;
    }
    eend = epos + ed;
    if (eend < epos) {
      return -1;
    }
    if (eend > len) {
      return -1;
    }
    avail = len - epos;
    if (avail <= 0) {
      return -1;
    }
    sub_len = eend - epos;
    if (sub_len <= 0) {
      return -1;
    }
    if (sub_len > avail) {
      return -1;
    }
    sub = buf + epos;
    if (certc_parse_id_len(sub, sub_len, CERTC_CLASS_UNIVERSAL,
                           CERTC_ASN1_OID, &h_tmp, &d_tmp) != 0) {
      return -1;
    }
    oh = h_tmp;
    od = d_tmp;
    if (oh <= 0) {
      return -1;
    }
    if (oh > sub_len) {
      return -1;
    }
    if (od < 0) {
      return -1;
    }
    if (od > (sub_len - oh)) {
      return -1;
    }
    epos = epos + oh + od;
    if (epos < 0) {
      return -1;
    }
    if (epos > eend) {
      return -1;
    }
    if (epos < eend) {
      if (epos >= len) {
        return -1;
      }
      avail = len - epos;
      if (avail <= 0) {
        return -1;
      }
      sub_len = eend - epos;
      if (sub_len <= 0) {
        return -1;
      }
      if (sub_len > avail) {
        return -1;
      }
      sub = buf + epos;
      if (sub[0] == CERTC_ASN1_BOOLEAN) {
        if (certc_parse_boolean(sub, sub_len, &h_tmp) != 0) {
          return -1;
        }
        be = h_tmp;
        if (be <= 0) {
          return -1;
        }
        if (be > sub_len) {
          return -1;
        }
        epos = epos + be;
        if (epos > eend) {
          return -1;
        }
      }
    }
    if (epos < 0) {
      return -1;
    }
    if (epos >= len) {
      return -1;
    }
    avail = len - epos;
    if (avail <= 0) {
      return -1;
    }
    sub_len = eend - epos;
    if (sub_len <= 0) {
      return -1;
    }
    if (sub_len > avail) {
      return -1;
    }
    sub = buf + epos;
    if (certc_parse_id_len(sub, sub_len, CERTC_CLASS_UNIVERSAL,
                           CERTC_ASN1_OCTET_STRING, &h_tmp, &d_tmp) != 0) {
      return -1;
    }
    ovh = h_tmp;
    ovd = d_tmp;
    if (ovh <= 0) {
      return -1;
    }
    if (ovh > sub_len) {
      return -1;
    }
    if (ovd < 0) {
      return -1;
    }
    if (ovd > (sub_len - ovh)) {
      return -1;
    }
    if ((ovh + ovd) != sub_len) {
      return -1;
    }
    pos = eend;
  }
  return 0;
}

/*@
  requires 0 <= len <= 65536;
  requires len == 0 || \valid_read(buf + (0 .. len - 1));
  requires \valid(out);
  ensures \result == 0 || \result == -1 || \result == -3;
  ensures \result == 0 ==> (out->version == 2U && out->tbs_len > 0U && out->sig_len > 0U);
*/
static int32_t certc_parse_x509_cert_core(const uint8_t *buf, int32_t len,
                                          certc_cert_summary_t *out) {
  int32_t h_tmp = 0;
  int32_t d_tmp = 0;
  uint64_t ts_tmp = 0ULL;
  int32_t seq_h = 0;
  int32_t seq_d = 0;
  int32_t tbs_h = 0;
  int32_t tbs_d = 0;
  int32_t tbs_pos = 0;
  int32_t tbs_end = 0;
  int32_t vh = 0;
  int32_t vd = 0;
  int32_t ih = 0;
  int32_t id = 0;
  int32_t sh = 0;
  int32_t sd = 0;
  int32_t sah = 0;
  int32_t sad = 0;
  int32_t issh = 0;
  int32_t issd = 0;
  int32_t valh = 0;
  int32_t vald = 0;
  int32_t nb_eaten = 0;
  int32_t na_eaten = 0;
  uint64_t nb_u64 = 0ULL;
  uint64_t na_u64 = 0ULL;
  int32_t subh = 0;
  int32_t subd = 0;
  int32_t sph = 0;
  int32_t spd = 0;
  int32_t algh = 0;
  int32_t algd = 0;
  int32_t pkh = 0;
  int32_t pkd = 0;
  int32_t exh = 0;
  int32_t exd = 0;
  int32_t esh = 0;
  int32_t esd = 0;
  int32_t sigh = 0;
  int32_t sigd = 0;
  int32_t off = 0;
  int32_t vpos = 0;
  int32_t vend = 0;
  int32_t pk_off = 0;
  int32_t sp_end = 0;
  int32_t iss_start = 0;
  int32_t iss_len = 0;
  int32_t subj_start = 0;
  int32_t subj_len = 0;
  int32_t tbs_sa_start = 0;
  int32_t tbs_sa_len = 0;
  int32_t avail = 0;
  int32_t avail2 = 0;
  int32_t sub_len = 0;
  int32_t tmp_off = 0;
  const uint8_t *sub;
  const uint8_t *sub2;
  uint8_t ver = 0U;

  out->tbs_start = 0U;
  out->tbs_len = 0U;
  out->version = 0U;
  out->serial_start = 0U;
  out->serial_len = 0U;
  out->tbs_sig_alg_start = 0U;
  out->tbs_sig_alg_len = 0U;
  out->issuer_start = 0U;
  out->issuer_len = 0U;
  out->not_before = 0ULL;
  out->not_after = 0ULL;
  out->subject_start = 0U;
  out->subject_len = 0U;
  out->subject_issuer_identical = 0U;
  out->spki_start = 0U;
  out->spki_len = 0U;
  out->spki_pub_key_start = 0U;
  out->spki_pub_key_len = 0U;
  out->sig_alg_start = 0U;
  out->sig_alg_len = 0U;
  out->sig_start = 0U;
  out->sig_len = 0U;
  if (len <= 0) {
    return -1;
  }

  /* 1. Outer SEQUENCE must consume the entire buffer (no trailing bytes) */
  if (certc_parse_id_len(buf, len, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_SEQUENCE,
                         &h_tmp, &d_tmp) != 0) {
    return -1;
  }
  seq_h = h_tmp;
  seq_d = d_tmp;
  if (seq_h <= 0) {
    return -1;
  }
  if (seq_h > len) {
    return -1;
  }
  if (seq_d < 0) {
    return -1;
  }
  if (seq_d > (len - seq_h)) {
    return -1;
  }
  if ((seq_h + seq_d) != len) {
    return -1;
  }
  off = seq_h;

  /* 2. tbsCertificate SEQUENCE */
  if (off >= len) {
    return -1;
  }
  avail = len - off;
  if (avail <= 0) {
    return -1;
  }
  sub = buf + off;
  if (certc_parse_id_len(sub, avail, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_SEQUENCE, &h_tmp, &d_tmp) != 0) {
    return -1;
  }
  tbs_h = h_tmp;
  tbs_d = d_tmp;
  if (tbs_h <= 0) {
    return -1;
  }
  if (tbs_h > avail) {
    return -1;
  }
  if (tbs_d < 0) {
    return -1;
  }
  if (tbs_d > (avail - tbs_h)) {
    return -1;
  }
  out->tbs_start = (uint32_t)off;
  out->tbs_len = (uint32_t)(tbs_h + tbs_d);
  tbs_pos = off + tbs_h;
  if (tbs_pos >= len) {
    return -1;
  }
  tbs_end = tbs_pos + tbs_d;
  if (tbs_end > len) {
    return -1;
  }

  /* 2a. version [0] EXPLICIT INTEGER (must be v3 == 2) */
  avail = len - tbs_pos;
  if (avail <= 0) {
    return -1;
  }
  sub_len = tbs_end - tbs_pos;
  if (sub_len <= 0) {
    return -1;
  }
  if (sub_len > avail) {
    return -1;
  }
  sub = buf + tbs_pos;
  if (certc_parse_id_len(sub, sub_len, CERTC_CLASS_CONTEXT_SPECIFIC, 0U, &h_tmp, &d_tmp) != 0) {
    return -1;
  }
  vh = h_tmp;
  vd = d_tmp;
  if (vh <= 0) {
    return -1;
  }
  if (vh > sub_len) {
    return -1;
  }
  if (vd <= 0) {
    return -1;
  }
  if (vd > (sub_len - vh)) {
    return -1;
  }
  tmp_off = tbs_pos + vh;
  if (tmp_off >= len) {
    return -1;
  }
  avail = len - tmp_off;
  if (avail <= 0) {
    return -1;
  }
  if (vd > avail) {
    return -1;
  }
  sub = buf + tmp_off;
  if (certc_parse_integer(sub, vd, CERTC_CLASS_UNIVERSAL,
                          CERTC_ASN1_INTEGER, 1U, &h_tmp, &d_tmp) != 0) {
    return -1;
  }
  ih = h_tmp;
  id = d_tmp;
  if (ih <= 0) {
    return -1;
  }
  if (ih > vd) {
    return -1;
  }
  if (id != 1) {
    return -1;
  }
  if ((ih + id) != vd) {
    return -1;
  }
  tmp_off = tmp_off + ih;
  if (tmp_off >= len) {
    return -1;
  }
  avail = len - tmp_off;
  if (avail <= 0) {
    return -1;
  }
  sub = buf + tmp_off;
  ver = sub[0];
  if (ver != 2U) {
    return -3;
  }
  out->version = (uint32_t)ver;
  tbs_pos = tbs_pos + vh + vd;
  if (tbs_pos >= len) {
    return -1;
  }
  if (tbs_pos > tbs_end) {
    return -1;
  }

  /* 2b. serialNumber INTEGER */
  avail = len - tbs_pos;
  if (avail <= 0) {
    return -1;
  }
  sub_len = tbs_end - tbs_pos;
  if (sub_len <= 0) {
    return -1;
  }
  if (sub_len > avail) {
    return -1;
  }
  sub = buf + tbs_pos;
  if (certc_parse_integer(sub, sub_len, CERTC_CLASS_UNIVERSAL,
                          CERTC_ASN1_INTEGER, 0U, &h_tmp, &d_tmp) != 0) {
    return -1;
  }
  sh = h_tmp;
  sd = d_tmp;
  if (sh <= 0) {
    return -1;
  }
  if (sh > sub_len) {
    return -1;
  }
  if (sd <= 0) {
    return -1;
  }
  if (sd > (sub_len - sh)) {
    return -1;
  }
  out->serial_start = (uint32_t)(tbs_pos + sh);
  out->serial_len = (uint32_t)sd;
  tbs_pos = tbs_pos + sh + sd;
  if (tbs_pos >= len) {
    return -1;
  }
  if (tbs_pos > tbs_end) {
    return -1;
  }

  /* 2c. inner signature AlgorithmIdentifier SEQUENCE */
  avail = len - tbs_pos;
  if (avail <= 0) {
    return -1;
  }
  sub_len = tbs_end - tbs_pos;
  if (sub_len <= 0) {
    return -1;
  }
  if (sub_len > avail) {
    return -1;
  }
  sub = buf + tbs_pos;
  if (certc_parse_id_len(sub, sub_len, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_SEQUENCE, &h_tmp, &d_tmp) != 0) {
    return -1;
  }
  sah = h_tmp;
  sad = d_tmp;
  if (sah <= 0) {
    return -1;
  }
  if (sah > sub_len) {
    return -1;
  }
  if (sad < 0) {
    return -1;
  }
  if (sad > (sub_len - sah)) {
    return -1;
  }
  tbs_sa_start = tbs_pos;
  tbs_sa_len = sah + sad;
  if (tbs_sa_len > sub_len) {
    return -1;
  }
  out->tbs_sig_alg_start = (uint32_t)tbs_sa_start;
  out->tbs_sig_alg_len = (uint32_t)tbs_sa_len;
  tbs_pos = tbs_pos + tbs_sa_len;
  if (tbs_pos >= len) {
    return -1;
  }
  if (tbs_pos > tbs_end) {
    return -1;
  }

  /* 2d. issuer Name SEQUENCE */
  avail = len - tbs_pos;
  if (avail <= 0) {
    return -1;
  }
  sub_len = tbs_end - tbs_pos;
  if (sub_len <= 0) {
    return -1;
  }
  if (sub_len > avail) {
    return -1;
  }
  sub = buf + tbs_pos;
  if (certc_parse_id_len(sub, sub_len, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_SEQUENCE, &h_tmp, &d_tmp) != 0) {
    return -1;
  }
  issh = h_tmp;
  issd = d_tmp;
  if (issh <= 0) {
    return -1;
  }
  if (issh > sub_len) {
    return -1;
  }
  if (issd <= 0) {
    return -1;
  }
  if (issd > (sub_len - issh)) {
    return -1;
  }
  iss_start = tbs_pos;
  iss_len = issh + issd;
  if (iss_len > sub_len) {
    return -1;
  }
  out->issuer_start = (uint32_t)iss_start;
  out->issuer_len = (uint32_t)iss_len;
  tbs_pos = tbs_pos + iss_len;
  if (tbs_pos >= len) {
    return -1;
  }
  if (tbs_pos > tbs_end) {
    return -1;
  }

  /* 2e. validity SEQUENCE { notBefore, notAfter } with notBefore < notAfter */
  avail = len - tbs_pos;
  if (avail <= 0) {
    return -1;
  }
  sub_len = tbs_end - tbs_pos;
  if (sub_len <= 0) {
    return -1;
  }
  if (sub_len > avail) {
    return -1;
  }
  sub = buf + tbs_pos;
  if (certc_parse_id_len(sub, sub_len, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_SEQUENCE, &h_tmp, &d_tmp) != 0) {
    return -1;
  }
  valh = h_tmp;
  vald = d_tmp;
  if (valh <= 0) {
    return -1;
  }
  if (valh > sub_len) {
    return -1;
  }
  if (vald <= 0) {
    return -1;
  }
  if (vald > (sub_len - valh)) {
    return -1;
  }
  vpos = tbs_pos + valh;
  if (vpos >= len) {
    return -1;
  }
  if (vpos > tbs_end) {
    return -1;
  }
  vend = vpos + vald;
  if (vend > tbs_end) {
    return -1;
  }

  avail = len - vpos;
  if (avail <= 0) {
    return -1;
  }
  sub_len = vend - vpos;
  if (sub_len <= 0) {
    return -1;
  }
  if (sub_len > avail) {
    return -1;
  }
  sub = buf + vpos;
  if (certc_parse_utctime(sub, sub_len, &h_tmp, &ts_tmp) != 0) {
    return -1;
  }
  nb_eaten = h_tmp;
  nb_u64 = ts_tmp;
  if (nb_eaten <= 0) {
    return -1;
  }
  if (nb_eaten > sub_len) {
    return -1;
  }
  vpos = vpos + nb_eaten;
  if (vpos >= len) {
    return -1;
  }
  if (vpos > vend) {
    return -1;
  }

  avail = len - vpos;
  if (avail <= 0) {
    return -1;
  }
  sub_len = vend - vpos;
  if (sub_len <= 0) {
    return -1;
  }
  if (sub_len > avail) {
    return -1;
  }
  sub = buf + vpos;
  if (certc_parse_utctime(sub, sub_len, &h_tmp, &ts_tmp) != 0) {
    return -1;
  }
  na_eaten = h_tmp;
  na_u64 = ts_tmp;
  if (na_eaten <= 0) {
    return -1;
  }
  if (na_eaten != sub_len) {
    return -1;
  }
  if (nb_u64 >= na_u64) {
    return -1;
  }
  out->not_before = nb_u64;
  out->not_after = na_u64;
  tbs_pos = vend;
  if (tbs_pos >= len) {
    return -1;
  }

  /* 2f. subject Name SEQUENCE */
  avail = len - tbs_pos;
  if (avail <= 0) {
    return -1;
  }
  sub_len = tbs_end - tbs_pos;
  if (sub_len <= 0) {
    return -1;
  }
  if (sub_len > avail) {
    return -1;
  }
  sub = buf + tbs_pos;
  if (certc_parse_id_len(sub, sub_len, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_SEQUENCE, &h_tmp, &d_tmp) != 0) {
    return -1;
  }
  subh = h_tmp;
  subd = d_tmp;
  if (subh <= 0) {
    return -1;
  }
  if (subh > sub_len) {
    return -1;
  }
  if (subd < 0) {
    return -1;
  }
  if (subd > (sub_len - subh)) {
    return -1;
  }
  subj_start = tbs_pos;
  subj_len = subh + subd;
  if (subj_len > sub_len) {
    return -1;
  }
  out->subject_start = (uint32_t)subj_start;
  out->subject_len = (uint32_t)subj_len;
  if (iss_len == subj_len) {
    if (iss_start < len) {
      avail = len - iss_start;
      if (avail > 0) {
        if (iss_len <= avail) {
          sub = buf + iss_start;
          if (subj_start < len) {
            avail2 = len - subj_start;
            if (avail2 > 0) {
              if (iss_len <= avail2) {
                sub2 = buf + subj_start;
                if (certc_bufs_differ(sub, sub2, iss_len) == 0) {
                  out->subject_issuer_identical = 1U;
                }
              }
            }
          }
        }
      }
    }
  }
  tbs_pos = tbs_pos + subj_len;
  if (tbs_pos >= len) {
    return -1;
  }
  if (tbs_pos > tbs_end) {
    return -1;
  }

  /* 2g. subjectPublicKeyInfo SEQUENCE */
  avail = len - tbs_pos;
  if (avail <= 0) {
    return -1;
  }
  sub_len = tbs_end - tbs_pos;
  if (sub_len <= 0) {
    return -1;
  }
  if (sub_len > avail) {
    return -1;
  }
  sub = buf + tbs_pos;
  if (certc_parse_id_len(sub, sub_len, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_SEQUENCE, &h_tmp, &d_tmp) != 0) {
    return -1;
  }
  sph = h_tmp;
  spd = d_tmp;
  if (sph <= 0) {
    return -1;
  }
  if (sph > sub_len) {
    return -1;
  }
  if (spd <= 0) {
    return -1;
  }
  if (spd > (sub_len - sph)) {
    return -1;
  }
  out->spki_start = (uint32_t)tbs_pos;
  out->spki_len = (uint32_t)(sph + spd);
  sp_end = tbs_pos + sph + spd;
  if (sp_end > tbs_end) {
    return -1;
  }

  tmp_off = tbs_pos + sph;
  if (tmp_off >= len) {
    return -1;
  }
  if (tmp_off > sp_end) {
    return -1;
  }
  avail = len - tmp_off;
  if (avail <= 0) {
    return -1;
  }
  sub_len = sp_end - tmp_off;
  if (sub_len <= 0) {
    return -1;
  }
  if (sub_len > avail) {
    return -1;
  }
  sub = buf + tmp_off;
  if (certc_parse_id_len(sub, sub_len, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_SEQUENCE, &h_tmp, &d_tmp) != 0) {
    return -1;
  }
  algh = h_tmp;
  algd = d_tmp;
  if (algh <= 0) {
    return -1;
  }
  if (algh > sub_len) {
    return -1;
  }
  if (algd < 0) {
    return -1;
  }
  if (algd > (sub_len - algh)) {
    return -1;
  }
  pk_off = tmp_off + algh + algd;
  if (pk_off >= len) {
    return -1;
  }
  if (pk_off > sp_end) {
    return -1;
  }
  avail = len - pk_off;
  if (avail <= 0) {
    return -1;
  }
  sub_len = sp_end - pk_off;
  if (sub_len <= 0) {
    return -1;
  }
  if (sub_len > avail) {
    return -1;
  }
  sub = buf + pk_off;
  if (certc_parse_id_len(sub, sub_len, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_BIT_STRING, &h_tmp, &d_tmp) != 0) {
    return -1;
  }
  pkh = h_tmp;
  pkd = d_tmp;
  if (pkh <= 0) {
    return -1;
  }
  if (pkh > sub_len) {
    return -1;
  }
  if (pkd < 0) {
    return -1;
  }
  if (pkd > (sub_len - pkh)) {
    return -1;
  }
  if ((pkh + pkd) != sub_len) {
    return -1;
  }
  out->spki_pub_key_start = (uint32_t)pk_off;
  out->spki_pub_key_len = (uint32_t)(pkh + pkd);
  tbs_pos = sp_end;

  /* 2h. optional extensions [3] EXPLICIT SEQUENCE OF Extension */
  if (tbs_pos < tbs_end) {
    if (tbs_pos >= len) {
      return -1;
    }
    avail = len - tbs_pos;
    if (avail <= 0) {
      return -1;
    }
    sub_len = tbs_end - tbs_pos;
    if (sub_len <= 0) {
      return -1;
    }
    if (sub_len > avail) {
      return -1;
    }
    sub = buf + tbs_pos;
    if (certc_parse_id_len(sub, sub_len, CERTC_CLASS_CONTEXT_SPECIFIC, 3U, &h_tmp, &d_tmp) != 0) {
      return -1;
    }
    exh = h_tmp;
    exd = d_tmp;
    if (exh <= 0) {
      return -1;
    }
    if (exh > sub_len) {
      return -1;
    }
    if (exd <= 0) {
      return -1;
    }
    if (exd > (sub_len - exh)) {
      return -1;
    }
    if ((exh + exd) != sub_len) {
      return -1;
    }
    tmp_off = tbs_pos + exh;
    if (tmp_off >= len) {
      return -1;
    }
    avail = len - tmp_off;
    if (avail <= 0) {
      return -1;
    }
    if (exd > avail) {
      return -1;
    }
    sub = buf + tmp_off;
    if (certc_parse_id_len(sub, exd, CERTC_CLASS_UNIVERSAL,
                           CERTC_ASN1_SEQUENCE, &h_tmp, &d_tmp) != 0) {
      return -1;
    }
    esh = h_tmp;
    esd = d_tmp;
    if (esh <= 0) {
      return -1;
    }
    if (esh > exd) {
      return -1;
    }
    if (esd <= 0) {
      return -1;
    }
    if (esd > (exd - esh)) {
      return -1;
    }
    if ((esh + esd) != exd) {
      return -1;
    }
    tmp_off = tmp_off + esh;
    if (tmp_off >= len) {
      return -1;
    }
    avail = len - tmp_off;
    if (avail <= 0) {
      return -1;
    }
    if (esd > avail) {
      return -1;
    }
    sub = buf + tmp_off;
    if (certc_check_extensions_seq(sub, esd) != 0) {
      return -1;
    }
  }

  /* 3. outer signatureAlgorithm must match tbsCertificate.signature byte-for-byte */
  off = tbs_end;
  if (off >= len) {
    return -1;
  }
  avail = len - off;
  if (avail <= 0) {
    return -1;
  }
  if (tbs_sa_len <= 0) {
    return -1;
  }
  if (tbs_sa_len > avail) {
    return -1;
  }
  sub2 = buf + off;
  if (tbs_sa_start >= len) {
    return -1;
  }
  avail2 = len - tbs_sa_start;
  if (avail2 <= 0) {
    return -1;
  }
  if (tbs_sa_len > avail2) {
    return -1;
  }
  sub = buf + tbs_sa_start;
  if (certc_bufs_differ(sub, sub2, tbs_sa_len) != 0) {
    return -1;
  }
  out->sig_alg_start = (uint32_t)off;
  out->sig_alg_len = (uint32_t)tbs_sa_len;
  off = off + tbs_sa_len;
  if (off >= len) {
    return -1;
  }

  /* 4. signatureValue BIT STRING must consume exact remaining bytes */
  avail = len - off;
  if (avail <= 0) {
    return -1;
  }
  sub = buf + off;
  if (certc_parse_id_len(sub, avail, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_BIT_STRING, &h_tmp, &d_tmp) != 0) {
    return -1;
  }
  sigh = h_tmp;
  sigd = d_tmp;
  if (sigh <= 0) {
    return -1;
  }
  if (sigh > avail) {
    return -1;
  }
  if (sigd < 0) {
    return -1;
  }
  if (sigd > (avail - sigh)) {
    return -1;
  }
  if ((sigh + sigd) != avail) {
    return -1;
  }
  out->sig_start = (uint32_t)off;
  out->sig_len = (uint32_t)(sigh + sigd);
  return 0;
}

/*@
  requires 0 <= len <= 65536;
  requires len == 0 || \valid_read(buf + (0 .. len - 1));
  requires \valid(out);
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==> (out->version == 1U && out->tbs_len > 0U && out->sig_len > 0U);
*/
static int32_t certc_parse_x509_crl_core(const uint8_t *buf, int32_t len,
                                         certc_crl_summary_t *out) {
  int32_t h_tmp = 0;
  int32_t d_tmp = 0;
  uint64_t ts_tmp = 0ULL;
  int32_t seq_h = 0;
  int32_t seq_d = 0;
  int32_t tbs_h = 0;
  int32_t tbs_d = 0;
  int32_t pos = 0;
  int32_t tbs_end = 0;
  int32_t vh = 0;
  int32_t vd = 0;
  int32_t sah = 0;
  int32_t sad = 0;
  int32_t issh = 0;
  int32_t issd = 0;
  int32_t tu_eaten = 0;
  int32_t nu_eaten = 0;
  uint64_t tu_u64 = 0ULL;
  uint64_t nu_u64 = 0ULL;
  int32_t rh = 0;
  int32_t rd = 0;
  int32_t exh = 0;
  int32_t exd = 0;
  int32_t esh = 0;
  int32_t esd = 0;
  int32_t sigh = 0;
  int32_t sigd = 0;
  int32_t off = 0;
  int32_t tbs_sa_start = 0;
  int32_t tbs_sa_len = 0;
  int32_t avail = 0;
  int32_t avail2 = 0;
  int32_t sub_len = 0;
  int32_t tmp_off = 0;
  const uint8_t *sub;
  const uint8_t *sub2;

  out->tbs_start = 0U;
  out->tbs_len = 0U;
  out->version = 0U;
  out->tbs_sig_alg_start = 0U;
  out->tbs_sig_alg_len = 0U;
  out->issuer_start = 0U;
  out->issuer_len = 0U;
  out->this_update = 0ULL;
  out->next_update = 0ULL;
  out->has_revoked_certs = 0U;
  out->sig_alg_start = 0U;
  out->sig_alg_len = 0U;
  out->sig_start = 0U;
  out->sig_len = 0U;
  if (len <= 0) {
    return -1;
  }

  /* 1. Outer SEQUENCE must consume entire buffer */
  if (certc_parse_id_len(buf, len, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_SEQUENCE,
                         &h_tmp, &d_tmp) != 0) {
    return -1;
  }
  seq_h = h_tmp;
  seq_d = d_tmp;
  if (seq_h <= 0) {
    return -1;
  }
  if (seq_h > len) {
    return -1;
  }
  if (seq_d < 0) {
    return -1;
  }
  if (seq_d > (len - seq_h)) {
    return -1;
  }
  if ((seq_h + seq_d) != len) {
    return -1;
  }
  off = seq_h;

  /* 2. tbsCertList SEQUENCE */
  if (off >= len) {
    return -1;
  }
  avail = len - off;
  if (avail <= 0) {
    return -1;
  }
  sub = buf + off;
  if (certc_parse_id_len(sub, avail, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_SEQUENCE, &h_tmp, &d_tmp) != 0) {
    return -1;
  }
  tbs_h = h_tmp;
  tbs_d = d_tmp;
  if (tbs_h <= 0) {
    return -1;
  }
  if (tbs_h > avail) {
    return -1;
  }
  if (tbs_d <= 0) {
    return -1;
  }
  if (tbs_d > (avail - tbs_h)) {
    return -1;
  }
  out->tbs_start = (uint32_t)off;
  out->tbs_len = (uint32_t)(tbs_h + tbs_d);
  pos = off + tbs_h;
  if (pos >= len) {
    return -1;
  }
  tbs_end = pos + tbs_d;
  if (tbs_end > len) {
    return -1;
  }

  /* 2a. version INTEGER (v2 == 1) */
  avail = len - pos;
  if (avail <= 0) {
    return -1;
  }
  sub_len = tbs_end - pos;
  if (sub_len <= 0) {
    return -1;
  }
  if (sub_len > avail) {
    return -1;
  }
  sub = buf + pos;
  if (certc_parse_integer(sub, sub_len, CERTC_CLASS_UNIVERSAL,
                          CERTC_ASN1_INTEGER, 1U, &h_tmp, &d_tmp) != 0) {
    return -1;
  }
  vh = h_tmp;
  vd = d_tmp;
  if (vh <= 0) {
    return -1;
  }
  if (vh > sub_len) {
    return -1;
  }
  if (vd != 1) {
    return -1;
  }
  if (vd > (sub_len - vh)) {
    return -1;
  }
  tmp_off = pos + vh;
  if (tmp_off >= len) {
    return -1;
  }
  avail = len - tmp_off;
  if (avail <= 0) {
    return -1;
  }
  sub = buf + tmp_off;
  if (sub[0] != 1U) {
    return -1;
  }
  out->version = 1U;
  pos = pos + vh + vd;
  if (pos >= len) {
    return -1;
  }
  if (pos > tbs_end) {
    return -1;
  }

  /* 2b. inner signature AlgorithmIdentifier SEQUENCE */
  avail = len - pos;
  if (avail <= 0) {
    return -1;
  }
  sub_len = tbs_end - pos;
  if (sub_len <= 0) {
    return -1;
  }
  if (sub_len > avail) {
    return -1;
  }
  sub = buf + pos;
  if (certc_parse_id_len(sub, sub_len, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_SEQUENCE, &h_tmp, &d_tmp) != 0) {
    return -1;
  }
  sah = h_tmp;
  sad = d_tmp;
  if (sah <= 0) {
    return -1;
  }
  if (sah > sub_len) {
    return -1;
  }
  if (sad < 0) {
    return -1;
  }
  if (sad > (sub_len - sah)) {
    return -1;
  }
  tbs_sa_start = pos;
  tbs_sa_len = sah + sad;
  if (tbs_sa_len > sub_len) {
    return -1;
  }
  out->tbs_sig_alg_start = (uint32_t)tbs_sa_start;
  out->tbs_sig_alg_len = (uint32_t)tbs_sa_len;
  pos = pos + tbs_sa_len;
  if (pos >= len) {
    return -1;
  }
  if (pos > tbs_end) {
    return -1;
  }

  /* 2c. issuer Name SEQUENCE */
  avail = len - pos;
  if (avail <= 0) {
    return -1;
  }
  sub_len = tbs_end - pos;
  if (sub_len <= 0) {
    return -1;
  }
  if (sub_len > avail) {
    return -1;
  }
  sub = buf + pos;
  if (certc_parse_id_len(sub, sub_len, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_SEQUENCE, &h_tmp, &d_tmp) != 0) {
    return -1;
  }
  issh = h_tmp;
  issd = d_tmp;
  if (issh <= 0) {
    return -1;
  }
  if (issh > sub_len) {
    return -1;
  }
  if (issd <= 0) {
    return -1;
  }
  if (issd > (sub_len - issh)) {
    return -1;
  }
  out->issuer_start = (uint32_t)pos;
  out->issuer_len = (uint32_t)(issh + issd);
  pos = pos + issh + issd;
  if (pos >= len) {
    return -1;
  }
  if (pos > tbs_end) {
    return -1;
  }

  /* 2d. thisUpdate, nextUpdate with thisUpdate < nextUpdate */
  avail = len - pos;
  if (avail <= 0) {
    return -1;
  }
  sub_len = tbs_end - pos;
  if (sub_len <= 0) {
    return -1;
  }
  if (sub_len > avail) {
    return -1;
  }
  sub = buf + pos;
  if (certc_parse_utctime(sub, sub_len, &h_tmp, &ts_tmp) != 0) {
    return -1;
  }
  tu_eaten = h_tmp;
  tu_u64 = ts_tmp;
  if (tu_eaten <= 0) {
    return -1;
  }
  if (tu_eaten > sub_len) {
    return -1;
  }
  pos = pos + tu_eaten;
  if (pos >= len) {
    return -1;
  }
  if (pos > tbs_end) {
    return -1;
  }

  avail = len - pos;
  if (avail <= 0) {
    return -1;
  }
  sub_len = tbs_end - pos;
  if (sub_len <= 0) {
    return -1;
  }
  if (sub_len > avail) {
    return -1;
  }
  sub = buf + pos;
  if (certc_parse_utctime(sub, sub_len, &h_tmp, &ts_tmp) != 0) {
    return -1;
  }
  nu_eaten = h_tmp;
  nu_u64 = ts_tmp;
  if (nu_eaten <= 0) {
    return -1;
  }
  if (nu_eaten > sub_len) {
    return -1;
  }
  if (tu_u64 >= nu_u64) {
    return -1;
  }
  out->this_update = tu_u64;
  out->next_update = nu_u64;
  pos = pos + nu_eaten;
  if (pos > tbs_end) {
    return -1;
  }

  /* 2e. optional revokedCertificates SEQUENCE */
  if (pos < tbs_end) {
    if (pos >= len) {
      return -1;
    }
    avail = len - pos;
    if (avail <= 0) {
      return -1;
    }
    sub_len = tbs_end - pos;
    if (sub_len <= 0) {
      return -1;
    }
    if (sub_len > avail) {
      return -1;
    }
    sub = buf + pos;
    if (sub[0] == 0x30U) {
      if (certc_parse_id_len(sub, sub_len, CERTC_CLASS_UNIVERSAL,
                             CERTC_ASN1_SEQUENCE, &h_tmp, &d_tmp) != 0) {
        return -1;
      }
      rh = h_tmp;
      rd = d_tmp;
      if (rh <= 0) {
        return -1;
      }
      if (rh > sub_len) {
        return -1;
      }
      if (rd <= 0) {
        return -1;
      }
      if (rd > (sub_len - rh)) {
        return -1;
      }
      out->has_revoked_certs = 1U;
      pos = pos + rh + rd;
      if (pos > tbs_end) {
        return -1;
      }
    }
  }

  /* 2f. optional crlExtensions [0] EXPLICIT SEQUENCE OF Extension */
  if (pos < tbs_end) {
    if (pos >= len) {
      return -1;
    }
    avail = len - pos;
    if (avail <= 0) {
      return -1;
    }
    sub_len = tbs_end - pos;
    if (sub_len <= 0) {
      return -1;
    }
    if (sub_len > avail) {
      return -1;
    }
    sub = buf + pos;
    if (certc_parse_id_len(sub, sub_len, CERTC_CLASS_CONTEXT_SPECIFIC, 0U, &h_tmp, &d_tmp) != 0) {
      return -1;
    }
    exh = h_tmp;
    exd = d_tmp;
    if (exh <= 0) {
      return -1;
    }
    if (exh > sub_len) {
      return -1;
    }
    if (exd <= 0) {
      return -1;
    }
    if (exd > (sub_len - exh)) {
      return -1;
    }
    if ((exh + exd) != sub_len) {
      return -1;
    }
    tmp_off = pos + exh;
    if (tmp_off >= len) {
      return -1;
    }
    avail = len - tmp_off;
    if (avail <= 0) {
      return -1;
    }
    if (exd > avail) {
      return -1;
    }
    sub = buf + tmp_off;
    if (certc_parse_id_len(sub, exd, CERTC_CLASS_UNIVERSAL,
                           CERTC_ASN1_SEQUENCE, &h_tmp, &d_tmp) != 0) {
      return -1;
    }
    esh = h_tmp;
    esd = d_tmp;
    if (esh <= 0) {
      return -1;
    }
    if (esh > exd) {
      return -1;
    }
    if (esd <= 0) {
      return -1;
    }
    if (esd > (exd - esh)) {
      return -1;
    }
    if ((esh + esd) != exd) {
      return -1;
    }
    tmp_off = tmp_off + esh;
    if (tmp_off >= len) {
      return -1;
    }
    avail = len - tmp_off;
    if (avail <= 0) {
      return -1;
    }
    if (esd > avail) {
      return -1;
    }
    sub = buf + tmp_off;
    if (certc_check_extensions_seq(sub, esd) != 0) {
      return -1;
    }
  }

  /* 3. outer signatureAlgorithm must match tbsCertList.signature byte-for-byte */
  off = tbs_end;
  if (off >= len) {
    return -1;
  }
  avail = len - off;
  if (avail <= 0) {
    return -1;
  }
  if (tbs_sa_len <= 0) {
    return -1;
  }
  if (tbs_sa_len > avail) {
    return -1;
  }
  sub2 = buf + off;
  if (tbs_sa_start >= len) {
    return -1;
  }
  avail2 = len - tbs_sa_start;
  if (avail2 <= 0) {
    return -1;
  }
  if (tbs_sa_len > avail2) {
    return -1;
  }
  sub = buf + tbs_sa_start;
  if (certc_bufs_differ(sub, sub2, tbs_sa_len) != 0) {
    return -1;
  }
  out->sig_alg_start = (uint32_t)off;
  out->sig_alg_len = (uint32_t)tbs_sa_len;
  off = off + tbs_sa_len;
  if (off >= len) {
    return -1;
  }

  /* 4. signatureValue BIT STRING must consume exact remaining bytes */
  avail = len - off;
  if (avail <= 0) {
    return -1;
  }
  sub = buf + off;
  if (certc_parse_id_len(sub, avail, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_BIT_STRING, &h_tmp, &d_tmp) != 0) {
    return -1;
  }
  sigh = h_tmp;
  sigd = d_tmp;
  if (sigh <= 0) {
    return -1;
  }
  if (sigh > avail) {
    return -1;
  }
  if (sigd < 0) {
    return -1;
  }
  if (sigd > (avail - sigh)) {
    return -1;
  }
  if ((sigh + sigd) != avail) {
    return -1;
  }
  out->sig_start = (uint32_t)off;
  out->sig_len = (uint32_t)(sigh + sigd);
  return 0;
}

/*@
  requires 0 <= len <= 65536;
  requires len == 0 || \valid_read(buf + (0 .. len - 1));
  requires \valid(out) && \valid(eaten_out);
  ensures \result == 0 || \result == 1 || \result == -1 || \result == -3;
  ensures \result == 0 ==> (*eaten_out > 0 && out->version == 2U);
*/
static int32_t certc_parse_x509_cert_relaxed(const uint8_t *buf, int32_t len,
                                             certc_cert_summary_t *out,
                                             int32_t *eaten_out) {
  int32_t h_tmp = 0;
  int32_t d_tmp = 0;
  int32_t hdr_len = 0;
  int32_t data_len = 0;
  int32_t total = 0;
  int32_t z = 0;
  int32_t avail = 0;
  const uint8_t *sub;

  *eaten_out = 0;
  if (len <= 0) {
    return -1;
  }
  if (certc_parse_id_len(buf, len, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_SEQUENCE,
                         &h_tmp, &d_tmp) != 0) {
    return 1;
  }
  hdr_len = h_tmp;
  data_len = d_tmp;
  if (hdr_len <= 0) {
    return -1;
  }
  if (hdr_len > len) {
    return -1;
  }
  if (data_len < 0) {
    return -1;
  }
  if (data_len > (len - hdr_len)) {
    return -1;
  }
  total = hdr_len + data_len;
  if (total <= 0) {
    return -1;
  }
  if (z >= len) {
    return -1;
  }
  avail = len - z;
  if (avail <= 0) {
    return -1;
  }
  if (total > avail) {
    return -1;
  }
  sub = buf + z;
  *eaten_out = total;
  return certc_parse_x509_cert_core(sub, total, out);
}

/*@
  requires 0 <= len <= 65536;
  requires len == 0 || \valid_read(buf + (0 .. len - 1));
  requires \valid(out) && \valid(eaten_out);
  ensures \result == 0 || \result == 1 || \result == -1;
  ensures \result == 0 ==> (*eaten_out > 0 && out->version == 1U);
*/
static int32_t certc_parse_x509_crl_relaxed(const uint8_t *buf, int32_t len,
                                            certc_crl_summary_t *out,
                                            int32_t *eaten_out) {
  int32_t h_tmp = 0;
  int32_t d_tmp = 0;
  int32_t hdr_len = 0;
  int32_t data_len = 0;
  int32_t total = 0;
  int32_t z = 0;
  int32_t avail = 0;
  const uint8_t *sub;

  *eaten_out = 0;
  if (len <= 0) {
    return -1;
  }
  if (certc_parse_id_len(buf, len, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_SEQUENCE,
                         &h_tmp, &d_tmp) != 0) {
    return 1;
  }
  hdr_len = h_tmp;
  data_len = d_tmp;
  if (hdr_len <= 0) {
    return -1;
  }
  if (hdr_len > len) {
    return -1;
  }
  if (data_len < 0) {
    return -1;
  }
  if (data_len > (len - hdr_len)) {
    return -1;
  }
  total = hdr_len + data_len;
  if (total <= 0) {
    return -1;
  }
  if (z >= len) {
    return -1;
  }
  avail = len - z;
  if (avail <= 0) {
    return -1;
  }
  if (total > avail) {
    return -1;
  }
  sub = buf + z;
  *eaten_out = total;
  return certc_parse_x509_crl_core(sub, total, out);
}

/* =========================================================================
 * FNV-1a 32-bit Digest Accumulator & Output Formatter
 * ========================================================================= */

static uint32_t fnv1a_u32(uint32_t h, uint32_t v) {
  uint32_t b0 = v & 0xFFU;
  uint32_t b1 = (v >> 8U) & 0xFFU;
  uint32_t b2 = (v >> 16U) & 0xFFU;
  uint32_t b3 = (v >> 24U) & 0xFFU;
  h = (h ^ b0) * 16777619U;
  h = (h ^ b1) * 16777619U;
  h = (h ^ b2) * 16777619U;
  h = (h ^ b3) * 16777619U;
  return h;
}

/*@
  requires 0 <= len <= 65536;
  requires len == 0 || \valid_read(buf + (0 .. len - 1));
*/
static uint32_t fnv1a_bytes(uint32_t h, const uint8_t *buf, int32_t len) {
  int32_t i;
  for (i = 0; i < len; i = i + 1) {
    h = (h ^ (uint32_t)buf[i]) * 16777619U;
  }
  return h;
}

static void emit_digest_line(uint32_t v) {
  static const uint8_t PREFIX[13] = {
    0x43U, 0x45U, 0x52U, 0x54U, 0x43U, 0x5FU, 0x44U,
    0x49U, 0x47U, 0x45U, 0x53U, 0x54U, 0x3DU
  };
  uint32_t i;
  int32_t shift;
  for (i = 0U; i < 13U; i = i + 1U) {
    putchar((int32_t)PREFIX[i]);
  }
  for (shift = 28; shift >= 0; shift = shift - 4) {
    uint32_t nib = (v >> (uint32_t)shift) & 0xFU;
    int32_t ch = 48;
    if (nib < 10U) {
      ch = 48 + (int32_t)nib;
    } else {
      ch = 87 + (int32_t)nib;
    }
    putchar(ch);
  }
  putchar(10);
}

int main(void) {
  certc_cert_summary_t cert_s;
  certc_crl_summary_t crl_s;
  uint8_t work_cert[524];
  uint8_t work_crl[324];
  uint8_t tmp_len[260];
  uint8_t tmp_int[8];
  uint8_t tmp_bool[4];
  uint8_t tmp_null[4];
  uint8_t tiny1[1];
  uint8_t b1[4];
  uint8_t b2[4];
  int32_t adv = 0;
  int32_t eaten = 0;
  int32_t parsed = 0;
  int32_t clen = 0;
  int32_t tbs_off = 0;
  int32_t tbs_sz = 0;
  uint32_t cls_tmp = 0U;
  uint32_t tag_tmp = 0U;
  uint64_t t1 = 0ULL;
  uint64_t t2 = 0ULL;
  uint32_t digest = 2166136261U;

  certc_cert_summary_init(&cert_s);
  certc_crl_summary_init(&crl_s);
  init_zero_bytes(work_cert, 200);
  init_zero_bytes(work_cert + 200, 200);
  init_zero_bytes(work_cert + 400, 124);
  init_zero_bytes(work_crl, 200);
  init_zero_bytes(work_crl + 200, 124);
  init_zero_bytes(tmp_len, 200);
  init_zero_bytes(tmp_len + 200, 60);
  init_zero_bytes(tmp_int, 8);
  init_zero_bytes(tmp_bool, 4);
  init_zero_bytes(tmp_null, 4);
  init_zero_bytes(tiny1, 1);
  init_zero_bytes(b1, 4);
  init_zero_bytes(b2, 4);

  /* 1. Pure scalar helpers verified by Rocq CertifiedEvaRelChecker */
  if (x509_tlv_total_bytes(4, 515) != 519) {
    return 1;
  }
  if (x509_der_len_header_bytes(127) != 1) {
    return 2;
  }
  if (x509_der_len_header_bytes(128) != 2) {
    return 3;
  }
  if (x509_der_len_header_bytes(256) != 3) {
    return 4;
  }
  if (x509_slice_end_offset(4, 396) != 400) {
    return 5;
  }

  /* 2. DER get_length & boundary truncation checks (short, long, indefinite, non-minimal, overflow) */
  tiny1[0] = 0x81U;
  if (certc_get_identifier(tiny1, 0, &cls_tmp, &tag_tmp, &eaten) == 0) {
    return 80;
  }
  if (certc_get_length(tiny1, 1, &adv, &eaten) == 0) {
    return 81;
  }
  if (certc_parse_boolean(tiny1, 1, &eaten) == 0) {
    return 82;
  }
  if (certc_parse_null(tiny1, 1, &parsed) == 0) {
    return 83;
  }
  if (certc_parse_utctime(tiny1, 1, &eaten, &t1) == 0) {
    return 84;
  }
  if (certc_parse_id_len(tiny1, 1, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_SEQUENCE,
                         &parsed, &clen) == 0) {
    return 85;
  }
  if (certc_parse_integer(tiny1, 1, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_INTEGER,
                          0U, &parsed, &clen) == 0) {
    return 86;
  }

  tmp_len[0] = 0x05U;
  if (certc_get_length(tmp_len, 6, &adv, &eaten) != 0) {
    return 6;
  }
  if (adv != 5) {
    return 7;
  }
  if (eaten != 1) {
    return 8;
  }
  tmp_len[0] = 0x81U;
  tmp_len[1] = 0x80U;
  if (certc_get_length(tmp_len, 130, &adv, &eaten) != 0) {
    return 9;
  }
  if (adv != 128) {
    return 10;
  }
  if (eaten != 2) {
    return 11;
  }
  tmp_len[0] = 0x82U;
  tmp_len[1] = 0x01U;
  tmp_len[2] = 0x00U;
  if (certc_get_length(tmp_len, 259, &adv, &eaten) != 0) {
    return 12;
  }
  if (adv != 256) {
    return 13;
  }
  if (eaten != 3) {
    return 14;
  }
  /* Indefinite 0x80 rejected */
  tmp_len[0] = 0x80U;
  if (certc_get_length(tmp_len, 3, &adv, &eaten) == 0) {
    return 15;
  }
  /* Non-minimal 1b 81 7f rejected */
  tmp_len[0] = 0x81U;
  tmp_len[1] = 0x7FU;
  if (certc_get_length(tmp_len, 130, &adv, &eaten) == 0) {
    return 16;
  }
  /* Non-minimal 2b 82 00 ff rejected */
  tmp_len[0] = 0x82U;
  tmp_len[1] = 0x00U;
  tmp_len[2] = 0xFFU;
  if (certc_get_length(tmp_len, 260, &adv, &eaten) == 0) {
    return 17;
  }
  /* 5-byte length 0x85 and buffer overflow rejected */
  tmp_len[0] = 0x85U;
  tmp_len[1] = 0x01U;
  if (certc_get_length(tmp_len, 6, &adv, &eaten) == 0) {
    return 18;
  }
  tmp_len[0] = 0x81U;
  tmp_len[1] = 0x80U;
  if (certc_get_length(tmp_len, 10, &adv, &eaten) == 0) {
    return 19;
  }

  /* 3. DER parse_id_len, parse_integer, parse_boolean, parse_null */
  tmp_int[0] = 0x30U;
  tmp_int[1] = 0x03U;
  tmp_int[2] = 0x01U;
  tmp_int[3] = 0x01U;
  tmp_int[4] = 0xFFU;
  if (certc_parse_id_len(tmp_int, 5, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_SEQUENCE,
                         &parsed, &clen) != 0) {
    return 20;
  }
  if (parsed != 2) {
    return 21;
  }
  if (clen != 3) {
    return 22;
  }
  if (certc_parse_id_len(tmp_int, 5, CERTC_CLASS_UNIVERSAL, 17U, &parsed, &clen) == 0) {
    return 23;
  }

  /* INTEGER: 02 02 00 80 (+128 valid), 02 01 80 (-128 rejected as non-neg), 02 02 00 7f non-minimal */
  tmp_int[0] = 0x02U;
  tmp_int[1] = 0x02U;
  tmp_int[2] = 0x00U;
  tmp_int[3] = 0x80U;
  if (certc_parse_integer(tmp_int, 4, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_INTEGER,
                          1U, &parsed, &clen) != 0) {
    return 24;
  }
  tmp_int[1] = 0x01U;
  tmp_int[2] = 0x80U;
  if (certc_parse_integer(tmp_int, 3, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_INTEGER,
                          0U, &parsed, &clen) != 0) {
    return 25;
  }
  if (certc_parse_integer(tmp_int, 3, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_INTEGER,
                          1U, &parsed, &clen) == 0) {
    return 26;
  }
  tmp_int[1] = 0x02U;
  tmp_int[2] = 0x00U;
  tmp_int[3] = 0x7FU;
  if (certc_parse_integer(tmp_int, 4, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_INTEGER,
                          0U, &parsed, &clen) == 0) {
    return 27;
  }
  tmp_int[2] = 0xFFU;
  tmp_int[3] = 0x80U;
  if (certc_parse_integer(tmp_int, 4, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_INTEGER,
                          0U, &parsed, &clen) == 0) {
    return 28;
  }

  /* BOOLEAN and NULL */
  tmp_bool[0] = 0x01U;
  tmp_bool[1] = 0x01U;
  tmp_bool[2] = 0xFFU;
  if (certc_parse_boolean(tmp_bool, 3, &eaten) != 0) {
    return 29;
  }
  tmp_bool[2] = 0x01U;
  if (certc_parse_boolean(tmp_bool, 3, &eaten) == 0) {
    return 30;
  }
  tmp_null[0] = 0x05U;
  tmp_null[1] = 0x00U;
  if (certc_parse_null(tmp_null, 2, &parsed) != 0) {
    return 31;
  }
  if (certc_parse_null(tmp_null, 3, &parsed) == 0) {
    return 32;
  }

  /* bufs_differ & time monotonicity */
  b1[0] = 1U; b1[1] = 2U; b1[2] = 3U; b1[3] = 4U;
  b2[0] = 1U; b2[1] = 2U; b2[2] = 3U; b2[3] = 4U;
  if (certc_bufs_differ(b1, b2, 4) != 0) {
    return 33;
  }
  b2[3] = 9U;
  if (certc_bufs_differ(b1, b2, 4) != 1) {
    return 34;
  }
  t1 = certc_time_to_u64(2025U, 1U, 1U, 0U, 0U, 0U);
  t2 = certc_time_to_u64(2035U, 1U, 1U, 0U, 0U, 0U);
  if (t1 != 2226515357990912ULL) {
    return 35;
  }
  if (t2 != 2237510474268672ULL) {
    return 36;
  }
  if (t1 >= t2) {
    return 37;
  }

  /* 4. Valid X.509v3 P-384 Root CA & Leaf certificates */
  if (certc_parse_x509_cert_core(VEC_CERT_P384_CA, 519, &cert_s) != 0) {
    return 38;
  }
  tbs_off = (int32_t)cert_s.tbs_start;
  tbs_sz = (int32_t)cert_s.tbs_len;
  if (tbs_off != 4) {
    return 39;
  }
  if (tbs_sz != 396) {
    return 40;
  }
  if (cert_s.version != 2U) {
    return 41;
  }
  if (cert_s.subject_issuer_identical != 1U) {
    return 42;
  }
  if (cert_s.spki_pub_key_start != 229U) {
    return 43;
  }
  if (cert_s.spki_pub_key_len != 100U) {
    return 44;
  }
  if (cert_s.sig_alg_start != 400U) {
    return 45;
  }
  if (cert_s.sig_start != 412U) {
    return 46;
  }
  if (cert_s.sig_len != 107U) {
    return 47;
  }
  digest = fnv1a_u32(digest, cert_s.tbs_start);
  digest = fnv1a_u32(digest, cert_s.tbs_len);
  digest = fnv1a_u32(digest, cert_s.spki_pub_key_start);
  digest = fnv1a_u32(digest, cert_s.sig_start);
  digest = fnv1a_bytes(digest, VEC_CERT_P384_CA + tbs_off, tbs_sz);

  if (certc_parse_x509_cert_core(VEC_CERT_P384_LEAF, 567, &cert_s) != 0) {
    return 48;
  }
  tbs_off = (int32_t)cert_s.tbs_start;
  tbs_sz = (int32_t)cert_s.tbs_len;
  if (tbs_off != 4) {
    return 87;
  }
  if (tbs_sz != 446) {
    return 49;
  }
  if (cert_s.subject_issuer_identical != 0U) {
    return 50;
  }
  if (cert_s.sig_start != 462U) {
    return 51;
  }
  if (cert_s.sig_len != 105U) {
    return 52;
  }
  digest = fnv1a_u32(digest, cert_s.tbs_len);
  digest = fnv1a_u32(digest, cert_s.sig_len);
  digest = fnv1a_bytes(digest, VEC_CERT_P384_LEAF + tbs_off, tbs_sz);

  /* 5. Invalid X.509v3 certificates (trailing byte, v2, sigAlg mismatch,
   *    indefinite length, non-canonical ext boolean, inverted validity, truncated) */
  copy_bytes(work_cert, VEC_CERT_P384_CA, 200);
  copy_bytes(work_cert + 200, VEC_CERT_P384_CA + 200, 200);
  copy_bytes(work_cert + 400, VEC_CERT_P384_CA + 400, 119);
  work_cert[519] = 0x00U;
  if (certc_parse_x509_cert_core(work_cert, 520, &cert_s) == 0) {
    return 53;
  }

  copy_bytes(work_cert, VEC_CERT_P384_CA, 200);
  copy_bytes(work_cert + 200, VEC_CERT_P384_CA + 200, 200);
  copy_bytes(work_cert + 400, VEC_CERT_P384_CA + 400, 119);
  work_cert[12] = 0x01U;
  if (certc_parse_x509_cert_core(work_cert, 519, &cert_s) == 0) {
    return 54;
  }

  copy_bytes(work_cert, VEC_CERT_P384_CA, 200);
  copy_bytes(work_cert + 200, VEC_CERT_P384_CA + 200, 200);
  copy_bytes(work_cert + 400, VEC_CERT_P384_CA + 400, 119);
  work_cert[411] = 0x02U;
  if (certc_parse_x509_cert_core(work_cert, 519, &cert_s) == 0) {
    return 55;
  }

  copy_bytes(work_cert, VEC_CERT_P384_CA, 200);
  copy_bytes(work_cert + 200, VEC_CERT_P384_CA + 200, 200);
  copy_bytes(work_cert + 400, VEC_CERT_P384_CA + 400, 119);
  work_cert[1] = 0x80U;
  if (certc_parse_x509_cert_core(work_cert, 519, &cert_s) == 0) {
    return 56;
  }

  copy_bytes(work_cert, VEC_CERT_P384_CA, 200);
  copy_bytes(work_cert + 200, VEC_CERT_P384_CA + 200, 200);
  copy_bytes(work_cert + 400, VEC_CERT_P384_CA + 400, 119);
  work_cert[342] = 0x01U;
  if (certc_parse_x509_cert_core(work_cert, 519, &cert_s) == 0) {
    return 57;
  }

  copy_bytes(work_cert, VEC_CERT_P384_CA, 200);
  copy_bytes(work_cert + 200, VEC_CERT_P384_CA + 200, 200);
  copy_bytes(work_cert + 400, VEC_CERT_P384_CA + 400, 119);
  work_cert[110] = 0x33U;
  work_cert[125] = 0x32U;
  if (certc_parse_x509_cert_core(work_cert, 519, &cert_s) == 0) {
    return 58;
  }

  if (certc_parse_x509_cert_core(VEC_CERT_P384_CA, 509, &cert_s) == 0) {
    return 59;
  }

  /* 6. Valid & invalid X.509v2 CRLs */
  if (certc_parse_x509_crl_core(VEC_CRL_P384_REVOKED, 319, &crl_s) != 0) {
    return 60;
  }
  tbs_off = (int32_t)crl_s.tbs_start;
  tbs_sz = (int32_t)crl_s.tbs_len;
  if (tbs_off != 4) {
    return 61;
  }
  if (tbs_sz != 197) {
    return 62;
  }
  if (crl_s.has_revoked_certs != 1U) {
    return 63;
  }
  if (crl_s.sig_start != 213U) {
    return 64;
  }
  if (crl_s.sig_len != 106U) {
    return 65;
  }
  digest = fnv1a_u32(digest, crl_s.tbs_len);
  digest = fnv1a_bytes(digest, VEC_CRL_P384_REVOKED + tbs_off, tbs_sz);

  if (certc_parse_x509_crl_core(VEC_CRL_P384_NO_REVOKED, 290, &crl_s) != 0) {
    return 66;
  }
  tbs_off = (int32_t)crl_s.tbs_start;
  tbs_sz = (int32_t)crl_s.tbs_len;
  if (tbs_off != 4) {
    return 88;
  }
  if (tbs_sz != 168) {
    return 67;
  }
  if (crl_s.has_revoked_certs != 0U) {
    return 68;
  }
  digest = fnv1a_u32(digest, crl_s.tbs_len);
  digest = fnv1a_bytes(digest, VEC_CRL_P384_NO_REVOKED + tbs_off, tbs_sz);

  /* Invalid CRLs: trailing byte, sigAlg mismatch, thisUpdate >= nextUpdate */
  copy_bytes(work_crl, VEC_CRL_P384_REVOKED, 200);
  copy_bytes(work_crl + 200, VEC_CRL_P384_REVOKED + 200, 119);
  work_crl[319] = 0x00U;
  if (certc_parse_x509_crl_core(work_crl, 320, &crl_s) == 0) {
    return 69;
  }

  copy_bytes(work_crl, VEC_CRL_P384_REVOKED, 200);
  copy_bytes(work_crl + 200, VEC_CRL_P384_REVOKED + 200, 119);
  work_crl[212] = 0x02U;
  if (certc_parse_x509_crl_core(work_crl, 319, &crl_s) == 0) {
    return 70;
  }

  copy_bytes(work_crl, VEC_CRL_P384_NO_REVOKED, 200);
  copy_bytes(work_crl + 200, VEC_CRL_P384_NO_REVOKED + 200, 90);
  work_crl[98] = 0x33U;
  work_crl[113] = 0x32U;
  if (certc_parse_x509_crl_core(work_crl, 290, &crl_s) == 0) {
    return 71;
  }

  /* 7. Relaxed streaming wrappers (exact eaten=519, eaten=319, non-SEQUENCE=+1, zero-len<0) */
  copy_bytes(work_cert, VEC_CERT_P384_CA, 200);
  copy_bytes(work_cert + 200, VEC_CERT_P384_CA + 200, 200);
  copy_bytes(work_cert + 400, VEC_CERT_P384_CA + 400, 119);
  work_cert[519] = 0xDEU;
  work_cert[520] = 0xADU;
  work_cert[521] = 0xBEU;
  work_cert[522] = 0xEFU;
  if (certc_parse_x509_cert_relaxed(work_cert, 523, &cert_s, &eaten) != 0) {
    return 72;
  }
  if (eaten != 519) {
    return 73;
  }
  digest = fnv1a_u32(digest, (uint32_t)eaten);

  copy_bytes(work_crl, VEC_CRL_P384_REVOKED, 200);
  copy_bytes(work_crl + 200, VEC_CRL_P384_REVOKED + 200, 119);
  work_crl[319] = 0xCAU;
  work_crl[320] = 0xFEU;
  work_crl[321] = 0xBAU;
  work_crl[322] = 0xBEU;
  if (certc_parse_x509_crl_relaxed(work_crl, 323, &crl_s, &eaten) != 0) {
    return 74;
  }
  if (eaten != 319) {
    return 75;
  }
  digest = fnv1a_u32(digest, (uint32_t)eaten);

  tmp_int[0] = 0x02U;
  tmp_int[1] = 0x01U;
  tmp_int[2] = 0x00U;
  if (certc_parse_x509_cert_relaxed(tmp_int, 3, &cert_s, &eaten) != 1) {
    return 76;
  }
  if (certc_parse_x509_crl_relaxed(tmp_int, 3, &crl_s, &eaten) != 1) {
    return 77;
  }
  if (certc_parse_x509_cert_relaxed(tmp_int, 0, &cert_s, &eaten) >= 0) {
    return 78;
  }
  if (certc_parse_x509_crl_relaxed(tmp_int, 0, &crl_s, &eaten) >= 0) {
    return 79;
  }

  emit_digest_line(digest);
  return 0;
}
