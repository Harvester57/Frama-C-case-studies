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
 *   - Explicitly zero-initialized local scratch buffers for clean Eva (--slevel 256),
 *   - Mirrors strict DER length/tag/integer/boolean/NULL/UTCTime/bufs_differ codecs
 *     plus X.509v3 certificate & X.509v2 CRL outer SEQUENCE, version, trailing-byte,
 *     validity-order, extension-boolean, sigAlg-match, and relaxed-stream checks
 *     over concrete manifest DER vectors from reference/ANSSI_X509_MANIFEST.json,
 *   - Rocq CilClightBridge_core + CertifiedEvaChecker + CompCert 3.18 parity
 *     across x86_64-linux, aarch64-linux, and riscv64-linux.
 *
 * Emits: CERTC_DIGEST=<8-hex>
 */
#include <stdint.h>

/*@ assigns \nothing; */
extern int putchar(int c);

/* Pure scalar helpers verified by Rocq CertifiedEvaChecker post-fixpoint check */
int32_t x509_tlv_total_bytes(int32_t hdr_len, int32_t content_len) {
  int32_t total = hdr_len + content_len;
  return total;
}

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

static void init_zero_bytes(uint8_t *buf, uint32_t len) {
  uint32_t i = 0U;
  while ((i + 4U) <= len) {
    buf[i + 0U] = 0U;
    buf[i + 1U] = 0U;
    buf[i + 2U] = 0U;
    buf[i + 3U] = 0U;
    i = i + 4U;
  }
  while (i < len) {
    buf[i] = 0U;
    i = i + 1U;
  }
}

static void copy_bytes(uint8_t *dst, const uint8_t *src, uint32_t len) {
  uint32_t i = 0U;
  while ((i + 4U) <= len) {
    dst[i + 0U] = src[i + 0U];
    dst[i + 1U] = src[i + 1U];
    dst[i + 2U] = src[i + 2U];
    dst[i + 3U] = src[i + 3U];
    i = i + 4U;
  }
  while (i < len) {
    dst[i] = src[i];
    i = i + 1U;
  }
}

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

static int32_t certc_bufs_differ(const uint8_t *b1, const uint8_t *b2, uint32_t n) {
  uint32_t i;
  for (i = 0U; i < n; i = i + 1U) {
    if (b1[i] != b2[i]) {
      return 1;
    }
  }
  return 0;
}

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

static int32_t certc_get_identifier(const uint8_t *buf, uint32_t len,
                                    uint32_t *cls_out, uint32_t *tag_out,
                                    uint32_t *eaten_out) {
  uint8_t b0;
  uint32_t cls;
  uint32_t tag;

  if (len == 0U) {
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
  *eaten_out = 1U;
  return 0;
}

static int32_t certc_get_length(const uint8_t *buf, uint32_t len,
                                uint32_t *adv_len_out, uint32_t *eaten_out) {
  uint8_t b0;
  uint32_t len_len;
  uint32_t val;
  uint32_t rbytes;
  uint32_t min_allowed;
  uint32_t i;

  if (len == 0U) {
    return -1;
  }
  b0 = buf[0];
  if ((b0 & 0x80U) == 0U) {
    val = (uint32_t)(b0 & 0x7FU);
    if (val > (len - 1U)) {
      return -1;
    }
    *adv_len_out = val;
    *eaten_out = 1U;
    return 0;
  }
  if (b0 == 0x80U) {
    return -1;
  }
  len_len = (uint32_t)(b0 & 0x7FU);
  if (len_len == 0U) {
    return -1;
  }
  if (len_len > 4U) {
    return -1;
  }
  rbytes = 1U + len_len;
  if (rbytes > len) {
    return -1;
  }
  val = 0U;
  for (i = 0U; i < len_len; i = i + 1U) {
    val = (val << 8U) | (uint32_t)buf[1U + i];
  }
  min_allowed = 0x80U;
  if (len_len == 2U) {
    min_allowed = 0x100U;
  }
  if (len_len == 3U) {
    min_allowed = 0x10000U;
  }
  if (len_len == 4U) {
    min_allowed = 0x1000000U;
  }
  if (val < min_allowed) {
    return -1;
  }
  if (val > (len - rbytes)) {
    return -1;
  }
  *adv_len_out = val;
  *eaten_out = rbytes;
  return 0;
}

static int32_t certc_parse_id_len(const uint8_t *buf, uint32_t len,
                                  uint32_t exp_class, uint32_t exp_type,
                                  uint32_t *parsed_out, uint32_t *content_len_out) {
  uint32_t cls = 0U;
  uint32_t tag = 0U;
  uint32_t id_len = 0U;
  uint32_t adv_len = 0U;
  uint32_t l_len = 0U;
  uint32_t hdr = 0U;
  int32_t rc;

  if (len == 0U) {
    return -1;
  }
  rc = certc_get_identifier(buf, len, &cls, &tag, &id_len);
  if (rc != 0) {
    return -1;
  }
  if (cls != exp_class) {
    return -1;
  }
  if (tag != exp_type) {
    return -1;
  }
  if (id_len >= len) {
    return -1;
  }
  rc = certc_get_length(buf + id_len, len - id_len, &adv_len, &l_len);
  if (rc != 0) {
    return -1;
  }
  hdr = id_len + l_len;
  if (adv_len > (len - hdr)) {
    return -1;
  }
  *parsed_out = hdr;
  *content_len_out = adv_len;
  return 0;
}

static int32_t certc_parse_integer(const uint8_t *buf, uint32_t len,
                                   uint32_t exp_class, uint32_t exp_type,
                                   uint32_t non_negative,
                                   uint32_t *hdr_len_out, uint32_t *data_len_out) {
  uint32_t hlen = 0U;
  uint32_t dlen = 0U;
  int32_t rc;
  uint8_t b0;
  uint8_t b1;

  rc = certc_parse_id_len(buf, len, exp_class, exp_type, &hlen, &dlen);
  if (rc != 0) {
    return -1;
  }
  if (dlen == 0U) {
    return -1;
  }
  b0 = buf[hlen];
  if (dlen > 1U) {
    b1 = buf[hlen + 1U];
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

static int32_t certc_parse_boolean(const uint8_t *buf, uint32_t len, uint32_t *eaten_out) {
  uint8_t v;
  if (len < 3U) {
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
  *eaten_out = 3U;
  return 0;
}

static int32_t certc_parse_null(const uint8_t *buf, uint32_t len, uint32_t *parsed_out) {
  if (len != 2U) {
    return -1;
  }
  if (buf[0] != CERTC_ASN1_NULL) {
    return -1;
  }
  if (buf[1] != 0x00U) {
    return -1;
  }
  *parsed_out = 2U;
  return 0;
}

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

static int32_t certc_parse_utctime(const uint8_t *buf, uint32_t len,
                                   uint32_t *eaten_out, uint64_t *ts_out) {
  uint32_t yy = 0U;
  uint32_t mo = 0U;
  uint32_t dd = 0U;
  uint32_t hh = 0U;
  uint32_t mi = 0U;
  uint32_t ss = 0U;
  uint16_t year;

  if (len < 15U) {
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
  if (certc_parse_2digits(buf + 2U, &yy) != 0) {
    return -1;
  }
  if (certc_parse_2digits(buf + 4U, &mo) != 0) {
    return -1;
  }
  if (certc_parse_2digits(buf + 6U, &dd) != 0) {
    return -1;
  }
  if (certc_parse_2digits(buf + 8U, &hh) != 0) {
    return -1;
  }
  if (certc_parse_2digits(buf + 10U, &mi) != 0) {
    return -1;
  }
  if (certc_parse_2digits(buf + 12U, &ss) != 0) {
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
  *eaten_out = 15U;
  return 0;
}

/* =========================================================================
 * Layer 2: X.509v3 Certificate & X.509v2 CRL Structural Core Parsers
 * ========================================================================= */

static int32_t certc_check_extensions_seq(const uint8_t *buf, uint32_t len) {
  uint32_t pos = 0U;
  uint32_t eh = 0U;
  uint32_t ed = 0U;
  uint32_t oh = 0U;
  uint32_t od = 0U;
  uint32_t be = 0U;
  uint32_t ovh = 0U;
  uint32_t ovd = 0U;
  uint32_t epos = 0U;
  uint32_t eend = 0U;

  if (len == 0U) {
    return -1;
  }
  while (pos < len) {
    if (certc_parse_id_len(buf + pos, len - pos, CERTC_CLASS_UNIVERSAL,
                           CERTC_ASN1_SEQUENCE, &eh, &ed) != 0) {
      return -1;
    }
    epos = pos + eh;
    eend = epos + ed;
    if (eend > len) {
      return -1;
    }
    if (certc_parse_id_len(buf + epos, eend - epos, CERTC_CLASS_UNIVERSAL,
                           CERTC_ASN1_OID, &oh, &od) != 0) {
      return -1;
    }
    epos = epos + oh + od;
    if (epos < eend) {
      if (buf[epos] == CERTC_ASN1_BOOLEAN) {
        if (certc_parse_boolean(buf + epos, eend - epos, &be) != 0) {
          return -1;
        }
        epos = epos + be;
      }
    }
    if (certc_parse_id_len(buf + epos, eend - epos, CERTC_CLASS_UNIVERSAL,
                           CERTC_ASN1_OCTET_STRING, &ovh, &ovd) != 0) {
      return -1;
    }
    if ((epos + ovh + ovd) != eend) {
      return -1;
    }
    pos = eend;
  }
  return 0;
}

static int32_t certc_parse_x509_cert_core(certc_cert_summary_t *out,
                                          const uint8_t *buf, uint32_t len) {
  uint32_t seq_h = 0U;
  uint32_t seq_d = 0U;
  uint32_t tbs_h = 0U;
  uint32_t tbs_d = 0U;
  uint32_t tbs_pos = 0U;
  uint32_t tbs_end = 0U;
  uint32_t vh = 0U;
  uint32_t vd = 0U;
  uint32_t ih = 0U;
  uint32_t id = 0U;
  uint32_t sh = 0U;
  uint32_t sd = 0U;
  uint32_t sah = 0U;
  uint32_t sad = 0U;
  uint32_t issh = 0U;
  uint32_t issd = 0U;
  uint32_t valh = 0U;
  uint32_t vald = 0U;
  uint32_t nb_eaten = 0U;
  uint32_t na_eaten = 0U;
  uint64_t nb_u64 = 0ULL;
  uint64_t na_u64 = 0ULL;
  uint32_t subh = 0U;
  uint32_t subd = 0U;
  uint32_t sph = 0U;
  uint32_t spd = 0U;
  uint32_t algh = 0U;
  uint32_t algd = 0U;
  uint32_t pkh = 0U;
  uint32_t pkd = 0U;
  uint32_t exh = 0U;
  uint32_t exd = 0U;
  uint32_t esh = 0U;
  uint32_t esd = 0U;
  uint32_t sigh = 0U;
  uint32_t sigd = 0U;
  uint32_t off = 0U;
  uint32_t vpos = 0U;
  uint32_t vend = 0U;
  uint32_t pk_off = 0U;
  uint32_t sp_end = 0U;
  uint32_t prev_len = 0U;
  uint8_t ver = 0U;

  certc_cert_summary_init(out);
  if (len == 0U) {
    return -1;
  }

  /* 1. Outer SEQUENCE must consume the entire buffer (no trailing bytes) */
  if (certc_parse_id_len(buf, len, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_SEQUENCE,
                         &seq_h, &seq_d) != 0) {
    return -1;
  }
  if ((seq_h + seq_d) != len) {
    return -1;
  }
  off = seq_h;

  /* 2. tbsCertificate SEQUENCE */
  if (certc_parse_id_len(buf + off, len - off, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_SEQUENCE, &tbs_h, &tbs_d) != 0) {
    return -1;
  }
  out->tbs_start = off;
  out->tbs_len = tbs_h + tbs_d;
  tbs_pos = off + tbs_h;
  tbs_end = off + tbs_h + tbs_d;

  /* 2a. version [0] EXPLICIT INTEGER (must be v3 == 2) */
  if (certc_parse_id_len(buf + tbs_pos, tbs_end - tbs_pos,
                         CERTC_CLASS_CONTEXT_SPECIFIC, 0U, &vh, &vd) != 0) {
    return -1;
  }
  if (certc_parse_integer(buf + tbs_pos + vh, vd, CERTC_CLASS_UNIVERSAL,
                          CERTC_ASN1_INTEGER, 1U, &ih, &id) != 0) {
    return -1;
  }
  if ((ih + id) != vd) {
    return -1;
  }
  if (id != 1U) {
    return -1;
  }
  ver = buf[tbs_pos + vh + ih];
  if (ver != 2U) {
    return -3;
  }
  out->version = (uint32_t)ver;
  tbs_pos = tbs_pos + vh + vd;

  /* 2b. serialNumber INTEGER */
  if (certc_parse_integer(buf + tbs_pos, tbs_end - tbs_pos, CERTC_CLASS_UNIVERSAL,
                          CERTC_ASN1_INTEGER, 0U, &sh, &sd) != 0) {
    return -1;
  }
  out->serial_start = tbs_pos + sh;
  out->serial_len = sd;
  tbs_pos = tbs_pos + sh + sd;

  /* 2c. inner signature AlgorithmIdentifier SEQUENCE */
  if (certc_parse_id_len(buf + tbs_pos, tbs_end - tbs_pos, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_SEQUENCE, &sah, &sad) != 0) {
    return -1;
  }
  out->tbs_sig_alg_start = tbs_pos;
  out->tbs_sig_alg_len = sah + sad;
  tbs_pos = tbs_pos + sah + sad;

  /* 2d. issuer Name SEQUENCE */
  if (certc_parse_id_len(buf + tbs_pos, tbs_end - tbs_pos, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_SEQUENCE, &issh, &issd) != 0) {
    return -1;
  }
  if (issd == 0U) {
    return -1;
  }
  out->issuer_start = tbs_pos;
  out->issuer_len = issh + issd;
  tbs_pos = tbs_pos + issh + issd;

  /* 2e. validity SEQUENCE { notBefore, notAfter } with notBefore < notAfter */
  if (certc_parse_id_len(buf + tbs_pos, tbs_end - tbs_pos, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_SEQUENCE, &valh, &vald) != 0) {
    return -1;
  }
  vpos = tbs_pos + valh;
  vend = vpos + vald;
  if (certc_parse_utctime(buf + vpos, vend - vpos, &nb_eaten, &nb_u64) != 0) {
    return -1;
  }
  vpos = vpos + nb_eaten;
  if (certc_parse_utctime(buf + vpos, vend - vpos, &na_eaten, &na_u64) != 0) {
    return -1;
  }
  if ((vpos + na_eaten) != vend) {
    return -1;
  }
  if (nb_u64 >= na_u64) {
    return -1;
  }
  out->not_before = nb_u64;
  out->not_after = na_u64;
  tbs_pos = vend;

  /* 2f. subject Name SEQUENCE */
  if (certc_parse_id_len(buf + tbs_pos, tbs_end - tbs_pos, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_SEQUENCE, &subh, &subd) != 0) {
    return -1;
  }
  out->subject_start = tbs_pos;
  out->subject_len = subh + subd;
  if (out->issuer_len == out->subject_len) {
    if (certc_bufs_differ(buf + out->issuer_start, buf + out->subject_start,
                          out->issuer_len) == 0) {
      out->subject_issuer_identical = 1U;
    }
  }
  tbs_pos = tbs_pos + subh + subd;

  /* 2g. subjectPublicKeyInfo SEQUENCE */
  if (certc_parse_id_len(buf + tbs_pos, tbs_end - tbs_pos, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_SEQUENCE, &sph, &spd) != 0) {
    return -1;
  }
  out->spki_start = tbs_pos;
  out->spki_len = sph + spd;
  sp_end = tbs_pos + sph + spd;
  if (certc_parse_id_len(buf + tbs_pos + sph, sp_end - (tbs_pos + sph),
                         CERTC_CLASS_UNIVERSAL, CERTC_ASN1_SEQUENCE,
                         &algh, &algd) != 0) {
    return -1;
  }
  pk_off = tbs_pos + sph + algh + algd;
  if (certc_parse_id_len(buf + pk_off, sp_end - pk_off, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_BIT_STRING, &pkh, &pkd) != 0) {
    return -1;
  }
  if ((pk_off + pkh + pkd) != sp_end) {
    return -1;
  }
  out->spki_pub_key_start = pk_off;
  out->spki_pub_key_len = pkh + pkd;
  tbs_pos = sp_end;

  /* 2h. optional extensions [3] EXPLICIT SEQUENCE OF Extension */
  if (tbs_pos < tbs_end) {
    if (certc_parse_id_len(buf + tbs_pos, tbs_end - tbs_pos,
                           CERTC_CLASS_CONTEXT_SPECIFIC, 3U, &exh, &exd) != 0) {
      return -1;
    }
    if ((tbs_pos + exh + exd) != tbs_end) {
      return -1;
    }
    if (certc_parse_id_len(buf + tbs_pos + exh, exd, CERTC_CLASS_UNIVERSAL,
                           CERTC_ASN1_SEQUENCE, &esh, &esd) != 0) {
      return -1;
    }
    if ((esh + esd) != exd) {
      return -1;
    }
    if (certc_check_extensions_seq(buf + tbs_pos + exh + esh, esd) != 0) {
      return -1;
    }
  }

  /* 3. outer signatureAlgorithm must match tbsCertificate.signature byte-for-byte */
  off = tbs_end;
  prev_len = out->tbs_sig_alg_len;
  if (prev_len > (len - off)) {
    return -1;
  }
  if (certc_bufs_differ(buf + out->tbs_sig_alg_start, buf + off, prev_len) != 0) {
    return -1;
  }
  out->sig_alg_start = off;
  out->sig_alg_len = prev_len;
  off = off + prev_len;

  /* 4. signatureValue BIT STRING must consume exact remaining bytes */
  if (certc_parse_id_len(buf + off, len - off, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_BIT_STRING, &sigh, &sigd) != 0) {
    return -1;
  }
  if ((off + sigh + sigd) != len) {
    return -1;
  }
  out->sig_start = off;
  out->sig_len = sigh + sigd;
  return 0;
}

static int32_t certc_parse_x509_crl_core(certc_crl_summary_t *out,
                                         const uint8_t *buf, uint32_t len) {
  uint32_t seq_h = 0U;
  uint32_t seq_d = 0U;
  uint32_t tbs_h = 0U;
  uint32_t tbs_d = 0U;
  uint32_t pos = 0U;
  uint32_t tbs_end = 0U;
  uint32_t vh = 0U;
  uint32_t vd = 0U;
  uint32_t sah = 0U;
  uint32_t sad = 0U;
  uint32_t issh = 0U;
  uint32_t issd = 0U;
  uint32_t tu_eaten = 0U;
  uint32_t nu_eaten = 0U;
  uint64_t tu_u64 = 0ULL;
  uint64_t nu_u64 = 0ULL;
  uint32_t rh = 0U;
  uint32_t rd = 0U;
  uint32_t exh = 0U;
  uint32_t exd = 0U;
  uint32_t esh = 0U;
  uint32_t esd = 0U;
  uint32_t sigh = 0U;
  uint32_t sigd = 0U;
  uint32_t off = 0U;
  uint32_t prev_len = 0U;

  certc_crl_summary_init(out);
  if (len == 0U) {
    return -1;
  }

  /* 1. Outer SEQUENCE must consume entire buffer */
  if (certc_parse_id_len(buf, len, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_SEQUENCE,
                         &seq_h, &seq_d) != 0) {
    return -1;
  }
  if ((seq_h + seq_d) != len) {
    return -1;
  }
  off = seq_h;

  /* 2. tbsCertList SEQUENCE */
  if (certc_parse_id_len(buf + off, len - off, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_SEQUENCE, &tbs_h, &tbs_d) != 0) {
    return -1;
  }
  out->tbs_start = off;
  out->tbs_len = tbs_h + tbs_d;
  pos = off + tbs_h;
  tbs_end = off + tbs_h + tbs_d;

  /* 2a. version INTEGER (v2 == 1) */
  if (certc_parse_integer(buf + pos, tbs_end - pos, CERTC_CLASS_UNIVERSAL,
                          CERTC_ASN1_INTEGER, 1U, &vh, &vd) != 0) {
    return -1;
  }
  if (vd != 1U) {
    return -1;
  }
  if (buf[pos + vh] != 1U) {
    return -1;
  }
  out->version = 1U;
  pos = pos + vh + vd;

  /* 2b. inner signature AlgorithmIdentifier SEQUENCE */
  if (certc_parse_id_len(buf + pos, tbs_end - pos, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_SEQUENCE, &sah, &sad) != 0) {
    return -1;
  }
  out->tbs_sig_alg_start = pos;
  out->tbs_sig_alg_len = sah + sad;
  pos = pos + sah + sad;

  /* 2c. issuer Name SEQUENCE */
  if (certc_parse_id_len(buf + pos, tbs_end - pos, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_SEQUENCE, &issh, &issd) != 0) {
    return -1;
  }
  if (issd == 0U) {
    return -1;
  }
  out->issuer_start = pos;
  out->issuer_len = issh + issd;
  pos = pos + issh + issd;

  /* 2d. thisUpdate, nextUpdate with thisUpdate < nextUpdate */
  if (certc_parse_utctime(buf + pos, tbs_end - pos, &tu_eaten, &tu_u64) != 0) {
    return -1;
  }
  pos = pos + tu_eaten;
  if (certc_parse_utctime(buf + pos, tbs_end - pos, &nu_eaten, &nu_u64) != 0) {
    return -1;
  }
  if (tu_u64 >= nu_u64) {
    return -1;
  }
  out->this_update = tu_u64;
  out->next_update = nu_u64;
  pos = pos + nu_eaten;

  /* 2e. optional revokedCertificates SEQUENCE */
  if (pos < tbs_end) {
    if (buf[pos] == 0x30U) {
      if (certc_parse_id_len(buf + pos, tbs_end - pos, CERTC_CLASS_UNIVERSAL,
                             CERTC_ASN1_SEQUENCE, &rh, &rd) != 0) {
        return -1;
      }
      if (rd == 0U) {
        return -1;
      }
      out->has_revoked_certs = 1U;
      pos = pos + rh + rd;
    }
  }

  /* 2f. optional crlExtensions [0] EXPLICIT SEQUENCE OF Extension */
  if (pos < tbs_end) {
    if (certc_parse_id_len(buf + pos, tbs_end - pos,
                           CERTC_CLASS_CONTEXT_SPECIFIC, 0U, &exh, &exd) != 0) {
      return -1;
    }
    if ((pos + exh + exd) != tbs_end) {
      return -1;
    }
    if (certc_parse_id_len(buf + pos + exh, exd, CERTC_CLASS_UNIVERSAL,
                           CERTC_ASN1_SEQUENCE, &esh, &esd) != 0) {
      return -1;
    }
    if ((esh + esd) != exd) {
      return -1;
    }
    if (certc_check_extensions_seq(buf + pos + exh + esh, esd) != 0) {
      return -1;
    }
  }

  /* 3. outer signatureAlgorithm must match tbsCertList.signature byte-for-byte */
  off = tbs_end;
  prev_len = out->tbs_sig_alg_len;
  if (prev_len > (len - off)) {
    return -1;
  }
  if (certc_bufs_differ(buf + out->tbs_sig_alg_start, buf + off, prev_len) != 0) {
    return -1;
  }
  out->sig_alg_start = off;
  out->sig_alg_len = prev_len;
  off = off + prev_len;

  /* 4. signatureValue BIT STRING must consume exact remaining bytes */
  if (certc_parse_id_len(buf + off, len - off, CERTC_CLASS_UNIVERSAL,
                         CERTC_ASN1_BIT_STRING, &sigh, &sigd) != 0) {
    return -1;
  }
  if ((off + sigh + sigd) != len) {
    return -1;
  }
  out->sig_start = off;
  out->sig_len = sigh + sigd;
  return 0;
}

static int32_t certc_parse_x509_cert_relaxed(certc_cert_summary_t *out,
                                             const uint8_t *buf, uint32_t len,
                                             uint32_t *eaten_out) {
  uint32_t hdr_len = 0U;
  uint32_t data_len = 0U;
  uint32_t total = 0U;

  *eaten_out = 0U;
  if (len == 0U) {
    return -1;
  }
  if (certc_parse_id_len(buf, len, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_SEQUENCE,
                         &hdr_len, &data_len) != 0) {
    return 1;
  }
  total = hdr_len + data_len;
  *eaten_out = total;
  return certc_parse_x509_cert_core(out, buf, total);
}

static int32_t certc_parse_x509_crl_relaxed(certc_crl_summary_t *out,
                                            const uint8_t *buf, uint32_t len,
                                            uint32_t *eaten_out) {
  uint32_t hdr_len = 0U;
  uint32_t data_len = 0U;
  uint32_t total = 0U;

  *eaten_out = 0U;
  if (len == 0U) {
    return -1;
  }
  if (certc_parse_id_len(buf, len, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_SEQUENCE,
                         &hdr_len, &data_len) != 0) {
    return 1;
  }
  total = hdr_len + data_len;
  *eaten_out = total;
  return certc_parse_x509_crl_core(out, buf, total);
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

static uint32_t fnv1a_bytes(uint32_t h, const uint8_t *buf, uint32_t len) {
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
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
  uint8_t b1[4];
  uint8_t b2[4];
  uint32_t adv = 0U;
  uint32_t eaten = 0U;
  uint32_t parsed = 0U;
  uint32_t clen = 0U;
  uint64_t t1 = 0ULL;
  uint64_t t2 = 0ULL;
  uint32_t digest = 2166136261U;

  certc_cert_summary_init(&cert_s);
  certc_crl_summary_init(&crl_s);
  init_zero_bytes(work_cert, 524U);
  init_zero_bytes(work_crl, 324U);
  init_zero_bytes(tmp_len, 260U);
  init_zero_bytes(tmp_int, 8U);
  init_zero_bytes(tmp_bool, 4U);
  init_zero_bytes(tmp_null, 4U);
  init_zero_bytes(b1, 4U);
  init_zero_bytes(b2, 4U);

  /* 1. Pure scalar helpers verified by Rocq CertifiedEvaChecker */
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

  /* 2. DER get_length checks (short, long, indefinite, non-minimal, overflow) */
  tmp_len[0] = 0x05U;
  if (certc_get_length(tmp_len, 6U, &adv, &eaten) != 0) {
    return 6;
  }
  if (adv != 5U) {
    return 7;
  }
  if (eaten != 1U) {
    return 8;
  }
  tmp_len[0] = 0x81U;
  tmp_len[1] = 0x80U;
  if (certc_get_length(tmp_len, 130U, &adv, &eaten) != 0) {
    return 9;
  }
  if (adv != 128U) {
    return 10;
  }
  if (eaten != 2U) {
    return 11;
  }
  tmp_len[0] = 0x82U;
  tmp_len[1] = 0x01U;
  tmp_len[2] = 0x00U;
  if (certc_get_length(tmp_len, 259U, &adv, &eaten) != 0) {
    return 12;
  }
  if (adv != 256U) {
    return 13;
  }
  if (eaten != 3U) {
    return 14;
  }
  /* Indefinite 0x80 rejected */
  tmp_len[0] = 0x80U;
  if (certc_get_length(tmp_len, 3U, &adv, &eaten) == 0) {
    return 15;
  }
  /* Non-minimal 1b 81 7f rejected */
  tmp_len[0] = 0x81U;
  tmp_len[1] = 0x7FU;
  if (certc_get_length(tmp_len, 130U, &adv, &eaten) == 0) {
    return 16;
  }
  /* Non-minimal 2b 82 00 ff rejected */
  tmp_len[0] = 0x82U;
  tmp_len[1] = 0x00U;
  tmp_len[2] = 0xFFU;
  if (certc_get_length(tmp_len, 260U, &adv, &eaten) == 0) {
    return 17;
  }
  /* 5-byte length 0x85 and buffer overflow rejected */
  tmp_len[0] = 0x85U;
  tmp_len[1] = 0x01U;
  if (certc_get_length(tmp_len, 6U, &adv, &eaten) == 0) {
    return 18;
  }
  tmp_len[0] = 0x81U;
  tmp_len[1] = 0x80U;
  if (certc_get_length(tmp_len, 10U, &adv, &eaten) == 0) {
    return 19;
  }

  /* 3. DER parse_id_len, parse_integer, parse_boolean, parse_null */
  tmp_int[0] = 0x30U;
  tmp_int[1] = 0x03U;
  tmp_int[2] = 0x01U;
  tmp_int[3] = 0x01U;
  tmp_int[4] = 0xFFU;
  if (certc_parse_id_len(tmp_int, 5U, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_SEQUENCE,
                         &parsed, &clen) != 0) {
    return 20;
  }
  if (parsed != 2U) {
    return 21;
  }
  if (clen != 3U) {
    return 22;
  }
  if (certc_parse_id_len(tmp_int, 5U, CERTC_CLASS_UNIVERSAL, 17U, &parsed, &clen) == 0) {
    return 23;
  }

  /* INTEGER: 02 02 00 80 (+128 valid), 02 01 80 (-128 rejected as non-neg), 02 02 00 7f non-minimal */
  tmp_int[0] = 0x02U;
  tmp_int[1] = 0x02U;
  tmp_int[2] = 0x00U;
  tmp_int[3] = 0x80U;
  if (certc_parse_integer(tmp_int, 4U, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_INTEGER,
                          1U, &parsed, &clen) != 0) {
    return 24;
  }
  tmp_int[1] = 0x01U;
  tmp_int[2] = 0x80U;
  if (certc_parse_integer(tmp_int, 3U, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_INTEGER,
                          0U, &parsed, &clen) != 0) {
    return 25;
  }
  if (certc_parse_integer(tmp_int, 3U, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_INTEGER,
                          1U, &parsed, &clen) == 0) {
    return 26;
  }
  tmp_int[1] = 0x02U;
  tmp_int[2] = 0x00U;
  tmp_int[3] = 0x7FU;
  if (certc_parse_integer(tmp_int, 4U, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_INTEGER,
                          0U, &parsed, &clen) == 0) {
    return 27;
  }
  tmp_int[2] = 0xFFU;
  tmp_int[3] = 0x80U;
  if (certc_parse_integer(tmp_int, 4U, CERTC_CLASS_UNIVERSAL, CERTC_ASN1_INTEGER,
                          0U, &parsed, &clen) == 0) {
    return 28;
  }

  /* BOOLEAN and NULL */
  tmp_bool[0] = 0x01U;
  tmp_bool[1] = 0x01U;
  tmp_bool[2] = 0xFFU;
  if (certc_parse_boolean(tmp_bool, 3U, &eaten) != 0) {
    return 29;
  }
  tmp_bool[2] = 0x01U;
  if (certc_parse_boolean(tmp_bool, 3U, &eaten) == 0) {
    return 30;
  }
  tmp_null[0] = 0x05U;
  tmp_null[1] = 0x00U;
  if (certc_parse_null(tmp_null, 2U, &parsed) != 0) {
    return 31;
  }
  if (certc_parse_null(tmp_null, 3U, &parsed) == 0) {
    return 32;
  }

  /* bufs_differ & time monotonicity */
  b1[0] = 1U; b1[1] = 2U; b1[2] = 3U; b1[3] = 4U;
  b2[0] = 1U; b2[1] = 2U; b2[2] = 3U; b2[3] = 4U;
  if (certc_bufs_differ(b1, b2, 4U) != 0) {
    return 33;
  }
  b2[3] = 9U;
  if (certc_bufs_differ(b1, b2, 4U) != 1) {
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
  if (certc_parse_x509_cert_core(&cert_s, VEC_CERT_P384_CA, 519U) != 0) {
    return 38;
  }
  if (cert_s.tbs_start != 4U) {
    return 39;
  }
  if (cert_s.tbs_len != 396U) {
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
  digest = fnv1a_bytes(digest, VEC_CERT_P384_CA + cert_s.tbs_start, cert_s.tbs_len);

  if (certc_parse_x509_cert_core(&cert_s, VEC_CERT_P384_LEAF, 567U) != 0) {
    return 48;
  }
  if (cert_s.tbs_len != 446U) {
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
  digest = fnv1a_bytes(digest, VEC_CERT_P384_LEAF + cert_s.tbs_start, cert_s.tbs_len);

  /* 5. Invalid X.509v3 certificates (trailing byte, v2, sigAlg mismatch,
   *    indefinite length, non-canonical ext boolean, inverted validity, truncated) */
  copy_bytes(work_cert, VEC_CERT_P384_CA, 519U);
  work_cert[519] = 0x00U;
  if (certc_parse_x509_cert_core(&cert_s, work_cert, 520U) == 0) {
    return 53;
  }

  copy_bytes(work_cert, VEC_CERT_P384_CA, 519U);
  work_cert[12] = 0x01U;
  if (certc_parse_x509_cert_core(&cert_s, work_cert, 519U) == 0) {
    return 54;
  }

  copy_bytes(work_cert, VEC_CERT_P384_CA, 519U);
  work_cert[411] = 0x02U;
  if (certc_parse_x509_cert_core(&cert_s, work_cert, 519U) == 0) {
    return 55;
  }

  copy_bytes(work_cert, VEC_CERT_P384_CA, 519U);
  work_cert[1] = 0x80U;
  if (certc_parse_x509_cert_core(&cert_s, work_cert, 519U) == 0) {
    return 56;
  }

  copy_bytes(work_cert, VEC_CERT_P384_CA, 519U);
  work_cert[342] = 0x01U;
  if (certc_parse_x509_cert_core(&cert_s, work_cert, 519U) == 0) {
    return 57;
  }

  copy_bytes(work_cert, VEC_CERT_P384_CA, 519U);
  work_cert[110] = 0x33U;
  work_cert[125] = 0x32U;
  if (certc_parse_x509_cert_core(&cert_s, work_cert, 519U) == 0) {
    return 58;
  }

  if (certc_parse_x509_cert_core(&cert_s, VEC_CERT_P384_CA, 509U) == 0) {
    return 59;
  }

  /* 6. Valid & invalid X.509v2 CRLs */
  if (certc_parse_x509_crl_core(&crl_s, VEC_CRL_P384_REVOKED, 319U) != 0) {
    return 60;
  }
  if (crl_s.tbs_start != 4U) {
    return 61;
  }
  if (crl_s.tbs_len != 197U) {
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
  digest = fnv1a_bytes(digest, VEC_CRL_P384_REVOKED + crl_s.tbs_start, crl_s.tbs_len);

  if (certc_parse_x509_crl_core(&crl_s, VEC_CRL_P384_NO_REVOKED, 290U) != 0) {
    return 66;
  }
  if (crl_s.tbs_len != 168U) {
    return 67;
  }
  if (crl_s.has_revoked_certs != 0U) {
    return 68;
  }
  digest = fnv1a_u32(digest, crl_s.tbs_len);
  digest = fnv1a_bytes(digest, VEC_CRL_P384_NO_REVOKED + crl_s.tbs_start, crl_s.tbs_len);

  /* Invalid CRLs: trailing byte, sigAlg mismatch, thisUpdate >= nextUpdate */
  copy_bytes(work_crl, VEC_CRL_P384_REVOKED, 319U);
  work_crl[319] = 0x00U;
  if (certc_parse_x509_crl_core(&crl_s, work_crl, 320U) == 0) {
    return 69;
  }

  copy_bytes(work_crl, VEC_CRL_P384_REVOKED, 319U);
  work_crl[212] = 0x02U;
  if (certc_parse_x509_crl_core(&crl_s, work_crl, 319U) == 0) {
    return 70;
  }

  copy_bytes(work_crl, VEC_CRL_P384_NO_REVOKED, 290U);
  work_crl[98] = 0x33U;
  work_crl[113] = 0x32U;
  if (certc_parse_x509_crl_core(&crl_s, work_crl, 290U) == 0) {
    return 71;
  }

  /* 7. Relaxed streaming wrappers (exact eaten=519, eaten=319, non-SEQUENCE=+1, zero-len<0) */
  copy_bytes(work_cert, VEC_CERT_P384_CA, 519U);
  work_cert[519] = 0xDEU;
  work_cert[520] = 0xADU;
  work_cert[521] = 0xBEU;
  work_cert[522] = 0xEFU;
  if (certc_parse_x509_cert_relaxed(&cert_s, work_cert, 523U, &eaten) != 0) {
    return 72;
  }
  if (eaten != 519U) {
    return 73;
  }
  digest = fnv1a_u32(digest, eaten);

  copy_bytes(work_crl, VEC_CRL_P384_REVOKED, 319U);
  work_crl[319] = 0xCAU;
  work_crl[320] = 0xFEU;
  work_crl[321] = 0xBAU;
  work_crl[322] = 0xBEU;
  if (certc_parse_x509_crl_relaxed(&crl_s, work_crl, 323U, &eaten) != 0) {
    return 74;
  }
  if (eaten != 319U) {
    return 75;
  }
  digest = fnv1a_u32(digest, eaten);

  tmp_int[0] = 0x02U;
  tmp_int[1] = 0x01U;
  tmp_int[2] = 0x00U;
  if (certc_parse_x509_cert_relaxed(&cert_s, tmp_int, 3U, &eaten) != 1) {
    return 76;
  }
  if (certc_parse_x509_crl_relaxed(&crl_s, tmp_int, 3U, &eaten) != 1) {
    return 77;
  }
  if (certc_parse_x509_cert_relaxed(&cert_s, tmp_int, 0U, &eaten) >= 0) {
    return 78;
  }
  if (certc_parse_x509_crl_relaxed(&crl_s, tmp_int, 0U, &eaten) >= 0) {
    return 79;
  }

  emit_digest_line(digest);
  return 0;
}
