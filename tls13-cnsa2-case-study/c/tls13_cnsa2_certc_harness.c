/* fc-certc Translation-Validation & 3-Architecture Certification Harness for
 * Case Study #11: Full TLS 1.3 CNSA 2.0 1-RTT Handshake + Record + KeyUpdate
 * Protocol State Machine (RFC 8446 + RFC 10024 + draft-ietf-tls-mldsa +
 * custom raw ML-DSA-87 public-key profile inspired by RFC 7250).
 *
 * Standalone single-TU ISO C99 certification harness (explicitly distinct from
 * the multi-TU production library in c/tls13_{wire,state,client,server}.c):
 *   - ZERO struct-by-value passing or returning (pointer/array parameters only),
 *   - ZERO 2D arrays (flat 1D buffers for CertifiedEvaLower),
 *   - ZERO short-circuit && / || inside if statements,
 *   - ZERO __uint128_t, ZERO dynamic allocation, ZERO pointer-aliasing casts,
 *   - Explicitly zero-initialized local scratch buffers for clean Eva (--slevel 256),
 *   - Mirrors TLS 1.3 CNSA 2.0 wire validation (downgrade/HRR/version/cipher/group/sig_alg),
 *     146B server/client CertificateVerify signing input builder, SHA-384 +
 *     HMAC/HKDF-SHA-384 Finished & "traffic upd" ratchet, AES-256-GCM record
 *     protection, strict monotonic FSM transitions (server-auth, mTLS, anti-skip
 *     guards), DSE-resistant secret scrubbing, and KeyUpdate 16-cap exhaustion,
 *   - Rocq CilClightBridge_core + CertifiedEvaChecker + CompCert 3.18 parity
 *     across x86_64-linux, aarch64-linux, and riscv64-linux.
 *
 * Emits: CERTC_DIGEST=<8-hex>
 */
#include <stdint.h>

/*@ assigns \nothing; */
extern int putchar(int c);

/* Pure scalar helpers verified by Rocq CertifiedEvaChecker post-fixpoint check */
int32_t tls13_cv_input_size_bytes(int32_t pad_len, int32_t ctx_len, int32_t hash_len) {
  int32_t prefix = pad_len + ctx_len;
  int32_t with_sep = prefix + 1;
  int32_t total = with_sep + hash_len;
  return total;
}

int32_t tls13_record_ciphertext_bytes(int32_t content_len, int32_t tag_len) {
  int32_t inner = content_len + 1;
  int32_t total = inner + tag_len;
  return total;
}

int32_t tls13_hkdf_label_len_bytes(int32_t label_len, int32_t ctx_len) {
  int32_t header_and_prefix = 10;
  int32_t with_label = header_and_prefix + label_len;
  int32_t total = with_label + ctx_len;
  return total;
}

/* Protocol constants synced with tls13_cnsa2_types.h */
#define CERTC_LEGACY_VERSION            0x0303U
#define CERTC_TLS13_VERSION             0x0304U
#define CERTC_CNSA2_CIPHER_SUITE        0x1302U
#define CERTC_CNSA2_GROUP_ID            0x11EDU
#define CERTC_SIG_ALG_MLDSA87           0x0906U
#define CERTC_MLDSA_SIG_BYTES           4627U

#define CERTC_CT_ALERT                  0x15U
#define CERTC_CT_HANDSHAKE              0x16U
#define CERTC_CT_APPLICATION_DATA       0x17U

#define CERTC_ALERT_WARNING             1U
#define CERTC_ALERT_FATAL               2U
#define CERTC_ALERT_CLOSE_NOTIFY        0U
#define CERTC_ALERT_UNEXPECTED_MESSAGE  10U
#define CERTC_ALERT_BAD_RECORD_MAC      20U
#define CERTC_ALERT_ILLEGAL_PARAMETER   47U
#define CERTC_ALERT_DECODE_ERROR        50U
#define CERTC_ALERT_DECRYPT_ERROR       51U

#define CERTC_HS_ENCRYPTED_EXTENSIONS   8U
#define CERTC_HS_CERTIFICATE            11U
#define CERTC_HS_CERTIFICATE_REQUEST    13U
#define CERTC_HS_CERTIFICATE_VERIFY     15U
#define CERTC_HS_FINISHED               20U
#define CERTC_HS_KEY_UPDATE             24U

#define CERTC_MAX_KEY_UPDATES           16U

#define CERTC_ROLE_CLIENT               0U
#define CERTC_ROLE_SERVER               1U

#define CERTC_ST_INIT                   0U
#define CERTC_ST_C_WAIT_SH              1U
#define CERTC_ST_C_WAIT_EE              2U
#define CERTC_ST_C_WAIT_CR_OR_CERT      3U
#define CERTC_ST_C_WAIT_CERT            4U
#define CERTC_ST_C_WAIT_CV              5U
#define CERTC_ST_C_WAIT_FIN             6U
#define CERTC_ST_C_READY_FINISH         7U

#define CERTC_ST_S_WAIT_CH              10U
#define CERTC_ST_S_WAIT_CLIENT_CERT     11U
#define CERTC_ST_S_WAIT_CLIENT_CV       12U
#define CERTC_ST_S_WAIT_CLIENT_FIN      13U

#define CERTC_ST_CONNECTED              20U
#define CERTC_ST_CLOSED                 21U
#define CERTC_ST_ERROR                  22U

#define CERTC_OK                        0
#define CERTC_ERR_INVALID_ARG           (-1)
#define CERTC_ERR_STATE                 (-2)
#define CERTC_ERR_DECODE                (-3)
#define CERTC_ERR_UNSUPPORTED_VERSION   (-4)
#define CERTC_ERR_UNSUPPORTED_CIPHER    (-5)
#define CERTC_ERR_UNSUPPORTED_GROUP     (-6)
#define CERTC_ERR_UNSUPPORTED_SIGALG    (-7)
#define CERTC_ERR_DOWNGRADE             (-8)
#define CERTC_ERR_HRR_REJECTED          (-9)
#define CERTC_ERR_BAD_SIGNATURE         (-11)
#define CERTC_ERR_BAD_FINISHED          (-12)
#define CERTC_ERR_BAD_RECORD_MAC        (-13)
#define CERTC_ERR_KEY_UPDATE_LIMIT      (-14)
#define CERTC_ERR_ALERT_RECEIVED        (-16)
#define CERTC_ERR_UNEXPECTED_MSG        (-17)

/* RFC 8446 Section 4.1.3 downgrade sentinels & HRR magic random */
static const uint8_t CERTC_DOWNGRADE_TLS12[8] = {
  0x44U, 0x4FU, 0x57U, 0x4EU, 0x47U, 0x52U, 0x44U, 0x01U
};

static const uint8_t CERTC_DOWNGRADE_TLS11[8] = {
  0x44U, 0x4FU, 0x57U, 0x4EU, 0x47U, 0x52U, 0x44U, 0x00U
};

static const uint8_t CERTC_HRR_RANDOM[32] = {
  0xCFU, 0x21U, 0xADU, 0x74U, 0xE5U, 0x9AU, 0x61U, 0x11U,
  0xBEU, 0x1DU, 0x8CU, 0x02U, 0x1EU, 0x65U, 0xB8U, 0x91U,
  0xC2U, 0xA2U, 0x11U, 0x16U, 0x7AU, 0xBBU, 0x8CU, 0x5EU,
  0x07U, 0x9EU, 0x09U, 0xE2U, 0xC8U, 0xA8U, 0x33U, 0x9CU
};

/* RFC 8446 Section 4.4.3 server & client CertificateVerify 33B context strings */
static const uint8_t CERTC_CV_SERVER_CTX[33] = {
  0x54U, 0x4CU, 0x53U, 0x20U, 0x31U, 0x2EU, 0x33U, 0x2CU,
  0x20U, 0x73U, 0x65U, 0x72U, 0x76U, 0x65U, 0x72U, 0x20U,
  0x43U, 0x65U, 0x72U, 0x74U, 0x69U, 0x66U, 0x69U, 0x63U,
  0x61U, 0x74U, 0x65U, 0x56U, 0x65U, 0x72U, 0x69U, 0x66U,
  0x79U
};

static const uint8_t CERTC_CV_CLIENT_CTX[33] = {
  0x54U, 0x4CU, 0x53U, 0x20U, 0x31U, 0x2EU, 0x33U, 0x2CU,
  0x20U, 0x63U, 0x6CU, 0x69U, 0x65U, 0x6EU, 0x74U, 0x20U,
  0x43U, 0x65U, 0x72U, 0x74U, 0x69U, 0x66U, 0x69U, 0x63U,
  0x61U, 0x74U, 0x65U, 0x56U, 0x65U, 0x72U, 0x69U, 0x66U,
  0x79U
};

static const uint8_t CERTC_TLS13_PREFIX[6] = {
  0x74U, 0x6CU, 0x73U, 0x31U, 0x33U, 0x20U
};

static const uint8_t CERTC_LBL_FINISHED[8] = {
  0x66U, 0x69U, 0x6EU, 0x69U, 0x73U, 0x68U, 0x65U, 0x64U
};

static const uint8_t CERTC_LBL_TRAFFIC_UPD[11] = {
  0x74U, 0x72U, 0x61U, 0x66U, 0x66U, 0x69U, 0x63U, 0x20U,
  0x75U, 0x70U, 0x64U
};

static const uint8_t CERTC_LBL_KEY[3] = { 0x6BU, 0x65U, 0x79U };
static const uint8_t CERTC_LBL_IV[2] = { 0x69U, 0x76U };

static const uint8_t CERTC_AES256_RCON7[7] = {
  0x01U, 0x02U, 0x04U, 0x08U, 0x10U, 0x20U, 0x40U
};

static const uint64_t CERTC_SHA384_H0[8] = {
  0xcbbb9d5dc1059ed8ULL, 0x629a292a367cd507ULL,
  0x9159015a3070dd17ULL, 0x152fecd8f70e5939ULL,
  0x67332667ffc00b31ULL, 0x8eb44a8768581511ULL,
  0xdb0c2e0d64f98fa7ULL, 0x47b5481dbefa4fa4ULL
};

static const uint64_t CERTC_SHA384_K[80] = {
  0x428a2f98d728ae22ULL, 0x7137449123ef65cdULL,
  0xb5c0fbcfec4d3b2fULL, 0xe9b5dba58189dbbcULL,
  0x3956c25bf348b538ULL, 0x59f111f1b605d019ULL,
  0x923f82a4af194f9bULL, 0xab1c5ed5da6d8118ULL,
  0xd807aa98a3030242ULL, 0x12835b0145706fbeULL,
  0x243185be4ee4b28cULL, 0x550c7dc3d5ffb4e2ULL,
  0x72be5d74f27b896fULL, 0x80deb1fe3b1696b1ULL,
  0x9bdc06a725c71235ULL, 0xc19bf174cf692694ULL,
  0xe49b69c19ef14ad2ULL, 0xefbe4786384f25e3ULL,
  0x0fc19dc68b8cd5b5ULL, 0x240ca1cc77ac9c65ULL,
  0x2de92c6f592b0275ULL, 0x4a7484aa6ea6e483ULL,
  0x5cb0a9dcbd41fbd4ULL, 0x76f988da831153b5ULL,
  0x983e5152ee66dfabULL, 0xa831c66d2db43210ULL,
  0xb00327c898fb213fULL, 0xbf597fc7beef0ee4ULL,
  0xc6e00bf33da88fc2ULL, 0xd5a79147930aa725ULL,
  0x06ca6351e003826fULL, 0x142929670a0e6e70ULL,
  0x27b70a8546d22ffcULL, 0x2e1b21385c26c926ULL,
  0x4d2c6dfc5ac42aedULL, 0x53380d139d95b3dfULL,
  0x650a73548baf63deULL, 0x766a0abb3c77b2a8ULL,
  0x81c2c92e47edaee6ULL, 0x92722c851482353bULL,
  0xa2bfe8a14cf10364ULL, 0xa81a664bbc423001ULL,
  0xc24b8b70d0f89791ULL, 0xc76c51a30654be30ULL,
  0xd192e819d6ef5218ULL, 0xd69906245565a910ULL,
  0xf40e35855771202aULL, 0x106aa07032bbd1b8ULL,
  0x19a4c116b8d2d0c8ULL, 0x1e376c085141ab53ULL,
  0x2748774cdf8eeb99ULL, 0x34b0bcb5e19b48a8ULL,
  0x391c0cb3c5c95a63ULL, 0x4ed8aa4ae3418acbULL,
  0x5b9cca4f7763e373ULL, 0x682e6ff3d6b2b8a3ULL,
  0x748f82ee5defb2fcULL, 0x78a5636f43172f60ULL,
  0x84c87814a1f0ab72ULL, 0x8cc702081a6439ecULL,
  0x90befffa23631e28ULL, 0xa4506cebde82bde9ULL,
  0xbef9a3f7b2c67915ULL, 0xc67178f2e372532bULL,
  0xca273eceea26619cULL, 0xd186b8c721c0c207ULL,
  0xeada7dd6cde0eb1eULL, 0xf57d4f7fee6ed178ULL,
  0x06f067aa72176fbaULL, 0x0a637dc5a2c898a6ULL,
  0x113f9804bef90daeULL, 0x1b710b35131c471bULL,
  0x28db77f523047d84ULL, 0x32caab7b40c72493ULL,
  0x3c9ebe0a15c9bebcULL, 0x431d67c49c100d4cULL,
  0x4cc5d4becb3e42b6ULL, 0x597f299cfc657e2aULL,
  0x5fcb6fab3ad6faecULL, 0x6c44198c4a475817ULL
};

/* Manifest vector fku_01_acvp_sha384_kdf_tg6_tc126 (upstream NIST ACVP) */
static const uint8_t VEC_ACVP_S_HS[48] = {
  0x27U, 0x41U, 0x84U, 0x52U, 0xc8U, 0xabU, 0x5aU, 0xb5U,
  0x2fU, 0x13U, 0x2eU, 0x0aU, 0x9fU, 0xc6U, 0x3bU, 0xdaU,
  0xbaU, 0x50U, 0xebU, 0x8fU, 0x48U, 0x18U, 0x27U, 0x10U,
  0x2eU, 0x45U, 0xecU, 0xb0U, 0xa5U, 0x17U, 0xfcU, 0x83U,
  0xc7U, 0x58U, 0xa1U, 0xe5U, 0x89U, 0x04U, 0xe3U, 0x56U,
  0xbcU, 0xdcU, 0xb0U, 0xc1U, 0xfcU, 0xc4U, 0x6cU, 0xd0U
};

static const uint8_t VEC_ACVP_CH_SH[48] = {
  0xafU, 0x45U, 0x6bU, 0xa7U, 0x2fU, 0xf6U, 0xd2U, 0x0cU,
  0xd0U, 0x99U, 0x96U, 0x71U, 0x98U, 0xa1U, 0x52U, 0xedU,
  0xc3U, 0x03U, 0xe4U, 0xe7U, 0x24U, 0xfdU, 0xf4U, 0x03U,
  0xbdU, 0x7bU, 0x9bU, 0x2eU, 0x5dU, 0xe4U, 0xa9U, 0xabU,
  0xb6U, 0x2dU, 0x41U, 0x05U, 0x4bU, 0x65U, 0x0cU, 0xe9U,
  0x80U, 0xaeU, 0x4bU, 0xc4U, 0xd6U, 0x9cU, 0xe0U, 0xb2U
};

static const uint8_t VEC_ACVP_EXP_S_FIN_KEY[48] = {
  0x02U, 0x45U, 0xceU, 0x41U, 0x2eU, 0x05U, 0x35U, 0x69U,
  0x88U, 0x10U, 0x40U, 0x54U, 0x65U, 0x01U, 0x1bU, 0x44U,
  0xd7U, 0xcdU, 0xfdU, 0x87U, 0x8cU, 0xc2U, 0x85U, 0x50U,
  0x2bU, 0xf6U, 0x49U, 0x81U, 0x18U, 0xdbU, 0x41U, 0xb0U,
  0x37U, 0x9aU, 0x6cU, 0x57U, 0x12U, 0x5fU, 0x6dU, 0x7cU,
  0xc5U, 0x99U, 0x43U, 0x78U, 0x8cU, 0x31U, 0x92U, 0xfeU
};

static const uint8_t VEC_ACVP_EXP_S_VD[48] = {
  0x6bU, 0xffU, 0x7bU, 0x9aU, 0x5aU, 0xabU, 0xd4U, 0x77U,
  0xc6U, 0xb1U, 0xc3U, 0x5aU, 0x90U, 0x25U, 0x2bU, 0x15U,
  0x77U, 0xb9U, 0x15U, 0x68U, 0x87U, 0xc7U, 0xa3U, 0x67U,
  0xe4U, 0xeeU, 0x8aU, 0x65U, 0xc5U, 0xa7U, 0x7fU, 0xfaU,
  0x95U, 0xb2U, 0x8aU, 0xb2U, 0x7fU, 0xa0U, 0xe0U, 0xbaU,
  0x25U, 0x5cU, 0x5eU, 0xdbU, 0x1bU, 0xefU, 0x51U, 0x73U
};

/* Manifest vector fku_03_traffic_upd_ratchet_3step */
static const uint8_t VEC_KU3_INIT[48] = {
  0x79U, 0x80U, 0x77U, 0xf5U, 0x9cU, 0xe9U, 0x98U, 0x5bU,
  0x88U, 0xf1U, 0x49U, 0x55U, 0xb9U, 0xe8U, 0x49U, 0xbeU,
  0x84U, 0xc5U, 0x31U, 0x44U, 0x3cU, 0xaaU, 0x0fU, 0xbbU,
  0x8fU, 0x9eU, 0x43U, 0x76U, 0x0fU, 0xe8U, 0x92U, 0x39U,
  0x66U, 0xa4U, 0x2cU, 0xf4U, 0x80U, 0x8eU, 0x29U, 0x2bU,
  0xdeU, 0xfcU, 0x84U, 0xe5U, 0xf9U, 0x02U, 0x1aU, 0x92U
};

static const uint8_t VEC_KU3_GEN1_SECRET[48] = {
  0x1bU, 0x26U, 0xd6U, 0x61U, 0xc4U, 0x65U, 0x13U, 0x25U,
  0x41U, 0xbcU, 0x31U, 0xbdU, 0x06U, 0x3cU, 0xd1U, 0xaaU,
  0xf6U, 0x66U, 0x8fU, 0x00U, 0xe4U, 0xa9U, 0x36U, 0xccU,
  0x8aU, 0x98U, 0x40U, 0xa4U, 0x9aU, 0xa9U, 0xb0U, 0xccU,
  0xd9U, 0xbdU, 0x05U, 0xecU, 0x9aU, 0x36U, 0x70U, 0x78U,
  0x1eU, 0xabU, 0x31U, 0x02U, 0x15U, 0x45U, 0x64U, 0xa9U
};

static const uint8_t VEC_KU3_GEN1_KEY[32] = {
  0xc8U, 0xe5U, 0x60U, 0xa7U, 0x63U, 0x25U, 0x4fU, 0xaeU,
  0x6eU, 0x95U, 0x59U, 0xe0U, 0x68U, 0xbdU, 0x10U, 0xbcU,
  0x8bU, 0xbbU, 0x07U, 0xaeU, 0xb3U, 0xe4U, 0x2cU, 0x10U,
  0x2dU, 0x6cU, 0x79U, 0x1eU, 0x56U, 0xb5U, 0x30U, 0x59U
};

static const uint8_t VEC_KU3_GEN1_IV[12] = {
  0xd2U, 0x20U, 0x86U, 0x07U, 0x65U, 0x6fU, 0x37U, 0xdcU,
  0xbaU, 0xa0U, 0x4aU, 0xf8U
};

static const uint8_t VEC_KU3_GEN3_SECRET[48] = {
  0x9cU, 0x26U, 0xdbU, 0x96U, 0xb2U, 0x91U, 0x6cU, 0x24U,
  0xe9U, 0xccU, 0x07U, 0x71U, 0xaaU, 0xf9U, 0x5cU, 0x70U,
  0x26U, 0x41U, 0x0bU, 0xf3U, 0x95U, 0x16U, 0xa1U, 0x21U,
  0x4aU, 0x98U, 0x1cU, 0x5bU, 0x83U, 0x87U, 0xf8U, 0x6dU,
  0x7cU, 0xb7U, 0x02U, 0x38U, 0x57U, 0x23U, 0x7bU, 0x53U,
  0xdbU, 0x9fU, 0xfdU, 0xbbU, 0xd1U, 0xe6U, 0x4bU, 0xffU
};

/* Manifest vector fku_05_key_update_16_cap_exhaustion */
static const uint8_t VEC_KU16_INIT[48] = {
  0x1bU, 0x61U, 0x7fU, 0xb5U, 0x73U, 0xf7U, 0x7fU, 0xf0U,
  0x04U, 0x22U, 0xe9U, 0x0aU, 0x50U, 0x1bU, 0x65U, 0xabU,
  0xabU, 0x43U, 0x27U, 0x86U, 0x4fU, 0x2bU, 0xc0U, 0x42U,
  0xc5U, 0xcdU, 0xb8U, 0xbeU, 0x89U, 0xcfU, 0x4dU, 0x6aU,
  0x5eU, 0xafU, 0x96U, 0x21U, 0xb3U, 0x34U, 0x3cU, 0x57U,
  0xf9U, 0xebU, 0xb1U, 0x92U, 0x4cU, 0xf9U, 0x0aU, 0xa7U
};

static const uint8_t VEC_KU16_GEN16_SECRET[48] = {
  0x33U, 0xd3U, 0x23U, 0x9aU, 0xdcU, 0xc7U, 0x75U, 0xe4U,
  0x66U, 0x9dU, 0xe5U, 0xe1U, 0x35U, 0x1eU, 0xfdU, 0x07U,
  0x86U, 0x60U, 0x3bU, 0x68U, 0x28U, 0x14U, 0xc3U, 0xdfU,
  0xfdU, 0x2dU, 0xb1U, 0xa9U, 0x90U, 0x48U, 0xd6U, 0xdfU,
  0x9bU, 0xe1U, 0xc7U, 0xadU, 0x9aU, 0xddU, 0x08U, 0xb9U,
  0xf2U, 0x2bU, 0x35U, 0x86U, 0x7dU, 0x4aU, 0x91U, 0xb7U
};

/* Manifest vector sa_01 + sa_02 c2s_msg0 AES-256-GCM record vector */
static const uint8_t VEC_SA01_C_APP_KEY[32] = {
  0xa1U, 0xa1U, 0x9cU, 0xdaU, 0xe1U, 0x59U, 0xc5U, 0xbbU,
  0x2aU, 0x74U, 0xbbU, 0x02U, 0xbfU, 0xd1U, 0xe8U, 0x9cU,
  0x42U, 0xd9U, 0x07U, 0x57U, 0x4cU, 0x80U, 0xf9U, 0x89U,
  0xa9U, 0x4aU, 0x86U, 0x63U, 0xa5U, 0x01U, 0x1aU, 0x8eU
};

static const uint8_t VEC_SA01_C_APP_IV[12] = {
  0xcdU, 0x5cU, 0x1bU, 0xfbU, 0xc4U, 0xe2U, 0x50U, 0x54U,
  0x1cU, 0x7fU, 0xf3U, 0x86U
};

static const uint8_t VEC_SA02_C2S_PT[24] = {
  0x43U, 0x4eU, 0x53U, 0x41U, 0x32U, 0x2dU, 0x54U, 0x4cU,
  0x53U, 0x31U, 0x33U, 0x2dU, 0x43U, 0x4cU, 0x49U, 0x45U,
  0x4eU, 0x54U, 0x2dU, 0x41U, 0x50U, 0x50U, 0x2dU, 0x30U
};

static const uint8_t VEC_SA02_C2S_AAD[5] = {
  0x17U, 0x03U, 0x03U, 0x00U, 0x29U
};

static const uint8_t VEC_SA02_C2S_ENC[41] = {
  0x88U, 0xfaU, 0x9fU, 0x8aU, 0xa4U, 0x6cU, 0x8dU, 0x71U,
  0x36U, 0xcfU, 0x2bU, 0xa3U, 0xa8U, 0x8eU, 0x07U, 0x85U,
  0x56U, 0x27U, 0x4eU, 0x4cU, 0xaeU, 0x61U, 0xe5U, 0x35U,
  0x63U, 0x61U, 0xe1U, 0xdaU, 0x0fU, 0xecU, 0xceU, 0x7fU,
  0x76U, 0x68U, 0x4eU, 0xf2U, 0x32U, 0x4eU, 0xfbU, 0x9bU,
  0x45U
};

/* Flat pointer-free, 1D-array TLS 1.3 connection state (CertifiedEvaLower clean) */
typedef struct {
  uint8_t  role;
  uint8_t  state;
  uint8_t  require_client_auth;
  uint8_t  cert_requested;
  uint8_t  peer_cert_received;
  uint8_t  peer_cv_verified;
  uint8_t  peer_fin_verified;
  uint8_t  ephem_active;
  uint8_t  hs_keys_active;
  uint8_t  app_keys_active;
  uint8_t  key_updates_tx;
  uint8_t  key_updates_rx;
  uint8_t  last_alert;
  uint8_t  ephem_secret[48];
  uint8_t  hs_secret[48];
  uint8_t  app_tx_secret[48];
  uint8_t  app_rx_secret[48];
  uint8_t  app_tx_key[32];
  uint8_t  app_tx_iv[12];
  uint64_t app_tx_seq;
  uint8_t  app_rx_key[32];
  uint8_t  app_rx_iv[12];
  uint64_t app_rx_seq;
} certc_tls13_conn_t;

static void init_zero_bytes(uint8_t *buf, uint32_t len) {
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
    buf[i] = 0U;
  }
}

/* DSE-resistant volatile byte-write sink for secret scrubbing on exit/abort/close */
static void zero_bytes(uint8_t *buf, uint32_t len) {
  volatile uint8_t *vp = buf;
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
    vp[i] = 0U;
  }
}

static uint32_t ct_memeq(const uint8_t *a, const uint8_t *b, uint32_t len) {
  uint32_t diff = 0U;
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
    diff = diff | (uint32_t)(a[i] ^ b[i]);
  }
  return (uint32_t)(diff - 1U) >> 31U;
}

static uint32_t check_all_zero(const uint8_t *buf, uint32_t len) {
  uint32_t acc = 0U;
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
    acc = acc | (uint32_t)buf[i];
  }
  return (uint32_t)(acc - 1U) >> 31U;
}

static uint64_t rotr64(uint64_t x, uint32_t r) {
  return (x >> r) | (x << (64U - r));
}

static uint64_t load_be64(const uint8_t *b) {
  uint64_t v = ((uint64_t)b[0] << 56U)
             | ((uint64_t)b[1] << 48U)
             | ((uint64_t)b[2] << 40U)
             | ((uint64_t)b[3] << 32U)
             | ((uint64_t)b[4] << 24U)
             | ((uint64_t)b[5] << 16U)
             | ((uint64_t)b[6] << 8U)
             | ((uint64_t)b[7]);
  return v;
}

static void store_be64(uint8_t *b, uint64_t v) {
  b[0] = (uint8_t)((v >> 56U) & 0xFFULL);
  b[1] = (uint8_t)((v >> 48U) & 0xFFULL);
  b[2] = (uint8_t)((v >> 40U) & 0xFFULL);
  b[3] = (uint8_t)((v >> 32U) & 0xFFULL);
  b[4] = (uint8_t)((v >> 24U) & 0xFFULL);
  b[5] = (uint8_t)((v >> 16U) & 0xFFULL);
  b[6] = (uint8_t)((v >> 8U) & 0xFFULL);
  b[7] = (uint8_t)(v & 0xFFULL);
}

/* =========================================================================
 * Layer 1: SHA-384, HMAC-SHA-384, RFC 8446 HKDF-Expand-Label & Finished
 * ========================================================================= */

static void certc_sha384_compress(uint64_t h[8], const uint8_t block[128]) {
  uint64_t w[80];
  uint64_t a;
  uint64_t b;
  uint64_t c;
  uint64_t d;
  uint64_t e;
  uint64_t f;
  uint64_t g;
  uint64_t hv;
  uint32_t t;

  for (t = 0U; t < 80U; t = t + 1U) {
    w[t] = 0ULL;
  }
  for (t = 0U; t < 16U; t = t + 1U) {
    w[t] = load_be64(block + (t * 8U));
  }
  /*@ slevel 0; */
  for (t = 16U; t < 80U; t = t + 1U) {
    uint64_t s0 = rotr64(w[t - 15U], 1U) ^ rotr64(w[t - 15U], 8U) ^ (w[t - 15U] >> 7U);
    uint64_t s1 = rotr64(w[t - 2U], 19U) ^ rotr64(w[t - 2U], 61U) ^ (w[t - 2U] >> 6U);
    w[t] = w[t - 16U] + s0 + w[t - 7U] + s1;
  }

  a = h[0];
  b = h[1];
  c = h[2];
  d = h[3];
  e = h[4];
  f = h[5];
  g = h[6];
  hv = h[7];

  /*@ slevel 0; */
  for (t = 0U; t < 80U; t = t + 1U) {
    uint64_t S1 = rotr64(e, 14U) ^ rotr64(e, 18U) ^ rotr64(e, 41U);
    uint64_t ch = (e & f) ^ ((~e) & g);
    uint64_t temp1 = hv + S1 + ch + CERTC_SHA384_K[t] + w[t];
    uint64_t S0 = rotr64(a, 28U) ^ rotr64(a, 34U) ^ rotr64(a, 39U);
    uint64_t maj = (a & b) ^ (a & c) ^ (b & c);
    uint64_t temp2 = S0 + maj;

    hv = g;
    g = f;
    f = e;
    e = d + temp1;
    d = c;
    c = b;
    b = a;
    a = temp1 + temp2;
  }

  h[0] = h[0] + a;
  h[1] = h[1] + b;
  h[2] = h[2] + c;
  h[3] = h[3] + d;
  h[4] = h[4] + e;
  h[5] = h[5] + f;
  h[6] = h[6] + g;
  h[7] = h[7] + hv;
}

static void certc_sha384_hash(const uint8_t *msg, uint32_t msg_len, uint8_t out[48]) {
  uint64_t h[8];
  uint8_t buf[128];
  uint32_t buf_len = 0U;
  uint32_t i;
  uint64_t bit_len = (uint64_t)msg_len * 8ULL;

  for (i = 0U; i < 8U; i = i + 1U) {
    h[i] = CERTC_SHA384_H0[i];
  }
  init_zero_bytes(buf, 128U);

  /*@ slevel 0; */
  for (i = 0U; i < msg_len; i = i + 1U) {
    if (buf_len < 128U) {
      buf[buf_len] = msg[i];
      buf_len = buf_len + 1U;
    }
    if (buf_len == 128U) {
      certc_sha384_compress(h, buf);
      buf_len = 0U;
    }
  }

  if (buf_len < 128U) {
    buf[buf_len] = 0x80U;
    buf_len = buf_len + 1U;
  }
  if (buf_len > 112U) {
    /*@ slevel 0; */
    for (i = buf_len; i < 128U; i = i + 1U) {
      buf[i] = 0U;
    }
    certc_sha384_compress(h, buf);
    buf_len = 0U;
  }
  /*@ slevel 0; */
  for (i = buf_len; i < 112U; i = i + 1U) {
    buf[i] = 0U;
  }
  store_be64(buf + 112U, 0ULL);
  store_be64(buf + 120U, bit_len);
  certc_sha384_compress(h, buf);

  for (i = 0U; i < 6U; i = i + 1U) {
    store_be64(out + (i * 8U), h[i]);
  }
}

static void certc_hmac_sha384(const uint8_t key[48], uint32_t key_len,
                              const uint8_t *msg, uint32_t msg_len,
                              uint8_t out[48]) {
  uint8_t key_block[128];
  uint8_t inner_buf[256];
  uint8_t outer_buf[176];
  uint8_t inner_hash[48];
  uint32_t i;

  init_zero_bytes(key_block, 128U);
  init_zero_bytes(inner_buf, 256U);
  init_zero_bytes(outer_buf, 176U);
  init_zero_bytes(inner_hash, 48U);

  if (key_len > 48U) {
    return;
  }
  if (msg_len > 128U) {
    return;
  }

  for (i = 0U; i < key_len; i = i + 1U) {
    key_block[i] = key[i];
  }
  for (i = 0U; i < 128U; i = i + 1U) {
    inner_buf[i] = (uint8_t)(key_block[i] ^ 0x36U);
    outer_buf[i] = (uint8_t)(key_block[i] ^ 0x5CU);
  }
  for (i = 0U; i < msg_len; i = i + 1U) {
    inner_buf[128U + i] = msg[i];
  }

  certc_sha384_hash(inner_buf, 128U + msg_len, inner_hash);
  for (i = 0U; i < 48U; i = i + 1U) {
    outer_buf[128U + i] = inner_hash[i];
  }
  certc_sha384_hash(outer_buf, 176U, out);

  init_zero_bytes(key_block, 128U);
  init_zero_bytes(inner_hash, 48U);
}

static int32_t certc_hkdf_expand_label(const uint8_t secret[48],
                                       const uint8_t *label,
                                       uint32_t label_len,
                                       uint8_t *out,
                                       uint32_t out_len) {
  uint8_t step_in[64];
  uint8_t t_block[48];
  uint32_t pos = 0U;
  uint32_t i;

  init_zero_bytes(step_in, 64U);
  init_zero_bytes(t_block, 48U);

  if (label_len > 32U) {
    return CERTC_ERR_INVALID_ARG;
  }
  if (out_len > 48U) {
    return CERTC_ERR_INVALID_ARG;
  }

  step_in[0] = (uint8_t)((out_len >> 8U) & 0xFFU);
  step_in[1] = (uint8_t)(out_len & 0xFFU);
  step_in[2] = (uint8_t)(6U + label_len);
  pos = 3U;

  for (i = 0U; i < 6U; i = i + 1U) {
    step_in[pos + i] = CERTC_TLS13_PREFIX[i];
  }
  pos = 9U;

  for (i = 0U; i < label_len; i = i + 1U) {
    step_in[pos + i] = label[i];
  }
  pos = pos + label_len;
  step_in[pos] = 0U;
  pos = pos + 1U;
  step_in[pos] = 1U;
  pos = pos + 1U;

  certc_hmac_sha384(secret, 48U, step_in, pos, t_block);
  for (i = 0U; i < out_len; i = i + 1U) {
    out[i] = t_block[i];
  }

  init_zero_bytes(step_in, 64U);
  init_zero_bytes(t_block, 48U);
  return CERTC_OK;
}

static void certc_compute_finished(const uint8_t base_key[48],
                                   const uint8_t transcript_hash[48],
                                   uint8_t verify_data_out[48]) {
  uint8_t fin_key[48];
  init_zero_bytes(fin_key, 48U);
  certc_hkdf_expand_label(base_key, CERTC_LBL_FINISHED, 8U, fin_key, 48U);
  certc_hmac_sha384(fin_key, 48U, transcript_hash, 48U, verify_data_out);
  zero_bytes(fin_key, 48U);
}

/* =========================================================================
 * Layer 2: Table-Free Constant-Time AES-256-GCM & RFC 8446 Record Protection
 * ========================================================================= */

static uint8_t xtime_u8(uint8_t x) {
  uint32_t v = (uint32_t)x;
  uint32_t hi = (v >> 7U) & 1U;
  uint32_t mask = (0U - hi) & 0x1BU;
  return (uint8_t)(((v << 1U) & 0xFFU) ^ mask);
}

static uint8_t gf28_mul_ct_u8(uint8_t a, uint8_t b) {
  uint32_t acc = 0U;
  uint32_t av = (uint32_t)a;
  uint32_t bv = (uint32_t)b;
  int32_t i;
  for (i = 7; i >= 0; i = i - 1) {
    uint32_t hi = (acc >> 7U) & 1U;
    uint32_t red = (0U - hi) & 0x1BU;
    uint32_t bit = (bv >> (uint32_t)i) & 1U;
    uint32_t sel = av & ((0U - bit) & 0xFFU);
    acc = (((acc << 1U) & 0xFFU) ^ red) ^ sel;
  }
  return (uint8_t)(acc & 0xFFU);
}

static uint8_t gf28_inv_ct_u8(uint8_t x) {
  uint8_t x2 = gf28_mul_ct_u8(x, x);
  uint8_t x3 = gf28_mul_ct_u8(x2, x);
  uint8_t x6 = gf28_mul_ct_u8(x3, x3);
  uint8_t x12 = gf28_mul_ct_u8(x6, x6);
  uint8_t x14 = gf28_mul_ct_u8(x12, x2);
  uint8_t x15 = gf28_mul_ct_u8(x14, x);
  uint8_t x30 = gf28_mul_ct_u8(x15, x15);
  uint8_t x60 = gf28_mul_ct_u8(x30, x30);
  uint8_t x120 = gf28_mul_ct_u8(x60, x60);
  uint8_t x240 = gf28_mul_ct_u8(x120, x120);
  return gf28_mul_ct_u8(x240, x14);
}

static uint8_t sbox_ct_u8(uint8_t x) {
  uint32_t y = (uint32_t)gf28_inv_ct_u8(x);
  uint32_t r1 = ((y << 1U) | (y >> 7U)) & 0xFFU;
  uint32_t r2 = ((y << 2U) | (y >> 6U)) & 0xFFU;
  uint32_t r3 = ((y << 3U) | (y >> 5U)) & 0xFFU;
  uint32_t r4 = ((y << 4U) | (y >> 4U)) & 0xFFU;
  return (uint8_t)((y ^ r1 ^ r2 ^ r3 ^ r4 ^ 0x63U) & 0xFFU);
}

static void aes256_expand_key_ct(const uint8_t key[32], uint8_t rk[240]) {
  uint32_t i;
  uint32_t w;
  init_zero_bytes(rk, 240U);
  for (i = 0U; i < 32U; i = i + 1U) {
    rk[i] = key[i];
  }
  for (w = 8U; w < 60U; w = w + 1U) {
    uint32_t prev = (w - 1U) * 4U;
    uint32_t base = (w - 8U) * 4U;
    uint32_t dst = w * 4U;
    uint8_t t0 = rk[prev + 0U];
    uint8_t t1 = rk[prev + 1U];
    uint8_t t2 = rk[prev + 2U];
    uint8_t t3 = rk[prev + 3U];
    uint32_t rem = w % 8U;
    if (rem == 0U) {
      uint32_t rc_idx = (w / 8U) - 1U;
      uint8_t n0 = (uint8_t)(sbox_ct_u8(t1) ^ CERTC_AES256_RCON7[rc_idx]);
      uint8_t n1 = sbox_ct_u8(t2);
      uint8_t n2 = sbox_ct_u8(t3);
      uint8_t n3 = sbox_ct_u8(t0);
      t0 = n0;
      t1 = n1;
      t2 = n2;
      t3 = n3;
    } else {
      if (rem == 4U) {
        t0 = sbox_ct_u8(t0);
        t1 = sbox_ct_u8(t1);
        t2 = sbox_ct_u8(t2);
        t3 = sbox_ct_u8(t3);
      }
    }
    rk[dst + 0U] = (uint8_t)(rk[base + 0U] ^ t0);
    rk[dst + 1U] = (uint8_t)(rk[base + 1U] ^ t1);
    rk[dst + 2U] = (uint8_t)(rk[base + 2U] ^ t2);
    rk[dst + 3U] = (uint8_t)(rk[base + 3U] ^ t3);
  }
}

static void aes_add_rk(uint8_t st[16], const uint8_t rk[240], uint32_t off) {
  uint32_t i;
  for (i = 0U; i < 16U; i = i + 1U) {
    st[i] = (uint8_t)(st[i] ^ rk[off + i]);
  }
}

static void aes_shift_rows(uint8_t st[16]) {
  uint8_t t[16];
  uint32_t i;
  init_zero_bytes(t, 16U);
  t[0] = st[0];   t[1] = st[5];   t[2] = st[10];  t[3] = st[15];
  t[4] = st[4];   t[5] = st[9];   t[6] = st[14];  t[7] = st[3];
  t[8] = st[8];   t[9] = st[13];  t[10] = st[2];  t[11] = st[7];
  t[12] = st[12]; t[13] = st[1];  t[14] = st[6];  t[15] = st[11];
  for (i = 0U; i < 16U; i = i + 1U) {
    st[i] = t[i];
  }
}

static void aes_mix_cols(uint8_t st[16]) {
  uint32_t c;
  for (c = 0U; c < 4U; c = c + 1U) {
    uint32_t o = c * 4U;
    uint8_t b0 = st[o + 0U];
    uint8_t b1 = st[o + 1U];
    uint8_t b2 = st[o + 2U];
    uint8_t b3 = st[o + 3U];
    uint8_t x0 = xtime_u8(b0);
    uint8_t x1 = xtime_u8(b1);
    uint8_t x2 = xtime_u8(b2);
    uint8_t x3 = xtime_u8(b3);
    st[o + 0U] = (uint8_t)(x0 ^ x1 ^ b1 ^ b2 ^ b3);
    st[o + 1U] = (uint8_t)(b0 ^ x1 ^ x2 ^ b2 ^ b3);
    st[o + 2U] = (uint8_t)(b0 ^ b1 ^ x2 ^ x3 ^ b3);
    st[o + 3U] = (uint8_t)(x0 ^ b0 ^ b1 ^ b2 ^ x3);
  }
}

static void aes256_encrypt_ct(const uint8_t pt[16], const uint8_t rk[240], uint8_t out[16]) {
  uint32_t i;
  uint32_t r;
  for (i = 0U; i < 16U; i = i + 1U) {
    out[i] = pt[i];
  }
  aes_add_rk(out, rk, 0U);
  for (r = 1U; r <= 13U; r = r + 1U) {
    for (i = 0U; i < 16U; i = i + 1U) {
      out[i] = sbox_ct_u8(out[i]);
    }
    aes_shift_rows(out);
    aes_mix_cols(out);
    aes_add_rk(out, rk, r * 16U);
  }
  for (i = 0U; i < 16U; i = i + 1U) {
    out[i] = sbox_ct_u8(out[i]);
  }
  aes_shift_rows(out);
  aes_add_rk(out, rk, 224U);
}

static void gf128_mul_ct(uint64_t x_hi, uint64_t x_lo,
                         uint64_t y_hi, uint64_t y_lo,
                         uint64_t out_hilo[2]) {
  uint64_t z_hi = 0ULL;
  uint64_t z_lo = 0ULL;
  uint64_t v_hi = y_hi;
  uint64_t v_lo = y_lo;
  uint32_t i;

  for (i = 0U; i < 64U; i = i + 1U) {
    uint64_t bit = (x_hi >> (63U - i)) & 1ULL;
    uint64_t m = 0ULL - bit;
    uint64_t lsb = v_lo & 1ULL;
    uint64_t rm = 0ULL - lsb;
    uint64_t carry = v_hi & 1ULL;
    z_hi = z_hi ^ (v_hi & m);
    z_lo = z_lo ^ (v_lo & m);
    v_lo = (v_lo >> 1U) | (carry << 63U);
    v_hi = (v_hi >> 1U) ^ (0xE100000000000000ULL & rm);
  }
  for (i = 0U; i < 64U; i = i + 1U) {
    uint64_t bit = (x_lo >> (63U - i)) & 1ULL;
    uint64_t m = 0ULL - bit;
    uint64_t lsb = v_lo & 1ULL;
    uint64_t rm = 0ULL - lsb;
    uint64_t carry = v_hi & 1ULL;
    z_hi = z_hi ^ (v_hi & m);
    z_lo = z_lo ^ (v_lo & m);
    v_lo = (v_lo >> 1U) | (carry << 63U);
    v_hi = (v_hi >> 1U) ^ (0xE100000000000000ULL & rm);
  }
  out_hilo[0] = z_hi;
  out_hilo[1] = z_lo;
}

static void ghash_absorb_padded(const uint8_t *data, uint32_t data_len,
                                uint64_t acc_hilo[2],
                                uint64_t h_hi, uint64_t h_lo) {
  uint8_t blk[16];
  uint32_t pos;
  uint32_t bidx = 0U;
  init_zero_bytes(blk, 16U);

  for (pos = 0U; pos < data_len; pos = pos + 1U) {
    blk[bidx] = data[pos];
    bidx = bidx + 1U;
    if (bidx == 16U) {
      uint64_t b_hi = load_be64(blk);
      uint64_t b_lo = load_be64(blk + 8U);
      uint64_t prod[2];
      prod[0] = 0ULL;
      prod[1] = 0ULL;
      gf128_mul_ct(acc_hilo[0] ^ b_hi, acc_hilo[1] ^ b_lo, h_hi, h_lo, prod);
      acc_hilo[0] = prod[0];
      acc_hilo[1] = prod[1];
      init_zero_bytes(blk, 16U);
      bidx = 0U;
    }
  }
  if (bidx > 0U) {
    uint64_t b_hi = load_be64(blk);
    uint64_t b_lo = load_be64(blk + 8U);
    uint64_t prod[2];
    prod[0] = 0ULL;
    prod[1] = 0ULL;
    gf128_mul_ct(acc_hilo[0] ^ b_hi, acc_hilo[1] ^ b_lo, h_hi, h_lo, prod);
    acc_hilo[0] = prod[0];
    acc_hilo[1] = prod[1];
  }
}

static void ghash_aad_ct(const uint8_t h_blk[16],
                         const uint8_t *aad, uint32_t aad_len,
                         const uint8_t *ct, uint32_t ct_len,
                         uint8_t out[16]) {
  uint64_t h_hi = load_be64(h_blk);
  uint64_t h_lo = load_be64(h_blk + 8U);
  uint64_t acc[2];
  uint64_t prod[2];
  uint64_t aad_bits = (uint64_t)aad_len * 8ULL;
  uint64_t ct_bits = (uint64_t)ct_len * 8ULL;

  acc[0] = 0ULL;
  acc[1] = 0ULL;
  prod[0] = 0ULL;
  prod[1] = 0ULL;

  ghash_absorb_padded(aad, aad_len, acc, h_hi, h_lo);
  ghash_absorb_padded(ct, ct_len, acc, h_hi, h_lo);

  gf128_mul_ct(acc[0] ^ aad_bits, acc[1] ^ ct_bits, h_hi, h_lo, prod);
  store_be64(out, prod[0]);
  store_be64(out + 8U, prod[1]);
}

static void gcm_inc32(uint8_t cb[16]) {
  uint32_t ctr = ((uint32_t)cb[12] << 24U)
               | ((uint32_t)cb[13] << 16U)
               | ((uint32_t)cb[14] << 8U)
               | ((uint32_t)cb[15]);
  ctr = ctr + 1U;
  cb[12] = (uint8_t)((ctr >> 24U) & 0xFFU);
  cb[13] = (uint8_t)((ctr >> 16U) & 0xFFU);
  cb[14] = (uint8_t)((ctr >> 8U) & 0xFFU);
  cb[15] = (uint8_t)(ctr & 0xFFU);
}

static void gcm_gctr(const uint8_t *in, uint8_t *out, uint32_t len,
                     const uint8_t rk[240], const uint8_t icb[16]) {
  uint8_t cb[16];
  uint8_t ks[16];
  uint32_t i;
  uint32_t pos;
  uint32_t kidx = 0U;
  init_zero_bytes(cb, 16U);
  init_zero_bytes(ks, 16U);
  for (i = 0U; i < 16U; i = i + 1U) {
    cb[i] = icb[i];
  }
  for (pos = 0U; pos < len; pos = pos + 1U) {
    if (kidx == 0U) {
      aes256_encrypt_ct(cb, rk, ks);
      gcm_inc32(cb);
    }
    out[pos] = (uint8_t)(in[pos] ^ ks[kidx]);
    kidx = kidx + 1U;
    if (kidx == 16U) {
      kidx = 0U;
    }
  }
}

static void gcm_seal_iv96(const uint8_t key[32], const uint8_t iv[12],
                          const uint8_t *aad, uint32_t aad_len,
                          const uint8_t *pt, uint32_t pt_len,
                          uint8_t *ct, uint8_t tag[16]) {
  uint8_t rk[240];
  uint8_t zero16[16];
  uint8_t h_blk[16];
  uint8_t j0[16];
  uint8_t cb1[16];
  uint8_t s_blk[16];
  uint32_t i;

  init_zero_bytes(rk, 240U);
  init_zero_bytes(zero16, 16U);
  init_zero_bytes(h_blk, 16U);
  init_zero_bytes(j0, 16U);
  init_zero_bytes(cb1, 16U);
  init_zero_bytes(s_blk, 16U);

  aes256_expand_key_ct(key, rk);
  aes256_encrypt_ct(zero16, rk, h_blk);

  for (i = 0U; i < 12U; i = i + 1U) {
    j0[i] = iv[i];
  }
  j0[12] = 0U;
  j0[13] = 0U;
  j0[14] = 0U;
  j0[15] = 1U;

  for (i = 0U; i < 16U; i = i + 1U) {
    cb1[i] = j0[i];
  }
  gcm_inc32(cb1);
  gcm_gctr(pt, ct, pt_len, rk, cb1);

  ghash_aad_ct(h_blk, aad, aad_len, ct, pt_len, s_blk);
  gcm_gctr(s_blk, tag, 16U, rk, j0);

  zero_bytes(rk, 240U);
  zero_bytes(h_blk, 16U);
  zero_bytes(j0, 16U);
  zero_bytes(cb1, 16U);
  zero_bytes(s_blk, 16U);
}

static int32_t gcm_open_iv96(const uint8_t key[32], const uint8_t iv[12],
                             const uint8_t *aad, uint32_t aad_len,
                             const uint8_t *ct, uint32_t ct_len,
                             const uint8_t tag[16], uint8_t *pt) {
  uint8_t rk[240];
  uint8_t zero16[16];
  uint8_t h_blk[16];
  uint8_t j0[16];
  uint8_t cb1[16];
  uint8_t s_blk[16];
  uint8_t expected_tag[16];
  uint32_t i;
  uint32_t tag_ok;

  init_zero_bytes(rk, 240U);
  init_zero_bytes(zero16, 16U);
  init_zero_bytes(h_blk, 16U);
  init_zero_bytes(j0, 16U);
  init_zero_bytes(cb1, 16U);
  init_zero_bytes(s_blk, 16U);
  init_zero_bytes(expected_tag, 16U);

  aes256_expand_key_ct(key, rk);
  aes256_encrypt_ct(zero16, rk, h_blk);

  for (i = 0U; i < 12U; i = i + 1U) {
    j0[i] = iv[i];
  }
  j0[12] = 0U;
  j0[13] = 0U;
  j0[14] = 0U;
  j0[15] = 1U;

  ghash_aad_ct(h_blk, aad, aad_len, ct, ct_len, s_blk);
  gcm_gctr(s_blk, expected_tag, 16U, rk, j0);

  tag_ok = ct_memeq(expected_tag, tag, 16U);
  if (tag_ok == 0U) {
    zero_bytes(pt, ct_len);
    zero_bytes(rk, 240U);
    zero_bytes(h_blk, 16U);
    zero_bytes(j0, 16U);
    zero_bytes(cb1, 16U);
    zero_bytes(s_blk, 16U);
    zero_bytes(expected_tag, 16U);
    return CERTC_ERR_BAD_RECORD_MAC;
  }

  for (i = 0U; i < 16U; i = i + 1U) {
    cb1[i] = j0[i];
  }
  gcm_inc32(cb1);
  gcm_gctr(ct, pt, ct_len, rk, cb1);

  zero_bytes(rk, 240U);
  zero_bytes(h_blk, 16U);
  zero_bytes(j0, 16U);
  zero_bytes(cb1, 16U);
  zero_bytes(s_blk, 16U);
  zero_bytes(expected_tag, 16U);
  return CERTC_OK;
}

static void certc_tls13_make_nonce(const uint8_t iv[12], uint64_t seq, uint8_t nonce[12]) {
  nonce[0] = iv[0];
  nonce[1] = iv[1];
  nonce[2] = iv[2];
  nonce[3] = iv[3];
  nonce[4] = (uint8_t)(iv[4] ^ (uint8_t)((seq >> 56U) & 0xFFULL));
  nonce[5] = (uint8_t)(iv[5] ^ (uint8_t)((seq >> 48U) & 0xFFULL));
  nonce[6] = (uint8_t)(iv[6] ^ (uint8_t)((seq >> 40U) & 0xFFULL));
  nonce[7] = (uint8_t)(iv[7] ^ (uint8_t)((seq >> 32U) & 0xFFULL));
  nonce[8] = (uint8_t)(iv[8] ^ (uint8_t)((seq >> 24U) & 0xFFULL));
  nonce[9] = (uint8_t)(iv[9] ^ (uint8_t)((seq >> 16U) & 0xFFULL));
  nonce[10] = (uint8_t)(iv[10] ^ (uint8_t)((seq >> 8U) & 0xFFULL));
  nonce[11] = (uint8_t)(iv[11] ^ (uint8_t)(seq & 0xFFULL));
}

static int32_t certc_tls13_record_protect(const uint8_t key[32], const uint8_t iv[12],
                                          uint64_t *seq,
                                          const uint8_t *pt, uint32_t pt_len,
                                          uint8_t content_type,
                                          uint8_t aad_out[5],
                                          uint8_t *enc_out, uint32_t *enc_len_out) {
  uint8_t inner[48];
  uint8_t nonce[12];
  uint32_t inner_len;
  uint32_t enc_len;
  uint32_t i;

  init_zero_bytes(inner, 48U);
  init_zero_bytes(nonce, 12U);

  if (*seq == 0xFFFFFFFFFFFFFFFFULL) {
    return CERTC_ERR_STATE;
  }
  if (content_type == 0U) {
    return CERTC_ERR_INVALID_ARG;
  }
  if (pt_len > 47U) {
    return CERTC_ERR_INVALID_ARG;
  }

  for (i = 0U; i < pt_len; i = i + 1U) {
    inner[i] = pt[i];
  }
  inner[pt_len] = content_type;
  inner_len = pt_len + 1U;
  enc_len = inner_len + 16U;

  aad_out[0] = CERTC_CT_APPLICATION_DATA;
  aad_out[1] = 0x03U;
  aad_out[2] = 0x03U;
  aad_out[3] = (uint8_t)((enc_len >> 8U) & 0xFFU);
  aad_out[4] = (uint8_t)(enc_len & 0xFFU);

  certc_tls13_make_nonce(iv, *seq, nonce);
  gcm_seal_iv96(key, nonce, aad_out, 5U, inner, inner_len, enc_out, enc_out + inner_len);
  *seq = *seq + 1ULL;
  *enc_len_out = enc_len;

  zero_bytes(inner, 48U);
  zero_bytes(nonce, 12U);
  return CERTC_OK;
}

static int32_t certc_tls13_record_unprotect(const uint8_t key[32], const uint8_t iv[12],
                                            uint64_t *seq,
                                            const uint8_t aad[5],
                                            const uint8_t *enc, uint32_t enc_len,
                                            uint8_t *pt_out, uint32_t *pt_len_out,
                                            uint8_t *ctype_out) {
  uint8_t inner[48];
  uint8_t nonce[12];
  uint32_t inner_len;
  uint32_t expected_len;
  uint32_t i;
  int32_t rc;

  init_zero_bytes(inner, 48U);
  init_zero_bytes(nonce, 12U);

  if (*seq == 0xFFFFFFFFFFFFFFFFULL) {
    return CERTC_ERR_STATE;
  }
  if (enc_len < 17U) {
    return CERTC_ERR_DECODE;
  }
  if (enc_len > 64U) {
    return CERTC_ERR_DECODE;
  }
  if (aad[0] != CERTC_CT_APPLICATION_DATA) {
    return CERTC_ERR_DECODE;
  }
  if (aad[1] != 0x03U) {
    return CERTC_ERR_DECODE;
  }
  if (aad[2] != 0x03U) {
    return CERTC_ERR_DECODE;
  }
  expected_len = ((uint32_t)aad[3] << 8U) | (uint32_t)aad[4];
  if (expected_len != enc_len) {
    return CERTC_ERR_DECODE;
  }

  inner_len = enc_len - 16U;
  certc_tls13_make_nonce(iv, *seq, nonce);
  rc = gcm_open_iv96(key, nonce, aad, 5U, enc, inner_len, enc + inner_len, inner);
  if (rc != CERTC_OK) {
    if (inner_len > 1U) {
      zero_bytes(pt_out, inner_len - 1U);
    }
    zero_bytes(inner, 48U);
    zero_bytes(nonce, 12U);
    *pt_len_out = 0U;
    *ctype_out = 0U;
    return CERTC_ERR_BAD_RECORD_MAC;
  }

  if (inner[inner_len - 1U] == 0U) {
    zero_bytes(inner, 48U);
    zero_bytes(nonce, 12U);
    return CERTC_ERR_DECODE;
  }

  *ctype_out = inner[inner_len - 1U];
  *pt_len_out = inner_len - 1U;
  for (i = 0U; i < (inner_len - 1U); i = i + 1U) {
    pt_out[i] = inner[i];
  }
  *seq = *seq + 1ULL;

  zero_bytes(inner, 48U);
  zero_bytes(nonce, 12U);
  return CERTC_OK;
}

/* =========================================================================
 * Layer 3: TLS 1.3 CNSA 2.0 Wire Validation & 146B CV Signing Input
 * ========================================================================= */

static int32_t certc_check_server_random(const uint8_t random[32]) {
  if (ct_memeq(random, CERTC_HRR_RANDOM, 32U) != 0U) {
    return CERTC_ERR_HRR_REJECTED;
  }
  if (ct_memeq(random + 24U, CERTC_DOWNGRADE_TLS12, 8U) != 0U) {
    return CERTC_ERR_DOWNGRADE;
  }
  if (ct_memeq(random + 24U, CERTC_DOWNGRADE_TLS11, 8U) != 0U) {
    return CERTC_ERR_DOWNGRADE;
  }
  return CERTC_OK;
}

static int32_t certc_validate_client_hello_hdr(uint16_t legacy_ver,
                                               uint16_t cipher,
                                               uint16_t sup_ver,
                                               uint16_t group,
                                               uint16_t sig_alg) {
  if (legacy_ver != CERTC_LEGACY_VERSION) {
    return CERTC_ERR_UNSUPPORTED_VERSION;
  }
  if (cipher != CERTC_CNSA2_CIPHER_SUITE) {
    return CERTC_ERR_UNSUPPORTED_CIPHER;
  }
  if (sup_ver != CERTC_TLS13_VERSION) {
    return CERTC_ERR_UNSUPPORTED_VERSION;
  }
  if (group != CERTC_CNSA2_GROUP_ID) {
    return CERTC_ERR_UNSUPPORTED_GROUP;
  }
  if (sig_alg != CERTC_SIG_ALG_MLDSA87) {
    return CERTC_ERR_UNSUPPORTED_SIGALG;
  }
  return CERTC_OK;
}

static int32_t certc_validate_server_hello_hdr(const uint8_t server_random[32],
                                               uint16_t legacy_ver,
                                               uint16_t cipher,
                                               uint16_t sup_ver,
                                               uint16_t group) {
  int32_t rc;
  if (legacy_ver != CERTC_LEGACY_VERSION) {
    return CERTC_ERR_UNSUPPORTED_VERSION;
  }
  rc = certc_check_server_random(server_random);
  if (rc != CERTC_OK) {
    return rc;
  }
  if (cipher != CERTC_CNSA2_CIPHER_SUITE) {
    return CERTC_ERR_UNSUPPORTED_CIPHER;
  }
  if (sup_ver != CERTC_TLS13_VERSION) {
    return CERTC_ERR_UNSUPPORTED_VERSION;
  }
  if (group != CERTC_CNSA2_GROUP_ID) {
    return CERTC_ERR_UNSUPPORTED_GROUP;
  }
  return CERTC_OK;
}

static int32_t certc_validate_cv_hdr(uint16_t sig_alg, uint16_t sig_len) {
  if (sig_alg != CERTC_SIG_ALG_MLDSA87) {
    return CERTC_ERR_UNSUPPORTED_SIGALG;
  }
  if (sig_len != CERTC_MLDSA_SIG_BYTES) {
    return CERTC_ERR_DECODE;
  }
  return CERTC_OK;
}

static int32_t certc_validate_key_update_flag(uint8_t flag) {
  if (flag > 1U) {
    return CERTC_ERR_DECODE;
  }
  return CERTC_OK;
}

static void certc_build_cv_input(uint32_t is_server,
                                 const uint8_t transcript_hash[48],
                                 uint8_t out[146]) {
  uint32_t i;
  for (i = 0U; i < 64U; i = i + 1U) {
    out[i] = 0x20U;
  }
  if (is_server != 0U) {
    for (i = 0U; i < 33U; i = i + 1U) {
      out[64U + i] = CERTC_CV_SERVER_CTX[i];
    }
  } else {
    for (i = 0U; i < 33U; i = i + 1U) {
      out[64U + i] = CERTC_CV_CLIENT_CTX[i];
    }
  }
  out[97] = 0x00U;
  for (i = 0U; i < 48U; i = i + 1U) {
    out[98U + i] = transcript_hash[i];
  }
}

/* =========================================================================
 * Layer 4: Strict Monotonic FSM, Secret Scrubbing & KeyUpdate 16-Cap Ratchet
 * ========================================================================= */

static void certc_conn_init(certc_tls13_conn_t *c, uint8_t role, uint8_t require_client_auth) {
  c->role = role;
  if (role == CERTC_ROLE_CLIENT) {
    c->state = CERTC_ST_INIT;
    c->require_client_auth = 0U;
  } else {
    c->state = CERTC_ST_S_WAIT_CH;
    if (require_client_auth != 0U) {
      c->require_client_auth = 1U;
    } else {
      c->require_client_auth = 0U;
    }
  }
  c->cert_requested = 0U;
  c->peer_cert_received = 0U;
  c->peer_cv_verified = 0U;
  c->peer_fin_verified = 0U;
  c->ephem_active = 0U;
  c->hs_keys_active = 0U;
  c->app_keys_active = 0U;
  c->key_updates_tx = 0U;
  c->key_updates_rx = 0U;
  c->last_alert = 0U;
  init_zero_bytes(c->ephem_secret, 48U);
  init_zero_bytes(c->hs_secret, 48U);
  init_zero_bytes(c->app_tx_secret, 48U);
  init_zero_bytes(c->app_rx_secret, 48U);
  init_zero_bytes(c->app_tx_key, 32U);
  init_zero_bytes(c->app_tx_iv, 12U);
  c->app_tx_seq = 0ULL;
  init_zero_bytes(c->app_rx_key, 32U);
  init_zero_bytes(c->app_rx_iv, 12U);
  c->app_rx_seq = 0ULL;
}

static void certc_conn_zeroize_ephem(certc_tls13_conn_t *c) {
  zero_bytes(c->ephem_secret, 48U);
  c->ephem_active = 0U;
}

static void certc_conn_zeroize_hs(certc_tls13_conn_t *c) {
  zero_bytes(c->hs_secret, 48U);
  c->hs_keys_active = 0U;
}

static void certc_conn_zeroize_app(certc_tls13_conn_t *c) {
  zero_bytes(c->app_tx_secret, 48U);
  zero_bytes(c->app_rx_secret, 48U);
  zero_bytes(c->app_tx_key, 32U);
  zero_bytes(c->app_tx_iv, 12U);
  c->app_tx_seq = 0ULL;
  zero_bytes(c->app_rx_key, 32U);
  zero_bytes(c->app_rx_iv, 12U);
  c->app_rx_seq = 0ULL;
  c->app_keys_active = 0U;
}

static void certc_conn_abort(certc_tls13_conn_t *c, uint8_t alert_desc) {
  c->last_alert = alert_desc;
  c->state = CERTC_ST_ERROR;
  certc_conn_zeroize_ephem(c);
  certc_conn_zeroize_hs(c);
  certc_conn_zeroize_app(c);
}

static void certc_conn_close(certc_tls13_conn_t *c) {
  c->last_alert = CERTC_ALERT_CLOSE_NOTIFY;
  c->state = CERTC_ST_CLOSED;
  certc_conn_zeroize_ephem(c);
  certc_conn_zeroize_hs(c);
  certc_conn_zeroize_app(c);
}

static int32_t certc_client_step_hs_msg(certc_tls13_conn_t *c,
                                        uint8_t msg_type,
                                        uint32_t cv_ok,
                                        uint32_t fin_ok) {
  if (c->role != CERTC_ROLE_CLIENT) {
    return CERTC_ERR_STATE;
  }
  if (c->hs_keys_active == 0U) {
    return CERTC_ERR_STATE;
  }

  if (c->state == CERTC_ST_C_WAIT_EE) {
    if (msg_type != CERTC_HS_ENCRYPTED_EXTENSIONS) {
      certc_conn_abort(c, CERTC_ALERT_UNEXPECTED_MESSAGE);
      return CERTC_ERR_UNEXPECTED_MSG;
    }
    c->state = CERTC_ST_C_WAIT_CR_OR_CERT;
    return CERTC_OK;
  }

  if (c->state == CERTC_ST_C_WAIT_CR_OR_CERT) {
    if (msg_type == CERTC_HS_CERTIFICATE_REQUEST) {
      c->cert_requested = 1U;
      c->state = CERTC_ST_C_WAIT_CERT;
      return CERTC_OK;
    }
    if (msg_type != CERTC_HS_CERTIFICATE) {
      certc_conn_abort(c, CERTC_ALERT_UNEXPECTED_MESSAGE);
      return CERTC_ERR_UNEXPECTED_MSG;
    }
    c->peer_cert_received = 1U;
    c->state = CERTC_ST_C_WAIT_CV;
    return CERTC_OK;
  }

  if (c->state == CERTC_ST_C_WAIT_CERT) {
    if (msg_type != CERTC_HS_CERTIFICATE) {
      certc_conn_abort(c, CERTC_ALERT_UNEXPECTED_MESSAGE);
      return CERTC_ERR_UNEXPECTED_MSG;
    }
    c->peer_cert_received = 1U;
    c->state = CERTC_ST_C_WAIT_CV;
    return CERTC_OK;
  }

  if (c->state == CERTC_ST_C_WAIT_CV) {
    if (msg_type != CERTC_HS_CERTIFICATE_VERIFY) {
      certc_conn_abort(c, CERTC_ALERT_UNEXPECTED_MESSAGE);
      return CERTC_ERR_UNEXPECTED_MSG;
    }
    if (cv_ok == 0U) {
      certc_conn_abort(c, CERTC_ALERT_DECRYPT_ERROR);
      return CERTC_ERR_BAD_SIGNATURE;
    }
    c->peer_cv_verified = 1U;
    c->state = CERTC_ST_C_WAIT_FIN;
    return CERTC_OK;
  }

  if (c->state == CERTC_ST_C_WAIT_FIN) {
    if (msg_type != CERTC_HS_FINISHED) {
      certc_conn_abort(c, CERTC_ALERT_UNEXPECTED_MESSAGE);
      return CERTC_ERR_UNEXPECTED_MSG;
    }
    if (fin_ok == 0U) {
      certc_conn_abort(c, CERTC_ALERT_DECRYPT_ERROR);
      return CERTC_ERR_BAD_FINISHED;
    }
    c->peer_fin_verified = 1U;
    c->app_keys_active = 1U;
    c->state = CERTC_ST_C_READY_FINISH;
    return CERTC_OK;
  }

  return CERTC_ERR_STATE;
}

static int32_t certc_client_finish_to_connected(certc_tls13_conn_t *c) {
  if (c->role != CERTC_ROLE_CLIENT) {
    return CERTC_ERR_STATE;
  }
  if (c->state != CERTC_ST_C_READY_FINISH) {
    return CERTC_ERR_STATE;
  }
  certc_conn_zeroize_hs(c);
  c->state = CERTC_ST_CONNECTED;
  return CERTC_OK;
}

static int32_t certc_server_step_client_msg(certc_tls13_conn_t *c,
                                            uint8_t msg_type,
                                            uint32_t cv_ok,
                                            uint32_t fin_ok) {
  if (c->role != CERTC_ROLE_SERVER) {
    return CERTC_ERR_STATE;
  }
  if (c->hs_keys_active == 0U) {
    return CERTC_ERR_STATE;
  }

  if (c->state == CERTC_ST_S_WAIT_CLIENT_CERT) {
    if (msg_type != CERTC_HS_CERTIFICATE) {
      certc_conn_abort(c, CERTC_ALERT_UNEXPECTED_MESSAGE);
      return CERTC_ERR_UNEXPECTED_MSG;
    }
    c->peer_cert_received = 1U;
    c->state = CERTC_ST_S_WAIT_CLIENT_CV;
    return CERTC_OK;
  }

  if (c->state == CERTC_ST_S_WAIT_CLIENT_CV) {
    if (msg_type != CERTC_HS_CERTIFICATE_VERIFY) {
      certc_conn_abort(c, CERTC_ALERT_UNEXPECTED_MESSAGE);
      return CERTC_ERR_UNEXPECTED_MSG;
    }
    if (cv_ok == 0U) {
      certc_conn_abort(c, CERTC_ALERT_DECRYPT_ERROR);
      return CERTC_ERR_BAD_SIGNATURE;
    }
    c->peer_cv_verified = 1U;
    c->state = CERTC_ST_S_WAIT_CLIENT_FIN;
    return CERTC_OK;
  }

  if (c->state == CERTC_ST_S_WAIT_CLIENT_FIN) {
    if (msg_type != CERTC_HS_FINISHED) {
      certc_conn_abort(c, CERTC_ALERT_UNEXPECTED_MESSAGE);
      return CERTC_ERR_UNEXPECTED_MSG;
    }
    if (fin_ok == 0U) {
      certc_conn_abort(c, CERTC_ALERT_DECRYPT_ERROR);
      return CERTC_ERR_BAD_FINISHED;
    }
    c->peer_fin_verified = 1U;
    certc_conn_zeroize_hs(c);
    c->state = CERTC_ST_CONNECTED;
    return CERTC_OK;
  }

  return CERTC_ERR_STATE;
}

static int32_t certc_key_update_tx(certc_tls13_conn_t *c) {
  uint8_t next_secret[48];
  uint32_t i;

  init_zero_bytes(next_secret, 48U);
  if (c->state != CERTC_ST_CONNECTED) {
    return CERTC_ERR_STATE;
  }
  if (c->app_keys_active == 0U) {
    return CERTC_ERR_STATE;
  }
  if (c->key_updates_tx >= CERTC_MAX_KEY_UPDATES) {
    return CERTC_ERR_KEY_UPDATE_LIMIT;
  }

  certc_hkdf_expand_label(c->app_tx_secret, CERTC_LBL_TRAFFIC_UPD, 11U, next_secret, 48U);
  for (i = 0U; i < 48U; i = i + 1U) {
    c->app_tx_secret[i] = next_secret[i];
  }
  certc_hkdf_expand_label(c->app_tx_secret, CERTC_LBL_KEY, 3U, c->app_tx_key, 32U);
  certc_hkdf_expand_label(c->app_tx_secret, CERTC_LBL_IV, 2U, c->app_tx_iv, 12U);
  c->app_tx_seq = 0ULL;
  c->key_updates_tx = (uint8_t)(c->key_updates_tx + 1U);

  zero_bytes(next_secret, 48U);
  return CERTC_OK;
}

static int32_t certc_app_send_record(certc_tls13_conn_t *c,
                                     const uint8_t *pt, uint32_t pt_len,
                                     uint8_t aad_out[5],
                                     uint8_t *enc_out, uint32_t *enc_len_out) {
  if (c->state != CERTC_ST_CONNECTED) {
    return CERTC_ERR_STATE;
  }
  if (c->app_keys_active == 0U) {
    return CERTC_ERR_STATE;
  }
  return certc_tls13_record_protect(c->app_tx_key, c->app_tx_iv, &c->app_tx_seq,
                                    pt, pt_len, CERTC_CT_APPLICATION_DATA,
                                    aad_out, enc_out, enc_len_out);
}

static int32_t certc_app_recv_record(certc_tls13_conn_t *c,
                                     const uint8_t aad[5],
                                     const uint8_t *enc, uint32_t enc_len,
                                     uint8_t *pt_out, uint32_t *pt_len_out,
                                     uint8_t *ctype_out) {
  int32_t rc;
  if (c->state != CERTC_ST_CONNECTED) {
    return CERTC_ERR_STATE;
  }
  if (c->app_keys_active == 0U) {
    return CERTC_ERR_STATE;
  }
  rc = certc_tls13_record_unprotect(c->app_rx_key, c->app_rx_iv, &c->app_rx_seq,
                                    aad, enc, enc_len, pt_out, pt_len_out, ctype_out);
  if (rc != CERTC_OK) {
    certc_conn_abort(c, CERTC_ALERT_BAD_RECORD_MAC);
    return rc;
  }
  if (*ctype_out == CERTC_CT_APPLICATION_DATA) {
    return CERTC_OK;
  }
  if (*ctype_out == CERTC_CT_ALERT) {
    if (*pt_len_out != 2U) {
      certc_conn_abort(c, CERTC_ALERT_DECODE_ERROR);
      return CERTC_ERR_DECODE;
    }
    if (pt_out[0] == CERTC_ALERT_WARNING) {
      if (pt_out[1] == CERTC_ALERT_CLOSE_NOTIFY) {
        certc_conn_close(c);
        return CERTC_OK;
      }
      certc_conn_abort(c, pt_out[1]);
      return CERTC_ERR_ALERT_RECEIVED;
    }
    if (pt_out[0] == CERTC_ALERT_FATAL) {
      certc_conn_abort(c, pt_out[1]);
      return CERTC_ERR_ALERT_RECEIVED;
    }
    certc_conn_abort(c, CERTC_ALERT_DECODE_ERROR);
    return CERTC_ERR_DECODE;
  }
  certc_conn_abort(c, CERTC_ALERT_UNEXPECTED_MESSAGE);
  return CERTC_ERR_UNEXPECTED_MSG;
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
  certc_tls13_conn_t cli;
  certc_tls13_conn_t srv;
  certc_tls13_conn_t atk;
  uint8_t good_rand[32];
  uint8_t bad_rand_tls12[32];
  uint8_t bad_rand_tls11[32];
  uint8_t cv_srv_in[146];
  uint8_t cv_cli_in[146];
  uint8_t fin_key[48];
  uint8_t fin_vd[48];
  uint8_t aad[5];
  uint8_t enc[64];
  uint8_t pt_rx[48];
  uint8_t ctype = 0U;
  uint32_t enc_len = 0U;
  uint32_t pt_len = 0U;
  uint32_t digest = 2166136261U;
  uint32_t i;
  uint32_t step;

  certc_conn_init(&cli, CERTC_ROLE_CLIENT, 0U);
  certc_conn_init(&srv, CERTC_ROLE_SERVER, 1U);
  certc_conn_init(&atk, CERTC_ROLE_CLIENT, 0U);
  init_zero_bytes(good_rand, 32U);
  init_zero_bytes(bad_rand_tls12, 32U);
  init_zero_bytes(bad_rand_tls11, 32U);
  init_zero_bytes(cv_srv_in, 146U);
  init_zero_bytes(cv_cli_in, 146U);
  init_zero_bytes(fin_key, 48U);
  init_zero_bytes(fin_vd, 48U);
  init_zero_bytes(aad, 5U);
  init_zero_bytes(enc, 64U);
  init_zero_bytes(pt_rx, 48U);

  /* 1. Pure scalar helpers verified by Rocq CertifiedEvaChecker */
  if (tls13_cv_input_size_bytes(64, 33, 48) != 146) {
    return 1;
  }
  if (tls13_record_ciphertext_bytes(24, 16) != 41) {
    return 2;
  }
  if (tls13_hkdf_label_len_bytes(11, 0) != 21) {
    return 3;
  }

  /* 2. Wire validation: downgrade sentinels, HRR magic, version/cipher/group/sig_alg */
  for (i = 0U; i < 32U; i = i + 1U) {
    good_rand[i] = (uint8_t)(0xA1U + i);
    bad_rand_tls12[i] = 0xAAU;
    bad_rand_tls11[i] = 0xBBU;
  }
  for (i = 0U; i < 8U; i = i + 1U) {
    bad_rand_tls12[24U + i] = CERTC_DOWNGRADE_TLS12[i];
    bad_rand_tls11[24U + i] = CERTC_DOWNGRADE_TLS11[i];
  }
  if (certc_check_server_random(good_rand) != CERTC_OK) {
    return 4;
  }
  if (certc_check_server_random(bad_rand_tls12) != CERTC_ERR_DOWNGRADE) {
    return 5;
  }
  if (certc_check_server_random(bad_rand_tls11) != CERTC_ERR_DOWNGRADE) {
    return 6;
  }
  if (certc_check_server_random(CERTC_HRR_RANDOM) != CERTC_ERR_HRR_REJECTED) {
    return 7;
  }
  if (certc_validate_client_hello_hdr(0x0303U, 0x1302U, 0x0304U, 0x11EDU, 0x0906U) != CERTC_OK) {
    return 8;
  }
  if (certc_validate_client_hello_hdr(0x0303U, 0x1301U, 0x0304U, 0x11EDU, 0x0906U) != CERTC_ERR_UNSUPPORTED_CIPHER) {
    return 9;
  }
  if (certc_validate_client_hello_hdr(0x0303U, 0x1302U, 0x0303U, 0x11EDU, 0x0906U) != CERTC_ERR_UNSUPPORTED_VERSION) {
    return 10;
  }
  if (certc_validate_client_hello_hdr(0x0303U, 0x1302U, 0x0304U, 0x001DU, 0x0906U) != CERTC_ERR_UNSUPPORTED_GROUP) {
    return 11;
  }
  if (certc_validate_client_hello_hdr(0x0303U, 0x1302U, 0x0304U, 0x11EDU, 0x0804U) != CERTC_ERR_UNSUPPORTED_SIGALG) {
    return 12;
  }
  if (certc_validate_server_hello_hdr(good_rand, 0x0303U, 0x1302U, 0x0304U, 0x11EDU) != CERTC_OK) {
    return 13;
  }
  if (certc_validate_server_hello_hdr(bad_rand_tls12, 0x0303U, 0x1302U, 0x0304U, 0x11EDU) != CERTC_ERR_DOWNGRADE) {
    return 14;
  }
  if (certc_validate_cv_hdr(0x0906U, 4627U) != CERTC_OK) {
    return 15;
  }
  if (certc_validate_cv_hdr(0x0804U, 4627U) != CERTC_ERR_UNSUPPORTED_SIGALG) {
    return 16;
  }
  if (certc_validate_key_update_flag(0U) != CERTC_OK) {
    return 17;
  }
  if (certc_validate_key_update_flag(1U) != CERTC_OK) {
    return 18;
  }
  if (certc_validate_key_update_flag(2U) != CERTC_ERR_DECODE) {
    return 19;
  }

  /* 3. 146B server vs client CertificateVerify signing input + disjointness */
  certc_build_cv_input(1U, VEC_ACVP_CH_SH, cv_srv_in);
  certc_build_cv_input(0U, VEC_ACVP_CH_SH, cv_cli_in);
  if (ct_memeq(cv_srv_in, cv_cli_in, 146U) != 0U) {
    return 20;
  }
  if (cv_srv_in[97] != 0x00U) {
    return 21;
  }
  if (cv_srv_in[73] != 0x73U) {
    return 22;
  }
  if (cv_cli_in[73] != 0x63U) {
    return 23;
  }
  digest = fnv1a_bytes(digest, cv_srv_in, 146U);
  digest = fnv1a_bytes(digest, cv_cli_in, 146U);

  /* 4. Upstream NIST ACVP SHA-384 Finished key & verify_data check */
  if (certc_hkdf_expand_label(VEC_ACVP_S_HS, CERTC_LBL_FINISHED, 8U, fin_key, 48U) != CERTC_OK) {
    return 24;
  }
  if (ct_memeq(fin_key, VEC_ACVP_EXP_S_FIN_KEY, 48U) != 1U) {
    return 25;
  }
  certc_compute_finished(VEC_ACVP_S_HS, VEC_ACVP_CH_SH, fin_vd);
  if (ct_memeq(fin_vd, VEC_ACVP_EXP_S_VD, 48U) != 1U) {
    return 26;
  }
  digest = fnv1a_bytes(digest, fin_key, 48U);
  digest = fnv1a_bytes(digest, fin_vd, 48U);

  /* 5. Strict monotonic FSM transitions (mTLS + anti-skip + secret scrubbing) */
  cli.ephem_active = 1U;
  cli.ephem_secret[0] = 0x5AU;
  certc_conn_zeroize_ephem(&cli);
  if (cli.ephem_active != 0U) {
    return 27;
  }
  if (check_all_zero(cli.ephem_secret, 48U) != 1U) {
    return 28;
  }

  cli.hs_keys_active = 1U;
  cli.hs_secret[0] = 0x77U;
  cli.state = CERTC_ST_C_WAIT_EE;

  /* App send before CONNECTED must fail closed */
  if (certc_app_send_record(&cli, VEC_SA02_C2S_PT, 24U, aad, enc, &enc_len) != CERTC_ERR_STATE) {
    return 29;
  }

  /* Client mTLS flight: EE -> CR -> Cert -> CV -> Fin -> READY_FINISH -> CONNECTED */
  if (certc_client_step_hs_msg(&cli, CERTC_HS_ENCRYPTED_EXTENSIONS, 0U, 0U) != CERTC_OK) {
    return 30;
  }
  if (certc_client_step_hs_msg(&cli, CERTC_HS_CERTIFICATE_REQUEST, 0U, 0U) != CERTC_OK) {
    return 31;
  }
  if (certc_client_step_hs_msg(&cli, CERTC_HS_CERTIFICATE, 0U, 0U) != CERTC_OK) {
    return 32;
  }
  if (certc_client_step_hs_msg(&cli, CERTC_HS_CERTIFICATE_VERIFY, 1U, 0U) != CERTC_OK) {
    return 33;
  }
  if (certc_client_step_hs_msg(&cli, CERTC_HS_FINISHED, 0U, 1U) != CERTC_OK) {
    return 34;
  }
  if (certc_client_finish_to_connected(&cli) != CERTC_OK) {
    return 35;
  }
  if (cli.state != CERTC_ST_CONNECTED) {
    return 36;
  }
  if (cli.hs_keys_active != 0U) {
    return 37;
  }
  if (check_all_zero(cli.hs_secret, 48U) != 1U) {
    return 38;
  }

  /* Anti-skip attack: client in C_WAIT_CV rejects early Finished and zeroes secrets */
  atk.hs_keys_active = 1U;
  atk.hs_secret[0] = 0x99U;
  atk.state = CERTC_ST_C_WAIT_CV;
  if (certc_client_step_hs_msg(&atk, CERTC_HS_FINISHED, 0U, 1U) != CERTC_ERR_UNEXPECTED_MSG) {
    return 39;
  }
  if (atk.state != CERTC_ST_ERROR) {
    return 40;
  }
  if (check_all_zero(atk.hs_secret, 48U) != 1U) {
    return 41;
  }

  /* mTLS server flight: S_WAIT_CLIENT_CERT -> S_WAIT_CLIENT_CV -> S_WAIT_CLIENT_FIN -> CONNECTED */
  srv.hs_keys_active = 1U;
  srv.hs_secret[0] = 0x88U;
  srv.app_keys_active = 1U;
  srv.state = CERTC_ST_S_WAIT_CLIENT_CERT;
  if (certc_server_step_client_msg(&srv, CERTC_HS_CERTIFICATE, 0U, 0U) != CERTC_OK) {
    return 42;
  }
  if (certc_server_step_client_msg(&srv, CERTC_HS_CERTIFICATE_VERIFY, 1U, 0U) != CERTC_OK) {
    return 43;
  }
  if (certc_server_step_client_msg(&srv, CERTC_HS_FINISHED, 0U, 1U) != CERTC_OK) {
    return 44;
  }
  if (srv.state != CERTC_ST_CONNECTED) {
    return 45;
  }
  if (check_all_zero(srv.hs_secret, 48U) != 1U) {
    return 46;
  }

  /* 6. AES-256-GCM record protection matching manifest sa_02 c2s_msg0 + forged tag abort */
  for (i = 0U; i < 32U; i = i + 1U) {
    cli.app_tx_key[i] = VEC_SA01_C_APP_KEY[i];
    srv.app_rx_key[i] = VEC_SA01_C_APP_KEY[i];
  }
  for (i = 0U; i < 12U; i = i + 1U) {
    cli.app_tx_iv[i] = VEC_SA01_C_APP_IV[i];
    srv.app_rx_iv[i] = VEC_SA01_C_APP_IV[i];
  }
  cli.app_tx_seq = 0ULL;
  srv.app_rx_seq = 0ULL;

  if (certc_app_send_record(&cli, VEC_SA02_C2S_PT, 24U, aad, enc, &enc_len) != CERTC_OK) {
    return 47;
  }
  if (enc_len != 41U) {
    return 48;
  }
  if (ct_memeq(aad, VEC_SA02_C2S_AAD, 5U) != 1U) {
    return 49;
  }
  if (ct_memeq(enc, VEC_SA02_C2S_ENC, 41U) != 1U) {
    return 50;
  }
  digest = fnv1a_bytes(digest, aad, 5U);
  digest = fnv1a_bytes(digest, enc, 41U);

  if (certc_app_recv_record(&srv, aad, enc, 41U, pt_rx, &pt_len, &ctype) != CERTC_OK) {
    return 51;
  }
  if (pt_len != 24U) {
    return 52;
  }
  if (ctype != CERTC_CT_APPLICATION_DATA) {
    return 53;
  }
  if (ct_memeq(pt_rx, VEC_SA02_C2S_PT, 24U) != 1U) {
    return 54;
  }

  /* Forged tag fails closed, zeroes plaintext, aborts connection, scrubs keys */
  enc[40] = (uint8_t)(enc[40] ^ 0x01U);
  if (certc_app_recv_record(&srv, aad, enc, 41U, pt_rx, &pt_len, &ctype) != CERTC_ERR_BAD_RECORD_MAC) {
    return 55;
  }
  if (srv.state != CERTC_ST_ERROR) {
    return 56;
  }
  if (check_all_zero(srv.app_rx_key, 32U) != 1U) {
    return 57;
  }

  /* 7. KeyUpdate "traffic upd" 3-step ratchet vector + seq=0 reset */
  for (i = 0U; i < 48U; i = i + 1U) {
    cli.app_tx_secret[i] = VEC_KU3_INIT[i];
  }
  cli.key_updates_tx = 0U;
  cli.app_tx_seq = 5ULL;
  if (certc_key_update_tx(&cli) != CERTC_OK) {
    return 58;
  }
  if (cli.app_tx_seq != 0ULL) {
    return 59;
  }
  if (ct_memeq(cli.app_tx_secret, VEC_KU3_GEN1_SECRET, 48U) != 1U) {
    return 60;
  }
  if (ct_memeq(cli.app_tx_key, VEC_KU3_GEN1_KEY, 32U) != 1U) {
    return 61;
  }
  if (ct_memeq(cli.app_tx_iv, VEC_KU3_GEN1_IV, 12U) != 1U) {
    return 62;
  }
  if (certc_key_update_tx(&cli) != CERTC_OK) {
    return 63;
  }
  if (certc_key_update_tx(&cli) != CERTC_OK) {
    return 64;
  }
  if (ct_memeq(cli.app_tx_secret, VEC_KU3_GEN3_SECRET, 48U) != 1U) {
    return 65;
  }
  digest = fnv1a_bytes(digest, cli.app_tx_secret, 48U);
  digest = fnv1a_bytes(digest, cli.app_tx_key, 32U);
  digest = fnv1a_bytes(digest, cli.app_tx_iv, 12U);

  /* 8. KeyUpdate 16-cap exhaustion matching manifest fku_05 */
  for (i = 0U; i < 48U; i = i + 1U) {
    cli.app_tx_secret[i] = VEC_KU16_INIT[i];
  }
  cli.key_updates_tx = 0U;
  for (step = 0U; step < CERTC_MAX_KEY_UPDATES; step = step + 1U) {
    if (certc_key_update_tx(&cli) != CERTC_OK) {
      return 66;
    }
  }
  if (cli.key_updates_tx != CERTC_MAX_KEY_UPDATES) {
    return 67;
  }
  if (ct_memeq(cli.app_tx_secret, VEC_KU16_GEN16_SECRET, 48U) != 1U) {
    return 68;
  }
  if (certc_key_update_tx(&cli) != CERTC_ERR_KEY_UPDATE_LIMIT) {
    return 69;
  }
  digest = fnv1a_bytes(digest, cli.app_tx_secret, 48U);

  /* 9. Clean close scrubs all secrets and rejects subsequent app_send */
  certc_conn_close(&cli);
  if (cli.state != CERTC_ST_CLOSED) {
    return 70;
  }
  if (check_all_zero(cli.app_tx_secret, 48U) != 1U) {
    return 71;
  }
  if (certc_app_send_record(&cli, VEC_SA02_C2S_PT, 24U, aad, enc, &enc_len) != CERTC_ERR_STATE) {
    return 72;
  }

  emit_digest_line(digest);
  return 0;
}
