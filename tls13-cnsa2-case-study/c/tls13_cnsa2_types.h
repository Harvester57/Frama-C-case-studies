/*
 * tls13_cnsa2_types.h -- Locked ISO C99 types, protocol constants, wire-format
 * contracts, and state-machine definitions for Case Study #11: Full TLS 1.3
 * CNSA 2.0 1-RTT Handshake + Record + KeyUpdate Protocol State Machine.
 *
 * Composes 6 verified read-only sibling cryptographic case studies:
 *   - Case Study #2: p384-case-study (NIST P-384 / secp384r1)
 *   - Case Study #3: sha3-kdf-case-study (SHA-3/SHAKE, SHA-384, HMAC/HKDF-SHA-384)
 *   - Case Study #4: mlkem1024-case-study (FIPS 203 ML-KEM-1024)
 *   - Case Study #6: secp384r1-mlkem1024-case-study (RFC 10024 0x11ED + RFC 8446 HKDF)
 *   - Case Study #8: aes256-gcm-case-study (FIPS 197 AES-256 + SP 800-38D GCM + RFC 8446 Record)
 *   - Case Study #9: mldsa87-case-study (FIPS 204 ML-DSA-87)
 *
 * Pure ISO C99:
 *   - Zero __uint128_t, zero dynamic allocation, zero pointer-aliasing casts,
 *     zero bitfields, zero signed-shift UB.
 *   - All structs are pointer-free for WP, Eva, CompCert 3.18, and fc-certc.
 *
 * ============================================================================
 * LOCKED CANONICAL WIRE FORMATS (RFC 8446 + RFC 10024 + draft-ietf-tls-mldsa
 * + Custom Raw-Key Profile inspired by RFC 7250 [not RFC 7250 wire-compliant:
 * raw 2592B ML-DSA-87 pk without DER SPKI prefix or certificate_type exts])
 * Strict CNSA 2.0 1-RTT Profile. All multi-byte integers are big-endian.
 * ============================================================================
 *
 * 0. Handshake Message Header (4 bytes, TLS13_HS_HDR_LEN):
 *      [0]     : msg_type (uint8_t, TLS13_HS_*)
 *      [1..3]  : body_len (uint24 BE)
 *
 * 1. ClientHello (4B hdr + 1741B body = 1745B, TLS13_CH_MSG_LEN):
 *      Body offsets:
 *      [0..1]     : legacy_version = 0x0303 (TLS13_LEGACY_VERSION)
 *      [2..33]    : random (32B client_random)
 *      [34]       : legacy_session_id length = 0x00 (empty)
 *      [35..38]   : cipher_suites = { 0x00, 0x02, 0x13, 0x02 } (TLS_AES_256_GCM_SHA384)
 *      [39..40]   : legacy_compression_methods = { 0x01, 0x00 }
 *      [41..42]   : extensions_length = 0x06A2 (1698 = 7 + 8 + 8 + 1675)
 *      [43..49]   : ext supported_versions (0x002B): len=0x0003, list_len=0x02, ver=0x0304 (7B)
 *      [50..57]   : ext supported_groups (0x000A): len=0x0004, list_len=0x0002, grp=0x11ED (8B)
 *      [58..65]   : ext signature_algorithms (0x000D): len=0x0004, list_len=0x0002, alg=0x0906 (8B)
 *      [66..1740] : ext key_share (0x0033): len=0x0687 (1671), client_shares_len=0x0685 (1669),
 *                   group=0x11ED, key_exchange_len=0x0681 (1665), client_share[1665] (1675B)
 *
 * 2. ServerHello (4B hdr + 1719B body = 1723B, TLS13_SH_MSG_LEN):
 *      Body offsets:
 *      [0..1]     : legacy_version = 0x0303 (TLS13_LEGACY_VERSION)
 *      [2..33]    : random (32B server_random; MUST NOT be HRR magic or end in DOWNGRD\x00/\x01)
 *      [34]       : legacy_session_id_echo length = 0x00 (empty)
 *      [35..36]   : cipher_suite = 0x1302 (TLS13_CNSA2_CIPHER_SUITE)
 *      [37]       : legacy_compression_method = 0x00
 *      [38..39]   : extensions_length = 0x068F (1679 = 6 + 1673)
 *      [40..45]   : ext supported_versions (0x002B): len=0x0002, selected_ver=0x0304 (6B)
 *      [46..1718] : ext key_share (0x0033): len=0x0685 (1669), group=0x11ED,
 *                   key_exchange_len=0x0681 (1665), server_share[1665] (1673B)
 *
 * 3. EncryptedExtensions (4B hdr + 2B body = 6B, TLS13_EE_MSG_LEN):
 *      Body: extensions_length = 0x0000
 *
 * 4. CertificateRequest (4B hdr + 11B body = 15B, TLS13_CR_MSG_LEN):
 *      Body:
 *      [0]        : certificate_request_context length = 0x00 (empty)
 *      [1..2]     : extensions_length = 0x0008 (8B)
 *      [3..10]    : ext signature_algorithms (0x000D): len=0x0004, list_len=0x0002, alg=0x0906
 *
 * 5. Certificate (Custom Raw-Key Profile inspired by RFC 7250; not RFC 7250
 *    wire-compliant; 4B hdr + 2601B body = 2605B, TLS13_CERT_MSG_LEN):
 *      Body:
 *      [0]        : certificate_request_context length = 0x00 (empty)
 *      [1..3]     : certificate_list length = 0x000A25 (2597 = 3 + 2592 + 2)
 *      [4..6]     : cert_data length = 0x000A20 (2592 = MLDSA_PK_BYTES)
 *      [7..2598]  : cert_data = raw ML-DSA-87 public key pk[2592]
 *      [2599..2600]: entry extensions_length = 0x0000
 *
 * 6. CertificateVerify (4B hdr + 4631B body = 4635B, TLS13_CV_MSG_LEN):
 *      Body:
 *      [0..1]     : algorithm = 0x0906 (TLS13_SIG_ALG_MLDSA87)
 *      [2..3]     : signature_length = 0x1213 (4627 = MLDSA_SIG_BYTES)
 *      [4..4630]  : signature = raw pure ML-DSA-87 signature (empty ctx)
 *      Signing input (146B, TLS13_CV_INPUT_LEN):
 *      [0..63]    : 64 bytes of 0x20 (ASCII space)
 *      [64..96]   : 33B ASCII context ("TLS 1.3, server CertificateVerify" or
 *                   "TLS 1.3, client CertificateVerify")
 *      [97]       : 0x00 separator
 *      [98..145]  : 48B SHA-384 transcript hash
 *
 * 7. Finished (4B hdr + 48B body = 52B, TLS13_FINISHED_MSG_LEN):
 *      Body: verify_data[48] = HMAC-SHA-384(HKDF-Expand-Label(base_key, "finished", "", 48), th)
 *
 * 8. KeyUpdate (4B hdr + 1B body = 5B, TLS13_KEY_UPDATE_MSG_LEN):
 *      Body: request_update in { 0 (update_not_requested), 1 (update_requested) }
 *      Ratchet: next_secret = HKDF-Expand-Label(secret, "traffic upd", "", 48), seq = 0.
 *
 * 9. Alert (2B, TLS13_ALERT_LEN):
 *      [0]        : level (1 = warning, 2 = fatal)
 *      [1]        : description (TLS13_ALERT_*)
 */
#ifndef TLS13_CNSA2_TYPES_H
#define TLS13_CNSA2_TYPES_H

#include <stddef.h>
#include <stdint.h>

#include "tls13_hkdf_sha384_spec.h"
#include "tls13_record_aead_spec.h"
#include "mldsa87_sign_spec.h"

/* ============================================================================
 * Protocol Versions & CNSA 2.0 Algorithm Code Points
 * ============================================================================ */
#define TLS13_LEGACY_VERSION            0x0303U
#define TLS13_VERSION                   0x0304U
#define TLS13_CNSA2_CIPHER_SUITE        0x1302U /* Matches TLS13_CIPHER_SUITE_ID */
#define TLS13_CNSA2_GROUP_ID            0x11EDU /* Matches SECP384R1_MLKEM1024_GROUP_ID */
#define TLS13_SIG_ALG_MLDSA87           0x0906U /* draft-ietf-tls-mldsa ML-DSA-87 */

/* ============================================================================
 * Record Content Types (RFC 8446 Section 5.1)
 * ============================================================================ */
#define TLS13_CT_ALERT                  0x15U
#define TLS13_CT_HANDSHAKE              0x16U
#define TLS13_CT_APPLICATION_DATA       0x17U

/* ============================================================================
 * Alert Levels & Descriptions (RFC 8446 Section 6)
 * ============================================================================ */
#define TLS13_ALERT_WARNING             1U
#define TLS13_ALERT_FATAL               2U
#define TLS13_ALERT_CLOSE_NOTIFY        0U
#define TLS13_ALERT_UNEXPECTED_MESSAGE  10U
#define TLS13_ALERT_BAD_RECORD_MAC      20U
#define TLS13_ALERT_RECORD_OVERFLOW     22U
#define TLS13_ALERT_ILLEGAL_PARAMETER   47U
#define TLS13_ALERT_DECODE_ERROR        50U
#define TLS13_ALERT_DECRYPT_ERROR       51U
#define TLS13_ALERT_PROTOCOL_VERSION    70U

/* ============================================================================
 * Handshake Message Types (RFC 8446 Section 4)
 * ============================================================================ */
#define TLS13_HS_CLIENT_HELLO           1U
#define TLS13_HS_SERVER_HELLO           2U
#define TLS13_HS_ENCRYPTED_EXTENSIONS   8U
#define TLS13_HS_CERTIFICATE            11U
#define TLS13_HS_CERTIFICATE_REQUEST    13U
#define TLS13_HS_CERTIFICATE_VERIFY     15U
#define TLS13_HS_FINISHED               20U
#define TLS13_HS_KEY_UPDATE             24U

/* ============================================================================
 * TLS 1.3 Extension Types (RFC 8446 Section 4.2)
 * ============================================================================ */
#define TLS13_EXT_SUPPORTED_GROUPS      0x000AU
#define TLS13_EXT_SIGNATURE_ALGORITHMS  0x000DU
#define TLS13_EXT_SUPPORTED_VERSIONS    0x002BU
#define TLS13_EXT_KEY_SHARE             0x0033U

/* ============================================================================
 * Fixed Canonical Wire Sizes (Strict CNSA 2.0 1-RTT + Custom Raw-Key Profile)
 * ============================================================================ */
#define TLS13_HS_HDR_LEN                4U
#define TLS13_RANDOM_LEN                32U
#define TLS13_DOWNGRADE_SENTINEL_LEN    8U
#define TLS13_CV_PAD_LEN                64U
#define TLS13_CV_CONTEXT_LEN            33U
#define TLS13_CV_INPUT_LEN              146U   /* 64 + 33 + 1 + 48 */
#define TLS13_FINISHED_LEN              48U
#define TLS13_FINISHED_MSG_LEN          52U
#define TLS13_CH_BODY_LEN               1741U
#define TLS13_CH_MSG_LEN                1745U
#define TLS13_SH_BODY_LEN               1719U
#define TLS13_SH_MSG_LEN                1723U
#define TLS13_EE_BODY_LEN               2U
#define TLS13_EE_MSG_LEN                6U
#define TLS13_CR_BODY_LEN               11U
#define TLS13_CR_MSG_LEN                15U
#define TLS13_CERT_BODY_LEN             2601U
#define TLS13_CERT_MSG_LEN              2605U
#define TLS13_CV_BODY_LEN               4631U
#define TLS13_CV_MSG_LEN                4635U
#define TLS13_KEY_UPDATE_BODY_LEN       1U
#define TLS13_KEY_UPDATE_MSG_LEN        5U
#define TLS13_KEY_UPDATE_NOT_REQUESTED  0U
#define TLS13_KEY_UPDATE_REQUESTED      1U
#define TLS13_MAX_KEY_UPDATES           16U
#define TLS13_ALERT_LEN                 2U
#define TLS13_MAX_HS_RECORD_LEN         4656U  /* CV 4635 + 1 CT + 16 GCM tag = 4652 <= 4656 */
#define TLS13_MAX_APP_PAYLOAD_LEN       4096U  /* <= TLS13_MAX_PLAINTEXT_BYTES (16384) */
#define TLS13_MAX_APP_SEQ               16777216ULL /* 2^24 per-key AEAD record cap (RFC 8446 Sec 5.5) */

/* ============================================================================
 * RFC 8446 Section 4.1.3 Downgrade Sentinels, HRR Magic, and CV Context Strings
 * ============================================================================ */

/* TLS 1.2 downgrade sentinel: "DOWNGRD\x01" */
#define TLS13_DOWNGRADE_TLS12_INIT                                             \
  { 0x44U, 0x4FU, 0x57U, 0x4EU, 0x47U, 0x52U, 0x44U, 0x01U }

/* TLS 1.1 or below downgrade sentinel: "DOWNGRD\x00" */
#define TLS13_DOWNGRADE_TLS11_INIT                                             \
  { 0x44U, 0x4FU, 0x57U, 0x4EU, 0x47U, 0x52U, 0x44U, 0x00U }

/* SHA-256("HelloRetryRequest") magic 32-byte ServerHello.random */
#define TLS13_HRR_RANDOM_INIT                                                  \
  {                                                                            \
    0xCFU, 0x21U, 0xADU, 0x74U, 0xE5U, 0x9AU, 0x61U, 0x11U,                    \
    0xBEU, 0x1DU, 0x8CU, 0x02U, 0x1EU, 0x65U, 0xB8U, 0x91U,                    \
    0xC2U, 0xA2U, 0x11U, 0x16U, 0x7AU, 0xBBU, 0x8CU, 0x5EU,                    \
    0x07U, 0x9EU, 0x09U, 0xE2U, 0xC8U, 0xA8U, 0x33U, 0x9CU                     \
  }

/* "TLS 1.3, server CertificateVerify" (33 ASCII bytes) */
#define TLS13_CV_SERVER_CONTEXT_INIT                                           \
  {                                                                            \
    0x54U, 0x4CU, 0x53U, 0x20U, 0x31U, 0x2EU, 0x33U, 0x2CU,                    \
    0x20U, 0x73U, 0x65U, 0x72U, 0x76U, 0x65U, 0x72U, 0x20U,                    \
    0x43U, 0x65U, 0x72U, 0x74U, 0x69U, 0x66U, 0x69U, 0x63U,                    \
    0x61U, 0x74U, 0x65U, 0x56U, 0x65U, 0x72U, 0x69U, 0x66U,                    \
    0x79U                                                                      \
  }

/* "TLS 1.3, client CertificateVerify" (33 ASCII bytes) */
#define TLS13_CV_CLIENT_CONTEXT_INIT                                           \
  {                                                                            \
    0x54U, 0x4CU, 0x53U, 0x20U, 0x31U, 0x2EU, 0x33U, 0x2CU,                    \
    0x20U, 0x63U, 0x6CU, 0x69U, 0x65U, 0x6EU, 0x74U, 0x20U,                    \
    0x43U, 0x65U, 0x72U, 0x74U, 0x69U, 0x66U, 0x69U, 0x63U,                    \
    0x61U, 0x74U, 0x65U, 0x56U, 0x65U, 0x72U, 0x69U, 0x66U,                    \
    0x79U                                                                      \
  }

/* ============================================================================
 * Endpoint Roles & Strict Monotonic FSM States
 * ============================================================================ */
#define TLS13_ROLE_CLIENT               0U
#define TLS13_ROLE_SERVER               1U

typedef uint8_t tls13_state_t;

#define TLS13_ST_INIT                   0U
#define TLS13_ST_C_WAIT_SH              1U
#define TLS13_ST_C_WAIT_EE              2U
#define TLS13_ST_C_WAIT_CR_OR_CERT      3U
#define TLS13_ST_C_WAIT_CERT            4U
#define TLS13_ST_C_WAIT_CV              5U
#define TLS13_ST_C_WAIT_FIN             6U
#define TLS13_ST_C_READY_FINISH         7U

#define TLS13_ST_S_WAIT_CH              10U
#define TLS13_ST_S_WAIT_CLIENT_CERT     11U
#define TLS13_ST_S_WAIT_CLIENT_CV       12U
#define TLS13_ST_S_WAIT_CLIENT_FIN      13U

#define TLS13_ST_CONNECTED              20U
#define TLS13_ST_CLOSED                 21U
#define TLS13_ST_ERROR                  22U

/* ============================================================================
 * Return / Error Codes (TLS13_OK = 0, negative error codes)
 * ============================================================================ */
#define TLS13_OK                        0
#define TLS13_ERR_INVALID_ARG           (-1)
#define TLS13_ERR_STATE                 (-2)
#define TLS13_ERR_DECODE                (-3)
#define TLS13_ERR_UNSUPPORTED_VERSION   (-4)
#define TLS13_ERR_UNSUPPORTED_CIPHER    (-5)
#define TLS13_ERR_UNSUPPORTED_GROUP     (-6)
#define TLS13_ERR_UNSUPPORTED_SIGALG    (-7)
#define TLS13_ERR_DOWNGRADE             (-8)
#define TLS13_ERR_HRR_REJECTED          (-9)
#define TLS13_ERR_CRYPTO                (-10)
#define TLS13_ERR_BAD_SIGNATURE         (-11)
#define TLS13_ERR_BAD_FINISHED          (-12)
#define TLS13_ERR_BAD_RECORD_MAC        (-13)
#define TLS13_ERR_KEY_UPDATE_LIMIT      (-14)
#define TLS13_ERR_PEER_PK_MISMATCH      (-15)
#define TLS13_ERR_ALERT_RECEIVED        (-16)
#define TLS13_ERR_UNEXPECTED_MSG        (-17)

/* ============================================================================
 * Pointer-Free, Bitfield-Free ISO C99 Connection State Struct
 * ============================================================================ */
typedef struct {
  uint8_t          role;
  tls13_state_t    state;
  uint8_t          require_client_auth;
  uint8_t          cert_requested;
  uint8_t          peer_cert_received;
  uint8_t          peer_cv_verified;
  uint8_t          peer_fin_verified;
  uint8_t          hs_keys_active;
  uint8_t          app_keys_active;
  uint8_t          ephem_active;
  uint8_t          key_updates_tx;
  uint8_t          key_updates_rx;
  uint8_t          last_alert;
  uint8_t          peer_pk_pinned;
  uint8_t          pending_key_update_tx;
  sha384_state_t   transcript;
  uint8_t          client_random[TLS13_RANDOM_LEN];
  uint8_t          server_random[TLS13_RANDOM_LEN];
  uint8_t          expected_peer_pk[MLDSA_PK_BYTES];
  uint8_t          peer_pk[MLDSA_PK_BYTES];
  uint8_t          ephem_ec_sk[P384_SCALAR_BYTES];
  uint8_t          ephem_mlkem_dk[MLKEM_DK_BYTES];
  uint8_t          handshake_secret[TLS13_SHA384_HASH_LEN];
  uint8_t          client_hs_traffic_secret[TLS13_SHA384_HASH_LEN];
  uint8_t          server_hs_traffic_secret[TLS13_SHA384_HASH_LEN];
  tls13_aead_ctx_t hs_tx_aead;
  tls13_aead_ctx_t hs_rx_aead;
  uint8_t          master_secret[TLS13_SHA384_HASH_LEN];
  uint8_t          client_app_traffic_secret[TLS13_SHA384_HASH_LEN];
  uint8_t          server_app_traffic_secret[TLS13_SHA384_HASH_LEN];
  tls13_aead_ctx_t app_tx_aead;
  tls13_aead_ctx_t app_rx_aead;
  uint8_t          sf_transcript_hash[TLS13_SHA384_HASH_LEN];
} tls13_conn_t;

#endif /* TLS13_CNSA2_TYPES_H */
