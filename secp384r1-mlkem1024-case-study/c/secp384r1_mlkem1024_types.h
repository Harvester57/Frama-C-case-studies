/*
 * secp384r1_mlkem1024_types.h -- Locked ISO C99 types and constants for
 * Case Study #6: RFC 10024 SecP384r1MLKEM1024 Hybrid KEM (IANA group 0x11ED)
 * wired into RFC 8446 Section 7.1 / 7.3 TLS 1.3 HKDF-SHA-384 key schedule
 * (TLS_AES_256_GCM_SHA384, cipher suite 0x1302).
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * CompCert 3.18 safe across x86_64, aarch64, and riscv64.
 */
#ifndef SECP384R1_MLKEM1024_TYPES_H
#define SECP384R1_MLKEM1024_TYPES_H

#include <stddef.h>
#include <stdint.h>

/* RFC 10024 NamedGroup and hybrid share/secret sizes */
#define SECP384R1_MLKEM1024_GROUP_ID  0x11EDU

#define P384_COORD_BYTES              48U
#define P384_SCALAR_BYTES             48U
#define P384_UNCOMPRESSED_TAG         0x04U
#define P384_UNCOMPRESSED_BYTES       97U
#define P384_ECDH_SS_BYTES            48U

#define HYBRID_CLIENT_SHARE_BYTES     1665U  /* 97 (P-384 PK) + 1568 (ML-KEM-1024 ek) */
#define HYBRID_SERVER_SHARE_BYTES     1665U  /* 97 (P-384 PK) + 1568 (ML-KEM-1024 ct) */
#define HYBRID_SS_BYTES               80U    /* 48 (ss_ecdh)  + 32   (ss_mlkem) */

/* RFC 8446 Section 7.1 / 7.3 TLS 1.3 SHA-384 key schedule constants */
#define TLS13_CIPHER_SUITE_ID         0x1302U
#define TLS13_SHA384_HASH_LEN         48U
#define TLS13_AES256_GCM_KEY_LEN      32U
#define TLS13_AES256_GCM_IV_LEN       12U
#define TLS13_LABEL_PREFIX_LEN        6U     /* "tls13 " */
#define TLS13_MAX_LABEL_LEN           249U   /* 6 + 249 = 255 */
#define TLS13_MAX_CONTEXT_LEN         255U
#define TLS13_HKDF_LABEL_MAX_BYTES    520U   /* 2 + 1 + 6 + 249 + 1 + 255 = 514 <= 520 */

/* NIST P-384 field prime p in 48-byte big-endian encoding */
#define P384_P_BE_INIT                                                         \
  {                                                                            \
    0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU,                    \
    0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU,                    \
    0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU,                    \
    0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFEU,                    \
    0xFFU, 0xFFU, 0xFFU, 0xFFU, 0x00U, 0x00U, 0x00U, 0x00U,                    \
    0x00U, 0x00U, 0x00U, 0x00U, 0xFFU, 0xFFU, 0xFFU, 0xFFU                     \
  }

/* NIST P-384 curve order n in 48-byte big-endian encoding */
#define P384_N_BE_INIT                                                         \
  {                                                                            \
    0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU,                    \
    0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU,                    \
    0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU,                    \
    0xC7U, 0x63U, 0x4DU, 0x81U, 0xF4U, 0x37U, 0x2DU, 0xDFU,                    \
    0x58U, 0x1AU, 0x0DU, 0xB2U, 0x48U, 0xB0U, 0xA7U, 0x7AU,                    \
    0xECU, 0xECU, 0x19U, 0x6AU, 0xCCU, 0xC5U, 0x29U, 0x73U                     \
  }

/* SHA-384("") golden 48-byte digest used in RFC 8446 Derive-Secret("derived", "") */
#define TLS13_SHA384_EMPTY_HASH_INIT                                           \
  {                                                                            \
    0x38U, 0xB0U, 0x60U, 0xA7U, 0x51U, 0xACU, 0x96U, 0x38U,                    \
    0x4CU, 0xD9U, 0x32U, 0x7EU, 0xB1U, 0xB1U, 0xE3U, 0x6AU,                    \
    0x21U, 0xFDU, 0xB7U, 0x11U, 0x14U, 0xBEU, 0x07U, 0x43U,                    \
    0x4CU, 0x0CU, 0xC7U, 0xBFU, 0x63U, 0xF6U, 0xE1U, 0xDAU,                    \
    0x27U, 0x4EU, 0xDEU, 0xBFU, 0xE7U, 0x6FU, 0x65U, 0xFBU,                    \
    0xD5U, 0x1AU, 0xD2U, 0xF1U, 0x48U, 0x98U, 0xB9U, 0x5BU                     \
  }

typedef struct {
  uint8_t key[TLS13_AES256_GCM_KEY_LEN];
  uint8_t iv[TLS13_AES256_GCM_IV_LEN];
} tls13_traffic_keys_t;

typedef struct {
  uint8_t early_secret[TLS13_SHA384_HASH_LEN];
  uint8_t derived_early[TLS13_SHA384_HASH_LEN];
  uint8_t handshake_secret[TLS13_SHA384_HASH_LEN];
  uint8_t client_hs_traffic_secret[TLS13_SHA384_HASH_LEN];
  uint8_t server_hs_traffic_secret[TLS13_SHA384_HASH_LEN];
  tls13_traffic_keys_t client_hs_keys;
  tls13_traffic_keys_t server_hs_keys;
} tls13_handshake_keys_t;

typedef struct {
  uint8_t derived_hs[TLS13_SHA384_HASH_LEN];
  uint8_t master_secret[TLS13_SHA384_HASH_LEN];
  uint8_t client_app_traffic_secret_0[TLS13_SHA384_HASH_LEN];
  uint8_t server_app_traffic_secret_0[TLS13_SHA384_HASH_LEN];
  tls13_traffic_keys_t client_app_keys;
  tls13_traffic_keys_t server_app_keys;
} tls13_app_keys_t;

#endif /* SECP384R1_MLKEM1024_TYPES_H */
