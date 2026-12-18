/*
 * sha3_kdf_types.h -- Locked ISO C99 types and bounded constants for
 * Case Study #3: CNSA 2.0 SHA-3 / SHAKE (FIPS 202), SHA-384 (FIPS 180-4),
 * HMAC-SHA-384 (FIPS 198-1 / RFC 2104), and HKDF-SHA-384 (RFC 5869).
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero UB.
 */
#ifndef SHA3_KDF_TYPES_H
#define SHA3_KDF_TYPES_H

#include <stddef.h>
#include <stdint.h>

/* FIPS 202 Keccak-f[1600] and Sponge parameters */
#define KECCAK_STATE_LANES   25U
#define KECCAK_STATE_BYTES   200U
#define KECCAK_ROUNDS        24U

#define SHA3_256_RATE        136U
#define SHA3_384_RATE        104U
#define SHA3_512_RATE        72U
#define SHAKE128_RATE        168U
#define SHAKE256_RATE        136U

#define SHA3_256_DIGEST_LEN  32U
#define SHA3_384_DIGEST_LEN  48U
#define SHA3_512_DIGEST_LEN  64U

#define KECCAK_DS_SHA3       0x06U
#define KECCAK_DS_SHAKE      0x1FU
#define KECCAK_PAD_END_BYTE  0x80U

/* Bounded streaming / one-shot limits for WP & Eva */
#define SHA3_MAX_MSG_LEN     65536U
#define SHAKE_MAX_OUT_LEN    65536U

/* FIPS 180-4 SHA-384 parameters */
#define SHA384_STATE_WORDS   8U
#define SHA384_BLOCK_LEN     128U
#define SHA384_DIGEST_LEN    48U
#define SHA384_ROUNDS        80U
#define SHA384_MAX_MSG_LEN   65536U

/* FIPS 198-1 HMAC-SHA-384 & RFC 5869 HKDF-SHA-384 parameters */
#define HMAC_IPAD_BYTE       0x36U
#define HMAC_OPAD_BYTE       0x5CU
#define HMAC_MAX_KEY_LEN     4096U
#define HMAC_MAX_MSG_LEN     65536U

#define HKDF_MAX_BLOCKS      255U
#define HKDF_MAX_OKM_LEN     12240U  /* 255 * SHA384_DIGEST_LEN */
#define HKDF_MAX_SALT_LEN    4096U
#define HKDF_MAX_IKM_LEN     4096U
#define HKDF_MAX_INFO_LEN    4096U

/* Bounded streaming Keccak sponge state (ML-KEM-1024 reusable) */
typedef struct {
  uint64_t lanes[KECCAK_STATE_LANES];
  uint32_t rate;       /* 72, 104, 136, or 168 (multiple of 8, <= 168) */
  uint32_t pos;        /* current byte offset in [0, rate] */
  uint8_t  ds;         /* domain separator: 0x06 (SHA-3) or 0x1F (SHAKE) */
  uint8_t  finalized;  /* 0 = absorbing, 1 = squeezing */
} keccak_state_t;

/* Bounded streaming SHA-384 state with pure C99 (len_hi, len_lo) 128-bit bit counter */
typedef struct {
  uint64_t h[SHA384_STATE_WORDS];
  uint8_t  buf[SHA384_BLOCK_LEN];
  uint32_t buf_len;    /* 0 <= buf_len < 128 */
  uint64_t len_hi;     /* upper 64 bits of total absorbed bit count */
  uint64_t len_lo;     /* lower 64 bits of total absorbed bit count */
} sha384_state_t;

#endif /* SHA3_KDF_TYPES_H */
