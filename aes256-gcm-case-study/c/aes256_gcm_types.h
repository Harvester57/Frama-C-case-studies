/* Shared ISO C99 types and protocol constants for Case Study #8:
 * FIPS 197 AES-256 + NIST SP 800-38D AES-256-GCM + RFC 8446 TLS 1.3
 * record protection (TLS_AES_256_GCM_SHA384, 0x1302).
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer-aliasing
 * casts, and zero signed right-shift undefined behavior.
 */
#ifndef AES256_GCM_TYPES_H
#define AES256_GCM_TYPES_H

#include <stddef.h>
#include <stdint.h>

/* FIPS 197 AES-256 constants */
#define AES256_KEY_BYTES                32U
#define AES256_BLOCK_BYTES              16U
#define AES256_ROUNDS                   14U
#define AES256_RK_WORDS                 60U

/* NIST SP 800-38D AES-256-GCM constants */
#define GCM_IV96_BYTES                  12U
#define GCM_TAG_BYTES                   16U
#define GCM_MAX_AAD_BYTES               16385U
#define GCM_MAX_PT_BYTES                16385U
#define GCM_MAX_IV_BYTES                1024U
#define GCM_GF128_R_HI                  0xE100000000000000ULL

/* IETF RFC 8446 Section 5.2 / 5.3 / 5.4 TLS 1.3 record protection constants */
#define TLS13_RECORD_AAD_BYTES          5U
#define TLS13_CONTENT_TYPE_APPDATA      0x17U
#define TLS13_LEGACY_VER_HI             0x03U
#define TLS13_LEGACY_VER_LO             0x03U
#define TLS13_CIPHER_AES_256_GCM_SHA384 0x1302U
#define TLS13_MAX_PLAINTEXT_BYTES       16384U
#define TLS13_MAX_INNER_PLAINTEXT_BYTES 16385U
#define TLS13_MAX_CIPHERTEXT_BYTES      16640U

/* WP-friendly value-level AES-256 column-word, block, key, and schedule structs */
typedef struct {
  uint8_t b0;
  uint8_t b1;
  uint8_t b2;
  uint8_t b3;
} aes256_word_t;

typedef struct {
  aes256_word_t c0;
  aes256_word_t c1;
  aes256_word_t c2;
  aes256_word_t c3;
} aes256_block_t;

typedef struct {
  aes256_word_t w0;
  aes256_word_t w1;
  aes256_word_t w2;
  aes256_word_t w3;
  aes256_word_t w4;
  aes256_word_t w5;
  aes256_word_t w6;
  aes256_word_t w7;
} aes256_key_t;

typedef struct {
  aes256_block_t rk[AES256_ROUNDS + 1U];
} aes256_rk_t;

/* SP 800-38D GF(2^128) field element in big-endian bit-reflected representation:
 * bit 0 (polynomial x^0) is bit 63 (MSB) of hi; bit 127 (x^127) is bit 0 of lo.
 */
typedef struct {
  uint64_t hi;
  uint64_t lo;
} gf128_t;

/* RFC 8446 Section 5.3 per-direction TLS 1.3 AEAD record context */
typedef struct {
  uint8_t key[AES256_KEY_BYTES];
  uint8_t iv[GCM_IV96_BYTES];
  uint64_t seq;
} tls13_aead_ctx_t;

#endif /* AES256_GCM_TYPES_H */
