#define _POSIX_C_SOURCE 200809L

/*
 * diff_fuzz_sym_hash.c -- Self-contained ISO C99 differential fuzzer comparing
 * unmodified verified C99 cryptographic implementations against OpenSSL 3.5.7
 * (loaded dynamically from /usr/lib/x86_64-linux-gnu/libcrypto.so.3 via dlopen):
 *   1. AES-256-GCM   (aes256-gcm-case-study)
 *   2. AES-128/256-ECB (aes128-case-study & aes256-gcm-case-study)
 *   3. SHA3-256/384/512 & SHAKE-128/256 one-shot + streaming (sha3-kdf-case-study)
 *   4. SHA-384 one-shot + streaming (sha3-kdf-case-study)
 *   5. HMAC-SHA-384 (sha3-kdf-case-study)
 *   6. HKDF-SHA-384 extract / expand / full + negative bounds (sha3-kdf-case-study)
 *
 * Pure ISO C99 (-std=c99 -Wall -Wextra -Werror) and CompCert-compatible
 * (ccomp -fstruct-passing -O2 ... -ldl).
 */

#include <dlfcn.h>
#include <errno.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "aes128.h"
#include "aes256_block_spec.h"
#include "aes256_gcm_spec.h"
#include "hmac_hkdf_spec.h"
#include "sha384_spec.h"
#include "sha3_keccak_spec.h"

/* ============================================================================
 * Constants & Limits
 * ============================================================================ */

#define LIBCRYPTO_PATH "/usr/lib/x86_64-linux-gnu/libcrypto.so.3"
#define DEFAULT_SEED   0x5a3c9e71b2d4f019ULL

#define BASE_ITERS_AES256_GCM 25000ULL
#define BASE_ITERS_AES_ECB    50000ULL
#define BASE_ITERS_SHA3_SHAKE 50000ULL
#define BASE_ITERS_SHA384     25000ULL
#define BASE_ITERS_HMAC       25000ULL
#define BASE_ITERS_HKDF       25000ULL

#define OSSL_EVP_CTRL_AEAD_SET_IVLEN 0x9
#define OSSL_EVP_CTRL_AEAD_GET_TAG   0x10
#define OSSL_EVP_CTRL_AEAD_SET_TAG   0x11
#define OSSL_GCM_MAX_IV_BYTES        128U

#define MAX_RECORDED_FAILURES 64U
#define FAILURE_MSG_CAP       320U
#define NUM_TARGETS           6U

/* ============================================================================
 * OpenSSL 3.5.7 Dynamic ABI Definitions (x86_64 SysV, sizeof(OSSL_PARAM)==40)
 * ============================================================================ */

typedef struct {
  const char *key;
  unsigned int data_type;
  void *data;
  size_t data_size;
  size_t return_size;
} ossl_param_t;

typedef const char *(*ossl_version_fn)(int);
typedef ossl_param_t (*ossl_param_utf8_fn)(const char *, char *, size_t);
typedef ossl_param_t (*ossl_param_octet_fn)(const char *, void *, size_t);
typedef ossl_param_t (*ossl_param_int_fn)(const char *, int *);
typedef ossl_param_t (*ossl_param_end_fn)(void);

typedef void *(*ossl_cipher_fetch_fn)(void *, const char *, const char *);
typedef void (*ossl_cipher_free_fn)(void *);
typedef void *(*ossl_cipher_ctx_new_fn)(void);
typedef void (*ossl_cipher_ctx_free_fn)(void *);
typedef int (*ossl_cipher_ctx_reset_fn)(void *);
typedef int (*ossl_cipher_ctx_ctrl_fn)(void *, int, int, void *);
typedef int (*ossl_cipher_ctx_set_padding_fn)(void *, int);
typedef int (*ossl_encrypt_init_ex_fn)(void *, const void *, void *,
                                       const unsigned char *, const unsigned char *);
typedef int (*ossl_encrypt_update_fn)(void *, unsigned char *, int *,
                                      const unsigned char *, int);
typedef int (*ossl_encrypt_final_ex_fn)(void *, unsigned char *, int *);
typedef int (*ossl_decrypt_init_ex_fn)(void *, const void *, void *,
                                       const unsigned char *, const unsigned char *);
typedef int (*ossl_decrypt_update_fn)(void *, unsigned char *, int *,
                                      const unsigned char *, int);
typedef int (*ossl_decrypt_final_ex_fn)(void *, unsigned char *, int *);

typedef void *(*ossl_md_fetch_fn)(void *, const char *, const char *);
typedef void (*ossl_md_free_fn)(void *);
typedef void *(*ossl_md_ctx_new_fn)(void);
typedef void (*ossl_md_ctx_free_fn)(void *);
typedef int (*ossl_digest_init_ex_fn)(void *, const void *, void *);
typedef int (*ossl_digest_update_fn)(void *, const void *, size_t);
typedef int (*ossl_digest_final_ex_fn)(void *, unsigned char *, unsigned int *);
typedef int (*ossl_digest_final_xof_fn)(void *, unsigned char *, size_t);

typedef void *(*ossl_mac_fetch_fn)(void *, const char *, const char *);
typedef void (*ossl_mac_free_fn)(void *);
typedef void *(*ossl_mac_ctx_new_fn)(void *);
typedef void (*ossl_mac_ctx_free_fn)(void *);
typedef int (*ossl_mac_init_fn)(void *, const unsigned char *, size_t,
                                const ossl_param_t *);
typedef int (*ossl_mac_update_fn)(void *, const unsigned char *, size_t);
typedef int (*ossl_mac_final_fn)(void *, unsigned char *, size_t *, size_t);

typedef void *(*ossl_kdf_fetch_fn)(void *, const char *, const char *);
typedef void (*ossl_kdf_free_fn)(void *);
typedef void *(*ossl_kdf_ctx_new_fn)(void *);
typedef void (*ossl_kdf_ctx_free_fn)(void *);
typedef void (*ossl_kdf_ctx_reset_fn)(void *);
typedef int (*ossl_kdf_derive_fn)(void *, unsigned char *, size_t,
                                  const ossl_param_t *);

typedef void (*ossl_err_clear_fn)(void);

typedef struct {
  void *handle;
  ossl_version_fn OpenSSL_version;
  ossl_param_utf8_fn OSSL_PARAM_construct_utf8_string;
  ossl_param_octet_fn OSSL_PARAM_construct_octet_string;
  ossl_param_int_fn OSSL_PARAM_construct_int;
  ossl_param_end_fn OSSL_PARAM_construct_end;

  ossl_cipher_fetch_fn EVP_CIPHER_fetch;
  ossl_cipher_free_fn EVP_CIPHER_free;
  ossl_cipher_ctx_new_fn EVP_CIPHER_CTX_new;
  ossl_cipher_ctx_free_fn EVP_CIPHER_CTX_free;
  ossl_cipher_ctx_reset_fn EVP_CIPHER_CTX_reset;
  ossl_cipher_ctx_ctrl_fn EVP_CIPHER_CTX_ctrl;
  ossl_cipher_ctx_set_padding_fn EVP_CIPHER_CTX_set_padding;
  ossl_encrypt_init_ex_fn EVP_EncryptInit_ex;
  ossl_encrypt_update_fn EVP_EncryptUpdate;
  ossl_encrypt_final_ex_fn EVP_EncryptFinal_ex;
  ossl_decrypt_init_ex_fn EVP_DecryptInit_ex;
  ossl_decrypt_update_fn EVP_DecryptUpdate;
  ossl_decrypt_final_ex_fn EVP_DecryptFinal_ex;

  ossl_md_fetch_fn EVP_MD_fetch;
  ossl_md_free_fn EVP_MD_free;
  ossl_md_ctx_new_fn EVP_MD_CTX_new;
  ossl_md_ctx_free_fn EVP_MD_CTX_free;
  ossl_digest_init_ex_fn EVP_DigestInit_ex;
  ossl_digest_update_fn EVP_DigestUpdate;
  ossl_digest_final_ex_fn EVP_DigestFinal_ex;
  ossl_digest_final_xof_fn EVP_DigestFinalXOF;

  ossl_mac_fetch_fn EVP_MAC_fetch;
  ossl_mac_free_fn EVP_MAC_free;
  ossl_mac_ctx_new_fn EVP_MAC_CTX_new;
  ossl_mac_ctx_free_fn EVP_MAC_CTX_free;
  ossl_mac_init_fn EVP_MAC_init;
  ossl_mac_update_fn EVP_MAC_update;
  ossl_mac_final_fn EVP_MAC_final;

  ossl_kdf_fetch_fn EVP_KDF_fetch;
  ossl_kdf_free_fn EVP_KDF_free;
  ossl_kdf_ctx_new_fn EVP_KDF_CTX_new;
  ossl_kdf_ctx_free_fn EVP_KDF_CTX_free;
  ossl_kdf_ctx_reset_fn EVP_KDF_CTX_reset;
  ossl_kdf_derive_fn EVP_KDF_derive;

  ossl_err_clear_fn ERR_clear_error;
} ossl_api_t;

static int load_sym(void *handle, const char *name, void *dst, size_t sz) {
  void *sym;
  if (sz != sizeof(void *)) {
    fprintf(stderr, "fatal: incompatible function pointer size for %s\n", name);
    return -1;
  }
  dlerror();
  sym = dlsym(handle, name);
  if (sym == NULL) {
    const char *err = dlerror();
    fprintf(stderr, "fatal: dlsym(%s) failed: %s\n", name, err ? err : "unknown");
    return -1;
  }
  memcpy(dst, &sym, sizeof(void *));
  return 0;
}

#define LOAD_OSSL_SYM(api, field) \
  do { \
    if (load_sym((api)->handle, #field, &(api)->field, sizeof((api)->field)) != 0) { \
      return -1; \
    } \
  } while (0)

static int ossl_api_load(ossl_api_t *api) {
  memset(api, 0, sizeof(*api));
  if (sizeof(ossl_param_t) != 40U) {
    fprintf(stderr, "fatal: unexpected sizeof(ossl_param_t) = %lu (expected 40)\n",
            (unsigned long)sizeof(ossl_param_t));
    return -1;
  }
  api->handle = dlopen(LIBCRYPTO_PATH, RTLD_NOW | RTLD_LOCAL);
  if (api->handle == NULL) {
    const char *err = dlerror();
    fprintf(stderr, "fatal: dlopen(%s) failed: %s\n", LIBCRYPTO_PATH,
            err ? err : "unknown");
    return -1;
  }

  LOAD_OSSL_SYM(api, OpenSSL_version);
  LOAD_OSSL_SYM(api, OSSL_PARAM_construct_utf8_string);
  LOAD_OSSL_SYM(api, OSSL_PARAM_construct_octet_string);
  LOAD_OSSL_SYM(api, OSSL_PARAM_construct_int);
  LOAD_OSSL_SYM(api, OSSL_PARAM_construct_end);

  LOAD_OSSL_SYM(api, EVP_CIPHER_fetch);
  LOAD_OSSL_SYM(api, EVP_CIPHER_free);
  LOAD_OSSL_SYM(api, EVP_CIPHER_CTX_new);
  LOAD_OSSL_SYM(api, EVP_CIPHER_CTX_free);
  LOAD_OSSL_SYM(api, EVP_CIPHER_CTX_reset);
  LOAD_OSSL_SYM(api, EVP_CIPHER_CTX_ctrl);
  LOAD_OSSL_SYM(api, EVP_CIPHER_CTX_set_padding);
  LOAD_OSSL_SYM(api, EVP_EncryptInit_ex);
  LOAD_OSSL_SYM(api, EVP_EncryptUpdate);
  LOAD_OSSL_SYM(api, EVP_EncryptFinal_ex);
  LOAD_OSSL_SYM(api, EVP_DecryptInit_ex);
  LOAD_OSSL_SYM(api, EVP_DecryptUpdate);
  LOAD_OSSL_SYM(api, EVP_DecryptFinal_ex);

  LOAD_OSSL_SYM(api, EVP_MD_fetch);
  LOAD_OSSL_SYM(api, EVP_MD_free);
  LOAD_OSSL_SYM(api, EVP_MD_CTX_new);
  LOAD_OSSL_SYM(api, EVP_MD_CTX_free);
  LOAD_OSSL_SYM(api, EVP_DigestInit_ex);
  LOAD_OSSL_SYM(api, EVP_DigestUpdate);
  LOAD_OSSL_SYM(api, EVP_DigestFinal_ex);
  LOAD_OSSL_SYM(api, EVP_DigestFinalXOF);

  LOAD_OSSL_SYM(api, EVP_MAC_fetch);
  LOAD_OSSL_SYM(api, EVP_MAC_free);
  LOAD_OSSL_SYM(api, EVP_MAC_CTX_new);
  LOAD_OSSL_SYM(api, EVP_MAC_CTX_free);
  LOAD_OSSL_SYM(api, EVP_MAC_init);
  LOAD_OSSL_SYM(api, EVP_MAC_update);
  LOAD_OSSL_SYM(api, EVP_MAC_final);

  LOAD_OSSL_SYM(api, EVP_KDF_fetch);
  LOAD_OSSL_SYM(api, EVP_KDF_free);
  LOAD_OSSL_SYM(api, EVP_KDF_CTX_new);
  LOAD_OSSL_SYM(api, EVP_KDF_CTX_free);
  LOAD_OSSL_SYM(api, EVP_KDF_CTX_reset);
  LOAD_OSSL_SYM(api, EVP_KDF_derive);

  LOAD_OSSL_SYM(api, ERR_clear_error);
  return 0;
}

/* ============================================================================
 * Deterministic xoshiro256** PRNG + SplitMix64 Seeding
 * ============================================================================ */

typedef struct {
  uint64_t s[4];
} rng_t;

static uint64_t splitmix64_next(uint64_t *state) {
  uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

static void rng_seed(rng_t *rng, uint64_t seed) {
  uint64_t st = seed;
  rng->s[0] = splitmix64_next(&st);
  rng->s[1] = splitmix64_next(&st);
  rng->s[2] = splitmix64_next(&st);
  rng->s[3] = splitmix64_next(&st);
}

static uint64_t rotl64(uint64_t x, unsigned int k) {
  return (x << k) | (x >> (64U - k));
}

static uint64_t rng_u64(rng_t *rng) {
  const uint64_t result = rotl64(rng->s[1] * 5ULL, 7U) * 9ULL;
  const uint64_t t = rng->s[1] << 17;

  rng->s[2] ^= rng->s[0];
  rng->s[3] ^= rng->s[1];
  rng->s[1] ^= rng->s[2];
  rng->s[0] ^= rng->s[3];
  rng->s[2] ^= t;
  rng->s[3] = rotl64(rng->s[3], 45U);
  return result;
}

static uint32_t rng_range(rng_t *rng, uint32_t bound) {
  if (bound <= 1U) {
    return 0U;
  }
  return (uint32_t)(rng_u64(rng) % (uint64_t)bound);
}

static void rng_bytes(rng_t *rng, uint8_t *buf, size_t len) {
  size_t i = 0U;
  while (i + 8U <= len) {
    uint64_t v = rng_u64(rng);
    buf[i + 0U] = (uint8_t)(v & 0xFFU);
    buf[i + 1U] = (uint8_t)((v >> 8) & 0xFFU);
    buf[i + 2U] = (uint8_t)((v >> 16) & 0xFFU);
    buf[i + 3U] = (uint8_t)((v >> 24) & 0xFFU);
    buf[i + 4U] = (uint8_t)((v >> 32) & 0xFFU);
    buf[i + 5U] = (uint8_t)((v >> 40) & 0xFFU);
    buf[i + 6U] = (uint8_t)((v >> 48) & 0xFFU);
    buf[i + 7U] = (uint8_t)((v >> 56) & 0xFFU);
    i += 8U;
  }
  if (i < len) {
    uint64_t v = rng_u64(rng);
    while (i < len) {
      buf[i] = (uint8_t)(v & 0xFFU);
      v >>= 8;
      i++;
    }
  }
}

/* ============================================================================
 * Timing, Hashing, Failure Recording & JSON Reporting Helpers
 * ============================================================================ */

typedef struct {
  const char *name;
  uint64_t iterations;
  uint64_t valid_checks;
  uint64_t adversarial_checks;
  uint64_t mismatches;
  double elapsed_seconds;
  double ops_per_second;
  uint8_t digest[SHA3_256_DIGEST_LEN];
} target_result_t;

typedef struct {
  char msgs[MAX_RECORDED_FAILURES][FAILURE_MSG_CAP];
  size_t count;
} failure_log_t;

static double now_seconds(void) {
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
    return 0.0;
  }
  return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static void record_failure(failure_log_t *log, target_result_t *res,
                           const char *fmt, ...) {
  res->mismatches++;
  if (log->count < MAX_RECORDED_FAILURES) {
    va_list ap;
    va_start(ap, fmt);
    (void)vsnprintf(log->msgs[log->count], FAILURE_MSG_CAP, fmt, ap);
    va_end(ap);
    log->count++;
  }
}

static void digest_absorb_chunked(keccak_state_t *st, const uint8_t *data, size_t len) {
  size_t off = 0U;
  while (off < len) {
    size_t rem = len - off;
    uint32_t chunk = (rem > (size_t)SHA3_MAX_MSG_LEN) ? SHA3_MAX_MSG_LEN : (uint32_t)rem;
    keccak_absorb(st, &data[off], chunk);
    off += (size_t)chunk;
  }
}

static void digest_absorb_u64(keccak_state_t *st, uint64_t v) {
  uint8_t le[8];
  le[0] = (uint8_t)(v & 0xFFU);
  le[1] = (uint8_t)((v >> 8) & 0xFFU);
  le[2] = (uint8_t)((v >> 16) & 0xFFU);
  le[3] = (uint8_t)((v >> 24) & 0xFFU);
  le[4] = (uint8_t)((v >> 32) & 0xFFU);
  le[5] = (uint8_t)((v >> 40) & 0xFFU);
  le[6] = (uint8_t)((v >> 48) & 0xFFU);
  le[7] = (uint8_t)((v >> 56) & 0xFFU);
  keccak_absorb(st, le, 8U);
}

static void digest_absorb_u8(keccak_state_t *st, uint8_t v) {
  keccak_absorb(st, &v, 1U);
}

static void format_hex(const uint8_t *buf, size_t len, char *out) {
  static const char hex_digits[] = "0123456789abcdef";
  size_t i;
  for (i = 0U; i < len; i++) {
    out[2U * i] = hex_digits[(buf[i] >> 4) & 0x0FU];
    out[2U * i + 1U] = hex_digits[buf[i] & 0x0FU];
  }
  out[2U * len] = '\0';
}

static void json_print_escaped(const char *s) {
  const unsigned char *p = (const unsigned char *)s;
  putchar('"');
  while (*p != '\0') {
    unsigned char c = *p++;
    if (c == '"') {
      fputs("\\\"", stdout);
    } else if (c == '\\') {
      fputs("\\\\", stdout);
    } else if (c == '\b') {
      fputs("\\b", stdout);
    } else if (c == '\f') {
      fputs("\\f", stdout);
    } else if (c == '\n') {
      fputs("\\n", stdout);
    } else if (c == '\r') {
      fputs("\\r", stdout);
    } else if (c == '\t') {
      fputs("\\t", stdout);
    } else if (c < 0x20U) {
      printf("\\u%04x", (unsigned int)c);
    } else {
      putchar((int)c);
    }
  }
  putchar('"');
}

static uint64_t scale_iters(uint64_t base, double scale) {
  double scaled = (double)base * scale;
  uint64_t out;
  if (scaled < 1.0) {
    return 1ULL;
  }
  out = (uint64_t)(scaled + 0.5);
  return (out < 1ULL) ? 1ULL : out;
}

static void absorb_keccak_random_chunks(keccak_state_t *st, rng_t *rng,
                                        const uint8_t *msg, uint32_t msg_len) {
  uint32_t off = 0U;
  uint8_t dummy[1] = { 0U };
  uint32_t chunks_left = 1U + rng_range(rng, 7U);

  if (msg_len == 0U) {
    keccak_absorb(st, dummy, 0U);
    return;
  }
  while (off < msg_len) {
    uint32_t rem = msg_len - off;
    uint32_t step;
    if (chunks_left <= 1U) {
      step = rem;
    } else if (rng_range(rng, 8U) == 0U) {
      step = 0U;
    } else {
      uint32_t max_step = (rem > 1U) ? rem : 1U;
      step = 1U + rng_range(rng, max_step);
      if (step > rem) {
        step = rem;
      }
    }
    if (step > SHA3_MAX_MSG_LEN) {
      step = SHA3_MAX_MSG_LEN;
    }
    keccak_absorb(st, (step > 0U) ? &msg[off] : dummy, step);
    off += step;
    if (chunks_left > 1U) {
      chunks_left--;
    }
  }
}

static void squeeze_keccak_random_chunks(keccak_state_t *st, rng_t *rng,
                                         uint8_t *out, uint32_t out_len) {
  uint32_t off = 0U;
  uint8_t dummy[1] = { 0U };
  uint32_t chunks_left = 1U + rng_range(rng, 7U);

  if (out_len == 0U) {
    keccak_squeeze(st, dummy, 0U);
    return;
  }
  while (off < out_len) {
    uint32_t rem = out_len - off;
    uint32_t step;
    if (chunks_left <= 1U) {
      step = rem;
    } else if (rng_range(rng, 8U) == 0U) {
      step = 0U;
    } else {
      uint32_t max_step = (rem > 1U) ? rem : 1U;
      step = 1U + rng_range(rng, max_step);
      if (step > rem) {
        step = rem;
      }
    }
    if (step > SHAKE_MAX_OUT_LEN) {
      step = SHAKE_MAX_OUT_LEN;
    }
    keccak_squeeze(st, (step > 0U) ? &out[off] : dummy, step);
    off += step;
    if (chunks_left > 1U) {
      chunks_left--;
    }
  }
}

static void update_sha384_random_chunks(sha384_state_t *st, rng_t *rng,
                                        const uint8_t *msg, uint32_t msg_len) {
  uint32_t off = 0U;
  uint8_t dummy[1] = { 0U };
  uint32_t chunks_left = 1U + rng_range(rng, 7U);

  if (msg_len == 0U) {
    sha384_update(st, dummy, 0U);
    return;
  }
  while (off < msg_len) {
    uint32_t rem = msg_len - off;
    uint32_t step;
    if (chunks_left <= 1U) {
      step = rem;
    } else if (rng_range(rng, 8U) == 0U) {
      step = 0U;
    } else {
      uint32_t max_step = (rem > 1U) ? rem : 1U;
      step = 1U + rng_range(rng, max_step);
      if (step > rem) {
        step = rem;
      }
    }
    if (step > SHA384_MAX_MSG_LEN) {
      step = SHA384_MAX_MSG_LEN;
    }
    sha384_update(st, (step > 0U) ? &msg[off] : dummy, step);
    off += step;
    if (chunks_left > 1U) {
      chunks_left--;
    }
  }
}

/* ============================================================================
 * Target 1: AES-256-GCM (Seal, Open, Adversarial Tamper + Zeroization, Bounds)
 * ============================================================================ */

static uint32_t pick_gcm_iv_len(rng_t *rng, uint64_t iter) {
  static const uint32_t iv_bounds[] = {
    1U, 8U, 12U, 13U, 15U, 16U, 32U, 60U, 128U, 1024U
  };
  static const uint32_t iv_ext_bounds[] = {
    129U, 160U, 256U, 512U, 1023U, 1024U
  };
  const uint32_t nb = (uint32_t)(sizeof(iv_bounds) / sizeof(iv_bounds[0]));
  const uint32_t n_ossl = nb - 1U; /* 1..128 supported natively by OpenSSL 3.5.7 */
  const uint32_t n_ext = (uint32_t)(sizeof(iv_ext_bounds) / sizeof(iv_ext_bounds[0]));
  uint32_t r;

  if (iter < (uint64_t)nb) {
    return iv_bounds[iter];
  }
  r = rng_range(rng, 100U);
  if (r < 25U) {
    return 12U;
  }
  if (r < 60U) {
    return iv_bounds[rng_range(rng, n_ossl)];
  }
  if (r < 85U) {
    return 1U + rng_range(rng, OSSL_GCM_MAX_IV_BYTES);
  }
  if (r < 93U) {
    return iv_ext_bounds[rng_range(rng, n_ext)];
  }
  return (OSSL_GCM_MAX_IV_BYTES + 1U) +
         rng_range(rng, GCM_MAX_IV_BYTES - OSSL_GCM_MAX_IV_BYTES);
}

static uint32_t pick_gcm_data_len(rng_t *rng, uint64_t iter, uint32_t shift) {
  static const uint32_t bounds[] = {
    0U, 1U, 5U, 15U, 16U, 17U, 31U, 32U, 33U, 63U, 64U, 128U,
    256U, 512U, 1024U, 4095U, 4096U, 16384U, 16385U
  };
  const uint32_t nb = (uint32_t)(sizeof(bounds) / sizeof(bounds[0]));
  uint32_t r;

  if (iter < (uint64_t)nb) {
    return bounds[(iter + shift) % nb];
  }
  r = rng_range(rng, 1000U);
  if (r < 420U) {
    /* Small/boundary lengths for high throughput + block-edge stress */
    return bounds[rng_range(rng, nb - 2U)];
  }
  if (r < 820U) {
    return rng_range(rng, 257U);
  }
  if (r < 995U) {
    return rng_range(rng, 4097U);
  }
  if (r < 998U) {
    return 4097U + rng_range(rng, 16385U - 4096U);
  }
  return (r == 998U) ? 16384U : 16385U;
}

static int ossl_aes256_gcm_seal(const ossl_api_t *api, void *ctx, const void *cipher,
                                const uint8_t key[32],
                                const uint8_t *iv, uint32_t iv_len,
                                const uint8_t *aad, uint32_t aad_len,
                                const uint8_t *pt, uint32_t pt_len,
                                uint8_t *ct, uint8_t tag[16]) {
  uint8_t dummy[16] = { 0U };
  int outl = 0;
  int finl = 0;

  if (api->EVP_CIPHER_CTX_reset(ctx) != 1 ||
      api->EVP_EncryptInit_ex(ctx, cipher, NULL, NULL, NULL) != 1 ||
      api->EVP_CIPHER_CTX_ctrl(ctx, OSSL_EVP_CTRL_AEAD_SET_IVLEN, (int)iv_len, NULL) != 1 ||
      api->EVP_EncryptInit_ex(ctx, NULL, NULL, key, iv) != 1) {
    api->ERR_clear_error();
    return -1;
  }
  if (aad_len > 0U) {
    int aadl = 0;
    if (api->EVP_EncryptUpdate(ctx, NULL, &aadl, aad, (int)aad_len) != 1) {
      api->ERR_clear_error();
      return -1;
    }
  }
  if (pt_len > 0U) {
    if (api->EVP_EncryptUpdate(ctx, ct, &outl, pt, (int)pt_len) != 1 ||
        outl != (int)pt_len) {
      api->ERR_clear_error();
      return -1;
    }
  }
  if (api->EVP_EncryptFinal_ex(ctx, dummy, &finl) != 1 || finl != 0) {
    api->ERR_clear_error();
    return -1;
  }
  if (api->EVP_CIPHER_CTX_ctrl(ctx, OSSL_EVP_CTRL_AEAD_GET_TAG, 16, tag) != 1) {
    api->ERR_clear_error();
    return -1;
  }
  return 0;
}

static int ossl_aes256_gcm_open(const ossl_api_t *api, void *ctx, const void *cipher,
                                const uint8_t key[32],
                                const uint8_t *iv, uint32_t iv_len,
                                const uint8_t *aad, uint32_t aad_len,
                                const uint8_t *ct, uint32_t ct_len,
                                const uint8_t tag[16],
                                uint8_t *pt) {
  uint8_t dummy[16] = { 0U };
  uint8_t tag_copy[16];
  int outl = 0;
  int finl = 0;
  int rc;

  memcpy(tag_copy, tag, 16U);
  if (api->EVP_CIPHER_CTX_reset(ctx) != 1 ||
      api->EVP_DecryptInit_ex(ctx, cipher, NULL, NULL, NULL) != 1 ||
      api->EVP_CIPHER_CTX_ctrl(ctx, OSSL_EVP_CTRL_AEAD_SET_IVLEN, (int)iv_len, NULL) != 1 ||
      api->EVP_DecryptInit_ex(ctx, NULL, NULL, key, iv) != 1) {
    api->ERR_clear_error();
    return -1;
  }
  if (aad_len > 0U) {
    int aadl = 0;
    if (api->EVP_DecryptUpdate(ctx, NULL, &aadl, aad, (int)aad_len) != 1) {
      api->ERR_clear_error();
      return -1;
    }
  }
  if (ct_len > 0U) {
    if (api->EVP_DecryptUpdate(ctx, pt, &outl, ct, (int)ct_len) != 1 ||
        outl != (int)ct_len) {
      api->ERR_clear_error();
      return -1;
    }
  }
  if (api->EVP_CIPHER_CTX_ctrl(ctx, OSSL_EVP_CTRL_AEAD_SET_TAG, 16, tag_copy) != 1) {
    api->ERR_clear_error();
    return -1;
  }
  rc = api->EVP_DecryptFinal_ex(ctx, dummy, &finl);
  if (rc <= 0) {
    api->ERR_clear_error();
    return -1;
  }
  return (finl == 0) ? 0 : -1;
}

/*
 * OpenSSL 3.5.7 PROV_GCM_CTX enforces GCM_IV_MAX_SIZE == 128 bytes (1024 bits),
 * whereas NIST SP 800-38D and our verified aes256_gcm allow IVs up to 1024 bytes.
 * For 129 <= iv_len <= 1024, we verify OpenSSL native GCM rejects iv_len > 128
 * AND cross-check our implementation against an independent SP 800-38D oracle
 * backed by OpenSSL 3.5.7 AES-256-ECB + clean bit-by-bit GF(2^128) GHASH.
 */

static uint64_t ref_load_be64(const uint8_t b[8]) {
  return ((uint64_t)b[0] << 56) | ((uint64_t)b[1] << 48) |
         ((uint64_t)b[2] << 40) | ((uint64_t)b[3] << 32) |
         ((uint64_t)b[4] << 24) | ((uint64_t)b[5] << 16) |
         ((uint64_t)b[6] << 8)  | (uint64_t)b[7];
}

static void ref_store_be64(uint8_t b[8], uint64_t v) {
  b[0] = (uint8_t)(v >> 56);
  b[1] = (uint8_t)(v >> 48);
  b[2] = (uint8_t)(v >> 40);
  b[3] = (uint8_t)(v >> 32);
  b[4] = (uint8_t)(v >> 24);
  b[5] = (uint8_t)(v >> 16);
  b[6] = (uint8_t)(v >> 8);
  b[7] = (uint8_t)(v);
}

static void ref_gf128_mul(uint64_t *x_hi, uint64_t *x_lo,
                          uint64_t y_hi, uint64_t y_lo) {
  uint64_t z_hi = 0ULL;
  uint64_t z_lo = 0ULL;
  uint64_t v_hi = y_hi;
  uint64_t v_lo = y_lo;
  uint64_t a_hi = *x_hi;
  uint64_t a_lo = *x_lo;
  unsigned int i;

  for (i = 0U; i < 128U; i++) {
    uint64_t bit = (i < 64U) ? ((a_hi >> (63U - i)) & 1ULL)
                             : ((a_lo >> (127U - i)) & 1ULL);
    uint64_t lsb;
    if (bit != 0ULL) {
      z_hi ^= v_hi;
      z_lo ^= v_lo;
    }
    lsb = v_lo & 1ULL;
    v_lo = (v_lo >> 1) | (v_hi << 63);
    v_hi >>= 1;
    if (lsb != 0ULL) {
      v_hi ^= 0xE100000000000000ULL;
    }
  }
  *x_hi = z_hi;
  *x_lo = z_lo;
}

static void ref_ghash_absorb(uint64_t *y_hi, uint64_t *y_lo,
                             uint64_t h_hi, uint64_t h_lo,
                             const uint8_t *data, uint32_t len) {
  uint32_t off = 0U;
  while (off < len) {
    uint8_t blk[16];
    uint32_t rem = len - off;
    uint32_t take = (rem < 16U) ? rem : 16U;
    memset(blk, 0, sizeof(blk));
    memcpy(blk, &data[off], take);
    *y_hi ^= ref_load_be64(&blk[0]);
    *y_lo ^= ref_load_be64(&blk[8]);
    ref_gf128_mul(y_hi, y_lo, h_hi, h_lo);
    off += take;
  }
}

static void ref_ghash_compute(const uint8_t h_bytes[16],
                              const uint8_t *aad, uint32_t aad_len,
                              const uint8_t *ct, uint32_t ct_len,
                              uint8_t out[16]) {
  uint64_t h_hi = ref_load_be64(&h_bytes[0]);
  uint64_t h_lo = ref_load_be64(&h_bytes[8]);
  uint64_t y_hi = 0ULL;
  uint64_t y_lo = 0ULL;

  ref_ghash_absorb(&y_hi, &y_lo, h_hi, h_lo, aad, aad_len);
  ref_ghash_absorb(&y_hi, &y_lo, h_hi, h_lo, ct, ct_len);
  y_hi ^= (uint64_t)aad_len * 8ULL;
  y_lo ^= (uint64_t)ct_len * 8ULL;
  ref_gf128_mul(&y_hi, &y_lo, h_hi, h_lo);
  ref_store_be64(&out[0], y_hi);
  ref_store_be64(&out[8], y_lo);
}

static void ref_inc32(uint8_t cb[16]) {
  uint32_t ctr = ((uint32_t)cb[12] << 24) | ((uint32_t)cb[13] << 16) |
                 ((uint32_t)cb[14] << 8)  | (uint32_t)cb[15];
  ctr += 1U;
  cb[12] = (uint8_t)(ctr >> 24);
  cb[13] = (uint8_t)(ctr >> 16);
  cb[14] = (uint8_t)(ctr >> 8);
  cb[15] = (uint8_t)(ctr);
}

static int ossl_ecb256_init_key(const ossl_api_t *api, void *ecb_ctx,
                                const void *ecb_cipher, const uint8_t key[32]) {
  if (api->EVP_CIPHER_CTX_reset(ecb_ctx) != 1 ||
      api->EVP_EncryptInit_ex(ecb_ctx, ecb_cipher, NULL, key, NULL) != 1 ||
      api->EVP_CIPHER_CTX_set_padding(ecb_ctx, 0) != 1) {
    api->ERR_clear_error();
    return -1;
  }
  return 0;
}

static int ossl_ecb256_enc16(const ossl_api_t *api, void *ecb_ctx,
                             const uint8_t in[16], uint8_t out[16]) {
  int outl = 0;
  if (api->EVP_EncryptUpdate(ecb_ctx, out, &outl, in, 16) != 1 || outl != 16) {
    api->ERR_clear_error();
    return -1;
  }
  return 0;
}

static int ossl_aes256_gcm_extiv_seal(const ossl_api_t *api, void *ecb_ctx,
                                      const void *ecb_cipher,
                                      const uint8_t key[32],
                                      const uint8_t *iv, uint32_t iv_len,
                                      const uint8_t *aad, uint32_t aad_len,
                                      const uint8_t *pt, uint32_t pt_len,
                                      uint8_t *ct, uint8_t tag[16]) {
  uint8_t zero[16] = { 0U };
  uint8_t h_bytes[16];
  uint8_t j0[16];
  uint8_t s_j0[16];
  uint8_t cb[16];
  uint8_t ks[16];
  uint8_t gh[16];
  uint32_t off = 0U;
  uint32_t i;

  if (ossl_ecb256_init_key(api, ecb_ctx, ecb_cipher, key) != 0 ||
      ossl_ecb256_enc16(api, ecb_ctx, zero, h_bytes) != 0) {
    return -1;
  }
  if (iv_len == 12U) {
    memcpy(j0, iv, 12U);
    j0[12] = 0U; j0[13] = 0U; j0[14] = 0U; j0[15] = 1U;
  } else {
    ref_ghash_compute(h_bytes, zero, 0U, iv, iv_len, j0);
  }
  if (ossl_ecb256_enc16(api, ecb_ctx, j0, s_j0) != 0) {
    return -1;
  }
  memcpy(cb, j0, 16U);
  while (off < pt_len) {
    uint32_t rem = pt_len - off;
    uint32_t chunk = (rem < 16U) ? rem : 16U;
    ref_inc32(cb);
    if (ossl_ecb256_enc16(api, ecb_ctx, cb, ks) != 0) {
      return -1;
    }
    for (i = 0U; i < chunk; i++) {
      ct[off + i] = (uint8_t)(pt[off + i] ^ ks[i]);
    }
    off += chunk;
  }
  ref_ghash_compute(h_bytes, aad, aad_len, ct, pt_len, gh);
  for (i = 0U; i < 16U; i++) {
    tag[i] = (uint8_t)(gh[i] ^ s_j0[i]);
  }
  return 0;
}

static int ossl_aes256_gcm_extiv_open(const ossl_api_t *api, void *ecb_ctx,
                                      const void *ecb_cipher,
                                      const uint8_t key[32],
                                      const uint8_t *iv, uint32_t iv_len,
                                      const uint8_t *aad, uint32_t aad_len,
                                      const uint8_t *ct, uint32_t ct_len,
                                      const uint8_t tag[16],
                                      uint8_t *pt) {
  uint8_t zero[16] = { 0U };
  uint8_t h_bytes[16];
  uint8_t j0[16];
  uint8_t s_j0[16];
  uint8_t cb[16];
  uint8_t ks[16];
  uint8_t gh[16];
  uint8_t exp_tag[16];
  uint32_t off = 0U;
  uint32_t i;

  if (ossl_ecb256_init_key(api, ecb_ctx, ecb_cipher, key) != 0 ||
      ossl_ecb256_enc16(api, ecb_ctx, zero, h_bytes) != 0) {
    return -1;
  }
  if (iv_len == 12U) {
    memcpy(j0, iv, 12U);
    j0[12] = 0U; j0[13] = 0U; j0[14] = 0U; j0[15] = 1U;
  } else {
    ref_ghash_compute(h_bytes, zero, 0U, iv, iv_len, j0);
  }
  if (ossl_ecb256_enc16(api, ecb_ctx, j0, s_j0) != 0) {
    return -1;
  }
  ref_ghash_compute(h_bytes, aad, aad_len, ct, ct_len, gh);
  for (i = 0U; i < 16U; i++) {
    exp_tag[i] = (uint8_t)(gh[i] ^ s_j0[i]);
  }
  if (memcmp(tag, exp_tag, 16U) != 0) {
    return -1;
  }
  memcpy(cb, j0, 16U);
  while (off < ct_len) {
    uint32_t rem = ct_len - off;
    uint32_t chunk = (rem < 16U) ? rem : 16U;
    ref_inc32(cb);
    if (ossl_ecb256_enc16(api, ecb_ctx, cb, ks) != 0) {
      return -1;
    }
    for (i = 0U; i < chunk; i++) {
      pt[off + i] = (uint8_t)(ct[off + i] ^ ks[i]);
    }
    off += chunk;
  }
  return 0;
}

static int ossl_gcm_rejects_ivlen(const ossl_api_t *api, void *ctx,
                                  const void *cipher, uint32_t iv_len) {
  int ok_set;
  if (api->EVP_CIPHER_CTX_reset(ctx) != 1 ||
      api->EVP_EncryptInit_ex(ctx, cipher, NULL, NULL, NULL) != 1) {
    api->ERR_clear_error();
    return 0;
  }
  ok_set = api->EVP_CIPHER_CTX_ctrl(ctx, OSSL_EVP_CTRL_AEAD_SET_IVLEN,
                                    (int)iv_len, NULL);
  api->ERR_clear_error();
  return (ok_set != 1) ? 1 : 0;
}

static int fuzz_aes256_gcm(const ossl_api_t *api, uint64_t seed, double scale,
                           target_result_t *res, failure_log_t *flog) {
  const uint64_t iters = scale_iters(BASE_ITERS_AES256_GCM, scale);
  void *cipher = NULL;
  void *ecb_cipher = NULL;
  void *ctx = NULL;
  void *ecb_ctx = NULL;
  uint8_t *iv = NULL;
  uint8_t *aad = NULL;
  uint8_t *pt = NULL;
  uint8_t *our_ct = NULL;
  uint8_t *ossl_ct = NULL;
  uint8_t *our_pt = NULL;
  uint8_t *ossl_pt = NULL;
  uint8_t key[32];
  uint8_t our_tag[16];
  uint8_t ossl_tag[16];
  rng_t rng;
  keccak_state_t dst;
  double t0;
  uint64_t it;

  memset(res, 0, sizeof(*res));
  res->name = "aes256_gcm";
  res->iterations = iters;
  sha3_256_init(&dst);
  rng_seed(&rng, seed ^ 0x1111111111111111ULL);

  cipher = api->EVP_CIPHER_fetch(NULL, "AES-256-GCM", NULL);
  ecb_cipher = api->EVP_CIPHER_fetch(NULL, "AES-256-ECB", NULL);
  ctx = api->EVP_CIPHER_CTX_new();
  ecb_ctx = api->EVP_CIPHER_CTX_new();
  iv = (uint8_t *)malloc(1026U);
  aad = (uint8_t *)malloc(16386U);
  pt = (uint8_t *)malloc(16386U);
  our_ct = (uint8_t *)malloc(16386U);
  ossl_ct = (uint8_t *)malloc(16386U);
  our_pt = (uint8_t *)malloc(16386U);
  ossl_pt = (uint8_t *)malloc(16386U);
  if (!cipher || !ecb_cipher || !ctx || !ecb_ctx ||
      !iv || !aad || !pt || !our_ct || !ossl_ct || !our_pt || !ossl_pt) {
    fprintf(stderr, "fatal: allocation/init failed in fuzz_aes256_gcm\n");
    api->EVP_CIPHER_CTX_free(ecb_ctx);
    api->EVP_CIPHER_CTX_free(ctx);
    api->EVP_CIPHER_free(ecb_cipher);
    api->EVP_CIPHER_free(cipher);
    free(iv);
    free(aad);
    free(pt);
    free(our_ct);
    free(ossl_ct);
    free(our_pt);
    free(ossl_pt);
    return -1;
  }

  t0 = now_seconds();

  /* Self-check extended-IV OpenSSL-ECB oracle against native OpenSSL GCM on iv=16, 128 */
  {
    static const uint32_t check_ivs[2] = { 16U, 128U };
    size_t c;
    for (c = 0U; c < 2U; c++) {
      uint8_t ref_ct[64];
      uint8_t ref_tag[16];
      rng_bytes(&rng, key, 32U);
      rng_bytes(&rng, iv, check_ivs[c]);
      rng_bytes(&rng, aad, 37U);
      rng_bytes(&rng, pt, 53U);
      if (ossl_aes256_gcm_seal(api, ctx, cipher, key, iv, check_ivs[c],
                               aad, 37U, pt, 53U, ossl_ct, ossl_tag) != 0 ||
          ossl_aes256_gcm_extiv_seal(api, ecb_ctx, ecb_cipher, key, iv, check_ivs[c],
                                     aad, 37U, pt, 53U, ref_ct, ref_tag) != 0 ||
          memcmp(ossl_ct, ref_ct, 53U) != 0 ||
          memcmp(ossl_tag, ref_tag, 16U) != 0) {
        record_failure(flog, res,
                       "aes256_gcm extiv oracle self-check failed for iv_len=%u",
                       check_ivs[c]);
      }
    }
  }

  /* Explicit boundary rejection tests on aes256_gcm_seal and aes256_gcm_open */
  {
    static const uint32_t bad_cases[4][3] = {
      { 0U,    16U,    16U    }, /* iv_len == 0 */
      { 1025U, 16U,    16U    }, /* iv_len == 1025 */
      { 12U,   16386U, 16U    }, /* aad_len == 16386 */
      { 12U,   16U,    16386U }  /* pt_len == 16386 */
    };
    size_t c;
    rng_bytes(&rng, key, 32U);
    rng_bytes(&rng, iv, 1025U);
    rng_bytes(&rng, aad, 16386U);
    rng_bytes(&rng, pt, 16386U);
    for (c = 0U; c < 4U; c++) {
      uint32_t biv = bad_cases[c][0];
      uint32_t baad = bad_cases[c][1];
      uint32_t bpt = bad_cases[c][2];
      int rc_s;
      int rc_o;
      int zero_ok = 1;
      uint32_t j;

      memset(our_ct, 0xA5, 16386U);
      memset(our_tag, 0xA5, 16U);
      rc_s = aes256_gcm_seal(key, iv, biv, aad, baad, pt, bpt, our_ct, our_tag);
      res->adversarial_checks++;
      for (j = 0U; j < 16U; j++) {
        if (our_tag[j] != 0U) {
          zero_ok = 0;
        }
      }
      if (bpt <= GCM_MAX_PT_BYTES) {
        for (j = 0U; j < bpt; j++) {
          if (our_ct[j] != 0U) {
            zero_ok = 0;
          }
        }
      }
      if (rc_s != -1 || !zero_ok) {
        record_failure(flog, res,
                       "aes256_gcm boundary seal case %lu (iv=%u aad=%u pt=%u): rc=%d zero_ok=%d",
                       (unsigned long)c, biv, baad, bpt, rc_s, zero_ok);
      }
      digest_absorb_u8(&dst, (uint8_t)((rc_s == -1 && zero_ok) ? 1U : 0U));

      memset(our_pt, 0xA5, 16386U);
      rc_o = aes256_gcm_open(key, iv, biv, aad, baad, pt, bpt, our_tag, our_pt);
      res->adversarial_checks++;
      zero_ok = 1;
      if (bpt <= GCM_MAX_PT_BYTES) {
        for (j = 0U; j < bpt; j++) {
          if (our_pt[j] != 0U) {
            zero_ok = 0;
          }
        }
      }
      if (rc_o != -1 || !zero_ok) {
        record_failure(flog, res,
                       "aes256_gcm boundary open case %lu (iv=%u aad=%u ct=%u): rc=%d zero_ok=%d",
                       (unsigned long)c, biv, baad, bpt, rc_o, zero_ok);
      }
      digest_absorb_u8(&dst, (uint8_t)((rc_o == -1 && zero_ok) ? 1U : 0U));
    }
  }

  for (it = 0ULL; it < iters; it++) {
    uint32_t iv_len = pick_gcm_iv_len(&rng, it);
    uint32_t aad_len = pick_gcm_data_len(&rng, it, 0U);
    uint32_t pt_len = pick_gcm_data_len(&rng, it, 5U);
    int use_extiv = (iv_len > OSSL_GCM_MAX_IV_BYTES) ? 1 : 0;
    int our_rc;
    int ossl_rc;
    uint32_t tamper_kind;
    uint32_t bit_idx;
    uint8_t mask;
    uint32_t k;
    int zeroed;

    rng_bytes(&rng, key, 32U);
    rng_bytes(&rng, iv, iv_len);
    rng_bytes(&rng, aad, aad_len);
    rng_bytes(&rng, pt, pt_len);

    /* 1. Seal comparison */
    our_rc = aes256_gcm_seal(key, iv, iv_len, aad, aad_len, pt, pt_len, our_ct, our_tag);
    if (!use_extiv) {
      ossl_rc = ossl_aes256_gcm_seal(api, ctx, cipher, key, iv, iv_len, aad, aad_len,
                                     pt, pt_len, ossl_ct, ossl_tag);
    } else {
      int native_rej = ossl_gcm_rejects_ivlen(api, ctx, cipher, iv_len);
      ossl_rc = native_rej ? ossl_aes256_gcm_extiv_seal(
                                 api, ecb_ctx, ecb_cipher, key, iv, iv_len,
                                 aad, aad_len, pt, pt_len, ossl_ct, ossl_tag)
                           : -2;
    }
    res->valid_checks++;
    if (our_rc != 0 || ossl_rc != 0 ||
        (pt_len > 0U && memcmp(our_ct, ossl_ct, pt_len) != 0) ||
        memcmp(our_tag, ossl_tag, 16U) != 0) {
      record_failure(flog, res,
                     "aes256_gcm seal mismatch iter=%" PRIu64 " iv=%u aad=%u pt=%u our_rc=%d ossl_rc=%d",
                     it, iv_len, aad_len, pt_len, our_rc, ossl_rc);
    }

    if (pt_len > 0U) {
      digest_absorb_chunked(&dst, our_ct, pt_len);
    }
    keccak_absorb(&dst, our_tag, 16U);

    /* 2. Valid open comparison */
    if (pt_len > 0U) {
      memset(our_pt, 0x5A, pt_len);
      memset(ossl_pt, 0x5A, pt_len);
    }
    our_rc = aes256_gcm_open(key, iv, iv_len, aad, aad_len, our_ct, pt_len, our_tag, our_pt);
    if (!use_extiv) {
      ossl_rc = ossl_aes256_gcm_open(api, ctx, cipher, key, iv, iv_len, aad, aad_len,
                                     our_ct, pt_len, our_tag, ossl_pt);
    } else {
      ossl_rc = ossl_aes256_gcm_extiv_open(api, ecb_ctx, ecb_cipher, key, iv, iv_len,
                                           aad, aad_len, our_ct, pt_len, our_tag, ossl_pt);
    }
    res->valid_checks++;
    if (our_rc != 0 || ossl_rc != 0 ||
        (pt_len > 0U && (memcmp(our_pt, pt, pt_len) != 0 ||
                         memcmp(ossl_pt, pt, pt_len) != 0))) {
      record_failure(flog, res,
                     "aes256_gcm valid open mismatch iter=%" PRIu64 " iv=%u aad=%u pt=%u our_rc=%d ossl_rc=%d",
                     it, iv_len, aad_len, pt_len, our_rc, ossl_rc);
    }
    digest_absorb_u8(&dst, (uint8_t)((our_rc == 0 && ossl_rc == 0) ? 1U : 0U));

    /* 3. Adversarial tamper mutation on every iteration */
    tamper_kind = (uint32_t)(it % 5ULL);
    if (tamper_kind == 1U && pt_len == 0U) {
      tamper_kind = 0U;
    } else if (tamper_kind == 2U && aad_len == 0U) {
      tamper_kind = 3U;
    }
    mask = (uint8_t)(1U << rng_range(&rng, 8U));
    if (tamper_kind == 0U) {
      bit_idx = rng_range(&rng, 16U);
      our_tag[bit_idx] ^= mask;
    } else if (tamper_kind == 1U) {
      bit_idx = rng_range(&rng, pt_len);
      our_ct[bit_idx] ^= mask;
    } else if (tamper_kind == 2U) {
      bit_idx = rng_range(&rng, aad_len);
      aad[bit_idx] ^= mask;
    } else if (tamper_kind == 3U) {
      bit_idx = rng_range(&rng, iv_len);
      iv[bit_idx] ^= mask;
    } else {
      bit_idx = rng_range(&rng, 32U);
      key[bit_idx] ^= mask;
    }

    if (pt_len > 0U) {
      memset(our_pt, 0xA5, pt_len);
    }
    our_rc = aes256_gcm_open(key, iv, iv_len, aad, aad_len, our_ct, pt_len, our_tag, our_pt);
    if (!use_extiv) {
      ossl_rc = ossl_aes256_gcm_open(api, ctx, cipher, key, iv, iv_len, aad, aad_len,
                                     our_ct, pt_len, our_tag, ossl_pt);
    } else {
      ossl_rc = ossl_aes256_gcm_extiv_open(api, ecb_ctx, ecb_cipher, key, iv, iv_len,
                                           aad, aad_len, our_ct, pt_len, our_tag, ossl_pt);
    }
    zeroed = 1;
    for (k = 0U; k < pt_len; k++) {
      if (our_pt[k] != 0U) {
        zeroed = 0;
        break;
      }
    }
    res->adversarial_checks++;
    if (our_rc != -1 || ossl_rc == 0 || zeroed != 1) {
      record_failure(flog, res,
                     "aes256_gcm tamper mismatch iter=%" PRIu64 " kind=%u iv=%u aad=%u pt=%u our_rc=%d ossl_rc=%d zeroed=%d",
                     it, tamper_kind, iv_len, aad_len, pt_len, our_rc, ossl_rc, zeroed);
    }
    digest_absorb_u8(&dst, (uint8_t)((our_rc == -1 && ossl_rc != 0 && zeroed == 1) ? 1U : 0U));
  }

  res->elapsed_seconds = now_seconds() - t0;
  res->ops_per_second = (res->elapsed_seconds > 1e-9)
                            ? ((double)iters / res->elapsed_seconds)
                            : 0.0;
  keccak_finalize(&dst);
  keccak_squeeze(&dst, res->digest, SHA3_256_DIGEST_LEN);

  api->EVP_CIPHER_CTX_free(ecb_ctx);
  api->EVP_CIPHER_CTX_free(ctx);
  api->EVP_CIPHER_free(ecb_cipher);
  api->EVP_CIPHER_free(cipher);
  free(iv);
  free(aad);
  free(pt);
  free(our_ct);
  free(ossl_ct);
  free(our_pt);
  free(ossl_pt);
  return 0;
}

/* ============================================================================
 * Target 2: AES-128-ECB & AES-256-ECB (Constant-Time Encrypt & Decrypt)
 * ============================================================================ */

static aes_block_t aes128_from_bytes(const uint8_t in[16]) {
  aes_block_t b;
  b.c0.b0 = in[0];  b.c0.b1 = in[1];  b.c0.b2 = in[2];  b.c0.b3 = in[3];
  b.c1.b0 = in[4];  b.c1.b1 = in[5];  b.c1.b2 = in[6];  b.c1.b3 = in[7];
  b.c2.b0 = in[8];  b.c2.b1 = in[9];  b.c2.b2 = in[10]; b.c2.b3 = in[11];
  b.c3.b0 = in[12]; b.c3.b1 = in[13]; b.c3.b2 = in[14]; b.c3.b3 = in[15];
  return b;
}

static void aes128_to_bytes(aes_block_t b, uint8_t out[16]) {
  out[0]  = b.c0.b0; out[1]  = b.c0.b1; out[2]  = b.c0.b2; out[3]  = b.c0.b3;
  out[4]  = b.c1.b0; out[5]  = b.c1.b1; out[6]  = b.c1.b2; out[7]  = b.c1.b3;
  out[8]  = b.c2.b0; out[9]  = b.c2.b1; out[10] = b.c2.b2; out[11] = b.c2.b3;
  out[12] = b.c3.b0; out[13] = b.c3.b1; out[14] = b.c3.b2; out[15] = b.c3.b3;
}

static int ossl_aes_ecb_block(const ossl_api_t *api, void *ctx, const void *cipher,
                              int is_enc, const uint8_t *key,
                              const uint8_t in[16], uint8_t out[16]) {
  uint8_t dummy[16] = { 0U };
  int outl = 0;
  int finl = 0;

  if (api->EVP_CIPHER_CTX_reset(ctx) != 1) {
    return -1;
  }
  if (is_enc) {
    if (api->EVP_EncryptInit_ex(ctx, cipher, NULL, key, NULL) != 1) {
      return -1;
    }
    if (api->EVP_CIPHER_CTX_set_padding(ctx, 0) != 1) {
      return -1;
    }
    if (api->EVP_EncryptUpdate(ctx, out, &outl, in, 16) != 1 || outl != 16) {
      return -1;
    }
    if (api->EVP_EncryptFinal_ex(ctx, dummy, &finl) != 1 || finl != 0) {
      return -1;
    }
  } else {
    if (api->EVP_DecryptInit_ex(ctx, cipher, NULL, key, NULL) != 1) {
      return -1;
    }
    if (api->EVP_CIPHER_CTX_set_padding(ctx, 0) != 1) {
      return -1;
    }
    if (api->EVP_DecryptUpdate(ctx, out, &outl, in, 16) != 1 || outl != 16) {
      return -1;
    }
    if (api->EVP_DecryptFinal_ex(ctx, dummy, &finl) != 1 || finl != 0) {
      return -1;
    }
  }
  return 0;
}

static int fuzz_aes_ecb(const ossl_api_t *api, uint64_t seed, double scale,
                        target_result_t *res, failure_log_t *flog) {
  const uint64_t half_iters = scale_iters(BASE_ITERS_AES_ECB / 2ULL, scale);
  const uint64_t total_iters = half_iters * 2ULL;
  void *c128 = NULL;
  void *c256 = NULL;
  void *ctx = NULL;
  rng_t rng;
  keccak_state_t dst;
  double t0;
  uint64_t it;

  memset(res, 0, sizeof(*res));
  res->name = "aes_ecb";
  res->iterations = total_iters;
  sha3_256_init(&dst);
  rng_seed(&rng, seed ^ 0x2222222222222222ULL);

  c128 = api->EVP_CIPHER_fetch(NULL, "AES-128-ECB", NULL);
  c256 = api->EVP_CIPHER_fetch(NULL, "AES-256-ECB", NULL);
  ctx = api->EVP_CIPHER_CTX_new();
  if (!c128 || !c256 || !ctx) {
    fprintf(stderr, "fatal: cipher fetch/ctx failed in fuzz_aes_ecb\n");
    api->EVP_CIPHER_CTX_free(ctx);
    api->EVP_CIPHER_free(c128);
    api->EVP_CIPHER_free(c256);
    return -1;
  }

  t0 = now_seconds();

  /* Part A: AES-128-ECB */
  for (it = 0ULL; it < half_iters; it++) {
    uint8_t key[16];
    uint8_t pt[16];
    uint8_t ct_in[16];
    uint8_t our_ct[16];
    uint8_t ossl_ct[16];
    uint8_t our_pt[16];
    uint8_t ossl_pt[16];
    uint8_t rt_pt[16];
    aes_block_t kb;
    aes_block_t pb;
    aes_block_t cb;

    rng_bytes(&rng, key, 16U);
    rng_bytes(&rng, pt, 16U);
    rng_bytes(&rng, ct_in, 16U);

    kb = aes128_from_bytes(key);
    pb = aes128_from_bytes(pt);
    cb = aes128_encrypt_block_ct(pb, kb);
    aes128_to_bytes(cb, our_ct);
    aes128_to_bytes(aes128_decrypt_block_ct(cb, kb), rt_pt);

    res->valid_checks++;
    if (ossl_aes_ecb_block(api, ctx, c128, 1, key, pt, ossl_ct) != 0 ||
        memcmp(our_ct, ossl_ct, 16U) != 0 ||
        memcmp(rt_pt, pt, 16U) != 0) {
      record_failure(flog, res, "aes128_ecb encrypt mismatch iter=%" PRIu64, it);
    }

    aes128_to_bytes(aes128_decrypt_block_ct(aes128_from_bytes(ct_in), kb), our_pt);
    res->valid_checks++;
    if (ossl_aes_ecb_block(api, ctx, c128, 0, key, ct_in, ossl_pt) != 0 ||
        memcmp(our_pt, ossl_pt, 16U) != 0) {
      record_failure(flog, res, "aes128_ecb decrypt mismatch iter=%" PRIu64, it);
    }

    keccak_absorb(&dst, our_ct, 16U);
    keccak_absorb(&dst, our_pt, 16U);
  }

  /* Part B: AES-256-ECB */
  for (it = 0ULL; it < half_iters; it++) {
    uint8_t key[32];
    uint8_t pt[16];
    uint8_t ct_in[16];
    uint8_t our_ct[16];
    uint8_t ossl_ct[16];
    uint8_t our_pt[16];
    uint8_t ossl_pt[16];
    uint8_t rt_pt[16];
    aes256_key_t k256;
    aes256_block_t pb;
    aes256_block_t cb;

    rng_bytes(&rng, key, 32U);
    rng_bytes(&rng, pt, 16U);
    rng_bytes(&rng, ct_in, 16U);

    k256 = aes256_key_from_bytes(key);
    pb = aes256_block_from_bytes(pt);
    cb = aes256_encrypt_oneshot_ct(pb, k256);
    aes256_block_to_bytes(cb, our_ct);
    aes256_block_to_bytes(aes256_decrypt_oneshot_ct(cb, k256), rt_pt);

    res->valid_checks++;
    if (ossl_aes_ecb_block(api, ctx, c256, 1, key, pt, ossl_ct) != 0 ||
        memcmp(our_ct, ossl_ct, 16U) != 0 ||
        memcmp(rt_pt, pt, 16U) != 0) {
      record_failure(flog, res, "aes256_ecb encrypt mismatch iter=%" PRIu64, it);
    }

    aes256_block_to_bytes(
        aes256_decrypt_oneshot_ct(aes256_block_from_bytes(ct_in), k256), our_pt);
    res->valid_checks++;
    if (ossl_aes_ecb_block(api, ctx, c256, 0, key, ct_in, ossl_pt) != 0 ||
        memcmp(our_pt, ossl_pt, 16U) != 0) {
      record_failure(flog, res, "aes256_ecb decrypt mismatch iter=%" PRIu64, it);
    }

    keccak_absorb(&dst, our_ct, 16U);
    keccak_absorb(&dst, our_pt, 16U);
  }

  res->elapsed_seconds = now_seconds() - t0;
  res->ops_per_second = (res->elapsed_seconds > 1e-9)
                            ? ((double)total_iters / res->elapsed_seconds)
                            : 0.0;
  keccak_finalize(&dst);
  keccak_squeeze(&dst, res->digest, SHA3_256_DIGEST_LEN);

  api->EVP_CIPHER_CTX_free(ctx);
  api->EVP_CIPHER_free(c128);
  api->EVP_CIPHER_free(c256);
  return 0;
}

/* ============================================================================
 * Target 3: SHA3-256/384/512 & SHAKE-128/256 (One-Shot + Multi-Chunk Streaming)
 * ============================================================================ */

static uint32_t pick_sha3_msg_len(rng_t *rng, uint64_t iter) {
  static const uint32_t bounds[] = {
    0U, 1U, 71U, 72U, 73U, 103U, 104U, 105U,
    135U, 136U, 137U, 167U, 168U, 169U, 256U, 1024U, 8192U, 65536U
  };
  const uint32_t nb = (uint32_t)(sizeof(bounds) / sizeof(bounds[0]));
  uint32_t r;

  if (iter < (uint64_t)nb) {
    return bounds[iter];
  }
  r = rng_range(rng, 1000U);
  if (r < 400U) {
    return bounds[rng_range(rng, nb - 1U)];
  }
  if (r < 700U) {
    return rng_range(rng, 513U);
  }
  if (r < 996U) {
    return rng_range(rng, 8193U);
  }
  return 65536U;
}

static uint32_t pick_shake_out_len(rng_t *rng, uint64_t iter) {
  static const uint32_t bounds[] = {
    0U, 1U, 16U, 32U, 135U, 136U, 168U, 169U, 512U, 2048U, 4096U
  };
  const uint32_t nb = (uint32_t)(sizeof(bounds) / sizeof(bounds[0]));
  uint32_t r;

  if (iter < (uint64_t)nb) {
    return bounds[iter];
  }
  r = rng_range(rng, 1000U);
  if (r < 450U) {
    return bounds[rng_range(rng, nb)];
  }
  if (r < 980U) {
    return rng_range(rng, 2049U);
  }
  return 4096U;
}

static int fuzz_sha3_shake(const ossl_api_t *api, uint64_t seed, double scale,
                           target_result_t *res, failure_log_t *flog) {
  static const char *const md_names[5] = {
    "SHA3-256", "SHA3-384", "SHA3-512", "SHAKE128", "SHAKE256"
  };
  static const uint32_t fixed_lens[5] = { 32U, 48U, 64U, 0U, 0U };
  const uint64_t per_variant = scale_iters(BASE_ITERS_SHA3_SHAKE / 5ULL, scale);
  const uint64_t total_iters = per_variant * 5ULL;
  void *mds[5] = { NULL, NULL, NULL, NULL, NULL };
  void *ctx = NULL;
  uint8_t *msg = NULL;
  uint8_t *our_oneshot = NULL;
  uint8_t *our_stream = NULL;
  uint8_t *ossl_out = NULL;
  rng_t rng;
  keccak_state_t dst;
  double t0;
  size_t v;

  memset(res, 0, sizeof(*res));
  res->name = "sha3_shake";
  res->iterations = total_iters;
  sha3_256_init(&dst);
  rng_seed(&rng, seed ^ 0x3333333333333333ULL);

  for (v = 0U; v < 5U; v++) {
    mds[v] = api->EVP_MD_fetch(NULL, md_names[v], NULL);
    if (!mds[v]) {
      fprintf(stderr, "fatal: EVP_MD_fetch(%s) failed\n", md_names[v]);
      goto cleanup_fail;
    }
  }
  ctx = api->EVP_MD_CTX_new();
  msg = (uint8_t *)malloc(SHA3_MAX_MSG_LEN);
  our_oneshot = (uint8_t *)malloc(4096U);
  our_stream = (uint8_t *)malloc(4096U);
  ossl_out = (uint8_t *)malloc(4096U);
  if (!ctx || !msg || !our_oneshot || !our_stream || !ossl_out) {
    fprintf(stderr, "fatal: allocation failed in fuzz_sha3_shake\n");
    goto cleanup_fail;
  }

  t0 = now_seconds();

  for (v = 0U; v < 5U; v++) {
    uint64_t it;
    for (it = 0ULL; it < per_variant; it++) {
      uint32_t msg_len = pick_sha3_msg_len(&rng, it);
      uint32_t out_len = (v < 3U) ? fixed_lens[v] : pick_shake_out_len(&rng, it);
      uint8_t dummy[1] = { 0U };
      keccak_state_t kst;
      int ossl_ok = 1;

      rng_bytes(&rng, msg, msg_len);

      /* One-shot + streaming ours */
      if (v == 0U) {
        sha3_256(msg, msg_len, our_oneshot);
        sha3_256_init(&kst);
      } else if (v == 1U) {
        sha3_384(msg, msg_len, our_oneshot);
        sha3_384_init(&kst);
      } else if (v == 2U) {
        sha3_512(msg, msg_len, our_oneshot);
        sha3_512_init(&kst);
      } else if (v == 3U) {
        shake128(msg, msg_len, (out_len > 0U) ? our_oneshot : dummy, out_len);
        shake128_init(&kst);
      } else {
        shake256(msg, msg_len, (out_len > 0U) ? our_oneshot : dummy, out_len);
        shake256_init(&kst);
      }

      absorb_keccak_random_chunks(&kst, &rng, msg, msg_len);
      keccak_finalize(&kst);
      if (v < 3U) {
        keccak_squeeze(&kst, our_stream, out_len);
      } else {
        squeeze_keccak_random_chunks(&kst, &rng, our_stream, out_len);
      }

      /* OpenSSL reference */
      if (api->EVP_DigestInit_ex(ctx, mds[v], NULL) != 1) {
        ossl_ok = 0;
      } else if (msg_len > 0U && api->EVP_DigestUpdate(ctx, msg, msg_len) != 1) {
        ossl_ok = 0;
      } else if (v < 3U) {
        unsigned int md_len = 0U;
        if (api->EVP_DigestFinal_ex(ctx, ossl_out, &md_len) != 1 || md_len != out_len) {
          ossl_ok = 0;
        }
      } else {
        if (api->EVP_DigestFinalXOF(ctx, (out_len > 0U) ? ossl_out : dummy, out_len) != 1) {
          ossl_ok = 0;
        }
      }

      res->valid_checks += 2ULL; /* one-shot vs OpenSSL + streaming vs OpenSSL */
      if (!ossl_ok ||
          (out_len > 0U && (memcmp(our_oneshot, ossl_out, out_len) != 0 ||
                            memcmp(our_stream, ossl_out, out_len) != 0))) {
        record_failure(flog, res,
                       "sha3_shake mismatch alg=%s iter=%" PRIu64 " msg_len=%u out_len=%u ossl_ok=%d",
                       md_names[v], it, msg_len, out_len, ossl_ok);
      }

      digest_absorb_u8(&dst, (uint8_t)v);
      digest_absorb_u64(&dst, (uint64_t)out_len);
      if (out_len > 0U) {
        digest_absorb_chunked(&dst, our_stream, out_len);
      }
    }
  }

  res->elapsed_seconds = now_seconds() - t0;
  res->ops_per_second = (res->elapsed_seconds > 1e-9)
                            ? ((double)total_iters / res->elapsed_seconds)
                            : 0.0;
  keccak_finalize(&dst);
  keccak_squeeze(&dst, res->digest, SHA3_256_DIGEST_LEN);

  api->EVP_MD_CTX_free(ctx);
  for (v = 0U; v < 5U; v++) {
    api->EVP_MD_free(mds[v]);
  }
  free(msg);
  free(our_oneshot);
  free(our_stream);
  free(ossl_out);
  return 0;

cleanup_fail:
  api->EVP_MD_CTX_free(ctx);
  for (v = 0U; v < 5U; v++) {
    if (mds[v]) {
      api->EVP_MD_free(mds[v]);
    }
  }
  free(msg);
  free(our_oneshot);
  free(our_stream);
  free(ossl_out);
  return -1;
}

/* ============================================================================
 * Target 4: SHA-384 (One-Shot + Multi-Chunk Streaming)
 * ============================================================================ */

static uint32_t pick_sha384_msg_len(rng_t *rng, uint64_t iter) {
  static const uint32_t bounds[] = {
    0U, 1U, 111U, 112U, 113U, 127U, 128U, 129U, 255U, 256U, 1024U, 8192U, 65536U
  };
  const uint32_t nb = (uint32_t)(sizeof(bounds) / sizeof(bounds[0]));
  uint32_t r;

  if (iter < (uint64_t)nb) {
    return bounds[iter];
  }
  r = rng_range(rng, 1000U);
  if (r < 400U) {
    return bounds[rng_range(rng, nb - 1U)];
  }
  if (r < 700U) {
    return rng_range(rng, 513U);
  }
  if (r < 996U) {
    return rng_range(rng, 8193U);
  }
  return 65536U;
}

static int fuzz_sha384(const ossl_api_t *api, uint64_t seed, double scale,
                       target_result_t *res, failure_log_t *flog) {
  const uint64_t iters = scale_iters(BASE_ITERS_SHA384, scale);
  void *md = NULL;
  void *ctx = NULL;
  uint8_t *msg = NULL;
  rng_t rng;
  keccak_state_t dst;
  double t0;
  uint64_t it;

  memset(res, 0, sizeof(*res));
  res->name = "sha384";
  res->iterations = iters;
  sha3_256_init(&dst);
  rng_seed(&rng, seed ^ 0x4444444444444444ULL);

  md = api->EVP_MD_fetch(NULL, "SHA384", NULL);
  ctx = api->EVP_MD_CTX_new();
  msg = (uint8_t *)malloc(SHA384_MAX_MSG_LEN);
  if (!md || !ctx || !msg) {
    fprintf(stderr, "fatal: init failed in fuzz_sha384\n");
    api->EVP_MD_CTX_free(ctx);
    api->EVP_MD_free(md);
    free(msg);
    return -1;
  }

  t0 = now_seconds();

  for (it = 0ULL; it < iters; it++) {
    uint32_t msg_len = pick_sha384_msg_len(&rng, it);
    uint8_t our_oneshot[48];
    uint8_t our_stream[48];
    uint8_t ossl_out[48];
    unsigned int md_len = 0U;
    sha384_state_t sst;
    int ossl_ok = 1;

    rng_bytes(&rng, msg, msg_len);

    sha384_hash(msg, msg_len, our_oneshot);
    sha384_init(&sst);
    update_sha384_random_chunks(&sst, &rng, msg, msg_len);
    sha384_final(&sst, our_stream);

    if (api->EVP_DigestInit_ex(ctx, md, NULL) != 1 ||
        (msg_len > 0U && api->EVP_DigestUpdate(ctx, msg, msg_len) != 1) ||
        api->EVP_DigestFinal_ex(ctx, ossl_out, &md_len) != 1 ||
        md_len != 48U) {
      ossl_ok = 0;
    }

    res->valid_checks += 2ULL;
    if (!ossl_ok ||
        memcmp(our_oneshot, ossl_out, 48U) != 0 ||
        memcmp(our_stream, ossl_out, 48U) != 0) {
      record_failure(flog, res,
                     "sha384 mismatch iter=%" PRIu64 " msg_len=%u ossl_ok=%d",
                     it, msg_len, ossl_ok);
    }

    keccak_absorb(&dst, our_stream, 48U);
  }

  res->elapsed_seconds = now_seconds() - t0;
  res->ops_per_second = (res->elapsed_seconds > 1e-9)
                            ? ((double)iters / res->elapsed_seconds)
                            : 0.0;
  keccak_finalize(&dst);
  keccak_squeeze(&dst, res->digest, SHA3_256_DIGEST_LEN);

  api->EVP_MD_CTX_free(ctx);
  api->EVP_MD_free(md);
  free(msg);
  return 0;
}

/* ============================================================================
 * Target 5: HMAC-SHA-384
 * ============================================================================ */

static uint32_t pick_hmac_key_len(rng_t *rng, uint64_t iter) {
  static const uint32_t bounds[] = {
    0U, 1U, 48U, 127U, 128U, 129U, 256U, 4096U
  };
  const uint32_t nb = (uint32_t)(sizeof(bounds) / sizeof(bounds[0]));
  uint32_t r;

  if (iter < (uint64_t)nb) {
    return bounds[iter];
  }
  r = rng_range(rng, 100U);
  if (r < 45U) {
    return bounds[rng_range(rng, nb)];
  }
  if (r < 75U) {
    return rng_range(rng, 257U);
  }
  return rng_range(rng, HMAC_MAX_KEY_LEN + 1U);
}

static uint32_t pick_hmac_msg_len(rng_t *rng, uint64_t iter) {
  static const uint32_t bounds[] = {
    0U, 1U, 111U, 112U, 113U, 127U, 128U, 129U, 255U, 256U, 1024U, 4096U, 8192U
  };
  const uint32_t nb = (uint32_t)(sizeof(bounds) / sizeof(bounds[0]));
  uint32_t r;

  if (iter < (uint64_t)nb) {
    return bounds[iter];
  }
  r = rng_range(rng, 100U);
  if (r < 40U) {
    return bounds[rng_range(rng, nb)];
  }
  if (r < 70U) {
    return rng_range(rng, 513U);
  }
  return rng_range(rng, 8193U);
}

static int fuzz_hmac_sha384(const ossl_api_t *api, uint64_t seed, double scale,
                            target_result_t *res, failure_log_t *flog) {
  const uint64_t iters = scale_iters(BASE_ITERS_HMAC, scale);
  void *mac = NULL;
  void *ctx = NULL;
  uint8_t *key = NULL;
  uint8_t *msg = NULL;
  char digest_name[] = "SHA384";
  ossl_param_t params[2];
  rng_t rng;
  keccak_state_t dst;
  double t0;
  uint64_t it;

  memset(res, 0, sizeof(*res));
  res->name = "hmac_sha384";
  res->iterations = iters;
  sha3_256_init(&dst);
  rng_seed(&rng, seed ^ 0x5555555555555555ULL);

  mac = api->EVP_MAC_fetch(NULL, "HMAC", NULL);
  ctx = mac ? api->EVP_MAC_CTX_new(mac) : NULL;
  key = (uint8_t *)malloc(HMAC_MAX_KEY_LEN);
  msg = (uint8_t *)malloc(8192U);
  if (!mac || !ctx || !key || !msg) {
    fprintf(stderr, "fatal: init failed in fuzz_hmac_sha384\n");
    api->EVP_MAC_CTX_free(ctx);
    api->EVP_MAC_free(mac);
    free(key);
    free(msg);
    return -1;
  }

  params[0] = api->OSSL_PARAM_construct_utf8_string("digest", digest_name, 0U);
  params[1] = api->OSSL_PARAM_construct_end();

  t0 = now_seconds();

  for (it = 0ULL; it < iters; it++) {
    uint32_t key_len = pick_hmac_key_len(&rng, it);
    uint32_t msg_len = pick_hmac_msg_len(&rng, it);
    uint8_t our_mac[48];
    uint8_t ossl_mac[48];
    size_t out_len = 0U;
    int ossl_ok = 1;

    rng_bytes(&rng, key, key_len);
    rng_bytes(&rng, msg, msg_len);

    hmac_sha384(key, key_len, msg, msg_len, our_mac);

    if (api->EVP_MAC_init(ctx, key, key_len, params) != 1 ||
        (msg_len > 0U && api->EVP_MAC_update(ctx, msg, msg_len) != 1) ||
        api->EVP_MAC_final(ctx, ossl_mac, &out_len, sizeof(ossl_mac)) != 1 ||
        out_len != 48U) {
      ossl_ok = 0;
    }

    res->valid_checks++;
    if (!ossl_ok || memcmp(our_mac, ossl_mac, 48U) != 0) {
      record_failure(flog, res,
                     "hmac_sha384 mismatch iter=%" PRIu64 " key_len=%u msg_len=%u ossl_ok=%d",
                     it, key_len, msg_len, ossl_ok);
    }

    keccak_absorb(&dst, our_mac, 48U);
  }

  res->elapsed_seconds = now_seconds() - t0;
  res->ops_per_second = (res->elapsed_seconds > 1e-9)
                            ? ((double)iters / res->elapsed_seconds)
                            : 0.0;
  keccak_finalize(&dst);
  keccak_squeeze(&dst, res->digest, SHA3_256_DIGEST_LEN);

  api->EVP_MAC_CTX_free(ctx);
  api->EVP_MAC_free(mac);
  free(key);
  free(msg);
  return 0;
}

/* ============================================================================
 * Target 6: HKDF-SHA-384 (Extract, Expand, Full + Negative Bound Checks)
 * ============================================================================ */

static uint32_t pick_hkdf_in_len(rng_t *rng, uint64_t iter, uint32_t shift) {
  static const uint32_t bounds[] = {
    0U, 1U, 16U, 32U, 47U, 48U, 49U, 127U, 128U, 129U, 512U, 1024U
  };
  const uint32_t nb = (uint32_t)(sizeof(bounds) / sizeof(bounds[0]));
  uint32_t r;

  if (iter < (uint64_t)nb) {
    return bounds[(iter + shift) % nb];
  }
  r = rng_range(rng, 100U);
  if (r < 45U) {
    return bounds[rng_range(rng, nb)];
  }
  return rng_range(rng, 1025U);
}

static uint32_t pick_hkdf_okm_len(rng_t *rng, uint64_t iter) {
  static const uint32_t bounds[] = {
    0U, 1U, 32U, 47U, 48U, 49U, 95U, 96U, 97U, 256U, 1024U, 4096U, 12240U
  };
  const uint32_t nb = (uint32_t)(sizeof(bounds) / sizeof(bounds[0]));
  uint32_t r;

  if (iter < (uint64_t)nb) {
    return bounds[iter];
  }
  r = rng_range(rng, 1000U);
  if (r < 400U) {
    return bounds[rng_range(rng, nb - 1U)];
  }
  if (r < 750U) {
    return rng_range(rng, 513U);
  }
  if (r < 996U) {
    return rng_range(rng, 4097U);
  }
  return HKDF_MAX_OKM_LEN;
}

static uint32_t pick_hkdf_bad_okm_len(rng_t *rng, uint64_t iter) {
  static const uint32_t bad_bounds[] = { 12241U, 12242U, 16384U, 32768U, 65535U };
  const uint32_t nb = (uint32_t)(sizeof(bad_bounds) / sizeof(bad_bounds[0]));
  if (iter < (uint64_t)nb) {
    return bad_bounds[iter];
  }
  return 12241U + rng_range(rng, 65535U - 12241U + 1U);
}

static int fuzz_hkdf_sha384(const ossl_api_t *api, uint64_t seed, double scale,
                            target_result_t *res, failure_log_t *flog) {
  const uint64_t iters = scale_iters(BASE_ITERS_HKDF, scale);
  void *kdf = NULL;
  void *ctx = NULL;
  uint8_t *salt = NULL;
  uint8_t *ikm = NULL;
  uint8_t *info = NULL;
  uint8_t *our_okm_exp = NULL;
  uint8_t *our_okm_full = NULL;
  uint8_t *ossl_okm_exp = NULL;
  uint8_t *ossl_okm_full = NULL;
  uint8_t *bad_buf = NULL;
  char digest_name[] = "SHA384";
  char mode_extract[] = "EXTRACT_ONLY";
  char mode_expand[] = "EXPAND_ONLY";
  char mode_both[] = "EXTRACT_AND_EXPAND";
  rng_t rng;
  keccak_state_t dst;
  double t0;
  uint64_t it;

  memset(res, 0, sizeof(*res));
  res->name = "hkdf_sha384";
  res->iterations = iters;
  sha3_256_init(&dst);
  rng_seed(&rng, seed ^ 0x6666666666666666ULL);

  kdf = api->EVP_KDF_fetch(NULL, "HKDF", NULL);
  ctx = kdf ? api->EVP_KDF_CTX_new(kdf) : NULL;
  salt = (uint8_t *)malloc(1024U);
  ikm = (uint8_t *)malloc(1024U);
  info = (uint8_t *)malloc(1024U);
  our_okm_exp = (uint8_t *)malloc(HKDF_MAX_OKM_LEN);
  our_okm_full = (uint8_t *)malloc(HKDF_MAX_OKM_LEN);
  ossl_okm_exp = (uint8_t *)malloc(HKDF_MAX_OKM_LEN);
  ossl_okm_full = (uint8_t *)malloc(HKDF_MAX_OKM_LEN);
  bad_buf = (uint8_t *)malloc(65536U);
  if (!kdf || !ctx || !salt || !ikm || !info ||
      !our_okm_exp || !our_okm_full || !ossl_okm_exp || !ossl_okm_full || !bad_buf) {
    fprintf(stderr, "fatal: init failed in fuzz_hkdf_sha384\n");
    api->EVP_KDF_CTX_free(ctx);
    api->EVP_KDF_free(kdf);
    free(salt);
    free(ikm);
    free(info);
    free(our_okm_exp);
    free(our_okm_full);
    free(ossl_okm_exp);
    free(ossl_okm_full);
    free(bad_buf);
    return -1;
  }

  t0 = now_seconds();

  for (it = 0ULL; it < iters; it++) {
    uint32_t salt_len = pick_hkdf_in_len(&rng, it, 0U);
    uint32_t ikm_len = pick_hkdf_in_len(&rng, it, 3U);
    uint32_t info_len = pick_hkdf_in_len(&rng, it, 7U);
    uint32_t okm_len = pick_hkdf_okm_len(&rng, it);
    uint32_t bad_okm_len = pick_hkdf_bad_okm_len(&rng, it);
    uint8_t our_prk[48];
    uint8_t ossl_prk[48];
    ossl_param_t params[6];
    int our_rc_exp;
    int our_rc_full;
    int ossl_rc;

    rng_bytes(&rng, salt, salt_len);
    rng_bytes(&rng, ikm, ikm_len);
    rng_bytes(&rng, info, info_len);

    /* 1. HKDF-Extract comparison (valid for all salt_len, ikm_len >= 0) */
    hkdf_sha384_extract(salt, salt_len, ikm, ikm_len, our_prk);
    api->EVP_KDF_CTX_reset(ctx);
    params[0] = api->OSSL_PARAM_construct_utf8_string("digest", digest_name, 0U);
    params[1] = api->OSSL_PARAM_construct_utf8_string("mode", mode_extract, 0U);
    params[2] = api->OSSL_PARAM_construct_octet_string("salt", salt, salt_len);
    params[3] = api->OSSL_PARAM_construct_octet_string("key", ikm, ikm_len);
    params[4] = api->OSSL_PARAM_construct_end();
    ossl_rc = api->EVP_KDF_derive(ctx, ossl_prk, 48U, params);

    res->valid_checks++;
    if (ossl_rc != 1 || memcmp(our_prk, ossl_prk, 48U) != 0) {
      record_failure(flog, res,
                     "hkdf_sha384 extract mismatch iter=%" PRIu64 " salt=%u ikm=%u ossl_rc=%d",
                     it, salt_len, ikm_len, ossl_rc);
    }
    keccak_absorb(&dst, our_prk, 48U);

    /* 2. HKDF-Expand and Full HKDF comparison */
    if (okm_len == 0U) {
      /* RFC 5869 allows L=0 (empty OKM); OpenSSL 3.5.7 EVP_KDF_derive rejects L=0 */
      uint8_t sentinel_exp = 0xA5U;
      uint8_t sentinel_full = 0x5AU;
      int ossl_rc_exp;
      int ossl_rc_full;

      our_rc_exp = hkdf_sha384_expand(our_prk, info, info_len, &sentinel_exp, 0U);
      our_rc_full = hkdf_sha384(salt, salt_len, ikm, ikm_len, info, info_len, &sentinel_full, 0U);

      api->EVP_KDF_CTX_reset(ctx);
      params[0] = api->OSSL_PARAM_construct_utf8_string("digest", digest_name, 0U);
      params[1] = api->OSSL_PARAM_construct_utf8_string("mode", mode_expand, 0U);
      params[2] = api->OSSL_PARAM_construct_octet_string("key", our_prk, 48U);
      params[3] = api->OSSL_PARAM_construct_octet_string("info", info, info_len);
      params[4] = api->OSSL_PARAM_construct_end();
      ossl_rc_exp = api->EVP_KDF_derive(ctx, bad_buf, 0U, params);
      if (ossl_rc_exp <= 0) {
        api->ERR_clear_error();
      }

      api->EVP_KDF_CTX_reset(ctx);
      params[0] = api->OSSL_PARAM_construct_utf8_string("digest", digest_name, 0U);
      params[1] = api->OSSL_PARAM_construct_utf8_string("mode", mode_both, 0U);
      params[2] = api->OSSL_PARAM_construct_octet_string("salt", salt, salt_len);
      params[3] = api->OSSL_PARAM_construct_octet_string("key", ikm, ikm_len);
      params[4] = api->OSSL_PARAM_construct_octet_string("info", info, info_len);
      params[5] = api->OSSL_PARAM_construct_end();
      ossl_rc_full = api->EVP_KDF_derive(ctx, bad_buf, 0U, params);
      if (ossl_rc_full <= 0) {
        api->ERR_clear_error();
      }

      res->valid_checks += 2ULL;
      if (our_rc_exp != 0 || sentinel_exp != 0xA5U ||
          our_rc_full != 0 || sentinel_full != 0x5AU) {
        record_failure(flog, res,
                       "hkdf_sha384 okm_len=0 mismatch iter=%" PRIu64 " rc_exp=%d rc_full=%d",
                       it, our_rc_exp, our_rc_full);
      }
      digest_absorb_u8(&dst, (uint8_t)((our_rc_exp == 0 && our_rc_full == 0 &&
                                        ossl_rc_exp <= 0 && ossl_rc_full <= 0) ? 1U : 0U));
    } else {
      int ossl_rc_exp;
      int ossl_rc_full;

      our_rc_exp = hkdf_sha384_expand(our_prk, info, info_len, our_okm_exp, okm_len);
      our_rc_full = hkdf_sha384(salt, salt_len, ikm, ikm_len, info, info_len,
                                our_okm_full, okm_len);

      api->EVP_KDF_CTX_reset(ctx);
      params[0] = api->OSSL_PARAM_construct_utf8_string("digest", digest_name, 0U);
      params[1] = api->OSSL_PARAM_construct_utf8_string("mode", mode_expand, 0U);
      params[2] = api->OSSL_PARAM_construct_octet_string("key", our_prk, 48U);
      params[3] = api->OSSL_PARAM_construct_octet_string("info", info, info_len);
      params[4] = api->OSSL_PARAM_construct_end();
      ossl_rc_exp = api->EVP_KDF_derive(ctx, ossl_okm_exp, okm_len, params);

      api->EVP_KDF_CTX_reset(ctx);
      params[0] = api->OSSL_PARAM_construct_utf8_string("digest", digest_name, 0U);
      params[1] = api->OSSL_PARAM_construct_utf8_string("mode", mode_both, 0U);
      params[2] = api->OSSL_PARAM_construct_octet_string("salt", salt, salt_len);
      params[3] = api->OSSL_PARAM_construct_octet_string("key", ikm, ikm_len);
      params[4] = api->OSSL_PARAM_construct_octet_string("info", info, info_len);
      params[5] = api->OSSL_PARAM_construct_end();
      ossl_rc_full = api->EVP_KDF_derive(ctx, ossl_okm_full, okm_len, params);

      res->valid_checks += 2ULL;
      if (our_rc_exp != 0 || ossl_rc_exp != 1 ||
          memcmp(our_okm_exp, ossl_okm_exp, okm_len) != 0) {
        record_failure(flog, res,
                       "hkdf_sha384 expand mismatch iter=%" PRIu64 " info=%u okm=%u our=%d ossl=%d",
                       it, info_len, okm_len, our_rc_exp, ossl_rc_exp);
      }
      if (our_rc_full != 0 || ossl_rc_full != 1 ||
          memcmp(our_okm_full, ossl_okm_full, okm_len) != 0 ||
          memcmp(our_okm_full, our_okm_exp, okm_len) != 0) {
        record_failure(flog, res,
                       "hkdf_sha384 full mismatch iter=%" PRIu64 " salt=%u ikm=%u info=%u okm=%u our=%d ossl=%d",
                       it, salt_len, ikm_len, info_len, okm_len, our_rc_full, ossl_rc_full);
      }
      digest_absorb_chunked(&dst, our_okm_full, okm_len);
    }

    /* 3. Negative bound test: okm_len in 12241..65535 must fail closed */
    {
      int rc_bad_exp = hkdf_sha384_expand(our_prk, info, info_len, bad_buf, bad_okm_len);
      int rc_bad_full = hkdf_sha384(salt, salt_len, ikm, ikm_len, info, info_len,
                                    bad_buf, bad_okm_len);
      int ossl_bad = 0;

      /* Also verify OpenSSL rejects okm_len > 12240 on periodic/boundary iterations */
      if (it < 32ULL || (it % 16ULL) == 0ULL) {
        api->EVP_KDF_CTX_reset(ctx);
        params[0] = api->OSSL_PARAM_construct_utf8_string("digest", digest_name, 0U);
        params[1] = api->OSSL_PARAM_construct_utf8_string("mode", mode_both, 0U);
        params[2] = api->OSSL_PARAM_construct_octet_string("salt", salt, salt_len);
        params[3] = api->OSSL_PARAM_construct_octet_string("key", ikm, ikm_len);
        params[4] = api->OSSL_PARAM_construct_octet_string("info", info, info_len);
        params[5] = api->OSSL_PARAM_construct_end();
        ossl_bad = api->EVP_KDF_derive(ctx, bad_buf, bad_okm_len, params);
        if (ossl_bad <= 0) {
          api->ERR_clear_error();
        }
      }

      res->adversarial_checks++;
      if (rc_bad_exp != -1 || rc_bad_full != -1 || ossl_bad > 0) {
        record_failure(flog, res,
                       "hkdf_sha384 negative okm_len=%u failed iter=%" PRIu64 " exp=%d full=%d ossl=%d",
                       bad_okm_len, it, rc_bad_exp, rc_bad_full, ossl_bad);
      }
      digest_absorb_u8(&dst, (uint8_t)((rc_bad_exp == -1 && rc_bad_full == -1 && ossl_bad <= 0) ? 1U : 0U));
    }
  }

  res->elapsed_seconds = now_seconds() - t0;
  res->ops_per_second = (res->elapsed_seconds > 1e-9)
                            ? ((double)iters / res->elapsed_seconds)
                            : 0.0;
  keccak_finalize(&dst);
  keccak_squeeze(&dst, res->digest, SHA3_256_DIGEST_LEN);

  api->EVP_KDF_CTX_free(ctx);
  api->EVP_KDF_free(kdf);
  free(salt);
  free(ikm);
  free(info);
  free(our_okm_exp);
  free(our_okm_full);
  free(ossl_okm_exp);
  free(ossl_okm_full);
  free(bad_buf);
  return 0;
}

/* ============================================================================
 * CLI Parsing & Main Driver
 * ============================================================================ */

static int parse_u64_arg(const char *s, uint64_t *out) {
  char *end = NULL;
  unsigned long long v;
  if (s == NULL || *s == '\0' || *s == '-') {
    return -1;
  }
  errno = 0;
  v = strtoull(s, &end, 0);
  if (errno != 0 || end == s || *end != '\0') {
    return -1;
  }
  *out = (uint64_t)v;
  return 0;
}

static int parse_double_arg(const char *s, double *out) {
  char *end = NULL;
  double v;
  if (s == NULL || *s == '\0') {
    return -1;
  }
  errno = 0;
  v = strtod(s, &end);
  if (errno != 0 || end == s || *end != '\0' || !(v > 0.0) || !(v <= 1000.0)) {
    return -1;
  }
  *out = v;
  return 0;
}

int main(int argc, char **argv) {
  uint64_t seed = DEFAULT_SEED;
  double scale = 1.0;
  int i;
  ossl_api_t api;
  const char *ossl_ver;
  target_result_t results[NUM_TARGETS];
  failure_log_t flog;
  keccak_state_t verdict_st;
  uint8_t verdict_digest[SHA3_256_DIGEST_LEN];
  char hex_buf[65];
  char seed_str[32];
  uint64_t total_iterations = 0ULL;
  uint64_t total_checks = 0ULL;
  uint64_t total_mismatches = 0ULL;
  double total_t0;
  double total_elapsed;
  size_t t;

  for (i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) {
      if (parse_u64_arg(argv[++i], &seed) != 0) {
        fprintf(stderr, "error: invalid --seed value: %s\n", argv[i]);
        return 1;
      }
    } else if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
      if (parse_double_arg(argv[++i], &scale) != 0) {
        fprintf(stderr, "error: invalid --scale value: %s\n", argv[i]);
        return 1;
      }
    } else {
      fprintf(stderr, "usage: %s [--seed <uint64>] [--scale <float>]\n", argv[0]);
      return 1;
    }
  }

  if (ossl_api_load(&api) != 0) {
    return 1;
  }

  ossl_ver = api.OpenSSL_version(0);
  if (ossl_ver == NULL) {
    ossl_ver = "unknown";
  }

  memset(&flog, 0, sizeof(flog));
  total_t0 = now_seconds();

  if (fuzz_aes256_gcm(&api, seed, scale, &results[0], &flog) != 0 ||
      fuzz_aes_ecb(&api, seed, scale, &results[1], &flog) != 0 ||
      fuzz_sha3_shake(&api, seed, scale, &results[2], &flog) != 0 ||
      fuzz_sha384(&api, seed, scale, &results[3], &flog) != 0 ||
      fuzz_hmac_sha384(&api, seed, scale, &results[4], &flog) != 0 ||
      fuzz_hkdf_sha384(&api, seed, scale, &results[5], &flog) != 0) {
    return 1;
  }

  total_elapsed = now_seconds() - total_t0;

  sha3_256_init(&verdict_st);
  digest_absorb_u64(&verdict_st, seed);
  digest_absorb_u64(&verdict_st, (uint64_t)NUM_TARGETS);
  for (t = 0U; t < NUM_TARGETS; t++) {
    total_iterations += results[t].iterations;
    total_checks += results[t].valid_checks + results[t].adversarial_checks;
    total_mismatches += results[t].mismatches;

    digest_absorb_chunked(&verdict_st, (const uint8_t *)results[t].name,
                          strlen(results[t].name));
    digest_absorb_u64(&verdict_st, results[t].iterations);
    digest_absorb_u64(&verdict_st, results[t].valid_checks);
    digest_absorb_u64(&verdict_st, results[t].adversarial_checks);
    digest_absorb_u64(&verdict_st, results[t].mismatches);
    keccak_absorb(&verdict_st, results[t].digest, SHA3_256_DIGEST_LEN);
  }
  keccak_finalize(&verdict_st);
  keccak_squeeze(&verdict_st, verdict_digest, SHA3_256_DIGEST_LEN);

  (void)snprintf(seed_str, sizeof(seed_str), "0x%016" PRIx64, seed);
  format_hex(verdict_digest, SHA3_256_DIGEST_LEN, hex_buf);

  printf("{\n");
  printf("  \"binary\": \"diff_fuzz_sym_hash\",\n");
  printf("  \"seed\": \"%s\",\n", seed_str);
  printf("  \"scale\": %.6f,\n", scale);
  printf("  \"openssl_version\": ");
  json_print_escaped(ossl_ver);
  printf(",\n");
  printf("  \"total_iterations\": %" PRIu64 ",\n", total_iterations);
  printf("  \"total_checks\": %" PRIu64 ",\n", total_checks);
  printf("  \"total_mismatches\": %" PRIu64 ",\n", total_mismatches);
  printf("  \"elapsed_seconds\": %.6f,\n", total_elapsed);
  printf("  \"verdict_digest\": \"%s\",\n", hex_buf);
  printf("  \"targets\": [\n");
  for (t = 0U; t < NUM_TARGETS; t++) {
    char t_hex[65];
    format_hex(results[t].digest, SHA3_256_DIGEST_LEN, t_hex);
    printf("    {\n");
    printf("      \"name\": \"%s\",\n", results[t].name);
    printf("      \"iterations\": %" PRIu64 ",\n", results[t].iterations);
    printf("      \"valid_checks\": %" PRIu64 ",\n", results[t].valid_checks);
    printf("      \"adversarial_checks\": %" PRIu64 ",\n", results[t].adversarial_checks);
    printf("      \"mismatches\": %" PRIu64 ",\n", results[t].mismatches);
    printf("      \"elapsed_seconds\": %.6f,\n", results[t].elapsed_seconds);
    printf("      \"ops_per_second\": %.2f,\n", results[t].ops_per_second);
    printf("      \"target_digest\": \"%s\"\n", t_hex);
    printf("    }%s\n", (t + 1U < NUM_TARGETS) ? "," : "");
  }
  printf("  ],\n");
  printf("  \"failures\": [");
  if (flog.count > 0U) {
    printf("\n");
    for (t = 0U; t < flog.count; t++) {
      printf("    ");
      json_print_escaped(flog.msgs[t]);
      printf("%s\n", (t + 1U < flog.count) ? "," : "");
    }
    printf("  ");
  }
  printf("]\n");
  printf("}\n");
  fflush(stdout);

  return (total_mismatches == 0ULL) ? 0 : 1;
}
