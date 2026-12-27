/*
 * diff_fuzz_asym_pqc.c -- Differential fuzzer comparing unmodified verified
 * ISO C99 asymmetric & post-quantum cryptographic implementations:
 *   - NIST P-384 / FIPS 186-5 ECDSA (p384-case-study)
 *   - NIST FIPS 203 ML-KEM-1024 (mlkem1024-case-study)
 *   - NIST FIPS 204 ML-DSA-87 (mldsa87-case-study)
 * against OpenSSL 3.5.7 libcrypto.so.3 loaded dynamically via POSIX dlopen.
 *
 * Pure ISO C99 + POSIX.1-2008 (<dlfcn.h>, clock_gettime). Zero OpenSSL header
 * dependencies; compiles cleanly under GCC (-Wall -Wextra -Werror + ASan/UBSan),
 * Clang (-Wall -Wextra -Werror + ASan/UBSan), and CompCert (-fstruct-passing).
 */
#define _POSIX_C_SOURCE 200809L

#include <dlfcn.h>
#include <errno.h>
#include <inttypes.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "p384_ecdsa_spec.h"
#include "mlkem1024_kem_spec.h"
#include "mldsa87_sign_spec.h"
#include "sha384_spec.h"

/* ---- OpenSSL 3.x ABI types and constants (zero header dependency) ---- */

#define OSSL_EVP_PKEY_PUBLIC_KEY 0x86
#define OSSL_EVP_PKEY_KEYPAIR    0x87
#define OSSL_POINT_UNCOMPRESSED  4

typedef struct {
  const char *key;
  unsigned int data_type;
  void *data;
  size_t data_size;
  size_t return_size;
} ossl_param_t;

typedef struct ossl_lib_ctx_st ossl_lib_ctx_t;
typedef struct ossl_param_bld_st ossl_param_bld_t;
typedef struct bignum_st ossl_bignum_t;
typedef struct bn_ctx_st ossl_bn_ctx_t;
typedef struct ec_group_st ossl_ec_group_t;
typedef struct ec_point_st ossl_ec_point_t;
typedef struct ecdsa_sig_st ossl_ecdsa_sig_t;
typedef struct evp_pkey_st ossl_evp_pkey_t;
typedef struct evp_pkey_ctx_st ossl_evp_pkey_ctx_t;
typedef struct evp_md_ctx_st ossl_evp_md_ctx_t;
typedef struct evp_signature_st ossl_evp_signature_t;

typedef const char *(*fn_openssl_version_t)(int);
typedef void (*fn_crypto_free_t)(void *, const char *, int);
typedef void (*fn_err_clear_error_t)(void);
typedef unsigned long (*fn_err_get_error_t)(void);
typedef void (*fn_err_error_string_n_t)(unsigned long, char *, size_t);

typedef ossl_param_t (*fn_param_utf8_t)(const char *, char *, size_t);
typedef ossl_param_t (*fn_param_octet_t)(const char *, void *, size_t);
typedef ossl_param_t (*fn_param_int_t)(const char *, int *);
typedef ossl_param_t (*fn_param_end_t)(void);

typedef ossl_param_bld_t *(*fn_bld_new_t)(void);
typedef void (*fn_bld_free_t)(ossl_param_bld_t *);
typedef int (*fn_bld_push_utf8_t)(ossl_param_bld_t *, const char *,
                                  const char *, size_t);
typedef int (*fn_bld_push_octet_t)(ossl_param_bld_t *, const char *,
                                   const void *, size_t);
typedef int (*fn_bld_push_bn_t)(ossl_param_bld_t *, const char *,
                                const ossl_bignum_t *);
typedef ossl_param_t *(*fn_bld_to_param_t)(ossl_param_bld_t *);
typedef void (*fn_param_free_t)(ossl_param_t *);

typedef ossl_bignum_t *(*fn_bn_bin2bn_t)(const unsigned char *, int,
                                         ossl_bignum_t *);
typedef int (*fn_bn_bn2binpad_t)(const ossl_bignum_t *, unsigned char *, int);
typedef void (*fn_bn_free_t)(ossl_bignum_t *);

typedef int (*fn_obj_txt2nid_t)(const char *);
typedef ossl_ec_group_t *(*fn_ec_group_new_by_curve_name_t)(int);
typedef void (*fn_ec_group_free_t)(ossl_ec_group_t *);
typedef ossl_ec_point_t *(*fn_ec_point_new_t)(const ossl_ec_group_t *);
typedef void (*fn_ec_point_free_t)(ossl_ec_point_t *);
typedef int (*fn_ec_point_mul_t)(const ossl_ec_group_t *, ossl_ec_point_t *,
                                 const ossl_bignum_t *,
                                 const ossl_ec_point_t *,
                                 const ossl_bignum_t *, ossl_bn_ctx_t *);
typedef size_t (*fn_ec_point_point2oct_t)(const ossl_ec_group_t *,
                                          const ossl_ec_point_t *, int,
                                          unsigned char *, size_t,
                                          ossl_bn_ctx_t *);

typedef ossl_ecdsa_sig_t *(*fn_ecdsa_sig_new_t)(void);
typedef void (*fn_ecdsa_sig_free_t)(ossl_ecdsa_sig_t *);
typedef int (*fn_ecdsa_sig_set0_t)(ossl_ecdsa_sig_t *, ossl_bignum_t *,
                                   ossl_bignum_t *);
typedef void (*fn_ecdsa_sig_get0_t)(const ossl_ecdsa_sig_t *,
                                    const ossl_bignum_t **,
                                    const ossl_bignum_t **);
typedef int (*fn_i2d_ecdsa_sig_t)(const ossl_ecdsa_sig_t *, unsigned char **);
typedef ossl_ecdsa_sig_t *(*fn_d2i_ecdsa_sig_t)(ossl_ecdsa_sig_t **,
                                                const unsigned char **, long);

typedef ossl_evp_pkey_ctx_t *(*fn_pkey_ctx_new_from_name_t)(ossl_lib_ctx_t *,
                                                            const char *,
                                                            const char *);
typedef ossl_evp_pkey_ctx_t *(*fn_pkey_ctx_new_from_pkey_t)(ossl_lib_ctx_t *,
                                                            ossl_evp_pkey_t *,
                                                            const char *);
typedef void (*fn_pkey_ctx_free_t)(ossl_evp_pkey_ctx_t *);
typedef int (*fn_pkey_fromdata_init_t)(ossl_evp_pkey_ctx_t *);
typedef int (*fn_pkey_fromdata_t)(ossl_evp_pkey_ctx_t *, ossl_evp_pkey_t **,
                                  int, ossl_param_t *);
typedef void (*fn_pkey_free_t)(ossl_evp_pkey_t *);
typedef int (*fn_pkey_public_check_t)(ossl_evp_pkey_ctx_t *);
typedef int (*fn_pkey_check_t)(ossl_evp_pkey_ctx_t *);
typedef int (*fn_pkey_get_octet_param_t)(const ossl_evp_pkey_t *, const char *,
                                         unsigned char *, size_t, size_t *);

typedef ossl_evp_md_ctx_t *(*fn_md_ctx_new_t)(void);
typedef void (*fn_md_ctx_free_t)(ossl_evp_md_ctx_t *);
typedef int (*fn_digest_sign_init_ex_t)(ossl_evp_md_ctx_t *,
                                        ossl_evp_pkey_ctx_t **, const char *,
                                        ossl_lib_ctx_t *, const char *,
                                        ossl_evp_pkey_t *,
                                        const ossl_param_t *);
typedef int (*fn_digest_sign_t)(ossl_evp_md_ctx_t *, unsigned char *, size_t *,
                                const unsigned char *, size_t);
typedef int (*fn_digest_verify_init_ex_t)(ossl_evp_md_ctx_t *,
                                          ossl_evp_pkey_ctx_t **, const char *,
                                          ossl_lib_ctx_t *, const char *,
                                          ossl_evp_pkey_t *,
                                          const ossl_param_t *);
typedef int (*fn_digest_verify_t)(ossl_evp_md_ctx_t *, const unsigned char *,
                                  size_t, const unsigned char *, size_t);

typedef int (*fn_pkey_encaps_init_t)(ossl_evp_pkey_ctx_t *,
                                     const ossl_param_t *);
typedef int (*fn_pkey_encaps_t)(ossl_evp_pkey_ctx_t *, unsigned char *,
                                size_t *, unsigned char *, size_t *);
typedef int (*fn_pkey_decaps_init_t)(ossl_evp_pkey_ctx_t *,
                                     const ossl_param_t *);
typedef int (*fn_pkey_decaps_t)(ossl_evp_pkey_ctx_t *, unsigned char *,
                                size_t *, const unsigned char *, size_t);

typedef ossl_evp_signature_t *(*fn_sig_fetch_t)(ossl_lib_ctx_t *, const char *,
                                                const char *);
typedef void (*fn_sig_free_t)(ossl_evp_signature_t *);
typedef int (*fn_pkey_sign_msg_init_t)(ossl_evp_pkey_ctx_t *,
                                       ossl_evp_signature_t *,
                                       const ossl_param_t *);
typedef int (*fn_pkey_verify_msg_init_t)(ossl_evp_pkey_ctx_t *,
                                         ossl_evp_signature_t *,
                                         const ossl_param_t *);
typedef int (*fn_pkey_sign_t)(ossl_evp_pkey_ctx_t *, unsigned char *, size_t *,
                              const unsigned char *, size_t);
typedef int (*fn_pkey_verify_t)(ossl_evp_pkey_ctx_t *, const unsigned char *,
                                size_t, const unsigned char *, size_t);

typedef struct {
  void *handle;
  fn_openssl_version_t OpenSSL_version;
  fn_crypto_free_t CRYPTO_free;
  fn_err_clear_error_t ERR_clear_error;
  fn_err_get_error_t ERR_get_error;
  fn_err_error_string_n_t ERR_error_string_n;

  fn_param_utf8_t OSSL_PARAM_construct_utf8_string;
  fn_param_octet_t OSSL_PARAM_construct_octet_string;
  fn_param_int_t OSSL_PARAM_construct_int;
  fn_param_end_t OSSL_PARAM_construct_end;

  fn_bld_new_t OSSL_PARAM_BLD_new;
  fn_bld_free_t OSSL_PARAM_BLD_free;
  fn_bld_push_utf8_t OSSL_PARAM_BLD_push_utf8_string;
  fn_bld_push_octet_t OSSL_PARAM_BLD_push_octet_string;
  fn_bld_push_bn_t OSSL_PARAM_BLD_push_BN;
  fn_bld_to_param_t OSSL_PARAM_BLD_to_param;
  fn_param_free_t OSSL_PARAM_free;

  fn_bn_bin2bn_t BN_bin2bn;
  fn_bn_bn2binpad_t BN_bn2binpad;
  fn_bn_free_t BN_free;

  fn_obj_txt2nid_t OBJ_txt2nid;
  fn_ec_group_new_by_curve_name_t EC_GROUP_new_by_curve_name;
  fn_ec_group_free_t EC_GROUP_free;
  fn_ec_point_new_t EC_POINT_new;
  fn_ec_point_free_t EC_POINT_free;
  fn_ec_point_mul_t EC_POINT_mul;
  fn_ec_point_point2oct_t EC_POINT_point2oct;

  fn_ecdsa_sig_new_t ECDSA_SIG_new;
  fn_ecdsa_sig_free_t ECDSA_SIG_free;
  fn_ecdsa_sig_set0_t ECDSA_SIG_set0;
  fn_ecdsa_sig_get0_t ECDSA_SIG_get0;
  fn_i2d_ecdsa_sig_t i2d_ECDSA_SIG;
  fn_d2i_ecdsa_sig_t d2i_ECDSA_SIG;

  fn_pkey_ctx_new_from_name_t EVP_PKEY_CTX_new_from_name;
  fn_pkey_ctx_new_from_pkey_t EVP_PKEY_CTX_new_from_pkey;
  fn_pkey_ctx_free_t EVP_PKEY_CTX_free;
  fn_pkey_fromdata_init_t EVP_PKEY_fromdata_init;
  fn_pkey_fromdata_t EVP_PKEY_fromdata;
  fn_pkey_free_t EVP_PKEY_free;
  fn_pkey_public_check_t EVP_PKEY_public_check;
  fn_pkey_check_t EVP_PKEY_check;
  fn_pkey_get_octet_param_t EVP_PKEY_get_octet_string_param;

  fn_md_ctx_new_t EVP_MD_CTX_new;
  fn_md_ctx_free_t EVP_MD_CTX_free;
  fn_digest_sign_init_ex_t EVP_DigestSignInit_ex;
  fn_digest_sign_t EVP_DigestSign;
  fn_digest_verify_init_ex_t EVP_DigestVerifyInit_ex;
  fn_digest_verify_t EVP_DigestVerify;

  fn_pkey_encaps_init_t EVP_PKEY_encapsulate_init;
  fn_pkey_encaps_t EVP_PKEY_encapsulate;
  fn_pkey_decaps_init_t EVP_PKEY_decapsulate_init;
  fn_pkey_decaps_t EVP_PKEY_decapsulate;

  fn_sig_fetch_t EVP_SIGNATURE_fetch;
  fn_sig_free_t EVP_SIGNATURE_free;
  fn_pkey_sign_msg_init_t EVP_PKEY_sign_message_init;
  fn_pkey_verify_msg_init_t EVP_PKEY_verify_message_init;
  fn_pkey_sign_t EVP_PKEY_sign;
  fn_pkey_verify_t EVP_PKEY_verify;
} ossl_api_t;

static int load_symbol(void *handle, const char *name, void *dst_fn_ptr) {
  void *sym = dlsym(handle, name);
  if (sym == NULL) {
    fprintf(stderr, "fatal: missing libcrypto symbol: %s (%s)\n", name,
            dlerror());
    return -1;
  }
  memcpy(dst_fn_ptr, &sym, sizeof(sym));
  return 0;
}

#define LOAD_OSSL(api, sym)                                                    \
  do {                                                                         \
    if (load_symbol((api)->handle, #sym, &(api)->sym) != 0) {                  \
      return -1;                                                               \
    }                                                                          \
  } while (0)

static int ossl_load(ossl_api_t *api) {
  static const char *const CANDIDATES[] = {
    "/usr/lib/x86_64-linux-gnu/libcrypto.so.3",
    "libcrypto.so.3"
  };
  size_t i;

  memset(api, 0, sizeof(*api));
  for (i = 0U; i < (sizeof(CANDIDATES) / sizeof(CANDIDATES[0])); i++) {
    api->handle = dlopen(CANDIDATES[i], RTLD_LAZY | RTLD_LOCAL);
    if (api->handle != NULL) {
      break;
    }
  }
  if (api->handle == NULL) {
    fprintf(stderr, "fatal: dlopen(libcrypto.so.3) failed: %s\n", dlerror());
    return -1;
  }

  LOAD_OSSL(api, OpenSSL_version);
  LOAD_OSSL(api, CRYPTO_free);
  LOAD_OSSL(api, ERR_clear_error);
  LOAD_OSSL(api, ERR_get_error);
  LOAD_OSSL(api, ERR_error_string_n);

  LOAD_OSSL(api, OSSL_PARAM_construct_utf8_string);
  LOAD_OSSL(api, OSSL_PARAM_construct_octet_string);
  LOAD_OSSL(api, OSSL_PARAM_construct_int);
  LOAD_OSSL(api, OSSL_PARAM_construct_end);

  LOAD_OSSL(api, OSSL_PARAM_BLD_new);
  LOAD_OSSL(api, OSSL_PARAM_BLD_free);
  LOAD_OSSL(api, OSSL_PARAM_BLD_push_utf8_string);
  LOAD_OSSL(api, OSSL_PARAM_BLD_push_octet_string);
  LOAD_OSSL(api, OSSL_PARAM_BLD_push_BN);
  LOAD_OSSL(api, OSSL_PARAM_BLD_to_param);
  LOAD_OSSL(api, OSSL_PARAM_free);

  LOAD_OSSL(api, BN_bin2bn);
  LOAD_OSSL(api, BN_bn2binpad);
  LOAD_OSSL(api, BN_free);

  LOAD_OSSL(api, OBJ_txt2nid);
  LOAD_OSSL(api, EC_GROUP_new_by_curve_name);
  LOAD_OSSL(api, EC_GROUP_free);
  LOAD_OSSL(api, EC_POINT_new);
  LOAD_OSSL(api, EC_POINT_free);
  LOAD_OSSL(api, EC_POINT_mul);
  LOAD_OSSL(api, EC_POINT_point2oct);

  LOAD_OSSL(api, ECDSA_SIG_new);
  LOAD_OSSL(api, ECDSA_SIG_free);
  LOAD_OSSL(api, ECDSA_SIG_set0);
  LOAD_OSSL(api, ECDSA_SIG_get0);
  LOAD_OSSL(api, i2d_ECDSA_SIG);
  LOAD_OSSL(api, d2i_ECDSA_SIG);

  LOAD_OSSL(api, EVP_PKEY_CTX_new_from_name);
  LOAD_OSSL(api, EVP_PKEY_CTX_new_from_pkey);
  LOAD_OSSL(api, EVP_PKEY_CTX_free);
  LOAD_OSSL(api, EVP_PKEY_fromdata_init);
  LOAD_OSSL(api, EVP_PKEY_fromdata);
  LOAD_OSSL(api, EVP_PKEY_free);
  LOAD_OSSL(api, EVP_PKEY_public_check);
  LOAD_OSSL(api, EVP_PKEY_check);
  LOAD_OSSL(api, EVP_PKEY_get_octet_string_param);

  LOAD_OSSL(api, EVP_MD_CTX_new);
  LOAD_OSSL(api, EVP_MD_CTX_free);
  LOAD_OSSL(api, EVP_DigestSignInit_ex);
  LOAD_OSSL(api, EVP_DigestSign);
  LOAD_OSSL(api, EVP_DigestVerifyInit_ex);
  LOAD_OSSL(api, EVP_DigestVerify);

  LOAD_OSSL(api, EVP_PKEY_encapsulate_init);
  LOAD_OSSL(api, EVP_PKEY_encapsulate);
  LOAD_OSSL(api, EVP_PKEY_decapsulate_init);
  LOAD_OSSL(api, EVP_PKEY_decapsulate);

  LOAD_OSSL(api, EVP_SIGNATURE_fetch);
  LOAD_OSSL(api, EVP_SIGNATURE_free);
  LOAD_OSSL(api, EVP_PKEY_sign_message_init);
  LOAD_OSSL(api, EVP_PKEY_verify_message_init);
  LOAD_OSSL(api, EVP_PKEY_sign);
  LOAD_OSSL(api, EVP_PKEY_verify);

  return 0;
}

/* ---- Deterministic PRNG: SplitMix64 + xoshiro256** ---- */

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

static uint64_t rng_rotl(uint64_t x, unsigned int k) {
  return (x << k) | (x >> (64U - k));
}

static uint64_t rng_u64(rng_t *rng) {
  const uint64_t result = rng_rotl(rng->s[1] * 5ULL, 7U) * 9ULL;
  const uint64_t t = rng->s[1] << 17;

  rng->s[2] ^= rng->s[0];
  rng->s[3] ^= rng->s[1];
  rng->s[1] ^= rng->s[2];
  rng->s[0] ^= rng->s[3];
  rng->s[2] ^= t;
  rng->s[3] = rng_rotl(rng->s[3], 45U);
  return result;
}

static void rng_bytes(rng_t *rng, uint8_t *out, size_t len) {
  size_t i = 0U;
  while (i + 8U <= len) {
    uint64_t v = rng_u64(rng);
    out[i + 0U] = (uint8_t)(v);
    out[i + 1U] = (uint8_t)(v >> 8);
    out[i + 2U] = (uint8_t)(v >> 16);
    out[i + 3U] = (uint8_t)(v >> 24);
    out[i + 4U] = (uint8_t)(v >> 32);
    out[i + 5U] = (uint8_t)(v >> 40);
    out[i + 6U] = (uint8_t)(v >> 48);
    out[i + 7U] = (uint8_t)(v >> 56);
    i += 8U;
  }
  if (i < len) {
    uint64_t v = rng_u64(rng);
    while (i < len) {
      out[i] = (uint8_t)(v & 0xFFU);
      v >>= 8;
      i++;
    }
  }
}

/* ---- Deterministic SHA3-256 digest accumulator ---- */

static void digest_absorb(keccak_state_t *st, const uint8_t *buf, size_t len) {
  size_t off = 0U;
  while (off < len) {
    size_t chunk = len - off;
    if (chunk > 4096U) {
      chunk = 4096U;
    }
    keccak_absorb(st, buf + off, (uint32_t)chunk);
    off += chunk;
  }
}

static void digest_u8(keccak_state_t *st, uint8_t v) {
  keccak_absorb(st, &v, 1U);
}

static void digest_u64(keccak_state_t *st, uint64_t v) {
  uint8_t b[8];
  b[0] = (uint8_t)(v);
  b[1] = (uint8_t)(v >> 8);
  b[2] = (uint8_t)(v >> 16);
  b[3] = (uint8_t)(v >> 24);
  b[4] = (uint8_t)(v >> 32);
  b[5] = (uint8_t)(v >> 40);
  b[6] = (uint8_t)(v >> 48);
  b[7] = (uint8_t)(v >> 56);
  keccak_absorb(st, b, 8U);
}

static void digest_str(keccak_state_t *st, const char *s) {
  size_t n = strlen(s);
  digest_absorb(st, (const uint8_t *)s, n);
}

static void bytes_to_hex(const uint8_t *in, size_t len, char *out) {
  static const char HEX[] = "0123456789abcdef";
  size_t i;
  for (i = 0U; i < len; i++) {
    out[2U * i] = HEX[(in[i] >> 4) & 0x0FU];
    out[2U * i + 1U] = HEX[in[i] & 0x0FU];
  }
  out[2U * len] = '\0';
}

static double now_seconds(void) {
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
    return 0.0;
  }
  return (double)ts.tv_sec + ((double)ts.tv_nsec * 1e-9);
}

/* ---- Failure log & per-target stats ---- */

#define MAX_FAILURES 64U

typedef struct {
  char target[32];
  uint64_t iteration;
  char check[64];
  char detail[256];
} failure_rec_t;

typedef struct {
  const char *name;
  uint64_t iterations;
  uint64_t valid_checks;
  uint64_t adversarial_checks;
  uint64_t mismatches;
  double elapsed_seconds;
  double ops_per_second;
  uint8_t digest[32];
  char digest_hex[65];
} target_stats_t;

typedef struct {
  failure_rec_t recs[MAX_FAILURES];
  size_t count;
} failure_log_t;

static void record_failure(failure_log_t *log, target_stats_t *st,
                           uint64_t iter, const char *check,
                           const char *detail) {
  st->mismatches++;
  if (log->count < MAX_FAILURES) {
    failure_rec_t *r = &log->recs[log->count++];
    snprintf(r->target, sizeof(r->target), "%s", st->name);
    r->iteration = iter;
    snprintf(r->check, sizeof(r->check), "%s", check);
    snprintf(r->detail, sizeof(r->detail), "%s", detail);
  }
}

static void ossl_last_error_str(const ossl_api_t *api, char *buf,
                                size_t buflen) {
  unsigned long err = api->ERR_get_error();
  if (err == 0UL) {
    snprintf(buf, buflen, "no_openssl_error");
  } else {
    api->ERR_error_string_n(err, buf, buflen);
  }
  api->ERR_clear_error();
}

/* ---- P-384 helpers ---- */

static p384_sc_t bytes48_to_sc_raw(const uint8_t b[48]) {
  p384_sc_t sc;
  uint32_t i;
  for (i = 0U; i < 12U; i++) {
    uint32_t off = 44U - (i * 4U);
    sc.w[i] = ((uint32_t)b[off] << 24) |
              ((uint32_t)b[off + 1U] << 16) |
              ((uint32_t)b[off + 2U] << 8) |
              ((uint32_t)b[off + 3U]);
  }
  return sc;
}

static p384_fe_t bytes48_to_fe_raw(const uint8_t b[48]) {
  p384_fe_t fe;
  uint32_t i;
  for (i = 0U; i < 12U; i++) {
    uint32_t off = 44U - (i * 4U);
    fe.w[i] = ((uint32_t)b[off] << 24) |
              ((uint32_t)b[off + 1U] << 16) |
              ((uint32_t)b[off + 2U] << 8) |
              ((uint32_t)b[off + 3U]);
  }
  return fe;
}

static void sc_raw_to_bytes48(p384_sc_t sc, uint8_t b[48]) {
  uint32_t i;
  for (i = 0U; i < 12U; i++) {
    uint32_t off = 44U - (i * 4U);
    uint32_t v = sc.w[i];
    b[off]      = (uint8_t)(v >> 24);
    b[off + 1U] = (uint8_t)(v >> 16);
    b[off + 2U] = (uint8_t)(v >> 8);
    b[off + 3U] = (uint8_t)(v);
  }
}

static void fe_raw_to_bytes48(p384_fe_t fe, uint8_t b[48]) {
  uint32_t i;
  for (i = 0U; i < 12U; i++) {
    uint32_t off = 44U - (i * 4U);
    uint32_t v = fe.w[i];
    b[off]      = (uint8_t)(v >> 24);
    b[off + 1U] = (uint8_t)(v >> 16);
    b[off + 2U] = (uint8_t)(v >> 8);
    b[off + 3U] = (uint8_t)(v);
  }
}

static int fe_is_canonical_raw(p384_fe_t a) {
  static const p384_fe_t P = P384_P_INIT;
  int i;
  for (i = 11; i >= 0; i--) {
    if (a.w[i] < P.w[i]) {
      return 1;
    }
    if (a.w[i] > P.w[i]) {
      return 0;
    }
  }
  return 0;
}

static int our_validate_sec1_uncompressed(const uint8_t pub97[97]) {
  p384_affine_t aff;
  if (pub97[0] != 0x04U) {
    return 0;
  }
  aff.x = bytes48_to_fe_raw(pub97 + 1U);
  aff.y = bytes48_to_fe_raw(pub97 + 49U);
  if (!fe_is_canonical_raw(aff.x) || !fe_is_canonical_raw(aff.y)) {
    return 0;
  }
  return (p384_ec_is_point_affine(aff) == 1U) ? 1 : 0;
}

static p384_sc_t sample_nonzero_scalar(rng_t *rng, uint64_t iter, int is_k) {
  static const p384_sc_t N = P384_N_INIT;
  p384_sc_t sc;

  if (iter == 0U) {
    return p384_sc_one();
  }
  if (iter == 1U) {
    sc = N;
    sc.w[0] -= 1U; /* n - 1 */
    return sc;
  }
  if (iter == 2U) {
    sc = p384_sc_one();
    sc.w[0] = is_k ? 3U : 2U;
    return sc;
  }
  if (iter == 3U) {
    sc = N;
    sc.w[0] -= (is_k ? 2U : 3U);
    return sc;
  }

  for (;;) {
    p384_bytes48_t raw;
    rng_bytes(rng, raw.b, 48U);
    if ((iter % 16U) == 4U) {
      /* Exercise leading zero bytes in big-endian scalar encoding */
      raw.b[0] = 0U;
      raw.b[1] = 0U;
      raw.b[2] = 0U;
    }
    sc = p384_sc_from_bytes_mod_n(raw);
    if (p384_sc_is_zero(sc) == 0U) {
      return sc;
    }
  }
}

static int ossl_ec_import_keypair(const ossl_api_t *api,
                                  const uint8_t pub97[97],
                                  const uint8_t d48[48],
                                  ossl_evp_pkey_t **out_pkey) {
  ossl_bignum_t *bn_d = NULL;
  ossl_param_bld_t *bld = NULL;
  ossl_param_t *params = NULL;
  ossl_evp_pkey_ctx_t *ctx = NULL;
  ossl_evp_pkey_t *pkey = NULL;
  int ok = 0;

  *out_pkey = NULL;
  bn_d = api->BN_bin2bn(d48, 48, NULL);
  bld = api->OSSL_PARAM_BLD_new();
  if (bn_d == NULL || bld == NULL) {
    goto cleanup;
  }
  if (api->OSSL_PARAM_BLD_push_utf8_string(bld, "group", "secp384r1", 0U) != 1 ||
      api->OSSL_PARAM_BLD_push_octet_string(bld, "pub", pub97, 97U) != 1 ||
      api->OSSL_PARAM_BLD_push_BN(bld, "priv", bn_d) != 1) {
    goto cleanup;
  }
  params = api->OSSL_PARAM_BLD_to_param(bld);
  ctx = api->EVP_PKEY_CTX_new_from_name(NULL, "EC", NULL);
  if (params == NULL || ctx == NULL) {
    goto cleanup;
  }
  if (api->EVP_PKEY_fromdata_init(ctx) != 1 ||
      api->EVP_PKEY_fromdata(ctx, &pkey, OSSL_EVP_PKEY_KEYPAIR, params) != 1 ||
      pkey == NULL) {
    goto cleanup;
  }
  *out_pkey = pkey;
  pkey = NULL;
  ok = 1;

cleanup:
  if (pkey != NULL) {
    api->EVP_PKEY_free(pkey);
  }
  if (ctx != NULL) {
    api->EVP_PKEY_CTX_free(ctx);
  }
  if (params != NULL) {
    api->OSSL_PARAM_free(params);
  }
  if (bld != NULL) {
    api->OSSL_PARAM_BLD_free(bld);
  }
  if (bn_d != NULL) {
    api->BN_free(bn_d);
  }
  return ok;
}

static int ossl_ec_import_pubkey(const ossl_api_t *api,
                                 const uint8_t pub97[97],
                                 ossl_evp_pkey_t **out_pkey) {
  ossl_param_bld_t *bld = NULL;
  ossl_param_t *params = NULL;
  ossl_evp_pkey_ctx_t *ctx = NULL;
  ossl_evp_pkey_t *pkey = NULL;
  int ok = 0;

  *out_pkey = NULL;
  bld = api->OSSL_PARAM_BLD_new();
  if (bld == NULL) {
    goto cleanup;
  }
  if (api->OSSL_PARAM_BLD_push_utf8_string(bld, "group", "secp384r1", 0U) != 1 ||
      api->OSSL_PARAM_BLD_push_octet_string(bld, "pub", pub97, 97U) != 1) {
    goto cleanup;
  }
  params = api->OSSL_PARAM_BLD_to_param(bld);
  ctx = api->EVP_PKEY_CTX_new_from_name(NULL, "EC", NULL);
  if (params == NULL || ctx == NULL) {
    goto cleanup;
  }
  if (api->EVP_PKEY_fromdata_init(ctx) != 1 ||
      api->EVP_PKEY_fromdata(ctx, &pkey, OSSL_EVP_PKEY_PUBLIC_KEY, params) != 1 ||
      pkey == NULL) {
    goto cleanup;
  }
  *out_pkey = pkey;
  pkey = NULL;
  ok = 1;

cleanup:
  if (pkey != NULL) {
    api->EVP_PKEY_free(pkey);
  }
  if (ctx != NULL) {
    api->EVP_PKEY_CTX_free(ctx);
  }
  if (params != NULL) {
    api->OSSL_PARAM_free(params);
  }
  if (bld != NULL) {
    api->OSSL_PARAM_BLD_free(bld);
  }
  return ok;
}

static int ossl_ec_check_pubkey(const ossl_api_t *api,
                                const uint8_t pub97[97]) {
  ossl_evp_pkey_t *pkey = NULL;
  ossl_evp_pkey_ctx_t *cctx = NULL;
  int rc = 0;

  if (!ossl_ec_import_pubkey(api, pub97, &pkey)) {
    api->ERR_clear_error();
    return 0;
  }
  cctx = api->EVP_PKEY_CTX_new_from_pkey(NULL, pkey, NULL);
  if (cctx != NULL) {
    rc = (api->EVP_PKEY_public_check(cctx) == 1) ? 1 : 0;
    api->EVP_PKEY_CTX_free(cctx);
  }
  api->EVP_PKEY_free(pkey);
  api->ERR_clear_error();
  return rc;
}

static int ossl_encode_ecdsa_der(const ossl_api_t *api,
                                 const uint8_t r48[48],
                                 const uint8_t s48[48],
                                 uint8_t **out_der,
                                 size_t *out_len) {
  ossl_ecdsa_sig_t *esig = NULL;
  ossl_bignum_t *bn_r = NULL;
  ossl_bignum_t *bn_s = NULL;
  unsigned char *der = NULL;
  int der_len = 0;

  *out_der = NULL;
  *out_len = 0U;
  esig = api->ECDSA_SIG_new();
  bn_r = api->BN_bin2bn(r48, 48, NULL);
  bn_s = api->BN_bin2bn(s48, 48, NULL);
  if (esig == NULL || bn_r == NULL || bn_s == NULL) {
    if (bn_r != NULL) api->BN_free(bn_r);
    if (bn_s != NULL) api->BN_free(bn_s);
    if (esig != NULL) api->ECDSA_SIG_free(esig);
    return 0;
  }
  if (api->ECDSA_SIG_set0(esig, bn_r, bn_s) != 1) {
    api->BN_free(bn_r);
    api->BN_free(bn_s);
    api->ECDSA_SIG_free(esig);
    return 0;
  }
  der_len = api->i2d_ECDSA_SIG(esig, &der);
  api->ECDSA_SIG_free(esig);
  if (der_len <= 0 || der == NULL) {
    return 0;
  }
  *out_der = der;
  *out_len = (size_t)der_len;
  return 1;
}

static int ossl_ecdsa_verify_der(const ossl_api_t *api,
                                 ossl_evp_pkey_t *pkey,
                                 const char *md_name,
                                 const uint8_t *msg,
                                 size_t msg_len,
                                 const uint8_t *der,
                                 size_t der_len) {
  ossl_evp_md_ctx_t *mctx = api->EVP_MD_CTX_new();
  int ok = 0;
  if (mctx == NULL) {
    return 0;
  }
  if (api->EVP_DigestVerifyInit_ex(mctx, NULL, md_name, NULL, NULL, pkey,
                                   NULL) == 1) {
    if (api->EVP_DigestVerify(mctx, der, der_len, msg, msg_len) == 1) {
      ok = 1;
    }
  }
  api->EVP_MD_CTX_free(mctx);
  api->ERR_clear_error();
  return ok;
}

/* ---- Target 1: ECDSA P-384 ---- */

static void fuzz_ecdsa_p384(const ossl_api_t *api, uint64_t seed,
                            uint64_t iterations, target_stats_t *st,
                            failure_log_t *log) {
  static uint8_t msg[2049];
  static const size_t BOUNDARY_LENS[] = {
    0U, 1U, 47U, 48U, 49U, 103U, 104U, 105U, 127U, 128U, 129U, 2048U
  };
  rng_t rng;
  keccak_state_t hst;
  int nid;
  ossl_ec_group_t *grp = NULL;
  ossl_ec_point_t *pt = NULL;
  double t0 = now_seconds();
  uint64_t iter;

  memset(st, 0, sizeof(*st));
  st->name = "ecdsa_p384";
  st->iterations = iterations;

  rng_seed(&rng, seed ^ 0xec384d1ff0000001ULL);
  sha3_256_init(&hst);
  digest_str(&hst, "ecdsa_p384:");
  digest_u64(&hst, seed);
  digest_u64(&hst, iterations);

  nid = api->OBJ_txt2nid("secp384r1");
  grp = api->EC_GROUP_new_by_curve_name(nid);
  pt = (grp != NULL) ? api->EC_POINT_new(grp) : NULL;
  if (grp == NULL || pt == NULL) {
    record_failure(log, st, 0U, "ec_group_setup",
                   "failed to initialize OpenSSL secp384r1 EC_GROUP");
    goto finish;
  }

  for (iter = 0U; iter < iterations; iter++) {
    p384_sc_t d = sample_nonzero_scalar(&rng, iter, 0);
    p384_sc_t k = sample_nonzero_scalar(&rng, iter, 1);
    p384_bytes48_t d_bytes = p384_sc_to_bytes(d);
    p384_point_t q_ct = p384_private_to_public_ct(d);
    p384_point_t q_var = p384_private_to_public(d);
    p384_affine_opt_t q_ct_aff = p384_ec_affinify(q_ct);
    p384_affine_opt_t q_var_aff = p384_ec_affinify(q_var);
    uint8_t pub97[97];
    uint8_t ossl_pub97[97];
    p384_bytes48_t qx_bytes;
    p384_bytes48_t qy_bytes;
    p384_compressed_t q_comp;
    p384_affine_opt_t q_decomp;
    ossl_bignum_t *bn_d = NULL;
    ossl_evp_pkey_t *pkey = NULL;
    ossl_evp_pkey_ctx_t *chk_ctx = NULL;
    size_t msg_len;
    int use_sha3 = (int)(iter & 1U);
    const char *md_name = use_sha3 ? "SHA3-384" : "SHA384";
    p384_bytes48_t digest;
    p384_sig_opt_t sig_opt;
    uint8_t r48[48];
    uint8_t s48[48];
    uint8_t *der = NULL;
    size_t der_len = 0U;

    /* 1. Public key parity (CT vs var-time, compression roundtrip, OpenSSL d*G) */
    st->valid_checks++;
    if (q_ct_aff.ok != 1U || q_var_aff.ok != 1U ||
        p384_fe_eq(q_ct_aff.pt.x, q_var_aff.pt.x) != 1U ||
        p384_fe_eq(q_ct_aff.pt.y, q_var_aff.pt.y) != 1U ||
        p384_ec_is_point_affine(q_ct_aff.pt) != 1U) {
      record_failure(log, st, iter, "pubkey_ct_vs_var",
                     "CT vs var-time public key mismatch or off-curve");
      continue;
    }

    if (iter < 64U || (iter % 4U) == 0U) {
      q_comp = p384_ec_compress(q_ct_aff.pt);
      q_decomp = p384_ec_decompress(q_comp);
      st->valid_checks++;
      if (q_decomp.ok != 1U ||
          p384_fe_eq(q_decomp.pt.x, q_ct_aff.pt.x) != 1U ||
          p384_fe_eq(q_decomp.pt.y, q_ct_aff.pt.y) != 1U) {
        record_failure(log, st, iter, "pubkey_compress_roundtrip",
                       "compress/decompress roundtrip failed");
        continue;
      }
    }

    qx_bytes = p384_fe_to_bytes(q_ct_aff.pt.x);
    qy_bytes = p384_fe_to_bytes(q_ct_aff.pt.y);
    pub97[0] = 0x04U;
    memcpy(pub97 + 1U, qx_bytes.b, 48U);
    memcpy(pub97 + 49U, qy_bytes.b, 48U);

    bn_d = api->BN_bin2bn(d_bytes.b, 48, NULL);
    st->valid_checks++;
    if (bn_d == NULL ||
        api->EC_POINT_mul(grp, pt, bn_d, NULL, NULL, NULL) != 1 ||
        api->EC_POINT_point2oct(grp, pt, OSSL_POINT_UNCOMPRESSED,
                                ossl_pub97, 97U, NULL) != 97U ||
        memcmp(pub97, ossl_pub97, 97U) != 0) {
      record_failure(log, st, iter, "pubkey_ossl_derivation",
                     "OpenSSL EC_POINT_mul(d*G) mismatch vs our Q");
      if (bn_d != NULL) api->BN_free(bn_d);
      continue;
    }
    api->BN_free(bn_d);

    st->valid_checks++;
    if (!ossl_ec_import_keypair(api, pub97, d_bytes.b, &pkey)) {
      char errbuf[192];
      ossl_last_error_str(api, errbuf, sizeof(errbuf));
      record_failure(log, st, iter, "ossl_keypair_import", errbuf);
      continue;
    }
    chk_ctx = api->EVP_PKEY_CTX_new_from_pkey(NULL, pkey, NULL);
    st->valid_checks++;
    if (chk_ctx == NULL ||
        api->EVP_PKEY_public_check(chk_ctx) != 1 ||
        api->EVP_PKEY_check(chk_ctx) != 1) {
      char errbuf[192];
      ossl_last_error_str(api, errbuf, sizeof(errbuf));
      record_failure(log, st, iter, "ossl_pkey_check", errbuf);
      if (chk_ctx != NULL) api->EVP_PKEY_CTX_free(chk_ctx);
      api->EVP_PKEY_free(pkey);
      continue;
    }
    api->EVP_PKEY_CTX_free(chk_ctx);
    digest_absorb(&hst, pub97, 97U);
    digest_u8(&hst, 1U);

    /* 2. Generate message and compute digest (alternating SHA2-384 / SHA3-384) */
    if (iter < (sizeof(BOUNDARY_LENS) / sizeof(BOUNDARY_LENS[0]))) {
      msg_len = BOUNDARY_LENS[iter];
    } else {
      msg_len = (size_t)(rng_u64(&rng) % 2049ULL);
    }
    if (msg_len > 0U) {
      rng_bytes(&rng, msg, msg_len);
    }
    if (use_sha3) {
      sha3_384(msg, (uint32_t)msg_len, digest.b);
    } else {
      sha384_hash(msg, (uint32_t)msg_len, digest.b);
    }

    /* 3. Direction 1: ours sign -> OpenSSL verify */
    sig_opt = p384_ecdsa_sign_digest_ct(digest, d, k);
    while (sig_opt.ok != 1U) {
      k = sample_nonzero_scalar(&rng, iter + 100U, 1);
      sig_opt = p384_ecdsa_sign_digest_ct(digest, d, k);
    }
    if (iter < 64U) {
      p384_sig_opt_t sig_var = p384_ecdsa_sign_digest(digest, d, k);
      st->valid_checks++;
      if (sig_var.ok != 1U ||
          p384_sc_eq(sig_var.sig.r, sig_opt.sig.r) != 1U ||
          p384_sc_eq(sig_var.sig.s, sig_opt.sig.s) != 1U) {
        record_failure(log, st, iter, "sign_ct_vs_var",
                       "CT vs var-time ECDSA sign mismatch");
        api->EVP_PKEY_free(pkey);
        continue;
      }
    }

    sc_raw_to_bytes48(sig_opt.sig.r, r48);
    sc_raw_to_bytes48(sig_opt.sig.s, s48);
    digest_absorb(&hst, r48, 48U);
    digest_absorb(&hst, s48, 48U);

    if (iter < 64U || (iter % 8U) == 0U) {
      st->valid_checks++;
      if (p384_ecdsa_verify_digest(digest, sig_opt.sig, q_ct) != 1U) {
        record_failure(log, st, iter, "ours_self_verify",
                       "our verify rejected our own signature");
        api->EVP_PKEY_free(pkey);
        continue;
      }
    }

    st->valid_checks++;
    if (!ossl_encode_ecdsa_der(api, r48, s48, &der, &der_len) ||
        !ossl_ecdsa_verify_der(api, pkey, md_name, msg, msg_len, der, der_len)) {
      record_failure(log, st, iter, "ours_to_ossl_verify",
                     "OpenSSL EVP_DigestVerify rejected our ECDSA signature");
      if (der != NULL) api->CRYPTO_free(der, __FILE__, __LINE__);
      api->EVP_PKEY_free(pkey);
      continue;
    }
    digest_u8(&hst, 1U);

    /* 4. Direction 2: OpenSSL sign -> ours verify */
    {
      ossl_evp_md_ctx_t *sctx = api->EVP_MD_CTX_new();
      uint8_t ossl_der[128];
      size_t ossl_der_len = sizeof(ossl_der);
      const unsigned char *p_der = NULL;
      ossl_ecdsa_sig_t *esig = NULL;
      const ossl_bignum_t *bn_r = NULL;
      const ossl_bignum_t *bn_s = NULL;
      uint8_t or48[48];
      uint8_t os48[48];
      p384_sig_t ossl_sig;
      int dir2_ok = 0;

      st->valid_checks++;
      if (sctx != NULL &&
          api->EVP_DigestSignInit_ex(sctx, NULL, md_name, NULL, NULL, pkey,
                                     NULL) == 1 &&
          api->EVP_DigestSign(sctx, ossl_der, &ossl_der_len, msg, msg_len) == 1) {
        p_der = ossl_der;
        esig = api->d2i_ECDSA_SIG(NULL, &p_der, (long)ossl_der_len);
        if (esig != NULL) {
          api->ECDSA_SIG_get0(esig, &bn_r, &bn_s);
          if (bn_r != NULL && bn_s != NULL &&
              api->BN_bn2binpad(bn_r, or48, 48) == 48 &&
              api->BN_bn2binpad(bn_s, os48, 48) == 48) {
            ossl_sig.r = bytes48_to_sc_raw(or48);
            ossl_sig.s = bytes48_to_sc_raw(os48);
            if (p384_ecdsa_verify_digest(digest, ossl_sig, q_ct) == 1U) {
              dir2_ok = 1;
            }
          }
          api->ECDSA_SIG_free(esig);
        }
      }
      if (sctx != NULL) {
        api->EVP_MD_CTX_free(sctx);
      }
      api->ERR_clear_error();
      if (!dir2_ok) {
        record_failure(log, st, iter, "ossl_to_ours_verify",
                       "our p384_ecdsa_verify_digest rejected OpenSSL signature");
      }
      /* Feed ONLY deterministic boolean verdict, never OpenSSL random sig bytes */
      digest_u8(&hst, (uint8_t)dir2_ok);
    }

    /* 5. Adversarial mutation parity (every iteration, rotating 12 classes) */
    {
      uint64_t cls = iter % 12U;
      st->adversarial_checks++;
      if (cls == 0U || cls == 1U || cls == 4U || cls == 5U ||
          cls == 6U || cls == 7U || cls == 8U) {
        /* Mutated (r, s) signature values */
        static const p384_sc_t N = P384_N_INIT;
        uint8_t mr[48];
        uint8_t ms[48];
        p384_sig_t msig;
        uint8_t *mder = NULL;
        size_t mder_len = 0U;
        uint32_t ours_acc;
        int ossl_acc;

        memcpy(mr, r48, 48U);
        memcpy(ms, s48, 48U);
        if (cls == 0U) {
          size_t bit = (size_t)(rng_u64(&rng) % 384ULL);
          mr[bit / 8U] ^= (uint8_t)(1U << (bit % 8U));
        } else if (cls == 1U) {
          size_t bit = (size_t)(rng_u64(&rng) % 384ULL);
          ms[bit / 8U] ^= (uint8_t)(1U << (bit % 8U));
        } else if (cls == 4U) {
          memset(mr, 0, 48U); /* r = 0 */
        } else if (cls == 5U) {
          memset(ms, 0, 48U); /* s = 0 */
        } else if (cls == 6U) {
          sc_raw_to_bytes48(N, mr); /* r = n */
        } else if (cls == 7U) {
          sc_raw_to_bytes48(N, ms); /* s = n */
        } else {
          p384_sc_t np1 = N;
          np1.w[0] += 1U; /* r = n + 1 */
          sc_raw_to_bytes48(np1, mr);
        }

        msig.r = bytes48_to_sc_raw(mr);
        msig.s = bytes48_to_sc_raw(ms);
        ours_acc = p384_ecdsa_verify_digest(digest, msig, q_ct);
        ossl_acc = 0;
        if (ossl_encode_ecdsa_der(api, mr, ms, &mder, &mder_len)) {
          ossl_acc = ossl_ecdsa_verify_der(api, pkey, md_name, msg, msg_len,
                                           mder, mder_len);
          api->CRYPTO_free(mder, __FILE__, __LINE__);
        }
        if (ours_acc != 0U || ossl_acc != 0) {
          char detail[160];
          snprintf(detail, sizeof(detail),
                   "sig_mut cls=%" PRIu64 " ours=%u ossl=%d",
                   cls, ours_acc, ossl_acc);
          record_failure(log, st, iter, "adv_sig_mut", detail);
        }
        digest_u8(&hst, (uint8_t)((ours_acc == 0U && ossl_acc == 0) ? 1U : 0U));
      } else if (cls == 2U) {
        /* Mutated message */
        uint8_t mmsg[2049];
        size_t mlen = msg_len;
        p384_bytes48_t mdig;
        uint32_t ours_acc;
        int ossl_acc;

        if (mlen == 0U) {
          mmsg[0] = 0x5AU;
          mlen = 1U;
        } else {
          size_t bit = (size_t)(rng_u64(&rng) % (mlen * 8U));
          memcpy(mmsg, msg, mlen);
          mmsg[bit / 8U] ^= (uint8_t)(1U << (bit % 8U));
        }
        if (use_sha3) {
          sha3_384(mmsg, (uint32_t)mlen, mdig.b);
        } else {
          sha384_hash(mmsg, (uint32_t)mlen, mdig.b);
        }
        ours_acc = p384_ecdsa_verify_digest(mdig, sig_opt.sig, q_ct);
        ossl_acc = ossl_ecdsa_verify_der(api, pkey, md_name, mmsg, mlen,
                                         der, der_len);
        if (ours_acc != 0U || ossl_acc != 0) {
          record_failure(log, st, iter, "adv_msg_mut",
                         "mutated message was accepted");
        }
        digest_u8(&hst, (uint8_t)((ours_acc == 0U && ossl_acc == 0) ? 1U : 0U));
      } else if (cls == 3U) {
        /* Wrong valid on-curve public key Q2 = Q + G */
        p384_point_t q2 = p384_ec_full_add(q_ct, p384_point_G());
        p384_affine_opt_t q2_aff = p384_ec_affinify(q2);
        if (q2_aff.ok == 0U) {
          q2 = p384_ec_full_add(p384_point_G(), p384_point_G());
          q2_aff = p384_ec_affinify(q2);
        }
        uint8_t pub2[97];
        p384_bytes48_t x2 = p384_fe_to_bytes(q2_aff.pt.x);
        p384_bytes48_t y2 = p384_fe_to_bytes(q2_aff.pt.y);
        ossl_evp_pkey_t *pkey2 = NULL;
        uint32_t ours_acc;
        int ossl_acc = 0;

        pub2[0] = 0x04U;
        memcpy(pub2 + 1U, x2.b, 48U);
        memcpy(pub2 + 49U, y2.b, 48U);
        ours_acc = p384_ecdsa_verify_digest(digest, sig_opt.sig, q2);
        if (ossl_ec_import_pubkey(api, pub2, &pkey2)) {
          ossl_acc = ossl_ecdsa_verify_der(api, pkey2, md_name, msg, msg_len,
                                           der, der_len);
          api->EVP_PKEY_free(pkey2);
        }
        if (ours_acc != 0U || ossl_acc != 0) {
          record_failure(log, st, iter, "adv_wrong_pubkey",
                         "signature verified under wrong public key");
        }
        digest_u8(&hst, (uint8_t)((ours_acc == 0U && ossl_acc == 0) ? 1U : 0U));
      } else if (cls == 9U) {
        /* Off-curve Q (mutate Qx or Qy bit) */
        uint8_t mpub[97];
        int ours_ok;
        int ossl_ok;

        memcpy(mpub, pub97, 97U);
        if ((iter & 2U) == 0U) {
          size_t bit = (size_t)(rng_u64(&rng) % 384ULL);
          mpub[1U + (bit / 8U)] ^= (uint8_t)(1U << (bit % 8U));
        } else {
          size_t bit = (size_t)(rng_u64(&rng) % 384ULL);
          mpub[49U + (bit / 8U)] ^= (uint8_t)(1U << (bit % 8U));
        }
        ours_ok = our_validate_sec1_uncompressed(mpub);
        ossl_ok = ossl_ec_check_pubkey(api, mpub);
        if (ours_ok != ossl_ok) {
          char detail[160];
          snprintf(detail, sizeof(detail),
                   "off_curve parity mismatch ours=%d ossl=%d",
                   ours_ok, ossl_ok);
          record_failure(log, st, iter, "adv_off_curve_q", detail);
        }
        digest_u8(&hst, (uint8_t)(ours_ok == ossl_ok ? 1U : 0U));
      } else if (cls == 10U) {
        /* Boundary non-canonical coordinates: Qx = p or Qy = p */
        static const p384_fe_t P = P384_P_INIT;
        uint8_t mpub[97];
        uint8_t p48[48];
        int ours_ok;
        int ossl_ok;

        fe_raw_to_bytes48(P, p48);
        memcpy(mpub, pub97, 97U);
        if (((iter / 12U) & 1U) == 0U) {
          memcpy(mpub + 1U, p48, 48U);  /* Qx = p */
        } else {
          memcpy(mpub + 49U, p48, 48U); /* Qy = p */
        }
        ours_ok = our_validate_sec1_uncompressed(mpub);
        ossl_ok = ossl_ec_check_pubkey(api, mpub);
        if (ours_ok != 0 || ossl_ok != 0) {
          char detail[160];
          snprintf(detail, sizeof(detail),
                   "coord_eq_p accepted ours=%d ossl=%d", ours_ok, ossl_ok);
          record_failure(log, st, iter, "adv_coord_eq_p", detail);
        }
        digest_u8(&hst, (uint8_t)((ours_ok == 0 && ossl_ok == 0) ? 1U : 0U));
      } else {
        /* cls == 11: Cross-hash mismatch (SHA384 vs SHA3-384) */
        const char *wrong_md = use_sha3 ? "SHA384" : "SHA3-384";
        p384_bytes48_t wrong_dig;
        uint32_t ours_acc;
        int ossl_acc;

        if (use_sha3) {
          sha384_hash(msg, (uint32_t)msg_len, wrong_dig.b);
        } else {
          sha3_384(msg, (uint32_t)msg_len, wrong_dig.b);
        }
        ours_acc = p384_ecdsa_verify_digest(wrong_dig, sig_opt.sig, q_ct);
        ossl_acc = ossl_ecdsa_verify_der(api, pkey, wrong_md, msg, msg_len,
                                         der, der_len);
        if (ours_acc != 0U || ossl_acc != 0) {
          record_failure(log, st, iter, "adv_wrong_hash",
                         "cross-hash ECDSA verification succeeded");
        }
        digest_u8(&hst, (uint8_t)((ours_acc == 0U && ossl_acc == 0) ? 1U : 0U));
      }
    }

    if (der != NULL) {
      api->CRYPTO_free(der, __FILE__, __LINE__);
    }
    api->EVP_PKEY_free(pkey);
  }

finish:
  if (pt != NULL) {
    api->EC_POINT_free(pt);
  }
  if (grp != NULL) {
    api->EC_GROUP_free(grp);
  }
  keccak_finalize(&hst);
  keccak_squeeze(&hst, st->digest, 32U);
  bytes_to_hex(st->digest, 32U, st->digest_hex);
  st->elapsed_seconds = now_seconds() - t0;
  st->ops_per_second =
      (st->elapsed_seconds > 0.0) ? ((double)st->iterations / st->elapsed_seconds)
                                  : 0.0;
}

/* ---- Target 2: ML-KEM-1024 ---- */

static int ossl_mlkem_from_seed(const ossl_api_t *api,
                                uint8_t seed64[64],
                                ossl_evp_pkey_t **out_pkey) {
  ossl_param_t params[2];
  ossl_evp_pkey_ctx_t *ctx = NULL;
  ossl_evp_pkey_t *pkey = NULL;

  *out_pkey = NULL;
  params[0] = api->OSSL_PARAM_construct_octet_string("seed", seed64, 64U);
  params[1] = api->OSSL_PARAM_construct_end();
  ctx = api->EVP_PKEY_CTX_new_from_name(NULL, "ML-KEM-1024", NULL);
  if (ctx == NULL) {
    return 0;
  }
  if (api->EVP_PKEY_fromdata_init(ctx) != 1 ||
      api->EVP_PKEY_fromdata(ctx, &pkey, OSSL_EVP_PKEY_KEYPAIR, params) != 1 ||
      pkey == NULL) {
    api->EVP_PKEY_CTX_free(ctx);
    return 0;
  }
  api->EVP_PKEY_CTX_free(ctx);
  *out_pkey = pkey;
  return 1;
}

static int ossl_mlkem_accepts_ek(const ossl_api_t *api, uint8_t ek[1568]) {
  ossl_param_t params[2];
  ossl_evp_pkey_ctx_t *ctx = NULL;
  ossl_evp_pkey_t *pkey = NULL;
  int accepted = 0;

  params[0] = api->OSSL_PARAM_construct_octet_string("pub", ek, 1568U);
  params[1] = api->OSSL_PARAM_construct_end();
  ctx = api->EVP_PKEY_CTX_new_from_name(NULL, "ML-KEM-1024", NULL);
  if (ctx != NULL && api->EVP_PKEY_fromdata_init(ctx) == 1 &&
      api->EVP_PKEY_fromdata(ctx, &pkey, OSSL_EVP_PKEY_PUBLIC_KEY, params) == 1 &&
      pkey != NULL) {
    ossl_evp_pkey_ctx_t *cctx = api->EVP_PKEY_CTX_new_from_pkey(NULL, pkey, NULL);
    if (cctx != NULL) {
      accepted = (api->EVP_PKEY_public_check(cctx) == 1) ? 1 : 0;
      api->EVP_PKEY_CTX_free(cctx);
    }
    api->EVP_PKEY_free(pkey);
  }
  if (ctx != NULL) {
    api->EVP_PKEY_CTX_free(ctx);
  }
  api->ERR_clear_error();
  return accepted;
}

static int ossl_mlkem_accepts_dk(const ossl_api_t *api, uint8_t dk[3168]) {
  ossl_param_t params[2];
  ossl_evp_pkey_ctx_t *ctx = NULL;
  ossl_evp_pkey_t *pkey = NULL;
  int accepted = 0;

  params[0] = api->OSSL_PARAM_construct_octet_string("priv", dk, 3168U);
  params[1] = api->OSSL_PARAM_construct_end();
  ctx = api->EVP_PKEY_CTX_new_from_name(NULL, "ML-KEM-1024", NULL);
  if (ctx != NULL && api->EVP_PKEY_fromdata_init(ctx) == 1 &&
      api->EVP_PKEY_fromdata(ctx, &pkey, OSSL_EVP_PKEY_KEYPAIR, params) == 1 &&
      pkey != NULL) {
    ossl_evp_pkey_ctx_t *cctx = api->EVP_PKEY_CTX_new_from_pkey(NULL, pkey, NULL);
    if (cctx != NULL) {
      accepted = (api->EVP_PKEY_check(cctx) == 1) ? 1 : 0;
      api->EVP_PKEY_CTX_free(cctx);
    }
    api->EVP_PKEY_free(pkey);
  }
  if (ctx != NULL) {
    api->EVP_PKEY_CTX_free(ctx);
  }
  api->ERR_clear_error();
  return accepted;
}

static void inject_invalid_mlkem_coeff12(uint8_t ek[1568], rng_t *rng) {
  size_t poly_idx = (size_t)(rng_u64(rng) % 4ULL);
  size_t pair_idx = (size_t)(rng_u64(rng) % 128ULL);
  size_t off = (poly_idx * 384U) + (pair_idx * 3U);
  uint16_t bad_val = (uint16_t)(3329U + (rng_u64(rng) % 767ULL)); /* 3329..4095 */
  uint16_t c0 = (uint16_t)((uint16_t)ek[off] |
                           (((uint16_t)ek[off + 1U] & 0x0FU) << 8));
  uint16_t c1 = (uint16_t)(((uint16_t)ek[off + 1U] >> 4) |
                           ((uint16_t)ek[off + 2U] << 4));
  if ((rng_u64(rng) & 1ULL) == 0ULL) {
    c0 = bad_val;
  } else {
    c1 = bad_val;
  }
  ek[off + 0U] = (uint8_t)(c0 & 0xFFU);
  ek[off + 1U] = (uint8_t)(((c0 >> 8) & 0x0FU) | ((c1 & 0x0FU) << 4));
  ek[off + 2U] = (uint8_t)((c1 >> 4) & 0xFFU);
}

static void fuzz_mlkem1024(const ossl_api_t *api, uint64_t seed,
                           uint64_t iterations, target_stats_t *st,
                           failure_log_t *log) {
  static uint8_t ek_ours[1568];
  static uint8_t dk_ours[3168];
  static uint8_t ek_ossl[1568];
  static uint8_t dk_ossl[3168];
  static uint8_t ct_ours[1568];
  static uint8_t ct_ossl[1568];
  static uint8_t ct_rand[1568];
  static uint8_t ct_mut[1568];
  static uint8_t bad_ek[1568];
  static uint8_t bad_dk[3168];
  rng_t rng;
  keccak_state_t hst;
  double t0 = now_seconds();
  uint64_t iter;

  memset(st, 0, sizeof(*st));
  st->name = "mlkem1024";
  st->iterations = iterations;

  rng_seed(&rng, seed ^ 0x4b454d3130323402ULL);
  sha3_256_init(&hst);
  digest_str(&hst, "mlkem1024:");
  digest_u64(&hst, seed);
  digest_u64(&hst, iterations);

  for (iter = 0U; iter < iterations; iter++) {
    uint8_t seed64[64];
    uint8_t m[32];
    uint8_t ss_ours[32];
    uint8_t ss_ossl_det[32];
    uint8_t ss_decap_ossl[32];
    uint8_t ss_rand_ossl[32];
    uint8_t ss_rand_ours[32];
    uint8_t kbar_ours[32];
    uint8_t kbar_ossl[32];
    ossl_evp_pkey_t *pkey = NULL;
    size_t eklen = 0U;
    size_t dklen = 0U;

    if (iter == 0U) {
      memset(seed64, 0x00, 64U);
      memset(m, 0x00, 32U);
    } else if (iter == 1U) {
      memset(seed64, 0xFF, 64U);
      memset(m, 0xFF, 32U);
    } else if (iter == 2U) {
      memset(seed64, 0xAA, 64U);
      memset(m, 0x55, 32U);
    } else {
      rng_bytes(&rng, seed64, 64U);
      rng_bytes(&rng, m, 32U);
    }

    /* 1. KeyGen parity */
    st->valid_checks++;
    if (mlkem1024_keygen_internal(seed64, seed64 + 32U, ek_ours, dk_ours) != 0 ||
        mlkem1024_check_ek(ek_ours) != 0 ||
        mlkem1024_check_dk(dk_ours) != 0) {
      record_failure(log, st, iter, "ours_keygen",
                     "mlkem1024_keygen_internal or check_ek/dk failed");
      continue;
    }

    st->valid_checks++;
    if (!ossl_mlkem_from_seed(api, seed64, &pkey) ||
        api->EVP_PKEY_get_octet_string_param(pkey, "pub", ek_ossl, 1568U,
                                             &eklen) != 1 ||
        api->EVP_PKEY_get_octet_string_param(pkey, "priv", dk_ossl, 3168U,
                                             &dklen) != 1 ||
        eklen != 1568U || dklen != 3168U ||
        memcmp(ek_ours, ek_ossl, 1568U) != 0 ||
        memcmp(dk_ours, dk_ossl, 3168U) != 0) {
      record_failure(log, st, iter, "keygen_parity",
                     "ek/dk bit-exact mismatch against OpenSSL 3.5.7 ML-KEM-1024");
      if (pkey != NULL) api->EVP_PKEY_free(pkey);
      api->ERR_clear_error();
      continue;
    }
    digest_absorb(&hst, ek_ours, 1568U);
    digest_absorb(&hst, dk_ours, 3168U);

    /* 2. Deterministic Encaps parity (ikme = m) & Direction 1 (ours -> OpenSSL decap) */
    st->valid_checks++;
    if (mlkem1024_encaps_internal(ek_ours, m, ct_ours, ss_ours) != 0) {
      record_failure(log, st, iter, "ours_encaps",
                     "mlkem1024_encaps_internal failed");
      api->EVP_PKEY_free(pkey);
      continue;
    }

    {
      ossl_param_t eparams[2];
      ossl_evp_pkey_ctx_t *ectx = api->EVP_PKEY_CTX_new_from_pkey(NULL, pkey, NULL);
      size_t ctlen = 1568U;
      size_t sslen = 32U;
      int det_ok = 0;

      eparams[0] = api->OSSL_PARAM_construct_octet_string("ikme", m, 32U);
      eparams[1] = api->OSSL_PARAM_construct_end();
      st->valid_checks++;
      if (ectx != NULL &&
          api->EVP_PKEY_encapsulate_init(ectx, eparams) == 1 &&
          api->EVP_PKEY_encapsulate(ectx, ct_ossl, &ctlen, ss_ossl_det,
                                    &sslen) == 1 &&
          ctlen == 1568U && sslen == 32U &&
          memcmp(ct_ours, ct_ossl, 1568U) == 0 &&
          memcmp(ss_ours, ss_ossl_det, 32U) == 0) {
        det_ok = 1;
      }
      if (ectx != NULL) api->EVP_PKEY_CTX_free(ectx);
      api->ERR_clear_error();
      if (!det_ok) {
        record_failure(log, st, iter, "encaps_ikme_parity",
                       "deterministic encaps (ikme) ct/ss mismatch vs OpenSSL");
      }
      digest_absorb(&hst, ct_ours, 1568U);
      digest_absorb(&hst, ss_ours, 32U);
      digest_u8(&hst, (uint8_t)det_ok);
    }

    {
      ossl_evp_pkey_ctx_t *dctx = api->EVP_PKEY_CTX_new_from_pkey(NULL, pkey, NULL);
      size_t sslen = 32U;
      int d1_ok = 0;

      st->valid_checks++;
      if (dctx != NULL &&
          api->EVP_PKEY_decapsulate_init(dctx, NULL) == 1 &&
          api->EVP_PKEY_decapsulate(dctx, ss_decap_ossl, &sslen, ct_ours,
                                    1568U) == 1 &&
          sslen == 32U &&
          memcmp(ss_ours, ss_decap_ossl, 32U) == 0) {
        d1_ok = 1;
      }
      if (dctx != NULL) api->EVP_PKEY_CTX_free(dctx);
      api->ERR_clear_error();
      if (!d1_ok) {
        record_failure(log, st, iter, "ours_to_ossl_decaps",
                       "OpenSSL decaps of our ct mismatched ss");
      }
      digest_u8(&hst, (uint8_t)d1_ok);
    }

    /* 3. Direction 2: OpenSSL random encaps -> our decaps */
    {
      ossl_evp_pkey_ctx_t *ectx = api->EVP_PKEY_CTX_new_from_pkey(NULL, pkey, NULL);
      size_t ctlen = 1568U;
      size_t sslen = 32U;
      int d2_ok = 0;

      st->valid_checks++;
      if (ectx != NULL &&
          api->EVP_PKEY_encapsulate_init(ectx, NULL) == 1 &&
          api->EVP_PKEY_encapsulate(ectx, ct_rand, &ctlen, ss_rand_ossl,
                                    &sslen) == 1 &&
          ctlen == 1568U && sslen == 32U &&
          mlkem1024_decaps_internal(dk_ours, ct_rand, ss_rand_ours) == 0 &&
          memcmp(ss_rand_ours, ss_rand_ossl, 32U) == 0) {
        d2_ok = 1;
      }
      if (ectx != NULL) api->EVP_PKEY_CTX_free(ectx);
      api->ERR_clear_error();
      if (!d2_ok) {
        record_failure(log, st, iter, "ossl_to_ours_decaps",
                       "our decaps of OpenSSL random ct mismatched ss");
      }
      /* Feed ONLY deterministic boolean verdict (OpenSSL random ct/ss excluded) */
      digest_u8(&hst, (uint8_t)d2_ok);
    }

    /* 4. Implicit rejection mutation parity (every iteration) */
    {
      size_t nmut = 1U + (size_t)(rng_u64(&rng) % 8ULL);
      size_t j;
      ossl_evp_pkey_ctx_t *dctx = api->EVP_PKEY_CTX_new_from_pkey(NULL, pkey, NULL);
      size_t sslen = 32U;
      int ir_ok = 0;

      memcpy(ct_mut, ct_ours, 1568U);
      for (j = 0U; j < nmut; j++) {
        size_t pos = (size_t)(rng_u64(&rng) % 1568ULL);
        uint8_t mask = (uint8_t)(1U << (rng_u64(&rng) % 8ULL));
        ct_mut[pos] ^= mask;
      }
      if (memcmp(ct_mut, ct_ours, 1568U) == 0) {
        ct_mut[0] ^= 0x01U;
      }

      st->adversarial_checks++;
      if (mlkem1024_decaps_internal(dk_ours, ct_mut, kbar_ours) == 0 &&
          dctx != NULL &&
          api->EVP_PKEY_decapsulate_init(dctx, NULL) == 1 &&
          api->EVP_PKEY_decapsulate(dctx, kbar_ossl, &sslen, ct_mut, 1568U) == 1 &&
          sslen == 32U &&
          memcmp(kbar_ours, kbar_ossl, 32U) == 0 &&
          memcmp(kbar_ours, ss_ours, 32U) != 0) {
        ir_ok = 1;
      }
      if (dctx != NULL) api->EVP_PKEY_CTX_free(dctx);
      api->ERR_clear_error();
      if (!ir_ok) {
        record_failure(log, st, iter, "adv_implicit_rejection_parity",
                       "implicit rejection K_bar mismatch vs OpenSSL");
      }
      digest_absorb(&hst, kbar_ours, 32U);
      digest_u8(&hst, (uint8_t)ir_ok);
    }

    /* 5. Malformed ek / dk validation parity (every iteration, rotating 4 classes) */
    {
      uint64_t cls = iter % 4U;
      st->adversarial_checks++;
      if (cls == 0U) {
        /* Out-of-range 12-bit coefficient >= 3329 in ek */
        uint8_t tmp_ct[1568];
        uint8_t tmp_ss[32];
        int ours_chk;
        int ours_enc;
        int ossl_acc;

        memcpy(bad_ek, ek_ours, 1568U);
        inject_invalid_mlkem_coeff12(bad_ek, &rng);
        ours_chk = mlkem1024_check_ek(bad_ek);
        ours_enc = mlkem1024_encaps_internal(bad_ek, m, tmp_ct, tmp_ss);
        ossl_acc = ossl_mlkem_accepts_ek(api, bad_ek);
        if (ours_chk != -1 || ours_enc != -1 || ossl_acc != 0) {
          char detail[160];
          snprintf(detail, sizeof(detail),
                   "bad_ek ours_chk=%d ours_enc=%d ossl_acc=%d",
                   ours_chk, ours_enc, ossl_acc);
          record_failure(log, st, iter, "adv_bad_ek", detail);
        }
        digest_u8(&hst, (uint8_t)((ours_chk == -1 && ours_enc == -1 &&
                                   ossl_acc == 0) ? 1U : 0U));
      } else {
        /* Malformed dk: cls 1 = corrupt H(ek), cls 2 = bad coeff in embedded ek + updated H(ek),
         * cls 3 = corrupt embedded ek byte without updating H(ek) */
        uint8_t tmp_ss[32];
        int ours_chk;
        int ours_dec;
        int ossl_acc;

        memcpy(bad_dk, dk_ours, 3168U);
        if (cls == 1U) {
          size_t pos = 3104U + (size_t)(rng_u64(&rng) % 32ULL);
          bad_dk[pos] ^= (uint8_t)(1U << (rng_u64(&rng) % 8ULL));
        } else if (cls == 2U) {
          inject_invalid_mlkem_coeff12(bad_dk + 1536U, &rng);
          sha3_256(bad_dk + 1536U, 1568U, bad_dk + 3104U);
        } else {
          size_t pos = 1536U + (size_t)(rng_u64(&rng) % 1568ULL);
          bad_dk[pos] ^= (uint8_t)(1U << (rng_u64(&rng) % 8ULL));
        }
        ours_chk = mlkem1024_check_dk(bad_dk);
        ours_dec = mlkem1024_decaps_internal(bad_dk, ct_ours, tmp_ss);
        ossl_acc = ossl_mlkem_accepts_dk(api, bad_dk);
        if (ours_chk != -1 || ours_dec != -1 || ossl_acc != 0) {
          char detail[160];
          snprintf(detail, sizeof(detail),
                   "bad_dk cls=%" PRIu64 " ours_chk=%d ours_dec=%d ossl_acc=%d",
                   cls, ours_chk, ours_dec, ossl_acc);
          record_failure(log, st, iter, "adv_bad_dk", detail);
        }
        digest_u8(&hst, (uint8_t)((ours_chk == -1 && ours_dec == -1 &&
                                   ossl_acc == 0) ? 1U : 0U));
      }
    }

    api->EVP_PKEY_free(pkey);
  }

  keccak_finalize(&hst);
  keccak_squeeze(&hst, st->digest, 32U);
  bytes_to_hex(st->digest, 32U, st->digest_hex);
  st->elapsed_seconds = now_seconds() - t0;
  st->ops_per_second =
      (st->elapsed_seconds > 0.0) ? ((double)st->iterations / st->elapsed_seconds)
                                  : 0.0;
}

/* ---- Target 3: ML-DSA-87 ---- */

static int ossl_mldsa_from_seed(const ossl_api_t *api,
                                uint8_t xi[32],
                                ossl_evp_pkey_t **out_pkey) {
  ossl_param_t params[2];
  ossl_evp_pkey_ctx_t *ctx = NULL;
  ossl_evp_pkey_t *pkey = NULL;

  *out_pkey = NULL;
  params[0] = api->OSSL_PARAM_construct_octet_string("seed", xi, 32U);
  params[1] = api->OSSL_PARAM_construct_end();
  ctx = api->EVP_PKEY_CTX_new_from_name(NULL, "ML-DSA-87", NULL);
  if (ctx == NULL) {
    return 0;
  }
  if (api->EVP_PKEY_fromdata_init(ctx) != 1 ||
      api->EVP_PKEY_fromdata(ctx, &pkey, OSSL_EVP_PKEY_KEYPAIR, params) != 1 ||
      pkey == NULL) {
    api->EVP_PKEY_CTX_free(ctx);
    return 0;
  }
  api->EVP_PKEY_CTX_free(ctx);
  *out_pkey = pkey;
  return 1;
}

static int ossl_mldsa_from_pub(const ossl_api_t *api,
                               uint8_t pk[2592],
                               ossl_evp_pkey_t **out_pkey) {
  ossl_param_t params[2];
  ossl_evp_pkey_ctx_t *ctx = NULL;
  ossl_evp_pkey_t *pkey = NULL;

  *out_pkey = NULL;
  params[0] = api->OSSL_PARAM_construct_octet_string("pub", pk, 2592U);
  params[1] = api->OSSL_PARAM_construct_end();
  ctx = api->EVP_PKEY_CTX_new_from_name(NULL, "ML-DSA-87", NULL);
  if (ctx == NULL) {
    return 0;
  }
  if (api->EVP_PKEY_fromdata_init(ctx) != 1 ||
      api->EVP_PKEY_fromdata(ctx, &pkey, OSSL_EVP_PKEY_PUBLIC_KEY, params) != 1 ||
      pkey == NULL) {
    api->EVP_PKEY_CTX_free(ctx);
    return 0;
  }
  api->EVP_PKEY_CTX_free(ctx);
  *out_pkey = pkey;
  return 1;
}

static int ossl_mldsa_sign_raw(const ossl_api_t *api,
                               ossl_evp_pkey_t *pkey,
                               ossl_evp_signature_t *sig_alg,
                               const ossl_param_t *params,
                               const uint8_t *msg,
                               size_t msg_len,
                               uint8_t sig_out[4627]) {
  ossl_evp_pkey_ctx_t *sctx = api->EVP_PKEY_CTX_new_from_pkey(NULL, pkey, NULL);
  size_t siglen = 4627U;
  int ok = 0;

  if (sctx == NULL) {
    return 0;
  }
  if (api->EVP_PKEY_sign_message_init(sctx, sig_alg, params) == 1 &&
      api->EVP_PKEY_sign(sctx, sig_out, &siglen, msg, msg_len) == 1 &&
      siglen == 4627U) {
    ok = 1;
  }
  api->EVP_PKEY_CTX_free(sctx);
  api->ERR_clear_error();
  return ok;
}

static int ossl_mldsa_verify_raw(const ossl_api_t *api,
                                 ossl_evp_pkey_t *pkey,
                                 ossl_evp_signature_t *sig_alg,
                                 const ossl_param_t *params,
                                 const uint8_t *msg,
                                 size_t msg_len,
                                 const uint8_t sig[4627]) {
  ossl_evp_pkey_ctx_t *vctx = api->EVP_PKEY_CTX_new_from_pkey(NULL, pkey, NULL);
  int ok = 0;

  if (vctx == NULL) {
    return 0;
  }
  if (api->EVP_PKEY_verify_message_init(vctx, sig_alg, params) == 1 &&
      api->EVP_PKEY_verify(vctx, sig, 4627U, msg, msg_len) == 1) {
    ok = 1;
  }
  api->EVP_PKEY_CTX_free(vctx);
  api->ERR_clear_error();
  return ok;
}

static void fuzz_mldsa87(const ossl_api_t *api, uint64_t seed,
                         uint64_t iterations, target_stats_t *st,
                         failure_log_t *log) {
  static uint8_t pk_ours[2592];
  static uint8_t sk_ours[4896];
  static uint8_t pk_ossl[2592];
  static uint8_t sk_ossl[4896];
  static uint8_t msg[8193];
  static uint8_t mmsg[8193];
  static uint8_t ctx_buf[260];
  static uint8_t mctx_buf[260];
  static uint8_t sig_ours_det[4627];
  static uint8_t sig_ossl_det[4627];
  static uint8_t sig_ours_hedged[4627];
  static uint8_t sig_ossl_hedged[4627];
  static uint8_t sig_extra_ours[4627];
  static uint8_t sig_extra_ossl[4627];
  static uint8_t sig_mut[4627];
  static uint8_t pk_mut[2592];
  static const uint8_t RND_ZERO[32] = { 0U };
  static const size_t BOUNDARY_MSG_LENS[] = {
    0U, 1U, 64U, 135U, 136U, 137U, 4096U, 8192U
  };
  static const size_t BOUNDARY_CTX_LENS[] = {
    0U, 1U, 32U, 127U, 254U, 255U, 0U, 255U
  };
  rng_t rng;
  keccak_state_t hst;
  ossl_evp_signature_t *sig_alg = NULL;
  double t0 = now_seconds();
  uint64_t iter;

  memset(st, 0, sizeof(*st));
  st->name = "mldsa87";
  st->iterations = iterations;

  rng_seed(&rng, seed ^ 0x4453413837000003ULL);
  sha3_256_init(&hst);
  digest_str(&hst, "mldsa87:");
  digest_u64(&hst, seed);
  digest_u64(&hst, iterations);

  sig_alg = api->EVP_SIGNATURE_fetch(NULL, "ML-DSA-87", NULL);
  if (sig_alg == NULL) {
    record_failure(log, st, 0U, "sig_fetch",
                   "EVP_SIGNATURE_fetch(ML-DSA-87) failed");
    goto finish;
  }

  for (iter = 0U; iter < iterations; iter++) {
    uint8_t xi[32];
    uint8_t rnd_hedged[32];
    size_t msg_len;
    size_t ctx_len;
    ossl_evp_pkey_t *pkey = NULL;
    size_t pklen = 0U;
    size_t sklen = 0U;
    int det = 1;
    int non_det = 0;
    ossl_param_t sp[4];
    ossl_param_t vp[3];

    if (iter == 0U) {
      memset(xi, 0x00, 32U);
    } else if (iter == 1U) {
      memset(xi, 0xFF, 32U);
    } else {
      rng_bytes(&rng, xi, 32U);
    }
    rng_bytes(&rng, rnd_hedged, 32U);

    if (iter < (sizeof(BOUNDARY_MSG_LENS) / sizeof(BOUNDARY_MSG_LENS[0]))) {
      msg_len = BOUNDARY_MSG_LENS[iter];
      ctx_len = BOUNDARY_CTX_LENS[iter];
    } else {
      uint64_t r = rng_u64(&rng);
      if ((r & 31ULL) == 0ULL) {
        msg_len = 0U;
      } else if ((r & 31ULL) == 1ULL) {
        msg_len = 8192U;
      } else {
        msg_len = (size_t)(rng_u64(&rng) % 4097ULL);
      }
      ctx_len = (size_t)(rng_u64(&rng) % 256ULL);
    }
    if (msg_len > 0U) {
      rng_bytes(&rng, msg, msg_len);
    }
    if (ctx_len > 0U) {
      rng_bytes(&rng, ctx_buf, ctx_len);
    }

    /* 1. KeyGen parity */
    st->valid_checks++;
    if (mldsa87_keygen_internal(pk_ours, sk_ours, xi) != 0) {
      record_failure(log, st, iter, "ours_keygen",
                     "mldsa87_keygen_internal failed");
      continue;
    }

    st->valid_checks++;
    if (!ossl_mldsa_from_seed(api, xi, &pkey) ||
        api->EVP_PKEY_get_octet_string_param(pkey, "pub", pk_ossl, 2592U,
                                             &pklen) != 1 ||
        api->EVP_PKEY_get_octet_string_param(pkey, "priv", sk_ossl, 4896U,
                                             &sklen) != 1 ||
        pklen != 2592U || sklen != 4896U ||
        memcmp(pk_ours, pk_ossl, 2592U) != 0 ||
        memcmp(sk_ours, sk_ossl, 4896U) != 0) {
      record_failure(log, st, iter, "keygen_parity",
                     "pk/sk bit-exact mismatch against OpenSSL 3.5.7 ML-DSA-87");
      if (pkey != NULL) api->EVP_PKEY_free(pkey);
      api->ERR_clear_error();
      continue;
    }
    digest_absorb(&hst, pk_ours, 2592U);
    digest_absorb(&hst, sk_ours, 4896U);

    /* 2. Deterministic pure signing bit-exact parity */
    st->valid_checks++;
    if (mldsa87_sign(sig_ours_det, sk_ours, msg, msg_len, ctx_buf, ctx_len,
                     RND_ZERO) != 0) {
      record_failure(log, st, iter, "ours_sign_det",
                     "mldsa87_sign (deterministic) failed");
      api->EVP_PKEY_free(pkey);
      continue;
    }

    sp[0] = api->OSSL_PARAM_construct_int("deterministic", &det);
    sp[1] = api->OSSL_PARAM_construct_octet_string("context-string", ctx_buf,
                                                   ctx_len);
    sp[2] = api->OSSL_PARAM_construct_end();

    st->valid_checks++;
    if (!ossl_mldsa_sign_raw(api, pkey, sig_alg, sp, msg, msg_len, sig_ossl_det) ||
        memcmp(sig_ours_det, sig_ossl_det, 4627U) != 0) {
      record_failure(log, st, iter, "sign_det_parity",
                     "deterministic pure ML-DSA-87 signature mismatch vs OpenSSL");
      api->EVP_PKEY_free(pkey);
      continue;
    }
    digest_absorb(&hst, sig_ours_det, 4627U);

    vp[0] = api->OSSL_PARAM_construct_octet_string("context-string", ctx_buf,
                                                   ctx_len);
    vp[1] = api->OSSL_PARAM_construct_end();
    st->valid_checks++;
    if (mldsa87_verify(pk_ours, msg, msg_len, ctx_buf, ctx_len,
                       sig_ours_det) != 0 ||
        !ossl_mldsa_verify_raw(api, pkey, sig_alg, vp, msg, msg_len,
                               sig_ours_det)) {
      record_failure(log, st, iter, "verify_det_parity",
                     "deterministic signature failed verification");
      api->EVP_PKEY_free(pkey);
      continue;
    }
    digest_u8(&hst, 1U);

    /* 3. Bidirectional hedged cross-sign/verify + periodic test-entropy parity */
    st->valid_checks++;
    if (mldsa87_sign(sig_ours_hedged, sk_ours, msg, msg_len, ctx_buf, ctx_len,
                     rnd_hedged) != 0 ||
        !ossl_mldsa_verify_raw(api, pkey, sig_alg, vp, msg, msg_len,
                               sig_ours_hedged)) {
      record_failure(log, st, iter, "ours_hedged_to_ossl_verify",
                     "OpenSSL rejected our hedged ML-DSA-87 signature");
    } else {
      digest_absorb(&hst, sig_ours_hedged, 4627U);
    }

    if ((iter % 4U) == 0U) {
      sp[0] = api->OSSL_PARAM_construct_octet_string("test-entropy", rnd_hedged,
                                                     32U);
      sp[1] = api->OSSL_PARAM_construct_octet_string("context-string", ctx_buf,
                                                     ctx_len);
      sp[2] = api->OSSL_PARAM_construct_end();
      st->valid_checks++;
      if (!ossl_mldsa_sign_raw(api, pkey, sig_alg, sp, msg, msg_len,
                               sig_ossl_hedged) ||
          memcmp(sig_ours_hedged, sig_ossl_hedged, 4627U) != 0) {
        record_failure(log, st, iter, "test_entropy_parity",
                       "OpenSSL test-entropy hedged sig mismatch vs ours");
      }
      digest_u8(&hst, 1U);
    }

    {
      int h_ok = 0;
      sp[0] = api->OSSL_PARAM_construct_int("deterministic", &non_det);
      sp[1] = api->OSSL_PARAM_construct_octet_string("context-string", ctx_buf,
                                                     ctx_len);
      sp[2] = api->OSSL_PARAM_construct_end();
      st->valid_checks++;
      if (ossl_mldsa_sign_raw(api, pkey, sig_alg, sp, msg, msg_len,
                              sig_ossl_hedged) &&
          mldsa87_verify(pk_ours, msg, msg_len, ctx_buf, ctx_len,
                         sig_ossl_hedged) == 0) {
        h_ok = 1;
      } else {
        record_failure(log, st, iter, "ossl_hedged_to_ours_verify",
                       "our mldsa87_verify rejected OpenSSL hedged signature");
      }
      /* Feed ONLY deterministic boolean verdict, never OpenSSL random sig bytes */
      digest_u8(&hst, (uint8_t)h_ok);
    }

    /* 4. Internal (message-encoding = 0) & externalMu (mu = 1) parity */
    if ((iter & 1U) == 0U) {
      int me = 0;
      sp[0] = api->OSSL_PARAM_construct_int("deterministic", &det);
      sp[1] = api->OSSL_PARAM_construct_int("message-encoding", &me);
      sp[2] = api->OSSL_PARAM_construct_end();
      vp[0] = api->OSSL_PARAM_construct_int("message-encoding", &me);
      vp[1] = api->OSSL_PARAM_construct_end();

      st->valid_checks++;
      if (mldsa87_sign_internal(sig_extra_ours, sk_ours, msg, msg_len,
                                RND_ZERO) != 0 ||
          !ossl_mldsa_sign_raw(api, pkey, sig_alg, sp, msg, msg_len,
                               sig_extra_ossl) ||
          memcmp(sig_extra_ours, sig_extra_ossl, 4627U) != 0 ||
          mldsa87_verify_internal(pk_ours, msg, msg_len, sig_extra_ossl) != 0 ||
          !ossl_mldsa_verify_raw(api, pkey, sig_alg, vp, msg, msg_len,
                                 sig_extra_ours)) {
        record_failure(log, st, iter, "internal_me0_parity",
                       "ML-DSA-87 internal (message-encoding=0) mismatch vs OpenSSL");
      } else {
        digest_absorb(&hst, sig_extra_ours, 4627U);
      }
    } else {
      uint8_t mu64[64];
      int mu_flag = 1;
      rng_bytes(&rng, mu64, 64U);
      sp[0] = api->OSSL_PARAM_construct_int("deterministic", &det);
      sp[1] = api->OSSL_PARAM_construct_int("mu", &mu_flag);
      sp[2] = api->OSSL_PARAM_construct_end();
      vp[0] = api->OSSL_PARAM_construct_int("mu", &mu_flag);
      vp[1] = api->OSSL_PARAM_construct_end();

      st->valid_checks++;
      if (mldsa87_sign_internal_mu(sig_extra_ours, sk_ours, mu64,
                                   RND_ZERO) != 0 ||
          !ossl_mldsa_sign_raw(api, pkey, sig_alg, sp, mu64, 64U,
                               sig_extra_ossl) ||
          memcmp(sig_extra_ours, sig_extra_ossl, 4627U) != 0 ||
          mldsa87_verify_internal_mu(pk_ours, mu64, sig_extra_ossl) != 0 ||
          !ossl_mldsa_verify_raw(api, pkey, sig_alg, vp, mu64, 64U,
                                 sig_extra_ours)) {
        record_failure(log, st, iter, "external_mu_parity",
                       "ML-DSA-87 externalMu (mu=1) mismatch vs OpenSSL");
      } else {
        digest_absorb(&hst, sig_extra_ours, 4627U);
      }
    }

    /* 5. Adversarial mutation parity (every iteration, rotating 9 classes) */
    {
      uint64_t cls = iter % 9U;
      st->adversarial_checks++;
      vp[0] = api->OSSL_PARAM_construct_octet_string("context-string", ctx_buf,
                                                     ctx_len);
      vp[1] = api->OSSL_PARAM_construct_end();

      if (cls <= 5U) {
        int ours_rc;
        int ossl_ok;

        memcpy(sig_mut, sig_ours_det, 4627U);
        if (cls == 0U) {
          /* Flip random bit in c_tilde [0..63] */
          size_t bit = (size_t)(rng_u64(&rng) % (64ULL * 8ULL));
          sig_mut[bit / 8U] ^= (uint8_t)(1U << (bit % 8U));
        } else if (cls == 1U) {
          /* Flip random bit in z [64..4543] */
          size_t bit = (size_t)(rng_u64(&rng) % (4480ULL * 8ULL));
          sig_mut[64U + (bit / 8U)] ^= (uint8_t)(1U << (bit % 8U));
        } else if (cls == 2U) {
          /* Flip random bit in hint region [4544..4626] */
          size_t bit = (size_t)(rng_u64(&rng) % (83ULL * 8ULL));
          sig_mut[4544U + (bit / 8U)] ^= (uint8_t)(1U << (bit % 8U));
        } else if (cls == 3U) {
          /* Corrupt hint count > omega (75) */
          sig_mut[4626U] = (uint8_t)(76U + (rng_u64(&rng) % 180ULL));
        } else if (cls == 4U) {
          /* Non-monotone hint index inside valid count */
          size_t k;
          memset(sig_mut + 4544U, 0, 83U);
          sig_mut[4544U + 0U] = 10U;
          sig_mut[4544U + 1U] = ((iter & 1U) == 0U) ? 10U : 5U;
          for (k = 0U; k < 8U; k++) {
            sig_mut[4544U + 75U + k] = 2U;
          }
        } else {
          /* Non-zero unused padding byte in hint region */
          uint8_t total = sig_mut[4626U];
          if (total < 75U) {
            sig_mut[4544U + total] ^= 0x01U;
          } else {
            sig_mut[4626U] = 74U;
            sig_mut[4544U + 74U] |= 0x01U;
          }
        }
        ours_rc = mldsa87_verify(pk_ours, msg, msg_len, ctx_buf, ctx_len,
                                 sig_mut);
        ossl_ok = ossl_mldsa_verify_raw(api, pkey, sig_alg, vp, msg, msg_len,
                                        sig_mut);
        if (ours_rc != -1 || ossl_ok != 0) {
          char detail[160];
          snprintf(detail, sizeof(detail),
                   "sig_mut cls=%" PRIu64 " ours=%d ossl=%d",
                   cls, ours_rc, ossl_ok);
          record_failure(log, st, iter, "adv_sig_mut", detail);
        }
        digest_u8(&hst, (uint8_t)((ours_rc == -1 && ossl_ok == 0) ? 1U : 0U));
      } else if (cls == 6U) {
        /* Mutated message */
        size_t mlen = msg_len;
        int ours_rc;
        int ossl_ok;

        if (mlen == 0U) {
          mmsg[0] = 0x3CU;
          mlen = 1U;
        } else {
          size_t bit = (size_t)(rng_u64(&rng) % (mlen * 8U));
          memcpy(mmsg, msg, mlen);
          mmsg[bit / 8U] ^= (uint8_t)(1U << (bit % 8U));
        }
        ours_rc = mldsa87_verify(pk_ours, mmsg, mlen, ctx_buf, ctx_len,
                                 sig_ours_det);
        ossl_ok = ossl_mldsa_verify_raw(api, pkey, sig_alg, vp, mmsg, mlen,
                                        sig_ours_det);
        if (ours_rc != -1 || ossl_ok != 0) {
          record_failure(log, st, iter, "adv_msg_mut",
                         "mutated message accepted");
        }
        digest_u8(&hst, (uint8_t)((ours_rc == -1 && ossl_ok == 0) ? 1U : 0U));
      } else if (cls == 7U) {
        /* Alternate: mutated context vs mutated pk */
        if (((iter / 9U) & 1U) == 0U) {
          size_t mclen = ctx_len;
          int ours_rc;
          int ossl_ok;
          if (mclen == 0U) {
            mctx_buf[0] = 0x77U;
            mclen = 1U;
          } else {
            size_t bit = (size_t)(rng_u64(&rng) % (mclen * 8U));
            memcpy(mctx_buf, ctx_buf, mclen);
            mctx_buf[bit / 8U] ^= (uint8_t)(1U << (bit % 8U));
          }
          vp[0] = api->OSSL_PARAM_construct_octet_string("context-string",
                                                         mctx_buf, mclen);
          vp[1] = api->OSSL_PARAM_construct_end();
          ours_rc = mldsa87_verify(pk_ours, msg, msg_len, mctx_buf, mclen,
                                   sig_ours_det);
          ossl_ok = ossl_mldsa_verify_raw(api, pkey, sig_alg, vp, msg, msg_len,
                                          sig_ours_det);
          if (ours_rc != -1 || ossl_ok != 0) {
            record_failure(log, st, iter, "adv_ctx_mut",
                           "mutated context accepted");
          }
          digest_u8(&hst, (uint8_t)((ours_rc == -1 && ossl_ok == 0) ? 1U : 0U));
        } else {
          ossl_evp_pkey_t *mpkey = NULL;
          size_t bit = (size_t)(rng_u64(&rng) % (2592ULL * 8ULL));
          int ours_rc;
          int ossl_ok = 0;

          memcpy(pk_mut, pk_ours, 2592U);
          pk_mut[bit / 8U] ^= (uint8_t)(1U << (bit % 8U));
          ours_rc = mldsa87_verify(pk_mut, msg, msg_len, ctx_buf, ctx_len,
                                   sig_ours_det);
          if (ossl_mldsa_from_pub(api, pk_mut, &mpkey)) {
            ossl_ok = ossl_mldsa_verify_raw(api, mpkey, sig_alg, vp, msg,
                                            msg_len, sig_ours_det);
            api->EVP_PKEY_free(mpkey);
          }
          api->ERR_clear_error();
          if (ours_rc != -1 || ossl_ok != 0) {
            record_failure(log, st, iter, "adv_pk_mut",
                           "mutated public key accepted");
          }
          digest_u8(&hst, (uint8_t)((ours_rc == -1 && ossl_ok == 0) ? 1U : 0U));
        }
      } else {
        /* cls == 8: oversized ctx_len == 256 -> BOTH sign and verify reject */
        int ours_v;
        int ours_s;
        int ossl_v;
        int ossl_s;

        memset(mctx_buf, 0x42, 256U);
        ours_v = mldsa87_verify(pk_ours, msg, msg_len, mctx_buf, 256U,
                                sig_ours_det);
        ours_s = mldsa87_sign(sig_mut, sk_ours, msg, msg_len, mctx_buf, 256U,
                              RND_ZERO);
        vp[0] = api->OSSL_PARAM_construct_octet_string("context-string",
                                                       mctx_buf, 256U);
        vp[1] = api->OSSL_PARAM_construct_end();
        ossl_v = ossl_mldsa_verify_raw(api, pkey, sig_alg, vp, msg, msg_len,
                                       sig_ours_det);
        sp[0] = api->OSSL_PARAM_construct_int("deterministic", &det);
        sp[1] = api->OSSL_PARAM_construct_octet_string("context-string",
                                                       mctx_buf, 256U);
        sp[2] = api->OSSL_PARAM_construct_end();
        ossl_s = ossl_mldsa_sign_raw(api, pkey, sig_alg, sp, msg, msg_len,
                                     sig_mut);
        if (ours_v != -1 || ours_s != -1 || ossl_v != 0 || ossl_s != 0) {
          char detail[160];
          snprintf(detail, sizeof(detail),
                   "ctx256 ours_v=%d ours_s=%d ossl_v=%d ossl_s=%d",
                   ours_v, ours_s, ossl_v, ossl_s);
          record_failure(log, st, iter, "adv_ctx_len_256", detail);
        }
        digest_u8(&hst, (uint8_t)((ours_v == -1 && ours_s == -1 &&
                                   ossl_v == 0 && ossl_s == 0) ? 1U : 0U));
      }
    }

    api->EVP_PKEY_free(pkey);
  }

finish:
  if (sig_alg != NULL) {
    api->EVP_SIGNATURE_free(sig_alg);
  }
  keccak_finalize(&hst);
  keccak_squeeze(&hst, st->digest, 32U);
  bytes_to_hex(st->digest, 32U, st->digest_hex);
  st->elapsed_seconds = now_seconds() - t0;
  st->ops_per_second =
      (st->elapsed_seconds > 0.0) ? ((double)st->iterations / st->elapsed_seconds)
                                  : 0.0;
}

/* ---- JSON emission ---- */

static void print_json_escaped(const char *s) {
  putchar('"');
  while (*s != '\0') {
    unsigned char c = (unsigned char)*s++;
    if (c == '"') {
      fputs("\\\"", stdout);
    } else if (c == '\\') {
      fputs("\\\\", stdout);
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
  double v;
  if (scale == 1.0) {
    return base;
  }
  v = ((double)base * scale) + 0.5;
  if (v < 1.0) {
    return 1ULL;
  }
  return (uint64_t)v;
}

int main(int argc, char **argv) {
  uint64_t seed = 0x7c41d82e9f05a3b1ULL;
  double scale = 1.0;
  int i;
  ossl_api_t api;
  const char *openssl_ver;
  target_stats_t targets[3];
  failure_log_t failures;
  keccak_state_t vhst;
  uint8_t vdig[32];
  char vdig_hex[65];
  uint64_t total_iterations = 0U;
  uint64_t total_checks = 0U;
  uint64_t total_mismatches = 0U;
  double t_start;
  double total_elapsed;

  for (i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--seed") == 0 && (i + 1) < argc) {
      char *end = NULL;
      errno = 0;
      seed = (uint64_t)strtoull(argv[++i], &end, 0);
      if (errno != 0 || end == NULL || *end != '\0') {
        fprintf(stderr, "error: invalid --seed value: %s\n", argv[i]);
        return 2;
      }
    } else if (strcmp(argv[i], "--scale") == 0 && (i + 1) < argc) {
      char *end = NULL;
      errno = 0;
      scale = strtod(argv[++i], &end);
      if (errno != 0 || end == NULL || *end != '\0' || !(scale > 0.0)) {
        fprintf(stderr, "error: invalid --scale value: %s\n", argv[i]);
        return 2;
      }
    } else {
      fprintf(stderr, "usage: %s [--seed <uint64>] [--scale <float>]\n",
              argv[0]);
      return 2;
    }
  }

  if (ossl_load(&api) != 0) {
    return 2;
  }
  openssl_ver = api.OpenSSL_version(0);
  if (openssl_ver == NULL) {
    openssl_ver = "unknown";
  }

  memset(&failures, 0, sizeof(failures));
  t_start = now_seconds();

  fuzz_ecdsa_p384(&api, seed, scale_iters(2000ULL, scale), &targets[0],
                  &failures);
  fuzz_mlkem1024(&api, seed, scale_iters(2500ULL, scale), &targets[1],
                 &failures);
  fuzz_mldsa87(&api, seed, scale_iters(1000ULL, scale), &targets[2],
               &failures);

  total_elapsed = now_seconds() - t_start;

  sha3_256_init(&vhst);
  digest_str(&vhst, "diff_fuzz_asym_pqc:");
  digest_u64(&vhst, seed);
  for (i = 0; i < 3; i++) {
    total_iterations += targets[i].iterations;
    total_checks += targets[i].valid_checks + targets[i].adversarial_checks;
    total_mismatches += targets[i].mismatches;
    digest_str(&vhst, targets[i].name);
    digest_u64(&vhst, targets[i].iterations);
    digest_u64(&vhst, targets[i].valid_checks);
    digest_u64(&vhst, targets[i].adversarial_checks);
    digest_u64(&vhst, targets[i].mismatches);
    digest_absorb(&vhst, targets[i].digest, 32U);
  }
  keccak_finalize(&vhst);
  keccak_squeeze(&vhst, vdig, 32U);
  bytes_to_hex(vdig, 32U, vdig_hex);

  printf("{\n");
  printf("  \"binary\": \"diff_fuzz_asym_pqc\",\n");
  printf("  \"seed\": \"0x%016" PRIx64 "\",\n", seed);
  printf("  \"scale\": %.6g,\n", scale);
  printf("  \"openssl_version\": ");
  print_json_escaped(openssl_ver);
  printf(",\n");
  printf("  \"total_iterations\": %" PRIu64 ",\n", total_iterations);
  printf("  \"total_checks\": %" PRIu64 ",\n", total_checks);
  printf("  \"total_mismatches\": %" PRIu64 ",\n", total_mismatches);
  printf("  \"elapsed_seconds\": %.6f,\n", total_elapsed);
  printf("  \"verdict_digest\": \"%s\",\n", vdig_hex);
  printf("  \"targets\": [\n");
  for (i = 0; i < 3; i++) {
    printf("    {\n");
    printf("      \"name\": \"%s\",\n", targets[i].name);
    printf("      \"iterations\": %" PRIu64 ",\n", targets[i].iterations);
    printf("      \"valid_checks\": %" PRIu64 ",\n", targets[i].valid_checks);
    printf("      \"adversarial_checks\": %" PRIu64 ",\n",
           targets[i].adversarial_checks);
    printf("      \"mismatches\": %" PRIu64 ",\n", targets[i].mismatches);
    printf("      \"elapsed_seconds\": %.6f,\n", targets[i].elapsed_seconds);
    printf("      \"ops_per_second\": %.2f,\n", targets[i].ops_per_second);
    printf("      \"target_digest\": \"%s\"\n", targets[i].digest_hex);
    printf("    }%s\n", (i < 2) ? "," : "");
  }
  printf("  ],\n");
  printf("  \"failures\": [");
  if (failures.count > 0U) {
    size_t f;
    printf("\n");
    for (f = 0U; f < failures.count; f++) {
      printf("    {\"target\": ");
      print_json_escaped(failures.recs[f].target);
      printf(", \"iteration\": %" PRIu64 ", \"check\": ",
             failures.recs[f].iteration);
      print_json_escaped(failures.recs[f].check);
      printf(", \"detail\": ");
      print_json_escaped(failures.recs[f].detail);
      printf("}%s\n", (f + 1U < failures.count) ? "," : "");
    }
    printf("  ");
  }
  printf("]\n");
  printf("}\n");

  return (total_mismatches == 0U) ? 0 : 1;
}
