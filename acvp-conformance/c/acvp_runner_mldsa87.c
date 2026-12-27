/* NIST ACVP conformance line-protocol runner for FIPS 204 ML-DSA-87.
 *
 * Links against unmodified verified C99 case-study sources:
 *   mldsa87-case-study/c/{mldsa87_ntt,mldsa87_codec,mldsa87_keygen,mldsa87_sign}.c
 *   sha3-kdf-case-study/c/sha3_keccak.c
 *
 * Supported commands (one per ASCII line on stdin; one response line on stdout):
 *   MLDSA_KEYGEN <xi32>
 *   MLDSA_SIGN_EXT <sk4896> <msg> <ctx> <rnd32>
 *   MLDSA_SIGN_INT <sk4896> <msg> <rnd32>
 *   MLDSA_SIGN_MU <sk4896> <mu64> <rnd32>
 *   MLDSA_VERIFY_EXT <pk_hex> <msg> <ctx> <sig_hex>
 *   MLDSA_VERIFY_INT <pk_hex> <msg> <sig_hex>
 *   MLDSA_VERIFY_MU <pk_hex> <mu64> <sig_hex>
 */
#include "acvp_hex_io.h"
#include "mldsa87_keygen_spec.h"
#include "mldsa87_sign_spec.h"

static uint8_t g_pk[MLDSA_PK_BYTES];
static uint8_t g_sk[MLDSA_SK_BYTES];
static uint8_t g_sig[MLDSA_SIG_BYTES];

static void handle_keygen(const char *xi_hex) {
  uint8_t *xi_buf = NULL;
  size_t xi_len = 0U;
  uint8_t xi[MLDSA_SEED_BYTES];

  if (acvp_hex_decode_alloc(xi_hex, &xi_buf, &xi_len) != 0) {
    printf("ERR invalid_args\n");
    return;
  }
  if (xi_len != MLDSA_SEED_BYTES) {
    free(xi_buf);
    printf("ERR bad_seed_len\n");
    return;
  }
  memcpy(xi, xi_buf, MLDSA_SEED_BYTES);
  free(xi_buf);

  if (mldsa87_keygen_internal(g_pk, g_sk, xi) != 0) {
    printf("ERR keygen_failed\n");
    return;
  }

  printf("OK ");
  acvp_print_hex(g_pk, MLDSA_PK_BYTES);
  putchar(' ');
  acvp_print_hex(g_sk, MLDSA_SK_BYTES);
  putchar('\n');
}

static void handle_sign_ext(const char *sk_hex,
                            const char *msg_hex,
                            const char *ctx_hex,
                            const char *rnd_hex) {
  uint8_t rnd[MLDSA_RNDBYTES];
  uint8_t *sk_buf = NULL;
  uint8_t *msg = NULL;
  uint8_t *ctx = NULL;
  size_t sk_len = 0U;
  size_t msg_len = 0U;
  size_t ctx_len = 0U;
  int rc;

  if (acvp_hex_decode_alloc(sk_hex, &sk_buf, &sk_len) != 0) {
    printf("ERR invalid_args\n");
    return;
  }
  if (sk_len != MLDSA_SK_BYTES) {
    free(sk_buf);
    printf("ERR bad_sk_len\n");
    return;
  }
  memcpy(g_sk, sk_buf, MLDSA_SK_BYTES);
  free(sk_buf);

  if (acvp_hex_decode_exact(rnd_hex, rnd, MLDSA_RNDBYTES) != 0 ||
      acvp_hex_decode_alloc(msg_hex, &msg, &msg_len) != 0 ||
      acvp_hex_decode_alloc(ctx_hex, &ctx, &ctx_len) != 0) {
    free(msg);
    free(ctx);
    printf("ERR invalid_args\n");
    return;
  }

  rc = mldsa87_sign(g_sig,
                    g_sk,
                    acvp_nonnull_read(msg, msg_len),
                    msg_len,
                    acvp_nonnull_read(ctx, ctx_len),
                    ctx_len,
                    rnd);
  free(msg);
  free(ctx);

  if (rc != 0) {
    printf("ERR sign_failed\n");
    return;
  }

  printf("OK ");
  acvp_print_hex(g_sig, MLDSA_SIG_BYTES);
  putchar('\n');
}

static void handle_sign_int(const char *sk_hex,
                            const char *msg_hex,
                            const char *rnd_hex) {
  uint8_t rnd[MLDSA_RNDBYTES];
  uint8_t *sk_buf = NULL;
  uint8_t *msg = NULL;
  size_t sk_len = 0U;
  size_t msg_len = 0U;
  int rc;

  if (acvp_hex_decode_alloc(sk_hex, &sk_buf, &sk_len) != 0) {
    printf("ERR invalid_args\n");
    return;
  }
  if (sk_len != MLDSA_SK_BYTES) {
    free(sk_buf);
    printf("ERR bad_sk_len\n");
    return;
  }
  memcpy(g_sk, sk_buf, MLDSA_SK_BYTES);
  free(sk_buf);

  if (acvp_hex_decode_exact(rnd_hex, rnd, MLDSA_RNDBYTES) != 0 ||
      acvp_hex_decode_alloc(msg_hex, &msg, &msg_len) != 0) {
    free(msg);
    printf("ERR invalid_args\n");
    return;
  }

  rc = mldsa87_sign_internal(g_sig,
                             g_sk,
                             acvp_nonnull_read(msg, msg_len),
                             msg_len,
                             rnd);
  free(msg);

  if (rc != 0) {
    printf("ERR sign_failed\n");
    return;
  }

  printf("OK ");
  acvp_print_hex(g_sig, MLDSA_SIG_BYTES);
  putchar('\n');
}

static void handle_sign_mu(const char *sk_hex,
                           const char *mu_hex,
                           const char *rnd_hex) {
  uint8_t mu[MLDSA_CRH_BYTES];
  uint8_t rnd[MLDSA_RNDBYTES];
  uint8_t *sk_buf = NULL;
  size_t sk_len = 0U;

  if (acvp_hex_decode_alloc(sk_hex, &sk_buf, &sk_len) != 0) {
    printf("ERR invalid_args\n");
    return;
  }
  if (sk_len != MLDSA_SK_BYTES) {
    free(sk_buf);
    printf("ERR bad_sk_len\n");
    return;
  }
  memcpy(g_sk, sk_buf, MLDSA_SK_BYTES);
  free(sk_buf);

  if (acvp_hex_decode_exact(mu_hex, mu, MLDSA_CRH_BYTES) != 0 ||
      acvp_hex_decode_exact(rnd_hex, rnd, MLDSA_RNDBYTES) != 0) {
    printf("ERR invalid_args\n");
    return;
  }

  if (mldsa87_sign_internal_mu(g_sig, g_sk, mu, rnd) != 0) {
    printf("ERR sign_failed\n");
    return;
  }

  printf("OK ");
  acvp_print_hex(g_sig, MLDSA_SIG_BYTES);
  putchar('\n');
}

static void handle_verify_ext(const char *pk_hex,
                              const char *msg_hex,
                              const char *ctx_hex,
                              const char *sig_hex) {
  uint8_t *pk = NULL;
  uint8_t *msg = NULL;
  uint8_t *ctx = NULL;
  uint8_t *sig = NULL;
  size_t pk_len = 0U;
  size_t msg_len = 0U;
  size_t ctx_len = 0U;
  size_t sig_len = 0U;
  int ok = 0;

  if (acvp_hex_decode_alloc(pk_hex, &pk, &pk_len) != 0 ||
      acvp_hex_decode_alloc(msg_hex, &msg, &msg_len) != 0 ||
      acvp_hex_decode_alloc(ctx_hex, &ctx, &ctx_len) != 0 ||
      acvp_hex_decode_alloc(sig_hex, &sig, &sig_len) != 0) {
    free(pk);
    free(msg);
    free(ctx);
    free(sig);
    printf("ERR invalid_hex\n");
    return;
  }

  if (pk_len == MLDSA_PK_BYTES && sig_len == MLDSA_SIG_BYTES) {
    int rc = mldsa87_verify(pk,
                            acvp_nonnull_read(msg, msg_len),
                            msg_len,
                            acvp_nonnull_read(ctx, ctx_len),
                            ctx_len,
                            sig);
    ok = (rc == 0) ? 1 : 0;
  }

  free(pk);
  free(msg);
  free(ctx);
  free(sig);
  printf("OK %d\n", ok);
}

static void handle_verify_int(const char *pk_hex,
                              const char *msg_hex,
                              const char *sig_hex) {
  uint8_t *pk = NULL;
  uint8_t *msg = NULL;
  uint8_t *sig = NULL;
  size_t pk_len = 0U;
  size_t msg_len = 0U;
  size_t sig_len = 0U;
  int ok = 0;

  if (acvp_hex_decode_alloc(pk_hex, &pk, &pk_len) != 0 ||
      acvp_hex_decode_alloc(msg_hex, &msg, &msg_len) != 0 ||
      acvp_hex_decode_alloc(sig_hex, &sig, &sig_len) != 0) {
    free(pk);
    free(msg);
    free(sig);
    printf("ERR invalid_hex\n");
    return;
  }

  if (pk_len == MLDSA_PK_BYTES && sig_len == MLDSA_SIG_BYTES) {
    int rc = mldsa87_verify_internal(pk,
                                     acvp_nonnull_read(msg, msg_len),
                                     msg_len,
                                     sig);
    ok = (rc == 0) ? 1 : 0;
  }

  free(pk);
  free(msg);
  free(sig);
  printf("OK %d\n", ok);
}

static void handle_verify_mu(const char *pk_hex,
                             const char *mu_hex,
                             const char *sig_hex) {
  uint8_t *pk = NULL;
  uint8_t *mu = NULL;
  uint8_t *sig = NULL;
  size_t pk_len = 0U;
  size_t mu_len = 0U;
  size_t sig_len = 0U;
  int ok = 0;

  if (acvp_hex_decode_alloc(pk_hex, &pk, &pk_len) != 0 ||
      acvp_hex_decode_alloc(mu_hex, &mu, &mu_len) != 0 ||
      acvp_hex_decode_alloc(sig_hex, &sig, &sig_len) != 0) {
    free(pk);
    free(mu);
    free(sig);
    printf("ERR invalid_hex\n");
    return;
  }

  if (pk_len == MLDSA_PK_BYTES &&
      mu_len == MLDSA_CRH_BYTES &&
      sig_len == MLDSA_SIG_BYTES) {
    int rc = mldsa87_verify_internal_mu(pk, mu, sig);
    ok = (rc == 0) ? 1 : 0;
  }

  free(pk);
  free(mu);
  free(sig);
  printf("OK %d\n", ok);
}

int main(void) {
  char *line = NULL;
  size_t cap = 0U;
  char *tokens[8];
  long nread;

  /* Silence -Wunused-function for shared header helpers unused in this runner. */
  (void)acvp_nonnull_write;
  (void)acvp_parse_u64;

  while ((nread = acvp_read_line(stdin, &line, &cap)) >= 0L) {
    size_t ntok = acvp_split_tokens(line, tokens, 8U);
    if (ntok == 0U) {
      continue;
    }

    if (strcmp(tokens[0], "MLDSA_KEYGEN") == 0) {
      if (ntok != 2U) {
        printf("ERR bad_arity\n");
      } else {
        handle_keygen(tokens[1]);
      }
    } else if (strcmp(tokens[0], "MLDSA_SIGN_EXT") == 0) {
      if (ntok != 5U) {
        printf("ERR bad_arity\n");
      } else {
        handle_sign_ext(tokens[1], tokens[2], tokens[3], tokens[4]);
      }
    } else if (strcmp(tokens[0], "MLDSA_SIGN_INT") == 0) {
      if (ntok != 4U) {
        printf("ERR bad_arity\n");
      } else {
        handle_sign_int(tokens[1], tokens[2], tokens[3]);
      }
    } else if (strcmp(tokens[0], "MLDSA_SIGN_MU") == 0) {
      if (ntok != 4U) {
        printf("ERR bad_arity\n");
      } else {
        handle_sign_mu(tokens[1], tokens[2], tokens[3]);
      }
    } else if (strcmp(tokens[0], "MLDSA_VERIFY_EXT") == 0) {
      if (ntok != 5U) {
        printf("ERR bad_arity\n");
      } else {
        handle_verify_ext(tokens[1], tokens[2], tokens[3], tokens[4]);
      }
    } else if (strcmp(tokens[0], "MLDSA_VERIFY_INT") == 0) {
      if (ntok != 4U) {
        printf("ERR bad_arity\n");
      } else {
        handle_verify_int(tokens[1], tokens[2], tokens[3]);
      }
    } else if (strcmp(tokens[0], "MLDSA_VERIFY_MU") == 0) {
      if (ntok != 4U) {
        printf("ERR bad_arity\n");
      } else {
        handle_verify_mu(tokens[1], tokens[2], tokens[3]);
      }
    } else {
      printf("ERR unknown_command\n");
    }
    fflush(stdout);
  }

  free(line);
  return 0;
}
