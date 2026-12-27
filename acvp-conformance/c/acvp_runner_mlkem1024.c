/* NIST ACVP conformance line-protocol runner for FIPS 203 ML-KEM-1024.
 *
 * Links against unmodified verified C99 case-study sources:
 *   mlkem1024-case-study/c/{mlkem1024_ntt,mlkem1024_codec,mlkem1024_pke,mlkem1024_kem}.c
 *   sha3-kdf-case-study/c/sha3_keccak.c
 *
 * Supported commands (one per ASCII line on stdin; one response line on stdout):
 *   MLKEM_KEYGEN <d32> <z32>
 *   MLKEM_ENCAPS <ek1568> <m32>
 *   MLKEM_DECAPS <dk3168> <ct1568>
 *   MLKEM_CHECK_EK <ek_hex>
 *   MLKEM_CHECK_DK <dk_hex>
 */
#include "acvp_hex_io.h"
#include "mlkem1024_kem_spec.h"

static uint8_t g_ek[MLKEM_EK_BYTES];
static uint8_t g_dk[MLKEM_DK_BYTES];
static uint8_t g_ct[MLKEM_CT_BYTES];
static uint8_t g_ss[MLKEM_SS_BYTES];

static void handle_keygen(const char *d_hex, const char *z_hex) {
  uint8_t d[MLKEM_SEED_BYTES];
  uint8_t z[MLKEM_SEED_BYTES];

  if (acvp_hex_decode_exact(d_hex, d, MLKEM_SEED_BYTES) != 0 ||
      acvp_hex_decode_exact(z_hex, z, MLKEM_SEED_BYTES) != 0) {
    printf("ERR invalid_args\n");
    return;
  }
  if (mlkem1024_keygen_internal(d, z, g_ek, g_dk) != 0) {
    printf("ERR keygen_failed\n");
    return;
  }

  printf("OK ");
  acvp_print_hex(g_ek, MLKEM_EK_BYTES);
  putchar(' ');
  acvp_print_hex(g_dk, MLKEM_DK_BYTES);
  putchar('\n');
}

static void handle_encaps(const char *ek_hex, const char *m_hex) {
  uint8_t m[MLKEM_SEED_BYTES];

  if (acvp_hex_decode_exact(ek_hex, g_ek, MLKEM_EK_BYTES) != 0 ||
      acvp_hex_decode_exact(m_hex, m, MLKEM_SEED_BYTES) != 0) {
    printf("ERR invalid_args\n");
    return;
  }
  if (mlkem1024_encaps_internal(g_ek, m, g_ct, g_ss) != 0) {
    printf("ERR encaps_failed\n");
    return;
  }

  printf("OK ");
  acvp_print_hex(g_ct, MLKEM_CT_BYTES);
  putchar(' ');
  acvp_print_hex(g_ss, MLKEM_SS_BYTES);
  putchar('\n');
}

static void handle_decaps(const char *dk_hex, const char *ct_hex) {
  if (acvp_hex_decode_exact(dk_hex, g_dk, MLKEM_DK_BYTES) != 0 ||
      acvp_hex_decode_exact(ct_hex, g_ct, MLKEM_CT_BYTES) != 0) {
    printf("ERR invalid_args\n");
    return;
  }
  if (mlkem1024_decaps_internal(g_dk, g_ct, g_ss) != 0) {
    printf("ERR decaps_failed\n");
    return;
  }

  printf("OK ");
  acvp_print_hex(g_ss, MLKEM_SS_BYTES);
  putchar('\n');
}

static void handle_check_ek(const char *ek_hex) {
  uint8_t *buf = NULL;
  size_t len = 0U;
  int ok = 0;

  if (acvp_hex_decode_alloc(ek_hex, &buf, &len) != 0) {
    printf("ERR invalid_hex\n");
    return;
  }
  if (len == MLKEM_EK_BYTES) {
    ok = (mlkem1024_check_ek(buf) == 0) ? 1 : 0;
  }
  free(buf);
  printf("OK %d\n", ok);
}

static void handle_check_dk(const char *dk_hex) {
  uint8_t *buf = NULL;
  size_t len = 0U;
  int ok = 0;

  if (acvp_hex_decode_alloc(dk_hex, &buf, &len) != 0) {
    printf("ERR invalid_hex\n");
    return;
  }
  if (len == MLKEM_DK_BYTES) {
    ok = (mlkem1024_check_dk(buf) == 0) ? 1 : 0;
  }
  free(buf);
  printf("OK %d\n", ok);
}

int main(void) {
  char *line = NULL;
  size_t cap = 0U;
  char *tokens[8];
  long nread;

  /* Silence -Wunused-function for shared header helpers unused in this runner. */
  (void)acvp_nonnull_read;
  (void)acvp_nonnull_write;
  (void)acvp_parse_u64;

  while ((nread = acvp_read_line(stdin, &line, &cap)) >= 0L) {
    size_t ntok = acvp_split_tokens(line, tokens, 8U);
    if (ntok == 0U) {
      continue;
    }

    if (strcmp(tokens[0], "MLKEM_KEYGEN") == 0) {
      if (ntok != 3U) {
        printf("ERR bad_arity\n");
      } else {
        handle_keygen(tokens[1], tokens[2]);
      }
    } else if (strcmp(tokens[0], "MLKEM_ENCAPS") == 0) {
      if (ntok != 3U) {
        printf("ERR bad_arity\n");
      } else {
        handle_encaps(tokens[1], tokens[2]);
      }
    } else if (strcmp(tokens[0], "MLKEM_DECAPS") == 0) {
      if (ntok != 3U) {
        printf("ERR bad_arity\n");
      } else {
        handle_decaps(tokens[1], tokens[2]);
      }
    } else if (strcmp(tokens[0], "MLKEM_CHECK_EK") == 0) {
      if (ntok != 2U) {
        printf("ERR bad_arity\n");
      } else {
        handle_check_ek(tokens[1]);
      }
    } else if (strcmp(tokens[0], "MLKEM_CHECK_DK") == 0) {
      if (ntok != 2U) {
        printf("ERR bad_arity\n");
      } else {
        handle_check_dk(tokens[1]);
      }
    } else {
      printf("ERR unknown_command\n");
    }
    fflush(stdout);
  }

  free(line);
  return 0;
}
