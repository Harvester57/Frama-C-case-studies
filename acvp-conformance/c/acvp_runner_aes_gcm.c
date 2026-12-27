/* Pure ISO C99 NIST ACVP / CAVP conformance runner for verified:
 *   - AES-256-GCM (aes256-gcm-case-study)
 *   - AES-256-ECB (aes256-gcm-case-study)
 *   - AES-128-ECB (aes128-case-study)
 *
 * Line protocol (stdin -> stdout, flushed per line, exit 0 on EOF):
 *   GCM_SEAL <key32> <iv> <aad> <pt>
 *     -> OK <ct_hex> <tag16_hex> | ERR <reason>
 *   GCM_OPEN <key32> <iv> <aad> <ct> <tag16>
 *     -> OK 1 <pt_hex> | OK 0 <zeroed> | ERR <reason>
 *   AES256_ECB_ENC <key32> <pt_multi16>
 *   AES256_ECB_DEC <key32> <ct_multi16>
 *     -> OK <out_hex> | ERR <reason>
 *   AES256_ECB_MCT_ENC <key32> <pt16>
 *   AES256_ECB_MCT_DEC <key32> <ct16>
 *     -> OK <k0>:<in0>:<out0> ... <k99>:<in99>:<out99> | ERR <reason>
 *   AES128_ECB_ENC <key16> <pt_multi16>
 *   AES128_ECB_DEC <key16> <ct_multi16>
 *     -> OK <out_hex> | ERR <reason>
 *   AES128_ECB_MCT_ENC <key16> <pt16>
 *   AES128_ECB_MCT_DEC <key16> <ct16>
 *     -> OK <k0>:<in0>:<out0> ... <k99>:<in99>:<out99> | ERR <reason>
 */
#include "acvp_hex_io.h"
#include "aes256_gcm_spec.h"
#include "aes256_block_spec.h"
#include "aes128.h"

static aes_block_t aes128_block_from_bytes(const uint8_t in[16]) {
  aes_block_t b;
  b.c0.b0 = in[0];
  b.c0.b1 = in[1];
  b.c0.b2 = in[2];
  b.c0.b3 = in[3];
  b.c1.b0 = in[4];
  b.c1.b1 = in[5];
  b.c1.b2 = in[6];
  b.c1.b3 = in[7];
  b.c2.b0 = in[8];
  b.c2.b1 = in[9];
  b.c2.b2 = in[10];
  b.c2.b3 = in[11];
  b.c3.b0 = in[12];
  b.c3.b1 = in[13];
  b.c3.b2 = in[14];
  b.c3.b3 = in[15];
  return b;
}

static void aes128_block_to_bytes(aes_block_t b, uint8_t out[16]) {
  out[0]  = b.c0.b0;
  out[1]  = b.c0.b1;
  out[2]  = b.c0.b2;
  out[3]  = b.c0.b3;
  out[4]  = b.c1.b0;
  out[5]  = b.c1.b1;
  out[6]  = b.c1.b2;
  out[7]  = b.c1.b3;
  out[8]  = b.c2.b0;
  out[9]  = b.c2.b1;
  out[10] = b.c2.b2;
  out[11] = b.c2.b3;
  out[12] = b.c3.b0;
  out[13] = b.c3.b1;
  out[14] = b.c3.b2;
  out[15] = b.c3.b3;
}

static void handle_gcm_seal(char **tokens, size_t ntok) {
  uint8_t key[32];
  uint8_t tag[16];
  uint8_t *iv = NULL;
  uint8_t *aad = NULL;
  uint8_t *pt = NULL;
  uint8_t *ct = NULL;
  size_t iv_len = 0U;
  size_t aad_len = 0U;
  size_t pt_len = 0U;
  int rc;

  if (ntok != 5U) {
    printf("ERR bad_arity\n");
    return;
  }
  if (acvp_hex_decode_exact(tokens[1], key, 32U) != 0) {
    printf("ERR bad_key\n");
    return;
  }
  if (acvp_hex_decode_alloc(tokens[2], &iv, &iv_len) != 0) {
    printf("ERR bad_iv\n");
    return;
  }
  if (acvp_hex_decode_alloc(tokens[3], &aad, &aad_len) != 0) {
    free(iv);
    printf("ERR bad_aad\n");
    return;
  }
  if (acvp_hex_decode_alloc(tokens[4], &pt, &pt_len) != 0) {
    free(iv);
    free(aad);
    printf("ERR bad_pt\n");
    return;
  }
  if (iv_len > (size_t)UINT32_MAX || aad_len > (size_t)UINT32_MAX ||
      pt_len > (size_t)UINT32_MAX) {
    free(iv);
    free(aad);
    free(pt);
    printf("ERR len_overflow\n");
    return;
  }
  if (pt_len > 0U) {
    ct = (uint8_t *)malloc(pt_len);
    if (ct == NULL) {
      free(iv);
      free(aad);
      free(pt);
      printf("ERR oom\n");
      return;
    }
  }

  memset(tag, 0, sizeof(tag));
  rc = aes256_gcm_seal(key,
                       acvp_nonnull_read(iv, iv_len), (uint32_t)iv_len,
                       acvp_nonnull_read(aad, aad_len), (uint32_t)aad_len,
                       acvp_nonnull_read(pt, pt_len), (uint32_t)pt_len,
                       acvp_nonnull_write(ct, pt_len),
                       tag);
  if (rc == 0) {
    printf("OK ");
    acvp_print_hex(ct, pt_len);
    putchar(' ');
    acvp_print_hex(tag, 16U);
    putchar('\n');
  } else {
    printf("ERR seal_failed\n");
  }

  free(iv);
  free(aad);
  free(pt);
  free(ct);
}

static void handle_gcm_open(char **tokens, size_t ntok) {
  uint8_t key[32];
  uint8_t tag[16];
  uint8_t *iv = NULL;
  uint8_t *aad = NULL;
  uint8_t *ct = NULL;
  uint8_t *pt = NULL;
  size_t iv_len = 0U;
  size_t aad_len = 0U;
  size_t ct_len = 0U;
  int rc;

  if (ntok != 6U) {
    printf("ERR bad_arity\n");
    return;
  }
  if (acvp_hex_decode_exact(tokens[1], key, 32U) != 0) {
    printf("ERR bad_key\n");
    return;
  }
  if (acvp_hex_decode_alloc(tokens[2], &iv, &iv_len) != 0) {
    printf("ERR bad_iv\n");
    return;
  }
  if (acvp_hex_decode_alloc(tokens[3], &aad, &aad_len) != 0) {
    free(iv);
    printf("ERR bad_aad\n");
    return;
  }
  if (acvp_hex_decode_alloc(tokens[4], &ct, &ct_len) != 0) {
    free(iv);
    free(aad);
    printf("ERR bad_ct\n");
    return;
  }
  if (acvp_hex_decode_exact(tokens[5], tag, 16U) != 0) {
    free(iv);
    free(aad);
    free(ct);
    printf("ERR bad_tag\n");
    return;
  }
  if (iv_len > (size_t)UINT32_MAX || aad_len > (size_t)UINT32_MAX ||
      ct_len > (size_t)UINT32_MAX) {
    free(iv);
    free(aad);
    free(ct);
    printf("ERR len_overflow\n");
    return;
  }
  if (ct_len > 0U) {
    pt = (uint8_t *)malloc(ct_len);
    if (pt == NULL) {
      free(iv);
      free(aad);
      free(ct);
      printf("ERR oom\n");
      return;
    }
    memset(pt, 0xA5, ct_len);
  }

  rc = aes256_gcm_open(key,
                       acvp_nonnull_read(iv, iv_len), (uint32_t)iv_len,
                       acvp_nonnull_read(aad, aad_len), (uint32_t)aad_len,
                       acvp_nonnull_read(ct, ct_len), (uint32_t)ct_len,
                       tag,
                       acvp_nonnull_write(pt, ct_len));
  if (rc == 0) {
    printf("OK 1 ");
    acvp_print_hex(pt, ct_len);
    putchar('\n');
  } else {
    int zeroed = 1;
    size_t i;
    for (i = 0U; i < ct_len; i++) {
      if (pt[i] != 0U) {
        zeroed = 0;
        break;
      }
    }
    printf("OK 0 %d\n", zeroed);
  }

  free(iv);
  free(aad);
  free(ct);
  free(pt);
}

static void handle_aes256_ecb(char **tokens, size_t ntok, int is_enc) {
  uint8_t key[32];
  uint8_t *in = NULL;
  uint8_t *out = NULL;
  size_t in_len = 0U;
  size_t off;
  aes256_key_t k_struct;
  aes256_rk_t rk;

  if (ntok != 3U) {
    printf("ERR bad_arity\n");
    return;
  }
  if (acvp_hex_decode_exact(tokens[1], key, 32U) != 0) {
    printf("ERR bad_key\n");
    return;
  }
  if (acvp_hex_decode_alloc(tokens[2], &in, &in_len) != 0) {
    printf("ERR bad_input\n");
    return;
  }
  if ((in_len % 16U) != 0U) {
    free(in);
    printf("ERR bad_block_len\n");
    return;
  }
  if (in_len > 0U) {
    out = (uint8_t *)malloc(in_len);
    if (out == NULL) {
      free(in);
      printf("ERR oom\n");
      return;
    }
  }

  k_struct = aes256_key_from_bytes(key);
  aes256_key_expand_ct(k_struct, &rk);
  for (off = 0U; off < in_len; off += 16U) {
    aes256_block_t blk = aes256_block_from_bytes(&in[off]);
    aes256_block_t res = is_enc ? aes256_encrypt_block_ct(&rk, blk)
                                : aes256_decrypt_block_ct(&rk, blk);
    aes256_block_to_bytes(res, &out[off]);
  }
  aes256_rk_zero(&rk);

  printf("OK ");
  acvp_print_hex(out, in_len);
  putchar('\n');

  free(in);
  free(out);
}

static void handle_aes256_ecb_mct(char **tokens, size_t ntok, int is_enc) {
  uint8_t key[32];
  uint8_t in_blk[16];
  uint8_t out998[16];
  uint8_t out999[16];
  aes256_rk_t rk;
  unsigned int i;
  unsigned int j;
  unsigned int b;

  if (ntok != 3U) {
    printf("ERR bad_arity\n");
    return;
  }
  if (acvp_hex_decode_exact(tokens[1], key, 32U) != 0) {
    printf("ERR bad_key\n");
    return;
  }
  if (acvp_hex_decode_exact(tokens[2], in_blk, 16U) != 0) {
    printf("ERR bad_block\n");
    return;
  }

  printf("OK");
  for (i = 0U; i < 100U; i++) {
    aes256_key_t k_struct = aes256_key_from_bytes(key);
    aes256_block_t cur_blk = aes256_block_from_bytes(in_blk);
    aes256_block_t prev_blk = cur_blk;

    aes256_key_expand_ct(k_struct, &rk);
    for (j = 0U; j < 1000U; j++) {
      if (j == 999U) {
        prev_blk = cur_blk;
      }
      cur_blk = is_enc ? aes256_encrypt_block_ct(&rk, cur_blk)
                       : aes256_decrypt_block_ct(&rk, cur_blk);
    }

    aes256_block_to_bytes(prev_blk, out998);
    aes256_block_to_bytes(cur_blk, out999);

    putchar(' ');
    acvp_print_hex(key, 32U);
    putchar(':');
    acvp_print_hex(in_blk, 16U);
    putchar(':');
    acvp_print_hex(out999, 16U);

    for (b = 0U; b < 16U; b++) {
      key[b] = (uint8_t)(key[b] ^ out998[b]);
      key[16U + b] = (uint8_t)(key[16U + b] ^ out999[b]);
    }
    memcpy(in_blk, out999, 16U);
  }
  aes256_rk_zero(&rk);
  putchar('\n');
}

static void handle_aes128_ecb(char **tokens, size_t ntok, int is_enc) {
  uint8_t key[16];
  uint8_t *in = NULL;
  uint8_t *out = NULL;
  size_t in_len = 0U;
  size_t off;
  aes_block_t k_blk;

  if (ntok != 3U) {
    printf("ERR bad_arity\n");
    return;
  }
  if (acvp_hex_decode_exact(tokens[1], key, 16U) != 0) {
    printf("ERR bad_key\n");
    return;
  }
  if (acvp_hex_decode_alloc(tokens[2], &in, &in_len) != 0) {
    printf("ERR bad_input\n");
    return;
  }
  if ((in_len % 16U) != 0U) {
    free(in);
    printf("ERR bad_block_len\n");
    return;
  }
  if (in_len > 0U) {
    out = (uint8_t *)malloc(in_len);
    if (out == NULL) {
      free(in);
      printf("ERR oom\n");
      return;
    }
  }

  k_blk = aes128_block_from_bytes(key);
  for (off = 0U; off < in_len; off += 16U) {
    aes_block_t blk = aes128_block_from_bytes(&in[off]);
    aes_block_t res = is_enc ? aes128_encrypt_block_ct(blk, k_blk)
                             : aes128_decrypt_block_ct(blk, k_blk);
    aes128_block_to_bytes(res, &out[off]);
  }

  printf("OK ");
  acvp_print_hex(out, in_len);
  putchar('\n');

  free(in);
  free(out);
}

static void handle_aes128_ecb_mct(char **tokens, size_t ntok, int is_enc) {
  uint8_t key[16];
  uint8_t in_blk[16];
  uint8_t out999[16];
  unsigned int i;
  unsigned int j;
  unsigned int b;

  if (ntok != 3U) {
    printf("ERR bad_arity\n");
    return;
  }
  if (acvp_hex_decode_exact(tokens[1], key, 16U) != 0) {
    printf("ERR bad_key\n");
    return;
  }
  if (acvp_hex_decode_exact(tokens[2], in_blk, 16U) != 0) {
    printf("ERR bad_block\n");
    return;
  }

  printf("OK");
  for (i = 0U; i < 100U; i++) {
    aes_block_t k_blk = aes128_block_from_bytes(key);
    aes_block_t cur_blk = aes128_block_from_bytes(in_blk);

    for (j = 0U; j < 1000U; j++) {
      cur_blk = is_enc ? aes128_encrypt_block_ct(cur_blk, k_blk)
                       : aes128_decrypt_block_ct(cur_blk, k_blk);
    }

    aes128_block_to_bytes(cur_blk, out999);

    putchar(' ');
    acvp_print_hex(key, 16U);
    putchar(':');
    acvp_print_hex(in_blk, 16U);
    putchar(':');
    acvp_print_hex(out999, 16U);

    for (b = 0U; b < 16U; b++) {
      key[b] = (uint8_t)(key[b] ^ out999[b]);
    }
    memcpy(in_blk, out999, 16U);
  }
  putchar('\n');
}

int main(void) {
  char *line_buf = NULL;
  size_t line_cap = 0U;
  char *tokens[16];
  long nread;

  (void)acvp_parse_u64;

  while ((nread = acvp_read_line(stdin, &line_buf, &line_cap)) >= 0L) {
    size_t ntok = acvp_split_tokens(line_buf, tokens, 16U);
    if (ntok == 0U) {
      continue;
    }

    if (strcmp(tokens[0], "GCM_SEAL") == 0) {
      handle_gcm_seal(tokens, ntok);
    } else if (strcmp(tokens[0], "GCM_OPEN") == 0) {
      handle_gcm_open(tokens, ntok);
    } else if (strcmp(tokens[0], "AES256_ECB_ENC") == 0) {
      handle_aes256_ecb(tokens, ntok, 1);
    } else if (strcmp(tokens[0], "AES256_ECB_DEC") == 0) {
      handle_aes256_ecb(tokens, ntok, 0);
    } else if (strcmp(tokens[0], "AES256_ECB_MCT_ENC") == 0) {
      handle_aes256_ecb_mct(tokens, ntok, 1);
    } else if (strcmp(tokens[0], "AES256_ECB_MCT_DEC") == 0) {
      handle_aes256_ecb_mct(tokens, ntok, 0);
    } else if (strcmp(tokens[0], "AES128_ECB_ENC") == 0) {
      handle_aes128_ecb(tokens, ntok, 1);
    } else if (strcmp(tokens[0], "AES128_ECB_DEC") == 0) {
      handle_aes128_ecb(tokens, ntok, 0);
    } else if (strcmp(tokens[0], "AES128_ECB_MCT_ENC") == 0) {
      handle_aes128_ecb_mct(tokens, ntok, 1);
    } else if (strcmp(tokens[0], "AES128_ECB_MCT_DEC") == 0) {
      handle_aes128_ecb_mct(tokens, ntok, 0);
    } else {
      printf("ERR unknown_command\n");
    }
    fflush(stdout);
  }

  free(line_buf);
  return 0;
}
