/* Pure ISO C99 NIST ACVP conformance runner for verified sha3-kdf-case-study:
 *   - SHA3-256 / SHA3-384 / SHA3-512 (AFT, MCT, LDT)
 *   - SHAKE128 / SHAKE256 (AFT, VOT, MCT)
 *   - SHA-384 (AFT, MCT, LDT)
 *   - HMAC-SHA-384 (AFT)
 *   - HKDF-SHA-384 (Extract, Expand, One-Shot; RFC 5869 / SP 800-56C / TLS 1.3)
 *
 * Line protocol (stdin -> stdout, flushed per line, exit 0 on EOF):
 *   SHA3_256 <msg> -> OK <md32_hex>
 *   SHA3_384 <msg> -> OK <md48_hex>
 *   SHA3_512 <msg> -> OK <md64_hex>
 *   SHAKE128 <out_bytes> <msg> -> OK <md_hex>
 *   SHAKE256 <out_bytes> <msg> -> OK <md_hex>
 *   SHA384 <msg> -> OK <md48_hex>
 *   HMAC_SHA384 <key> <msg> -> OK <mac48_hex>
 *   HKDF_EXTRACT <salt> <ikm> -> OK <prk48_hex> | ERR <reason>
 *   HKDF_EXPAND <prk48> <info> <okm_len> -> OK <okm_hex> | ERR <reason>
 *   HKDF_SHA384 <salt> <ikm> <info> <okm_len> -> OK <okm_hex> | ERR <reason>
 *   SHA3_MCT <256|384|512> <seed> -> OK <md0> ... <md99>
 *   SHAKE_MCT <128|256> <min_out_bytes> <max_out_bytes> <seed>
 *     -> OK <bits0>:<md0> ... <bits99>:<md99>
 *   SHA384_MCT <seed48> -> OK <md0> ... <md99>
 *   LDT <sha3_256|sha3_384|sha3_512|sha384> <tile_hex> <full_bytes>
 *     -> OK <md_hex>
 */
#include "acvp_hex_io.h"
#include "sha3_keccak_spec.h"
#include "sha384_spec.h"
#include "hmac_hkdf_spec.h"

static uint8_t ldt_tile_buf[SHA3_MAX_MSG_LEN];

static void absorb_chunked(keccak_state_t *st, const uint8_t *msg, size_t msg_len) {
  size_t off = 0U;
  while (off < msg_len) {
    size_t rem = msg_len - off;
    uint32_t chunk = (rem > (size_t)SHA3_MAX_MSG_LEN) ? SHA3_MAX_MSG_LEN : (uint32_t)rem;
    keccak_absorb(st, &msg[off], chunk);
    off += (size_t)chunk;
  }
}

static void squeeze_chunked(keccak_state_t *st, uint8_t *out, size_t out_len) {
  size_t off = 0U;
  while (off < out_len) {
    size_t rem = out_len - off;
    uint32_t chunk = (rem > (size_t)SHAKE_MAX_OUT_LEN) ? SHAKE_MAX_OUT_LEN : (uint32_t)rem;
    keccak_squeeze(st, &out[off], chunk);
    off += (size_t)chunk;
  }
}

static void sha384_update_chunked(sha384_state_t *st, const uint8_t *msg, size_t msg_len) {
  size_t off = 0U;
  while (off < msg_len) {
    size_t rem = msg_len - off;
    uint32_t chunk = (rem > (size_t)SHA384_MAX_MSG_LEN) ? SHA384_MAX_MSG_LEN : (uint32_t)rem;
    sha384_update(st, &msg[off], chunk);
    off += (size_t)chunk;
  }
}

static void handle_sha3(char **tokens, size_t ntok, uint32_t bits) {
  uint8_t *msg = NULL;
  size_t msg_len = 0U;
  uint8_t out[64];
  keccak_state_t st;
  uint32_t digest_len;

  if (ntok != 2U) {
    printf("ERR bad_arity\n");
    return;
  }
  if (acvp_hex_decode_alloc(tokens[1], &msg, &msg_len) != 0) {
    printf("ERR bad_msg\n");
    return;
  }

  if (bits == 256U) {
    sha3_256_init(&st);
    digest_len = SHA3_256_DIGEST_LEN;
  } else if (bits == 384U) {
    sha3_384_init(&st);
    digest_len = SHA3_384_DIGEST_LEN;
  } else {
    sha3_512_init(&st);
    digest_len = SHA3_512_DIGEST_LEN;
  }

  absorb_chunked(&st, msg, msg_len);
  keccak_finalize(&st);
  keccak_squeeze(&st, out, digest_len);

  printf("OK ");
  acvp_print_hex(out, (size_t)digest_len);
  putchar('\n');

  free(msg);
}

static void handle_shake(char **tokens, size_t ntok, int is_256) {
  uint64_t out_bytes_u64 = 0ULL;
  size_t out_bytes;
  uint8_t *msg = NULL;
  size_t msg_len = 0U;
  uint8_t *out = NULL;
  keccak_state_t st;

  if (ntok != 3U) {
    printf("ERR bad_arity\n");
    return;
  }
  if (acvp_parse_u64(tokens[1], &out_bytes_u64) != 0) {
    printf("ERR bad_out_bytes\n");
    return;
  }
  if (out_bytes_u64 > (uint64_t)SIZE_MAX) {
    printf("ERR out_bytes_overflow\n");
    return;
  }
  out_bytes = (size_t)out_bytes_u64;

  if (acvp_hex_decode_alloc(tokens[2], &msg, &msg_len) != 0) {
    printf("ERR bad_msg\n");
    return;
  }
  if (out_bytes > 0U) {
    out = (uint8_t *)malloc(out_bytes);
    if (out == NULL) {
      free(msg);
      printf("ERR oom\n");
      return;
    }
  }

  if (is_256) {
    shake256_init(&st);
  } else {
    shake128_init(&st);
  }
  absorb_chunked(&st, msg, msg_len);
  keccak_finalize(&st);
  squeeze_chunked(&st, out, out_bytes);

  printf("OK ");
  acvp_print_hex(out, out_bytes);
  putchar('\n');

  free(msg);
  free(out);
}

static void handle_sha384(char **tokens, size_t ntok) {
  uint8_t *msg = NULL;
  size_t msg_len = 0U;
  uint8_t out[SHA384_DIGEST_LEN];
  sha384_state_t st;

  if (ntok != 2U) {
    printf("ERR bad_arity\n");
    return;
  }
  if (acvp_hex_decode_alloc(tokens[1], &msg, &msg_len) != 0) {
    printf("ERR bad_msg\n");
    return;
  }

  sha384_init(&st);
  sha384_update_chunked(&st, msg, msg_len);
  sha384_final(&st, out);

  printf("OK ");
  acvp_print_hex(out, (size_t)SHA384_DIGEST_LEN);
  putchar('\n');

  free(msg);
}

static void handle_hmac_sha384(char **tokens, size_t ntok) {
  uint8_t *key = NULL;
  uint8_t *msg = NULL;
  size_t key_len = 0U;
  size_t msg_len = 0U;
  uint8_t out[SHA384_DIGEST_LEN];

  if (ntok != 3U) {
    printf("ERR bad_arity\n");
    return;
  }
  if (acvp_hex_decode_alloc(tokens[1], &key, &key_len) != 0) {
    printf("ERR bad_key\n");
    return;
  }
  if (acvp_hex_decode_alloc(tokens[2], &msg, &msg_len) != 0) {
    free(key);
    printf("ERR bad_msg\n");
    return;
  }
  if (key_len > (size_t)HMAC_MAX_KEY_LEN || msg_len > (size_t)HMAC_MAX_MSG_LEN) {
    free(key);
    free(msg);
    printf("ERR hmac_len_exceeded\n");
    return;
  }

  hmac_sha384(acvp_nonnull_read(key, key_len), (uint32_t)key_len,
              acvp_nonnull_read(msg, msg_len), (uint32_t)msg_len,
              out);

  printf("OK ");
  acvp_print_hex(out, (size_t)SHA384_DIGEST_LEN);
  putchar('\n');

  free(key);
  free(msg);
}

static void handle_hkdf_extract(char **tokens, size_t ntok) {
  uint8_t *salt = NULL;
  uint8_t *ikm = NULL;
  size_t salt_len = 0U;
  size_t ikm_len = 0U;
  uint8_t prk[SHA384_DIGEST_LEN];

  if (ntok != 3U) {
    printf("ERR bad_arity\n");
    return;
  }
  if (acvp_hex_decode_alloc(tokens[1], &salt, &salt_len) != 0) {
    printf("ERR bad_salt\n");
    return;
  }
  if (acvp_hex_decode_alloc(tokens[2], &ikm, &ikm_len) != 0) {
    free(salt);
    printf("ERR bad_ikm\n");
    return;
  }
  if (salt_len > (size_t)UINT32_MAX || ikm_len > (size_t)UINT32_MAX) {
    free(salt);
    free(ikm);
    printf("ERR len_overflow\n");
    return;
  }

  hkdf_sha384_extract(acvp_nonnull_read(salt, salt_len), (uint32_t)salt_len,
                      acvp_nonnull_read(ikm, ikm_len), (uint32_t)ikm_len,
                      prk);

  printf("OK ");
  acvp_print_hex(prk, (size_t)SHA384_DIGEST_LEN);
  putchar('\n');

  free(salt);
  free(ikm);
}

static void handle_hkdf_expand(char **tokens, size_t ntok) {
  uint8_t prk[SHA384_DIGEST_LEN];
  uint8_t *info = NULL;
  uint8_t *okm = NULL;
  size_t info_len = 0U;
  uint64_t okm_len_u64 = 0ULL;
  size_t alloc_len = 0U;
  int rc;

  if (ntok != 4U) {
    printf("ERR bad_arity\n");
    return;
  }
  if (acvp_hex_decode_exact(tokens[1], prk, (size_t)SHA384_DIGEST_LEN) != 0) {
    printf("ERR bad_prk\n");
    return;
  }
  if (acvp_hex_decode_alloc(tokens[2], &info, &info_len) != 0) {
    printf("ERR bad_info\n");
    return;
  }
  if (acvp_parse_u64(tokens[3], &okm_len_u64) != 0) {
    free(info);
    printf("ERR bad_okm_len\n");
    return;
  }
  if (info_len > (size_t)UINT32_MAX) {
    free(info);
    printf("ERR len_overflow\n");
    return;
  }
  if (okm_len_u64 > (uint64_t)UINT32_MAX) {
    free(info);
    printf("ERR okm_too_large\n");
    return;
  }
  if (okm_len_u64 > 0ULL && okm_len_u64 <= (uint64_t)HKDF_MAX_OKM_LEN) {
    alloc_len = (size_t)okm_len_u64;
    okm = (uint8_t *)malloc(alloc_len);
    if (okm == NULL) {
      free(info);
      printf("ERR oom\n");
      return;
    }
  }

  rc = hkdf_sha384_expand(prk,
                          acvp_nonnull_read(info, info_len), (uint32_t)info_len,
                          acvp_nonnull_write(okm, alloc_len), (uint32_t)okm_len_u64);
  if (rc != 0) {
    printf("ERR okm_too_large\n");
  } else {
    printf("OK ");
    acvp_print_hex(okm, alloc_len);
    putchar('\n');
  }

  free(info);
  free(okm);
}

static void handle_hkdf_sha384(char **tokens, size_t ntok) {
  uint8_t *salt = NULL;
  uint8_t *ikm = NULL;
  uint8_t *info = NULL;
  uint8_t *okm = NULL;
  size_t salt_len = 0U;
  size_t ikm_len = 0U;
  size_t info_len = 0U;
  uint64_t okm_len_u64 = 0ULL;
  size_t alloc_len = 0U;
  int rc;

  if (ntok != 5U) {
    printf("ERR bad_arity\n");
    return;
  }
  if (acvp_hex_decode_alloc(tokens[1], &salt, &salt_len) != 0) {
    printf("ERR bad_salt\n");
    return;
  }
  if (acvp_hex_decode_alloc(tokens[2], &ikm, &ikm_len) != 0) {
    free(salt);
    printf("ERR bad_ikm\n");
    return;
  }
  if (acvp_hex_decode_alloc(tokens[3], &info, &info_len) != 0) {
    free(salt);
    free(ikm);
    printf("ERR bad_info\n");
    return;
  }
  if (acvp_parse_u64(tokens[4], &okm_len_u64) != 0) {
    free(salt);
    free(ikm);
    free(info);
    printf("ERR bad_okm_len\n");
    return;
  }
  if (salt_len > (size_t)UINT32_MAX || ikm_len > (size_t)UINT32_MAX ||
      info_len > (size_t)UINT32_MAX) {
    free(salt);
    free(ikm);
    free(info);
    printf("ERR len_overflow\n");
    return;
  }
  if (okm_len_u64 > (uint64_t)UINT32_MAX) {
    free(salt);
    free(ikm);
    free(info);
    printf("ERR okm_too_large\n");
    return;
  }
  if (okm_len_u64 > 0ULL && okm_len_u64 <= (uint64_t)HKDF_MAX_OKM_LEN) {
    alloc_len = (size_t)okm_len_u64;
    okm = (uint8_t *)malloc(alloc_len);
    if (okm == NULL) {
      free(salt);
      free(ikm);
      free(info);
      printf("ERR oom\n");
      return;
    }
  }

  rc = hkdf_sha384(acvp_nonnull_read(salt, salt_len), (uint32_t)salt_len,
                   acvp_nonnull_read(ikm, ikm_len), (uint32_t)ikm_len,
                   acvp_nonnull_read(info, info_len), (uint32_t)info_len,
                   acvp_nonnull_write(okm, alloc_len), (uint32_t)okm_len_u64);
  if (rc != 0) {
    printf("ERR okm_too_large\n");
  } else {
    printf("OK ");
    acvp_print_hex(okm, alloc_len);
    putchar('\n');
  }

  free(salt);
  free(ikm);
  free(info);
  free(okm);
}

static void handle_sha3_mct(char **tokens, size_t ntok) {
  uint32_t bits;
  uint32_t digest_len;
  uint8_t *seed = NULL;
  size_t seed_len = 0U;
  uint8_t md[64];
  unsigned int j;
  unsigned int i;

  if (ntok != 3U) {
    printf("ERR bad_arity\n");
    return;
  }
  if (strcmp(tokens[1], "256") == 0) {
    bits = 256U;
    digest_len = SHA3_256_DIGEST_LEN;
  } else if (strcmp(tokens[1], "384") == 0) {
    bits = 384U;
    digest_len = SHA3_384_DIGEST_LEN;
  } else if (strcmp(tokens[1], "512") == 0) {
    bits = 512U;
    digest_len = SHA3_512_DIGEST_LEN;
  } else {
    printf("ERR bad_variant\n");
    return;
  }

  if (acvp_hex_decode_alloc(tokens[2], &seed, &seed_len) != 0) {
    printf("ERR bad_seed\n");
    return;
  }

  memset(md, 0, sizeof(md));
  printf("OK");
  for (j = 0U; j < 100U; j++) {
    for (i = 0U; i < 1000U; i++) {
      keccak_state_t st;
      if (bits == 256U) {
        sha3_256_init(&st);
      } else if (bits == 384U) {
        sha3_384_init(&st);
      } else {
        sha3_512_init(&st);
      }
      if (j == 0U && i == 0U) {
        absorb_chunked(&st, seed, seed_len);
      } else {
        keccak_absorb(&st, md, digest_len);
      }
      keccak_finalize(&st);
      keccak_squeeze(&st, md, digest_len);
    }
    putchar(' ');
    acvp_print_hex(md, (size_t)digest_len);
  }
  putchar('\n');

  free(seed);
}

static void handle_shake_mct(char **tokens, size_t ntok) {
  int is_256;
  uint64_t min_out = 0ULL;
  uint64_t max_out = 0ULL;
  uint64_t range;
  uint8_t *seed = NULL;
  size_t seed_len = 0U;
  uint8_t *md = NULL;
  size_t md_cap;
  size_t cur_len;
  size_t out_len;
  size_t used_len = 0U;
  uint8_t msg16[16];
  unsigned int j;
  unsigned int i;

  if (ntok != 5U) {
    printf("ERR bad_arity\n");
    return;
  }
  if (strcmp(tokens[1], "128") == 0) {
    is_256 = 0;
  } else if (strcmp(tokens[1], "256") == 0) {
    is_256 = 1;
  } else {
    printf("ERR bad_variant\n");
    return;
  }
  if (acvp_parse_u64(tokens[2], &min_out) != 0 ||
      acvp_parse_u64(tokens[3], &max_out) != 0) {
    printf("ERR bad_bounds\n");
    return;
  }
  if (min_out < 2ULL || max_out < min_out || max_out > 1048576ULL) {
    printf("ERR invalid_bounds\n");
    return;
  }
  if (acvp_hex_decode_alloc(tokens[4], &seed, &seed_len) != 0) {
    printf("ERR bad_seed\n");
    return;
  }

  range = max_out - min_out + 1ULL;
  md_cap = (max_out > 16ULL) ? (size_t)max_out : 16U;
  md = (uint8_t *)malloc(md_cap);
  if (md == NULL) {
    free(seed);
    printf("ERR oom\n");
    return;
  }

  memset(md, 0, md_cap);
  cur_len = (seed_len < 16U) ? seed_len : 16U;
  if (cur_len > 0U) {
    memcpy(md, seed, cur_len);
  }
  out_len = (size_t)max_out;

  printf("OK");
  for (j = 0U; j < 100U; j++) {
    for (i = 0U; i < 1000U; i++) {
      keccak_state_t st;
      size_t copy_n = (cur_len < 16U) ? cur_len : 16U;
      uint32_t right16;

      memset(msg16, 0, sizeof(msg16));
      if (copy_n > 0U) {
        memcpy(msg16, md, copy_n);
      }
      used_len = out_len;

      if (is_256) {
        shake256_init(&st);
      } else {
        shake128_init(&st);
      }
      keccak_absorb(&st, msg16, 16U);
      keccak_finalize(&st);
      squeeze_chunked(&st, md, used_len);
      cur_len = used_len;

      right16 = (((uint32_t)md[used_len - 2U]) << 8U) |
                ((uint32_t)md[used_len - 1U]);
      out_len = (size_t)(min_out + ((uint64_t)right16 % range));
    }
    printf(" %lu:", (unsigned long)used_len * 8UL);
    acvp_print_hex(md, used_len);
  }
  putchar('\n');

  free(seed);
  free(md);
}

static void handle_sha384_mct(char **tokens, size_t ntok) {
  uint8_t seed[SHA384_DIGEST_LEN];
  uint8_t a[SHA384_DIGEST_LEN];
  uint8_t b[SHA384_DIGEST_LEN];
  uint8_t c[SHA384_DIGEST_LEN];
  uint8_t d[SHA384_DIGEST_LEN];
  uint8_t buf[SHA384_DIGEST_LEN * 3U];
  unsigned int j;
  unsigned int i;

  if (ntok != 2U) {
    printf("ERR bad_arity\n");
    return;
  }
  if (acvp_hex_decode_exact(tokens[1], seed, (size_t)SHA384_DIGEST_LEN) != 0) {
    printf("ERR bad_seed\n");
    return;
  }

  printf("OK");
  for (j = 0U; j < 100U; j++) {
    memcpy(a, seed, (size_t)SHA384_DIGEST_LEN);
    memcpy(b, seed, (size_t)SHA384_DIGEST_LEN);
    memcpy(c, seed, (size_t)SHA384_DIGEST_LEN);
    for (i = 0U; i < 1000U; i++) {
      memcpy(&buf[0], a, (size_t)SHA384_DIGEST_LEN);
      memcpy(&buf[SHA384_DIGEST_LEN], b, (size_t)SHA384_DIGEST_LEN);
      memcpy(&buf[SHA384_DIGEST_LEN * 2U], c, (size_t)SHA384_DIGEST_LEN);
      sha384_hash(buf, (uint32_t)(SHA384_DIGEST_LEN * 3U), d);
      memcpy(a, b, (size_t)SHA384_DIGEST_LEN);
      memcpy(b, c, (size_t)SHA384_DIGEST_LEN);
      memcpy(c, d, (size_t)SHA384_DIGEST_LEN);
    }
    memcpy(seed, c, (size_t)SHA384_DIGEST_LEN);
    putchar(' ');
    acvp_print_hex(c, (size_t)SHA384_DIGEST_LEN);
  }
  putchar('\n');
}

static void handle_ldt(char **tokens, size_t ntok) {
  int alg = 0; /* 1=sha3_256, 2=sha3_384, 3=sha3_512, 4=sha384 */
  uint8_t *tile = NULL;
  size_t tile_len = 0U;
  uint64_t full_bytes = 0ULL;
  uint64_t rem;
  keccak_state_t kst;
  sha384_state_t sst;
  uint8_t out[64];
  uint32_t digest_len = 0U;

  if (ntok != 4U) {
    printf("ERR bad_arity\n");
    return;
  }
  if (strcmp(tokens[1], "sha3_256") == 0) {
    alg = 1;
    digest_len = SHA3_256_DIGEST_LEN;
    sha3_256_init(&kst);
  } else if (strcmp(tokens[1], "sha3_384") == 0) {
    alg = 2;
    digest_len = SHA3_384_DIGEST_LEN;
    sha3_384_init(&kst);
  } else if (strcmp(tokens[1], "sha3_512") == 0) {
    alg = 3;
    digest_len = SHA3_512_DIGEST_LEN;
    sha3_512_init(&kst);
  } else if (strcmp(tokens[1], "sha384") == 0) {
    alg = 4;
    digest_len = SHA384_DIGEST_LEN;
    sha384_init(&sst);
  } else {
    printf("ERR bad_alg\n");
    return;
  }

  if (acvp_hex_decode_alloc(tokens[2], &tile, &tile_len) != 0) {
    printf("ERR bad_tile\n");
    return;
  }
  if (tile_len == 0U) {
    free(tile);
    printf("ERR empty_tile\n");
    return;
  }
  if (acvp_parse_u64(tokens[3], &full_bytes) != 0) {
    free(tile);
    printf("ERR bad_full_bytes\n");
    return;
  }

  rem = full_bytes;
  if (tile_len <= (size_t)SHA3_MAX_MSG_LEN) {
    size_t reps = (size_t)SHA3_MAX_MSG_LEN / tile_len;
    size_t buf_len = reps * tile_len;
    size_t r;
    for (r = 0U; r < reps; r++) {
      memcpy(&ldt_tile_buf[r * tile_len], tile, tile_len);
    }
    while (rem > 0ULL) {
      uint32_t chunk = (rem >= (uint64_t)buf_len) ? (uint32_t)buf_len : (uint32_t)rem;
      if (alg == 4) {
        sha384_update(&sst, ldt_tile_buf, chunk);
      } else {
        keccak_absorb(&kst, ldt_tile_buf, chunk);
      }
      rem -= (uint64_t)chunk;
    }
  } else {
    size_t tile_off = 0U;
    while (rem > 0ULL) {
      size_t avail = tile_len - tile_off;
      size_t step = (avail > (size_t)SHA3_MAX_MSG_LEN) ? (size_t)SHA3_MAX_MSG_LEN : avail;
      uint32_t chunk = (rem < (uint64_t)step) ? (uint32_t)rem : (uint32_t)step;
      if (alg == 4) {
        sha384_update(&sst, &tile[tile_off], chunk);
      } else {
        keccak_absorb(&kst, &tile[tile_off], chunk);
      }
      rem -= (uint64_t)chunk;
      tile_off += (size_t)chunk;
      if (tile_off == tile_len) {
        tile_off = 0U;
      }
    }
  }

  if (alg == 4) {
    sha384_final(&sst, out);
  } else {
    keccak_finalize(&kst);
    keccak_squeeze(&kst, out, digest_len);
  }

  printf("OK ");
  acvp_print_hex(out, (size_t)digest_len);
  putchar('\n');

  free(tile);
}

int main(void) {
  char *line_buf = NULL;
  size_t line_cap = 0U;
  char *tokens[16];
  long nread;

  while ((nread = acvp_read_line(stdin, &line_buf, &line_cap)) >= 0L) {
    size_t ntok = acvp_split_tokens(line_buf, tokens, 16U);
    if (ntok == 0U) {
      continue;
    }

    if (strcmp(tokens[0], "SHA3_256") == 0) {
      handle_sha3(tokens, ntok, 256U);
    } else if (strcmp(tokens[0], "SHA3_384") == 0) {
      handle_sha3(tokens, ntok, 384U);
    } else if (strcmp(tokens[0], "SHA3_512") == 0) {
      handle_sha3(tokens, ntok, 512U);
    } else if (strcmp(tokens[0], "SHAKE128") == 0) {
      handle_shake(tokens, ntok, 0);
    } else if (strcmp(tokens[0], "SHAKE256") == 0) {
      handle_shake(tokens, ntok, 1);
    } else if (strcmp(tokens[0], "SHA384") == 0) {
      handle_sha384(tokens, ntok);
    } else if (strcmp(tokens[0], "HMAC_SHA384") == 0) {
      handle_hmac_sha384(tokens, ntok);
    } else if (strcmp(tokens[0], "HKDF_EXTRACT") == 0) {
      handle_hkdf_extract(tokens, ntok);
    } else if (strcmp(tokens[0], "HKDF_EXPAND") == 0) {
      handle_hkdf_expand(tokens, ntok);
    } else if (strcmp(tokens[0], "HKDF_SHA384") == 0) {
      handle_hkdf_sha384(tokens, ntok);
    } else if (strcmp(tokens[0], "SHA3_MCT") == 0) {
      handle_sha3_mct(tokens, ntok);
    } else if (strcmp(tokens[0], "SHAKE_MCT") == 0) {
      handle_shake_mct(tokens, ntok);
    } else if (strcmp(tokens[0], "SHA384_MCT") == 0) {
      handle_sha384_mct(tokens, ntok);
    } else if (strcmp(tokens[0], "LDT") == 0) {
      handle_ldt(tokens, ntok);
    } else {
      printf("ERR unknown_command\n");
    }
    fflush(stdout);
  }

  free(line_buf);
  return 0;
}
