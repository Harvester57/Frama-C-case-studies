/* NIST ACVP conformance line-protocol runner for NIST P-384 (secp384r1) ECDSA.
 *
 * Links against unmodified verified C99 case-study sources:
 *   p384-case-study/c/{p384_field,p384_scalar,p384_curve,p384_ecdsa}.c
 *   sha3-kdf-case-study/c/{sha3_keccak,sha384_core}.c
 *
 * Supported commands (one per ASCII line on stdin; one response line on stdout):
 *   P384_KEYGEN_PUB <d_hex>
 *   P384_KEYVER <qx_hex> <qy_hex>
 *   P384_SIGVER <hash_alg> <qx_hex> <qy_hex> <r_hex> <s_hex> <msg_hex>
 *   P384_SIGVER_P1363 <hash_alg> <qx_hex> <qy_hex> <sig_hex> <msg_hex>
 *   P384_SIGGEN_CHECK <hash_alg> <qx_hex> <qy_hex> <r_hex> <s_hex> <msg_hex> <d_rt_hex> <k_rt_hex>
 */
#include "acvp_hex_io.h"
#include "p384_ecdsa_spec.h"
#include "sha384_spec.h"
#include "sha3_keccak_spec.h"

/* Parse an arbitrary-length big-endian hexadecimal integer (or "-" for 0) into
 * a 48-byte buffer left-padded with 0x00 bytes.
 * Handles odd-length hex strings (implicit leading '0' nibble) and >48-byte
 * encodings (sets *out_overflow = 1 iff any leading nibble above bit 383 is
 * nonzero, so integers >= 2^384 are never silently truncated).
 * Returns 0 on valid hex syntax, -1 on syntax error.
 */
static int p384_parse_be48(const char *hex, p384_bytes48_t *out, int *out_overflow) {
  size_t slen;
  size_t i;

  if (hex == NULL || out == NULL || out_overflow == NULL) {
    return -1;
  }
  memset(out->b, 0, sizeof(out->b));
  *out_overflow = 0;

  if (hex[0] == '-' && hex[1] == '\0') {
    return 0;
  }
  slen = strlen(hex);
  if (slen == 0U) {
    return -1;
  }

  for (i = 0U; i < slen; i++) {
    int nib = acvp_hex_nibble(hex[i]);
    size_t pos;
    if (nib < 0) {
      return -1;
    }
    pos = (slen - 1U) - i;
    if (pos >= 96U) {
      if (nib != 0) {
        *out_overflow = 1;
      }
    } else {
      size_t byte_from_right = pos / 2U;
      size_t byte_idx = 47U - byte_from_right;
      if ((pos & 1U) == 0U) {
        out->b[byte_idx] = (uint8_t)(out->b[byte_idx] | (uint8_t)nib);
      } else {
        out->b[byte_idx] = (uint8_t)(out->b[byte_idx] | (uint8_t)((unsigned int)nib << 4U));
      }
    }
  }
  return 0;
}

/* Strictly parse a field element in [0, p - 1] without silent reduction mod p.
 * Returns:
 *   1 if valid syntax and 0 <= val < p (*out populated),
 *   0 if valid syntax and val >= p,
 *  -1 if invalid hex syntax.
 */
static int p384_parse_fe_strict(const char *hex, p384_fe_t *out) {
  p384_bytes48_t raw;
  p384_fe_t fe;
  p384_bytes48_t roundtrip;
  int overflow = 0;

  if (p384_parse_be48(hex, &raw, &overflow) != 0) {
    return -1;
  }
  if (overflow != 0) {
    return 0;
  }
  fe = p384_fe_from_bytes(raw);
  roundtrip = p384_fe_to_bytes(fe);
  if (memcmp(roundtrip.b, raw.b, 48U) != 0) {
    return 0;
  }
  *out = fe;
  return 1;
}

/* Unpack 48 big-endian bytes directly into p384_sc_t little-endian limbs
 * without reducing mod n, so p384_sc_is_canonical / p384_ecdsa_verify_digest
 * can strictly reject r >= n or s >= n.
 */
static p384_sc_t p384_bytes48_to_sc_raw(p384_bytes48_t in) {
  p384_sc_t s;
  int i;

  for (i = 0; i < 12; i++) {
    int base = 44 - 4 * i;
    s.w[i] = ((uint32_t)in.b[base] << 24U) |
             ((uint32_t)in.b[base + 1] << 16U) |
             ((uint32_t)in.b[base + 2] << 8U) |
             (uint32_t)in.b[base + 3];
  }
  return s;
}

/* Strictly parse a nonzero canonical scalar in [1, n - 1].
 * Returns:
 *   1 if valid syntax and 1 <= val < n (*out populated),
 *   0 if valid syntax and (val == 0 or val >= n),
 *  -1 if invalid hex syntax.
 */
static int p384_parse_sc_nonzero_strict(const char *hex, p384_sc_t *out) {
  p384_bytes48_t raw;
  p384_sc_t sc;
  int overflow = 0;

  if (p384_parse_be48(hex, &raw, &overflow) != 0) {
    return -1;
  }
  if (overflow != 0) {
    return 0;
  }
  sc = p384_bytes48_to_sc_raw(raw);
  if (p384_sc_is_canonical(sc) == 0U) {
    return 0;
  }
  if (p384_sc_is_zero(sc) != 0U) {
    return 0;
  }
  *out = sc;
  return 1;
}

/* Stream msg into a Keccak state in chunks <= SHA3_MAX_MSG_LEN (65536 B). */
static void p384_keccak_absorb_chunked(keccak_state_t *st, const uint8_t *msg, size_t msg_len) {
  size_t off = 0U;

  while (off < msg_len) {
    size_t rem = msg_len - off;
    uint32_t chunk = (rem > (size_t)SHA3_MAX_MSG_LEN) ? SHA3_MAX_MSG_LEN : (uint32_t)rem;
    keccak_absorb(st, msg + off, chunk);
    off += (size_t)chunk;
  }
}

/* Compute FIPS 186-5 Section 6.4.2 48-byte digest representative for P-384
 * using only verified C functions from sha3-kdf-case-study.
 * Returns 0 on success, -1 on unsupported hash_alg or invalid NONE length.
 */
static int p384_hash_to_digest(const char *hash_alg,
                               const uint8_t *msg,
                               size_t msg_len,
                               p384_bytes48_t *out) {
  if (strcmp(hash_alg, "SHA2-384") == 0) {
    sha384_state_t st;
    size_t off = 0U;

    sha384_init(&st);
    while (off < msg_len) {
      size_t rem = msg_len - off;
      uint32_t chunk = (rem > (size_t)SHA384_MAX_MSG_LEN) ? SHA384_MAX_MSG_LEN : (uint32_t)rem;
      sha384_update(&st, msg + off, chunk);
      off += (size_t)chunk;
    }
    sha384_final(&st, out->b);
    return 0;
  }

  if (strcmp(hash_alg, "SHA3-384") == 0) {
    keccak_state_t st;
    sha3_384_init(&st);
    p384_keccak_absorb_chunked(&st, msg, msg_len);
    keccak_finalize(&st);
    keccak_squeeze(&st, out->b, 48U);
    return 0;
  }

  if (strcmp(hash_alg, "SHA3-256") == 0) {
    keccak_state_t st;
    sha3_256_init(&st);
    p384_keccak_absorb_chunked(&st, msg, msg_len);
    keccak_finalize(&st);
    memset(out->b, 0, 16U);
    keccak_squeeze(&st, out->b + 16U, 32U);
    return 0;
  }

  if (strcmp(hash_alg, "SHA3-512") == 0) {
    keccak_state_t st;
    uint8_t full[64];
    sha3_512_init(&st);
    p384_keccak_absorb_chunked(&st, msg, msg_len);
    keccak_finalize(&st);
    keccak_squeeze(&st, full, 64U);
    memcpy(out->b, full, 48U);
    return 0;
  }

  if (strcmp(hash_alg, "SHAKE-128") == 0) {
    /* FIPS 186-5 / SP 800-185: SHAKE-128 outputs 256 bits (32 B) for ECDSA,
     * left-padded with 16 zero bytes to 48 bytes for P-384.
     */
    keccak_state_t st;
    shake128_init(&st);
    p384_keccak_absorb_chunked(&st, msg, msg_len);
    keccak_finalize(&st);
    memset(out->b, 0, 16U);
    keccak_squeeze(&st, out->b + 16U, 32U);
    return 0;
  }

  if (strcmp(hash_alg, "SHAKE-256") == 0) {
    /* FIPS 186-5 / SP 800-185: SHAKE-256 outputs 512 bits (64 B) for ECDSA;
     * leftmost 384 bits (48 B) are taken for P-384.
     */
    keccak_state_t st;
    shake256_init(&st);
    p384_keccak_absorb_chunked(&st, msg, msg_len);
    keccak_finalize(&st);
    keccak_squeeze(&st, out->b, 48U);
    return 0;
  }

  if (strcmp(hash_alg, "NONE") == 0) {
    if (msg_len != 48U) {
      return -1;
    }
    memcpy(out->b, msg, 48U);
    return 0;
  }

  return -1;
}

static void handle_keygen_pub(const char *d_hex) {
  p384_sc_t d;
  p384_point_t q_ct;
  p384_point_t q_fast;
  p384_affine_opt_t aff_ct;
  p384_affine_opt_t aff_fast;
  p384_bytes48_t qx_ct;
  p384_bytes48_t qy_ct;
  p384_bytes48_t qx_fast;
  p384_bytes48_t qy_fast;
  int rc;

  rc = p384_parse_sc_nonzero_strict(d_hex, &d);
  if (rc < 0) {
    printf("ERR invalid_d_hex\n");
    return;
  }
  if (rc == 0) {
    printf("ERR invalid_d_range\n");
    return;
  }

  q_ct = p384_private_to_public_ct(d);
  q_fast = p384_private_to_public(d);
  aff_ct = p384_ec_affinify(q_ct);
  aff_fast = p384_ec_affinify(q_fast);
  if (aff_ct.ok != 1U || aff_fast.ok != 1U) {
    printf("ERR affinify_failed\n");
    return;
  }

  qx_ct = p384_fe_to_bytes(aff_ct.pt.x);
  qy_ct = p384_fe_to_bytes(aff_ct.pt.y);
  qx_fast = p384_fe_to_bytes(aff_fast.pt.x);
  qy_fast = p384_fe_to_bytes(aff_fast.pt.y);
  if (memcmp(qx_ct.b, qx_fast.b, 48U) != 0 || memcmp(qy_ct.b, qy_fast.b, 48U) != 0) {
    printf("ERR ct_fast_mismatch\n");
    return;
  }

  printf("OK ");
  acvp_print_hex(qx_ct.b, 48U);
  putchar(' ');
  acvp_print_hex(qy_ct.b, 48U);
  putchar('\n');
}

static void handle_keyver(const char *qx_hex, const char *qy_hex) {
  p384_fe_t qx;
  p384_fe_t qy;
  p384_affine_t q;
  int rx;
  int ry;
  uint32_t ok;

  rx = p384_parse_fe_strict(qx_hex, &qx);
  if (rx < 0) {
    printf("ERR invalid_qx_hex\n");
    return;
  }
  ry = p384_parse_fe_strict(qy_hex, &qy);
  if (ry < 0) {
    printf("ERR invalid_qy_hex\n");
    return;
  }
  if (rx == 0 || ry == 0) {
    printf("OK 0\n");
    return;
  }

  q.x = qx;
  q.y = qy;
  ok = (p384_ec_is_point_affine(q) == 1U) ? 1U : 0U;
  printf("OK %u\n", (unsigned int)ok);
}

static void handle_sigver(const char *hash_alg,
                          const char *qx_hex,
                          const char *qy_hex,
                          const char *r_hex,
                          const char *s_hex,
                          const char *msg_hex) {
  p384_fe_t qx;
  p384_fe_t qy;
  p384_bytes48_t r_raw;
  p384_bytes48_t s_raw;
  p384_bytes48_t digest;
  uint8_t *msg = NULL;
  size_t msg_len = 0U;
  int rx;
  int ry;
  int r_over = 0;
  int s_over = 0;
  uint32_t ok = 0U;

  rx = p384_parse_fe_strict(qx_hex, &qx);
  if (rx < 0) {
    printf("ERR invalid_qx_hex\n");
    return;
  }
  ry = p384_parse_fe_strict(qy_hex, &qy);
  if (ry < 0) {
    printf("ERR invalid_qy_hex\n");
    return;
  }
  if (p384_parse_be48(r_hex, &r_raw, &r_over) != 0) {
    printf("ERR invalid_r_hex\n");
    return;
  }
  if (p384_parse_be48(s_hex, &s_raw, &s_over) != 0) {
    printf("ERR invalid_s_hex\n");
    return;
  }
  if (acvp_hex_decode_alloc(msg_hex, &msg, &msg_len) != 0) {
    printf("ERR invalid_msg_hex\n");
    return;
  }
  if (p384_hash_to_digest(hash_alg, acvp_nonnull_read(msg, msg_len), msg_len, &digest) != 0) {
    free(msg);
    printf("ERR unsupported_hash_alg\n");
    return;
  }
  free(msg);

  if (rx == 1 && ry == 1 && r_over == 0 && s_over == 0) {
    p384_affine_t q_aff;
    q_aff.x = qx;
    q_aff.y = qy;
    if (p384_ec_is_point_affine(q_aff) == 1U) {
      p384_sig_t sig;
      sig.r = p384_bytes48_to_sc_raw(r_raw);
      sig.s = p384_bytes48_to_sc_raw(s_raw);
      ok = (p384_ecdsa_verify_digest(digest, sig, p384_ec_projectify(q_aff)) == 1U) ? 1U : 0U;
    }
  }

  printf("OK %u\n", (unsigned int)ok);
}

static void handle_sigver_p1363(const char *hash_alg,
                                const char *qx_hex,
                                const char *qy_hex,
                                const char *sig_hex,
                                const char *msg_hex) {
  p384_fe_t qx;
  p384_fe_t qy;
  p384_bytes48_t digest;
  uint8_t *sig_bytes = NULL;
  size_t sig_len = 0U;
  uint8_t *msg = NULL;
  size_t msg_len = 0U;
  int rx;
  int ry;
  uint32_t ok = 0U;

  rx = p384_parse_fe_strict(qx_hex, &qx);
  if (rx < 0) {
    printf("ERR invalid_qx_hex\n");
    return;
  }
  ry = p384_parse_fe_strict(qy_hex, &qy);
  if (ry < 0) {
    printf("ERR invalid_qy_hex\n");
    return;
  }
  if (acvp_hex_decode_alloc(sig_hex, &sig_bytes, &sig_len) != 0) {
    printf("ERR invalid_sig_hex\n");
    return;
  }
  if (acvp_hex_decode_alloc(msg_hex, &msg, &msg_len) != 0) {
    free(sig_bytes);
    printf("ERR invalid_msg_hex\n");
    return;
  }
  if (p384_hash_to_digest(hash_alg, acvp_nonnull_read(msg, msg_len), msg_len, &digest) != 0) {
    free(sig_bytes);
    free(msg);
    printf("ERR unsupported_hash_alg\n");
    return;
  }
  free(msg);

  if (rx == 1 && ry == 1 && sig_len == 96U) {
    p384_affine_t q_aff;
    q_aff.x = qx;
    q_aff.y = qy;
    if (p384_ec_is_point_affine(q_aff) == 1U) {
      p384_bytes48_t r_raw;
      p384_bytes48_t s_raw;
      p384_sig_t sig;
      memcpy(r_raw.b, sig_bytes, 48U);
      memcpy(s_raw.b, sig_bytes + 48U, 48U);
      sig.r = p384_bytes48_to_sc_raw(r_raw);
      sig.s = p384_bytes48_to_sc_raw(s_raw);
      ok = (p384_ecdsa_verify_digest(digest, sig, p384_ec_projectify(q_aff)) == 1U) ? 1U : 0U;
    }
  }

  free(sig_bytes);
  printf("OK %u\n", (unsigned int)ok);
}

static void handle_siggen_check(const char *hash_alg,
                                const char *qx_hex,
                                const char *qy_hex,
                                const char *r_hex,
                                const char *s_hex,
                                const char *msg_hex,
                                const char *d_rt_hex,
                                const char *k_rt_hex) {
  p384_fe_t qx;
  p384_fe_t qy;
  p384_bytes48_t r_raw;
  p384_bytes48_t s_raw;
  p384_bytes48_t digest;
  p384_sc_t d_rt;
  p384_sc_t k_rt;
  uint8_t *msg = NULL;
  size_t msg_len = 0U;
  int rx;
  int ry;
  int r_over = 0;
  int s_over = 0;
  int rd_rt;
  int rk_rt;
  uint32_t up_ok = 0U;
  uint32_t rt_ok = 0U;

  rx = p384_parse_fe_strict(qx_hex, &qx);
  if (rx < 0) {
    printf("ERR invalid_qx_hex\n");
    return;
  }
  ry = p384_parse_fe_strict(qy_hex, &qy);
  if (ry < 0) {
    printf("ERR invalid_qy_hex\n");
    return;
  }
  if (p384_parse_be48(r_hex, &r_raw, &r_over) != 0) {
    printf("ERR invalid_r_hex\n");
    return;
  }
  if (p384_parse_be48(s_hex, &s_raw, &s_over) != 0) {
    printf("ERR invalid_s_hex\n");
    return;
  }
  rd_rt = p384_parse_sc_nonzero_strict(d_rt_hex, &d_rt);
  if (rd_rt < 0) {
    printf("ERR invalid_d_rt_hex\n");
    return;
  }
  rk_rt = p384_parse_sc_nonzero_strict(k_rt_hex, &k_rt);
  if (rk_rt < 0) {
    printf("ERR invalid_k_rt_hex\n");
    return;
  }
  if (acvp_hex_decode_alloc(msg_hex, &msg, &msg_len) != 0) {
    printf("ERR invalid_msg_hex\n");
    return;
  }
  if (p384_hash_to_digest(hash_alg, acvp_nonnull_read(msg, msg_len), msg_len, &digest) != 0) {
    free(msg);
    printf("ERR unsupported_hash_alg\n");
    return;
  }
  free(msg);

  /* (1) Verify upstream (qx, qy, r, s) against msg digest */
  if (rx == 1 && ry == 1 && r_over == 0 && s_over == 0) {
    p384_affine_t q_aff;
    q_aff.x = qx;
    q_aff.y = qy;
    if (p384_ec_is_point_affine(q_aff) == 1U) {
      p384_sig_t sig;
      sig.r = p384_bytes48_to_sc_raw(r_raw);
      sig.s = p384_bytes48_to_sc_raw(s_raw);
      up_ok = (p384_ecdsa_verify_digest(digest, sig, p384_ec_projectify(q_aff)) == 1U) ? 1U : 0U;
    }
  }

  /* (2) Deterministic CT + non-CT sign parity and sign-then-verify round-trip */
  if (rd_rt == 1 && rk_rt == 1) {
    p384_sig_opt_t sig_ct = p384_ecdsa_sign_digest_ct(digest, d_rt, k_rt);
    p384_sig_opt_t sig_fast = p384_ecdsa_sign_digest(digest, d_rt, k_rt);
    if (sig_ct.ok == 1U &&
        sig_fast.ok == 1U &&
        p384_sc_eq(sig_ct.sig.r, sig_fast.sig.r) == 1U &&
        p384_sc_eq(sig_ct.sig.s, sig_fast.sig.s) == 1U) {
      p384_point_t q_rt = p384_private_to_public_ct(d_rt);
      if (p384_ecdsa_verify_digest(digest, sig_ct.sig, q_rt) == 1U) {
        rt_ok = 1U;
      }
    }
  }

  printf("OK %u %u\n", (unsigned int)up_ok, (unsigned int)rt_ok);
}

int main(void) {
  char *line = NULL;
  size_t cap = 0U;
  char *tokens[12];
  long nread;

  /* Silence -Wunused-function for shared header helpers unused in this runner. */
  (void)acvp_hex_decode_exact;
  (void)acvp_nonnull_write;
  (void)acvp_parse_u64;

  while ((nread = acvp_read_line(stdin, &line, &cap)) >= 0L) {
    size_t ntok = acvp_split_tokens(line, tokens, 12U);
    if (ntok == 0U) {
      continue;
    }

    if (strcmp(tokens[0], "P384_KEYGEN_PUB") == 0) {
      if (ntok != 2U) {
        printf("ERR bad_arity\n");
      } else {
        handle_keygen_pub(tokens[1]);
      }
    } else if (strcmp(tokens[0], "P384_KEYVER") == 0) {
      if (ntok != 3U) {
        printf("ERR bad_arity\n");
      } else {
        handle_keyver(tokens[1], tokens[2]);
      }
    } else if (strcmp(tokens[0], "P384_SIGVER") == 0) {
      if (ntok != 7U) {
        printf("ERR bad_arity\n");
      } else {
        handle_sigver(tokens[1], tokens[2], tokens[3], tokens[4], tokens[5], tokens[6]);
      }
    } else if (strcmp(tokens[0], "P384_SIGVER_P1363") == 0) {
      if (ntok != 6U) {
        printf("ERR bad_arity\n");
      } else {
        handle_sigver_p1363(tokens[1], tokens[2], tokens[3], tokens[4], tokens[5]);
      }
    } else if (strcmp(tokens[0], "P384_SIGGEN_CHECK") == 0) {
      if (ntok != 9U) {
        printf("ERR bad_arity\n");
      } else {
        handle_siggen_check(tokens[1], tokens[2], tokens[3], tokens[4],
                            tokens[5], tokens[6], tokens[7], tokens[8]);
      }
    } else {
      printf("ERR unknown_command\n");
    }
    fflush(stdout);
  }

  free(line);
  return 0;
}
