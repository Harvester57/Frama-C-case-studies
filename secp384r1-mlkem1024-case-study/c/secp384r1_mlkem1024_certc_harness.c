/* fc-certc Translation-Validation & 3-Architecture Certification Harness for
 * Case Study #6: RFC 10024 SecP384r1MLKEM1024 Hybrid KEM + RFC 8446 Section
 * 7.1 / 7.3 TLS 1.3 HKDF-SHA-384 Key Schedule (TLS_AES_256_GCM_SHA384).
 *
 * Self-contained single-TU ISO C99 companion with ZERO struct-by-value passing,
 * ZERO uint64_t*<->uint8_t* pointer casts, ZERO short-circuit && / || inside
 * if statements, and zero-initialized scratch buffers for clean Eva (--slevel 256)
 * + Rocq CilClightBridge_core + CertifiedEvaChecker + CompCert 3.18 certification
 * across x86_64-linux, aarch64-linux, and riscv64-linux.
 */
#include <stdint.h>

/*@ assigns \nothing; */
extern int putchar(int c);

/* Pure scalar helpers verified by Rocq CertifiedEvaChecker post-fixpoint check */
int32_t hybrid_share_size_bytes(int32_t ec_pk_bytes, int32_t mlkem_bytes) {
  int32_t total = ec_pk_bytes + mlkem_bytes;
  return total;
}

int32_t hybrid_ss_size_bytes(int32_t ec_ss_bytes, int32_t mlkem_ss_bytes) {
  int32_t total = ec_ss_bytes + mlkem_ss_bytes;
  return total;
}

int32_t tls13_hkdf_label_size_bytes(int32_t label_len, int32_t ctx_len) {
  int32_t header_and_prefix = 10;
  int32_t with_label = header_and_prefix + label_len;
  int32_t total = with_label + ctx_len;
  return total;
}

/* NIST P-384 prime modulus p = 2^384 - 2^128 - 2^96 + 2^32 - 1 (big-endian) */
static const uint8_t CERTC_P384_P_BE[48] = {
  0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xffU,
  0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xffU,
  0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xffU,
  0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xfeU,
  0xffU, 0xffU, 0xffU, 0xffU, 0x00U, 0x00U, 0x00U, 0x00U,
  0x00U, 0x00U, 0x00U, 0x00U, 0xffU, 0xffU, 0xffU, 0xffU
};

/* NIST P-384 group order n (big-endian) */
static const uint8_t CERTC_P384_N_BE[48] = {
  0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xffU,
  0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xffU,
  0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xffU, 0xffU,
  0xc7U, 0x63U, 0x4dU, 0x81U, 0xf4U, 0x37U, 0x2dU, 0xdfU,
  0x58U, 0x1aU, 0x0dU, 0xb2U, 0x48U, 0xb0U, 0xa7U, 0x7aU,
  0xecU, 0xecU, 0x19U, 0x6aU, 0xccU, 0xc5U, 0x29U, 0x73U
};

/* NIST P-384 generator G = (Gx, Gy) (big-endian) */
static const uint8_t CERTC_P384_GX_BE[48] = {
  0xaaU, 0x87U, 0xcaU, 0x22U, 0xbeU, 0x8bU, 0x05U, 0x37U,
  0x8eU, 0xb1U, 0xc7U, 0x1eU, 0xf3U, 0x20U, 0xadU, 0x74U,
  0x6eU, 0x1dU, 0x3bU, 0x62U, 0x8bU, 0xa7U, 0x9bU, 0x98U,
  0x59U, 0xf7U, 0x41U, 0xe0U, 0x82U, 0x54U, 0x2aU, 0x38U,
  0x55U, 0x02U, 0xf2U, 0x5dU, 0xbfU, 0x55U, 0x29U, 0x6cU,
  0x3aU, 0x54U, 0x5eU, 0x38U, 0x72U, 0x76U, 0x0aU, 0xb7U
};

static const uint8_t CERTC_P384_GY_BE[48] = {
  0x36U, 0x17U, 0xdeU, 0x4aU, 0x96U, 0x26U, 0x2cU, 0x6fU,
  0x5dU, 0x9eU, 0x98U, 0xbfU, 0x92U, 0x92U, 0xdcU, 0x29U,
  0xf8U, 0xf4U, 0x1dU, 0xbdU, 0x28U, 0x9aU, 0x14U, 0x7cU,
  0xe9U, 0xdaU, 0x31U, 0x13U, 0xb5U, 0xf0U, 0xb8U, 0xc0U,
  0x0aU, 0x60U, 0xb1U, 0xceU, 0x1dU, 0x7eU, 0x81U, 0x9dU,
  0x7aU, 0x43U, 0x1dU, 0x7cU, 0x90U, 0xeaU, 0x0eU, 0x5fU
};

static const uint64_t CERTC_SHA384_H0[8] = {
  0xcbbb9d5dc1059ed8ULL, 0x629a292a367cd507ULL,
  0x9159015a3070dd17ULL, 0x152fecd8f70e5939ULL,
  0x67332667ffc00b31ULL, 0x8eb44a8768581511ULL,
  0xdb0c2e0d64f98fa7ULL, 0x47b5481dbefa4fa4ULL
};

static const uint64_t CERTC_SHA384_K[80] = {
  0x428a2f98d728ae22ULL, 0x7137449123ef65cdULL,
  0xb5c0fbcfec4d3b2fULL, 0xe9b5dba58189dbbcULL,
  0x3956c25bf348b538ULL, 0x59f111f1b605d019ULL,
  0x923f82a4af194f9bULL, 0xab1c5ed5da6d8118ULL,
  0xd807aa98a3030242ULL, 0x12835b0145706fbeULL,
  0x243185be4ee4b28cULL, 0x550c7dc3d5ffb4e2ULL,
  0x72be5d74f27b896fULL, 0x80deb1fe3b1696b1ULL,
  0x9bdc06a725c71235ULL, 0xc19bf174cf692694ULL,
  0xe49b69c19ef14ad2ULL, 0xefbe4786384f25e3ULL,
  0x0fc19dc68b8cd5b5ULL, 0x240ca1cc77ac9c65ULL,
  0x2de92c6f592b0275ULL, 0x4a7484aa6ea6e483ULL,
  0x5cb0a9dcbd41fbd4ULL, 0x76f988da831153b5ULL,
  0x983e5152ee66dfabULL, 0xa831c66d2db43210ULL,
  0xb00327c898fb213fULL, 0xbf597fc7beef0ee4ULL,
  0xc6e00bf33da88fc2ULL, 0xd5a79147930aa725ULL,
  0x06ca6351e003826fULL, 0x142929670a0e6e70ULL,
  0x27b70a8546d22ffcULL, 0x2e1b21385c26c926ULL,
  0x4d2c6dfc5ac42aedULL, 0x53380d139d95b3dfULL,
  0x650a73548baf63deULL, 0x766a0abb3c77b2a8ULL,
  0x81c2c92e47edaee6ULL, 0x92722c851482353bULL,
  0xa2bfe8a14cf10364ULL, 0xa81a664bbc423001ULL,
  0xc24b8b70d0f89791ULL, 0xc76c51a30654be30ULL,
  0xd192e819d6ef5218ULL, 0xd69906245565a910ULL,
  0xf40e35855771202aULL, 0x106aa07032bbd1b8ULL,
  0x19a4c116b8d2d0c8ULL, 0x1e376c085141ab53ULL,
  0x2748774cdf8eeb99ULL, 0x34b0bcb5e19b48a8ULL,
  0x391c0cb3c5c95a63ULL, 0x4ed8aa4ae3418acbULL,
  0x5b9cca4f7763e373ULL, 0x682e6ff3d6b2b8a3ULL,
  0x748f82ee5defb2fcULL, 0x78a5636f43172f60ULL,
  0x84c87814a1f0ab72ULL, 0x8cc702081a6439ecULL,
  0x90befffa23631e28ULL, 0xa4506cebde82bde9ULL,
  0xbef9a3f7b2c67915ULL, 0xc67178f2e372532bULL,
  0xca273eceea26619cULL, 0xd186b8c721c0c207ULL,
  0xeada7dd6cde0eb1eULL, 0xf57d4f7fee6ed178ULL,
  0x06f067aa72176fbaULL, 0x0a637dc5a2c898a6ULL,
  0x113f9804bef90daeULL, 0x1b710b35131c471bULL,
  0x28db77f523047d84ULL, 0x32caab7b40c72493ULL,
  0x3c9ebe0a15c9bebcULL, 0x431d67c49c100d4cULL,
  0x4cc5d4becb3e42b6ULL, 0x597f299cfc657e2aULL,
  0x5fcb6fab3ad6faecULL, 0x6c44198c4a475817ULL
};

/* SHA-384("") per RFC 8446 Section 7.1 */
static const uint8_t CERTC_EMPTY_SHA384[48] = {
  0x38U, 0xb0U, 0x60U, 0xa7U, 0x51U, 0xacU, 0x96U, 0x38U,
  0x4cU, 0xd9U, 0x32U, 0x7eU, 0xb1U, 0xb1U, 0xe3U, 0x6aU,
  0x21U, 0xfdU, 0xb7U, 0x11U, 0x14U, 0xbeU, 0x07U, 0x43U,
  0x4cU, 0x0cU, 0xc7U, 0xbfU, 0x63U, 0xf6U, 0xe1U, 0xdaU,
  0x27U, 0x4eU, 0xdeU, 0xbfU, 0xe7U, 0x6fU, 0x65U, 0xfbU,
  0xd5U, 0x1aU, 0xd2U, 0xf1U, 0x48U, 0x98U, 0xb9U, 0x5bU
};

/* "tls13 " prefix */
static const uint8_t CERTC_TLS13_PREFIX[6] = {
  0x74U, 0x6cU, 0x73U, 0x31U, 0x33U, 0x20U
};

static uint64_t rotr64(uint64_t x, uint32_t r) {
  return (x >> r) | (x << (64U - r));
}

static void zero_bytes(uint8_t *buf, uint32_t len) {
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
    buf[i] = 0U;
  }
}

static uint32_t certc_ct_memeq(const uint8_t *a, const uint8_t *b, uint32_t len) {
  uint32_t diff = 0U;
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
    diff = diff | (uint32_t)(a[i] ^ b[i]);
  }
  if (diff == 0U) {
    return 1U;
  }
  return 0U;
}

/* Constant-time strict big-endian less-than comparison: returns 1 iff a < b */
static uint32_t certc_bytes48_lt(const uint8_t a[48], const uint8_t b[48]) {
  uint32_t lt = 0U;
  uint32_t gt = 0U;
  uint32_t i;
  for (i = 0U; i < 48U; i = i + 1U) {
    uint32_t ai = (uint32_t)a[i];
    uint32_t bi = (uint32_t)b[i];
    uint32_t undecided = (1U - lt) & (1U - gt);
    uint32_t is_lt = (ai - bi) >> 31U;
    uint32_t is_gt = (bi - ai) >> 31U;
    lt = lt | (undecided & is_lt);
    gt = gt | (undecided & is_gt);
  }
  return lt;
}

/* Constant-time check 1 <= sk < N384 */
static uint32_t certc_p384_is_valid_sk(const uint8_t sk[48]) {
  uint32_t acc = 0U;
  uint32_t nonzero = 0U;
  uint32_t lt_n = 0U;
  uint32_t i;
  for (i = 0U; i < 48U; i = i + 1U) {
    acc = acc | (uint32_t)sk[i];
  }
  if (acc != 0U) {
    nonzero = 1U;
  }
  lt_n = certc_bytes48_lt(sk, CERTC_P384_N_BE);
  return nonzero & lt_n;
}

/* SEC 1 Section 2.3.3 uncompressed encoding: 0x04 || x[48] || y[48] */
static void certc_p384_uncompressed_encode(const uint8_t x[48],
                                           const uint8_t y[48],
                                           uint8_t out[97]) {
  uint32_t i;
  out[0] = 0x04U;
  for (i = 0U; i < 48U; i = i + 1U) {
    out[1U + i] = x[i];
    out[49U + i] = y[i];
  }
}

/* SEC 1 Section 2.3.4 uncompressed framing + canonical < p guard */
static int32_t certc_p384_uncompressed_check_canonical(const uint8_t in[97],
                                                       uint8_t x_out[48],
                                                       uint8_t y_out[48]) {
  uint32_t i;
  uint32_t x_ok;
  uint32_t y_ok;

  if (in[0] != 0x04U) {
    return -1;
  }
  x_ok = certc_bytes48_lt(in + 1U, CERTC_P384_P_BE);
  if (x_ok == 0U) {
    return -1;
  }
  y_ok = certc_bytes48_lt(in + 49U, CERTC_P384_P_BE);
  if (y_ok == 0U) {
    return -1;
  }
  for (i = 0U; i < 48U; i = i + 1U) {
    x_out[i] = in[1U + i];
    y_out[i] = in[49U + i];
  }
  return 0;
}

/* RFC 10024 SecP384r1MLKEM1024 shared secret combiner: ss_ecdh[48] || ss_mlkem[32] */
static void certc_hybrid_combine_ss(const uint8_t ss_ecdh[48],
                                    const uint8_t ss_mlkem[32],
                                    uint8_t ss_out[80]) {
  uint32_t i;
  for (i = 0U; i < 48U; i = i + 1U) {
    ss_out[i] = ss_ecdh[i];
  }
  for (i = 0U; i < 32U; i = i + 1U) {
    ss_out[48U + i] = ss_mlkem[i];
  }
}

static uint64_t load_be64(const uint8_t *b) {
  uint64_t v = ((uint64_t)b[0] << 56U)
             | ((uint64_t)b[1] << 48U)
             | ((uint64_t)b[2] << 40U)
             | ((uint64_t)b[3] << 32U)
             | ((uint64_t)b[4] << 24U)
             | ((uint64_t)b[5] << 16U)
             | ((uint64_t)b[6] << 8U)
             | ((uint64_t)b[7]);
  return v;
}

static void store_be64(uint8_t *b, uint64_t v) {
  b[0] = (uint8_t)((v >> 56U) & 0xFFULL);
  b[1] = (uint8_t)((v >> 48U) & 0xFFULL);
  b[2] = (uint8_t)((v >> 40U) & 0xFFULL);
  b[3] = (uint8_t)((v >> 32U) & 0xFFULL);
  b[4] = (uint8_t)((v >> 24U) & 0xFFULL);
  b[5] = (uint8_t)((v >> 16U) & 0xFFULL);
  b[6] = (uint8_t)((v >> 8U) & 0xFFULL);
  b[7] = (uint8_t)(v & 0xFFULL);
}

static void certc_sha384_compress(uint64_t h[8], const uint8_t block[128]) {
  uint64_t w[80];
  uint64_t a;
  uint64_t b;
  uint64_t c;
  uint64_t d;
  uint64_t e;
  uint64_t f;
  uint64_t g;
  uint64_t hv;
  uint32_t t;

  for (t = 0U; t < 80U; t = t + 1U) {
    w[t] = 0ULL;
  }
  for (t = 0U; t < 16U; t = t + 1U) {
    w[t] = load_be64(block + (t * 8U));
  }
  /*@ slevel 0; */
  for (t = 16U; t < 80U; t = t + 1U) {
    uint64_t s0 = rotr64(w[t - 15U], 1U) ^ rotr64(w[t - 15U], 8U) ^ (w[t - 15U] >> 7U);
    uint64_t s1 = rotr64(w[t - 2U], 19U) ^ rotr64(w[t - 2U], 61U) ^ (w[t - 2U] >> 6U);
    w[t] = w[t - 16U] + s0 + w[t - 7U] + s1;
  }

  a = h[0];
  b = h[1];
  c = h[2];
  d = h[3];
  e = h[4];
  f = h[5];
  g = h[6];
  hv = h[7];

  /*@ slevel 0; */
  for (t = 0U; t < 80U; t = t + 1U) {
    uint64_t S1 = rotr64(e, 14U) ^ rotr64(e, 18U) ^ rotr64(e, 41U);
    uint64_t ch = (e & f) ^ ((~e) & g);
    uint64_t temp1 = hv + S1 + ch + CERTC_SHA384_K[t] + w[t];
    uint64_t S0 = rotr64(a, 28U) ^ rotr64(a, 34U) ^ rotr64(a, 39U);
    uint64_t maj = (a & b) ^ (a & c) ^ (b & c);
    uint64_t temp2 = S0 + maj;

    hv = g;
    g = f;
    f = e;
    e = d + temp1;
    d = c;
    c = b;
    b = a;
    a = temp1 + temp2;
  }

  h[0] = h[0] + a;
  h[1] = h[1] + b;
  h[2] = h[2] + c;
  h[3] = h[3] + d;
  h[4] = h[4] + e;
  h[5] = h[5] + f;
  h[6] = h[6] + g;
  h[7] = h[7] + hv;
}

static void certc_sha384_hash(const uint8_t *msg, uint32_t msg_len, uint8_t out[48]) {
  uint64_t h[8];
  uint8_t buf[128];
  uint32_t buf_len = 0U;
  uint32_t i;
  uint64_t bit_len = (uint64_t)msg_len * 8ULL;

  for (i = 0U; i < 8U; i = i + 1U) {
    h[i] = CERTC_SHA384_H0[i];
  }
  zero_bytes(buf, 128U);

  /*@ slevel 0; */
  for (i = 0U; i < msg_len; i = i + 1U) {
    if (buf_len < 128U) {
      buf[buf_len] = msg[i];
      buf_len = buf_len + 1U;
    }
    if (buf_len == 128U) {
      certc_sha384_compress(h, buf);
      buf_len = 0U;
    }
  }

  if (buf_len < 128U) {
    buf[buf_len] = 0x80U;
    buf_len = buf_len + 1U;
  }

  if (buf_len > 112U) {
    /*@ slevel 0; */
    for (i = buf_len; i < 128U; i = i + 1U) {
      buf[i] = 0U;
    }
    certc_sha384_compress(h, buf);
    buf_len = 0U;
  }
  /*@ slevel 0; */
  for (i = buf_len; i < 112U; i = i + 1U) {
    buf[i] = 0U;
  }
  store_be64(buf + 112U, 0ULL);
  store_be64(buf + 120U, bit_len);
  certc_sha384_compress(h, buf);

  for (i = 0U; i < 6U; i = i + 1U) {
    store_be64(out + (i * 8U), h[i]);
  }
}

static void certc_hmac_sha384(const uint8_t key[48], uint32_t key_len,
                              const uint8_t *msg, uint32_t msg_len,
                              uint8_t out[48]) {
  uint8_t key_block[128];
  uint8_t inner_buf[256];
  uint8_t outer_buf[176];
  uint8_t inner_hash[48];
  uint32_t i;

  zero_bytes(key_block, 128U);
  zero_bytes(inner_buf, 256U);
  zero_bytes(outer_buf, 176U);
  zero_bytes(inner_hash, 48U);

  if (key_len > 48U) {
    return;
  }
  if (msg_len > 128U) {
    return;
  }

  for (i = 0U; i < key_len; i = i + 1U) {
    key_block[i] = key[i];
  }
  for (i = 0U; i < 128U; i = i + 1U) {
    inner_buf[i] = (uint8_t)(key_block[i] ^ 0x36U);
    outer_buf[i] = (uint8_t)(key_block[i] ^ 0x5CU);
  }
  for (i = 0U; i < msg_len; i = i + 1U) {
    inner_buf[128U + i] = msg[i];
  }

  certc_sha384_hash(inner_buf, 128U + msg_len, inner_hash);
  for (i = 0U; i < 48U; i = i + 1U) {
    outer_buf[128U + i] = inner_hash[i];
  }
  certc_sha384_hash(outer_buf, 176U, out);

  zero_bytes(key_block, 128U);
  zero_bytes(inner_hash, 48U);
}

/* RFC 8446 Section 7.1 HkdfLabel encoder:
 *   be16(out_len) || (6 + label_len) || "tls13 " || label || ctx_len || ctx
 */
static int32_t certc_tls13_build_hkdf_label(uint32_t out_len,
                                            const uint8_t *label,
                                            uint32_t label_len,
                                            const uint8_t *ctx,
                                            uint32_t ctx_len,
                                            uint8_t out[128],
                                            uint32_t *written_len) {
  uint32_t i;
  uint32_t pos = 0U;

  if (out_len > 65535U) {
    return -1;
  }
  if (label_len > 32U) {
    return -1;
  }
  if (ctx_len > 48U) {
    return -1;
  }

  out[0] = (uint8_t)((out_len >> 8U) & 0xFFU);
  out[1] = (uint8_t)(out_len & 0xFFU);
  out[2] = (uint8_t)(6U + label_len);
  pos = 3U;

  for (i = 0U; i < 6U; i = i + 1U) {
    out[pos + i] = CERTC_TLS13_PREFIX[i];
  }
  pos = 9U;

  for (i = 0U; i < label_len; i = i + 1U) {
    out[pos + i] = label[i];
  }
  pos = pos + label_len;

  out[pos] = (uint8_t)ctx_len;
  pos = pos + 1U;

  for (i = 0U; i < ctx_len; i = i + 1U) {
    out[pos + i] = ctx[i];
  }
  pos = pos + ctx_len;

  *written_len = pos;
  return 0;
}

static int32_t certc_tls13_hkdf_expand_label(const uint8_t secret[48],
                                             const uint8_t *label,
                                             uint32_t label_len,
                                             const uint8_t *ctx,
                                             uint32_t ctx_len,
                                             uint8_t *out,
                                             uint32_t out_len) {
  uint8_t hkdf_label[128];
  uint8_t step_in[128];
  uint8_t t_block[48];
  uint32_t hl_len = 0U;
  uint32_t i;
  int32_t rc;

  zero_bytes(hkdf_label, 128U);
  zero_bytes(step_in, 128U);
  zero_bytes(t_block, 48U);

  if (out_len > 48U) {
    return -1;
  }

  rc = certc_tls13_build_hkdf_label(out_len, label, label_len, ctx, ctx_len,
                                    hkdf_label, &hl_len);
  if (rc != 0) {
    return -1;
  }
  if (hl_len > 120U) {
    return -1;
  }

  for (i = 0U; i < hl_len; i = i + 1U) {
    step_in[i] = hkdf_label[i];
  }
  step_in[hl_len] = 1U;

  certc_hmac_sha384(secret, 48U, step_in, hl_len + 1U, t_block);
  for (i = 0U; i < out_len; i = i + 1U) {
    out[i] = t_block[i];
  }

  zero_bytes(hkdf_label, 128U);
  zero_bytes(step_in, 128U);
  zero_bytes(t_block, 48U);
  return 0;
}

static uint32_t fnv1a_bytes(uint32_t h, const uint8_t *buf, uint32_t len) {
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
    h = (h ^ (uint32_t)buf[i]) * 16777619U;
  }
  return h;
}

static void emit_hex32(uint32_t v) {
  int32_t shift;
  for (shift = 28; shift >= 0; shift = shift - 4) {
    uint32_t nib = (v >> (uint32_t)shift) & 0xFU;
    int32_t ch = 48;
    if (nib < 10U) {
      ch = 48 + (int32_t)nib;
    } else {
      ch = 87 + (int32_t)nib;
    }
    putchar(ch);
  }
  putchar(10);
}

int main(void) {
  static const uint8_t LBL_DERIVED[7] = {
    0x64U, 0x65U, 0x72U, 0x69U, 0x76U, 0x65U, 0x64U
  };
  static const uint8_t LBL_C_HS[12] = {
    0x63U, 0x20U, 0x68U, 0x73U, 0x20U, 0x74U,
    0x72U, 0x61U, 0x66U, 0x66U, 0x69U, 0x63U
  };
  static const uint8_t LBL_S_HS[12] = {
    0x73U, 0x20U, 0x68U, 0x73U, 0x20U, 0x74U,
    0x72U, 0x61U, 0x66U, 0x66U, 0x69U, 0x63U
  };
  static const uint8_t LBL_C_AP[12] = {
    0x63U, 0x20U, 0x61U, 0x70U, 0x20U, 0x74U,
    0x72U, 0x61U, 0x66U, 0x66U, 0x69U, 0x63U
  };
  static const uint8_t LBL_S_AP[12] = {
    0x73U, 0x20U, 0x61U, 0x70U, 0x20U, 0x74U,
    0x72U, 0x61U, 0x66U, 0x66U, 0x69U, 0x63U
  };
  static const uint8_t LBL_KEY[3] = { 0x6bU, 0x65U, 0x79U };
  static const uint8_t LBL_IV[2] = { 0x69U, 0x76U };

  uint8_t zero48[48];
  uint8_t dummy_empty[1];
  uint8_t pk97[97];
  uint8_t bad_pk97[97];
  uint8_t dec_x[48];
  uint8_t dec_y[48];
  uint8_t sk_test[48];
  uint8_t ss_ecdh[48];
  uint8_t ss_mlkem[32];
  uint8_t hybrid_ss[80];
  uint8_t empty_hash[48];
  uint8_t ch_sh_hash[48];
  uint8_t sf_hash[48];
  uint8_t early_secret[48];
  uint8_t derived_early[48];
  uint8_t handshake_secret[48];
  uint8_t c_hs_traffic[48];
  uint8_t s_hs_traffic[48];
  uint8_t c_hs_key[32];
  uint8_t c_hs_iv[12];
  uint8_t derived_hs[48];
  uint8_t master_secret[48];
  uint8_t c_ap_traffic[48];
  uint8_t s_ap_traffic[48];
  uint8_t hkdf_lbl_buf[128];
  uint32_t hkdf_lbl_len = 0U;
  uint32_t digest = 2166136261U;
  uint32_t i;
  int32_t share_sz;
  int32_t ss_sz;
  int32_t lbl_sz;

  zero_bytes(zero48, 48U);
  dummy_empty[0] = 0U;
  zero_bytes(pk97, 97U);
  zero_bytes(bad_pk97, 97U);
  zero_bytes(dec_x, 48U);
  zero_bytes(dec_y, 48U);
  zero_bytes(sk_test, 48U);
  zero_bytes(ss_ecdh, 48U);
  zero_bytes(ss_mlkem, 32U);
  zero_bytes(hybrid_ss, 80U);
  zero_bytes(empty_hash, 48U);
  zero_bytes(ch_sh_hash, 48U);
  zero_bytes(sf_hash, 48U);
  zero_bytes(early_secret, 48U);
  zero_bytes(derived_early, 48U);
  zero_bytes(handshake_secret, 48U);
  zero_bytes(c_hs_traffic, 48U);
  zero_bytes(s_hs_traffic, 48U);
  zero_bytes(c_hs_key, 32U);
  zero_bytes(c_hs_iv, 12U);
  zero_bytes(derived_hs, 48U);
  zero_bytes(master_secret, 48U);
  zero_bytes(c_ap_traffic, 48U);
  zero_bytes(s_ap_traffic, 48U);
  zero_bytes(hkdf_lbl_buf, 128U);

  /* 1. Pure scalar helpers verified by Rocq CertifiedEvaChecker */
  share_sz = hybrid_share_size_bytes(97, 1568);
  if (share_sz != 1665) {
    return 1;
  }
  ss_sz = hybrid_ss_size_bytes(48, 32);
  if (ss_sz != 80) {
    return 2;
  }
  lbl_sz = tls13_hkdf_label_size_bytes(12, 48);
  if (lbl_sz != 70) {
    return 3;
  }

  /* 2. P-384 canonical < p check and scalar range checks */
  if (certc_bytes48_lt(CERTC_P384_GX_BE, CERTC_P384_P_BE) != 1U) {
    return 4;
  }
  if (certc_bytes48_lt(CERTC_P384_GY_BE, CERTC_P384_P_BE) != 1U) {
    return 5;
  }
  if (certc_bytes48_lt(CERTC_P384_P_BE, CERTC_P384_P_BE) != 0U) {
    return 6;
  }
  if (certc_p384_is_valid_sk(zero48) != 0U) {
    return 7;
  }
  if (certc_p384_is_valid_sk(CERTC_P384_N_BE) != 0U) {
    return 8;
  }
  sk_test[47] = 1U;
  if (certc_p384_is_valid_sk(sk_test) != 1U) {
    return 9;
  }

  /* 3. SEC 1 0x04 uncompressed framing round-trip + negative checks */
  certc_p384_uncompressed_encode(CERTC_P384_GX_BE, CERTC_P384_GY_BE, pk97);
  if (certc_p384_uncompressed_check_canonical(pk97, dec_x, dec_y) != 0) {
    return 10;
  }
  if (certc_ct_memeq(dec_x, CERTC_P384_GX_BE, 48U) != 1U) {
    return 11;
  }
  if (certc_ct_memeq(dec_y, CERTC_P384_GY_BE, 48U) != 1U) {
    return 12;
  }
  digest = fnv1a_bytes(digest, pk97, 97U);

  /* Reject wrong tag 0x02 */
  for (i = 0U; i < 97U; i = i + 1U) {
    bad_pk97[i] = pk97[i];
  }
  bad_pk97[0] = 0x02U;
  if (certc_p384_uncompressed_check_canonical(bad_pk97, dec_x, dec_y) != -1) {
    return 13;
  }
  /* Reject non-canonical x == p */
  bad_pk97[0] = 0x04U;
  for (i = 0U; i < 48U; i = i + 1U) {
    bad_pk97[1U + i] = CERTC_P384_P_BE[i];
  }
  if (certc_p384_uncompressed_check_canonical(bad_pk97, dec_x, dec_y) != -1) {
    return 14;
  }

  /* 4. RFC 10024 ss_ecdh || ss_mlkem 80-byte combiner */
  for (i = 0U; i < 48U; i = i + 1U) {
    ss_ecdh[i] = (uint8_t)(0x10U + i);
  }
  for (i = 0U; i < 32U; i = i + 1U) {
    ss_mlkem[i] = (uint8_t)(0xA0U + i);
  }
  certc_hybrid_combine_ss(ss_ecdh, ss_mlkem, hybrid_ss);
  if (certc_ct_memeq(hybrid_ss, ss_ecdh, 48U) != 1U) {
    return 15;
  }
  if (certc_ct_memeq(hybrid_ss + 48U, ss_mlkem, 32U) != 1U) {
    return 16;
  }
  digest = fnv1a_bytes(digest, hybrid_ss, 80U);

  /* 5. SHA-384("") empty hash check */
  certc_sha384_hash(dummy_empty, 0U, empty_hash);
  if (certc_ct_memeq(empty_hash, CERTC_EMPTY_SHA384, 48U) != 1U) {
    return 17;
  }
  digest = fnv1a_bytes(digest, empty_hash, 48U);

  /* 6. HkdfLabel exact wire format check */
  if (certc_tls13_build_hkdf_label(48U, LBL_C_HS, 12U, empty_hash, 48U,
                                   hkdf_lbl_buf, &hkdf_lbl_len) != 0) {
    return 18;
  }
  if (hkdf_lbl_len != 70U) {
    return 19;
  }
  if (hkdf_lbl_buf[0] != 0x00U) {
    return 20;
  }
  if (hkdf_lbl_buf[1] != 0x30U) {
    return 21;
  }
  if (hkdf_lbl_buf[2] != 18U) {
    return 22;
  }
  if (hkdf_lbl_buf[21] != 48U) {
    return 23;
  }
  digest = fnv1a_bytes(digest, hkdf_lbl_buf, hkdf_lbl_len);

  /* 7. End-to-end RFC 8446 Section 7.1 / 7.3 TLS 1.3 HKDF-SHA-384 schedule */
  /* Deterministic synthetic transcript hashes */
  certc_sha384_hash(pk97, 97U, ch_sh_hash);
  certc_sha384_hash(hybrid_ss, 80U, sf_hash);

  /* Early Secret = HKDF-Extract(0^48, 0^48) */
  certc_hmac_sha384(zero48, 48U, zero48, 48U, early_secret);
  /* derived_early = Derive-Secret(early_secret, "derived", Hash("")) */
  if (certc_tls13_hkdf_expand_label(early_secret, LBL_DERIVED, 7U,
                                    empty_hash, 48U, derived_early, 48U) != 0) {
    return 24;
  }
  /* Handshake Secret = HKDF-Extract(derived_early, hybrid_ss[80]) */
  certc_hmac_sha384(derived_early, 48U, hybrid_ss, 80U, handshake_secret);

  /* c hs traffic & s hs traffic */
  if (certc_tls13_hkdf_expand_label(handshake_secret, LBL_C_HS, 12U,
                                    ch_sh_hash, 48U, c_hs_traffic, 48U) != 0) {
    return 25;
  }
  if (certc_tls13_hkdf_expand_label(handshake_secret, LBL_S_HS, 12U,
                                    ch_sh_hash, 48U, s_hs_traffic, 48U) != 0) {
    return 26;
  }
  if (certc_ct_memeq(c_hs_traffic, s_hs_traffic, 48U) != 0U) {
    return 27;
  }

  /* AES-256-GCM 32-byte key + 12-byte IV */
  if (certc_tls13_hkdf_expand_label(c_hs_traffic, LBL_KEY, 3U,
                                    dummy_empty, 0U, c_hs_key, 32U) != 0) {
    return 28;
  }
  if (certc_tls13_hkdf_expand_label(c_hs_traffic, LBL_IV, 2U,
                                    dummy_empty, 0U, c_hs_iv, 12U) != 0) {
    return 29;
  }

  /* Master Secret & application traffic secrets */
  if (certc_tls13_hkdf_expand_label(handshake_secret, LBL_DERIVED, 7U,
                                    empty_hash, 48U, derived_hs, 48U) != 0) {
    return 30;
  }
  certc_hmac_sha384(derived_hs, 48U, zero48, 48U, master_secret);
  if (certc_tls13_hkdf_expand_label(master_secret, LBL_C_AP, 12U,
                                    sf_hash, 48U, c_ap_traffic, 48U) != 0) {
    return 31;
  }
  if (certc_tls13_hkdf_expand_label(master_secret, LBL_S_AP, 12U,
                                    sf_hash, 48U, s_ap_traffic, 48U) != 0) {
    return 32;
  }
  if (certc_ct_memeq(c_ap_traffic, s_ap_traffic, 48U) != 0U) {
    return 33;
  }

  digest = fnv1a_bytes(digest, early_secret, 48U);
  digest = fnv1a_bytes(digest, derived_early, 48U);
  digest = fnv1a_bytes(digest, handshake_secret, 48U);
  digest = fnv1a_bytes(digest, c_hs_traffic, 48U);
  digest = fnv1a_bytes(digest, s_hs_traffic, 48U);
  digest = fnv1a_bytes(digest, c_hs_key, 32U);
  digest = fnv1a_bytes(digest, c_hs_iv, 12U);
  digest = fnv1a_bytes(digest, master_secret, 48U);
  digest = fnv1a_bytes(digest, c_ap_traffic, 48U);
  digest = fnv1a_bytes(digest, s_ap_traffic, 48U);

  /* Zeroize secret scratch buffers and confirm wipe */
  zero_bytes(hybrid_ss, 80U);
  zero_bytes(handshake_secret, 48U);
  zero_bytes(master_secret, 48U);
  for (i = 0U; i < 80U; i = i + 1U) {
    if (hybrid_ss[i] != 0U) {
      return 34;
    }
  }

  emit_hex32(digest);
  return 0;
}
