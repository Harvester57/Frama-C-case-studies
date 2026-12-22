/* fc-certc Translation-Validation & 3-Architecture Certification Harness for
 * Case Study #8: FIPS 197 AES-256 + NIST SP 800-38D AES-256-GCM + RFC 8446
 * Section 5.2/5.3/5.4 TLS 1.3 record protection (TLS_AES_256_GCM_SHA384, 0x1302).
 *
 * Self-contained single-TU ISO C99 companion with:
 *   - ZERO struct-by-value passing or returning (pointer/array parameters only),
 *   - ZERO short-circuit && / || inside if statements,
 *   - ZERO __uint128_t, ZERO dynamic allocation, ZERO pointer-aliasing casts,
 *   - Explicitly zero-initialized local scratch buffers for clean Eva (--slevel 256),
 *   - Rocq CilClightBridge_core + CertifiedEvaChecker + CompCert 3.18 parity
 *     across x86_64-linux, aarch64-linux, and riscv64-linux.
 */
#include <stdint.h>

/*@ assigns \nothing; */
extern int putchar(int c);

/* Pure scalar helpers verified by Rocq CertifiedEvaChecker post-fixpoint check */
int32_t aes256_round_budget(int32_t rounds) {
  int32_t subkeys = rounds + 1;
  int32_t words = subkeys * 4;
  return words;
}

int32_t gcm_sealed_len_bytes(int32_t pt_len) {
  int32_t total = pt_len + 16;
  return total;
}

int32_t tls13_encrypted_record_len(int32_t content_len, int32_t pad_len) {
  int32_t inner_len = content_len + 1 + pad_len;
  int32_t total = inner_len + 16;
  return total;
}

/* FIPS 197 AES-256 round constants (i = 8, 16, 24, 32, 40, 48, 56) */
static const uint8_t CERTC_AES256_RCON7[7] = {
  0x01U, 0x02U, 0x04U, 0x08U, 0x10U, 0x20U, 0x40U
};

/* Non-volatile zero-initializer for fresh stack scratch arrays at entry */
static void init_zero_bytes(uint8_t *buf, uint32_t len) {
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
    buf[i] = 0U;
  }
}

/* DSE-resistant volatile byte-write sink for secret scrubbing on exit/error */
static void zero_bytes(uint8_t *buf, uint32_t len) {
  volatile uint8_t *vp = buf;
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
    vp[i] = 0U;
  }
}

static uint32_t ct_memeq(const uint8_t *a, const uint8_t *b, uint32_t len) {
  uint32_t diff = 0U;
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
    diff = diff | (uint32_t)(a[i] ^ b[i]);
  }
  return (uint32_t)(diff - 1U) >> 31U;
}

static uint32_t check_all_zero(const uint8_t *buf, uint32_t len) {
  uint32_t acc = 0U;
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
    acc = acc | (uint32_t)buf[i];
  }
  return (uint32_t)(acc - 1U) >> 31U;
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

/* =========================================================================
 * Layer 1: FIPS 197 AES-256 Table-Free Constant-Time Block Cipher
 * ========================================================================= */

static uint8_t xtime_u8(uint8_t x) {
  uint32_t v = (uint32_t)x;
  uint32_t hi = (v >> 7U) & 1U;
  uint32_t mask = (0U - hi) & 0x1BU;
  return (uint8_t)(((v << 1U) & 0xFFU) ^ mask);
}

static uint8_t gf28_mul_ct_u8(uint8_t a, uint8_t b) {
  uint32_t acc = 0U;
  uint32_t av = (uint32_t)a;
  uint32_t bv = (uint32_t)b;
  int32_t i;
  for (i = 7; i >= 0; i = i - 1) {
    uint32_t hi = (acc >> 7U) & 1U;
    uint32_t red = (0U - hi) & 0x1BU;
    uint32_t bit = (bv >> (uint32_t)i) & 1U;
    uint32_t sel = av & ((0U - bit) & 0xFFU);
    acc = (((acc << 1U) & 0xFFU) ^ red) ^ sel;
  }
  return (uint8_t)(acc & 0xFFU);
}

static uint8_t gf28_inv_ct_u8(uint8_t x) {
  uint8_t x2 = gf28_mul_ct_u8(x, x);
  uint8_t x3 = gf28_mul_ct_u8(x2, x);
  uint8_t x6 = gf28_mul_ct_u8(x3, x3);
  uint8_t x12 = gf28_mul_ct_u8(x6, x6);
  uint8_t x14 = gf28_mul_ct_u8(x12, x2);
  uint8_t x15 = gf28_mul_ct_u8(x14, x);
  uint8_t x30 = gf28_mul_ct_u8(x15, x15);
  uint8_t x60 = gf28_mul_ct_u8(x30, x30);
  uint8_t x120 = gf28_mul_ct_u8(x60, x60);
  uint8_t x240 = gf28_mul_ct_u8(x120, x120);
  return gf28_mul_ct_u8(x240, x14);
}

static uint8_t sbox_ct_u8(uint8_t x) {
  uint32_t y = (uint32_t)gf28_inv_ct_u8(x);
  uint32_t r1 = ((y << 1U) | (y >> 7U)) & 0xFFU;
  uint32_t r2 = ((y << 2U) | (y >> 6U)) & 0xFFU;
  uint32_t r3 = ((y << 3U) | (y >> 5U)) & 0xFFU;
  uint32_t r4 = ((y << 4U) | (y >> 4U)) & 0xFFU;
  return (uint8_t)((y ^ r1 ^ r2 ^ r3 ^ r4 ^ 0x63U) & 0xFFU);
}

static uint8_t inv_sbox_ct_u8(uint8_t x) {
  uint32_t v = (uint32_t)x;
  uint32_t r1 = ((v << 1U) | (v >> 7U)) & 0xFFU;
  uint32_t r3 = ((v << 3U) | (v >> 5U)) & 0xFFU;
  uint32_t r6 = ((v << 6U) | (v >> 2U)) & 0xFFU;
  uint8_t pre = (uint8_t)((r1 ^ r3 ^ r6 ^ 0x05U) & 0xFFU);
  return gf28_inv_ct_u8(pre);
}

static void aes256_expand_key_ct(const uint8_t key[32], uint8_t rk[240]) {
  uint32_t i;
  uint32_t w;
  init_zero_bytes(rk, 240U);
  for (i = 0U; i < 32U; i = i + 1U) {
    rk[i] = key[i];
  }
  for (w = 8U; w < 60U; w = w + 1U) {
    uint32_t prev = (w - 1U) * 4U;
    uint32_t base = (w - 8U) * 4U;
    uint32_t dst = w * 4U;
    uint8_t t0 = rk[prev + 0U];
    uint8_t t1 = rk[prev + 1U];
    uint8_t t2 = rk[prev + 2U];
    uint8_t t3 = rk[prev + 3U];
    uint32_t rem = w % 8U;
    if (rem == 0U) {
      uint32_t rc_idx = (w / 8U) - 1U;
      uint8_t n0 = (uint8_t)(sbox_ct_u8(t1) ^ CERTC_AES256_RCON7[rc_idx]);
      uint8_t n1 = sbox_ct_u8(t2);
      uint8_t n2 = sbox_ct_u8(t3);
      uint8_t n3 = sbox_ct_u8(t0);
      t0 = n0;
      t1 = n1;
      t2 = n2;
      t3 = n3;
    } else {
      if (rem == 4U) {
        t0 = sbox_ct_u8(t0);
        t1 = sbox_ct_u8(t1);
        t2 = sbox_ct_u8(t2);
        t3 = sbox_ct_u8(t3);
      }
    }
    rk[dst + 0U] = (uint8_t)(rk[base + 0U] ^ t0);
    rk[dst + 1U] = (uint8_t)(rk[base + 1U] ^ t1);
    rk[dst + 2U] = (uint8_t)(rk[base + 2U] ^ t2);
    rk[dst + 3U] = (uint8_t)(rk[base + 3U] ^ t3);
  }
}

static void aes_add_rk(uint8_t st[16], const uint8_t rk[240], uint32_t off) {
  uint32_t i;
  for (i = 0U; i < 16U; i = i + 1U) {
    st[i] = (uint8_t)(st[i] ^ rk[off + i]);
  }
}

static void aes_shift_rows(uint8_t st[16]) {
  uint8_t t[16];
  uint32_t i;
  init_zero_bytes(t, 16U);
  t[0] = st[0];   t[1] = st[5];   t[2] = st[10];  t[3] = st[15];
  t[4] = st[4];   t[5] = st[9];   t[6] = st[14];  t[7] = st[3];
  t[8] = st[8];   t[9] = st[13];  t[10] = st[2];  t[11] = st[7];
  t[12] = st[12]; t[13] = st[1];  t[14] = st[6];  t[15] = st[11];
  for (i = 0U; i < 16U; i = i + 1U) {
    st[i] = t[i];
  }
}

static void aes_inv_shift_rows(uint8_t st[16]) {
  uint8_t t[16];
  uint32_t i;
  init_zero_bytes(t, 16U);
  t[0] = st[0];   t[1] = st[13];  t[2] = st[10];  t[3] = st[7];
  t[4] = st[4];   t[5] = st[1];   t[6] = st[14];  t[7] = st[11];
  t[8] = st[8];   t[9] = st[5];   t[10] = st[2];  t[11] = st[15];
  t[12] = st[12]; t[13] = st[9];  t[14] = st[6];  t[15] = st[3];
  for (i = 0U; i < 16U; i = i + 1U) {
    st[i] = t[i];
  }
}

static void aes_mix_cols(uint8_t st[16]) {
  uint32_t c;
  for (c = 0U; c < 4U; c = c + 1U) {
    uint32_t o = c * 4U;
    uint8_t b0 = st[o + 0U];
    uint8_t b1 = st[o + 1U];
    uint8_t b2 = st[o + 2U];
    uint8_t b3 = st[o + 3U];
    uint8_t x0 = xtime_u8(b0);
    uint8_t x1 = xtime_u8(b1);
    uint8_t x2 = xtime_u8(b2);
    uint8_t x3 = xtime_u8(b3);
    st[o + 0U] = (uint8_t)(x0 ^ x1 ^ b1 ^ b2 ^ b3);
    st[o + 1U] = (uint8_t)(b0 ^ x1 ^ x2 ^ b2 ^ b3);
    st[o + 2U] = (uint8_t)(b0 ^ b1 ^ x2 ^ x3 ^ b3);
    st[o + 3U] = (uint8_t)(x0 ^ b0 ^ b1 ^ b2 ^ x3);
  }
}

static void aes_inv_mix_cols(uint8_t st[16]) {
  uint32_t c;
  for (c = 0U; c < 4U; c = c + 1U) {
    uint32_t o = c * 4U;
    uint8_t b0 = st[o + 0U];
    uint8_t b1 = st[o + 1U];
    uint8_t b2 = st[o + 2U];
    uint8_t b3 = st[o + 3U];
    uint8_t b0_2 = xtime_u8(b0); uint8_t b0_4 = xtime_u8(b0_2); uint8_t b0_8 = xtime_u8(b0_4);
    uint8_t b1_2 = xtime_u8(b1); uint8_t b1_4 = xtime_u8(b1_2); uint8_t b1_8 = xtime_u8(b1_4);
    uint8_t b2_2 = xtime_u8(b2); uint8_t b2_4 = xtime_u8(b2_2); uint8_t b2_8 = xtime_u8(b2_4);
    uint8_t b3_2 = xtime_u8(b3); uint8_t b3_4 = xtime_u8(b3_2); uint8_t b3_8 = xtime_u8(b3_4);
    st[o + 0U] = (uint8_t)((b0_8 ^ b0_4 ^ b0_2) ^ (b1_8 ^ b1_2 ^ b1) ^ (b2_8 ^ b2_4 ^ b2) ^ (b3_8 ^ b3));
    st[o + 1U] = (uint8_t)((b0_8 ^ b0) ^ (b1_8 ^ b1_4 ^ b1_2) ^ (b2_8 ^ b2_2 ^ b2) ^ (b3_8 ^ b3_4 ^ b3));
    st[o + 2U] = (uint8_t)((b0_8 ^ b0_4 ^ b0) ^ (b1_8 ^ b1) ^ (b2_8 ^ b2_4 ^ b2_2) ^ (b3_8 ^ b3_2 ^ b3));
    st[o + 3U] = (uint8_t)((b0_8 ^ b0_2 ^ b0) ^ (b1_8 ^ b1_4 ^ b1) ^ (b2_8 ^ b2) ^ (b3_8 ^ b3_4 ^ b3_2));
  }
}

static void aes256_encrypt_ct(const uint8_t pt[16], const uint8_t rk[240], uint8_t out[16]) {
  uint32_t i;
  uint32_t r;
  for (i = 0U; i < 16U; i = i + 1U) {
    out[i] = pt[i];
  }
  aes_add_rk(out, rk, 0U);
  for (r = 1U; r <= 13U; r = r + 1U) {
    for (i = 0U; i < 16U; i = i + 1U) {
      out[i] = sbox_ct_u8(out[i]);
    }
    aes_shift_rows(out);
    aes_mix_cols(out);
    aes_add_rk(out, rk, r * 16U);
  }
  for (i = 0U; i < 16U; i = i + 1U) {
    out[i] = sbox_ct_u8(out[i]);
  }
  aes_shift_rows(out);
  aes_add_rk(out, rk, 224U);
}

static void aes256_decrypt_ct(const uint8_t ct[16], const uint8_t rk[240], uint8_t out[16]) {
  uint32_t i;
  uint32_t r;
  for (i = 0U; i < 16U; i = i + 1U) {
    out[i] = ct[i];
  }
  aes_add_rk(out, rk, 224U);
  for (r = 13U; r >= 1U; r = r - 1U) {
    aes_inv_shift_rows(out);
    for (i = 0U; i < 16U; i = i + 1U) {
      out[i] = inv_sbox_ct_u8(out[i]);
    }
    aes_add_rk(out, rk, r * 16U);
    aes_inv_mix_cols(out);
  }
  aes_inv_shift_rows(out);
  for (i = 0U; i < 16U; i = i + 1U) {
    out[i] = inv_sbox_ct_u8(out[i]);
  }
  aes_add_rk(out, rk, 0U);
}

/* =========================================================================
 * Layer 2: SP 800-38D GF(2^128) Branchless CT Multiply & GHASH
 * ========================================================================= */

static void gf128_mul_ct(uint64_t x_hi, uint64_t x_lo,
                         uint64_t y_hi, uint64_t y_lo,
                         uint64_t out_hilo[2]) {
  uint64_t z_hi = 0ULL;
  uint64_t z_lo = 0ULL;
  uint64_t v_hi = y_hi;
  uint64_t v_lo = y_lo;
  uint32_t i;

  /* Upper 64 bits of x: bit 63 down to bit 0 */
  for (i = 0U; i < 64U; i = i + 1U) {
    uint64_t bit = (x_hi >> (63U - i)) & 1ULL;
    uint64_t m = 0ULL - bit;
    uint64_t lsb = v_lo & 1ULL;
    uint64_t rm = 0ULL - lsb;
    uint64_t carry = v_hi & 1ULL;
    z_hi = z_hi ^ (v_hi & m);
    z_lo = z_lo ^ (v_lo & m);
    v_lo = (v_lo >> 1U) | (carry << 63U);
    v_hi = (v_hi >> 1U) ^ (0xE100000000000000ULL & rm);
  }

  /* Lower 64 bits of x: bit 63 down to bit 0 */
  for (i = 0U; i < 64U; i = i + 1U) {
    uint64_t bit = (x_lo >> (63U - i)) & 1ULL;
    uint64_t m = 0ULL - bit;
    uint64_t lsb = v_lo & 1ULL;
    uint64_t rm = 0ULL - lsb;
    uint64_t carry = v_hi & 1ULL;
    z_hi = z_hi ^ (v_hi & m);
    z_lo = z_lo ^ (v_lo & m);
    v_lo = (v_lo >> 1U) | (carry << 63U);
    v_hi = (v_hi >> 1U) ^ (0xE100000000000000ULL & rm);
  }

  out_hilo[0] = z_hi;
  out_hilo[1] = z_lo;
}

static void ghash_absorb_padded(const uint8_t *data, uint32_t data_len,
                                uint64_t acc_hilo[2],
                                uint64_t h_hi, uint64_t h_lo) {
  uint8_t blk[16];
  uint32_t pos;
  uint32_t bidx = 0U;
  init_zero_bytes(blk, 16U);

  for (pos = 0U; pos < data_len; pos = pos + 1U) {
    blk[bidx] = data[pos];
    bidx = bidx + 1U;
    if (bidx == 16U) {
      uint64_t b_hi = load_be64(blk);
      uint64_t b_lo = load_be64(blk + 8U);
      uint64_t prod[2];
      prod[0] = 0ULL;
      prod[1] = 0ULL;
      gf128_mul_ct(acc_hilo[0] ^ b_hi, acc_hilo[1] ^ b_lo, h_hi, h_lo, prod);
      acc_hilo[0] = prod[0];
      acc_hilo[1] = prod[1];
      init_zero_bytes(blk, 16U);
      bidx = 0U;
    }
  }
  if (bidx > 0U) {
    uint64_t b_hi = load_be64(blk);
    uint64_t b_lo = load_be64(blk + 8U);
    uint64_t prod[2];
    prod[0] = 0ULL;
    prod[1] = 0ULL;
    gf128_mul_ct(acc_hilo[0] ^ b_hi, acc_hilo[1] ^ b_lo, h_hi, h_lo, prod);
    acc_hilo[0] = prod[0];
    acc_hilo[1] = prod[1];
  }
}

static void ghash_aad_ct(const uint8_t h_blk[16],
                         const uint8_t *aad, uint32_t aad_len,
                         const uint8_t *ct, uint32_t ct_len,
                         uint8_t out[16]) {
  uint64_t h_hi = load_be64(h_blk);
  uint64_t h_lo = load_be64(h_blk + 8U);
  uint64_t acc[2];
  uint64_t prod[2];
  uint64_t aad_bits = (uint64_t)aad_len * 8ULL;
  uint64_t ct_bits = (uint64_t)ct_len * 8ULL;

  acc[0] = 0ULL;
  acc[1] = 0ULL;
  prod[0] = 0ULL;
  prod[1] = 0ULL;

  ghash_absorb_padded(aad, aad_len, acc, h_hi, h_lo);
  ghash_absorb_padded(ct, ct_len, acc, h_hi, h_lo);

  /* Final 128-bit length block: be64(aad_bits) || be64(ct_bits) */
  gf128_mul_ct(acc[0] ^ aad_bits, acc[1] ^ ct_bits, h_hi, h_lo, prod);
  store_be64(out, prod[0]);
  store_be64(out + 8U, prod[1]);
}

/* =========================================================================
 * Layer 3: NIST SP 800-38D AES-256-GCM (96-bit IV Seal & Fail-Closed Open)
 * ========================================================================= */

static void gcm_inc32(uint8_t cb[16]) {
  uint32_t ctr = ((uint32_t)cb[12] << 24U)
               | ((uint32_t)cb[13] << 16U)
               | ((uint32_t)cb[14] << 8U)
               | ((uint32_t)cb[15]);
  ctr = ctr + 1U;
  cb[12] = (uint8_t)((ctr >> 24U) & 0xFFU);
  cb[13] = (uint8_t)((ctr >> 16U) & 0xFFU);
  cb[14] = (uint8_t)((ctr >> 8U) & 0xFFU);
  cb[15] = (uint8_t)(ctr & 0xFFU);
}

static void gcm_gctr(const uint8_t *in, uint8_t *out, uint32_t len,
                     const uint8_t rk[240], const uint8_t icb[16]) {
  uint8_t cb[16];
  uint8_t ks[16];
  uint32_t i;
  uint32_t pos;
  uint32_t kidx = 0U;
  init_zero_bytes(cb, 16U);
  init_zero_bytes(ks, 16U);
  for (i = 0U; i < 16U; i = i + 1U) {
    cb[i] = icb[i];
  }

  for (pos = 0U; pos < len; pos = pos + 1U) {
    if (kidx == 0U) {
      aes256_encrypt_ct(cb, rk, ks);
      gcm_inc32(cb);
    }
    out[pos] = (uint8_t)(in[pos] ^ ks[kidx]);
    kidx = kidx + 1U;
    if (kidx == 16U) {
      kidx = 0U;
    }
  }
}

static void gcm_seal_iv96(const uint8_t key[32], const uint8_t iv[12],
                          const uint8_t *aad, uint32_t aad_len,
                          const uint8_t *pt, uint32_t pt_len,
                          uint8_t *ct, uint8_t tag[16]) {
  uint8_t rk[240];
  uint8_t zero16[16];
  uint8_t h_blk[16];
  uint8_t j0[16];
  uint8_t cb1[16];
  uint8_t s_blk[16];
  uint32_t i;

  init_zero_bytes(rk, 240U);
  init_zero_bytes(zero16, 16U);
  init_zero_bytes(h_blk, 16U);
  init_zero_bytes(j0, 16U);
  init_zero_bytes(cb1, 16U);
  init_zero_bytes(s_blk, 16U);

  aes256_expand_key_ct(key, rk);
  aes256_encrypt_ct(zero16, rk, h_blk);

  for (i = 0U; i < 12U; i = i + 1U) {
    j0[i] = iv[i];
  }
  j0[12] = 0U;
  j0[13] = 0U;
  j0[14] = 0U;
  j0[15] = 1U;

  for (i = 0U; i < 16U; i = i + 1U) {
    cb1[i] = j0[i];
  }
  gcm_inc32(cb1);
  gcm_gctr(pt, ct, pt_len, rk, cb1);

  ghash_aad_ct(h_blk, aad, aad_len, ct, pt_len, s_blk);
  gcm_gctr(s_blk, tag, 16U, rk, j0);

  zero_bytes(rk, 240U);
  zero_bytes(h_blk, 16U);
  zero_bytes(j0, 16U);
  zero_bytes(cb1, 16U);
  zero_bytes(s_blk, 16U);
}

static int32_t gcm_open_iv96(const uint8_t key[32], const uint8_t iv[12],
                             const uint8_t *aad, uint32_t aad_len,
                             const uint8_t *ct, uint32_t ct_len,
                             const uint8_t tag[16], uint8_t *pt) {
  uint8_t rk[240];
  uint8_t zero16[16];
  uint8_t h_blk[16];
  uint8_t j0[16];
  uint8_t cb1[16];
  uint8_t s_blk[16];
  uint8_t expected_tag[16];
  uint32_t i;
  uint32_t tag_ok;

  init_zero_bytes(rk, 240U);
  init_zero_bytes(zero16, 16U);
  init_zero_bytes(h_blk, 16U);
  init_zero_bytes(j0, 16U);
  init_zero_bytes(cb1, 16U);
  init_zero_bytes(s_blk, 16U);
  init_zero_bytes(expected_tag, 16U);

  aes256_expand_key_ct(key, rk);
  aes256_encrypt_ct(zero16, rk, h_blk);

  for (i = 0U; i < 12U; i = i + 1U) {
    j0[i] = iv[i];
  }
  j0[12] = 0U;
  j0[13] = 0U;
  j0[14] = 0U;
  j0[15] = 1U;

  ghash_aad_ct(h_blk, aad, aad_len, ct, ct_len, s_blk);
  gcm_gctr(s_blk, expected_tag, 16U, rk, j0);

  tag_ok = ct_memeq(expected_tag, tag, 16U);
  if (tag_ok == 0U) {
    zero_bytes(pt, ct_len);
    zero_bytes(rk, 240U);
    zero_bytes(h_blk, 16U);
    zero_bytes(j0, 16U);
    zero_bytes(cb1, 16U);
    zero_bytes(s_blk, 16U);
    zero_bytes(expected_tag, 16U);
    return -1;
  }

  for (i = 0U; i < 16U; i = i + 1U) {
    cb1[i] = j0[i];
  }
  gcm_inc32(cb1);
  gcm_gctr(ct, pt, ct_len, rk, cb1);

  zero_bytes(rk, 240U);
  zero_bytes(h_blk, 16U);
  zero_bytes(j0, 16U);
  zero_bytes(cb1, 16U);
  zero_bytes(s_blk, 16U);
  zero_bytes(expected_tag, 16U);
  return 0;
}

/* =========================================================================
 * Layer 4: RFC 8446 Section 5.2 / 5.3 / 5.4 TLS 1.3 0x1302 Record AEAD
 * ========================================================================= */

static void tls13_make_nonce(const uint8_t iv[12], uint64_t seq, uint8_t nonce[12]) {
  uint8_t seq_be[8];
  uint32_t i;
  init_zero_bytes(seq_be, 8U);
  store_be64(seq_be, seq);
  for (i = 0U; i < 4U; i = i + 1U) {
    nonce[i] = iv[i];
  }
  for (i = 0U; i < 8U; i = i + 1U) {
    nonce[4U + i] = (uint8_t)(iv[4U + i] ^ seq_be[i]);
  }
}

static int32_t tls13_record_protect(const uint8_t key[32], const uint8_t iv[12],
                                    uint64_t *seq,
                                    const uint8_t *content, uint32_t content_len,
                                    uint8_t content_type, uint32_t pad_len,
                                    uint8_t aad_out[5], uint8_t *enc_out,
                                    uint32_t *enc_len_out) {
  uint8_t inner[64];
  uint8_t nonce[12];
  uint8_t tag[16];
  uint32_t inner_len;
  uint32_t enc_len;
  uint32_t i;

  init_zero_bytes(inner, 64U);
  init_zero_bytes(nonce, 12U);
  init_zero_bytes(tag, 16U);

  if (*seq == 0xFFFFFFFFFFFFFFFFULL) {
    zero_bytes(aad_out, 5U);
    *enc_len_out = 0U;
    return -1;
  }
  if (content_type == 0U) {
    zero_bytes(aad_out, 5U);
    *enc_len_out = 0U;
    return -1;
  }
  if (content_len > 48U) {
    zero_bytes(aad_out, 5U);
    *enc_len_out = 0U;
    return -1;
  }
  if (pad_len > 15U) {
    zero_bytes(aad_out, 5U);
    *enc_len_out = 0U;
    return -1;
  }

  inner_len = content_len + 1U + pad_len;
  enc_len = inner_len + 16U;

  for (i = 0U; i < content_len; i = i + 1U) {
    inner[i] = content[i];
  }
  inner[content_len] = content_type;
  for (i = 0U; i < pad_len; i = i + 1U) {
    inner[content_len + 1U + i] = 0U;
  }

  aad_out[0] = 0x17U;
  aad_out[1] = 0x03U;
  aad_out[2] = 0x03U;
  aad_out[3] = (uint8_t)((enc_len >> 8U) & 0xFFU);
  aad_out[4] = (uint8_t)(enc_len & 0xFFU);

  tls13_make_nonce(iv, *seq, nonce);
  gcm_seal_iv96(key, nonce, aad_out, 5U, inner, inner_len, enc_out, tag);
  for (i = 0U; i < 16U; i = i + 1U) {
    enc_out[inner_len + i] = tag[i];
  }

  *enc_len_out = enc_len;
  *seq = *seq + 1ULL;
  zero_bytes(inner, 64U);
  zero_bytes(nonce, 12U);
  zero_bytes(tag, 16U);
  return 0;
}

static int32_t tls13_record_unprotect(const uint8_t key[32], const uint8_t iv[12],
                                      uint64_t *seq,
                                      const uint8_t aad[5],
                                      const uint8_t *enc_in, uint32_t enc_len,
                                      uint8_t *content_out, uint32_t *content_len_out,
                                      uint8_t *content_type_out) {
  uint8_t expected_aad[5];
  uint8_t inner[64];
  uint8_t nonce[12];
  uint32_t inner_len;
  uint32_t aad_ok;
  int32_t rc;
  uint32_t idx;
  uint32_t found = 0U;
  uint32_t ct_pos = 0U;
  uint32_t ct_val = 0U;
  uint32_t i;

  init_zero_bytes(expected_aad, 5U);
  init_zero_bytes(inner, 64U);
  init_zero_bytes(nonce, 12U);

  if (enc_len < 17U) {
    *content_len_out = 0U;
    *content_type_out = 0U;
    return -1;
  }
  if (enc_len > 80U) {
    *content_len_out = 0U;
    *content_type_out = 0U;
    return -1;
  }

  inner_len = enc_len - 16U;
  if (*seq == 0xFFFFFFFFFFFFFFFFULL) {
    zero_bytes(content_out, inner_len);
    *content_len_out = 0U;
    *content_type_out = 0U;
    return -1;
  }

  expected_aad[0] = 0x17U;
  expected_aad[1] = 0x03U;
  expected_aad[2] = 0x03U;
  expected_aad[3] = (uint8_t)((enc_len >> 8U) & 0xFFU);
  expected_aad[4] = (uint8_t)(enc_len & 0xFFU);
  aad_ok = ct_memeq(aad, expected_aad, 5U);
  if (aad_ok != 1U) {
    zero_bytes(expected_aad, 5U);
    zero_bytes(content_out, inner_len);
    *content_len_out = 0U;
    *content_type_out = 0U;
    return -1;
  }

  tls13_make_nonce(iv, *seq, nonce);
  rc = gcm_open_iv96(key, nonce, aad, 5U, enc_in, inner_len, enc_in + inner_len, inner);
  if (rc != 0) {
    zero_bytes(inner, 64U);
    zero_bytes(nonce, 12U);
    zero_bytes(expected_aad, 5U);
    zero_bytes(content_out, inner_len);
    *content_len_out = 0U;
    *content_type_out = 0U;
    return -1;
  }

  /* RFC 8446 Section 5.4: constant-time fixed-iteration backward scan over
   * inner[inner_len - 1 .. 0] (zero early exit, zero secret-dependent branch). */
  for (idx = inner_len; idx > 0U; idx = idx - 1U) {
    uint32_t pos = idx - 1U;
    uint32_t b = (uint32_t)inner[pos];
    uint32_t nz = (uint32_t)(0U - b) >> 31U;
    uint32_t take = (1U - found) & nz;
    uint32_t mask = 0U - take;
    ct_pos = (ct_pos & (~mask)) | (pos & mask);
    ct_val = (ct_val & (~mask)) | (b & mask);
    found = found | take;
  }

  /* Constant-time fixed-bound copy/zeroization over 0 .. inner_len - 1 */
  for (i = 0U; i < inner_len; i = i + 1U) {
    uint32_t lt = found & ((uint32_t)(i - ct_pos) >> 31U);
    uint8_t keep_mask = (uint8_t)((0U - lt) & 0xFFU);
    content_out[i] = (uint8_t)(inner[i] & keep_mask);
  }

  if (found == 0U) {
    zero_bytes(inner, 64U);
    zero_bytes(nonce, 12U);
    zero_bytes(expected_aad, 5U);
    *content_len_out = 0U;
    *content_type_out = 0U;
    return -1;
  }

  *content_len_out = ct_pos;
  *content_type_out = (uint8_t)ct_val;
  *seq = *seq + 1ULL;
  zero_bytes(inner, 64U);
  zero_bytes(nonce, 12U);
  zero_bytes(expected_aad, 5U);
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

/* =========================================================================
 * Pinned Vectors from reference/NIST_SP800_38D_ACVP_MANIFEST.json
 * ========================================================================= */

static const uint8_t VEC_FIPS197_C3_KEY[32] = {
  0x00U, 0x01U, 0x02U, 0x03U, 0x04U, 0x05U, 0x06U, 0x07U,
  0x08U, 0x09U, 0x0aU, 0x0bU, 0x0cU, 0x0dU, 0x0eU, 0x0fU,
  0x10U, 0x11U, 0x12U, 0x13U, 0x14U, 0x15U, 0x16U, 0x17U,
  0x18U, 0x19U, 0x1aU, 0x1bU, 0x1cU, 0x1dU, 0x1eU, 0x1fU
};
static const uint8_t VEC_FIPS197_C3_PT[16] = {
  0x00U, 0x11U, 0x22U, 0x33U, 0x44U, 0x55U, 0x66U, 0x77U,
  0x88U, 0x99U, 0xaaU, 0xbbU, 0xccU, 0xddU, 0xeeU, 0xffU
};
static const uint8_t VEC_FIPS197_C3_CT[16] = {
  0x8eU, 0xa2U, 0xb7U, 0xcaU, 0x51U, 0x67U, 0x45U, 0xbfU,
  0xeaU, 0xfcU, 0x49U, 0x90U, 0x4bU, 0x49U, 0x60U, 0x89U
};

static const uint8_t VEC_TC13_TAG[16] = {
  0x53U, 0x0fU, 0x8aU, 0xfbU, 0xc7U, 0x45U, 0x36U, 0xb9U,
  0xa9U, 0x63U, 0xb4U, 0xf1U, 0xc4U, 0xcbU, 0x73U, 0x8bU
};

static const uint8_t VEC_XPN_KEY[32] = {
  0xb9U, 0xeaU, 0xc5U, 0xc6U, 0x50U, 0xdaU, 0xeaU, 0xb9U,
  0xc1U, 0x5aU, 0xecU, 0x8dU, 0x36U, 0x2cU, 0xfdU, 0x1fU,
  0xccU, 0xefU, 0x9dU, 0x20U, 0xfeU, 0x3cU, 0x0eU, 0x54U,
  0xfdU, 0x32U, 0x15U, 0x54U, 0x8dU, 0x20U, 0x3fU, 0x0dU
};
static const uint8_t VEC_XPN_IV[12] = {
  0x16U, 0x66U, 0x2eU, 0x3aU, 0x2eU, 0xeeU, 0x70U, 0xbeU,
  0x6eU, 0x81U, 0x8eU, 0x38U
};
static const uint8_t VEC_XPN_AAD[16] = {
  0x56U, 0xd1U, 0xdcU, 0x66U, 0xb2U, 0xaeU, 0x1cU, 0x5cU,
  0x97U, 0x2aU, 0xa1U, 0xc2U, 0x20U, 0x25U, 0xc7U, 0x4bU
};
static const uint8_t VEC_XPN_PT[16] = {
  0xf1U, 0x5eU, 0x9cU, 0xebU, 0x86U, 0xddU, 0x83U, 0x09U,
  0x76U, 0x7cU, 0x3fU, 0x67U, 0x5eU, 0xb5U, 0x50U, 0x3cU
};
static const uint8_t VEC_XPN_CT[16] = {
  0xd7U, 0xb0U, 0xa2U, 0x59U, 0x30U, 0xe7U, 0xfaU, 0xf7U,
  0x39U, 0x16U, 0xa1U, 0x0aU, 0xa4U, 0xa8U, 0x1fU, 0xe1U
};
static const uint8_t VEC_XPN_TAG[16] = {
  0xe4U, 0x79U, 0x71U, 0xb2U, 0xc8U, 0x3eU, 0xd2U, 0x8aU,
  0xd6U, 0x6fU, 0xb8U, 0x96U, 0x24U, 0x78U, 0xd0U, 0x1fU
};

static const uint8_t VEC_TLS13_KEY[32] = {
  0x7dU, 0x0eU, 0x78U, 0xafU, 0x4cU, 0x22U, 0x7dU, 0x3fU,
  0xb2U, 0xf0U, 0xe1U, 0xf3U, 0x68U, 0x67U, 0x3eU, 0x40U,
  0xa6U, 0x68U, 0x93U, 0x7cU, 0xb5U, 0xc3U, 0x12U, 0x8eU,
  0x23U, 0x76U, 0x00U, 0x4dU, 0x08U, 0x2bU, 0xd8U, 0x5dU
};
static const uint8_t VEC_TLS13_IV[12] = {
  0x81U, 0xcdU, 0x8fU, 0x52U, 0xc9U, 0x7eU, 0x29U, 0xf8U,
  0x4dU, 0x46U, 0x90U, 0xdeU
};
static const uint8_t VEC_TLS13_CONTENT[28] = {
  0x47U, 0x45U, 0x54U, 0x20U, 0x2fU, 0x76U, 0x65U, 0x72U,
  0x69U, 0x66U, 0x69U, 0x65U, 0x64U, 0x2dU, 0x63U, 0x39U,
  0x39U, 0x20U, 0x48U, 0x54U, 0x54U, 0x50U, 0x2fU, 0x31U,
  0x2eU, 0x31U, 0x0dU, 0x0aU
};
static const uint8_t VEC_TLS13_AAD[5] = {
  0x17U, 0x03U, 0x03U, 0x00U, 0x2dU
};
static const uint8_t VEC_TLS13_ENC[45] = {
  0x2dU, 0xbeU, 0x61U, 0xc9U, 0x3cU, 0x59U, 0xa2U, 0x07U,
  0x6fU, 0x70U, 0x6bU, 0x53U, 0x1cU, 0x04U, 0xdcU, 0x65U,
  0x95U, 0x47U, 0x6fU, 0xb5U, 0xd0U, 0x83U, 0x08U, 0x0eU,
  0xebU, 0x55U, 0x21U, 0x42U, 0xa9U, 0x38U, 0x1aU, 0x42U,
  0xa1U, 0x5fU, 0x40U, 0xa4U, 0xacU, 0x41U, 0x3fU, 0xffU,
  0x2dU, 0x2cU, 0x85U, 0x2aU, 0x8cU
};

static const uint8_t VEC_TLS13_ZERO_AAD[5] = {
  0x17U, 0x03U, 0x03U, 0x00U, 0x20U
};
static const uint8_t VEC_TLS13_ZERO_ENC[32] = {
  0x72U, 0x87U, 0x45U, 0xc7U, 0xcfU, 0xe8U, 0xe0U, 0x21U,
  0xf2U, 0x53U, 0x6fU, 0x2eU, 0x3cU, 0xacU, 0x7bU, 0x56U,
  0xbcU, 0x83U, 0x20U, 0x29U, 0xc6U, 0xc7U, 0xe5U, 0x54U,
  0x5dU, 0x67U, 0x52U, 0x8aU, 0x84U, 0xfcU, 0x74U, 0xe6U
};

int main(void) {
  uint8_t rk[240];
  uint8_t ct16[16];
  uint8_t rt16[16];
  uint8_t tag16[16];
  uint8_t bad_tag16[16];
  uint8_t zero32[32];
  uint8_t zero16[16];
  uint8_t h_blk[16];
  uint8_t ghash_out[16];
  uint8_t dummy1[1];
  uint8_t tls_aad[5];
  uint8_t tls_enc[64];
  uint8_t tls_dec[64];
  uint64_t gf_ab[2];
  uint64_t gf_ba[2];
  uint64_t gf_id[2];
  uint64_t seq_tx = 0ULL;
  uint64_t seq_rx = 0ULL;
  uint64_t seq_bad = 5ULL;
  uint64_t seq_max = 0xFFFFFFFFFFFFFFFFULL;
  uint32_t tls_enc_len = 0U;
  uint32_t tls_dec_len = 0U;
  uint8_t tls_ctype = 0U;
  uint32_t digest = 2166136261U;
  uint32_t i;
  int32_t rc;

  init_zero_bytes(rk, 240U);
  init_zero_bytes(ct16, 16U);
  init_zero_bytes(rt16, 16U);
  init_zero_bytes(tag16, 16U);
  init_zero_bytes(bad_tag16, 16U);
  init_zero_bytes(zero32, 32U);
  init_zero_bytes(zero16, 16U);
  init_zero_bytes(h_blk, 16U);
  init_zero_bytes(ghash_out, 16U);
  dummy1[0] = 0U;
  init_zero_bytes(tls_aad, 5U);
  init_zero_bytes(tls_enc, 64U);
  init_zero_bytes(tls_dec, 64U);
  gf_ab[0] = 0ULL; gf_ab[1] = 0ULL;
  gf_ba[0] = 0ULL; gf_ba[1] = 0ULL;
  gf_id[0] = 0ULL; gf_id[1] = 0ULL;

  /* 0. Pure scalar helpers verified by Rocq CertifiedEvaChecker */
  if (aes256_round_budget(14) != 60) {
    return 1;
  }
  if (gcm_sealed_len_bytes(16) != 32) {
    return 2;
  }
  if (tls13_encrypted_record_len(28, 0) != 45) {
    return 3;
  }

  /* 1. Layer 1: AES-256 table-free CT block encrypt/decrypt (FIPS 197 App C.3) */
  aes256_expand_key_ct(VEC_FIPS197_C3_KEY, rk);
  aes256_encrypt_ct(VEC_FIPS197_C3_PT, rk, ct16);
  if (ct_memeq(ct16, VEC_FIPS197_C3_CT, 16U) != 1U) {
    return 4;
  }
  aes256_decrypt_ct(ct16, rk, rt16);
  if (ct_memeq(rt16, VEC_FIPS197_C3_PT, 16U) != 1U) {
    return 5;
  }
  digest = fnv1a_bytes(digest, ct16, 16U);

  /* 2. Layer 2: GF(2^128) branchless CT (hi, lo) multiply algebraic checks */
  gf128_mul_ct(0x66e94bd4ef8a2c3bULL, 0x884cfa59ca342b2eULL,
               0x8000000000000000ULL, 0x0000000000000000ULL, gf_id);
  if (gf_id[0] != 0x66e94bd4ef8a2c3bULL) {
    return 6;
  }
  if (gf_id[1] != 0x884cfa59ca342b2eULL) {
    return 7;
  }
  gf128_mul_ct(0x66e94bd4ef8a2c3bULL, 0x884cfa59ca342b2eULL,
               0xb83b533708bf535dULL, 0x0aa6e52980d53b78ULL, gf_ab);
  gf128_mul_ct(0xb83b533708bf535dULL, 0x0aa6e52980d53b78ULL,
               0x66e94bd4ef8a2c3bULL, 0x884cfa59ca342b2eULL, gf_ba);
  if (gf_ab[0] != gf_ba[0]) {
    return 8;
  }
  if (gf_ab[1] != gf_ba[1]) {
    return 9;
  }
  store_be64(h_blk, gf_ab[0]);
  store_be64(h_blk + 8U, gf_ab[1]);
  digest = fnv1a_bytes(digest, h_blk, 16U);

  /* 3. Layer 2: GHASH over AAD + CT + bit-length block */
  aes256_expand_key_ct(VEC_XPN_KEY, rk);
  aes256_encrypt_ct(zero16, rk, h_blk);
  ghash_aad_ct(h_blk, VEC_XPN_AAD, 16U, VEC_XPN_CT, 16U, ghash_out);
  digest = fnv1a_bytes(digest, ghash_out, 16U);

  /* 4. Layer 3: AES-256-GCM seal/open + forged-tag rejection & PT zeroization */
  /* 4a. Empty AAD/PT zero-key vector (McGrew-Viega TC13) */
  gcm_seal_iv96(zero32, zero16, dummy1, 0U, dummy1, 0U, dummy1, tag16);
  if (ct_memeq(tag16, VEC_TC13_TAG, 16U) != 1U) {
    return 10;
  }
  digest = fnv1a_bytes(digest, tag16, 16U);

  /* 4b. ACVP CAVS XPN 16B AAD + 16B PT seal & open */
  gcm_seal_iv96(VEC_XPN_KEY, VEC_XPN_IV, VEC_XPN_AAD, 16U, VEC_XPN_PT, 16U, ct16, tag16);
  if (ct_memeq(ct16, VEC_XPN_CT, 16U) != 1U) {
    return 11;
  }
  if (ct_memeq(tag16, VEC_XPN_TAG, 16U) != 1U) {
    return 12;
  }
  rc = gcm_open_iv96(VEC_XPN_KEY, VEC_XPN_IV, VEC_XPN_AAD, 16U, ct16, 16U, tag16, rt16);
  if (rc != 0) {
    return 13;
  }
  if (ct_memeq(rt16, VEC_XPN_PT, 16U) != 1U) {
    return 14;
  }
  digest = fnv1a_bytes(digest, ct16, 16U);
  digest = fnv1a_bytes(digest, tag16, 16U);

  /* 4c. Forged tag rejection MUST return -1 and zeroize plaintext buffer */
  for (i = 0U; i < 16U; i = i + 1U) {
    bad_tag16[i] = tag16[i];
    rt16[i] = 0xAAU;
  }
  bad_tag16[15] = (uint8_t)(bad_tag16[15] ^ 1U);
  rc = gcm_open_iv96(VEC_XPN_KEY, VEC_XPN_IV, VEC_XPN_AAD, 16U, ct16, 16U, bad_tag16, rt16);
  if (rc != -1) {
    return 15;
  }
  if (check_all_zero(rt16, 16U) != 1U) {
    return 16;
  }

  /* 5. Layer 4: RFC 8446 TLS 1.3 0x1302 record protect/unprotect (Case Study #6 key/IV) */
  rc = tls13_record_protect(VEC_TLS13_KEY, VEC_TLS13_IV, &seq_tx,
                            VEC_TLS13_CONTENT, 28U, 0x17U, 0U,
                            tls_aad, tls_enc, &tls_enc_len);
  if (rc != 0) {
    return 17;
  }
  if (tls_enc_len != 45U) {
    return 18;
  }
  if (seq_tx != 1ULL) {
    return 19;
  }
  if (ct_memeq(tls_aad, VEC_TLS13_AAD, 5U) != 1U) {
    return 20;
  }
  if (ct_memeq(tls_enc, VEC_TLS13_ENC, 45U) != 1U) {
    return 21;
  }

  rc = tls13_record_unprotect(VEC_TLS13_KEY, VEC_TLS13_IV, &seq_rx,
                              tls_aad, tls_enc, tls_enc_len,
                              tls_dec, &tls_dec_len, &tls_ctype);
  if (rc != 0) {
    return 22;
  }
  if (seq_rx != 1ULL) {
    return 23;
  }
  if (tls_dec_len != 28U) {
    return 24;
  }
  if (tls_ctype != 0x17U) {
    return 25;
  }
  if (ct_memeq(tls_dec, VEC_TLS13_CONTENT, 28U) != 1U) {
    return 26;
  }
  digest = fnv1a_bytes(digest, tls_enc, 45U);

  /* 5b. RFC 8446 Section 5.4 negative test: reject all-zero inner plaintext */
  rc = tls13_record_unprotect(VEC_TLS13_KEY, VEC_TLS13_IV, &seq_bad,
                              VEC_TLS13_ZERO_AAD, VEC_TLS13_ZERO_ENC, 32U,
                              tls_dec, &tls_dec_len, &tls_ctype);
  if (rc != -1) {
    return 27;
  }
  if (seq_bad != 5ULL) {
    return 28;
  }

  /* 5c. RFC 8446 Section 5.3 negative test: reject UINT64_MAX sequence exhaustion */
  rc = tls13_record_protect(VEC_TLS13_KEY, VEC_TLS13_IV, &seq_max,
                            VEC_TLS13_CONTENT, 4U, 0x17U, 0U,
                            tls_aad, tls_enc, &tls_enc_len);
  if (rc != -1) {
    return 29;
  }
  if (seq_max != 0xFFFFFFFFFFFFFFFFULL) {
    return 30;
  }

  emit_hex32(digest);
  return 0;
}
