/* fc-certc Translation-Validation & 3-Architecture Certification Harness for AES-128.
 * Pointer/array C99 companion to c/aes128.c exercising full AES-128 Encrypt, Decrypt,
 * and branchless constant-time algebraic S-Box/InvSBox under Frama-C Eva + Rocq
 * CilClightBridge_core + CertifiedEvaChecker + CompCert 3.18 (x86_64, aarch64, riscv64).
 */
#include <stdint.h>

/*@ assigns \nothing; */
extern int putchar(int c);

static const uint8_t CERTC_AES_SBOX[256] = {
  0x63U, 0x7cU, 0x77U, 0x7bU, 0xf2U, 0x6bU, 0x6fU, 0xc5U, 0x30U, 0x01U, 0x67U, 0x2bU, 0xfeU, 0xd7U, 0xabU, 0x76U,
  0xcaU, 0x82U, 0xc9U, 0x7dU, 0xfaU, 0x59U, 0x47U, 0xf0U, 0xadU, 0xd4U, 0xa2U, 0xafU, 0x9cU, 0xa4U, 0x72U, 0xc0U,
  0xb7U, 0xfdU, 0x93U, 0x26U, 0x36U, 0x3fU, 0xf7U, 0xccU, 0x34U, 0xa5U, 0xe5U, 0xf1U, 0x71U, 0xd8U, 0x31U, 0x15U,
  0x04U, 0xc7U, 0x23U, 0xc3U, 0x18U, 0x96U, 0x05U, 0x9aU, 0x07U, 0x12U, 0x80U, 0xe2U, 0xebU, 0x27U, 0xb2U, 0x75U,
  0x09U, 0x83U, 0x2cU, 0x1aU, 0x1bU, 0x6eU, 0x5aU, 0xa0U, 0x52U, 0x3bU, 0xd6U, 0xb3U, 0x29U, 0xe3U, 0x2fU, 0x84U,
  0x53U, 0xd1U, 0x00U, 0xedU, 0x20U, 0xfcU, 0xb1U, 0x5bU, 0x6aU, 0xcbU, 0xbeU, 0x39U, 0x4aU, 0x4cU, 0x58U, 0xcfU,
  0xd0U, 0xefU, 0xaaU, 0xfbU, 0x43U, 0x4dU, 0x33U, 0x85U, 0x45U, 0xf9U, 0x02U, 0x7fU, 0x50U, 0x3cU, 0x9fU, 0xa8U,
  0x51U, 0xa3U, 0x40U, 0x8fU, 0x92U, 0x9dU, 0x38U, 0xf5U, 0xbcU, 0xb6U, 0xdaU, 0x21U, 0x10U, 0xffU, 0xf3U, 0xd2U,
  0xcdU, 0x0cU, 0x13U, 0xecU, 0x5fU, 0x97U, 0x44U, 0x17U, 0xc4U, 0xa7U, 0x7eU, 0x3dU, 0x64U, 0x5dU, 0x19U, 0x73U,
  0x60U, 0x81U, 0x4fU, 0xdcU, 0x22U, 0x2aU, 0x90U, 0x88U, 0x46U, 0xeeU, 0xb8U, 0x14U, 0xdeU, 0x5eU, 0x0bU, 0xdbU,
  0xe0U, 0x32U, 0x3aU, 0x0aU, 0x49U, 0x06U, 0x24U, 0x5cU, 0xc2U, 0xd3U, 0xacU, 0x62U, 0x91U, 0x95U, 0xe4U, 0x79U,
  0xe7U, 0xc8U, 0x37U, 0x6dU, 0x8dU, 0xd5U, 0x4eU, 0xa9U, 0x6cU, 0x56U, 0xf4U, 0xeaU, 0x65U, 0x7aU, 0xaeU, 0x08U,
  0xbaU, 0x78U, 0x25U, 0x2eU, 0x1cU, 0xa6U, 0xb4U, 0xc6U, 0xe8U, 0xddU, 0x74U, 0x1fU, 0x4bU, 0xbdU, 0x8bU, 0x8aU,
  0x70U, 0x3eU, 0xb5U, 0x66U, 0x48U, 0x03U, 0xf6U, 0x0eU, 0x61U, 0x35U, 0x57U, 0xb9U, 0x86U, 0xc1U, 0x1dU, 0x9eU,
  0xe1U, 0xf8U, 0x98U, 0x11U, 0x69U, 0xd9U, 0x8eU, 0x94U, 0x9bU, 0x1eU, 0x87U, 0xe9U, 0xceU, 0x55U, 0x28U, 0xdfU,
  0x8cU, 0xa1U, 0x89U, 0x0dU, 0xbfU, 0xe6U, 0x42U, 0x68U, 0x41U, 0x99U, 0x2dU, 0x0fU, 0xb0U, 0x54U, 0xbbU, 0x16U
};

static const uint8_t CERTC_AES_INV_SBOX[256] = {
  0x52U, 0x09U, 0x6aU, 0xd5U, 0x30U, 0x36U, 0xa5U, 0x38U, 0xbfU, 0x40U, 0xa3U, 0x9eU, 0x81U, 0xf3U, 0xd7U, 0xfbU,
  0x7cU, 0xe3U, 0x39U, 0x82U, 0x9bU, 0x2fU, 0xffU, 0x87U, 0x34U, 0x8eU, 0x43U, 0x44U, 0xc4U, 0xdeU, 0xe9U, 0xcbU,
  0x54U, 0x7bU, 0x94U, 0x32U, 0xa6U, 0xc2U, 0x23U, 0x3dU, 0xeeU, 0x4cU, 0x95U, 0x0bU, 0x42U, 0xfaU, 0xc3U, 0x4eU,
  0x08U, 0x2eU, 0xa1U, 0x66U, 0x28U, 0xd9U, 0x24U, 0xb2U, 0x76U, 0x5bU, 0xa2U, 0x49U, 0x6dU, 0x8bU, 0xd1U, 0x25U,
  0x72U, 0xf8U, 0xf6U, 0x64U, 0x86U, 0x68U, 0x98U, 0x16U, 0xd4U, 0xa4U, 0x5cU, 0xccU, 0x5dU, 0x65U, 0xb6U, 0x92U,
  0x6cU, 0x70U, 0x48U, 0x50U, 0xfdU, 0xedU, 0xb9U, 0xdaU, 0x5eU, 0x15U, 0x46U, 0x57U, 0xa7U, 0x8dU, 0x9dU, 0x84U,
  0x90U, 0xd8U, 0xabU, 0x00U, 0x8cU, 0xbcU, 0xd3U, 0x0aU, 0xf7U, 0xe4U, 0x58U, 0x05U, 0xb8U, 0xb3U, 0x45U, 0x06U,
  0xd0U, 0x2cU, 0x1eU, 0x8fU, 0xcaU, 0x3fU, 0x0fU, 0x02U, 0xc1U, 0xafU, 0xbdU, 0x03U, 0x01U, 0x13U, 0x8aU, 0x6bU,
  0x3aU, 0x91U, 0x11U, 0x41U, 0x4fU, 0x67U, 0xdcU, 0xeaU, 0x97U, 0xf2U, 0xcfU, 0xceU, 0xf0U, 0xb4U, 0xe6U, 0x73U,
  0x96U, 0xacU, 0x74U, 0x22U, 0xe7U, 0xadU, 0x35U, 0x85U, 0xe2U, 0xf9U, 0x37U, 0xe8U, 0x1cU, 0x75U, 0xdfU, 0x6eU,
  0x47U, 0xf1U, 0x1aU, 0x71U, 0x1dU, 0x29U, 0xc5U, 0x89U, 0x6fU, 0xb7U, 0x62U, 0x0eU, 0xaaU, 0x18U, 0xbeU, 0x1bU,
  0xfcU, 0x56U, 0x3eU, 0x4bU, 0xc6U, 0xd2U, 0x79U, 0x20U, 0x9aU, 0xdbU, 0xc0U, 0xfeU, 0x78U, 0xcdU, 0x5aU, 0xf4U,
  0x1fU, 0xddU, 0xa8U, 0x33U, 0x88U, 0x07U, 0xc7U, 0x31U, 0xb1U, 0x12U, 0x10U, 0x59U, 0x27U, 0x80U, 0xecU, 0x5fU,
  0x60U, 0x51U, 0x7fU, 0xa9U, 0x19U, 0xb5U, 0x4aU, 0x0dU, 0x2dU, 0xe5U, 0x7aU, 0x9fU, 0x93U, 0xc9U, 0x9cU, 0xefU,
  0xa0U, 0xe0U, 0x3bU, 0x4dU, 0xaeU, 0x2aU, 0xf5U, 0xb0U, 0xc8U, 0xebU, 0xbbU, 0x3cU, 0x83U, 0x53U, 0x99U, 0x61U,
  0x17U, 0x2bU, 0x04U, 0x7eU, 0xbaU, 0x77U, 0xd6U, 0x26U, 0xe1U, 0x69U, 0x14U, 0x63U, 0x55U, 0x21U, 0x0cU, 0x7dU
};

static const uint8_t CERTC_RCON[10] = {
  0x01U, 0x02U, 0x04U, 0x08U, 0x10U, 0x20U, 0x40U, 0x80U, 0x1bU, 0x36U
};

/* Pure scalar helper verified by Rocq CertifiedEvaChecker post-fixpoint check */
int32_t aes128_round_budget(int32_t rounds) {
  int32_t subkeys = rounds + 1;
  int32_t words = subkeys * 4;
  return words;
}

static uint8_t xtime_u8(uint8_t x) {
  uint32_t v = (uint32_t)x;
  uint32_t hi = (v >> 7U) & 1U;
  uint32_t mask = (0U - hi) & 0x1BU;
  return (uint8_t)(((v << 1U) & 0xFFU) ^ mask);
}

static uint8_t gf_mul_ct_u8(uint8_t a, uint8_t b) {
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

static uint8_t gf_inv_ct_u8(uint8_t x) {
  uint8_t x2 = gf_mul_ct_u8(x, x);
  uint8_t x3 = gf_mul_ct_u8(x2, x);
  uint8_t x6 = gf_mul_ct_u8(x3, x3);
  uint8_t x12 = gf_mul_ct_u8(x6, x6);
  uint8_t x14 = gf_mul_ct_u8(x12, x2);
  uint8_t x15 = gf_mul_ct_u8(x14, x);
  uint8_t x30 = gf_mul_ct_u8(x15, x15);
  uint8_t x60 = gf_mul_ct_u8(x30, x30);
  uint8_t x120 = gf_mul_ct_u8(x60, x60);
  uint8_t x240 = gf_mul_ct_u8(x120, x120);
  return gf_mul_ct_u8(x240, x14);
}

static uint8_t sbox_ct_u8(uint8_t x) {
  uint32_t y = (uint32_t)gf_inv_ct_u8(x);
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
  return gf_inv_ct_u8(pre);
}

static void aes_expand_key(const uint8_t key[16], uint8_t rk[176]) {
  int32_t i;
  int32_t r;
  for (i = 0; i < 176; i = i + 1) {
    rk[i] = 0U;
  }
  for (i = 0; i < 16; i = i + 1) {
    rk[i] = key[i];
  }
  for (r = 0; r < 10; r = r + 1) {
    int32_t prev = r * 16;
    int32_t cur = (r + 1) * 16;
    uint8_t t0 = (uint8_t)(CERTC_AES_SBOX[rk[prev + 13]] ^ CERTC_RCON[r]);
    uint8_t t1 = CERTC_AES_SBOX[rk[prev + 14]];
    uint8_t t2 = CERTC_AES_SBOX[rk[prev + 15]];
    uint8_t t3 = CERTC_AES_SBOX[rk[prev + 12]];
    rk[cur + 0] = (uint8_t)(rk[prev + 0] ^ t0);
    rk[cur + 1] = (uint8_t)(rk[prev + 1] ^ t1);
    rk[cur + 2] = (uint8_t)(rk[prev + 2] ^ t2);
    rk[cur + 3] = (uint8_t)(rk[prev + 3] ^ t3);
    for (i = 4; i < 16; i = i + 1) {
      rk[cur + i] = (uint8_t)(rk[prev + i] ^ rk[cur + i - 4]);
    }
  }
}

static void aes_add_rk(uint8_t st[16], const uint8_t rk[176], int32_t off) {
  int32_t i;
  for (i = 0; i < 16; i = i + 1) {
    st[i] = (uint8_t)(st[i] ^ rk[off + i]);
  }
}

static void aes_shift_rows_arr(uint8_t st[16]) {
  uint8_t t[16];
  int32_t i;
  t[0] = st[0];  t[1] = st[5];  t[2] = st[10]; t[3] = st[15];
  t[4] = st[4];  t[5] = st[9];  t[6] = st[14]; t[7] = st[3];
  t[8] = st[8];  t[9] = st[13]; t[10] = st[2]; t[11] = st[7];
  t[12] = st[12]; t[13] = st[1]; t[14] = st[6]; t[15] = st[11];
  for (i = 0; i < 16; i = i + 1) {
    st[i] = t[i];
  }
}

static void aes_inv_shift_rows_arr(uint8_t st[16]) {
  uint8_t t[16];
  int32_t i;
  t[0] = st[0];  t[1] = st[13]; t[2] = st[10]; t[3] = st[7];
  t[4] = st[4];  t[5] = st[1];  t[6] = st[14]; t[7] = st[11];
  t[8] = st[8];  t[9] = st[5];  t[10] = st[2]; t[11] = st[15];
  t[12] = st[12]; t[13] = st[9]; t[14] = st[6]; t[15] = st[3];
  for (i = 0; i < 16; i = i + 1) {
    st[i] = t[i];
  }
}

static void aes_mix_cols_arr(uint8_t st[16]) {
  int32_t c;
  for (c = 0; c < 4; c = c + 1) {
    int32_t o = c * 4;
    uint8_t b0 = st[o + 0];
    uint8_t b1 = st[o + 1];
    uint8_t b2 = st[o + 2];
    uint8_t b3 = st[o + 3];
    uint8_t x0 = xtime_u8(b0);
    uint8_t x1 = xtime_u8(b1);
    uint8_t x2 = xtime_u8(b2);
    uint8_t x3 = xtime_u8(b3);
    st[o + 0] = (uint8_t)(x0 ^ x1 ^ b1 ^ b2 ^ b3);
    st[o + 1] = (uint8_t)(b0 ^ x1 ^ x2 ^ b2 ^ b3);
    st[o + 2] = (uint8_t)(b0 ^ b1 ^ x2 ^ x3 ^ b3);
    st[o + 3] = (uint8_t)(x0 ^ b0 ^ b1 ^ b2 ^ x3);
  }
}

static void aes_inv_mix_cols_arr(uint8_t st[16]) {
  int32_t c;
  for (c = 0; c < 4; c = c + 1) {
    int32_t o = c * 4;
    uint8_t b0 = st[o + 0];
    uint8_t b1 = st[o + 1];
    uint8_t b2 = st[o + 2];
    uint8_t b3 = st[o + 3];
    uint8_t b0_2 = xtime_u8(b0); uint8_t b0_4 = xtime_u8(b0_2); uint8_t b0_8 = xtime_u8(b0_4);
    uint8_t b1_2 = xtime_u8(b1); uint8_t b1_4 = xtime_u8(b1_2); uint8_t b1_8 = xtime_u8(b1_4);
    uint8_t b2_2 = xtime_u8(b2); uint8_t b2_4 = xtime_u8(b2_2); uint8_t b2_8 = xtime_u8(b2_4);
    uint8_t b3_2 = xtime_u8(b3); uint8_t b3_4 = xtime_u8(b3_2); uint8_t b3_8 = xtime_u8(b3_4);
    st[o + 0] = (uint8_t)((b0_8 ^ b0_4 ^ b0_2) ^ (b1_8 ^ b1_2 ^ b1) ^ (b2_8 ^ b2_4 ^ b2) ^ (b3_8 ^ b3));
    st[o + 1] = (uint8_t)((b0_8 ^ b0) ^ (b1_8 ^ b1_4 ^ b1_2) ^ (b2_8 ^ b2_2 ^ b2) ^ (b3_8 ^ b3_4 ^ b3));
    st[o + 2] = (uint8_t)((b0_8 ^ b0_4 ^ b0) ^ (b1_8 ^ b1) ^ (b2_8 ^ b2_4 ^ b2_2) ^ (b3_8 ^ b3_2 ^ b3));
    st[o + 3] = (uint8_t)((b0_8 ^ b0_2 ^ b0) ^ (b1_8 ^ b1_4 ^ b1) ^ (b2_8 ^ b2) ^ (b3_8 ^ b3_4 ^ b3_2));
  }
}

static void aes128_enc_arr(const uint8_t pt[16], const uint8_t key[16], uint8_t out[16]) {
  uint8_t rk[176];
  int32_t i;
  int32_t r;
  aes_expand_key(key, rk);
  for (i = 0; i < 16; i = i + 1) {
    out[i] = pt[i];
  }
  aes_add_rk(out, rk, 0);
  for (r = 1; r <= 9; r = r + 1) {
    for (i = 0; i < 16; i = i + 1) {
      out[i] = CERTC_AES_SBOX[out[i]];
    }
    aes_shift_rows_arr(out);
    aes_mix_cols_arr(out);
    aes_add_rk(out, rk, r * 16);
  }
  for (i = 0; i < 16; i = i + 1) {
    out[i] = CERTC_AES_SBOX[out[i]];
  }
  aes_shift_rows_arr(out);
  aes_add_rk(out, rk, 160);
}

static void aes128_dec_arr(const uint8_t ct[16], const uint8_t key[16], uint8_t out[16]) {
  uint8_t rk[176];
  int32_t i;
  int32_t r;
  aes_expand_key(key, rk);
  for (i = 0; i < 16; i = i + 1) {
    out[i] = ct[i];
  }
  aes_add_rk(out, rk, 160);
  for (r = 9; r >= 1; r = r - 1) {
    aes_inv_shift_rows_arr(out);
    for (i = 0; i < 16; i = i + 1) {
      out[i] = CERTC_AES_INV_SBOX[out[i]];
    }
    aes_add_rk(out, rk, r * 16);
    aes_inv_mix_cols_arr(out);
  }
  aes_inv_shift_rows_arr(out);
  for (i = 0; i < 16; i = i + 1) {
    out[i] = CERTC_AES_INV_SBOX[out[i]];
  }
  aes_add_rk(out, rk, 0);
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

static const uint8_t fips_b_pt[16] = {
  0x32U, 0x43U, 0xf6U, 0xa8U, 0x88U, 0x5aU, 0x30U, 0x8dU,
  0x31U, 0x31U, 0x98U, 0xa2U, 0xe0U, 0x37U, 0x07U, 0x34U
};
static const uint8_t fips_b_key[16] = {
  0x2bU, 0x7eU, 0x15U, 0x16U, 0x28U, 0xaeU, 0xd2U, 0xa6U,
  0xabU, 0xf7U, 0x15U, 0x88U, 0x09U, 0xcfU, 0x4fU, 0x3cU
};
static const uint8_t fips_b_ct[16] = {
  0x39U, 0x25U, 0x84U, 0x1dU, 0x02U, 0xdcU, 0x09U, 0xfbU,
  0xdcU, 0x11U, 0x85U, 0x97U, 0x19U, 0x6aU, 0x0bU, 0x32U
};
static const uint8_t fips_c1_pt[16] = {
  0x00U, 0x11U, 0x22U, 0x33U, 0x44U, 0x55U, 0x66U, 0x77U,
  0x88U, 0x99U, 0xaaU, 0xbbU, 0xccU, 0xddU, 0xeeU, 0xffU
};
static const uint8_t fips_c1_key[16] = {
  0x00U, 0x01U, 0x02U, 0x03U, 0x04U, 0x05U, 0x06U, 0x07U,
  0x08U, 0x09U, 0x0aU, 0x0bU, 0x0cU, 0x0dU, 0x0eU, 0x0fU
};
static const uint8_t fips_c1_ct[16] = {
  0x69U, 0xc4U, 0xe0U, 0xd8U, 0x6aU, 0x7bU, 0x04U, 0x30U,
  0xd8U, 0xcdU, 0xb7U, 0x80U, 0x70U, 0xb4U, 0xc5U, 0x5aU
};

int main(void) {
  uint8_t ct[16];
  uint8_t rt[16];
  uint32_t digest = 2166136261U;
  int32_t i;
  int32_t budget = aes128_round_budget(10);
  if (budget != 44) {
    return 1;
  }

  aes128_enc_arr(fips_b_pt, fips_b_key, ct);
  aes128_dec_arr(ct, fips_b_key, rt);
  for (i = 0; i < 16; i = i + 1) {
    if (ct[i] != fips_b_ct[i]) {
      return 2;
    }
    if (rt[i] != fips_b_pt[i]) {
      return 2;
    }
    digest = (digest ^ (uint32_t)ct[i]) * 16777619U;
  }

  aes128_enc_arr(fips_c1_pt, fips_c1_key, ct);
  aes128_dec_arr(ct, fips_c1_key, rt);
  for (i = 0; i < 16; i = i + 1) {
    if (ct[i] != fips_c1_ct[i]) {
      return 3;
    }
    if (rt[i] != fips_c1_pt[i]) {
      return 3;
    }
    digest = (digest ^ (uint32_t)ct[i]) * 16777619U;
  }

  /* Spot-check constant-time algebraic S-Box and InvSBox against table */
  for (i = 0; i < 16; i = i + 1) {
    uint8_t x = (uint8_t)(i * 17);
    uint8_t sc = sbox_ct_u8(x);
    uint8_t ic = inv_sbox_ct_u8(sc);
    if (sc != CERTC_AES_SBOX[x]) {
      return 4;
    }
    if (ic != x) {
      return 4;
    }
    digest = (digest ^ (uint32_t)sc) * 16777619U;
  }

  emit_hex32(digest);
  return 0;
}
