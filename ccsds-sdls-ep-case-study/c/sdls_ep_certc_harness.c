/* fc-certc Translation-Validation & 3-Architecture Certification Harness for
 * Case Study #9: CCSDS 355.0-B-2 Space Data Link Security (SDLS) +
 * CCSDS 355.1-B-1 Extended Procedures (SDLS-EP) over AES-256-GCM (SP 800-38D)
 * and CCSDS 132.0-B-3 / 232.0-B-4 TM/TC Transfer Frames.
 *
 * Standalone single-TU ISO C99 certification harness (distinct from the
 * multi-TU production library in c/sdls_{sa,frame,ep,link}.c):
 *   - ZERO struct-by-value passing or returning (pointer/array parameters only),
 *   - ZERO 2D struct arrays (flattened 1D byte buffers for CertifiedEvaLower),
 *   - ZERO short-circuit && / || inside if statements,
 *   - ZERO __uint128_t, ZERO dynamic allocation, ZERO pointer-aliasing casts,
 *   - Explicitly zero-initialized local scratch buffers for clean Eva (--slevel 256),
 *   - Mirrors Locked Spec Delta (F-01..F-04, F-08, F-10, F-13) security invariants,
 *   - Rocq CilClightBridge_core + CertifiedEvaChecker + CompCert 3.18 parity
 *     across x86_64-linux, aarch64-linux, and riscv64-linux.
 *
 * Emits: CERTC_DIGEST=<8-hex>
 */
#include <stdint.h>

/*@ assigns \nothing; */
extern int putchar(int c);

/* Pure scalar helpers verified by Rocq CertifiedEvaChecker post-fixpoint check */
int32_t sdls_tc_protected_len_bytes(int32_t pt_len, int32_t tag_len) {
  int32_t hdrs = 5 + 6;
  int32_t body = hdrs + pt_len;
  int32_t total = body + tag_len;
  return total;
}

int32_t sdls_tm_payload_len_bytes(int32_t sec_hdr_len, int32_t tag_len) {
  int32_t overhead = 6 + sec_hdr_len + 6 + tag_len + 2;
  int32_t payload = 223 - overhead;
  return payload;
}

int32_t sdls_otar_pdu_data_bytes(int32_t key_count) {
  int32_t key_blocks = key_count * 34;
  int32_t total = 2 + 12 + key_blocks + 16;
  return total;
}

/* Protocol constants (synced with sdls_ep_types.h & Locked Spec Delta) */
#define CERTC_MAX_SAS            16U
#define CERTC_MAX_KEYS           32U
#define CERTC_MASTER_KEYS        4U

#define CERTC_DIR_TC             0U
#define CERTC_DIR_TM             2U

#define CERTC_SVC_CLEAR          0U
#define CERTC_SVC_AEAD           3U

#define CERTC_SA_NONE            0U
#define CERTC_SA_UNKEYED         1U
#define CERTC_SA_KEYED           2U
#define CERTC_SA_OPERATIONAL     3U
#define CERTC_SA_EXPIRED         4U

#define CERTC_KEY_PREACTIVE      0U
#define CERTC_KEY_ACTIVE         1U
#define CERTC_KEY_DEACTIVATED    2U
#define CERTC_KEY_DESTROYED      3U
#define CERTC_KEY_EMPTY          5U

#define CERTC_KEY_MASTER         0U
#define CERTC_KEY_SESSION        1U

#define CERTC_ERR_INVALID_ARG    (-1)
#define CERTC_ERR_LEN_MISMATCH   (-4)
#define CERTC_ERR_UNDERFLOW      (-5)
#define CERTC_ERR_BAD_FECF       (-8)
#define CERTC_ERR_SA_NOT_FOUND   (-10)
#define CERTC_ERR_SA_STATE       (-11)
#define CERTC_ERR_GVCID_MISMATCH (-12)
#define CERTC_ERR_DUP_GVCID      (-13)
#define CERTC_ERR_KEY_NOT_FOUND  (-14)
#define CERTC_ERR_KEY_STATE      (-15)
#define CERTC_ERR_KEY_TYPE       (-16)
#define CERTC_ERR_AUTH_FAILED    (-17)
#define CERTC_ERR_REPLAY         (-18)
#define CERTC_ERR_ARSN_EXHAUSTED (-22)
#define CERTC_ERR_KEYV_EXHAUSTED (-23)
#define CERTC_ERR_DUPLICATE_IV   (-24)

/* Reserved domain-separated 8-byte KeyVerification IV prefix (F-01 / F-02) */
static const uint8_t CERTC_KEYV_IV_PREFIX[8] = {
  0xFFU, 0xFEU, 0x00U, 0x00U, 0x00U, 0x00U, 0x00U, 0x00U
};

/* FIPS 197 AES-256 round constants */
static const uint8_t CERTC_AES256_RCON7[7] = {
  0x01U, 0x02U, 0x04U, 0x08U, 0x10U, 0x20U, 0x40U
};

/* CCSDS 355.0-B-2 TM Primary Header AAD Bitmask (masks OCF bit 0 & MCFC byte 2) */
static const uint8_t CERTC_TM_ABM[6] = {
  0xFFU, 0xFEU, 0x00U, 0xFFU, 0xFFU, 0xFFU
};

/* Manifest vector tc_01_aead_roundtrip */
static const uint8_t VEC_TC_KEY[32] = {
  0x10U, 0x11U, 0x12U, 0x13U, 0x14U, 0x15U, 0x16U, 0x17U,
  0x18U, 0x19U, 0x1aU, 0x1bU, 0x1cU, 0x1dU, 0x1eU, 0x1fU,
  0x20U, 0x21U, 0x22U, 0x23U, 0x24U, 0x25U, 0x26U, 0x27U,
  0x28U, 0x29U, 0x2aU, 0x2bU, 0x2cU, 0x2dU, 0x2eU, 0x2fU
};

static const uint8_t VEC_TC_IV_PREFIX[8] = {
  0x01U, 0x02U, 0x03U, 0x04U, 0x05U, 0x06U, 0x07U, 0x08U
};

static const uint8_t VEC_TC_IV_PREFIX_ALT[8] = {
  0x11U, 0x12U, 0x13U, 0x14U, 0x15U, 0x16U, 0x17U, 0x18U
};

static const uint8_t VEC_TC_PLAIN[21] = {
  0x00U, 0x03U, 0x04U, 0x14U, 0x01U, 0xcaU, 0xfeU, 0xbaU,
  0xbeU, 0x01U, 0x02U, 0x03U, 0x04U, 0x05U, 0x06U, 0x07U,
  0x08U, 0x09U, 0x0aU, 0x0bU, 0x0cU
};

static const uint8_t VEC_TC_PROTECTED[43] = {
  0x00U, 0x03U, 0x04U, 0x2aU, 0x01U, 0x00U, 0x01U, 0x00U,
  0x00U, 0x00U, 0x01U, 0x3dU, 0xe4U, 0x4cU, 0x0fU, 0xc0U,
  0x69U, 0x98U, 0x0eU, 0x00U, 0xcbU, 0x50U, 0x49U, 0xe0U,
  0xcaU, 0x2bU, 0x35U, 0xb3U, 0x4dU, 0xcfU, 0x4dU, 0x26U,
  0xb7U, 0xe8U, 0x6bU, 0x78U, 0x4aU, 0x34U, 0x82U, 0x5aU,
  0x77U, 0x5fU, 0xc8U
};

/* Manifest vector tm_01_aead_223b_fecf key, prefix, primary header */
static const uint8_t VEC_TM_KEY[32] = {
  0xa0U, 0xa1U, 0xa2U, 0xa3U, 0xa4U, 0xa5U, 0xa6U, 0xa7U,
  0xa8U, 0xa9U, 0xaaU, 0xabU, 0xacU, 0xadU, 0xaeU, 0xafU,
  0xb0U, 0xb1U, 0xb2U, 0xb3U, 0xb4U, 0xb5U, 0xb6U, 0xb7U,
  0xb8U, 0xb9U, 0xbaU, 0xbbU, 0xbcU, 0xbdU, 0xbeU, 0xbfU
};

static const uint8_t VEC_TM_IV_PREFIX[8] = {
  0xa1U, 0xb2U, 0xc3U, 0xd4U, 0xe5U, 0xf6U, 0x07U, 0x08U
};

static const uint8_t VEC_TM_IV_PREFIX_ALT[8] = {
  0xb1U, 0xc2U, 0xd3U, 0xe4U, 0xf5U, 0x06U, 0x17U, 0x28U
};

static const uint8_t VEC_TM_PRI_HDR[6] = {
  0x00U, 0x32U, 0x0aU, 0x01U, 0x18U, 0x00U
};

/* Master Key 0 and OTAR IV */
static const uint8_t VEC_MASTER_KEY[32] = {
  0x00U, 0x01U, 0x02U, 0x03U, 0x04U, 0x05U, 0x06U, 0x07U,
  0x08U, 0x09U, 0x0aU, 0x0bU, 0x0cU, 0x0dU, 0x0eU, 0x0fU,
  0x00U, 0x01U, 0x02U, 0x03U, 0x04U, 0x05U, 0x06U, 0x07U,
  0x08U, 0x09U, 0x0aU, 0x0bU, 0x0cU, 0x0dU, 0x0eU, 0x0fU
};

static const uint8_t VEC_OTAR_IV[12] = {
  0x34U, 0x48U, 0x92U, 0xbbU, 0xc5U, 0x4fU, 0x53U, 0x95U,
  0x29U, 0x7dU, 0x4cU, 0x37U
};

static const uint8_t VEC_KEYV_CHALLENGE[16] = {
  0x41U, 0x42U, 0x43U, 0x44U, 0x45U, 0x46U, 0x47U, 0x48U,
  0x49U, 0x4aU, 0x4bU, 0x4cU, 0x4dU, 0x4eU, 0x4fU, 0x50U
};

/* NIST SP 800-38D TC13 empty-tag check */
static const uint8_t VEC_TC13_TAG[16] = {
  0x53U, 0x0fU, 0x8aU, 0xfbU, 0xc7U, 0x45U, 0x36U, 0xb9U,
  0xa9U, 0x63U, 0xb4U, 0xf1U, 0xc4U, 0xcbU, 0x73U, 0x8bU
};

static const uint8_t VEC_CRC_CHECK[9] = {
  0x31U, 0x32U, 0x33U, 0x34U, 0x35U, 0x36U, 0x37U, 0x38U, 0x39U
};

/* Flat pointer-free, 1D-array SDLS context (no 2D arrays -> CertifiedEvaLower clean) */
typedef struct {
  uint8_t  sa_state[CERTC_MAX_SAS];
  uint8_t  sa_svc[CERTC_MAX_SAS];
  uint32_t sa_ekid[CERTC_MAX_SAS];
  uint8_t  sa_dir[CERTC_MAX_SAS];
  uint16_t sa_scid[CERTC_MAX_SAS];
  uint8_t  sa_vcid[CERTC_MAX_SAS];
  uint8_t  sa_iv_prefix[CERTC_MAX_SAS * 8U];
  uint32_t sa_arsn[CERTC_MAX_SAS];
  uint16_t sa_arsnw[CERTC_MAX_SAS];
  uint8_t  key_state[CERTC_MAX_KEYS];
  uint8_t  key_type[CERTC_MAX_KEYS];
  uint8_t  key_val[CERTC_MAX_KEYS * 32U];
  uint32_t verify_ctr;
} certc_sdls_ctx_t;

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
 * Layer 1: Table-Free Constant-Time AES-256-GCM (SP 800-38D) + CRC-16-CCITT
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

static void gf128_mul_ct(uint64_t x_hi, uint64_t x_lo,
                         uint64_t y_hi, uint64_t y_lo,
                         uint64_t out_hilo[2]) {
  uint64_t z_hi = 0ULL;
  uint64_t z_lo = 0ULL;
  uint64_t v_hi = y_hi;
  uint64_t v_lo = y_lo;
  uint32_t i;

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

  gf128_mul_ct(acc[0] ^ aad_bits, acc[1] ^ ct_bits, h_hi, h_lo, prod);
  store_be64(out, prod[0]);
  store_be64(out + 8U, prod[1]);
}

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

static uint16_t crc16_ccitt(const uint8_t *data, uint32_t len) {
  uint32_t crc = 0xFFFFU;
  uint32_t i;
  uint32_t b;
  for (i = 0U; i < len; i = i + 1U) {
    crc = crc ^ (((uint32_t)data[i]) << 8U);
    for (b = 0U; b < 8U; b = b + 1U) {
      if ((crc & 0x8000U) != 0U) {
        crc = ((crc << 1U) ^ 0x1021U) & 0xFFFFU;
      } else {
        crc = (crc << 1U) & 0xFFFFU;
      }
    }
  }
  return (uint16_t)(crc & 0xFFFFU);
}

/* =========================================================================
 * Layer 2: SDLS Context, Anti-Replay, SA/Key Lifecycle, OTAR, KeyV, TC/TM
 * ========================================================================= */

static void certc_ctx_init(certc_sdls_ctx_t *ctx) {
  uint32_t i;
  for (i = 0U; i < CERTC_MAX_SAS; i = i + 1U) {
    ctx->sa_state[i] = CERTC_SA_NONE;
    ctx->sa_svc[i] = CERTC_SVC_CLEAR;
    ctx->sa_ekid[i] = 0U;
    ctx->sa_dir[i] = CERTC_DIR_TC;
    ctx->sa_scid[i] = 0U;
    ctx->sa_vcid[i] = 0U;
    ctx->sa_arsn[i] = 0U;
    ctx->sa_arsnw[i] = 0U;
  }
  for (i = 0U; i < (CERTC_MAX_SAS * 8U); i = i + 1U) {
    ctx->sa_iv_prefix[i] = 0U;
  }
  for (i = 0U; i < CERTC_MAX_KEYS; i = i + 1U) {
    ctx->key_state[i] = CERTC_KEY_EMPTY;
    if (i < CERTC_MASTER_KEYS) {
      ctx->key_type[i] = CERTC_KEY_MASTER;
    } else {
      ctx->key_type[i] = CERTC_KEY_SESSION;
    }
  }
  for (i = 0U; i < (CERTC_MAX_KEYS * 32U); i = i + 1U) {
    ctx->key_val[i] = 0U;
  }
  ctx->verify_ctr = 0U;
}

static void certc_build_nonce(const uint8_t iv_prefix[8], uint32_t arsn, uint8_t nonce[12]) {
  uint32_t i;
  for (i = 0U; i < 8U; i = i + 1U) {
    nonce[i] = iv_prefix[i];
  }
  nonce[8] = (uint8_t)((arsn >> 24U) & 0xFFU);
  nonce[9] = (uint8_t)((arsn >> 16U) & 0xFFU);
  nonce[10] = (uint8_t)((arsn >> 8U) & 0xFFU);
  nonce[11] = (uint8_t)(arsn & 0xFFU);
}

/* Wrap-safe mod-2^32 RX anti-replay check */
static int32_t certc_arsn_check(uint32_t last_arsn, uint32_t rx_arsn, uint16_t arsnw) {
  uint32_t delta;
  if (arsnw == 0U) {
    return 0;
  }
  delta = (uint32_t)(rx_arsn - last_arsn);
  if (delta == 0U) {
    return CERTC_ERR_REPLAY;
  }
  if (delta > (uint32_t)arsnw) {
    return CERTC_ERR_REPLAY;
  }
  return 0;
}

/* F-01 / F-02: Reserved KeyVerification prefix check (fffe000000000000) */
static uint32_t certc_iv_prefix_is_reserved(const uint8_t iv_prefix[8]) {
  uint32_t diff = 0U;
  uint32_t i;
  for (i = 0U; i < 8U; i = i + 1U) {
    diff = diff | (uint32_t)(iv_prefix[i] ^ CERTC_KEYV_IV_PREFIX[i]);
  }
  return (uint32_t)(diff - 1U) >> 31U;
}

/* F-03 / F-04: True iff kid is referenced by any SA_KEYED or SA_OPERATIONAL non-CLEAR SA */
static uint32_t certc_key_in_use(const certc_sdls_ctx_t *ctx, uint32_t kid) {
  uint32_t s;
  for (s = 0U; s < CERTC_MAX_SAS; s = s + 1U) {
    uint8_t st = ctx->sa_state[s];
    uint32_t active_sa = 0U;
    if (st == CERTC_SA_KEYED) {
      active_sa = 1U;
    }
    if (st == CERTC_SA_OPERATIONAL) {
      active_sa = 1U;
    }
    if (active_sa != 0U) {
      if (ctx->sa_svc[s] != CERTC_SVC_CLEAR) {
        if (ctx->sa_ekid[s] == kid) {
          return 1U;
        }
      }
    }
  }
  return 0U;
}

/* F-02: True iff another SA_KEYED/SA_OPERATIONAL non-CLEAR SA shares (ekid, iv_prefix) */
static uint32_t certc_iv_prefix_collides(const certc_sdls_ctx_t *ctx, uint32_t skip_spi,
                                         uint32_t ekid, const uint8_t iv_prefix[8]) {
  uint32_t s;
  for (s = 0U; s < CERTC_MAX_SAS; s = s + 1U) {
    if (s != skip_spi) {
      uint8_t st = ctx->sa_state[s];
      uint32_t active_sa = 0U;
      if (st == CERTC_SA_KEYED) {
        active_sa = 1U;
      }
      if (st == CERTC_SA_OPERATIONAL) {
        active_sa = 1U;
      }
      if (active_sa != 0U) {
        if (ctx->sa_svc[s] != CERTC_SVC_CLEAR) {
          if (ctx->sa_ekid[s] == ekid) {
            uint32_t base = s * 8U;
            uint32_t diff = 0U;
            diff = diff | (uint32_t)(ctx->sa_iv_prefix[base + 0U] ^ iv_prefix[0]);
            diff = diff | (uint32_t)(ctx->sa_iv_prefix[base + 1U] ^ iv_prefix[1]);
            diff = diff | (uint32_t)(ctx->sa_iv_prefix[base + 2U] ^ iv_prefix[2]);
            diff = diff | (uint32_t)(ctx->sa_iv_prefix[base + 3U] ^ iv_prefix[3]);
            diff = diff | (uint32_t)(ctx->sa_iv_prefix[base + 4U] ^ iv_prefix[4]);
            diff = diff | (uint32_t)(ctx->sa_iv_prefix[base + 5U] ^ iv_prefix[5]);
            diff = diff | (uint32_t)(ctx->sa_iv_prefix[base + 6U] ^ iv_prefix[6]);
            diff = diff | (uint32_t)(ctx->sa_iv_prefix[base + 7U] ^ iv_prefix[7]);
            if (diff == 0U) {
              return 1U;
            }
          }
        }
      }
    }
  }
  return 0U;
}

/* F-02 / F-04 / F-08: SA_Rekey with reserved-prefix & (ekid, iv_prefix) uniqueness */
static int32_t certc_sa_rekey(certc_sdls_ctx_t *ctx, uint32_t spi,
                              uint32_t ekid, const uint8_t iv_prefix[8],
                              uint32_t init_arsn) {
  uint32_t base;

  if (spi >= CERTC_MAX_SAS) {
    return CERTC_ERR_SA_NOT_FOUND;
  }
  if (ctx->sa_state[spi] != CERTC_SA_UNKEYED) {
    return CERTC_ERR_SA_STATE;
  }
  base = spi * 8U;
  if (ctx->sa_svc[spi] == CERTC_SVC_CLEAR) {
    ctx->sa_ekid[spi] = 0U;
    ctx->sa_iv_prefix[base + 0U] = 0U;
    ctx->sa_iv_prefix[base + 1U] = 0U;
    ctx->sa_iv_prefix[base + 2U] = 0U;
    ctx->sa_iv_prefix[base + 3U] = 0U;
    ctx->sa_iv_prefix[base + 4U] = 0U;
    ctx->sa_iv_prefix[base + 5U] = 0U;
    ctx->sa_iv_prefix[base + 6U] = 0U;
    ctx->sa_iv_prefix[base + 7U] = 0U;
    ctx->sa_arsn[spi] = init_arsn;
    ctx->sa_state[spi] = CERTC_SA_KEYED;
    return 0;
  }
  if (ekid >= CERTC_MAX_KEYS) {
    return CERTC_ERR_KEY_NOT_FOUND;
  }
  if (ctx->key_type[ekid] != CERTC_KEY_SESSION) {
    return CERTC_ERR_KEY_TYPE;
  }
  if (ctx->key_state[ekid] != CERTC_KEY_PREACTIVE) {
    if (ctx->key_state[ekid] != CERTC_KEY_ACTIVE) {
      return CERTC_ERR_KEY_STATE;
    }
  }
  if (certc_iv_prefix_is_reserved(iv_prefix) != 0U) {
    return CERTC_ERR_DUPLICATE_IV;
  }
  if (certc_iv_prefix_collides(ctx, spi, ekid, iv_prefix) != 0U) {
    return CERTC_ERR_DUPLICATE_IV;
  }
  ctx->sa_ekid[spi] = ekid;
  ctx->sa_iv_prefix[base + 0U] = iv_prefix[0];
  ctx->sa_iv_prefix[base + 1U] = iv_prefix[1];
  ctx->sa_iv_prefix[base + 2U] = iv_prefix[2];
  ctx->sa_iv_prefix[base + 3U] = iv_prefix[3];
  ctx->sa_iv_prefix[base + 4U] = iv_prefix[4];
  ctx->sa_iv_prefix[base + 5U] = iv_prefix[5];
  ctx->sa_iv_prefix[base + 6U] = iv_prefix[6];
  ctx->sa_iv_prefix[base + 7U] = iv_prefix[7];
  ctx->sa_arsn[spi] = init_arsn;
  ctx->sa_state[spi] = CERTC_SA_KEYED;
  return 0;
}

/* F-04 / F-13: SA_Start with SESSION key check, direction lock, unique active GVCID */
static int32_t certc_sa_start(certc_sdls_ctx_t *ctx, uint32_t spi,
                              uint8_t dir, uint16_t scid, uint8_t vcid) {
  uint32_t i;
  if (spi >= CERTC_MAX_SAS) {
    return CERTC_ERR_SA_NOT_FOUND;
  }
  if (ctx->sa_state[spi] != CERTC_SA_KEYED) {
    return CERTC_ERR_SA_STATE;
  }
  if (ctx->sa_dir[spi] != dir) {
    return CERTC_ERR_GVCID_MISMATCH;
  }
  if (ctx->sa_svc[spi] != CERTC_SVC_CLEAR) {
    uint32_t ekid = ctx->sa_ekid[spi];
    if (ekid >= CERTC_MAX_KEYS) {
      return CERTC_ERR_KEY_NOT_FOUND;
    }
    if (ctx->key_type[ekid] != CERTC_KEY_SESSION) {
      return CERTC_ERR_KEY_TYPE;
    }
    if (ctx->key_state[ekid] != CERTC_KEY_ACTIVE) {
      return CERTC_ERR_KEY_STATE;
    }
  }
  for (i = 0U; i < CERTC_MAX_SAS; i = i + 1U) {
    if (i != spi) {
      if (ctx->sa_state[i] == CERTC_SA_OPERATIONAL) {
        if (ctx->sa_dir[i] == dir) {
          if (ctx->sa_scid[i] == scid) {
            if (ctx->sa_vcid[i] == vcid) {
              return CERTC_ERR_DUP_GVCID;
            }
          }
        }
      }
    }
  }
  ctx->sa_scid[spi] = scid;
  ctx->sa_vcid[spi] = vcid;
  ctx->sa_state[spi] = CERTC_SA_OPERATIONAL;
  return 0;
}

/* F-02: SA_SetARSN restricted to SA_KEYED with strict forward monotonicity */
static int32_t certc_sa_set_arsn(certc_sdls_ctx_t *ctx, uint32_t spi, uint32_t new_arsn) {
  if (spi >= CERTC_MAX_SAS) {
    return CERTC_ERR_SA_NOT_FOUND;
  }
  if (ctx->sa_state[spi] != CERTC_SA_KEYED) {
    return CERTC_ERR_SA_STATE;
  }
  if (new_arsn <= ctx->sa_arsn[spi]) {
    return CERTC_ERR_INVALID_ARG;
  }
  ctx->sa_arsn[spi] = new_arsn;
  return 0;
}

/* F-04: Key_Deactivation blocked when referenced by any SA_KEYED or SA_OPERATIONAL SA */
static int32_t certc_key_deactivate(certc_sdls_ctx_t *ctx, uint32_t kid) {
  if (kid >= CERTC_MAX_KEYS) {
    return CERTC_ERR_KEY_NOT_FOUND;
  }
  if (ctx->key_state[kid] != CERTC_KEY_ACTIVE) {
    return CERTC_ERR_KEY_STATE;
  }
  if (certc_key_in_use(ctx, kid) != 0U) {
    return CERTC_ERR_KEY_STATE;
  }
  ctx->key_state[kid] = CERTC_KEY_DEACTIVATED;
  return 0;
}

/* F-03: Key_Destruction validation (blocks destroying keys referenced by SA_KEYED/OPERATIONAL) */
static int32_t certc_key_destroy_check(const certc_sdls_ctx_t *ctx, uint32_t kid) {
  if (kid >= CERTC_MAX_KEYS) {
    return CERTC_ERR_KEY_NOT_FOUND;
  }
  if (ctx->key_type[kid] != CERTC_KEY_SESSION) {
    return CERTC_ERR_KEY_TYPE;
  }
  if (ctx->key_state[kid] != CERTC_KEY_PREACTIVE) {
    if (ctx->key_state[kid] != CERTC_KEY_DEACTIVATED) {
      return CERTC_ERR_KEY_STATE;
    }
  }
  if (certc_key_in_use(ctx, kid) != 0U) {
    return CERTC_ERR_KEY_STATE;
  }
  return 0;
}

/* F-03: Key_Destruction with volatile key-material scrubbing */
static int32_t certc_key_destroy(certc_sdls_ctx_t *ctx, uint32_t kid) {
  int32_t rc = certc_key_destroy_check(ctx, kid);
  if (rc != 0) {
    return rc;
  }
  zero_bytes(ctx->key_val + (kid * 32U), 32U);
  ctx->key_state[kid] = CERTC_KEY_DESTROYED;
  return 0;
}

/* F-01: KeyVerification pre-check + monotonic counter advance + domain-separated IV */
static int32_t certc_key_verify_prep(certc_sdls_ctx_t *ctx, uint32_t kid, uint8_t iv_out[12]) {
  uint32_t ctr;
  if (kid >= CERTC_MAX_KEYS) {
    return CERTC_ERR_KEY_NOT_FOUND;
  }
  if (ctx->key_state[kid] != CERTC_KEY_PREACTIVE) {
    return CERTC_ERR_KEY_STATE;
  }
  if (ctx->verify_ctr == 0xFFFFFFFFU) {
    return CERTC_ERR_KEYV_EXHAUSTED;
  }
  ctr = ctx->verify_ctr + 1U;
  ctx->verify_ctr = ctr;
  certc_build_nonce(CERTC_KEYV_IV_PREFIX, ctr, iv_out);
  return 0;
}

/* F-01: Single-key KeyVerification sealing under KEY_PREACTIVE session key */
static int32_t certc_key_verify_one(certc_sdls_ctx_t *ctx, uint32_t kid,
                                    const uint8_t challenge[16],
                                    uint8_t iv_out[12], uint8_t ct_out[16],
                                    uint8_t tag_out[16]) {
  uint8_t key_buf[32];
  uint8_t dummy_aad[1];
  uint32_t base;
  uint32_t i;
  int32_t rc;

  init_zero_bytes(key_buf, 32U);
  dummy_aad[0] = 0U;

  rc = certc_key_verify_prep(ctx, kid, iv_out);
  if (rc != 0) {
    return rc;
  }
  base = kid * 32U;
  for (i = 0U; i < 32U; i = i + 1U) {
    key_buf[i] = ctx->key_val[base + i];
  }
  gcm_seal_iv96(key_buf, iv_out, dummy_aad, 0U, challenge, 16U, ct_out, tag_out);
  zero_bytes(key_buf, 32U);
  return 0;
}

/* F-03: Single-key OTAR under active MASTER key, blocking active/in-use ekid overwrite */
static int32_t certc_otar_one(certc_sdls_ctx_t *ctx, uint32_t mkid,
                              const uint8_t iv[12], const uint8_t ct[34],
                              const uint8_t tag[16]) {
  uint8_t mk_buf[32];
  uint8_t pt[34];
  uint8_t dummy_aad[1];
  uint32_t ekid;
  uint32_t base;
  uint32_t i;
  int32_t rc;

  init_zero_bytes(mk_buf, 32U);
  init_zero_bytes(pt, 34U);
  dummy_aad[0] = 0U;

  if (mkid >= CERTC_MAX_KEYS) {
    return CERTC_ERR_KEY_NOT_FOUND;
  }
  if (ctx->key_type[mkid] != CERTC_KEY_MASTER) {
    return CERTC_ERR_KEY_TYPE;
  }
  if (ctx->key_state[mkid] != CERTC_KEY_ACTIVE) {
    return CERTC_ERR_KEY_STATE;
  }
  base = mkid * 32U;
  for (i = 0U; i < 32U; i = i + 1U) {
    mk_buf[i] = ctx->key_val[base + i];
  }
  rc = gcm_open_iv96(mk_buf, iv, dummy_aad, 0U, ct, 34U, tag, pt);
  zero_bytes(mk_buf, 32U);
  if (rc != 0) {
    zero_bytes(pt, 34U);
    return CERTC_ERR_AUTH_FAILED;
  }
  ekid = (((uint32_t)pt[0]) << 8U) | ((uint32_t)pt[1]);
  if (ekid >= CERTC_MAX_KEYS) {
    zero_bytes(pt, 34U);
    return CERTC_ERR_KEY_NOT_FOUND;
  }
  if (ctx->key_type[ekid] != CERTC_KEY_SESSION) {
    zero_bytes(pt, 34U);
    return CERTC_ERR_KEY_TYPE;
  }
  if (ctx->key_state[ekid] == CERTC_KEY_ACTIVE) {
    zero_bytes(pt, 34U);
    return CERTC_ERR_KEY_STATE;
  }
  if (certc_key_in_use(ctx, ekid) != 0U) {
    zero_bytes(pt, 34U);
    return CERTC_ERR_KEY_STATE;
  }
  base = ekid * 32U;
  for (i = 0U; i < 32U; i = i + 1U) {
    ctx->key_val[base + i] = pt[2U + i];
  }
  ctx->key_state[ekid] = CERTC_KEY_PREACTIVE;
  zero_bytes(pt, 34U);
  return 0;
}

/* F-02 / F-04 / F-10: CCSDS 355.0-B-2 TC AEAD ApplySecurity (no TX ARSN wraparound) */
static int32_t certc_tc_apply_aead(certc_sdls_ctx_t *ctx, uint32_t spi,
                                   const uint8_t plain[21], uint8_t out[43]) {
  uint8_t iv_prefix[8];
  uint8_t key_buf[32];
  uint8_t nonce[12];
  uint8_t aad[11];
  uint32_t next_arsn;
  uint32_t i;
  uint32_t ekid;
  uint32_t iv_base;
  uint32_t k_base;

  init_zero_bytes(iv_prefix, 8U);
  init_zero_bytes(key_buf, 32U);
  init_zero_bytes(nonce, 12U);
  init_zero_bytes(aad, 11U);

  if (spi >= CERTC_MAX_SAS) {
    return CERTC_ERR_SA_NOT_FOUND;
  }
  if (ctx->sa_state[spi] != CERTC_SA_OPERATIONAL) {
    return CERTC_ERR_SA_STATE;
  }
  ekid = ctx->sa_ekid[spi];
  if (ekid >= CERTC_MAX_KEYS) {
    return CERTC_ERR_KEY_NOT_FOUND;
  }
  if (ctx->key_type[ekid] != CERTC_KEY_SESSION) {
    return CERTC_ERR_KEY_TYPE;
  }
  if (ctx->key_state[ekid] != CERTC_KEY_ACTIVE) {
    return CERTC_ERR_KEY_STATE;
  }
  if (ctx->sa_arsn[spi] == 0xFFFFFFFFU) {
    return CERTC_ERR_ARSN_EXHAUSTED;
  }

  next_arsn = ctx->sa_arsn[spi] + 1U;
  /* Updated TC primary header: frame_len = 43 - 1 = 42 = 0x02a */
  out[0] = plain[0];
  out[1] = plain[1];
  out[2] = (uint8_t)((plain[2] & 0xFCU) | ((42U >> 8U) & 0x03U));
  out[3] = (uint8_t)(42U & 0xFFU);
  out[4] = plain[4];
  /* Security header: SPI (2B BE) || ARSN (4B BE) */
  out[5] = (uint8_t)((spi >> 8U) & 0xFFU);
  out[6] = (uint8_t)(spi & 0xFFU);
  out[7] = (uint8_t)((next_arsn >> 24U) & 0xFFU);
  out[8] = (uint8_t)((next_arsn >> 16U) & 0xFFU);
  out[9] = (uint8_t)((next_arsn >> 8U) & 0xFFU);
  out[10] = (uint8_t)(next_arsn & 0xFFU);

  for (i = 0U; i < 11U; i = i + 1U) {
    aad[i] = out[i];
  }
  iv_base = spi * 8U;
  for (i = 0U; i < 8U; i = i + 1U) {
    iv_prefix[i] = ctx->sa_iv_prefix[iv_base + i];
  }
  k_base = ekid * 32U;
  for (i = 0U; i < 32U; i = i + 1U) {
    key_buf[i] = ctx->key_val[k_base + i];
  }
  certc_build_nonce(iv_prefix, next_arsn, nonce);
  gcm_seal_iv96(key_buf, nonce, aad, 11U, plain + 5U, 16U, out + 11U, out + 27U);

  zero_bytes(key_buf, 32U);
  zero_bytes(aad, 11U);
  zero_bytes(nonce, 12U);
  ctx->sa_arsn[spi] = next_arsn;
  return 0;
}

/* F-04 / F-10: CCSDS 355.0-B-2 TC AEAD ProcessSecurity (fail-closed, tag before ARSN) */
static int32_t certc_tc_process_aead(certc_sdls_ctx_t *ctx,
                                     const uint8_t sec[43], uint32_t sec_len,
                                     uint8_t pt_out[16]) {
  uint8_t iv_prefix[8];
  uint8_t key_buf[32];
  uint8_t nonce[12];
  uint8_t aad[11];
  uint32_t spi;
  uint32_t rx_arsn;
  uint32_t ekid;
  uint32_t iv_base;
  uint32_t k_base;
  uint32_t i;
  int32_t rc;

  init_zero_bytes(iv_prefix, 8U);
  init_zero_bytes(key_buf, 32U);
  init_zero_bytes(nonce, 12U);
  init_zero_bytes(aad, 11U);

  if (sec_len < 27U) {
    zero_bytes(pt_out, 16U);
    return CERTC_ERR_UNDERFLOW;
  }
  if (sec_len != 43U) {
    zero_bytes(pt_out, 16U);
    return CERTC_ERR_LEN_MISMATCH;
  }
  spi = (((uint32_t)sec[5]) << 8U) | ((uint32_t)sec[6]);
  rx_arsn = (((uint32_t)sec[7]) << 24U)
          | (((uint32_t)sec[8]) << 16U)
          | (((uint32_t)sec[9]) << 8U)
          | ((uint32_t)sec[10]);

  if (spi >= CERTC_MAX_SAS) {
    zero_bytes(pt_out, 16U);
    return CERTC_ERR_SA_NOT_FOUND;
  }
  if (ctx->sa_state[spi] != CERTC_SA_OPERATIONAL) {
    zero_bytes(pt_out, 16U);
    return CERTC_ERR_SA_STATE;
  }
  ekid = ctx->sa_ekid[spi];
  if (ekid >= CERTC_MAX_KEYS) {
    zero_bytes(pt_out, 16U);
    return CERTC_ERR_KEY_NOT_FOUND;
  }
  if (ctx->key_type[ekid] != CERTC_KEY_SESSION) {
    zero_bytes(pt_out, 16U);
    return CERTC_ERR_KEY_TYPE;
  }
  if (ctx->key_state[ekid] != CERTC_KEY_ACTIVE) {
    zero_bytes(pt_out, 16U);
    return CERTC_ERR_KEY_STATE;
  }

  for (i = 0U; i < 11U; i = i + 1U) {
    aad[i] = sec[i];
  }
  iv_base = spi * 8U;
  for (i = 0U; i < 8U; i = i + 1U) {
    iv_prefix[i] = ctx->sa_iv_prefix[iv_base + i];
  }
  k_base = ekid * 32U;
  for (i = 0U; i < 32U; i = i + 1U) {
    key_buf[i] = ctx->key_val[k_base + i];
  }
  certc_build_nonce(iv_prefix, rx_arsn, nonce);
  rc = gcm_open_iv96(key_buf, nonce, aad, 11U, sec + 11U, 16U, sec + 27U, pt_out);
  zero_bytes(key_buf, 32U);
  zero_bytes(aad, 11U);
  zero_bytes(nonce, 12U);
  if (rc != 0) {
    zero_bytes(pt_out, 16U);
    return CERTC_ERR_AUTH_FAILED;
  }
  rc = certc_arsn_check(ctx->sa_arsn[spi], rx_arsn, ctx->sa_arsnw[spi]);
  if (rc != 0) {
    zero_bytes(pt_out, 16U);
    return CERTC_ERR_REPLAY;
  }
  ctx->sa_arsn[spi] = rx_arsn;
  return 0;
}

/* F-02 / F-04 / F-10: CCSDS 355.0-B-2 TM AEAD ApplySecurity (no TX ARSN wraparound) */
static int32_t certc_tm_apply_aead(certc_sdls_ctx_t *ctx, uint32_t spi,
                                   const uint8_t pri_hdr[6], const uint8_t pt[193],
                                   uint8_t frame_out[223]) {
  uint8_t iv_prefix[8];
  uint8_t key_buf[32];
  uint8_t nonce[12];
  uint8_t aad[12];
  uint32_t next_arsn;
  uint32_t ekid;
  uint32_t iv_base;
  uint32_t k_base;
  uint16_t fecf;
  uint32_t i;

  init_zero_bytes(iv_prefix, 8U);
  init_zero_bytes(key_buf, 32U);
  init_zero_bytes(nonce, 12U);
  init_zero_bytes(aad, 12U);

  if (spi >= CERTC_MAX_SAS) {
    return CERTC_ERR_SA_NOT_FOUND;
  }
  if (ctx->sa_state[spi] != CERTC_SA_OPERATIONAL) {
    return CERTC_ERR_SA_STATE;
  }
  ekid = ctx->sa_ekid[spi];
  if (ekid >= CERTC_MAX_KEYS) {
    return CERTC_ERR_KEY_NOT_FOUND;
  }
  if (ctx->key_type[ekid] != CERTC_KEY_SESSION) {
    return CERTC_ERR_KEY_TYPE;
  }
  if (ctx->key_state[ekid] != CERTC_KEY_ACTIVE) {
    return CERTC_ERR_KEY_STATE;
  }
  if (ctx->sa_arsn[spi] == 0xFFFFFFFFU) {
    return CERTC_ERR_ARSN_EXHAUSTED;
  }

  next_arsn = ctx->sa_arsn[spi] + 1U;
  for (i = 0U; i < 6U; i = i + 1U) {
    frame_out[i] = pri_hdr[i];
    aad[i] = (uint8_t)(pri_hdr[i] & CERTC_TM_ABM[i]);
  }
  frame_out[6] = (uint8_t)((spi >> 8U) & 0xFFU);
  frame_out[7] = (uint8_t)(spi & 0xFFU);
  frame_out[8] = (uint8_t)((next_arsn >> 24U) & 0xFFU);
  frame_out[9] = (uint8_t)((next_arsn >> 16U) & 0xFFU);
  frame_out[10] = (uint8_t)((next_arsn >> 8U) & 0xFFU);
  frame_out[11] = (uint8_t)(next_arsn & 0xFFU);
  for (i = 6U; i < 12U; i = i + 1U) {
    aad[i] = frame_out[i];
  }

  iv_base = spi * 8U;
  for (i = 0U; i < 8U; i = i + 1U) {
    iv_prefix[i] = ctx->sa_iv_prefix[iv_base + i];
  }
  k_base = ekid * 32U;
  for (i = 0U; i < 32U; i = i + 1U) {
    key_buf[i] = ctx->key_val[k_base + i];
  }
  certc_build_nonce(iv_prefix, next_arsn, nonce);
  gcm_seal_iv96(key_buf, nonce, aad, 12U, pt, 193U, frame_out + 12U, frame_out + 205U);
  fecf = crc16_ccitt(frame_out, 221U);
  frame_out[221] = (uint8_t)((fecf >> 8U) & 0xFFU);
  frame_out[222] = (uint8_t)(fecf & 0xFFU);

  zero_bytes(key_buf, 32U);
  zero_bytes(aad, 12U);
  zero_bytes(nonce, 12U);
  ctx->sa_arsn[spi] = next_arsn;
  return 0;
}

/* F-04 / F-10: CCSDS 355.0-B-2 TM AEAD ProcessSecurity (FECF -> GCM tag -> ARSN) */
static int32_t certc_tm_process_aead(certc_sdls_ctx_t *ctx,
                                     const uint8_t frame[223],
                                     uint8_t pt_out[193]) {
  uint8_t iv_prefix[8];
  uint8_t key_buf[32];
  uint8_t nonce[12];
  uint8_t aad[12];
  uint16_t got_fecf;
  uint16_t exp_fecf;
  uint32_t spi;
  uint32_t rx_arsn;
  uint32_t ekid;
  uint32_t iv_base;
  uint32_t k_base;
  uint32_t i;
  int32_t rc;

  init_zero_bytes(iv_prefix, 8U);
  init_zero_bytes(key_buf, 32U);
  init_zero_bytes(nonce, 12U);
  init_zero_bytes(aad, 12U);

  exp_fecf = crc16_ccitt(frame, 221U);
  got_fecf = (uint16_t)((((uint32_t)frame[221]) << 8U) | ((uint32_t)frame[222]));
  if (exp_fecf != got_fecf) {
    zero_bytes(pt_out, 193U);
    return CERTC_ERR_BAD_FECF;
  }

  spi = (((uint32_t)frame[6]) << 8U) | ((uint32_t)frame[7]);
  rx_arsn = (((uint32_t)frame[8]) << 24U)
          | (((uint32_t)frame[9]) << 16U)
          | (((uint32_t)frame[10]) << 8U)
          | ((uint32_t)frame[11]);

  if (spi >= CERTC_MAX_SAS) {
    zero_bytes(pt_out, 193U);
    return CERTC_ERR_SA_NOT_FOUND;
  }
  if (ctx->sa_state[spi] != CERTC_SA_OPERATIONAL) {
    zero_bytes(pt_out, 193U);
    return CERTC_ERR_SA_STATE;
  }
  ekid = ctx->sa_ekid[spi];
  if (ekid >= CERTC_MAX_KEYS) {
    zero_bytes(pt_out, 193U);
    return CERTC_ERR_KEY_NOT_FOUND;
  }
  if (ctx->key_type[ekid] != CERTC_KEY_SESSION) {
    zero_bytes(pt_out, 193U);
    return CERTC_ERR_KEY_TYPE;
  }
  if (ctx->key_state[ekid] != CERTC_KEY_ACTIVE) {
    zero_bytes(pt_out, 193U);
    return CERTC_ERR_KEY_STATE;
  }

  for (i = 0U; i < 6U; i = i + 1U) {
    aad[i] = (uint8_t)(frame[i] & CERTC_TM_ABM[i]);
  }
  for (i = 6U; i < 12U; i = i + 1U) {
    aad[i] = frame[i];
  }
  iv_base = spi * 8U;
  for (i = 0U; i < 8U; i = i + 1U) {
    iv_prefix[i] = ctx->sa_iv_prefix[iv_base + i];
  }
  k_base = ekid * 32U;
  for (i = 0U; i < 32U; i = i + 1U) {
    key_buf[i] = ctx->key_val[k_base + i];
  }
  certc_build_nonce(iv_prefix, rx_arsn, nonce);
  rc = gcm_open_iv96(key_buf, nonce, aad, 12U, frame + 12U, 193U, frame + 205U, pt_out);
  zero_bytes(key_buf, 32U);
  zero_bytes(aad, 12U);
  zero_bytes(nonce, 12U);
  if (rc != 0) {
    zero_bytes(pt_out, 193U);
    return CERTC_ERR_AUTH_FAILED;
  }
  rc = certc_arsn_check(ctx->sa_arsn[spi], rx_arsn, ctx->sa_arsnw[spi]);
  if (rc != 0) {
    zero_bytes(pt_out, 193U);
    return CERTC_ERR_REPLAY;
  }
  ctx->sa_arsn[spi] = rx_arsn;
  return 0;
}

static uint32_t fnv1a_bytes(uint32_t h, const uint8_t *buf, uint32_t len) {
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
    h = (h ^ (uint32_t)buf[i]) * 16777619U;
  }
  return h;
}

static void emit_digest_line(uint32_t v) {
  static const uint8_t PREFIX[13] = {
    0x43U, 0x45U, 0x52U, 0x54U, 0x43U, 0x5FU, 0x44U,
    0x49U, 0x47U, 0x45U, 0x53U, 0x54U, 0x3DU
  };
  uint32_t i;
  int32_t shift;
  for (i = 0U; i < 13U; i = i + 1U) {
    putchar((int32_t)PREFIX[i]);
  }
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
  certc_sdls_ctx_t tx;
  certc_sdls_ctx_t rx;
  uint8_t zero32[32];
  uint8_t zero12[12];
  uint8_t dummy1[1];
  uint8_t tag16[16];
  uint8_t otar_pt[34];
  uint8_t otar_ct[34];
  uint8_t otar_tag[16];
  uint8_t bad_otar_tag[16];
  uint8_t keyv_iv1[12];
  uint8_t keyv_ct1[16];
  uint8_t keyv_tag1[16];
  uint8_t keyv_iv2[12];
  uint8_t keyv_ct2[16];
  uint8_t keyv_tag2[16];
  uint8_t keyv_pt[16];
  uint8_t tc_sec[43];
  uint8_t tc_pt[16];
  uint8_t tm_pt[193];
  uint8_t tm_frame[223];
  uint8_t tm_rx_pt[193];
  uint32_t digest = 2166136261U;
  uint32_t i;
  uint16_t fecf;
  int32_t rc;

  certc_ctx_init(&tx);
  certc_ctx_init(&rx);
  init_zero_bytes(zero32, 32U);
  init_zero_bytes(zero12, 12U);
  dummy1[0] = 0U;
  init_zero_bytes(tag16, 16U);
  init_zero_bytes(otar_pt, 34U);
  init_zero_bytes(otar_ct, 34U);
  init_zero_bytes(otar_tag, 16U);
  init_zero_bytes(bad_otar_tag, 16U);
  init_zero_bytes(keyv_iv1, 12U);
  init_zero_bytes(keyv_ct1, 16U);
  init_zero_bytes(keyv_tag1, 16U);
  init_zero_bytes(keyv_iv2, 12U);
  init_zero_bytes(keyv_ct2, 16U);
  init_zero_bytes(keyv_tag2, 16U);
  init_zero_bytes(keyv_pt, 16U);
  init_zero_bytes(tc_sec, 43U);
  init_zero_bytes(tc_pt, 16U);
  init_zero_bytes(tm_pt, 193U);
  init_zero_bytes(tm_frame, 223U);
  init_zero_bytes(tm_rx_pt, 193U);

  /* 1. Pure scalar helpers verified by CertifiedEvaChecker */
  if (sdls_tc_protected_len_bytes(16, 16) != 43) {
    return 1;
  }
  if (sdls_tm_payload_len_bytes(0, 16) != 193) {
    return 2;
  }
  if (sdls_otar_pdu_data_bytes(3) != 132) {
    return 3;
  }

  /* 2. Self-test primitives: AES-256-GCM TC13 + CRC-16-CCITT("123456789") */
  gcm_seal_iv96(zero32, zero12, dummy1, 0U, dummy1, 0U, dummy1, tag16);
  if (ct_memeq(tag16, VEC_TC13_TAG, 16U) != 1U) {
    return 4;
  }
  if (crc16_ccitt(VEC_CRC_CHECK, 9U) != 0x29B1U) {
    return 5;
  }
  digest = fnv1a_bytes(digest, tag16, 16U);

  /* 3. Wrap-safe 32-bit RX ARSN window checks (0xFFFFFFFF -> 0x00000000) */
  if (certc_arsn_check(0xFFFFFFFEU, 0xFFFFFFFFU, 5U) != 0) {
    return 6;
  }
  if (certc_arsn_check(0xFFFFFFFFU, 0x00000000U, 5U) != 0) {
    return 7;
  }
  if (certc_arsn_check(0x00000000U, 0x00000000U, 5U) != CERTC_ERR_REPLAY) {
    return 8;
  }
  if (certc_arsn_check(0x00000000U, 0xFFFFFFFFU, 5U) != CERTC_ERR_REPLAY) {
    return 9;
  }

  /* 4. Master key provisioning + OTAR (preactive, master-only, forged-tag fail-closed) */
  for (i = 0U; i < 32U; i = i + 1U) {
    tx.key_val[i] = VEC_MASTER_KEY[i];
    rx.key_val[i] = VEC_MASTER_KEY[i];
  }
  tx.key_state[0] = CERTC_KEY_ACTIVE;
  rx.key_state[0] = CERTC_KEY_ACTIVE;

  /* Build encrypted OTAR block for session key 4 = VEC_TC_KEY */
  otar_pt[0] = 0x00U;
  otar_pt[1] = 0x04U;
  for (i = 0U; i < 32U; i = i + 1U) {
    otar_pt[2U + i] = VEC_TC_KEY[i];
  }
  gcm_seal_iv96(VEC_MASTER_KEY, VEC_OTAR_IV, dummy1, 0U, otar_pt, 34U, otar_ct, otar_tag);
  digest = fnv1a_bytes(digest, otar_ct, 34U);
  digest = fnv1a_bytes(digest, otar_tag, 16U);

  /* OTAR under session key 4 must fail with CERTC_ERR_KEY_TYPE */
  if (certc_otar_one(&rx, 4U, VEC_OTAR_IV, otar_ct, otar_tag) != CERTC_ERR_KEY_TYPE) {
    return 10;
  }
  /* OTAR with forged tag must fail with CERTC_ERR_AUTH_FAILED and leave key 4 EMPTY */
  for (i = 0U; i < 16U; i = i + 1U) {
    bad_otar_tag[i] = otar_tag[i];
  }
  bad_otar_tag[0] = (uint8_t)(bad_otar_tag[0] ^ 0x80U);
  if (certc_otar_one(&rx, 0U, VEC_OTAR_IV, otar_ct, bad_otar_tag) != CERTC_ERR_AUTH_FAILED) {
    return 11;
  }
  if (rx.key_state[4] != CERTC_KEY_EMPTY) {
    return 12;
  }
  /* Valid OTAR installs key 4 as KEY_PREACTIVE on both TX and RX */
  if (certc_otar_one(&tx, 0U, VEC_OTAR_IV, otar_ct, otar_tag) != 0) {
    return 13;
  }
  if (certc_otar_one(&rx, 0U, VEC_OTAR_IV, otar_ct, otar_tag) != 0) {
    return 14;
  }
  if (tx.key_state[4] != CERTC_KEY_PREACTIVE) {
    return 15;
  }

  /* 5. F-01 KeyVerification: monotonic verify_ctr, domain-separated prefix, PREACTIVE-only */
  if (certc_key_verify_one(&tx, 4U, VEC_KEYV_CHALLENGE, keyv_iv1, keyv_ct1, keyv_tag1) != 0) {
    return 40;
  }
  if (certc_key_verify_one(&tx, 4U, VEC_KEYV_CHALLENGE, keyv_iv2, keyv_ct2, keyv_tag2) != 0) {
    return 41;
  }
  if (tx.verify_ctr != 2U) {
    return 42;
  }
  if (ct_memeq(keyv_iv1, keyv_iv2, 12U) != 0U) {
    return 43;
  }
  if (gcm_open_iv96(VEC_TC_KEY, keyv_iv1, dummy1, 0U, keyv_ct1, 16U, keyv_tag1, keyv_pt) != 0) {
    return 44;
  }
  if (ct_memeq(keyv_pt, VEC_KEYV_CHALLENGE, 16U) != 1U) {
    return 45;
  }
  digest = fnv1a_bytes(digest, keyv_iv1, 12U);
  digest = fnv1a_bytes(digest, keyv_tag1, 16U);
  digest = fnv1a_bytes(digest, keyv_iv2, 12U);
  digest = fnv1a_bytes(digest, keyv_tag2, 16U);

  /* F-01 KeyVerification exhaustion at UINT32_MAX */
  rx.verify_ctr = 0xFFFFFFFFU;
  if (certc_key_verify_one(&rx, 4U, VEC_KEYV_CHALLENGE, keyv_iv1, keyv_ct1, keyv_tag1) != CERTC_ERR_KEYV_EXHAUSTED) {
    return 46;
  }
  if (rx.verify_ctr != 0xFFFFFFFFU) {
    return 47;
  }
  rx.verify_ctr = 0U;

  /* F-03: Key_Destruction blocked while PREACTIVE key 4 is referenced by SA_KEYED SA 2 */
  tx.sa_state[2] = CERTC_SA_UNKEYED;
  tx.sa_svc[2] = CERTC_SVC_AEAD;
  tx.sa_dir[2] = CERTC_DIR_TC;
  if (certc_sa_rekey(&tx, 2U, 4U, VEC_TC_IV_PREFIX_ALT, 0U) != 0) {
    return 48;
  }
  if (certc_key_destroy(&tx, 4U) != CERTC_ERR_KEY_STATE) {
    return 49;
  }
  /* F-03: OTAR overwrite of in-use PREACTIVE key 4 blocked */
  if (certc_otar_one(&tx, 0U, VEC_OTAR_IV, otar_ct, otar_tag) != CERTC_ERR_KEY_STATE) {
    return 50;
  }

  /* Activate key 4; F-01 KeyVerification on KEY_ACTIVE rejected; F-03 OTAR overwrite rejected */
  tx.key_state[4] = CERTC_KEY_ACTIVE;
  rx.key_state[4] = CERTC_KEY_ACTIVE;
  if (certc_key_verify_one(&tx, 4U, VEC_KEYV_CHALLENGE, keyv_iv1, keyv_ct1, keyv_tag1) != CERTC_ERR_KEY_STATE) {
    return 51;
  }
  if (certc_otar_one(&rx, 0U, VEC_OTAR_IV, otar_ct, otar_tag) != CERTC_ERR_KEY_STATE) {
    return 52;
  }
  /* F-04: Key_Deactivation blocked while referenced by SA_KEYED SA 2 */
  if (certc_key_deactivate(&tx, 4U) != CERTC_ERR_KEY_STATE) {
    return 53;
  }

  /* F-02: SA_SetARSN on SA_KEYED SA 2 rejects non-monotonic <= 0, accepts 5 */
  if (certc_sa_set_arsn(&tx, 2U, 0U) != CERTC_ERR_INVALID_ARG) {
    return 54;
  }
  if (certc_sa_set_arsn(&tx, 2U, 5U) != 0) {
    return 55;
  }

  /* 6. SA Lifecycle: SA_Rekey IV checks, SA_Start direction/SESSION/GVCID checks */
  tx.sa_state[1] = CERTC_SA_UNKEYED;
  tx.sa_svc[1] = CERTC_SVC_AEAD;
  tx.sa_dir[1] = CERTC_DIR_TC;
  tx.sa_arsnw[1] = 5U;
  rx.sa_state[1] = CERTC_SA_UNKEYED;
  rx.sa_svc[1] = CERTC_SVC_AEAD;
  rx.sa_dir[1] = CERTC_DIR_TC;
  rx.sa_arsnw[1] = 5U;

  /* SA_UNKEYED start rejected */
  if (certc_sa_start(&tx, 1U, CERTC_DIR_TC, 3U, 1U) != CERTC_ERR_SA_STATE) {
    return 16;
  }
  /* F-02: Reserved KeyV IV prefix rejected on SA_Rekey */
  if (certc_sa_rekey(&tx, 1U, 4U, CERTC_KEYV_IV_PREFIX, 0U) != CERTC_ERR_DUPLICATE_IV) {
    return 56;
  }
  /* F-02: Duplicate (ekid=4, VEC_TC_IV_PREFIX_ALT) already held by SA 2 rejected */
  if (certc_sa_rekey(&tx, 1U, 4U, VEC_TC_IV_PREFIX_ALT, 0U) != CERTC_ERR_DUPLICATE_IV) {
    return 57;
  }
  /* Valid SA_Rekey on SA 1 with distinct VEC_TC_IV_PREFIX */
  if (certc_sa_rekey(&tx, 1U, 4U, VEC_TC_IV_PREFIX, 0U) != 0) {
    return 58;
  }
  if (certc_sa_rekey(&rx, 1U, 4U, VEC_TC_IV_PREFIX, 0U) != 0) {
    return 59;
  }
  /* F-13: SA_Start rejects mismatched direction */
  if (certc_sa_start(&tx, 1U, CERTC_DIR_TM, 3U, 1U) != CERTC_ERR_GVCID_MISMATCH) {
    return 60;
  }
  if (certc_sa_start(&tx, 1U, CERTC_DIR_TC, 3U, 1U) != 0) {
    return 17;
  }
  if (certc_sa_start(&rx, 1U, CERTC_DIR_TC, 3U, 1U) != 0) {
    return 18;
  }
  /* F-02: SA_SetARSN rejected on SA_OPERATIONAL SA 1 */
  if (certc_sa_set_arsn(&tx, 1U, 10U) != CERTC_ERR_SA_STATE) {
    return 61;
  }
  /* Second SA on same GVCID must be rejected (CERTC_ERR_DUP_GVCID) */
  if (certc_sa_start(&tx, 2U, CERTC_DIR_TC, 3U, 1U) != CERTC_ERR_DUP_GVCID) {
    return 19;
  }
  /* F-04: Deactivating key 4 while referenced by operational SA 1 blocked */
  if (certc_key_deactivate(&tx, 4U) != CERTC_ERR_KEY_STATE) {
    return 20;
  }
  /* F-04: SA_Start rejects SA referencing MASTER key 0 */
  tx.sa_state[6] = CERTC_SA_KEYED;
  tx.sa_svc[6] = CERTC_SVC_AEAD;
  tx.sa_dir[6] = CERTC_DIR_TC;
  tx.sa_ekid[6] = 0U;
  if (certc_sa_start(&tx, 6U, CERTC_DIR_TC, 9U, 1U) != CERTC_ERR_KEY_TYPE) {
    return 62;
  }
  tx.sa_state[6] = CERTC_SA_NONE;

  /* 7. CCSDS 355.0-B-2 TC AEAD round-trip + forged-tag + replay + underflow + exhaustion */
  rc = certc_tc_apply_aead(&tx, 1U, VEC_TC_PLAIN, tc_sec);
  if (rc != 0) {
    return 21;
  }
  if (ct_memeq(tc_sec, VEC_TC_PROTECTED, 43U) != 1U) {
    return 22;
  }
  digest = fnv1a_bytes(digest, tc_sec, 43U);

  /* Underflow rejected (-5) */
  if (certc_tc_process_aead(&rx, tc_sec, 16U, tc_pt) != CERTC_ERR_UNDERFLOW) {
    return 23;
  }
  /* Forged tag rejected (-17), plaintext zeroed, ARSN preserved (0) */
  tc_sec[42] = (uint8_t)(tc_sec[42] ^ 1U);
  if (certc_tc_process_aead(&rx, tc_sec, 43U, tc_pt) != CERTC_ERR_AUTH_FAILED) {
    return 24;
  }
  if (rx.sa_arsn[1] != 0U) {
    return 25;
  }
  if (check_all_zero(tc_pt, 16U) != 1U) {
    return 26;
  }
  /* Restore valid frame, accept once, then reject replay (-18) */
  tc_sec[42] = (uint8_t)(tc_sec[42] ^ 1U);
  if (certc_tc_process_aead(&rx, tc_sec, 43U, tc_pt) != 0) {
    return 27;
  }
  if (ct_memeq(tc_pt, VEC_TC_PLAIN + 5U, 16U) != 1U) {
    return 28;
  }
  if (certc_tc_process_aead(&rx, tc_sec, 43U, tc_pt) != CERTC_ERR_REPLAY) {
    return 29;
  }

  /* F-02: TX TC ARSN exhaustion at UINT32_MAX on operational SA 2 */
  if (certc_sa_set_arsn(&tx, 2U, 0xFFFFFFFFU) != 0) {
    return 63;
  }
  if (certc_sa_start(&tx, 2U, CERTC_DIR_TC, 3U, 2U) != 0) {
    return 64;
  }
  if (certc_tc_apply_aead(&tx, 2U, VEC_TC_PLAIN, tc_sec) != CERTC_ERR_ARSN_EXHAUSTED) {
    return 65;
  }
  if (tx.sa_arsn[2] != 0xFFFFFFFFU) {
    return 66;
  }

  /* 8. CCSDS 355.0-B-2 TM 223B AEAD + CRC-16 FECF + MCFC mutability + exhaustion */
  for (i = 0U; i < 32U; i = i + 1U) {
    tx.key_val[(5U * 32U) + i] = VEC_TM_KEY[i];
    rx.key_val[(5U * 32U) + i] = VEC_TM_KEY[i];
  }
  tx.key_state[5] = CERTC_KEY_ACTIVE;
  rx.key_state[5] = CERTC_KEY_ACTIVE;
  tx.sa_state[3] = CERTC_SA_UNKEYED;
  tx.sa_svc[3] = CERTC_SVC_AEAD;
  tx.sa_dir[3] = CERTC_DIR_TM;
  tx.sa_arsnw[3] = 5U;
  rx.sa_state[3] = CERTC_SA_UNKEYED;
  rx.sa_svc[3] = CERTC_SVC_AEAD;
  rx.sa_dir[3] = CERTC_DIR_TM;
  rx.sa_arsnw[3] = 5U;
  if (certc_sa_rekey(&tx, 3U, 5U, VEC_TM_IV_PREFIX, 0U) != 0) {
    return 67;
  }
  if (certc_sa_rekey(&rx, 3U, 5U, VEC_TM_IV_PREFIX, 0U) != 0) {
    return 68;
  }
  if (certc_sa_start(&tx, 3U, CERTC_DIR_TM, 3U, 1U) != 0) {
    return 30;
  }
  if (certc_sa_start(&rx, 3U, CERTC_DIR_TM, 3U, 1U) != 0) {
    return 31;
  }
  for (i = 0U; i < 193U; i = i + 1U) {
    tm_pt[i] = (uint8_t)((7U + (13U * i)) & 0xFFU);
  }
  if (certc_tm_apply_aead(&tx, 3U, VEC_TM_PRI_HDR, tm_pt, tm_frame) != 0) {
    return 32;
  }
  if (tm_frame[221] != 0x0cU) {
    return 33;
  }
  if (tm_frame[222] != 0xc7U) {
    return 34;
  }
  digest = fnv1a_bytes(digest, tm_frame, 223U);

  /* Mutate MCFC byte 2 (+7) and recompute FECF: TM ABM masks byte 2 -> still authenticates */
  tm_frame[2] = (uint8_t)((tm_frame[2] + 7U) & 0xFFU);
  fecf = crc16_ccitt(tm_frame, 221U);
  tm_frame[221] = (uint8_t)((fecf >> 8U) & 0xFFU);
  tm_frame[222] = (uint8_t)(fecf & 0xFFU);
  if (tm_frame[221] != 0xa8U) {
    return 35;
  }
  if (tm_frame[222] != 0x5fU) {
    return 36;
  }
  if (certc_tm_process_aead(&rx, tm_frame, tm_rx_pt) != 0) {
    return 37;
  }
  if (ct_memeq(tm_rx_pt, tm_pt, 193U) != 1U) {
    return 38;
  }
  /* Bad FECF rejected (-8) */
  tm_frame[222] = (uint8_t)(tm_frame[222] ^ 1U);
  if (certc_tm_process_aead(&rx, tm_frame, tm_rx_pt) != CERTC_ERR_BAD_FECF) {
    return 39;
  }

  /* F-02: TX TM ARSN exhaustion at UINT32_MAX on operational SA 4 */
  tx.sa_state[4] = CERTC_SA_UNKEYED;
  tx.sa_svc[4] = CERTC_SVC_AEAD;
  tx.sa_dir[4] = CERTC_DIR_TM;
  if (certc_sa_rekey(&tx, 4U, 5U, VEC_TM_IV_PREFIX_ALT, 0xFFFFFFFFU) != 0) {
    return 69;
  }
  if (certc_sa_start(&tx, 4U, CERTC_DIR_TM, 3U, 2U) != 0) {
    return 70;
  }
  if (certc_tm_apply_aead(&tx, 4U, VEC_TM_PRI_HDR, tm_pt, tm_frame) != CERTC_ERR_ARSN_EXHAUSTED) {
    return 71;
  }
  if (tx.sa_arsn[4] != 0xFFFFFFFFU) {
    return 72;
  }

  /* F-03: Key_Destruction succeeds on unreferenced PREACTIVE session key 6 */
  tx.key_state[6] = CERTC_KEY_PREACTIVE;
  if (certc_key_destroy(&tx, 6U) != 0) {
    return 73;
  }
  if (tx.key_state[6] != CERTC_KEY_DESTROYED) {
    return 74;
  }

  emit_digest_line(digest);
  return 0;
}
