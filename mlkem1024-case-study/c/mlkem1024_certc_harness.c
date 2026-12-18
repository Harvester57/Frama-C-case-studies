/* fc-certc Translation-Validation & 3-Architecture Certification Harness for
 * Case Study #4: NIST FIPS 203 ML-KEM-1024 (k = 4, q = 3329, n = 256,
 * eta1 = eta2 = 2, d_u = 11, d_v = 5).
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

/* Pure scalar helper verified by Rocq CertifiedEvaChecker post-fixpoint check */
int32_t mlkem1024_ek_size_bytes(int32_t k) {
  int32_t poly_bytes = k * 384;
  int32_t total = poly_bytes + 32;
  return total;
}

static const int16_t CERTC_ZETAS_MONT[128] = {
  -1044,  -758,  -359, -1517,  1493,  1422,   287,   202,
   -171,   622,  1577,   182,   962, -1202, -1474,  1468,
    573, -1325,   264,   383,  -829,  1458, -1602,  -130,
   -681,  1017,   732,   608, -1542,   411,  -205, -1571,
   1223,   652,  -552,  1015, -1293,  1491,  -282, -1544,
    516,    -8,  -320,  -666, -1618, -1162,   126,  1469,
   -853,   -90,  -271,   830,   107, -1421,  -247,  -951,
   -398,   961, -1508,  -725,   448, -1065,   677, -1275,
  -1103,   430,   555,   843, -1251,   871,  1550,   105,
    422,   587,   177,  -235,  -291,  -460,  1574,  1653,
   -246,   778,  1159,  -147,  -777,  1483,  -602,  1119,
  -1590,   644,  -872,   349,   418,   329,  -156,   -75,
    817,  1097,   603,   610,  1322, -1285, -1465,   384,
  -1215,  -136,  1218, -1335,  -874,   220, -1187, -1659,
  -1185, -1530, -1278,   794, -1510,  -854,  -870,   478,
   -108,  -308,   996,   991,   958, -1460,  1522,  1628
};

static const uint64_t CERTC_KECCAK_RC[24] = {
  0x0000000000000001ULL, 0x0000000000008082ULL,
  0x800000000000808aULL, 0x8000000080008000ULL,
  0x000000000000808bULL, 0x0000000080000001ULL,
  0x8000000080008081ULL, 0x8000000000008009ULL,
  0x000000000000008aULL, 0x0000000000000088ULL,
  0x0000000080008009ULL, 0x000000008000000aULL,
  0x000000008000808bULL, 0x800000000000008bULL,
  0x8000000000008089ULL, 0x8000000000008003ULL,
  0x8000000000008002ULL, 0x8000000000000080ULL,
  0x000000000000800aULL, 0x800000008000000aULL,
  0x8000000080008081ULL, 0x8000000000008080ULL,
  0x0000000080000001ULL, 0x8000000080008008ULL
};

static const uint32_t CERTC_KECCAK_RHO[24] = {
  1U, 3U, 6U, 10U, 15U, 21U, 28U, 36U,
  45U, 55U, 2U, 14U, 27U, 41U, 56U, 8U,
  25U, 43U, 62U, 18U, 39U, 61U, 20U, 44U
};

static const uint32_t CERTC_KECCAK_PI[24] = {
  10U, 7U, 11U, 17U, 18U, 3U, 5U, 16U,
  8U, 21U, 24U, 4U, 15U, 23U, 19U, 13U,
  12U, 2U, 20U, 14U, 22U, 9U, 6U, 1U
};

static uint64_t rotl64(uint64_t x, uint32_t r) {
  return (x << r) | (x >> (64U - r));
}

static void zero_u8_384(uint8_t buf[384]) {
  uint32_t i;
  for (i = 0U; i < 192U; i = i + 1U) {
    buf[2U * i] = 0U;
    buf[2U * i + 1U] = 0U;
  }
}

static void zero_u8(uint8_t *buf, uint32_t len) {
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
    buf[i] = 0U;
  }
}

static void zero_i16(int16_t *buf, uint32_t len) {
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
    buf[i] = 0;
  }
}

static int16_t certc_mont_reduce(int32_t a) {
  uint32_t ua = (uint32_t)a;
  uint32_t u = (ua * 62209U) & 0xFFFFU;
  int32_t t;
  int32_t diff;
  if (u >= 32768U) {
    t = (int32_t)u - 65536;
  } else {
    t = (int32_t)u;
  }
  diff = a - (t * 3329);
  return (int16_t)(diff / 65536);
}

static int16_t certc_fqmul(int16_t a, int16_t b) {
  return certc_mont_reduce((int32_t)a * (int32_t)b);
}

static int16_t certc_barrett_reduce(int16_t a) {
  int32_t num = (int32_t)a * 20159 + 33554432;
  uint32_t shifted = (uint32_t)(num + 1073741824) >> 26U;
  int32_t q_est = (int32_t)shifted - 16;
  return (int16_t)((int32_t)a - q_est * 3329);
}

static int16_t certc_csubq(int16_t a) {
  int32_t r = (int32_t)a - 3329;
  if (r < 0) {
    return a;
  }
  return (int16_t)r;
}

static int16_t certc_freeze(int16_t a) {
  int16_t r = certc_barrett_reduce(a);
  int16_t pos = (int16_t)((int32_t)r + 3329);
  return certc_csubq(pos);
}

static void certc_ntt(int16_t r[256]) {
  uint32_t len = 128U;
  uint32_t k = 1U;
  uint32_t start;
  uint32_t j;

  /*@ slevel 0; */
  while (len >= 2U) {
    start = 0U;
    /*@ slevel 0; */
    while (start < 256U) {
      int16_t zeta = 0;
      if (k < 128U) {
        zeta = CERTC_ZETAS_MONT[k];
        k = k + 1U;
      }
      /*@ slevel 0; */
      for (j = start; j < start + len; j = j + 1U) {
        if (j < 256U) {
          uint32_t jl = j + len;
          if (jl < 256U) {
            int16_t t = certc_fqmul(zeta, r[jl]);
            int16_t rj = r[j];
            r[jl] = certc_barrett_reduce((int16_t)((int32_t)rj - (int32_t)t));
            r[j] = certc_barrett_reduce((int16_t)((int32_t)rj + (int32_t)t));
          }
        }
      }
      start = start + (2U * len);
    }
    len = len / 2U;
  }
}

static void certc_invntt(int16_t r[256]) {
  uint32_t len = 2U;
  uint32_t k = 127U;
  uint32_t start;
  uint32_t j;

  /*@ slevel 0; */
  while (len <= 128U) {
    start = 0U;
    /*@ slevel 0; */
    while (start < 256U) {
      int16_t zeta = 0;
      if (k < 128U) {
        zeta = CERTC_ZETAS_MONT[k];
      }
      if (k > 0U) {
        k = k - 1U;
      }
      /*@ slevel 0; */
      for (j = start; j < start + len; j = j + 1U) {
        if (j < 256U) {
          uint32_t jl = j + len;
          if (jl < 256U) {
            int16_t t = r[j];
            int16_t sum = (int16_t)((int32_t)t + (int32_t)r[jl]);
            int16_t diff = (int16_t)((int32_t)r[jl] - (int32_t)t);
            r[j] = certc_barrett_reduce(sum);
            r[jl] = certc_fqmul(zeta, diff);
          }
        }
      }
      start = start + (2U * len);
    }
    len = len * 2U;
  }
  /*@ slevel 0; */
  for (j = 0U; j < 256U; j = j + 1U) {
    r[j] = certc_fqmul(r[j], 512);
  }
}

static void certc_basemul_pair(int16_t out[2], const int16_t a[2],
                               const int16_t b[2], int16_t zeta_mont) {
  int16_t a0_m = certc_fqmul(a[0], 1353);
  int16_t a1_m = certc_fqmul(a[1], 1353);
  int16_t t0 = certc_fqmul(a1_m, b[1]);
  int16_t t1 = certc_fqmul(t0, zeta_mont);
  int16_t t2 = certc_fqmul(a0_m, b[0]);
  int16_t t3 = certc_fqmul(a0_m, b[1]);
  int16_t t4 = certc_fqmul(a1_m, b[0]);
  out[0] = certc_barrett_reduce((int16_t)((int32_t)t1 + (int32_t)t2));
  out[1] = certc_barrett_reduce((int16_t)((int32_t)t3 + (int32_t)t4));
}

static void certc_poly_basemul(int16_t r[256], const int16_t a[256], const int16_t b[256]) {
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < 64U; i = i + 1U) {
    int16_t z = CERTC_ZETAS_MONT[64U + i];
    int16_t nz = (int16_t)(0 - (int32_t)z);
    certc_basemul_pair(r + (4U * i), a + (4U * i), b + (4U * i), z);
    certc_basemul_pair(r + (4U * i) + 2U, a + (4U * i) + 2U, b + (4U * i) + 2U, nz);
  }
}

static uint16_t certc_compress_d(int16_t x, uint32_t d) {
  uint64_t num = (((uint64_t)(uint16_t)x) << d) + 1664ULL;
  uint64_t q = (num * 2580335ULL) >> 33U;
  uint32_t mask = (1U << d) - 1U;
  return (uint16_t)((uint32_t)q & mask);
}

static int16_t certc_decompress_d(uint16_t y, uint32_t d) {
  uint32_t half = 1U << (d - 1U);
  uint32_t val = ((uint32_t)y * 3329U + half) >> d;
  return (int16_t)val;
}

static void certc_byte_encode_12(const int16_t f[256], uint8_t out[384]) {
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < 128U; i = i + 1U) {
    uint16_t a = (uint16_t)f[2U * i];
    uint16_t b = (uint16_t)f[2U * i + 1U];
    out[3U * i] = (uint8_t)(a & 0xFFU);
    out[3U * i + 1U] = (uint8_t)(((a >> 8U) & 0x0FU) | ((b & 0x0FU) << 4U));
    out[3U * i + 2U] = (uint8_t)((b >> 4U) & 0xFFU);
  }
}

static int32_t certc_byte_decode_12_strict(const uint8_t in[384], int16_t f[256]) {
  uint32_t i;
  int32_t ok = 0;
  /*@ slevel 0; */
  for (i = 0U; i < 128U; i = i + 1U) {
    uint16_t b0 = (uint16_t)in[3U * i];
    uint16_t b1 = (uint16_t)in[3U * i + 1U];
    uint16_t b2 = (uint16_t)in[3U * i + 2U];
    uint16_t d0 = (uint16_t)(b0 | ((b1 & 0x0FU) << 8U));
    uint16_t d1 = (uint16_t)((b1 >> 4U) | (b2 << 4U));
    if (d0 >= 3329U) {
      ok = -1;
    }
    if (d1 >= 3329U) {
      ok = -1;
    }
    f[2U * i] = (int16_t)d0;
    f[2U * i + 1U] = (int16_t)d1;
  }
  return ok;
}

static void certc_sample_poly_cbd2(const uint8_t buf[128], int16_t r[256]) {
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < 128U; i = i + 1U) {
    uint32_t byte_val = (uint32_t)buf[i];
    int32_t a0 = (int32_t)((byte_val & 1U) + ((byte_val >> 1U) & 1U));
    int32_t b0 = (int32_t)(((byte_val >> 2U) & 1U) + ((byte_val >> 3U) & 1U));
    int32_t a1 = (int32_t)(((byte_val >> 4U) & 1U) + ((byte_val >> 5U) & 1U));
    int32_t b1 = (int32_t)(((byte_val >> 6U) & 1U) + ((byte_val >> 7U) & 1U));
    r[2U * i] = (int16_t)(a0 - b0);
    r[2U * i + 1U] = (int16_t)(a1 - b1);
  }
}

static uint8_t certc_ct_memeq(const uint8_t *a, const uint8_t *b, uint32_t len) {
  uint32_t diff = 0U;
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < len; i = i + 1U) {
    diff = diff | (uint32_t)(a[i] ^ b[i]);
  }
  return (uint8_t)((diff - 1U) >> 31U);
}

static void certc_ct_cmov(uint8_t *out, const uint8_t *when_one,
                          const uint8_t *when_zero, uint32_t len, uint8_t cond) {
  uint8_t mask = (uint8_t)(0U - (uint32_t)cond);
  uint8_t nmask = (uint8_t)(0xFFU ^ (uint32_t)mask);
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < len; i = i + 1U) {
    out[i] = (uint8_t)((when_one[i] & mask) | (when_zero[i] & nmask));
  }
}

static void certc_keccak_f1600(uint64_t lanes[25]) {
  uint64_t bc[5];
  uint64_t t;
  uint32_t round;
  uint32_t i;
  uint32_t row;

  for (i = 0U; i < 5U; i = i + 1U) {
    bc[i] = 0ULL;
  }

  /*@ slevel 0; */
  for (round = 0U; round < 24U; round = round + 1U) {
    for (i = 0U; i < 5U; i = i + 1U) {
      bc[i] = lanes[i] ^ lanes[i + 5U] ^ lanes[i + 10U] ^ lanes[i + 15U] ^ lanes[i + 20U];
    }
    for (i = 0U; i < 5U; i = i + 1U) {
      uint32_t prev = (i + 4U) % 5U;
      uint32_t next = (i + 1U) % 5U;
      t = bc[prev] ^ rotl64(bc[next], 1U);
      for (row = 0U; row < 5U; row = row + 1U) {
        uint32_t idx = row * 5U + i;
        lanes[idx] = lanes[idx] ^ t;
      }
    }
    t = lanes[1];
    for (i = 0U; i < 24U; i = i + 1U) {
      uint32_t target = CERTC_KECCAK_PI[i];
      uint32_t rho = CERTC_KECCAK_RHO[i];
      if (target < 25U) {
        if (rho >= 1U) {
          if (rho <= 62U) {
            uint64_t tmp = lanes[target];
            lanes[target] = rotl64(t, rho);
            t = tmp;
          }
        }
      }
    }
    for (row = 0U; row < 5U; row = row + 1U) {
      uint32_t base = row * 5U;
      for (i = 0U; i < 5U; i = i + 1U) {
        bc[i] = lanes[base + i];
      }
      for (i = 0U; i < 5U; i = i + 1U) {
        uint32_t i1 = (i + 1U) % 5U;
        uint32_t i2 = (i + 2U) % 5U;
        lanes[base + i] = bc[i] ^ ((~bc[i1]) & bc[i2]);
      }
    }
    lanes[0] = lanes[0] ^ CERTC_KECCAK_RC[round];
  }
}

static void certc_keccak_sponge(uint32_t rate, uint8_t ds,
                                const uint8_t *msg, uint32_t msg_len,
                                uint8_t *out, uint32_t out_len) {
  uint64_t lanes[25];
  uint32_t i;
  uint32_t pos = 0U;
  uint32_t lane_idx;
  uint32_t shift;

  for (i = 0U; i < 25U; i = i + 1U) {
    lanes[i] = 0ULL;
  }

  /*@ slevel 0; */
  for (i = 0U; i < msg_len; i = i + 1U) {
    lane_idx = pos / 8U;
    shift = 8U * (pos % 8U);
    if (lane_idx < 25U) {
      lanes[lane_idx] = lanes[lane_idx] ^ ((uint64_t)msg[i] << shift);
    }
    pos = pos + 1U;
    if (pos >= rate) {
      certc_keccak_f1600(lanes);
      pos = 0U;
    }
  }

  lane_idx = pos / 8U;
  shift = 8U * (pos % 8U);
  if (lane_idx < 25U) {
    lanes[lane_idx] = lanes[lane_idx] ^ ((uint64_t)ds << shift);
  }

  lane_idx = (rate - 1U) / 8U;
  shift = 8U * ((rate - 1U) % 8U);
  if (lane_idx < 25U) {
    lanes[lane_idx] = lanes[lane_idx] ^ (0x80ULL << shift);
  }

  certc_keccak_f1600(lanes);

  pos = 0U;
  /*@ slevel 0; */
  for (i = 0U; i < out_len; i = i + 1U) {
    if (pos >= rate) {
      certc_keccak_f1600(lanes);
      pos = 0U;
    }
    lane_idx = pos / 8U;
    shift = 8U * (pos % 8U);
    if (lane_idx < 25U) {
      out[i] = (uint8_t)((lanes[lane_idx] >> shift) & 0xFFULL);
    }
    pos = pos + 1U;
  }
}

static uint32_t fnv1a_bytes(uint32_t h, const uint8_t *buf, uint32_t len) {
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < len; i = i + 1U) {
    h = (h ^ (uint32_t)buf[i]) * 16777619U;
  }
  return h;
}

static uint32_t fnv1a_i16(uint32_t h, const int16_t *buf, uint32_t len) {
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < len; i = i + 1U) {
    uint16_t u = (uint16_t)buf[i];
    h = (h ^ (uint32_t)(u & 0xFFU)) * 16777619U;
    h = (h ^ (uint32_t)((u >> 8U) & 0xFFU)) * 16777619U;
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
  static const uint8_t ABC[3] = { 0x61U, 0x62U, 0x63U };
  static const uint8_t EXP_SHA3_256_ABC[32] = {
    0x3aU, 0x98U, 0x5dU, 0xa7U, 0x4fU, 0xe2U, 0x25U, 0xb2U,
    0x04U, 0x5cU, 0x17U, 0x2dU, 0x6bU, 0xd3U, 0x90U, 0xbdU,
    0x85U, 0x5fU, 0x08U, 0x6eU, 0x3eU, 0x9dU, 0x52U, 0x5bU,
    0x46U, 0xbfU, 0xe2U, 0x45U, 0x11U, 0x43U, 0x15U, 0x32U
  };
  static const uint8_t EXP_SHAKE256_ABC[32] = {
    0x48U, 0x33U, 0x66U, 0x60U, 0x13U, 0x60U, 0xa8U, 0x77U,
    0x1cU, 0x68U, 0x63U, 0x08U, 0x0cU, 0xc4U, 0x11U, 0x4dU,
    0x8dU, 0xb4U, 0x45U, 0x30U, 0xf8U, 0xf1U, 0xe1U, 0xeeU,
    0x4fU, 0x94U, 0xeaU, 0x37U, 0xe7U, 0x8bU, 0x57U, 0x39U
  };

  int16_t poly_a[256];
  int16_t poly_b[256];
  int16_t poly_a_orig[256];
  int16_t poly_prod[256];
  int16_t poly_dec[256];
  int16_t cbd_poly[256];
  uint8_t enc12[384];
  uint8_t cbd_buf[128];
  uint8_t hash_out[64];
  uint8_t ct_a[32];
  uint8_t ct_b[32];
  uint8_t ct_sel[32];
  uint32_t digest = 2166136261U;
  uint32_t i;
  int32_t ek_sz;

  zero_i16(poly_a, 256U);
  zero_i16(poly_b, 256U);
  zero_i16(poly_a_orig, 256U);
  zero_i16(poly_prod, 256U);
  zero_i16(poly_dec, 256U);
  zero_i16(cbd_poly, 256U);
  zero_u8_384(enc12);
  zero_u8(cbd_buf, 128U);
  zero_u8(hash_out, 64U);
  zero_u8(ct_a, 32U);
  zero_u8(ct_b, 32U);
  zero_u8(ct_sel, 32U);

  /* 1. Pure scalar helper check */
  ek_sz = mlkem1024_ek_size_bytes(4);
  if (ek_sz != 1568) {
    return 1;
  }

  /* 2. Montgomery / Barrett / freeze checks */
  /*@ slevel 0; */
  for (i = 0U; i < 256U; i = i + 1U) {
    int16_t x = (int16_t)((i * 197U + 13U) % 3329U);
    int16_t m = certc_fqmul(x, 2285);
    int16_t f = certc_freeze(m);
    if (f != x) {
      return 2;
    }
    poly_a[i] = x;
    poly_a_orig[i] = x;
    poly_b[i] = 0;
  }
  /* poly_b = 1 + 2*X (simple schoolbook check) */
  poly_b[0] = 1;
  poly_b[1] = 2;

  /* 3. NTT / InvNTT round-trip */
  certc_ntt(poly_a);
  certc_invntt(poly_a);
  /*@ slevel 0; */
  for (i = 0U; i < 256U; i = i + 1U) {
    poly_a[i] = certc_freeze(poly_a[i]);
    if (poly_a[i] != poly_a_orig[i]) {
      return 3;
    }
  }

  /* 4. BaseCaseMultiply via NTT(a) o NTT(b) == a * (1 + 2*X) mod (X^256 + 1) */
  certc_ntt(poly_a);
  certc_ntt(poly_b);
  certc_poly_basemul(poly_prod, poly_a, poly_b);
  certc_invntt(poly_prod);
  /*@ slevel 0; */
  for (i = 0U; i < 256U; i = i + 1U) {
    int32_t expected;
    int16_t got = certc_freeze(poly_prod[i]);
    if (i == 0U) {
      expected = (int32_t)poly_a_orig[0] - 2 * (int32_t)poly_a_orig[255];
    } else {
      expected = (int32_t)poly_a_orig[i] + 2 * (int32_t)poly_a_orig[i - 1U];
    }
    if (got != certc_freeze((int16_t)expected)) {
      return 4;
    }
    poly_prod[i] = got;
  }
  digest = fnv1a_i16(digest, poly_prod, 256U);

  /* 5. Division-free Compress_1/5/11 and Decompress_1/5/11 parity */
  /*@ slevel 0; */
  for (i = 0U; i < 3329U; i = i + 1U) {
    uint16_t c1 = certc_compress_d((int16_t)i, 1U);
    uint16_t c5 = certc_compress_d((int16_t)i, 5U);
    uint16_t c11 = certc_compress_d((int16_t)i, 11U);
    uint32_t e1 = ((i * 2U + 1664U) / 3329U) & 1U;
    uint32_t e5 = ((i * 32U + 1664U) / 3329U) & 31U;
    uint32_t e11 = ((i * 2048U + 1664U) / 3329U) & 2047U;
    int16_t d1 = certc_decompress_d(c1, 1U);
    int16_t d5 = certc_decompress_d(c5, 5U);
    int16_t d11 = certc_decompress_d(c11, 11U);
    if ((uint32_t)c1 != e1) {
      return 5;
    }
    if ((uint32_t)c5 != e5) {
      return 6;
    }
    if ((uint32_t)c11 != e11) {
      return 7;
    }
    if (d1 < 0) {
      return 8;
    }
    if (d1 >= 3329) {
      return 8;
    }
    if (d5 < 0) {
      return 9;
    }
    if (d5 >= 3329) {
      return 9;
    }
    if (d11 < 0) {
      return 10;
    }
    if (d11 >= 3329) {
      return 10;
    }
    digest = (digest ^ (uint32_t)c11) * 16777619U;
  }

  /* 6. ByteEncode_12 / ByteDecode_12_strict round-trip & invalid coeff rejection */
  certc_byte_encode_12(poly_prod, enc12);
  if (certc_byte_decode_12_strict(enc12, poly_dec) != 0) {
    return 11;
  }
  /*@ slevel 0; */
  for (i = 0U; i < 256U; i = i + 1U) {
    if (poly_dec[i] != poly_prod[i]) {
      return 12;
    }
  }
  digest = fnv1a_bytes(digest, enc12, 384U);

  /* Corrupt coeff 0 to 3329 (0xD01) and verify rejection */
  enc12[0] = 0x01U;
  enc12[1] = (uint8_t)((enc12[1] & 0xF0U) | 0x0DU);
  if (certc_byte_decode_12_strict(enc12, poly_dec) != -1) {
    return 13;
  }

  /* 7. SamplePolyCBD_2 */
  /*@ slevel 0; */
  for (i = 0U; i < 128U; i = i + 1U) {
    cbd_buf[i] = (uint8_t)((i * 37U + 3U) & 0xFFU);
  }
  certc_sample_poly_cbd2(cbd_buf, cbd_poly);
  if (cbd_poly[0] != 2) {
    return 14;
  }
  /*@ slevel 0; */
  for (i = 0U; i < 256U; i = i + 1U) {
    if (cbd_poly[i] < -2) {
      return 15;
    }
    if (cbd_poly[i] > 2) {
      return 15;
    }
  }
  digest = fnv1a_i16(digest, cbd_poly, 256U);

  /* 8. Branchless ct_memeq, ct_cmov, and secure_zero */
  /*@ slevel 0; */
  for (i = 0U; i < 32U; i = i + 1U) {
    ct_a[i] = (uint8_t)(0xA0U + i);
    ct_b[i] = (uint8_t)(0x50U + i);
  }
  certc_ct_cmov(ct_sel, ct_a, ct_b, 32U, 1U);
  if (certc_ct_memeq(ct_sel, ct_a, 32U) != 1U) {
    return 16;
  }
  certc_ct_cmov(ct_sel, ct_a, ct_b, 32U, 0U);
  if (certc_ct_memeq(ct_sel, ct_b, 32U) != 1U) {
    return 17;
  }
  if (certc_ct_memeq(ct_a, ct_b, 32U) != 0U) {
    return 18;
  }
  digest = fnv1a_bytes(digest, ct_sel, 32U);
  zero_u8(ct_sel, 32U);
  /*@ slevel 0; */
  for (i = 0U; i < 32U; i = i + 1U) {
    if (ct_sel[i] != 0U) {
      return 19;
    }
  }

  /* 9. Keccak-f[1600] / SHA3-256 & SHAKE256 round-trip */
  certc_keccak_sponge(136U, 0x06U, ABC, 3U, hash_out, 32U);
  if (certc_ct_memeq(hash_out, EXP_SHA3_256_ABC, 32U) != 1U) {
    return 20;
  }
  digest = fnv1a_bytes(digest, hash_out, 32U);

  certc_keccak_sponge(136U, 0x1FU, ABC, 3U, hash_out, 32U);
  if (certc_ct_memeq(hash_out, EXP_SHAKE256_ABC, 32U) != 1U) {
    return 21;
  }
  digest = fnv1a_bytes(digest, hash_out, 32U);

  if (digest != 0x3bc7e905U) {
    return 22;
  }
  emit_hex32(digest);
  return 0;
}
