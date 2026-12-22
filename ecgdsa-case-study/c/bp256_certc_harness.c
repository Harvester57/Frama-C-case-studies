/* fc-certc Translation-Validation & 3-Architecture Certification Harness for
 * BSI TR-03111 v2.10 ECGDSA over RFC 5639 brainpoolP256r1.
 *
 * Self-contained pointer/array (uint32_t[8]) ISO C99 companion to
 * c/bp256_{field,scalar,curve,ecgdsa}.c with ZERO struct-by-value passing and
 * ZERO short-circuit || / && inside if statements. Exercises brainpoolP256r1
 * F_p / F_n CIOS Montgomery arithmetic, Renes-Costello-Batina (RCB) 2016
 * Algorithm 1 arbitrary-a complete projective curve addition, constant-time
 * scalar multiplication, ECGDSA public-key derivation (P'_A = [d^-1]G),
 * zero-inversion ECGDSA signing (s = (k*r - e)*d mod n), and ECGDSA
 * verification ([u1]G + [u2]P'_A) on the manifest KAT1 vector under
 * Frama-C Eva + Rocq CilClightBridge_core + CertifiedEvaChecker + CompCert 3.18.
 */
#include <stdint.h>

/*@ assigns \nothing; */
extern int putchar(int c);

/* Manifest KAT1 SHA-256("BSI TR-03111 ECGDSA brainpoolP256r1 test vector 1") */
static const uint8_t CERTC_KAT_DIGEST[32] = {
  0xa5U, 0x6eU, 0x21U, 0xe2U, 0xa0U, 0xbbU, 0xf2U, 0x4dU,
  0x87U, 0x17U, 0x08U, 0x23U, 0x1aU, 0x64U, 0xc5U, 0x62U,
  0xe8U, 0xbfU, 0x9aU, 0x1eU, 0xc1U, 0xdeU, 0xb6U, 0x61U,
  0x1bU, 0xb0U, 0x12U, 0x07U, 0xdfU, 0x45U, 0x33U, 0x5cU
};

/* Pure scalar helper verified by Rocq CertifiedEvaChecker post-fixpoint check */
int32_t bp256_limb_budget(int32_t limbs) {
  int32_t bits = limbs * 32;
  int32_t steps = bits + 1;
  return steps;
}

static void load_p(uint32_t out[8]) {
  out[0] = 0x1f6e5377U; out[1] = 0x2013481dU; out[2] = 0xd5262028U; out[3] = 0x6e3bf623U;
  out[4] = 0x9d838d72U; out[5] = 0x3e660a90U; out[6] = 0xa1eea9bcU; out[7] = 0xa9fb57dbU;
}

static void load_pm2(uint32_t out[8]) {
  out[0] = 0x1f6e5375U; out[1] = 0x2013481dU; out[2] = 0xd5262028U; out[3] = 0x6e3bf623U;
  out[4] = 0x9d838d72U; out[5] = 0x3e660a90U; out[6] = 0xa1eea9bcU; out[7] = 0xa9fb57dbU;
}

static void load_p_r(uint32_t out[8]) {
  out[0] = 0xe091ac89U; out[1] = 0xdfecb7e2U; out[2] = 0x2ad9dfd7U; out[3] = 0x91c409dcU;
  out[4] = 0x627c728dU; out[5] = 0xc199f56fU; out[6] = 0x5e115643U; out[7] = 0x5604a824U;
}

static void load_p_r2(uint32_t out[8]) {
  out[0] = 0xa6465b6cU; out[1] = 0x8cfedf7bU; out[2] = 0x614d4f4dU; out[3] = 0x5cce4c26U;
  out[4] = 0x6b1ac807U; out[5] = 0xa1ecdacdU; out[6] = 0xe5957fa8U; out[7] = 0x4717aa21U;
}

static void load_n(uint32_t out[8]) {
  out[0] = 0x974856a7U; out[1] = 0x901e0e82U; out[2] = 0xb561a6f7U; out[3] = 0x8c397aa3U;
  out[4] = 0x9d838d71U; out[5] = 0x3e660a90U; out[6] = 0xa1eea9bcU; out[7] = 0xa9fb57dbU;
}

static void load_nm2(uint32_t out[8]) {
  out[0] = 0x974856a5U; out[1] = 0x901e0e82U; out[2] = 0xb561a6f7U; out[3] = 0x8c397aa3U;
  out[4] = 0x9d838d71U; out[5] = 0x3e660a90U; out[6] = 0xa1eea9bcU; out[7] = 0xa9fb57dbU;
}

static void load_n_r(uint32_t out[8]) {
  out[0] = 0x68b7a959U; out[1] = 0x6fe1f17dU; out[2] = 0x4a9e5908U; out[3] = 0x73c6855cU;
  out[4] = 0x627c728eU; out[5] = 0xc199f56fU; out[6] = 0x5e115643U; out[7] = 0x5604a824U;
}

static void load_n_r2(uint32_t out[8]) {
  out[0] = 0x3312fca6U; out[1] = 0xe1d8d8deU; out[2] = 0x1134e4a0U; out[3] = 0xf35d176aU;
  out[4] = 0x6c815cb0U; out[5] = 0x9b7f25e7U; out[6] = 0xc3236762U; out[7] = 0x0b25f1b9U;
}

static void load_a(uint32_t out[8]) {
  out[0] = 0xf330b5d9U; out[1] = 0xe94a4b44U; out[2] = 0x26dc5c6cU; out[3] = 0xfb8055c1U;
  out[4] = 0x417affe7U; out[5] = 0xeef67530U; out[6] = 0xfc2c3057U; out[7] = 0x7d5a0975U;
}

static void load_b(uint32_t out[8]) {
  out[0] = 0xff8c07b6U; out[1] = 0x6bccdc18U; out[2] = 0x5cf7e1ceU; out[3] = 0x95841629U;
  out[4] = 0xbbd77cbfU; out[5] = 0xf330b5d9U; out[6] = 0xe94a4b44U; out[7] = 0x26dc5c6cU;
}

static void load_b3(uint32_t out[8]) {
  out[0] = 0xfea41722U; out[1] = 0x4366944aU; out[2] = 0x16e7a56bU; out[3] = 0xc08c427cU;
  out[4] = 0x3386763eU; out[5] = 0xd992218dU; out[6] = 0xbbdee1ceU; out[7] = 0x74951546U;
}

static void load_gx(uint32_t out[8]) {
  out[0] = 0x9ace3262U; out[1] = 0x3a4453bdU; out[2] = 0xe3bd23c2U; out[3] = 0xb9de27e1U;
  out[4] = 0xfc81b7afU; out[5] = 0x2c4b482fU; out[6] = 0xcb7e57cbU; out[7] = 0x8bd2aeb9U;
}

static void load_gy(uint32_t out[8]) {
  out[0] = 0x2f046997U; out[1] = 0x5c1d54c7U; out[2] = 0x2ded8e54U; out[3] = 0xc2774513U;
  out[4] = 0x14611dc9U; out[5] = 0x97f8461aU; out[6] = 0xc3dac4fdU; out[7] = 0x547ef835U;
}

static void load_one(uint32_t out[8]) {
  out[0] = 1U; out[1] = 0U; out[2] = 0U; out[3] = 0U;
  out[4] = 0U; out[5] = 0U; out[6] = 0U; out[7] = 0U;
}

static void load_kat_d(uint32_t out[8]) {
  out[0] = 0xb87d1c0dU; out[1] = 0x9ca89b2aU; out[2] = 0x452f4e12U; out[3] = 0x8e35a3a0U;
  out[4] = 0xa3c59919U; out[5] = 0x1d5901beU; out[6] = 0xcfbe3861U; out[7] = 0x048573d3U;
}

static void load_kat_k(uint32_t out[8]) {
  out[0] = 0xa60d9da7U; out[1] = 0xb1dc4893U; out[2] = 0x853b8c97U; out[3] = 0x73d6305cU;
  out[4] = 0xa614170cU; out[5] = 0x62166831U; out[6] = 0x586ec702U; out[7] = 0x5f7b3be0U;
}

static void load_kat_r(uint32_t out[8]) {
  out[0] = 0x9649fd9eU; out[1] = 0xd7f5994dU; out[2] = 0x559998d4U; out[3] = 0x7c99d32dU;
  out[4] = 0xd9f066c0U; out[5] = 0x55dc6c6bU; out[6] = 0x9a0a16dcU; out[7] = 0x285c09e9U;
}

static void load_kat_s(uint32_t out[8]) {
  out[0] = 0x13880d87U; out[1] = 0xd60087c0U; out[2] = 0xad99acf4U; out[3] = 0xeae7a65fU;
  out[4] = 0x7c203b61U; out[5] = 0x36026868U; out[6] = 0xfb4701caU; out[7] = 0x9e37e7ddU;
}

static void load_kat_px(uint32_t out[8]) {
  out[0] = 0x63897b38U; out[1] = 0x7e10aec2U; out[2] = 0x3b611484U; out[3] = 0xe1bb8f3dU;
  out[4] = 0xe6b9ccbcU; out[5] = 0xafcd73c8U; out[6] = 0x39300852U; out[7] = 0x00c9d1bbU;
}

static void load_kat_py(uint32_t out[8]) {
  out[0] = 0x63d62ddeU; out[1] = 0xba44899bU; out[2] = 0xdedfaa45U; out[3] = 0xe3f8abadU;
  out[4] = 0xdca0c8a6U; out[5] = 0xb75a5324U; out[6] = 0xe9358193U; out[7] = 0x5b78a371U;
}

static void limbs_zero(uint32_t out[8]) {
  int32_t i;
  for (i = 0; i < 8; i = i + 1) {
    out[i] = 0U;
  }
}

static void limbs_copy(const uint32_t a[8], uint32_t out[8]) {
  int32_t i;
  for (i = 0; i < 8; i = i + 1) {
    out[i] = a[i];
  }
}

static uint32_t limbs_eq(const uint32_t a[8], const uint32_t b[8]) {
  uint32_t diff = 0U;
  int32_t i;
  for (i = 0; i < 8; i = i + 1) {
    diff = diff | (a[i] ^ b[i]);
  }
  if (diff == 0U) {
    return 1U;
  }
  return 0U;
}

static uint32_t limbs_is_zero(const uint32_t a[8]) {
  uint32_t acc = 0U;
  int32_t i;
  for (i = 0; i < 8; i = i + 1) {
    acc = acc | a[i];
  }
  if (acc == 0U) {
    return 1U;
  }
  return 0U;
}

static void limbs_cmov(uint32_t dst[8], const uint32_t src[8], uint32_t cond) {
  uint32_t mask = 0U - (cond & 1U);
  int32_t i;
  for (i = 0; i < 8; i = i + 1) {
    uint32_t diff = dst[i] ^ src[i];
    dst[i] = dst[i] ^ (diff & mask);
  }
}

static uint32_t limbs_get_bit(const uint32_t a[8], uint32_t bit_idx) {
  uint32_t limb_i = (bit_idx >> 5U) & 7U;
  uint32_t sh = bit_idx & 31U;
  return (a[limb_i] >> sh) & 1U;
}

static void mod_add(const uint32_t a[8], const uint32_t b[8],
                    const uint32_t m[8], uint32_t out[8]) {
  uint32_t sum[8];
  uint32_t sub[8];
  uint64_t carry = 0ULL;
  uint64_t borrow = 0ULL;
  uint32_t ge_m = 0U;
  int32_t i;

  limbs_zero(sum);
  limbs_zero(sub);

  for (i = 0; i < 8; i = i + 1) {
    uint64_t s = (uint64_t)a[i] + (uint64_t)b[i] + carry;
    sum[i] = (uint32_t)(s & 0xFFFFFFFFULL);
    carry = s >> 32U;
  }
  for (i = 0; i < 8; i = i + 1) {
    uint64_t lhs = (uint64_t)sum[i];
    uint64_t rhs = (uint64_t)m[i] + borrow;
    sub[i] = (uint32_t)((lhs - rhs) & 0xFFFFFFFFULL);
    if (lhs < rhs) {
      borrow = 1ULL;
    } else {
      borrow = 0ULL;
    }
  }
  if (carry != 0ULL) {
    ge_m = 1U;
  }
  if (borrow == 0ULL) {
    ge_m = 1U;
  }
  for (i = 0; i < 8; i = i + 1) {
    if (ge_m != 0U) {
      out[i] = sub[i];
    } else {
      out[i] = sum[i];
    }
  }
}

static void mod_sub(const uint32_t a[8], const uint32_t b[8],
                    const uint32_t m[8], uint32_t out[8]) {
  uint32_t diff[8];
  uint32_t adj[8];
  uint64_t borrow = 0ULL;
  uint64_t carry = 0ULL;
  int32_t i;

  limbs_zero(diff);
  limbs_zero(adj);

  for (i = 0; i < 8; i = i + 1) {
    uint64_t lhs = (uint64_t)a[i];
    uint64_t rhs = (uint64_t)b[i] + borrow;
    diff[i] = (uint32_t)((lhs - rhs) & 0xFFFFFFFFULL);
    if (lhs < rhs) {
      borrow = 1ULL;
    } else {
      borrow = 0ULL;
    }
  }
  for (i = 0; i < 8; i = i + 1) {
    uint64_t s = (uint64_t)diff[i] + (uint64_t)m[i] + carry;
    adj[i] = (uint32_t)(s & 0xFFFFFFFFULL);
    carry = s >> 32U;
  }
  for (i = 0; i < 8; i = i + 1) {
    if (borrow != 0ULL) {
      out[i] = adj[i];
    } else {
      out[i] = diff[i];
    }
  }
}

static void mod_mont_mul(const uint32_t a[8], const uint32_t b[8],
                         const uint32_t m[8], uint32_t m0inv,
                         uint32_t out[8]) {
  uint32_t t[10];
  uint32_t sub[8];
  uint64_t borrow = 0ULL;
  uint32_t ge_m = 0U;
  int32_t i;
  int32_t j;

  for (i = 0; i < 10; i = i + 1) {
    t[i] = 0U;
  }
  limbs_zero(sub);

  /*@ slevel 0; */
  for (i = 0; i < 8; i = i + 1) {
    uint64_t carry = 0ULL;
    uint64_t ai = (uint64_t)a[i];
    uint32_t q;
    uint64_t carry2;

    for (j = 0; j < 8; j = j + 1) {
      uint64_t prod = ai * (uint64_t)b[j] + (uint64_t)t[j] + carry;
      t[j] = (uint32_t)(prod & 0xFFFFFFFFULL);
      carry = prod >> 32U;
    }
    carry = carry + (uint64_t)t[8];
    t[8] = (uint32_t)(carry & 0xFFFFFFFFULL);
    t[9] = (uint32_t)(carry >> 32U);

    q = (uint32_t)(t[0] * m0inv);
    carry2 = ((uint64_t)t[0] + (uint64_t)q * (uint64_t)m[0]) >> 32U;
    for (j = 1; j < 8; j = j + 1) {
      uint64_t sum = (uint64_t)t[j] + (uint64_t)q * (uint64_t)m[j] + carry2;
      t[j - 1] = (uint32_t)(sum & 0xFFFFFFFFULL);
      carry2 = sum >> 32U;
    }
    carry2 = carry2 + (uint64_t)t[8];
    t[7] = (uint32_t)(carry2 & 0xFFFFFFFFULL);
    t[8] = (uint32_t)((carry2 >> 32U) + (uint64_t)t[9]);
    t[9] = 0U;
  }

  for (i = 0; i < 8; i = i + 1) {
    uint64_t lhs = (uint64_t)t[i];
    uint64_t rhs = (uint64_t)m[i] + borrow;
    sub[i] = (uint32_t)((lhs - rhs) & 0xFFFFFFFFULL);
    if (lhs < rhs) {
      borrow = 1ULL;
    } else {
      borrow = 0ULL;
    }
  }
  if (t[8] != 0U) {
    ge_m = 1U;
  }
  if (borrow == 0ULL) {
    ge_m = 1U;
  }
  for (i = 0; i < 8; i = i + 1) {
    if (ge_m != 0U) {
      out[i] = sub[i];
    } else {
      out[i] = t[i];
    }
  }
}

static void mod_reduce_once(const uint32_t a[8], const uint32_t m[8],
                            uint32_t out[8]) {
  uint32_t sub[8];
  uint64_t borrow = 0ULL;
  int32_t i;

  limbs_zero(sub);
  for (i = 0; i < 8; i = i + 1) {
    uint64_t lhs = (uint64_t)a[i];
    uint64_t rhs = (uint64_t)m[i] + borrow;
    sub[i] = (uint32_t)((lhs - rhs) & 0xFFFFFFFFULL);
    if (lhs < rhs) {
      borrow = 1ULL;
    } else {
      borrow = 0ULL;
    }
  }
  for (i = 0; i < 8; i = i + 1) {
    if (borrow == 0ULL) {
      out[i] = sub[i];
    } else {
      out[i] = a[i];
    }
  }
}

static void bytes32_to_sc(const uint8_t in[32], const uint32_t n_mod[8],
                          uint32_t out[8]) {
  uint32_t raw[8];
  int32_t i;
  limbs_zero(raw);
  for (i = 0; i < 8; i = i + 1) {
    int32_t off = (7 - i) * 4;
    uint32_t w = ((uint32_t)in[off + 0] << 24U) |
                 ((uint32_t)in[off + 1] << 16U) |
                 ((uint32_t)in[off + 2] << 8U) |
                 ((uint32_t)in[off + 3]);
    raw[i] = w;
  }
  mod_reduce_once(raw, n_mod, out);
}

static void fe_mul_mont(const uint32_t a[8], const uint32_t b[8],
                        const uint32_t p_mod[8], uint32_t out[8]) {
  mod_mont_mul(a, b, p_mod, 0xCEFD89B9U, out);
}

static void fe_to_mont(const uint32_t a[8], const uint32_t p_mod[8],
                       const uint32_t p_r2[8], uint32_t out[8]) {
  fe_mul_mont(a, p_r2, p_mod, out);
}

static void fe_from_mont(const uint32_t a[8], const uint32_t p_mod[8],
                         const uint32_t one[8], uint32_t out[8]) {
  fe_mul_mont(a, one, p_mod, out);
}

static void fe_mul(const uint32_t a[8], const uint32_t b[8],
                   const uint32_t p_mod[8], const uint32_t p_r2[8],
                   uint32_t out[8]) {
  uint32_t t[8];
  limbs_zero(t);
  fe_mul_mont(a, b, p_mod, t);
  fe_mul_mont(t, p_r2, p_mod, out);
}

static void fe_inv(const uint32_t a[8], const uint32_t p_mod[8],
                   const uint32_t pm2[8], const uint32_t p_r[8],
                   const uint32_t p_r2[8], const uint32_t one[8],
                   uint32_t out[8]) {
  uint32_t base[8];
  uint32_t acc[8];
  uint32_t sq[8];
  uint32_t prod[8];
  int32_t i;

  limbs_zero(base);
  limbs_zero(acc);
  limbs_zero(sq);
  limbs_zero(prod);

  fe_to_mont(a, p_mod, p_r2, base);
  limbs_copy(p_r, acc);

  /*@ slevel 0; */
  for (i = 255; i >= 0; i = i - 1) {
    uint32_t bit = limbs_get_bit(pm2, (uint32_t)i);
    fe_mul_mont(acc, acc, p_mod, sq);
    fe_mul_mont(sq, base, p_mod, prod);
    limbs_copy(sq, acc);
    limbs_cmov(acc, prod, bit);
  }
  fe_from_mont(acc, p_mod, one, out);
}

static void sc_mul(const uint32_t a[8], const uint32_t b[8],
                   const uint32_t n_mod[8], const uint32_t n_r2[8],
                   uint32_t out[8]) {
  uint32_t t[8];
  limbs_zero(t);
  mod_mont_mul(a, b, n_mod, 0xCBB40EE9U, t);
  mod_mont_mul(t, n_r2, n_mod, 0xCBB40EE9U, out);
}

static void sc_inv(const uint32_t a[8], const uint32_t n_mod[8],
                   const uint32_t nm2[8], const uint32_t n_r[8],
                   const uint32_t n_r2[8], const uint32_t one[8],
                   uint32_t out[8]) {
  uint32_t base[8];
  uint32_t acc[8];
  uint32_t sq[8];
  uint32_t prod[8];
  int32_t i;

  limbs_zero(base);
  limbs_zero(acc);
  limbs_zero(sq);
  limbs_zero(prod);

  mod_mont_mul(a, n_r2, n_mod, 0xCBB40EE9U, base);
  limbs_copy(n_r, acc);

  /*@ slevel 0; */
  for (i = 255; i >= 0; i = i - 1) {
    uint32_t bit = limbs_get_bit(nm2, (uint32_t)i);
    mod_mont_mul(acc, acc, n_mod, 0xCBB40EE9U, sq);
    mod_mont_mul(sq, base, n_mod, 0xCBB40EE9U, prod);
    limbs_copy(sq, acc);
    limbs_cmov(acc, prod, bit);
  }
  mod_mont_mul(acc, one, n_mod, 0xCBB40EE9U, out);
}

/* Complete homogeneous projective addition in Montgomery domain (RCB 2016 Alg 1, arbitrary a) */
static void ec_rcb_add_mont(const uint32_t x1[8], const uint32_t y1[8],
                            const uint32_t z1[8], const uint32_t x2[8],
                            const uint32_t y2[8], const uint32_t z2[8],
                            const uint32_t p_mod[8], const uint32_t a_m[8],
                            const uint32_t b3_m[8],
                            uint32_t ox[8], uint32_t oy[8], uint32_t oz[8]) {
  uint32_t t0[8];
  uint32_t t1[8];
  uint32_t t2[8];
  uint32_t t3[8];
  uint32_t t4[8];
  uint32_t t5[8];
  uint32_t x3[8];
  uint32_t y3[8];
  uint32_t z3[8];
  uint32_t u0[8];
  uint32_t u1[8];

  limbs_zero(t0);
  limbs_zero(t1);
  limbs_zero(t2);
  limbs_zero(t3);
  limbs_zero(t4);
  limbs_zero(t5);
  limbs_zero(x3);
  limbs_zero(y3);
  limbs_zero(z3);
  limbs_zero(u0);
  limbs_zero(u1);

  fe_mul_mont(x1, x2, p_mod, t0);
  fe_mul_mont(y1, y2, p_mod, t1);
  fe_mul_mont(z1, z2, p_mod, t2);
  mod_add(x1, y1, p_mod, t3);
  mod_add(x2, y2, p_mod, t4);
  fe_mul_mont(t3, t4, p_mod, t3);
  mod_add(t0, t1, p_mod, t4);
  mod_sub(t3, t4, p_mod, t3);
  mod_add(x1, z1, p_mod, t4);
  mod_add(x2, z2, p_mod, t5);
  fe_mul_mont(t4, t5, p_mod, t4);
  mod_add(t0, t2, p_mod, t5);
  mod_sub(t4, t5, p_mod, t4);
  mod_add(y1, z1, p_mod, t5);
  mod_add(y2, z2, p_mod, x3);
  fe_mul_mont(t5, x3, p_mod, t5);
  mod_add(t1, t2, p_mod, x3);
  mod_sub(t5, x3, p_mod, t5);
  fe_mul_mont(a_m, t4, p_mod, z3);
  fe_mul_mont(b3_m, t2, p_mod, x3);
  mod_add(x3, z3, p_mod, z3);
  mod_sub(t1, z3, p_mod, x3);
  mod_add(t1, z3, p_mod, z3);
  fe_mul_mont(x3, z3, p_mod, y3);
  mod_add(t0, t0, p_mod, t1);
  mod_add(t1, t0, p_mod, t1);
  fe_mul_mont(a_m, t2, p_mod, u0);
  fe_mul_mont(b3_m, t4, p_mod, t4);
  mod_add(t1, u0, p_mod, t1);
  mod_sub(t0, u0, p_mod, u1);
  fe_mul_mont(a_m, u1, p_mod, u1);
  mod_add(t4, u1, p_mod, t4);
  fe_mul_mont(t1, t4, p_mod, u0);
  mod_add(y3, u0, p_mod, oy);
  fe_mul_mont(t5, t4, p_mod, u0);
  fe_mul_mont(t3, x3, p_mod, u1);
  mod_sub(u1, u0, p_mod, ox);
  fe_mul_mont(t3, t1, p_mod, u0);
  fe_mul_mont(t5, z3, p_mod, u1);
  mod_add(u1, u0, p_mod, oz);
}

/* Constant-time 256-step scalar multiplication over affine base point (px, py) */
static void ec_mult_ct_aff(const uint32_t scalar[8], const uint32_t px[8],
                           const uint32_t py[8], const uint32_t p_mod[8],
                           const uint32_t p_r[8], const uint32_t p_r2[8],
                           const uint32_t one[8], const uint32_t a_m[8],
                           const uint32_t b3_m[8],
                           uint32_t ox[8], uint32_t oy[8], uint32_t oz[8]) {
  uint32_t px_m[8];
  uint32_t py_m[8];
  uint32_t pz_m[8];
  uint32_t rx[8];
  uint32_t ry[8];
  uint32_t rz[8];
  uint32_t dx[8];
  uint32_t dy[8];
  uint32_t dz[8];
  uint32_t ax[8];
  uint32_t ay[8];
  uint32_t az[8];
  int32_t i;

  limbs_zero(px_m);
  limbs_zero(py_m);
  limbs_zero(pz_m);
  limbs_zero(rx);
  limbs_zero(ry);
  limbs_zero(rz);
  limbs_zero(dx);
  limbs_zero(dy);
  limbs_zero(dz);
  limbs_zero(ax);
  limbs_zero(ay);
  limbs_zero(az);

  fe_to_mont(px, p_mod, p_r2, px_m);
  fe_to_mont(py, p_mod, p_r2, py_m);
  limbs_copy(p_r, pz_m);
  limbs_copy(p_r, ry);

  /*@ slevel 0; */
  for (i = 255; i >= 0; i = i - 1) {
    uint32_t bit = limbs_get_bit(scalar, (uint32_t)i);
    ec_rcb_add_mont(rx, ry, rz, rx, ry, rz, p_mod, a_m, b3_m, dx, dy, dz);
    ec_rcb_add_mont(dx, dy, dz, px_m, py_m, pz_m, p_mod, a_m, b3_m, ax, ay, az);
    limbs_copy(dx, rx);
    limbs_copy(dy, ry);
    limbs_copy(dz, rz);
    limbs_cmov(rx, ax, bit);
    limbs_cmov(ry, ay, bit);
    limbs_cmov(rz, az, bit);
  }

  fe_from_mont(rx, p_mod, one, ox);
  fe_from_mont(ry, p_mod, one, oy);
  fe_from_mont(rz, p_mod, one, oz);
}

static uint32_t ec_hom_to_aff(const uint32_t hx[8], const uint32_t hy[8],
                              const uint32_t hz[8], const uint32_t p_mod[8],
                              const uint32_t pm2[8], const uint32_t p_r[8],
                              const uint32_t p_r2[8], const uint32_t one[8],
                              uint32_t ax[8], uint32_t ay[8]) {
  uint32_t zinv[8];
  limbs_zero(zinv);
  if (limbs_is_zero(hz) != 0U) {
    limbs_zero(ax);
    limbs_zero(ay);
    return 0U;
  }
  fe_inv(hz, p_mod, pm2, p_r, p_r2, one, zinv);
  fe_mul(hx, zinv, p_mod, p_r2, ax);
  fe_mul(hy, zinv, p_mod, p_r2, ay);
  return 1U;
}

static uint32_t ec_is_point_affine(const uint32_t x[8], const uint32_t y[8],
                                   const uint32_t p_mod[8],
                                   const uint32_t p_r2[8],
                                   const uint32_t a_val[8],
                                   const uint32_t b_val[8]) {
  uint32_t y2[8];
  uint32_t x2[8];
  uint32_t x3[8];
  uint32_t ax[8];
  uint32_t rhs[8];

  limbs_zero(y2);
  limbs_zero(x2);
  limbs_zero(x3);
  limbs_zero(ax);
  limbs_zero(rhs);

  fe_mul(y, y, p_mod, p_r2, y2);
  fe_mul(x, x, p_mod, p_r2, x2);
  fe_mul(x2, x, p_mod, p_r2, x3);
  fe_mul(a_val, x, p_mod, p_r2, ax);
  mod_add(x3, ax, p_mod, rhs);
  mod_add(rhs, b_val, p_mod, rhs);
  return limbs_eq(y2, rhs);
}

static uint32_t fnv1a_limbs(uint32_t h, const uint32_t a[8]) {
  int32_t i;
  for (i = 0; i < 8; i = i + 1) {
    uint32_t w = a[i];
    h = (h ^ (w & 0xFFU)) * 16777619U;
    h = (h ^ ((w >> 8U) & 0xFFU)) * 16777619U;
    h = (h ^ ((w >> 16U) & 0xFFU)) * 16777619U;
    h = (h ^ ((w >> 24U) & 0xFFU)) * 16777619U;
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
  uint32_t p_mod[8];
  uint32_t pm2[8];
  uint32_t p_r[8];
  uint32_t p_r2[8];
  uint32_t n_mod[8];
  uint32_t nm2[8];
  uint32_t n_r[8];
  uint32_t n_r2[8];
  uint32_t a_val[8];
  uint32_t b_val[8];
  uint32_t b3_val[8];
  uint32_t a_m[8];
  uint32_t b3_m[8];
  uint32_t gx[8];
  uint32_t gy[8];
  uint32_t one[8];
  uint32_t kat_d[8];
  uint32_t kat_k[8];
  uint32_t kat_r[8];
  uint32_t kat_s[8];
  uint32_t kat_px[8];
  uint32_t kat_py[8];

  uint32_t d_inv[8];
  uint32_t phx[8];
  uint32_t phy[8];
  uint32_t phz[8];
  uint32_t px[8];
  uint32_t py[8];
  uint32_t qhx[8];
  uint32_t qhy[8];
  uint32_t qhz[8];
  uint32_t qx[8];
  uint32_t qy[8];
  uint32_t r_sc[8];
  uint32_t e_sc[8];
  uint32_t kr[8];
  uint32_t kr_minus_e[8];
  uint32_t s_sc[8];
  uint32_t r_inv[8];
  uint32_t u1_sc[8];
  uint32_t u2_sc[8];
  uint32_t u1gx[8];
  uint32_t u1gy[8];
  uint32_t u1gz[8];
  uint32_t u2px[8];
  uint32_t u2py[8];
  uint32_t u2pz[8];
  uint32_t u1gx_m[8];
  uint32_t u1gy_m[8];
  uint32_t u1gz_m[8];
  uint32_t u2px_m[8];
  uint32_t u2py_m[8];
  uint32_t u2pz_m[8];
  uint32_t r1x_m[8];
  uint32_t r1y_m[8];
  uint32_t r1z_m[8];
  uint32_t r1x[8];
  uint32_t r1y[8];
  uint32_t r1z[8];
  uint32_t r1ax[8];
  uint32_t r1ay[8];
  uint32_t r1_sc[8];
  uint32_t digest = 2166136261U;
  int32_t budget;

  load_p(p_mod);
  load_pm2(pm2);
  load_p_r(p_r);
  load_p_r2(p_r2);
  load_n(n_mod);
  load_nm2(nm2);
  load_n_r(n_r);
  load_n_r2(n_r2);
  load_a(a_val);
  load_b(b_val);
  load_b3(b3_val);
  load_gx(gx);
  load_gy(gy);
  load_one(one);
  load_kat_d(kat_d);
  load_kat_k(kat_k);
  load_kat_r(kat_r);
  load_kat_s(kat_s);
  load_kat_px(kat_px);
  load_kat_py(kat_py);

  limbs_zero(a_m);
  limbs_zero(b3_m);
  limbs_zero(d_inv);
  limbs_zero(phx);
  limbs_zero(phy);
  limbs_zero(phz);
  limbs_zero(px);
  limbs_zero(py);
  limbs_zero(qhx);
  limbs_zero(qhy);
  limbs_zero(qhz);
  limbs_zero(qx);
  limbs_zero(qy);
  limbs_zero(r_sc);
  limbs_zero(e_sc);
  limbs_zero(kr);
  limbs_zero(kr_minus_e);
  limbs_zero(s_sc);
  limbs_zero(r_inv);
  limbs_zero(u1_sc);
  limbs_zero(u2_sc);
  limbs_zero(u1gx);
  limbs_zero(u1gy);
  limbs_zero(u1gz);
  limbs_zero(u2px);
  limbs_zero(u2py);
  limbs_zero(u2pz);
  limbs_zero(u1gx_m);
  limbs_zero(u1gy_m);
  limbs_zero(u1gz_m);
  limbs_zero(u2px_m);
  limbs_zero(u2py_m);
  limbs_zero(u2pz_m);
  limbs_zero(r1x_m);
  limbs_zero(r1y_m);
  limbs_zero(r1z_m);
  limbs_zero(r1x);
  limbs_zero(r1y);
  limbs_zero(r1z);
  limbs_zero(r1ax);
  limbs_zero(r1ay);
  limbs_zero(r1_sc);

  budget = bp256_limb_budget(8);
  if (budget != 257) {
    return 1;
  }

  fe_to_mont(a_val, p_mod, p_r2, a_m);
  fe_to_mont(b3_val, p_mod, p_r2, b3_m);

  /* 1. BSI TR-03111 ECGDSA public key derivation: P'_A = [d^-1]G */
  sc_inv(kat_d, n_mod, nm2, n_r, n_r2, one, d_inv);
  ec_mult_ct_aff(d_inv, gx, gy, p_mod, p_r, p_r2, one, a_m, b3_m, phx, phy, phz);
  if (ec_hom_to_aff(phx, phy, phz, p_mod, pm2, p_r, p_r2, one, px, py) == 0U) {
    return 2;
  }
  if (limbs_eq(px, kat_px) == 0U) {
    return 3;
  }
  if (limbs_eq(py, kat_py) == 0U) {
    return 4;
  }
  if (ec_is_point_affine(px, py, p_mod, p_r2, a_val, b_val) == 0U) {
    return 5;
  }

  /* 2. BSI TR-03111 ECGDSA pre-hashed signing (zero inversion): s = (k*r - e)*d mod n */
  ec_mult_ct_aff(kat_k, gx, gy, p_mod, p_r, p_r2, one, a_m, b3_m, qhx, qhy, qhz);
  if (ec_hom_to_aff(qhx, qhy, qhz, p_mod, pm2, p_r, p_r2, one, qx, qy) == 0U) {
    return 6;
  }
  mod_reduce_once(qx, n_mod, r_sc);
  bytes32_to_sc(CERTC_KAT_DIGEST, n_mod, e_sc);
  sc_mul(kat_k, r_sc, n_mod, n_r2, kr);
  mod_sub(kr, e_sc, n_mod, kr_minus_e);
  sc_mul(kr_minus_e, kat_d, n_mod, n_r2, s_sc);

  if (limbs_eq(r_sc, kat_r) == 0U) {
    return 7;
  }
  if (limbs_eq(s_sc, kat_s) == 0U) {
    return 8;
  }

  /* 3. BSI TR-03111 ECGDSA pre-hashed verification: R1 = [u1]G + [u2]P'_A */
  sc_inv(r_sc, n_mod, nm2, n_r, n_r2, one, r_inv);
  sc_mul(r_inv, e_sc, n_mod, n_r2, u1_sc);
  sc_mul(r_inv, s_sc, n_mod, n_r2, u2_sc);
  ec_mult_ct_aff(u1_sc, gx, gy, p_mod, p_r, p_r2, one, a_m, b3_m, u1gx, u1gy, u1gz);
  ec_mult_ct_aff(u2_sc, px, py, p_mod, p_r, p_r2, one, a_m, b3_m, u2px, u2py, u2pz);

  fe_to_mont(u1gx, p_mod, p_r2, u1gx_m);
  fe_to_mont(u1gy, p_mod, p_r2, u1gy_m);
  fe_to_mont(u1gz, p_mod, p_r2, u1gz_m);
  fe_to_mont(u2px, p_mod, p_r2, u2px_m);
  fe_to_mont(u2py, p_mod, p_r2, u2py_m);
  fe_to_mont(u2pz, p_mod, p_r2, u2pz_m);
  ec_rcb_add_mont(u1gx_m, u1gy_m, u1gz_m, u2px_m, u2py_m, u2pz_m,
                  p_mod, a_m, b3_m, r1x_m, r1y_m, r1z_m);
  fe_from_mont(r1x_m, p_mod, one, r1x);
  fe_from_mont(r1y_m, p_mod, one, r1y);
  fe_from_mont(r1z_m, p_mod, one, r1z);

  if (ec_hom_to_aff(r1x, r1y, r1z, p_mod, pm2, p_r, p_r2, one, r1ax, r1ay) == 0U) {
    return 9;
  }
  mod_reduce_once(r1ax, n_mod, r1_sc);
  if (limbs_eq(r1_sc, r_sc) == 0U) {
    return 10;
  }

  digest = fnv1a_limbs(digest, px);
  digest = fnv1a_limbs(digest, py);
  digest = fnv1a_limbs(digest, r_sc);
  digest = fnv1a_limbs(digest, s_sc);
  digest = fnv1a_limbs(digest, r1_sc);
  emit_hex32(digest);
  return 0;
}
