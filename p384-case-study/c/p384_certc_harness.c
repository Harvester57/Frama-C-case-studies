/* fc-certc Translation-Validation & 3-Architecture Certification Harness for
 * NIST P-384 (secp384r1) ECDSA.
 *
 * Self-contained pointer/array (uint32_t[12]) ISO C99 companion to
 * c/p384_{field,scalar,curve,ecdsa}.c with ZERO struct-by-value passing and
 * ZERO short-circuit || / && inside if statements. Exercises P-384 F_p / F_n
 * CIOS Montgomery arithmetic, Renes-Costello-Batina complete projective curve
 * addition, constant-time scalar multiplication, public-key derivation,
 * pre-hashed ECDSA signing, and ECDSA verification on the NSA Foundation
 * algorithms/ECDSA/tests/p384.cry vector under Frama-C Eva + Rocq
 * CilClightBridge_core + CertifiedEvaChecker + CompCert 3.18.
 */
#include <stdint.h>

/*@ assigns \nothing; */
extern int putchar(int c);

/* Foundation algorithms/ECDSA/tests/p384.cry precomputed SHA-384(M) */
static const uint8_t CERTC_KAT_DIGEST[48] = {
  0x31U, 0xa4U, 0x52U, 0xd6U, 0x16U, 0x4dU, 0x90U, 0x4bU,
  0xb5U, 0x72U, 0x4cU, 0x87U, 0x82U, 0x80U, 0x23U, 0x1eU,
  0xaeU, 0x70U, 0x5cU, 0x29U, 0xceU, 0x9dU, 0x4bU, 0xc7U,
  0xd5U, 0x8eU, 0x02U, 0x0eU, 0x10U, 0x85U, 0xf1U, 0x7eU,
  0xebU, 0xccU, 0x1aU, 0x38U, 0xf0U, 0xedU, 0x0bU, 0xf2U,
  0xb3U, 0x44U, 0xd8U, 0x1fU, 0xbdU, 0x89U, 0x68U, 0x25U
};

/* Pure scalar helper verified by Rocq CertifiedEvaChecker post-fixpoint check */
int32_t p384_limb_budget(int32_t limbs) {
  int32_t bits = limbs * 32;
  int32_t steps = bits + 1;
  return steps;
}

static void load_p(uint32_t out[12]) {
  out[0] = 0xffffffffU; out[1] = 0x00000000U; out[2] = 0x00000000U; out[3] = 0xffffffffU;
  out[4] = 0xfffffffeU; out[5] = 0xffffffffU; out[6] = 0xffffffffU; out[7] = 0xffffffffU;
  out[8] = 0xffffffffU; out[9] = 0xffffffffU; out[10] = 0xffffffffU; out[11] = 0xffffffffU;
}

static void load_pm2(uint32_t out[12]) {
  out[0] = 0xfffffffdU; out[1] = 0x00000000U; out[2] = 0x00000000U; out[3] = 0xffffffffU;
  out[4] = 0xfffffffeU; out[5] = 0xffffffffU; out[6] = 0xffffffffU; out[7] = 0xffffffffU;
  out[8] = 0xffffffffU; out[9] = 0xffffffffU; out[10] = 0xffffffffU; out[11] = 0xffffffffU;
}

static void load_p_r(uint32_t out[12]) {
  out[0] = 0x00000001U; out[1] = 0xffffffffU; out[2] = 0xffffffffU; out[3] = 0x00000000U;
  out[4] = 0x00000001U; out[5] = 0x00000000U; out[6] = 0x00000000U; out[7] = 0x00000000U;
  out[8] = 0x00000000U; out[9] = 0x00000000U; out[10] = 0x00000000U; out[11] = 0x00000000U;
}

static void load_p_r2(uint32_t out[12]) {
  out[0] = 0x00000001U; out[1] = 0xfffffffeU; out[2] = 0x00000000U; out[3] = 0x00000002U;
  out[4] = 0x00000000U; out[5] = 0xfffffffeU; out[6] = 0x00000000U; out[7] = 0x00000002U;
  out[8] = 0x00000001U; out[9] = 0x00000000U; out[10] = 0x00000000U; out[11] = 0x00000000U;
}

static void load_n(uint32_t out[12]) {
  out[0] = 0xccc52973U; out[1] = 0xecec196aU; out[2] = 0x48b0a77aU; out[3] = 0x581a0db2U;
  out[4] = 0xf4372ddfU; out[5] = 0xc7634d81U; out[6] = 0xffffffffU; out[7] = 0xffffffffU;
  out[8] = 0xffffffffU; out[9] = 0xffffffffU; out[10] = 0xffffffffU; out[11] = 0xffffffffU;
}

static void load_nm2(uint32_t out[12]) {
  out[0] = 0xccc52971U; out[1] = 0xecec196aU; out[2] = 0x48b0a77aU; out[3] = 0x581a0db2U;
  out[4] = 0xf4372ddfU; out[5] = 0xc7634d81U; out[6] = 0xffffffffU; out[7] = 0xffffffffU;
  out[8] = 0xffffffffU; out[9] = 0xffffffffU; out[10] = 0xffffffffU; out[11] = 0xffffffffU;
}

static void load_n_r(uint32_t out[12]) {
  out[0] = 0x333ad68dU; out[1] = 0x1313e695U; out[2] = 0xb74f5885U; out[3] = 0xa7e5f24dU;
  out[4] = 0x0bc8d220U; out[5] = 0x389cb27eU; out[6] = 0x00000000U; out[7] = 0x00000000U;
  out[8] = 0x00000000U; out[9] = 0x00000000U; out[10] = 0x00000000U; out[11] = 0x00000000U;
}

static void load_n_r2(uint32_t out[12]) {
  out[0] = 0x19b409a9U; out[1] = 0x2d319b24U; out[2] = 0xdf1aa419U; out[3] = 0xff3d81e5U;
  out[4] = 0xfcb82947U; out[5] = 0xbc3e483aU; out[6] = 0x4aab1cc5U; out[7] = 0xd40d4917U;
  out[8] = 0x28266895U; out[9] = 0x3fb05b7aU; out[10] = 0x2b39bf21U; out[11] = 0x0c84ee01U;
}

static void load_b(uint32_t out[12]) {
  out[0] = 0xd3ec2aefU; out[1] = 0x2a85c8edU; out[2] = 0x8a2ed19dU; out[3] = 0xc656398dU;
  out[4] = 0x5013875aU; out[5] = 0x0314088fU; out[6] = 0xfe814112U; out[7] = 0x181d9c6eU;
  out[8] = 0xe3f82d19U; out[9] = 0x988e056bU; out[10] = 0xe23ee7e4U; out[11] = 0xb3312fa7U;
}

static void load_gx(uint32_t out[12]) {
  out[0] = 0x72760ab7U; out[1] = 0x3a545e38U; out[2] = 0xbf55296cU; out[3] = 0x5502f25dU;
  out[4] = 0x82542a38U; out[5] = 0x59f741e0U; out[6] = 0x8ba79b98U; out[7] = 0x6e1d3b62U;
  out[8] = 0xf320ad74U; out[9] = 0x8eb1c71eU; out[10] = 0xbe8b0537U; out[11] = 0xaa87ca22U;
}

static void load_gy(uint32_t out[12]) {
  out[0] = 0x90ea0e5fU; out[1] = 0x7a431d7cU; out[2] = 0x1d7e819dU; out[3] = 0x0a60b1ceU;
  out[4] = 0xb5f0b8c0U; out[5] = 0xe9da3113U; out[6] = 0x289a147cU; out[7] = 0xf8f41dbdU;
  out[8] = 0x9292dc29U; out[9] = 0x5d9e98bfU; out[10] = 0x96262c6fU; out[11] = 0x3617de4aU;
}

static void load_one(uint32_t out[12]) {
  out[0] = 1U; out[1] = 0U; out[2] = 0U; out[3] = 0U;
  out[4] = 0U; out[5] = 0U; out[6] = 0U; out[7] = 0U;
  out[8] = 0U; out[9] = 0U; out[10] = 0U; out[11] = 0U;
}

static void load_kat_d(uint32_t out[12]) {
  out[0] = 0xb080ac97U; out[1] = 0x29449f4fU; out[2] = 0xccbce3bcU; out[3] = 0x952f5db7U;
  out[4] = 0xbdf45ec2U; out[5] = 0x0da41e6cU; out[6] = 0x82d52e37U; out[7] = 0x46a82844U;
  out[8] = 0xdb3e4b3fU; out[9] = 0x182d6261U; out[10] = 0x8df14324U; out[11] = 0x201b432dU;
}

static void load_kat_k(uint32_t out[12]) {
  out[0] = 0x25c9c771U; out[1] = 0x17c81e1fU; out[2] = 0xe5bf97f9U; out[3] = 0x8885e16cU;
  out[4] = 0xa25283dbU; out[5] = 0x76a00f58U; out[6] = 0x5ce28c66U; out[7] = 0xdf9ded6eU;
  out[8] = 0x6646fa34U; out[9] = 0xf733c6e1U; out[10] = 0x5978e090U; out[11] = 0xdcedabf8U;
}

static void load_kat_r(uint32_t out[12]) {
  out[0] = 0x9b946e32U; out[1] = 0x9e1ddfe6U; out[2] = 0x14ecf18fU; out[3] = 0xf251609dU;
  out[4] = 0xd755c1d6U; out[5] = 0x54542b0eU; out[6] = 0x0da84fffU; out[7] = 0x1e4235cdU;
  out[8] = 0x004b091aU; out[9] = 0x106177efU; out[10] = 0x51bad008U; out[11] = 0x50835a92U;
}

static void load_kat_s(uint32_t out[12]) {
  out[0] = 0xa6a89721U; out[1] = 0x4a592c00U; out[2] = 0xe61f426aU; out[3] = 0xc92eb222U;
  out[4] = 0xdb195fdcU; out[5] = 0x8b14464fU; out[6] = 0xe404be51U; out[7] = 0x14611cbdU;
  out[8] = 0x24558303U; out[9] = 0x46e8d3bfU; out[10] = 0x0c6463b6U; out[11] = 0x0475f3d3U;
}

static void load_kat_qx(uint32_t out[12]) {
  out[0] = 0x23013dbfU; out[1] = 0xc56bf341U; out[2] = 0x97d942a3U; out[3] = 0x1bfc3c3eU;
  out[4] = 0x932fcac1U; out[5] = 0x4229d6e1U; out[6] = 0xd7678cceU; out[7] = 0x7d0f2fcaU;
  out[8] = 0x0177ca5fU; out[9] = 0xd0328588U; out[10] = 0xfb5de342U; out[11] = 0xc2b47944U;
}

static void load_kat_qy(uint32_t out[12]) {
  out[0] = 0xf7620c2dU; out[1] = 0x6c44a81cU; out[2] = 0x672df95dU; out[3] = 0x4a36d4a0U;
  out[4] = 0xa855b775U; out[5] = 0xfd35fbf3U; out[6] = 0x8aee81c5U; out[7] = 0x6a758ae5U;
  out[8] = 0x519616a7U; out[9] = 0xeda0743cU; out[10] = 0xa8223866U; out[11] = 0x37257906U;
}

static void limbs_zero(uint32_t out[12]) {
  int32_t i;
  for (i = 0; i < 12; i = i + 1) {
    out[i] = 0U;
  }
}

static void limbs_copy(const uint32_t a[12], uint32_t out[12]) {
  int32_t i;
  for (i = 0; i < 12; i = i + 1) {
    out[i] = a[i];
  }
}

static uint32_t limbs_eq(const uint32_t a[12], const uint32_t b[12]) {
  uint32_t diff = 0U;
  int32_t i;
  for (i = 0; i < 12; i = i + 1) {
    diff = diff | (a[i] ^ b[i]);
  }
  if (diff == 0U) {
    return 1U;
  }
  return 0U;
}

static uint32_t limbs_is_zero(const uint32_t a[12]) {
  uint32_t acc = 0U;
  int32_t i;
  for (i = 0; i < 12; i = i + 1) {
    acc = acc | a[i];
  }
  if (acc == 0U) {
    return 1U;
  }
  return 0U;
}

static void limbs_cmov(uint32_t dst[12], const uint32_t src[12], uint32_t cond) {
  uint32_t mask = 0U - (cond & 1U);
  int32_t i;
  for (i = 0; i < 12; i = i + 1) {
    uint32_t diff = dst[i] ^ src[i];
    dst[i] = dst[i] ^ (diff & mask);
  }
}

static uint32_t limbs_get_bit(const uint32_t a[12], uint32_t bit_idx) {
  uint32_t limb_i = (bit_idx >> 5U) & 15U;
  uint32_t sh = bit_idx & 31U;
  if (limb_i >= 12U) {
    return 0U;
  }
  return (a[limb_i] >> sh) & 1U;
}

static void mod_add(const uint32_t a[12], const uint32_t b[12],
                    const uint32_t m[12], uint32_t out[12]) {
  uint32_t sum[12];
  uint32_t sub[12];
  uint64_t carry = 0ULL;
  uint64_t borrow = 0ULL;
  uint32_t ge_m = 0U;
  int32_t i;

  limbs_zero(sum);
  limbs_zero(sub);

  for (i = 0; i < 12; i = i + 1) {
    uint64_t s = (uint64_t)a[i] + (uint64_t)b[i] + carry;
    sum[i] = (uint32_t)(s & 0xFFFFFFFFULL);
    carry = s >> 32U;
  }
  for (i = 0; i < 12; i = i + 1) {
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
  for (i = 0; i < 12; i = i + 1) {
    if (ge_m != 0U) {
      out[i] = sub[i];
    } else {
      out[i] = sum[i];
    }
  }
}

static void mod_sub(const uint32_t a[12], const uint32_t b[12],
                    const uint32_t m[12], uint32_t out[12]) {
  uint32_t diff[12];
  uint32_t adj[12];
  uint64_t borrow = 0ULL;
  uint64_t carry = 0ULL;
  int32_t i;

  limbs_zero(diff);
  limbs_zero(adj);

  for (i = 0; i < 12; i = i + 1) {
    uint64_t lhs = (uint64_t)a[i];
    uint64_t rhs = (uint64_t)b[i] + borrow;
    diff[i] = (uint32_t)((lhs - rhs) & 0xFFFFFFFFULL);
    if (lhs < rhs) {
      borrow = 1ULL;
    } else {
      borrow = 0ULL;
    }
  }
  for (i = 0; i < 12; i = i + 1) {
    uint64_t s = (uint64_t)diff[i] + (uint64_t)m[i] + carry;
    adj[i] = (uint32_t)(s & 0xFFFFFFFFULL);
    carry = s >> 32U;
  }
  for (i = 0; i < 12; i = i + 1) {
    if (borrow != 0ULL) {
      out[i] = adj[i];
    } else {
      out[i] = diff[i];
    }
  }
}

static void mod_mont_mul(const uint32_t a[12], const uint32_t b[12],
                         const uint32_t m[12], uint32_t m0inv,
                         uint32_t out[12]) {
  uint32_t t[14];
  uint32_t sub[12];
  uint64_t borrow = 0ULL;
  uint32_t ge_m = 0U;
  int32_t i;
  int32_t j;

  for (i = 0; i < 14; i = i + 1) {
    t[i] = 0U;
  }
  limbs_zero(sub);

  /*@ slevel 0; */
  for (i = 0; i < 12; i = i + 1) {
    uint64_t carry = 0ULL;
    uint64_t ai = (uint64_t)a[i];
    uint32_t q;
    uint64_t carry2;

    for (j = 0; j < 12; j = j + 1) {
      uint64_t prod = ai * (uint64_t)b[j] + (uint64_t)t[j] + carry;
      t[j] = (uint32_t)(prod & 0xFFFFFFFFULL);
      carry = prod >> 32U;
    }
    carry = carry + (uint64_t)t[12];
    t[12] = (uint32_t)(carry & 0xFFFFFFFFULL);
    t[13] = (uint32_t)(carry >> 32U);

    q = (uint32_t)(t[0] * m0inv);
    carry2 = ((uint64_t)t[0] + (uint64_t)q * (uint64_t)m[0]) >> 32U;
    for (j = 1; j < 12; j = j + 1) {
      uint64_t sum = (uint64_t)t[j] + (uint64_t)q * (uint64_t)m[j] + carry2;
      t[j - 1] = (uint32_t)(sum & 0xFFFFFFFFULL);
      carry2 = sum >> 32U;
    }
    carry2 = carry2 + (uint64_t)t[12];
    t[11] = (uint32_t)(carry2 & 0xFFFFFFFFULL);
    t[12] = (uint32_t)((carry2 >> 32U) + (uint64_t)t[13]);
    t[13] = 0U;
  }

  for (i = 0; i < 12; i = i + 1) {
    uint64_t lhs = (uint64_t)t[i];
    uint64_t rhs = (uint64_t)m[i] + borrow;
    sub[i] = (uint32_t)((lhs - rhs) & 0xFFFFFFFFULL);
    if (lhs < rhs) {
      borrow = 1ULL;
    } else {
      borrow = 0ULL;
    }
  }
  if (t[12] != 0U) {
    ge_m = 1U;
  }
  if (borrow == 0ULL) {
    ge_m = 1U;
  }
  for (i = 0; i < 12; i = i + 1) {
    if (ge_m != 0U) {
      out[i] = sub[i];
    } else {
      out[i] = t[i];
    }
  }
}

static void mod_reduce_once(const uint32_t a[12], const uint32_t m[12],
                            uint32_t out[12]) {
  uint32_t sub[12];
  uint64_t borrow = 0ULL;
  int32_t i;

  limbs_zero(sub);
  for (i = 0; i < 12; i = i + 1) {
    uint64_t lhs = (uint64_t)a[i];
    uint64_t rhs = (uint64_t)m[i] + borrow;
    sub[i] = (uint32_t)((lhs - rhs) & 0xFFFFFFFFULL);
    if (lhs < rhs) {
      borrow = 1ULL;
    } else {
      borrow = 0ULL;
    }
  }
  for (i = 0; i < 12; i = i + 1) {
    if (borrow == 0ULL) {
      out[i] = sub[i];
    } else {
      out[i] = a[i];
    }
  }
}

static void bytes48_to_sc(const uint8_t in[48], const uint32_t n_mod[12],
                          uint32_t out[12]) {
  uint32_t raw[12];
  int32_t i;
  limbs_zero(raw);
  for (i = 0; i < 12; i = i + 1) {
    int32_t off = (11 - i) * 4;
    uint32_t w = ((uint32_t)in[off + 0] << 24U) |
                 ((uint32_t)in[off + 1] << 16U) |
                 ((uint32_t)in[off + 2] << 8U) |
                 ((uint32_t)in[off + 3]);
    raw[i] = w;
  }
  mod_reduce_once(raw, n_mod, out);
}

static void fe_mul_mont(const uint32_t a[12], const uint32_t b[12],
                        const uint32_t p_mod[12], uint32_t out[12]) {
  mod_mont_mul(a, b, p_mod, 0x00000001U, out);
}

static void fe_to_mont(const uint32_t a[12], const uint32_t p_mod[12],
                       const uint32_t p_r2[12], uint32_t out[12]) {
  fe_mul_mont(a, p_r2, p_mod, out);
}

static void fe_from_mont(const uint32_t a[12], const uint32_t p_mod[12],
                         const uint32_t one[12], uint32_t out[12]) {
  fe_mul_mont(a, one, p_mod, out);
}

static void fe_mul(const uint32_t a[12], const uint32_t b[12],
                   const uint32_t p_mod[12], const uint32_t p_r2[12],
                   uint32_t out[12]) {
  uint32_t t[12];
  limbs_zero(t);
  fe_mul_mont(a, b, p_mod, t);
  fe_mul_mont(t, p_r2, p_mod, out);
}

static void fe_inv(const uint32_t a[12], const uint32_t p_mod[12],
                   const uint32_t pm2[12], const uint32_t p_r[12],
                   const uint32_t p_r2[12], const uint32_t one[12],
                   uint32_t out[12]) {
  uint32_t base[12];
  uint32_t acc[12];
  uint32_t sq[12];
  uint32_t prod[12];
  int32_t i;

  limbs_zero(base);
  limbs_zero(acc);
  limbs_zero(sq);
  limbs_zero(prod);

  fe_to_mont(a, p_mod, p_r2, base);
  limbs_copy(p_r, acc);

  /*@ slevel 0; */
  for (i = 383; i >= 0; i = i - 1) {
    uint32_t bit = limbs_get_bit(pm2, (uint32_t)i);
    fe_mul_mont(acc, acc, p_mod, sq);
    fe_mul_mont(sq, base, p_mod, prod);
    limbs_copy(sq, acc);
    limbs_cmov(acc, prod, bit);
  }
  fe_from_mont(acc, p_mod, one, out);
}

static void sc_mul(const uint32_t a[12], const uint32_t b[12],
                   const uint32_t n_mod[12], const uint32_t n_r2[12],
                   uint32_t out[12]) {
  uint32_t t[12];
  limbs_zero(t);
  mod_mont_mul(a, b, n_mod, 0xe88fdc45U, t);
  mod_mont_mul(t, n_r2, n_mod, 0xe88fdc45U, out);
}

static void sc_inv(const uint32_t a[12], const uint32_t n_mod[12],
                   const uint32_t nm2[12], const uint32_t n_r[12],
                   const uint32_t n_r2[12], const uint32_t one[12],
                   uint32_t out[12]) {
  uint32_t base[12];
  uint32_t acc[12];
  uint32_t sq[12];
  uint32_t prod[12];
  int32_t i;

  limbs_zero(base);
  limbs_zero(acc);
  limbs_zero(sq);
  limbs_zero(prod);

  mod_mont_mul(a, n_r2, n_mod, 0xe88fdc45U, base);
  limbs_copy(n_r, acc);

  /*@ slevel 0; */
  for (i = 383; i >= 0; i = i - 1) {
    uint32_t bit = limbs_get_bit(nm2, (uint32_t)i);
    mod_mont_mul(acc, acc, n_mod, 0xe88fdc45U, sq);
    mod_mont_mul(sq, base, n_mod, 0xe88fdc45U, prod);
    limbs_copy(sq, acc);
    limbs_cmov(acc, prod, bit);
  }
  mod_mont_mul(acc, one, n_mod, 0xe88fdc45U, out);
}

/* Complete homogeneous projective addition in Montgomery domain (RCB 2016 Alg 4, a=-3) */
static void ec_rcb_add_mont(const uint32_t x1[12], const uint32_t y1[12],
                            const uint32_t z1[12], const uint32_t x2[12],
                            const uint32_t y2[12], const uint32_t z2[12],
                            const uint32_t p_mod[12], const uint32_t b_m[12],
                            uint32_t ox[12], uint32_t oy[12], uint32_t oz[12]) {
  uint32_t t0[12];
  uint32_t t1[12];
  uint32_t t2[12];
  uint32_t t3[12];
  uint32_t t4[12];
  uint32_t x3[12];
  uint32_t y3[12];
  uint32_t z3[12];
  uint32_t u0[12];
  uint32_t u1[12];

  limbs_zero(t0);
  limbs_zero(t1);
  limbs_zero(t2);
  limbs_zero(t3);
  limbs_zero(t4);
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
  mod_add(y1, z1, p_mod, t4);
  mod_add(y2, z2, p_mod, x3);
  fe_mul_mont(t4, x3, p_mod, t4);
  mod_add(t1, t2, p_mod, x3);
  mod_sub(t4, x3, p_mod, t4);
  mod_add(x1, z1, p_mod, x3);
  mod_add(x2, z2, p_mod, y3);
  fe_mul_mont(x3, y3, p_mod, x3);
  mod_add(t0, t2, p_mod, y3);
  mod_sub(x3, y3, p_mod, y3);
  fe_mul_mont(b_m, t2, p_mod, z3);
  mod_sub(y3, z3, p_mod, x3);
  mod_add(x3, x3, p_mod, z3);
  mod_add(x3, z3, p_mod, x3);
  mod_sub(t1, x3, p_mod, z3);
  mod_add(t1, x3, p_mod, x3);
  fe_mul_mont(b_m, y3, p_mod, y3);
  mod_add(t2, t2, p_mod, t1);
  mod_add(t1, t2, p_mod, t2);
  mod_sub(y3, t2, p_mod, y3);
  mod_sub(y3, t0, p_mod, y3);
  mod_add(y3, y3, p_mod, t1);
  mod_add(t1, y3, p_mod, y3);
  mod_add(t0, t0, p_mod, t1);
  mod_add(t1, t0, p_mod, t0);
  mod_sub(t0, t2, p_mod, t0);
  fe_mul_mont(t4, y3, p_mod, t1);
  fe_mul_mont(t0, y3, p_mod, t2);
  fe_mul_mont(x3, z3, p_mod, u0);
  mod_add(u0, t2, p_mod, oy);
  fe_mul_mont(t3, x3, p_mod, u0);
  mod_sub(u0, t1, p_mod, ox);
  fe_mul_mont(t4, z3, p_mod, u0);
  fe_mul_mont(t3, t0, p_mod, u1);
  mod_add(u0, u1, p_mod, oz);
}

/* Constant-time 384-step scalar multiplication over affine base point (px, py) */
static void ec_mult_ct_aff(const uint32_t scalar[12], const uint32_t px[12],
                           const uint32_t py[12], const uint32_t p_mod[12],
                           const uint32_t p_r[12], const uint32_t p_r2[12],
                           const uint32_t one[12], const uint32_t b_m[12],
                           uint32_t ox[12], uint32_t oy[12], uint32_t oz[12]) {
  uint32_t px_m[12];
  uint32_t py_m[12];
  uint32_t pz_m[12];
  uint32_t rx[12];
  uint32_t ry[12];
  uint32_t rz[12];
  uint32_t dx[12];
  uint32_t dy[12];
  uint32_t dz[12];
  uint32_t ax[12];
  uint32_t ay[12];
  uint32_t az[12];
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
  for (i = 383; i >= 0; i = i - 1) {
    uint32_t bit = limbs_get_bit(scalar, (uint32_t)i);
    ec_rcb_add_mont(rx, ry, rz, rx, ry, rz, p_mod, b_m, dx, dy, dz);
    ec_rcb_add_mont(dx, dy, dz, px_m, py_m, pz_m, p_mod, b_m, ax, ay, az);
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

static uint32_t ec_hom_to_aff(const uint32_t hx[12], const uint32_t hy[12],
                              const uint32_t hz[12], const uint32_t p_mod[12],
                              const uint32_t pm2[12], const uint32_t p_r[12],
                              const uint32_t p_r2[12], const uint32_t one[12],
                              uint32_t ax[12], uint32_t ay[12]) {
  uint32_t zinv[12];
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

static uint32_t ec_is_point_affine(const uint32_t x[12], const uint32_t y[12],
                                   const uint32_t p_mod[12],
                                   const uint32_t p_r2[12],
                                   const uint32_t b_val[12]) {
  uint32_t y2[12];
  uint32_t x2[12];
  uint32_t x3[12];
  uint32_t x2_add[12];
  uint32_t x3_add[12];
  uint32_t rhs[12];

  limbs_zero(y2);
  limbs_zero(x2);
  limbs_zero(x3);
  limbs_zero(x2_add);
  limbs_zero(x3_add);
  limbs_zero(rhs);

  fe_mul(y, y, p_mod, p_r2, y2);
  fe_mul(x, x, p_mod, p_r2, x2);
  fe_mul(x2, x, p_mod, p_r2, x3);
  mod_add(x, x, p_mod, x2_add);
  mod_add(x2_add, x, p_mod, x3_add);
  mod_sub(x3, x3_add, p_mod, rhs);
  mod_add(rhs, b_val, p_mod, rhs);
  return limbs_eq(y2, rhs);
}

static uint32_t fnv1a_limbs(uint32_t h, const uint32_t a[12]) {
  int32_t i;
  for (i = 0; i < 12; i = i + 1) {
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
  uint32_t p_mod[12];
  uint32_t pm2[12];
  uint32_t p_r[12];
  uint32_t p_r2[12];
  uint32_t n_mod[12];
  uint32_t nm2[12];
  uint32_t n_r[12];
  uint32_t n_r2[12];
  uint32_t b_val[12];
  uint32_t b_m[12];
  uint32_t gx[12];
  uint32_t gy[12];
  uint32_t one[12];
  uint32_t kat_d[12];
  uint32_t kat_k[12];
  uint32_t kat_r[12];
  uint32_t kat_s[12];
  uint32_t kat_qx[12];
  uint32_t kat_qy[12];

  uint32_t qhx[12];
  uint32_t qhy[12];
  uint32_t qhz[12];
  uint32_t qx[12];
  uint32_t qy[12];
  uint32_t rhx[12];
  uint32_t rhy[12];
  uint32_t rhz[12];
  uint32_t rx[12];
  uint32_t ry[12];
  uint32_t r_sc[12];
  uint32_t e_sc[12];
  uint32_t k_inv[12];
  uint32_t rd[12];
  uint32_t erd[12];
  uint32_t s_sc[12];
  uint32_t s_inv[12];
  uint32_t u_sc[12];
  uint32_t v_sc[12];
  uint32_t ugx[12];
  uint32_t ugy[12];
  uint32_t ugz[12];
  uint32_t vqx[12];
  uint32_t vqy[12];
  uint32_t vqz[12];
  uint32_t ugx_m[12];
  uint32_t ugy_m[12];
  uint32_t ugz_m[12];
  uint32_t vqx_m[12];
  uint32_t vqy_m[12];
  uint32_t vqz_m[12];
  uint32_t r1x_m[12];
  uint32_t r1y_m[12];
  uint32_t r1z_m[12];
  uint32_t r1x[12];
  uint32_t r1y[12];
  uint32_t r1z[12];
  uint32_t r1ax[12];
  uint32_t r1ay[12];
  uint32_t r1_sc[12];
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
  load_b(b_val);
  load_gx(gx);
  load_gy(gy);
  load_one(one);
  load_kat_d(kat_d);
  load_kat_k(kat_k);
  load_kat_r(kat_r);
  load_kat_s(kat_s);
  load_kat_qx(kat_qx);
  load_kat_qy(kat_qy);

  limbs_zero(b_m);
  limbs_zero(qhx);
  limbs_zero(qhy);
  limbs_zero(qhz);
  limbs_zero(qx);
  limbs_zero(qy);
  limbs_zero(rhx);
  limbs_zero(rhy);
  limbs_zero(rhz);
  limbs_zero(rx);
  limbs_zero(ry);
  limbs_zero(r_sc);
  limbs_zero(e_sc);
  limbs_zero(k_inv);
  limbs_zero(rd);
  limbs_zero(erd);
  limbs_zero(s_sc);
  limbs_zero(s_inv);
  limbs_zero(u_sc);
  limbs_zero(v_sc);
  limbs_zero(ugx);
  limbs_zero(ugy);
  limbs_zero(ugz);
  limbs_zero(vqx);
  limbs_zero(vqy);
  limbs_zero(vqz);
  limbs_zero(ugx_m);
  limbs_zero(ugy_m);
  limbs_zero(ugz_m);
  limbs_zero(vqx_m);
  limbs_zero(vqy_m);
  limbs_zero(vqz_m);
  limbs_zero(r1x_m);
  limbs_zero(r1y_m);
  limbs_zero(r1z_m);
  limbs_zero(r1x);
  limbs_zero(r1y);
  limbs_zero(r1z);
  limbs_zero(r1ax);
  limbs_zero(r1ay);
  limbs_zero(r1_sc);

  budget = p384_limb_budget(12);
  if (budget != 385) {
    return 1;
  }

  fe_to_mont(b_val, p_mod, p_r2, b_m);

  /* 1. Public key derivation Q = [d]G */
  ec_mult_ct_aff(kat_d, gx, gy, p_mod, p_r, p_r2, one, b_m, qhx, qhy, qhz);
  if (ec_hom_to_aff(qhx, qhy, qhz, p_mod, pm2, p_r, p_r2, one, qx, qy) == 0U) {
    return 2;
  }
  if (limbs_eq(qx, kat_qx) == 0U) {
    return 3;
  }
  if (limbs_eq(qy, kat_qy) == 0U) {
    return 4;
  }
  if (ec_is_point_affine(qx, qy, p_mod, p_r2, b_val) == 0U) {
    return 5;
  }

  /* 2. Pre-hashed ECDSA signing on Foundation tests/p384.cry */
  ec_mult_ct_aff(kat_k, gx, gy, p_mod, p_r, p_r2, one, b_m, rhx, rhy, rhz);
  if (ec_hom_to_aff(rhx, rhy, rhz, p_mod, pm2, p_r, p_r2, one, rx, ry) == 0U) {
    return 6;
  }
  mod_reduce_once(rx, n_mod, r_sc);
  bytes48_to_sc(CERTC_KAT_DIGEST, n_mod, e_sc);
  sc_inv(kat_k, n_mod, nm2, n_r, n_r2, one, k_inv);
  sc_mul(r_sc, kat_d, n_mod, n_r2, rd);
  mod_add(e_sc, rd, n_mod, erd);
  sc_mul(k_inv, erd, n_mod, n_r2, s_sc);

  if (limbs_eq(r_sc, kat_r) == 0U) {
    return 7;
  }
  if (limbs_eq(s_sc, kat_s) == 0U) {
    return 8;
  }

  /* 3. Pre-hashed ECDSA verification: R1 = [u]G + [v]Q */
  sc_inv(s_sc, n_mod, nm2, n_r, n_r2, one, s_inv);
  sc_mul(e_sc, s_inv, n_mod, n_r2, u_sc);
  sc_mul(r_sc, s_inv, n_mod, n_r2, v_sc);
  ec_mult_ct_aff(u_sc, gx, gy, p_mod, p_r, p_r2, one, b_m, ugx, ugy, ugz);
  ec_mult_ct_aff(v_sc, qx, qy, p_mod, p_r, p_r2, one, b_m, vqx, vqy, vqz);

  fe_to_mont(ugx, p_mod, p_r2, ugx_m);
  fe_to_mont(ugy, p_mod, p_r2, ugy_m);
  fe_to_mont(ugz, p_mod, p_r2, ugz_m);
  fe_to_mont(vqx, p_mod, p_r2, vqx_m);
  fe_to_mont(vqy, p_mod, p_r2, vqy_m);
  fe_to_mont(vqz, p_mod, p_r2, vqz_m);
  ec_rcb_add_mont(ugx_m, ugy_m, ugz_m, vqx_m, vqy_m, vqz_m, p_mod, b_m,
                  r1x_m, r1y_m, r1z_m);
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

  digest = fnv1a_limbs(digest, qx);
  digest = fnv1a_limbs(digest, qy);
  digest = fnv1a_limbs(digest, r_sc);
  digest = fnv1a_limbs(digest, s_sc);
  digest = fnv1a_limbs(digest, r1_sc);
  emit_hex32(digest);
  return 0;
}
