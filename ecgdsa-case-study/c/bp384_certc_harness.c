/* fc-certc Translation-Validation & 3-Architecture Certification Harness for
 * BSI TR-03111 v2.10 ECGDSA over RFC 5639 brainpoolP384r1.
 *
 * Self-contained pointer/array (uint32_t[12]) ISO C99 companion to
 * c/bp384_{field,scalar,curve,ecgdsa}.c with ZERO struct-by-value passing and
 * ZERO short-circuit || / && inside if statements. Exercises brainpoolP384r1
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

/* Manifest KAT1 SHA-384("BSI TR-03111 ECGDSA brainpoolP384r1 test vector 1a") */
static const uint8_t CERTC_KAT_DIGEST[48] = {
  0x33U, 0x6aU, 0xefU, 0xabU, 0xa8U, 0x46U, 0x85U, 0x60U,
  0xb0U, 0xb1U, 0x93U, 0x15U, 0x1bU, 0xf3U, 0x4eU, 0xa6U,
  0xbaU, 0x39U, 0x51U, 0xd7U, 0xf9U, 0x30U, 0x02U, 0x7bU,
  0x87U, 0x99U, 0xd0U, 0x9bU, 0xc3U, 0x7dU, 0x99U, 0xb7U,
  0x9dU, 0x75U, 0xc3U, 0xb8U, 0x12U, 0xbbU, 0x26U, 0xefU,
  0xbdU, 0x41U, 0xf3U, 0xeaU, 0x22U, 0xd8U, 0x22U, 0x3aU
};

/* Pure scalar helper verified by Rocq CertifiedEvaChecker post-fixpoint check */
int32_t bp384_limb_budget(int32_t limbs) {
  int32_t bits = limbs * 32;
  int32_t steps = bits + 1;
  return steps;
}

static void load_p(uint32_t out[12]) {
  out[0] = 0x3107ec53U; out[1] = 0x87470013U; out[2] = 0x901d1a71U; out[3] = 0xacd3a729U;
  out[4] = 0x7fb71123U; out[5] = 0x12b1da19U; out[6] = 0xed5456b4U; out[7] = 0x152f7109U;
  out[8] = 0x50e641dfU; out[9] = 0x0f5d6f7eU; out[10] = 0xa3386d28U; out[11] = 0x8cb91e82U;
}

static void load_pm2(uint32_t out[12]) {
  out[0] = 0x3107ec51U; out[1] = 0x87470013U; out[2] = 0x901d1a71U; out[3] = 0xacd3a729U;
  out[4] = 0x7fb71123U; out[5] = 0x12b1da19U; out[6] = 0xed5456b4U; out[7] = 0x152f7109U;
  out[8] = 0x50e641dfU; out[9] = 0x0f5d6f7eU; out[10] = 0xa3386d28U; out[11] = 0x8cb91e82U;
}

static void load_p_r(uint32_t out[12]) {
  out[0] = 0xcef813adU; out[1] = 0x78b8ffecU; out[2] = 0x6fe2e58eU; out[3] = 0x532c58d6U;
  out[4] = 0x8048eedcU; out[5] = 0xed4e25e6U; out[6] = 0x12aba94bU; out[7] = 0xead08ef6U;
  out[8] = 0xaf19be20U; out[9] = 0xf0a29081U; out[10] = 0x5cc792d7U; out[11] = 0x7346e17dU;
}

static void load_p_r2(uint32_t out[12]) {
  out[0] = 0x40b64bdeU; out[1] = 0x087cefffU; out[2] = 0x3d7fd965U; out[3] = 0x53528334U;
  out[4] = 0xc9940899U; out[5] = 0x8e28f99cU; out[6] = 0x9918d5afU; out[7] = 0x62140191U;
  out[8] = 0xa57e052cU; out[9] = 0xd5c6ef3bU; out[10] = 0x178df842U; out[11] = 0x36bf6883U;
}

static void load_n(uint32_t out[12]) {
  out[0] = 0xe9046565U; out[1] = 0x3b883202U; out[2] = 0x6b7fc310U; out[3] = 0xcf3ab6afU;
  out[4] = 0xac0425a7U; out[5] = 0x1f166e6cU; out[6] = 0xed5456b3U; out[7] = 0x152f7109U;
  out[8] = 0x50e641dfU; out[9] = 0x0f5d6f7eU; out[10] = 0xa3386d28U; out[11] = 0x8cb91e82U;
}

static void load_nm2(uint32_t out[12]) {
  out[0] = 0xe9046563U; out[1] = 0x3b883202U; out[2] = 0x6b7fc310U; out[3] = 0xcf3ab6afU;
  out[4] = 0xac0425a7U; out[5] = 0x1f166e6cU; out[6] = 0xed5456b3U; out[7] = 0x152f7109U;
  out[8] = 0x50e641dfU; out[9] = 0x0f5d6f7eU; out[10] = 0xa3386d28U; out[11] = 0x8cb91e82U;
}

static void load_n_r(uint32_t out[12]) {
  out[0] = 0x16fb9a9bU; out[1] = 0xc477cdfdU; out[2] = 0x94803cefU; out[3] = 0x30c54950U;
  out[4] = 0x53fbda58U; out[5] = 0xe0e99193U; out[6] = 0x12aba94cU; out[7] = 0xead08ef6U;
  out[8] = 0xaf19be20U; out[9] = 0xf0a29081U; out[10] = 0x5cc792d7U; out[11] = 0x7346e17dU;
}

static void load_n_r2(uint32_t out[12]) {
  out[0] = 0xde771c8eU; out[1] = 0xac4ed3a2U; out[2] = 0x2f2b6b6eU; out[3] = 0x37264e20U;
  out[4] = 0x9802688aU; out[5] = 0x2a927e3bU; out[6] = 0x52d748ffU; out[7] = 0x574a74cbU;
  out[8] = 0x65165fdbU; out[9] = 0x8f886dc9U; out[10] = 0x614e97c2U; out[11] = 0x0ce8941aU;
}

static void load_a(uint32_t out[12]) {
  out[0] = 0x22ce2826U; out[1] = 0x04a8c7ddU; out[2] = 0x503ad4ebU; out[3] = 0x8aa5814aU;
  out[4] = 0xba91f90fU; out[5] = 0x139165efU; out[6] = 0x4fb22787U; out[7] = 0xc2bea28eU;
  out[8] = 0xce05afa0U; out[9] = 0x3c72080aU; out[10] = 0x3d8c150cU; out[11] = 0x7bc382c6U;
}

static void load_b(uint32_t out[12]) {
  out[0] = 0xfa504c11U; out[1] = 0x3ab78696U; out[2] = 0x95dbc994U; out[3] = 0x7cb43902U;
  out[4] = 0x3eeb62d5U; out[5] = 0x2e880ea5U; out[6] = 0x07dcd2a6U; out[7] = 0x2fb77de1U;
  out[8] = 0x16f0447cU; out[9] = 0x8b39b554U; out[10] = 0x22ce2826U; out[11] = 0x04a8c7ddU;
}

static void load_b3(uint32_t out[12]) {
  out[0] = 0xeef0e433U; out[1] = 0xb02693c4U; out[2] = 0xc1935cbcU; out[3] = 0x761cab07U;
  out[4] = 0xbcc22880U; out[5] = 0x8b982befU; out[6] = 0x179677f2U; out[7] = 0x8f2679a3U;
  out[8] = 0x44d0cd74U; out[9] = 0xa1ad1ffcU; out[10] = 0x686a7873U; out[11] = 0x0dfa5797U;
}

static void load_gx(uint32_t out[12]) {
  out[0] = 0x47d4af1eU; out[1] = 0xef87b2e2U; out[2] = 0x36d646aaU; out[3] = 0xe826e034U;
  out[4] = 0x0cbd10e8U; out[5] = 0xdb7fcafeU; out[6] = 0x7ef14fe3U; out[7] = 0x8847a3e7U;
  out[8] = 0xb7c13f6bU; out[9] = 0xa2a63a81U; out[10] = 0x68cf45ffU; out[11] = 0x1d1c64f0U;
}

static void load_gy(uint32_t out[12]) {
  out[0] = 0x263c5315U; out[1] = 0x42820341U; out[2] = 0x77918111U; out[3] = 0x0e464621U;
  out[4] = 0xf9912928U; out[5] = 0xe19c054fU; out[6] = 0xfeec5864U; out[7] = 0x62b70b29U;
  out[8] = 0x95cfd552U; out[9] = 0x5cb1eb8eU; out[10] = 0x20f9c2a4U; out[11] = 0x8abe1d75U;
}

static void load_one(uint32_t out[12]) {
  out[0] = 1U; out[1] = 0U; out[2] = 0U; out[3] = 0U;
  out[4] = 0U; out[5] = 0U; out[6] = 0U; out[7] = 0U;
  out[8] = 0U; out[9] = 0U; out[10] = 0U; out[11] = 0U;
}

static void load_kat_d(uint32_t out[12]) {
  out[0] = 0xd471780fU; out[1] = 0x66316ba2U; out[2] = 0x632dab0fU; out[3] = 0xd28f6453U;
  out[4] = 0xced56ddeU; out[5] = 0x2a4871d6U; out[6] = 0x194ed483U; out[7] = 0x17608413U;
  out[8] = 0xca8e3b4eU; out[9] = 0x69d6c284U; out[10] = 0xa57a4f24U; out[11] = 0x028427a6U;
}

static void load_kat_k(uint32_t out[12]) {
  out[0] = 0x0d14d7cbU; out[1] = 0xdc9955d5U; out[2] = 0x2f406d51U; out[3] = 0x0a36c8bbU;
  out[4] = 0xc231bfb7U; out[5] = 0x030dd048U; out[6] = 0x8caecdb9U; out[7] = 0xbe3ee6abU;
  out[8] = 0x3afb51c8U; out[9] = 0xc1fd63acU; out[10] = 0x6d53ef49U; out[11] = 0x6330fc26U;
}

static void load_kat_r(uint32_t out[12]) {
  out[0] = 0x902ca95dU; out[1] = 0x655f4071U; out[2] = 0x084467e5U; out[3] = 0x78ed7019U;
  out[4] = 0x13e73e3cU; out[5] = 0xacd474b6U; out[6] = 0xe4d64987U; out[7] = 0xda39444cU;
  out[8] = 0x2f1b8035U; out[9] = 0xa7705097U; out[10] = 0xa55d606aU; out[11] = 0x67cb02a0U;
}

static void load_kat_s(uint32_t out[12]) {
  out[0] = 0xd84a5a42U; out[1] = 0x4b1a9e25U; out[2] = 0x5477c44aU; out[3] = 0x9e06ca06U;
  out[4] = 0x86e955f5U; out[5] = 0x0ce0fa11U; out[6] = 0x33886372U; out[7] = 0x5831765bU;
  out[8] = 0x7374a2c7U; out[9] = 0x766f5b8dU; out[10] = 0x97f3dffdU; out[11] = 0x6be05183U;
}

static void load_kat_px(uint32_t out[12]) {
  out[0] = 0xbe22e167U; out[1] = 0xf053e3f0U; out[2] = 0x51522192U; out[3] = 0x38f1b6f1U;
  out[4] = 0xf15a9d04U; out[5] = 0x357c1e32U; out[6] = 0x27c35cebU; out[7] = 0xda0aa937U;
  out[8] = 0xde4b1308U; out[9] = 0xd3df91d2U; out[10] = 0x52101626U; out[11] = 0x0f05896eU;
}

static void load_kat_py(uint32_t out[12]) {
  out[0] = 0x75501bdaU; out[1] = 0x3a11c856U; out[2] = 0x3fc7e63fU; out[3] = 0x0db9fcb1U;
  out[4] = 0x7f55b510U; out[5] = 0x97aac633U; out[6] = 0x88ae3159U; out[7] = 0xde2741a0U;
  out[8] = 0x81f6f8beU; out[9] = 0x0e05e7e4U; out[10] = 0x4ec10a6bU; out[11] = 0x12f25d9fU;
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
  mod_mont_mul(a, b, p_mod, 0xEA9EC825U, out);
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
  mod_mont_mul(a, b, n_mod, 0x5CB5BB93U, t);
  mod_mont_mul(t, n_r2, n_mod, 0x5CB5BB93U, out);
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

  mod_mont_mul(a, n_r2, n_mod, 0x5CB5BB93U, base);
  limbs_copy(n_r, acc);

  /*@ slevel 0; */
  for (i = 383; i >= 0; i = i - 1) {
    uint32_t bit = limbs_get_bit(nm2, (uint32_t)i);
    mod_mont_mul(acc, acc, n_mod, 0x5CB5BB93U, sq);
    mod_mont_mul(sq, base, n_mod, 0x5CB5BB93U, prod);
    limbs_copy(sq, acc);
    limbs_cmov(acc, prod, bit);
  }
  mod_mont_mul(acc, one, n_mod, 0x5CB5BB93U, out);
}

/* Complete homogeneous projective addition in Montgomery domain (RCB 2016 Alg 1, arbitrary a) */
static void ec_rcb_add_mont(const uint32_t x1[12], const uint32_t y1[12],
                            const uint32_t z1[12], const uint32_t x2[12],
                            const uint32_t y2[12], const uint32_t z2[12],
                            const uint32_t p_mod[12], const uint32_t a_m[12],
                            const uint32_t b3_m[12],
                            uint32_t ox[12], uint32_t oy[12], uint32_t oz[12]) {
  uint32_t t0[12];
  uint32_t t1[12];
  uint32_t t2[12];
  uint32_t t3[12];
  uint32_t t4[12];
  uint32_t t5[12];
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

/* Constant-time 384-step scalar multiplication over affine base point (px, py) */
static void ec_mult_ct_aff(const uint32_t scalar[12], const uint32_t px[12],
                           const uint32_t py[12], const uint32_t p_mod[12],
                           const uint32_t p_r[12], const uint32_t p_r2[12],
                           const uint32_t one[12], const uint32_t a_m[12],
                           const uint32_t b3_m[12],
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
                                   const uint32_t a_val[12],
                                   const uint32_t b_val[12]) {
  uint32_t y2[12];
  uint32_t x2[12];
  uint32_t x3[12];
  uint32_t ax[12];
  uint32_t rhs[12];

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
  uint32_t a_val[12];
  uint32_t b_val[12];
  uint32_t b3_val[12];
  uint32_t a_m[12];
  uint32_t b3_m[12];
  uint32_t gx[12];
  uint32_t gy[12];
  uint32_t one[12];
  uint32_t kat_d[12];
  uint32_t kat_k[12];
  uint32_t kat_r[12];
  uint32_t kat_s[12];
  uint32_t kat_px[12];
  uint32_t kat_py[12];

  uint32_t d_inv[12];
  uint32_t phx[12];
  uint32_t phy[12];
  uint32_t phz[12];
  uint32_t px[12];
  uint32_t py[12];
  uint32_t qhx[12];
  uint32_t qhy[12];
  uint32_t qhz[12];
  uint32_t qx[12];
  uint32_t qy[12];
  uint32_t r_sc[12];
  uint32_t e_sc[12];
  uint32_t kr[12];
  uint32_t kr_minus_e[12];
  uint32_t s_sc[12];
  uint32_t r_inv[12];
  uint32_t u1_sc[12];
  uint32_t u2_sc[12];
  uint32_t u1gx[12];
  uint32_t u1gy[12];
  uint32_t u1gz[12];
  uint32_t u2px[12];
  uint32_t u2py[12];
  uint32_t u2pz[12];
  uint32_t u1gx_m[12];
  uint32_t u1gy_m[12];
  uint32_t u1gz_m[12];
  uint32_t u2px_m[12];
  uint32_t u2py_m[12];
  uint32_t u2pz_m[12];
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

  budget = bp384_limb_budget(12);
  if (budget != 385) {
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
  bytes48_to_sc(CERTC_KAT_DIGEST, n_mod, e_sc);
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
