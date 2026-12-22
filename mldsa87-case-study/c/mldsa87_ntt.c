/*
 * mldsa87_ntt.c -- Pure ISO C99 constant-time FIPS 204 ML-DSA-87 modular
 * arithmetic (Montgomery, reduce32, caddq, freeze, center, Power2Round,
 * Decompose, HighBits/LowBits, MakeHint/UseHint, infinity-norm check),
 * standard-domain forward/inverse NTT (Algorithms 41-42), and pointwise
 * multiplication (Algorithm 45).
 *
 * Verified against the fully closed ACSL specification in mldsa87_ntt_spec.h.
 * Zero signed right-shifts, zero __uint128_t, zero pointer casts, zero
 * short-circuit &&/|| in loop ifs.
 */
#include "mldsa87_ntt_spec.h"

static const int32_t MLDSA_ZETAS_MONT[MLDSA_N] = {
  -4186625,    25847, -2608894,  -518909,   237124,  -777960,  -876248,   466468,
   1826347,  2353451,  -359251, -2091905,  3119733, -2884855,  3111497,  2680103,
   2725464,  1024112, -1079900,  3585928,  -549488, -1119584,  2619752, -2108549,
  -2118186, -3859737, -1399561, -3277672,  1757237,   -19422,  4010497,   280005,
   2706023,    95776,  3077325,  3530437, -1661693, -3592148, -2537516,  3915439,
  -3861115, -3043716,  3574422, -2867647,  3539968,  -300467,  2348700,  -539299,
  -1699267, -1643818,  3505694, -3821735,  3507263, -2140649, -1600420,  3699596,
    811944,   531354,   954230,  3881043,  3900724, -2556880,  2071892, -2797779,
  -3930395, -1528703, -3677745, -3041255, -1452451,  3475950,  2176455, -1585221,
  -1257611,  1939314, -4083598, -1000202, -3190144, -3157330, -3632928,   126922,
   3412210,  -983419,  2147896,  2715295, -2967645, -3693493,  -411027, -2477047,
   -671102, -1228525,   -22981, -1308169,  -381987,  1349076,  1852771, -1430430,
  -3343383,   264944,   508951,  3097992,    44288, -1100098,   904516,  3958618,
  -3724342,    -8578,  1653064, -3249728,  2389356,  -210977,   759969, -1316856,
    189548, -3553272,  3159746, -1851402, -2409325,  -177440,  1315589,  1341330,
   1285669, -1584928,  -812732, -1439742, -3019102, -3881060, -3628969,  3839961,
   2091667,  3407706,  2316500,  3817976, -3342478,  2244091, -2446433, -3562462,
    266997,  2434439, -1235728,  3513181, -3520352, -3759364, -1197226, -3193378,
    900702,  1859098,   909542,   819034,   495491, -1613174,   -43260,  -522500,
   -655327, -3122442,  2031748,  3207046, -3556995,  -525098,  -768622, -3595838,
    342297,   286988, -2437823,  4108315,  3437287, -3342277,  1735879,   203044,
   2842341,  2691481, -2590150,  1265009,  4055324,  1247620,  2486353,  1595974,
  -3767016,  1250494,  2635921, -3548272, -2994039,  1869119,  1903435, -1050970,
  -1333058,  1237275, -3318210, -1430225,  -451100,  1312455,  3306115, -1962642,
  -1279661,  1917081, -2546312, -1374803,  1500165,   777191,  2235880,  3406031,
   -542412, -2831860, -1671176, -1846953, -2584293, -3724270,   594136, -3776993,
  -2013608,  2432395,  2454455,  -164721,  1957272,  3369112,   185531, -1207385,
  -3183426,   162844,  1616392,  3014001,   810149,  1652634, -3694233, -1799107,
  -3038916,  3523897,  3866901,   269760,  2213111,  -975884,  1717735,   472078,
   -426683,  1723600, -1803090,  1910376, -1667432, -1104333,  -260646, -3833893,
  -2939036, -2235985,  -420899, -2286327,   183443,  -976891,  1612842, -3545687,
   -554416,  3919660,   -48306, -1362209,  3937738,  1400424,  -846154,  1976782
};

int32_t mldsa_zeta_mont_const(uint32_t idx) {
  return MLDSA_ZETAS_MONT[idx];
}

int32_t mldsa_mont_reduce(int64_t a) {
  /* Bias a by 4190209 * 2^32 = 17996810618404864 so numerator is strictly positive. */
  int64_t a_pos = a + 17996810618404864LL;
  int64_t a_low = a_pos % 4294967296LL;
  int64_t u = (a_low * (int64_t)MLDSA_QINV_U32) % 4294967296LL;
  int64_t t = u - ((u / 2147483648LL) * 4294967296LL);
  int64_t diff = a - (t * (int64_t)MLDSA_Q);
  int64_t res = diff / 4294967296LL;

  //@ assert 2147483649 <= a_pos <= 35993619089326079;
  //@ assert (integer)a_pos == 4294967296 * ((integer)a_pos / 4294967296) + (integer)a_low;
  //@ assert (integer)a - (integer)a_low == 4294967296 * (((integer)a_pos / 4294967296) - 4190209);
  //@ assert (integer)a_low * (integer)MLDSA_QINV_U32 == 4294967296 * (((integer)a_low * (integer)MLDSA_QINV_U32) / 4294967296) + (integer)u;
  //@ assert (integer)MLDSA_Q * (integer)MLDSA_QINV_U32 == 114592 * 4294967296 + 1;
  //@ assert (integer)a_low - (integer)u * (integer)MLDSA_Q == 4294967296 * ((((integer)a_low * (integer)MLDSA_QINV_U32) / 4294967296) * (integer)MLDSA_Q - (integer)a_low * 114592);
  //@ assert -2147483648 <= t <= 2147483647;
  //@ assert (integer)u - (integer)t == 4294967296 * ((integer)u / 2147483648);
  //@ assert (integer)diff == ((integer)a - (integer)a_low) + ((integer)a_low - (integer)u * (integer)MLDSA_Q) + ((integer)u - (integer)t) * (integer)MLDSA_Q;
  //@ assert ((integer)diff) % 4294967296 == 0;
  //@ assert -35993616933462014 <= diff <= 35993616941842431;
  //@ assert -35993612646875136 <= diff <= 35993612646875136;
  //@ assert (integer)res * 4294967296 == (integer)diff;
  //@ assert -8380416 <= res <= 8380416;
  return (int32_t)res;
}

int32_t mldsa_fqmul(int32_t a, int32_t b) {
  int64_t prod = (int64_t)a * (int64_t)b;
  return mldsa_mont_reduce(prod);
}

int32_t mldsa_reduce32(int32_t a) {
  /* Bias by 256 * 2^23 = 2147483648 so unsigned division equals floor shift. */
  int64_t sum = (int64_t)a + (int64_t)MLDSA_REDUCE32_BIAS + 2147483648LL;
  uint64_t shifted = ((uint64_t)sum) / 8388608ULL;
  int64_t t = (int64_t)shifted - 256LL;
  int64_t res = (int64_t)a - (t * (int64_t)MLDSA_Q);

  //@ assert 4194304 <= sum <= 4299161599;
  //@ assert -256 <= t <= 256;
  //@ assert -4194304 <= (integer)a - (integer)t * 8388608 <= 4194303;
  //@ assert -6291200 <= res <= 6291199;
  return (int32_t)res;
}

int32_t mldsa_caddq(int32_t a) {
  /* Branchless sign test: (a + 2^24) < 2^24 iff a < 0 (since |a| <= Q < 2^24). */
  uint32_t shifted = (uint32_t)(a + 16777216);
  uint32_t neg = 1U - (shifted / 16777216U);
  return a + ((int32_t)neg * MLDSA_Q);
}

int32_t mldsa_freeze(int32_t a) {
  int32_t r = mldsa_reduce32(a);
  int32_t f = mldsa_caddq(r);
  //@ assert 0 <= f < 8380417;
  //@ assert ((integer)f - (integer)a) % 8380417 == 0;
  return f;
}

int32_t mldsa_center(int32_t a) {
  int32_t f = mldsa_freeze(a);
  /* Branchless test: f > 4190208 iff (4190208 - f) < 0. */
  int32_t d = 4190208 - f;
  uint32_t shifted = (uint32_t)(d + 16777216);
  uint32_t gt = 1U - (shifted / 16777216U);
  return f - ((int32_t)gt * MLDSA_Q);
}

int32_t mldsa_power2round(int32_t r, int32_t *r0_out) {
  uint32_t ur = (uint32_t)(r + (MLDSA_POWER2ROUND_HALF - 1));
  int32_t r1 = (int32_t)(ur / 8192U);
  int32_t r0 = r - (r1 * 8192);

  //@ assert (integer)r == 8192 * ((integer)r / 8192) + ((integer)r % 8192);
  //@ assert ((integer)r % 8192 <= 4096) ==> (r1 == (integer)r / 8192);
  //@ assert ((integer)r % 8192 > 4096) ==> (r1 == ((integer)r / 8192) + 1);
  *r0_out = r0;
  return r1;
}

int32_t mldsa_decompose(int32_t r, int32_t *r0_out) {
  uint32_t a1_0 = ((uint32_t)r + 127U) / 128U;
  uint32_t a1_1 = ((a1_0 * (uint32_t)MLDSA_DECOMPOSE_MUL) + 2097152U) / 4194304U;
  uint32_t a1_u = a1_1 % 16U;
  int32_t a1 = (int32_t)a1_u;
  int32_t a0 = r - (a1 * MLDSA_DECOMPOSE_ALPHA);
  /* Branchless corner case: if a0 > 4190208 (r >= q - gamma2), subtract q. */
  int32_t d = 4190208 - a0;
  uint32_t shifted = (uint32_t)(d + 16777216);
  uint32_t gt = 1U - (shifted / 16777216U);
  a0 = a0 - ((int32_t)gt * MLDSA_Q);

  //@ assert 0 <= (integer)r / 523776 <= 16;
  //@ assert (integer)r == 523776 * ((integer)r / 523776) + ((integer)r % 523776);
  //@ assert (integer)a1_0 == 4092 * ((integer)r / 523776) + (((integer)r % 523776) + 127) / 128;
  //@ assert (((integer)r % 523776) <= 261888) ==> ((integer)a1_1 == (integer)r / 523776);
  //@ assert (((integer)r % 523776) > 261888) ==> ((integer)a1_1 == ((integer)r / 523776) + 1);
  *r0_out = a0;
  return a1;
}

int32_t mldsa_highbits(int32_t r) {
  int32_t r0 = 0;
  return mldsa_decompose(r, &r0);
}

int32_t mldsa_lowbits(int32_t r) {
  int32_t r0 = 0;
  (void)mldsa_decompose(r, &r0);
  return r0;
}

uint8_t mldsa_make_hint(int32_t z, int32_t r) {
  int32_t rf = mldsa_freeze(r);
  int32_t zf = mldsa_freeze(z);
  int32_t vf = mldsa_freeze(rf + zf);
  int32_t r1 = mldsa_highbits(rf);
  int32_t v1 = mldsa_highbits(vf);
  int32_t diff = r1 - v1;
  uint32_t sq = (uint32_t)(diff * diff);

  //@ assert ((integer)vf - ((integer)r + (integer)z)) % 8380417 == 0;
  //@ assert (integer)vf == MldsaModQ((integer)r + (integer)z);
  //@ assert 0 <= sq <= 225;
  //@ assert sq == 0 <==> r1 == v1;
  /* Branchless non-zero indicator over sq in [0, 225]:
   * sq == 0 => (0 + 255) / 256 == 0; 1 <= sq <= 225 => (sq + 255) / 256 == 1. */
  return (uint8_t)((sq + 255U) / 256U);
}

int32_t mldsa_use_hint(uint8_t h, int32_t r) {
  int32_t rf = mldsa_freeze(r);
  int32_t r0 = 0;
  int32_t r1 = mldsa_decompose(rf, &r0);

  if (h == 0U) {
    return r1;
  }
  if (r0 > 0) {
    return (r1 + 1) % MLDSA_DECOMPOSE_M;
  }
  return (r1 + (MLDSA_DECOMPOSE_M - 1)) % MLDSA_DECOMPOSE_M;
}

int32_t mldsa_poly_check_norm(const int32_t a[256], int32_t bound) {
  uint32_t i = 0U;
  uint32_t bad = 0U;
  int64_t lim = (int64_t)bound - 1LL;

  /*@
    loop invariant 0 <= i <= MLDSA_N;
    loop invariant bad == 0U || bad == 1U;
    loop invariant bad == 0U <==>
      (\forall integer k; 0 <= k < i ==> -bound < a[k] < bound);
    loop assigns i, bad;
    loop variant MLDSA_N - i;
  */
  for (i = 0U; i < MLDSA_N; i++) {
    /* Branchless bounds check over full int32_t range using biased 64-bit arithmetic:
     * a[i] < bound  <==> lim - a[i] >= 0  <==> (lim - a[i] + 2^32) / 2^32 == 1
     * a[i] > -bound <==> a[i] + lim >= 0  <==> (a[i] + lim + 2^32) / 2^32 == 1 */
    int64_t ai = (int64_t)a[i];
    uint64_t s_hi = (uint64_t)((lim - ai) + 4294967296LL);
    uint64_t s_lo = (uint64_t)((ai + lim) + 4294967296LL);
    uint32_t hi_viol = 1U - (uint32_t)(s_hi / 4294967296ULL);
    uint32_t lo_viol = 1U - (uint32_t)(s_lo / 4294967296ULL);
    uint32_t prev_bad = bad;

    //@ assert hi_viol == 0U || hi_viol == 1U;
    //@ assert hi_viol == 0U <==> a[i] < bound;
    //@ assert lo_viol == 0U || lo_viol == 1U;
    //@ assert lo_viol == 0U <==> a[i] > -bound;
    bad = prev_bad | hi_viol | lo_viol;
    //@ assert bad == 0U || bad == 1U;
    //@ assert bad == 0U <==> (prev_bad == 0U && hi_viol == 0U && lo_viol == 0U);
  }
  return (int32_t)bad;
}

void mldsa_poly_reduce(int32_t r[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLDSA_N;
    loop invariant \forall integer k; 0 <= k < i ==>
      -6291200 <= r[k] <= 6291199 &&
      ((integer)r[k] - (integer)\at(r[k], Pre)) % 8380417 == 0;
    loop invariant \forall integer k; i <= k < MLDSA_N ==>
      r[k] == \at(r[k], Pre);
    loop assigns i, r[0 .. MLDSA_N - 1];
    loop variant MLDSA_N - i;
  */
  for (i = 0U; i < MLDSA_N; i++) {
    r[i] = mldsa_reduce32(r[i]);
  }
}

void mldsa_poly_caddq(int32_t r[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLDSA_N;
    loop invariant \forall integer k; 0 <= k < i ==>
      0 <= r[k] < 8380417 &&
      ((integer)r[k] - (integer)\at(r[k], Pre)) % 8380417 == 0;
    loop invariant \forall integer k; i <= k < MLDSA_N ==>
      r[k] == \at(r[k], Pre);
    loop assigns i, r[0 .. MLDSA_N - 1];
    loop variant MLDSA_N - i;
  */
  for (i = 0U; i < MLDSA_N; i++) {
    r[i] = mldsa_caddq(r[i]);
  }
}

void mldsa_poly_freeze(int32_t r[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLDSA_N;
    loop invariant \forall integer k; 0 <= k < i ==>
      0 <= r[k] < 8380417 &&
      ((integer)r[k] - (integer)\at(r[k], Pre)) % 8380417 == 0;
    loop invariant \forall integer k; i <= k < MLDSA_N ==>
      r[k] == \at(r[k], Pre);
    loop assigns i, r[0 .. MLDSA_N - 1];
    loop variant MLDSA_N - i;
  */
  for (i = 0U; i < MLDSA_N; i++) {
    r[i] = mldsa_freeze(r[i]);
  }
}

void mldsa_poly_center(int32_t r[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLDSA_N;
    loop invariant \forall integer k; 0 <= k < i ==>
      -4190208 <= r[k] <= 4190208 &&
      ((integer)r[k] - (integer)\at(r[k], Pre)) % 8380417 == 0;
    loop invariant \forall integer k; i <= k < MLDSA_N ==>
      r[k] == \at(r[k], Pre);
    loop assigns i, r[0 .. MLDSA_N - 1];
    loop variant MLDSA_N - i;
  */
  for (i = 0U; i < MLDSA_N; i++) {
    r[i] = mldsa_center(r[i]);
  }
}

void mldsa_poly_add(int32_t r[256], const int32_t a[256], const int32_t b[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLDSA_N;
    loop invariant \forall integer k; 0 <= k < i ==>
      -6291200 <= r[k] <= 6291199 &&
      ((integer)r[k] - ((integer)\at(a[k], Pre) + (integer)\at(b[k], Pre))) % 8380417 == 0;
    loop invariant \forall integer k; i <= k < MLDSA_N ==>
      a[k] == \at(a[k], Pre) && b[k] == \at(b[k], Pre);
    loop assigns i, r[0 .. MLDSA_N - 1];
    loop variant MLDSA_N - i;
  */
  for (i = 0U; i < MLDSA_N; i++) {
    int32_t sum = a[i] + b[i];
    r[i] = mldsa_reduce32(sum);
  }
}

void mldsa_poly_sub(int32_t r[256], const int32_t a[256], const int32_t b[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLDSA_N;
    loop invariant \forall integer k; 0 <= k < i ==>
      -6291200 <= r[k] <= 6291199 &&
      ((integer)r[k] - ((integer)\at(a[k], Pre) - (integer)\at(b[k], Pre))) % 8380417 == 0;
    loop invariant \forall integer k; i <= k < MLDSA_N ==>
      a[k] == \at(a[k], Pre) && b[k] == \at(b[k], Pre);
    loop assigns i, r[0 .. MLDSA_N - 1];
    loop variant MLDSA_N - i;
  */
  for (i = 0U; i < MLDSA_N; i++) {
    int32_t diff = a[i] - b[i];
    r[i] = mldsa_reduce32(diff);
  }
}

void mldsa_poly_shiftl(int32_t r[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLDSA_N;
    loop invariant \forall integer k; 0 <= k < i ==>
      r[k] == \at(r[k], Pre) * 8192 && 0 <= r[k] < 8380417;
    loop invariant \forall integer k; i <= k < MLDSA_N ==>
      r[k] == \at(r[k], Pre);
    loop assigns i, r[0 .. MLDSA_N - 1];
    loop variant MLDSA_N - i;
  */
  for (i = 0U; i < MLDSA_N; i++) {
    r[i] = r[i] * 8192;
  }
}

void mldsa_ntt(int32_t a[256]) {
  uint32_t layer = 0U;
  uint32_t len = 128U;
  uint32_t k = 0U;

  /*@
    loop invariant 0 <= layer <= 8;
    loop invariant 1 <= len <= 128;
    loop invariant 0 <= k <= 255;
    loop invariant (layer < 8) ==> ((integer)len * ((integer)k + 1) == 128);
    loop invariant (integer)len ==
      (layer == 0 ? 128 : (layer == 1 ? 64 : (layer == 2 ? 32 :
      (layer == 3 ? 16 : (layer == 4 ? 8 : (layer == 5 ? 4 :
      (layer == 6 ? 2 : 1)))))));
    loop invariant \forall integer i; 0 <= i < MLDSA_N ==> -8380416 <= a[i] <= 8380416;
    loop assigns layer, len, k, a[0 .. MLDSA_N - 1];
    loop variant 8 - layer;
  */
  for (layer = 0U; layer < 8U; layer++) {
    uint32_t start = 0U;

    /*@
      loop invariant 0 <= start <= MLDSA_N;
      loop invariant 0 <= k <= 255;
      loop invariant 2 * (integer)len * ((integer)k + 1) == 256 + (integer)start;
      loop invariant \forall integer i; 0 <= i < MLDSA_N ==> -8380416 <= a[i] <= 8380416;
      loop assigns start, k, a[0 .. MLDSA_N - 1];
      loop variant MLDSA_N - start;
    */
    for (start = 0U; start < MLDSA_N; start += (2U * len)) {
      int32_t zeta = 0;
      uint32_t j = 0U;
      k++;
      zeta = mldsa_zeta_mont_const(k);

      /*@
        loop invariant start <= j <= start + len;
        loop invariant start + 2 * len <= MLDSA_N;
        loop invariant \forall integer i; 0 <= i < MLDSA_N ==> -8380416 <= a[i] <= 8380416;
        loop assigns j, a[start .. start + (2U * len) - 1U];
        loop variant (start + len) - j;
      */
      for (j = start; j < (start + len); j++) {
        int32_t t = mldsa_fqmul(zeta, a[j + len]);
        int32_t aj = a[j];
        a[j + len] = mldsa_reduce32(aj - t);
        a[j] = mldsa_reduce32(aj + t);
      }
    }
    if (len > 1U) {
      len /= 2U;
    }
  }
}

void mldsa_invntt(int32_t a[256]) {
  uint32_t layer = 0U;
  uint32_t len = 1U;
  uint32_t k = 256U;
  uint32_t j = 0U;

  /*@
    loop invariant 0 <= layer <= 8;
    loop invariant 1 <= len <= 256;
    loop invariant 1 <= k <= 256;
    loop invariant (integer)len * (integer)k == 256;
    loop invariant (integer)len ==
      (layer == 0 ? 1 : (layer == 1 ? 2 : (layer == 2 ? 4 :
      (layer == 3 ? 8 : (layer == 4 ? 16 : (layer == 5 ? 32 :
      (layer == 6 ? 64 : (layer == 7 ? 128 : 256))))))));
    loop invariant \forall integer i; 0 <= i < MLDSA_N ==> -8380416 <= a[i] <= 8380416;
    loop assigns layer, len, k, a[0 .. MLDSA_N - 1];
    loop variant 8 - layer;
  */
  for (layer = 0U; layer < 8U; layer++) {
    uint32_t start = 0U;

    /*@
      loop invariant 0 <= start <= MLDSA_N;
      loop invariant 1 <= k <= 256;
      loop invariant (integer)start + 2 * (integer)len * (integer)k == 512;
      loop invariant \forall integer i; 0 <= i < MLDSA_N ==> -8380416 <= a[i] <= 8380416;
      loop assigns start, k, a[0 .. MLDSA_N - 1];
      loop variant MLDSA_N - start;
    */
    for (start = 0U; start < MLDSA_N; start += (2U * len)) {
      int32_t zeta = 0;
      uint32_t idx = 0U;
      k--;
      zeta = -mldsa_zeta_mont_const(k);

      /*@
        loop invariant start <= idx <= start + len;
        loop invariant start + 2 * len <= MLDSA_N;
        loop invariant \forall integer i; 0 <= i < MLDSA_N ==> -8380416 <= a[i] <= 8380416;
        loop assigns idx, a[start .. start + (2U * len) - 1U];
        loop variant (start + len) - idx;
      */
      for (idx = start; idx < (start + len); idx++) {
        int32_t t = a[idx];
        int32_t sum = t + a[idx + len];
        int32_t diff = t - a[idx + len];
        a[idx] = mldsa_reduce32(sum);
        a[idx + len] = mldsa_fqmul(zeta, diff);
      }
    }
    len *= 2U;
  }

  /*@
    loop invariant 0 <= j <= MLDSA_N;
    loop invariant \forall integer i; 0 <= i < MLDSA_N ==> -8380416 <= a[i] <= 8380416;
    loop assigns j, a[0 .. MLDSA_N - 1];
    loop variant MLDSA_N - j;
  */
  for (j = 0U; j < MLDSA_N; j++) {
    a[j] = mldsa_fqmul(a[j], MLDSA_F_INVNTT_MONT);
  }
}

void mldsa_poly_pointwise_mul(int32_t c[256], const int32_t a[256], const int32_t b[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLDSA_N;
    loop invariant \forall integer k; 0 <= k < i ==>
      -8380416 <= c[k] <= 8380416 &&
      ((integer)c[k] - (integer)\at(a[k], Pre) * (integer)\at(b[k], Pre)) % 8380417 == 0;
    loop invariant \forall integer k; i <= k < MLDSA_N ==>
      a[k] == \at(a[k], Pre) && b[k] == \at(b[k], Pre);
    loop assigns i, c[0 .. MLDSA_N - 1];
    loop variant MLDSA_N - i;
  */
  for (i = 0U; i < MLDSA_N; i++) {
    int32_t ai = a[i];
    int32_t bi = b[i];
    int32_t t = mldsa_fqmul(ai, bi);
    int32_t p = mldsa_fqmul(t, MLDSA_MONT_R2_MOD_Q);

    //@ assert ((integer)4294967296 * 4294967296 - (integer)MLDSA_MONT_R2_MOD_Q) % 8380417 == 0;
    //@ assert ((integer)4294967296 * 8265825 - 1) % 8380417 == 0;
    //@ assert ((integer)p - (integer)t * 4294967296) % 8380417 == 0;
    //@ assert ((integer)p - (integer)ai * (integer)bi) % 8380417 == 0;
    c[i] = p;
  }
}

void mldsa_poly_pointwise_mul_acc(int32_t acc[256], const int32_t a[256], const int32_t b[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLDSA_N;
    loop invariant \forall integer k; 0 <= k < i ==>
      -6291200 <= acc[k] <= 6291199 &&
      ((integer)acc[k] - ((integer)\at(acc[k], Pre) + (integer)\at(a[k], Pre) * (integer)\at(b[k], Pre))) % 8380417 == 0;
    loop invariant \forall integer k; i <= k < MLDSA_N ==>
      acc[k] == \at(acc[k], Pre);
    loop assigns i, acc[0 .. MLDSA_N - 1];
    loop variant MLDSA_N - i;
  */
  for (i = 0U; i < MLDSA_N; i++) {
    int32_t prev = acc[i];
    int32_t ai = a[i];
    int32_t bi = b[i];
    int32_t t = mldsa_fqmul(ai, bi);
    int32_t p = mldsa_fqmul(t, MLDSA_MONT_R2_MOD_Q);
    int32_t nxt = mldsa_reduce32(prev + p);

    //@ assert ((integer)4294967296 * 4294967296 - (integer)MLDSA_MONT_R2_MOD_Q) % 8380417 == 0;
    //@ assert ((integer)4294967296 * 8265825 - 1) % 8380417 == 0;
    //@ assert ((integer)p - (integer)t * 4294967296) % 8380417 == 0;
    //@ assert ((integer)p - (integer)ai * (integer)bi) % 8380417 == 0;
    //@ assert ((integer)nxt - ((integer)prev + (integer)p)) % 8380417 == 0;
    //@ assert ((integer)nxt - ((integer)prev + (integer)ai * (integer)bi)) % 8380417 == 0;
    acc[i] = nxt;
  }
}
