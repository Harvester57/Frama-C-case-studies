/*
 * mlkem1024_ntt.c -- Pure ISO C99 constant-time FIPS 203 ML-KEM-1024
 * modular arithmetic, standard-domain forward/inverse NTT (Algorithms 9-10),
 * and BaseCaseMultiply (Algorithms 11-12).
 *
 * Verified against the fully closed ACSL specification in mlkem1024_ntt_spec.h.
 * Zero signed right-shifts, zero pointer casts, zero short-circuit &&/|| in loop ifs.
 */
#include "mlkem1024_ntt_spec.h"

static const int16_t MLKEM_ZETAS_MONT[128] = {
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

int16_t mlkem_zeta_mont_const(uint32_t idx) {
  return MLKEM_ZETAS_MONT[idx];
}

int16_t mlkem_mont_reduce(int32_t a) {
  /* Bias a by 1665 * 65536 = 109117440 so it is non-negative mod 65536. */
  uint32_t a_low = ((uint32_t)(a + 109117440)) % 65536U;
  uint32_t u = (a_low * MLKEM_QINV_U16) % 65536U;
  int32_t t = (int32_t)u - ((int32_t)(u / 32768U) * 65536);
  int32_t diff = a - (t * MLKEM_Q);
  uint32_t biased = (uint32_t)(diff + 218169344);
  int32_t res = (int32_t)(biased / 65536U) - MLKEM_Q;

  //@ assert (integer)a_low == ((integer)a + 109117440) % 65536;
  //@ assert -32768 <= t <= 32767;
  //@ assert ((integer)t - (integer)u) % 65536 == 0;
  //@ assert ((integer)diff) % 65536 == 0;
  //@ assert -218166015 <= diff <= 218166015;
  //@ assert -218103808 <= diff <= 218103808;
  //@ assert (integer)res * 65536 == (integer)diff;
  //@ assert -3328 <= res <= 3328;
  return (int16_t)res;
}

int16_t mlkem_fqmul(int16_t a, int16_t b) {
  int32_t prod = (int32_t)a * (int32_t)b;
  return mlkem_mont_reduce(prod);
}

int16_t mlkem_barrett_reduce(int16_t a) {
  /* Bias numerator by 16 * 2^26 = 1073741824 so division by 2^26 is exact shift. */
  int32_t num = ((int32_t)a * MLKEM_BARRETT_V) + 33554432;
  uint32_t biased = (uint32_t)(num + 1073741824);
  uint32_t shifted = biased / (1U << (uint32_t)MLKEM_BARRETT_SHIFT);
  int32_t q_est = (int32_t)shifted - 16;
  int32_t res = (int32_t)a - (q_est * MLKEM_Q);

  //@ assert -627015680 <= num <= 694104385;
  //@ assert 446726144 <= biased <= 1767846209;
  //@ assert (integer)shifted == (integer)biased / 67108864;
  //@ assert -10 <= q_est <= 10;
  //@ assert -1664 <= res <= 1664;
  return (int16_t)res;
}

int16_t mlkem_csubq(int16_t a) {
  int32_t d = (int32_t)a - MLKEM_Q;
  /* Branchless sign test: d + 65536 < 65536 iff d < 0 (a < 3329). */
  uint32_t shifted = (uint32_t)(d + 65536);
  uint32_t neg = 1U - (shifted / 65536U);
  int32_t res = d + ((int32_t)neg * MLKEM_Q);
  return (int16_t)res;
}

int16_t mlkem_freeze(int16_t a) {
  int16_t r = mlkem_barrett_reduce(a);
  return mlkem_csubq((int16_t)((int32_t)r + MLKEM_Q));
}

void mlkem_poly_reduce(int16_t r[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLKEM_N;
    loop invariant \forall integer k; 0 <= k < i ==>
      -1664 <= r[k] <= 1664 &&
      ((integer)r[k] - (integer)\at(r[k], Pre)) % 3329 == 0;
    loop invariant \forall integer k; i <= k < MLKEM_N ==>
      r[k] == \at(r[k], Pre);
    loop assigns i, r[0 .. MLKEM_N - 1];
    loop variant MLKEM_N - i;
  */
  for (i = 0U; i < MLKEM_N; i++) {
    r[i] = mlkem_barrett_reduce(r[i]);
  }
}

void mlkem_poly_canonicalize(int16_t r[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLKEM_N;
    loop invariant \forall integer k; 0 <= k < i ==>
      0 <= r[k] < 3329 &&
      ((integer)r[k] - (integer)\at(r[k], Pre)) % 3329 == 0;
    loop invariant \forall integer k; i <= k < MLKEM_N ==>
      r[k] == \at(r[k], Pre);
    loop assigns i, r[0 .. MLKEM_N - 1];
    loop variant MLKEM_N - i;
  */
  for (i = 0U; i < MLKEM_N; i++) {
    r[i] = mlkem_freeze(r[i]);
  }
}

void mlkem_poly_tomont(int16_t r[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLKEM_N;
    loop invariant \forall integer k; 0 <= k < i ==>
      -3328 <= r[k] <= 3328 &&
      ((integer)r[k] * 65536 - (integer)\at(r[k], Pre) * 1353) % 3329 == 0;
    loop invariant \forall integer k; i <= k < MLKEM_N ==>
      r[k] == \at(r[k], Pre);
    loop assigns i, r[0 .. MLKEM_N - 1];
    loop variant MLKEM_N - i;
  */
  for (i = 0U; i < MLKEM_N; i++) {
    r[i] = mlkem_fqmul(r[i], (int16_t)MLKEM_MONT_R2_MOD_Q);
  }
}

void mlkem_poly_add(int16_t r[256], const int16_t a[256], const int16_t b[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLKEM_N;
    loop invariant \forall integer k; 0 <= k < i ==>
      -1664 <= r[k] <= 1664 &&
      ((integer)r[k] - ((integer)\at(a[k], Pre) + (integer)\at(b[k], Pre))) % 3329 == 0;
    loop invariant \forall integer k; i <= k < MLKEM_N ==>
      a[k] == \at(a[k], Pre) && b[k] == \at(b[k], Pre);
    loop assigns i, r[0 .. MLKEM_N - 1];
    loop variant MLKEM_N - i;
  */
  for (i = 0U; i < MLKEM_N; i++) {
    int16_t sum = (int16_t)((int32_t)a[i] + (int32_t)b[i]);
    r[i] = mlkem_barrett_reduce(sum);
  }
}

void mlkem_poly_sub(int16_t r[256], const int16_t a[256], const int16_t b[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLKEM_N;
    loop invariant \forall integer k; 0 <= k < i ==>
      -1664 <= r[k] <= 1664 &&
      ((integer)r[k] - ((integer)\at(a[k], Pre) - (integer)\at(b[k], Pre))) % 3329 == 0;
    loop invariant \forall integer k; i <= k < MLKEM_N ==>
      a[k] == \at(a[k], Pre) && b[k] == \at(b[k], Pre);
    loop assigns i, r[0 .. MLKEM_N - 1];
    loop variant MLKEM_N - i;
  */
  for (i = 0U; i < MLKEM_N; i++) {
    int16_t diff = (int16_t)((int32_t)a[i] - (int32_t)b[i]);
    r[i] = mlkem_barrett_reduce(diff);
  }
}

void mlkem_ntt(int16_t r[256]) {
  uint32_t layer = 0U;
  uint32_t len = 128U;
  uint32_t k = 1U;

  /*@
    loop invariant 0 <= layer <= 7;
    loop invariant 1 <= len <= 128;
    loop invariant 1 <= k <= 128;
    loop invariant (integer)len * (integer)k == 128;
    loop invariant (integer)len ==
      (layer == 0 ? 128 : (layer == 1 ? 64 : (layer == 2 ? 32 :
      (layer == 3 ? 16 : (layer == 4 ? 8 : (layer == 5 ? 4 :
      (layer == 6 ? 2 : 1)))))));
    loop invariant \forall integer i; 0 <= i < MLKEM_N ==>
      -(3328 * ((integer)layer + 1)) <= r[i] <= 3328 * ((integer)layer + 1);
    loop assigns layer, len, k, r[0 .. MLKEM_N - 1];
    loop variant 7 - layer;
  */
  for (layer = 0U; layer < 7U; layer++) {
    uint32_t start = 0U;

    /*@
      loop invariant 0 <= start <= MLKEM_N;
      loop invariant 1 <= k <= 128;
      loop invariant 2 * (integer)len * (integer)k == 256 + (integer)start;
      loop invariant \forall integer i; 0 <= i < start ==>
        -(3328 * ((integer)layer + 2)) <= r[i] <= 3328 * ((integer)layer + 2);
      loop invariant \forall integer i; start <= i < MLKEM_N ==>
        -(3328 * ((integer)layer + 1)) <= r[i] <= 3328 * ((integer)layer + 1);
      loop assigns start, k, r[0 .. MLKEM_N - 1];
      loop variant MLKEM_N - start;
    */
    for (start = 0U; start < MLKEM_N; start += (2U * len)) {
      int16_t zeta = mlkem_zeta_mont_const(k);
      uint32_t j = 0U;
      k++;

      /*@
        loop invariant start <= j <= start + len;
        loop invariant start + 2 * len <= MLKEM_N;
        loop invariant \forall integer i; 0 <= i < start ==>
          -(3328 * ((integer)layer + 2)) <= r[i] <= 3328 * ((integer)layer + 2);
        loop invariant \forall integer i; start <= i < j ==>
          -(3328 * ((integer)layer + 2)) <= r[i] <= 3328 * ((integer)layer + 2);
        loop invariant \forall integer i; j <= i < start + len ==>
          -(3328 * ((integer)layer + 1)) <= r[i] <= 3328 * ((integer)layer + 1);
        loop invariant \forall integer i; start + len <= i < j + len ==>
          -(3328 * ((integer)layer + 2)) <= r[i] <= 3328 * ((integer)layer + 2);
        loop invariant \forall integer i; j + len <= i < MLKEM_N ==>
          -(3328 * ((integer)layer + 1)) <= r[i] <= 3328 * ((integer)layer + 1);
        loop assigns j, r[start .. start + (2U * len) - 1U];
        loop variant (start + len) - j;
      */
      for (j = start; j < (start + len); j++) {
        int16_t t = mlkem_fqmul(zeta, r[j + len]);
        int16_t rj = r[j];
        r[j + len] = (int16_t)((int32_t)rj - (int32_t)t);
        r[j] = (int16_t)((int32_t)rj + (int32_t)t);
      }
    }
    len /= 2U;
  }

  mlkem_poly_reduce(r);
}

void mlkem_invntt(int16_t r[256]) {
  uint32_t layer = 0U;
  uint32_t len = 2U;
  uint32_t k = 127U;
  uint32_t j = 0U;

  /*@
    loop invariant 0 <= layer <= 7;
    loop invariant 2 <= len <= 256;
    loop invariant 0 <= k <= 127;
    loop invariant (integer)len * ((integer)k + 1) == 256;
    loop invariant (integer)len ==
      (layer == 0 ? 2 : (layer == 1 ? 4 : (layer == 2 ? 8 :
      (layer == 3 ? 16 : (layer == 4 ? 32 : (layer == 5 ? 64 :
      (layer == 6 ? 128 : 256)))))));
    loop invariant \forall integer i; 0 <= i < MLKEM_N ==> -3328 <= r[i] <= 3328;
    loop assigns layer, len, k, r[0 .. MLKEM_N - 1];
    loop variant 7 - layer;
  */
  for (layer = 0U; layer < 7U; layer++) {
    uint32_t start = 0U;

    /*@
      loop invariant 0 <= start <= MLKEM_N;
      loop invariant 0 <= k <= 127;
      loop invariant (integer)start + 2 * (integer)len * ((integer)k + 1) == 512;
      loop invariant \forall integer i; 0 <= i < MLKEM_N ==> -3328 <= r[i] <= 3328;
      loop assigns start, k, r[0 .. MLKEM_N - 1];
      loop variant MLKEM_N - start;
    */
    for (start = 0U; start < MLKEM_N; start += (2U * len)) {
      int16_t zeta = mlkem_zeta_mont_const(k);
      uint32_t idx = 0U;
      k--;

      /*@
        loop invariant start <= idx <= start + len;
        loop invariant start + 2 * len <= MLKEM_N;
        loop invariant \forall integer i; 0 <= i < MLKEM_N ==> -3328 <= r[i] <= 3328;
        loop assigns idx, r[start .. start + (2U * len) - 1U];
        loop variant (start + len) - idx;
      */
      for (idx = start; idx < (start + len); idx++) {
        int16_t t = r[idx];
        int16_t sum = (int16_t)((int32_t)t + (int32_t)r[idx + len]);
        int16_t diff = (int16_t)((int32_t)r[idx + len] - (int32_t)t);
        r[idx] = mlkem_barrett_reduce(sum);
        r[idx + len] = mlkem_fqmul(zeta, diff);
      }
    }
    len *= 2U;
  }

  /*@
    loop invariant 0 <= j <= MLKEM_N;
    loop invariant \forall integer i; 0 <= i < MLKEM_N ==> -3328 <= r[i] <= 3328;
    loop assigns j, r[0 .. MLKEM_N - 1];
    loop variant MLKEM_N - j;
  */
  for (j = 0U; j < MLKEM_N; j++) {
    r[j] = mlkem_fqmul(r[j], (int16_t)MLKEM_F_INVNTT_MONT);
  }
}

void mlkem_basemul_pair(int16_t r[2], const int16_t a[2],
                        const int16_t b[2], int16_t zeta_mont) {
  int16_t a0 = a[0];
  int16_t a1 = a[1];
  int16_t b0 = b[0];
  int16_t b1 = b[1];
  int16_t a0_m = mlkem_fqmul(a0, (int16_t)MLKEM_MONT_R2_MOD_Q);
  int16_t a1_m = mlkem_fqmul(a1, (int16_t)MLKEM_MONT_R2_MOD_Q);
  int16_t t0 = mlkem_fqmul(a1_m, b1);
  int16_t t1 = mlkem_fqmul(t0, zeta_mont);
  int16_t t2 = mlkem_fqmul(a0_m, b0);
  int16_t t3 = mlkem_fqmul(a0_m, b1);
  int16_t t4 = mlkem_fqmul(a1_m, b0);

  r[0] = mlkem_barrett_reduce((int16_t)((int32_t)t1 + (int32_t)t2));
  r[1] = mlkem_barrett_reduce((int16_t)((int32_t)t3 + (int32_t)t4));
}

void mlkem_poly_basemul(int16_t r[256], const int16_t a[256], const int16_t b[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= 64;
    loop invariant \forall integer k; 0 <= k < 4 * i ==> -1664 <= r[k] <= 1664;
    loop assigns i, r[0 .. MLKEM_N - 1];
    loop variant 64 - i;
  */
  for (i = 0U; i < 64U; i++) {
    int16_t z = mlkem_zeta_mont_const(64U + i);
    uint32_t base = 4U * i;
    mlkem_basemul_pair(&r[base], &a[base], &b[base], z);
    mlkem_basemul_pair(&r[base + 2U], &a[base + 2U], &b[base + 2U], (int16_t)(-z));
  }
}

void mlkem_poly_basemul_acc(int16_t acc[256], const int16_t a[256], const int16_t b[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= 64;
    loop invariant \forall integer k; 0 <= k < 4 * i ==> -1664 <= acc[k] <= 1664;
    loop invariant \forall integer k; 4 * i <= k < MLKEM_N ==> -3328 <= acc[k] <= 3328;
    loop assigns i, acc[0 .. MLKEM_N - 1];
    loop variant 64 - i;
  */
  for (i = 0U; i < 64U; i++) {
    int16_t z = mlkem_zeta_mont_const(64U + i);
    int16_t p0[2] = { 0, 0 };
    int16_t p1[2] = { 0, 0 };
    uint32_t base = 4U * i;

    mlkem_basemul_pair(p0, &a[base], &b[base], z);
    mlkem_basemul_pair(p1, &a[base + 2U], &b[base + 2U], (int16_t)(-z));

    acc[base] = mlkem_barrett_reduce((int16_t)((int32_t)acc[base] + (int32_t)p0[0]));
    acc[base + 1U] = mlkem_barrett_reduce((int16_t)((int32_t)acc[base + 1U] + (int32_t)p0[1]));
    acc[base + 2U] = mlkem_barrett_reduce((int16_t)((int32_t)acc[base + 2U] + (int32_t)p1[0]));
    acc[base + 3U] = mlkem_barrett_reduce((int16_t)((int32_t)acc[base + 3U] + (int32_t)p1[1]));
  }
}
