/*
 * mldsa87_keygen.c -- Pure ISO C99 FIPS 204 ML-DSA-87 Layer 3 implementation
 * (k = 8, l = 7, pk = 2592 B, sk = 4896 B).
 *
 * Implements:
 *   - Branchless mldsa_ct_memeq and DSE-proof mldsa_secure_zero / mldsa_secure_zero_i32
 *   - mldsa87_prepare_keygen_seed (xi || k || l domain separation)
 *   - Algorithm 32 (mldsa87_expand_a), Algorithm 33 (mldsa87_expand_s)
 *   - Standard-domain NTT matrix-vector multiply (mldsa87_mat_vec_mul)
 *   - Algorithms 22-25 (pkEncode/pkDecode/skEncode/skDecode with strict eta2)
 *   - Algorithm 6 (mldsa87_keygen_internal) with row-by-row A_hat streaming,
 *     streaming SHAKE256 on xi, and DSE-proof secret zeroization on every exit
 *
 * Constant-time scope: key-encoding/decoding, NTT/arithmetic, mldsa_ct_memeq,
 * and secret zeroization are branchless over secret data; FIPS 204 rejection
 * sampling in ExpandA (public rho) and ExpandS (RejBoundedPoly) has
 * data-dependent control flow.
 */
#include "mldsa87_keygen_spec.h"

uint8_t mldsa_ct_memeq(const uint8_t *a, const uint8_t *b, uint32_t len) {
  uint32_t diff = 0U;
  uint32_t i;

  /*@
    loop invariant 0 <= i <= len;
    loop invariant diff <= 255U;
    loop invariant (diff == 0U) <==> (\forall integer k; 0 <= k < i ==> a[k] == b[k]);
    loop assigns i, diff;
    loop variant len - i;
  */
  for (i = 0U; i < len; i++) {
    uint32_t prev_diff = diff;
    uint32_t x = (uint32_t)(a[i] ^ b[i]);
    /*@ assert (x == 0U) <==> (a[i] == b[i]); */
    /*@ assert 0U <= x <= 255U; */
    diff = prev_diff | x;
    /*@ assert 0U <= diff <= 255U; */
    /*@ assert (diff == 0U) <==> (prev_diff == 0U && x == 0U); */
  }

  /* Branchless zero test over diff in [0, 255]:
   * diff == 0 => (0U - 1U) == 0xFFFFFFFFU => >> 31U == 1U
   * 1..255    => (diff - 1U) in [0, 254]  => >> 31U == 0U
   */
  /*@ assert diff == 0U ==> ((uint32_t)(diff - 1U) >> 31U) == 1U; */
  /*@ assert 1U <= diff <= 255U ==> ((uint32_t)(diff - 1U) >> 31U) == 0U; */
  return (uint8_t)((diff - 1U) >> 31U);
}

void mldsa_secure_zero(uint8_t *buf, uint32_t len) {
  volatile uint8_t *vp = buf;
  uint32_t i;

  /*@
    loop invariant 0 <= i <= len;
    loop invariant \forall integer k; 0 <= k < i ==> buf[k] == 0;
    loop assigns i, buf[0 .. (len > 0 ? (integer)len - 1 : -1)];
    loop variant len - i;
  */
  for (i = 0U; i < len; i++) {
    /* Volatile byte-write sink prevents GCC/Clang/CompCert -O2 dead-store
     * elimination; the matching non-volatile store restores the exact WP value. */
    vp[i] = 0U;
    buf[i] = 0U;
  }
}

void mldsa_secure_zero_i32(int32_t *buf, uint32_t len) {
  volatile int32_t *vp = buf;
  uint32_t i;

  /*@
    loop invariant 0 <= i <= len;
    loop invariant \forall integer k; 0 <= k < i ==> buf[k] == 0;
    loop assigns i, buf[0 .. (len > 0 ? (integer)len - 1 : -1)];
    loop variant len - i;
  */
  for (i = 0U; i < len; i++) {
    vp[i] = 0;
    buf[i] = 0;
  }
}

/*@
  requires \valid(st);
  terminates \true;
  exits \false;
  assigns *st;
  ensures \forall integer i; 0 <= i < KECCAK_STATE_LANES ==> st->lanes[i] == 0;
  ensures st->rate == 0 && st->pos == 0 && st->ds == 0 && st->finalized == 0;
*/
static void keygen_zero_keccak(keccak_state_t *st) {
  volatile uint64_t *vl = st->lanes;
  volatile uint32_t *vr = &st->rate;
  volatile uint32_t *vp = &st->pos;
  volatile uint8_t *vd = &st->ds;
  volatile uint8_t *vf = &st->finalized;
  uint32_t i;

  /*@
    loop invariant 0 <= i <= KECCAK_STATE_LANES;
    loop invariant \forall integer k; 0 <= k < i ==> st->lanes[k] == 0;
    loop assigns i, st->lanes[0 .. KECCAK_STATE_LANES - 1];
    loop variant KECCAK_STATE_LANES - i;
  */
  for (i = 0U; i < KECCAK_STATE_LANES; i++) {
    vl[i] = 0ULL;
    st->lanes[i] = 0ULL;
  }
  *vr = 0U;
  st->rate = 0U;
  *vp = 0U;
  st->pos = 0U;
  *vd = 0U;
  st->ds = 0U;
  *vf = 0U;
  st->finalized = 0U;
}

/*@
  requires \valid(v + (0 .. MLDSA_L - 1));
  terminates \true;
  exits \false;
  assigns v[0 .. MLDSA_L - 1][0 .. MLDSA_N - 1];
  ensures \forall integer j, k; 0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==> v[j][k] == 0;
*/
static void zero_polyvec_l(int32_t v[7][256]) {
  uint32_t j;

  /*@
    loop invariant 0 <= j <= MLDSA_L;
    loop invariant \forall integer r, k; 0 <= r < j && 0 <= k < MLDSA_N ==> v[r][k] == 0;
    loop assigns j, v[0 .. MLDSA_L - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_L - j;
  */
  for (j = 0U; j < MLDSA_L; j++) {
    mldsa_secure_zero_i32(v[j], MLDSA_N);
  }
}

/*@
  requires \valid(v + (0 .. MLDSA_K - 1));
  terminates \true;
  exits \false;
  assigns v[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
  ensures \forall integer i, k; 0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==> v[i][k] == 0;
*/
static void zero_polyvec_k(int32_t v[8][256]) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop invariant \forall integer r, k; 0 <= r < i && 0 <= k < MLDSA_N ==> v[r][k] == 0;
    loop assigns i, v[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    mldsa_secure_zero_i32(v[i], MLDSA_N);
  }
}

void mldsa87_prepare_keygen_seed(uint8_t out[34], const uint8_t xi[32]) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= MLDSA_SEED_BYTES;
    loop invariant \forall integer k; 0 <= k < i ==> out[k] == xi[k];
    loop assigns i, out[0 .. MLDSA_SEED_BYTES - 1];
    loop variant MLDSA_SEED_BYTES - i;
  */
  for (i = 0U; i < MLDSA_SEED_BYTES; i++) {
    out[i] = xi[i];
  }
  out[MLDSA_SEED_BYTES] = (uint8_t)MLDSA_K;
  out[MLDSA_SEED_BYTES + 1U] = (uint8_t)MLDSA_L;
}

int mldsa87_expand_a(int32_t a_hat[8][7][256], const uint8_t rho[32]) {
  uint32_t i;
  uint32_t j;

  if (a_hat == NULL || rho == NULL) {
    return -1;
  }

  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop invariant \forall integer r, c, k;
      0 <= r < i && 0 <= c < MLDSA_L && 0 <= k < MLDSA_N ==>
        0 <= a_hat[r][c][k] < MLDSA_Q;
    loop assigns i, j, a_hat[0 .. MLDSA_K - 1][0 .. MLDSA_L - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    /*@
      loop invariant 0 <= j <= MLDSA_L;
      loop invariant \forall integer c, k;
        0 <= c < j && 0 <= k < MLDSA_N ==>
          0 <= a_hat[i][c][k] < MLDSA_Q;
      loop assigns j, a_hat[i][0 .. MLDSA_L - 1][0 .. MLDSA_N - 1];
      loop variant MLDSA_L - j;
    */
    for (j = 0U; j < MLDSA_L; j++) {
      if (mldsa_rej_ntt_poly(a_hat[i][j], rho, (uint8_t)j, (uint8_t)i) != 0) {
        return -1;
      }
    }
  }
  return 0;
}

int mldsa87_expand_s(int32_t s1[7][256],
                     int32_t s2[8][256],
                     const uint8_t rho_prime[64]) {
  uint32_t j;
  uint32_t i;

  if (s1 == NULL || s2 == NULL || rho_prime == NULL) {
    return -1;
  }

  /*@
    loop invariant 0 <= j <= MLDSA_L;
    loop invariant \forall integer r, k;
      0 <= r < j && 0 <= k < MLDSA_N ==> -2 <= s1[r][k] <= 2;
    loop assigns j, s1[0 .. MLDSA_L - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_L - j;
  */
  for (j = 0U; j < MLDSA_L; j++) {
    if (mldsa_rej_bounded_poly(s1[j], rho_prime, (uint16_t)j) != 0) {
      zero_polyvec_l(s1);
      zero_polyvec_k(s2);
      return -1;
    }
  }

  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop invariant \forall integer r, k;
      0 <= r < i && 0 <= k < MLDSA_N ==> -2 <= s2[r][k] <= 2;
    loop assigns i, s2[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    if (mldsa_rej_bounded_poly(s2[i], rho_prime, (uint16_t)(MLDSA_L + i)) != 0) {
      zero_polyvec_l(s1);
      zero_polyvec_k(s2);
      return -1;
    }
  }
  return 0;
}

/*@
  requires -8380416 <= a <= 8380416;
  requires -8380416 <= b <= 8380416;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures -8380416 <= \result <= 8380416;
  ensures ((integer)\result - (integer)a * (integer)b) % 8380417 == 0;
*/
static int32_t scalar_mul_modq(int32_t a, int32_t b) {
  int32_t t = mldsa_fqmul(a, b);
  int32_t p = mldsa_fqmul(t, MLDSA_MONT_R2_MOD_Q);

  //@ assert ((integer)4294967296 * 4294967296 - (integer)MLDSA_MONT_R2_MOD_Q) % 8380417 == 0;
  //@ assert ((integer)4294967296 * 8265825 - 1) % 8380417 == 0;
  //@ assert ((integer)p - (integer)t * 4294967296) % 8380417 == 0;
  //@ assert ((integer)p - (integer)a * (integer)b) % 8380417 == 0;
  return p;
}

/*@
  logic integer MldsaRow7{L}(int32_t (*row)[256],
                             int32_t (*v_hat)[256],
                             integer k) =
    (integer)row[0][k] * (integer)v_hat[0][k] +
    (integer)row[1][k] * (integer)v_hat[1][k] +
    (integer)row[2][k] * (integer)v_hat[2][k] +
    (integer)row[3][k] * (integer)v_hat[3][k] +
    (integer)row[4][k] * (integer)v_hat[4][k] +
    (integer)row[5][k] * (integer)v_hat[5][k] +
    (integer)row[6][k] * (integer)v_hat[6][k];
*/

/*@
  requires 0 <= k < MLDSA_N;
  requires \valid_read(row + (0 .. MLDSA_L - 1));
  requires \valid_read(v_hat + (0 .. MLDSA_L - 1));
  requires \forall integer j; 0 <= j < MLDSA_L ==> -8380416 <= row[j][k] <= 8380416;
  requires \forall integer j; 0 <= j < MLDSA_L ==> -8380416 <= v_hat[j][k] <= 8380416;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures -6291200 <= \result <= 6291199;
  ensures ((integer)\result - MldsaRow7(row, v_hat, (integer)k)) % 8380417 == 0;
*/
static int32_t dot7_at(const int32_t row[7][256],
                       const int32_t v_hat[7][256],
                       uint32_t k) {
  int32_t p0 = scalar_mul_modq(row[0][k], v_hat[0][k]);
  int32_t p1 = scalar_mul_modq(row[1][k], v_hat[1][k]);
  int32_t p2 = scalar_mul_modq(row[2][k], v_hat[2][k]);
  int32_t p3 = scalar_mul_modq(row[3][k], v_hat[3][k]);
  int32_t p4 = scalar_mul_modq(row[4][k], v_hat[4][k]);
  int32_t p5 = scalar_mul_modq(row[5][k], v_hat[5][k]);
  int32_t p6 = scalar_mul_modq(row[6][k], v_hat[6][k]);
  int32_t s = p0 + p1 + p2 + p3 + p4 + p5 + p6;
  int32_t r = mldsa_reduce32(s);

  /*@ assert
    \let d0 = (integer)p0 - (integer)row[0][k] * (integer)v_hat[0][k];
    \let d1 = (integer)p1 - (integer)row[1][k] * (integer)v_hat[1][k];
    \let d2 = (integer)p2 - (integer)row[2][k] * (integer)v_hat[2][k];
    \let d3 = (integer)p3 - (integer)row[3][k] * (integer)v_hat[3][k];
    \let d4 = (integer)p4 - (integer)row[4][k] * (integer)v_hat[4][k];
    \let d5 = (integer)p5 - (integer)row[5][k] * (integer)v_hat[5][k];
    \let d6 = (integer)p6 - (integer)row[6][k] * (integer)v_hat[6][k];
    \let dr = (integer)r - (integer)s;
    d0 == 8380417 * (d0 / 8380417) && d1 == 8380417 * (d1 / 8380417) &&
    d2 == 8380417 * (d2 / 8380417) && d3 == 8380417 * (d3 / 8380417) &&
    d4 == 8380417 * (d4 / 8380417) && d5 == 8380417 * (d5 / 8380417) &&
    d6 == 8380417 * (d6 / 8380417) && dr == 8380417 * (dr / 8380417); */
  /*@ assert
    \let d0 = (integer)p0 - (integer)row[0][k] * (integer)v_hat[0][k];
    \let d1 = (integer)p1 - (integer)row[1][k] * (integer)v_hat[1][k];
    \let d2 = (integer)p2 - (integer)row[2][k] * (integer)v_hat[2][k];
    \let d3 = (integer)p3 - (integer)row[3][k] * (integer)v_hat[3][k];
    \let d4 = (integer)p4 - (integer)row[4][k] * (integer)v_hat[4][k];
    \let d5 = (integer)p5 - (integer)row[5][k] * (integer)v_hat[5][k];
    \let d6 = (integer)p6 - (integer)row[6][k] * (integer)v_hat[6][k];
    \let dr = (integer)r - (integer)s;
    ((integer)r - MldsaRow7(row, v_hat, (integer)k)) ==
    8380417 * ((dr / 8380417) + (d0 / 8380417) + (d1 / 8380417) +
               (d2 / 8380417) + (d3 / 8380417) + (d4 / 8380417) +
               (d5 / 8380417) + (d6 / 8380417)); */
  return r;
}

/*@
  requires \valid(out + (0 .. MLDSA_N - 1));
  requires \valid_read(row + (0 .. MLDSA_L - 1));
  requires \valid_read(v_hat + (0 .. MLDSA_L - 1));
  requires \separated(out + (0 .. MLDSA_N - 1), row + (0 .. MLDSA_L - 1));
  requires \separated(out + (0 .. MLDSA_N - 1), v_hat + (0 .. MLDSA_L - 1));
  requires \forall integer j, k;
    0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==> -8380416 <= row[j][k] <= 8380416;
  requires \forall integer j, k;
    0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==> -8380416 <= v_hat[j][k] <= 8380416;
  terminates \true;
  exits \false;
  assigns out[0 .. MLDSA_N - 1];
  ensures \forall integer k; 0 <= k < MLDSA_N ==>
    -6291200 <= out[k] <= 6291199 &&
    ((integer)out[k] - ((integer)row[0][k] * (integer)v_hat[0][k] +
                        (integer)row[1][k] * (integer)v_hat[1][k] +
                        (integer)row[2][k] * (integer)v_hat[2][k] +
                        (integer)row[3][k] * (integer)v_hat[3][k] +
                        (integer)row[4][k] * (integer)v_hat[4][k] +
                        (integer)row[5][k] * (integer)v_hat[5][k] +
                        (integer)row[6][k] * (integer)v_hat[6][k])) % 8380417 == 0;
*/
static void mat_vec_mul_row(int32_t out[256],
                            const int32_t row[7][256],
                            const int32_t v_hat[7][256]) {
  uint32_t k;

  /*@
    loop invariant 0 <= k <= MLDSA_N;
    loop invariant \forall integer m; 0 <= m < k ==>
      -6291200 <= out[m] <= 6291199 &&
      ((integer)out[m] - MldsaRow7{Pre}(row, v_hat, m)) % 8380417 == 0;
    loop assigns k, out[0 .. MLDSA_N - 1];
    loop variant MLDSA_N - k;
  */
  for (k = 0U; k < MLDSA_N; k++) {
    int32_t r = dot7_at(row, v_hat, k);
    /*@ assert
      \let kk = (integer)k;
      row[0][kk] == \at(row[0][kk], Pre) && v_hat[0][kk] == \at(v_hat[0][kk], Pre) &&
      row[1][kk] == \at(row[1][kk], Pre) && v_hat[1][kk] == \at(v_hat[1][kk], Pre) &&
      row[2][kk] == \at(row[2][kk], Pre) && v_hat[2][kk] == \at(v_hat[2][kk], Pre) &&
      row[3][kk] == \at(row[3][kk], Pre) && v_hat[3][kk] == \at(v_hat[3][kk], Pre) &&
      row[4][kk] == \at(row[4][kk], Pre) && v_hat[4][kk] == \at(v_hat[4][kk], Pre) &&
      row[5][kk] == \at(row[5][kk], Pre) && v_hat[5][kk] == \at(v_hat[5][kk], Pre) &&
      row[6][kk] == \at(row[6][kk], Pre) && v_hat[6][kk] == \at(v_hat[6][kk], Pre); */
    //@ assert MldsaRow7(row, v_hat, (integer)k) == MldsaRow7{Pre}(row, v_hat, (integer)k);
    //@ assert ((integer)r - MldsaRow7{Pre}(row, v_hat, (integer)k)) % 8380417 == 0;
    out[k] = r;
  }
  /*@ assert \forall integer c, m; 0 <= c < MLDSA_L && 0 <= m < MLDSA_N ==>
        row[c][m] == \at(row[c][m], Pre) && v_hat[c][m] == \at(v_hat[c][m], Pre); */
  /*@ assert \forall integer m; 0 <= m < MLDSA_N ==>
        MldsaRow7(row, v_hat, m) == MldsaRow7{Pre}(row, v_hat, m); */
}

void mldsa87_mat_vec_mul(int32_t out_hat[8][256],
                         const int32_t a_hat[8][7][256],
                         const int32_t v_hat[7][256]) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop invariant \forall integer r, k;
      0 <= r < i && 0 <= k < MLDSA_N ==>
        -6291200 <= out_hat[r][k] <= 6291199 &&
        ((integer)out_hat[r][k] - MldsaRowDot7{Pre}(a_hat, v_hat, r, k)) % 8380417 == 0;
    loop assigns i, out_hat[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    mat_vec_mul_row(out_hat[i], a_hat[i], v_hat);
    /*@ assert \forall integer r, c, k; 0 <= r < MLDSA_K && 0 <= c < MLDSA_L && 0 <= k < MLDSA_N ==>
          a_hat[r][c][k] == \at(a_hat[r][c][k], Pre) &&
          v_hat[c][k] == \at(v_hat[c][k], Pre); */
    /*@ assert \forall integer r, k;
          0 <= r < i && 0 <= k < MLDSA_N ==>
            out_hat[r][k] == \at(out_hat[r][k], LoopCurrent); */
    /*@ assert \forall integer k; 0 <= k < MLDSA_N ==>
          MldsaRowDot7{Pre}(a_hat, v_hat, (integer)i, k) ==
          ((integer)a_hat[i][0][k] * (integer)v_hat[0][k] +
           (integer)a_hat[i][1][k] * (integer)v_hat[1][k] +
           (integer)a_hat[i][2][k] * (integer)v_hat[2][k] +
           (integer)a_hat[i][3][k] * (integer)v_hat[3][k] +
           (integer)a_hat[i][4][k] * (integer)v_hat[4][k] +
           (integer)a_hat[i][5][k] * (integer)v_hat[5][k] +
           (integer)a_hat[i][6][k] * (integer)v_hat[6][k]); */
    /*@ assert \forall integer k; 0 <= k < MLDSA_N ==>
          -6291200 <= out_hat[i][k] <= 6291199 &&
          ((integer)out_hat[i][k] - MldsaRowDot7{Pre}(a_hat, v_hat, (integer)i, k)) % 8380417 == 0; */
  }
  /*@ assert \forall integer r, c, k;
        0 <= r < MLDSA_K && 0 <= c < MLDSA_L && 0 <= k < MLDSA_N ==>
          a_hat[r][c][k] == \at(a_hat[r][c][k], Pre) &&
          v_hat[c][k] == \at(v_hat[c][k], Pre); */
  /*@ assert \forall integer r, k;
        0 <= r < MLDSA_K && 0 <= k < MLDSA_N ==>
          MldsaRowDot7(a_hat, v_hat, r, k) == MldsaRowDot7{Pre}(a_hat, v_hat, r, k); */
}

void mldsa87_pack_pk(uint8_t pk[2592],
                     const uint8_t rho[32],
                     const int32_t t1[8][256]) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= MLDSA_SEED_BYTES;
    loop invariant \forall integer k; 0 <= k < i ==> pk[k] == rho[k];
    loop assigns i, pk[0 .. MLDSA_SEED_BYTES - 1];
    loop variant MLDSA_SEED_BYTES - i;
  */
  for (i = 0U; i < MLDSA_SEED_BYTES; i++) {
    pk[i] = rho[i];
  }

  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop invariant \forall integer k; 0 <= k < MLDSA_SEED_BYTES ==> pk[k] == rho[k];
    loop assigns i, pk[MLDSA_SEED_BYTES .. MLDSA_PK_BYTES - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    mldsa_pack_t1(pk + MLDSA_SEED_BYTES + (i * MLDSA_POLYT1_PACKEDBYTES), t1[i]);
  }
}

void mldsa87_unpack_pk(uint8_t rho[32],
                       int32_t t1[8][256],
                       const uint8_t pk[2592]) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= MLDSA_SEED_BYTES;
    loop invariant \forall integer k; 0 <= k < i ==> rho[k] == pk[k];
    loop assigns i, rho[0 .. MLDSA_SEED_BYTES - 1];
    loop variant MLDSA_SEED_BYTES - i;
  */
  for (i = 0U; i < MLDSA_SEED_BYTES; i++) {
    rho[i] = pk[i];
  }

  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop invariant \forall integer k; 0 <= k < MLDSA_SEED_BYTES ==> rho[k] == pk[k];
    loop invariant \forall integer r, k;
      0 <= r < i && 0 <= k < MLDSA_N ==> 0 <= t1[r][k] < 1024;
    loop assigns i, t1[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    mldsa_unpack_t1(t1[i], pk + MLDSA_SEED_BYTES + (i * MLDSA_POLYT1_PACKEDBYTES));
  }
}

void mldsa87_pack_sk(uint8_t sk[4896],
                     const uint8_t rho[32],
                     const uint8_t k_key[32],
                     const uint8_t tr[64],
                     const int32_t s1[7][256],
                     const int32_t s2[8][256],
                     const int32_t t0[8][256]) {
  uint32_t i;
  uint32_t s1_off = MLDSA_SEED_BYTES + MLDSA_SEED_BYTES + MLDSA_TR_BYTES;
  uint32_t s2_off = s1_off + (MLDSA_L * MLDSA_POLYETA_PACKEDBYTES);
  uint32_t t0_off = s2_off + (MLDSA_K * MLDSA_POLYETA_PACKEDBYTES);

  /*@
    loop invariant 0 <= i <= MLDSA_SEED_BYTES;
    loop invariant \forall integer k; 0 <= k < i ==>
      sk[k] == rho[k] && sk[MLDSA_SEED_BYTES + k] == k_key[k];
    loop assigns i, sk[0 .. 63];
    loop variant MLDSA_SEED_BYTES - i;
  */
  for (i = 0U; i < MLDSA_SEED_BYTES; i++) {
    sk[i] = rho[i];
    sk[MLDSA_SEED_BYTES + i] = k_key[i];
  }

  /*@
    loop invariant 0 <= i <= MLDSA_TR_BYTES;
    loop invariant \forall integer k; 0 <= k < MLDSA_SEED_BYTES ==>
      sk[k] == rho[k] && sk[MLDSA_SEED_BYTES + k] == k_key[k];
    loop invariant \forall integer k; 0 <= k < i ==> sk[64 + k] == tr[k];
    loop assigns i, sk[64 .. 127];
    loop variant MLDSA_TR_BYTES - i;
  */
  for (i = 0U; i < MLDSA_TR_BYTES; i++) {
    sk[64U + i] = tr[i];
  }

  /*@
    loop invariant 0 <= i <= MLDSA_L;
    loop invariant \forall integer k; 0 <= k < MLDSA_SEED_BYTES ==>
      sk[k] == rho[k] && sk[MLDSA_SEED_BYTES + k] == k_key[k];
    loop invariant \forall integer k; 0 <= k < MLDSA_TR_BYTES ==> sk[64 + k] == tr[k];
    loop assigns i, sk[s1_off .. s2_off - 1];
    loop variant MLDSA_L - i;
  */
  for (i = 0U; i < MLDSA_L; i++) {
    mldsa_pack_eta2(sk + s1_off + (i * MLDSA_POLYETA_PACKEDBYTES), s1[i]);
  }

  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop invariant \forall integer k; 0 <= k < MLDSA_SEED_BYTES ==>
      sk[k] == rho[k] && sk[MLDSA_SEED_BYTES + k] == k_key[k];
    loop invariant \forall integer k; 0 <= k < MLDSA_TR_BYTES ==> sk[64 + k] == tr[k];
    loop assigns i, sk[s2_off .. t0_off - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    mldsa_pack_eta2(sk + s2_off + (i * MLDSA_POLYETA_PACKEDBYTES), s2[i]);
  }

  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop invariant \forall integer k; 0 <= k < MLDSA_SEED_BYTES ==>
      sk[k] == rho[k] && sk[MLDSA_SEED_BYTES + k] == k_key[k];
    loop invariant \forall integer k; 0 <= k < MLDSA_TR_BYTES ==> sk[64 + k] == tr[k];
    loop assigns i, sk[t0_off .. MLDSA_SK_BYTES - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    mldsa_pack_t0(sk + t0_off + (i * MLDSA_POLYT0_PACKEDBYTES), t0[i]);
  }
}

int mldsa87_unpack_sk(uint8_t rho[32],
                      uint8_t k_key[32],
                      uint8_t tr[64],
                      int32_t s1[7][256],
                      int32_t s2[8][256],
                      int32_t t0[8][256],
                      const uint8_t sk[4896]) {
  uint32_t i;
  uint32_t s1_off = MLDSA_SEED_BYTES + MLDSA_SEED_BYTES + MLDSA_TR_BYTES;
  uint32_t s2_off = s1_off + (MLDSA_L * MLDSA_POLYETA_PACKEDBYTES);
  uint32_t t0_off = s2_off + (MLDSA_K * MLDSA_POLYETA_PACKEDBYTES);

  if (rho == NULL || k_key == NULL || tr == NULL ||
      s1 == NULL || s2 == NULL || t0 == NULL || sk == NULL) {
    return -1;
  }

  /*@
    loop invariant 0 <= i <= MLDSA_SEED_BYTES;
    loop invariant \forall integer k; 0 <= k < i ==>
      rho[k] == sk[k] && k_key[k] == sk[MLDSA_SEED_BYTES + k];
    loop assigns i, rho[0 .. MLDSA_SEED_BYTES - 1], k_key[0 .. MLDSA_SEED_BYTES - 1];
    loop variant MLDSA_SEED_BYTES - i;
  */
  for (i = 0U; i < MLDSA_SEED_BYTES; i++) {
    rho[i] = sk[i];
    k_key[i] = sk[MLDSA_SEED_BYTES + i];
  }

  /*@
    loop invariant 0 <= i <= MLDSA_TR_BYTES;
    loop invariant \forall integer k; 0 <= k < MLDSA_SEED_BYTES ==>
      rho[k] == sk[k] && k_key[k] == sk[MLDSA_SEED_BYTES + k];
    loop invariant \forall integer k; 0 <= k < i ==> tr[k] == sk[64 + k];
    loop assigns i, tr[0 .. MLDSA_TR_BYTES - 1];
    loop variant MLDSA_TR_BYTES - i;
  */
  for (i = 0U; i < MLDSA_TR_BYTES; i++) {
    tr[i] = sk[64U + i];
  }

  /*@
    loop invariant 0 <= i <= MLDSA_L;
    loop invariant \forall integer k; 0 <= k < MLDSA_SEED_BYTES ==>
      rho[k] == sk[k] && k_key[k] == sk[MLDSA_SEED_BYTES + k];
    loop invariant \forall integer k; 0 <= k < MLDSA_TR_BYTES ==> tr[k] == sk[64 + k];
    loop invariant \forall integer r, k;
      0 <= r < i && 0 <= k < MLDSA_N ==>
        MldsaDecodeEta2Raw(sk + (128 + r * MLDSA_POLYETA_PACKEDBYTES), k) <= 4 &&
        -2 <= s1[r][k] <= 2 &&
        s1[r][k] == 2 - MldsaDecodeEta2Raw(sk + (128 + r * MLDSA_POLYETA_PACKEDBYTES), k);
    loop assigns i, s1[0 .. MLDSA_L - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_L - i;
  */
  for (i = 0U; i < MLDSA_L; i++) {
    uint32_t off = s1_off + (i * MLDSA_POLYETA_PACKEDBYTES);
    //@ assert off == 128 + (integer)i * MLDSA_POLYETA_PACKEDBYTES;
    if (mldsa_unpack_eta2(s1[i], sk + off) != 0) {
      //@ assert \forall integer idx; 0 <= idx < MLDSA_SK_BYTES ==> sk[idx] == \at(sk[idx], Pre);
      //@ assert \forall integer k; 0 <= k < MLDSA_N ==> MldsaDecodeEta2Raw(sk + (128 + (integer)i * MLDSA_POLYETA_PACKEDBYTES), k) == MldsaDecodeEta2Raw{Pre}(sk + (128 + (integer)i * MLDSA_POLYETA_PACKEDBYTES), k);
      //@ assert \exists integer k; 0 <= k < MLDSA_N && MldsaDecodeEta2Raw{Pre}(sk + (128 + (integer)i * MLDSA_POLYETA_PACKEDBYTES), k) > 4;
      mldsa_secure_zero(rho, MLDSA_SEED_BYTES);
      mldsa_secure_zero(k_key, MLDSA_SEED_BYTES);
      mldsa_secure_zero(tr, MLDSA_TR_BYTES);
      zero_polyvec_l(s1);
      zero_polyvec_k(s2);
      zero_polyvec_k(t0);
      //@ assert \forall integer idx; 0 <= idx < MLDSA_SK_BYTES ==> sk[idx] == \at(sk[idx], Pre);
      //@ assert \forall integer k; 0 <= k < MLDSA_N ==> MldsaDecodeEta2Raw(sk + (128 + (integer)i * MLDSA_POLYETA_PACKEDBYTES), k) == MldsaDecodeEta2Raw{Pre}(sk + (128 + (integer)i * MLDSA_POLYETA_PACKEDBYTES), k);
      //@ assert \exists integer k; 0 <= k < MLDSA_N && MldsaDecodeEta2Raw(sk + (128 + (integer)i * MLDSA_POLYETA_PACKEDBYTES), k) > 4;
      //@ assert !(\forall integer j, k; 0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==> MldsaDecodeEta2Raw(sk + (128 + j * MLDSA_POLYETA_PACKEDBYTES), k) <= 4);
      return -1;
    }
    /*@ assert \forall integer r, k; 0 <= r < i && 0 <= k < MLDSA_N ==>
          s1[r][k] == \at(s1[r][k], LoopCurrent) &&
          MldsaDecodeEta2Raw(sk + (128 + r * MLDSA_POLYETA_PACKEDBYTES), k) ==
          MldsaDecodeEta2Raw{LoopCurrent}(sk + (128 + r * MLDSA_POLYETA_PACKEDBYTES), k); */
  }

  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop invariant \forall integer k; 0 <= k < MLDSA_SEED_BYTES ==>
      rho[k] == sk[k] && k_key[k] == sk[MLDSA_SEED_BYTES + k];
    loop invariant \forall integer k; 0 <= k < MLDSA_TR_BYTES ==> tr[k] == sk[64 + k];
    loop invariant \forall integer r, k;
      0 <= r < MLDSA_L && 0 <= k < MLDSA_N ==>
        MldsaDecodeEta2Raw(sk + (128 + r * MLDSA_POLYETA_PACKEDBYTES), k) <= 4 &&
        -2 <= s1[r][k] <= 2 &&
        s1[r][k] == 2 - MldsaDecodeEta2Raw(sk + (128 + r * MLDSA_POLYETA_PACKEDBYTES), k);
    loop invariant \forall integer r, k;
      0 <= r < i && 0 <= k < MLDSA_N ==>
        MldsaDecodeEta2Raw(sk + (128 + MLDSA_L * MLDSA_POLYETA_PACKEDBYTES + r * MLDSA_POLYETA_PACKEDBYTES), k) <= 4 &&
        -2 <= s2[r][k] <= 2 &&
        s2[r][k] == 2 - MldsaDecodeEta2Raw(sk + (128 + MLDSA_L * MLDSA_POLYETA_PACKEDBYTES + r * MLDSA_POLYETA_PACKEDBYTES), k);
    loop assigns i, s2[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    uint32_t off = s2_off + (i * MLDSA_POLYETA_PACKEDBYTES);
    //@ assert off == 128 + MLDSA_L * MLDSA_POLYETA_PACKEDBYTES + (integer)i * MLDSA_POLYETA_PACKEDBYTES;
    if (mldsa_unpack_eta2(s2[i], sk + off) != 0) {
      //@ assert \forall integer idx; 0 <= idx < MLDSA_SK_BYTES ==> sk[idx] == \at(sk[idx], Pre);
      //@ assert \forall integer k; 0 <= k < MLDSA_N ==> MldsaDecodeEta2Raw(sk + (128 + MLDSA_L * MLDSA_POLYETA_PACKEDBYTES + (integer)i * MLDSA_POLYETA_PACKEDBYTES), k) == MldsaDecodeEta2Raw{Pre}(sk + (128 + MLDSA_L * MLDSA_POLYETA_PACKEDBYTES + (integer)i * MLDSA_POLYETA_PACKEDBYTES), k);
      //@ assert \exists integer k; 0 <= k < MLDSA_N && MldsaDecodeEta2Raw{Pre}(sk + (128 + MLDSA_L * MLDSA_POLYETA_PACKEDBYTES + (integer)i * MLDSA_POLYETA_PACKEDBYTES), k) > 4;
      mldsa_secure_zero(rho, MLDSA_SEED_BYTES);
      mldsa_secure_zero(k_key, MLDSA_SEED_BYTES);
      mldsa_secure_zero(tr, MLDSA_TR_BYTES);
      zero_polyvec_l(s1);
      zero_polyvec_k(s2);
      zero_polyvec_k(t0);
      //@ assert \forall integer idx; 0 <= idx < MLDSA_SK_BYTES ==> sk[idx] == \at(sk[idx], Pre);
      //@ assert \let base = sk + off; \forall integer b; 0 <= b < MLDSA_POLYETA_PACKEDBYTES ==> base[b] == \at(base[b], Pre);
      //@ assert \let base = sk + off; \forall integer k; 0 <= k < MLDSA_N ==> MldsaDecodeEta2Raw(base, k) == MldsaDecodeEta2Raw{Pre}(base, k);
      //@ assert \exists integer k; 0 <= k < MLDSA_N && MldsaDecodeEta2Raw(sk + (128 + MLDSA_L * MLDSA_POLYETA_PACKEDBYTES + (integer)i * MLDSA_POLYETA_PACKEDBYTES), k) > 4;
      //@ assert !(\forall integer r, k; 0 <= r < MLDSA_K && 0 <= k < MLDSA_N ==> MldsaDecodeEta2Raw(sk + (128 + MLDSA_L * MLDSA_POLYETA_PACKEDBYTES + r * MLDSA_POLYETA_PACKEDBYTES), k) <= 4);
      return -1;
    }
    /*@ assert \forall integer r, k; 0 <= r < i && 0 <= k < MLDSA_N ==>
          s2[r][k] == \at(s2[r][k], LoopCurrent) &&
          MldsaDecodeEta2Raw(sk + (128 + MLDSA_L * MLDSA_POLYETA_PACKEDBYTES + r * MLDSA_POLYETA_PACKEDBYTES), k) ==
          MldsaDecodeEta2Raw{LoopCurrent}(sk + (128 + MLDSA_L * MLDSA_POLYETA_PACKEDBYTES + r * MLDSA_POLYETA_PACKEDBYTES), k); */
  }

  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop invariant \forall integer r, k;
      0 <= r < i && 0 <= k < MLDSA_N ==> -4095 <= t0[r][k] <= 4096;
    loop assigns i, t0[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    mldsa_unpack_t0(t0[i], sk + t0_off + (i * MLDSA_POLYT0_PACKEDBYTES));
  }

  return 0;
}

/*@
  requires \valid(s1_hat + (0 .. MLDSA_L - 1));
  requires \valid_read(s1 + (0 .. MLDSA_L - 1));
  requires \separated(s1_hat + (0 .. MLDSA_L - 1), s1 + (0 .. MLDSA_L - 1));
  requires \forall integer j, k;
    0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==> -2 <= s1[j][k] <= 2;
  terminates \true;
  exits \false;
  assigns s1_hat[0 .. MLDSA_L - 1][0 .. MLDSA_N - 1];
  ensures \forall integer j, k;
    0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==> -8380416 <= s1_hat[j][k] <= 8380416;
*/
static void keygen_ntt_s1(int32_t s1_hat[7][256], const int32_t s1[7][256]) {
  uint32_t j;
  uint32_t k;

  /*@
    loop invariant 0 <= j <= MLDSA_L;
    loop invariant \forall integer r, idx;
      0 <= r < j && 0 <= idx < MLDSA_N ==> -8380416 <= s1_hat[r][idx] <= 8380416;
    loop assigns j, k, s1_hat[0 .. MLDSA_L - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_L - j;
  */
  for (j = 0U; j < MLDSA_L; j++) {
    /*@
      loop invariant 0 <= k <= MLDSA_N;
      loop invariant \forall integer idx;
        0 <= idx < k ==> -2 <= s1_hat[j][idx] <= 2;
      loop assigns k, s1_hat[j][0 .. MLDSA_N - 1];
      loop variant MLDSA_N - k;
    */
    for (k = 0U; k < MLDSA_N; k++) {
      s1_hat[j][k] = s1[j][k];
    }
    mldsa_ntt(s1_hat[j]);
  }
}

/*@
  requires row < MLDSA_K;
  requires \valid(pk_row + (0 .. MLDSA_POLYT1_PACKEDBYTES - 1));
  requires \valid(t0_row + (0 .. MLDSA_N - 1));
  requires \valid_read(rho + (0 .. MLDSA_SEED_BYTES - 1));
  requires \valid_read(s1_hat + (0 .. MLDSA_L - 1));
  requires \valid_read(s2_row + (0 .. MLDSA_N - 1));
  requires \separated(pk_row + (0 .. MLDSA_POLYT1_PACKEDBYTES - 1),
                      t0_row + (0 .. MLDSA_N - 1),
                      rho + (0 .. MLDSA_SEED_BYTES - 1),
                      s1_hat + (0 .. MLDSA_L - 1),
                      s2_row + (0 .. MLDSA_N - 1));
  requires \forall integer j, k;
    0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==> -8380416 <= s1_hat[j][k] <= 8380416;
  requires \forall integer k; 0 <= k < MLDSA_N ==> -2 <= s2_row[k] <= 2;
  terminates \true;
  exits \false;
  assigns pk_row[0 .. MLDSA_POLYT1_PACKEDBYTES - 1], t0_row[0 .. MLDSA_N - 1];
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==>
    (\forall integer k; 0 <= k < MLDSA_N ==> -4095 <= t0_row[k] <= 4096);
*/
static int keygen_stream_t_row(uint8_t pk_row[320],
                               int32_t t0_row[256],
                               const uint8_t rho[32],
                               const int32_t s1_hat[7][256],
                               const int32_t s2_row[256],
                               uint8_t row) {
  int32_t a_ij[MLDSA_N];
  int32_t t_i[MLDSA_N];
  int32_t t1_i[MLDSA_N];
  uint32_t j;
  int rc = 0;

  if (mldsa_rej_ntt_poly(a_ij, rho, 0U, row) != 0) {
    rc = -1;
  } else {
    mldsa_poly_pointwise_mul(t_i, a_ij, s1_hat[0]);

    /*@
      loop invariant 1 <= j <= MLDSA_L;
      loop invariant rc == 0;
      loop invariant \forall integer k; 0 <= k < MLDSA_N ==> -8380416 <= t_i[k] <= 8380416;
      loop assigns j, rc, a_ij[0 .. MLDSA_N - 1], t_i[0 .. MLDSA_N - 1];
      loop variant MLDSA_L - j;
    */
    for (j = 1U; j < MLDSA_L; j++) {
      if (mldsa_rej_ntt_poly(a_ij, rho, (uint8_t)j, row) != 0) {
        rc = -1;
        break;
      }
      mldsa_poly_pointwise_mul_acc(t_i, a_ij, s1_hat[j]);
    }
  }

  if (rc == 0) {
    mldsa_invntt(t_i);
    mldsa_poly_add(t_i, t_i, s2_row);
    mldsa_poly_power2round(t1_i, t0_row, t_i);
    mldsa_pack_t1(pk_row, t1_i);
  }

  mldsa_secure_zero_i32(a_ij, MLDSA_N);
  mldsa_secure_zero_i32(t_i, MLDSA_N);
  mldsa_secure_zero_i32(t1_i, MLDSA_N);
  return rc;
}

/*@
  requires \valid(pk + (0 .. MLDSA_PK_BYTES - 1));
  requires \valid(t0 + (0 .. MLDSA_K - 1));
  requires \valid_read(rho + (0 .. MLDSA_SEED_BYTES - 1));
  requires \valid_read(s1_hat + (0 .. MLDSA_L - 1));
  requires \valid_read(s2 + (0 .. MLDSA_K - 1));
  requires \separated(pk + (0 .. MLDSA_PK_BYTES - 1),
                      t0 + (0 .. MLDSA_K - 1),
                      rho + (0 .. MLDSA_SEED_BYTES - 1),
                      s1_hat + (0 .. MLDSA_L - 1),
                      s2 + (0 .. MLDSA_K - 1));
  requires \forall integer j, k;
    0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==> -8380416 <= s1_hat[j][k] <= 8380416;
  requires \forall integer i, k;
    0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==> -2 <= s2[i][k] <= 2;
  terminates \true;
  exits \false;
  assigns pk[0 .. MLDSA_PK_BYTES - 1],
          t0[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==>
    (\forall integer i, k; 0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==>
      -4095 <= t0[i][k] <= 4096);
*/
static int keygen_stream_all_t_rows(uint8_t pk[2592],
                                    int32_t t0[8][256],
                                    const uint8_t rho[32],
                                    const int32_t s1_hat[7][256],
                                    const int32_t s2[8][256]) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= MLDSA_SEED_BYTES;
    loop assigns i, pk[0 .. MLDSA_SEED_BYTES - 1];
    loop variant MLDSA_SEED_BYTES - i;
  */
  for (i = 0U; i < MLDSA_SEED_BYTES; i++) {
    pk[i] = rho[i];
  }

  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop invariant \forall integer r, k;
      0 <= r < i && 0 <= k < MLDSA_N ==> -4095 <= t0[r][k] <= 4096;
    loop assigns i, pk[MLDSA_SEED_BYTES .. MLDSA_PK_BYTES - 1],
                 t0[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    uint32_t pk_off = MLDSA_SEED_BYTES + (i * MLDSA_POLYT1_PACKEDBYTES);
    //@ assert MLDSA_SEED_BYTES <= pk_off && pk_off + MLDSA_POLYT1_PACKEDBYTES <= MLDSA_PK_BYTES;
    if (keygen_stream_t_row(pk + pk_off,
                            t0[i],
                            rho,
                            s1_hat,
                            s2[i],
                            (uint8_t)i) != 0) {
      return -1;
    }
  }
  return 0;
}

int mldsa87_keygen_internal(uint8_t pk[2592],
                            uint8_t sk[4896],
                            const uint8_t xi[32]) {
  uint8_t seed_buf[34];
  uint8_t expanded[128];
  uint8_t tr[MLDSA_TR_BYTES];
  int32_t s1[MLDSA_L][MLDSA_N];
  int32_t s1_hat[MLDSA_L][MLDSA_N];
  int32_t s2[MLDSA_K][MLDSA_N];
  int32_t t0[MLDSA_K][MLDSA_N];
  keccak_state_t st;
  int rc = 0;

  if (pk == NULL || sk == NULL || xi == NULL) {
    return -1;
  }

  /* Step 1: (rho, rho', K) = H(xi || k || l, 128) via streaming SHAKE256 + scrub */
  mldsa87_prepare_keygen_seed(seed_buf, xi);
  shake256_init(&st);
  keccak_absorb(&st, seed_buf, 34U);
  keccak_finalize(&st);
  keccak_squeeze(&st, expanded, 128U);
  keygen_zero_keccak(&st);

  /* Step 2: ExpandS(rho') */
  if (mldsa87_expand_s(s1, s2, expanded + MLDSA_SEED_BYTES) != 0) {
    rc = -1;
  }

  if (rc == 0) {
    /* Step 3-4: s1_hat = NTT(s1), stream A_hat row-by-row -> pk, t0 */
    keygen_ntt_s1(s1_hat, s1);
    if (keygen_stream_all_t_rows(pk, t0, expanded, s1_hat, s2) != 0) {
      rc = -1;
    }
  }

  if (rc == 0) {
    /* Step 5: tr = H(pk, 64); sk = skEncode(rho, K, tr, s1, s2, t0) */
    shake256_init(&st);
    keccak_absorb(&st, pk, MLDSA_PK_BYTES);
    keccak_finalize(&st);
    keccak_squeeze(&st, tr, MLDSA_TR_BYTES);
    keygen_zero_keccak(&st);

    mldsa87_pack_sk(sk,
                    expanded,
                    expanded + MLDSA_SEED_BYTES + MLDSA_CRH_BYTES,
                    tr,
                    s1,
                    s2,
                    t0);
  } else {
    mldsa_secure_zero(pk, MLDSA_PK_BYTES);
    mldsa_secure_zero(sk, MLDSA_SK_BYTES);
  }

  /* Step 6: DSE-proof zeroization of all secret stack buffers before returning */
  mldsa_secure_zero(seed_buf, 34U);
  mldsa_secure_zero(expanded, 128U);
  mldsa_secure_zero(tr, MLDSA_TR_BYTES);
  zero_polyvec_l(s1);
  zero_polyvec_l(s1_hat);
  zero_polyvec_k(s2);
  zero_polyvec_k(t0);
  keygen_zero_keccak(&st);
  return rc;
}
