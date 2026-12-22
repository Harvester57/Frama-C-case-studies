/*
 * mldsa87_sign.c -- Pure ISO C99 FIPS 204 ML-DSA-87 Layer 4 implementation
 * (signing and verification, sig = 4627 B, k = 8, l = 7, omega = 75).
 *
 * Implements:
 *   - Pure domain-separation prefix (mldsa87_prepare_pure_prefix)
 *   - Streaming mu = H(tr || M', 64) with size_t bounds checks (mldsa87_compute_mu)
 *   - Branchless z infinity-norm bound check (mldsa87_check_z_bound)
 *   - Algorithms 7 & 2 signing with non-short-circuiting norm/hint checks,
 *     bounded rejection loop (MLDSA_SIGN_MAX_ATTEMPTS), and DSE-proof secret
 *     zeroization (including partial sig scrubbing) on every exit path
 *   - Algorithms 8 & 3 verification with row-by-row A_hat streaming, strict
 *     hint decode, z-norm check, and branchless CT memeq
 *
 * Constant-time scope: norm/hint checks inside each signing attempt, secret
 * key decoding, NTT/arithmetic, and verification tag comparison are branchless
 * over secrets. Per FIPS 204, the outer signing rejection-sampling loop count
 * and SampleInBall (public c_tilde) / ExpandA (public rho) have data-dependent
 * control flow.
 */
#include "mldsa87_sign_spec.h"

/*@
  requires \valid(st);
  terminates \true;
  exits \false;
  assigns *st;
  ensures \forall integer i; 0 <= i < KECCAK_STATE_LANES ==> st->lanes[i] == 0;
  ensures st->rate == 0 && st->pos == 0 && st->ds == 0 && st->finalized == 0;
*/
static void sign_zero_keccak(keccak_state_t *st) {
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
static void sign_zero_polyvec_l(int32_t v[7][256]) {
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
static void sign_zero_polyvec_k(int32_t v[8][256]) {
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

/*@
  requires \valid(m + (0 .. MLDSA_K - 1));
  terminates \true;
  exits \false;
  assigns m[0 .. MLDSA_K - 1][0 .. MLDSA_L - 1][0 .. MLDSA_N - 1];
  ensures \forall integer i, j, k;
    0 <= i < MLDSA_K && 0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==> m[i][j][k] == 0;
*/
static void sign_zero_polymat_kl(int32_t m[8][7][256]) {
  uint32_t i;
  uint32_t j;

  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop invariant \forall integer r, c, k;
      0 <= r < i && 0 <= c < MLDSA_L && 0 <= k < MLDSA_N ==> m[r][c][k] == 0;
    loop assigns i, j, m[0 .. MLDSA_K - 1][0 .. MLDSA_L - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    /*@
      loop invariant 0 <= j <= MLDSA_L;
      loop invariant \forall integer c, k;
        0 <= c < j && 0 <= k < MLDSA_N ==> m[i][c][k] == 0;
      loop assigns j, m[i][0 .. MLDSA_L - 1][0 .. MLDSA_N - 1];
      loop variant MLDSA_L - j;
    */
    for (j = 0U; j < MLDSA_L; j++) {
      mldsa_secure_zero_i32(m[i][j], MLDSA_N);
    }
  }
}

/*@
  requires \valid(h + (0 .. MLDSA_K - 1));
  terminates \true;
  exits \false;
  assigns h[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
  ensures \forall integer i, k; 0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==> h[i][k] == 0;
*/
static void sign_zero_hint(uint8_t h[8][256]) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop invariant \forall integer r, k; 0 <= r < i && 0 <= k < MLDSA_N ==> h[r][k] == 0;
    loop assigns i, h[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    mldsa_secure_zero(h[i], MLDSA_N);
  }
}

/*@
  requires \valid(v + (0 .. MLDSA_L - 1));
  requires \forall integer j, k;
    0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==> -8380416 <= v[j][k] <= 8380416;
  terminates \true;
  exits \false;
  assigns v[0 .. MLDSA_L - 1][0 .. MLDSA_N - 1];
  ensures \forall integer j, k;
    0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==> -8380416 <= v[j][k] <= 8380416;
*/
static void sign_ntt_vec_l(int32_t v[7][256]) {
  uint32_t j;

  /*@
    loop invariant 0 <= j <= MLDSA_L;
    loop invariant \forall integer r, idx;
      0 <= r < MLDSA_L && 0 <= idx < MLDSA_N ==> -8380416 <= v[r][idx] <= 8380416;
    loop assigns j, v[0 .. MLDSA_L - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_L - j;
  */
  for (j = 0U; j < MLDSA_L; j++) {
    mldsa_ntt(v[j]);
  }
}

/*@
  requires \valid(v + (0 .. MLDSA_K - 1));
  requires \forall integer i, k;
    0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==> -8380416 <= v[i][k] <= 8380416;
  terminates \true;
  exits \false;
  assigns v[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
  ensures \forall integer i, k;
    0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==> -8380416 <= v[i][k] <= 8380416;
*/
static void sign_ntt_vec_k(int32_t v[8][256]) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop invariant \forall integer r, idx;
      0 <= r < MLDSA_K && 0 <= idx < MLDSA_N ==> -8380416 <= v[r][idx] <= 8380416;
    loop assigns i, v[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    mldsa_ntt(v[i]);
  }
}

/*@
  requires \valid(y + (0 .. MLDSA_L - 1));
  requires \valid(y_hat + (0 .. MLDSA_L - 1));
  requires \valid_read(rho_pp + (0 .. MLDSA_CRH_BYTES - 1));
  requires \separated(y + (0 .. MLDSA_L - 1),
                      y_hat + (0 .. MLDSA_L - 1),
                      rho_pp + (0 .. MLDSA_CRH_BYTES - 1));
  requires kappa <= 65535 - MLDSA_L;
  terminates \true;
  exits \false;
  assigns y[0 .. MLDSA_L - 1][0 .. MLDSA_N - 1],
          y_hat[0 .. MLDSA_L - 1][0 .. MLDSA_N - 1];
  ensures \forall integer j, k;
    0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==>
      -(MLDSA_GAMMA1 - 1) <= y[j][k] <= MLDSA_GAMMA1 &&
      -8380416 <= y_hat[j][k] <= 8380416;
*/
static void sign_expand_mask_vec(int32_t y[7][256],
                                 int32_t y_hat[7][256],
                                 const uint8_t rho_pp[64],
                                 uint16_t kappa) {
  uint32_t j;
  uint32_t k;

  /*@
    loop invariant 0 <= j <= MLDSA_L;
    loop invariant \forall integer r, idx;
      0 <= r < j && 0 <= idx < MLDSA_N ==>
        -(MLDSA_GAMMA1 - 1) <= y[r][idx] <= MLDSA_GAMMA1 &&
        -8380416 <= y_hat[r][idx] <= 8380416;
    loop assigns j, k,
                 y[0 .. MLDSA_L - 1][0 .. MLDSA_N - 1],
                 y_hat[0 .. MLDSA_L - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_L - j;
  */
  for (j = 0U; j < MLDSA_L; j++) {
    mldsa_expand_mask_poly(y[j], rho_pp, (uint16_t)(kappa + (uint16_t)j));
    /*@
      loop invariant 0 <= k <= MLDSA_N;
      loop invariant \forall integer idx;
        0 <= idx < k ==> -(MLDSA_GAMMA1 - 1) <= y_hat[j][idx] <= MLDSA_GAMMA1;
      loop assigns k, y_hat[j][0 .. MLDSA_N - 1];
      loop variant MLDSA_N - k;
    */
    for (k = 0U; k < MLDSA_N; k++) {
      y_hat[j][k] = y[j][k];
    }
    mldsa_ntt(y_hat[j]);
  }
}

/*@
  requires \valid(w + (0 .. MLDSA_K - 1));
  requires \valid(w1_packed + (0 .. MLDSA_W1_PACKEDBYTES - 1));
  requires \separated(w + (0 .. MLDSA_K - 1),
                      w1_packed + (0 .. MLDSA_W1_PACKEDBYTES - 1));
  requires \forall integer i, k;
    0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==> -8380416 <= w[i][k] <= 8380416;
  terminates \true;
  exits \false;
  assigns w[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1],
          w1_packed[0 .. MLDSA_W1_PACKEDBYTES - 1];
  ensures \forall integer i, k;
    0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==> -8380416 <= w[i][k] <= 8380416;
*/
static void sign_invntt_and_pack_w1(int32_t w[8][256], uint8_t w1_packed[1024]) {
  int32_t w1_i[MLDSA_N];
  int32_t r0_i[MLDSA_N];
  uint32_t i;

  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop invariant \forall integer r, idx;
      0 <= r < MLDSA_K && 0 <= idx < MLDSA_N ==> -8380416 <= w[r][idx] <= 8380416;
    loop assigns i, w[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1],
                 w1_i[0 .. MLDSA_N - 1], r0_i[0 .. MLDSA_N - 1],
                 w1_packed[0 .. MLDSA_W1_PACKEDBYTES - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    mldsa_invntt(w[i]);
    mldsa_poly_decompose(w1_i, r0_i, w[i]);
    mldsa_pack_w1(w1_packed + (i * MLDSA_POLYW1_PACKEDBYTES), w1_i);
  }
  mldsa_secure_zero_i32(w1_i, MLDSA_N);
  mldsa_secure_zero_i32(r0_i, MLDSA_N);
}

/*@
  requires \valid(z + (0 .. MLDSA_L - 1));
  requires \valid_read(c_hat + (0 .. MLDSA_N - 1));
  requires \valid_read(s1_hat + (0 .. MLDSA_L - 1));
  requires \valid_read(y + (0 .. MLDSA_L - 1));
  requires \separated(z + (0 .. MLDSA_L - 1),
                      c_hat + (0 .. MLDSA_N - 1),
                      s1_hat + (0 .. MLDSA_L - 1),
                      y + (0 .. MLDSA_L - 1));
  requires \forall integer k; 0 <= k < MLDSA_N ==> -8380416 <= c_hat[k] <= 8380416;
  requires \forall integer j, k;
    0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==> -8380416 <= s1_hat[j][k] <= 8380416;
  requires \forall integer j, k;
    0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==>
      -(MLDSA_GAMMA1 - 1) <= y[j][k] <= MLDSA_GAMMA1;
  terminates \true;
  exits \false;
  assigns z[0 .. MLDSA_L - 1][0 .. MLDSA_N - 1];
  ensures \forall integer j, k;
    0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==> -4190208 <= z[j][k] <= 4190208;
*/
static void sign_compute_z(int32_t z[7][256],
                           const int32_t c_hat[256],
                           const int32_t s1_hat[7][256],
                           const int32_t y[7][256]) {
  uint32_t j;

  /*@
    loop invariant 0 <= j <= MLDSA_L;
    loop invariant \forall integer r, idx;
      0 <= r < j && 0 <= idx < MLDSA_N ==> -4190208 <= z[r][idx] <= 4190208;
    loop assigns j, z[0 .. MLDSA_L - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_L - j;
  */
  for (j = 0U; j < MLDSA_L; j++) {
    mldsa_poly_pointwise_mul(z[j], c_hat, s1_hat[j]);
    mldsa_invntt(z[j]);
    mldsa_poly_add(z[j], z[j], y[j]);
    mldsa_poly_center(z[j]);
  }
}

/*@
  requires \valid(w + (0 .. MLDSA_K - 1));
  requires \valid_read(c_hat + (0 .. MLDSA_N - 1));
  requires \valid_read(s2_hat + (0 .. MLDSA_K - 1));
  requires \separated(w + (0 .. MLDSA_K - 1),
                      c_hat + (0 .. MLDSA_N - 1),
                      s2_hat + (0 .. MLDSA_K - 1));
  requires \forall integer i, k;
    0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==> -8380416 <= w[i][k] <= 8380416;
  requires \forall integer k; 0 <= k < MLDSA_N ==> -8380416 <= c_hat[k] <= 8380416;
  requires \forall integer i, k;
    0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==> -8380416 <= s2_hat[i][k] <= 8380416;
  terminates \true;
  exits \false;
  assigns w[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
  ensures \result == 0 || \result == 1;
  ensures \forall integer i, k;
    0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==> -6291200 <= w[i][k] <= 6291199;
*/
static int sign_check_r0(int32_t w[8][256],
                         const int32_t c_hat[256],
                         const int32_t s2_hat[8][256]) {
  int32_t cs2_i[MLDSA_N];
  int32_t w1_i[MLDSA_N];
  int32_t r0_i[MLDSA_N];
  uint32_t i;
  uint32_t bad = 0U;

  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop invariant bad == 0U || bad == 1U;
    loop invariant \forall integer r, idx;
      0 <= r < i && 0 <= idx < MLDSA_N ==> -6291200 <= w[r][idx] <= 6291199;
    loop invariant \forall integer r, idx;
      i <= r < MLDSA_K && 0 <= idx < MLDSA_N ==> -8380416 <= w[r][idx] <= 8380416;
    loop assigns i, bad, cs2_i[0 .. MLDSA_N - 1], w1_i[0 .. MLDSA_N - 1],
                 r0_i[0 .. MLDSA_N - 1],
                 w[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    uint32_t prev_bad = bad;
    uint32_t row_bad;

    mldsa_poly_pointwise_mul(cs2_i, c_hat, s2_hat[i]);
    mldsa_invntt(cs2_i);
    mldsa_poly_sub(w[i], w[i], cs2_i);
    mldsa_poly_decompose(w1_i, r0_i, w[i]);
    row_bad = (uint32_t)mldsa_poly_check_norm(r0_i, MLDSA_GAMMA2 - MLDSA_BETA);
    bad = prev_bad | row_bad;
    //@ assert bad == 0U || bad == 1U;
  }
  mldsa_secure_zero_i32(cs2_i, MLDSA_N);
  mldsa_secure_zero_i32(w1_i, MLDSA_N);
  mldsa_secure_zero_i32(r0_i, MLDSA_N);
  return (int)bad;
}

/*@
  requires \valid(h + (0 .. MLDSA_K - 1));
  requires \valid_read(w_minus_cs2 + (0 .. MLDSA_K - 1));
  requires \valid_read(c_hat + (0 .. MLDSA_N - 1));
  requires \valid_read(t0_hat + (0 .. MLDSA_K - 1));
  requires \separated(h + (0 .. MLDSA_K - 1),
                      w_minus_cs2 + (0 .. MLDSA_K - 1),
                      c_hat + (0 .. MLDSA_N - 1),
                      t0_hat + (0 .. MLDSA_K - 1));
  requires \forall integer i, k;
    0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==> -6291200 <= w_minus_cs2[i][k] <= 6291199;
  requires \forall integer k; 0 <= k < MLDSA_N ==> -8380416 <= c_hat[k] <= 8380416;
  requires \forall integer i, k;
    0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==> -8380416 <= t0_hat[i][k] <= 8380416;
  terminates \true;
  exits \false;
  assigns h[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
  ensures \result == 0 || \result == 1;
*/
static int sign_build_hints(uint8_t h[8][256],
                            const int32_t w_minus_cs2[8][256],
                            const int32_t c_hat[256],
                            const int32_t t0_hat[8][256]) {
  int32_t ct0_i[MLDSA_N];
  int32_t neg_ct0[MLDSA_N];
  int32_t w_cs2_ct0[MLDSA_N];
  uint32_t i;
  uint32_t k;
  uint32_t bad = 0U;
  uint32_t total_hints = 0U;
  int32_t rem_hints;
  uint32_t hint_over;
  uint32_t combined;

  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop invariant bad == 0U || bad == 1U;
    loop invariant total_hints <= i * MLDSA_N;
    loop assigns i, k, bad, total_hints,
                 ct0_i[0 .. MLDSA_N - 1],
                 neg_ct0[0 .. MLDSA_N - 1],
                 w_cs2_ct0[0 .. MLDSA_N - 1],
                 h[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    uint32_t prev_bad = bad;
    uint32_t row_bad;

    mldsa_poly_pointwise_mul(ct0_i, c_hat, t0_hat[i]);
    mldsa_invntt(ct0_i);
    mldsa_poly_center(ct0_i);
    row_bad = (uint32_t)mldsa_poly_check_norm(ct0_i, MLDSA_GAMMA2);
    bad = prev_bad | row_bad;
    //@ assert bad == 0U || bad == 1U;

    /*@
      loop invariant 0 <= k <= MLDSA_N;
      loop assigns k, neg_ct0[0 .. MLDSA_N - 1];
      loop variant MLDSA_N - k;
    */
    for (k = 0U; k < MLDSA_N; k++) {
      neg_ct0[k] = -ct0_i[k];
    }
    mldsa_poly_add(w_cs2_ct0, w_minus_cs2[i], ct0_i);
    total_hints += mldsa_poly_make_hint(h[i], neg_ct0, w_cs2_ct0);
  }
  mldsa_secure_zero_i32(ct0_i, MLDSA_N);
  mldsa_secure_zero_i32(neg_ct0, MLDSA_N);
  mldsa_secure_zero_i32(w_cs2_ct0, MLDSA_N);

  /* Branchless total_hints > MLDSA_OMEGA check over total_hints in [0, 2048]:
   * total_hints <= 75 <==> (75 - total_hints + 4096) / 4096 == 1. */
  rem_hints = (int32_t)MLDSA_OMEGA - (int32_t)total_hints;
  hint_over = 1U - (((uint32_t)(rem_hints + 4096)) / 4096U);
  //@ assert hint_over == 0U || hint_over == 1U;
  //@ assert hint_over == 0U <==> total_hints <= MLDSA_OMEGA;
  combined = bad | hint_over;
  //@ assert combined == 0U || combined == 1U;
  return (int)combined;
}

/*@
  requires \valid(sig + (0 .. MLDSA_SIG_BYTES - 1));
  requires \valid_read(c_tilde + (0 .. MLDSA_CTILDE_BYTES - 1));
  requires \valid_read(z + (0 .. MLDSA_L - 1));
  requires \valid_read(h + (0 .. MLDSA_K - 1));
  requires \separated(sig + (0 .. MLDSA_SIG_BYTES - 1),
                      c_tilde + (0 .. MLDSA_CTILDE_BYTES - 1),
                      z + (0 .. MLDSA_L - 1),
                      h + (0 .. MLDSA_K - 1));
  requires \forall integer j, k;
    0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==>
      -(MLDSA_GAMMA1 - 1) <= z[j][k] <= MLDSA_GAMMA1;
  terminates \true;
  exits \false;
  assigns sig[0 .. MLDSA_SIG_BYTES - 1];
  ensures \result == 0 || \result == -1;
*/
static int sign_pack_sig(uint8_t sig[4627],
                         const uint8_t c_tilde[64],
                         const int32_t z[7][256],
                         const uint8_t h[8][256]) {
  uint32_t k;
  uint32_t j;

  /*@
    loop invariant 0 <= k <= MLDSA_CTILDE_BYTES;
    loop assigns k, sig[0 .. MLDSA_CTILDE_BYTES - 1];
    loop variant MLDSA_CTILDE_BYTES - k;
  */
  for (k = 0U; k < MLDSA_CTILDE_BYTES; k++) {
    sig[k] = c_tilde[k];
  }
  /*@
    loop invariant 0 <= j <= MLDSA_L;
    loop assigns j, sig[MLDSA_CTILDE_BYTES .. MLDSA_CTILDE_BYTES + MLDSA_L * MLDSA_POLYZ_PACKEDBYTES - 1];
    loop variant MLDSA_L - j;
  */
  for (j = 0U; j < MLDSA_L; j++) {
    mldsa_pack_z20(sig + MLDSA_CTILDE_BYTES + (j * MLDSA_POLYZ_PACKEDBYTES), z[j]);
  }
  return mldsa_pack_hint(sig + MLDSA_CTILDE_BYTES + (MLDSA_L * MLDSA_POLYZ_PACKEDBYTES), h);
}

/*@
  requires \valid(sig + (0 .. MLDSA_SIG_BYTES - 1));
  requires \valid_read(mu + (0 .. MLDSA_CRH_BYTES - 1));
  requires \valid_read(rho_pp + (0 .. MLDSA_CRH_BYTES - 1));
  requires \valid_read(a_hat + (0 .. MLDSA_K - 1));
  requires \valid_read(s1_hat + (0 .. MLDSA_L - 1));
  requires \valid_read(s2_hat + (0 .. MLDSA_K - 1));
  requires \valid_read(t0_hat + (0 .. MLDSA_K - 1));
  requires \separated(sig + (0 .. MLDSA_SIG_BYTES - 1),
                      mu + (0 .. MLDSA_CRH_BYTES - 1),
                      rho_pp + (0 .. MLDSA_CRH_BYTES - 1),
                      a_hat + (0 .. MLDSA_K - 1),
                      s1_hat + (0 .. MLDSA_L - 1),
                      s2_hat + (0 .. MLDSA_K - 1),
                      t0_hat + (0 .. MLDSA_K - 1));
  requires kappa <= 65535 - MLDSA_L;
  requires \forall integer i, j, k;
    0 <= i < MLDSA_K && 0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==>
      0 <= a_hat[i][j][k] < MLDSA_Q;
  requires \forall integer j, k;
    0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==> -8380416 <= s1_hat[j][k] <= 8380416;
  requires \forall integer i, k;
    0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==>
      -8380416 <= s2_hat[i][k] <= 8380416 && -8380416 <= t0_hat[i][k] <= 8380416;
  terminates \true;
  exits \false;
  assigns sig[0 .. MLDSA_SIG_BYTES - 1];
  ensures \result == 0 || \result == 1 || \result == -1;
*/
static int sign_try_attempt(uint8_t sig[4627],
                            const uint8_t mu[64],
                            const uint8_t rho_pp[64],
                            const int32_t a_hat[8][7][256],
                            const int32_t s1_hat[7][256],
                            const int32_t s2_hat[8][256],
                            const int32_t t0_hat[8][256],
                            uint16_t kappa) {
  uint8_t w1_packed[MLDSA_W1_PACKEDBYTES];
  uint8_t c_tilde[MLDSA_CTILDE_BYTES];
  uint8_t h[MLDSA_K][MLDSA_N];
  int32_t y[MLDSA_L][MLDSA_N];
  int32_t y_hat[MLDSA_L][MLDSA_N];
  int32_t w[MLDSA_K][MLDSA_N];
  int32_t z[MLDSA_L][MLDSA_N];
  int32_t c_hat[MLDSA_N];
  keccak_state_t st;
  int rc = 1;

  sign_expand_mask_vec(y, y_hat, rho_pp, kappa);
  mldsa87_mat_vec_mul(w, a_hat, y_hat);
  sign_invntt_and_pack_w1(w, w1_packed);

  shake256_init(&st);
  keccak_absorb(&st, mu, MLDSA_CRH_BYTES);
  keccak_absorb(&st, w1_packed, MLDSA_W1_PACKEDBYTES);
  keccak_finalize(&st);
  keccak_squeeze(&st, c_tilde, MLDSA_CTILDE_BYTES);
  sign_zero_keccak(&st);

  if (mldsa_sample_in_ball(c_hat, c_tilde) != 0) {
    rc = -1;
  } else {
    uint32_t z_bad;
    uint32_t r0_bad;
    uint32_t h_bad;
    uint32_t any_bad;

    mldsa_ntt(c_hat);
    sign_compute_z(z, c_hat, s1_hat, y);
    /* Evaluate all three rejection checks unconditionally without short-circuiting
     * so rejection timing does not distinguish which norm/hint check failed. */
    z_bad = (uint32_t)mldsa87_check_z_bound(z);
    r0_bad = (uint32_t)sign_check_r0(w, c_hat, s2_hat);
    h_bad = (uint32_t)sign_build_hints(h, w, c_hat, t0_hat);
    any_bad = z_bad | r0_bad | h_bad;
    //@ assert any_bad == 0U ==> (z_bad == 0U && r0_bad == 0U && h_bad == 0U);
    if (any_bad == 0U) {
      if (sign_pack_sig(sig, c_tilde, z, h) == 0) {
        rc = 0;
      } else {
        mldsa_secure_zero(sig, MLDSA_SIG_BYTES);
        rc = -1;
      }
    }
  }

  mldsa_secure_zero(w1_packed, MLDSA_W1_PACKEDBYTES);
  mldsa_secure_zero(c_tilde, MLDSA_CTILDE_BYTES);
  sign_zero_hint(h);
  sign_zero_polyvec_l(y);
  sign_zero_polyvec_l(y_hat);
  sign_zero_polyvec_k(w);
  sign_zero_polyvec_l(z);
  mldsa_secure_zero_i32(c_hat, MLDSA_N);
  return rc;
}

void mldsa87_prepare_pure_prefix(uint8_t prefix[2], uint8_t ctx_len) {
  prefix[0] = 0x00U;
  prefix[1] = ctx_len;
}

int mldsa87_compute_mu(uint8_t mu[64],
                       const uint8_t tr[64],
                       const uint8_t *msg,
                       size_t msg_len,
                       const uint8_t *ctx,
                       size_t ctx_len,
                       uint8_t is_internal) {
  keccak_state_t st;
  uint8_t prefix[2] = { 0U, 0U };

  if (mu == NULL || tr == NULL) {
    return -1;
  }
  if (msg_len > (size_t)MLDSA_MAX_MSG_LEN) {
    return -1;
  }
  if (msg_len > 0U && msg == NULL) {
    return -1;
  }
  if (is_internal == 0U) {
    if (ctx_len > (size_t)MLDSA_MAX_CTX_LEN) {
      return -1;
    }
    if (ctx_len > 0U && ctx == NULL) {
      return -1;
    }
  }

  shake256_init(&st);
  keccak_absorb(&st, tr, MLDSA_TR_BYTES);
  if (is_internal == 0U) {
    mldsa87_prepare_pure_prefix(prefix, (uint8_t)ctx_len);
    keccak_absorb(&st, prefix, 2U);
    if (ctx_len > 0U) {
      keccak_absorb(&st, ctx, (uint32_t)ctx_len);
    }
  }
  if (msg_len > 0U) {
    keccak_absorb(&st, msg, (uint32_t)msg_len);
  }
  keccak_finalize(&st);
  keccak_squeeze(&st, mu, MLDSA_CRH_BYTES);
  sign_zero_keccak(&st);
  mldsa_secure_zero(prefix, 2U);
  return 0;
}

int32_t mldsa87_check_z_bound(const int32_t z[7][256]) {
  uint32_t j;
  uint32_t bad = 0U;

  /*@
    loop invariant 0 <= j <= MLDSA_L;
    loop invariant bad == 0U || bad == 1U;
    loop invariant bad == 0U <==>
      (\forall integer r, i; 0 <= r < j && 0 <= i < MLDSA_N ==>
        -(MLDSA_GAMMA1 - MLDSA_BETA) < z[r][i] < (MLDSA_GAMMA1 - MLDSA_BETA));
    loop assigns j, bad;
    loop variant MLDSA_L - j;
  */
  for (j = 0U; j < MLDSA_L; j++) {
    uint32_t prev_bad = bad;
    uint32_t poly_bad = (uint32_t)mldsa_poly_check_norm(z[j], MLDSA_GAMMA1 - MLDSA_BETA);

    //@ assert poly_bad == 0U || poly_bad == 1U;
    bad = prev_bad | poly_bad;
    //@ assert bad == 0U || bad == 1U;
    //@ assert bad == 0U <==> (prev_bad == 0U && poly_bad == 0U);
  }
  return (int32_t)bad;
}

int mldsa87_sign_internal_mu(uint8_t sig[4627],
                             const uint8_t sk[4896],
                             const uint8_t mu[64],
                             const uint8_t rnd[32]) {
  uint8_t rho[MLDSA_SEED_BYTES];
  uint8_t k_key[MLDSA_SEED_BYTES];
  uint8_t tr[MLDSA_TR_BYTES];
  uint8_t rho_pp[MLDSA_CRH_BYTES];
  int32_t a_hat[MLDSA_K][MLDSA_L][MLDSA_N];
  int32_t s1_hat[MLDSA_L][MLDSA_N];
  int32_t s2_hat[MLDSA_K][MLDSA_N];
  int32_t t0_hat[MLDSA_K][MLDSA_N];
  keccak_state_t st;
  uint32_t attempt;
  int rc = -1;

  if (sig == NULL || sk == NULL || mu == NULL || rnd == NULL) {
    return -1;
  }

  /* Step 1: Unpack sk (strict eta2 validation) */
  if (mldsa87_unpack_sk(rho, k_key, tr, s1_hat, s2_hat, t0_hat, sk) != 0) {
    goto cleanup;
  }

  /* Step 2: Transform s1, s2, t0 into NTT domain */
  sign_ntt_vec_l(s1_hat);
  sign_ntt_vec_k(s2_hat);
  sign_ntt_vec_k(t0_hat);

  /* Step 3: ExpandA(rho) and compute rho'' = H(K || rnd || mu, 64) */
  if (mldsa87_expand_a(a_hat, rho) != 0) {
    goto cleanup;
  }

  shake256_init(&st);
  keccak_absorb(&st, k_key, MLDSA_SEED_BYTES);
  keccak_absorb(&st, rnd, MLDSA_RNDBYTES);
  keccak_absorb(&st, mu, MLDSA_CRH_BYTES);
  keccak_finalize(&st);
  keccak_squeeze(&st, rho_pp, MLDSA_CRH_BYTES);
  sign_zero_keccak(&st);

  /* Step 4: Bounded rejection-sampling loop (kappa = attempt * MLDSA_L) */
  /*@
    loop invariant 0 <= attempt <= MLDSA_SIGN_MAX_ATTEMPTS;
    loop invariant rc == -1;
    loop assigns attempt, rc, sig[0 .. MLDSA_SIG_BYTES - 1];
    loop variant MLDSA_SIGN_MAX_ATTEMPTS - attempt;
  */
  for (attempt = 0U; attempt < MLDSA_SIGN_MAX_ATTEMPTS; attempt++) {
    uint16_t kappa = (uint16_t)(attempt * MLDSA_L);
    int step_rc = sign_try_attempt(sig, mu, rho_pp, a_hat, s1_hat, s2_hat, t0_hat, kappa);
    if (step_rc == 0) {
      rc = 0;
      break;
    }
    if (step_rc < 0) {
      rc = -1;
      break;
    }
  }

cleanup:
  if (rc != 0) {
    mldsa_secure_zero(sig, MLDSA_SIG_BYTES);
  }
  /* Step 5: DSE-proof zeroization of ALL secret stack buffers on every exit path */
  mldsa_secure_zero(rho, MLDSA_SEED_BYTES);
  mldsa_secure_zero(k_key, MLDSA_SEED_BYTES);
  mldsa_secure_zero(tr, MLDSA_TR_BYTES);
  mldsa_secure_zero(rho_pp, MLDSA_CRH_BYTES);
  sign_zero_polymat_kl(a_hat);
  sign_zero_polyvec_l(s1_hat);
  sign_zero_polyvec_k(s2_hat);
  sign_zero_polyvec_k(t0_hat);
  sign_zero_keccak(&st);
  return rc;
}

int mldsa87_sign_internal(uint8_t sig[4627],
                          const uint8_t sk[4896],
                          const uint8_t *msg,
                          size_t msg_len,
                          const uint8_t rnd[32]) {
  uint8_t mu[MLDSA_CRH_BYTES] = { 0U };
  int rc;

  if (sig == NULL || sk == NULL || rnd == NULL) {
    return -1;
  }
  if (mldsa87_compute_mu(mu, sk + 64U, msg, msg_len, NULL, 0U, 1U) != 0) {
    mldsa_secure_zero(mu, MLDSA_CRH_BYTES);
    return -1;
  }
  rc = mldsa87_sign_internal_mu(sig, sk, mu, rnd);
  mldsa_secure_zero(mu, MLDSA_CRH_BYTES);
  return rc;
}

int mldsa87_sign(uint8_t sig[4627],
                 const uint8_t sk[4896],
                 const uint8_t *msg,
                 size_t msg_len,
                 const uint8_t *ctx,
                 size_t ctx_len,
                 const uint8_t rnd[32]) {
  uint8_t mu[MLDSA_CRH_BYTES] = { 0U };
  int rc;

  if (sig == NULL || sk == NULL || rnd == NULL) {
    return -1;
  }
  if (mldsa87_compute_mu(mu, sk + 64U, msg, msg_len, ctx, ctx_len, 0U) != 0) {
    mldsa_secure_zero(mu, MLDSA_CRH_BYTES);
    return -1;
  }
  rc = mldsa87_sign_internal_mu(sig, sk, mu, rnd);
  mldsa_secure_zero(mu, MLDSA_CRH_BYTES);
  return rc;
}

/*@
  requires row < MLDSA_K;
  requires \valid(w1_row_packed + (0 .. MLDSA_POLYW1_PACKEDBYTES - 1));
  requires \valid_read(rho + (0 .. MLDSA_SEED_BYTES - 1));
  requires \valid_read(pk_t1_row + (0 .. MLDSA_POLYT1_PACKEDBYTES - 1));
  requires \valid_read(z_hat + (0 .. MLDSA_L - 1));
  requires \valid_read(c_hat + (0 .. MLDSA_N - 1));
  requires \valid_read(h_row + (0 .. MLDSA_N - 1));
  requires \separated(w1_row_packed + (0 .. MLDSA_POLYW1_PACKEDBYTES - 1),
                      rho + (0 .. MLDSA_SEED_BYTES - 1),
                      pk_t1_row + (0 .. MLDSA_POLYT1_PACKEDBYTES - 1),
                      z_hat + (0 .. MLDSA_L - 1),
                      c_hat + (0 .. MLDSA_N - 1),
                      h_row + (0 .. MLDSA_N - 1));
  requires \forall integer j, k;
    0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==> -8380416 <= z_hat[j][k] <= 8380416;
  requires \forall integer k; 0 <= k < MLDSA_N ==> -8380416 <= c_hat[k] <= 8380416;
  requires \forall integer k; 0 <= k < MLDSA_N ==> h_row[k] <= 1;
  terminates \true;
  exits \false;
  assigns w1_row_packed[0 .. MLDSA_POLYW1_PACKEDBYTES - 1];
  ensures \result == 0 || \result == -1;
*/
static int verify_stream_w1_row(uint8_t w1_row_packed[128],
                                const uint8_t rho[32],
                                const uint8_t pk_t1_row[320],
                                const int32_t z_hat[7][256],
                                const int32_t c_hat[256],
                                const uint8_t h_row[256],
                                uint8_t row) {
  int32_t a_ij[MLDSA_N];
  int32_t w_i[MLDSA_N];
  int32_t t1_i[MLDSA_N];
  int32_t ct1_i[MLDSA_N];
  int32_t w1_i[MLDSA_N];
  uint32_t j;

  if (mldsa_rej_ntt_poly(a_ij, rho, 0U, row) != 0) {
    return -1;
  }
  mldsa_poly_pointwise_mul(w_i, a_ij, z_hat[0]);

  /*@
    loop invariant 1 <= j <= MLDSA_L;
    loop invariant \forall integer k; 0 <= k < MLDSA_N ==> -8380416 <= w_i[k] <= 8380416;
    loop assigns j, a_ij[0 .. MLDSA_N - 1], w_i[0 .. MLDSA_N - 1];
    loop variant MLDSA_L - j;
  */
  for (j = 1U; j < MLDSA_L; j++) {
    if (mldsa_rej_ntt_poly(a_ij, rho, (uint8_t)j, row) != 0) {
      return -1;
    }
    mldsa_poly_pointwise_mul_acc(w_i, a_ij, z_hat[j]);
  }

  mldsa_unpack_t1(t1_i, pk_t1_row);
  mldsa_poly_shiftl(t1_i);
  mldsa_ntt(t1_i);
  mldsa_poly_pointwise_mul(ct1_i, c_hat, t1_i);
  mldsa_poly_sub(w_i, w_i, ct1_i);
  mldsa_invntt(w_i);
  mldsa_poly_use_hint(w1_i, h_row, w_i);
  mldsa_pack_w1(w1_row_packed, w1_i);
  return 0;
}

int mldsa87_verify_internal_mu(const uint8_t pk[2592],
                               const uint8_t mu[64],
                               const uint8_t sig[4627]) {
  uint8_t w1_packed[MLDSA_W1_PACKEDBYTES];
  uint8_t c_tilde_prime[MLDSA_CTILDE_BYTES];
  uint8_t h[MLDSA_K][MLDSA_N];
  int32_t z[MLDSA_L][MLDSA_N];
  int32_t c_hat[MLDSA_N];
  keccak_state_t st;
  uint32_t j;
  uint32_t i;
  uint8_t eq;

  if (pk == NULL || mu == NULL || sig == NULL) {
    return -1;
  }

  /* Step 1: sigDecode(sig) with strict canonical hint check and z-norm bound */
  /*@
    loop invariant 0 <= j <= MLDSA_L;
    loop invariant \forall integer r, idx;
      0 <= r < j && 0 <= idx < MLDSA_N ==>
        -(MLDSA_GAMMA1 - 1) <= z[r][idx] <= MLDSA_GAMMA1 &&
        z[r][idx] == MldsaDecodeZ20Coeff(sig + MLDSA_CTILDE_BYTES + r * MLDSA_POLYZ_PACKEDBYTES, idx);
    loop assigns j, z[0 .. MLDSA_L - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_L - j;
  */
  for (j = 0U; j < MLDSA_L; j++) {
    mldsa_unpack_z20(z[j], sig + MLDSA_CTILDE_BYTES + (j * MLDSA_POLYZ_PACKEDBYTES));
  }
  if (mldsa_unpack_hint(h, sig + MLDSA_CTILDE_BYTES + (MLDSA_L * MLDSA_POLYZ_PACKEDBYTES)) != 0) {
    return -1;
  }
  if (mldsa87_check_z_bound(z) != 0) {
    return -1;
  }
  /*@ assert \forall integer r, idx; 0 <= r < MLDSA_L && 0 <= idx < MLDSA_N ==>
        -(MLDSA_GAMMA1 - MLDSA_BETA) <
          MldsaDecodeZ20Coeff(sig + MLDSA_CTILDE_BYTES + r * MLDSA_POLYZ_PACKEDBYTES, idx) <
          (MLDSA_GAMMA1 - MLDSA_BETA); */

  /* Step 2: SampleInBall(c_tilde) and NTT transforms */
  if (mldsa_sample_in_ball(c_hat, sig) != 0) {
    return -1;
  }
  mldsa_ntt(c_hat);
  sign_ntt_vec_l(z);

  /* Step 3: Stream A_hat and t1 row-by-row -> w1' = UseHint(h, InvNTT(A_hat*z_hat - c_hat*NTT(2^d*t1))) */
  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop assigns i, w1_packed[0 .. MLDSA_W1_PACKEDBYTES - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    uint32_t w1_off = i * MLDSA_POLYW1_PACKEDBYTES;
    //@ assert w1_off + MLDSA_POLYW1_PACKEDBYTES <= MLDSA_W1_PACKEDBYTES;
    if (verify_stream_w1_row(w1_packed + w1_off,
                             pk,
                             pk + MLDSA_SEED_BYTES + (i * MLDSA_POLYT1_PACKEDBYTES),
                             z,
                             c_hat,
                             h[i],
                             (uint8_t)i) != 0) {
      return -1;
    }
  }

  /* Step 4: c_tilde' = H(mu || w1Encode(w1'), 64) and constant-time compare */
  shake256_init(&st);
  keccak_absorb(&st, mu, MLDSA_CRH_BYTES);
  keccak_absorb(&st, w1_packed, MLDSA_W1_PACKEDBYTES);
  keccak_finalize(&st);
  keccak_squeeze(&st, c_tilde_prime, MLDSA_CTILDE_BYTES);

  eq = mldsa_ct_memeq(sig, c_tilde_prime, MLDSA_CTILDE_BYTES);
  if (eq != 1U) {
    return -1;
  }
  return 0;
}

int mldsa87_verify_internal(const uint8_t pk[2592],
                            const uint8_t *msg,
                            size_t msg_len,
                            const uint8_t sig[4627]) {
  uint8_t tr[MLDSA_TR_BYTES] = { 0U };
  uint8_t mu[MLDSA_CRH_BYTES] = { 0U };

  if (pk == NULL || sig == NULL) {
    return -1;
  }
  shake256(pk, MLDSA_PK_BYTES, tr, MLDSA_TR_BYTES);
  if (mldsa87_compute_mu(mu, tr, msg, msg_len, NULL, 0U, 1U) != 0) {
    return -1;
  }
  //@ assert \forall integer k; 0 <= k < MLDSA_SIG_BYTES ==> sig[k] == \at(sig[k], Pre);
  //@ assert \forall integer r; 0 <= r < MLDSA_K ==> MldsaHintEnd(sig + MLDSA_CTILDE_BYTES + MLDSA_L * MLDSA_POLYZ_PACKEDBYTES, r) == MldsaHintEnd{Pre}(sig + MLDSA_CTILDE_BYTES + MLDSA_L * MLDSA_POLYZ_PACKEDBYTES, r) && MldsaHintStart(sig + MLDSA_CTILDE_BYTES + MLDSA_L * MLDSA_POLYZ_PACKEDBYTES, r) == MldsaHintStart{Pre}(sig + MLDSA_CTILDE_BYTES + MLDSA_L * MLDSA_POLYZ_PACKEDBYTES, r);
  //@ assert MldsaValidHintEncoding(sig + MLDSA_CTILDE_BYTES + MLDSA_L * MLDSA_POLYZ_PACKEDBYTES) ==> MldsaValidHintEncoding{Pre}(sig + MLDSA_CTILDE_BYTES + MLDSA_L * MLDSA_POLYZ_PACKEDBYTES);
  //@ assert \forall integer j, k; 0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==> MldsaDecodeZ20Coeff(sig + MLDSA_CTILDE_BYTES + j * MLDSA_POLYZ_PACKEDBYTES, k) == MldsaDecodeZ20Coeff{Pre}(sig + MLDSA_CTILDE_BYTES + j * MLDSA_POLYZ_PACKEDBYTES, k);
  return mldsa87_verify_internal_mu(pk, mu, sig);
}

int mldsa87_verify(const uint8_t pk[2592],
                   const uint8_t *msg,
                   size_t msg_len,
                   const uint8_t *ctx,
                   size_t ctx_len,
                   const uint8_t sig[4627]) {
  uint8_t tr[MLDSA_TR_BYTES] = { 0U };
  uint8_t mu[MLDSA_CRH_BYTES] = { 0U };

  if (pk == NULL || sig == NULL) {
    return -1;
  }
  shake256(pk, MLDSA_PK_BYTES, tr, MLDSA_TR_BYTES);
  if (mldsa87_compute_mu(mu, tr, msg, msg_len, ctx, ctx_len, 0U) != 0) {
    return -1;
  }
  //@ assert \forall integer k; 0 <= k < MLDSA_SIG_BYTES ==> sig[k] == \at(sig[k], Pre);
  //@ assert \forall integer r; 0 <= r < MLDSA_K ==> MldsaHintEnd(sig + MLDSA_CTILDE_BYTES + MLDSA_L * MLDSA_POLYZ_PACKEDBYTES, r) == MldsaHintEnd{Pre}(sig + MLDSA_CTILDE_BYTES + MLDSA_L * MLDSA_POLYZ_PACKEDBYTES, r) && MldsaHintStart(sig + MLDSA_CTILDE_BYTES + MLDSA_L * MLDSA_POLYZ_PACKEDBYTES, r) == MldsaHintStart{Pre}(sig + MLDSA_CTILDE_BYTES + MLDSA_L * MLDSA_POLYZ_PACKEDBYTES, r);
  //@ assert MldsaValidHintEncoding(sig + MLDSA_CTILDE_BYTES + MLDSA_L * MLDSA_POLYZ_PACKEDBYTES) ==> MldsaValidHintEncoding{Pre}(sig + MLDSA_CTILDE_BYTES + MLDSA_L * MLDSA_POLYZ_PACKEDBYTES);
  //@ assert \forall integer j, k; 0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==> MldsaDecodeZ20Coeff(sig + MLDSA_CTILDE_BYTES + j * MLDSA_POLYZ_PACKEDBYTES, k) == MldsaDecodeZ20Coeff{Pre}(sig + MLDSA_CTILDE_BYTES + j * MLDSA_POLYZ_PACKEDBYTES, k);
  return mldsa87_verify_internal_mu(pk, mu, sig);
}
