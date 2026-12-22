/*
 * ccsds_rs255.c -- Layer 2: CCSDS 131.0-B-5 Reed-Solomon RS(255,223)
 * conventional & Berlekamp dual-basis codec, shortened virtual fill Q,
 * and symbol interleaving I=1..5 (CCSDS 131.0-B-5 Figure 4-1/4-2).
 *
 * Pure ISO C99, fixed-width integers only, zero dynamic allocation, zero UB.
 */
#include "ccsds_rs255_spec.h"

/* Palindromic RS(255,223) generator polynomial g(x) = sum_{i=0}^{32} c_i x^i
 * (4-way synced with check_spec_sync.py; c_i == c_{32 - i})
 */
static const uint8_t CCSDS_RS_GEN_POLY[33] = {
  0x01U, 0x5BU, 0x7FU, 0x56U, 0x10U, 0x1EU, 0x0DU, 0xEBU,
  0x61U, 0xA5U, 0x08U, 0x2AU, 0x36U, 0x56U, 0xABU, 0x20U,
  0x71U,
  0x20U, 0xABU, 0x56U, 0x36U, 0x2AU, 0x08U, 0xA5U, 0x61U,
  0xEBU, 0x0DU, 0x1EU, 0x10U, 0x56U, 0x7FU, 0x5BU, 0x01U
};

/*@ requires idx <= 32;
    terminates \true;
    exits \false;
    assigns \nothing;
    ensures \result == CcsdsRsGenCoeff(idx);
*/
static uint8_t ccsds_rs_gen_poly_at(uint32_t idx) {
  return CCSDS_RS_GEN_POLY[idx];
}

/*@ requires \valid(parity + (0 .. CCSDS_RS_PARITY - 1));
    terminates \true;
    exits \false;
    assigns parity[0 .. CCSDS_RS_PARITY - 1];
    ensures \forall integer j; 0 <= j < CCSDS_RS_PARITY - 1 ==>
      parity[j] == CCSDS_RsLfsrStepByte(sym, \old(parity[0]), \old(parity[j + 1]), j);
    ensures parity[CCSDS_RS_PARITY - 1] ==
      CCSDS_RsLfsrStepByte(sym, \old(parity[0]), 0, CCSDS_RS_PARITY - 1);
*/
static void ccsds_rs_lfsr_step(uint8_t parity[CCSDS_RS_PARITY], uint8_t sym) {
  uint8_t fb = (uint8_t)(sym ^ parity[0]);
  uint32_t j;
  /*@ loop invariant 0 <= j <= CCSDS_RS_PARITY - 1;
      loop invariant \forall integer k; 0 <= k < j ==>
        parity[k] == (\at(parity[k + 1], Pre) ^ CCSDS_GfMul(fb, CcsdsRsGenCoeff(CCSDS_RS_PARITY - 1 - k)));
      loop invariant \forall integer k; j <= k < CCSDS_RS_PARITY ==>
        parity[k] == \at(parity[k], Pre);
      loop assigns j, parity[0 .. CCSDS_RS_PARITY - 2];
      loop variant (CCSDS_RS_PARITY - 1) - j;
  */
  for (j = 0U; j < CCSDS_RS_PARITY - 1U; j++) {
    uint8_t g = ccsds_rs_gen_poly_at(CCSDS_RS_PARITY - 1U - j);
    parity[j] = (uint8_t)(parity[j + 1U] ^ ccsds_gf_mul(fb, g));
  }
  {
    uint8_t g0 = ccsds_rs_gen_poly_at(0U);
    parity[CCSDS_RS_PARITY - 1U] = ccsds_gf_mul(fb, g0);
  }
}

void ccsds_rs_encode_conv(const uint8_t msg[CCSDS_RS_K], uint8_t parity[CCSDS_RS_PARITY]) {
  uint32_t i;
  /*@ loop invariant 0 <= i <= CCSDS_RS_PARITY;
      loop invariant \forall integer k; 0 <= k < i ==> parity[k] == 0;
      loop assigns i, parity[0 .. CCSDS_RS_PARITY - 1];
      loop variant CCSDS_RS_PARITY - i;
  */
  for (i = 0U; i < CCSDS_RS_PARITY; i++) {
    parity[i] = 0U;
  }
  /*@ loop invariant 0 <= i <= CCSDS_RS_K;
      loop invariant \forall integer k; 0 <= k < CCSDS_RS_PARITY ==>
        parity[k] == CCSDS_RsLfsrByte{Pre}(msg, i, k);
      loop assigns i, parity[0 .. CCSDS_RS_PARITY - 1];
      loop variant CCSDS_RS_K - i;
  */
  for (i = 0U; i < CCSDS_RS_K; i++) {
    /*@ assert \let idx = (integer)i; msg[idx] == \at(msg[idx], Pre); */
    /*@ assert parity[0] == CCSDS_RsLfsrByte{Pre}(msg, i, 0); */
    ccsds_rs_lfsr_step(parity, msg[i]);
    /*@ assert parity[CCSDS_RS_PARITY - 1] ==
               CCSDS_RsLfsrByte{Pre}(msg, (integer)i + 1, CCSDS_RS_PARITY - 1); */
  }
  /*@ ghost
    uint32_t gn;
    /@
      loop invariant 0 <= gn <= CCSDS_RS_K;
      loop invariant \forall integer k; 0 <= k < CCSDS_RS_PARITY ==>
        CCSDS_RsLfsrByte{Here}(msg, gn, k) == CCSDS_RsLfsrByte{Pre}(msg, gn, k);
      loop assigns gn;
      loop variant CCSDS_RS_K - gn;
    @/
    for (gn = 0U; gn < CCSDS_RS_K; gn++) {
      /@ assert \let idx = (integer)gn; msg[idx] == \at(msg[idx], Pre); @/
    }
  */
}

void ccsds_rs_encode_dual(const uint8_t msg[CCSDS_RS_K], uint8_t parity[CCSDS_RS_PARITY]) {
  uint32_t i;
  /*@ loop invariant 0 <= i <= CCSDS_RS_PARITY;
      loop invariant \forall integer k; 0 <= k < i ==> parity[k] == 0;
      loop assigns i, parity[0 .. CCSDS_RS_PARITY - 1];
      loop variant CCSDS_RS_PARITY - i;
  */
  for (i = 0U; i < CCSDS_RS_PARITY; i++) {
    parity[i] = 0U;
  }
  /*@ loop invariant 0 <= i <= CCSDS_RS_K;
      loop invariant \forall integer k; 0 <= k < CCSDS_RS_PARITY ==>
        parity[k] == CCSDS_RsLfsrDualByte{Pre}(msg, i, k);
      loop assigns i, parity[0 .. CCSDS_RS_PARITY - 1];
      loop variant CCSDS_RS_K - i;
  */
  for (i = 0U; i < CCSDS_RS_K; i++) {
    /*@ assert \let idx = (integer)i; msg[idx] == \at(msg[idx], Pre); */
    /*@ assert parity[0] == CCSDS_RsLfsrDualByte{Pre}(msg, i, 0); */
    uint8_t conv_sym = ccsds_dual_to_conv(msg[i]);
    /*@ assert \let idx = (integer)i; conv_sym == CCSDS_DualToConv(\at(msg[idx], Pre)); */
    ccsds_rs_lfsr_step(parity, conv_sym);
    /*@ assert parity[CCSDS_RS_PARITY - 1] ==
               CCSDS_RsLfsrDualByte{Pre}(msg, (integer)i + 1, CCSDS_RS_PARITY - 1); */
  }
  /*@ loop invariant 0 <= i <= CCSDS_RS_PARITY;
      loop invariant \forall integer k; 0 <= k < i ==>
        parity[k] == CCSDS_ConvToDual(CCSDS_RsLfsrDualByte{Pre}(msg, CCSDS_RS_K, k));
      loop invariant \forall integer k; i <= k < CCSDS_RS_PARITY ==>
        parity[k] == CCSDS_RsLfsrDualByte{Pre}(msg, CCSDS_RS_K, k);
      loop assigns i, parity[0 .. CCSDS_RS_PARITY - 1];
      loop variant CCSDS_RS_PARITY - i;
  */
  for (i = 0U; i < CCSDS_RS_PARITY; i++) {
    parity[i] = ccsds_conv_to_dual(parity[i]);
  }
  /*@ ghost
    uint32_t gn;
    /@
      loop invariant 0 <= gn <= CCSDS_RS_K;
      loop invariant \forall integer k; 0 <= k < CCSDS_RS_PARITY ==>
        CCSDS_RsLfsrDualByte{Here}(msg, gn, k) == CCSDS_RsLfsrDualByte{Pre}(msg, gn, k);
      loop assigns gn;
      loop variant CCSDS_RS_K - gn;
    @/
    for (gn = 0U; gn < CCSDS_RS_K; gn++) {
      /@ assert \let idx = (integer)gn; msg[idx] == \at(msg[idx], Pre); @/
    }
  */
}

void ccsds_rs_syndromes_conv(const uint8_t cw[CCSDS_RS_N], uint8_t syn[CCSDS_RS_PARITY]) {
  uint8_t root = ccsds_gf_pow(CCSDS_RS_BETA, (uint8_t)CCSDS_RS_FCR);
  uint32_t i;
  /*@ loop invariant 0 <= i <= CCSDS_RS_PARITY;
      loop invariant root == CCSDS_RsRoot(i);
      loop invariant \forall integer s; 0 <= s < i ==>
        syn[s] == CCSDS_RsSyndrome{Pre}(cw, s);
      loop assigns i, root, syn[0 .. CCSDS_RS_PARITY - 1];
      loop variant CCSDS_RS_PARITY - i;
  */
  for (i = 0U; i < CCSDS_RS_PARITY; i++) {
    uint8_t acc = 0U;
    uint32_t k;
    /*@ loop invariant 0 <= k <= CCSDS_RS_N;
        loop invariant acc == CCSDS_PolyEvalMsb{Pre}(cw, k, root);
        loop assigns k, acc;
        loop variant CCSDS_RS_N - k;
    */
    for (k = 0U; k < CCSDS_RS_N; k++) {
      acc = (uint8_t)(ccsds_gf_mul(acc, root) ^ cw[k]);
    }
    syn[i] = acc;
    root = ccsds_gf_mul(root, CCSDS_RS_BETA);
  }
  /*@ ghost
    uint32_t gi;
    /@
      loop invariant 0 <= gi <= CCSDS_RS_PARITY;
      loop invariant \forall integer s; 0 <= s < gi ==>
        CCSDS_RsSyndrome{Here}(cw, s) == CCSDS_RsSyndrome{Pre}(cw, s);
      loop assigns gi;
      loop variant CCSDS_RS_PARITY - gi;
    @/
    for (gi = 0U; gi < CCSDS_RS_PARITY; gi++) {
      uint32_t gk;
      /@
        loop invariant 0 <= gk <= CCSDS_RS_N;
        loop invariant CCSDS_PolyEvalMsb{Here}(cw, gk, CCSDS_RsRoot(gi)) ==
          CCSDS_PolyEvalMsb{Pre}(cw, gk, CCSDS_RsRoot(gi));
        loop assigns gk;
        loop variant CCSDS_RS_N - gk;
      @/
      for (gk = 0U; gk < CCSDS_RS_N; gk++) {
        /@ assert \let idx = (integer)gk; cw[idx] == \at(cw[idx], Pre); @/
      }
    }
  */
}

/*@ requires \valid(poly + (0 .. CCSDS_RS_PARITY));
    terminates \true;
    exits \false;
    assigns poly[0 .. CCSDS_RS_PARITY];
*/
static void ccsds_rs_poly_shift(uint8_t poly[CCSDS_RS_PARITY + 1U]) {
  uint32_t i;
  /*@ loop invariant 0 <= i <= CCSDS_RS_PARITY;
      loop assigns i, poly[1 .. CCSDS_RS_PARITY];
      loop variant i;
  */
  for (i = CCSDS_RS_PARITY; i > 0U; i--) {
    poly[i] = poly[i - 1U];
  }
  poly[0] = 0U;
}

/*@ requires 1 <= r <= CCSDS_RS_PARITY;
    requires el <= r - 1;
    requires \valid_read(syn + (0 .. CCSDS_RS_PARITY - 1));
    requires \valid(lam + (0 .. CCSDS_RS_PARITY));
    requires \valid(b_poly + (0 .. CCSDS_RS_PARITY));
    requires \separated(syn + (0 .. CCSDS_RS_PARITY - 1), lam + (0 .. CCSDS_RS_PARITY));
    requires \separated(syn + (0 .. CCSDS_RS_PARITY - 1), b_poly + (0 .. CCSDS_RS_PARITY));
    requires \separated(lam + (0 .. CCSDS_RS_PARITY), b_poly + (0 .. CCSDS_RS_PARITY));
    requires lam[0] == 1;
    terminates \true;
    exits \false;
    assigns lam[0 .. CCSDS_RS_PARITY], b_poly[0 .. CCSDS_RS_PARITY];
    ensures \result <= r;
    ensures lam[0] == 1;
*/
static uint32_t ccsds_rs_bm_step(const uint8_t syn[CCSDS_RS_PARITY], uint32_t r,
                                 uint8_t lam[CCSDS_RS_PARITY + 1U],
                                 uint8_t b_poly[CCSDS_RS_PARITY + 1U],
                                 uint32_t el) {
  uint8_t t_poly[CCSDS_RS_PARITY + 1U];
  uint8_t discr = 0U;
  uint32_t i;
  uint32_t next_el = el;

  /*@ loop invariant 0 <= i <= r;
      loop assigns i, discr;
      loop variant r - i;
  */
  for (i = 0U; i < r; i++) {
    uint8_t s_val = syn[r - 1U - i];
    discr = (uint8_t)(discr ^ ccsds_gf_mul(lam[i], s_val));
  }

  if (discr == 0U) {
    ccsds_rs_poly_shift(b_poly);
    return next_el;
  }

  t_poly[0] = lam[0];
  /*@ loop invariant 0 <= i <= CCSDS_RS_PARITY;
      loop invariant t_poly[0] == 1;
      loop assigns i, t_poly[1 .. CCSDS_RS_PARITY];
      loop variant CCSDS_RS_PARITY - i;
  */
  for (i = 0U; i < CCSDS_RS_PARITY; i++) {
    t_poly[i + 1U] = (uint8_t)(lam[i + 1U] ^ ccsds_gf_mul(discr, b_poly[i]));
  }

  if (2U * el <= r - 1U) {
    uint8_t inv_d = ccsds_gf_inv(discr);
    next_el = r - el;
    /*@ loop invariant 0 <= i <= CCSDS_RS_PARITY + 1;
        loop assigns i, b_poly[0 .. CCSDS_RS_PARITY];
        loop variant (CCSDS_RS_PARITY + 1) - i;
    */
    for (i = 0U; i <= CCSDS_RS_PARITY; i++) {
      b_poly[i] = ccsds_gf_mul(lam[i], inv_d);
    }
  } else {
    ccsds_rs_poly_shift(b_poly);
  }

  /*@ loop invariant 0 <= i <= CCSDS_RS_PARITY + 1;
      loop invariant i > 0 ==> lam[0] == 1;
      loop assigns i, lam[0 .. CCSDS_RS_PARITY];
      loop variant (CCSDS_RS_PARITY + 1) - i;
  */
  for (i = 0U; i <= CCSDS_RS_PARITY; i++) {
    lam[i] = t_poly[i];
  }
  return next_el;
}

int32_t ccsds_rs_berlekamp_massey(const uint8_t syn[CCSDS_RS_PARITY],
                                  uint8_t lambda[CCSDS_RS_T + 1U],
                                  uint8_t omega[CCSDS_RS_T]) {
  uint8_t lam[CCSDS_RS_PARITY + 1U];
  uint8_t b_poly[CCSDS_RS_PARITY + 1U];
  uint32_t i;
  uint32_t r;
  uint32_t el = 0U;
  uint32_t deg_lam = 0U;
  uint8_t any_nonzero = 0U;

  /*@ loop invariant 0 <= i <= CCSDS_RS_PARITY;
      loop assigns i, any_nonzero;
      loop variant CCSDS_RS_PARITY - i;
  */
  for (i = 0U; i < CCSDS_RS_PARITY; i++) {
    any_nonzero = (uint8_t)(any_nonzero | syn[i]);
  }
  if (any_nonzero == 0U) {
    lambda[0] = 1U;
    /*@ loop invariant 1 <= i <= CCSDS_RS_T + 1;
        loop invariant lambda[0] == 1;
        loop invariant \forall integer k; 1 <= k < i ==> lambda[k] == 0;
        loop assigns i, lambda[1 .. CCSDS_RS_T];
        loop variant (CCSDS_RS_T + 1) - i;
    */
    for (i = 1U; i <= CCSDS_RS_T; i++) {
      lambda[i] = 0U;
    }
    /*@ loop invariant 0 <= i <= CCSDS_RS_T;
        loop invariant \forall integer k; 0 <= k < i ==> omega[k] == 0;
        loop assigns i, omega[0 .. CCSDS_RS_T - 1];
        loop variant CCSDS_RS_T - i;
    */
    for (i = 0U; i < CCSDS_RS_T; i++) {
      omega[i] = 0U;
    }
    return 0;
  }

  lam[0] = 1U;
  b_poly[0] = 1U;
  /*@ loop invariant 1 <= i <= CCSDS_RS_PARITY + 1;
      loop invariant lam[0] == 1;
      loop assigns i, lam[1 .. CCSDS_RS_PARITY], b_poly[1 .. CCSDS_RS_PARITY];
      loop variant (CCSDS_RS_PARITY + 1) - i;
  */
  for (i = 1U; i <= CCSDS_RS_PARITY; i++) {
    lam[i] = 0U;
    b_poly[i] = 0U;
  }

  /*@ loop invariant 1 <= r <= CCSDS_RS_PARITY + 1;
      loop invariant el <= r - 1;
      loop invariant lam[0] == 1;
      loop assigns r, el, lam[0 .. CCSDS_RS_PARITY], b_poly[0 .. CCSDS_RS_PARITY];
      loop variant (CCSDS_RS_PARITY + 1) - r;
  */
  for (r = 1U; r <= CCSDS_RS_PARITY; r++) {
    el = ccsds_rs_bm_step(syn, r, lam, b_poly, el);
  }

  /*@ loop invariant 0 <= i <= CCSDS_RS_PARITY + 1;
      loop invariant 0 <= deg_lam <= CCSDS_RS_PARITY;
      loop invariant i > 0 ==> deg_lam < i;
      loop invariant deg_lam > 0 ==> lam[deg_lam] != 0;
      loop invariant \forall integer k; deg_lam < k < i ==> lam[k] == 0;
      loop assigns i, deg_lam;
      loop variant (CCSDS_RS_PARITY + 1) - i;
  */
  for (i = 0U; i <= CCSDS_RS_PARITY; i++) {
    if (lam[i] != 0U) {
      deg_lam = i;
    }
  }

  if (el > CCSDS_RS_T || deg_lam == 0U || deg_lam > CCSDS_RS_T) {
    return -1;
  }

  /*@ loop invariant 0 <= i <= CCSDS_RS_T + 1;
      loop invariant \forall integer k; 0 <= k < i ==> lambda[k] == lam[k];
      loop assigns i, lambda[0 .. CCSDS_RS_T];
      loop variant (CCSDS_RS_T + 1) - i;
  */
  for (i = 0U; i <= CCSDS_RS_T; i++) {
    lambda[i] = lam[i];
  }

  /*@ loop invariant 0 <= i <= CCSDS_RS_T;
      loop invariant \forall integer k; deg_lam <= k < i ==> omega[k] == 0;
      loop assigns i, omega[0 .. CCSDS_RS_T - 1];
      loop variant CCSDS_RS_T - i;
  */
  for (i = 0U; i < CCSDS_RS_T; i++) {
    if (i < deg_lam) {
      uint8_t acc = 0U;
      uint32_t j;
      /*@ loop invariant 0 <= j <= i + 1;
          loop assigns j, acc;
          loop variant (i + 1) - j;
      */
      for (j = 0U; j <= i; j++) {
        acc = (uint8_t)(acc ^ ccsds_gf_mul(syn[i - j], lam[j]));
      }
      omega[i] = acc;
    } else {
      omega[i] = 0U;
    }
  }

  return (int32_t)deg_lam;
}

int32_t ccsds_rs_chien_search(const uint8_t lambda[CCSDS_RS_T + 1U], uint8_t deg,
                              uint8_t err_pos[CCSDS_RS_T],
                              uint8_t inv_roots[CCSDS_RS_T]) {
  uint32_t i;
  uint32_t pos;
  uint32_t count = 0U;

  /*@ loop invariant 0 <= i <= CCSDS_RS_T;
      loop assigns i, err_pos[0 .. CCSDS_RS_T - 1], inv_roots[0 .. CCSDS_RS_T - 1];
      loop variant CCSDS_RS_T - i;
  */
  for (i = 0U; i < CCSDS_RS_T; i++) {
    err_pos[i] = 0U;
    inv_roots[i] = 0U;
  }

  /*@ loop invariant 0 <= pos <= CCSDS_RS_N;
      loop invariant 0 <= count <= deg;
      loop invariant \forall integer k; 0 <= k < count ==> err_pos[k] < pos;
      loop invariant \forall integer k; 0 <= k < count - 1 ==> err_pos[k] < err_pos[k + 1];
      loop invariant \forall integer k; 0 <= k < count ==>
        inv_roots[k] == CCSDS_GfPow(CCSDS_RS_BETA, err_pos[k] + 1);
      loop invariant \forall integer k; 0 <= k < count ==>
        CCSDS_PolyEvalLsb{Pre}(lambda, deg, inv_roots[k]) == 0;
      loop assigns pos, count, err_pos[0 .. CCSDS_RS_T - 1], inv_roots[0 .. CCSDS_RS_T - 1];
      loop variant CCSDS_RS_N - pos;
  */
  for (pos = 0U; pos < CCSDS_RS_N; pos++) {
    uint8_t x_inv = ccsds_gf_pow(CCSDS_RS_BETA, (uint8_t)(pos + 1U));
    uint8_t val = 0U;
    uint8_t x_pow = 1U;
    uint32_t j;
    /*@ loop invariant 0 <= j <= deg + 1;
        loop invariant x_pow == CCSDS_GfPowRec(x_inv, j);
        loop invariant val == CCSDS_PolyEvalLsbTerms{Pre}(lambda, j, x_inv);
        loop assigns j, val, x_pow;
        loop variant (deg + 1) - j;
    */
    for (j = 0U; j <= (uint32_t)deg; j++) {
      uint8_t term;
      /*@ assert \let idx = (integer)j; lambda[idx] == \at(lambda[idx], Pre); */
      term = ccsds_gf_mul(lambda[j], x_pow);
      /*@ assert (uint8_t)(val ^ term) == (val ^ term); */
      val = (uint8_t)(val ^ term);
      /*@ assert val == CCSDS_PolyEvalLsbTerms{Pre}(lambda, (integer)j + 1, x_inv); */
      x_pow = ccsds_gf_mul(x_pow, x_inv);
    }
    if (val == 0U) {
      if (count >= (uint32_t)deg) {
        return -1;
      }
      err_pos[count] = (uint8_t)pos;
      inv_roots[count] = x_inv;
      count++;
    }
  }

  if (count != (uint32_t)deg) {
    return -1;
  }

  /*@ ghost
    uint32_t gk;
    /@
      loop invariant 0 <= gk <= deg;
      loop invariant \forall integer k; 0 <= k < gk ==>
        CCSDS_PolyEvalLsb{Here}(lambda, deg, inv_roots[k]) ==
          CCSDS_PolyEvalLsb{Pre}(lambda, deg, inv_roots[k]);
      loop assigns gk;
      loop variant deg - gk;
    @/
    for (gk = 0U; gk < (uint32_t)deg; gk++) {
      uint32_t gj;
      /@
        loop invariant 0 <= gj <= deg + 1;
        loop invariant CCSDS_PolyEvalLsbTerms{Here}(lambda, gj, inv_roots[gk]) ==
          CCSDS_PolyEvalLsbTerms{Pre}(lambda, gj, inv_roots[gk]);
        loop assigns gj;
        loop variant (deg + 1) - gj;
      @/
      for (gj = 0U; gj <= (uint32_t)deg; gj++) {
        /@ assert \let idx = (integer)gj; lambda[idx] == \at(lambda[idx], Pre); @/
      }
    }
  */

  return (int32_t)count;
}

/*@ terminates \true;
    exits \false;
    assigns \nothing;
    ensures \result == CCSDS_ForneyEval(num1, x_inv, den);
*/
static uint8_t ccsds_rs_forney_mag(uint8_t num1, uint8_t x_inv, uint8_t den) {
  uint8_t num2 = ccsds_gf_pow(x_inv, (uint8_t)(CCSDS_RS_FCR - 1U));
  uint8_t num = ccsds_gf_mul(num1, num2);
  return ccsds_gf_div(num, den);
}

int32_t ccsds_rs_forney(const uint8_t lambda[CCSDS_RS_T + 1U], uint8_t deg,
                        const uint8_t omega[CCSDS_RS_T],
                        const uint8_t inv_roots[CCSDS_RS_T],
                        uint8_t err_mag[CCSDS_RS_T]) {
  uint32_t k;
  uint32_t nterms = ((uint32_t)deg + 1U) / 2U;

  /*@ loop invariant 0 <= k <= CCSDS_RS_T;
      loop invariant \forall integer idx; 0 <= idx < k && idx < deg ==>
        CCSDS_ForneyDen{Pre}(lambda, deg, \at(inv_roots[idx], Pre)) != 0;
      loop invariant \forall integer idx; 0 <= idx < k && idx < deg ==>
        err_mag[idx] == CCSDS_ForneyEval(
          CCSDS_PolyEvalLsbTerms{Pre}(omega, deg, \at(inv_roots[idx], Pre)),
          \at(inv_roots[idx], Pre),
          CCSDS_ForneyDen{Pre}(lambda, deg, \at(inv_roots[idx], Pre)));
      loop invariant \forall integer idx; deg <= idx < k ==> err_mag[idx] == 0;
      loop assigns k, err_mag[0 .. CCSDS_RS_T - 1];
      loop variant CCSDS_RS_T - k;
  */
  for (k = 0U; k < CCSDS_RS_T; k++) {
    if (k < (uint32_t)deg) {
      uint8_t x_inv = inv_roots[k];
      uint8_t num1 = 0U;
      uint8_t x_pow = 1U;
      uint8_t den = 0U;
      uint8_t x_sq = ccsds_gf_mul(x_inv, x_inv);
      uint8_t x_even = 1U;
      uint32_t i;
      uint32_t t;

      /*@ loop invariant 0 <= i <= deg;
          loop invariant x_pow == CCSDS_GfPowRec(x_inv, i);
          loop invariant num1 == CCSDS_PolyEvalLsbTerms{Pre}(omega, i, x_inv);
          loop assigns i, num1, x_pow;
          loop variant deg - i;
      */
      for (i = 0U; i < (uint32_t)deg; i++) {
        num1 = (uint8_t)(num1 ^ ccsds_gf_mul(omega[i], x_pow));
        x_pow = ccsds_gf_mul(x_pow, x_inv);
      }

      /*@ loop invariant 0 <= t <= nterms;
          loop invariant x_even == CCSDS_GfPowRec(x_sq, t);
          loop invariant den == CCSDS_PolyEvalOddDerivTerms{Pre}(lambda, t, x_sq);
          loop assigns t, den, x_even;
          loop variant nterms - t;
      */
      for (t = 0U; t < nterms; t++) {
        uint8_t term;
        /*@ assert \let idx = 2 * (integer)t + 1; lambda[idx] == \at(lambda[idx], Pre); */
        term = ccsds_gf_mul(lambda[2U * t + 1U], x_even);
        /*@ assert \let idx = 2 * (integer)t + 1;
              term == CCSDS_GfMul(\at(lambda[idx], Pre), CCSDS_GfPowRec(x_sq, t)); */
        /*@ assert (uint8_t)(den ^ term) == (den ^ term); */
        den = (uint8_t)(den ^ term);
        /*@ assert den == CCSDS_PolyEvalOddDerivTerms{Pre}(lambda, (integer)t + 1, x_sq); */
        x_even = ccsds_gf_mul(x_even, x_sq);
      }

      if (den == 0U) {
        /*@ ghost
          uint32_t gt;
          /@
            loop invariant 0 <= gt <= nterms;
            loop invariant CCSDS_PolyEvalOddDerivTerms{Here}(lambda, gt, x_sq) ==
              CCSDS_PolyEvalOddDerivTerms{Pre}(lambda, gt, x_sq);
            loop assigns gt;
            loop variant nterms - gt;
          @/
          for (gt = 0U; gt < nterms; gt++) {
            /@ assert \let idx = 2 * (integer)gt + 1; lambda[idx] == \at(lambda[idx], Pre); @/
          }
          /@ assert \let idx = (integer)k; inv_roots[idx] == \at(inv_roots[idx], Pre); @/
        */
        return -1;
      }

      err_mag[k] = ccsds_rs_forney_mag(num1, x_inv, den);
    } else {
      err_mag[k] = 0U;
    }
  }

  /*@ ghost
    uint32_t gk;
    /@
      loop invariant 0 <= gk <= deg;
      loop invariant \forall integer idx; 0 <= idx < gk ==>
        CCSDS_ForneyDen{Here}(lambda, deg, inv_roots[idx]) ==
          CCSDS_ForneyDen{Pre}(lambda, deg, \at(inv_roots[idx], Pre));
      loop invariant \forall integer idx; 0 <= idx < gk ==>
        CCSDS_PolyEvalLsbTerms{Here}(omega, deg, inv_roots[idx]) ==
          CCSDS_PolyEvalLsbTerms{Pre}(omega, deg, \at(inv_roots[idx], Pre));
      loop assigns gk;
      loop variant deg - gk;
    @/
    for (gk = 0U; gk < (uint32_t)deg; gk++) {
      uint32_t gi;
      uint32_t gt;
      /@ assert \let idx = (integer)gk; inv_roots[idx] == \at(inv_roots[idx], Pre); @/
      /@
        loop invariant 0 <= gi <= deg;
        loop invariant \let r = inv_roots[gk];
          CCSDS_PolyEvalLsbTerms{Here}(omega, gi, r) ==
            CCSDS_PolyEvalLsbTerms{Pre}(omega, gi, r);
        loop assigns gi;
        loop variant deg - gi;
      @/
      for (gi = 0U; gi < (uint32_t)deg; gi++) {
        /@ assert \let idx = (integer)gi; omega[idx] == \at(omega[idx], Pre); @/
      }
      /@
        loop invariant 0 <= gt <= nterms;
        loop invariant \let r = inv_roots[gk];
          CCSDS_PolyEvalOddDerivTerms{Here}(lambda, gt, CCSDS_GfMul(r, r)) ==
            CCSDS_PolyEvalOddDerivTerms{Pre}(lambda, gt, CCSDS_GfMul(r, r));
        loop assigns gt;
        loop variant nterms - gt;
      @/
      for (gt = 0U; gt < nterms; gt++) {
        /@ assert \let idx = 2 * (integer)gt + 1; lambda[idx] == \at(lambda[idx], Pre); @/
      }
    }
  */

  return 0;
}

/*@ requires pad <= CCSDS_RS_MAX_PAD;
    requires \valid(cw + (0 .. CCSDS_RS_N - 1));
    terminates \true;
    exits \false;
    assigns cw[0 .. CCSDS_RS_N - 1];
    ensures \result == -1 || (0 <= \result <= CCSDS_RS_T);
    ensures \result == -1 ==> (\forall integer k; 0 <= k < CCSDS_RS_N ==> cw[k] == \old(cw[k]));
    ensures \result >= 0 ==> (\forall integer i; 0 <= i < CCSDS_RS_PARITY ==> CCSDS_RsSyndrome(cw, i) == 0);
    ensures \result >= 0 ==> (\forall integer k; 0 <= k < pad ==> cw[k] == \old(cw[k]));
*/
static int32_t ccsds_rs_decode_conv_padded(uint8_t cw[CCSDS_RS_N], uint8_t pad) {
  uint8_t orig[CCSDS_RS_N];
  uint8_t syn[CCSDS_RS_PARITY];
  uint8_t lambda[CCSDS_RS_T + 1U];
  uint8_t omega[CCSDS_RS_T];
  uint8_t err_pos[CCSDS_RS_T];
  uint8_t inv_roots[CCSDS_RS_T];
  uint8_t err_mag[CCSDS_RS_T];
  uint32_t i;
  uint8_t any_syn = 0U;
  int32_t deg;
  int32_t nroots;

  /*@ loop invariant 0 <= i <= CCSDS_RS_N;
      loop invariant \forall integer k; 0 <= k < i ==> orig[k] == \at(cw[k], Pre);
      loop assigns i, orig[0 .. CCSDS_RS_N - 1];
      loop variant CCSDS_RS_N - i;
  */
  for (i = 0U; i < CCSDS_RS_N; i++) {
    orig[i] = cw[i];
  }

  ccsds_rs_syndromes_conv(cw, syn);
  /*@ loop invariant 0 <= i <= CCSDS_RS_PARITY;
      loop invariant any_syn == 0 ==> (\forall integer k; 0 <= k < i ==> syn[k] == 0);
      loop assigns i, any_syn;
      loop variant CCSDS_RS_PARITY - i;
  */
  for (i = 0U; i < CCSDS_RS_PARITY; i++) {
    if (syn[i] != 0U) {
      any_syn = 1U;
    }
  }
  if (any_syn == 0U) {
    return 0;
  }

  deg = ccsds_rs_berlekamp_massey(syn, lambda, omega);
  if (deg <= 0 || deg > (int32_t)CCSDS_RS_T) {
    return -1;
  }

  nroots = ccsds_rs_chien_search(lambda, (uint8_t)deg, err_pos, inv_roots);
  if (nroots != deg) {
    return -1;
  }

  if (err_pos[0] < pad) {
    return -1;
  }

  /*@ ghost
    uint32_t gp;
    /@
      loop invariant 1 <= gp <= deg;
      loop invariant \forall integer k; 0 <= k < gp ==> err_pos[k] >= pad;
      loop assigns gp;
      loop variant deg - gp;
    @/
    for (gp = 1U; gp < (uint32_t)deg; gp++) {
      /@ assert err_pos[gp - 1] < err_pos[gp]; @/
    }
  */

  if (ccsds_rs_forney(lambda, (uint8_t)deg, omega, inv_roots, err_mag) != 0) {
    return -1;
  }

  /*@ loop invariant 0 <= i <= deg;
      loop invariant \forall integer k; 0 <= k < pad ==> cw[k] == \at(cw[k], Pre);
      loop assigns i, cw[0 .. CCSDS_RS_N - 1];
      loop variant deg - i;
  */
  for (i = 0U; i < (uint32_t)deg; i++) {
    uint8_t p = err_pos[i];
    cw[p] = (uint8_t)(cw[p] ^ err_mag[i]);
  }

  /* Mandatory fail-closed post-correction zero-syndrome re-check */
  ccsds_rs_syndromes_conv(cw, syn);
  any_syn = 0U;
  /*@ loop invariant 0 <= i <= CCSDS_RS_PARITY;
      loop invariant any_syn == 0 ==> (\forall integer k; 0 <= k < i ==> syn[k] == 0);
      loop assigns i, any_syn;
      loop variant CCSDS_RS_PARITY - i;
  */
  for (i = 0U; i < CCSDS_RS_PARITY; i++) {
    if (syn[i] != 0U) {
      any_syn = 1U;
    }
  }
  if (any_syn != 0U) {
    /*@ loop invariant 0 <= i <= CCSDS_RS_N;
        loop invariant \forall integer k; 0 <= k < i ==> cw[k] == orig[k];
        loop assigns i, cw[0 .. CCSDS_RS_N - 1];
        loop variant CCSDS_RS_N - i;
    */
    for (i = 0U; i < CCSDS_RS_N; i++) {
      cw[i] = orig[i];
    }
    return -1;
  }

  return deg;
}

int32_t ccsds_rs_decode_conv(uint8_t cw[CCSDS_RS_N]) {
  return ccsds_rs_decode_conv_padded(cw, 0U);
}

int32_t ccsds_rs_decode_dual(uint8_t cw[CCSDS_RS_N]) {
  uint8_t conv[CCSDS_RS_N];
  uint32_t i;
  int32_t rc;

  /*@ loop invariant 0 <= i <= CCSDS_RS_N;
      loop assigns i, conv[0 .. CCSDS_RS_N - 1];
      loop variant CCSDS_RS_N - i;
  */
  for (i = 0U; i < CCSDS_RS_N; i++) {
    conv[i] = ccsds_dual_to_conv(cw[i]);
  }

  rc = ccsds_rs_decode_conv_padded(conv, 0U);
  if (rc < 0) {
    return -1;
  }

  /*@ ghost AfterDec: ; */
  /*@ loop invariant 0 <= i <= CCSDS_RS_N;
      loop invariant \forall integer k; 0 <= k < i ==>
        CCSDS_DualToConv(cw[k]) == \at(conv[k], AfterDec);
      loop assigns i, cw[0 .. CCSDS_RS_N - 1];
      loop variant CCSDS_RS_N - i;
  */
  for (i = 0U; i < CCSDS_RS_N; i++) {
    cw[i] = ccsds_conv_to_dual(conv[i]);
  }

  /*@ ghost
    uint32_t gi;
    /@
      loop invariant 0 <= gi <= CCSDS_RS_PARITY;
      loop invariant \forall integer s; 0 <= s < gi ==>
        CCSDS_RsSyndromeDual{Here}(cw, s) == CCSDS_RsSyndrome{AfterDec}(&conv[0], s);
      loop assigns gi;
      loop variant CCSDS_RS_PARITY - gi;
    @/
    for (gi = 0U; gi < CCSDS_RS_PARITY; gi++) {
      uint32_t gk;
      /@
        loop invariant 0 <= gk <= CCSDS_RS_N;
        loop invariant CCSDS_PolyEvalMsbDual{Here}(cw, gk, CCSDS_RsRoot(gi)) ==
          CCSDS_PolyEvalMsb{AfterDec}(&conv[0], gk, CCSDS_RsRoot(gi));
        loop assigns gk;
        loop variant CCSDS_RS_N - gk;
      @/
      for (gk = 0U; gk < CCSDS_RS_N; gk++) {
        /@ assert \let idx = (integer)gk; CCSDS_DualToConv(cw[idx]) == \at(conv[idx], AfterDec); @/
      }
    }
  */

  return rc;
}

int32_t ccsds_rs_encode_shortened(const uint8_t *msg, uint8_t pad, uint8_t dual_basis,
                                  uint8_t parity[CCSDS_RS_PARITY]) {
  uint8_t full_msg[CCSDS_RS_K];
  uint32_t i;
  uint32_t msg_len;

  if (pad > CCSDS_RS_MAX_PAD) {
    return -1;
  }

  msg_len = CCSDS_RS_K - (uint32_t)pad;
  /*@ loop invariant 0 <= i <= pad;
      loop assigns i, full_msg[0 .. CCSDS_RS_K - 1];
      loop variant pad - i;
  */
  for (i = 0U; i < (uint32_t)pad; i++) {
    full_msg[i] = 0U;
  }
  /*@ loop invariant 0 <= i <= msg_len;
      loop assigns i, full_msg[0 .. CCSDS_RS_K - 1];
      loop variant msg_len - i;
  */
  for (i = 0U; i < msg_len; i++) {
    full_msg[(uint32_t)pad + i] = msg[i];
  }

  if (dual_basis != 0U) {
    ccsds_rs_encode_dual(full_msg, parity);
  } else {
    ccsds_rs_encode_conv(full_msg, parity);
  }
  return 0;
}

/*@ terminates \true;
    exits \false;
    assigns \nothing;
    ensures \result == (dual_basis != 0 ? CCSDS_DualToConv(b) : b);
*/
static uint8_t ccsds_rs_to_conv(uint8_t b, uint8_t dual_basis) {
  if (dual_basis != 0U) {
    return ccsds_dual_to_conv(b);
  }
  return b;
}

/*@ terminates \true;
    exits \false;
    assigns \nothing;
    ensures \result == (dual_basis != 0 ? CCSDS_ConvToDual(b) : b);
    ensures (dual_basis != 0 ? CCSDS_DualToConv(\result) : \result) == b;
*/
static uint8_t ccsds_rs_from_conv(uint8_t b, uint8_t dual_basis) {
  if (dual_basis != 0U) {
    return ccsds_conv_to_dual(b);
  }
  return b;
}

int32_t ccsds_rs_decode_shortened(uint8_t *cw, uint8_t pad, uint8_t dual_basis) {
  uint8_t full_cw[CCSDS_RS_N];
  uint32_t i;
  uint32_t cw_len;
  int32_t rc;

  if (pad > CCSDS_RS_MAX_PAD) {
    return -1;
  }

  cw_len = CCSDS_RS_N - (uint32_t)pad;
  /*@ loop invariant 0 <= i <= pad;
      loop invariant \forall integer k; 0 <= k < i ==> full_cw[k] == 0;
      loop assigns i, full_cw[0 .. CCSDS_RS_N - 1];
      loop variant pad - i;
  */
  for (i = 0U; i < (uint32_t)pad; i++) {
    full_cw[i] = 0U;
  }
  /*@ loop invariant 0 <= i <= cw_len;
      loop invariant \forall integer k; 0 <= k < pad ==> full_cw[k] == 0;
      loop assigns i, full_cw[0 .. CCSDS_RS_N - 1];
      loop variant cw_len - i;
  */
  for (i = 0U; i < cw_len; i++) {
    full_cw[(uint32_t)pad + i] = ccsds_rs_to_conv(cw[i], dual_basis);
  }

  rc = ccsds_rs_decode_conv_padded(full_cw, pad);
  if (rc < 0) {
    return -1;
  }

  /*@ ghost AfterShortDec: ; */
  /*@ loop invariant 0 <= i <= cw_len;
      loop invariant \forall integer k; 0 <= k < i ==>
        (dual_basis != 0 ? CCSDS_DualToConv(cw[k]) : cw[k]) ==
          \at(full_cw[(integer)pad + k], AfterShortDec);
      loop assigns i, cw[0 .. cw_len - 1];
      loop variant cw_len - i;
  */
  for (i = 0U; i < cw_len; i++) {
    cw[i] = ccsds_rs_from_conv(full_cw[(uint32_t)pad + i], dual_basis);
  }

  /*@ ghost
    uint32_t gi;
    /@
      loop invariant 0 <= gi <= CCSDS_RS_PARITY;
      loop invariant \forall integer s; 0 <= s < gi ==>
        CCSDS_RsSyndromeShort{Here}(cw, pad, dual_basis, s) ==
          CCSDS_RsSyndrome{AfterShortDec}(&full_cw[0], s);
      loop assigns gi;
      loop variant CCSDS_RS_PARITY - gi;
    @/
    for (gi = 0U; gi < CCSDS_RS_PARITY; gi++) {
      uint32_t gp;
      uint32_t gk;
      /@
        loop invariant 0 <= gp <= pad;
        loop invariant CCSDS_PolyEvalMsb{AfterShortDec}(&full_cw[0], gp, CCSDS_RsRoot(gi)) == 0;
        loop assigns gp;
        loop variant pad - gp;
      @/
      for (gp = 0U; gp < (uint32_t)pad; gp++) {
        /@ assert \let idx = (integer)gp; \at(full_cw[idx], AfterShortDec) == 0; @/
        /@ assert CCSDS_GfMul(0, CCSDS_RsRoot(gi)) == 0; @/
      }
      /@
        loop invariant 0 <= gk <= cw_len;
        loop invariant CCSDS_PolyEvalMsbBasis{Here}(cw, gk, CCSDS_RsRoot(gi), dual_basis) ==
          CCSDS_PolyEvalMsb{AfterShortDec}(&full_cw[0], (integer)pad + gk, CCSDS_RsRoot(gi));
        loop assigns gk;
        loop variant cw_len - gk;
      @/
      for (gk = 0U; gk < cw_len; gk++) {
        /@ assert \let idx = (integer)gk;
             (dual_basis != 0 ? CCSDS_DualToConv(cw[idx]) : cw[idx]) ==
               \at(full_cw[(integer)pad + idx], AfterShortDec); @/
      }
    }
  */

  return rc;
}

int32_t ccsds_rs_interleave_encode(const uint8_t *frames, uint8_t interleave, uint8_t dual_basis,
                                   uint8_t *codeblock) {
  uint32_t f;
  uint32_t depth;
  uint32_t info_len;
  uint32_t k;

  if (interleave == 0U || interleave > CCSDS_RS_MAX_INTERLEAVE) {
    return -1;
  }

  depth = (uint32_t)interleave;
  info_len = depth * CCSDS_RS_K;
  /*@ assert depth == 1 || depth == 2 || depth == 3 || depth == 4 || depth == 5; */

  /* CCSDS 131.0-B-5 Figure 4-1/4-2: systematic information block untransposed */
  /*@ loop invariant 0 <= k <= info_len;
      loop invariant \forall integer j; 0 <= j < k ==> codeblock[j] == \at(frames[j], Pre);
      loop assigns k, codeblock[0 .. (integer)info_len - 1];
      loop variant info_len - k;
  */
  for (k = 0U; k < info_len; k++) {
    codeblock[k] = frames[k];
  }

  /* Demultiplex symbol pos * I + f into RS encoder f, write interleaved check symbols */
  /*@ loop invariant 0 <= f <= depth;
      loop invariant \forall integer j; 0 <= j < info_len ==>
        codeblock[j] == \at(frames[j], Pre);
      loop invariant \forall integer p, c; 0 <= p < CCSDS_RS_PARITY && 0 <= c < f ==>
        codeblock[(CCSDS_RS_K + p) * depth + c] ==
          CCSDS_RsInterleaveByte{Pre}(frames, depth, dual_basis, (CCSDS_RS_K + p) * depth + c);
      loop assigns f, codeblock[(integer)info_len .. (integer)depth * CCSDS_RS_N - 1];
      loop variant depth - f;
  */
  for (f = 0U; f < depth; f++) {
    uint8_t msg[CCSDS_RS_K];
    uint8_t parity[CCSDS_RS_PARITY];
    uint32_t pos;

    /*@ loop invariant 0 <= pos <= CCSDS_RS_K;
        loop invariant \forall integer j; 0 <= j < pos ==>
          \let fidx = j * (integer)depth + (integer)f;
          msg[j] == \at(frames[fidx], Pre);
        loop assigns pos, msg[0 .. CCSDS_RS_K - 1];
        loop variant CCSDS_RS_K - pos;
    */
    for (pos = 0U; pos < CCSDS_RS_K; pos++) {
      msg[pos] = frames[pos * depth + f];
    }

    /*@ ghost
      uint32_t gn;
      /@
        loop invariant 0 <= gn <= CCSDS_RS_K;
        loop invariant dual_basis == 0 ==>
          (\forall integer j; 0 <= j < CCSDS_RS_PARITY ==>
            CCSDS_RsLfsrByte{Here}(&msg[0], gn, j) ==
              CCSDS_RsLfsrStridedByte{Pre}(frames, depth, f, 0, gn, j));
        loop invariant dual_basis != 0 ==>
          (\forall integer j; 0 <= j < CCSDS_RS_PARITY ==>
            CCSDS_RsLfsrDualByte{Here}(&msg[0], gn, j) ==
              CCSDS_RsLfsrStridedByte{Pre}(frames, depth, f, dual_basis, gn, j));
        loop assigns gn;
        loop variant CCSDS_RS_K - gn;
      @/
      for (gn = 0U; gn < CCSDS_RS_K; gn++) {
        /@ assert 0 <= (integer)gn * (integer)depth + (integer)f < (integer)depth * CCSDS_RS_K; @/
        /@ assert \let idx = (integer)gn; \let fidx = idx * (integer)depth + (integer)f;
             msg[idx] == \at(frames[fidx], Pre); @/
        /@ assert dual_basis == 0 ==>
             CCSDS_RsLfsrByte{Here}(&msg[0], gn, 0) ==
               CCSDS_RsLfsrStridedByte{Pre}(frames, depth, f, 0, gn, 0); @/
        /@ assert dual_basis != 0 ==>
             CCSDS_RsLfsrDualByte{Here}(&msg[0], gn, 0) ==
               CCSDS_RsLfsrStridedByte{Pre}(frames, depth, f, dual_basis, gn, 0); @/
      }
    */

    if (dual_basis != 0U) {
      ccsds_rs_encode_dual(msg, parity);
    } else {
      ccsds_rs_encode_conv(msg, parity);
    }

    /*@ loop invariant 0 <= pos <= CCSDS_RS_PARITY;
        loop invariant \forall integer p, c; 0 <= p < CCSDS_RS_PARITY && 0 <= c < f ==>
          codeblock[(CCSDS_RS_K + p) * depth + c] ==
            CCSDS_RsInterleaveByte{Pre}(frames, depth, dual_basis, (CCSDS_RS_K + p) * depth + c);
        loop invariant \forall integer p; 0 <= p < pos ==>
          codeblock[(CCSDS_RS_K + p) * depth + f] ==
            CCSDS_RsInterleaveByte{Pre}(frames, depth, dual_basis, (CCSDS_RS_K + p) * depth + f);
        loop assigns pos, codeblock[(integer)info_len .. (integer)depth * CCSDS_RS_N - 1];
        loop variant CCSDS_RS_PARITY - pos;
    */
    for (pos = 0U; pos < CCSDS_RS_PARITY; pos++) {
      /*@ assert ((CCSDS_RS_K + (integer)pos) * (integer)depth + (integer)f) / (integer)depth == CCSDS_RS_K + (integer)pos; */
      /*@ assert ((CCSDS_RS_K + (integer)pos) * (integer)depth + (integer)f) % (integer)depth == (integer)f; */
      /*@ assert parity[pos] == CCSDS_RsInterleaveByte{Pre}(frames, depth, dual_basis, (CCSDS_RS_K + (integer)pos) * (integer)depth + (integer)f); */
      codeblock[(CCSDS_RS_K + pos) * depth + f] = parity[pos];
    }
  }

  /*@ ghost
    uint32_t gf;
    /@
      loop invariant 0 <= gf <= depth;
      loop invariant \forall integer c; 0 <= c < gf ==>
        (\forall integer j; 0 <= j < CCSDS_RS_PARITY ==>
          CCSDS_RsLfsrStridedByte{Here}(frames, depth, c, dual_basis, CCSDS_RS_K, j) ==
            CCSDS_RsLfsrStridedByte{Pre}(frames, depth, c, dual_basis, CCSDS_RS_K, j));
      loop assigns gf;
      loop variant depth - gf;
    @/
    for (gf = 0U; gf < depth; gf++) {
      uint32_t gn;
      /@
        loop invariant 0 <= gn <= CCSDS_RS_K;
        loop invariant \forall integer j; 0 <= j < CCSDS_RS_PARITY ==>
          CCSDS_RsLfsrStridedByte{Here}(frames, depth, gf, dual_basis, gn, j) ==
            CCSDS_RsLfsrStridedByte{Pre}(frames, depth, gf, dual_basis, gn, j);
        loop assigns gn;
        loop variant CCSDS_RS_K - gn;
      @/
      for (gn = 0U; gn < CCSDS_RS_K; gn++) {
        /@ assert 0 <= (integer)gn * (integer)depth + (integer)gf < (integer)depth * CCSDS_RS_K; @/
        /@ assert \let fidx = (integer)gn * (integer)depth + (integer)gf;
             frames[fidx] == \at(frames[fidx], Pre); @/
        /@ assert CCSDS_RsLfsrStridedByte{Here}(frames, depth, gf, dual_basis, gn, 0) ==
             CCSDS_RsLfsrStridedByte{Pre}(frames, depth, gf, dual_basis, gn, 0); @/
      }
    }
    /@ assert \forall integer idx; 0 <= idx < (integer)info_len ==>
         frames[idx] == \at(frames[idx], Pre) &&
         codeblock[idx] == CCSDS_RsInterleaveByte{Here}(frames, depth, dual_basis, idx); @/
    uint32_t gidx;
    /@
      loop invariant info_len <= gidx <= depth * CCSDS_RS_N;
      loop invariant \forall integer idx; (integer)info_len <= idx < gidx ==>
        codeblock[idx] == CCSDS_RsInterleaveByte{Pre}(frames, depth, dual_basis, idx);
      loop assigns gidx;
      loop variant (depth * CCSDS_RS_N) - gidx;
    @/
    for (gidx = info_len; gidx < depth * CCSDS_RS_N; gidx++) {
      uint32_t gp = (gidx / depth) - CCSDS_RS_K;
      uint32_t gc = gidx % depth;
      /@ assert 0 <= gp < CCSDS_RS_PARITY && 0 <= gc < depth; @/
      /@ assert (CCSDS_RS_K + (integer)gp) * (integer)depth + (integer)gc == (integer)gidx; @/
      /@ assert codeblock[(CCSDS_RS_K + (integer)gp) * (integer)depth + (integer)gc] ==
                CCSDS_RsInterleaveByte{Pre}(frames, depth, dual_basis,
                                            (CCSDS_RS_K + (integer)gp) * (integer)depth + (integer)gc); @/
    }
    /@ assert \forall integer idx; (integer)info_len <= idx < (integer)depth * CCSDS_RS_N ==>
         0 <= (idx / (integer)depth) - CCSDS_RS_K < CCSDS_RS_PARITY &&
         0 <= idx % (integer)depth < (integer)depth &&
         CCSDS_RsInterleaveByte{Here}(frames, depth, dual_basis, idx) ==
           CCSDS_RsInterleaveByte{Pre}(frames, depth, dual_basis, idx); @/
  */

  return 0;
}

int32_t ccsds_rs_interleave_decode(const uint8_t *codeblock, uint8_t interleave, uint8_t dual_basis,
                                   uint8_t *frames) {
  uint8_t decoded[CCSDS_RS_MAX_INTERLEAVE * CCSDS_RS_K];
  uint32_t f;
  uint32_t depth;
  int32_t total_errors = 0;

  if (interleave == 0U || interleave > CCSDS_RS_MAX_INTERLEAVE) {
    return -1;
  }

  depth = (uint32_t)interleave;
  /*@ loop invariant 0 <= f <= depth;
      loop invariant 0 <= total_errors <= (integer)f * CCSDS_RS_T;
      loop assigns f, total_errors, decoded[0 .. CCSDS_RS_MAX_INTERLEAVE * CCSDS_RS_K - 1];
      loop variant depth - f;
  */
  for (f = 0U; f < depth; f++) {
    uint8_t cw[CCSDS_RS_N];
    uint32_t pos;
    int32_t rc;

    /*@ loop invariant 0 <= pos <= CCSDS_RS_N;
        loop assigns pos, cw[0 .. CCSDS_RS_N - 1];
        loop variant CCSDS_RS_N - pos;
    */
    for (pos = 0U; pos < CCSDS_RS_N; pos++) {
      cw[pos] = codeblock[pos * depth + f];
    }

    if (dual_basis != 0U) {
      rc = ccsds_rs_decode_dual(cw);
    } else {
      rc = ccsds_rs_decode_conv(cw);
    }
    if (rc < 0) {
      return -1;
    }

    total_errors += rc;
    /* CCSDS 131.0-B-5 Figure 4-1/4-2: multiplex symbol cw[pos] back to decoded[pos * I + f] */
    /*@ loop invariant 0 <= pos <= CCSDS_RS_K;
        loop assigns pos, decoded[0 .. CCSDS_RS_MAX_INTERLEAVE * CCSDS_RS_K - 1];
        loop variant CCSDS_RS_K - pos;
    */
    for (pos = 0U; pos < CCSDS_RS_K; pos++) {
      decoded[pos * depth + f] = cw[pos];
    }
  }

  /*@ loop invariant 0 <= f <= depth * CCSDS_RS_K;
      loop assigns f, frames[0 .. (integer)depth * CCSDS_RS_K - 1];
      loop variant (depth * CCSDS_RS_K) - f;
  */
  for (f = 0U; f < depth * CCSDS_RS_K; f++) {
    frames[f] = decoded[f];
  }

  return total_errors;
}
