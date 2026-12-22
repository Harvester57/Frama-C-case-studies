/*
 * ccsds_gf256.c -- Layer 1: Table-free branchless GF(2^8) mod 0x187 arithmetic,
 * constant-time 8-step Berlekamp dual-basis transforms (gamma = alpha^117 = 0x4D),
 * and palindromic RS(255,223) generator polynomial coefficients.
 *
 * Pure ISO C99, fixed-width integers only, zero dynamic allocation, zero UB.
 */
#include "ccsds_gf256_spec.h"

/* Berlekamp dual-basis columns (4-way synced with check_spec_sync.py) */
static const uint8_t CCSDS_TAL_CONV_TO_DUAL[8] = {
  0x8DU, 0xEFU, 0xECU, 0x86U, 0xFAU, 0x99U, 0xAFU, 0x7BU
};

static const uint8_t CCSDS_TAL1_DUAL_TO_CONV[8] = {
  0xC5U, 0x42U, 0x2EU, 0xFDU, 0xF0U, 0x79U, 0xACU, 0xCCU
};

/* Palindromic RS(255,223) generator polynomial leaves c_0 .. c_16 */
static const uint8_t CCSDS_RS_GEN_LEAVES_TBL[CCSDS_RS_GEN_LEAVES] = {
  0x01U, 0x5BU, 0x7FU, 0x56U, 0x10U, 0x1EU, 0x0DU, 0xEBU,
  0x61U, 0xA5U, 0x08U, 0x2AU, 0x36U, 0x56U, 0xABU, 0x20U,
  0x71U
};

uint8_t ccsds_gf_xtime(uint8_t x) {
  uint32_t v = (uint32_t)x;
  uint32_t hi = (v >> 7U) & 1U;
  /*@ assert hi == 0 || hi == 1; */
  /*@ assert hi == 1 <==> (x & 0x80) != 0; */
  uint8_t mask = (uint8_t)((0U - hi) & CCSDS_GF_POLY);
  uint8_t shifted = (uint8_t)((v << 1U) & 0xFFU);
  return (uint8_t)(shifted ^ mask);
}

/*@ requires bit < 8;
    terminates \true;
    exits \false;
    assigns \nothing;
    ensures \result == ((((b >> bit) & 1) != 0) ? val : 0);
*/
static uint8_t ccsds_gf_mul_bit_ct(uint8_t val, uint8_t b, uint8_t bit) {
  uint32_t sel = (((uint32_t)b) >> (uint32_t)bit) & 1U;
  /*@ assert sel == 0 || sel == 1; */
  uint8_t mask = (uint8_t)((0U - sel) & 0xFFU);
  return (uint8_t)(val & mask);
}

/*@ requires bit < 8;
    terminates \true;
    exits \false;
    assigns \nothing;
    ensures \result == ((((acc << 1) & 0xff) ^ (((acc & 0x80) != 0) ? 0x87 : 0)) ^
                        ((((b >> bit) & 1) != 0) ? a : 0));
*/
static uint8_t ccsds_gf_mul_step_ct(uint8_t acc, uint8_t a, uint8_t b, uint8_t bit) {
  uint8_t xt = ccsds_gf_xtime(acc);
  uint8_t term = ccsds_gf_mul_bit_ct(a, b, bit);
  return (uint8_t)(xt ^ term);
}

uint8_t ccsds_gf_mul(uint8_t a, uint8_t b) {
  uint8_t m = ccsds_gf_mul_bit_ct(a, b, 7U);
  m = ccsds_gf_mul_step_ct(m, a, b, 6U);
  m = ccsds_gf_mul_step_ct(m, a, b, 5U);
  m = ccsds_gf_mul_step_ct(m, a, b, 4U);
  m = ccsds_gf_mul_step_ct(m, a, b, 3U);
  m = ccsds_gf_mul_step_ct(m, a, b, 2U);
  m = ccsds_gf_mul_step_ct(m, a, b, 1U);
  return ccsds_gf_mul_step_ct(m, a, b, 0U);
}

uint8_t ccsds_gf_sq(uint8_t x) {
  return ccsds_gf_mul(x, x);
}

/*@ requires bit < 8;
    terminates \true;
    exits \false;
    assigns \nothing;
    ensures \result == CCSDS_GfPowStep(acc, base, exp, bit);
*/
static uint8_t ccsds_gf_pow_step_ct(uint8_t acc, uint8_t base, uint8_t exp, uint8_t bit) {
  uint8_t sq = ccsds_gf_mul(acc, acc);
  uint8_t mul_b = ccsds_gf_mul(sq, base);
  uint32_t sel = (((uint32_t)exp) >> (uint32_t)bit) & 1U;
  /*@ assert sel == 0 || sel == 1; */
  uint8_t mask = (uint8_t)((0U - sel) & 0xFFU);
  uint8_t inv_mask = (uint8_t)(0xFFU ^ mask);
  return (uint8_t)((uint8_t)(sq & inv_mask) ^ (uint8_t)(mul_b & mask));
}

uint8_t ccsds_gf_pow(uint8_t base, uint8_t exp) {
  uint8_t r = ccsds_gf_pow_step_ct(1U, base, exp, 7U);
  r = ccsds_gf_pow_step_ct(r, base, exp, 6U);
  r = ccsds_gf_pow_step_ct(r, base, exp, 5U);
  r = ccsds_gf_pow_step_ct(r, base, exp, 4U);
  r = ccsds_gf_pow_step_ct(r, base, exp, 3U);
  r = ccsds_gf_pow_step_ct(r, base, exp, 2U);
  r = ccsds_gf_pow_step_ct(r, base, exp, 1U);
  return ccsds_gf_pow_step_ct(r, base, exp, 0U);
}

uint8_t ccsds_gf_inv(uint8_t x) {
  uint8_t x2 = ccsds_gf_mul(x, x);
  uint8_t x3 = ccsds_gf_mul(x2, x);
  uint8_t x6 = ccsds_gf_mul(x3, x3);
  uint8_t x12 = ccsds_gf_mul(x6, x6);
  uint8_t x14 = ccsds_gf_mul(x12, x2);
  uint8_t x15 = ccsds_gf_mul(x14, x);
  uint8_t x30 = ccsds_gf_mul(x15, x15);
  uint8_t x60 = ccsds_gf_mul(x30, x30);
  uint8_t x120 = ccsds_gf_mul(x60, x60);
  uint8_t x240 = ccsds_gf_mul(x120, x120);
  return ccsds_gf_mul(x240, x14);
}

uint8_t ccsds_gf_div(uint8_t a, uint8_t b) {
  return ccsds_gf_mul(a, ccsds_gf_inv(b));
}

/*@ terminates \true;
    exits \false;
    assigns \nothing;
    ensures \result == CCSDS_ConvToDual(u);
*/
static uint8_t ccsds_conv_to_dual_raw(uint8_t u) {
  /*@ assert CCSDS_TAL_CONV_TO_DUAL[0] == CCSDS_TalConvToDual(0) &&
             CCSDS_TAL_CONV_TO_DUAL[1] == CCSDS_TalConvToDual(1) &&
             CCSDS_TAL_CONV_TO_DUAL[2] == CCSDS_TalConvToDual(2) &&
             CCSDS_TAL_CONV_TO_DUAL[3] == CCSDS_TalConvToDual(3) &&
             CCSDS_TAL_CONV_TO_DUAL[4] == CCSDS_TalConvToDual(4) &&
             CCSDS_TAL_CONV_TO_DUAL[5] == CCSDS_TalConvToDual(5) &&
             CCSDS_TAL_CONV_TO_DUAL[6] == CCSDS_TalConvToDual(6) &&
             CCSDS_TAL_CONV_TO_DUAL[7] == CCSDS_TalConvToDual(7); */
  uint8_t t0 = ccsds_gf_mul_bit_ct(CCSDS_TAL_CONV_TO_DUAL[0], u, 7U);
  uint8_t t1 = ccsds_gf_mul_bit_ct(CCSDS_TAL_CONV_TO_DUAL[1], u, 6U);
  uint8_t t2 = ccsds_gf_mul_bit_ct(CCSDS_TAL_CONV_TO_DUAL[2], u, 5U);
  uint8_t t3 = ccsds_gf_mul_bit_ct(CCSDS_TAL_CONV_TO_DUAL[3], u, 4U);
  uint8_t t4 = ccsds_gf_mul_bit_ct(CCSDS_TAL_CONV_TO_DUAL[4], u, 3U);
  uint8_t t5 = ccsds_gf_mul_bit_ct(CCSDS_TAL_CONV_TO_DUAL[5], u, 2U);
  uint8_t t6 = ccsds_gf_mul_bit_ct(CCSDS_TAL_CONV_TO_DUAL[6], u, 1U);
  uint8_t t7 = ccsds_gf_mul_bit_ct(CCSDS_TAL_CONV_TO_DUAL[7], u, 0U);
  uint8_t acc = (uint8_t)(t0 ^ t1 ^ t2 ^ t3 ^ t4 ^ t5 ^ t6 ^ t7);
  /*@ assert CCSDS_ConvToDual(u) == (t0 ^ t1 ^ t2 ^ t3 ^ t4 ^ t5 ^ t6 ^ t7); */
  return acc;
}

uint8_t ccsds_conv_to_dual(uint8_t u) {
  return ccsds_conv_to_dual_raw(u);
}

/*@ terminates \true;
    exits \false;
    assigns \nothing;
    ensures \result == CCSDS_DualToConv(z);
*/
static uint8_t ccsds_dual_to_conv_raw(uint8_t z) {
  /*@ assert CCSDS_TAL1_DUAL_TO_CONV[0] == CCSDS_Tal1DualToConv(0) &&
             CCSDS_TAL1_DUAL_TO_CONV[1] == CCSDS_Tal1DualToConv(1) &&
             CCSDS_TAL1_DUAL_TO_CONV[2] == CCSDS_Tal1DualToConv(2) &&
             CCSDS_TAL1_DUAL_TO_CONV[3] == CCSDS_Tal1DualToConv(3) &&
             CCSDS_TAL1_DUAL_TO_CONV[4] == CCSDS_Tal1DualToConv(4) &&
             CCSDS_TAL1_DUAL_TO_CONV[5] == CCSDS_Tal1DualToConv(5) &&
             CCSDS_TAL1_DUAL_TO_CONV[6] == CCSDS_Tal1DualToConv(6) &&
             CCSDS_TAL1_DUAL_TO_CONV[7] == CCSDS_Tal1DualToConv(7); */
  uint8_t t0 = ccsds_gf_mul_bit_ct(CCSDS_TAL1_DUAL_TO_CONV[0], z, 7U);
  uint8_t t1 = ccsds_gf_mul_bit_ct(CCSDS_TAL1_DUAL_TO_CONV[1], z, 6U);
  uint8_t t2 = ccsds_gf_mul_bit_ct(CCSDS_TAL1_DUAL_TO_CONV[2], z, 5U);
  uint8_t t3 = ccsds_gf_mul_bit_ct(CCSDS_TAL1_DUAL_TO_CONV[3], z, 4U);
  uint8_t t4 = ccsds_gf_mul_bit_ct(CCSDS_TAL1_DUAL_TO_CONV[4], z, 3U);
  uint8_t t5 = ccsds_gf_mul_bit_ct(CCSDS_TAL1_DUAL_TO_CONV[5], z, 2U);
  uint8_t t6 = ccsds_gf_mul_bit_ct(CCSDS_TAL1_DUAL_TO_CONV[6], z, 1U);
  uint8_t t7 = ccsds_gf_mul_bit_ct(CCSDS_TAL1_DUAL_TO_CONV[7], z, 0U);
  uint8_t acc = (uint8_t)(t0 ^ t1 ^ t2 ^ t3 ^ t4 ^ t5 ^ t6 ^ t7);
  /*@ assert CCSDS_DualToConv(z) == (t0 ^ t1 ^ t2 ^ t3 ^ t4 ^ t5 ^ t6 ^ t7); */
  return acc;
}

uint8_t ccsds_dual_to_conv(uint8_t z) {
  return ccsds_dual_to_conv_raw(z);
}

uint8_t ccsds_rs_gen_coeff(uint8_t i) {
  if (i > 32U) {
    return 0U;
  }
  if (i <= 16U) {
    return CCSDS_RS_GEN_LEAVES_TBL[i];
  }
  return CCSDS_RS_GEN_LEAVES_TBL[32U - i];
}

/* ============================================================================
 * Deterministic Frama-C WP Proof Strategies (ProofStrategy, fully closed)
 * Exhaustively enumerates all 256 uint8_t inputs purely in WP Qed.
 * ============================================================================ */

/*@
  strategy FoldGfOps:
    \tactic("Wp.unfold", \ingoal(L_CCSDS_GfMul(_,_)), \children(FoldGfOps)),
    \tactic("Wp.unfold", \ingoal(L_CCSDS_GfInv(_)), \children(FoldGfOps)),
    \tactic("Wp.unfold", \ingoal(L_CCSDS_TalConvToDual(_)), \children(FoldGfOps)),
    \tactic("Wp.unfold", \ingoal(L_CCSDS_Tal1DualToConv(_)), \children(FoldGfOps)),
    \tactic("Wp.unfold", \ingoal(L_CCSDS_ConvToDual(_)), \children(FoldGfOps)),
    \tactic("Wp.unfold", \ingoal(L_CCSDS_DualToConv(_)), \children(FoldGfOps)),
    \tactic("Wp.compute", \goal(_));

  strategy EnumGfInv:
    \tactic("Wp.range", \ingoal(L_CCSDS_GfInv(x)), \select(x), \param("inf", 0), \param("sup", 255), \children(FoldGfOps));

  strategy EnumConvToDual:
    \tactic("Wp.range", \ingoal(L_CCSDS_ConvToDual(u)), \select(u), \param("inf", 0), \param("sup", 255), \children(FoldGfOps));

  strategy EnumDualToConv:
    \tactic("Wp.range", \ingoal(L_CCSDS_DualToConv(z)), \select(z), \param("inf", 0), \param("sup", 255), \children(FoldGfOps));

  proof EnumGfInv: ccsds_gf_inv;
  proof EnumConvToDual: ccsds_conv_to_dual;
  proof EnumDualToConv: ccsds_dual_to_conv;
*/
