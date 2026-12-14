/* NIST P-384 (secp384r1) Layer 2 elliptic curve routines (NSA Foundation
 * Routines.cry 2.2.1-2.2.12 + constant-time complete-addition scalar
 * multiplication via Renes-Costello-Batina 2016 Algorithm 4, a = -3).
 *
 * Pure ISO C99 by-value structs, assigns \nothing, zero limb arithmetic:
 * all field operations delegate exclusively to Layer 1 (p384_field_spec.h).
 */
#include "p384_curve_spec.h"

/* ============================================================================
 * Internal branchless and state-machine helpers
 * ============================================================================ */

/*@
  requires pt_valid(a);
  requires pt_valid(b);
  requires cond == 0 || cond == 1;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pt_valid(\result);
  ensures fe_val(\result.x) == (cond == 0 ? fe_val(a.x) : fe_val(b.x));
  ensures fe_val(\result.y) == (cond == 0 ? fe_val(a.y) : fe_val(b.y));
  ensures fe_val(\result.z) == (cond == 0 ? fe_val(a.z) : fe_val(b.z));
*/
static p384_point_t p384_pt_cmov(p384_point_t a, p384_point_t b, uint32_t cond) {
  p384_point_t out;
  out.x = p384_fe_cmov(a.x, b.x, cond);
  out.y = p384_fe_cmov(a.y, b.y, cond);
  out.z = p384_fe_cmov(a.z, b.z, cond);
  return out;
}

/*@
  requires c < 64;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == EC_TwinH(c);
  ensures \result < 32;
*/
static uint32_t p384_twin_H(uint32_t c) {
  if ((c / 32U) != 0U) {
    return 31U - (c % 32U);
  }
  return c % 32U;
}

/*@
  requires c < 64;
  requires h_self < 32;
  requires h_other < 32;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == EC_TwinU(c, h_self, h_other);
  ensures -1 <= \result <= 1;
*/
static int32_t p384_twin_U(uint32_t c, uint32_t h_self, uint32_t h_other) {
  if (h_self < p384_twin_F(h_other)) {
    return 0;
  }
  if ((c / 32U) != 0U) {
    return -1;
  }
  return 1;
}

/*@
  requires c < 64;
  requires -1 <= u <= 1;
  requires ek <= 1;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == EC_TwinNextC(c, u, ek);
  ensures \result < 64;
*/
static uint32_t p384_twin_next_c(uint32_t c, int32_t u, uint32_t ek) {
  uint32_t b_u = (u != 0) ? 1U : 0U;
  uint32_t b_c1 = (c / 16U) % 2U;
  uint32_t msb = (b_u != b_c1) ? 1U : 0U;
  return msb * 32U + (c % 16U) * 2U + ek;
}

/*@
  requires pt_valid(R);
  requires pt_valid(S);
  requires pt_valid(T);
  requires pt_valid(SpT);
  requires pt_valid(SmT);
  requires -1 <= u0 <= 1;
  requires -1 <= u1 <= 1;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pt_valid(\result);
  ensures fe_val(\result.x) == EC_TwinMult_Step(fe_val(R.x), fe_val(R.y), fe_val(R.z), u0, u1, fe_val(S.x), fe_val(S.y), fe_val(S.z), fe_val(T.x), fe_val(T.y), fe_val(T.z), fe_val(SpT.x), fe_val(SpT.y), fe_val(SpT.z), fe_val(SmT.x), fe_val(SmT.y), fe_val(SmT.z), 0);
  ensures fe_val(\result.y) == EC_TwinMult_Step(fe_val(R.x), fe_val(R.y), fe_val(R.z), u0, u1, fe_val(S.x), fe_val(S.y), fe_val(S.z), fe_val(T.x), fe_val(T.y), fe_val(T.z), fe_val(SpT.x), fe_val(SpT.y), fe_val(SpT.z), fe_val(SmT.x), fe_val(SmT.y), fe_val(SmT.z), 1);
  ensures fe_val(\result.z) == EC_TwinMult_Step(fe_val(R.x), fe_val(R.y), fe_val(R.z), u0, u1, fe_val(S.x), fe_val(S.y), fe_val(S.z), fe_val(T.x), fe_val(T.y), fe_val(T.z), fe_val(SpT.x), fe_val(SpT.y), fe_val(SpT.z), fe_val(SmT.x), fe_val(SmT.y), fe_val(SmT.z), 2);
*/
static p384_point_t p384_twin_step(p384_point_t R, int32_t u0, int32_t u1,
                                   p384_point_t S, p384_point_t T,
                                   p384_point_t SpT, p384_point_t SmT) {
  p384_point_t Rd = p384_ec_double(R);
  if (u0 == -1) {
    if (u1 == -1) {
      return p384_ec_full_sub(Rd, SpT);
    } else if (u1 == 0) {
      return p384_ec_full_sub(Rd, S);
    } else {
      return p384_ec_full_sub(Rd, SmT);
    }
  } else if (u0 == 0) {
    if (u1 == -1) {
      return p384_ec_full_sub(Rd, T);
    } else if (u1 == 1) {
      return p384_ec_full_add(Rd, T);
    } else {
      return Rd;
    }
  } else {
    if (u1 == -1) {
      return p384_ec_full_add(Rd, SmT);
    } else if (u1 == 0) {
      return p384_ec_full_add(Rd, S);
    } else {
      return p384_ec_full_add(Rd, SpT);
    }
  }
}

/*@
  requires pt_valid(S);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pt_valid(\result);
  ensures fe_val(\result.x) == EC_JacToHom(fe_val(S.x), fe_val(S.y), fe_val(S.z), 0);
  ensures fe_val(\result.y) == EC_JacToHom(fe_val(S.x), fe_val(S.y), fe_val(S.z), 1);
  ensures fe_val(\result.z) == EC_JacToHom(fe_val(S.x), fe_val(S.y), fe_val(S.z), 2);
*/
static p384_point_t p384_ec_jac_to_hom(p384_point_t S) {
  p384_fe_t sz2 = p384_fe_sqr(S.z);
  p384_fe_t sz3 = p384_fe_mul(sz2, S.z);
  p384_point_t finite;
  finite.x = p384_fe_mul(S.x, S.z);
  finite.y = S.y;
  finite.z = sz3;
  p384_point_t inf;
  inf.x = p384_fe_zero();
  inf.y = p384_fe_one();
  inf.z = p384_fe_zero();
  uint32_t is_inf = p384_fe_is_zero(S.z);
  return p384_pt_cmov(finite, inf, is_inf);
}

/*@
  requires pt_valid(H);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pt_valid(\result);
  ensures fe_val(\result.x) == EC_HomToJac(fe_val(H.x), fe_val(H.y), fe_val(H.z), 0);
  ensures fe_val(\result.y) == EC_HomToJac(fe_val(H.x), fe_val(H.y), fe_val(H.z), 1);
  ensures fe_val(\result.z) == EC_HomToJac(fe_val(H.x), fe_val(H.y), fe_val(H.z), 2);
*/
static p384_point_t p384_ec_hom_to_jac(p384_point_t H) {
  p384_fe_t hz2 = p384_fe_sqr(H.z);
  p384_point_t finite;
  finite.x = p384_fe_mul(H.x, H.z);
  finite.y = p384_fe_mul(H.y, hz2);
  finite.z = H.z;
  p384_point_t inf = p384_point_O();
  uint32_t is_inf = p384_fe_is_zero(H.z);
  return p384_pt_cmov(finite, inf, is_inf);
}

/* ============================================================================
 * Exported Layer 2 Elliptic Curve Routines (2.2.1 - 2.2.12 + CT Extension)
 * ============================================================================ */

p384_point_t p384_point_O(void) {
  p384_point_t R;
  R.x = p384_fe_one();
  R.y = p384_fe_one();
  R.z = p384_fe_zero();
  return R;
}

p384_point_t p384_point_G(void) {
  p384_point_t R;
  R.x = p384_fe_gx();
  R.y = p384_fe_gy();
  R.z = p384_fe_one();
  return R;
}

/* Routine 2.2.1: Projectify affine point S -> (S.x, S.y, 1) */
p384_point_t p384_ec_projectify(p384_affine_t S) {
  p384_point_t R;
  R.x = S.x;
  R.y = S.y;
  R.z = p384_fe_one();
  return R;
}

/* Routine 2.2.2: Affinify Jacobian projective point S */
p384_affine_opt_t p384_ec_affinify(p384_point_t S) {
  p384_affine_opt_t out;
  if (p384_fe_is_zero(S.z) != 0U) {
    out.ok = 0U;
    out.pt.x = p384_fe_zero();
    out.pt.y = p384_fe_zero();
    return out;
  }
  p384_fe_t lam = p384_fe_inv(S.z);
  p384_fe_t lam2 = p384_fe_sqr(lam);
  p384_fe_t lam3 = p384_fe_mul(lam2, lam);
  out.ok = 1U;
  out.pt.x = p384_fe_mul(lam2, S.x);
  out.pt.y = p384_fe_mul(lam3, S.y);
  return out;
}

/* Routine 2.2.3: SEC 1 point compression (0x02/0x03 || 48-byte big-endian x) */
p384_compressed_t p384_ec_compress(p384_affine_t S) {
  p384_compressed_t out;
  p384_bytes48_t xb = p384_fe_to_bytes(S.x);
  uint32_t parity = p384_fe_is_odd(S.y);
  out.b[0] = (uint8_t)(2U + parity);
  /*@
    loop invariant 0 <= i <= 48;
    loop invariant out.b[0] == 2 + (fe_val(S.y) % 2);
    loop invariant \forall integer j; 0 <= j < i ==> out.b[j + 1] == xb.b[j];
    loop assigns i, out.b[1 .. 48];
    loop variant 48 - i;
  */
  for (uint32_t i = 0U; i < 48U; i++) {
    out.b[i + 1U] = xb.b[i];
  }
  /*@ ghost
    /@
      loop invariant 0 <= k <= 48;
      loop invariant comp49_x_val_prefix(out, k) == bytes48_val_prefix(xb, k);
      loop assigns k;
      loop variant 48 - k;
    @/
    for (int k = 0; k < 48; k++) {
      /@ assert out.b[k + 1] == xb.b[k]; @/
    }
  */
  return out;
}

/* Routine 2.2.4: SEC 1 point decompression */
p384_affine_opt_t p384_ec_decompress(p384_compressed_t S) {
  p384_affine_opt_t out;
  uint32_t tag = (uint32_t)S.b[0];
  if (tag != 2U) {
    if (tag != 3U) {
      out.ok = 0U;
      out.pt.x = p384_fe_zero();
      out.pt.y = p384_fe_zero();
      return out;
    }
  }
  p384_bytes48_t xb;
  /*@
    loop invariant 0 <= i <= 48;
    loop invariant \forall integer j; 0 <= j < i ==> xb.b[j] == S.b[j + 1];
    loop assigns i, xb.b[0 .. 47];
    loop variant 48 - i;
  */
  for (uint32_t i = 0U; i < 48U; i++) {
    xb.b[i] = S.b[i + 1U];
  }
  /*@ ghost
    /@
      loop invariant 0 <= k <= 48;
      loop invariant bytes48_val_prefix(xb, k) == comp49_x_val_prefix(S, k);
      loop assigns k;
      loop variant 48 - k;
    @/
    for (int k = 0; k < 48; k++) {
      /@ assert xb.b[k] == S.b[k + 1]; @/
    }
  */
  p384_fe_t rx = p384_fe_from_bytes(xb);
  /*@ assert bytes48_val(xb) == comp49_x_val(S); */
  /*@ assert fe_val(rx) == comp49_x_val(S) % P384_MOD; */
  p384_fe_t rx2 = p384_fe_sqr(rx);
  p384_fe_t rx3 = p384_fe_mul(rx2, rx);
  p384_fe_t rx_mul3 = p384_fe_add(p384_fe_add(rx, rx), rx);
  /*@ assert fe_val(rx_mul3) == FP_Mul3(fe_val(rx)); */
  p384_fe_t t0 = p384_fe_add(p384_fe_sub(rx3, rx_mul3), p384_fe_b());
  /*@ assert fe_val(t0) == EC_CurveRHS(fe_val(rx)); */
  /*@ assert fe_val(t0) == EC_Decompress_t0(fe_val(rx)); */
  p384_fe_t t1 = p384_fe_mod_sqrt(t0);
  /*@ assert fe_val(t1) == EC_Decompress_t1(fe_val(rx)); */
  p384_fe_t t1_sq = p384_fe_sqr(t1);
  if (p384_fe_eq(t1_sq, t0) == 0U) {
    out.ok = 0U;
    out.pt.x = p384_fe_zero();
    out.pt.y = p384_fe_zero();
    return out;
  }
  uint32_t t1_par = p384_fe_is_odd(t1);
  uint32_t tag_par = tag % 2U;
  p384_fe_t ry;
  if (t1_par == tag_par) {
    ry = t1;
  } else {
    ry = p384_fe_neg(t1);
  }
  /*@ assert fe_val(ry) == EC_Decompress_y(S.b[0], comp49_x_val(S)); */
  out.ok = 1U;
  out.pt.x = rx;
  out.pt.y = ry;
  return out;
}

/* Routine 2.2.5: Affine curve membership test y^2 == x^3 - 3*x + b */
uint32_t p384_ec_is_point_affine(p384_affine_t S) {
  p384_fe_t y2 = p384_fe_sqr(S.y);
  p384_fe_t x2 = p384_fe_sqr(S.x);
  p384_fe_t x3 = p384_fe_mul(x2, S.x);
  p384_fe_t x_mul3 = p384_fe_add(p384_fe_add(S.x, S.x), S.x);
  /*@ assert fe_val(x_mul3) == FP_Mul3(fe_val(S.x)); */
  p384_fe_t b = p384_fe_b();
  p384_fe_t rhs = p384_fe_add(p384_fe_sub(x3, x_mul3), b);
  /*@ assert fe_val(rhs) == EC_CurveRHS(fe_val(S.x)); */
  return p384_fe_eq(y2, rhs);
}

/* Routine 2.2.6: Jacobian point doubling */
p384_point_t p384_ec_double(p384_point_t S) {
  if (p384_fe_is_zero(S.z) != 0U) {
    return p384_point_O();
  }
  p384_fe_t r7 = p384_fe_sqr(S.z);
  p384_fe_t r8 = p384_fe_sub(S.x, r7);
  p384_fe_t r9 = p384_fe_add(S.x, r7);
  p384_fe_t r10 = p384_fe_mul(r9, r8);
  p384_fe_t r11 = p384_fe_add(p384_fe_add(r10, r10), r10);
  /*@ assert fe_val(r11) == FP_Mul3(fe_val(r10)); */
  p384_fe_t r12 = p384_fe_mul(S.z, S.y);
  p384_fe_t r13 = p384_fe_add(r12, r12);
  /*@ assert fe_val(r13) == FP_Mul2(fe_val(r12)); */
  p384_fe_t r14 = p384_fe_sqr(S.y);
  p384_fe_t r15 = p384_fe_mul(S.x, r14);
  p384_fe_t r15_2 = p384_fe_add(r15, r15);
  /*@ assert fe_val(r15_2) == FP_Mul2(fe_val(r15)); */
  p384_fe_t r16 = p384_fe_add(r15_2, r15_2);
  /*@ assert fe_val(r16) == FP_Mul4(fe_val(r15)); */
  p384_fe_t r17 = p384_fe_sqr(r11);
  p384_fe_t r16_2 = p384_fe_add(r16, r16);
  /*@ assert fe_val(r16_2) == FP_Mul2(fe_val(r16)); */
  p384_fe_t r18 = p384_fe_sub(r17, r16_2);
  p384_fe_t r19 = p384_fe_sqr(r14);
  p384_fe_t r19_2 = p384_fe_add(r19, r19);
  /*@ assert fe_val(r19_2) == FP_Mul2(fe_val(r19)); */
  p384_fe_t r19_4 = p384_fe_add(r19_2, r19_2);
  /*@ assert fe_val(r19_4) == FP_Mul4(fe_val(r19)); */
  p384_fe_t r20 = p384_fe_add(r19_4, r19_4);
  /*@ assert fe_val(r20) == FP_Mul8(fe_val(r19)); */
  p384_fe_t r21 = p384_fe_sub(r16, r18);
  p384_fe_t r22 = p384_fe_mul(r11, r21);
  p384_fe_t r23 = p384_fe_sub(r22, r20);
  p384_point_t R;
  R.x = r18;
  R.y = r23;
  R.z = r13;
  return R;
}

/* Routine 2.2.7: Jacobian point addition with (0,0,0)/(1,1,0) sentinels */
p384_point_t p384_ec_add(p384_point_t S, p384_point_t T) {
  p384_fe_t t1;
  p384_fe_t t2;
  p384_fe_t t3;
  if (p384_fe_is_one(T.z) == 0U) {
    p384_fe_t r4 = p384_fe_sqr(T.z);
    p384_fe_t r5 = p384_fe_mul(S.x, r4);
    p384_fe_t r6 = p384_fe_mul(T.z, r4);
    p384_fe_t r7 = p384_fe_mul(S.y, r6);
    p384_fe_t r25 = p384_fe_mul(S.z, T.z);
    t1 = r5;
    t2 = r7;
    t3 = r25;
  } else {
    t1 = S.x;
    t2 = S.y;
    t3 = S.z;
  }
  p384_fe_t r9 = p384_fe_sqr(S.z);
  p384_fe_t r10 = p384_fe_mul(T.x, r9);
  p384_fe_t r11 = p384_fe_mul(S.z, r9);
  p384_fe_t r12 = p384_fe_mul(T.y, r11);
  p384_fe_t r13 = p384_fe_sub(t1, r10);
  p384_fe_t r14 = p384_fe_sub(t2, r12);
  if (p384_fe_is_zero(r13) != 0U) {
    if (p384_fe_is_zero(r14) != 0U) {
      p384_point_t Z;
      Z.x = p384_fe_zero();
      Z.y = p384_fe_zero();
      Z.z = p384_fe_zero();
      return Z;
    } else {
      return p384_point_O();
    }
  }
  p384_fe_t r22 = p384_fe_sub(p384_fe_add(t1, t1), r13);
  p384_fe_t r23 = p384_fe_sub(p384_fe_add(t2, t2), r14);
  p384_fe_t r27 = p384_fe_mul(t3, r13);
  p384_fe_t r28 = p384_fe_sqr(r13);
  p384_fe_t r29 = p384_fe_mul(r13, r28);
  p384_fe_t r30 = p384_fe_mul(r22, r28);
  p384_fe_t r31 = p384_fe_sqr(r14);
  p384_fe_t r32 = p384_fe_sub(r31, r30);
  p384_fe_t r33 = p384_fe_sub(r30, p384_fe_add(r32, r32));
  p384_fe_t r34 = p384_fe_mul(r14, r33);
  p384_fe_t r35 = p384_fe_mul(r23, r29);
  p384_fe_t r36 = p384_fe_sub(r34, r35);
  p384_fe_t r37 = p384_fe_div2(r36);
  p384_point_t R;
  R.x = r32;
  R.y = r37;
  R.z = r27;
  return R;
}

/* Routine 2.2.8: Full Jacobian point addition */
p384_point_t p384_ec_full_add(p384_point_t S, p384_point_t T) {
  if (p384_fe_is_zero(S.z) != 0U) {
    return T;
  }
  if (p384_fe_is_zero(T.z) != 0U) {
    return S;
  }
  p384_point_t R = p384_ec_add(S, T);
  if (p384_fe_is_zero(R.x) != 0U) {
    if (p384_fe_is_zero(R.y) != 0U) {
      if (p384_fe_is_zero(R.z) != 0U) {
        return p384_ec_double(S);
      }
    }
  }
  return R;
}

/* Routine 2.2.9: Full Jacobian point subtraction */
p384_point_t p384_ec_full_sub(p384_point_t S, p384_point_t T) {
  p384_point_t U;
  U.x = T.x;
  U.y = p384_fe_neg(T.y);
  U.z = T.z;
  return p384_ec_full_add(S, U);
}

/* Routine 2.2.10: Signed binary 3k-NAF scalar multiplication (385 steps) */
p384_point_t p384_ec_mult(p384_fe_t d, p384_point_t S) {
  if (p384_fe_is_zero(d) != 0U) {
    return p384_point_O();
  }
  if (p384_fe_is_zero(S.z) != 0U) {
    return p384_point_O();
  }
  if (p384_fe_is_one(d) != 0U) {
    return S;
  }
  p384_point_t Sp;
  if (p384_fe_is_one(S.z) == 0U) {
    p384_affine_opt_t aff = p384_ec_affinify(S);
    Sp = p384_ec_projectify(aff.pt);
  } else {
    Sp = S;
  }
  p384_u416_t h = p384_fe_mul3(d);
  p384_point_t R = p384_point_O();
  /*@
    loop invariant 0 <= step <= 385;
    loop invariant pt_valid(R);
    loop invariant fe_val(R.x) == EC_Mult_Loop(fe_val(d), fe_val(Sp.x), fe_val(Sp.y), fe_val(Sp.z), step, 0);
    loop invariant fe_val(R.y) == EC_Mult_Loop(fe_val(d), fe_val(Sp.x), fe_val(Sp.y), fe_val(Sp.z), step, 1);
    loop invariant fe_val(R.z) == EC_Mult_Loop(fe_val(d), fe_val(Sp.x), fe_val(Sp.y), fe_val(Sp.z), step, 2);
    loop assigns step, R;
    loop variant 385 - step;
  */
  for (uint32_t step = 0U; step < 385U; step++) {
    uint32_t bit_idx = 385U - step;
    uint32_t hi = p384_u416_get_bit(h, bit_idx);
    uint32_t ki = p384_fe_get_bit(d, bit_idx);
    p384_point_t Rd = p384_ec_double(R);
    if (hi == 1U) {
      if (ki == 0U) {
        R = p384_ec_full_add(Rd, Sp);
      } else {
        R = Rd;
      }
    } else {
      if (ki == 1U) {
        R = p384_ec_full_sub(Rd, Sp);
      } else {
        R = Rd;
      }
    }
  }
  return R;
}

/* Routine 2.2.11: Auxiliary F(t) lookup for Solinas twin multiplication */
uint32_t p384_twin_F(uint32_t t) {
  if (t >= 18U) {
    if (t < 22U) {
      return 9U;
    }
  }
  if (t >= 14U) {
    if (t < 18U) {
      return 10U;
    }
  }
  if (t >= 22U) {
    if (t < 24U) {
      return 11U;
    }
  }
  if (t >= 4U) {
    if (t < 12U) {
      return 14U;
    }
  }
  return 12U;
}

/* Routine 2.2.12: Solinas 6-bit sliding twin multiplication d0*S + d1*T */
p384_point_t p384_ec_twin_mult(p384_fe_t d0, p384_point_t S,
                               p384_fe_t d1, p384_point_t T) {
  p384_point_t SpT = p384_ec_full_add(S, T);
  p384_point_t SmT = p384_ec_full_sub(S, T);
  uint32_t c0 = p384_fe_top4_bits(d0);
  uint32_t c1 = p384_fe_top4_bits(d1);
  p384_point_t R = p384_point_O();
  /*@
    loop invariant 0 <= step <= 385;
    loop invariant c0 < 64;
    loop invariant c1 < 64;
    loop invariant c0 == EC_TwinC(fe_val(d0), fe_val(d1), step, 0);
    loop invariant c1 == EC_TwinC(fe_val(d0), fe_val(d1), step, 1);
    loop invariant pt_valid(R);
    loop invariant fe_val(R.x) == EC_TwinMult_Loop(fe_val(d0), fe_val(d1), fe_val(S.x), fe_val(S.y), fe_val(S.z), fe_val(T.x), fe_val(T.y), fe_val(T.z), fe_val(SpT.x), fe_val(SpT.y), fe_val(SpT.z), fe_val(SmT.x), fe_val(SmT.y), fe_val(SmT.z), step, 0);
    loop invariant fe_val(R.y) == EC_TwinMult_Loop(fe_val(d0), fe_val(d1), fe_val(S.x), fe_val(S.y), fe_val(S.z), fe_val(T.x), fe_val(T.y), fe_val(T.z), fe_val(SpT.x), fe_val(SpT.y), fe_val(SpT.z), fe_val(SmT.x), fe_val(SmT.y), fe_val(SmT.z), step, 1);
    loop invariant fe_val(R.z) == EC_TwinMult_Loop(fe_val(d0), fe_val(d1), fe_val(S.x), fe_val(S.y), fe_val(S.z), fe_val(T.x), fe_val(T.y), fe_val(T.z), fe_val(SpT.x), fe_val(SpT.y), fe_val(SpT.z), fe_val(SmT.x), fe_val(SmT.y), fe_val(SmT.z), step, 2);
    loop assigns step, c0, c1, R;
    loop variant 385 - step;
  */
  for (uint32_t step = 0U; step < 385U; step++) {
    uint32_t h0 = p384_twin_H(c0);
    uint32_t h1 = p384_twin_H(c1);
    int32_t u0 = p384_twin_U(c0, h0, h1);
    int32_t u1 = p384_twin_U(c1, h1, h0);
    uint32_t e0k;
    uint32_t e1k;
    if (step < 380U) {
      uint32_t bidx = 379U - step;
      e0k = p384_fe_get_bit(d0, bidx);
      e1k = p384_fe_get_bit(d1, bidx);
    } else {
      e0k = 0U;
      e1k = 0U;
    }
    R = p384_twin_step(R, u0, u1, S, T, SpT, SmT);
    c0 = p384_twin_next_c(c0, u0, e0k);
    c1 = p384_twin_next_c(c1, u1, e1k);
  }
  return R;
}

/* Constant-time complete homogeneous projective addition (RCB 2016 Alg 4, a=-3) */
p384_point_t p384_ec_rcb_add(p384_point_t P, p384_point_t Q) {
  p384_fe_t b = p384_fe_b();
  p384_fe_t t0_0 = p384_fe_mul(P.x, Q.x);
  p384_fe_t t1_0 = p384_fe_mul(P.y, Q.y);
  p384_fe_t t2_0 = p384_fe_mul(P.z, Q.z);
  p384_fe_t t3_0 = p384_fe_add(P.x, P.y);
  p384_fe_t t4_0 = p384_fe_add(Q.x, Q.y);
  p384_fe_t t3_1 = p384_fe_mul(t3_0, t4_0);
  p384_fe_t t4_1 = p384_fe_add(t0_0, t1_0);
  p384_fe_t t3_2 = p384_fe_sub(t3_1, t4_1);
  p384_fe_t t4_2 = p384_fe_add(P.y, P.z);
  p384_fe_t x3_0 = p384_fe_add(Q.y, Q.z);
  p384_fe_t t4_3 = p384_fe_mul(t4_2, x3_0);
  p384_fe_t x3_1 = p384_fe_add(t1_0, t2_0);
  p384_fe_t t4_4 = p384_fe_sub(t4_3, x3_1);
  p384_fe_t x3_2 = p384_fe_add(P.x, P.z);
  p384_fe_t y3_0 = p384_fe_add(Q.x, Q.z);
  p384_fe_t x3_3 = p384_fe_mul(x3_2, y3_0);
  p384_fe_t y3_1 = p384_fe_add(t0_0, t2_0);
  p384_fe_t y3_2 = p384_fe_sub(x3_3, y3_1);
  p384_fe_t z3_0 = p384_fe_mul(b, t2_0);
  p384_fe_t x3_4 = p384_fe_sub(y3_2, z3_0);
  p384_fe_t z3_1 = p384_fe_add(x3_4, x3_4);
  p384_fe_t x3_5 = p384_fe_add(x3_4, z3_1);
  p384_fe_t z3_2 = p384_fe_sub(t1_0, x3_5);
  p384_fe_t x3_6 = p384_fe_add(t1_0, x3_5);
  p384_fe_t y3_3 = p384_fe_mul(b, y3_2);
  p384_fe_t t1_1 = p384_fe_add(t2_0, t2_0);
  p384_fe_t t2_1 = p384_fe_add(t1_1, t2_0);
  p384_fe_t y3_4 = p384_fe_sub(y3_3, t2_1);
  p384_fe_t y3_5 = p384_fe_sub(y3_4, t0_0);
  p384_fe_t t1_2 = p384_fe_add(y3_5, y3_5);
  p384_fe_t y3_6 = p384_fe_add(t1_2, y3_5);
  p384_fe_t t1_3 = p384_fe_add(t0_0, t0_0);
  p384_fe_t t0_1 = p384_fe_add(t1_3, t0_0);
  p384_fe_t t0_2 = p384_fe_sub(t0_1, t2_1);
  p384_fe_t t1_4 = p384_fe_mul(t4_4, y3_6);
  p384_fe_t t2_2 = p384_fe_mul(t0_2, y3_6);
  p384_fe_t y3_7 = p384_fe_mul(x3_6, z3_2);
  p384_fe_t y3_8 = p384_fe_add(y3_7, t2_2);
  p384_fe_t x3_7 = p384_fe_mul(t3_2, x3_6);
  p384_fe_t x3_8 = p384_fe_sub(x3_7, t1_4);
  p384_fe_t z3_3 = p384_fe_mul(t4_4, z3_2);
  p384_fe_t t1_5 = p384_fe_mul(t3_2, t0_2);
  p384_fe_t z3_4 = p384_fe_add(z3_3, t1_5);
  p384_point_t R;
  R.x = x3_8;
  R.y = y3_8;
  R.z = z3_4;
  return R;
}

/* Constant-time fixed 384-step scalar multiplication using RCB complete addition */
p384_point_t p384_ec_mult_ct(p384_fe_t d, p384_point_t S) {
  p384_point_t P = p384_ec_jac_to_hom(S);
  p384_point_t R;
  R.x = p384_fe_zero();
  R.y = p384_fe_one();
  R.z = p384_fe_zero();
  /*@
    loop invariant 0 <= step <= 384;
    loop invariant pt_valid(R);
    loop invariant fe_val(R.x) == EC_MultCT_Loop(fe_val(d), fe_val(P.x), fe_val(P.y), fe_val(P.z), step, 0);
    loop invariant fe_val(R.y) == EC_MultCT_Loop(fe_val(d), fe_val(P.x), fe_val(P.y), fe_val(P.z), step, 1);
    loop invariant fe_val(R.z) == EC_MultCT_Loop(fe_val(d), fe_val(P.x), fe_val(P.y), fe_val(P.z), step, 2);
    loop assigns step, R;
    loop variant 384 - step;
  */
  for (uint32_t step = 0U; step < 384U; step++) {
    uint32_t bit_idx = 383U - step;
    uint32_t bit = p384_fe_get_bit(d, bit_idx);
    p384_point_t Rd = p384_ec_rcb_add(R, R);
    p384_point_t Ra = p384_ec_rcb_add(Rd, P);
    R = p384_pt_cmov(Rd, Ra, bit);
  }
  return p384_ec_hom_to_jac(R);
}
