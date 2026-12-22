/* RFC 5639 brainpoolP384r1 Layer 2 elliptic curve routines:
 *   - General-a Jacobian doubling (M = 3*X^2 + A*Z^4) and addition
 *   - 385-step signed binary 3k-NAF scalar multiplication
 *   - 385-step Solinas 6-bit sliding twin multiplication
 *   - Constant-time Renes-Costello-Batina (RCB) 2016 Algorithm 1 (arbitrary a)
 *     complete homogeneous projective addition and 384-step branchless scalar
 *     multiplication
 *   - BSI TR-03111 v2.10 Sections 3.2.1-3.2.2 compressed and uncompressed point codecs
 *
 * Pure ISO C99 by-value structs, assigns \nothing, zero limb arithmetic:
 * all field operations delegate exclusively to Layer 1 (bp384_field_spec.h).
 */
#include "bp384_curve_spec.h"

/* ============================================================================
 * Internal state-machine and coordinate conversion helpers
 * ============================================================================ */

/*@
  requires c < 64;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == EC_TwinH(c);
  ensures \result < 32;
*/
static uint32_t bp384_twin_H(uint32_t c) {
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
static int32_t bp384_twin_U(uint32_t c, uint32_t h_self, uint32_t h_other) {
  if (h_self < bp384_twin_F(h_other)) {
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
static uint32_t bp384_twin_next_c(uint32_t c, int32_t u, uint32_t ek) {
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
static bp384_point_t bp384_twin_step(bp384_point_t R, int32_t u0, int32_t u1,
                                     bp384_point_t S, bp384_point_t T,
                                     bp384_point_t SpT, bp384_point_t SmT) {
  bp384_point_t Rd = bp384_ec_double(R);
  if (u0 == -1) {
    if (u1 == -1) {
      return bp384_ec_sub_full(Rd, SpT);
    } else if (u1 == 0) {
      return bp384_ec_sub_full(Rd, S);
    } else {
      return bp384_ec_sub_full(Rd, SmT);
    }
  } else if (u0 == 0) {
    if (u1 == -1) {
      return bp384_ec_sub_full(Rd, T);
    } else if (u1 == 1) {
      return bp384_ec_add_full(Rd, T);
    } else {
      return Rd;
    }
  } else {
    if (u1 == -1) {
      return bp384_ec_add_full(Rd, SmT);
    } else if (u1 == 0) {
      return bp384_ec_add_full(Rd, S);
    } else {
      return bp384_ec_add_full(Rd, SpT);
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
static bp384_point_t bp384_ec_jac_to_hom(bp384_point_t S) {
  bp384_fe_t sz2 = bp384_fe_sqr(S.z);
  bp384_fe_t sz3 = bp384_fe_mul(sz2, S.z);
  bp384_point_t finite;
  finite.x = bp384_fe_mul(S.x, S.z);
  finite.y = S.y;
  finite.z = sz3;
  bp384_point_t inf;
  inf.x = bp384_fe_zero();
  inf.y = bp384_fe_one();
  inf.z = bp384_fe_zero();
  uint32_t is_inf = bp384_fe_is_zero(S.z);
  return bp384_ec_point_cmov(finite, inf, is_inf);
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
static bp384_point_t bp384_ec_hom_to_jac(bp384_point_t H) {
  bp384_fe_t hz2 = bp384_fe_sqr(H.z);
  bp384_point_t finite;
  finite.x = bp384_fe_mul(H.x, H.z);
  finite.y = bp384_fe_mul(H.y, hz2);
  finite.z = H.z;
  bp384_point_t inf = bp384_point_O();
  uint32_t is_inf = bp384_fe_is_zero(H.z);
  return bp384_ec_point_cmov(finite, inf, is_inf);
}

/* ============================================================================
 * Exported Layer 2 Elliptic Curve Routines
 * ============================================================================ */

bp384_point_t bp384_point_O(void) {
  bp384_point_t R;
  R.x = bp384_fe_one();
  R.y = bp384_fe_one();
  R.z = bp384_fe_zero();
  return R;
}

bp384_point_t bp384_point_G(void) {
  bp384_point_t R;
  R.x = bp384_fe_gx();
  R.y = bp384_fe_gy();
  R.z = bp384_fe_one();
  return R;
}

bp384_point_t bp384_ec_projectify(bp384_affine_t S) {
  bp384_point_t R;
  R.x = S.x;
  R.y = S.y;
  R.z = bp384_fe_one();
  return R;
}

bp384_affine_opt_t bp384_ec_affinify(bp384_point_t S) {
  bp384_affine_opt_t out;
  if (bp384_fe_is_zero(S.z) != 0U) {
    out.ok = 0U;
    out.pt.x = bp384_fe_zero();
    out.pt.y = bp384_fe_zero();
    return out;
  }
  bp384_fe_t lam = bp384_fe_inv(S.z);
  bp384_fe_t lam2 = bp384_fe_sqr(lam);
  bp384_fe_t lam3 = bp384_fe_mul(lam2, lam);
  out.ok = 1U;
  out.pt.x = bp384_fe_mul(lam2, S.x);
  out.pt.y = bp384_fe_mul(lam3, S.y);
  return out;
}

bp384_affine_opt_t bp384_ec_hom_to_aff(bp384_point_t H) {
  bp384_affine_opt_t out;
  if (bp384_fe_is_zero(H.z) != 0U) {
    out.ok = 0U;
    out.pt.x = bp384_fe_zero();
    out.pt.y = bp384_fe_zero();
    return out;
  }
  bp384_fe_t z_inv = bp384_fe_inv(H.z);
  out.ok = 1U;
  out.pt.x = bp384_fe_mul(H.x, z_inv);
  out.pt.y = bp384_fe_mul(H.y, z_inv);
  return out;
}

bp384_point_t bp384_ec_point_cmov(bp384_point_t a, bp384_point_t b, uint32_t cond) {
  bp384_point_t out;
  out.x = bp384_fe_cmov(a.x, b.x, cond);
  out.y = bp384_fe_cmov(a.y, b.y, cond);
  out.z = bp384_fe_cmov(a.z, b.z, cond);
  return out;
}

/* Affine curve membership test: y^2 == x^3 + BP384_A * x + BP384_B (mod p) */
uint32_t bp384_ec_is_point_affine(bp384_affine_t S) {
  bp384_fe_t y2 = bp384_fe_sqr(S.y);
  bp384_fe_t x2 = bp384_fe_sqr(S.x);
  bp384_fe_t x3 = bp384_fe_mul(x2, S.x);
  bp384_fe_t ax = bp384_fe_mul(bp384_fe_a(), S.x);
  bp384_fe_t rhs = bp384_fe_add(bp384_fe_add(x3, ax), bp384_fe_b());
  /*@ assert fe_val(rhs) == EC_CurveRHS(fe_val(S.x)); */
  return bp384_fe_eq(y2, rhs);
}

/* BSI TR-03111 Section 3.2.2 point compression: 0x02/0x03 || 48-byte X */
bp384_compressed_t bp384_ec_compress(bp384_affine_t S) {
  bp384_compressed_t out;
  bp384_bytes48_t xb = bp384_fe_to_bytes(S.x);
  uint32_t parity = bp384_fe_is_odd(S.y);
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

/* BSI TR-03111 Section 3.2.2 point decompression with strict 0 <= x < p */
bp384_affine_opt_t bp384_ec_decompress(bp384_compressed_t S) {
  bp384_affine_opt_t out;
  out.ok = 0U;
  out.pt.x = bp384_fe_zero();
  out.pt.y = bp384_fe_zero();

  uint32_t tag = (uint32_t)S.b[0];
  if (tag != 2U) {
    if (tag != 3U) {
      return out;
    }
  }
  bp384_bytes48_t xb;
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
  bp384_fe_t rx = bp384_fe_from_bytes_raw(xb);
  /*@ assert bytes48_val(xb) == comp49_x_val(S); */
  /*@ assert fe_val(rx) == comp49_x_val(S); */
  /*@ assert 0 <= comp49_x_val(S); */
  if (bp384_fe_is_canonical(rx) == 0U) {
    return out;
  }
  bp384_fe_t rx2 = bp384_fe_sqr(rx);
  bp384_fe_t rx3 = bp384_fe_mul(rx2, rx);
  bp384_fe_t ax = bp384_fe_mul(bp384_fe_a(), rx);
  bp384_fe_t t0 = bp384_fe_add(bp384_fe_add(rx3, ax), bp384_fe_b());
  /*@ assert fe_val(t0) == EC_CurveRHS(fe_val(rx)); */
  /*@ assert fe_val(t0) == EC_Decompress_t0(fe_val(rx)); */
  bp384_fe_t t1 = bp384_fe_mod_sqrt(t0);
  /*@ assert fe_val(t1) == EC_Decompress_t1(fe_val(rx)); */
  bp384_fe_t t1_sq = bp384_fe_sqr(t1);
  if (bp384_fe_eq(t1_sq, t0) == 0U) {
    return out;
  }
  uint32_t t1_par = bp384_fe_is_odd(t1);
  uint32_t tag_par = tag % 2U;
  bp384_fe_t ry;
  if (t1_par == tag_par) {
    ry = t1;
  } else {
    ry = bp384_fe_neg(t1);
  }
  /*@ assert fe_val(ry) == EC_Decompress_y(S.b[0], comp49_x_val(S)); */
  out.ok = 1U;
  out.pt.x = rx;
  out.pt.y = ry;
  return out;
}

/* BSI TR-03111 Section 3.2.1 uncompressed point encoding: 0x04 || X || Y */
bp384_uncompressed_t bp384_ec_encode_uncompressed(bp384_affine_t S) {
  bp384_uncompressed_t out;
  bp384_bytes48_t xb = bp384_fe_to_bytes(S.x);
  bp384_bytes48_t yb = bp384_fe_to_bytes(S.y);
  out.b[0] = 4U;
  /*@
    loop invariant 0 <= i <= 48;
    loop invariant out.b[0] == 4;
    loop invariant \forall integer j; 0 <= j < i ==> out.b[j + 1] == xb.b[j];
    loop assigns i, out.b[1 .. 48];
    loop variant 48 - i;
  */
  for (uint32_t i = 0U; i < 48U; i++) {
    out.b[i + 1U] = xb.b[i];
  }
  /*@
    loop invariant 0 <= i <= 48;
    loop invariant out.b[0] == 4;
    loop invariant \forall integer j; 0 <= j < 48 ==> out.b[j + 1] == xb.b[j];
    loop invariant \forall integer j; 0 <= j < i ==> out.b[49 + j] == yb.b[j];
    loop assigns i, out.b[49 .. 96];
    loop variant 48 - i;
  */
  for (uint32_t i = 0U; i < 48U; i++) {
    out.b[49U + i] = yb.b[i];
  }
  /*@ ghost
    /@
      loop invariant 0 <= k <= 48;
      loop invariant uncomp97_x_val_prefix(out, k) == bytes48_val_prefix(xb, k);
      loop assigns k;
      loop variant 48 - k;
    @/
    for (int k = 0; k < 48; k++) {
      /@ assert out.b[k + 1] == xb.b[k]; @/
    }
    /@
      loop invariant 0 <= k <= 48;
      loop invariant uncomp97_y_val_prefix(out, k) == bytes48_val_prefix(yb, k);
      loop assigns k;
      loop variant 48 - k;
    @/
    for (int k = 0; k < 48; k++) {
      /@ assert out.b[49 + k] == yb.b[k]; @/
    }
  */
  return out;
}

/* BSI TR-03111 Section 3.2.1 uncompressed point decoding with strict checks */
bp384_affine_opt_t bp384_ec_decode_uncompressed(bp384_uncompressed_t S) {
  bp384_affine_opt_t out;
  out.ok = 0U;
  out.pt.x = bp384_fe_zero();
  out.pt.y = bp384_fe_zero();

  if (S.b[0] != 4U) {
    return out;
  }
  bp384_bytes48_t xb;
  bp384_bytes48_t yb;
  /*@
    loop invariant 0 <= i <= 48;
    loop invariant \forall integer j; 0 <= j < i ==> xb.b[j] == S.b[j + 1];
    loop assigns i, xb.b[0 .. 47];
    loop variant 48 - i;
  */
  for (uint32_t i = 0U; i < 48U; i++) {
    xb.b[i] = S.b[i + 1U];
  }
  /*@
    loop invariant 0 <= i <= 48;
    loop invariant \forall integer j; 0 <= j < i ==> yb.b[j] == S.b[49 + j];
    loop assigns i, yb.b[0 .. 47];
    loop variant 48 - i;
  */
  for (uint32_t i = 0U; i < 48U; i++) {
    yb.b[i] = S.b[49U + i];
  }
  /*@ ghost
    /@
      loop invariant 0 <= k <= 48;
      loop invariant bytes48_val_prefix(xb, k) == uncomp97_x_val_prefix(S, k);
      loop assigns k;
      loop variant 48 - k;
    @/
    for (int k = 0; k < 48; k++) {
      /@ assert xb.b[k] == S.b[k + 1]; @/
    }
    /@
      loop invariant 0 <= k <= 48;
      loop invariant bytes48_val_prefix(yb, k) == uncomp97_y_val_prefix(S, k);
      loop assigns k;
      loop variant 48 - k;
    @/
    for (int k = 0; k < 48; k++) {
      /@ assert yb.b[k] == S.b[49 + k]; @/
    }
  */
  bp384_fe_t rx = bp384_fe_from_bytes_raw(xb);
  bp384_fe_t ry = bp384_fe_from_bytes_raw(yb);
  /*@ assert fe_val(rx) == uncomp97_x_val(S); */
  /*@ assert fe_val(ry) == uncomp97_y_val(S); */
  if (bp384_fe_is_canonical(rx) == 0U) {
    return out;
  }
  if (bp384_fe_is_canonical(ry) == 0U) {
    return out;
  }
  bp384_affine_t cand;
  cand.x = rx;
  cand.y = ry;
  if (bp384_ec_is_point_affine(cand) == 0U) {
    return out;
  }
  out.ok = 1U;
  out.pt = cand;
  return out;
}

/* General-a Jacobian point doubling: M = 3*X^2 + A*Z^4 */
bp384_point_t bp384_ec_double(bp384_point_t S) {
  if (bp384_fe_is_zero(S.z) != 0U) {
    return bp384_point_O();
  }
  bp384_fe_t z2 = bp384_fe_sqr(S.z);
  bp384_fe_t z4 = bp384_fe_sqr(z2);
  bp384_fe_t x2 = bp384_fe_sqr(S.x);
  bp384_fe_t x2_3 = bp384_fe_add(bp384_fe_add(x2, x2), x2);
  /*@ assert fe_val(x2_3) == FP_Mul3(fe_val(x2)); */
  bp384_fe_t az4 = bp384_fe_mul(bp384_fe_a(), z4);
  bp384_fe_t m = bp384_fe_add(x2_3, az4);
  bp384_fe_t yz = bp384_fe_mul(S.z, S.y);
  bp384_fe_t z3 = bp384_fe_add(yz, yz);
  /*@ assert fe_val(z3) == FP_Mul2(fe_val(yz)); */
  bp384_fe_t y2 = bp384_fe_sqr(S.y);
  bp384_fe_t xy2 = bp384_fe_mul(S.x, y2);
  bp384_fe_t xy2_2 = bp384_fe_add(xy2, xy2);
  /*@ assert fe_val(xy2_2) == FP_Mul2(fe_val(xy2)); */
  bp384_fe_t s = bp384_fe_add(xy2_2, xy2_2);
  /*@ assert fe_val(s) == FP_Mul4(fe_val(xy2)); */
  bp384_fe_t m2 = bp384_fe_sqr(m);
  bp384_fe_t s_2 = bp384_fe_add(s, s);
  /*@ assert fe_val(s_2) == FP_Mul2(fe_val(s)); */
  bp384_fe_t x3 = bp384_fe_sub(m2, s_2);
  bp384_fe_t y4 = bp384_fe_sqr(y2);
  bp384_fe_t y4_2 = bp384_fe_add(y4, y4);
  /*@ assert fe_val(y4_2) == FP_Mul2(fe_val(y4)); */
  bp384_fe_t y4_4 = bp384_fe_add(y4_2, y4_2);
  /*@ assert fe_val(y4_4) == FP_Mul4(fe_val(y4)); */
  bp384_fe_t y4_8 = bp384_fe_add(y4_4, y4_4);
  /*@ assert fe_val(y4_8) == FP_Mul8(fe_val(y4)); */
  bp384_fe_t smx = bp384_fe_sub(s, x3);
  bp384_fe_t msmx = bp384_fe_mul(m, smx);
  bp384_fe_t y3 = bp384_fe_sub(msmx, y4_8);
  bp384_point_t R;
  R.x = x3;
  R.y = y3;
  R.z = z3;
  return R;
}

/* Jacobian point addition with (0,0,0)/(1,1,0) sentinels */
bp384_point_t bp384_ec_add(bp384_point_t S, bp384_point_t T) {
  bp384_fe_t t1;
  bp384_fe_t t2;
  bp384_fe_t t3;
  if (bp384_fe_is_one(T.z) == 0U) {
    bp384_fe_t r4 = bp384_fe_sqr(T.z);
    bp384_fe_t r5 = bp384_fe_mul(S.x, r4);
    bp384_fe_t r6 = bp384_fe_mul(T.z, r4);
    bp384_fe_t r7 = bp384_fe_mul(S.y, r6);
    bp384_fe_t r25 = bp384_fe_mul(S.z, T.z);
    t1 = r5;
    t2 = r7;
    t3 = r25;
  } else {
    t1 = S.x;
    t2 = S.y;
    t3 = S.z;
  }
  bp384_fe_t r9 = bp384_fe_sqr(S.z);
  bp384_fe_t r10 = bp384_fe_mul(T.x, r9);
  bp384_fe_t r11 = bp384_fe_mul(S.z, r9);
  bp384_fe_t r12 = bp384_fe_mul(T.y, r11);
  bp384_fe_t r13 = bp384_fe_sub(t1, r10);
  bp384_fe_t r14 = bp384_fe_sub(t2, r12);
  if (bp384_fe_is_zero(r13) != 0U) {
    if (bp384_fe_is_zero(r14) != 0U) {
      bp384_point_t Z;
      Z.x = bp384_fe_zero();
      Z.y = bp384_fe_zero();
      Z.z = bp384_fe_zero();
      return Z;
    } else {
      return bp384_point_O();
    }
  }
  bp384_fe_t r22 = bp384_fe_sub(bp384_fe_add(t1, t1), r13);
  bp384_fe_t r23 = bp384_fe_sub(bp384_fe_add(t2, t2), r14);
  bp384_fe_t r27 = bp384_fe_mul(t3, r13);
  bp384_fe_t r28 = bp384_fe_sqr(r13);
  bp384_fe_t r29 = bp384_fe_mul(r13, r28);
  bp384_fe_t r30 = bp384_fe_mul(r22, r28);
  bp384_fe_t r31 = bp384_fe_sqr(r14);
  bp384_fe_t r32 = bp384_fe_sub(r31, r30);
  bp384_fe_t r33 = bp384_fe_sub(r30, bp384_fe_add(r32, r32));
  bp384_fe_t r34 = bp384_fe_mul(r14, r33);
  bp384_fe_t r35 = bp384_fe_mul(r23, r29);
  bp384_fe_t r36 = bp384_fe_sub(r34, r35);
  bp384_fe_t r37 = bp384_fe_div2(r36);
  bp384_point_t R;
  R.x = r32;
  R.y = r37;
  R.z = r27;
  return R;
}

/* Full Jacobian point addition */
bp384_point_t bp384_ec_add_full(bp384_point_t S, bp384_point_t T) {
  if (bp384_fe_is_zero(S.z) != 0U) {
    return T;
  }
  if (bp384_fe_is_zero(T.z) != 0U) {
    return S;
  }
  bp384_point_t R = bp384_ec_add(S, T);
  if (bp384_fe_is_zero(R.x) != 0U) {
    if (bp384_fe_is_zero(R.y) != 0U) {
      if (bp384_fe_is_zero(R.z) != 0U) {
        return bp384_ec_double(S);
      }
    }
  }
  return R;
}

/* Full Jacobian point subtraction */
bp384_point_t bp384_ec_sub_full(bp384_point_t S, bp384_point_t T) {
  bp384_point_t U;
  U.x = T.x;
  U.y = bp384_fe_neg(T.y);
  U.z = T.z;
  return bp384_ec_add_full(S, U);
}

/* Signed binary 3k-NAF scalar multiplication (385 steps: bit 385 down to 1) */
bp384_point_t bp384_ec_mult(bp384_fe_t d, bp384_point_t S) {
  if (bp384_fe_is_zero(d) != 0U) {
    return bp384_point_O();
  }
  if (bp384_fe_is_zero(S.z) != 0U) {
    return bp384_point_O();
  }
  if (bp384_fe_is_one(d) != 0U) {
    return S;
  }
  bp384_point_t Sp;
  if (bp384_fe_is_one(S.z) == 0U) {
    bp384_affine_opt_t aff = bp384_ec_affinify(S);
    Sp = bp384_ec_projectify(aff.pt);
  } else {
    Sp = S;
  }
  bp384_u416_t h = bp384_fe_mul3(d);
  bp384_point_t R = bp384_point_O();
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
    uint32_t hi = bp384_u416_get_bit(h, bit_idx);
    uint32_t ki = bp384_fe_get_bit(d, bit_idx);
    bp384_point_t Rd = bp384_ec_double(R);
    if (hi == 1U) {
      if (ki == 0U) {
        R = bp384_ec_add_full(Rd, Sp);
      } else {
        R = Rd;
      }
    } else {
      if (ki == 1U) {
        R = bp384_ec_sub_full(Rd, Sp);
      } else {
        R = Rd;
      }
    }
  }
  return R;
}

/* Auxiliary F(t) lookup for Solinas twin multiplication */
uint32_t bp384_twin_F(uint32_t t) {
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

/* Solinas 6-bit sliding twin multiplication d0*S + d1*T (385 steps) */
bp384_point_t bp384_ec_twin_mult(bp384_fe_t d0, bp384_point_t S,
                                 bp384_fe_t d1, bp384_point_t T) {
  bp384_point_t SpT = bp384_ec_add_full(S, T);
  bp384_point_t SmT = bp384_ec_sub_full(S, T);
  uint32_t c0 = bp384_fe_top4_bits(d0);
  uint32_t c1 = bp384_fe_top4_bits(d1);
  bp384_point_t R = bp384_point_O();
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
    uint32_t h0 = bp384_twin_H(c0);
    uint32_t h1 = bp384_twin_H(c1);
    int32_t u0 = bp384_twin_U(c0, h0, h1);
    int32_t u1 = bp384_twin_U(c1, h1, h0);
    uint32_t e0k;
    uint32_t e1k;
    if (step < 380U) {
      uint32_t bidx = 379U - step;
      e0k = bp384_fe_get_bit(d0, bidx);
      e1k = bp384_fe_get_bit(d1, bidx);
    } else {
      e0k = 0U;
      e1k = 0U;
    }
    R = bp384_twin_step(R, u0, u1, S, T, SpT, SmT);
    c0 = bp384_twin_next_c(c0, u0, e0k);
    c1 = bp384_twin_next_c(c1, u1, e1k);
  }
  return R;
}

/* Constant-time complete homogeneous projective addition (RCB 2016 Alg 1, arbitrary a) */
bp384_point_t bp384_ec_rcb_add(bp384_point_t P, bp384_point_t Q) {
  bp384_fe_t a = bp384_fe_a();
  bp384_fe_t b3 = bp384_fe_b3();
  bp384_fe_t t0_0 = bp384_fe_mul(P.x, Q.x);
  bp384_fe_t t1_0 = bp384_fe_mul(P.y, Q.y);
  bp384_fe_t t2_0 = bp384_fe_mul(P.z, Q.z);
  bp384_fe_t t3_0 = bp384_fe_add(P.x, P.y);
  bp384_fe_t t4_0 = bp384_fe_add(Q.x, Q.y);
  bp384_fe_t t3_1 = bp384_fe_mul(t3_0, t4_0);
  bp384_fe_t t4_1 = bp384_fe_add(t0_0, t1_0);
  bp384_fe_t t3_2 = bp384_fe_sub(t3_1, t4_1);
  bp384_fe_t t4_2 = bp384_fe_add(P.x, P.z);
  bp384_fe_t t5_0 = bp384_fe_add(Q.x, Q.z);
  bp384_fe_t t4_3 = bp384_fe_mul(t4_2, t5_0);
  bp384_fe_t t5_1 = bp384_fe_add(t0_0, t2_0);
  bp384_fe_t t4_4 = bp384_fe_sub(t4_3, t5_1);
  bp384_fe_t t5_2 = bp384_fe_add(P.y, P.z);
  bp384_fe_t x3_0 = bp384_fe_add(Q.y, Q.z);
  bp384_fe_t t5_3 = bp384_fe_mul(t5_2, x3_0);
  bp384_fe_t x3_1 = bp384_fe_add(t1_0, t2_0);
  bp384_fe_t t5_4 = bp384_fe_sub(t5_3, x3_1);
  bp384_fe_t z3_0 = bp384_fe_mul(a, t4_4);
  bp384_fe_t x3_2 = bp384_fe_mul(b3, t2_0);
  bp384_fe_t z3_1 = bp384_fe_add(x3_2, z3_0);
  bp384_fe_t x3_3 = bp384_fe_sub(t1_0, z3_1);
  bp384_fe_t z3_2 = bp384_fe_add(t1_0, z3_1);
  bp384_fe_t y3_0 = bp384_fe_mul(x3_3, z3_2);
  bp384_fe_t t1_1 = bp384_fe_add(t0_0, t0_0);
  bp384_fe_t t1_2 = bp384_fe_add(t1_1, t0_0);
  bp384_fe_t t2_1 = bp384_fe_mul(a, t2_0);
  bp384_fe_t t4_5 = bp384_fe_mul(b3, t4_4);
  bp384_fe_t t1_3 = bp384_fe_add(t1_2, t2_1);
  bp384_fe_t t2_2 = bp384_fe_sub(t0_0, t2_1);
  bp384_fe_t t2_3 = bp384_fe_mul(a, t2_2);
  bp384_fe_t t4_6 = bp384_fe_add(t4_5, t2_3);
  bp384_fe_t t0_1 = bp384_fe_mul(t1_3, t4_6);
  bp384_fe_t y3_1 = bp384_fe_add(y3_0, t0_1);
  bp384_fe_t t0_2 = bp384_fe_mul(t5_4, t4_6);
  bp384_fe_t x3_4 = bp384_fe_mul(t3_2, x3_3);
  bp384_fe_t x3_5 = bp384_fe_sub(x3_4, t0_2);
  bp384_fe_t t0_3 = bp384_fe_mul(t3_2, t1_3);
  bp384_fe_t z3_3 = bp384_fe_mul(t5_4, z3_2);
  bp384_fe_t z3_4 = bp384_fe_add(z3_3, t0_3);
  bp384_point_t R;
  R.x = x3_5;
  R.y = y3_1;
  R.z = z3_4;
  return R;
}

/* Constant-time fixed 384-step scalar multiplication using RCB Algorithm 1 */
bp384_point_t bp384_ec_mult_ct(bp384_fe_t d, bp384_point_t S) {
  bp384_point_t P = bp384_ec_jac_to_hom(S);
  bp384_point_t R;
  R.x = bp384_fe_zero();
  R.y = bp384_fe_one();
  R.z = bp384_fe_zero();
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
    uint32_t bit = bp384_fe_get_bit(d, bit_idx);
    bp384_point_t Rd = bp384_ec_rcb_add(R, R);
    bp384_point_t Ra = bp384_ec_rcb_add(Rd, P);
    R = bp384_ec_point_cmov(Rd, Ra, bit);
  }
  return bp384_ec_hom_to_jac(R);
}
