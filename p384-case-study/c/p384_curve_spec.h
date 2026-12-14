/* Closed, zero-axiom ACSL specification for NIST P-384 Layer 2 elliptic curve
 * routines (NSA Foundation Routines.cry 2.2.1-2.2.12 + constant-time complete
 * addition scalar multiplication p384_ec_mult_ct via Renes-Costello-Batina
 * 2016 a = -3 homogeneous projective formulas).
 *
 * Pinned reference: NationalSecurityAgency/Foundation@main
 *   commit 470fd9bf109e5d6efe4d721bc1da618d67642bc9
 *   algorithms/ECDSA/Routines.cry
 *
 * Zero axioms, zero aggregate struct literals in ACSL, zero nested comments.
 */
#ifndef P384_CURVE_SPEC_H
#define P384_CURVE_SPEC_H

#include "p384_field_spec.h"

/*@
  predicate pt_valid(p384_point_t P) =
    fe_valid(P.x) && fe_valid(P.y) && fe_valid(P.z);

  predicate aff_valid(p384_affine_t P) =
    fe_valid(P.x) && fe_valid(P.y);

  // Small integer multiples in F_p written via FP_Add to match C and WP directly
  logic integer FP_Mul2(integer x) = FP_Add(x, x);
  logic integer FP_Mul3(integer x) = FP_Add(FP_Add(x, x), x);
  logic integer FP_Mul4(integer x) = FP_Mul2(FP_Mul2(x));
  logic integer FP_Mul8(integer x) = FP_Mul2(FP_Mul4(x));

  // Routine 2.2.2: Affinify (coord: 0=x, 1=y)
  logic integer EC_Affinify_x(integer x, integer y, integer z) =
    \let lam  = FP_Inv(z);
    \let lam2 = FP_Sqr(lam);
    FP_Mul(lam2, x);

  logic integer EC_Affinify_y(integer x, integer y, integer z) =
    \let lam  = FP_Inv(z);
    \let lam2 = FP_Sqr(lam);
    \let lam3 = FP_Mul(lam2, lam);
    FP_Mul(lam3, y);

  // Curve equation RHS: x^3 - 3*x + b (mod p)
  logic integer EC_CurveRHS(integer x) =
    FP_Add(FP_Sub(FP_Mul(FP_Sqr(x), x), FP_Mul3(x)), P384_B_VAL);

  // Routine 2.2.5: Check whether affine (x, y) lies on y^2 == x^3 - 3x + b
  predicate EC_IsPointAffine(integer x, integer y) =
    FP_Sqr(y) == EC_CurveRHS(x);

  // Routine 2.2.3 & 2.2.4: SEC 1 point compression / decompression
  logic integer comp49_x_val_prefix(p384_compressed_t c, integer k) =
    (k <= 0) ? 0 : comp49_x_val_prefix(c, k - 1) * 256 + c.b[k];

  logic integer comp49_x_val(p384_compressed_t c) = comp49_x_val_prefix(c, 48);

  logic integer EC_Decompress_t0(integer rx) = EC_CurveRHS(rx);
  logic integer EC_Decompress_t1(integer rx) = FP_ModSqrt(EC_Decompress_t0(rx));

  predicate EC_Decompress_ok(integer tag, integer x_raw) =
    (tag == 2 || tag == 3) &&
    (\let rx = x_raw % P384_MOD;
     \let t0 = EC_Decompress_t0(rx);
     \let t1 = EC_Decompress_t1(rx);
     FP_Sqr(t1) == t0);

  logic integer EC_Decompress_y(integer tag, integer x_raw) =
    \let rx = x_raw % P384_MOD;
    \let t1 = EC_Decompress_t1(rx);
    ((t1 % 2) == (tag % 2)) ? t1 : FP_Neg(t1);

  // Routine 2.2.6: Jacobian doubling (coord: 0=x, 1=y, 2=z)
  logic integer EC_Double(integer sx, integer sy, integer sz, integer coord) =
    (sz == 0) ?
      ((coord == 0) ? 1 : ((coord == 1) ? 1 : 0))
    :
      (\let r7  = FP_Sqr(sz);
       \let r8  = FP_Sub(sx, r7);
       \let r9  = FP_Add(sx, r7);
       \let r10 = FP_Mul(r9, r8);
       \let r11 = FP_Mul3(r10);
       \let r12 = FP_Mul(sz, sy);
       \let r13 = FP_Mul2(r12);
       \let r14 = FP_Sqr(sy);
       \let r15 = FP_Mul(sx, r14);
       \let r16 = FP_Mul4(r15);
       \let r17 = FP_Sqr(r11);
       \let r18 = FP_Sub(r17, FP_Mul2(r16));
       \let r19 = FP_Sqr(r14);
       \let r20 = FP_Mul8(r19);
       \let r21 = FP_Sub(r16, r18);
       \let r22 = FP_Mul(r11, r21);
       \let r23 = FP_Sub(r22, r20);
       (coord == 0) ? r18 : ((coord == 1) ? r23 : r13));

  // Routine 2.2.7: Jacobian addition returning (0,0,0) when S == T and (1,1,0) when S == -T
  logic integer EC_Add(integer sx, integer sy, integer sz,
                       integer tx, integer ty, integer tz, integer coord) =
    \let r4  = FP_Sqr(tz);
    \let r5  = FP_Mul(sx, r4);
    \let r6  = FP_Mul(tz, r4);
    \let r7  = FP_Mul(sy, r6);
    \let r25 = FP_Mul(sz, tz);
    \let t1  = (tz != 1) ? r5 : sx;
    \let t2  = (tz != 1) ? r7 : sy;
    \let t3  = (tz != 1) ? r25 : sz;
    \let r9  = FP_Sqr(sz);
    \let r10 = FP_Mul(tx, r9);
    \let r11 = FP_Mul(sz, r9);
    \let r12 = FP_Mul(ty, r11);
    \let r13 = FP_Sub(t1, r10);
    \let r14 = FP_Sub(t2, r12);
    (r13 == 0) ?
      ((r14 == 0) ?
         0
       :
         ((coord == 0) ? 1 : ((coord == 1) ? 1 : 0)))
    :
      (\let r22 = FP_Sub(FP_Mul2(t1), r13);
       \let r23 = FP_Sub(FP_Mul2(t2), r14);
       \let r27 = FP_Mul(t3, r13);
       \let r28 = FP_Sqr(r13);
       \let r29 = FP_Mul(r13, r28);
       \let r30 = FP_Mul(r22, r28);
       \let r31 = FP_Sqr(r14);
       \let r32 = FP_Sub(r31, r30);
       \let r33 = FP_Sub(r30, FP_Mul2(r32));
       \let r34 = FP_Mul(r14, r33);
       \let r35 = FP_Mul(r23, r29);
       \let r36 = FP_Sub(r34, r35);
       \let r37 = FP_Div2(r36);
       (coord == 0) ? r32 : ((coord == 1) ? r37 : r27));

  // Routine 2.2.8: Full Jacobian addition
  logic integer EC_FullAdd(integer sx, integer sy, integer sz,
                           integer tx, integer ty, integer tz, integer coord) =
    (sz == 0) ?
      ((coord == 0) ? tx : ((coord == 1) ? ty : tz))
    : ((tz == 0) ?
         ((coord == 0) ? sx : ((coord == 1) ? sy : sz))
       : (\let rx = EC_Add(sx, sy, sz, tx, ty, tz, 0);
          \let ry = EC_Add(sx, sy, sz, tx, ty, tz, 1);
          \let rz = EC_Add(sx, sy, sz, tx, ty, tz, 2);
          (rx == 0 && ry == 0 && rz == 0) ?
            EC_Double(sx, sy, sz, coord)
          :
            ((coord == 0) ? rx : ((coord == 1) ? ry : rz))));

  // Routine 2.2.9: Full Jacobian subtraction
  logic integer EC_FullSub(integer sx, integer sy, integer sz,
                           integer tx, integer ty, integer tz, integer coord) =
    EC_FullAdd(sx, sy, sz, tx, FP_Neg(ty), tz, coord);

  // Routine 2.2.10: Signed binary 3k-NAF scalar multiplication (385 steps: bit 385 down to 1)
  logic integer EC_Mult_Step(integer rx, integer ry, integer rz,
                             integer spx, integer spy, integer spz,
                             integer d, integer bit_idx, integer coord) =
    \let dx = EC_Double(rx, ry, rz, 0);
    \let dy = EC_Double(rx, ry, rz, 1);
    \let dz = EC_Double(rx, ry, rz, 2);
    \let hi = bit_at(3 * d, bit_idx);
    \let ki = bit_at(d, bit_idx);
    (hi == 1 && ki == 0) ?
      EC_FullAdd(dx, dy, dz, spx, spy, spz, coord)
    : ((hi == 0 && ki == 1) ?
         EC_FullSub(dx, dy, dz, spx, spy, spz, coord)
       : ((coord == 0) ? dx : ((coord == 1) ? dy : dz)));

  logic integer EC_Mult_Loop(integer d, integer spx, integer spy, integer spz,
                             integer step, integer coord) =
    (step <= 0) ?
      ((coord == 0) ? 1 : ((coord == 1) ? 1 : 0))
    :
      (\let rx = EC_Mult_Loop(d, spx, spy, spz, step - 1, 0);
       \let ry = EC_Mult_Loop(d, spx, spy, spz, step - 1, 1);
       \let rz = EC_Mult_Loop(d, spx, spy, spz, step - 1, 2);
       EC_Mult_Step(rx, ry, rz, spx, spy, spz, d, 386 - step, coord));

  logic integer EC_Mult(integer d, integer sx, integer sy, integer sz, integer coord) =
    (d == 0 || sz == 0) ?
      ((coord == 0) ? 1 : ((coord == 1) ? 1 : 0))
    : ((d == 1) ?
         ((coord == 0) ? sx : ((coord == 1) ? sy : sz))
       : (\let spx = (sz != 1) ? EC_Affinify_x(sx, sy, sz) : sx;
          \let spy = (sz != 1) ? EC_Affinify_y(sx, sy, sz) : sy;
          EC_Mult_Loop(d, spx, spy, 1, 385, coord)));

  // Routine 2.2.11: Auxiliary F(t) table for Solinas twin multiplication
  logic integer EC_TwinF(integer t) =
    (18 <= t && t < 22) ? 9 :
    ((14 <= t && t < 18) ? 10 :
    ((22 <= t && t < 24) ? 11 :
    ((4 <= t && t < 12) ? 14 : 12)));

  // Routine 2.2.12: Solinas 6-bit sliding state machine and 385-step twin multiplication
  logic integer EC_TwinH(integer c) =
    ((c / 32) != 0) ? (31 - (c % 32)) : (c % 32);

  logic integer EC_TwinU(integer c, integer h_self, integer h_other) =
    (h_self < EC_TwinF(h_other)) ? 0 : (((c / 32) != 0) ? -1 : 1);

  logic integer EC_TwinNextC(integer c, integer u, integer ek) =
    \let b_u = (u != 0) ? 1 : 0;
    \let b_c1 = (c / 16) % 2;
    \let msb = (b_u != b_c1) ? 1 : 0;
    msb * 32 + (c % 16) * 2 + ek;

  logic integer EC_TwinC(integer d0, integer d1, integer step, integer which) =
    (step <= 0) ?
      ((which == 0) ? ((d0 / P384_POW2_380) % 16) : ((d1 / P384_POW2_380) % 16))
    :
      (\let c0 = EC_TwinC(d0, d1, step - 1, 0);
       \let c1 = EC_TwinC(d0, d1, step - 1, 1);
       \let h0 = EC_TwinH(c0);
       \let h1 = EC_TwinH(c1);
       \let u0 = EC_TwinU(c0, h0, h1);
       \let u1 = EC_TwinU(c1, h1, h0);
       \let e0k = (step - 1 < 380) ? bit_at(d0, 380 - step) : 0;
       \let e1k = (step - 1 < 380) ? bit_at(d1, 380 - step) : 0;
       (which == 0) ? EC_TwinNextC(c0, u0, e0k) : EC_TwinNextC(c1, u1, e1k));

  logic integer EC_TwinMult_Step(integer rx, integer ry, integer rz,
                                 integer u0, integer u1,
                                 integer sx, integer sy, integer sz,
                                 integer tx, integer ty, integer tz,
                                 integer sptx, integer spty, integer sptz,
                                 integer smtx, integer smty, integer smtz,
                                 integer coord) =
    \let dx = EC_Double(rx, ry, rz, 0);
    \let dy = EC_Double(rx, ry, rz, 1);
    \let dz = EC_Double(rx, ry, rz, 2);
    (u0 == -1 && u1 == -1) ? EC_FullSub(dx, dy, dz, sptx, spty, sptz, coord) :
    ((u0 == -1 && u1 == 0) ? EC_FullSub(dx, dy, dz, sx, sy, sz, coord) :
    ((u0 == -1 && u1 == 1) ? EC_FullSub(dx, dy, dz, smtx, smty, smtz, coord) :
    ((u0 == 0 && u1 == -1) ? EC_FullSub(dx, dy, dz, tx, ty, tz, coord) :
    ((u0 == 0 && u1 == 1)  ? EC_FullAdd(dx, dy, dz, tx, ty, tz, coord) :
    ((u0 == 1 && u1 == -1) ? EC_FullAdd(dx, dy, dz, smtx, smty, smtz, coord) :
    ((u0 == 1 && u1 == 0)  ? EC_FullAdd(dx, dy, dz, sx, sy, sz, coord) :
    ((u0 == 1 && u1 == 1)  ? EC_FullAdd(dx, dy, dz, sptx, spty, sptz, coord) :
                             ((coord == 0) ? dx : ((coord == 1) ? dy : dz)))))))));

  logic integer EC_TwinMult_Loop(integer d0, integer d1,
                                 integer sx, integer sy, integer sz,
                                 integer tx, integer ty, integer tz,
                                 integer sptx, integer spty, integer sptz,
                                 integer smtx, integer smty, integer smtz,
                                 integer step, integer coord) =
    (step <= 0) ?
      ((coord == 0) ? 1 : ((coord == 1) ? 1 : 0))
    :
      (\let rx = EC_TwinMult_Loop(d0, d1, sx, sy, sz, tx, ty, tz, sptx, spty, sptz, smtx, smty, smtz, step - 1, 0);
       \let ry = EC_TwinMult_Loop(d0, d1, sx, sy, sz, tx, ty, tz, sptx, spty, sptz, smtx, smty, smtz, step - 1, 1);
       \let rz = EC_TwinMult_Loop(d0, d1, sx, sy, sz, tx, ty, tz, sptx, spty, sptz, smtx, smty, smtz, step - 1, 2);
       \let c0 = EC_TwinC(d0, d1, step - 1, 0);
       \let c1 = EC_TwinC(d0, d1, step - 1, 1);
       \let h0 = EC_TwinH(c0);
       \let h1 = EC_TwinH(c1);
       \let u0 = EC_TwinU(c0, h0, h1);
       \let u1 = EC_TwinU(c1, h1, h0);
       EC_TwinMult_Step(rx, ry, rz, u0, u1, sx, sy, sz, tx, ty, tz, sptx, spty, sptz, smtx, smty, smtz, coord));

  logic integer EC_TwinMult(integer d0, integer sx, integer sy, integer sz,
                            integer d1, integer tx, integer ty, integer tz,
                            integer coord) =
    \let sptx = EC_FullAdd(sx, sy, sz, tx, ty, tz, 0);
    \let spty = EC_FullAdd(sx, sy, sz, tx, ty, tz, 1);
    \let sptz = EC_FullAdd(sx, sy, sz, tx, ty, tz, 2);
    \let smtx = EC_FullSub(sx, sy, sz, tx, ty, tz, 0);
    \let smty = EC_FullSub(sx, sy, sz, tx, ty, tz, 1);
    \let smtz = EC_FullSub(sx, sy, sz, tx, ty, tz, 2);
    EC_TwinMult_Loop(d0, d1, sx, sy, sz, tx, ty, tz, sptx, spty, sptz, smtx, smty, smtz, 385, coord);

  // Constant-time complete addition (Renes-Costello-Batina 2016 Algorithm 4, a = -3)
  // Operates in homogeneous projective coordinates (X:Y:Z) with infinity (0:1:0)
  logic integer EC_RCB_Add(integer x1, integer y1, integer z1,
                           integer x2, integer y2, integer z2, integer coord) =
    \let t0_0 = FP_Mul(x1, x2);
    \let t1_0 = FP_Mul(y1, y2);
    \let t2_0 = FP_Mul(z1, z2);
    \let t3_0 = FP_Add(x1, y1);
    \let t4_0 = FP_Add(x2, y2);
    \let t3_1 = FP_Mul(t3_0, t4_0);
    \let t4_1 = FP_Add(t0_0, t1_0);
    \let t3_2 = FP_Sub(t3_1, t4_1);
    \let t4_2 = FP_Add(y1, z1);
    \let x3_0 = FP_Add(y2, z2);
    \let t4_3 = FP_Mul(t4_2, x3_0);
    \let x3_1 = FP_Add(t1_0, t2_0);
    \let t4_4 = FP_Sub(t4_3, x3_1);
    \let x3_2 = FP_Add(x1, z1);
    \let y3_0 = FP_Add(x2, z2);
    \let x3_3 = FP_Mul(x3_2, y3_0);
    \let y3_1 = FP_Add(t0_0, t2_0);
    \let y3_2 = FP_Sub(x3_3, y3_1);
    \let z3_0 = FP_Mul(P384_B_VAL, t2_0);
    \let x3_4 = FP_Sub(y3_2, z3_0);
    \let z3_1 = FP_Add(x3_4, x3_4);
    \let x3_5 = FP_Add(x3_4, z3_1);
    \let z3_2 = FP_Sub(t1_0, x3_5);
    \let x3_6 = FP_Add(t1_0, x3_5);
    \let y3_3 = FP_Mul(P384_B_VAL, y3_2);
    \let t1_1 = FP_Add(t2_0, t2_0);
    \let t2_1 = FP_Add(t1_1, t2_0);
    \let y3_4 = FP_Sub(y3_3, t2_1);
    \let y3_5 = FP_Sub(y3_4, t0_0);
    \let t1_2 = FP_Add(y3_5, y3_5);
    \let y3_6 = FP_Add(t1_2, y3_5);
    \let t1_3 = FP_Add(t0_0, t0_0);
    \let t0_1 = FP_Add(t1_3, t0_0);
    \let t0_2 = FP_Sub(t0_1, t2_1);
    \let t1_4 = FP_Mul(t4_4, y3_6);
    \let t2_2 = FP_Mul(t0_2, y3_6);
    \let y3_7 = FP_Mul(x3_6, z3_2);
    \let y3_8 = FP_Add(y3_7, t2_2);
    \let x3_7 = FP_Mul(t3_2, x3_6);
    \let x3_8 = FP_Sub(x3_7, t1_4);
    \let z3_3 = FP_Mul(t4_4, z3_2);
    \let t1_5 = FP_Mul(t3_2, t0_2);
    \let z3_4 = FP_Add(z3_3, t1_5);
    (coord == 0) ? x3_8 : ((coord == 1) ? y3_8 : z3_4);

  // Convert Jacobian (sx, sy, sz) to homogeneous (X, Y, Z) without inversion
  logic integer EC_JacToHom(integer sx, integer sy, integer sz, integer coord) =
    (sz == 0) ?
      ((coord == 0) ? 0 : ((coord == 1) ? 1 : 0))
    :
      (\let sz2 = FP_Sqr(sz);
       \let sz3 = FP_Mul(sz2, sz);
       (coord == 0) ? FP_Mul(sx, sz) : ((coord == 1) ? sy : sz3));

  // Convert homogeneous (hx, hy, hz) back to Jacobian (x, y, z) without inversion
  logic integer EC_HomToJac(integer hx, integer hy, integer hz, integer coord) =
    (hz == 0) ?
      ((coord == 0) ? 1 : ((coord == 1) ? 1 : 0))
    :
      (\let hz2 = FP_Sqr(hz);
       (coord == 0) ? FP_Mul(hx, hz) : ((coord == 1) ? FP_Mul(hy, hz2) : hz));

  // Fixed 384-step branchless complete-addition double-and-always-add loop
  logic integer EC_MultCT_Step(integer rx, integer ry, integer rz,
                               integer px, integer py, integer pz,
                               integer bit_val, integer coord) =
    \let dx = EC_RCB_Add(rx, ry, rz, rx, ry, rz, 0);
    \let dy = EC_RCB_Add(rx, ry, rz, rx, ry, rz, 1);
    \let dz = EC_RCB_Add(rx, ry, rz, rx, ry, rz, 2);
    \let ax = EC_RCB_Add(dx, dy, dz, px, py, pz, 0);
    \let ay = EC_RCB_Add(dx, dy, dz, px, py, pz, 1);
    \let az = EC_RCB_Add(dx, dy, dz, px, py, pz, 2);
    (bit_val == 0) ?
      ((coord == 0) ? dx : ((coord == 1) ? dy : dz))
    :
      ((coord == 0) ? ax : ((coord == 1) ? ay : az));

  logic integer EC_MultCT_Loop(integer d, integer px, integer py, integer pz,
                               integer step, integer coord) =
    (step <= 0) ?
      ((coord == 0) ? 0 : ((coord == 1) ? 1 : 0))
    :
      (\let rx = EC_MultCT_Loop(d, px, py, pz, step - 1, 0);
       \let ry = EC_MultCT_Loop(d, px, py, pz, step - 1, 1);
       \let rz = EC_MultCT_Loop(d, px, py, pz, step - 1, 2);
       EC_MultCT_Step(rx, ry, rz, px, py, pz, bit_at(d, 384 - step), coord));

  logic integer EC_MultCT(integer d, integer sx, integer sy, integer sz, integer coord) =
    \let px = EC_JacToHom(sx, sy, sz, 0);
    \let py = EC_JacToHom(sx, sy, sz, 1);
    \let pz = EC_JacToHom(sx, sy, sz, 2);
    \let hx = EC_MultCT_Loop(d, px, py, pz, 384, 0);
    \let hy = EC_MultCT_Loop(d, px, py, pz, 384, 1);
    \let hz = EC_MultCT_Loop(d, px, py, pz, 384, 2);
    EC_HomToJac(hx, hy, hz, coord);
*/

/* ---- Layer 2: Elliptic Curve Routines (p384_curve.c) ---- */

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pt_valid(\result);
  ensures fe_val(\result.x) == 1 && fe_val(\result.y) == 1 && fe_val(\result.z) == 0;
*/
p384_point_t p384_point_O(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pt_valid(\result);
  ensures fe_val(\result.x) == P384_GX_VAL && fe_val(\result.y) == P384_GY_VAL && fe_val(\result.z) == 1;
*/
p384_point_t p384_point_G(void);

/*@
  requires aff_valid(S);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pt_valid(\result);
  ensures fe_val(\result.x) == fe_val(S.x);
  ensures fe_val(\result.y) == fe_val(S.y);
  ensures fe_val(\result.z) == 1;
*/
p384_point_t p384_ec_projectify(p384_affine_t S);

/*@
  requires pt_valid(S);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result.ok == (fe_val(S.z) == 0 ? 0 : 1);
  ensures aff_valid(\result.pt);
  ensures fe_val(S.z) != 0 ==>
            fe_val(\result.pt.x) == EC_Affinify_x(fe_val(S.x), fe_val(S.y), fe_val(S.z)) &&
            fe_val(\result.pt.y) == EC_Affinify_y(fe_val(S.x), fe_val(S.y), fe_val(S.z));
*/
p384_affine_opt_t p384_ec_affinify(p384_point_t S);

/*@
  requires aff_valid(S);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result.b[0] == 2 + (fe_val(S.y) % 2);
  ensures comp49_x_val(\result) == fe_val(S.x);
*/
p384_compressed_t p384_ec_compress(p384_affine_t S);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result.ok == (EC_Decompress_ok(S.b[0], comp49_x_val(S)) ? 1 : 0);
  ensures aff_valid(\result.pt);
  ensures \result.ok == 1 ==>
            fe_val(\result.pt.x) == comp49_x_val(S) % P384_MOD &&
            fe_val(\result.pt.y) == EC_Decompress_y(S.b[0], comp49_x_val(S));
*/
p384_affine_opt_t p384_ec_decompress(p384_compressed_t S);

/*@
  requires aff_valid(S);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (EC_IsPointAffine(fe_val(S.x), fe_val(S.y)) ? 1 : 0);
*/
uint32_t p384_ec_is_point_affine(p384_affine_t S);

/*@
  requires pt_valid(S);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pt_valid(\result);
  ensures fe_val(\result.x) == EC_Double(fe_val(S.x), fe_val(S.y), fe_val(S.z), 0);
  ensures fe_val(\result.y) == EC_Double(fe_val(S.x), fe_val(S.y), fe_val(S.z), 1);
  ensures fe_val(\result.z) == EC_Double(fe_val(S.x), fe_val(S.y), fe_val(S.z), 2);
*/
p384_point_t p384_ec_double(p384_point_t S);

/*@
  requires pt_valid(S);
  requires pt_valid(T);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pt_valid(\result);
  ensures fe_val(\result.x) == EC_Add(fe_val(S.x), fe_val(S.y), fe_val(S.z), fe_val(T.x), fe_val(T.y), fe_val(T.z), 0);
  ensures fe_val(\result.y) == EC_Add(fe_val(S.x), fe_val(S.y), fe_val(S.z), fe_val(T.x), fe_val(T.y), fe_val(T.z), 1);
  ensures fe_val(\result.z) == EC_Add(fe_val(S.x), fe_val(S.y), fe_val(S.z), fe_val(T.x), fe_val(T.y), fe_val(T.z), 2);
*/
p384_point_t p384_ec_add(p384_point_t S, p384_point_t T);

/*@
  requires pt_valid(S);
  requires pt_valid(T);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pt_valid(\result);
  ensures fe_val(\result.x) == EC_FullAdd(fe_val(S.x), fe_val(S.y), fe_val(S.z), fe_val(T.x), fe_val(T.y), fe_val(T.z), 0);
  ensures fe_val(\result.y) == EC_FullAdd(fe_val(S.x), fe_val(S.y), fe_val(S.z), fe_val(T.x), fe_val(T.y), fe_val(T.z), 1);
  ensures fe_val(\result.z) == EC_FullAdd(fe_val(S.x), fe_val(S.y), fe_val(S.z), fe_val(T.x), fe_val(T.y), fe_val(T.z), 2);
*/
p384_point_t p384_ec_full_add(p384_point_t S, p384_point_t T);

/*@
  requires pt_valid(S);
  requires pt_valid(T);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pt_valid(\result);
  ensures fe_val(\result.x) == EC_FullSub(fe_val(S.x), fe_val(S.y), fe_val(S.z), fe_val(T.x), fe_val(T.y), fe_val(T.z), 0);
  ensures fe_val(\result.y) == EC_FullSub(fe_val(S.x), fe_val(S.y), fe_val(S.z), fe_val(T.x), fe_val(T.y), fe_val(T.z), 1);
  ensures fe_val(\result.z) == EC_FullSub(fe_val(S.x), fe_val(S.y), fe_val(S.z), fe_val(T.x), fe_val(T.y), fe_val(T.z), 2);
*/
p384_point_t p384_ec_full_sub(p384_point_t S, p384_point_t T);

/*@
  requires fe_valid(d);
  requires pt_valid(S);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pt_valid(\result);
  ensures fe_val(\result.x) == EC_Mult(fe_val(d), fe_val(S.x), fe_val(S.y), fe_val(S.z), 0);
  ensures fe_val(\result.y) == EC_Mult(fe_val(d), fe_val(S.x), fe_val(S.y), fe_val(S.z), 1);
  ensures fe_val(\result.z) == EC_Mult(fe_val(d), fe_val(S.x), fe_val(S.y), fe_val(S.z), 2);
*/
p384_point_t p384_ec_mult(p384_fe_t d, p384_point_t S);

/*@
  requires t < 32;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == EC_TwinF(t);
*/
uint32_t p384_twin_F(uint32_t t);

/*@
  requires fe_valid(d0);
  requires pt_valid(S);
  requires fe_valid(d1);
  requires pt_valid(T);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pt_valid(\result);
  ensures fe_val(\result.x) == EC_TwinMult(fe_val(d0), fe_val(S.x), fe_val(S.y), fe_val(S.z), fe_val(d1), fe_val(T.x), fe_val(T.y), fe_val(T.z), 0);
  ensures fe_val(\result.y) == EC_TwinMult(fe_val(d0), fe_val(S.x), fe_val(S.y), fe_val(S.z), fe_val(d1), fe_val(T.x), fe_val(T.y), fe_val(T.z), 1);
  ensures fe_val(\result.z) == EC_TwinMult(fe_val(d0), fe_val(S.x), fe_val(S.y), fe_val(S.z), fe_val(d1), fe_val(T.x), fe_val(T.y), fe_val(T.z), 2);
*/
p384_point_t p384_ec_twin_mult(p384_fe_t d0, p384_point_t S, p384_fe_t d1, p384_point_t T);

/*@
  requires pt_valid(P);
  requires pt_valid(Q);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pt_valid(\result);
  ensures fe_val(\result.x) == EC_RCB_Add(fe_val(P.x), fe_val(P.y), fe_val(P.z), fe_val(Q.x), fe_val(Q.y), fe_val(Q.z), 0);
  ensures fe_val(\result.y) == EC_RCB_Add(fe_val(P.x), fe_val(P.y), fe_val(P.z), fe_val(Q.x), fe_val(Q.y), fe_val(Q.z), 1);
  ensures fe_val(\result.z) == EC_RCB_Add(fe_val(P.x), fe_val(P.y), fe_val(P.z), fe_val(Q.x), fe_val(Q.y), fe_val(Q.z), 2);
*/
p384_point_t p384_ec_rcb_add(p384_point_t P, p384_point_t Q);

/*@
  requires fe_valid(d);
  requires pt_valid(S);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pt_valid(\result);
  ensures fe_val(\result.x) == EC_MultCT(fe_val(d), fe_val(S.x), fe_val(S.y), fe_val(S.z), 0);
  ensures fe_val(\result.y) == EC_MultCT(fe_val(d), fe_val(S.x), fe_val(S.y), fe_val(S.z), 1);
  ensures fe_val(\result.z) == EC_MultCT(fe_val(d), fe_val(S.x), fe_val(S.y), fe_val(S.z), 2);
*/
p384_point_t p384_ec_mult_ct(p384_fe_t d, p384_point_t S);

#endif
