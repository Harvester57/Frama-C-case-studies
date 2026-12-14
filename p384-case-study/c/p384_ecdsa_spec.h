/* Closed, zero-axiom ACSL specification for NIST P-384 Layer 3 pre-hashed
 * FIPS 186-5 ECDSA interface (Decision 2A).
 *
 * Pinned reference: NationalSecurityAgency/Foundation@main
 *   commit 470fd9bf109e5d6efe4d721bc1da618d67642bc9
 *   algorithms/ECDSA/ECDSA.cry
 *
 * Zero axioms, zero aggregate struct literals in ACSL, zero nested comments.
 */
#ifndef P384_ECDSA_SPEC_H
#define P384_ECDSA_SPEC_H

#include "p384_curve_spec.h"

/*@
  logic integer ECDSA_PublicKey(integer d, integer coord) =
    EC_Mult(d, P384_GX_VAL, P384_GY_VAL, 1, coord);

  logic integer ECDSA_PublicKeyCT(integer d, integer coord) =
    EC_MultCT(d, P384_GX_VAL, P384_GY_VAL, 1, coord);

  // Pre-hashed ECDSA signing (Routines.cry ec_mult path)
  logic integer ECDSA_Sign_Rx(integer k) =
    EC_Mult(k, P384_GX_VAL, P384_GY_VAL, 1, 0);
  logic integer ECDSA_Sign_Ry(integer k) =
    EC_Mult(k, P384_GX_VAL, P384_GY_VAL, 1, 1);
  logic integer ECDSA_Sign_Rz(integer k) =
    EC_Mult(k, P384_GX_VAL, P384_GY_VAL, 1, 2);

  logic integer ECDSA_Sign_r(integer k) =
    (ECDSA_Sign_Rz(k) == 0) ? 0 :
      (EC_Affinify_x(ECDSA_Sign_Rx(k), ECDSA_Sign_Ry(k), ECDSA_Sign_Rz(k)) % N384_MOD);

  logic integer ECDSA_Sign_s(integer digest_val, integer d, integer k) =
    \let e = digest_val % N384_MOD;
    \let k_inv = FN_Inv(k);
    \let r = ECDSA_Sign_r(k);
    FN_Mul(k_inv, FN_Add(e, FN_Mul(r, d)));

  predicate ECDSA_Sign_ok(integer digest_val, integer d, integer k) =
    d != 0 && k != 0 && ECDSA_Sign_Rz(k) != 0 &&
    ECDSA_Sign_r(k) != 0 && ECDSA_Sign_s(digest_val, d, k) != 0;

  // Constant-time complete-addition ECDSA signing (p384_ec_mult_ct path)
  logic integer ECDSA_SignCT_Rx(integer k) =
    EC_MultCT(k, P384_GX_VAL, P384_GY_VAL, 1, 0);
  logic integer ECDSA_SignCT_Ry(integer k) =
    EC_MultCT(k, P384_GX_VAL, P384_GY_VAL, 1, 1);
  logic integer ECDSA_SignCT_Rz(integer k) =
    EC_MultCT(k, P384_GX_VAL, P384_GY_VAL, 1, 2);

  logic integer ECDSA_SignCT_r(integer k) =
    (ECDSA_SignCT_Rz(k) == 0) ? 0 :
      (EC_Affinify_x(ECDSA_SignCT_Rx(k), ECDSA_SignCT_Ry(k), ECDSA_SignCT_Rz(k)) % N384_MOD);

  logic integer ECDSA_SignCT_s(integer digest_val, integer d, integer k) =
    \let e = digest_val % N384_MOD;
    \let k_inv = FN_Inv(k);
    \let r = ECDSA_SignCT_r(k);
    FN_Mul(k_inv, FN_Add(e, FN_Mul(r, d)));

  predicate ECDSA_SignCT_ok(integer digest_val, integer d, integer k) =
    d != 0 && k != 0 && ECDSA_SignCT_Rz(k) != 0 &&
    ECDSA_SignCT_r(k) != 0 && ECDSA_SignCT_s(digest_val, d, k) != 0;

  // Pre-hashed ECDSA verification (FIPS 186-5 Section 6.4.2 + ECDSA.cry verify)
  predicate ECDSA_Verify(integer digest_val, integer r, integer s,
                         integer qx, integer qy, integer qz) =
    0 < r < N384_MOD && 0 < s < N384_MOD &&
    (\let e = digest_val % N384_MOD;
     \let s_inv = FN_Inv(s);
     \let u = FN_Mul(e, s_inv);
     \let v = FN_Mul(r, s_inv);
     \let r1x = EC_TwinMult(u, P384_GX_VAL, P384_GY_VAL, 1, v, qx, qy, qz, 0);
     \let r1y = EC_TwinMult(u, P384_GX_VAL, P384_GY_VAL, 1, v, qx, qy, qz, 1);
     \let r1z = EC_TwinMult(u, P384_GX_VAL, P384_GY_VAL, 1, v, qx, qy, qz, 2);
     r1z != 0 && (EC_Affinify_x(r1x, r1y, r1z) % N384_MOD) == r);
*/

/* ---- Layer 3: Pre-hashed FIPS 186-5 ECDSA API (p384_ecdsa.c) ---- */

/*@
  requires sc_valid(d);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pt_valid(\result);
  ensures fe_val(\result.x) == ECDSA_PublicKey(sc_val(d), 0);
  ensures fe_val(\result.y) == ECDSA_PublicKey(sc_val(d), 1);
  ensures fe_val(\result.z) == ECDSA_PublicKey(sc_val(d), 2);
*/
p384_point_t p384_private_to_public(p384_sc_t d);

/*@
  requires sc_valid(d);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pt_valid(\result);
  ensures fe_val(\result.x) == ECDSA_PublicKeyCT(sc_val(d), 0);
  ensures fe_val(\result.y) == ECDSA_PublicKeyCT(sc_val(d), 1);
  ensures fe_val(\result.z) == ECDSA_PublicKeyCT(sc_val(d), 2);
*/
p384_point_t p384_private_to_public_ct(p384_sc_t d);

/*@
  requires sc_valid(d);
  requires sc_valid(k);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result.sig.r);
  ensures sc_valid(\result.sig.s);
  ensures \result.ok == (ECDSA_Sign_ok(bytes48_val(digest), sc_val(d), sc_val(k)) ? 1 : 0);
  ensures \result.ok == 1 ==>
            sc_val(\result.sig.r) == ECDSA_Sign_r(sc_val(k)) &&
            sc_val(\result.sig.s) == ECDSA_Sign_s(bytes48_val(digest), sc_val(d), sc_val(k));
*/
p384_sig_opt_t p384_ecdsa_sign_digest(p384_bytes48_t digest, p384_sc_t d, p384_sc_t k);

/*@
  requires sc_valid(d);
  requires sc_valid(k);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result.sig.r);
  ensures sc_valid(\result.sig.s);
  ensures \result.ok == (ECDSA_SignCT_ok(bytes48_val(digest), sc_val(d), sc_val(k)) ? 1 : 0);
  ensures \result.ok == 1 ==>
            sc_val(\result.sig.r) == ECDSA_SignCT_r(sc_val(k)) &&
            sc_val(\result.sig.s) == ECDSA_SignCT_s(bytes48_val(digest), sc_val(d), sc_val(k));
*/
p384_sig_opt_t p384_ecdsa_sign_digest_ct(p384_bytes48_t digest, p384_sc_t d, p384_sc_t k);

/*@
  requires pt_valid(Q);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (ECDSA_Verify(bytes48_val(digest), sc_val(sig.r), sc_val(sig.s), fe_val(Q.x), fe_val(Q.y), fe_val(Q.z)) ? 1 : 0);
*/
uint32_t p384_ecdsa_verify_digest(p384_bytes48_t digest, p384_sig_t sig, p384_point_t Q);

#endif
