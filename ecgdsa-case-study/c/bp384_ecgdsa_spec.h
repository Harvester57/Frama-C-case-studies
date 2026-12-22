/* Closed, zero-axiom ACSL specification for BSI TR-03111 v2.10 Layer 3
 * ECGDSA over RFC 5639 brainpoolP384r1 (Sections 4.1.3, 4.2.2, 5.2.1.2).
 *
 * Key differences from FIPS 186-5 ECDSA:
 *   - Public key: P'_A = [d_A^(-1) mod n] G
 *   - Sign (zero modular inversion): Q = [k] G, r = x_Q mod n,
 *     s = ((k * r) - e) * d_A mod n
 *   - Verify: r_inv = r^(-1) mod n, u1 = r_inv * e mod n,
 *     u2 = r_inv * s mod n, Q = [u1] G + [u2] P'_A, accept iff x_Q mod n == r
 *
 * Zero axioms, zero aggregate struct literals in ACSL, zero nested comments.
 */
#ifndef BP384_ECGDSA_SPEC_H
#define BP384_ECGDSA_SPEC_H

#include "bp384_curve_spec.h"

/*@
  // BSI TR-03111 Section 4.1.3 public key derivation: P'_A = [d^-1 mod n] G
  logic integer ECGDSA_PublicKey(integer d, integer coord) =
    (0 < d < N384_MOD) ?
      EC_Mult(FN_Inv(d), BP384_GX_VAL, BP384_GY_VAL, 1, coord)
    :
      ((coord == 0) ? 1 : ((coord == 1) ? 1 : 0));

  logic integer ECGDSA_PublicKeyCT(integer d, integer coord) =
    (0 < d < N384_MOD) ?
      EC_MultCT(FN_Inv(d), BP384_GX_VAL, BP384_GY_VAL, 1, coord)
    :
      ((coord == 0) ? 1 : ((coord == 1) ? 1 : 0));

  // BSI TR-03111 Section 4.2.2 ECGDSA signing (standard 3k-NAF path, zero inversion)
  logic integer ECGDSA_Sign_Qx(integer k) =
    EC_Mult(k, BP384_GX_VAL, BP384_GY_VAL, 1, 0);
  logic integer ECGDSA_Sign_Qy(integer k) =
    EC_Mult(k, BP384_GX_VAL, BP384_GY_VAL, 1, 1);
  logic integer ECGDSA_Sign_Qz(integer k) =
    EC_Mult(k, BP384_GX_VAL, BP384_GY_VAL, 1, 2);

  logic integer ECGDSA_Sign_r(integer k) =
    (ECGDSA_Sign_Qz(k) == 0) ? 0 :
      (EC_Affinify_x(ECGDSA_Sign_Qx(k), ECGDSA_Sign_Qy(k), ECGDSA_Sign_Qz(k)) % N384_MOD);

  logic integer ECGDSA_Sign_s(integer digest_val, integer d, integer k) =
    \let e = digest_val % N384_MOD;
    \let r = ECGDSA_Sign_r(k);
    FN_Mul(FN_Sub(FN_Mul(k, r), e), d);

  predicate ECGDSA_Sign_ok(integer digest_val, integer d, integer k) =
    0 < d < N384_MOD && 0 < k < N384_MOD &&
    ECGDSA_Sign_Qz(k) != 0 &&
    ECGDSA_Sign_r(k) != 0 &&
    ECGDSA_Sign_s(digest_val, d, k) != 0;

  // Constant-time complete-addition ECGDSA signing (bp384_ec_mult_ct path)
  logic integer ECGDSA_SignCT_Qx(integer k) =
    EC_MultCT(k, BP384_GX_VAL, BP384_GY_VAL, 1, 0);
  logic integer ECGDSA_SignCT_Qy(integer k) =
    EC_MultCT(k, BP384_GX_VAL, BP384_GY_VAL, 1, 1);
  logic integer ECGDSA_SignCT_Qz(integer k) =
    EC_MultCT(k, BP384_GX_VAL, BP384_GY_VAL, 1, 2);

  logic integer ECGDSA_SignCT_r(integer k) =
    (ECGDSA_SignCT_Qz(k) == 0) ? 0 :
      (EC_Affinify_x(ECGDSA_SignCT_Qx(k), ECGDSA_SignCT_Qy(k), ECGDSA_SignCT_Qz(k)) % N384_MOD);

  logic integer ECGDSA_SignCT_s(integer digest_val, integer d, integer k) =
    \let e = digest_val % N384_MOD;
    \let r = ECGDSA_SignCT_r(k);
    FN_Mul(FN_Sub(FN_Mul(k, r), e), d);

  predicate ECGDSA_SignCT_ok(integer digest_val, integer d, integer k) =
    0 < d < N384_MOD && 0 < k < N384_MOD &&
    ECGDSA_SignCT_Qz(k) != 0 &&
    ECGDSA_SignCT_r(k) != 0 &&
    ECGDSA_SignCT_s(digest_val, d, k) != 0;

  // BSI TR-03111 Section 4.2.2 ECGDSA verification
  predicate ECGDSA_Verify(integer digest_val, integer r, integer s,
                          integer px, integer py, integer pz) =
    0 < r < N384_MOD && 0 < s < N384_MOD &&
    pz != 0 &&
    EC_IsPointAffine(EC_Affinify_x(px, py, pz), EC_Affinify_y(px, py, pz)) &&
    (\let e = digest_val % N384_MOD;
     \let r_inv = FN_Inv(r);
     \let u1 = FN_Mul(r_inv, e);
     \let u2 = FN_Mul(r_inv, s);
     \let qx = EC_TwinMult(u1, BP384_GX_VAL, BP384_GY_VAL, 1, u2, px, py, pz, 0);
     \let qy = EC_TwinMult(u1, BP384_GX_VAL, BP384_GY_VAL, 1, u2, px, py, pz, 1);
     \let qz = EC_TwinMult(u1, BP384_GX_VAL, BP384_GY_VAL, 1, u2, px, py, pz, 2);
     qz != 0 && (EC_Affinify_x(qx, qy, qz) % N384_MOD) == r);

  // BSI TR-03111 Section 5.2.1.2 96-byte plain signature format (R || S)
  logic integer plain96_r_val_prefix(bp384_plain_sig_t p, integer k) =
    (k <= 0) ? 0 : plain96_r_val_prefix(p, k - 1) * 256 + p.b[k - 1];

  logic integer plain96_r_val(bp384_plain_sig_t p) = plain96_r_val_prefix(p, 48);

  logic integer plain96_s_val_prefix(bp384_plain_sig_t p, integer k) =
    (k <= 0) ? 0 : plain96_s_val_prefix(p, k - 1) * 256 + p.b[48 + k - 1];

  logic integer plain96_s_val(bp384_plain_sig_t p) = plain96_s_val_prefix(p, 48);

  predicate ECGDSA_SigFromPlain_ok(integer r_raw, integer s_raw) =
    0 < r_raw < N384_MOD && 0 < s_raw < N384_MOD;
*/

/* ---- Layer 3: Pre-hashed BSI TR-03111 v2.10 ECGDSA API (bp384_ecgdsa.c) ---- */

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pt_valid(\result);
  ensures fe_val(\result.x) == ECGDSA_PublicKey(sc_val(d), 0);
  ensures fe_val(\result.y) == ECGDSA_PublicKey(sc_val(d), 1);
  ensures fe_val(\result.z) == ECGDSA_PublicKey(sc_val(d), 2);
*/
bp384_point_t bp384_ecgdsa_public_key(bp384_sc_t d);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pt_valid(\result);
  ensures fe_val(\result.x) == ECGDSA_PublicKeyCT(sc_val(d), 0);
  ensures fe_val(\result.y) == ECGDSA_PublicKeyCT(sc_val(d), 1);
  ensures fe_val(\result.z) == ECGDSA_PublicKeyCT(sc_val(d), 2);
*/
bp384_point_t bp384_ecgdsa_public_key_ct(bp384_sc_t d);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result.sig.r);
  ensures sc_valid(\result.sig.s);
  ensures \result.ok == (ECGDSA_Sign_ok(bytes48_val(digest), sc_val(d), sc_val(k)) ? 1 : 0);
  ensures \result.ok == 1 ==>
            sc_val(\result.sig.r) == ECGDSA_Sign_r(sc_val(k)) &&
            sc_val(\result.sig.s) == ECGDSA_Sign_s(bytes48_val(digest), sc_val(d), sc_val(k));
*/
bp384_sig_opt_t bp384_ecgdsa_sign(bp384_bytes48_t digest, bp384_sc_t d, bp384_sc_t k);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result.sig.r);
  ensures sc_valid(\result.sig.s);
  ensures \result.ok == (ECGDSA_SignCT_ok(bytes48_val(digest), sc_val(d), sc_val(k)) ? 1 : 0);
  ensures \result.ok == 1 ==>
            sc_val(\result.sig.r) == ECGDSA_SignCT_r(sc_val(k)) &&
            sc_val(\result.sig.s) == ECGDSA_SignCT_s(bytes48_val(digest), sc_val(d), sc_val(k));
*/
bp384_sig_opt_t bp384_ecgdsa_sign_ct(bp384_bytes48_t digest, bp384_sc_t d, bp384_sc_t k);

/*@
  requires pt_valid(pub);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (ECGDSA_Verify(bytes48_val(digest), sc_val(sig.r), sc_val(sig.s), fe_val(pub.x), fe_val(pub.y), fe_val(pub.z)) ? 1 : 0);
*/
uint32_t bp384_ecgdsa_verify(bp384_bytes48_t digest, bp384_sig_t sig, bp384_point_t pub);

/*@
  requires sc_valid(sig.r);
  requires sc_valid(sig.s);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures plain96_r_val(\result) == sc_val(sig.r);
  ensures plain96_s_val(\result) == sc_val(sig.s);
*/
bp384_plain_sig_t bp384_ecgdsa_sig_to_plain(bp384_sig_t sig);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result.sig.r);
  ensures sc_valid(\result.sig.s);
  ensures \result.ok == (ECGDSA_SigFromPlain_ok(plain96_r_val(plain), plain96_s_val(plain)) ? 1 : 0);
  ensures \result.ok == 1 ==>
            sc_val(\result.sig.r) == plain96_r_val(plain) &&
            sc_val(\result.sig.s) == plain96_s_val(plain);
*/
bp384_sig_opt_t bp384_ecgdsa_sig_from_plain(bp384_plain_sig_t plain);

#endif
