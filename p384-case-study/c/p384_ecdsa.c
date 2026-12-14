/* NIST P-384 (secp384r1) Layer 3 pre-hashed FIPS 186-5 ECDSA routines.
 *
 * Pinned reference: NationalSecurityAgency/Foundation@main
 *   commit 470fd9bf109e5d6efe4d721bc1da618d67642bc9
 *   algorithms/ECDSA/ECDSA.cry
 *
 * Pure ISO C99 by-value structs, assigns \nothing: all field, scalar, and
 * curve operations delegate exclusively to Layers 1 and 2.
 */
#include "p384_ecdsa_spec.h"

/* ---- Zero-axiom loop-free ghost helper (erased by C compiler) ---- */

/*@ ghost

/@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures 0 <= sc_val(a);
@/
static void lemma_sc_val_nonneg(p384_sc_t a) {
  /@ assert pow2_32(0) >= 0; @/
  /@ assert pow2_32(1) >= 0; @/
  /@ assert pow2_32(2) >= 0; @/
  /@ assert pow2_32(3) >= 0; @/
  /@ assert pow2_32(4) >= 0; @/
  /@ assert pow2_32(5) >= 0; @/
  /@ assert pow2_32(6) >= 0; @/
  /@ assert pow2_32(7) >= 0; @/
  /@ assert pow2_32(8) >= 0; @/
  /@ assert pow2_32(9) >= 0; @/
  /@ assert pow2_32(10) >= 0; @/
  /@ assert pow2_32(11) >= 0; @/
  /@ assert sc_val_prefix(a, 0) >= 0; @/
  /@ assert sc_val_prefix(a, 1) >= 0; @/
  /@ assert sc_val_prefix(a, 2) >= 0; @/
  /@ assert sc_val_prefix(a, 3) >= 0; @/
  /@ assert sc_val_prefix(a, 4) >= 0; @/
  /@ assert sc_val_prefix(a, 5) >= 0; @/
  /@ assert sc_val_prefix(a, 6) >= 0; @/
  /@ assert sc_val_prefix(a, 7) >= 0; @/
  /@ assert sc_val_prefix(a, 8) >= 0; @/
  /@ assert sc_val_prefix(a, 9) >= 0; @/
  /@ assert sc_val_prefix(a, 10) >= 0; @/
  /@ assert sc_val_prefix(a, 11) >= 0; @/
  /@ assert sc_val_prefix(a, 12) >= 0; @/
}

*/

/* ---- Public key derivation (FIPS 186-5 Section A.2.1) ---- */

p384_point_t p384_private_to_public(p384_sc_t d) {
  p384_fe_t d_fe = p384_sc_to_fe(d);
  p384_point_t G = p384_point_G();
  return p384_ec_mult(d_fe, G);
}

p384_point_t p384_private_to_public_ct(p384_sc_t d) {
  p384_fe_t d_fe = p384_sc_to_fe(d);
  p384_point_t G = p384_point_G();
  return p384_ec_mult_ct(d_fe, G);
}

/* ---- Pre-hashed ECDSA signature generation (FIPS 186-5 Section 6.4.1) ---- */

p384_sig_opt_t p384_ecdsa_sign_digest(p384_bytes48_t digest, p384_sc_t d,
                                      p384_sc_t k) {
  p384_sig_opt_t out;
  out.ok = 0U;
  out.sig.r = p384_sc_zero();
  out.sig.s = p384_sc_zero();

  if (p384_sc_is_zero(d) != 0U || p384_sc_is_zero(k) != 0U) {
    return out;
  }

  p384_fe_t k_fe = p384_sc_to_fe(k);
  p384_point_t G = p384_point_G();
  p384_point_t R = p384_ec_mult(k_fe, G);
  /*@ assert fe_val(R.x) == ECDSA_Sign_Rx(sc_val(k)); */
  /*@ assert fe_val(R.y) == ECDSA_Sign_Ry(sc_val(k)); */
  /*@ assert fe_val(R.z) == ECDSA_Sign_Rz(sc_val(k)); */
  p384_affine_opt_t R_aff = p384_ec_affinify(R);
  if (R_aff.ok == 0U) {
    /*@ assert !ECDSA_Sign_ok(bytes48_val(digest), sc_val(d), sc_val(k)); */
    return out;
  }

  p384_sc_t r = p384_sc_from_fe_mod_n(R_aff.pt.x);
  /*@ assert sc_val(r) == ECDSA_Sign_r(sc_val(k)); */
  if (p384_sc_is_zero(r) != 0U) {
    /*@ assert !ECDSA_Sign_ok(bytes48_val(digest), sc_val(d), sc_val(k)); */
    return out;
  }

  p384_sc_t e = p384_sc_from_bytes_mod_n(digest);
  p384_sc_t k_inv = p384_sc_inv(k);
  p384_sc_t rd = p384_sc_mul(r, d);
  p384_sc_t e_plus_rd = p384_sc_add(e, rd);
  p384_sc_t s = p384_sc_mul(k_inv, e_plus_rd);
  /*@ assert sc_val(s) == ECDSA_Sign_s(bytes48_val(digest), sc_val(d), sc_val(k)); */
  if (p384_sc_is_zero(s) != 0U) {
    /*@ assert !ECDSA_Sign_ok(bytes48_val(digest), sc_val(d), sc_val(k)); */
    return out;
  }
  /*@ assert ECDSA_Sign_ok(bytes48_val(digest), sc_val(d), sc_val(k)); */

  out.ok = 1U;
  out.sig.r = r;
  out.sig.s = s;
  return out;
}

p384_sig_opt_t p384_ecdsa_sign_digest_ct(p384_bytes48_t digest, p384_sc_t d,
                                         p384_sc_t k) {
  p384_sig_opt_t out;
  out.ok = 0U;
  out.sig.r = p384_sc_zero();
  out.sig.s = p384_sc_zero();

  if (p384_sc_is_zero(d) != 0U || p384_sc_is_zero(k) != 0U) {
    return out;
  }

  p384_fe_t k_fe = p384_sc_to_fe(k);
  p384_point_t G = p384_point_G();
  p384_point_t R = p384_ec_mult_ct(k_fe, G);
  /*@ assert fe_val(R.x) == ECDSA_SignCT_Rx(sc_val(k)); */
  /*@ assert fe_val(R.y) == ECDSA_SignCT_Ry(sc_val(k)); */
  /*@ assert fe_val(R.z) == ECDSA_SignCT_Rz(sc_val(k)); */
  p384_affine_opt_t R_aff = p384_ec_affinify(R);
  if (R_aff.ok == 0U) {
    /*@ assert !ECDSA_SignCT_ok(bytes48_val(digest), sc_val(d), sc_val(k)); */
    return out;
  }

  p384_sc_t r = p384_sc_from_fe_mod_n(R_aff.pt.x);
  /*@ assert sc_val(r) == ECDSA_SignCT_r(sc_val(k)); */
  if (p384_sc_is_zero(r) != 0U) {
    /*@ assert !ECDSA_SignCT_ok(bytes48_val(digest), sc_val(d), sc_val(k)); */
    return out;
  }

  p384_sc_t e = p384_sc_from_bytes_mod_n(digest);
  p384_sc_t k_inv = p384_sc_inv(k);
  p384_sc_t rd = p384_sc_mul(r, d);
  p384_sc_t e_plus_rd = p384_sc_add(e, rd);
  p384_sc_t s = p384_sc_mul(k_inv, e_plus_rd);
  /*@ assert sc_val(s) == ECDSA_SignCT_s(bytes48_val(digest), sc_val(d), sc_val(k)); */
  if (p384_sc_is_zero(s) != 0U) {
    /*@ assert !ECDSA_SignCT_ok(bytes48_val(digest), sc_val(d), sc_val(k)); */
    return out;
  }
  /*@ assert ECDSA_SignCT_ok(bytes48_val(digest), sc_val(d), sc_val(k)); */

  out.ok = 1U;
  out.sig.r = r;
  out.sig.s = s;
  return out;
}

/* ---- Pre-hashed ECDSA signature verification (FIPS 186-5 Section 6.4.2) ---- */

uint32_t p384_ecdsa_verify_digest(p384_bytes48_t digest, p384_sig_t sig,
                                  p384_point_t Q) {
  /*@ ghost lemma_sc_val_nonneg(sig.r); */
  /*@ ghost lemma_sc_val_nonneg(sig.s); */
  if (p384_sc_is_canonical(sig.r) == 0U || p384_sc_is_canonical(sig.s) == 0U) {
    return 0U;
  }
  if (p384_sc_is_zero(sig.r) != 0U || p384_sc_is_zero(sig.s) != 0U) {
    return 0U;
  }

  p384_sc_t e = p384_sc_from_bytes_mod_n(digest);
  p384_sc_t s_inv = p384_sc_inv(sig.s);
  p384_sc_t u = p384_sc_mul(e, s_inv);
  p384_sc_t v = p384_sc_mul(sig.r, s_inv);

  p384_fe_t u_fe = p384_sc_to_fe(u);
  p384_fe_t v_fe = p384_sc_to_fe(v);
  p384_point_t G = p384_point_G();
  p384_point_t R1 = p384_ec_twin_mult(u_fe, G, v_fe, Q);

  p384_affine_opt_t R1_aff = p384_ec_affinify(R1);
  if (R1_aff.ok == 0U) {
    return 0U;
  }

  p384_sc_t r1 = p384_sc_from_fe_mod_n(R1_aff.pt.x);
  return p384_sc_eq(r1, sig.r);
}
