/* BSI TR-03111 v2.10 Layer 3 pre-hashed ECGDSA routines over RFC 5639
 * brainpoolP384r1 (Sections 4.1.3, 4.2.2, 5.2.1.2).
 *
 * Pure ISO C99 by-value structs, assigns \nothing: all field, scalar, and
 * curve operations delegate exclusively to Layers 1 and 2.
 */
#include "bp384_ecgdsa_spec.h"

/* ---- Public key derivation (BSI TR-03111 Section 4.1.3): P'_A = [d^-1] G ---- */

bp384_point_t bp384_ecgdsa_public_key(bp384_sc_t d) {
  if (bp384_sc_is_canonical(d) == 0U) {
    return bp384_point_O();
  }
  if (bp384_sc_is_zero(d) != 0U) {
    return bp384_point_O();
  }
  bp384_sc_t d_inv = bp384_sc_inv(d);
  bp384_fe_t d_inv_fe = bp384_sc_to_fe(d_inv);
  bp384_point_t G = bp384_point_G();
  return bp384_ec_mult(d_inv_fe, G);
}

bp384_point_t bp384_ecgdsa_public_key_ct(bp384_sc_t d) {
  if (bp384_sc_is_canonical(d) == 0U) {
    return bp384_point_O();
  }
  if (bp384_sc_is_zero(d) != 0U) {
    return bp384_point_O();
  }
  bp384_sc_t d_inv = bp384_sc_inv(d);
  bp384_fe_t d_inv_fe = bp384_sc_to_fe(d_inv);
  bp384_point_t G = bp384_point_G();
  return bp384_ec_mult_ct(d_inv_fe, G);
}

/* ---- Pre-hashed ECGDSA signing (BSI TR-03111 Section 4.2.2, zero inversion) ---- */

bp384_sig_opt_t bp384_ecgdsa_sign(bp384_bytes48_t digest, bp384_sc_t d,
                                  bp384_sc_t k) {
  bp384_sig_opt_t out;
  out.ok = 0U;
  out.sig.r = bp384_sc_zero();
  out.sig.s = bp384_sc_zero();

  if (bp384_sc_is_canonical(d) == 0U) {
    return out;
  }
  if (bp384_sc_is_canonical(k) == 0U) {
    return out;
  }
  if (bp384_sc_is_zero(d) != 0U) {
    return out;
  }
  if (bp384_sc_is_zero(k) != 0U) {
    return out;
  }

  bp384_fe_t k_fe = bp384_sc_to_fe(k);
  bp384_point_t G = bp384_point_G();
  bp384_point_t Q = bp384_ec_mult(k_fe, G);
  /*@ assert fe_val(Q.x) == ECGDSA_Sign_Qx(sc_val(k)); */
  /*@ assert fe_val(Q.y) == ECGDSA_Sign_Qy(sc_val(k)); */
  /*@ assert fe_val(Q.z) == ECGDSA_Sign_Qz(sc_val(k)); */
  bp384_affine_opt_t Q_aff = bp384_ec_affinify(Q);
  if (Q_aff.ok == 0U) {
    /*@ assert !ECGDSA_Sign_ok(bytes48_val(digest), sc_val(d), sc_val(k)); */
    return out;
  }

  bp384_sc_t r = bp384_sc_from_fe_mod_n(Q_aff.pt.x);
  /*@ assert sc_val(r) == ECGDSA_Sign_r(sc_val(k)); */
  if (bp384_sc_is_zero(r) != 0U) {
    /*@ assert !ECGDSA_Sign_ok(bytes48_val(digest), sc_val(d), sc_val(k)); */
    return out;
  }

  bp384_sc_t e = bp384_sc_from_bytes_mod_n(digest);
  bp384_sc_t kr = bp384_sc_mul(k, r);
  bp384_sc_t kr_minus_e = bp384_sc_sub(kr, e);
  bp384_sc_t s = bp384_sc_mul(kr_minus_e, d);
  /*@ assert sc_val(s) == ECGDSA_Sign_s(bytes48_val(digest), sc_val(d), sc_val(k)); */
  if (bp384_sc_is_zero(s) != 0U) {
    /*@ assert !ECGDSA_Sign_ok(bytes48_val(digest), sc_val(d), sc_val(k)); */
    return out;
  }
  /*@ assert ECGDSA_Sign_ok(bytes48_val(digest), sc_val(d), sc_val(k)); */

  out.ok = 1U;
  out.sig.r = r;
  out.sig.s = s;
  return out;
}

bp384_sig_opt_t bp384_ecgdsa_sign_ct(bp384_bytes48_t digest, bp384_sc_t d,
                                     bp384_sc_t k) {
  bp384_sig_opt_t out;
  out.ok = 0U;
  out.sig.r = bp384_sc_zero();
  out.sig.s = bp384_sc_zero();

  if (bp384_sc_is_canonical(d) == 0U) {
    return out;
  }
  if (bp384_sc_is_canonical(k) == 0U) {
    return out;
  }
  if (bp384_sc_is_zero(d) != 0U) {
    return out;
  }
  if (bp384_sc_is_zero(k) != 0U) {
    return out;
  }

  bp384_fe_t k_fe = bp384_sc_to_fe(k);
  bp384_point_t G = bp384_point_G();
  bp384_point_t Q = bp384_ec_mult_ct(k_fe, G);
  /*@ assert fe_val(Q.x) == ECGDSA_SignCT_Qx(sc_val(k)); */
  /*@ assert fe_val(Q.y) == ECGDSA_SignCT_Qy(sc_val(k)); */
  /*@ assert fe_val(Q.z) == ECGDSA_SignCT_Qz(sc_val(k)); */
  bp384_affine_opt_t Q_aff = bp384_ec_affinify(Q);
  if (Q_aff.ok == 0U) {
    /*@ assert !ECGDSA_SignCT_ok(bytes48_val(digest), sc_val(d), sc_val(k)); */
    return out;
  }

  bp384_sc_t r = bp384_sc_from_fe_mod_n(Q_aff.pt.x);
  /*@ assert sc_val(r) == ECGDSA_SignCT_r(sc_val(k)); */
  if (bp384_sc_is_zero(r) != 0U) {
    /*@ assert !ECGDSA_SignCT_ok(bytes48_val(digest), sc_val(d), sc_val(k)); */
    return out;
  }

  bp384_sc_t e = bp384_sc_from_bytes_mod_n(digest);
  bp384_sc_t kr = bp384_sc_mul(k, r);
  bp384_sc_t kr_minus_e = bp384_sc_sub(kr, e);
  bp384_sc_t s = bp384_sc_mul(kr_minus_e, d);
  /*@ assert sc_val(s) == ECGDSA_SignCT_s(bytes48_val(digest), sc_val(d), sc_val(k)); */
  if (bp384_sc_is_zero(s) != 0U) {
    /*@ assert !ECGDSA_SignCT_ok(bytes48_val(digest), sc_val(d), sc_val(k)); */
    return out;
  }
  /*@ assert ECGDSA_SignCT_ok(bytes48_val(digest), sc_val(d), sc_val(k)); */

  out.ok = 1U;
  out.sig.r = r;
  out.sig.s = s;
  return out;
}

/* ---- Pre-hashed ECGDSA verification (BSI TR-03111 Section 4.2.2) ---- */

uint32_t bp384_ecgdsa_verify(bp384_bytes48_t digest, bp384_sig_t sig,
                             bp384_point_t pub) {
  if (bp384_sc_is_canonical(sig.r) == 0U) {
    return 0U;
  }
  if (bp384_sc_is_canonical(sig.s) == 0U) {
    return 0U;
  }
  if (bp384_sc_is_zero(sig.r) != 0U) {
    return 0U;
  }
  if (bp384_sc_is_zero(sig.s) != 0U) {
    return 0U;
  }

  bp384_affine_opt_t pub_aff = bp384_ec_affinify(pub);
  if (pub_aff.ok == 0U) {
    return 0U;
  }
  if (bp384_ec_is_point_affine(pub_aff.pt) == 0U) {
    return 0U;
  }

  bp384_sc_t e = bp384_sc_from_bytes_mod_n(digest);
  bp384_sc_t r_inv = bp384_sc_inv(sig.r);
  bp384_sc_t u1 = bp384_sc_mul(r_inv, e);
  bp384_sc_t u2 = bp384_sc_mul(r_inv, sig.s);

  bp384_fe_t u1_fe = bp384_sc_to_fe(u1);
  bp384_fe_t u2_fe = bp384_sc_to_fe(u2);
  bp384_point_t G = bp384_point_G();
  bp384_point_t Q = bp384_ec_twin_mult(u1_fe, G, u2_fe, pub);

  bp384_affine_opt_t Q_aff = bp384_ec_affinify(Q);
  if (Q_aff.ok == 0U) {
    return 0U;
  }

  bp384_sc_t r1 = bp384_sc_from_fe_mod_n(Q_aff.pt.x);
  return bp384_sc_eq(r1, sig.r);
}

/* ---- 96-byte plain signature codec (BSI TR-03111 Section 5.2.1.2) ---- */

bp384_plain_sig_t bp384_ecgdsa_sig_to_plain(bp384_sig_t sig) {
  bp384_plain_sig_t out;
  bp384_bytes48_t rb = bp384_sc_to_bytes(sig.r);
  bp384_bytes48_t sb = bp384_sc_to_bytes(sig.s);
  /*@
    loop invariant 0 <= i <= 48;
    loop invariant \forall integer j; 0 <= j < i ==> out.b[j] == rb.b[j];
    loop assigns i, out.b[0 .. 47];
    loop variant 48 - i;
  */
  for (uint32_t i = 0U; i < 48U; i++) {
    out.b[i] = rb.b[i];
  }
  /*@
    loop invariant 0 <= i <= 48;
    loop invariant \forall integer j; 0 <= j < 48 ==> out.b[j] == rb.b[j];
    loop invariant \forall integer j; 0 <= j < i ==> out.b[48 + j] == sb.b[j];
    loop assigns i, out.b[48 .. 95];
    loop variant 48 - i;
  */
  for (uint32_t i = 0U; i < 48U; i++) {
    out.b[48U + i] = sb.b[i];
  }
  /*@ ghost
    /@
      loop invariant 0 <= k <= 48;
      loop invariant plain96_r_val_prefix(out, k) == bytes48_val_prefix(rb, k);
      loop assigns k;
      loop variant 48 - k;
    @/
    for (int k = 0; k < 48; k++) {
      /@ assert out.b[k] == rb.b[k]; @/
    }
    /@
      loop invariant 0 <= k <= 48;
      loop invariant plain96_s_val_prefix(out, k) == bytes48_val_prefix(sb, k);
      loop assigns k;
      loop variant 48 - k;
    @/
    for (int k = 0; k < 48; k++) {
      /@ assert out.b[48 + k] == sb.b[k]; @/
    }
  */
  return out;
}

bp384_sig_opt_t bp384_ecgdsa_sig_from_plain(bp384_plain_sig_t plain) {
  bp384_sig_opt_t out;
  out.ok = 0U;
  out.sig.r = bp384_sc_zero();
  out.sig.s = bp384_sc_zero();

  bp384_bytes48_t rb;
  bp384_bytes48_t sb;
  /*@
    loop invariant 0 <= i <= 48;
    loop invariant \forall integer j; 0 <= j < i ==> rb.b[j] == plain.b[j];
    loop assigns i, rb.b[0 .. 47];
    loop variant 48 - i;
  */
  for (uint32_t i = 0U; i < 48U; i++) {
    rb.b[i] = plain.b[i];
  }
  /*@
    loop invariant 0 <= i <= 48;
    loop invariant \forall integer j; 0 <= j < i ==> sb.b[j] == plain.b[48 + j];
    loop assigns i, sb.b[0 .. 47];
    loop variant 48 - i;
  */
  for (uint32_t i = 0U; i < 48U; i++) {
    sb.b[i] = plain.b[48U + i];
  }
  /*@ ghost
    /@
      loop invariant 0 <= k <= 48;
      loop invariant bytes48_val_prefix(rb, k) == plain96_r_val_prefix(plain, k);
      loop assigns k;
      loop variant 48 - k;
    @/
    for (int k = 0; k < 48; k++) {
      /@ assert rb.b[k] == plain.b[k]; @/
    }
    /@
      loop invariant 0 <= k <= 48;
      loop invariant bytes48_val_prefix(sb, k) == plain96_s_val_prefix(plain, k);
      loop assigns k;
      loop variant 48 - k;
    @/
    for (int k = 0; k < 48; k++) {
      /@ assert sb.b[k] == plain.b[48 + k]; @/
    }
  */
  bp384_sc_t r = bp384_sc_from_bytes_raw(rb);
  bp384_sc_t s = bp384_sc_from_bytes_raw(sb);
  /*@ assert sc_val(r) == plain96_r_val(plain); */
  /*@ assert sc_val(s) == plain96_s_val(plain); */
  if (bp384_sc_is_canonical(r) == 0U) {
    return out;
  }
  if (bp384_sc_is_canonical(s) == 0U) {
    return out;
  }
  if (bp384_sc_is_zero(r) != 0U) {
    return out;
  }
  if (bp384_sc_is_zero(s) != 0U) {
    return out;
  }
  out.ok = 1U;
  out.sig.r = r;
  out.sig.s = s;
  return out;
}
