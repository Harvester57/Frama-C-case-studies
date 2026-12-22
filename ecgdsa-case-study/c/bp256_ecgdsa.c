/* BSI TR-03111 v2.10 Layer 3 pre-hashed ECGDSA routines over RFC 5639
 * brainpoolP256r1 (Sections 4.1.3, 4.2.2, 5.2.1.2).
 *
 * Pure ISO C99 by-value structs, assigns \nothing: all field, scalar, and
 * curve operations delegate exclusively to Layers 1 and 2.
 */
#include "bp256_ecgdsa_spec.h"

/* ---- Public key derivation (BSI TR-03111 Section 4.1.3): P'_A = [d^-1] G ---- */

bp256_point_t bp256_ecgdsa_public_key(bp256_sc_t d) {
  if (bp256_sc_is_canonical(d) == 0U) {
    return bp256_point_O();
  }
  if (bp256_sc_is_zero(d) != 0U) {
    return bp256_point_O();
  }
  bp256_sc_t d_inv = bp256_sc_inv(d);
  bp256_fe_t d_inv_fe = bp256_sc_to_fe(d_inv);
  bp256_point_t G = bp256_point_G();
  return bp256_ec_mult(d_inv_fe, G);
}

bp256_point_t bp256_ecgdsa_public_key_ct(bp256_sc_t d) {
  if (bp256_sc_is_canonical(d) == 0U) {
    return bp256_point_O();
  }
  if (bp256_sc_is_zero(d) != 0U) {
    return bp256_point_O();
  }
  bp256_sc_t d_inv = bp256_sc_inv(d);
  bp256_fe_t d_inv_fe = bp256_sc_to_fe(d_inv);
  bp256_point_t G = bp256_point_G();
  return bp256_ec_mult_ct(d_inv_fe, G);
}

/* ---- Pre-hashed ECGDSA signing (BSI TR-03111 Section 4.2.2, zero inversion) ---- */

bp256_sig_opt_t bp256_ecgdsa_sign(bp256_bytes32_t digest, bp256_sc_t d,
                                  bp256_sc_t k) {
  bp256_sig_opt_t out;
  out.ok = 0U;
  out.sig.r = bp256_sc_zero();
  out.sig.s = bp256_sc_zero();

  if (bp256_sc_is_canonical(d) == 0U) {
    return out;
  }
  if (bp256_sc_is_canonical(k) == 0U) {
    return out;
  }
  if (bp256_sc_is_zero(d) != 0U) {
    return out;
  }
  if (bp256_sc_is_zero(k) != 0U) {
    return out;
  }

  bp256_fe_t k_fe = bp256_sc_to_fe(k);
  bp256_point_t G = bp256_point_G();
  bp256_point_t Q = bp256_ec_mult(k_fe, G);
  /*@ assert fe_val(Q.x) == ECGDSA_Sign_Qx(sc_val(k)); */
  /*@ assert fe_val(Q.y) == ECGDSA_Sign_Qy(sc_val(k)); */
  /*@ assert fe_val(Q.z) == ECGDSA_Sign_Qz(sc_val(k)); */
  bp256_affine_opt_t Q_aff = bp256_ec_affinify(Q);
  if (Q_aff.ok == 0U) {
    /*@ assert !ECGDSA_Sign_ok(bytes32_val(digest), sc_val(d), sc_val(k)); */
    return out;
  }

  bp256_sc_t r = bp256_sc_from_fe_mod_n(Q_aff.pt.x);
  /*@ assert sc_val(r) == ECGDSA_Sign_r(sc_val(k)); */
  if (bp256_sc_is_zero(r) != 0U) {
    /*@ assert !ECGDSA_Sign_ok(bytes32_val(digest), sc_val(d), sc_val(k)); */
    return out;
  }

  bp256_sc_t e = bp256_sc_from_bytes_mod_n(digest);
  bp256_sc_t kr = bp256_sc_mul(k, r);
  bp256_sc_t kr_minus_e = bp256_sc_sub(kr, e);
  bp256_sc_t s = bp256_sc_mul(kr_minus_e, d);
  /*@ assert sc_val(s) == ECGDSA_Sign_s(bytes32_val(digest), sc_val(d), sc_val(k)); */
  if (bp256_sc_is_zero(s) != 0U) {
    /*@ assert !ECGDSA_Sign_ok(bytes32_val(digest), sc_val(d), sc_val(k)); */
    return out;
  }
  /*@ assert ECGDSA_Sign_ok(bytes32_val(digest), sc_val(d), sc_val(k)); */

  out.ok = 1U;
  out.sig.r = r;
  out.sig.s = s;
  return out;
}

bp256_sig_opt_t bp256_ecgdsa_sign_ct(bp256_bytes32_t digest, bp256_sc_t d,
                                     bp256_sc_t k) {
  bp256_sig_opt_t out;
  out.ok = 0U;
  out.sig.r = bp256_sc_zero();
  out.sig.s = bp256_sc_zero();

  if (bp256_sc_is_canonical(d) == 0U) {
    return out;
  }
  if (bp256_sc_is_canonical(k) == 0U) {
    return out;
  }
  if (bp256_sc_is_zero(d) != 0U) {
    return out;
  }
  if (bp256_sc_is_zero(k) != 0U) {
    return out;
  }

  bp256_fe_t k_fe = bp256_sc_to_fe(k);
  bp256_point_t G = bp256_point_G();
  bp256_point_t Q = bp256_ec_mult_ct(k_fe, G);
  /*@ assert fe_val(Q.x) == ECGDSA_SignCT_Qx(sc_val(k)); */
  /*@ assert fe_val(Q.y) == ECGDSA_SignCT_Qy(sc_val(k)); */
  /*@ assert fe_val(Q.z) == ECGDSA_SignCT_Qz(sc_val(k)); */
  bp256_affine_opt_t Q_aff = bp256_ec_affinify(Q);
  if (Q_aff.ok == 0U) {
    /*@ assert !ECGDSA_SignCT_ok(bytes32_val(digest), sc_val(d), sc_val(k)); */
    return out;
  }

  bp256_sc_t r = bp256_sc_from_fe_mod_n(Q_aff.pt.x);
  /*@ assert sc_val(r) == ECGDSA_SignCT_r(sc_val(k)); */
  if (bp256_sc_is_zero(r) != 0U) {
    /*@ assert !ECGDSA_SignCT_ok(bytes32_val(digest), sc_val(d), sc_val(k)); */
    return out;
  }

  bp256_sc_t e = bp256_sc_from_bytes_mod_n(digest);
  bp256_sc_t kr = bp256_sc_mul(k, r);
  bp256_sc_t kr_minus_e = bp256_sc_sub(kr, e);
  bp256_sc_t s = bp256_sc_mul(kr_minus_e, d);
  /*@ assert sc_val(s) == ECGDSA_SignCT_s(bytes32_val(digest), sc_val(d), sc_val(k)); */
  if (bp256_sc_is_zero(s) != 0U) {
    /*@ assert !ECGDSA_SignCT_ok(bytes32_val(digest), sc_val(d), sc_val(k)); */
    return out;
  }
  /*@ assert ECGDSA_SignCT_ok(bytes32_val(digest), sc_val(d), sc_val(k)); */

  out.ok = 1U;
  out.sig.r = r;
  out.sig.s = s;
  return out;
}

/* ---- Pre-hashed ECGDSA verification (BSI TR-03111 Section 4.2.2) ---- */

uint32_t bp256_ecgdsa_verify(bp256_bytes32_t digest, bp256_sig_t sig,
                             bp256_point_t pub) {
  if (bp256_sc_is_canonical(sig.r) == 0U) {
    return 0U;
  }
  if (bp256_sc_is_canonical(sig.s) == 0U) {
    return 0U;
  }
  if (bp256_sc_is_zero(sig.r) != 0U) {
    return 0U;
  }
  if (bp256_sc_is_zero(sig.s) != 0U) {
    return 0U;
  }

  bp256_affine_opt_t pub_aff = bp256_ec_affinify(pub);
  if (pub_aff.ok == 0U) {
    return 0U;
  }
  if (bp256_ec_is_point_affine(pub_aff.pt) == 0U) {
    return 0U;
  }

  bp256_sc_t e = bp256_sc_from_bytes_mod_n(digest);
  bp256_sc_t r_inv = bp256_sc_inv(sig.r);
  bp256_sc_t u1 = bp256_sc_mul(r_inv, e);
  bp256_sc_t u2 = bp256_sc_mul(r_inv, sig.s);

  bp256_fe_t u1_fe = bp256_sc_to_fe(u1);
  bp256_fe_t u2_fe = bp256_sc_to_fe(u2);
  bp256_point_t G = bp256_point_G();
  bp256_point_t Q = bp256_ec_twin_mult(u1_fe, G, u2_fe, pub);

  bp256_affine_opt_t Q_aff = bp256_ec_affinify(Q);
  if (Q_aff.ok == 0U) {
    return 0U;
  }

  bp256_sc_t r1 = bp256_sc_from_fe_mod_n(Q_aff.pt.x);
  return bp256_sc_eq(r1, sig.r);
}

/* ---- 64-byte plain signature codec (BSI TR-03111 Section 5.2.1.2) ---- */

bp256_plain_sig_t bp256_ecgdsa_sig_to_plain(bp256_sig_t sig) {
  bp256_plain_sig_t out;
  bp256_bytes32_t rb = bp256_sc_to_bytes(sig.r);
  bp256_bytes32_t sb = bp256_sc_to_bytes(sig.s);
  /*@
    loop invariant 0 <= i <= 32;
    loop invariant \forall integer j; 0 <= j < i ==> out.b[j] == rb.b[j];
    loop assigns i, out.b[0 .. 31];
    loop variant 32 - i;
  */
  for (uint32_t i = 0U; i < 32U; i++) {
    out.b[i] = rb.b[i];
  }
  /*@
    loop invariant 0 <= i <= 32;
    loop invariant \forall integer j; 0 <= j < 32 ==> out.b[j] == rb.b[j];
    loop invariant \forall integer j; 0 <= j < i ==> out.b[32 + j] == sb.b[j];
    loop assigns i, out.b[32 .. 63];
    loop variant 32 - i;
  */
  for (uint32_t i = 0U; i < 32U; i++) {
    out.b[32U + i] = sb.b[i];
  }
  /*@ ghost
    /@
      loop invariant 0 <= k <= 32;
      loop invariant plain64_r_val_prefix(out, k) == bytes32_val_prefix(rb, k);
      loop assigns k;
      loop variant 32 - k;
    @/
    for (int k = 0; k < 32; k++) {
      /@ assert out.b[k] == rb.b[k]; @/
    }
    /@
      loop invariant 0 <= k <= 32;
      loop invariant plain64_s_val_prefix(out, k) == bytes32_val_prefix(sb, k);
      loop assigns k;
      loop variant 32 - k;
    @/
    for (int k = 0; k < 32; k++) {
      /@ assert out.b[32 + k] == sb.b[k]; @/
    }
  */
  return out;
}

bp256_sig_opt_t bp256_ecgdsa_sig_from_plain(bp256_plain_sig_t plain) {
  bp256_sig_opt_t out;
  out.ok = 0U;
  out.sig.r = bp256_sc_zero();
  out.sig.s = bp256_sc_zero();

  bp256_bytes32_t rb;
  bp256_bytes32_t sb;
  /*@
    loop invariant 0 <= i <= 32;
    loop invariant \forall integer j; 0 <= j < i ==> rb.b[j] == plain.b[j];
    loop assigns i, rb.b[0 .. 31];
    loop variant 32 - i;
  */
  for (uint32_t i = 0U; i < 32U; i++) {
    rb.b[i] = plain.b[i];
  }
  /*@
    loop invariant 0 <= i <= 32;
    loop invariant \forall integer j; 0 <= j < i ==> sb.b[j] == plain.b[32 + j];
    loop assigns i, sb.b[0 .. 31];
    loop variant 32 - i;
  */
  for (uint32_t i = 0U; i < 32U; i++) {
    sb.b[i] = plain.b[32U + i];
  }
  /*@ ghost
    /@
      loop invariant 0 <= k <= 32;
      loop invariant bytes32_val_prefix(rb, k) == plain64_r_val_prefix(plain, k);
      loop assigns k;
      loop variant 32 - k;
    @/
    for (int k = 0; k < 32; k++) {
      /@ assert rb.b[k] == plain.b[k]; @/
    }
    /@
      loop invariant 0 <= k <= 32;
      loop invariant bytes32_val_prefix(sb, k) == plain64_s_val_prefix(plain, k);
      loop assigns k;
      loop variant 32 - k;
    @/
    for (int k = 0; k < 32; k++) {
      /@ assert sb.b[k] == plain.b[32 + k]; @/
    }
  */
  bp256_sc_t r = bp256_sc_from_bytes_raw(rb);
  bp256_sc_t s = bp256_sc_from_bytes_raw(sb);
  /*@ assert sc_val(r) == plain64_r_val(plain); */
  /*@ assert sc_val(s) == plain64_s_val(plain); */
  if (bp256_sc_is_canonical(r) == 0U) {
    return out;
  }
  if (bp256_sc_is_canonical(s) == 0U) {
    return out;
  }
  if (bp256_sc_is_zero(r) != 0U) {
    return out;
  }
  if (bp256_sc_is_zero(s) != 0U) {
    return out;
  }
  out.ok = 1U;
  out.sig.r = r;
  out.sig.s = s;
  return out;
}
