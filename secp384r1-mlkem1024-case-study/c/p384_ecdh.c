/*
 * p384_ecdh.c -- Pure ISO C99 implementation of Layer 1:
 *   - Constant-time canonical coordinate (< p) and private scalar (1 <= sk < n) checks
 *   - SEC 1 97-byte uncompressed P-384 encode/decode with strict pre-reduction validation
 *   - Constant-time NIST SP 800-56Ar3 P-384 ECDH keygen and shared-secret derivation
 *
 * Verified against closed, zero-axiom ACSL specification in p384_ecdh_spec.h.
 */
#include "p384_ecdh_spec.h"

/* ---- Zero-axiom ghost proof helpers (erased by C compiler) ---- */

/*@ ghost

/@
  requires \valid_read(p + (0 .. 47));
  requires \forall integer i; 0 <= i < 31 ==> p[i] == 0xFF;
  requires p[31] == 0xFE;
  requires p[32] == 0xFF && p[33] == 0xFF && p[34] == 0xFF && p[35] == 0xFF;
  requires \forall integer i; 36 <= i < 44 ==> p[i] == 0x00;
  requires p[44] == 0xFF && p[45] == 0xFF && p[46] == 0xFF && p[47] == 0xFF;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures Bytes48BeVal(p) == P384_MOD;
@/
static void lemma_p384_p_be_val(const uint8_t *p) {
  /@ assert Bytes48BeValPrefix(p, 0) == 0; @/
  /@ assert Bytes48BeValPrefix(p, 4) == 4294967295; @/
  /@ assert Bytes48BeValPrefix(p, 8) == 18446744073709551615; @/
  /@ assert Bytes48BeValPrefix(p, 12) == 79228162514264337593543950335; @/
  /@ assert Bytes48BeValPrefix(p, 16) == 340282366920938463463374607431768211455; @/
  /@ assert Bytes48BeValPrefix(p, 20) == 1461501637330902918203684832716283019655932542975; @/
  /@ assert Bytes48BeValPrefix(p, 24) == 6277101735386680763835789423207666416102355444464034512895; @/
  /@ assert Bytes48BeValPrefix(p, 28) == 26959946667150639794667015087019630673637144422540572481103610249215; @/
  /@ assert Bytes48BeValPrefix(p, 32) == 115792089237316195423570985008687907853269984665640564039457584007913129639934; @/
  /@ assert Bytes48BeValPrefix(p, 36) == 497323236409786642155382248146820840100456150797347717440463976893159497012529080565759; @/
  /@ assert Bytes48BeValPrefix(p, 40) == 2135987035920910082395021706169552114602704522356652769947041607822219725780622103278884082417664; @/
  /@ assert Bytes48BeValPrefix(p, 44) == 9173994463960286046443283581208347763186259956673124494950355357547691504353860004117541501358835492716544; @/
  /@ assert Bytes48BeValPrefix(p, 48) == P384_MOD; @/
}

/@
  requires \valid_read(n + (0 .. 47));
  requires \forall integer i; 0 <= i < 24 ==> n[i] == 0xFF;
  requires n[24] == 0xC7 && n[25] == 0x63 && n[26] == 0x4D && n[27] == 0x81;
  requires n[28] == 0xF4 && n[29] == 0x37 && n[30] == 0x2D && n[31] == 0xDF;
  requires n[32] == 0x58 && n[33] == 0x1A && n[34] == 0x0D && n[35] == 0xB2;
  requires n[36] == 0x48 && n[37] == 0xB0 && n[38] == 0xA7 && n[39] == 0x7A;
  requires n[40] == 0xEC && n[41] == 0xEC && n[42] == 0x19 && n[43] == 0x6A;
  requires n[44] == 0xCC && n[45] == 0xC5 && n[46] == 0x29 && n[47] == 0x73;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures Bytes48BeVal(n) == N384_MOD;
@/
static void lemma_p384_n_be_val(const uint8_t *n) {
  /@ assert Bytes48BeValPrefix(n, 0) == 0; @/
  /@ assert Bytes48BeValPrefix(n, 4) == 4294967295; @/
  /@ assert Bytes48BeValPrefix(n, 8) == 18446744073709551615; @/
  /@ assert Bytes48BeValPrefix(n, 12) == 79228162514264337593543950335; @/
  /@ assert Bytes48BeValPrefix(n, 16) == 340282366920938463463374607431768211455; @/
  /@ assert Bytes48BeValPrefix(n, 20) == 1461501637330902918203684832716283019655932542975; @/
  /@ assert Bytes48BeValPrefix(n, 24) == 6277101735386680763835789423207666416102355444464034512895; @/
  /@ assert Bytes48BeValPrefix(n, 28) == Bytes48BeValPrefix(n, 24) * 4294967296 + 3345173889; @/
  /@ assert Bytes48BeValPrefix(n, 32) == Bytes48BeValPrefix(n, 28) * 4294967296 + 4097256927; @/
  /@ assert Bytes48BeValPrefix(n, 36) == Bytes48BeValPrefix(n, 32) * 4294967296 + 1478102450; @/
  /@ assert Bytes48BeValPrefix(n, 40) == Bytes48BeValPrefix(n, 36) * 4294967296 + 1219536762; @/
  /@ assert Bytes48BeValPrefix(n, 44) == Bytes48BeValPrefix(n, 40) * 4294967296 + 3974895978; @/
  /@ assert Bytes48BeValPrefix(n, 48) == N384_MOD; @/
}

/@
  requires \valid_read(buf + (0 .. 47));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures 0 <= Bytes48BeVal(buf);
@/
static void lemma_bytes48_nonneg(const uint8_t *buf) {
  int i = 0;
  /@
    loop invariant 0 <= i <= 48;
    loop invariant 0 <= Bytes48BeValPrefix(buf, i);
    loop assigns i;
    loop variant 48 - i;
  @/
  while (i < 48) {
    /@ assert Bytes48BeValPrefix(buf, i + 1) == Bytes48BeValPrefix(buf, i) * 256 + buf[i]; @/
    i++;
  }
}

/@
  requires \valid_read(a + (0 .. 47));
  requires \valid_read(b + (0 .. 47));
  requires \forall integer i; 0 <= i < 48 ==> a[i] == b[i];
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures Bytes48BeVal(a) == Bytes48BeVal(b);
@/
static void lemma_bytes48_ext(const uint8_t *a, const uint8_t *b) {
  int i = 0;
  /@
    loop invariant 0 <= i <= 48;
    loop invariant Bytes48BeValPrefix(a, i) == Bytes48BeValPrefix(b, i);
    loop assigns i;
    loop variant 48 - i;
  @/
  while (i < 48) {
    /@ assert a[i] == b[i]; @/
    /@ assert Bytes48BeValPrefix(a, i + 1) == Bytes48BeValPrefix(a, i) * 256 + a[i]; @/
    /@ assert Bytes48BeValPrefix(b, i + 1) == Bytes48BeValPrefix(b, i) * 256 + b[i]; @/
    i++;
  }
}

*/

/* ---- Static byte-slice <-> p384_bytes48_t helpers ---- */

/*@
  requires \valid_read(buf + (0 .. P384_COORD_BYTES - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \forall integer i; 0 <= i < 48 ==> \result.b[i] == buf[i];
  ensures bytes48_val(\result) == Bytes48BeVal(buf);
*/
static p384_bytes48_t p384_bytes48_load(const uint8_t buf[48]) {
  p384_bytes48_t out = { {
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U
  } };
  uint32_t i;

  /*@
    loop invariant 0 <= i <= 48;
    loop invariant \forall integer k; 0 <= k < i ==> out.b[k] == buf[k];
    loop invariant bytes48_val_prefix(out, i) == Bytes48BeValPrefix(buf, i);
    loop assigns i, out;
    loop variant 48 - i;
  */
  for (i = 0U; i < 48U; i++) {
    /*@ ghost p384_bytes48_t prev = out; */
    out.b[i] = buf[i];
    /*@ ghost
      uint32_t t = 0U;
      /@
        loop invariant 0 <= t <= i;
        loop invariant bytes48_val_prefix(out, t) == bytes48_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert out.b[t] == prev.b[t]; @/
        /@ assert bytes48_val_prefix(out, t + 1) == bytes48_val_prefix(out, t) * 256 + out.b[t]; @/
        /@ assert bytes48_val_prefix(prev, t + 1) == bytes48_val_prefix(prev, t) * 256 + prev.b[t]; @/
        t++;
      }
    */
    /*@ assert bytes48_val_prefix(out, i) == bytes48_val_prefix(prev, i); */
    /*@ assert bytes48_val_prefix(out, i + 1) == bytes48_val_prefix(out, i) * 256 + out.b[i]; */
    /*@ assert Bytes48BeValPrefix(buf, i + 1) == Bytes48BeValPrefix(buf, i) * 256 + buf[i]; */
  }
  return out;
}

/*@
  requires \valid(out + (0 .. P384_COORD_BYTES - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. P384_COORD_BYTES - 1];
  ensures \forall integer i; 0 <= i < 48 ==> out[i] == v.b[i];
  ensures Bytes48BeVal(out) == bytes48_val(v);
*/
static void p384_bytes48_store(p384_bytes48_t v, uint8_t out[48]) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= 48;
    loop invariant \forall integer k; 0 <= k < i ==> out[k] == v.b[k];
    loop invariant Bytes48BeValPrefix(out, i) == bytes48_val_prefix(v, i);
    loop assigns i, out[0 .. 47];
    loop variant 48 - i;
  */
  for (i = 0U; i < 48U; i++) {
    out[i] = v.b[i];
    /*@ ghost
      uint32_t t = 0U;
      /@
        loop invariant 0 <= t <= i;
        loop invariant Bytes48BeValPrefix(out, t) == bytes48_val_prefix(v, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert out[t] == v.b[t]; @/
        /@ assert Bytes48BeValPrefix(out, t + 1) == Bytes48BeValPrefix(out, t) * 256 + out[t]; @/
        /@ assert bytes48_val_prefix(v, t + 1) == bytes48_val_prefix(v, t) * 256 + v.b[t]; @/
        t++;
      }
    */
    /*@ assert Bytes48BeValPrefix(out, i) == bytes48_val_prefix(v, i); */
    /*@ assert Bytes48BeValPrefix(out, i + 1) == Bytes48BeValPrefix(out, i) * 256 + out[i]; */
    /*@ assert bytes48_val_prefix(v, i + 1) == bytes48_val_prefix(v, i) * 256 + v.b[i]; */
  }
}

/* Constant-time strict big-endian 48-byte comparison: returns 1 iff val(a) < val(b) */
/*@
  requires \valid_read(a + (0 .. 47));
  requires \valid_read(b + (0 .. 47));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == ((Bytes48BeVal(a) < Bytes48BeVal(b)) ? 1 : 0);
*/
static uint32_t p384_bytes48_ct_lt(const uint8_t a[48], const uint8_t b[48]) {
  uint32_t lt = 0U;
  uint32_t gt = 0U;
  uint32_t i;

  /*@
    loop invariant 0 <= i <= 48;
    loop invariant lt == 0 || lt == 1;
    loop invariant gt == 0 || gt == 1;
    loop invariant !(lt == 1 && gt == 1);
    loop invariant (lt == 1) <==> (Bytes48BeValPrefix(a, i) < Bytes48BeValPrefix(b, i));
    loop invariant (gt == 1) <==> (Bytes48BeValPrefix(a, i) > Bytes48BeValPrefix(b, i));
    loop invariant (lt == 0 && gt == 0) <==>
      (Bytes48BeValPrefix(a, i) == Bytes48BeValPrefix(b, i));
    loop assigns i, lt, gt;
    loop variant 48 - i;
  */
  for (i = 0U; i < 48U; i++) {
    uint32_t ai = (uint32_t)a[i];
    uint32_t bi = (uint32_t)b[i];
    uint32_t decided = lt | gt;
    uint32_t undecided = 1U - decided;
    uint32_t is_lt = (ai - bi) >> 31U;
    uint32_t is_gt = (bi - ai) >> 31U;
    /*@ assert (is_lt == 1) <==> (ai < bi); */
    /*@ assert (is_lt == 0) <==> (ai >= bi); */
    /*@ assert (is_gt == 1) <==> (ai > bi); */
    /*@ assert (is_gt == 0) <==> (ai <= bi); */
    /*@ assert decided == ((lt == 1 || gt == 1) ? 1 : 0); */
    /*@ assert Bytes48BeValPrefix(a, i + 1) == Bytes48BeValPrefix(a, i) * 256 + ai; */
    /*@ assert Bytes48BeValPrefix(b, i + 1) == Bytes48BeValPrefix(b, i) * 256 + bi; */
    lt = lt | (undecided & is_lt);
    gt = gt | (undecided & is_gt);
  }
  return lt;
}

/* ---- Public Layer 1 functions ---- */

uint32_t p384_bytes48_is_lt_p(const uint8_t b[48]) {
  const uint8_t p_be[48] = P384_P_BE_INIT;
  /*@ ghost lemma_bytes48_nonneg(b); */
  /*@ ghost lemma_p384_p_be_val(p_be); */
  return p384_bytes48_ct_lt(b, p_be);
}

uint32_t p384_bytes48_is_valid_sk(const uint8_t sk[48]) {
  const uint8_t n_be[48] = P384_N_BE_INIT;
  uint32_t lt_n;
  uint32_t nz = 0U;
  uint32_t is_nonzero;
  uint32_t i;

  /*@ ghost lemma_bytes48_nonneg(sk); */
  /*@ ghost lemma_p384_n_be_val(n_be); */
  lt_n = p384_bytes48_ct_lt(sk, n_be);

  /*@
    loop invariant 0 <= i <= 48;
    loop invariant 0 <= nz <= 255;
    loop invariant 0 <= Bytes48BeValPrefix(sk, i);
    loop invariant (nz == 0) <==> (Bytes48BeValPrefix(sk, i) == 0);
    loop assigns i, nz;
    loop variant 48 - i;
  */
  for (i = 0U; i < 48U; i++) {
    uint32_t prev_nz = nz;
    uint32_t si = (uint32_t)sk[i];
    nz = prev_nz | si;
    /*@ assert 0 <= nz <= 255; */
    /*@ assert (nz == 0) <==> (prev_nz == 0 && si == 0); */
    /*@ assert Bytes48BeValPrefix(sk, i + 1) == Bytes48BeValPrefix(sk, i) * 256 + si; */
  }

  /* Branchless nonzero test over nz in [0, 255]:
   * nz == 0  => (0U - 0U) >> 31 == 0U
   * 1 .. 255 => (0U - nz) >> 31 == 1U
   */
  is_nonzero = (0U - nz) >> 31U;
  /*@ assert (is_nonzero == 1) <==> (nz != 0); */
  /*@ assert (is_nonzero == 0) <==> (nz == 0); */
  return lt_n & is_nonzero;
}

int p384_uncompressed_encode(p384_affine_t pt, uint8_t out[97]) {
  p384_bytes48_t xb = p384_fe_to_bytes(pt.x);
  p384_bytes48_t yb = p384_fe_to_bytes(pt.y);

  out[0] = P384_UNCOMPRESSED_TAG;
  p384_bytes48_store(xb, out + 1);
  p384_bytes48_store(yb, out + 49);
  /*@ ghost
    /@ assert \forall integer k; 0 <= k < 48 ==> (out + 1)[k] == xb.b[k]; @/
    int t = 0;
    /@
      loop invariant 0 <= t <= 48;
      loop invariant Bytes48BeValPrefix(out + 1, t) == bytes48_val_prefix(xb, t);
      loop assigns t;
      loop variant 48 - t;
    @/
    while (t < 48) {
      /@ assert (out + 1)[t] == xb.b[t]; @/
      /@ assert Bytes48BeValPrefix(out + 1, t + 1) == Bytes48BeValPrefix(out + 1, t) * 256 + (out + 1)[t]; @/
      /@ assert bytes48_val_prefix(xb, t + 1) == bytes48_val_prefix(xb, t) * 256 + xb.b[t]; @/
      t++;
    }
  */
  return 0;
}

int p384_uncompressed_decode(const uint8_t in[97], p384_affine_t *out) {
  p384_affine_t zero_pt;
  p384_bytes48_t xb;
  p384_bytes48_t yb;
  p384_affine_t pt;

  zero_pt.x = p384_fe_zero();
  zero_pt.y = p384_fe_zero();
  *out = zero_pt;

  if (in[0] != P384_UNCOMPRESSED_TAG) {
    return -1;
  }

  if (p384_bytes48_is_lt_p(in + 1) != 1U) {
    return -1;
  }

  if (p384_bytes48_is_lt_p(in + 49) != 1U) {
    return -1;
  }

  xb = p384_bytes48_load(in + 1);
  yb = p384_bytes48_load(in + 49);
  pt.x = p384_fe_from_bytes(xb);
  pt.y = p384_fe_from_bytes(yb);
  /*@ assert fe_val(pt.x) == Bytes48BeVal(in + 1); */
  /*@ assert fe_val(pt.y) == Bytes48BeVal(in + 49); */

  if (p384_ec_is_point_affine(pt) != 1U) {
    return -1;
  }

  *out = pt;
  return 0;
}

int p384_ecdh_keygen(const uint8_t sk[48], uint8_t pk_out[97]) {
  p384_bytes48_t sk_b;
  p384_fe_t d;
  p384_point_t pub_jac;
  p384_affine_opt_t pub_aff;

  if (p384_bytes48_is_valid_sk(sk) != 1U) {
    secure_zero(pk_out, P384_UNCOMPRESSED_BYTES);
    return -1;
  }

  sk_b = p384_bytes48_load(sk);
  d = p384_fe_from_bytes(sk_b);
  /*@ assert Bytes48BeVal(sk) < N384_MOD && N384_MOD < P384_MOD; */
  /*@ assert fe_val(d) == Bytes48BeVal(sk); */

  pub_jac = p384_ec_mult_ct(d, p384_point_G());
  pub_aff = p384_ec_affinify(pub_jac);

  secure_zero(sk_b.b, P384_SCALAR_BYTES);
  d = p384_fe_zero();

  if (pub_aff.ok != 1U) {
    secure_zero(pk_out, P384_UNCOMPRESSED_BYTES);
    return -1;
  }

  return p384_uncompressed_encode(pub_aff.pt, pk_out);
}

int p384_ecdh_shared_secret(const uint8_t sk[48],
                            const uint8_t peer_pk[97],
                            uint8_t ss_out[48]) {
  p384_affine_t peer_aff;
  p384_bytes48_t sk_b;
  p384_fe_t d;
  p384_point_t peer_jac;
  p384_point_t shared_jac;
  p384_affine_opt_t shared_aff;
  p384_bytes48_t ss_b;

  if (p384_bytes48_is_valid_sk(sk) != 1U) {
    secure_zero(ss_out, P384_ECDH_SS_BYTES);
    return -1;
  }

  if (p384_uncompressed_decode(peer_pk, &peer_aff) != 0) {
    secure_zero(ss_out, P384_ECDH_SS_BYTES);
    return -1;
  }

  sk_b = p384_bytes48_load(sk);
  d = p384_fe_from_bytes(sk_b);
  /*@ assert Bytes48BeVal(sk) < N384_MOD && N384_MOD < P384_MOD; */
  /*@ assert fe_val(d) == Bytes48BeVal(sk); */

  peer_jac = p384_ec_projectify(peer_aff);
  shared_jac = p384_ec_mult_ct(d, peer_jac);
  shared_aff = p384_ec_affinify(shared_jac);

  secure_zero(sk_b.b, P384_SCALAR_BYTES);
  d = p384_fe_zero();

  if (shared_aff.ok != 1U) {
    secure_zero(ss_out, P384_ECDH_SS_BYTES);
    return -1;
  }

  ss_b = p384_fe_to_bytes(shared_aff.pt.x);
  p384_bytes48_store(ss_b, ss_out);
L_ss_stored:
  /*@ assert Bytes48BeVal{L_ss_stored}(ss_out) == fe_val(shared_aff.pt.x); */
  secure_zero(ss_b.b, P384_ECDH_SS_BYTES);
  /*@ ghost
    int t = 0;
    /@
      loop invariant 0 <= t <= 48;
      loop invariant Bytes48BeValPrefix{Here}(ss_out, t) == Bytes48BeValPrefix{L_ss_stored}(ss_out, t);
      loop assigns t;
      loop variant 48 - t;
    @/
    while (t < 48) {
      /@ assert \let idx = (integer)t; \at(ss_out[idx], Here) == \at(ss_out[idx], L_ss_stored); @/
      /@ assert \let idx = (integer)t; Bytes48BeValPrefix{Here}(ss_out, idx + 1) == Bytes48BeValPrefix{Here}(ss_out, idx) * 256 + \at(ss_out[idx], Here); @/
      /@ assert \let idx = (integer)t; Bytes48BeValPrefix{L_ss_stored}(ss_out, idx + 1) == Bytes48BeValPrefix{L_ss_stored}(ss_out, idx) * 256 + \at(ss_out[idx], L_ss_stored); @/
      t++;
    }
  */
  return 0;
}
