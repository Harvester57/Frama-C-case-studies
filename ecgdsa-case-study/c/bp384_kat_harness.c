/* Standalone zero-dependency ISO C99 KAT & parity harness for BSI TR-03111
 * v2.10 ECGDSA over RFC 5639 brainpoolP384r1.
 *
 * Verifies:
 *   1. All 3 manifest KAT vectors (KAT1 even-Y, KAT2 odd-Y, KAT3 SHA-384("abc")
 *      with digest >= n exercising e = OS2I(H) mod n):
 *      - bp384_ecgdsa_public_key & bp384_ecgdsa_public_key_ct vs expected P'_A
 *      - bp384_ecgdsa_sign & bp384_ecgdsa_sign_ct vs expected (r, s)
 *      - bp384_ecgdsa_verify on pub_std, pub_ct, and projectified P'_A
 *      - 49-byte compressed & 97-byte uncompressed point codec round-trips
 *      - 96-byte plain signature codec (TR-03111 Section 5.2.1.2) round-trips
 *   2. Edge cases and RCB 2016 Algorithm 1 (arbitrary a) direct checks:
 *      - d = 1 (P'_A = G), d = n - 1 (P'_A = -G), d = 0 / d = n rejected (O)
 *      - 2G and 3G exact match against manifest edge_case_vectors
 *      - [n]G = O across ec_mult, ec_mult_ct, and ec_twin_mult
 *      - RCB homogeneous complete addition on O+O, O+G, G+O, G+G, G+(-G),
 *        G+2G, (-G)+(-G) via bp384_ec_rcb_add & bp384_ec_hom_to_aff
 *   3. Invalid / tampered / boundary rejections:
 *      - tampered r, tampered s, tampered digest (MSB/LSB), wrong pubkey,
 *        pub = O, off-curve pub
 *      - r == 0, s == 0, (0, 0), r >= n, s >= n (verify & plain sig decode)
 *      - invalid point tags, non-canonical x >= p / y >= p, off-curve decode
 *      - sign rejection on d == 0, k == 0, d >= n, k >= n (std and CT)
 *   4. Bit-exact affine parity across bp384_ec_mult, bp384_ec_mult_ct, and
 *      bp384_ec_twin_mult on {0, 1, 2, 3, d, k, n-1, n} plus linear
 *      combinations [a]G + [b]P'_A == [a + b * d^(-1) mod n]G.
 *
 * Emits a deterministic 32-bit FNV-1a hex digest (%08x\n) via putchar and exits
 * 0 iff every check passes.
 */
#include <stdint.h>
#include "bp384_ecgdsa_spec.h"

extern int putchar(int c);

static bp384_fe_t fe_from_limbs(const uint32_t w[12]) {
  bp384_fe_t a;
  uint32_t i;
  for (i = 0U; i < 12U; i++) {
    a.w[i] = w[i];
  }
  return a;
}

static bp384_sc_t sc_from_limbs(const uint32_t w[12]) {
  bp384_sc_t a;
  uint32_t i;
  for (i = 0U; i < 12U; i++) {
    a.w[i] = w[i];
  }
  return a;
}

static bp384_fe_t fe_from_u32(uint32_t v) {
  bp384_fe_t a = bp384_fe_zero();
  a.w[0] = v;
  return a;
}

static bp384_sc_t sc_from_u32(uint32_t v) {
  bp384_sc_t a = bp384_sc_zero();
  a.w[0] = v;
  return a;
}

static bp384_bytes48_t bytes48_from_arr(const uint8_t b[48]) {
  bp384_bytes48_t m;
  uint32_t i;
  for (i = 0U; i < 48U; i++) {
    m.b[i] = b[i];
  }
  return m;
}

static uint32_t fnv1a_byte(uint32_t h, uint8_t x) {
  return (h ^ (uint32_t)x) * 16777619U;
}

static uint32_t fnv1a_bytes48(uint32_t h, bp384_bytes48_t m) {
  uint32_t i;
  for (i = 0U; i < 48U; i++) {
    h = fnv1a_byte(h, m.b[i]);
  }
  return h;
}

static uint32_t fnv1a_comp49(uint32_t h, bp384_compressed_t c) {
  uint32_t i;
  for (i = 0U; i < 49U; i++) {
    h = fnv1a_byte(h, c.b[i]);
  }
  return h;
}

static uint32_t fnv1a_uncomp97(uint32_t h, bp384_uncompressed_t u) {
  uint32_t i;
  for (i = 0U; i < 97U; i++) {
    h = fnv1a_byte(h, u.b[i]);
  }
  return h;
}

static uint32_t fnv1a_plain96(uint32_t h, bp384_plain_sig_t p) {
  uint32_t i;
  for (i = 0U; i < 96U; i++) {
    h = fnv1a_byte(h, p.b[i]);
  }
  return h;
}

static void emit_hex32(uint32_t v) {
  int shift;
  for (shift = 28; shift >= 0; shift -= 4) {
    uint32_t nib = (v >> (uint32_t)shift) & 0xFU;
    int ch = (nib < 10U) ? (48 + (int)nib) : (87 + (int)nib);
    putchar(ch);
  }
  putchar(10);
}

static int points_equal_affine(bp384_point_t A, bp384_point_t B) {
  bp384_affine_opt_t a = bp384_ec_affinify(A);
  bp384_affine_opt_t b = bp384_ec_affinify(B);
  if (a.ok != b.ok) {
    return 0;
  }
  if (a.ok == 0U) {
    return 1;
  }
  return (bp384_fe_eq(a.pt.x, b.pt.x) != 0U) &&
         (bp384_fe_eq(a.pt.y, b.pt.y) != 0U);
}

static int check_kat_vector(const uint8_t dig_b[48], const uint32_t d_w[12],
                            const uint32_t k_w[12], const uint32_t r_w[12],
                            const uint32_t s_w[12], const uint32_t px_w[12],
                            const uint32_t py_w[12], uint8_t expected_tag,
                            uint32_t *fnv) {
  bp384_bytes48_t dig = bytes48_from_arr(dig_b);
  bp384_sc_t d = sc_from_limbs(d_w);
  bp384_sc_t k = sc_from_limbs(k_w);
  bp384_sc_t exp_r = sc_from_limbs(r_w);
  bp384_sc_t exp_s = sc_from_limbs(s_w);
  bp384_affine_t exp_pub;
  bp384_point_t pub_std;
  bp384_point_t pub_ct;
  bp384_affine_opt_t pa_std;
  bp384_affine_opt_t pa_ct;
  bp384_sig_opt_t sig_std;
  bp384_sig_opt_t sig_ct;
  bp384_compressed_t comp;
  bp384_affine_opt_t decomp;
  bp384_uncompressed_t uncomp;
  bp384_affine_opt_t dec_uncomp;
  bp384_plain_sig_t plain;
  bp384_sig_opt_t dec_sig;

  exp_pub.x = fe_from_limbs(px_w);
  exp_pub.y = fe_from_limbs(py_w);

  if (bp384_ec_is_point_affine(exp_pub) != 1U) {
    return 1;
  }

  pub_std = bp384_ecgdsa_public_key(d);
  pub_ct = bp384_ecgdsa_public_key_ct(d);
  pa_std = bp384_ec_affinify(pub_std);
  pa_ct = bp384_ec_affinify(pub_ct);

  if (pa_std.ok != 1U || bp384_fe_eq(pa_std.pt.x, exp_pub.x) == 0U ||
      bp384_fe_eq(pa_std.pt.y, exp_pub.y) == 0U) {
    return 2;
  }
  if (pa_ct.ok != 1U || bp384_fe_eq(pa_ct.pt.x, exp_pub.x) == 0U ||
      bp384_fe_eq(pa_ct.pt.y, exp_pub.y) == 0U) {
    return 3;
  }

  sig_std = bp384_ecgdsa_sign(dig, d, k);
  sig_ct = bp384_ecgdsa_sign_ct(dig, d, k);
  if (sig_std.ok != 1U || bp384_sc_eq(sig_std.sig.r, exp_r) == 0U ||
      bp384_sc_eq(sig_std.sig.s, exp_s) == 0U) {
    return 4;
  }
  if (sig_ct.ok != 1U || bp384_sc_eq(sig_ct.sig.r, exp_r) == 0U ||
      bp384_sc_eq(sig_ct.sig.s, exp_s) == 0U) {
    return 5;
  }

  if (bp384_ecgdsa_verify(dig, sig_std.sig, pub_std) != 1U) {
    return 6;
  }
  if (bp384_ecgdsa_verify(dig, sig_ct.sig, pub_ct) != 1U) {
    return 7;
  }
  if (bp384_ecgdsa_verify(dig, sig_std.sig, bp384_ec_projectify(exp_pub)) != 1U) {
    return 8;
  }

  comp = bp384_ec_compress(exp_pub);
  decomp = bp384_ec_decompress(comp);
  if (comp.b[0] != expected_tag || decomp.ok != 1U ||
      bp384_fe_eq(decomp.pt.x, exp_pub.x) == 0U ||
      bp384_fe_eq(decomp.pt.y, exp_pub.y) == 0U) {
    return 9;
  }

  uncomp = bp384_ec_encode_uncompressed(exp_pub);
  dec_uncomp = bp384_ec_decode_uncompressed(uncomp);
  if (uncomp.b[0] != 4U || dec_uncomp.ok != 1U ||
      bp384_fe_eq(dec_uncomp.pt.x, exp_pub.x) == 0U ||
      bp384_fe_eq(dec_uncomp.pt.y, exp_pub.y) == 0U) {
    return 10;
  }

  plain = bp384_ecgdsa_sig_to_plain(sig_std.sig);
  dec_sig = bp384_ecgdsa_sig_from_plain(plain);
  if (dec_sig.ok != 1U || bp384_sc_eq(dec_sig.sig.r, exp_r) == 0U ||
      bp384_sc_eq(dec_sig.sig.s, exp_s) == 0U) {
    return 11;
  }

  *fnv = fnv1a_comp49(*fnv, comp);
  *fnv = fnv1a_uncomp97(*fnv, uncomp);
  *fnv = fnv1a_plain96(*fnv, plain);
  return 0;
}

static int check_roundtrip(bp384_bytes48_t digest, bp384_sc_t d, bp384_sc_t k,
                           uint32_t *fnv) {
  bp384_point_t pub_std = bp384_ecgdsa_public_key(d);
  bp384_point_t pub_ct = bp384_ecgdsa_public_key_ct(d);
  bp384_affine_opt_t pub_aff = bp384_ec_affinify(pub_std);
  bp384_compressed_t comp;
  bp384_affine_opt_t decomp;
  bp384_uncompressed_t uncomp;
  bp384_affine_opt_t dec_uncomp;
  bp384_sig_opt_t s_std;
  bp384_sig_opt_t s_ct;
  bp384_plain_sig_t plain;
  bp384_sig_opt_t dec_sig;
  bp384_sig_t bad_sig;

  if (!points_equal_affine(pub_std, pub_ct)) {
    return 1;
  }
  if (pub_aff.ok != 1U || bp384_ec_is_point_affine(pub_aff.pt) != 1U) {
    return 2;
  }

  comp = bp384_ec_compress(pub_aff.pt);
  decomp = bp384_ec_decompress(comp);
  if (decomp.ok != 1U || bp384_fe_eq(decomp.pt.x, pub_aff.pt.x) == 0U ||
      bp384_fe_eq(decomp.pt.y, pub_aff.pt.y) == 0U) {
    return 3;
  }

  uncomp = bp384_ec_encode_uncompressed(pub_aff.pt);
  dec_uncomp = bp384_ec_decode_uncompressed(uncomp);
  if (dec_uncomp.ok != 1U || bp384_fe_eq(dec_uncomp.pt.x, pub_aff.pt.x) == 0U ||
      bp384_fe_eq(dec_uncomp.pt.y, pub_aff.pt.y) == 0U) {
    return 4;
  }

  s_std = bp384_ecgdsa_sign(digest, d, k);
  s_ct = bp384_ecgdsa_sign_ct(digest, d, k);
  if (s_std.ok != 1U || s_ct.ok != 1U) {
    return 5;
  }
  if (bp384_sc_eq(s_std.sig.r, s_ct.sig.r) == 0U ||
      bp384_sc_eq(s_std.sig.s, s_ct.sig.s) == 0U) {
    return 6;
  }
  if (bp384_ecgdsa_verify(digest, s_std.sig, pub_std) != 1U) {
    return 7;
  }
  if (bp384_ecgdsa_verify(digest, s_ct.sig, pub_ct) != 1U) {
    return 8;
  }

  plain = bp384_ecgdsa_sig_to_plain(s_std.sig);
  dec_sig = bp384_ecgdsa_sig_from_plain(plain);
  if (dec_sig.ok != 1U || bp384_sc_eq(dec_sig.sig.r, s_std.sig.r) == 0U ||
      bp384_sc_eq(dec_sig.sig.s, s_std.sig.s) == 0U) {
    return 9;
  }

  bad_sig = s_std.sig;
  bad_sig.r = bp384_sc_add(bad_sig.r, bp384_sc_one());
  if (bp384_ecgdsa_verify(digest, bad_sig, pub_std) != 0U) {
    return 10;
  }

  *fnv = fnv1a_comp49(*fnv, comp);
  *fnv = fnv1a_plain96(*fnv, plain);
  return 0;
}

int main(void) {
  /* Manifest KAT1: even-Y public key (0x02), digest < n */
  static const uint8_t KAT1_DIGEST_B[48] = {
    0x33U, 0x6aU, 0xefU, 0xabU, 0xa8U, 0x46U, 0x85U, 0x60U,
    0xb0U, 0xb1U, 0x93U, 0x15U, 0x1bU, 0xf3U, 0x4eU, 0xa6U,
    0xbaU, 0x39U, 0x51U, 0xd7U, 0xf9U, 0x30U, 0x02U, 0x7bU,
    0x87U, 0x99U, 0xd0U, 0x9bU, 0xc3U, 0x7dU, 0x99U, 0xb7U,
    0x9dU, 0x75U, 0xc3U, 0xb8U, 0x12U, 0xbbU, 0x26U, 0xefU,
    0xbdU, 0x41U, 0xf3U, 0xeaU, 0x22U, 0xd8U, 0x22U, 0x3aU
  };
  static const uint32_t KAT1_D_W[12] = {
    0xd471780fU, 0x66316ba2U, 0x632dab0fU, 0xd28f6453U,
    0xced56ddeU, 0x2a4871d6U, 0x194ed483U, 0x17608413U,
    0xca8e3b4eU, 0x69d6c284U, 0xa57a4f24U, 0x028427a6U
  };
  static const uint32_t KAT1_K_W[12] = {
    0x0d14d7cbU, 0xdc9955d5U, 0x2f406d51U, 0x0a36c8bbU,
    0xc231bfb7U, 0x030dd048U, 0x8caecdb9U, 0xbe3ee6abU,
    0x3afb51c8U, 0xc1fd63acU, 0x6d53ef49U, 0x6330fc26U
  };
  static const uint32_t KAT1_R_W[12] = {
    0x902ca95dU, 0x655f4071U, 0x084467e5U, 0x78ed7019U,
    0x13e73e3cU, 0xacd474b6U, 0xe4d64987U, 0xda39444cU,
    0x2f1b8035U, 0xa7705097U, 0xa55d606aU, 0x67cb02a0U
  };
  static const uint32_t KAT1_S_W[12] = {
    0xd84a5a42U, 0x4b1a9e25U, 0x5477c44aU, 0x9e06ca06U,
    0x86e955f5U, 0x0ce0fa11U, 0x33886372U, 0x5831765bU,
    0x7374a2c7U, 0x766f5b8dU, 0x97f3dffdU, 0x6be05183U
  };
  static const uint32_t KAT1_PX_W[12] = {
    0xbe22e167U, 0xf053e3f0U, 0x51522192U, 0x38f1b6f1U,
    0xf15a9d04U, 0x357c1e32U, 0x27c35cebU, 0xda0aa937U,
    0xde4b1308U, 0xd3df91d2U, 0x52101626U, 0x0f05896eU
  };
  static const uint32_t KAT1_PY_W[12] = {
    0x75501bdaU, 0x3a11c856U, 0x3fc7e63fU, 0x0db9fcb1U,
    0x7f55b510U, 0x97aac633U, 0x88ae3159U, 0xde2741a0U,
    0x81f6f8beU, 0x0e05e7e4U, 0x4ec10a6bU, 0x12f25d9fU
  };

  /* Manifest KAT2: odd-Y public key (0x03), digest < n */
  static const uint8_t KAT2_DIGEST_B[48] = {
    0x0dU, 0x6dU, 0x79U, 0x4cU, 0xbaU, 0xc9U, 0xb8U, 0xf6U,
    0x07U, 0x6cU, 0xa4U, 0xf1U, 0x57U, 0xaeU, 0xacU, 0xd1U,
    0x2eU, 0x8aU, 0xefU, 0x8fU, 0xe2U, 0x93U, 0xd8U, 0x8eU,
    0x6dU, 0x82U, 0x3dU, 0xc7U, 0xb8U, 0xa4U, 0xb3U, 0x97U,
    0xa1U, 0x2dU, 0x66U, 0x52U, 0x7fU, 0xfaU, 0xd7U, 0x1fU,
    0x1fU, 0xbaU, 0x2dU, 0x02U, 0x75U, 0xb4U, 0x95U, 0xc1U
  };
  static const uint32_t KAT2_D_W[12] = {
    0x23fe77adU, 0xdd54a1d4U, 0x2f39b7c2U, 0x0840eae8U,
    0x478fd539U, 0xef104f3cU, 0x2bda400dU, 0x4c40ae4fU,
    0x927e363cU, 0x65bdb007U, 0x7be3277dU, 0x0bbf0541U
  };
  static const uint32_t KAT2_K_W[12] = {
    0x3678f0e9U, 0x0dd33a6dU, 0x29963e1fU, 0x41d45d68U,
    0x99cd17c0U, 0xd7f9aa82U, 0x96fc45f2U, 0x59b1bb0aU,
    0x287f9e2dU, 0x63b70e50U, 0xd11409a5U, 0x4d30ce6fU
  };
  static const uint32_t KAT2_R_W[12] = {
    0x439e4045U, 0xd84dd312U, 0x8ba90e8dU, 0x25fa2341U,
    0xbad6b8bfU, 0xc4469de6U, 0x0ac1ebb2U, 0x00582d0eU,
    0xb9aca2b7U, 0x8e5c2c36U, 0xd9865360U, 0x39970742U
  };
  static const uint32_t KAT2_S_W[12] = {
    0x604fd2d6U, 0xb3597d40U, 0x08543898U, 0x59668580U,
    0xa3d311baU, 0xc8a7bcc3U, 0xba65d520U, 0x7d62f5caU,
    0x3aee74c4U, 0xb547f56bU, 0x417fabf4U, 0x57dc0489U
  };
  static const uint32_t KAT2_PX_W[12] = {
    0x71c3bec2U, 0x61d2af9fU, 0xb9062cb1U, 0xf1a5c978U,
    0x3cc3f6f1U, 0xefb6be12U, 0xfd91834cU, 0x07fb0816U,
    0x6fa26c35U, 0xd03a3576U, 0x36d24df7U, 0x03c0d841U
  };
  static const uint32_t KAT2_PY_W[12] = {
    0x48308281U, 0xeab43ac6U, 0x4967d29dU, 0x76583d38U,
    0x84895909U, 0xcea2c13cU, 0x2311b5d1U, 0x97748511U,
    0xc9f560eeU, 0x77b9c023U, 0xc8a492b1U, 0x569c0b25U
  };

  /* Manifest KAT3: SHA-384("abc"), even-Y public key (0x02), digest >= n */
  static const uint8_t KAT3_DIGEST_B[48] = {
    0xcbU, 0x00U, 0x75U, 0x3fU, 0x45U, 0xa3U, 0x5eU, 0x8bU,
    0xb5U, 0xa0U, 0x3dU, 0x69U, 0x9aU, 0xc6U, 0x50U, 0x07U,
    0x27U, 0x2cU, 0x32U, 0xabU, 0x0eU, 0xdeU, 0xd1U, 0x63U,
    0x1aU, 0x8bU, 0x60U, 0x5aU, 0x43U, 0xffU, 0x5bU, 0xedU,
    0x80U, 0x86U, 0x07U, 0x2bU, 0xa1U, 0xe7U, 0xccU, 0x23U,
    0x58U, 0xbaU, 0xecU, 0xa1U, 0x34U, 0xc8U, 0x25U, 0xa7U
  };
  static const uint32_t KAT3_D_W[12] = {
    0x40fd564fU, 0xb9215288U, 0x445af4e4U, 0x45170f0fU,
    0x974fe62cU, 0x85f8e789U, 0x8a12716bU, 0x2c9343eeU,
    0x85e00e24U, 0x75559ba1U, 0xf7082f98U, 0x52baa0a1U
  };
  static const uint32_t KAT3_K_W[12] = {
    0x53b04da8U, 0x5ce0d8faU, 0xc5cf69bbU, 0xafba032dU,
    0x590380deU, 0x2ca3845bU, 0x8982b1f2U, 0x9c69bed3U,
    0xd1580dbcU, 0x50a5d680U, 0x445751b7U, 0x6e32a2b6U
  };
  static const uint32_t KAT3_R_W[12] = {
    0x8e41db3dU, 0x74fae4ddU, 0x4b69a139U, 0x79898af4U,
    0x78995174U, 0xc75119b1U, 0xaf3cb3aeU, 0xe1256739U,
    0x6ca7877bU, 0xa987b2b0U, 0xf91e8438U, 0x87867625U
  };
  static const uint32_t KAT3_S_W[12] = {
    0xb79e5aeeU, 0x79b25265U, 0xdcf92ba5U, 0x15bac53bU,
    0xa7247be1U, 0xd9d04bd8U, 0x5a9bc95cU, 0xf7ac8e60U,
    0x4dd0a0dcU, 0x8be64430U, 0x8484d1a4U, 0x61e07460U
  };
  static const uint32_t KAT3_PX_W[12] = {
    0xe09aa0a0U, 0x3e5a0ab3U, 0x07775a60U, 0x70e0fd72U,
    0x016f2246U, 0x3de2b4c1U, 0xf7276f13U, 0x8e8495e0U,
    0xe23a7b9aU, 0x3910289dU, 0xc14defd5U, 0x8c8710e5U
  };
  static const uint32_t KAT3_PY_W[12] = {
    0xf7dcf2eeU, 0x8e75cf85U, 0xd7e954ebU, 0x4539a29dU,
    0xcd556a9fU, 0xb801519aU, 0x71d88b93U, 0x08c2ab35U,
    0x1414a8ceU, 0xed56797bU, 0xe74fe6f0U, 0x5518590cU
  };

  /* Manifest edge points 2G, 3G, -G and boundary scalars/field values */
  static const uint32_t G2_X_W[12] = {
    0xf9d59fcaU, 0xb427b58dU, 0x09b553ebU, 0x7c4ba74aU,
    0xe0f70df8U, 0xec2f80c4U, 0xeb6be4d6U, 0x0ad520b3U,
    0xd7b4fd59U, 0xb95c3495U, 0x2a2f4dfcU, 0x2282bc38U
  };
  static const uint32_t G2_Y_W[12] = {
    0x2b6e1d30U, 0x8f1b2950U, 0xab64fc28U, 0xb4b4ea69U,
    0x1728fc3eU, 0x4d89dd05U, 0x170921ceU, 0xce9bedbcU,
    0x24f37a57U, 0x5768d14aU, 0x73ac6873U, 0x0edda837U
  };
  static const uint32_t G3_X_W[12] = {
    0x3035f11fU, 0x7d7cc85bU, 0x96a3b889U, 0x3c11ef65U,
    0xc7463bbeU, 0x3ee1b6fcU, 0x8c6949f8U, 0x3df58134U,
    0x6a27ebf5U, 0x3b17452bU, 0xf00ddae7U, 0x7b63205bU
  };
  static const uint32_t G3_Y_W[12] = {
    0x48772eb3U, 0x81d7129dU, 0xa3b8f593U, 0x73c0edaeU,
    0x62363e03U, 0x7b2bd394U, 0xead16a5cU, 0x7b2eb481U,
    0xbc02baafU, 0x5521a326U, 0x5f809377U, 0x761d3a4aU
  };
  static const uint32_t NEGG_Y_W[12] = {
    0x0acb993eU, 0x44c4fcd2U, 0x188b9960U, 0x9e8d6108U,
    0x8625e7fbU, 0x3115d4c9U, 0xee67fe4fU, 0xb27865dfU,
    0xbb166c8cU, 0xb2ab83efU, 0x823eaa83U, 0x01fb010dU
  };
  static const uint32_t P_W[12] = {
    0x3107ec53U, 0x87470013U, 0x901d1a71U, 0xacd3a729U,
    0x7fb71123U, 0x12b1da19U, 0xed5456b4U, 0x152f7109U,
    0x50e641dfU, 0x0f5d6f7eU, 0xa3386d28U, 0x8cb91e82U
  };
  static const uint32_t N_W[12] = {
    0xe9046565U, 0x3b883202U, 0x6b7fc310U, 0xcf3ab6afU,
    0xac0425a7U, 0x1f166e6cU, 0xed5456b3U, 0x152f7109U,
    0x50e641dfU, 0x0f5d6f7eU, 0xa3386d28U, 0x8cb91e82U
  };
  static const uint32_t NM1_W[12] = {
    0xe9046564U, 0x3b883202U, 0x6b7fc310U, 0xcf3ab6afU,
    0xac0425a7U, 0x1f166e6cU, 0xed5456b3U, 0x152f7109U,
    0x50e641dfU, 0x0f5d6f7eU, 0xa3386d28U, 0x8cb91e82U
  };
  static const uint32_t NP1_W[12] = {
    0xe9046566U, 0x3b883202U, 0x6b7fc310U, 0xcf3ab6afU,
    0xac0425a7U, 0x1f166e6cU, 0xed5456b3U, 0x152f7109U,
    0x50e641dfU, 0x0f5d6f7eU, 0xa3386d28U, 0x8cb91e82U
  };
  static const uint32_t ALLFF_W[12] = {
    0xffffffffU, 0xffffffffU, 0xffffffffU, 0xffffffffU,
    0xffffffffU, 0xffffffffU, 0xffffffffU, 0xffffffffU,
    0xffffffffU, 0xffffffffU, 0xffffffffU, 0xffffffffU
  };

  uint32_t fnv = 2166136261U;
  bp384_bytes48_t kat1_dig = bytes48_from_arr(KAT1_DIGEST_B);
  bp384_sc_t kat1_d = sc_from_limbs(KAT1_D_W);
  bp384_sc_t kat1_k = sc_from_limbs(KAT1_K_W);
  bp384_sc_t kat1_r = sc_from_limbs(KAT1_R_W);
  bp384_sc_t kat1_s = sc_from_limbs(KAT1_S_W);
  bp384_fe_t n_fe = fe_from_limbs(N_W);
  bp384_sc_t n_sc = sc_from_limbs(N_W);
  bp384_sc_t nm1_sc = sc_from_limbs(NM1_W);
  bp384_sc_t np1_sc = sc_from_limbs(NP1_W);
  bp384_sc_t allff_sc = sc_from_limbs(ALLFF_W);
  bp384_point_t G = bp384_point_G();
  bp384_point_t O = bp384_point_O();
  bp384_affine_t G_aff;
  bp384_affine_t negG_aff;
  bp384_affine_t G2_exp;
  bp384_affine_t G3_exp;

  G_aff.x = bp384_fe_gx();
  G_aff.y = bp384_fe_gy();
  negG_aff.x = G_aff.x;
  negG_aff.y = bp384_fe_neg(G_aff.y);
  G2_exp.x = fe_from_limbs(G2_X_W);
  G2_exp.y = fe_from_limbs(G2_Y_W);
  G3_exp.x = fe_from_limbs(G3_X_W);
  G3_exp.y = fe_from_limbs(G3_Y_W);

  /* Basic Layer 1 field/scalar sanity checks */
  {
    bp384_fe_t gx_inv = bp384_fe_inv(G_aff.x);
    bp384_fe_t gx_prod = bp384_fe_mul(G_aff.x, gx_inv);
    bp384_sc_t d_inv = bp384_sc_inv(kat1_d);
    bp384_sc_t d_prod = bp384_sc_mul(kat1_d, d_inv);
    bp384_fe_t half_gy = bp384_fe_div2(G_aff.y);
    if (bp384_fe_is_one(gx_prod) != 1U) {
      return 8;
    }
    if (bp384_sc_eq(d_prod, bp384_sc_one()) != 1U) {
      return 9;
    }
    if (bp384_fe_eq(bp384_fe_add(half_gy, half_gy), G_aff.y) != 1U) {
      return 9;
    }
  }

  if (bp384_ec_is_point_affine(G_aff) != 1U) {
    return 10;
  }
  if (bp384_fe_eq(negG_aff.y, fe_from_limbs(NEGG_Y_W)) == 0U) {
    return 11;
  }

  /* 1. All 3 manifest ECGDSA KAT vectors */
  if (check_kat_vector(KAT1_DIGEST_B, KAT1_D_W, KAT1_K_W, KAT1_R_W, KAT1_S_W,
                       KAT1_PX_W, KAT1_PY_W, 2U, &fnv) != 0) {
    return 12;
  }
  if (check_kat_vector(KAT2_DIGEST_B, KAT2_D_W, KAT2_K_W, KAT2_R_W, KAT2_S_W,
                       KAT2_PX_W, KAT2_PY_W, 3U, &fnv) != 0) {
    return 13;
  }
  if (check_kat_vector(KAT3_DIGEST_B, KAT3_D_W, KAT3_K_W, KAT3_R_W, KAT3_S_W,
                       KAT3_PX_W, KAT3_PY_W, 2U, &fnv) != 0) {
    return 14;
  }

  /* 2. Edge keygen (d=1, d=n-1, d=0, d=n), 2G/3G, and direct RCB Alg 1 tests */
  {
    bp384_point_t pub_1 = bp384_ecgdsa_public_key(bp384_sc_one());
    bp384_point_t pub_1_ct = bp384_ecgdsa_public_key_ct(bp384_sc_one());
    bp384_point_t pub_nm1 = bp384_ecgdsa_public_key(nm1_sc);
    bp384_point_t pub_nm1_ct = bp384_ecgdsa_public_key_ct(nm1_sc);
    bp384_point_t pub_0 = bp384_ecgdsa_public_key(bp384_sc_zero());
    bp384_point_t pub_n = bp384_ecgdsa_public_key(n_sc);
    bp384_point_t pub_0_ct = bp384_ecgdsa_public_key_ct(bp384_sc_zero());
    bp384_point_t pub_n_ct = bp384_ecgdsa_public_key_ct(n_sc);

    if (!points_equal_affine(pub_1, G) || !points_equal_affine(pub_1_ct, G)) {
      return 20;
    }
    if (!points_equal_affine(pub_nm1, bp384_ec_projectify(negG_aff)) ||
        !points_equal_affine(pub_nm1_ct, bp384_ec_projectify(negG_aff))) {
      return 21;
    }
    if (bp384_ec_affinify(pub_0).ok != 0U ||
        bp384_ec_affinify(pub_n).ok != 0U ||
        bp384_ec_affinify(pub_0_ct).ok != 0U ||
        bp384_ec_affinify(pub_n_ct).ok != 0U) {
      return 22;
    }

    /* Direct Jacobian 2G and 3G checks */
    bp384_affine_opt_t a2 = bp384_ec_affinify(bp384_ec_double(G));
    bp384_affine_opt_t a3 = bp384_ec_affinify(bp384_ec_add_full(bp384_ec_double(G), G));
    if (a2.ok != 1U || bp384_fe_eq(a2.pt.x, G2_exp.x) == 0U ||
        bp384_fe_eq(a2.pt.y, G2_exp.y) == 0U) {
      return 23;
    }
    if (a3.ok != 1U || bp384_fe_eq(a3.pt.x, G3_exp.x) == 0U ||
        bp384_fe_eq(a3.pt.y, G3_exp.y) == 0U) {
      return 24;
    }

    /* Direct RCB 2016 Algorithm 1 homogeneous projective completeness checks */
    bp384_point_t O_hom;
    bp384_point_t G_hom = G;
    bp384_point_t negG_hom;
    O_hom.x = bp384_fe_zero();
    O_hom.y = bp384_fe_one();
    O_hom.z = bp384_fe_zero();
    negG_hom.x = negG_aff.x;
    negG_hom.y = negG_aff.y;
    negG_hom.z = bp384_fe_one();

    bp384_point_t r_oo = bp384_ec_rcb_add(O_hom, O_hom);
    bp384_point_t r_og = bp384_ec_rcb_add(O_hom, G_hom);
    bp384_point_t r_go = bp384_ec_rcb_add(G_hom, O_hom);
    bp384_point_t r_gg = bp384_ec_rcb_add(G_hom, G_hom);
    bp384_point_t r_gng = bp384_ec_rcb_add(G_hom, negG_hom);
    bp384_point_t r_g2g = bp384_ec_rcb_add(G_hom, r_gg);
    bp384_affine_opt_t h_og = bp384_ec_hom_to_aff(r_og);
    bp384_affine_opt_t h_go = bp384_ec_hom_to_aff(r_go);
    bp384_affine_opt_t h_gg = bp384_ec_hom_to_aff(r_gg);
    bp384_affine_opt_t h_g2g = bp384_ec_hom_to_aff(r_g2g);

    if (bp384_ec_hom_to_aff(r_oo).ok != 0U ||
        bp384_ec_hom_to_aff(r_gng).ok != 0U) {
      return 25;
    }
    if (h_og.ok != 1U || bp384_fe_eq(h_og.pt.x, G_aff.x) == 0U ||
        bp384_fe_eq(h_og.pt.y, G_aff.y) == 0U) {
      return 26;
    }
    if (h_go.ok != 1U || bp384_fe_eq(h_go.pt.x, G_aff.x) == 0U ||
        bp384_fe_eq(h_go.pt.y, G_aff.y) == 0U) {
      return 27;
    }
    if (h_gg.ok != 1U || bp384_fe_eq(h_gg.pt.x, G2_exp.x) == 0U ||
        bp384_fe_eq(h_gg.pt.y, G2_exp.y) == 0U) {
      return 28;
    }
    if (h_g2g.ok != 1U || bp384_fe_eq(h_g2g.pt.x, G3_exp.x) == 0U ||
        bp384_fe_eq(h_g2g.pt.y, G3_exp.y) == 0U) {
      return 29;
    }

    fnv = fnv1a_bytes48(fnv, bp384_fe_to_bytes(h_gg.pt.x));
    fnv = fnv1a_bytes48(fnv, bp384_fe_to_bytes(h_g2g.pt.x));
  }

  /* 3. Negative codec, verify, and sign boundary checks */
  {
    bp384_point_t pub1 = bp384_ecgdsa_public_key(kat1_d);
    bp384_point_t pub1_plus_G = bp384_ec_add_full(pub1, G);
    bp384_affine_opt_t pub1_aff = bp384_ec_affinify(pub1);
    bp384_sig_t good_sig;
    bp384_sig_t bad_sig;
    bp384_bytes48_t bad_dig;
    bp384_compressed_t bad_comp;
    bp384_uncompressed_t bad_uncomp;
    bp384_plain_sig_t bad_plain;
    bp384_bytes48_t p_bytes;
    bp384_bytes48_t n_bytes;
    uint32_t i;

    good_sig.r = kat1_r;
    good_sig.s = kat1_s;

    /* Tampered r, tampered s, tampered digest */
    bad_sig = good_sig;
    bad_sig.r = bp384_sc_add(bad_sig.r, bp384_sc_one());
    if (bp384_ecgdsa_verify(kat1_dig, bad_sig, pub1) != 0U) {
      return 30;
    }
    bad_sig = good_sig;
    bad_sig.s = bp384_sc_add(bad_sig.s, bp384_sc_one());
    if (bp384_ecgdsa_verify(kat1_dig, bad_sig, pub1) != 0U) {
      return 31;
    }
    bad_dig = kat1_dig;
    bad_dig.b[0] ^= 0x01U;
    if (bp384_ecgdsa_verify(bad_dig, good_sig, pub1) != 0U) {
      return 32;
    }
    bad_dig = kat1_dig;
    bad_dig.b[47] ^= 0x80U;
    if (bp384_ecgdsa_verify(bad_dig, good_sig, pub1) != 0U) {
      return 33;
    }

    /* Wrong pubkey, O, and off-curve pubkey */
    if (bp384_ecgdsa_verify(kat1_dig, good_sig, G) != 0U ||
        bp384_ecgdsa_verify(kat1_dig, good_sig, pub1_plus_G) != 0U ||
        bp384_ecgdsa_verify(kat1_dig, good_sig, O) != 0U) {
      return 34;
    }
    {
      bp384_affine_t off_aff = pub1_aff.pt;
      off_aff.y = bp384_fe_add(off_aff.y, bp384_fe_one());
      if (bp384_ec_is_point_affine(off_aff) != 0U) {
        return 35;
      }
      if (bp384_ecgdsa_verify(kat1_dig, good_sig, bp384_ec_projectify(off_aff)) != 0U) {
        return 36;
      }
    }

    /* r == 0, s == 0, (0,0), r >= n, s >= n */
    bad_sig.r = bp384_sc_zero();
    bad_sig.s = kat1_s;
    if (bp384_ecgdsa_verify(kat1_dig, bad_sig, pub1) != 0U) {
      return 37;
    }
    bad_sig.r = kat1_r;
    bad_sig.s = bp384_sc_zero();
    if (bp384_ecgdsa_verify(kat1_dig, bad_sig, pub1) != 0U) {
      return 38;
    }
    bad_sig.r = bp384_sc_zero();
    bad_sig.s = bp384_sc_zero();
    if (bp384_ecgdsa_verify(kat1_dig, bad_sig, pub1) != 0U) {
      return 39;
    }
    bad_sig.r = n_sc;
    bad_sig.s = kat1_s;
    if (bp384_ecgdsa_verify(kat1_dig, bad_sig, pub1) != 0U) {
      return 40;
    }
    bad_sig.r = np1_sc;
    bad_sig.s = kat1_s;
    if (bp384_ecgdsa_verify(kat1_dig, bad_sig, pub1) != 0U) {
      return 41;
    }
    bad_sig.r = allff_sc;
    bad_sig.s = kat1_s;
    if (bp384_ecgdsa_verify(kat1_dig, bad_sig, pub1) != 0U) {
      return 42;
    }
    bad_sig.r = kat1_r;
    bad_sig.s = n_sc;
    if (bp384_ecgdsa_verify(kat1_dig, bad_sig, pub1) != 0U) {
      return 43;
    }
    bad_sig.r = kat1_r;
    bad_sig.s = allff_sc;
    if (bp384_ecgdsa_verify(kat1_dig, bad_sig, pub1) != 0U) {
      return 44;
    }

    /* Sign rejections: d == 0, k == 0, d >= n, k >= n (std and CT) */
    if (bp384_ecgdsa_sign(kat1_dig, bp384_sc_zero(), kat1_k).ok != 0U ||
        bp384_ecgdsa_sign(kat1_dig, kat1_d, bp384_sc_zero()).ok != 0U ||
        bp384_ecgdsa_sign(kat1_dig, n_sc, kat1_k).ok != 0U ||
        bp384_ecgdsa_sign(kat1_dig, kat1_d, n_sc).ok != 0U ||
        bp384_ecgdsa_sign_ct(kat1_dig, bp384_sc_zero(), kat1_k).ok != 0U ||
        bp384_ecgdsa_sign_ct(kat1_dig, kat1_d, bp384_sc_zero()).ok != 0U ||
        bp384_ecgdsa_sign_ct(kat1_dig, n_sc, kat1_k).ok != 0U ||
        bp384_ecgdsa_sign_ct(kat1_dig, kat1_d, n_sc).ok != 0U) {
      return 45;
    }

    /* Point codec negative checks: invalid tag, x == p, x == 0xff..ff, off-curve */
    for (i = 0U; i < 12U; i++) {
      uint32_t wp = P_W[11U - i];
      uint32_t wn = N_W[11U - i];
      p_bytes.b[4U * i + 0U] = (uint8_t)((wp >> 24U) & 0xffU);
      p_bytes.b[4U * i + 1U] = (uint8_t)((wp >> 16U) & 0xffU);
      p_bytes.b[4U * i + 2U] = (uint8_t)((wp >> 8U) & 0xffU);
      p_bytes.b[4U * i + 3U] = (uint8_t)(wp & 0xffU);
      n_bytes.b[4U * i + 0U] = (uint8_t)((wn >> 24U) & 0xffU);
      n_bytes.b[4U * i + 1U] = (uint8_t)((wn >> 16U) & 0xffU);
      n_bytes.b[4U * i + 2U] = (uint8_t)((wn >> 8U) & 0xffU);
      n_bytes.b[4U * i + 3U] = (uint8_t)(wn & 0xffU);
    }

    bad_comp = bp384_ec_compress(G_aff);
    bad_comp.b[0] = 4U;
    if (bp384_ec_decompress(bad_comp).ok != 0U) {
      return 46;
    }
    bad_comp.b[0] = 2U;
    for (i = 0U; i < 48U; i++) {
      bad_comp.b[1U + i] = p_bytes.b[i];
    }
    if (bp384_ec_decompress(bad_comp).ok != 0U) {
      return 47;
    }

    bad_uncomp = bp384_ec_encode_uncompressed(G_aff);
    bad_uncomp.b[0] = 2U;
    if (bp384_ec_decode_uncompressed(bad_uncomp).ok != 0U) {
      return 48;
    }
    bad_uncomp = bp384_ec_encode_uncompressed(G_aff);
    bad_uncomp.b[96] ^= 0x01U;
    if (bp384_ec_decode_uncompressed(bad_uncomp).ok != 0U) {
      return 49;
    }
    bad_uncomp = bp384_ec_encode_uncompressed(G_aff);
    for (i = 0U; i < 48U; i++) {
      bad_uncomp.b[1U + i] = p_bytes.b[i];
    }
    if (bp384_ec_decode_uncompressed(bad_uncomp).ok != 0U) {
      return 50;
    }

    /* Plain 96-byte signature negative checks: r=0, s=0, r=n, s=n */
    bad_plain = bp384_ecgdsa_sig_to_plain(good_sig);
    for (i = 0U; i < 48U; i++) {
      bad_plain.b[i] = 0U;
    }
    if (bp384_ecgdsa_sig_from_plain(bad_plain).ok != 0U) {
      return 51;
    }
    bad_plain = bp384_ecgdsa_sig_to_plain(good_sig);
    for (i = 0U; i < 48U; i++) {
      bad_plain.b[48U + i] = 0U;
    }
    if (bp384_ecgdsa_sig_from_plain(bad_plain).ok != 0U) {
      return 52;
    }
    bad_plain = bp384_ecgdsa_sig_to_plain(good_sig);
    for (i = 0U; i < 48U; i++) {
      bad_plain.b[i] = n_bytes.b[i];
    }
    if (bp384_ecgdsa_sig_from_plain(bad_plain).ok != 0U) {
      return 53;
    }
    bad_plain = bp384_ecgdsa_sig_to_plain(good_sig);
    for (i = 0U; i < 48U; i++) {
      bad_plain.b[48U + i] = n_bytes.b[i];
    }
    if (bp384_ecgdsa_sig_from_plain(bad_plain).ok != 0U) {
      return 54;
    }

    /* 4. Parity across ec_mult, ec_mult_ct, and ec_twin_mult */
    {
      bp384_fe_t scalars[8];
      uint32_t idx;
      bp384_fe_t fe_zero = bp384_fe_zero();
      scalars[0] = fe_zero;
      scalars[1] = bp384_fe_one();
      scalars[2] = fe_from_u32(2U);
      scalars[3] = fe_from_u32(3U);
      scalars[4] = bp384_sc_to_fe(kat1_d);
      scalars[5] = bp384_sc_to_fe(kat1_k);
      scalars[6] = bp384_sc_to_fe(nm1_sc);
      scalars[7] = n_fe;

      for (idx = 0U; idx < 8U; idx++) {
        bp384_point_t p_std = bp384_ec_mult(scalars[idx], G);
        bp384_point_t p_ct = bp384_ec_mult_ct(scalars[idx], G);
        bp384_point_t p_tw1 = bp384_ec_twin_mult(scalars[idx], G, fe_zero, pub1);
        bp384_point_t p_tw2 = bp384_ec_twin_mult(fe_zero, pub1, scalars[idx], G);
        bp384_affine_opt_t pa = bp384_ec_affinify(p_std);

        if (!points_equal_affine(p_std, p_ct)) {
          return 60;
        }
        if (!points_equal_affine(p_std, p_tw1)) {
          return 61;
        }
        if (!points_equal_affine(p_std, p_tw2)) {
          return 62;
        }

        if (idx == 0U || idx == 7U) {
          if (pa.ok != 0U || bp384_fe_is_zero(p_std.z) != 1U ||
              bp384_fe_is_zero(p_ct.z) != 1U) {
            return 63;
          }
        } else {
          if (pa.ok != 1U || bp384_ec_is_point_affine(pa.pt) != 1U) {
            return 64;
          }
          if (idx == 6U) {
            if (bp384_fe_eq(pa.pt.x, negG_aff.x) == 0U ||
                bp384_fe_eq(pa.pt.y, negG_aff.y) == 0U) {
              return 65;
            }
          }
          fnv = fnv1a_bytes48(fnv, bp384_fe_to_bytes(pa.pt.x));
        }
      }

      /* Twin-mult linearity check: [a]G + [b]P'_A == [a + b * d^(-1) mod n]G */
      {
        bp384_sc_t a_sc = sc_from_u32(3U);
        bp384_sc_t b_sc = sc_from_u32(2U);
        bp384_sc_t d_inv = bp384_sc_inv(kat1_d);
        bp384_sc_t comb1 = bp384_sc_add(a_sc, bp384_sc_mul(b_sc, d_inv));
        bp384_point_t lhs1 = bp384_ec_twin_mult(bp384_sc_to_fe(a_sc), G,
                                                bp384_sc_to_fe(b_sc), pub1);
        bp384_point_t rhs1 = bp384_ec_mult(bp384_sc_to_fe(comb1), G);
        bp384_sc_t comb2 = bp384_sc_add(kat1_k, bp384_sc_mul(kat1_d, d_inv));
        bp384_point_t lhs2 = bp384_ec_twin_mult(bp384_sc_to_fe(kat1_k), G,
                                                bp384_sc_to_fe(kat1_d), pub1);
        bp384_point_t rhs2 = bp384_ec_mult_ct(bp384_sc_to_fe(comb2), G);
        if (!points_equal_affine(lhs1, rhs1)) {
          return 66;
        }
        if (!points_equal_affine(lhs2, rhs2)) {
          return 67;
        }
      }
    }
  }

  /* 5. Additional deterministic round-trips across boundary inputs */
  {
    bp384_bytes48_t dig_zero;
    bp384_bytes48_t dig_ff;
    bp384_bytes48_t dig_seq;
    uint32_t i;

    for (i = 0U; i < 48U; i++) {
      dig_zero.b[i] = 0x00U;
      dig_ff.b[i] = 0xffU;
      dig_seq.b[i] = (uint8_t)(i * 7U + 3U);
    }

    if (check_roundtrip(dig_zero, bp384_sc_one(), bp384_sc_one(), &fnv) != 0) {
      return 70;
    }
    if (check_roundtrip(dig_ff, nm1_sc, nm1_sc, &fnv) != 0) {
      return 71;
    }
    if (check_roundtrip(dig_seq, sc_from_u32(7U), kat1_k, &fnv) != 0) {
      return 72;
    }
    if (check_roundtrip(dig_ff, kat1_d, sc_from_u32(2U), &fnv) != 0) {
      return 73;
    }
  }

  emit_hex32(fnv);
  return 0;
}
