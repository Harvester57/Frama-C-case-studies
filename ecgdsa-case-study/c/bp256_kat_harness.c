/* Standalone zero-dependency ISO C99 KAT & parity harness for BSI TR-03111
 * v2.10 ECGDSA over RFC 5639 brainpoolP256r1.
 *
 * Verifies:
 *   1. All 3 manifest KAT vectors (KAT1 even-Y, KAT2 odd-Y, KAT3 SHA-256("abc")
 *      with digest >= n exercising e = OS2I(H) mod n):
 *      - bp256_ecgdsa_public_key & bp256_ecgdsa_public_key_ct vs expected P'_A
 *      - bp256_ecgdsa_sign & bp256_ecgdsa_sign_ct vs expected (r, s)
 *      - bp256_ecgdsa_verify on pub_std, pub_ct, and projectified P'_A
 *      - 33-byte compressed & 65-byte uncompressed point codec round-trips
 *      - 64-byte plain signature codec (TR-03111 Section 5.2.1.2) round-trips
 *   2. Edge cases and RCB 2016 Algorithm 1 (arbitrary a) direct checks:
 *      - d = 1 (P'_A = G), d = n - 1 (P'_A = -G), d = 0 / d = n rejected (O)
 *      - 2G and 3G exact match against manifest edge_case_vectors
 *      - [n]G = O across ec_mult, ec_mult_ct, and ec_twin_mult
 *      - RCB homogeneous complete addition on O+O, O+G, G+O, G+G, G+(-G),
 *        G+2G, (-G)+(-G) via bp256_ec_rcb_add & bp256_ec_hom_to_aff
 *   3. Invalid / tampered / boundary rejections:
 *      - tampered r, tampered s, tampered digest (MSB/LSB), wrong pubkey,
 *        pub = O, off-curve pub
 *      - r == 0, s == 0, (0, 0), r >= n, s >= n (verify & plain sig decode)
 *      - invalid point tags, non-canonical x >= p / y >= p, off-curve decode
 *      - sign rejection on d == 0, k == 0, d >= n, k >= n (std and CT)
 *   4. Bit-exact affine parity across bp256_ec_mult, bp256_ec_mult_ct, and
 *      bp256_ec_twin_mult on {0, 1, 2, 3, d, k, n-1, n} plus linear
 *      combinations [a]G + [b]P'_A == [a + b * d^(-1) mod n]G.
 *
 * Emits a deterministic 32-bit FNV-1a hex digest (%08x\n) via putchar and exits
 * 0 iff every check passes.
 */
#include <stdint.h>
#include "bp256_ecgdsa_spec.h"

extern int putchar(int c);

static bp256_fe_t fe_from_limbs(const uint32_t w[8]) {
  bp256_fe_t a;
  uint32_t i;
  for (i = 0U; i < 8U; i++) {
    a.w[i] = w[i];
  }
  return a;
}

static bp256_sc_t sc_from_limbs(const uint32_t w[8]) {
  bp256_sc_t a;
  uint32_t i;
  for (i = 0U; i < 8U; i++) {
    a.w[i] = w[i];
  }
  return a;
}

static bp256_fe_t fe_from_u32(uint32_t v) {
  bp256_fe_t a = bp256_fe_zero();
  a.w[0] = v;
  return a;
}

static bp256_sc_t sc_from_u32(uint32_t v) {
  bp256_sc_t a = bp256_sc_zero();
  a.w[0] = v;
  return a;
}

static bp256_bytes32_t bytes32_from_arr(const uint8_t b[32]) {
  bp256_bytes32_t m;
  uint32_t i;
  for (i = 0U; i < 32U; i++) {
    m.b[i] = b[i];
  }
  return m;
}

static uint32_t fnv1a_byte(uint32_t h, uint8_t x) {
  return (h ^ (uint32_t)x) * 16777619U;
}

static uint32_t fnv1a_bytes32(uint32_t h, bp256_bytes32_t m) {
  uint32_t i;
  for (i = 0U; i < 32U; i++) {
    h = fnv1a_byte(h, m.b[i]);
  }
  return h;
}

static uint32_t fnv1a_comp33(uint32_t h, bp256_compressed_t c) {
  uint32_t i;
  for (i = 0U; i < 33U; i++) {
    h = fnv1a_byte(h, c.b[i]);
  }
  return h;
}

static uint32_t fnv1a_uncomp65(uint32_t h, bp256_uncompressed_t u) {
  uint32_t i;
  for (i = 0U; i < 65U; i++) {
    h = fnv1a_byte(h, u.b[i]);
  }
  return h;
}

static uint32_t fnv1a_plain64(uint32_t h, bp256_plain_sig_t p) {
  uint32_t i;
  for (i = 0U; i < 64U; i++) {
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

static int points_equal_affine(bp256_point_t A, bp256_point_t B) {
  bp256_affine_opt_t a = bp256_ec_affinify(A);
  bp256_affine_opt_t b = bp256_ec_affinify(B);
  if (a.ok != b.ok) {
    return 0;
  }
  if (a.ok == 0U) {
    return 1;
  }
  return (bp256_fe_eq(a.pt.x, b.pt.x) != 0U) &&
         (bp256_fe_eq(a.pt.y, b.pt.y) != 0U);
}

static int check_kat_vector(const uint8_t dig_b[32], const uint32_t d_w[8],
                            const uint32_t k_w[8], const uint32_t r_w[8],
                            const uint32_t s_w[8], const uint32_t px_w[8],
                            const uint32_t py_w[8], uint8_t expected_tag,
                            uint32_t *fnv) {
  bp256_bytes32_t dig = bytes32_from_arr(dig_b);
  bp256_sc_t d = sc_from_limbs(d_w);
  bp256_sc_t k = sc_from_limbs(k_w);
  bp256_sc_t exp_r = sc_from_limbs(r_w);
  bp256_sc_t exp_s = sc_from_limbs(s_w);
  bp256_affine_t exp_pub;
  bp256_point_t pub_std;
  bp256_point_t pub_ct;
  bp256_affine_opt_t pa_std;
  bp256_affine_opt_t pa_ct;
  bp256_sig_opt_t sig_std;
  bp256_sig_opt_t sig_ct;
  bp256_compressed_t comp;
  bp256_affine_opt_t decomp;
  bp256_uncompressed_t uncomp;
  bp256_affine_opt_t dec_uncomp;
  bp256_plain_sig_t plain;
  bp256_sig_opt_t dec_sig;

  exp_pub.x = fe_from_limbs(px_w);
  exp_pub.y = fe_from_limbs(py_w);

  if (bp256_ec_is_point_affine(exp_pub) != 1U) {
    return 1;
  }

  pub_std = bp256_ecgdsa_public_key(d);
  pub_ct = bp256_ecgdsa_public_key_ct(d);
  pa_std = bp256_ec_affinify(pub_std);
  pa_ct = bp256_ec_affinify(pub_ct);

  if (pa_std.ok != 1U || bp256_fe_eq(pa_std.pt.x, exp_pub.x) == 0U ||
      bp256_fe_eq(pa_std.pt.y, exp_pub.y) == 0U) {
    return 2;
  }
  if (pa_ct.ok != 1U || bp256_fe_eq(pa_ct.pt.x, exp_pub.x) == 0U ||
      bp256_fe_eq(pa_ct.pt.y, exp_pub.y) == 0U) {
    return 3;
  }

  sig_std = bp256_ecgdsa_sign(dig, d, k);
  sig_ct = bp256_ecgdsa_sign_ct(dig, d, k);
  if (sig_std.ok != 1U || bp256_sc_eq(sig_std.sig.r, exp_r) == 0U ||
      bp256_sc_eq(sig_std.sig.s, exp_s) == 0U) {
    return 4;
  }
  if (sig_ct.ok != 1U || bp256_sc_eq(sig_ct.sig.r, exp_r) == 0U ||
      bp256_sc_eq(sig_ct.sig.s, exp_s) == 0U) {
    return 5;
  }

  if (bp256_ecgdsa_verify(dig, sig_std.sig, pub_std) != 1U) {
    return 6;
  }
  if (bp256_ecgdsa_verify(dig, sig_ct.sig, pub_ct) != 1U) {
    return 7;
  }
  if (bp256_ecgdsa_verify(dig, sig_std.sig, bp256_ec_projectify(exp_pub)) != 1U) {
    return 8;
  }

  comp = bp256_ec_compress(exp_pub);
  decomp = bp256_ec_decompress(comp);
  if (comp.b[0] != expected_tag || decomp.ok != 1U ||
      bp256_fe_eq(decomp.pt.x, exp_pub.x) == 0U ||
      bp256_fe_eq(decomp.pt.y, exp_pub.y) == 0U) {
    return 9;
  }

  uncomp = bp256_ec_encode_uncompressed(exp_pub);
  dec_uncomp = bp256_ec_decode_uncompressed(uncomp);
  if (uncomp.b[0] != 4U || dec_uncomp.ok != 1U ||
      bp256_fe_eq(dec_uncomp.pt.x, exp_pub.x) == 0U ||
      bp256_fe_eq(dec_uncomp.pt.y, exp_pub.y) == 0U) {
    return 10;
  }

  plain = bp256_ecgdsa_sig_to_plain(sig_std.sig);
  dec_sig = bp256_ecgdsa_sig_from_plain(plain);
  if (dec_sig.ok != 1U || bp256_sc_eq(dec_sig.sig.r, exp_r) == 0U ||
      bp256_sc_eq(dec_sig.sig.s, exp_s) == 0U) {
    return 11;
  }

  *fnv = fnv1a_comp33(*fnv, comp);
  *fnv = fnv1a_uncomp65(*fnv, uncomp);
  *fnv = fnv1a_plain64(*fnv, plain);
  return 0;
}

static int check_roundtrip(bp256_bytes32_t digest, bp256_sc_t d, bp256_sc_t k,
                           uint32_t *fnv) {
  bp256_point_t pub_std = bp256_ecgdsa_public_key(d);
  bp256_point_t pub_ct = bp256_ecgdsa_public_key_ct(d);
  bp256_affine_opt_t pub_aff = bp256_ec_affinify(pub_std);
  bp256_compressed_t comp;
  bp256_affine_opt_t decomp;
  bp256_uncompressed_t uncomp;
  bp256_affine_opt_t dec_uncomp;
  bp256_sig_opt_t s_std;
  bp256_sig_opt_t s_ct;
  bp256_plain_sig_t plain;
  bp256_sig_opt_t dec_sig;
  bp256_sig_t bad_sig;

  if (!points_equal_affine(pub_std, pub_ct)) {
    return 1;
  }
  if (pub_aff.ok != 1U || bp256_ec_is_point_affine(pub_aff.pt) != 1U) {
    return 2;
  }

  comp = bp256_ec_compress(pub_aff.pt);
  decomp = bp256_ec_decompress(comp);
  if (decomp.ok != 1U || bp256_fe_eq(decomp.pt.x, pub_aff.pt.x) == 0U ||
      bp256_fe_eq(decomp.pt.y, pub_aff.pt.y) == 0U) {
    return 3;
  }

  uncomp = bp256_ec_encode_uncompressed(pub_aff.pt);
  dec_uncomp = bp256_ec_decode_uncompressed(uncomp);
  if (dec_uncomp.ok != 1U || bp256_fe_eq(dec_uncomp.pt.x, pub_aff.pt.x) == 0U ||
      bp256_fe_eq(dec_uncomp.pt.y, pub_aff.pt.y) == 0U) {
    return 4;
  }

  s_std = bp256_ecgdsa_sign(digest, d, k);
  s_ct = bp256_ecgdsa_sign_ct(digest, d, k);
  if (s_std.ok != 1U || s_ct.ok != 1U) {
    return 5;
  }
  if (bp256_sc_eq(s_std.sig.r, s_ct.sig.r) == 0U ||
      bp256_sc_eq(s_std.sig.s, s_ct.sig.s) == 0U) {
    return 6;
  }
  if (bp256_ecgdsa_verify(digest, s_std.sig, pub_std) != 1U) {
    return 7;
  }
  if (bp256_ecgdsa_verify(digest, s_ct.sig, pub_ct) != 1U) {
    return 8;
  }

  plain = bp256_ecgdsa_sig_to_plain(s_std.sig);
  dec_sig = bp256_ecgdsa_sig_from_plain(plain);
  if (dec_sig.ok != 1U || bp256_sc_eq(dec_sig.sig.r, s_std.sig.r) == 0U ||
      bp256_sc_eq(dec_sig.sig.s, s_std.sig.s) == 0U) {
    return 9;
  }

  bad_sig = s_std.sig;
  bad_sig.r = bp256_sc_add(bad_sig.r, bp256_sc_one());
  if (bp256_ecgdsa_verify(digest, bad_sig, pub_std) != 0U) {
    return 10;
  }

  *fnv = fnv1a_comp33(*fnv, comp);
  *fnv = fnv1a_plain64(*fnv, plain);
  return 0;
}

int main(void) {
  /* Manifest KAT1: even-Y public key (0x02), digest < n */
  static const uint8_t KAT1_DIGEST_B[32] = {
    0xa5U, 0x6eU, 0x21U, 0xe2U, 0xa0U, 0xbbU, 0xf2U, 0x4dU,
    0x87U, 0x17U, 0x08U, 0x23U, 0x1aU, 0x64U, 0xc5U, 0x62U,
    0xe8U, 0xbfU, 0x9aU, 0x1eU, 0xc1U, 0xdeU, 0xb6U, 0x61U,
    0x1bU, 0xb0U, 0x12U, 0x07U, 0xdfU, 0x45U, 0x33U, 0x5cU
  };
  static const uint32_t KAT1_D_W[8] = {
    0xb87d1c0dU, 0x9ca89b2aU, 0x452f4e12U, 0x8e35a3a0U,
    0xa3c59919U, 0x1d5901beU, 0xcfbe3861U, 0x048573d3U
  };
  static const uint32_t KAT1_K_W[8] = {
    0xa60d9da7U, 0xb1dc4893U, 0x853b8c97U, 0x73d6305cU,
    0xa614170cU, 0x62166831U, 0x586ec702U, 0x5f7b3be0U
  };
  static const uint32_t KAT1_R_W[8] = {
    0x9649fd9eU, 0xd7f5994dU, 0x559998d4U, 0x7c99d32dU,
    0xd9f066c0U, 0x55dc6c6bU, 0x9a0a16dcU, 0x285c09e9U
  };
  static const uint32_t KAT1_S_W[8] = {
    0x13880d87U, 0xd60087c0U, 0xad99acf4U, 0xeae7a65fU,
    0x7c203b61U, 0x36026868U, 0xfb4701caU, 0x9e37e7ddU
  };
  static const uint32_t KAT1_PX_W[8] = {
    0x63897b38U, 0x7e10aec2U, 0x3b611484U, 0xe1bb8f3dU,
    0xe6b9ccbcU, 0xafcd73c8U, 0x39300852U, 0x00c9d1bbU
  };
  static const uint32_t KAT1_PY_W[8] = {
    0x63d62ddeU, 0xba44899bU, 0xdedfaa45U, 0xe3f8abadU,
    0xdca0c8a6U, 0xb75a5324U, 0xe9358193U, 0x5b78a371U
  };

  /* Manifest KAT2: odd-Y public key (0x03), digest < n */
  static const uint8_t KAT2_DIGEST_B[32] = {
    0x4cU, 0x74U, 0x02U, 0x6fU, 0x0cU, 0x26U, 0xc2U, 0x35U,
    0x23U, 0x31U, 0xf9U, 0x7aU, 0x07U, 0x13U, 0xf2U, 0x24U,
    0xbbU, 0x66U, 0x5dU, 0x0cU, 0xcbU, 0x76U, 0x33U, 0xc7U,
    0x00U, 0xe2U, 0x83U, 0xb4U, 0x8dU, 0xb1U, 0x8cU, 0x93U
  };
  static const uint32_t KAT2_D_W[8] = {
    0x6f12f8a6U, 0x157dc7a5U, 0xe357fea4U, 0x359a0299U,
    0xab2d7a99U, 0xd0b027e6U, 0x86068e5cU, 0x4bdbbe17U
  };
  static const uint32_t KAT2_K_W[8] = {
    0x210f79e8U, 0xd5b4929dU, 0x765ca3a5U, 0xa286ddf2U,
    0x66d80c12U, 0x2e3d5854U, 0xcd5c93f9U, 0x4968fe54U
  };
  static const uint32_t KAT2_R_W[8] = {
    0xb9cb4066U, 0x4359fb18U, 0xa7817d0aU, 0xc38df7baU,
    0x53cdcf6fU, 0x9ebe3996U, 0xc056e654U, 0x341aa469U
  };
  static const uint32_t KAT2_S_W[8] = {
    0x340c2b68U, 0x48bc92cfU, 0xf67c89e1U, 0x7d1c6e85U,
    0xf9d6a01cU, 0x46543302U, 0x2b7fcd29U, 0x1801c99fU
  };
  static const uint32_t KAT2_PX_W[8] = {
    0x33025ab9U, 0x85c121fbU, 0x4ef3deb7U, 0xd91e3910U,
    0x4d248687U, 0x90ed9299U, 0x3a3e99a2U, 0x925f47bfU
  };
  static const uint32_t KAT2_PY_W[8] = {
    0x7ea588bdU, 0x40ef3058U, 0x1d798e3cU, 0xb5b45b8aU,
    0x6068bff9U, 0x6eb7b5c3U, 0x8d116879U, 0x80ee0898U
  };

  /* Manifest KAT3: SHA-256("abc"), odd-Y public key (0x03), digest >= n */
  static const uint8_t KAT3_DIGEST_B[32] = {
    0xbaU, 0x78U, 0x16U, 0xbfU, 0x8fU, 0x01U, 0xcfU, 0xeaU,
    0x41U, 0x41U, 0x40U, 0xdeU, 0x5dU, 0xaeU, 0x22U, 0x23U,
    0xb0U, 0x03U, 0x61U, 0xa3U, 0x96U, 0x17U, 0x7aU, 0x9cU,
    0xb4U, 0x10U, 0xffU, 0x61U, 0xf2U, 0x00U, 0x15U, 0xadU
  };
  static const uint32_t KAT3_D_W[8] = {
    0xe7d1fc6aU, 0x8975ae29U, 0x8db1580cU, 0xf2ac0653U,
    0xb8e247abU, 0x0ccb902fU, 0x14d78d37U, 0x3e66bd4fU
  };
  static const uint32_t KAT3_K_W[8] = {
    0xf64804c5U, 0x7bc9f0f6U, 0x71552351U, 0x23246316U,
    0x25a79fcaU, 0x4cc77ef5U, 0x48ce2d2eU, 0x050f9eb3U
  };
  static const uint32_t KAT3_R_W[8] = {
    0x24f4e46cU, 0xf0474a87U, 0x2702f2cfU, 0x2d398e9cU,
    0xc4900276U, 0xf35e50f2U, 0x23905ef9U, 0x3d988ee3U
  };
  static const uint32_t KAT3_S_W[8] = {
    0x345a60dfU, 0x09cc4155U, 0x13e5e560U, 0x20749815U,
    0xe6d242c1U, 0x7ce65c1bU, 0x54b19702U, 0x15d78ce5U
  };
  static const uint32_t KAT3_PX_W[8] = {
    0x69ba4bf4U, 0x2a01c020U, 0xc1c9b85cU, 0x21224051U,
    0xd21b8ea7U, 0x67f6b7ceU, 0x1261be87U, 0x187f2d2cU
  };
  static const uint32_t KAT3_PY_W[8] = {
    0x4799a80dU, 0xa65e5e08U, 0xacb42dd1U, 0x24c2e5d9U,
    0x388c0434U, 0x1d5c5b51U, 0x627533e2U, 0x0d850e35U
  };

  /* Manifest edge points 2G, 3G, -G and boundary scalars/field values */
  static const uint32_t G2_X_W[8] = {
    0xce13ea0eU, 0xd51a14c2U, 0x66699e37U, 0x36ef0441U,
    0x69593ac4U, 0xb55f8aa3U, 0xb5cd4f2eU, 0x743cf1b8U
  };
  static const uint32_t G2_Y_W[8] = {
    0x7eeb7cd4U, 0x892ada09U, 0x69249406U, 0x38df059fU,
    0x776529daU, 0x946fe0bbU, 0x37deba9cU, 0x36ed1633U
  };
  static const uint32_t G3_X_W[8] = {
    0x25cae39dU, 0x6b91e2adU, 0x0c0fca01U, 0xd2aa843dU,
    0xb4f6cc16U, 0xd6624c3aU, 0x7338f1d4U, 0xa8f217b7U
  };
  static const uint32_t G3_Y_W[8] = {
    0x02b74f9dU, 0x7e65cc56U, 0x89348fb7U, 0xfac10e45U,
    0x0a1b40f5U, 0x0aa2a685U, 0x7dac26bbU, 0x4b49cafcU
  };
  static const uint32_t NEGG_Y_W[8] = {
    0xf069e9e0U, 0xc3f5f355U, 0xa73891d3U, 0xabc4b110U,
    0x89226fa8U, 0xa66dc476U, 0xde13e4beU, 0x557c5fa5U
  };
  static const uint32_t P_W[8] = {
    0x1f6e5377U, 0x2013481dU, 0xd5262028U, 0x6e3bf623U,
    0x9d838d72U, 0x3e660a90U, 0xa1eea9bcU, 0xa9fb57dbU
  };
  static const uint32_t N_W[8] = {
    0x974856a7U, 0x901e0e82U, 0xb561a6f7U, 0x8c397aa3U,
    0x9d838d71U, 0x3e660a90U, 0xa1eea9bcU, 0xa9fb57dbU
  };
  static const uint32_t NM1_W[8] = {
    0x974856a6U, 0x901e0e82U, 0xb561a6f7U, 0x8c397aa3U,
    0x9d838d71U, 0x3e660a90U, 0xa1eea9bcU, 0xa9fb57dbU
  };
  static const uint32_t NP1_W[8] = {
    0x974856a8U, 0x901e0e82U, 0xb561a6f7U, 0x8c397aa3U,
    0x9d838d71U, 0x3e660a90U, 0xa1eea9bcU, 0xa9fb57dbU
  };
  static const uint32_t ALLFF_W[8] = {
    0xffffffffU, 0xffffffffU, 0xffffffffU, 0xffffffffU,
    0xffffffffU, 0xffffffffU, 0xffffffffU, 0xffffffffU
  };

  uint32_t fnv = 2166136261U;
  bp256_bytes32_t kat1_dig = bytes32_from_arr(KAT1_DIGEST_B);
  bp256_sc_t kat1_d = sc_from_limbs(KAT1_D_W);
  bp256_sc_t kat1_k = sc_from_limbs(KAT1_K_W);
  bp256_sc_t kat1_r = sc_from_limbs(KAT1_R_W);
  bp256_sc_t kat1_s = sc_from_limbs(KAT1_S_W);
  bp256_fe_t n_fe = fe_from_limbs(N_W);
  bp256_sc_t n_sc = sc_from_limbs(N_W);
  bp256_sc_t nm1_sc = sc_from_limbs(NM1_W);
  bp256_sc_t np1_sc = sc_from_limbs(NP1_W);
  bp256_sc_t allff_sc = sc_from_limbs(ALLFF_W);
  bp256_point_t G = bp256_point_G();
  bp256_point_t O = bp256_point_O();
  bp256_affine_t G_aff;
  bp256_affine_t negG_aff;
  bp256_affine_t G2_exp;
  bp256_affine_t G3_exp;

  G_aff.x = bp256_fe_gx();
  G_aff.y = bp256_fe_gy();
  negG_aff.x = G_aff.x;
  negG_aff.y = bp256_fe_neg(G_aff.y);
  G2_exp.x = fe_from_limbs(G2_X_W);
  G2_exp.y = fe_from_limbs(G2_Y_W);
  G3_exp.x = fe_from_limbs(G3_X_W);
  G3_exp.y = fe_from_limbs(G3_Y_W);

  if (bp256_ec_is_point_affine(G_aff) != 1U) {
    return 10;
  }
  if (bp256_fe_eq(negG_aff.y, fe_from_limbs(NEGG_Y_W)) == 0U) {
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
                       KAT3_PX_W, KAT3_PY_W, 3U, &fnv) != 0) {
    return 14;
  }

  /* 2. Edge keygen (d=1, d=n-1, d=0, d=n), 2G/3G, and direct RCB Alg 1 tests */
  {
    bp256_point_t pub_1 = bp256_ecgdsa_public_key(bp256_sc_one());
    bp256_point_t pub_1_ct = bp256_ecgdsa_public_key_ct(bp256_sc_one());
    bp256_point_t pub_nm1 = bp256_ecgdsa_public_key(nm1_sc);
    bp256_point_t pub_nm1_ct = bp256_ecgdsa_public_key_ct(nm1_sc);
    bp256_point_t pub_0 = bp256_ecgdsa_public_key(bp256_sc_zero());
    bp256_point_t pub_n = bp256_ecgdsa_public_key(n_sc);
    bp256_point_t pub_0_ct = bp256_ecgdsa_public_key_ct(bp256_sc_zero());
    bp256_point_t pub_n_ct = bp256_ecgdsa_public_key_ct(n_sc);

    if (!points_equal_affine(pub_1, G) || !points_equal_affine(pub_1_ct, G)) {
      return 20;
    }
    if (!points_equal_affine(pub_nm1, bp256_ec_projectify(negG_aff)) ||
        !points_equal_affine(pub_nm1_ct, bp256_ec_projectify(negG_aff))) {
      return 21;
    }
    if (bp256_ec_affinify(pub_0).ok != 0U ||
        bp256_ec_affinify(pub_n).ok != 0U ||
        bp256_ec_affinify(pub_0_ct).ok != 0U ||
        bp256_ec_affinify(pub_n_ct).ok != 0U) {
      return 22;
    }

    /* Direct Jacobian 2G and 3G checks */
    bp256_affine_opt_t a2 = bp256_ec_affinify(bp256_ec_double(G));
    bp256_affine_opt_t a3 = bp256_ec_affinify(bp256_ec_add_full(bp256_ec_double(G), G));
    if (a2.ok != 1U || bp256_fe_eq(a2.pt.x, G2_exp.x) == 0U ||
        bp256_fe_eq(a2.pt.y, G2_exp.y) == 0U) {
      return 23;
    }
    if (a3.ok != 1U || bp256_fe_eq(a3.pt.x, G3_exp.x) == 0U ||
        bp256_fe_eq(a3.pt.y, G3_exp.y) == 0U) {
      return 24;
    }

    /* Direct RCB 2016 Algorithm 1 homogeneous projective completeness checks */
    bp256_point_t O_hom;
    bp256_point_t G_hom = G;
    bp256_point_t negG_hom;
    O_hom.x = bp256_fe_zero();
    O_hom.y = bp256_fe_one();
    O_hom.z = bp256_fe_zero();
    negG_hom.x = negG_aff.x;
    negG_hom.y = negG_aff.y;
    negG_hom.z = bp256_fe_one();

    bp256_point_t r_oo = bp256_ec_rcb_add(O_hom, O_hom);
    bp256_point_t r_og = bp256_ec_rcb_add(O_hom, G_hom);
    bp256_point_t r_go = bp256_ec_rcb_add(G_hom, O_hom);
    bp256_point_t r_gg = bp256_ec_rcb_add(G_hom, G_hom);
    bp256_point_t r_gng = bp256_ec_rcb_add(G_hom, negG_hom);
    bp256_point_t r_g2g = bp256_ec_rcb_add(G_hom, r_gg);
    bp256_affine_opt_t h_og = bp256_ec_hom_to_aff(r_og);
    bp256_affine_opt_t h_go = bp256_ec_hom_to_aff(r_go);
    bp256_affine_opt_t h_gg = bp256_ec_hom_to_aff(r_gg);
    bp256_affine_opt_t h_g2g = bp256_ec_hom_to_aff(r_g2g);

    if (bp256_ec_hom_to_aff(r_oo).ok != 0U ||
        bp256_ec_hom_to_aff(r_gng).ok != 0U) {
      return 25;
    }
    if (h_og.ok != 1U || bp256_fe_eq(h_og.pt.x, G_aff.x) == 0U ||
        bp256_fe_eq(h_og.pt.y, G_aff.y) == 0U) {
      return 26;
    }
    if (h_go.ok != 1U || bp256_fe_eq(h_go.pt.x, G_aff.x) == 0U ||
        bp256_fe_eq(h_go.pt.y, G_aff.y) == 0U) {
      return 27;
    }
    if (h_gg.ok != 1U || bp256_fe_eq(h_gg.pt.x, G2_exp.x) == 0U ||
        bp256_fe_eq(h_gg.pt.y, G2_exp.y) == 0U) {
      return 28;
    }
    if (h_g2g.ok != 1U || bp256_fe_eq(h_g2g.pt.x, G3_exp.x) == 0U ||
        bp256_fe_eq(h_g2g.pt.y, G3_exp.y) == 0U) {
      return 29;
    }

    fnv = fnv1a_bytes32(fnv, bp256_fe_to_bytes(h_gg.pt.x));
    fnv = fnv1a_bytes32(fnv, bp256_fe_to_bytes(h_g2g.pt.x));
  }

  /* 3. Negative codec, verify, and sign boundary checks */
  {
    bp256_point_t pub1 = bp256_ecgdsa_public_key(kat1_d);
    bp256_point_t pub1_plus_G = bp256_ec_add_full(pub1, G);
    bp256_affine_opt_t pub1_aff = bp256_ec_affinify(pub1);
    bp256_sig_t good_sig;
    bp256_sig_t bad_sig;
    bp256_bytes32_t bad_dig;
    bp256_compressed_t bad_comp;
    bp256_uncompressed_t bad_uncomp;
    bp256_plain_sig_t bad_plain;
    bp256_bytes32_t p_bytes;
    bp256_bytes32_t n_bytes;
    uint32_t i;

    good_sig.r = kat1_r;
    good_sig.s = kat1_s;

    /* Tampered r, tampered s, tampered digest */
    bad_sig = good_sig;
    bad_sig.r = bp256_sc_add(bad_sig.r, bp256_sc_one());
    if (bp256_ecgdsa_verify(kat1_dig, bad_sig, pub1) != 0U) {
      return 30;
    }
    bad_sig = good_sig;
    bad_sig.s = bp256_sc_add(bad_sig.s, bp256_sc_one());
    if (bp256_ecgdsa_verify(kat1_dig, bad_sig, pub1) != 0U) {
      return 31;
    }
    bad_dig = kat1_dig;
    bad_dig.b[0] ^= 0x01U;
    if (bp256_ecgdsa_verify(bad_dig, good_sig, pub1) != 0U) {
      return 32;
    }
    bad_dig = kat1_dig;
    bad_dig.b[31] ^= 0x80U;
    if (bp256_ecgdsa_verify(bad_dig, good_sig, pub1) != 0U) {
      return 33;
    }

    /* Wrong pubkey, O, and off-curve pubkey */
    if (bp256_ecgdsa_verify(kat1_dig, good_sig, G) != 0U ||
        bp256_ecgdsa_verify(kat1_dig, good_sig, pub1_plus_G) != 0U ||
        bp256_ecgdsa_verify(kat1_dig, good_sig, O) != 0U) {
      return 34;
    }
    {
      bp256_affine_t off_aff = pub1_aff.pt;
      off_aff.y = bp256_fe_add(off_aff.y, bp256_fe_one());
      if (bp256_ec_is_point_affine(off_aff) != 0U) {
        return 35;
      }
      if (bp256_ecgdsa_verify(kat1_dig, good_sig, bp256_ec_projectify(off_aff)) != 0U) {
        return 36;
      }
    }

    /* r == 0, s == 0, (0,0), r >= n, s >= n */
    bad_sig.r = bp256_sc_zero();
    bad_sig.s = kat1_s;
    if (bp256_ecgdsa_verify(kat1_dig, bad_sig, pub1) != 0U) {
      return 37;
    }
    bad_sig.r = kat1_r;
    bad_sig.s = bp256_sc_zero();
    if (bp256_ecgdsa_verify(kat1_dig, bad_sig, pub1) != 0U) {
      return 38;
    }
    bad_sig.r = bp256_sc_zero();
    bad_sig.s = bp256_sc_zero();
    if (bp256_ecgdsa_verify(kat1_dig, bad_sig, pub1) != 0U) {
      return 39;
    }
    bad_sig.r = n_sc;
    bad_sig.s = kat1_s;
    if (bp256_ecgdsa_verify(kat1_dig, bad_sig, pub1) != 0U) {
      return 40;
    }
    bad_sig.r = np1_sc;
    bad_sig.s = kat1_s;
    if (bp256_ecgdsa_verify(kat1_dig, bad_sig, pub1) != 0U) {
      return 41;
    }
    bad_sig.r = allff_sc;
    bad_sig.s = kat1_s;
    if (bp256_ecgdsa_verify(kat1_dig, bad_sig, pub1) != 0U) {
      return 42;
    }
    bad_sig.r = kat1_r;
    bad_sig.s = n_sc;
    if (bp256_ecgdsa_verify(kat1_dig, bad_sig, pub1) != 0U) {
      return 43;
    }
    bad_sig.r = kat1_r;
    bad_sig.s = allff_sc;
    if (bp256_ecgdsa_verify(kat1_dig, bad_sig, pub1) != 0U) {
      return 44;
    }

    /* Sign rejections: d == 0, k == 0, d >= n, k >= n (std and CT) */
    if (bp256_ecgdsa_sign(kat1_dig, bp256_sc_zero(), kat1_k).ok != 0U ||
        bp256_ecgdsa_sign(kat1_dig, kat1_d, bp256_sc_zero()).ok != 0U ||
        bp256_ecgdsa_sign(kat1_dig, n_sc, kat1_k).ok != 0U ||
        bp256_ecgdsa_sign(kat1_dig, kat1_d, n_sc).ok != 0U ||
        bp256_ecgdsa_sign_ct(kat1_dig, bp256_sc_zero(), kat1_k).ok != 0U ||
        bp256_ecgdsa_sign_ct(kat1_dig, kat1_d, bp256_sc_zero()).ok != 0U ||
        bp256_ecgdsa_sign_ct(kat1_dig, n_sc, kat1_k).ok != 0U ||
        bp256_ecgdsa_sign_ct(kat1_dig, kat1_d, n_sc).ok != 0U) {
      return 45;
    }

    /* Point codec negative checks: invalid tag, x == p, x == 0xff..ff, off-curve */
    for (i = 0U; i < 8U; i++) {
      uint32_t wp = P_W[7U - i];
      uint32_t wn = N_W[7U - i];
      p_bytes.b[4U * i + 0U] = (uint8_t)((wp >> 24U) & 0xffU);
      p_bytes.b[4U * i + 1U] = (uint8_t)((wp >> 16U) & 0xffU);
      p_bytes.b[4U * i + 2U] = (uint8_t)((wp >> 8U) & 0xffU);
      p_bytes.b[4U * i + 3U] = (uint8_t)(wp & 0xffU);
      n_bytes.b[4U * i + 0U] = (uint8_t)((wn >> 24U) & 0xffU);
      n_bytes.b[4U * i + 1U] = (uint8_t)((wn >> 16U) & 0xffU);
      n_bytes.b[4U * i + 2U] = (uint8_t)((wn >> 8U) & 0xffU);
      n_bytes.b[4U * i + 3U] = (uint8_t)(wn & 0xffU);
    }

    bad_comp = bp256_ec_compress(G_aff);
    bad_comp.b[0] = 4U;
    if (bp256_ec_decompress(bad_comp).ok != 0U) {
      return 46;
    }
    bad_comp.b[0] = 2U;
    for (i = 0U; i < 32U; i++) {
      bad_comp.b[1U + i] = p_bytes.b[i];
    }
    if (bp256_ec_decompress(bad_comp).ok != 0U) {
      return 47;
    }

    bad_uncomp = bp256_ec_encode_uncompressed(G_aff);
    bad_uncomp.b[0] = 2U;
    if (bp256_ec_decode_uncompressed(bad_uncomp).ok != 0U) {
      return 48;
    }
    bad_uncomp = bp256_ec_encode_uncompressed(G_aff);
    bad_uncomp.b[64] ^= 0x01U;
    if (bp256_ec_decode_uncompressed(bad_uncomp).ok != 0U) {
      return 49;
    }
    bad_uncomp = bp256_ec_encode_uncompressed(G_aff);
    for (i = 0U; i < 32U; i++) {
      bad_uncomp.b[1U + i] = p_bytes.b[i];
    }
    if (bp256_ec_decode_uncompressed(bad_uncomp).ok != 0U) {
      return 50;
    }

    /* Plain 64-byte signature negative checks: r=0, s=0, r=n, s=n */
    bad_plain = bp256_ecgdsa_sig_to_plain(good_sig);
    for (i = 0U; i < 32U; i++) {
      bad_plain.b[i] = 0U;
    }
    if (bp256_ecgdsa_sig_from_plain(bad_plain).ok != 0U) {
      return 51;
    }
    bad_plain = bp256_ecgdsa_sig_to_plain(good_sig);
    for (i = 0U; i < 32U; i++) {
      bad_plain.b[32U + i] = 0U;
    }
    if (bp256_ecgdsa_sig_from_plain(bad_plain).ok != 0U) {
      return 52;
    }
    bad_plain = bp256_ecgdsa_sig_to_plain(good_sig);
    for (i = 0U; i < 32U; i++) {
      bad_plain.b[i] = n_bytes.b[i];
    }
    if (bp256_ecgdsa_sig_from_plain(bad_plain).ok != 0U) {
      return 53;
    }
    bad_plain = bp256_ecgdsa_sig_to_plain(good_sig);
    for (i = 0U; i < 32U; i++) {
      bad_plain.b[32U + i] = n_bytes.b[i];
    }
    if (bp256_ecgdsa_sig_from_plain(bad_plain).ok != 0U) {
      return 54;
    }

    /* 4. Parity across ec_mult, ec_mult_ct, and ec_twin_mult */
    {
      bp256_fe_t scalars[8];
      uint32_t idx;
      bp256_fe_t fe_zero = bp256_fe_zero();
      scalars[0] = fe_zero;
      scalars[1] = bp256_fe_one();
      scalars[2] = fe_from_u32(2U);
      scalars[3] = fe_from_u32(3U);
      scalars[4] = bp256_sc_to_fe(kat1_d);
      scalars[5] = bp256_sc_to_fe(kat1_k);
      scalars[6] = bp256_sc_to_fe(nm1_sc);
      scalars[7] = n_fe;

      for (idx = 0U; idx < 8U; idx++) {
        bp256_point_t p_std = bp256_ec_mult(scalars[idx], G);
        bp256_point_t p_ct = bp256_ec_mult_ct(scalars[idx], G);
        bp256_point_t p_tw1 = bp256_ec_twin_mult(scalars[idx], G, fe_zero, pub1);
        bp256_point_t p_tw2 = bp256_ec_twin_mult(fe_zero, pub1, scalars[idx], G);
        bp256_affine_opt_t pa = bp256_ec_affinify(p_std);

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
          if (pa.ok != 0U || bp256_fe_is_zero(p_std.z) != 1U ||
              bp256_fe_is_zero(p_ct.z) != 1U) {
            return 63;
          }
        } else {
          if (pa.ok != 1U || bp256_ec_is_point_affine(pa.pt) != 1U) {
            return 64;
          }
          if (idx == 6U) {
            if (bp256_fe_eq(pa.pt.x, negG_aff.x) == 0U ||
                bp256_fe_eq(pa.pt.y, negG_aff.y) == 0U) {
              return 65;
            }
          }
          fnv = fnv1a_bytes32(fnv, bp256_fe_to_bytes(pa.pt.x));
        }
      }

      /* Twin-mult linearity check: [a]G + [b]P'_A == [a + b * d^(-1) mod n]G */
      {
        bp256_sc_t a_sc = sc_from_u32(3U);
        bp256_sc_t b_sc = sc_from_u32(2U);
        bp256_sc_t d_inv = bp256_sc_inv(kat1_d);
        bp256_sc_t comb1 = bp256_sc_add(a_sc, bp256_sc_mul(b_sc, d_inv));
        bp256_point_t lhs1 = bp256_ec_twin_mult(bp256_sc_to_fe(a_sc), G,
                                                bp256_sc_to_fe(b_sc), pub1);
        bp256_point_t rhs1 = bp256_ec_mult(bp256_sc_to_fe(comb1), G);
        bp256_sc_t comb2 = bp256_sc_add(kat1_k, bp256_sc_mul(kat1_d, d_inv));
        bp256_point_t lhs2 = bp256_ec_twin_mult(bp256_sc_to_fe(kat1_k), G,
                                                bp256_sc_to_fe(kat1_d), pub1);
        bp256_point_t rhs2 = bp256_ec_mult_ct(bp256_sc_to_fe(comb2), G);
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
    bp256_bytes32_t dig_zero;
    bp256_bytes32_t dig_ff;
    bp256_bytes32_t dig_seq;
    uint32_t i;

    for (i = 0U; i < 32U; i++) {
      dig_zero.b[i] = 0x00U;
      dig_ff.b[i] = 0xffU;
      dig_seq.b[i] = (uint8_t)(i * 7U + 3U);
    }

    if (check_roundtrip(dig_zero, bp256_sc_one(), bp256_sc_one(), &fnv) != 0) {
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
