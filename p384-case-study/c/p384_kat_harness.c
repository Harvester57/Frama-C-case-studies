/* Standalone zero-dependency ISO C99 KAT & parity harness for NIST P-384 ECDSA.
 *
 * Verifies:
 *   1. NSA Foundation algorithms/ECDSA/tests/p384.cry KAT vector:
 *      - private_to_public & private_to_public_ct against expected Q = (Qx, Qy)
 *      - p384_ecdsa_sign_digest & p384_ecdsa_sign_digest_ct against expected (r, s)
 *      - p384_ecdsa_verify_digest on Q_std, Q_ct, and projectified Q
 *      - SEC 1 point compress/decompress round-trip on Q, G, -G, and invalid tags
 *   2. Invalid / forged / boundary vectors:
 *      - tampered r, tampered s, tampered digest, tampered Q
 *      - r == 0, s == 0, (r, s) == (0, 0) (catches zero-signature guard bypass)
 *      - non-canonical r >= n and s >= n (n, n+1, 2^384-1)
 *      - Q = O (point at infinity)
 *      - generator order [n]G = O (standard and CT)
 *      - sign rejection on d == 0 or k == 0 (standard and CT)
 *   3. Bit-exact affine parity across p384_ec_mult, p384_ec_mult_ct, and
 *      p384_ec_twin_mult on scalars {0, 1, 2, 3, d, k, n-1, n} plus linear
 *      combinations [a]G + [b]Q = [a + b*d mod n]G.
 *   4. Deterministic sign/verify & compress/decompress round-trips across
 *      boundary keys, nonces, and digests (including 0x00..00 and 0xFF..FF > n).
 *
 * Emits a deterministic 32-bit FNV-1a hex digest (%08x\n) via putchar and exits
 * 0 iff every check passes.
 */
#include <stdint.h>
#include "p384_ecdsa_spec.h"

extern int putchar(int c);

static p384_fe_t fe_from_limbs(const uint32_t w[12]) {
  p384_fe_t a;
  uint32_t i;
  for (i = 0U; i < 12U; i++) {
    a.w[i] = w[i];
  }
  return a;
}

static p384_sc_t sc_from_limbs(const uint32_t w[12]) {
  p384_sc_t a;
  uint32_t i;
  for (i = 0U; i < 12U; i++) {
    a.w[i] = w[i];
  }
  return a;
}

static p384_fe_t fe_from_u32(uint32_t v) {
  p384_fe_t a = p384_fe_zero();
  a.w[0] = v;
  return a;
}

static p384_sc_t sc_from_u32(uint32_t v) {
  p384_sc_t a = p384_sc_zero();
  a.w[0] = v;
  return a;
}

static p384_bytes48_t bytes48_from_arr(const uint8_t b[48]) {
  p384_bytes48_t m;
  uint32_t i;
  for (i = 0U; i < 48U; i++) {
    m.b[i] = b[i];
  }
  return m;
}

static uint32_t fnv1a_byte(uint32_t h, uint8_t x) {
  return (h ^ (uint32_t)x) * 16777619U;
}

static uint32_t fnv1a_bytes48(uint32_t h, p384_bytes48_t m) {
  uint32_t i;
  for (i = 0U; i < 48U; i++) {
    h = fnv1a_byte(h, m.b[i]);
  }
  return h;
}

static uint32_t fnv1a_comp49(uint32_t h, p384_compressed_t c) {
  uint32_t i;
  for (i = 0U; i < 49U; i++) {
    h = fnv1a_byte(h, c.b[i]);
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

static int points_equal_affine(p384_point_t A, p384_point_t B) {
  p384_affine_opt_t a = p384_ec_affinify(A);
  p384_affine_opt_t b = p384_ec_affinify(B);
  if (a.ok != b.ok) {
    return 0;
  }
  if (a.ok == 0U) {
    return 1;
  }
  return (p384_fe_eq(a.pt.x, b.pt.x) != 0U) &&
         (p384_fe_eq(a.pt.y, b.pt.y) != 0U);
}

static int check_roundtrip(p384_bytes48_t digest, p384_sc_t d, p384_sc_t k,
                           uint32_t *fnv) {
  p384_point_t Q_std = p384_private_to_public(d);
  p384_point_t Q_ct = p384_private_to_public_ct(d);
  p384_affine_opt_t Q_aff = p384_ec_affinify(Q_std);
  p384_compressed_t comp;
  p384_affine_opt_t decomp;
  p384_sig_opt_t s_std;
  p384_sig_opt_t s_ct;
  p384_sig_t bad_sig;

  if (!points_equal_affine(Q_std, Q_ct)) {
    return 1;
  }
  if (Q_aff.ok != 1U) {
    return 2;
  }
  if (p384_ec_is_point_affine(Q_aff.pt) != 1U) {
    return 3;
  }

  comp = p384_ec_compress(Q_aff.pt);
  decomp = p384_ec_decompress(comp);
  if (decomp.ok != 1U ||
      p384_fe_eq(decomp.pt.x, Q_aff.pt.x) == 0U ||
      p384_fe_eq(decomp.pt.y, Q_aff.pt.y) == 0U) {
    return 4;
  }

  s_std = p384_ecdsa_sign_digest(digest, d, k);
  s_ct = p384_ecdsa_sign_digest_ct(digest, d, k);
  if (s_std.ok != 1U || s_ct.ok != 1U) {
    return 5;
  }
  if (p384_sc_eq(s_std.sig.r, s_ct.sig.r) == 0U ||
      p384_sc_eq(s_std.sig.s, s_ct.sig.s) == 0U) {
    return 6;
  }
  if (p384_ecdsa_verify_digest(digest, s_std.sig, Q_std) != 1U) {
    return 7;
  }
  if (p384_ecdsa_verify_digest(digest, s_ct.sig, Q_ct) != 1U) {
    return 8;
  }

  bad_sig = s_std.sig;
  bad_sig.r = p384_sc_add(bad_sig.r, p384_sc_one());
  if (p384_ecdsa_verify_digest(digest, bad_sig, Q_std) != 0U) {
    return 9;
  }

  *fnv = fnv1a_comp49(*fnv, comp);
  *fnv = fnv1a_bytes48(*fnv, p384_sc_to_bytes(s_std.sig.r));
  *fnv = fnv1a_bytes48(*fnv, p384_sc_to_bytes(s_std.sig.s));
  return 0;
}

int main(void) {
  /* Precomputed SHA-384(M) and expected values from Foundation tests/p384.cry */
  static const uint8_t KAT_DIGEST_B[48] = {
    0x31U, 0xa4U, 0x52U, 0xd6U, 0x16U, 0x4dU, 0x90U, 0x4bU,
    0xb5U, 0x72U, 0x4cU, 0x87U, 0x82U, 0x80U, 0x23U, 0x1eU,
    0xaeU, 0x70U, 0x5cU, 0x29U, 0xceU, 0x9dU, 0x4bU, 0xc7U,
    0xd5U, 0x8eU, 0x02U, 0x0eU, 0x10U, 0x85U, 0xf1U, 0x7eU,
    0xebU, 0xccU, 0x1aU, 0x38U, 0xf0U, 0xedU, 0x0bU, 0xf2U,
    0xb3U, 0x44U, 0xd8U, 0x1fU, 0xbdU, 0x89U, 0x68U, 0x25U
  };
  static const uint32_t KAT_D_W[12] = {
    0xb080ac97U, 0x29449f4fU, 0xccbce3bcU, 0x952f5db7U,
    0xbdf45ec2U, 0x0da41e6cU, 0x82d52e37U, 0x46a82844U,
    0xdb3e4b3fU, 0x182d6261U, 0x8df14324U, 0x201b432dU
  };
  static const uint32_t KAT_K_W[12] = {
    0x25c9c771U, 0x17c81e1fU, 0xe5bf97f9U, 0x8885e16cU,
    0xa25283dbU, 0x76a00f58U, 0x5ce28c66U, 0xdf9ded6eU,
    0x6646fa34U, 0xf733c6e1U, 0x5978e090U, 0xdcedabf8U
  };
  static const uint32_t KAT_R_W[12] = {
    0x9b946e32U, 0x9e1ddfe6U, 0x14ecf18fU, 0xf251609dU,
    0xd755c1d6U, 0x54542b0eU, 0x0da84fffU, 0x1e4235cdU,
    0x004b091aU, 0x106177efU, 0x51bad008U, 0x50835a92U
  };
  static const uint32_t KAT_S_W[12] = {
    0xa6a89721U, 0x4a592c00U, 0xe61f426aU, 0xc92eb222U,
    0xdb195fdcU, 0x8b14464fU, 0xe404be51U, 0x14611cbdU,
    0x24558303U, 0x46e8d3bfU, 0x0c6463b6U, 0x0475f3d3U
  };
  static const uint32_t KAT_QX_W[12] = {
    0x23013dbfU, 0xc56bf341U, 0x97d942a3U, 0x1bfc3c3eU,
    0x932fcac1U, 0x4229d6e1U, 0xd7678cceU, 0x7d0f2fcaU,
    0x0177ca5fU, 0xd0328588U, 0xfb5de342U, 0xc2b47944U
  };
  static const uint32_t KAT_QY_W[12] = {
    0xf7620c2dU, 0x6c44a81cU, 0x672df95dU, 0x4a36d4a0U,
    0xa855b775U, 0xfd35fbf3U, 0x8aee81c5U, 0x6a758ae5U,
    0x519616a7U, 0xeda0743cU, 0xa8223866U, 0x37257906U
  };
  static const uint32_t KAT_N_W[12] = {
    0xccc52973U, 0xecec196aU, 0x48b0a77aU, 0x581a0db2U,
    0xf4372ddfU, 0xc7634d81U, 0xffffffffU, 0xffffffffU,
    0xffffffffU, 0xffffffffU, 0xffffffffU, 0xffffffffU
  };
  static const uint32_t KAT_NM1_W[12] = {
    0xccc52972U, 0xecec196aU, 0x48b0a77aU, 0x581a0db2U,
    0xf4372ddfU, 0xc7634d81U, 0xffffffffU, 0xffffffffU,
    0xffffffffU, 0xffffffffU, 0xffffffffU, 0xffffffffU
  };
  static const uint32_t KAT_NP1_W[12] = {
    0xccc52974U, 0xecec196aU, 0x48b0a77aU, 0x581a0db2U,
    0xf4372ddfU, 0xc7634d81U, 0xffffffffU, 0xffffffffU,
    0xffffffffU, 0xffffffffU, 0xffffffffU, 0xffffffffU
  };
  static const uint32_t KAT_ALLFF_W[12] = {
    0xffffffffU, 0xffffffffU, 0xffffffffU, 0xffffffffU,
    0xffffffffU, 0xffffffffU, 0xffffffffU, 0xffffffffU,
    0xffffffffU, 0xffffffffU, 0xffffffffU, 0xffffffffU
  };

  uint32_t fnv = 2166136261U;
  p384_bytes48_t kat_digest = bytes48_from_arr(KAT_DIGEST_B);
  p384_sc_t kat_d = sc_from_limbs(KAT_D_W);
  p384_sc_t kat_k = sc_from_limbs(KAT_K_W);
  p384_sc_t kat_r = sc_from_limbs(KAT_R_W);
  p384_sc_t kat_s = sc_from_limbs(KAT_S_W);
  p384_fe_t kat_qx = fe_from_limbs(KAT_QX_W);
  p384_fe_t kat_qy = fe_from_limbs(KAT_QY_W);
  p384_fe_t n_fe = fe_from_limbs(KAT_N_W);
  p384_sc_t n_sc = sc_from_limbs(KAT_N_W);
  p384_sc_t nm1_sc = sc_from_limbs(KAT_NM1_W);
  p384_sc_t np1_sc = sc_from_limbs(KAT_NP1_W);
  p384_sc_t allff_sc = sc_from_limbs(KAT_ALLFF_W);
  p384_point_t G = p384_point_G();
  p384_point_t O = p384_point_O();
  p384_affine_t G_aff;
  p384_affine_t negG_aff;
  p384_affine_t Q_expected;
  p384_affine_t bad_aff;

  G_aff.x = p384_fe_gx();
  G_aff.y = p384_fe_gy();
  negG_aff.x = G_aff.x;
  negG_aff.y = p384_fe_neg(G_aff.y);
  Q_expected.x = kat_qx;
  Q_expected.y = kat_qy;

  /* 1. Foundation tests/p384.cry KAT vector */
  {
    p384_point_t Q_std = p384_private_to_public(kat_d);
    p384_point_t Q_ct = p384_private_to_public_ct(kat_d);
    p384_affine_opt_t Qa_std = p384_ec_affinify(Q_std);
    p384_affine_opt_t Qa_ct = p384_ec_affinify(Q_ct);
    p384_sig_opt_t sig_std = p384_ecdsa_sign_digest(kat_digest, kat_d, kat_k);
    p384_sig_opt_t sig_ct = p384_ecdsa_sign_digest_ct(kat_digest, kat_d, kat_k);
    p384_compressed_t cQ;
    p384_compressed_t cG;
    p384_compressed_t cNegG;
    p384_compressed_t cBad;
    p384_affine_opt_t dQ;
    p384_affine_opt_t dG;
    p384_affine_opt_t dNegG;

    if (p384_ec_is_point_affine(G_aff) != 1U) {
      return 10;
    }
    if (p384_ec_is_point_affine(Q_expected) != 1U) {
      return 11;
    }
    bad_aff = Q_expected;
    bad_aff.y = p384_fe_add(bad_aff.y, p384_fe_one());
    if (p384_ec_is_point_affine(bad_aff) != 0U) {
      return 12;
    }

    if (Qa_std.ok != 1U ||
        p384_fe_eq(Qa_std.pt.x, kat_qx) == 0U ||
        p384_fe_eq(Qa_std.pt.y, kat_qy) == 0U) {
      return 13;
    }
    if (Qa_ct.ok != 1U ||
        p384_fe_eq(Qa_ct.pt.x, kat_qx) == 0U ||
        p384_fe_eq(Qa_ct.pt.y, kat_qy) == 0U) {
      return 14;
    }

    if (sig_std.ok != 1U ||
        p384_sc_eq(sig_std.sig.r, kat_r) == 0U ||
        p384_sc_eq(sig_std.sig.s, kat_s) == 0U) {
      return 15;
    }
    if (sig_ct.ok != 1U ||
        p384_sc_eq(sig_ct.sig.r, kat_r) == 0U ||
        p384_sc_eq(sig_ct.sig.s, kat_s) == 0U) {
      return 16;
    }

    if (p384_ecdsa_verify_digest(kat_digest, sig_std.sig, Q_std) != 1U) {
      return 17;
    }
    if (p384_ecdsa_verify_digest(kat_digest, sig_ct.sig, Q_ct) != 1U) {
      return 18;
    }
    if (p384_ecdsa_verify_digest(kat_digest, sig_std.sig,
                                 p384_ec_projectify(Q_expected)) != 1U) {
      return 19;
    }

    /* SEC 1 point compression & decompression round-trips (even & odd y) */
    cQ = p384_ec_compress(Q_expected);
    dQ = p384_ec_decompress(cQ);
    if (cQ.b[0] != 3U || dQ.ok != 1U ||
        p384_fe_eq(dQ.pt.x, kat_qx) == 0U ||
        p384_fe_eq(dQ.pt.y, kat_qy) == 0U) {
      return 20;
    }

    cG = p384_ec_compress(G_aff);
    dG = p384_ec_decompress(cG);
    if (dG.ok != 1U ||
        p384_fe_eq(dG.pt.x, G_aff.x) == 0U ||
        p384_fe_eq(dG.pt.y, G_aff.y) == 0U) {
      return 21;
    }

    cNegG = p384_ec_compress(negG_aff);
    dNegG = p384_ec_decompress(cNegG);
    if (cNegG.b[0] == cG.b[0] || dNegG.ok != 1U ||
        p384_fe_eq(dNegG.pt.x, negG_aff.x) == 0U ||
        p384_fe_eq(dNegG.pt.y, negG_aff.y) == 0U) {
      return 22;
    }

    cBad = cQ;
    cBad.b[0] = 4U;
    if (p384_ec_decompress(cBad).ok != 0U) {
      return 23;
    }

    fnv = fnv1a_bytes48(fnv, p384_fe_to_bytes(Qa_std.pt.x));
    fnv = fnv1a_bytes48(fnv, p384_fe_to_bytes(Qa_std.pt.y));
    fnv = fnv1a_bytes48(fnv, p384_sc_to_bytes(sig_std.sig.r));
    fnv = fnv1a_bytes48(fnv, p384_sc_to_bytes(sig_std.sig.s));
    fnv = fnv1a_comp49(fnv, cQ);
    fnv = fnv1a_comp49(fnv, cG);
    fnv = fnv1a_comp49(fnv, cNegG);

    /* 2. Invalid / tampered / forged / boundary vectors */
    {
      p384_sig_t bad_sig;
      p384_bytes48_t bad_dig;
      p384_point_t Q_plus_G = p384_ec_full_add(Q_std, G);

      /* Tampered r */
      bad_sig = sig_std.sig;
      bad_sig.r = p384_sc_add(bad_sig.r, p384_sc_one());
      if (p384_ecdsa_verify_digest(kat_digest, bad_sig, Q_std) != 0U) {
        return 30;
      }

      /* Tampered s */
      bad_sig = sig_std.sig;
      bad_sig.s = p384_sc_add(bad_sig.s, p384_sc_one());
      if (p384_ecdsa_verify_digest(kat_digest, bad_sig, Q_std) != 0U) {
        return 31;
      }

      /* Tampered digest (MSB and LSB) */
      bad_dig = kat_digest;
      bad_dig.b[0] ^= 0x01U;
      if (p384_ecdsa_verify_digest(bad_dig, sig_std.sig, Q_std) != 0U) {
        return 32;
      }
      bad_dig = kat_digest;
      bad_dig.b[47] ^= 0x80U;
      if (p384_ecdsa_verify_digest(bad_dig, sig_std.sig, Q_std) != 0U) {
        return 33;
      }

      /* Tampered Q and Q = O */
      if (p384_ecdsa_verify_digest(kat_digest, sig_std.sig, G) != 0U) {
        return 34;
      }
      if (p384_ecdsa_verify_digest(kat_digest, sig_std.sig, Q_plus_G) != 0U) {
        return 35;
      }
      if (p384_ecdsa_verify_digest(kat_digest, sig_std.sig, O) != 0U) {
        return 36;
      }

      /* Explicit r == 0, s == 0, and (0, 0) rejection checks */
      bad_sig.r = p384_sc_zero();
      bad_sig.s = kat_s;
      if (p384_ecdsa_verify_digest(kat_digest, bad_sig, Q_std) != 0U) {
        return 37;
      }
      bad_sig.r = kat_r;
      bad_sig.s = p384_sc_zero();
      if (p384_ecdsa_verify_digest(kat_digest, bad_sig, Q_std) != 0U) {
        return 38;
      }
      bad_sig.r = p384_sc_zero();
      bad_sig.s = p384_sc_zero();
      if (p384_ecdsa_verify_digest(kat_digest, bad_sig, Q_std) != 0U) {
        return 39;
      }

      /* Non-canonical r >= n and s >= n */
      bad_sig.r = n_sc;
      bad_sig.s = kat_s;
      if (p384_ecdsa_verify_digest(kat_digest, bad_sig, Q_std) != 0U) {
        return 40;
      }
      bad_sig.r = np1_sc;
      bad_sig.s = kat_s;
      if (p384_ecdsa_verify_digest(kat_digest, bad_sig, Q_std) != 0U) {
        return 41;
      }
      bad_sig.r = allff_sc;
      bad_sig.s = kat_s;
      if (p384_ecdsa_verify_digest(kat_digest, bad_sig, Q_std) != 0U) {
        return 42;
      }
      bad_sig.r = kat_r;
      bad_sig.s = n_sc;
      if (p384_ecdsa_verify_digest(kat_digest, bad_sig, Q_std) != 0U) {
        return 43;
      }
      bad_sig.r = kat_r;
      bad_sig.s = np1_sc;
      if (p384_ecdsa_verify_digest(kat_digest, bad_sig, Q_std) != 0U) {
        return 44;
      }
      bad_sig.r = kat_r;
      bad_sig.s = allff_sc;
      if (p384_ecdsa_verify_digest(kat_digest, bad_sig, Q_std) != 0U) {
        return 45;
      }

      /* Sign rejection on d == 0 or k == 0 (std and CT) */
      if (p384_ecdsa_sign_digest(kat_digest, p384_sc_zero(), kat_k).ok != 0U ||
          p384_ecdsa_sign_digest(kat_digest, kat_d, p384_sc_zero()).ok != 0U ||
          p384_ecdsa_sign_digest_ct(kat_digest, p384_sc_zero(), kat_k).ok != 0U ||
          p384_ecdsa_sign_digest_ct(kat_digest, kat_d, p384_sc_zero()).ok != 0U) {
        return 46;
      }
    }

    /* 3. Parity across ec_mult, ec_mult_ct, and ec_twin_mult on {0,1,2,3,d,k,n-1,n} */
    {
      p384_fe_t scalars[8];
      uint32_t idx;
      p384_fe_t fe_zero = p384_fe_zero();
      scalars[0] = fe_zero;
      scalars[1] = p384_fe_one();
      scalars[2] = fe_from_u32(2U);
      scalars[3] = fe_from_u32(3U);
      scalars[4] = p384_sc_to_fe(kat_d);
      scalars[5] = p384_sc_to_fe(kat_k);
      scalars[6] = p384_sc_to_fe(nm1_sc);
      scalars[7] = n_fe;

      for (idx = 0U; idx < 8U; idx++) {
        p384_point_t p_std = p384_ec_mult(scalars[idx], G);
        p384_point_t p_ct = p384_ec_mult_ct(scalars[idx], G);
        p384_point_t p_tw1 = p384_ec_twin_mult(scalars[idx], G, fe_zero, Q_std);
        p384_point_t p_tw2 = p384_ec_twin_mult(fe_zero, Q_std, scalars[idx], G);
        p384_affine_opt_t pa = p384_ec_affinify(p_std);

        if (!points_equal_affine(p_std, p_ct)) {
          return 50;
        }
        if (!points_equal_affine(p_std, p_tw1)) {
          return 51;
        }
        if (!points_equal_affine(p_std, p_tw2)) {
          return 52;
        }

        if (idx == 0U || idx == 7U) {
          /* [0]G = O and [n]G = O */
          if (pa.ok != 0U || p384_fe_is_zero(p_std.z) != 1U ||
              p384_fe_is_zero(p_ct.z) != 1U) {
            return 53;
          }
        } else {
          if (pa.ok != 1U || p384_ec_is_point_affine(pa.pt) != 1U) {
            return 54;
          }
          if (idx == 6U) {
            /* [n - 1]G == -G */
            if (p384_fe_eq(pa.pt.x, negG_aff.x) == 0U ||
                p384_fe_eq(pa.pt.y, negG_aff.y) == 0U) {
              return 55;
            }
          }
          fnv = fnv1a_bytes48(fnv, p384_fe_to_bytes(pa.pt.x));
        }
      }

      /* Non-trivial twin-mult check: [a]G + [b]Q == [a + b*d mod n]G */
      {
        p384_sc_t a_sc = sc_from_u32(3U);
        p384_sc_t b_sc = sc_from_u32(2U);
        p384_sc_t comb1 = p384_sc_add(a_sc, p384_sc_mul(b_sc, kat_d));
        p384_point_t lhs1 = p384_ec_twin_mult(p384_sc_to_fe(a_sc), G,
                                              p384_sc_to_fe(b_sc), Q_std);
        p384_point_t rhs1 = p384_ec_mult(p384_sc_to_fe(comb1), G);
        p384_sc_t comb2 = p384_sc_add(kat_k, p384_sc_mul(kat_d, kat_d));
        p384_point_t lhs2 = p384_ec_twin_mult(p384_sc_to_fe(kat_k), G,
                                              p384_sc_to_fe(kat_d), Q_std);
        p384_point_t rhs2 = p384_ec_mult_ct(p384_sc_to_fe(comb2), G);
        if (!points_equal_affine(lhs1, rhs1)) {
          return 56;
        }
        if (!points_equal_affine(lhs2, rhs2)) {
          return 57;
        }
      }
    }
  }

  /* 4. Additional deterministic sign/verify & compress/decompress round-trips */
  {
    p384_bytes48_t dig_zero;
    p384_bytes48_t dig_ff;
    p384_bytes48_t dig_seq;
    uint32_t i;

    for (i = 0U; i < 48U; i++) {
      dig_zero.b[i] = 0x00U;
      dig_ff.b[i] = 0xffU;
      dig_seq.b[i] = (uint8_t)(i * 5U + 1U);
    }

    if (check_roundtrip(dig_zero, p384_sc_one(), p384_sc_one(), &fnv) != 0) {
      return 60;
    }
    if (check_roundtrip(dig_ff, nm1_sc, nm1_sc, &fnv) != 0) {
      return 61;
    }
    if (check_roundtrip(dig_seq, sc_from_u32(7U), kat_k, &fnv) != 0) {
      return 62;
    }
    if (check_roundtrip(dig_ff, kat_d, sc_from_u32(2U), &fnv) != 0) {
      return 63;
    }
  }

  emit_hex32(fnv);
  return 0;
}
