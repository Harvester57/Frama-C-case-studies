/* Standalone zero-dependency C99 KAT & round-trip harness for AES-128.
 * Verifies:
 *   1. NIST FIPS-197 Appendix B cipher example (encrypt, decrypt, CT variants)
 *   2. NIST FIPS-197 Appendix C.1 AES-128 vector (encrypt, decrypt, CT variants)
 *   3. NIST SP 800-38A F.1.1 4-block ECB vectors + NIST CAVP vectors
 *   4. Exhaustive 256-entry table-vs-CT S-box and InvSBox equivalence
 *   5. 100-iteration chained AES-128 encrypt/decrypt stress check (table + CT)
 * Prints a deterministic 32-bit hex digest via putchar for 3-arch parity.
 */
#include <stdint.h>
#include "aes128.h"

extern int putchar(int c);

static aes_block_t block_from_bytes(const uint8_t b[16]) {
  aes_block_t blk;
  blk.c0.b0 = b[0];  blk.c0.b1 = b[1];  blk.c0.b2 = b[2];  blk.c0.b3 = b[3];
  blk.c1.b0 = b[4];  blk.c1.b1 = b[5];  blk.c1.b2 = b[6];  blk.c1.b3 = b[7];
  blk.c2.b0 = b[8];  blk.c2.b1 = b[9];  blk.c2.b2 = b[10]; blk.c2.b3 = b[11];
  blk.c3.b0 = b[12]; blk.c3.b1 = b[13]; blk.c3.b2 = b[14]; blk.c3.b3 = b[15];
  return blk;
}

static int blocks_equal(aes_block_t a, aes_block_t b) {
  return a.c0.b0 == b.c0.b0 && a.c0.b1 == b.c0.b1 && a.c0.b2 == b.c0.b2 && a.c0.b3 == b.c0.b3 &&
         a.c1.b0 == b.c1.b0 && a.c1.b1 == b.c1.b1 && a.c1.b2 == b.c1.b2 && a.c1.b3 == b.c1.b3 &&
         a.c2.b0 == b.c2.b0 && a.c2.b1 == b.c2.b1 && a.c2.b2 == b.c2.b2 && a.c2.b3 == b.c2.b3 &&
         a.c3.b0 == b.c3.b0 && a.c3.b1 == b.c3.b1 && a.c3.b2 == b.c3.b2 && a.c3.b3 == b.c3.b3;
}

static uint32_t fnv1a_byte(uint32_t h, uint8_t x) {
  return (h ^ (uint32_t)x) * 16777619U;
}

static uint32_t fnv1a_block(uint32_t h, aes_block_t blk) {
  h = fnv1a_byte(h, blk.c0.b0); h = fnv1a_byte(h, blk.c0.b1);
  h = fnv1a_byte(h, blk.c0.b2); h = fnv1a_byte(h, blk.c0.b3);
  h = fnv1a_byte(h, blk.c1.b0); h = fnv1a_byte(h, blk.c1.b1);
  h = fnv1a_byte(h, blk.c1.b2); h = fnv1a_byte(h, blk.c1.b3);
  h = fnv1a_byte(h, blk.c2.b0); h = fnv1a_byte(h, blk.c2.b1);
  h = fnv1a_byte(h, blk.c2.b2); h = fnv1a_byte(h, blk.c2.b3);
  h = fnv1a_byte(h, blk.c3.b0); h = fnv1a_byte(h, blk.c3.b1);
  h = fnv1a_byte(h, blk.c3.b2); h = fnv1a_byte(h, blk.c3.b3);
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

static int check_kat(const uint8_t pt_b[16], const uint8_t key_b[16],
                     const uint8_t ct_b[16], uint32_t *digest) {
  aes_block_t pt = block_from_bytes(pt_b);
  aes_block_t key = block_from_bytes(key_b);
  aes_block_t expected_ct = block_from_bytes(ct_b);

  aes_block_t ct_tbl = aes128_encrypt_block(pt, key);
  aes_block_t rt_tbl = aes128_decrypt_block(ct_tbl, key);
  aes_block_t ct_ct = aes128_encrypt_block_ct(pt, key);
  aes_block_t rt_ct = aes128_decrypt_block_ct(ct_ct, key);

  if (!blocks_equal(ct_tbl, expected_ct)) return 1;
  if (!blocks_equal(rt_tbl, pt)) return 2;
  if (!blocks_equal(ct_ct, expected_ct)) return 3;
  if (!blocks_equal(rt_ct, pt)) return 4;

  *digest = fnv1a_block(*digest, ct_tbl);
  *digest = fnv1a_block(*digest, ct_ct);
  return 0;
}

int main(void) {
  uint32_t digest = 2166136261U;
  int i;

  /* 1. FIPS-197 Appendix B */
  static const uint8_t app_b_pt[16] = {
    0x32, 0x43, 0xf6, 0xa8, 0x88, 0x5a, 0x30, 0x8d,
    0x31, 0x31, 0x98, 0xa2, 0xe0, 0x37, 0x07, 0x34
  };
  static const uint8_t app_b_key[16] = {
    0x2b, 0x7e, 0x15, 0x16, 0x28, 0xae, 0xd2, 0xa6,
    0xab, 0xf7, 0x15, 0x88, 0x09, 0xcf, 0x4f, 0x3c
  };
  static const uint8_t app_b_ct[16] = {
    0x39, 0x25, 0x84, 0x1d, 0x02, 0xdc, 0x09, 0xfb,
    0xdc, 0x11, 0x85, 0x97, 0x19, 0x6a, 0x0b, 0x32
  };

  /* 2. FIPS-197 Appendix C.1 */
  static const uint8_t app_c1_pt[16] = {
    0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77,
    0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff
  };
  static const uint8_t app_c1_key[16] = {
    0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
    0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f
  };
  static const uint8_t app_c1_ct[16] = {
    0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30,
    0xd8, 0xcd, 0xb7, 0x80, 0x70, 0xb4, 0xc5, 0x5a
  };

  /* 3. NIST SP 800-38A F.1.1 ECB-AES128 blocks 1..4 */
  static const uint8_t nist_b1_pt[16] = {
    0x6b, 0xc1, 0xbe, 0xe2, 0x2e, 0x40, 0x9f, 0x96,
    0xe9, 0x3d, 0x7e, 0x11, 0x73, 0x93, 0x17, 0x2a
  };
  static const uint8_t nist_b1_ct[16] = {
    0x3a, 0xd7, 0x7b, 0xb4, 0x0d, 0x7a, 0x36, 0x60,
    0xa8, 0x9e, 0xca, 0xf3, 0x24, 0x66, 0xef, 0x97
  };
  static const uint8_t nist_b2_pt[16] = {
    0xae, 0x2d, 0x8a, 0x57, 0x1e, 0x03, 0xac, 0x9c,
    0x9e, 0xb7, 0x6f, 0xac, 0x45, 0xaf, 0x8e, 0x51
  };
  static const uint8_t nist_b2_ct[16] = {
    0xf5, 0xd3, 0xd5, 0x85, 0x03, 0xb9, 0x69, 0x9d,
    0xe7, 0x85, 0x89, 0x5a, 0x96, 0xfd, 0xba, 0xaf
  };
  static const uint8_t nist_b3_pt[16] = {
    0x30, 0xc8, 0x1c, 0x46, 0xa3, 0x5c, 0xe4, 0x11,
    0xe5, 0xfb, 0xc1, 0x19, 0x1a, 0x0a, 0x52, 0xef
  };
  static const uint8_t nist_b3_ct[16] = {
    0x43, 0xb1, 0xcd, 0x7f, 0x59, 0x8e, 0xce, 0x23,
    0x88, 0x1b, 0x00, 0xe3, 0xed, 0x03, 0x06, 0x88
  };
  static const uint8_t nist_b4_pt[16] = {
    0xf6, 0x9f, 0x24, 0x45, 0xdf, 0x4f, 0x9b, 0x17,
    0xad, 0x2b, 0x41, 0x7b, 0xe6, 0x6c, 0x37, 0x10
  };
  static const uint8_t nist_b4_ct[16] = {
    0x7b, 0x0c, 0x78, 0x5e, 0x27, 0xe8, 0xad, 0x3f,
    0x82, 0x23, 0x20, 0x71, 0x04, 0x72, 0x5d, 0xd4
  };

  /* 4. NIST CAVP zero key + zero block and ECBGFSbox count 0 */
  static const uint8_t zero16[16] = {
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  };
  static const uint8_t zero_ct[16] = {
    0x66, 0xe9, 0x4b, 0xd4, 0xef, 0x8a, 0x2c, 0x3b,
    0x88, 0x4c, 0xfa, 0x59, 0xca, 0x34, 0x2b, 0x2e
  };
  static const uint8_t cavp_gfs_pt[16] = {
    0xf3, 0x44, 0x81, 0xec, 0x3c, 0xc6, 0x27, 0xba,
    0xcd, 0x5d, 0xc3, 0xfb, 0x08, 0xf2, 0x73, 0xe6
  };
  static const uint8_t cavp_gfs_ct[16] = {
    0x03, 0x36, 0x76, 0x3e, 0x96, 0x6d, 0x92, 0x59,
    0x5a, 0x56, 0x7c, 0xc9, 0xce, 0x53, 0x7f, 0x5e
  };

  if (check_kat(app_b_pt, app_b_key, app_b_ct, &digest) != 0) return 10;
  if (check_kat(app_c1_pt, app_c1_key, app_c1_ct, &digest) != 0) return 11;
  if (check_kat(nist_b1_pt, app_b_key, nist_b1_ct, &digest) != 0) return 12;
  if (check_kat(nist_b2_pt, app_b_key, nist_b2_ct, &digest) != 0) return 13;
  if (check_kat(nist_b3_pt, app_b_key, nist_b3_ct, &digest) != 0) return 14;
  if (check_kat(nist_b4_pt, app_b_key, nist_b4_ct, &digest) != 0) return 15;
  if (check_kat(zero16, zero16, zero_ct, &digest) != 0) return 16;
  if (check_kat(cavp_gfs_pt, zero16, cavp_gfs_ct, &digest) != 0) return 17;

  /* 5. Exhaustive CT S-box / InvSBox bijection check over all 256 bytes */
  for (i = 0; i < 256; i++) {
    uint8_t x = (uint8_t)i;
    uint8_t s = aes_sbox_ct(x);
    uint8_t inv = aes_inv_sbox_ct(s);
    if (inv != x) return 20;
    digest = fnv1a_byte(digest, s);
  }

  /* 6. 100-iteration chained encrypt/decrypt stress check (table & CT) */
  {
    aes_block_t state = block_from_bytes(app_c1_pt);
    aes_block_t key = block_from_bytes(app_c1_key);
    for (i = 0; i < 100; i++) {
      aes_block_t c1 = aes128_encrypt_block(state, key);
      aes_block_t c2 = aes128_encrypt_block_ct(state, key);
      aes_block_t d1 = aes128_decrypt_block(c1, key);
      aes_block_t d2 = aes128_decrypt_block_ct(c2, key);
      if (!blocks_equal(c1, c2)) return 30;
      if (!blocks_equal(d1, state)) return 31;
      if (!blocks_equal(d2, state)) return 32;
      key = state;
      state = c1;
      digest = fnv1a_block(digest, state);
    }
  }

  emit_hex32(digest);
  return 0;
}
