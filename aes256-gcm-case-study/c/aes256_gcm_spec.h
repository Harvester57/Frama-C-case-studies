/*
 * aes256_gcm_spec.h -- Closed, zero-axiom ACSL specification and verified
 * ISO C99 API for Layer 3: NIST SP 800-38D AES-256-GCM authenticated
 * encryption (ct_memeq, J0 derivation, GCTR, seal, fail-closed open).
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero secret-indexed table lookups, zero axioms, zero nested C comments
 * inside ACSL blocks.
 */
#ifndef AES256_GCM_SPEC_H
#define AES256_GCM_SPEC_H

#include "aes256_gcm_types.h"
#include "aes256_block_spec.h"
#include "ghash_gf128_spec.h"

/*@
  // Pure conversion between AES-256 16-byte block and SP 800-38D GF(2^128) element
  logic uint64_t AES256_BlockHiU64(aes256_block_t b) =
    (uint64_t)(
      ((integer)b.c0.b0 * 72057594037927936) +
      ((integer)b.c0.b1 * 281474976710656)   +
      ((integer)b.c0.b2 * 1099511627776)     +
      ((integer)b.c0.b3 * 4294967296)        +
      ((integer)b.c1.b0 * 16777216)          +
      ((integer)b.c1.b1 * 65536)             +
      ((integer)b.c1.b2 * 256)               +
       (integer)b.c1.b3);

  logic uint64_t AES256_BlockLoU64(aes256_block_t b) =
    (uint64_t)(
      ((integer)b.c2.b0 * 72057594037927936) +
      ((integer)b.c2.b1 * 281474976710656)   +
      ((integer)b.c2.b2 * 1099511627776)     +
      ((integer)b.c2.b3 * 4294967296)        +
      ((integer)b.c3.b0 * 16777216)          +
      ((integer)b.c3.b1 * 65536)             +
      ((integer)b.c3.b2 * 256)               +
       (integer)b.c3.b3);

  logic gf128_t AES256_BlockToGF128(aes256_block_t b) =
    { GF128_SPEC_ZERO \with .hi = AES256_BlockHiU64(b), .lo = AES256_BlockLoU64(b) };

  // Closed non-recursive SP 800-38D inc32^k on a 16-byte counter block
  logic aes256_block_t GCM_Add32Block(aes256_block_t b, integer k) =
    \let ctr = (GCM_BE32(b.c3.b0, b.c3.b1, b.c3.b2, b.c3.b3) + k) % 4294967296;
    AES256_WithBlock(b, b.c0, b.c1, b.c2,
      AES256_WithWord(b.c3,
        (ctr / 16777216) % 256,
        (ctr / 65536)    % 256,
        (ctr / 256)      % 256,
         ctr             % 256));

  logic aes256_block_t GCM_Inc32Block(aes256_block_t b) =
    GCM_Add32Block(b, 1);

  // SP 800-38D Section 7.1 J0 byte at index i (both 96-bit and general non-96-bit IVs)
  logic uint8_t GCM_J0_Byte{L}(gf128_t h, uint8_t *iv, integer iv_len, integer i) =
    (iv_len == GCM_IV96_BYTES) ?
      ((0 <= i < 12) ? iv[i] :
       (i == 15)     ? (uint8_t)1 : (uint8_t)0)
    :
      GF128_Byte(GHASH_EvalH{L}(h, iv, 0, iv, iv_len), i);

  // SP 800-38D Section 7.1 J0 block (both 96-bit and general non-96-bit IVs)
  logic aes256_block_t GCM_J0_Block{L}(gf128_t h, uint8_t *iv, integer iv_len) =
    { AES256_SPEC_BLOCK \with
      .c0 = { AES256_SPEC_WORD \with
        .b0 = GCM_J0_Byte{L}(h, iv, iv_len, 0),  .b1 = GCM_J0_Byte{L}(h, iv, iv_len, 1),
        .b2 = GCM_J0_Byte{L}(h, iv, iv_len, 2),  .b3 = GCM_J0_Byte{L}(h, iv, iv_len, 3)  },
      .c1 = { AES256_SPEC_WORD \with
        .b0 = GCM_J0_Byte{L}(h, iv, iv_len, 4),  .b1 = GCM_J0_Byte{L}(h, iv, iv_len, 5),
        .b2 = GCM_J0_Byte{L}(h, iv, iv_len, 6),  .b3 = GCM_J0_Byte{L}(h, iv, iv_len, 7)  },
      .c2 = { AES256_SPEC_WORD \with
        .b0 = GCM_J0_Byte{L}(h, iv, iv_len, 8),  .b1 = GCM_J0_Byte{L}(h, iv, iv_len, 9),
        .b2 = GCM_J0_Byte{L}(h, iv, iv_len, 10), .b3 = GCM_J0_Byte{L}(h, iv, iv_len, 11) },
      .c3 = { AES256_SPEC_WORD \with
        .b0 = GCM_J0_Byte{L}(h, iv, iv_len, 12), .b1 = GCM_J0_Byte{L}(h, iv, iv_len, 13),
        .b2 = GCM_J0_Byte{L}(h, iv, iv_len, 14), .b3 = GCM_J0_Byte{L}(h, iv, iv_len, 15) } };

  // SP 800-38D Section 6.5 GCTR byte at index i under expanded round keys or raw key
  logic uint8_t GCM_GctrByteRK{L}(aes256_rk_t *rk, aes256_block_t icb, uint8_t *in, integer i) =
    (uint8_t)(in[i] ^ AES256_BlockByte(AES256_EncryptRK{L}(GCM_Add32Block(icb, i / 16), rk), i % 16));

  logic uint8_t GCM_GctrByteKey{L}(aes256_key_t key, aes256_block_t icb, uint8_t *in, integer i) =
    (uint8_t)(in[i] ^ AES256_BlockByte(AES256_Encrypt(GCM_Add32Block(icb, i / 16), key), i % 16));

  // Hash subkey H = AES256_Encrypt(0^128, key) as a GF(2^128) element
  logic gf128_t GCM_HashSubkeyVal(aes256_key_t k_val) =
    AES256_BlockToGF128(AES256_Encrypt(AES256_ZeroBlock, k_val));

  logic gf128_t GCM_HashSubkey{L}(uint8_t *key) =
    GCM_HashSubkeyVal(AES256_KeyFromBytes{L}(key));

  // Initial counter block J0 derived from (key_val, iv, iv_len)
  logic aes256_block_t GCM_KeyJ0BlockVal{L}(aes256_key_t k_val, uint8_t *iv, integer iv_len) =
    (iv_len == GCM_IV96_BYTES) ?
      { AES256_SPEC_BLOCK \with
        .c0 = { AES256_SPEC_WORD \with .b0 = iv[0], .b1 = iv[1], .b2 = iv[2],  .b3 = iv[3]  },
        .c1 = { AES256_SPEC_WORD \with .b0 = iv[4], .b1 = iv[5], .b2 = iv[6],  .b3 = iv[7]  },
        .c2 = { AES256_SPEC_WORD \with .b0 = iv[8], .b1 = iv[9], .b2 = iv[10], .b3 = iv[11] },
        .c3 = { AES256_SPEC_WORD \with .b0 = (uint8_t)0, .b1 = (uint8_t)0, .b2 = (uint8_t)0, .b3 = (uint8_t)1 } }
    :
      GCM_J0_Block{L}(GCM_HashSubkeyVal(k_val), iv, iv_len);

  // Initial counter block J0 derived from (key, iv, iv_len)
  logic aes256_block_t GCM_KeyJ0Block{L}(uint8_t *key, uint8_t *iv, integer iv_len) =
    GCM_KeyJ0BlockVal{L}(AES256_KeyFromBytes{L}(key), iv, iv_len);

  // SP 800-38D authentication tag byte at index i given pre-derived J0:
  // GHASH(H, AAD, CT)[i] XOR E_K(J0)[i]
  logic uint8_t GCM_TagByteFromJ0{L_key, L_aad, L_ct}(
      uint8_t *key, aes256_block_t j0,
      uint8_t *aad, integer aad_len,
      uint8_t *ct, integer ct_len, integer i) =
    \let k_val = AES256_KeyFromBytes{L_key}(key);
    \let h_gf  = GCM_HashSubkey{L_key}(key);
    \let y0    = GF128_Zero(h_gf);
    \let y1    = GHASH_Absorb{L_aad}(h_gf, y0, aad, aad_len, GHASH_NumBlocks(aad_len));
    \let y2    = GHASH_Absorb{L_ct}(h_gf, y1, ct,  ct_len,  GHASH_NumBlocks(ct_len));
    \let s_gf  = GHASH_AbsorbLenBlock(h_gf, y2, aad_len, ct_len);
    (uint8_t)(GF128_Byte(s_gf, i) ^ AES256_BlockByte(AES256_Encrypt(j0, k_val), i));

  // SP 800-38D Section 7.1/7.2 authentication tag byte at index i
  logic uint8_t GCM_TagByte{L_key, L_aad, L_ct}(
      uint8_t *key, uint8_t *iv, integer iv_len,
      uint8_t *aad, integer aad_len,
      uint8_t *ct, integer ct_len, integer i) =
    GCM_TagByteFromJ0{L_key, L_aad, L_ct}(
      key, GCM_KeyJ0Block{L_key}(key, iv, iv_len),
      aad, aad_len, ct, ct_len, i);
*/

/*@
  requires len > 0 ==> \valid_read(a + (0 .. len - 1));
  requires len > 0 ==> \valid_read(b + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == 0 || \result == 1;
  ensures \result == 1 <==> (\forall integer i; 0 <= i < len ==> a[i] == b[i]);
*/
int aes256_ct_memeq(const uint8_t *a, const uint8_t *b, size_t len);

/*@
  requires \valid_read(h + (0 .. AES256_BLOCK_BYTES - 1));
  requires (iv_len > 0 && iv_len <= GCM_MAX_IV_BYTES) ==>
    \valid_read(iv + (0 .. iv_len - 1));
  requires \valid(j0 + (0 .. AES256_BLOCK_BYTES - 1));
  requires \separated(h + (0 .. AES256_BLOCK_BYTES - 1),
                      j0 + (0 .. AES256_BLOCK_BYTES - 1));
  requires (iv_len > 0 && iv_len <= GCM_MAX_IV_BYTES) ==>
    \separated(iv + (0 .. iv_len - 1),
               j0 + (0 .. AES256_BLOCK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns j0[0 .. AES256_BLOCK_BYTES - 1];
  ensures (iv_len == 0 || iv_len > GCM_MAX_IV_BYTES) ==>
    (\result == -1 &&
     (\forall integer i; 0 <= i < AES256_BLOCK_BYTES ==> j0[i] == 0));
  ensures (1 <= iv_len <= GCM_MAX_IV_BYTES) ==>
    (\result == 0 &&
     (\forall integer i; 0 <= i < 16 ==>
       j0[i] == GCM_J0_Byte{Pre}(
         { GF128_SPEC_ZERO \with .hi = GF128_LoadU64BE{Pre}(h),
                                 .lo = GF128_LoadU64BE{Pre}(h + 8) },
         iv, iv_len, i)));
  ensures iv_len == GCM_IV96_BYTES ==>
    ((\forall integer i; 0 <= i < GCM_IV96_BYTES ==> j0[i] == iv[i]) &&
     j0[12] == 0 && j0[13] == 0 && j0[14] == 0 && j0[15] == 1);
*/
int aes256_gcm_derive_j0(const uint8_t h[16],
                         const uint8_t *iv,
                         uint32_t iv_len,
                         uint8_t j0[16]);

/*@
  requires \valid_read(rk);
  requires \valid_read(icb + (0 .. AES256_BLOCK_BYTES - 1));
  requires len <= GCM_MAX_PT_BYTES;
  requires len > 0 ==> \valid_read(in + (0 .. len - 1));
  requires len > 0 ==> \valid(out + (0 .. len - 1));
  requires len > 0 ==> \separated(rk, out + (0 .. len - 1));
  requires len > 0 ==>
    \separated(icb + (0 .. AES256_BLOCK_BYTES - 1), out + (0 .. len - 1));
  requires len > 0 ==>
    (in == out || \separated(in + (0 .. len - 1), out + (0 .. len - 1)));
  terminates \true;
  exits \false;
  assigns out[0 .. (len > 0 ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==>
    out[i] == GCM_GctrByteRK{Pre}(rk, AES256_BlockFromBytes{Pre}(icb), in, i);
*/
void aes256_gcm_gctr(const aes256_rk_t *rk,
                     const uint8_t icb[16],
                     const uint8_t *in,
                     uint32_t len,
                     uint8_t *out);

/*@
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires (iv_len > 0 && iv_len <= GCM_MAX_IV_BYTES) ==>
    \valid_read(iv + (0 .. iv_len - 1));
  requires (aad_len > 0 && aad_len <= GCM_MAX_AAD_BYTES) ==>
    \valid_read(aad + (0 .. aad_len - 1));
  requires (pt_len > 0 && pt_len <= GCM_MAX_PT_BYTES) ==>
    \valid_read(pt + (0 .. pt_len - 1));
  requires (pt_len > 0 && pt_len <= GCM_MAX_PT_BYTES) ==>
    \valid(ct + (0 .. pt_len - 1));
  requires \valid(tag + (0 .. GCM_TAG_BYTES - 1));
  requires \separated(key + (0 .. AES256_KEY_BYTES - 1),
                      tag + (0 .. GCM_TAG_BYTES - 1));
  requires (iv_len > 0 && iv_len <= GCM_MAX_IV_BYTES) ==>
    \separated(iv + (0 .. iv_len - 1), tag + (0 .. GCM_TAG_BYTES - 1));
  requires (aad_len > 0 && aad_len <= GCM_MAX_AAD_BYTES) ==>
    \separated(aad + (0 .. aad_len - 1), tag + (0 .. GCM_TAG_BYTES - 1));
  requires (pt_len > 0 && pt_len <= GCM_MAX_PT_BYTES) ==>
    \separated(pt + (0 .. pt_len - 1), tag + (0 .. GCM_TAG_BYTES - 1));
  requires (pt_len > 0 && pt_len <= GCM_MAX_PT_BYTES) ==>
    \separated(ct + (0 .. pt_len - 1),
               key + (0 .. AES256_KEY_BYTES - 1),
               tag + (0 .. GCM_TAG_BYTES - 1));
  requires (pt_len > 0 && pt_len <= GCM_MAX_PT_BYTES) ==>
    (ct == pt || \separated(ct + (0 .. pt_len - 1), pt + (0 .. pt_len - 1)));
  requires (pt_len > 0 && pt_len <= GCM_MAX_PT_BYTES &&
            iv_len > 0 && iv_len <= GCM_MAX_IV_BYTES) ==>
    \separated(ct + (0 .. pt_len - 1), iv + (0 .. iv_len - 1));
  requires (pt_len > 0 && pt_len <= GCM_MAX_PT_BYTES &&
            aad_len > 0 && aad_len <= GCM_MAX_AAD_BYTES) ==>
    \separated(ct + (0 .. pt_len - 1), aad + (0 .. aad_len - 1));
  terminates \true;
  exits \false;
  assigns ct[0 .. ((pt_len > 0 && pt_len <= GCM_MAX_PT_BYTES) ? (integer)pt_len - 1 : -1)],
          tag[0 .. GCM_TAG_BYTES - 1];
  ensures (iv_len == 0 || iv_len > GCM_MAX_IV_BYTES ||
           aad_len > GCM_MAX_AAD_BYTES || pt_len > GCM_MAX_PT_BYTES) ==>
    (\result == -1 &&
     (\forall integer i; 0 <= i < GCM_TAG_BYTES ==> tag[i] == 0) &&
     (pt_len <= GCM_MAX_PT_BYTES ==>
       (\forall integer i; 0 <= i < pt_len ==> ct[i] == 0)));
  ensures (1 <= iv_len <= GCM_MAX_IV_BYTES &&
           aad_len <= GCM_MAX_AAD_BYTES &&
           pt_len <= GCM_MAX_PT_BYTES) ==>
    (\result == 0 &&
     (\let k_val = AES256_KeyFromBytes{Pre}(key);
      \let j0    = GCM_KeyJ0Block{Pre}(key, iv, iv_len);
      (\forall integer i; 0 <= i < pt_len ==>
        ct[i] == GCM_GctrByteKey{Pre}(k_val, GCM_Inc32Block(j0), pt, i)) &&
      (\forall integer i; 0 <= i < GCM_TAG_BYTES ==>
        tag[i] == GCM_TagByte{Pre, Pre, Here}(key, iv, iv_len, aad, aad_len, ct, pt_len, i))));
*/
int aes256_gcm_seal(const uint8_t key[32],
                    const uint8_t *iv,
                    uint32_t iv_len,
                    const uint8_t *aad,
                    uint32_t aad_len,
                    const uint8_t *pt,
                    uint32_t pt_len,
                    uint8_t *ct,
                    uint8_t tag[16]);

/*@
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires (iv_len > 0 && iv_len <= GCM_MAX_IV_BYTES) ==>
    \valid_read(iv + (0 .. iv_len - 1));
  requires (aad_len > 0 && aad_len <= GCM_MAX_AAD_BYTES) ==>
    \valid_read(aad + (0 .. aad_len - 1));
  requires (ct_len > 0 && ct_len <= GCM_MAX_PT_BYTES) ==>
    \valid_read(ct + (0 .. ct_len - 1));
  requires \valid_read(tag + (0 .. GCM_TAG_BYTES - 1));
  requires (ct_len > 0 && ct_len <= GCM_MAX_PT_BYTES) ==>
    \valid(pt + (0 .. ct_len - 1));
  requires (ct_len > 0 && ct_len <= GCM_MAX_PT_BYTES) ==>
    \separated(pt + (0 .. ct_len - 1),
               key + (0 .. AES256_KEY_BYTES - 1),
               tag + (0 .. GCM_TAG_BYTES - 1));
  requires (ct_len > 0 && ct_len <= GCM_MAX_PT_BYTES) ==>
    (pt == ct || \separated(pt + (0 .. ct_len - 1), ct + (0 .. ct_len - 1)));
  requires (ct_len > 0 && ct_len <= GCM_MAX_PT_BYTES &&
            iv_len > 0 && iv_len <= GCM_MAX_IV_BYTES) ==>
    \separated(pt + (0 .. ct_len - 1), iv + (0 .. iv_len - 1));
  requires (ct_len > 0 && ct_len <= GCM_MAX_PT_BYTES &&
            aad_len > 0 && aad_len <= GCM_MAX_AAD_BYTES) ==>
    \separated(pt + (0 .. ct_len - 1), aad + (0 .. aad_len - 1));
  terminates \true;
  exits \false;
  assigns pt[0 .. ((ct_len > 0 && ct_len <= GCM_MAX_PT_BYTES) ? (integer)ct_len - 1 : -1)];
  ensures \result == 0 || \result == -1;
  ensures (iv_len == 0 || iv_len > GCM_MAX_IV_BYTES ||
           aad_len > GCM_MAX_AAD_BYTES || ct_len > GCM_MAX_PT_BYTES) ==> \result == -1;
  ensures (\result == -1 && ct_len <= GCM_MAX_PT_BYTES) ==>
    (\forall integer i; 0 <= i < ct_len ==> pt[i] == 0);
  ensures (1 <= iv_len <= GCM_MAX_IV_BYTES &&
           aad_len <= GCM_MAX_AAD_BYTES &&
           ct_len <= GCM_MAX_PT_BYTES) ==>
    (\result == 0 <==>
       (\forall integer i; 0 <= i < GCM_TAG_BYTES ==>
         \at(tag[i], Pre) == GCM_TagByte{Pre, Pre, Pre}(key, iv, iv_len, aad, aad_len, ct, ct_len, i)));
  ensures (1 <= iv_len <= GCM_MAX_IV_BYTES &&
           aad_len <= GCM_MAX_AAD_BYTES &&
           ct_len <= GCM_MAX_PT_BYTES &&
           \result == 0) ==>
    (\let k_val = AES256_KeyFromBytes{Pre}(key);
     \let j0    = GCM_KeyJ0Block{Pre}(key, iv, iv_len);
     \forall integer i; 0 <= i < ct_len ==>
       pt[i] == GCM_GctrByteKey{Pre}(k_val, GCM_Inc32Block(j0), ct, i));
*/
int aes256_gcm_open(const uint8_t key[32],
                    const uint8_t *iv,
                    uint32_t iv_len,
                    const uint8_t *aad,
                    uint32_t aad_len,
                    const uint8_t *ct,
                    uint32_t ct_len,
                    const uint8_t tag[16],
                    uint8_t *pt);

#endif /* AES256_GCM_SPEC_H */
