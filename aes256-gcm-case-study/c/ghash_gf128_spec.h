/* Closed, zero-axiom ACSL specification and verified ISO C99 API for Layer 2:
 * NIST SP 800-38D GF(2^128) constant-time branchless multiplication over
 * (uint64_t hi, uint64_t lo), GHASH universal authenticator, and inc32 counter
 * increment modulo 2^32.
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero ACSL axioms, zero nested C comments inside ACSL.
 */
#ifndef GHASH_GF128_SPEC_H
#define GHASH_GF128_SPEC_H

#include "aes256_gcm_types.h"

/*@ ghost
  static const gf128_t GF128_SPEC_ZERO = { 0ULL, 0ULL };
*/

/*@
  logic gf128_t GF128_Mk(uint64_t hi, uint64_t lo) =
    { GF128_SPEC_ZERO \with .hi = hi, .lo = lo };

  // Big-endian 64-bit unsigned integer load from 8 consecutive bytes (linear arithmetic)
  logic uint64_t GF128_LoadU64BE{L}(uint8_t *p) =
    (uint64_t)(
      ((integer)p[0] * 72057594037927936) +
      ((integer)p[1] * 281474976710656)   +
      ((integer)p[2] * 1099511627776)     +
      ((integer)p[3] * 4294967296)        +
      ((integer)p[4] * 16777216)          +
      ((integer)p[5] * 65536)             +
      ((integer)p[6] * 256)               +
       (integer)p[7]);

  // Big-endian 32-bit integer value from 4 bytes
  logic integer GCM_BE32(integer b0, integer b1, integer b2, integer b3) =
    b0 * 16777216 + b1 * 65536 + b2 * 256 + b3;

  // GF(2^128) XOR over (hi, lo)
  logic gf128_t GF128_Xor(gf128_t a, gf128_t b) =
    { a \with .hi = (uint64_t)(a.hi ^ b.hi), .lo = (uint64_t)(a.lo ^ b.lo) };

  // One SP 800-38D Algorithm 1 right-shift-and-reduce step on V:
  // reduction polynomial R = 0xE100000000000000 || 0x0000000000000000
  logic gf128_t GF128_StepV(gf128_t v) =
    \let lsb = v.lo & 1;
    \let carry = v.hi & 1;
    \let new_lo = (uint64_t)((v.lo >> 1) | (carry << 63));
    \let new_hi = (uint64_t)((v.hi >> 1) ^ ((lsb != 0) ? 0xE100000000000000 : 0));
    { v \with .hi = new_hi, .lo = new_lo };

  // Conditional accumulator XOR for one bit of multiplier X
  logic gf128_t GF128_StepZ(gf128_t z, gf128_t v, integer bit) =
    (bit != 0) ? GF128_Xor(z, v) : z;

  // State of V after k steps of GF128_StepV (0 <= k <= 128)
  logic gf128_t GF128_VState(gf128_t v0, integer k) =
    (k <= 0) ? v0 : GF128_StepV(GF128_VState(v0, k - 1));

  logic gf128_t GF128_Zero(gf128_t base) =
    { base \with .hi = (uint64_t)0, .lo = (uint64_t)0 };

  logic integer GF128_WordBit(integer w, integer idx) =
    (w >> (63 - idx)) & 1;

  // Accumulator Z after processing top k MSB-first bits of 64-bit word w
  logic gf128_t GF128_WordMulZ(gf128_t z0, gf128_t v0, integer w, integer k) =
    (k <= 0) ? z0 :
      GF128_StepZ(
        GF128_WordMulZ(z0, v0, w, k - 1),
        GF128_VState(v0, k - 1),
        GF128_WordBit(w, k - 1));

  // Closed SP 800-38D Algorithm 1 GF(2^128) multiplication over (hi, lo)
  logic gf128_t GF128_Mul(gf128_t x, gf128_t y) =
    \let z0 = GF128_Zero(y);
    \let z1 = GF128_WordMulZ(z0, y, (integer)x.hi, 64);
    \let v1 = GF128_VState(y, 64);
    GF128_WordMulZ(z1, v1, (integer)x.lo, 64);

  // Single 16-byte block GHASH update: (y XOR block) * h
  logic gf128_t GHASH_UpdateBlock{L}(gf128_t h, gf128_t y, uint8_t *block) =
    \let x = { y \with .hi = (uint64_t)(y.hi ^ GF128_LoadU64BE{L}(block)),
                       .lo = (uint64_t)(y.lo ^ GF128_LoadU64BE{L}(block + 8)) };
    GF128_Mul(x, h);

  // Zero-padded byte access for GHASH absorption
  logic uint8_t GHASH_PaddedByte{L}(uint8_t *data, integer len, integer off) =
    (off < len) ? data[off] : (uint8_t)0;

  logic uint64_t GHASH_PaddedU64BE{L}(uint8_t *data, integer len, integer off) =
    (uint64_t)(
      ((integer)GHASH_PaddedByte{L}(data, len, off + 0) * 72057594037927936) +
      ((integer)GHASH_PaddedByte{L}(data, len, off + 1) * 281474976710656)   +
      ((integer)GHASH_PaddedByte{L}(data, len, off + 2) * 1099511627776)     +
      ((integer)GHASH_PaddedByte{L}(data, len, off + 3) * 4294967296)        +
      ((integer)GHASH_PaddedByte{L}(data, len, off + 4) * 16777216)          +
      ((integer)GHASH_PaddedByte{L}(data, len, off + 5) * 65536)             +
      ((integer)GHASH_PaddedByte{L}(data, len, off + 6) * 256)               +
       (integer)GHASH_PaddedByte{L}(data, len, off + 7));

  logic integer GHASH_NumBlocks(integer len) =
    (len <= 0) ? 0 : ((len / 16) + (((len % 16) != 0) ? 1 : 0));

  logic uint8_t GF128_Byte(gf128_t x, integer idx) =
    (idx == 0)  ? (uint8_t)(((integer)x.hi / 72057594037927936) % 256) :
    (idx == 1)  ? (uint8_t)(((integer)x.hi / 281474976710656)   % 256) :
    (idx == 2)  ? (uint8_t)(((integer)x.hi / 1099511627776)     % 256) :
    (idx == 3)  ? (uint8_t)(((integer)x.hi / 4294967296)        % 256) :
    (idx == 4)  ? (uint8_t)(((integer)x.hi / 16777216)          % 256) :
    (idx == 5)  ? (uint8_t)(((integer)x.hi / 65536)             % 256) :
    (idx == 6)  ? (uint8_t)(((integer)x.hi / 256)               % 256) :
    (idx == 7)  ? (uint8_t)( (integer)x.hi                      % 256) :
    (idx == 8)  ? (uint8_t)(((integer)x.lo / 72057594037927936) % 256) :
    (idx == 9)  ? (uint8_t)(((integer)x.lo / 281474976710656)   % 256) :
    (idx == 10) ? (uint8_t)(((integer)x.lo / 1099511627776)     % 256) :
    (idx == 11) ? (uint8_t)(((integer)x.lo / 4294967296)        % 256) :
    (idx == 12) ? (uint8_t)(((integer)x.lo / 16777216)          % 256) :
    (idx == 13) ? (uint8_t)(((integer)x.lo / 65536)             % 256) :
    (idx == 14) ? (uint8_t)(((integer)x.lo / 256)               % 256) :
    (idx == 15) ? (uint8_t)( (integer)x.lo                      % 256) :
                  (uint8_t)0;

  // Absorb nblocks 16-byte zero-padded blocks from data[0..len-1]
  logic gf128_t GHASH_Absorb{L}(gf128_t h, gf128_t y, uint8_t *data, integer len, integer nblocks) =
    (nblocks <= 0) ? y :
      \let prev = GHASH_Absorb{L}(h, y, data, len, nblocks - 1);
      \let off  = (nblocks - 1) * 16;
      \let bhi  = GHASH_PaddedU64BE{L}(data, len, off);
      \let blo  = GHASH_PaddedU64BE{L}(data, len, off + 8);
      \let x    = { prev \with .hi = (uint64_t)(prev.hi ^ bhi),
                               .lo = (uint64_t)(prev.lo ^ blo) };
      GF128_Mul(x, h);

  // Final SP 800-38D bit-length block: be64(aad_len * 8) || be64(ct_len * 8)
  logic gf128_t GHASH_AbsorbLenBlock(gf128_t h, gf128_t y, integer aad_len, integer ct_len) =
    \let aad_bits = (uint64_t)(aad_len * 8);
    \let ct_bits  = (uint64_t)(ct_len * 8);
    \let x = { y \with .hi = (uint64_t)(y.hi ^ aad_bits),
                       .lo = (uint64_t)(y.lo ^ ct_bits) };
    GF128_Mul(x, h);

  // Complete GHASH evaluation given pre-loaded GF(2^128) hash subkey h
  logic gf128_t GHASH_EvalH{L}(gf128_t h,
                               uint8_t *aad, integer aad_len,
                               uint8_t *ct, integer ct_len) =
    \let y0 = GF128_Zero(h);
    \let y1 = GHASH_Absorb{L}(h, y0, aad, aad_len, GHASH_NumBlocks(aad_len));
    \let y2 = GHASH_Absorb{L}(h, y1, ct,  ct_len,  GHASH_NumBlocks(ct_len));
    GHASH_AbsorbLenBlock(h, y2, aad_len, ct_len);

  // Complete GHASH evaluation over (H, AAD, CT) with bit-length block
  logic gf128_t GHASH_Eval{L}(uint8_t *h_bytes,
                              uint8_t *aad, integer aad_len,
                              uint8_t *ct, integer ct_len) =
    \let h = { GF128_SPEC_ZERO \with .hi = GF128_LoadU64BE{L}(h_bytes),
                                     .lo = GF128_LoadU64BE{L}(h_bytes + 8) };
    GHASH_EvalH{L}(h, aad, aad_len, ct, ct_len);
*/

/* ============================================================================
 * Public Verified C99 API Contracts
 * ============================================================================ */

/*@
  requires \valid_read(in + (0 .. AES256_BLOCK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result.hi == GF128_LoadU64BE(in);
  ensures \result.lo == GF128_LoadU64BE(in + 8);
*/
gf128_t gf128_from_bytes(const uint8_t in[16]);

/*@
  requires \valid(out + (0 .. AES256_BLOCK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. AES256_BLOCK_BYTES - 1];
  ensures out[0]  == (uint8_t)(((integer)x.hi / 72057594037927936) % 256);
  ensures out[1]  == (uint8_t)(((integer)x.hi / 281474976710656)   % 256);
  ensures out[2]  == (uint8_t)(((integer)x.hi / 1099511627776)     % 256);
  ensures out[3]  == (uint8_t)(((integer)x.hi / 4294967296)        % 256);
  ensures out[4]  == (uint8_t)(((integer)x.hi / 16777216)          % 256);
  ensures out[5]  == (uint8_t)(((integer)x.hi / 65536)             % 256);
  ensures out[6]  == (uint8_t)(((integer)x.hi / 256)               % 256);
  ensures out[7]  == (uint8_t)( (integer)x.hi                      % 256);
  ensures out[8]  == (uint8_t)(((integer)x.lo / 72057594037927936) % 256);
  ensures out[9]  == (uint8_t)(((integer)x.lo / 281474976710656)   % 256);
  ensures out[10] == (uint8_t)(((integer)x.lo / 1099511627776)     % 256);
  ensures out[11] == (uint8_t)(((integer)x.lo / 4294967296)        % 256);
  ensures out[12] == (uint8_t)(((integer)x.lo / 16777216)          % 256);
  ensures out[13] == (uint8_t)(((integer)x.lo / 65536)             % 256);
  ensures out[14] == (uint8_t)(((integer)x.lo / 256)               % 256);
  ensures out[15] == (uint8_t)( (integer)x.lo                      % 256);
  ensures GF128_LoadU64BE(out)     == x.hi;
  ensures GF128_LoadU64BE(out + 8) == x.lo;
  ensures \forall integer i; 0 <= i < 16 ==> out[i] == GF128_Byte(x, i);
*/
void gf128_to_bytes(gf128_t x, uint8_t out[16]);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == GF128_Mul(x, y);
*/
gf128_t gf128_mul_ct(gf128_t x, gf128_t y);

/*@
  requires \valid_read(block + (0 .. AES256_BLOCK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == GHASH_UpdateBlock(h, y, block);
*/
gf128_t ghash_update_block(gf128_t h, gf128_t y, const uint8_t block[16]);

/*@
  requires \valid_read(h_bytes + (0 .. AES256_BLOCK_BYTES - 1));
  requires aad_len <= GCM_MAX_AAD_BYTES;
  requires ct_len  <= GCM_MAX_PT_BYTES;
  requires aad_len > 0 ==> \valid_read(aad + (0 .. aad_len - 1));
  requires ct_len  > 0 ==> \valid_read(ct  + (0 .. ct_len  - 1));
  requires \valid(out + (0 .. AES256_BLOCK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. AES256_BLOCK_BYTES - 1];
  ensures GF128_LoadU64BE{Here}(out)     == GHASH_Eval{Pre}(h_bytes, aad, aad_len, ct, ct_len).hi;
  ensures GF128_LoadU64BE{Here}(out + 8) == GHASH_Eval{Pre}(h_bytes, aad, aad_len, ct, ct_len).lo;
  ensures \forall integer i; 0 <= i < 16 ==>
    out[i] == GF128_Byte(GHASH_Eval{Pre}(h_bytes, aad, aad_len, ct, ct_len), i);
*/
void ghash_compute(const uint8_t h_bytes[16],
                   const uint8_t *aad, uint32_t aad_len,
                   const uint8_t *ct,  uint32_t ct_len,
                   uint8_t out[16]);

/*@
  requires \valid_read(in + (0 .. AES256_BLOCK_BYTES - 1));
  requires \valid(out + (0 .. AES256_BLOCK_BYTES - 1));
  requires in == out || \separated(in + (0 .. AES256_BLOCK_BYTES - 1),
                                   out + (0 .. AES256_BLOCK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. AES256_BLOCK_BYTES - 1];
  ensures out[0]  == \old(in[0])  && out[1]  == \old(in[1])  &&
          out[2]  == \old(in[2])  && out[3]  == \old(in[3]);
  ensures out[4]  == \old(in[4])  && out[5]  == \old(in[5])  &&
          out[6]  == \old(in[6])  && out[7]  == \old(in[7]);
  ensures out[8]  == \old(in[8])  && out[9]  == \old(in[9])  &&
          out[10] == \old(in[10]) && out[11] == \old(in[11]);
  ensures \forall integer i; 0 <= i < 12 ==> out[i] == \old(in[i]);
  ensures GCM_BE32(out[12], out[13], out[14], out[15]) ==
          (GCM_BE32(\old(in[12]), \old(in[13]), \old(in[14]), \old(in[15])) + 1) % 4294967296;
*/
void gcm_inc32(const uint8_t in[16], uint8_t out[16]);

#endif /* GHASH_GF128_SPEC_H */
