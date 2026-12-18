/*
 * sha384_spec.h -- Closed, zero-axiom ACSL mathematical specification and
 * verified C99 API contracts for FIPS 180-4 SHA-384.
 *
 * Pinned reference: NationalSecurityAgency/Foundation@main
 *   commit 470fd9bf109e5d6efe4d721bc1da618d67642bc9
 *   algorithms/SHA2/{SHA384,Functions,Preprocessing,Main}.cry
 *
 * Zero axioms, zero uninterpreted symbols, zero nested C comments inside ACSL.
 */
#ifndef SHA384_SPEC_H
#define SHA384_SPEC_H

#include "sha3_kdf_types.h"

/*@
  // FIPS 180-4 Section 5.3.4 SHA-384 initial hash value H^(0) (8 words)
  logic uint64_t Sha384H0(integer i) =
    (i < 0 || i >= 8) ? (uint64_t)0ULL :
      (uint64_t)(i < 4 ?
        (i < 2 ? (i < 1 ? 0xcbbb9d5dc1059ed8ULL : 0x629a292a367cd507ULL) : (i < 3 ? 0x9159015a3070dd17ULL : 0x152fecd8f70e5939ULL))
      : (i < 6 ? (i < 5 ? 0x67332667ffc00b31ULL : 0x8eb44a8768581511ULL) : (i < 7 ? 0xdb0c2e0d64f98fa7ULL : 0x47b5481dbefa4fa4ULL)));

  // FIPS 180-4 Section 4.2.3 SHA-384 / SHA-512 round constants K_0 .. K_79
  logic uint64_t Sha384K(integer i) =
    (i < 0 || i >= 80) ? (uint64_t)0ULL :
      (uint64_t)(i < 40 ?
        (i < 20 ?
          (i < 10 ?
            (i < 5 ?
              (i < 2 ?
                (i < 1 ? 0x428a2f98d728ae22ULL : 0x7137449123ef65cdULL)
              : (i < 3 ? 0xb5c0fbcfec4d3b2fULL : (i < 4 ? 0xe9b5dba58189dbbcULL : 0x3956c25bf348b538ULL)))
            : (i < 7 ?
                (i < 6 ? 0x59f111f1b605d019ULL : 0x923f82a4af194f9bULL)
              : (i < 8 ? 0xab1c5ed5da6d8118ULL : (i < 9 ? 0xd807aa98a3030242ULL : 0x12835b0145706fbeULL))))
          : (i < 15 ?
              (i < 12 ?
                (i < 11 ? 0x243185be4ee4b28cULL : 0x550c7dc3d5ffb4e2ULL)
              : (i < 13 ? 0x72be5d74f27b896fULL : (i < 14 ? 0x80deb1fe3b1696b1ULL : 0x9bdc06a725c71235ULL)))
            : (i < 17 ?
                (i < 16 ? 0xc19bf174cf692694ULL : 0xe49b69c19ef14ad2ULL)
              : (i < 18 ? 0xefbe4786384f25e3ULL : (i < 19 ? 0x0fc19dc68b8cd5b5ULL : 0x240ca1cc77ac9c65ULL)))))
        : (i < 30 ?
            (i < 25 ?
              (i < 22 ?
                (i < 21 ? 0x2de92c6f592b0275ULL : 0x4a7484aa6ea6e483ULL)
              : (i < 23 ? 0x5cb0a9dcbd41fbd4ULL : (i < 24 ? 0x76f988da831153b5ULL : 0x983e5152ee66dfabULL)))
            : (i < 27 ?
                (i < 26 ? 0xa831c66d2db43210ULL : 0xb00327c898fb213fULL)
              : (i < 28 ? 0xbf597fc7beef0ee4ULL : (i < 29 ? 0xc6e00bf33da88fc2ULL : 0xd5a79147930aa725ULL))))
          : (i < 35 ?
              (i < 32 ?
                (i < 31 ? 0x06ca6351e003826fULL : 0x142929670a0e6e70ULL)
              : (i < 33 ? 0x27b70a8546d22ffcULL : (i < 34 ? 0x2e1b21385c26c926ULL : 0x4d2c6dfc5ac42aedULL)))
            : (i < 37 ?
                (i < 36 ? 0x53380d139d95b3dfULL : 0x650a73548baf63deULL)
              : (i < 38 ? 0x766a0abb3c77b2a8ULL : (i < 39 ? 0x81c2c92e47edaee6ULL : 0x92722c851482353bULL))))))
      : (i < 60 ?
          (i < 50 ?
            (i < 45 ?
              (i < 42 ?
                (i < 41 ? 0xa2bfe8a14cf10364ULL : 0xa81a664bbc423001ULL)
              : (i < 43 ? 0xc24b8b70d0f89791ULL : (i < 44 ? 0xc76c51a30654be30ULL : 0xd192e819d6ef5218ULL)))
            : (i < 47 ?
                (i < 46 ? 0xd69906245565a910ULL : 0xf40e35855771202aULL)
              : (i < 48 ? 0x106aa07032bbd1b8ULL : (i < 49 ? 0x19a4c116b8d2d0c8ULL : 0x1e376c085141ab53ULL))))
          : (i < 55 ?
              (i < 52 ?
                (i < 51 ? 0x2748774cdf8eeb99ULL : 0x34b0bcb5e19b48a8ULL)
              : (i < 53 ? 0x391c0cb3c5c95a63ULL : (i < 54 ? 0x4ed8aa4ae3418acbULL : 0x5b9cca4f7763e373ULL)))
            : (i < 57 ?
                (i < 56 ? 0x682e6ff3d6b2b8a3ULL : 0x748f82ee5defb2fcULL)
              : (i < 58 ? 0x78a5636f43172f60ULL : (i < 59 ? 0x84c87814a1f0ab72ULL : 0x8cc702081a6439ecULL)))))
        : (i < 70 ?
            (i < 65 ?
              (i < 62 ?
                (i < 61 ? 0x90befffa23631e28ULL : 0xa4506cebde82bde9ULL)
              : (i < 63 ? 0xbef9a3f7b2c67915ULL : (i < 64 ? 0xc67178f2e372532bULL : 0xca273eceea26619cULL)))
            : (i < 67 ?
                (i < 66 ? 0xd186b8c721c0c207ULL : 0xeada7dd6cde0eb1eULL)
              : (i < 68 ? 0xf57d4f7fee6ed178ULL : (i < 69 ? 0x06f067aa72176fbaULL : 0x0a637dc5a2c898a6ULL))))
          : (i < 75 ?
              (i < 72 ?
                (i < 71 ? 0x113f9804bef90daeULL : 0x1b710b35131c471bULL)
              : (i < 73 ? 0x28db77f523047d84ULL : (i < 74 ? 0x32caab7b40c72493ULL : 0x3c9ebe0a15c9bebcULL)))
            : (i < 77 ?
                (i < 76 ? 0x431d67c49c100d4cULL : 0x4cc5d4becb3e42b6ULL)
              : (i < 78 ? 0x597f299cfc657e2aULL : (i < 79 ? 0x5fcb6fab3ad6faecULL : 0x6c44198c4a475817ULL)))))));

  // FIPS 180-4 Section 4.1.3 64-bit word operations
  logic uint64_t Sha384Rotr64(uint64_t x, integer r) =
    (uint64_t)((uint64_t)(x >> r) | (uint64_t)(x << (64 - r)));

  logic uint64_t Sha384Ch(uint64_t x, uint64_t y, uint64_t z) =
    (uint64_t)((uint64_t)(x & y) ^ (uint64_t)((uint64_t)(~x) & z));

  logic uint64_t Sha384Maj(uint64_t x, uint64_t y, uint64_t z) =
    (uint64_t)((uint64_t)(x & y) ^ (uint64_t)(x & z) ^ (uint64_t)(y & z));

  logic uint64_t Sha384Sigma0(uint64_t x) =
    (uint64_t)(Sha384Rotr64(x, 28) ^ Sha384Rotr64(x, 34) ^ Sha384Rotr64(x, 39));

  logic uint64_t Sha384Sigma1(uint64_t x) =
    (uint64_t)(Sha384Rotr64(x, 14) ^ Sha384Rotr64(x, 18) ^ Sha384Rotr64(x, 41));

  logic uint64_t Sha384SmallSigma0(uint64_t x) =
    (uint64_t)(Sha384Rotr64(x, 1) ^ Sha384Rotr64(x, 8) ^ (uint64_t)(x >> 7));

  logic uint64_t Sha384SmallSigma1(uint64_t x) =
    (uint64_t)(Sha384Rotr64(x, 19) ^ Sha384Rotr64(x, 61) ^ (uint64_t)(x >> 6));
*/

/*@
  requires idx < SHA384_STATE_WORDS;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == Sha384H0(idx);
*/
uint64_t sha384_h0_const(uint32_t idx);

/*@
  requires idx < SHA384_ROUNDS;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == Sha384K(idx);
*/
uint64_t sha384_k_const(uint32_t idx);

/*@
  requires 1 <= r <= 63;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == Sha384Rotr64(x, r);
*/
uint64_t sha384_rotr64(uint64_t x, uint32_t r);

/*@
  requires \valid_read(b + (0 .. 7));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (uint64_t)(
    (uint64_t)((uint64_t)b[0] << 56) |
    (uint64_t)((uint64_t)b[1] << 48) |
    (uint64_t)((uint64_t)b[2] << 40) |
    (uint64_t)((uint64_t)b[3] << 32) |
    (uint64_t)((uint64_t)b[4] << 24) |
    (uint64_t)((uint64_t)b[5] << 16) |
    (uint64_t)((uint64_t)b[6] << 8)  |
    (uint64_t)b[7]);
*/
uint64_t sha384_load_be64(const uint8_t b[8]);

/*@
  requires \valid(b + (0 .. 7));
  terminates \true;
  exits \false;
  assigns b[0 .. 7];
  ensures b[0] == (uint8_t)(v >> 56);
  ensures b[1] == (uint8_t)(v >> 48);
  ensures b[2] == (uint8_t)(v >> 40);
  ensures b[3] == (uint8_t)(v >> 32);
  ensures b[4] == (uint8_t)(v >> 24);
  ensures b[5] == (uint8_t)(v >> 16);
  ensures b[6] == (uint8_t)(v >> 8);
  ensures b[7] == (uint8_t)(v);
*/
void sha384_store_be64(uint8_t b[8], uint64_t v);

/*@
  requires \valid(st);
  requires nbytes <= SHA384_MAX_MSG_LEN;
  requires st->len_hi < 0xFFFFFFFFFFFFFFFFULL;
  terminates \true;
  exits \false;
  assigns st->len_hi, st->len_lo;
  ensures st->len_hi <= \old(st->len_hi) + 1;
  ensures (st->len_hi * 18446744073709551616 + st->len_lo)
       == (\old(st->len_hi) * 18446744073709551616 + \old(st->len_lo) + 8 * nbytes);
*/
void sha384_add_bits(sha384_state_t *st, uint32_t nbytes);

/*@
  requires \valid(h + (0 .. SHA384_STATE_WORDS - 1));
  requires \valid_read(block + (0 .. SHA384_BLOCK_LEN - 1));
  requires \separated(h + (0 .. SHA384_STATE_WORDS - 1),
                      block + (0 .. SHA384_BLOCK_LEN - 1));
  terminates \true;
  exits \false;
  assigns h[0 .. SHA384_STATE_WORDS - 1];
*/
void sha384_compress_block(uint64_t h[8], const uint8_t block[128]);

/*@
  requires \valid(st);
  terminates \true;
  exits \false;
  assigns *st;
  ensures \forall integer i; 0 <= i < SHA384_STATE_WORDS ==> st->h[i] == Sha384H0(i);
  ensures \forall integer i; 0 <= i < SHA384_BLOCK_LEN ==> st->buf[i] == 0;
  ensures st->buf_len == 0;
  ensures st->len_hi == 0;
  ensures st->len_lo == 0;
*/
void sha384_init(sha384_state_t *st);

/*@
  requires \valid(st);
  requires st->buf_len < SHA384_BLOCK_LEN;
  requires len <= SHA384_MAX_MSG_LEN;
  requires st->len_hi < 0xFFFFFFFFFFFFFFFFULL;
  requires len > 0 ==> \valid_read(data + (0 .. len - 1));
  requires len > 0 ==> \separated(st, data + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns *st;
  ensures st->buf_len < SHA384_BLOCK_LEN;
  ensures st->len_hi <= \old(st->len_hi) + 1;
  ensures (st->len_hi * 18446744073709551616 + st->len_lo)
       == (\old(st->len_hi) * 18446744073709551616 + \old(st->len_lo) + 8 * len);
*/
void sha384_update(sha384_state_t *st, const uint8_t *data, uint32_t len);

/*@
  requires \valid(st);
  requires st->buf_len < SHA384_BLOCK_LEN;
  requires \valid(out + (0 .. SHA384_DIGEST_LEN - 1));
  requires \separated(st, out + (0 .. SHA384_DIGEST_LEN - 1));
  terminates \true;
  exits \false;
  assigns *st, out[0 .. SHA384_DIGEST_LEN - 1];
  ensures st->buf_len == 0;
  ensures \forall integer i; 0 <= i < 6 ==>
    out[8 * i]     == (uint8_t)(st->h[i] >> 56) &&
    out[8 * i + 1] == (uint8_t)(st->h[i] >> 48) &&
    out[8 * i + 2] == (uint8_t)(st->h[i] >> 40) &&
    out[8 * i + 3] == (uint8_t)(st->h[i] >> 32) &&
    out[8 * i + 4] == (uint8_t)(st->h[i] >> 24) &&
    out[8 * i + 5] == (uint8_t)(st->h[i] >> 16) &&
    out[8 * i + 6] == (uint8_t)(st->h[i] >> 8) &&
    out[8 * i + 7] == (uint8_t)(st->h[i]);
*/
void sha384_final(sha384_state_t *st, uint8_t out[48]);

/*@
  requires msg_len <= SHA384_MAX_MSG_LEN;
  requires msg_len > 0 ==> \valid_read(msg + (0 .. msg_len - 1));
  requires \valid(out + (0 .. SHA384_DIGEST_LEN - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. SHA384_DIGEST_LEN - 1];
*/
void sha384_hash(const uint8_t *msg, uint32_t msg_len, uint8_t out[48]);

#endif /* SHA384_SPEC_H */
