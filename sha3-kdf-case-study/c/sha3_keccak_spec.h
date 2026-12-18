/*
 * sha3_keccak_spec.h -- Fully closed ACSL specification and C99 API for
 * FIPS 202 Keccak-f[1600], bounded streaming sponge (ML-KEM-1024 reusable),
 * SHA3-256/384/512, and SHAKE128/256.
 *
 * Pure ISO C99: zero __uint128_t, zero pointer casts between uint64_t* and
 * uint8_t*, pure closed logic definitions only, zero struct aggregate literals.
 */
#ifndef SHA3_KECCAK_SPEC_H
#define SHA3_KECCAK_SPEC_H

#include "sha3_kdf_types.h"

/*@
  logic integer Sha3DomainSep = 0x06;
  logic integer ShakeDomainSep = 0x1F;
  logic integer KeccakPadEndByte = 0x80;

  predicate KeccakValidRate(integer rate) =
    rate == 72 || rate == 104 || rate == 136 || rate == 168;

  predicate KeccakValidState(keccak_state_t *st) =
    \valid(st) &&
    KeccakValidRate((integer)st->rate) &&
    0 <= st->pos < st->rate &&
    (st->ds == Sha3DomainSep || st->ds == ShakeDomainSep) &&
    (st->finalized == 0 || st->finalized == 1);

  // Balanced binary decision tree for the 24 FIPS 202 Keccak-f[1600] round constants
  logic uint64_t KeccakRC(integer r) =
    (r < 0 || r >= 24) ? (uint64_t)0ULL :
      (r < 12 ?
        (r < 6 ?
          (r < 3 ?
            (r < 1 ? (uint64_t)0x0000000000000001ULL :
              (r < 2 ? (uint64_t)0x0000000000008082ULL : (uint64_t)0x800000000000808aULL))
          : (r < 4 ? (uint64_t)0x8000000080008000ULL :
              (r < 5 ? (uint64_t)0x000000000000808bULL : (uint64_t)0x0000000080000001ULL)))
        : (r < 9 ?
            (r < 7 ? (uint64_t)0x8000000080008081ULL :
              (r < 8 ? (uint64_t)0x8000000000008009ULL : (uint64_t)0x000000000000008aULL))
          : (r < 10 ? (uint64_t)0x0000000000000088ULL :
              (r < 11 ? (uint64_t)0x0000000080008009ULL : (uint64_t)0x000000008000000aULL))))
      : (r < 18 ?
          (r < 15 ?
            (r < 13 ? (uint64_t)0x000000008000808bULL :
              (r < 14 ? (uint64_t)0x800000000000008bULL : (uint64_t)0x8000000000008089ULL))
          : (r < 16 ? (uint64_t)0x8000000000008003ULL :
              (r < 17 ? (uint64_t)0x8000000000008002ULL : (uint64_t)0x8000000000000080ULL)))
        : (r < 21 ?
            (r < 19 ? (uint64_t)0x000000000000800aULL :
              (r < 20 ? (uint64_t)0x800000008000000aULL : (uint64_t)0x8000000080008081ULL))
          : (r < 22 ? (uint64_t)0x8000000000008080ULL :
              (r < 23 ? (uint64_t)0x0000000080000001ULL : (uint64_t)0x8000000080008008ULL)))));

  // Balanced binary decision tree for the 24 rho rotation offsets in 1..62
  logic integer KeccakRho(integer i) =
    (i < 0 || i >= 24) ? 0 :
      (i < 12 ?
        (i < 6 ?
          (i < 3 ?
            (i < 1 ? 1 : (i < 2 ? 3 : 6))
          : (i < 4 ? 10 : (i < 5 ? 15 : 21)))
        : (i < 9 ?
            (i < 7 ? 28 : (i < 8 ? 36 : 45))
          : (i < 10 ? 55 : (i < 11 ? 2 : 14))))
      : (i < 18 ?
          (i < 15 ?
            (i < 13 ? 27 : (i < 14 ? 41 : 56))
          : (i < 16 ? 8 : (i < 17 ? 25 : 43)))
        : (i < 21 ?
            (i < 19 ? 62 : (i < 20 ? 18 : 39))
          : (i < 22 ? 61 : (i < 23 ? 20 : 44)))));

  // Balanced binary decision tree for the 24 pi-cycle target lane indices in 1..24
  logic integer KeccakPi(integer i) =
    (i < 0 || i >= 24) ? 0 :
      (i < 12 ?
        (i < 6 ?
          (i < 3 ?
            (i < 1 ? 10 : (i < 2 ? 7 : 11))
          : (i < 4 ? 17 : (i < 5 ? 18 : 3)))
        : (i < 9 ?
            (i < 7 ? 5 : (i < 8 ? 16 : 8))
          : (i < 10 ? 21 : (i < 11 ? 24 : 4))))
      : (i < 18 ?
          (i < 15 ?
            (i < 13 ? 15 : (i < 14 ? 23 : 19))
          : (i < 16 ? 13 : (i < 17 ? 12 : 2)))
        : (i < 21 ?
            (i < 19 ? 20 : (i < 20 ? 14 : 22))
          : (i < 22 ? 9 : (i < 23 ? 6 : 1)))));

  // 64-bit left rotation for 1 <= r <= 63
  logic uint64_t KeccakRotl64(uint64_t x, integer r) =
    (uint64_t)(((uint64_t)(x << r)) | ((uint64_t)(x >> (64 - r))));

  // 5-lane column parity helper for theta step
  logic uint64_t KeccakColParity(uint64_t a0, uint64_t a1, uint64_t a2,
                                 uint64_t a3, uint64_t a4) =
    (uint64_t)(a0 ^ a1 ^ a2 ^ a3 ^ a4);
*/

/*@
  requires round < KECCAK_ROUNDS;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == KeccakRC((integer)round);
*/
uint64_t keccak_rc_const(uint32_t round);

/*@
  requires idx < KECCAK_ROUNDS;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == KeccakRho((integer)idx);
  ensures 1 <= \result <= 62;
*/
uint32_t keccak_rho_const(uint32_t idx);

/*@
  requires idx < KECCAK_ROUNDS;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == KeccakPi((integer)idx);
  ensures 1 <= \result <= 24;
*/
uint32_t keccak_pi_const(uint32_t idx);

/*@
  requires 1 <= r <= 63;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == KeccakRotl64(x, (integer)r);
*/
uint64_t keccak_rotl64(uint64_t x, uint32_t r);

/*@
  requires \valid(lanes + (0 .. KECCAK_STATE_LANES - 1));
  terminates \true;
  exits \false;
  assigns lanes[0 .. KECCAK_STATE_LANES - 1];
  ensures \forall integer x, y; 0 <= x < 5 && 0 <= y < 5 ==>
    lanes[x + 5 * y] ==
      (uint64_t)(\old(lanes[x + 5 * y]) ^
        (uint64_t)(KeccakColParity(\old(lanes[(x + 4) % 5]),
                                   \old(lanes[(x + 4) % 5 + 5]),
                                   \old(lanes[(x + 4) % 5 + 10]),
                                   \old(lanes[(x + 4) % 5 + 15]),
                                   \old(lanes[(x + 4) % 5 + 20])) ^
                   KeccakRotl64(KeccakColParity(\old(lanes[(x + 1) % 5]),
                                                \old(lanes[(x + 1) % 5 + 5]),
                                                \old(lanes[(x + 1) % 5 + 10]),
                                                \old(lanes[(x + 1) % 5 + 15]),
                                                \old(lanes[(x + 1) % 5 + 20])), 1)));
*/
void keccak_theta(uint64_t lanes[25]);

/*@
  requires \valid(lanes + (0 .. KECCAK_STATE_LANES - 1));
  terminates \true;
  exits \false;
  assigns lanes[1 .. KECCAK_STATE_LANES - 1];
  ensures lanes[0] == \old(lanes[0]);
*/
void keccak_rho_pi(uint64_t lanes[25]);

/*@
  requires \valid(lanes + (0 .. KECCAK_STATE_LANES - 1));
  terminates \true;
  exits \false;
  assigns lanes[0 .. KECCAK_STATE_LANES - 1];
  ensures \forall integer y, x; 0 <= y < 5 && 0 <= x < 5 ==>
    lanes[x + 5 * y] ==
      (uint64_t)(\old(lanes[x + 5 * y]) ^
        (uint64_t)((uint64_t)(~\old(lanes[((x + 1) % 5) + 5 * y])) &
                   \old(lanes[((x + 2) % 5) + 5 * y])));
*/
void keccak_chi(uint64_t lanes[25]);

/*@
  requires \valid(lanes + (0 .. KECCAK_STATE_LANES - 1));
  requires round < KECCAK_ROUNDS;
  terminates \true;
  exits \false;
  assigns lanes[0];
  ensures lanes[0] == (uint64_t)(\old(lanes[0]) ^ KeccakRC((integer)round));
  ensures \forall integer i; 1 <= i < KECCAK_STATE_LANES ==> lanes[i] == \old(lanes[i]);
*/
void keccak_iota(uint64_t lanes[25], uint32_t round);

/*@
  requires \valid(lanes + (0 .. KECCAK_STATE_LANES - 1));
  requires round < KECCAK_ROUNDS;
  terminates \true;
  exits \false;
  assigns lanes[0 .. KECCAK_STATE_LANES - 1];
*/
void keccak_round(uint64_t lanes[25], uint32_t round);

/*@
  requires \valid(lanes + (0 .. KECCAK_STATE_LANES - 1));
  terminates \true;
  exits \false;
  assigns lanes[0 .. KECCAK_STATE_LANES - 1];
*/
void keccak_f1600(uint64_t lanes[25]);

/*@
  requires \valid(st);
  requires KeccakValidRate((integer)rate);
  requires ds == Sha3DomainSep || ds == ShakeDomainSep;
  terminates \true;
  exits \false;
  assigns *st;
  ensures KeccakValidState(st);
  ensures \forall integer i; 0 <= i < KECCAK_STATE_LANES ==> st->lanes[i] == 0;
  ensures st->rate == rate;
  ensures st->pos == 0;
  ensures st->ds == ds;
  ensures st->finalized == 0;
*/
void keccak_init(keccak_state_t *st, uint32_t rate, uint8_t ds);

/*@
  requires \valid(st);
  terminates \true;
  exits \false;
  assigns *st;
  ensures KeccakValidState(st);
  ensures \forall integer i; 0 <= i < KECCAK_STATE_LANES ==> st->lanes[i] == 0;
  ensures st->rate == SHA3_256_RATE;
  ensures st->ds == Sha3DomainSep;
  ensures st->pos == 0;
  ensures st->finalized == 0;
*/
void sha3_256_init(keccak_state_t *st);

/*@
  requires \valid(st);
  terminates \true;
  exits \false;
  assigns *st;
  ensures KeccakValidState(st);
  ensures \forall integer i; 0 <= i < KECCAK_STATE_LANES ==> st->lanes[i] == 0;
  ensures st->rate == SHA3_384_RATE;
  ensures st->ds == Sha3DomainSep;
  ensures st->pos == 0;
  ensures st->finalized == 0;
*/
void sha3_384_init(keccak_state_t *st);

/*@
  requires \valid(st);
  terminates \true;
  exits \false;
  assigns *st;
  ensures KeccakValidState(st);
  ensures \forall integer i; 0 <= i < KECCAK_STATE_LANES ==> st->lanes[i] == 0;
  ensures st->rate == SHA3_512_RATE;
  ensures st->ds == Sha3DomainSep;
  ensures st->pos == 0;
  ensures st->finalized == 0;
*/
void sha3_512_init(keccak_state_t *st);

/*@
  requires \valid(st);
  terminates \true;
  exits \false;
  assigns *st;
  ensures KeccakValidState(st);
  ensures \forall integer i; 0 <= i < KECCAK_STATE_LANES ==> st->lanes[i] == 0;
  ensures st->rate == SHAKE128_RATE;
  ensures st->ds == ShakeDomainSep;
  ensures st->pos == 0;
  ensures st->finalized == 0;
*/
void shake128_init(keccak_state_t *st);

/*@
  requires \valid(st);
  terminates \true;
  exits \false;
  assigns *st;
  ensures KeccakValidState(st);
  ensures \forall integer i; 0 <= i < KECCAK_STATE_LANES ==> st->lanes[i] == 0;
  ensures st->rate == SHAKE256_RATE;
  ensures st->ds == ShakeDomainSep;
  ensures st->pos == 0;
  ensures st->finalized == 0;
*/
void shake256_init(keccak_state_t *st);

/*@
  requires KeccakValidState(st);
  requires st->finalized == 0;
  requires in_len <= SHA3_MAX_MSG_LEN;
  requires in_len > 0 ==> \valid_read(in + (0 .. in_len - 1));
  requires in_len > 0 ==> \separated(st, in + (0 .. in_len - 1));
  terminates \true;
  exits \false;
  assigns st->lanes[0 .. KECCAK_STATE_LANES - 1], st->pos;
  ensures KeccakValidState(st);
  ensures st->rate == \old(st->rate);
  ensures st->ds == \old(st->ds);
  ensures st->finalized == 0;
*/
void keccak_absorb(keccak_state_t *st, const uint8_t *in, uint32_t in_len);

/*@
  requires KeccakValidState(st);
  requires st->finalized == 0;
  terminates \true;
  exits \false;
  assigns st->lanes[0 .. KECCAK_STATE_LANES - 1];
  ensures KeccakValidState(st);
  ensures st->rate == \old(st->rate);
  ensures st->pos == \old(st->pos);
  ensures st->ds == \old(st->ds);
  ensures st->finalized == 0;
  ensures (\old(st->pos) / 8 == (\old(st->rate) - 1) / 8) ==>
    st->lanes[\old(st->pos) / 8] ==
      (uint64_t)((uint64_t)(\old(st->lanes[\old(st->pos) / 8]) ^
                            (uint64_t)(((uint64_t)\old(st->ds)) << (8 * (\old(st->pos) % 8)))) ^
                 (uint64_t)(((uint64_t)KeccakPadEndByte) << (8 * ((\old(st->rate) - 1) % 8))));
  ensures (\old(st->pos) / 8 == (\old(st->rate) - 1) / 8) ==>
    \forall integer k; 0 <= k < KECCAK_STATE_LANES && k != \old(st->pos) / 8 ==>
      st->lanes[k] == \old(st->lanes[k]);
  ensures (\old(st->pos) / 8 != (\old(st->rate) - 1) / 8) ==>
    st->lanes[\old(st->pos) / 8] ==
      (uint64_t)(\old(st->lanes[\old(st->pos) / 8]) ^
                 (uint64_t)(((uint64_t)\old(st->ds)) << (8 * (\old(st->pos) % 8))));
  ensures (\old(st->pos) / 8 != (\old(st->rate) - 1) / 8) ==>
    st->lanes[(\old(st->rate) - 1) / 8] ==
      (uint64_t)(\old(st->lanes[(\old(st->rate) - 1) / 8]) ^
                 (uint64_t)(((uint64_t)KeccakPadEndByte) << (8 * ((\old(st->rate) - 1) % 8))));
  ensures (\old(st->pos) / 8 != (\old(st->rate) - 1) / 8) ==>
    \forall integer k; 0 <= k < KECCAK_STATE_LANES &&
      k != \old(st->pos) / 8 && k != (\old(st->rate) - 1) / 8 ==>
      st->lanes[k] == \old(st->lanes[k]);
*/
void keccak_pad_block(keccak_state_t *st);

/*@
  requires KeccakValidState(st);
  requires st->finalized == 0;
  terminates \true;
  exits \false;
  assigns st->lanes[0 .. KECCAK_STATE_LANES - 1], st->pos, st->finalized;
  ensures KeccakValidState(st);
  ensures st->rate == \old(st->rate);
  ensures st->ds == \old(st->ds);
  ensures st->pos == 0;
  ensures st->finalized == 1;
*/
void keccak_finalize(keccak_state_t *st);

/*@
  requires KeccakValidState(st);
  requires st->finalized == 1;
  requires out_len <= SHAKE_MAX_OUT_LEN;
  requires out_len > 0 ==> \valid(out + (0 .. out_len - 1));
  requires out_len > 0 ==> \separated(st, out + (0 .. out_len - 1));
  terminates \true;
  exits \false;
  assigns st->lanes[0 .. KECCAK_STATE_LANES - 1], st->pos, out[0 .. out_len - 1];
  ensures KeccakValidState(st);
  ensures st->rate == \old(st->rate);
  ensures st->ds == \old(st->ds);
  ensures st->finalized == 1;
*/
void keccak_squeeze(keccak_state_t *st, uint8_t *out, uint32_t out_len);

/*@
  requires msg_len <= SHA3_MAX_MSG_LEN;
  requires msg_len > 0 ==> \valid_read(msg + (0 .. msg_len - 1));
  requires \valid(out + (0 .. SHA3_256_DIGEST_LEN - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. SHA3_256_DIGEST_LEN - 1];
*/
void sha3_256(const uint8_t *msg, uint32_t msg_len, uint8_t out[32]);

/*@
  requires msg_len <= SHA3_MAX_MSG_LEN;
  requires msg_len > 0 ==> \valid_read(msg + (0 .. msg_len - 1));
  requires \valid(out + (0 .. SHA3_384_DIGEST_LEN - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. SHA3_384_DIGEST_LEN - 1];
*/
void sha3_384(const uint8_t *msg, uint32_t msg_len, uint8_t out[48]);

/*@
  requires msg_len <= SHA3_MAX_MSG_LEN;
  requires msg_len > 0 ==> \valid_read(msg + (0 .. msg_len - 1));
  requires \valid(out + (0 .. SHA3_512_DIGEST_LEN - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. SHA3_512_DIGEST_LEN - 1];
*/
void sha3_512(const uint8_t *msg, uint32_t msg_len, uint8_t out[64]);

/*@
  requires msg_len <= SHA3_MAX_MSG_LEN;
  requires out_len <= SHAKE_MAX_OUT_LEN;
  requires msg_len > 0 ==> \valid_read(msg + (0 .. msg_len - 1));
  requires out_len > 0 ==> \valid(out + (0 .. out_len - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. out_len - 1];
*/
void shake128(const uint8_t *msg, uint32_t msg_len, uint8_t *out, uint32_t out_len);

/*@
  requires msg_len <= SHA3_MAX_MSG_LEN;
  requires out_len <= SHAKE_MAX_OUT_LEN;
  requires msg_len > 0 ==> \valid_read(msg + (0 .. msg_len - 1));
  requires out_len > 0 ==> \valid(out + (0 .. out_len - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. out_len - 1];
*/
void shake256(const uint8_t *msg, uint32_t msg_len, uint8_t *out, uint32_t out_len);

#endif /* SHA3_KECCAK_SPEC_H */
