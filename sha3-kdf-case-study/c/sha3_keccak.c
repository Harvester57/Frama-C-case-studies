/*
 * sha3_keccak.c -- Pure ISO C99 constant-time FIPS 202 Keccak-f[1600],
 * bounded streaming sponge (ML-KEM-1024 reusable), SHA3-256/384/512,
 * and SHAKE128/256.
 *
 * Verified against the fully closed ACSL specification in sha3_keccak_spec.h.
 * Zero pointer casts between uint64_t and uint8_t; zero short-circuit &&/|| in loop ifs.
 */
#include "sha3_keccak_spec.h"

static const uint64_t KECCAK_RC[KECCAK_ROUNDS] = {
  0x0000000000000001ULL, 0x0000000000008082ULL,
  0x800000000000808aULL, 0x8000000080008000ULL,
  0x000000000000808bULL, 0x0000000080000001ULL,
  0x8000000080008081ULL, 0x8000000000008009ULL,
  0x000000000000008aULL, 0x0000000000000088ULL,
  0x0000000080008009ULL, 0x000000008000000aULL,
  0x000000008000808bULL, 0x800000000000008bULL,
  0x8000000000008089ULL, 0x8000000000008003ULL,
  0x8000000000008002ULL, 0x8000000000000080ULL,
  0x000000000000800aULL, 0x800000008000000aULL,
  0x8000000080008081ULL, 0x8000000000008080ULL,
  0x0000000080000001ULL, 0x8000000080008008ULL
};

static const uint32_t KECCAK_RHO[KECCAK_ROUNDS] = {
  1U, 3U, 6U, 10U, 15U, 21U, 28U, 36U,
  45U, 55U, 2U, 14U, 27U, 41U, 56U, 8U,
  25U, 43U, 62U, 18U, 39U, 61U, 20U, 44U
};

static const uint32_t KECCAK_PI[KECCAK_ROUNDS] = {
  10U, 7U, 11U, 17U, 18U, 3U, 5U, 16U,
  8U, 21U, 24U, 4U, 15U, 23U, 19U, 13U,
  12U, 2U, 20U, 14U, 22U, 9U, 6U, 1U
};

uint64_t keccak_rc_const(uint32_t round) {
  return KECCAK_RC[round];
}

uint32_t keccak_rho_const(uint32_t idx) {
  return KECCAK_RHO[idx];
}

uint32_t keccak_pi_const(uint32_t idx) {
  return KECCAK_PI[idx];
}

uint64_t keccak_rotl64(uint64_t x, uint32_t r) {
  return (uint64_t)(((uint64_t)(x << r)) | ((uint64_t)(x >> (64U - r))));
}

void keccak_theta(uint64_t lanes[25]) {
  uint64_t c[5] = { 0ULL, 0ULL, 0ULL, 0ULL, 0ULL };
  uint64_t d[5] = { 0ULL, 0ULL, 0ULL, 0ULL, 0ULL };
  uint32_t x = 0U;
  uint32_t y = 0U;

  /*@
    loop invariant 0 <= x <= 5;
    loop invariant \forall integer k; 0 <= k < x ==>
      c[k] == KeccakColParity(lanes[k], lanes[k + 5], lanes[k + 10],
                              lanes[k + 15], lanes[k + 20]);
    loop assigns x, c[0 .. 4];
    loop variant 5 - x;
  */
  for (x = 0U; x < 5U; x++) {
    c[x] = lanes[x] ^ lanes[x + 5U] ^ lanes[x + 10U] ^ lanes[x + 15U] ^ lanes[x + 20U];
  }

  /*@
    loop invariant 0 <= x <= 5;
    loop invariant \forall integer k; 0 <= k < x ==>
      d[k] == (uint64_t)(c[(k + 4) % 5] ^ KeccakRotl64(c[(k + 1) % 5], 1));
    loop assigns x, d[0 .. 4];
    loop variant 5 - x;
  */
  for (x = 0U; x < 5U; x++) {
    uint32_t prev_x = (x + 4U) % 5U;
    uint32_t next_x = (x + 1U) % 5U;
    d[x] = c[prev_x] ^ keccak_rotl64(c[next_x], 1U);
  }

  /*@
    loop invariant 0 <= y <= 5;
    loop invariant \forall integer j, i; 0 <= j < y && 0 <= i < 5 ==>
      lanes[i + 5 * j] == (uint64_t)(\at(lanes[i + 5 * j], Pre) ^ d[i]);
    loop invariant \forall integer j, i; y <= j < 5 && 0 <= i < 5 ==>
      lanes[i + 5 * j] == \at(lanes[i + 5 * j], Pre);
    loop assigns y, x, lanes[0 .. 24];
    loop variant 5 - y;
  */
  for (y = 0U; y < 5U; y++) {
    /*@
      loop invariant 0 <= x <= 5;
      loop invariant \forall integer j, i; 0 <= j < y && 0 <= i < 5 ==>
        lanes[i + 5 * j] == (uint64_t)(\at(lanes[i + 5 * j], Pre) ^ d[i]);
      loop invariant \forall integer i; 0 <= i < x ==>
        (\let idx = i + 5 * y; lanes[idx] == (uint64_t)(\at(lanes[idx], Pre) ^ d[i]));
      loop invariant \forall integer i; x <= i < 5 ==>
        (\let idx = i + 5 * y; lanes[idx] == \at(lanes[idx], Pre));
      loop invariant \forall integer j, i; y < j < 5 && 0 <= i < 5 ==>
        lanes[i + 5 * j] == \at(lanes[i + 5 * j], Pre);
      loop assigns x, lanes[5 * y .. 5 * y + 4];
      loop variant 5 - x;
    */
    for (x = 0U; x < 5U; x++) {
      lanes[x + (5U * y)] ^= d[x];
    }
  }
}

void keccak_rho_pi(uint64_t lanes[25]) {
  uint64_t current = lanes[1];
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= KECCAK_ROUNDS;
    loop invariant lanes[0] == \at(lanes[0], Pre);
    loop assigns i, current, lanes[1 .. 24];
    loop variant KECCAK_ROUNDS - i;
  */
  for (i = 0U; i < KECCAK_ROUNDS; i++) {
    uint32_t target = keccak_pi_const(i);
    uint32_t rot = keccak_rho_const(i);
    uint64_t next_val = lanes[target];
    lanes[target] = keccak_rotl64(current, rot);
    current = next_val;
  }
}

void keccak_chi(uint64_t lanes[25]) {
  uint64_t b[5] = { 0ULL, 0ULL, 0ULL, 0ULL, 0ULL };
  uint32_t y = 0U;
  uint32_t x = 0U;

  /*@
    loop invariant 0 <= y <= 5;
    loop invariant \forall integer j, i; 0 <= j < y && 0 <= i < 5 ==>
      lanes[i + 5 * j] ==
        (uint64_t)(\at(lanes[i + 5 * j], Pre) ^
          (uint64_t)((uint64_t)(~\at(lanes[((i + 1) % 5) + 5 * j], Pre)) &
                     \at(lanes[((i + 2) % 5) + 5 * j], Pre)));
    loop invariant \forall integer j, i; y <= j < 5 && 0 <= i < 5 ==>
      lanes[i + 5 * j] == \at(lanes[i + 5 * j], Pre);
    loop assigns y, x, b[0 .. 4], lanes[0 .. 24];
    loop variant 5 - y;
  */
  for (y = 0U; y < 5U; y++) {
    /*@
      loop invariant 0 <= x <= 5;
      loop invariant \forall integer i; 0 <= i < x ==>
        (\let idx = i + 5 * y; b[i] == \at(lanes[idx], Pre));
      loop assigns x, b[0 .. 4];
      loop variant 5 - x;
    */
    for (x = 0U; x < 5U; x++) {
      b[x] = lanes[x + (5U * y)];
    }

    /*@
      loop invariant 0 <= x <= 5;
      loop invariant \forall integer j, i; 0 <= j < y && 0 <= i < 5 ==>
        lanes[i + 5 * j] ==
          (uint64_t)(\at(lanes[i + 5 * j], Pre) ^
            (uint64_t)((uint64_t)(~\at(lanes[((i + 1) % 5) + 5 * j], Pre)) &
                       \at(lanes[((i + 2) % 5) + 5 * j], Pre)));
      loop invariant \forall integer i; 0 <= i < x ==>
        (\let row = (integer)y;
         lanes[i + 5 * row] ==
           (uint64_t)(\at(lanes[i + 5 * row], Pre) ^
             (uint64_t)((uint64_t)(~\at(lanes[((i + 1) % 5) + 5 * row], Pre)) &
                        \at(lanes[((i + 2) % 5) + 5 * row], Pre))));
      loop invariant \forall integer j, i; y < j < 5 && 0 <= i < 5 ==>
        lanes[i + 5 * j] == \at(lanes[i + 5 * j], Pre);
      loop assigns x, lanes[5 * y .. 5 * y + 4];
      loop variant 5 - x;
    */
    for (x = 0U; x < 5U; x++) {
      uint32_t x1 = (x + 1U) % 5U;
      uint32_t x2 = (x + 2U) % 5U;
      /*@ assert \let idx0 = (integer)x + 5 * (integer)y; b[x] == \at(lanes[idx0], Pre); */
      /*@ assert \let idx1 = (integer)x1 + 5 * (integer)y; b[x1] == \at(lanes[idx1], Pre); */
      /*@ assert \let idx2 = (integer)x2 + 5 * (integer)y; b[x2] == \at(lanes[idx2], Pre); */
      lanes[x + (5U * y)] = b[x] ^ ((~b[x1]) & b[x2]);
    }
  }
}

void keccak_iota(uint64_t lanes[25], uint32_t round) {
  lanes[0] ^= keccak_rc_const(round);
}

void keccak_round(uint64_t lanes[25], uint32_t round) {
  keccak_theta(lanes);
  keccak_rho_pi(lanes);
  keccak_chi(lanes);
  keccak_iota(lanes, round);
}

void keccak_f1600(uint64_t lanes[25]) {
  uint32_t round = 0U;

  /*@
    loop invariant 0 <= round <= KECCAK_ROUNDS;
    loop assigns round, lanes[0 .. 24];
    loop variant KECCAK_ROUNDS - round;
  */
  for (round = 0U; round < KECCAK_ROUNDS; round++) {
    keccak_round(lanes, round);
  }
}

void keccak_init(keccak_state_t *st, uint32_t rate, uint8_t ds) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= KECCAK_STATE_LANES;
    loop invariant \forall integer k; 0 <= k < i ==> st->lanes[k] == 0;
    loop assigns i, st->lanes[0 .. 24];
    loop variant KECCAK_STATE_LANES - i;
  */
  for (i = 0U; i < KECCAK_STATE_LANES; i++) {
    st->lanes[i] = 0ULL;
  }

  st->rate = rate;
  st->pos = 0U;
  st->ds = ds;
  st->finalized = 0U;
}

void sha3_256_init(keccak_state_t *st) {
  keccak_init(st, SHA3_256_RATE, (uint8_t)KECCAK_DS_SHA3);
}

void sha3_384_init(keccak_state_t *st) {
  keccak_init(st, SHA3_384_RATE, (uint8_t)KECCAK_DS_SHA3);
}

void sha3_512_init(keccak_state_t *st) {
  keccak_init(st, SHA3_512_RATE, (uint8_t)KECCAK_DS_SHA3);
}

void shake128_init(keccak_state_t *st) {
  keccak_init(st, SHAKE128_RATE, (uint8_t)KECCAK_DS_SHAKE);
}

void shake256_init(keccak_state_t *st) {
  keccak_init(st, SHAKE256_RATE, (uint8_t)KECCAK_DS_SHAKE);
}

void keccak_absorb(keccak_state_t *st, const uint8_t *in, uint32_t in_len) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= in_len;
    loop invariant KeccakValidState(st);
    loop invariant st->rate == \at(st->rate, Pre);
    loop invariant st->ds == \at(st->ds, Pre);
    loop invariant st->finalized == 0;
    loop assigns i, st->pos, st->lanes[0 .. 24];
    loop variant in_len - i;
  */
  for (i = 0U; i < in_len; i++) {
    uint32_t lane_idx = st->pos / 8U;
    uint32_t shift = 8U * (st->pos % 8U);
    st->lanes[lane_idx] ^= ((uint64_t)in[i]) << shift;
    st->pos += 1U;
    if (st->pos == st->rate) {
      keccak_f1600(st->lanes);
      st->pos = 0U;
    }
  }
}

void keccak_pad_block(keccak_state_t *st) {
  uint32_t ds_lane = st->pos / 8U;
  uint32_t ds_shift = 8U * (st->pos % 8U);
  uint32_t end_pos = st->rate - 1U;
  uint32_t end_lane = end_pos / 8U;
  uint32_t end_shift = 8U * (end_pos % 8U);

  st->lanes[ds_lane] ^= ((uint64_t)st->ds) << ds_shift;
  st->lanes[end_lane] ^= ((uint64_t)KECCAK_PAD_END_BYTE) << end_shift;
}

void keccak_finalize(keccak_state_t *st) {
  keccak_pad_block(st);
  keccak_f1600(st->lanes);
  st->pos = 0U;
  st->finalized = 1U;
}

void keccak_squeeze(keccak_state_t *st, uint8_t *out, uint32_t out_len) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= out_len;
    loop invariant KeccakValidState(st);
    loop invariant st->rate == \at(st->rate, Pre);
    loop invariant st->ds == \at(st->ds, Pre);
    loop invariant st->finalized == 1;
    loop assigns i, st->pos, st->lanes[0 .. 24], out[0 .. out_len - 1];
    loop variant out_len - i;
  */
  for (i = 0U; i < out_len; i++) {
    uint32_t lane_idx = st->pos / 8U;
    uint32_t shift = 8U * (st->pos % 8U);
    out[i] = (uint8_t)((st->lanes[lane_idx] >> shift) & 0xFFULL);
    st->pos += 1U;
    if (st->pos == st->rate) {
      keccak_f1600(st->lanes);
      st->pos = 0U;
    }
  }
}

void sha3_256(const uint8_t *msg, uint32_t msg_len, uint8_t out[32]) {
  keccak_state_t st = {
    {
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL
    },
    0U, 0U, 0U, 0U
  };
  sha3_256_init(&st);
  keccak_absorb(&st, msg, msg_len);
  keccak_finalize(&st);
  keccak_squeeze(&st, out, SHA3_256_DIGEST_LEN);
}

void sha3_384(const uint8_t *msg, uint32_t msg_len, uint8_t out[48]) {
  keccak_state_t st = {
    {
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL
    },
    0U, 0U, 0U, 0U
  };
  sha3_384_init(&st);
  keccak_absorb(&st, msg, msg_len);
  keccak_finalize(&st);
  keccak_squeeze(&st, out, SHA3_384_DIGEST_LEN);
}

void sha3_512(const uint8_t *msg, uint32_t msg_len, uint8_t out[64]) {
  keccak_state_t st = {
    {
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL
    },
    0U, 0U, 0U, 0U
  };
  sha3_512_init(&st);
  keccak_absorb(&st, msg, msg_len);
  keccak_finalize(&st);
  keccak_squeeze(&st, out, SHA3_512_DIGEST_LEN);
}

void shake128(const uint8_t *msg, uint32_t msg_len, uint8_t *out, uint32_t out_len) {
  keccak_state_t st = {
    {
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL
    },
    0U, 0U, 0U, 0U
  };
  shake128_init(&st);
  keccak_absorb(&st, msg, msg_len);
  keccak_finalize(&st);
  keccak_squeeze(&st, out, out_len);
}

void shake256(const uint8_t *msg, uint32_t msg_len, uint8_t *out, uint32_t out_len) {
  keccak_state_t st = {
    {
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
      0ULL, 0ULL, 0ULL, 0ULL, 0ULL
    },
    0U, 0U, 0U, 0U
  };
  shake256_init(&st);
  keccak_absorb(&st, msg, msg_len);
  keccak_finalize(&st);
  keccak_squeeze(&st, out, out_len);
}
