/*
 * sha384_core.c -- Pure ISO C99 FIPS 180-4 SHA-384 implementation.
 *
 * Uses pure C99 (len_hi, len_lo) 128-bit bit counter (zero __uint128_t),
 * explicit big-endian byte loads/stores (zero uint64_t* <-> uint8_t* casts),
 * zero short-circuit && / || inside loop if statements, and zero-initialized
 * local scratch arrays.
 *
 * Verified against closed, zero-axiom ACSL contracts in sha384_spec.h.
 */
#include "sha384_spec.h"

static const uint64_t SHA384_H0[SHA384_STATE_WORDS] = {
  0xcbbb9d5dc1059ed8ULL, 0x629a292a367cd507ULL,
  0x9159015a3070dd17ULL, 0x152fecd8f70e5939ULL,
  0x67332667ffc00b31ULL, 0x8eb44a8768581511ULL,
  0xdb0c2e0d64f98fa7ULL, 0x47b5481dbefa4fa4ULL
};

static const uint64_t SHA384_K[SHA384_ROUNDS] = {
  0x428a2f98d728ae22ULL, 0x7137449123ef65cdULL,
  0xb5c0fbcfec4d3b2fULL, 0xe9b5dba58189dbbcULL,
  0x3956c25bf348b538ULL, 0x59f111f1b605d019ULL,
  0x923f82a4af194f9bULL, 0xab1c5ed5da6d8118ULL,
  0xd807aa98a3030242ULL, 0x12835b0145706fbeULL,
  0x243185be4ee4b28cULL, 0x550c7dc3d5ffb4e2ULL,
  0x72be5d74f27b896fULL, 0x80deb1fe3b1696b1ULL,
  0x9bdc06a725c71235ULL, 0xc19bf174cf692694ULL,
  0xe49b69c19ef14ad2ULL, 0xefbe4786384f25e3ULL,
  0x0fc19dc68b8cd5b5ULL, 0x240ca1cc77ac9c65ULL,
  0x2de92c6f592b0275ULL, 0x4a7484aa6ea6e483ULL,
  0x5cb0a9dcbd41fbd4ULL, 0x76f988da831153b5ULL,
  0x983e5152ee66dfabULL, 0xa831c66d2db43210ULL,
  0xb00327c898fb213fULL, 0xbf597fc7beef0ee4ULL,
  0xc6e00bf33da88fc2ULL, 0xd5a79147930aa725ULL,
  0x06ca6351e003826fULL, 0x142929670a0e6e70ULL,
  0x27b70a8546d22ffcULL, 0x2e1b21385c26c926ULL,
  0x4d2c6dfc5ac42aedULL, 0x53380d139d95b3dfULL,
  0x650a73548baf63deULL, 0x766a0abb3c77b2a8ULL,
  0x81c2c92e47edaee6ULL, 0x92722c851482353bULL,
  0xa2bfe8a14cf10364ULL, 0xa81a664bbc423001ULL,
  0xc24b8b70d0f89791ULL, 0xc76c51a30654be30ULL,
  0xd192e819d6ef5218ULL, 0xd69906245565a910ULL,
  0xf40e35855771202aULL, 0x106aa07032bbd1b8ULL,
  0x19a4c116b8d2d0c8ULL, 0x1e376c085141ab53ULL,
  0x2748774cdf8eeb99ULL, 0x34b0bcb5e19b48a8ULL,
  0x391c0cb3c5c95a63ULL, 0x4ed8aa4ae3418acbULL,
  0x5b9cca4f7763e373ULL, 0x682e6ff3d6b2b8a3ULL,
  0x748f82ee5defb2fcULL, 0x78a5636f43172f60ULL,
  0x84c87814a1f0ab72ULL, 0x8cc702081a6439ecULL,
  0x90befffa23631e28ULL, 0xa4506cebde82bde9ULL,
  0xbef9a3f7b2c67915ULL, 0xc67178f2e372532bULL,
  0xca273eceea26619cULL, 0xd186b8c721c0c207ULL,
  0xeada7dd6cde0eb1eULL, 0xf57d4f7fee6ed178ULL,
  0x06f067aa72176fbaULL, 0x0a637dc5a2c898a6ULL,
  0x113f9804bef90daeULL, 0x1b710b35131c471bULL,
  0x28db77f523047d84ULL, 0x32caab7b40c72493ULL,
  0x3c9ebe0a15c9bebcULL, 0x431d67c49c100d4cULL,
  0x4cc5d4becb3e42b6ULL, 0x597f299cfc657e2aULL,
  0x5fcb6fab3ad6faecULL, 0x6c44198c4a475817ULL
};

uint64_t sha384_h0_const(uint32_t idx) {
  return SHA384_H0[idx];
}

uint64_t sha384_k_const(uint32_t idx) {
  return SHA384_K[idx];
}

uint64_t sha384_rotr64(uint64_t x, uint32_t r) {
  return (x >> r) | (x << (64U - r));
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == Sha384Ch(x, y, z);
*/
static uint64_t sha384_ch(uint64_t x, uint64_t y, uint64_t z) {
  return (x & y) ^ ((~x) & z);
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == Sha384Maj(x, y, z);
*/
static uint64_t sha384_maj(uint64_t x, uint64_t y, uint64_t z) {
  return (x & y) ^ (x & z) ^ (y & z);
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == Sha384Sigma0(x);
*/
static uint64_t sha384_big_sigma0(uint64_t x) {
  return sha384_rotr64(x, 28U) ^ sha384_rotr64(x, 34U) ^ sha384_rotr64(x, 39U);
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == Sha384Sigma1(x);
*/
static uint64_t sha384_big_sigma1(uint64_t x) {
  return sha384_rotr64(x, 14U) ^ sha384_rotr64(x, 18U) ^ sha384_rotr64(x, 41U);
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == Sha384SmallSigma0(x);
*/
static uint64_t sha384_small_sigma0(uint64_t x) {
  return sha384_rotr64(x, 1U) ^ sha384_rotr64(x, 8U) ^ (x >> 7U);
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == Sha384SmallSigma1(x);
*/
static uint64_t sha384_small_sigma1(uint64_t x) {
  return sha384_rotr64(x, 19U) ^ sha384_rotr64(x, 61U) ^ (x >> 6U);
}

uint64_t sha384_load_be64(const uint8_t b[8]) {
  return ((uint64_t)b[0] << 56U) |
         ((uint64_t)b[1] << 48U) |
         ((uint64_t)b[2] << 40U) |
         ((uint64_t)b[3] << 32U) |
         ((uint64_t)b[4] << 24U) |
         ((uint64_t)b[5] << 16U) |
         ((uint64_t)b[6] << 8U)  |
         (uint64_t)b[7];
}

void sha384_store_be64(uint8_t b[8], uint64_t v) {
  b[0] = (uint8_t)(v >> 56U);
  b[1] = (uint8_t)(v >> 48U);
  b[2] = (uint8_t)(v >> 40U);
  b[3] = (uint8_t)(v >> 32U);
  b[4] = (uint8_t)(v >> 24U);
  b[5] = (uint8_t)(v >> 16U);
  b[6] = (uint8_t)(v >> 8U);
  b[7] = (uint8_t)v;
}

void sha384_add_bits(sha384_state_t *st, uint32_t nbytes) {
  uint64_t add_bits = (uint64_t)nbytes * 8ULL;
  uint64_t new_lo = st->len_lo + add_bits;
  if (new_lo < st->len_lo) {
    st->len_hi += 1ULL;
  }
  st->len_lo = new_lo;
}

void sha384_compress_block(uint64_t h[8], const uint8_t block[128]) {
  uint64_t w[SHA384_ROUNDS] = { 0ULL };
  uint64_t a;
  uint64_t b;
  uint64_t c;
  uint64_t d;
  uint64_t e;
  uint64_t f;
  uint64_t g;
  uint64_t hv;
  uint32_t t;

  /*@
    loop invariant 0 <= t <= 16;
    loop assigns t, w[0 .. 15];
    loop variant 16 - t;
  */
  for (t = 0U; t < 16U; t++) {
    w[t] = sha384_load_be64(&block[t * 8U]);
  }

  /*@
    loop invariant 16 <= t <= SHA384_ROUNDS;
    loop assigns t, w[16 .. SHA384_ROUNDS - 1];
    loop variant SHA384_ROUNDS - t;
  */
  for (t = 16U; t < SHA384_ROUNDS; t++) {
    uint64_t s1 = sha384_small_sigma1(w[t - 2U]);
    uint64_t s0 = sha384_small_sigma0(w[t - 15U]);
    w[t] = s1 + w[t - 7U] + s0 + w[t - 16U];
  }

  a = h[0];
  b = h[1];
  c = h[2];
  d = h[3];
  e = h[4];
  f = h[5];
  g = h[6];
  hv = h[7];

  /*@
    loop invariant 0 <= t <= SHA384_ROUNDS;
    loop assigns t, a, b, c, d, e, f, g, hv;
    loop variant SHA384_ROUNDS - t;
  */
  for (t = 0U; t < SHA384_ROUNDS; t++) {
    uint64_t t1 = hv + sha384_big_sigma1(e) + sha384_ch(e, f, g) + sha384_k_const(t) + w[t];
    uint64_t t2 = sha384_big_sigma0(a) + sha384_maj(a, b, c);
    hv = g;
    g = f;
    f = e;
    e = d + t1;
    d = c;
    c = b;
    b = a;
    a = t1 + t2;
  }

  h[0] += a;
  h[1] += b;
  h[2] += c;
  h[3] += d;
  h[4] += e;
  h[5] += f;
  h[6] += g;
  h[7] += hv;

  /*@
    loop invariant 0 <= t <= SHA384_ROUNDS;
    loop assigns t, w[0 .. SHA384_ROUNDS - 1];
    loop variant SHA384_ROUNDS - t;
  */
  for (t = 0U; t < SHA384_ROUNDS; t++) {
    w[t] = 0ULL;
  }
}

void sha384_init(sha384_state_t *st) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= SHA384_STATE_WORDS;
    loop invariant \forall integer k; 0 <= k < i ==> st->h[k] == Sha384H0(k);
    loop assigns i, st->h[0 .. SHA384_STATE_WORDS - 1];
    loop variant SHA384_STATE_WORDS - i;
  */
  for (i = 0U; i < SHA384_STATE_WORDS; i++) {
    st->h[i] = sha384_h0_const(i);
  }

  /*@
    loop invariant 0 <= i <= SHA384_BLOCK_LEN;
    loop invariant \forall integer k; 0 <= k < i ==> st->buf[k] == 0;
    loop assigns i, st->buf[0 .. SHA384_BLOCK_LEN - 1];
    loop variant SHA384_BLOCK_LEN - i;
  */
  for (i = 0U; i < SHA384_BLOCK_LEN; i++) {
    st->buf[i] = 0U;
  }

  st->buf_len = 0U;
  st->len_hi = 0ULL;
  st->len_lo = 0ULL;
}

void sha384_update(sha384_state_t *st, const uint8_t *data, uint32_t len) {
  uint32_t i;

  if (len == 0U) {
    return;
  }

  sha384_add_bits(st, len);

  /*@
    loop invariant 0 <= i <= len;
    loop invariant st->buf_len < SHA384_BLOCK_LEN;
    loop assigns i, st->buf[0 .. SHA384_BLOCK_LEN - 1], st->buf_len, st->h[0 .. SHA384_STATE_WORDS - 1];
    loop variant len - i;
  */
  for (i = 0U; i < len; i++) {
    st->buf[st->buf_len] = data[i];
    st->buf_len += 1U;
    if (st->buf_len == SHA384_BLOCK_LEN) {
      sha384_compress_block(st->h, st->buf);
      st->buf_len = 0U;
    }
  }
}

void sha384_final(sha384_state_t *st, uint8_t out[48]) {
  uint64_t total_hi = st->len_hi;
  uint64_t total_lo = st->len_lo;
  uint32_t i;

  st->buf[st->buf_len] = 0x80U;
  st->buf_len += 1U;

  if (st->buf_len > 112U) {
    /*@
      loop invariant st->buf_len <= i <= SHA384_BLOCK_LEN;
      loop assigns i, st->buf[0 .. SHA384_BLOCK_LEN - 1];
      loop variant SHA384_BLOCK_LEN - i;
    */
    for (i = st->buf_len; i < SHA384_BLOCK_LEN; i++) {
      st->buf[i] = 0U;
    }
    sha384_compress_block(st->h, st->buf);
    st->buf_len = 0U;
  }

  /*@
    loop invariant st->buf_len <= i <= 112;
    loop assigns i, st->buf[0 .. 111];
    loop variant 112 - i;
  */
  for (i = st->buf_len; i < 112U; i++) {
    st->buf[i] = 0U;
  }

  sha384_store_be64(&st->buf[112], total_hi);
  sha384_store_be64(&st->buf[120], total_lo);
  sha384_compress_block(st->h, st->buf);

  /*@
    loop invariant 0 <= i <= 6;
    loop invariant \forall integer k; 0 <= k < i ==> out[8 * k]     == (uint8_t)(st->h[k] >> 56);
    loop invariant \forall integer k; 0 <= k < i ==> out[8 * k + 1] == (uint8_t)(st->h[k] >> 48);
    loop invariant \forall integer k; 0 <= k < i ==> out[8 * k + 2] == (uint8_t)(st->h[k] >> 40);
    loop invariant \forall integer k; 0 <= k < i ==> out[8 * k + 3] == (uint8_t)(st->h[k] >> 32);
    loop invariant \forall integer k; 0 <= k < i ==> out[8 * k + 4] == (uint8_t)(st->h[k] >> 24);
    loop invariant \forall integer k; 0 <= k < i ==> out[8 * k + 5] == (uint8_t)(st->h[k] >> 16);
    loop invariant \forall integer k; 0 <= k < i ==> out[8 * k + 6] == (uint8_t)(st->h[k] >> 8);
    loop invariant \forall integer k; 0 <= k < i ==> out[8 * k + 7] == (uint8_t)(st->h[k]);
    loop assigns i, out[0 .. SHA384_DIGEST_LEN - 1];
    loop variant 6 - i;
  */
  for (i = 0U; i < 6U; i++) {
    uint64_t word = st->h[i];
    out[8U * i]      = (uint8_t)(word >> 56U);
    out[8U * i + 1U] = (uint8_t)(word >> 48U);
    out[8U * i + 2U] = (uint8_t)(word >> 40U);
    out[8U * i + 3U] = (uint8_t)(word >> 32U);
    out[8U * i + 4U] = (uint8_t)(word >> 24U);
    out[8U * i + 5U] = (uint8_t)(word >> 16U);
    out[8U * i + 6U] = (uint8_t)(word >> 8U);
    out[8U * i + 7U] = (uint8_t)word;
  }

  st->buf_len = 0U;
}

void sha384_hash(const uint8_t *msg, uint32_t msg_len, uint8_t out[48]) {
  sha384_state_t st;
  sha384_init(&st);
  if (msg_len > 0U) {
    sha384_update(&st, msg, msg_len);
  }
  sha384_final(&st, out);
}
