/* brainpoolP256r1 (RFC 5639 Section 3.4) Layer 1 field arithmetic over F_p.
 * Pure ISO C99: 8 x uint32_t little-endian limbs, uint64_t products only
 * (zero __uint128_t, pure by-value structs, assigns \nothing).
 *
 * Verified against closed, zero-axiom ACSL specification in bp256_field_spec.h.
 */
#include "bp256_field_spec.h"

/* ---- Trigger-guarded proved WP lemmas (zero axioms, zero quantifier pollution) ---- */

/*@
  logic integer mul_box(integer a, integer b) =
    (a < 0) ? -mul_box(-a, b) : a * b;
  lemma mul_box_def:
    \forall integer a, b;
      a >= 0 ==> mul_box(a, b) == a * b;
  lemma mul_box_nonneg:
    \forall integer a, b;
      a >= 0 ==> b >= 0 ==> 0 <= mul_box(a, b);

  logic integer cong_box(integer a, integer b, integer c) =
    (c < 0) ? -cong_box(a, b, -c) : (a - b) * c;
  lemma cong_box_def:
    \forall integer a, b, c;
      c >= 0 ==> cong_box(a, b, c) == (a - b) * c;
  lemma cong_box_zero:
    \forall integer a, b, c;
      c >= 0 ==> a == b ==> cong_box(a, b, c) == 0;
*/

/* ---- Zero-axiom loop-free ghost constant helpers (erased by C compiler) ---- */

/*@ ghost

/@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pow2_32(0) == 1;
  ensures pow2_32(1) == 4294967296;
  ensures pow2_32(7) * 268435456 == BP256_POW2_252;
  ensures pow2_32(8) == BP256_R_VAL;
@/
static void lemma_pow2_32_consts(void) {
  /@ assert pow2_32(0) == 1; @/
  /@ assert pow2_32(1) == 4294967296; @/
  /@ assert pow2_32(2) == 18446744073709551616; @/
  /@ assert pow2_32(3) == 79228162514264337593543950336; @/
  /@ assert pow2_32(4) == 340282366920938463463374607431768211456; @/
  /@ assert pow2_32(5) == 1461501637330902918203684832716283019655932542976; @/
  /@ assert pow2_32(6) == 6277101735386680763835789423207666416102355444464034512896; @/
  /@ assert pow2_32(7) == 26959946667150639794667015087019630673637144422540572481103610249216; @/
  /@ assert pow2_32(8) == BP256_R_VAL; @/
}

/@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pow2(32) == 4294967296;
@/
static void lemma_pow2_32bit(void) {
  /@ assert pow2(0) == 1; @/
  /@ assert pow2(4) == 16; @/
  /@ assert pow2(8) == 256; @/
  /@ assert pow2(12) == 4096; @/
  /@ assert pow2(16) == 65536; @/
  /@ assert pow2(20) == 1048576; @/
  /@ assert pow2(24) == 16777216; @/
  /@ assert pow2(28) == 268435456; @/
  /@ assert pow2(32) == 4294967296; @/
}

/@
  requires 0 <= k <= 256;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pow2(k + 8) == 256 * pow2(k);
@/
static void lemma_pow2_add8(int k) {
  /@ assert pow2(k + 1) == 2 * pow2(k); @/
  /@ assert pow2(k + 2) == 2 * pow2(k + 1); @/
  /@ assert pow2(k + 3) == 2 * pow2(k + 2); @/
  /@ assert pow2(k + 4) == 2 * pow2(k + 3); @/
  /@ assert pow2(k + 5) == 2 * pow2(k + 4); @/
  /@ assert pow2(k + 6) == 2 * pow2(k + 5); @/
  /@ assert pow2(k + 7) == 2 * pow2(k + 6); @/
  /@ assert pow2(k + 8) == 2 * pow2(k + 7); @/
}

/@
  requires 0 <= k <= 224;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pow2(k + 32) == 4294967296 * pow2(k);
@/
static void lemma_pow2_add32(int k) {
  lemma_pow2_add8(k);
  lemma_pow2_add8(k + 8);
  lemma_pow2_add8(k + 16);
  lemma_pow2_add8(k + 24);
}

/@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pow2(254) == 28948022309329048855892746252171976963317496166410141009864396001978282409984;
  ensures pow2(256) == BP256_R_VAL;
@/
static void lemma_pow2_256(void) {
  lemma_pow2_32_consts();
  lemma_pow2_add32(0);
  lemma_pow2_add32(32);
  lemma_pow2_add32(64);
  lemma_pow2_add32(96);
  lemma_pow2_add32(128);
  lemma_pow2_add32(160);
  lemma_pow2_add32(192);
  lemma_pow2_add32(224);
  /@ assert pow2(0) == pow2_32(0); @/
  /@ assert pow2(32) == pow2_32(1); @/
  /@ assert pow2(64) == pow2_32(2); @/
  /@ assert pow2(96) == pow2_32(3); @/
  /@ assert pow2(128) == pow2_32(4); @/
  /@ assert pow2(160) == pow2_32(5); @/
  /@ assert pow2(192) == pow2_32(6); @/
  /@ assert pow2(224) == pow2_32(7); @/
  /@ assert pow2(256) == pow2_32(8); @/
  /@ assert pow2(256) == 2 * pow2(255); @/
  /@ assert pow2(255) == 2 * pow2(254); @/
}

/@
  requires a.w[0] == 0x1f6e5377U && a.w[1] == 0x2013481dU &&
           a.w[2] == 0xd5262028U && a.w[3] == 0x6e3bf623U &&
           a.w[4] == 0x9d838d72U && a.w[5] == 0x3e660a90U &&
           a.w[6] == 0xa1eea9bcU && a.w[7] == 0xa9fb57dbU;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_val(a) == BP256_MOD;
@/
static void lemma_p_val(bp256_fe_t a) {
  lemma_pow2_32_consts();
  /@ assert fe_val_prefix(a, 1) == a.w[0]; @/
  /@ assert fe_val_prefix(a, 2) == fe_val_prefix(a, 1) + a.w[1] * pow2_32(1); @/
  /@ assert fe_val_prefix(a, 3) == fe_val_prefix(a, 2) + a.w[2] * pow2_32(2); @/
  /@ assert fe_val_prefix(a, 4) == fe_val_prefix(a, 3) + a.w[3] * pow2_32(3); @/
  /@ assert fe_val_prefix(a, 5) == fe_val_prefix(a, 4) + a.w[4] * pow2_32(4); @/
  /@ assert fe_val_prefix(a, 6) == fe_val_prefix(a, 5) + a.w[5] * pow2_32(5); @/
  /@ assert fe_val_prefix(a, 7) == fe_val_prefix(a, 6) + a.w[6] * pow2_32(6); @/
  /@ assert fe_val_prefix(a, 8) == fe_val_prefix(a, 7) + a.w[7] * pow2_32(7); @/
}

/@
  requires a.w[0] == 0xa6465b6cU && a.w[1] == 0x8cfedf7bU &&
           a.w[2] == 0x614d4f4dU && a.w[3] == 0x5cce4c26U &&
           a.w[4] == 0x6b1ac807U && a.w[5] == 0xa1ecdacdU &&
           a.w[6] == 0xe5957fa8U && a.w[7] == 0x4717aa21U;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_val(a) == BP256_P_R2_VAL;
@/
static void lemma_p_r2_val(bp256_fe_t a) {
  lemma_pow2_32_consts();
  /@ assert fe_val_prefix(a, 1) == a.w[0]; @/
  /@ assert fe_val_prefix(a, 2) == fe_val_prefix(a, 1) + a.w[1] * pow2_32(1); @/
  /@ assert fe_val_prefix(a, 3) == fe_val_prefix(a, 2) + a.w[2] * pow2_32(2); @/
  /@ assert fe_val_prefix(a, 4) == fe_val_prefix(a, 3) + a.w[3] * pow2_32(3); @/
  /@ assert fe_val_prefix(a, 5) == fe_val_prefix(a, 4) + a.w[4] * pow2_32(4); @/
  /@ assert fe_val_prefix(a, 6) == fe_val_prefix(a, 5) + a.w[5] * pow2_32(5); @/
  /@ assert fe_val_prefix(a, 7) == fe_val_prefix(a, 6) + a.w[6] * pow2_32(6); @/
  /@ assert fe_val_prefix(a, 8) == fe_val_prefix(a, 7) + a.w[7] * pow2_32(7); @/
}

*/

/* ---- Internal pure-value helpers ---- */

/*@
  requires cond == 0 || cond == 1;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \forall integer i; 0 <= i < 8 ==> \result.w[i] == (cond == 0 ? a.w[i] : b.w[i]);
  ensures fe_val(\result) == (cond == 0 ? fe_val(a) : fe_val(b));
*/
static bp256_fe_t fe_select_raw(bp256_fe_t a, bp256_fe_t b, uint32_t cond) {
  bp256_fe_t res = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  uint32_t mask = 0U - (cond & 1U);
  /*@ assert cond == 0 ==> mask == 0; */
  /*@ assert cond == 1 ==> mask == 4294967295; */
  /*@
    loop invariant 0 <= i <= 8;
    loop invariant \forall integer k; 0 <= k < i ==> res.w[k] == (cond == 0 ? a.w[k] : b.w[k]);
    loop invariant fe_val_prefix(res, i) == (cond == 0 ? fe_val_prefix(a, i) : fe_val_prefix(b, i));
    loop assigns i, res;
    loop variant 8 - i;
  */
  for (int i = 0; i < 8; i++) {
    /*@ ghost bp256_fe_t prev = res; */
    uint32_t diff = a.w[i] ^ b.w[i];
    res.w[i] = a.w[i] ^ (mask & diff);
    /*@ assert cond == 0 ==> res.w[i] == a.w[i]; */
    /*@ assert cond == 1 ==> res.w[i] == b.w[i]; */
    /*@ ghost
      int t = 0;
      /@
        loop invariant 0 <= t <= i;
        loop invariant fe_val_prefix(res, t) == fe_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert res.w[t] == prev.w[t]; @/
        /@ assert fe_val_prefix(res, t + 1) == fe_val_prefix(res, t) + res.w[t] * pow2_32(t); @/
        /@ assert fe_val_prefix(prev, t + 1) == fe_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
    */
    /*@ assert fe_val_prefix(res, i) == fe_val_prefix(prev, i); */
    /*@ assert fe_val_prefix(res, i + 1) == fe_val_prefix(res, i) + res.w[i] * pow2_32(i); */
    /*@ assert cond == 0 ==> fe_val_prefix(a, i + 1) == fe_val_prefix(a, i) + a.w[i] * pow2_32(i); */
    /*@ assert cond == 1 ==> fe_val_prefix(b, i + 1) == fe_val_prefix(b, i) + b.w[i] * pow2_32(i); */
  }
  return res;
}

/*@
  requires bit_idx < 288;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pow2_32(bit_idx / 32) >= 1;
  ensures pow2(bit_idx % 32) >= 1;
  ensures pow2(31 - (bit_idx % 32)) >= 1;
  ensures pow2(bit_idx) >= 1;
  ensures pow2(32 - (bit_idx % 32)) == 2 * pow2(31 - (bit_idx % 32));
  ensures pow2(bit_idx) <= pow2_32(bit_idx / 32) * pow2(bit_idx % 32);
  ensures pow2(bit_idx) >= pow2_32(bit_idx / 32) * pow2(bit_idx % 32);
  ensures pow2_32(bit_idx / 32 + 1) <= pow2(bit_idx) * pow2(32 - (bit_idx % 32));
  ensures pow2_32(bit_idx / 32 + 1) >= pow2(bit_idx) * pow2(32 - (bit_idx % 32));
  ensures \result == x / pow2(bit_idx % 32);
  ensures 0 <= x - \result * pow2(bit_idx % 32) < pow2(bit_idx % 32);
*/
static uint32_t shift_word_helper(uint32_t x, uint32_t bit_idx) {
  uint32_t shift = bit_idx % 32U;
  uint32_t shifted = x >> shift;
  /*@ ghost
    int lim = (int)(bit_idx / 32U);
    int sh = (int)shift;
    /@ assert lim == bit_idx / 32; @/
    /@ assert sh == bit_idx % 32; @/
    lemma_pow2_32bit();
    int tk = 0;
    /@
      loop invariant 0 <= tk <= lim;
      loop invariant pow2(32 * tk) == pow2_32(tk);
      loop invariant pow2_32(tk) >= 1;
      loop assigns tk;
      loop variant lim - tk;
    @/
    while (tk < lim) {
      int tb = 0;
      /@
        loop invariant 0 <= tb <= 32;
        loop invariant pow2(tb) >= 1;
        loop invariant pow2(32 * tk + tb) == pow2(32 * tk) * pow2(tb);
        loop assigns tb;
        loop variant 32 - tb;
      @/
      while (tb < 32) {
        /@ assert pow2(tb + 1) == 2 * pow2(tb); @/
        /@ assert pow2(32 * tk + (tb + 1)) == 2 * pow2(32 * tk + tb); @/
        tb++;
      }
      /@ assert pow2_32(tk + 1) == 4294967296 * pow2_32(tk); @/
      tk++;
    }
    int ts = 0;
    /@
      loop invariant 0 <= ts <= sh;
      loop invariant pow2(ts) >= 1;
      loop invariant pow2(32 * lim + ts) == pow2_32(lim) * pow2(ts);
      loop invariant (x >> ts) == x / pow2(ts);
      loop assigns ts;
      loop variant sh - ts;
    @/
    while (ts < sh) {
      /@ assert pow2(ts + 1) == 2 * pow2(ts); @/
      /@ assert pow2(32 * lim + (ts + 1)) == 2 * pow2(32 * lim + ts); @/
      /@ assert (x >> (ts + 1)) == ((x >> ts) >> 1); @/
      /@ assert ((x >> ts) >> 1) == (x / pow2(ts)) / 2; @/
      /@ assert \let p = pow2(ts); \let q = x / p; \let r1 = x - q * p;
                \let q2 = q / 2; \let r2 = q - 2 * q2;
                0 <= r1 < p && 0 <= r2 < 2 && q2 >= 0; @/
      /@ assert \let p = pow2(ts); \let q = x / p; \let r1 = x - q * p;
                \let q2 = q / 2; \let r2 = q - 2 * q2;
                0 <= r1 + r2 * p < pow2(ts + 1); @/
      /@ assert \let p = pow2(ts); \let q = x / p; \let r1 = x - q * p;
                \let q2 = q / 2; \let r2 = q - 2 * q2;
                x == q2 * pow2(ts + 1) + (r1 + r2 * p); @/
      /@ assert \let d = pow2(ts + 1); \let q1 = x / d; \let r_d = x % d;
                \let p = pow2(ts); \let q = x / p; \let r1 = x - q * p;
                \let q2 = q / 2; \let r2 = q - 2 * q2;
                0 <= r_d < d && (q1 - q2) * d == (r1 + r2 * p) - r_d; @/
      /@ assert \let d = pow2(ts + 1); \let q1 = x / d; \let q2 = (x / pow2(ts)) / 2;
                q1 >= q2 + 1 ==> mul_box(q1 - q2 - 1, d) >= 0; @/
      /@ assert \let d = pow2(ts + 1); \let q1 = x / d; \let q2 = (x / pow2(ts)) / 2;
                q1 <= q2 - 1 ==> mul_box(q2 - q1 - 1, d) >= 0; @/
      /@ assert x / pow2(ts + 1) == (x / pow2(ts)) / 2; @/
      ts++;
    }
    int tr = 0;
    /@
      loop invariant 0 <= tr <= 32 - sh;
      loop invariant pow2(tr) >= 1;
      loop invariant pow2(sh + tr) == pow2(sh) * pow2(tr);
      loop assigns tr;
      loop variant (32 - sh) - tr;
    @/
    while (tr < 32 - sh) {
      /@ assert pow2(tr + 1) == 2 * pow2(tr); @/
      /@ assert pow2(sh + (tr + 1)) == 2 * pow2(sh + tr); @/
      tr++;
    }
    int t31 = 0;
    /@
      loop invariant 0 <= t31 <= 31 - sh;
      loop invariant pow2(t31) >= 1;
      loop assigns t31;
      loop variant (31 - sh) - t31;
    @/
    while (t31 < 31 - sh) {
      /@ assert pow2(t31 + 1) == 2 * pow2(t31); @/
      t31++;
    }
    /@ assert 32 * lim + sh == bit_idx; @/
    /@ assert pow2(bit_idx) == pow2_32(lim) * pow2(sh); @/
    /@ assert pow2(32 - sh) == 2 * pow2(31 - sh); @/
    /@ assert pow2(sh) * pow2(32 - sh) == 4294967296; @/
    /@ assert pow2_32(lim + 1) == 4294967296 * pow2_32(lim); @/
    /@ assert pow2_32(lim + 1) == pow2(bit_idx) * pow2(32 - sh); @/
    /@ assert x == shifted * pow2(sh) + (x % pow2(sh)); @/
  */
  return shifted;
}

typedef struct {
  bp256_u288_t t;
  uint32_t top;
} bp256_u320_t;

/*@
  requires 0 <= t.w[8] <= 1;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result.top <= 1;
  ensures u288_val(\result.t) + \result.top * 4294967296 * BP256_R_VAL ==
          u288_val(t) + ai * fe_val(b);
*/
static bp256_u320_t fe_cios_pass1(bp256_u288_t t, uint32_t ai, bp256_fe_t b) {
  bp256_u320_t out;
  bp256_u288_t acc = t;
  uint64_t carry = 0ULL;
  /*@ ghost lemma_pow2_32_consts(); */

  /*@
    loop invariant 0 <= j <= 8;
    loop invariant 0 <= carry <= 4294967295;
    loop invariant pow2_32(j) >= 1;
    loop invariant \forall integer idx; j <= idx < 9 ==> acc.w[idx] == t.w[idx];
    loop invariant u288_val_prefix(acc, j) + carry * pow2_32(j) ==
                   u288_val_prefix(t, j) + ai * fe_val_prefix(b, j);
    loop assigns j, carry, acc;
    loop variant 8 - j;
  */
  for (int j = 0; j < 8; j++) {
    /*@ ghost bp256_u288_t prev = acc; */
    /*@ ghost uint64_t carry_old = carry; */
    uint64_t prod = (uint64_t)ai * (uint64_t)b.w[j] + (uint64_t)acc.w[j] + carry;
    acc.w[j] = (uint32_t)(prod % 4294967296ULL);
    carry = prod / 4294967296ULL;
    /*@ ghost
      int u = 0;
      /@
        loop invariant 0 <= u <= j;
        loop invariant u288_val_prefix(acc, u) == u288_val_prefix(prev, u);
        loop assigns u;
        loop variant j - u;
      @/
      while (u < j) {
        /@ assert acc.w[u] == prev.w[u]; @/
        /@ assert u288_val_prefix(acc, u + 1) == u288_val_prefix(acc, u) + acc.w[u] * pow2_32(u); @/
        /@ assert u288_val_prefix(prev, u + 1) == u288_val_prefix(prev, u) + prev.w[u] * pow2_32(u); @/
        u++;
      }
    */
    /*@ assert u288_val_prefix(acc, j) == u288_val_prefix(prev, j); */
    /*@ assert u288_val_prefix(acc, j + 1) == u288_val_prefix(acc, j) + acc.w[j] * pow2_32(j); */
    /*@ assert u288_val_prefix(t, j + 1) == u288_val_prefix(t, j) + t.w[j] * pow2_32(j); */
    /*@ assert fe_val_prefix(b, j + 1) == fe_val_prefix(b, j) + b.w[j] * pow2_32(j); */
    /*@ assert pow2_32(j + 1) == 4294967296 * pow2_32(j); */
    /*@ assert prod == ai * b.w[j] + t.w[j] + carry_old; */
    /*@ assert prod == acc.w[j] + carry * 4294967296; */
    /*@ assert (carry * 4294967296) * pow2_32(j) == carry * pow2_32(j + 1); */
    /*@ assert prod * pow2_32(j) == acc.w[j] * pow2_32(j) + carry * pow2_32(j + 1); */
    /*@ assert prod * pow2_32(j) == ai * (b.w[j] * pow2_32(j)) + t.w[j] * pow2_32(j) + carry_old * pow2_32(j); */
  }

  uint64_t top1 = (uint64_t)acc.w[8] + carry;
  /*@ ghost bp256_u288_t prev8 = acc; */
  acc.w[8] = (uint32_t)(top1 % 4294967296ULL);
  uint32_t t9 = (uint32_t)(top1 / 4294967296ULL);
  /*@ ghost
    int u8 = 0;
    /@
      loop invariant 0 <= u8 <= 8;
      loop invariant u288_val_prefix(acc, u8) == u288_val_prefix(prev8, u8);
      loop assigns u8;
      loop variant 8 - u8;
    @/
    while (u8 < 8) {
      /@ assert acc.w[u8] == prev8.w[u8]; @/
      /@ assert u288_val_prefix(acc, u8 + 1) == u288_val_prefix(acc, u8) + acc.w[u8] * pow2_32(u8); @/
      /@ assert u288_val_prefix(prev8, u8 + 1) == u288_val_prefix(prev8, u8) + prev8.w[u8] * pow2_32(u8); @/
      u8++;
    }
  */
  /*@ assert u288_val_prefix(acc, 8) == u288_val_prefix(prev8, 8); */
  /*@ assert u288_val(acc) == u288_val_prefix(acc, 8) + acc.w[8] * BP256_R_VAL; */
  /*@ assert u288_val(t) == u288_val_prefix(t, 8) + t.w[8] * BP256_R_VAL; */
  /*@ assert top1 == t.w[8] + carry; */
  /*@ assert top1 == acc.w[8] + t9 * 4294967296; */
  /*@ assert top1 * BP256_R_VAL == acc.w[8] * BP256_R_VAL + t9 * (4294967296 * BP256_R_VAL); */
  /*@ assert top1 * BP256_R_VAL == t.w[8] * BP256_R_VAL + carry * BP256_R_VAL; */
  out.t = acc;
  out.top = t9;
  return out;
}

/*@
  requires t9 <= 1;
  requires fe_val(p) == BP256_MOD;
  requires (q * p.w[0] + t_mid.w[0]) % 4294967296 == 0;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures 0 <= u288_val_prefix(\result, 8) < BP256_R_VAL;
  ensures 4294967296 * u288_val(\result) ==
          u288_val(t_mid) + t9 * 4294967296 * BP256_R_VAL + q * BP256_MOD;
*/
static bp256_u288_t fe_cios_pass2(bp256_u288_t t_mid, uint32_t t9, uint32_t q, bp256_fe_t p) {
  bp256_u288_t acc = t_mid;
  /*@ ghost lemma_pow2_32_consts(); */
  uint64_t prod0 = (uint64_t)q * (uint64_t)p.w[0] + (uint64_t)t_mid.w[0];
  uint64_t carry = prod0 / 4294967296ULL;
  /*@ assert u288_val_prefix(t_mid, 1) == t_mid.w[0]; */
  /*@ assert fe_val_prefix(p, 1) == p.w[0]; */
  /*@ assert u288_val_prefix(t_mid, 1) + q * fe_val_prefix(p, 1) == carry * 4294967296; */

  /*@
    loop invariant 1 <= j <= 8;
    loop invariant 0 <= carry <= 4294967295;
    loop invariant pow2_32(j) >= 1;
    loop invariant pow2_32(j - 1) >= 1;
    loop invariant 0 <= u288_val_prefix(acc, j - 1) < pow2_32(j - 1);
    loop invariant \forall integer idx; j <= idx < 9 ==> acc.w[idx] == t_mid.w[idx];
    loop invariant 4294967296 * u288_val_prefix(acc, j - 1) + carry * pow2_32(j) ==
                   u288_val_prefix(t_mid, j) + q * fe_val_prefix(p, j);
    loop assigns j, carry, acc;
    loop variant 8 - j;
  */
  for (int j = 1; j < 8; j++) {
    /*@ ghost bp256_u288_t prev = acc; */
    /*@ ghost uint64_t carry_old = carry; */
    uint64_t prod = (uint64_t)q * (uint64_t)p.w[j] + (uint64_t)acc.w[j] + carry;
    acc.w[j - 1] = (uint32_t)(prod % 4294967296ULL);
    carry = prod / 4294967296ULL;
    /*@ ghost
      int u = 0;
      /@
        loop invariant 0 <= u <= j - 1;
        loop invariant u288_val_prefix(acc, u) == u288_val_prefix(prev, u);
        loop assigns u;
        loop variant (j - 1) - u;
      @/
      while (u < j - 1) {
        /@ assert acc.w[u] == prev.w[u]; @/
        /@ assert u288_val_prefix(acc, u + 1) == u288_val_prefix(acc, u) + acc.w[u] * pow2_32(u); @/
        /@ assert u288_val_prefix(prev, u + 1) == u288_val_prefix(prev, u) + prev.w[u] * pow2_32(u); @/
        u++;
      }
    */
    /*@ assert u288_val_prefix(acc, j - 1) == u288_val_prefix(prev, j - 1); */
    /*@ assert u288_val_prefix(t_mid, j + 1) == u288_val_prefix(t_mid, j) + t_mid.w[j] * pow2_32(j); */
    /*@ assert fe_val_prefix(p, j + 1) == fe_val_prefix(p, j) + p.w[j] * pow2_32(j); */
    /*@ assert u288_val_prefix(acc, j) == u288_val_prefix(acc, j - 1) + acc.w[j - 1] * pow2_32(j - 1); */
    /*@ assert pow2_32(j) == 4294967296 * pow2_32(j - 1); */
    /*@ assert pow2_32(j + 1) == 4294967296 * pow2_32(j); */
    /*@ assert mul_box(4294967296 - (acc.w[j - 1] + 1), pow2_32(j - 1)) >= 0; */
    /*@ assert (acc.w[j - 1] + 1) * pow2_32(j - 1) <= pow2_32(j); */
    /*@ assert prod == q * p.w[j] + t_mid.w[j] + carry_old; */
    /*@ assert prod == acc.w[j - 1] + carry * 4294967296; */
    /*@ assert 4294967296 * (acc.w[j - 1] * pow2_32(j - 1)) == acc.w[j - 1] * pow2_32(j); */
    /*@ assert (carry * 4294967296) * pow2_32(j) == carry * pow2_32(j + 1); */
    /*@ assert prod * pow2_32(j) == acc.w[j - 1] * pow2_32(j) + carry * pow2_32(j + 1); */
    /*@ assert prod * pow2_32(j) == q * (p.w[j] * pow2_32(j)) + t_mid.w[j] * pow2_32(j) + carry_old * pow2_32(j); */
  }

  uint64_t top2 = (uint64_t)acc.w[8] + carry;
  /*@ ghost bp256_u288_t prev_end = acc; */
  acc.w[7] = (uint32_t)(top2 % 4294967296ULL);
  uint64_t next_t8 = (uint64_t)t9 + (top2 / 4294967296ULL);
  /*@ assert next_t8 <= 2; */
  acc.w[8] = (uint32_t)next_t8;
  /*@ ghost
    int u7 = 0;
    /@
      loop invariant 0 <= u7 <= 7;
      loop invariant u288_val_prefix(acc, u7) == u288_val_prefix(prev_end, u7);
      loop assigns u7;
      loop variant 7 - u7;
    @/
    while (u7 < 7) {
      /@ assert acc.w[u7] == prev_end.w[u7]; @/
      /@ assert u288_val_prefix(acc, u7 + 1) == u288_val_prefix(acc, u7) + acc.w[u7] * pow2_32(u7); @/
      /@ assert u288_val_prefix(prev_end, u7 + 1) == u288_val_prefix(prev_end, u7) + prev_end.w[u7] * pow2_32(u7); @/
      u7++;
    }
  */
  /*@ assert u288_val_prefix(acc, 7) == u288_val_prefix(prev_end, 7); */
  /*@ assert u288_val_prefix(acc, 8) == u288_val_prefix(acc, 7) + acc.w[7] * pow2_32(7); */
  /*@ assert acc.w[7] + 1 <= 4294967296; */
  /*@ assert (acc.w[7] + 1) * pow2_32(7) <= BP256_R_VAL; */
  /*@ assert u288_val(acc) == u288_val_prefix(acc, 8) + acc.w[8] * BP256_R_VAL; */
  /*@ assert u288_val(t_mid) == u288_val_prefix(t_mid, 8) + t_mid.w[8] * BP256_R_VAL; */
  /*@ assert 4294967296 * (acc.w[7] * pow2_32(7)) == acc.w[7] * BP256_R_VAL; */
  /*@ assert top2 == t_mid.w[8] + carry; */
  /*@ assert top2 == acc.w[7] + (next_t8 - t9) * 4294967296; */
  /*@ assert top2 * BP256_R_VAL == acc.w[7] * BP256_R_VAL + (next_t8 - t9) * (4294967296 * BP256_R_VAL); */
  /*@ assert top2 * BP256_R_VAL == t_mid.w[8] * BP256_R_VAL + carry * BP256_R_VAL; */
  return acc;
}

/* ---- Constants ---- */

bp256_fe_t bp256_fe_zero(void) {
  bp256_fe_t r = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  /*@ ghost lemma_pow2_32_consts(); */
  /*@ assert fe_val_prefix(r, 1) == 0; */
  /*@ assert fe_val_prefix(r, 2) == 0; */
  /*@ assert fe_val_prefix(r, 3) == 0; */
  /*@ assert fe_val_prefix(r, 4) == 0; */
  /*@ assert fe_val_prefix(r, 5) == 0; */
  /*@ assert fe_val_prefix(r, 6) == 0; */
  /*@ assert fe_val_prefix(r, 7) == 0; */
  /*@ assert fe_val_prefix(r, 8) == 0; */
  return r;
}

bp256_fe_t bp256_fe_one(void) {
  bp256_fe_t r = { { 1U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  /*@ ghost lemma_pow2_32_consts(); */
  /*@ assert fe_val_prefix(r, 1) == 1; */
  /*@ assert fe_val_prefix(r, 2) == 1; */
  /*@ assert fe_val_prefix(r, 3) == 1; */
  /*@ assert fe_val_prefix(r, 4) == 1; */
  /*@ assert fe_val_prefix(r, 5) == 1; */
  /*@ assert fe_val_prefix(r, 6) == 1; */
  /*@ assert fe_val_prefix(r, 7) == 1; */
  /*@ assert fe_val_prefix(r, 8) == 1; */
  return r;
}

bp256_fe_t bp256_fe_a(void) {
  bp256_fe_t r = BP256_A_INIT;
  /*@ ghost lemma_pow2_32_consts(); */
  /*@ assert fe_val_prefix(r, 1) == r.w[0]; */
  /*@ assert fe_val_prefix(r, 2) == fe_val_prefix(r, 1) + r.w[1] * pow2_32(1); */
  /*@ assert fe_val_prefix(r, 3) == fe_val_prefix(r, 2) + r.w[2] * pow2_32(2); */
  /*@ assert fe_val_prefix(r, 4) == fe_val_prefix(r, 3) + r.w[3] * pow2_32(3); */
  /*@ assert fe_val_prefix(r, 5) == fe_val_prefix(r, 4) + r.w[4] * pow2_32(4); */
  /*@ assert fe_val_prefix(r, 6) == fe_val_prefix(r, 5) + r.w[5] * pow2_32(5); */
  /*@ assert fe_val_prefix(r, 7) == fe_val_prefix(r, 6) + r.w[6] * pow2_32(6); */
  /*@ assert fe_val_prefix(r, 8) == fe_val_prefix(r, 7) + r.w[7] * pow2_32(7); */
  return r;
}

bp256_fe_t bp256_fe_b(void) {
  bp256_fe_t r = BP256_B_INIT;
  /*@ ghost lemma_pow2_32_consts(); */
  /*@ assert fe_val_prefix(r, 1) == r.w[0]; */
  /*@ assert fe_val_prefix(r, 2) == fe_val_prefix(r, 1) + r.w[1] * pow2_32(1); */
  /*@ assert fe_val_prefix(r, 3) == fe_val_prefix(r, 2) + r.w[2] * pow2_32(2); */
  /*@ assert fe_val_prefix(r, 4) == fe_val_prefix(r, 3) + r.w[3] * pow2_32(3); */
  /*@ assert fe_val_prefix(r, 5) == fe_val_prefix(r, 4) + r.w[4] * pow2_32(4); */
  /*@ assert fe_val_prefix(r, 6) == fe_val_prefix(r, 5) + r.w[5] * pow2_32(5); */
  /*@ assert fe_val_prefix(r, 7) == fe_val_prefix(r, 6) + r.w[6] * pow2_32(6); */
  /*@ assert fe_val_prefix(r, 8) == fe_val_prefix(r, 7) + r.w[7] * pow2_32(7); */
  return r;
}

bp256_fe_t bp256_fe_b3(void) {
  bp256_fe_t r = BP256_B3_INIT;
  /*@ ghost lemma_pow2_32_consts(); */
  /*@ assert fe_val_prefix(r, 1) == r.w[0]; */
  /*@ assert fe_val_prefix(r, 2) == fe_val_prefix(r, 1) + r.w[1] * pow2_32(1); */
  /*@ assert fe_val_prefix(r, 3) == fe_val_prefix(r, 2) + r.w[2] * pow2_32(2); */
  /*@ assert fe_val_prefix(r, 4) == fe_val_prefix(r, 3) + r.w[3] * pow2_32(3); */
  /*@ assert fe_val_prefix(r, 5) == fe_val_prefix(r, 4) + r.w[4] * pow2_32(4); */
  /*@ assert fe_val_prefix(r, 6) == fe_val_prefix(r, 5) + r.w[5] * pow2_32(5); */
  /*@ assert fe_val_prefix(r, 7) == fe_val_prefix(r, 6) + r.w[6] * pow2_32(6); */
  /*@ assert fe_val_prefix(r, 8) == fe_val_prefix(r, 7) + r.w[7] * pow2_32(7); */
  return r;
}

bp256_fe_t bp256_fe_gx(void) {
  bp256_fe_t r = BP256_GX_INIT;
  /*@ ghost lemma_pow2_32_consts(); */
  /*@ assert fe_val_prefix(r, 1) == r.w[0]; */
  /*@ assert fe_val_prefix(r, 2) == fe_val_prefix(r, 1) + r.w[1] * pow2_32(1); */
  /*@ assert fe_val_prefix(r, 3) == fe_val_prefix(r, 2) + r.w[2] * pow2_32(2); */
  /*@ assert fe_val_prefix(r, 4) == fe_val_prefix(r, 3) + r.w[3] * pow2_32(3); */
  /*@ assert fe_val_prefix(r, 5) == fe_val_prefix(r, 4) + r.w[4] * pow2_32(4); */
  /*@ assert fe_val_prefix(r, 6) == fe_val_prefix(r, 5) + r.w[5] * pow2_32(5); */
  /*@ assert fe_val_prefix(r, 7) == fe_val_prefix(r, 6) + r.w[6] * pow2_32(6); */
  /*@ assert fe_val_prefix(r, 8) == fe_val_prefix(r, 7) + r.w[7] * pow2_32(7); */
  return r;
}

bp256_fe_t bp256_fe_gy(void) {
  bp256_fe_t r = BP256_GY_INIT;
  /*@ ghost lemma_pow2_32_consts(); */
  /*@ assert fe_val_prefix(r, 1) == r.w[0]; */
  /*@ assert fe_val_prefix(r, 2) == fe_val_prefix(r, 1) + r.w[1] * pow2_32(1); */
  /*@ assert fe_val_prefix(r, 3) == fe_val_prefix(r, 2) + r.w[2] * pow2_32(2); */
  /*@ assert fe_val_prefix(r, 4) == fe_val_prefix(r, 3) + r.w[3] * pow2_32(3); */
  /*@ assert fe_val_prefix(r, 5) == fe_val_prefix(r, 4) + r.w[4] * pow2_32(4); */
  /*@ assert fe_val_prefix(r, 6) == fe_val_prefix(r, 5) + r.w[5] * pow2_32(5); */
  /*@ assert fe_val_prefix(r, 7) == fe_val_prefix(r, 6) + r.w[6] * pow2_32(6); */
  /*@ assert fe_val_prefix(r, 8) == fe_val_prefix(r, 7) + r.w[7] * pow2_32(7); */
  return r;
}

/* ---- Predicates and bit operations ---- */

uint32_t bp256_fe_is_canonical(bp256_fe_t a) {
  bp256_fe_t p = BP256_P_INIT;
  /*@ ghost bp256_fe_t d = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } }; */
  uint64_t borrow = 0ULL;

  /*@ ghost lemma_p_val(p); */
  /*@ ghost lemma_pow2_32_consts(); */

  /*@
    loop invariant 0 <= i <= 8;
    loop invariant 0 <= borrow <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(a, i);
    loop invariant 0 <= fe_val_prefix(d, i) < pow2_32(i);
    loop invariant fe_val_prefix(d, i) - borrow * pow2_32(i) == fe_val_prefix(a, i) - fe_val_prefix(p, i);
    loop assigns i, borrow, d;
    loop variant 8 - i;
  */
  for (int i = 0; i < 8; i++) {
    /*@ ghost bp256_fe_t prev = d; */
    /*@ ghost uint64_t bor_old = borrow; */
    uint64_t sub = (uint64_t)p.w[i] + borrow;
    if ((uint64_t)a.w[i] >= sub) {
      /*@ ghost d.w[i] = (uint32_t)((uint64_t)a.w[i] - sub); */
      borrow = 0ULL;
    } else {
      /*@ ghost d.w[i] = (uint32_t)(4294967296ULL + (uint64_t)a.w[i] - sub); */
      borrow = 1ULL;
    }
    /*@ ghost
      int t = 0;
      /@
        loop invariant 0 <= t <= i;
        loop invariant fe_val_prefix(d, t) == fe_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert d.w[t] == prev.w[t]; @/
        /@ assert fe_val_prefix(d, t + 1) == fe_val_prefix(d, t) + d.w[t] * pow2_32(t); @/
        /@ assert fe_val_prefix(prev, t + 1) == fe_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
    */
    /*@ assert fe_val_prefix(d, i) == fe_val_prefix(prev, i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert fe_val_prefix(d, i + 1) == fe_val_prefix(d, i) + d.w[i] * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (d.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (d.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert fe_val_prefix(a, i + 1) == fe_val_prefix(a, i) + a.w[i] * pow2_32(i); */
    /*@ assert mul_box(a.w[i], pow2_32(i)) >= 0; */
    /*@ assert fe_val_prefix(p, i + 1) == fe_val_prefix(p, i) + p.w[i] * pow2_32(i); */
    /*@ assert sub == p.w[i] + bor_old; */
    /*@ assert d.w[i] + sub == a.w[i] + borrow * 4294967296; */
    /*@ assert (borrow * 4294967296) * pow2_32(i) == borrow * pow2_32(i + 1); */
    /*@ assert (d.w[i] + sub) * pow2_32(i) == a.w[i] * pow2_32(i) + borrow * pow2_32(i + 1); */
    /*@ assert (d.w[i] + sub) * pow2_32(i) == d.w[i] * pow2_32(i) + p.w[i] * pow2_32(i) + bor_old * pow2_32(i); */
  }
  /*@ assert borrow == 1 ==> 0 <= fe_val(a) < BP256_MOD; */
  /*@ assert borrow == 0 ==> fe_val(a) >= BP256_MOD; */
  return (uint32_t)borrow;
}

uint32_t bp256_fe_is_zero(bp256_fe_t a) {
  uint64_t acc = 0ULL;
  /*@
    loop invariant 0 <= i <= 8;
    loop invariant acc <= i * 4294967295;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(a, i) < pow2_32(i);
    loop invariant acc == 0 <==> fe_val_prefix(a, i) == 0;
    loop assigns i, acc;
    loop variant 8 - i;
  */
  for (int i = 0; i < 8; i++) {
    acc += (uint64_t)a.w[i];
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert fe_val_prefix(a, i + 1) == fe_val_prefix(a, i) + a.w[i] * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (a.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (a.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
  }
  return (acc == 0ULL) ? 1U : 0U;
}

uint32_t bp256_fe_is_one(bp256_fe_t a) {
  uint64_t diff = (a.w[0] >= 1U) ? ((uint64_t)a.w[0] - 1ULL) : 1ULL;
  /*@ assert fe_val_prefix(a, 1) == a.w[0]; */
  /*@ assert diff == 0 <==> fe_val_prefix(a, 1) == 1; */
  /*@
    loop invariant 1 <= i <= 8;
    loop invariant diff <= i * 4294967295;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(a, i) < pow2_32(i);
    loop invariant diff == 0 <==> fe_val_prefix(a, i) == 1;
    loop assigns i, diff;
    loop variant 8 - i;
  */
  for (int i = 1; i < 8; i++) {
    diff += (uint64_t)a.w[i];
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert fe_val_prefix(a, i + 1) == fe_val_prefix(a, i) + a.w[i] * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (a.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (a.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
  }
  return (diff == 0ULL) ? 1U : 0U;
}

uint32_t bp256_fe_eq(bp256_fe_t a, bp256_fe_t b) {
  uint64_t diff = 0ULL;
  /*@
    loop invariant 0 <= i <= 8;
    loop invariant diff <= i * 4294967295;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(a, i) < pow2_32(i);
    loop invariant 0 <= fe_val_prefix(b, i) < pow2_32(i);
    loop invariant diff == 0 <==> fe_val_prefix(a, i) == fe_val_prefix(b, i);
    loop assigns i, diff;
    loop variant 8 - i;
  */
  for (int i = 0; i < 8; i++) {
    uint64_t d = (a.w[i] >= b.w[i])
                     ? ((uint64_t)a.w[i] - (uint64_t)b.w[i])
                     : ((uint64_t)b.w[i] - (uint64_t)a.w[i]);
    diff += d;
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert fe_val_prefix(a, i + 1) == fe_val_prefix(a, i) + a.w[i] * pow2_32(i); */
    /*@ assert fe_val_prefix(b, i + 1) == fe_val_prefix(b, i) + b.w[i] * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (a.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (a.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert mul_box(4294967296 - (b.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (b.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert a.w[i] < b.w[i] ==> mul_box(b.w[i] - a.w[i] - 1, pow2_32(i)) >= 0; */
    /*@ assert a.w[i] < b.w[i] ==> fe_val_prefix(a, i + 1) < fe_val_prefix(b, i + 1); */
    /*@ assert b.w[i] < a.w[i] ==> mul_box(a.w[i] - b.w[i] - 1, pow2_32(i)) >= 0; */
    /*@ assert b.w[i] < a.w[i] ==> fe_val_prefix(b, i + 1) < fe_val_prefix(a, i + 1); */
  }
  return (diff == 0ULL) ? 1U : 0U;
}

uint32_t bp256_fe_is_odd(bp256_fe_t a) {
  /*@ ghost
    int i = 1;
    /@
      loop invariant 1 <= i <= 8;
      loop invariant pow2_32(i) >= 1;
      loop invariant fe_val_prefix(a, i) >= 0;
      loop invariant fe_val_prefix(a, i) % 2 == a.w[0] % 2;
      loop assigns i;
      loop variant 8 - i;
    @/
    while (i < 8) {
      /@ assert fe_val_prefix(a, i + 1) == fe_val_prefix(a, i) + 2 * (a.w[i] * 2147483648 * pow2_32(i - 1)); @/
      i++;
    }
  */
  return a.w[0] % 2U;
}

uint32_t bp256_fe_get_bit(bp256_fe_t a, uint32_t bit_idx) {
  if (bit_idx >= 256U) {
    /*@ ghost
      lemma_pow2_32_consts();
      lemma_pow2_256();
      int extra = 0;
      int rem_bits = (int)(bit_idx - 256U);
      /@
        loop invariant 0 <= extra <= rem_bits;
        loop invariant pow2(256 + extra) >= BP256_R_VAL;
        loop assigns extra;
        loop variant rem_bits - extra;
      @/
      while (extra < rem_bits) {
        /@ assert pow2(256 + (extra + 1)) == 2 * pow2(256 + extra); @/
        extra++;
      }
      /@ assert 0 <= fe_val(a) < pow2(bit_idx); @/
      /@ assert fe_val(a) / pow2(bit_idx) >= 1 ==>
                mul_box(fe_val(a) / pow2(bit_idx) - 1, pow2(bit_idx)) >= 0; @/
      /@ assert fe_val(a) / pow2(bit_idx) == 0; @/
    */
    return 0U;
  }
  uint32_t limb_u = bit_idx / 32U;
  uint32_t shifted = shift_word_helper(a.w[limb_u], bit_idx);
  /*@ ghost
    int limb = (int)limb_u;
    int shift = (int)(bit_idx % 32U);
    /@ assert limb == bit_idx / 32; @/
    /@ assert limb_u == bit_idx / 32; @/
    /@ assert shift == bit_idx % 32; @/
    int tb = 0;
    /@
      loop invariant 0 <= tb <= limb;
      loop invariant pow2_32(tb) >= 1;
      loop invariant 0 <= fe_val_prefix(a, tb) < pow2_32(tb);
      loop assigns tb;
      loop variant limb - tb;
    @/
    while (tb < limb) {
      /@ assert fe_val_prefix(a, tb + 1) == fe_val_prefix(a, tb) + a.w[tb] * pow2_32(tb); @/
      /@ assert pow2_32(tb + 1) == 4294967296 * pow2_32(tb); @/
      /@ assert mul_box(4294967296 - (a.w[tb] + 1), pow2_32(tb)) >= 0; @/
      /@ assert (a.w[tb] + 1) * pow2_32(tb) <= pow2_32(tb + 1); @/
      tb++;
    }
    /@ assert fe_val_prefix(a, limb + 1) == fe_val_prefix(a, limb) + a.w[limb] * pow2_32(limb); @/
    bp256_fe_t hi = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
    int k = limb + 1;
    /@
      loop invariant limb + 1 <= k <= 8;
      loop invariant pow2_32(k - (limb + 1)) >= 1;
      loop invariant 0 <= fe_val_prefix(hi, k - (limb + 1));
      loop invariant pow2_32(k) <= pow2_32(limb + 1) * pow2_32(k - (limb + 1));
      loop invariant pow2_32(k) >= pow2_32(limb + 1) * pow2_32(k - (limb + 1));
      loop invariant fe_val_prefix(a, k) ==
                     fe_val_prefix(a, limb + 1) +
                     fe_val_prefix(hi, k - (limb + 1)) * pow2_32(limb + 1);
      loop assigns k, hi;
      loop variant 8 - k;
    @/
    while (k < 8) {
      /@ assert fe_val_prefix(a, k + 1) == fe_val_prefix(a, k) + a.w[k] * pow2_32(k); @/
      bp256_fe_t prev = hi;
      int idx = k - (limb + 1);
      hi.w[idx] = a.w[k];
      int t = 0;
      /@
        loop invariant 0 <= t <= idx;
        loop invariant fe_val_prefix(hi, t) == fe_val_prefix(prev, t);
        loop assigns t;
        loop variant idx - t;
      @/
      while (t < idx) {
        /@ assert hi.w[t] == prev.w[t]; @/
        /@ assert fe_val_prefix(hi, t + 1) == fe_val_prefix(hi, t) + hi.w[t] * pow2_32(t); @/
        /@ assert fe_val_prefix(prev, t + 1) == fe_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
      /@ assert fe_val_prefix(hi, idx) == fe_val_prefix(prev, idx); @/
      /@ assert fe_val_prefix(hi, idx + 1) == fe_val_prefix(hi, idx) + a.w[k] * pow2_32(idx); @/
      /@ assert pow2_32(k + 1) == 4294967296 * pow2_32(k); @/
      /@ assert pow2_32(idx + 1) == 4294967296 * pow2_32(idx); @/
      /@ assert pow2_32(k + 1) == pow2_32(limb + 1) * pow2_32(idx + 1); @/
      /@ assert (a.w[k] * pow2_32(idx)) * pow2_32(limb + 1) == a.w[k] * pow2_32(k); @/
      /@ assert fe_val_prefix(hi, idx + 1) * pow2_32(limb + 1) ==
                fe_val_prefix(hi, idx) * pow2_32(limb + 1) + a.w[k] * pow2_32(k); @/
      k++;
    }
    /@ assert fe_val(a) == fe_val_prefix(a, 8); @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              0 <= r_word <= pow2(shift) - 1; @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              mul_box(r_word, pow2_32(limb)) >= 0; @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              mul_box((pow2(shift) - 1) - r_word, pow2_32(limb)) >= 0; @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              (r_word + 1) * pow2_32(limb) <= pow2_32(limb) * pow2(shift); @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              0 <= fe_val_prefix(a, limb) + r_word * pow2_32(limb) < pow2(bit_idx); @/
    /@ assert pow2_32(limb + 1) == pow2(bit_idx) * pow2(32 - shift); @/
    /@ assert \let hi_val = fe_val_prefix(hi, 8 - (limb + 1));
              hi_val * pow2_32(limb + 1) == hi_val * (pow2(bit_idx) * pow2(32 - shift)); @/
    /@ assert \let hi_val = fe_val_prefix(hi, 8 - (limb + 1));
              hi_val * pow2_32(limb + 1) == (hi_val * pow2(32 - shift)) * pow2(bit_idx); @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              a.w[limb] * pow2_32(limb) == (shifted * pow2(shift)) * pow2_32(limb) + r_word * pow2_32(limb); @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              a.w[limb] * pow2_32(limb) == shifted * pow2(bit_idx) + r_word * pow2_32(limb); @/
    /@ assert \let hi_val = fe_val_prefix(hi, 8 - (limb + 1));
              (shifted + hi_val * pow2(32 - shift)) * pow2(bit_idx) ==
                shifted * pow2(bit_idx) + (hi_val * pow2(32 - shift)) * pow2(bit_idx); @/
    /@ assert \let hi_val = fe_val_prefix(hi, 8 - (limb + 1));
              \let r_word = a.w[limb] - shifted * pow2(shift);
              fe_val(a) ==
                (shifted + hi_val * pow2(32 - shift)) * pow2(bit_idx) +
                (fe_val_prefix(a, limb) + r_word * pow2_32(limb)); @/
    /@ assert \let hi_val = fe_val_prefix(hi, 8 - (limb + 1));
              mul_box(hi_val, pow2(32 - shift)) >= 0; @/
    /@ assert \let d = pow2(bit_idx); \let q1 = fe_val(a) / d; \let r_d = fe_val(a) % d;
              \let hi_val = fe_val_prefix(hi, 8 - (limb + 1));
              \let r_word = a.w[limb] - shifted * pow2(shift);
              \let q2 = shifted + hi_val * pow2(32 - shift);
              0 <= r_d < d && (q1 - q2) * d == (fe_val_prefix(a, limb) + r_word * pow2_32(limb)) - r_d; @/
    /@ assert \let d = pow2(bit_idx); \let q1 = fe_val(a) / d;
              \let hi_val = fe_val_prefix(hi, 8 - (limb + 1));
              \let q2 = shifted + hi_val * pow2(32 - shift);
              q1 >= q2 + 1 ==> mul_box(q1 - q2 - 1, d) >= 0; @/
    /@ assert \let d = pow2(bit_idx); \let q1 = fe_val(a) / d;
              \let hi_val = fe_val_prefix(hi, 8 - (limb + 1));
              \let q2 = shifted + hi_val * pow2(32 - shift);
              q1 <= q2 - 1 ==> mul_box(q2 - q1 - 1, d) >= 0; @/
    /@ assert fe_val(a) / pow2(bit_idx) == shifted + fe_val_prefix(hi, 8 - (limb + 1)) * pow2(32 - shift); @/
    /@ assert shifted == 2 * (shifted / 2) + (shifted % 2); @/
    /@ assert \let hi_val = fe_val_prefix(hi, 8 - (limb + 1));
              hi_val * pow2(32 - shift) == 2 * (hi_val * pow2(31 - shift)); @/
    /@ assert \let hi_val = fe_val_prefix(hi, 8 - (limb + 1));
              fe_val(a) / pow2(bit_idx) ==
                2 * ((shifted / 2) + hi_val * pow2(31 - shift)) + (shifted % 2); @/
    /@ assert (fe_val(a) / pow2(bit_idx)) % 2 == shifted % 2; @/
    /@ assert bit_at(fe_val(a), bit_idx) == (fe_val(a) / pow2(bit_idx)) % 2; @/
  */
  return shifted % 2U;
}

uint32_t bp256_fe_top4_bits(bp256_fe_t a) {
  uint32_t q = a.w[7] / 268435456U;
  /*@ ghost
    lemma_pow2_32_consts();
    int t = 0;
    /@
      loop invariant 0 <= t <= 7;
      loop invariant pow2_32(t) >= 1;
      loop invariant 0 <= fe_val_prefix(a, t) < pow2_32(t);
      loop assigns t;
      loop variant 7 - t;
    @/
    while (t < 7) {
      /@ assert fe_val_prefix(a, t + 1) == fe_val_prefix(a, t) + a.w[t] * pow2_32(t); @/
      /@ assert pow2_32(t + 1) == 4294967296 * pow2_32(t); @/
      /@ assert mul_box(4294967296 - (a.w[t] + 1), pow2_32(t)) >= 0; @/
      /@ assert (a.w[t] + 1) * pow2_32(t) <= pow2_32(t + 1); @/
      t++;
    }
    /@ assert \let r7 = a.w[7] - q * 268435456;
              \let rem = fe_val_prefix(a, 7) + r7 * pow2_32(7);
              0 <= r7 < 268435456 && 0 <= q < 16 && 0 <= rem < BP256_POW2_252 &&
              fe_val(a) == q * BP256_POW2_252 + rem; @/
    /@ assert fe_val(a) / BP256_POW2_252 == q; @/
  */
  return q;
}

bp256_u288_t bp256_fe_mul3(bp256_fe_t a) {
  bp256_u288_t res = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  uint64_t carry = 0ULL;
  /*@
    loop invariant 0 <= i <= 8;
    loop invariant 0 <= carry <= 2;
    loop invariant pow2_32(i) >= 1;
    loop invariant u288_val_prefix(res, i) + carry * pow2_32(i) == 3 * fe_val_prefix(a, i);
    loop assigns i, carry, res;
    loop variant 8 - i;
  */
  for (int i = 0; i < 8; i++) {
    /*@ ghost bp256_u288_t prev = res; */
    /*@ ghost uint64_t carry_old = carry; */
    uint64_t prod = 3ULL * (uint64_t)a.w[i] + carry;
    res.w[i] = (uint32_t)(prod % 4294967296ULL);
    carry = prod / 4294967296ULL;
    /*@ ghost
      int t = 0;
      /@
        loop invariant 0 <= t <= i;
        loop invariant u288_val_prefix(res, t) == u288_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert res.w[t] == prev.w[t]; @/
        /@ assert u288_val_prefix(res, t + 1) == u288_val_prefix(res, t) + res.w[t] * pow2_32(t); @/
        /@ assert u288_val_prefix(prev, t + 1) == u288_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
    */
    /*@ assert u288_val_prefix(res, i) == u288_val_prefix(prev, i); */
    /*@ assert u288_val_prefix(res, i + 1) == u288_val_prefix(res, i) + res.w[i] * pow2_32(i); */
    /*@ assert fe_val_prefix(a, i + 1) == fe_val_prefix(a, i) + a.w[i] * pow2_32(i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert prod == 3 * a.w[i] + carry_old; */
    /*@ assert prod == res.w[i] + carry * 4294967296; */
    /*@ assert (carry * 4294967296) * pow2_32(i) == carry * pow2_32(i + 1); */
    /*@ assert prod * pow2_32(i) == res.w[i] * pow2_32(i) + carry * pow2_32(i + 1); */
    /*@ assert prod * pow2_32(i) == 3 * (a.w[i] * pow2_32(i)) + carry_old * pow2_32(i); */
  }
  /*@ ghost bp256_u288_t prev8 = res; */
  res.w[8] = (uint32_t)carry;
  /*@ ghost
    int t8 = 0;
    /@
      loop invariant 0 <= t8 <= 8;
      loop invariant u288_val_prefix(res, t8) == u288_val_prefix(prev8, t8);
      loop assigns t8;
      loop variant 8 - t8;
    @/
    while (t8 < 8) {
      /@ assert res.w[t8] == prev8.w[t8]; @/
      /@ assert u288_val_prefix(res, t8 + 1) == u288_val_prefix(res, t8) + res.w[t8] * pow2_32(t8); @/
      /@ assert u288_val_prefix(prev8, t8 + 1) == u288_val_prefix(prev8, t8) + prev8.w[t8] * pow2_32(t8); @/
      t8++;
    }
  */
  /*@ assert u288_val_prefix(res, 8) == u288_val_prefix(prev8, 8); */
  /*@ assert u288_val_prefix(res, 9) == u288_val_prefix(res, 8) + res.w[8] * pow2_32(8); */
  return res;
}

uint32_t bp256_u288_get_bit(bp256_u288_t a, uint32_t bit_idx) {
  uint32_t limb_u = bit_idx / 32U;
  uint32_t shifted = shift_word_helper(a.w[limb_u], bit_idx);
  /*@ ghost
    int limb = (int)limb_u;
    int shift = (int)(bit_idx % 32U);
    /@ assert limb == bit_idx / 32; @/
    /@ assert limb_u == bit_idx / 32; @/
    /@ assert shift == bit_idx % 32; @/
    int tb = 0;
    /@
      loop invariant 0 <= tb <= limb;
      loop invariant pow2_32(tb) >= 1;
      loop invariant 0 <= u288_val_prefix(a, tb) < pow2_32(tb);
      loop assigns tb;
      loop variant limb - tb;
    @/
    while (tb < limb) {
      /@ assert u288_val_prefix(a, tb + 1) == u288_val_prefix(a, tb) + a.w[tb] * pow2_32(tb); @/
      /@ assert pow2_32(tb + 1) == 4294967296 * pow2_32(tb); @/
      /@ assert mul_box(4294967296 - (a.w[tb] + 1), pow2_32(tb)) >= 0; @/
      /@ assert (a.w[tb] + 1) * pow2_32(tb) <= pow2_32(tb + 1); @/
      tb++;
    }
    /@ assert u288_val_prefix(a, limb + 1) == u288_val_prefix(a, limb) + a.w[limb] * pow2_32(limb); @/
    bp256_u288_t hi = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
    int k = limb + 1;
    /@
      loop invariant limb + 1 <= k <= 9;
      loop invariant pow2_32(k - (limb + 1)) >= 1;
      loop invariant 0 <= u288_val_prefix(hi, k - (limb + 1));
      loop invariant pow2_32(k) <= pow2_32(limb + 1) * pow2_32(k - (limb + 1));
      loop invariant pow2_32(k) >= pow2_32(limb + 1) * pow2_32(k - (limb + 1));
      loop invariant u288_val_prefix(a, k) ==
                     u288_val_prefix(a, limb + 1) +
                     u288_val_prefix(hi, k - (limb + 1)) * pow2_32(limb + 1);
      loop assigns k, hi;
      loop variant 9 - k;
    @/
    while (k < 9) {
      /@ assert u288_val_prefix(a, k + 1) == u288_val_prefix(a, k) + a.w[k] * pow2_32(k); @/
      bp256_u288_t prev = hi;
      int idx = k - (limb + 1);
      hi.w[idx] = a.w[k];
      int t = 0;
      /@
        loop invariant 0 <= t <= idx;
        loop invariant u288_val_prefix(hi, t) == u288_val_prefix(prev, t);
        loop assigns t;
        loop variant idx - t;
      @/
      while (t < idx) {
        /@ assert hi.w[t] == prev.w[t]; @/
        /@ assert u288_val_prefix(hi, t + 1) == u288_val_prefix(hi, t) + hi.w[t] * pow2_32(t); @/
        /@ assert u288_val_prefix(prev, t + 1) == u288_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
      /@ assert u288_val_prefix(hi, idx) == u288_val_prefix(prev, idx); @/
      /@ assert u288_val_prefix(hi, idx + 1) == u288_val_prefix(hi, idx) + a.w[k] * pow2_32(idx); @/
      /@ assert pow2_32(k + 1) == 4294967296 * pow2_32(k); @/
      /@ assert pow2_32(idx + 1) == 4294967296 * pow2_32(idx); @/
      /@ assert pow2_32(k + 1) == pow2_32(limb + 1) * pow2_32(idx + 1); @/
      /@ assert (a.w[k] * pow2_32(idx)) * pow2_32(limb + 1) == a.w[k] * pow2_32(k); @/
      /@ assert u288_val_prefix(hi, idx + 1) * pow2_32(limb + 1) ==
                u288_val_prefix(hi, idx) * pow2_32(limb + 1) + a.w[k] * pow2_32(k); @/
      k++;
    }
    /@ assert u288_val(a) == u288_val_prefix(a, 9); @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              0 <= r_word <= pow2(shift) - 1; @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              mul_box(r_word, pow2_32(limb)) >= 0; @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              mul_box((pow2(shift) - 1) - r_word, pow2_32(limb)) >= 0; @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              (r_word + 1) * pow2_32(limb) <= pow2_32(limb) * pow2(shift); @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              0 <= u288_val_prefix(a, limb) + r_word * pow2_32(limb) < pow2(bit_idx); @/
    /@ assert pow2_32(limb + 1) == pow2(bit_idx) * pow2(32 - shift); @/
    /@ assert \let hi_val = u288_val_prefix(hi, 9 - (limb + 1));
              hi_val * pow2_32(limb + 1) == hi_val * (pow2(bit_idx) * pow2(32 - shift)); @/
    /@ assert \let hi_val = u288_val_prefix(hi, 9 - (limb + 1));
              hi_val * pow2_32(limb + 1) == (hi_val * pow2(32 - shift)) * pow2(bit_idx); @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              a.w[limb] * pow2_32(limb) == (shifted * pow2(shift)) * pow2_32(limb) + r_word * pow2_32(limb); @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              a.w[limb] * pow2_32(limb) == shifted * pow2(bit_idx) + r_word * pow2_32(limb); @/
    /@ assert \let hi_val = u288_val_prefix(hi, 9 - (limb + 1));
              (shifted + hi_val * pow2(32 - shift)) * pow2(bit_idx) ==
                shifted * pow2(bit_idx) + (hi_val * pow2(32 - shift)) * pow2(bit_idx); @/
    /@ assert \let hi_val = u288_val_prefix(hi, 9 - (limb + 1));
              \let r_word = a.w[limb] - shifted * pow2(shift);
              u288_val(a) ==
                (shifted + hi_val * pow2(32 - shift)) * pow2(bit_idx) +
                (u288_val_prefix(a, limb) + r_word * pow2_32(limb)); @/
    /@ assert \let hi_val = u288_val_prefix(hi, 9 - (limb + 1));
              mul_box(hi_val, pow2(32 - shift)) >= 0; @/
    /@ assert \let d = pow2(bit_idx); \let q1 = u288_val(a) / d; \let r_d = u288_val(a) % d;
              \let hi_val = u288_val_prefix(hi, 9 - (limb + 1));
              \let r_word = a.w[limb] - shifted * pow2(shift);
              \let q2 = shifted + hi_val * pow2(32 - shift);
              0 <= r_d < d && (q1 - q2) * d == (u288_val_prefix(a, limb) + r_word * pow2_32(limb)) - r_d; @/
    /@ assert \let d = pow2(bit_idx); \let q1 = u288_val(a) / d;
              \let hi_val = u288_val_prefix(hi, 9 - (limb + 1));
              \let q2 = shifted + hi_val * pow2(32 - shift);
              q1 >= q2 + 1 ==> mul_box(q1 - q2 - 1, d) >= 0; @/
    /@ assert \let d = pow2(bit_idx); \let q1 = u288_val(a) / d;
              \let hi_val = u288_val_prefix(hi, 9 - (limb + 1));
              \let q2 = shifted + hi_val * pow2(32 - shift);
              q1 <= q2 - 1 ==> mul_box(q2 - q1 - 1, d) >= 0; @/
    /@ assert u288_val(a) / pow2(bit_idx) == shifted + u288_val_prefix(hi, 9 - (limb + 1)) * pow2(32 - shift); @/
    /@ assert shifted == 2 * (shifted / 2) + (shifted % 2); @/
    /@ assert \let hi_val = u288_val_prefix(hi, 9 - (limb + 1));
              hi_val * pow2(32 - shift) == 2 * (hi_val * pow2(31 - shift)); @/
    /@ assert \let hi_val = u288_val_prefix(hi, 9 - (limb + 1));
              u288_val(a) / pow2(bit_idx) ==
                2 * ((shifted / 2) + hi_val * pow2(31 - shift)) + (shifted % 2); @/
    /@ assert (u288_val(a) / pow2(bit_idx)) % 2 == shifted % 2; @/
    /@ assert bit_at(u288_val(a), bit_idx) == (u288_val(a) / pow2(bit_idx)) % 2; @/
  */
  return shifted % 2U;
}

/* ---- Modular addition, subtraction, negation ---- */

bp256_fe_t bp256_fe_add(bp256_fe_t a, bp256_fe_t b) {
  bp256_fe_t p = BP256_P_INIT;
  bp256_fe_t s = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  bp256_fe_t d = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  uint64_t carry = 0ULL;

  /*@ ghost lemma_p_val(p); */
  /*@ ghost lemma_pow2_32_consts(); */

  /*@
    loop invariant 0 <= i <= 8;
    loop invariant 0 <= carry <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(s, i) < pow2_32(i);
    loop invariant fe_val_prefix(s, i) + carry * pow2_32(i) == fe_val_prefix(a, i) + fe_val_prefix(b, i);
    loop assigns i, carry, s;
    loop variant 8 - i;
  */
  for (int i = 0; i < 8; i++) {
    /*@ ghost bp256_fe_t prev = s; */
    /*@ ghost uint64_t carry_old = carry; */
    uint64_t sum = (uint64_t)a.w[i] + (uint64_t)b.w[i] + carry;
    s.w[i] = (uint32_t)(sum % 4294967296ULL);
    carry = sum / 4294967296ULL;
    /*@ ghost
      int t = 0;
      /@
        loop invariant 0 <= t <= i;
        loop invariant fe_val_prefix(s, t) == fe_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert s.w[t] == prev.w[t]; @/
        /@ assert fe_val_prefix(s, t + 1) == fe_val_prefix(s, t) + s.w[t] * pow2_32(t); @/
        /@ assert fe_val_prefix(prev, t + 1) == fe_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
    */
    /*@ assert fe_val_prefix(s, i) == fe_val_prefix(prev, i); */
    /*@ assert fe_val_prefix(s, i + 1) == fe_val_prefix(s, i) + s.w[i] * pow2_32(i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (s.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (s.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert fe_val_prefix(a, i + 1) == fe_val_prefix(a, i) + a.w[i] * pow2_32(i); */
    /*@ assert fe_val_prefix(b, i + 1) == fe_val_prefix(b, i) + b.w[i] * pow2_32(i); */
    /*@ assert sum == a.w[i] + b.w[i] + carry_old; */
    /*@ assert sum == s.w[i] + carry * 4294967296; */
    /*@ assert (carry * 4294967296) * pow2_32(i) == carry * pow2_32(i + 1); */
    /*@ assert sum * pow2_32(i) == s.w[i] * pow2_32(i) + carry * pow2_32(i + 1); */
    /*@ assert sum * pow2_32(i) == a.w[i] * pow2_32(i) + b.w[i] * pow2_32(i) + carry_old * pow2_32(i); */
  }

  uint64_t borrow = 0ULL;
  /*@
    loop invariant 0 <= i <= 8;
    loop invariant 0 <= borrow <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(d, i) < pow2_32(i);
    loop invariant fe_val_prefix(d, i) - borrow * pow2_32(i) == fe_val_prefix(s, i) - fe_val_prefix(p, i);
    loop assigns i, borrow, d;
    loop variant 8 - i;
  */
  for (int i = 0; i < 8; i++) {
    /*@ ghost bp256_fe_t prev = d; */
    /*@ ghost uint64_t bor_old = borrow; */
    uint64_t sub = (uint64_t)p.w[i] + borrow;
    if ((uint64_t)s.w[i] >= sub) {
      d.w[i] = (uint32_t)((uint64_t)s.w[i] - sub);
      borrow = 0ULL;
    } else {
      d.w[i] = (uint32_t)(4294967296ULL + (uint64_t)s.w[i] - sub);
      borrow = 1ULL;
    }
    /*@ ghost
      int t = 0;
      /@
        loop invariant 0 <= t <= i;
        loop invariant fe_val_prefix(d, t) == fe_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert d.w[t] == prev.w[t]; @/
        /@ assert fe_val_prefix(d, t + 1) == fe_val_prefix(d, t) + d.w[t] * pow2_32(t); @/
        /@ assert fe_val_prefix(prev, t + 1) == fe_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
    */
    /*@ assert fe_val_prefix(d, i) == fe_val_prefix(prev, i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert fe_val_prefix(d, i + 1) == fe_val_prefix(d, i) + d.w[i] * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (d.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (d.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert fe_val_prefix(s, i + 1) == fe_val_prefix(s, i) + s.w[i] * pow2_32(i); */
    /*@ assert fe_val_prefix(p, i + 1) == fe_val_prefix(p, i) + p.w[i] * pow2_32(i); */
    /*@ assert sub == p.w[i] + bor_old; */
    /*@ assert d.w[i] + sub == s.w[i] + borrow * 4294967296; */
    /*@ assert (borrow * 4294967296) * pow2_32(i) == borrow * pow2_32(i + 1); */
    /*@ assert (d.w[i] + sub) * pow2_32(i) == s.w[i] * pow2_32(i) + borrow * pow2_32(i + 1); */
    /*@ assert (d.w[i] + sub) * pow2_32(i) == d.w[i] * pow2_32(i) + p.w[i] * pow2_32(i) + bor_old * pow2_32(i); */
  }

  /*@ assert fe_val(d) + (carry - borrow) * BP256_R_VAL == fe_val(a) + fe_val(b) - BP256_MOD; */
  uint32_t use_sub = (carry >= borrow) ? 1U : 0U;
  /*@ assert use_sub == 1 ==> carry == borrow && fe_val(d) == fe_val(a) + fe_val(b) - BP256_MOD; */
  /*@ assert use_sub == 0 ==> carry == 0 && fe_val(s) == fe_val(a) + fe_val(b) && fe_val(s) < BP256_MOD; */
  return fe_select_raw(s, d, use_sub);
}

bp256_fe_t bp256_fe_sub(bp256_fe_t a, bp256_fe_t b) {
  bp256_fe_t p = BP256_P_INIT;
  bp256_fe_t d = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  bp256_fe_t dp = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  uint64_t borrow = 0ULL;

  /*@ ghost lemma_p_val(p); */
  /*@ ghost lemma_pow2_32_consts(); */

  /*@
    loop invariant 0 <= i <= 8;
    loop invariant 0 <= borrow <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(d, i) < pow2_32(i);
    loop invariant fe_val_prefix(d, i) - borrow * pow2_32(i) == fe_val_prefix(a, i) - fe_val_prefix(b, i);
    loop assigns i, borrow, d;
    loop variant 8 - i;
  */
  for (int i = 0; i < 8; i++) {
    /*@ ghost bp256_fe_t prev = d; */
    /*@ ghost uint64_t bor_old = borrow; */
    uint64_t sub = (uint64_t)b.w[i] + borrow;
    if ((uint64_t)a.w[i] >= sub) {
      d.w[i] = (uint32_t)((uint64_t)a.w[i] - sub);
      borrow = 0ULL;
    } else {
      d.w[i] = (uint32_t)(4294967296ULL + (uint64_t)a.w[i] - sub);
      borrow = 1ULL;
    }
    /*@ ghost
      int t = 0;
      /@
        loop invariant 0 <= t <= i;
        loop invariant fe_val_prefix(d, t) == fe_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert d.w[t] == prev.w[t]; @/
        /@ assert fe_val_prefix(d, t + 1) == fe_val_prefix(d, t) + d.w[t] * pow2_32(t); @/
        /@ assert fe_val_prefix(prev, t + 1) == fe_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
    */
    /*@ assert fe_val_prefix(d, i) == fe_val_prefix(prev, i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert fe_val_prefix(d, i + 1) == fe_val_prefix(d, i) + d.w[i] * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (d.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (d.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert fe_val_prefix(a, i + 1) == fe_val_prefix(a, i) + a.w[i] * pow2_32(i); */
    /*@ assert fe_val_prefix(b, i + 1) == fe_val_prefix(b, i) + b.w[i] * pow2_32(i); */
    /*@ assert sub == b.w[i] + bor_old; */
    /*@ assert d.w[i] + sub == a.w[i] + borrow * 4294967296; */
    /*@ assert (borrow * 4294967296) * pow2_32(i) == borrow * pow2_32(i + 1); */
    /*@ assert (d.w[i] + sub) * pow2_32(i) == a.w[i] * pow2_32(i) + borrow * pow2_32(i + 1); */
    /*@ assert (d.w[i] + sub) * pow2_32(i) == d.w[i] * pow2_32(i) + b.w[i] * pow2_32(i) + bor_old * pow2_32(i); */
  }

  uint64_t carry = 0ULL;
  /*@
    loop invariant 0 <= i <= 8;
    loop invariant 0 <= carry <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(dp, i) < pow2_32(i);
    loop invariant fe_val_prefix(dp, i) + carry * pow2_32(i) == fe_val_prefix(d, i) + fe_val_prefix(p, i);
    loop assigns i, carry, dp;
    loop variant 8 - i;
  */
  for (int i = 0; i < 8; i++) {
    /*@ ghost bp256_fe_t prev = dp; */
    /*@ ghost uint64_t carry_old = carry; */
    uint64_t sum = (uint64_t)d.w[i] + (uint64_t)p.w[i] + carry;
    dp.w[i] = (uint32_t)(sum % 4294967296ULL);
    carry = sum / 4294967296ULL;
    /*@ ghost
      int t = 0;
      /@
        loop invariant 0 <= t <= i;
        loop invariant fe_val_prefix(dp, t) == fe_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert dp.w[t] == prev.w[t]; @/
        /@ assert fe_val_prefix(dp, t + 1) == fe_val_prefix(dp, t) + dp.w[t] * pow2_32(t); @/
        /@ assert fe_val_prefix(prev, t + 1) == fe_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
    */
    /*@ assert fe_val_prefix(dp, i) == fe_val_prefix(prev, i); */
    /*@ assert fe_val_prefix(dp, i + 1) == fe_val_prefix(dp, i) + dp.w[i] * pow2_32(i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (dp.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (dp.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert fe_val_prefix(d, i + 1) == fe_val_prefix(d, i) + d.w[i] * pow2_32(i); */
    /*@ assert fe_val_prefix(p, i + 1) == fe_val_prefix(p, i) + p.w[i] * pow2_32(i); */
    /*@ assert sum == d.w[i] + p.w[i] + carry_old; */
    /*@ assert sum == dp.w[i] + carry * 4294967296; */
    /*@ assert (carry * 4294967296) * pow2_32(i) == carry * pow2_32(i + 1); */
    /*@ assert sum * pow2_32(i) == dp.w[i] * pow2_32(i) + carry * pow2_32(i + 1); */
    /*@ assert sum * pow2_32(i) == d.w[i] * pow2_32(i) + p.w[i] * pow2_32(i) + carry_old * pow2_32(i); */
  }

  /*@ assert borrow == 0 ==> fe_val(d) == fe_val(a) - fe_val(b) && 0 <= fe_val(d) < BP256_MOD; */
  /*@ assert borrow == 1 ==> carry == 1 && fe_val(dp) == fe_val(a) - fe_val(b) + BP256_MOD && 0 <= fe_val(dp) < BP256_MOD; */
  return fe_select_raw(d, dp, (uint32_t)borrow);
}

bp256_fe_t bp256_fe_neg(bp256_fe_t a) {
  bp256_fe_t z = bp256_fe_zero();
  return bp256_fe_sub(z, a);
}

/* ---- Uniform CIOS Montgomery multiplication over F_p ---- */

/*@
  requires p0 == 0x1f6e5377U;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures ((integer)\result * (integer)p0 + (integer)t0) % 4294967296 == 0;
*/
static uint32_t fe_mont_q(uint32_t t0, uint32_t p0) {
  (void)p0;
  uint64_t q_prod = (uint64_t)t0 * (uint64_t)BP256_P_M0INV;
  uint32_t q = (uint32_t)(q_prod % 4294967296ULL);
  /*@ assert (integer)p0 * (integer)BP256_P_M0INV + 1 == 426371099 * 4294967296; */
  /*@ assert q == q_prod % 4294967296; */
  /*@ assert \let q_div = q_prod / 4294967296;
             q == (integer)t0 * (integer)BP256_P_M0INV - q_div * 4294967296; */
  /*@ assert \let q_div = q_prod / 4294967296;
             (integer)q * (integer)p0 + (integer)t0 ==
               ((integer)t0 * 426371099 - q_div * (integer)p0) * 4294967296; */
  return q;
}

bp256_fe_t bp256_fe_mont_mul(bp256_fe_t a, bp256_fe_t b) {
  bp256_fe_t p = BP256_P_INIT;
  bp256_u288_t t = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  /*@ ghost lemma_p_val(p); */
  /*@ ghost lemma_pow2_32_consts(); */
  /*@ ghost bp256_fe_t q_acc = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } }; */
  /*@ assert 0 <= fe_val(b) < BP256_MOD; */

  /*@
    loop invariant 0 <= i <= 8;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(a, i) < pow2_32(i);
    loop invariant 0 <= fe_val_prefix(q_acc, i) < pow2_32(i);
    loop invariant 0 <= t.w[8] <= 1;
    loop invariant 0 <= u288_val(t) < 2 * BP256_MOD;
    loop invariant u288_val(t) * pow2_32(i) == fe_val_prefix(a, i) * fe_val(b) + fe_val_prefix(q_acc, i) * BP256_MOD;
    loop assigns i, t, q_acc;
    loop variant 8 - i;
  */
  for (int i = 0; i < 8; i++) {
    /*@ ghost bp256_u288_t t_start = t; */
    bp256_u320_t p1 = fe_cios_pass1(t, a.w[i], b);
    uint32_t t0 = p1.t.w[0];
    uint32_t q = fe_mont_q(t0, p.w[0]);
    t = fe_cios_pass2(p1.t, p1.top, q, p);
    /*@ assert 4294967296 * u288_val(t) ==
               u288_val(t_start) + a.w[i] * fe_val(b) + q * BP256_MOD; */
    /*@ ghost
      bp256_fe_t prev_q = q_acc;
      q_acc.w[i] = q;
      int uq = 0;
      /@
        loop invariant 0 <= uq <= i;
        loop invariant fe_val_prefix(q_acc, uq) == fe_val_prefix(prev_q, uq);
        loop assigns uq;
        loop variant i - uq;
      @/
      while (uq < i) {
        /@ assert q_acc.w[uq] == prev_q.w[uq]; @/
        /@ assert fe_val_prefix(q_acc, uq + 1) == fe_val_prefix(q_acc, uq) + q_acc.w[uq] * pow2_32(uq); @/
        /@ assert fe_val_prefix(prev_q, uq + 1) == fe_val_prefix(prev_q, uq) + prev_q.w[uq] * pow2_32(uq); @/
        uq++;
      }
    */
    /*@ assert fe_val_prefix(q_acc, i) == fe_val_prefix(prev_q, i); */
    /*@ assert fe_val_prefix(a, i + 1) == fe_val_prefix(a, i) + a.w[i] * pow2_32(i); */
    /*@ assert fe_val_prefix(q_acc, i + 1) == fe_val_prefix(q_acc, i) + q * pow2_32(i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (a.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (a.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert mul_box(4294967296 - (q + 1), pow2_32(i)) >= 0; */
    /*@ assert (q + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert 0 <= fe_val_prefix(a, i + 1) <= pow2_32(i + 1) - 1; */
    /*@ assert 0 <= fe_val_prefix(q_acc, i + 1) <= pow2_32(i + 1) - 1; */
    /*@ assert u288_val(t) * pow2_32(i + 1) == (4294967296 * u288_val(t)) * pow2_32(i); */
    /*@ assert cong_box(4294967296 * u288_val(t), u288_val(t_start) + a.w[i] * fe_val(b) + q * BP256_MOD, pow2_32(i)) == 0; */
    /*@ assert (u288_val(t_start) + a.w[i] * fe_val(b) + q * BP256_MOD) * pow2_32(i) ==
               u288_val(t_start) * pow2_32(i) + (a.w[i] * pow2_32(i)) * fe_val(b) + (q * pow2_32(i)) * BP256_MOD; */
    /*@ assert fe_val_prefix(a, i + 1) * fe_val(b) ==
               fe_val_prefix(a, i) * fe_val(b) + (a.w[i] * pow2_32(i)) * fe_val(b); */
    /*@ assert fe_val_prefix(q_acc, i + 1) * BP256_MOD ==
               fe_val_prefix(q_acc, i) * BP256_MOD + (q * pow2_32(i)) * BP256_MOD; */
    /*@ assert u288_val(t) * pow2_32(i + 1) ==
               fe_val_prefix(a, i + 1) * fe_val(b) + fe_val_prefix(q_acc, i + 1) * BP256_MOD; */
    /*@ assert mul_box((pow2_32(i + 1) - 1) - fe_val_prefix(a, i + 1), fe_val(b)) >= 0; */
    /*@ assert mul_box(pow2_32(i + 1) - 1, (BP256_MOD - 1) - fe_val(b)) >= 0; */
    /*@ assert fe_val_prefix(a, i + 1) * fe_val(b) <= (pow2_32(i + 1) - 1) * (BP256_MOD - 1); */
    /*@ assert mul_box((pow2_32(i + 1) - 1) - fe_val_prefix(q_acc, i + 1), BP256_MOD) >= 0; */
    /*@ assert fe_val_prefix(q_acc, i + 1) * BP256_MOD <= (pow2_32(i + 1) - 1) * BP256_MOD; */
    /*@ assert (pow2_32(i + 1) - 1) * (BP256_MOD - 1) + (pow2_32(i + 1) - 1) * BP256_MOD < (2 * BP256_MOD) * pow2_32(i + 1); */
    /*@ assert u288_val(t) * pow2_32(i + 1) < (2 * BP256_MOD) * pow2_32(i + 1); */
    /*@ assert u288_val(t) >= 2 * BP256_MOD ==> mul_box(u288_val(t) - 2 * BP256_MOD, pow2_32(i + 1)) >= 0; */
    /*@ assert u288_val(t) < 2 * BP256_MOD; */
    /*@ assert u288_val(t) == u288_val_prefix(t, 8) + t.w[8] * BP256_R_VAL; */
    /*@ assert t.w[8] <= 1; */
  }

  bp256_fe_t low_fe = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  bp256_fe_t sub_fe = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  uint64_t borrow = 0ULL;
  /*@
    loop invariant 0 <= j <= 8;
    loop invariant 0 <= borrow <= 1;
    loop invariant pow2_32(j) >= 1;
    loop invariant 0 <= fe_val_prefix(low_fe, j) < pow2_32(j);
    loop invariant 0 <= fe_val_prefix(sub_fe, j) < pow2_32(j);
    loop invariant fe_val_prefix(low_fe, j) == u288_val_prefix(t, j);
    loop invariant fe_val_prefix(sub_fe, j) - borrow * pow2_32(j) ==
                   fe_val_prefix(low_fe, j) - fe_val_prefix(p, j);
    loop assigns j, borrow, low_fe, sub_fe;
    loop variant 8 - j;
  */
  for (int j = 0; j < 8; j++) {
    /*@ ghost bp256_fe_t prev_low = low_fe; */
    /*@ ghost bp256_fe_t prev_sub = sub_fe; */
    /*@ ghost uint64_t bor_old = borrow; */
    low_fe.w[j] = t.w[j];
    uint64_t sub = (uint64_t)p.w[j] + borrow;
    if ((uint64_t)t.w[j] >= sub) {
      sub_fe.w[j] = (uint32_t)((uint64_t)t.w[j] - sub);
      borrow = 0ULL;
    } else {
      sub_fe.w[j] = (uint32_t)(4294967296ULL + (uint64_t)t.w[j] - sub);
      borrow = 1ULL;
    }
    /*@ ghost
      int u = 0;
      /@
        loop invariant 0 <= u <= j;
        loop invariant fe_val_prefix(low_fe, u) == fe_val_prefix(prev_low, u);
        loop invariant fe_val_prefix(sub_fe, u) == fe_val_prefix(prev_sub, u);
        loop assigns u;
        loop variant j - u;
      @/
      while (u < j) {
        /@ assert low_fe.w[u] == prev_low.w[u]; @/
        /@ assert sub_fe.w[u] == prev_sub.w[u]; @/
        /@ assert fe_val_prefix(low_fe, u + 1) == fe_val_prefix(low_fe, u) + low_fe.w[u] * pow2_32(u); @/
        /@ assert fe_val_prefix(prev_low, u + 1) == fe_val_prefix(prev_low, u) + prev_low.w[u] * pow2_32(u); @/
        /@ assert fe_val_prefix(sub_fe, u + 1) == fe_val_prefix(sub_fe, u) + sub_fe.w[u] * pow2_32(u); @/
        /@ assert fe_val_prefix(prev_sub, u + 1) == fe_val_prefix(prev_sub, u) + prev_sub.w[u] * pow2_32(u); @/
        u++;
      }
    */
    /*@ assert fe_val_prefix(low_fe, j) == fe_val_prefix(prev_low, j); */
    /*@ assert fe_val_prefix(sub_fe, j) == fe_val_prefix(prev_sub, j); */
    /*@ assert pow2_32(j + 1) == 4294967296 * pow2_32(j); */
    /*@ assert fe_val_prefix(low_fe, j + 1) == fe_val_prefix(low_fe, j) + low_fe.w[j] * pow2_32(j); */
    /*@ assert mul_box(4294967296 - (low_fe.w[j] + 1), pow2_32(j)) >= 0; */
    /*@ assert (low_fe.w[j] + 1) * pow2_32(j) <= pow2_32(j + 1); */
    /*@ assert u288_val_prefix(t, j + 1) == u288_val_prefix(t, j) + t.w[j] * pow2_32(j); */
    /*@ assert fe_val_prefix(sub_fe, j + 1) == fe_val_prefix(sub_fe, j) + sub_fe.w[j] * pow2_32(j); */
    /*@ assert mul_box(4294967296 - (sub_fe.w[j] + 1), pow2_32(j)) >= 0; */
    /*@ assert (sub_fe.w[j] + 1) * pow2_32(j) <= pow2_32(j + 1); */
    /*@ assert fe_val_prefix(p, j + 1) == fe_val_prefix(p, j) + p.w[j] * pow2_32(j); */
    /*@ assert sub == p.w[j] + bor_old; */
    /*@ assert sub_fe.w[j] + sub == low_fe.w[j] + borrow * 4294967296; */
    /*@ assert (borrow * 4294967296) * pow2_32(j) == borrow * pow2_32(j + 1); */
    /*@ assert (sub_fe.w[j] + sub) * pow2_32(j) == low_fe.w[j] * pow2_32(j) + borrow * pow2_32(j + 1); */
    /*@ assert (sub_fe.w[j] + sub) * pow2_32(j) == sub_fe.w[j] * pow2_32(j) + p.w[j] * pow2_32(j) + bor_old * pow2_32(j); */
  }

  /*@ assert u288_val(t) == fe_val(low_fe) + t.w[8] * BP256_R_VAL; */
  /*@ assert fe_val(sub_fe) + (t.w[8] - borrow) * BP256_R_VAL == u288_val(t) - BP256_MOD; */
  uint32_t use_sub = ((uint64_t)t.w[8] >= borrow) ? 1U : 0U;
  /*@ assert use_sub == 1 ==> t.w[8] == borrow && fe_val(sub_fe) == u288_val(t) - BP256_MOD && 0 <= fe_val(sub_fe) < BP256_MOD; */
  /*@ assert use_sub == 0 ==> t.w[8] == 0 && fe_val(low_fe) == u288_val(t) && 0 <= fe_val(low_fe) < BP256_MOD; */
  bp256_fe_t res = fe_select_raw(low_fe, sub_fe, use_sub);

  /*@ assert BP256_R_VAL * BP256_P_RINV_VAL == 1 + BP256_P_K_RINV * BP256_MOD; */
  /*@ assert \let q_tot = (use_sub == 1) ? (fe_val(q_acc) - BP256_R_VAL) : fe_val(q_acc);
             fe_val(res) * BP256_R_VAL == fe_val(a) * fe_val(b) + q_tot * BP256_MOD; */
  /*@ assert \let q_tot = (use_sub == 1) ? (fe_val(q_acc) - BP256_R_VAL) : fe_val(q_acc);
             \let k_wit = fe_val(res) * BP256_P_K_RINV - q_tot * BP256_P_RINV_VAL;
             fe_val(a) * fe_val(b) * BP256_P_RINV_VAL == fe_val(res) + k_wit * BP256_MOD; */
  /*@ assert \let q_tot = (use_sub == 1) ? (fe_val(q_acc) - BP256_R_VAL) : fe_val(q_acc);
             \let k_wit = fe_val(res) * BP256_P_K_RINV - q_tot * BP256_P_RINV_VAL;
             \let prod = fe_val(a) * fe_val(b) * BP256_P_RINV_VAL;
             (prod / BP256_MOD - k_wit) * BP256_MOD == fe_val(res) - (prod % BP256_MOD); */
  /*@ assert \let q_tot = (use_sub == 1) ? (fe_val(q_acc) - BP256_R_VAL) : fe_val(q_acc);
             \let k_wit = fe_val(res) * BP256_P_K_RINV - q_tot * BP256_P_RINV_VAL;
             \let prod = fe_val(a) * fe_val(b) * BP256_P_RINV_VAL;
             prod / BP256_MOD == k_wit; */
  /*@ assert (fe_val(a) * fe_val(b) * BP256_P_RINV_VAL) % BP256_MOD == fe_val(res); */
  return res;
}

bp256_fe_t bp256_fe_mul(bp256_fe_t a, bp256_fe_t b) {
  bp256_fe_t r2 = BP256_P_R2_MOD_INIT;
  /*@ ghost lemma_p_r2_val(r2); */
  bp256_fe_t t = bp256_fe_mont_mul(a, b);
  bp256_fe_t res = bp256_fe_mont_mul(t, r2);
  /*@ assert BP256_R_VAL * BP256_R_VAL == BP256_P_R2_VAL + BP256_P_K_R2 * BP256_MOD; */
  /*@ assert BP256_R_VAL * BP256_P_RINV_VAL == 1 + BP256_P_K_RINV * BP256_MOD; */
  /*@ assert \let k_rinv2 = 2 * BP256_P_K_RINV + BP256_P_K_RINV * BP256_P_K_RINV * BP256_MOD;
             (BP256_R_VAL * BP256_P_RINV_VAL) * (BP256_R_VAL * BP256_P_RINV_VAL) == 1 + k_rinv2 * BP256_MOD; */
  /*@ assert \let k_rinv2 = 2 * BP256_P_K_RINV + BP256_P_K_RINV * BP256_P_K_RINV * BP256_MOD;
             \let k_prod = k_rinv2 - BP256_P_K_R2 * BP256_P_RINV_VAL * BP256_P_RINV_VAL;
             BP256_P_R2_VAL * BP256_P_RINV_VAL * BP256_P_RINV_VAL == 1 + k_prod * BP256_MOD; */
  /*@ assert \let ab = fe_val(a) * fe_val(b);
             \let q1 = (ab * BP256_P_RINV_VAL) / BP256_MOD;
             fe_val(t) == ab * BP256_P_RINV_VAL - q1 * BP256_MOD; */
  /*@ assert \let q2 = (fe_val(t) * BP256_P_R2_VAL * BP256_P_RINV_VAL) / BP256_MOD;
             fe_val(res) == fe_val(t) * BP256_P_R2_VAL * BP256_P_RINV_VAL - q2 * BP256_MOD; */
  /*@ assert \let ab = fe_val(a) * fe_val(b);
             \let q1 = (ab * BP256_P_RINV_VAL) / BP256_MOD;
             \let q2 = (fe_val(t) * BP256_P_R2_VAL * BP256_P_RINV_VAL) / BP256_MOD;
             \let k_rinv2 = 2 * BP256_P_K_RINV + BP256_P_K_RINV * BP256_P_K_RINV * BP256_MOD;
             \let k_prod = k_rinv2 - BP256_P_K_R2 * BP256_P_RINV_VAL * BP256_P_RINV_VAL;
             \let k_tot = q2 + q1 * BP256_P_R2_VAL * BP256_P_RINV_VAL - ab * k_prod;
             ab == fe_val(res) + k_tot * BP256_MOD; */
  /*@ assert \let ab = fe_val(a) * fe_val(b);
             \let q1 = (ab * BP256_P_RINV_VAL) / BP256_MOD;
             \let q2 = (fe_val(t) * BP256_P_R2_VAL * BP256_P_RINV_VAL) / BP256_MOD;
             \let k_rinv2 = 2 * BP256_P_K_RINV + BP256_P_K_RINV * BP256_P_K_RINV * BP256_MOD;
             \let k_prod = k_rinv2 - BP256_P_K_R2 * BP256_P_RINV_VAL * BP256_P_RINV_VAL;
             \let k_tot = q2 + q1 * BP256_P_R2_VAL * BP256_P_RINV_VAL - ab * k_prod;
             \let qq = ab / BP256_MOD;
             \let rr = ab % BP256_MOD;
             (qq - k_tot) * BP256_MOD == fe_val(res) - rr &&
             qq == k_tot &&
             rr == fe_val(res); */
  return res;
}

bp256_fe_t bp256_fe_sqr(bp256_fe_t a) {
  return bp256_fe_mul(a, a);
}

/* ---- Modular halving (division by 2 in F_p) ---- */

bp256_fe_t bp256_fe_div2(bp256_fe_t a) {
  bp256_fe_t p = BP256_P_INIT;
  bp256_fe_t sum_fe = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  bp256_fe_t res = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  uint32_t odd = bp256_fe_is_odd(a);
  uint32_t mask = 0U - odd;
  uint64_t carry = 0ULL;

  /*@ ghost lemma_p_val(p); */
  /*@ ghost lemma_pow2_32_consts(); */
  /*@ assert odd == 0 ==> mask == 0; */
  /*@ assert odd == 1 ==> mask == 4294967295; */
  /*@ ghost
    int ip = 1;
    /@
      loop invariant 1 <= ip <= 8;
      loop invariant pow2_32(ip) >= 1;
      loop invariant fe_val_prefix(a, ip) >= 0;
      loop invariant fe_val_prefix(a, ip) % 2 == a.w[0] % 2;
      loop assigns ip;
      loop variant 8 - ip;
    @/
    while (ip < 8) {
      /@ assert fe_val_prefix(a, ip + 1) == fe_val_prefix(a, ip) + 2 * (a.w[ip] * 2147483648 * pow2_32(ip - 1)); @/
      ip++;
    }
  */
  /*@ assert a.w[0] % 2 == odd; */

  /*@
    loop invariant 0 <= i <= 8;
    loop invariant 0 <= carry <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant i >= 1 ==> sum_fe.w[0] % 2 == 0;
    loop invariant fe_val_prefix(sum_fe, i) + carry * pow2_32(i) ==
                   fe_val_prefix(a, i) + odd * fe_val_prefix(p, i);
    loop assigns i, carry, sum_fe;
    loop variant 8 - i;
  */
  for (int i = 0; i < 8; i++) {
    /*@ ghost bp256_fe_t prev = sum_fe; */
    /*@ ghost uint64_t carry_old = carry; */
    uint32_t addend = p.w[i] & mask;
    /*@ assert addend == odd * p.w[i]; */
    uint64_t s = (uint64_t)a.w[i] + (uint64_t)addend + carry;
    sum_fe.w[i] = (uint32_t)(s % 4294967296ULL);
    carry = s / 4294967296ULL;
    /*@ ghost
      int u = 0;
      /@
        loop invariant 0 <= u <= i;
        loop invariant fe_val_prefix(sum_fe, u) == fe_val_prefix(prev, u);
        loop assigns u;
        loop variant i - u;
      @/
      while (u < i) {
        /@ assert sum_fe.w[u] == prev.w[u]; @/
        /@ assert fe_val_prefix(sum_fe, u + 1) == fe_val_prefix(sum_fe, u) + sum_fe.w[u] * pow2_32(u); @/
        /@ assert fe_val_prefix(prev, u + 1) == fe_val_prefix(prev, u) + prev.w[u] * pow2_32(u); @/
        u++;
      }
    */
    /*@ assert fe_val_prefix(sum_fe, i) == fe_val_prefix(prev, i); */
    /*@ assert fe_val_prefix(sum_fe, i + 1) == fe_val_prefix(sum_fe, i) + sum_fe.w[i] * pow2_32(i); */
    /*@ assert fe_val_prefix(a, i + 1) == fe_val_prefix(a, i) + a.w[i] * pow2_32(i); */
    /*@ assert fe_val_prefix(p, i + 1) == fe_val_prefix(p, i) + p.w[i] * pow2_32(i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert s == a.w[i] + odd * p.w[i] + carry_old; */
    /*@ assert s == sum_fe.w[i] + carry * 4294967296; */
    /*@ assert (carry * 4294967296) * pow2_32(i) == carry * pow2_32(i + 1); */
    /*@ assert s * pow2_32(i) == sum_fe.w[i] * pow2_32(i) + carry * pow2_32(i + 1); */
    /*@ assert s * pow2_32(i) == a.w[i] * pow2_32(i) + odd * (p.w[i] * pow2_32(i)) + carry_old * pow2_32(i); */
  }

  /*@ assert fe_val(sum_fe) + carry * BP256_R_VAL == fe_val(a) + odd * BP256_MOD; */
  /*@ assert sum_fe.w[0] % 2 == 0; */

  /*@
    loop invariant 0 <= i <= 8;
    loop invariant pow2_32(i) >= 1;
    loop invariant 2 * fe_val_prefix(res, i) ==
                   fe_val_prefix(sum_fe, i) +
                   ((i < 8) ? ((sum_fe.w[i] % 2) * pow2_32(i)) : (carry * BP256_R_VAL));
    loop assigns i, res;
    loop variant 8 - i;
  */
  for (int i = 0; i < 8; i++) {
    /*@ ghost bp256_fe_t prev = res; */
    uint32_t next_bit = (i + 1 < 8) ? (sum_fe.w[i + 1] % 2U) : (uint32_t)carry;
    res.w[i] = (sum_fe.w[i] / 2U) + next_bit * 2147483648U;
    /*@ ghost
      int u = 0;
      /@
        loop invariant 0 <= u <= i;
        loop invariant fe_val_prefix(res, u) == fe_val_prefix(prev, u);
        loop assigns u;
        loop variant i - u;
      @/
      while (u < i) {
        /@ assert res.w[u] == prev.w[u]; @/
        /@ assert fe_val_prefix(res, u + 1) == fe_val_prefix(res, u) + res.w[u] * pow2_32(u); @/
        /@ assert fe_val_prefix(prev, u + 1) == fe_val_prefix(prev, u) + prev.w[u] * pow2_32(u); @/
        u++;
      }
    */
    /*@ assert fe_val_prefix(res, i) == fe_val_prefix(prev, i); */
    /*@ assert fe_val_prefix(res, i + 1) == fe_val_prefix(res, i) + res.w[i] * pow2_32(i); */
    /*@ assert fe_val_prefix(sum_fe, i + 1) == fe_val_prefix(sum_fe, i) + sum_fe.w[i] * pow2_32(i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert 2 * res.w[i] + (sum_fe.w[i] % 2) == sum_fe.w[i] + next_bit * 4294967296; */
    /*@ assert 2 * (res.w[i] * pow2_32(i)) + (sum_fe.w[i] % 2) * pow2_32(i) ==
               sum_fe.w[i] * pow2_32(i) + next_bit * pow2_32(i + 1); */
  }

  /*@ assert 2 * fe_val(res) == fe_val(a) + odd * BP256_MOD; */
  return res;
}

/* ---- Binary square-and-multiply Fermat inversion (matches FP_Pow_bits) ---- */

bp256_fe_t bp256_fe_inv(bp256_fe_t a) {
  bp256_fe_t pm2 = BP256_PM2_INIT;
  bp256_fe_t acc = bp256_fe_one();
  /*@ ghost
    lemma_pow2_32_consts();
    lemma_pow2_256();
    /@ assert pow2(256) == BP256_R_VAL; @/
    /@ assert fe_val_prefix(pm2, 1) == pm2.w[0]; @/
    /@ assert fe_val_prefix(pm2, 2) == fe_val_prefix(pm2, 1) + pm2.w[1] * pow2_32(1); @/
    /@ assert fe_val_prefix(pm2, 3) == fe_val_prefix(pm2, 2) + pm2.w[2] * pow2_32(2); @/
    /@ assert fe_val_prefix(pm2, 4) == fe_val_prefix(pm2, 3) + pm2.w[3] * pow2_32(3); @/
    /@ assert fe_val_prefix(pm2, 5) == fe_val_prefix(pm2, 4) + pm2.w[4] * pow2_32(4); @/
    /@ assert fe_val_prefix(pm2, 6) == fe_val_prefix(pm2, 5) + pm2.w[5] * pow2_32(5); @/
    /@ assert fe_val_prefix(pm2, 7) == fe_val_prefix(pm2, 6) + pm2.w[6] * pow2_32(6); @/
    /@ assert fe_val_prefix(pm2, 8) == fe_val_prefix(pm2, 7) + pm2.w[7] * pow2_32(7); @/
    /@ assert fe_val(pm2) == BP256_MOD - 2; @/
  */

  /*@
    loop invariant 0 <= k <= 256;
    loop invariant pow2(256 - k) >= 1;
    loop invariant fe_valid(acc);
    loop invariant fe_val(acc) == FP_Pow_bits(fe_val(a), (BP256_MOD - 2) / pow2(256 - k), k);
    loop assigns k, acc;
    loop variant 256 - k;
  */
  for (int k = 0; k < 256; k++) {
    uint32_t bit = bp256_fe_get_bit(pm2, (uint32_t)(255 - k));
    bp256_fe_t sq = bp256_fe_sqr(acc);
    bp256_fe_t mul = bp256_fe_mul(sq, a);
    acc = bp256_fe_cmov(sq, mul, bit);
    /*@ ghost
      int tp = 0;
      /@
        loop invariant 0 <= tp <= 255 - k;
        loop invariant pow2(tp) >= 1;
        loop assigns tp;
        loop variant (255 - k) - tp;
      @/
      while (tp < 255 - k) {
        /@ assert pow2(tp + 1) == 2 * pow2(tp); @/
        tp++;
      }
      /@ assert pow2(256 - k) == 2 * pow2(255 - k); @/
      /@ assert \let p2_next = pow2(255 - k);
                \let e_cur = (BP256_MOD - 2) / pow2(256 - k);
                \let rem_prev = (BP256_MOD - 2) - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                e_cur >= 0 && 0 <= rem_prev - b_val * p2_next < p2_next &&
                (BP256_MOD - 2) == (2 * e_cur + b_val) * p2_next + (rem_prev - b_val * p2_next); @/
      /@ assert \let p2_next = pow2(255 - k);
                \let e_cur = (BP256_MOD - 2) / pow2(256 - k);
                \let rem_prev = (BP256_MOD - 2) - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                \let q1 = (BP256_MOD - 2) / p2_next;
                \let r_d = (BP256_MOD - 2) % p2_next;
                \let q2 = 2 * e_cur + b_val;
                0 <= r_d < p2_next && (q1 - q2) * p2_next == (rem_prev - b_val * p2_next) - r_d; @/
      /@ assert \let p2_next = pow2(255 - k);
                \let e_cur = (BP256_MOD - 2) / pow2(256 - k);
                \let rem_prev = (BP256_MOD - 2) - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                \let q1 = (BP256_MOD - 2) / p2_next;
                \let q2 = 2 * e_cur + b_val;
                q1 >= q2 + 1 ==> mul_box(q1 - q2 - 1, p2_next) >= 0; @/
      /@ assert \let p2_next = pow2(255 - k);
                \let e_cur = (BP256_MOD - 2) / pow2(256 - k);
                \let rem_prev = (BP256_MOD - 2) - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                \let q1 = (BP256_MOD - 2) / p2_next;
                \let q2 = 2 * e_cur + b_val;
                q1 <= q2 - 1 ==> mul_box(q2 - q1 - 1, p2_next) >= 0; @/
      /@ assert \let p2_next = pow2(255 - k);
                \let e_cur = (BP256_MOD - 2) / pow2(256 - k);
                \let rem_prev = (BP256_MOD - 2) - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                (BP256_MOD - 2) / p2_next == 2 * e_cur + b_val; @/
      /@ assert ((BP256_MOD - 2) / pow2(255 - k)) / 2 == (BP256_MOD - 2) / pow2(256 - k); @/
      /@ assert bit == ((BP256_MOD - 2) / pow2(255 - k)) % 2; @/
      /@
        assert \let e_next = (BP256_MOD - 2) / pow2(255 - k);
               FP_Pow_bits(fe_val(a), e_next, k + 1) ==
                 ((e_next % 2 == 1)
                    ? FP_Mul(FP_Sqr(FP_Pow_bits(fe_val(a), e_next / 2, k)), fe_val(a))
                    : FP_Sqr(FP_Pow_bits(fe_val(a), e_next / 2, k)));
      @/
    */
  }
  return acc;
}

/* ---- Binary square-and-multiply modular square root (254-bit (p + 1) / 4) ---- */

bp256_fe_t bp256_fe_mod_sqrt(bp256_fe_t c) {
  bp256_fe_t exp = BP256_SQRT_EXP_INIT;
  bp256_fe_t acc = bp256_fe_one();
  /*@ ghost
    lemma_pow2_32_consts();
    lemma_pow2_256();
    /@ assert fe_val_prefix(exp, 1) == exp.w[0]; @/
    /@ assert fe_val_prefix(exp, 2) == fe_val_prefix(exp, 1) + exp.w[1] * pow2_32(1); @/
    /@ assert fe_val_prefix(exp, 3) == fe_val_prefix(exp, 2) + exp.w[2] * pow2_32(2); @/
    /@ assert fe_val_prefix(exp, 4) == fe_val_prefix(exp, 3) + exp.w[3] * pow2_32(3); @/
    /@ assert fe_val_prefix(exp, 5) == fe_val_prefix(exp, 4) + exp.w[4] * pow2_32(4); @/
    /@ assert fe_val_prefix(exp, 6) == fe_val_prefix(exp, 5) + exp.w[5] * pow2_32(5); @/
    /@ assert fe_val_prefix(exp, 7) == fe_val_prefix(exp, 6) + exp.w[6] * pow2_32(6); @/
    /@ assert fe_val_prefix(exp, 8) == fe_val_prefix(exp, 7) + exp.w[7] * pow2_32(7); @/
    /@ assert fe_val(exp) == BP256_SQRT_EXP; @/
    /@ assert BP256_SQRT_EXP / pow2(254) == 0; @/
  */

  /*@
    loop invariant 0 <= k <= 254;
    loop invariant pow2(254 - k) >= 1;
    loop invariant fe_valid(acc);
    loop invariant fe_val(acc) == FP_Pow_bits(fe_val(c), BP256_SQRT_EXP / pow2(254 - k), k);
    loop assigns k, acc;
    loop variant 254 - k;
  */
  for (int k = 0; k < 254; k++) {
    uint32_t bit = bp256_fe_get_bit(exp, (uint32_t)(253 - k));
    bp256_fe_t sq = bp256_fe_sqr(acc);
    bp256_fe_t mul = bp256_fe_mul(sq, c);
    acc = bp256_fe_cmov(sq, mul, bit);
    /*@ ghost
      int tp = 0;
      /@
        loop invariant 0 <= tp <= 253 - k;
        loop invariant pow2(tp) >= 1;
        loop assigns tp;
        loop variant (253 - k) - tp;
      @/
      while (tp < 253 - k) {
        /@ assert pow2(tp + 1) == 2 * pow2(tp); @/
        tp++;
      }
      /@ assert pow2(254 - k) == 2 * pow2(253 - k); @/
      /@ assert \let p2_next = pow2(253 - k);
                \let e_cur = BP256_SQRT_EXP / pow2(254 - k);
                \let rem_prev = BP256_SQRT_EXP - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                e_cur >= 0 && 0 <= rem_prev - b_val * p2_next < p2_next &&
                BP256_SQRT_EXP == (2 * e_cur + b_val) * p2_next + (rem_prev - b_val * p2_next); @/
      /@ assert \let p2_next = pow2(253 - k);
                \let e_cur = BP256_SQRT_EXP / pow2(254 - k);
                \let rem_prev = BP256_SQRT_EXP - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                \let q1 = BP256_SQRT_EXP / p2_next;
                \let r_d = BP256_SQRT_EXP % p2_next;
                \let q2 = 2 * e_cur + b_val;
                0 <= r_d < p2_next && (q1 - q2) * p2_next == (rem_prev - b_val * p2_next) - r_d; @/
      /@ assert \let p2_next = pow2(253 - k);
                \let e_cur = BP256_SQRT_EXP / pow2(254 - k);
                \let rem_prev = BP256_SQRT_EXP - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                \let q1 = BP256_SQRT_EXP / p2_next;
                \let q2 = 2 * e_cur + b_val;
                q1 >= q2 + 1 ==> mul_box(q1 - q2 - 1, p2_next) >= 0; @/
      /@ assert \let p2_next = pow2(253 - k);
                \let e_cur = BP256_SQRT_EXP / pow2(254 - k);
                \let rem_prev = BP256_SQRT_EXP - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                \let q1 = BP256_SQRT_EXP / p2_next;
                \let q2 = 2 * e_cur + b_val;
                q1 <= q2 - 1 ==> mul_box(q2 - q1 - 1, p2_next) >= 0; @/
      /@ assert \let p2_next = pow2(253 - k);
                \let e_cur = BP256_SQRT_EXP / pow2(254 - k);
                \let rem_prev = BP256_SQRT_EXP - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                BP256_SQRT_EXP / p2_next == 2 * e_cur + b_val; @/
      /@ assert (BP256_SQRT_EXP / pow2(253 - k)) / 2 == BP256_SQRT_EXP / pow2(254 - k); @/
      /@ assert bit == (BP256_SQRT_EXP / pow2(253 - k)) % 2; @/
      /@
        assert \let e_next = BP256_SQRT_EXP / pow2(253 - k);
               FP_Pow_bits(fe_val(c), e_next, k + 1) ==
                 ((e_next % 2 == 1)
                    ? FP_Mul(FP_Sqr(FP_Pow_bits(fe_val(c), e_next / 2, k)), fe_val(c))
                    : FP_Sqr(FP_Pow_bits(fe_val(c), e_next / 2, k)));
      @/
    */
  }
  return acc;
}

/* ---- Branchless masked conditional move ---- */

bp256_fe_t bp256_fe_cmov(bp256_fe_t a, bp256_fe_t b, uint32_t cond) {
  return fe_select_raw(a, b, cond);
}

/* ---- Big-endian 32-byte serialization ---- */

bp256_fe_t bp256_fe_from_bytes_raw(bp256_bytes32_t in) {
  bp256_fe_t s = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  /*@ ghost lemma_pow2_32_consts(); */

  /*@
    loop invariant 0 <= i <= 8;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(s, i) < pow2_32(i);
    loop invariant bytes32_val(in) == bytes32_val_prefix(in, 32 - 4 * i) * pow2_32(i) + fe_val_prefix(s, i);
    loop assigns i, s;
    loop variant 8 - i;
  */
  for (int i = 0; i < 8; i++) {
    /*@ ghost bp256_fe_t prev = s; */
    int base = 28 - 4 * i;
    uint32_t w = (uint32_t)in.b[base] * 16777216U +
                 (uint32_t)in.b[base + 1] * 65536U +
                 (uint32_t)in.b[base + 2] * 256U +
                 (uint32_t)in.b[base + 3];
    s.w[i] = w;
    /*@ assert bytes32_val_prefix(in, base + 4) == bytes32_val_prefix(in, base) * 4294967296 + w; */
    /*@ ghost
      int t = 0;
      /@
        loop invariant 0 <= t <= i;
        loop invariant fe_val_prefix(s, t) == fe_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert s.w[t] == prev.w[t]; @/
        /@ assert fe_val_prefix(s, t + 1) == fe_val_prefix(s, t) + s.w[t] * pow2_32(t); @/
        /@ assert fe_val_prefix(prev, t + 1) == fe_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
    */
    /*@ assert fe_val_prefix(s, i) == fe_val_prefix(prev, i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert fe_val_prefix(s, i + 1) == fe_val_prefix(s, i) + s.w[i] * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (s.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (s.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert bytes32_val_prefix(in, base + 4) * pow2_32(i) ==
               bytes32_val_prefix(in, base) * pow2_32(i + 1) + w * pow2_32(i); */
  }
  /*@ assert fe_val(s) == bytes32_val(in); */
  return s;
}

bp256_fe_t bp256_fe_from_bytes(bp256_bytes32_t in) {
  bp256_fe_t p = BP256_P_INIT;
  bp256_fe_t s = bp256_fe_from_bytes_raw(in);
  bp256_fe_t d = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };

  /*@ ghost lemma_p_val(p); */
  /*@ ghost lemma_pow2_32_consts(); */

  uint64_t borrow = 0ULL;
  /*@
    loop invariant 0 <= i <= 8;
    loop invariant 0 <= borrow <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(d, i) < pow2_32(i);
    loop invariant fe_val_prefix(d, i) - borrow * pow2_32(i) == fe_val_prefix(s, i) - fe_val_prefix(p, i);
    loop assigns i, borrow, d;
    loop variant 8 - i;
  */
  for (int i = 0; i < 8; i++) {
    /*@ ghost bp256_fe_t prev = d; */
    /*@ ghost uint64_t bor_old = borrow; */
    uint64_t sub = (uint64_t)p.w[i] + borrow;
    if ((uint64_t)s.w[i] >= sub) {
      d.w[i] = (uint32_t)((uint64_t)s.w[i] - sub);
      borrow = 0ULL;
    } else {
      d.w[i] = (uint32_t)(4294967296ULL + (uint64_t)s.w[i] - sub);
      borrow = 1ULL;
    }
    /*@ ghost
      int t = 0;
      /@
        loop invariant 0 <= t <= i;
        loop invariant fe_val_prefix(d, t) == fe_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert d.w[t] == prev.w[t]; @/
        /@ assert fe_val_prefix(d, t + 1) == fe_val_prefix(d, t) + d.w[t] * pow2_32(t); @/
        /@ assert fe_val_prefix(prev, t + 1) == fe_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
    */
    /*@ assert fe_val_prefix(d, i) == fe_val_prefix(prev, i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert fe_val_prefix(d, i + 1) == fe_val_prefix(d, i) + d.w[i] * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (d.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (d.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert fe_val_prefix(s, i + 1) == fe_val_prefix(s, i) + s.w[i] * pow2_32(i); */
    /*@ assert fe_val_prefix(p, i + 1) == fe_val_prefix(p, i) + p.w[i] * pow2_32(i); */
    /*@ assert sub == p.w[i] + bor_old; */
    /*@ assert d.w[i] + sub == s.w[i] + borrow * 4294967296; */
    /*@ assert (borrow * 4294967296) * pow2_32(i) == borrow * pow2_32(i + 1); */
    /*@ assert (d.w[i] + sub) * pow2_32(i) == s.w[i] * pow2_32(i) + borrow * pow2_32(i + 1); */
    /*@ assert (d.w[i] + sub) * pow2_32(i) == d.w[i] * pow2_32(i) + p.w[i] * pow2_32(i) + bor_old * pow2_32(i); */
  }

  uint32_t use_sub = (borrow == 0ULL) ? 1U : 0U;
  /*@ assert use_sub == 1 ==> fe_val(d) == fe_val(s) - BP256_MOD && 0 <= fe_val(d) < BP256_MOD; */
  /*@ assert use_sub == 0 ==> 0 <= fe_val(s) < BP256_MOD; */
  return fe_select_raw(s, d, use_sub);
}

bp256_bytes32_t bp256_fe_to_bytes(bp256_fe_t a) {
  bp256_bytes32_t out = { {
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U
  } };
  /*@ ghost lemma_pow2_32_consts(); */

  /*@
    loop invariant 0 <= j <= 8;
    loop invariant pow2_32(8 - j) >= 1;
    loop invariant fe_val(a) == bytes32_val_prefix(out, 4 * j) * pow2_32(8 - j) + fe_val_prefix(a, 8 - j);
    loop assigns j, out;
    loop variant 8 - j;
  */
  for (int j = 0; j < 8; j++) {
    /*@ ghost bp256_bytes32_t prev = out; */
    uint32_t w = a.w[7 - j];
    int base = 4 * j;
    out.b[base]     = (uint8_t)(w / 16777216U);
    out.b[base + 1] = (uint8_t)((w / 65536U) % 256U);
    out.b[base + 2] = (uint8_t)((w / 256U) % 256U);
    out.b[base + 3] = (uint8_t)(w % 256U);
    /*@ ghost
      int t = 0;
      /@
        loop invariant 0 <= t <= base;
        loop invariant bytes32_val_prefix(out, t) == bytes32_val_prefix(prev, t);
        loop assigns t;
        loop variant base - t;
      @/
      while (t < base) {
        /@ assert out.b[t] == prev.b[t]; @/
        /@ assert bytes32_val_prefix(out, t + 1) == bytes32_val_prefix(out, t) * 256 + out.b[t]; @/
        /@ assert bytes32_val_prefix(prev, t + 1) == bytes32_val_prefix(prev, t) * 256 + prev.b[t]; @/
        t++;
      }
    */
    /*@ assert bytes32_val_prefix(out, base) == bytes32_val_prefix(prev, base); */
    /*@ assert (uint32_t)out.b[base] * 16777216 +
               (uint32_t)out.b[base + 1] * 65536 +
               (uint32_t)out.b[base + 2] * 256 +
               (uint32_t)out.b[base + 3] == w; */
    /*@ assert bytes32_val_prefix(out, 4 * j + 4) == bytes32_val_prefix(out, 4 * j) * 4294967296 + w; */
    /*@ assert fe_val_prefix(a, 8 - j) == fe_val_prefix(a, 7 - j) + a.w[7 - j] * pow2_32(7 - j); */
    /*@ assert pow2_32(8 - j) == 4294967296 * pow2_32(7 - j); */
    /*@ assert bytes32_val_prefix(out, 4 * j) * pow2_32(8 - j) ==
               (bytes32_val_prefix(out, 4 * j) * 4294967296) * pow2_32(7 - j); */
  }
  return out;
}
