/* brainpoolP384r1 (RFC 5639 Section 3.6) Layer 1 scalar arithmetic over F_n.
 * Pure ISO C99: 12 x uint32_t little-endian limbs, uint64_t products only
 * (zero __uint128_t, pure by-value structs, assigns \nothing).
 *
 * Verified against closed, zero-axiom ACSL specification in bp384_field_spec.h.
 */
#include "bp384_field_spec.h"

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
  ensures pow2_32(12) == BP384_R_VAL;
@/
static void lemma_sc_pow2_32_consts(void) {
  /@ assert pow2_32(0) == 1; @/
  /@ assert pow2_32(1) == 4294967296; @/
  /@ assert pow2_32(2) == 18446744073709551616; @/
  /@ assert pow2_32(3) == 79228162514264337593543950336; @/
  /@ assert pow2_32(4) == 340282366920938463463374607431768211456; @/
  /@ assert pow2_32(5) == 1461501637330902918203684832716283019655932542976; @/
  /@ assert pow2_32(6) == 6277101735386680763835789423207666416102355444464034512896; @/
  /@ assert pow2_32(7) == 26959946667150639794667015087019630673637144422540572481103610249216; @/
  /@ assert pow2_32(8) == 115792089237316195423570985008687907853269984665640564039457584007913129639936; @/
  /@ assert pow2_32(9) == 497323236409786642155382248146820840100456150797347717440463976893159497012533375533056; @/
  /@ assert pow2_32(10) == 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576; @/
  /@ assert pow2_32(11) == 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218496; @/
  /@ assert pow2_32(12) == BP384_R_VAL; @/
}

/@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pow2(32) == 4294967296;
@/
static void lemma_sc_pow2_32bit(void) {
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
  requires 0 <= k <= 384;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pow2(k + 8) == 256 * pow2(k);
@/
static void lemma_sc_pow2_add8(int k) {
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
  requires 0 <= k <= 352;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pow2(k + 32) == 4294967296 * pow2(k);
@/
static void lemma_sc_pow2_add32(int k) {
  lemma_sc_pow2_add8(k);
  lemma_sc_pow2_add8(k + 8);
  lemma_sc_pow2_add8(k + 16);
  lemma_sc_pow2_add8(k + 24);
}

/@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures pow2(384) == BP384_R_VAL;
@/
static void lemma_sc_pow2_384(void) {
  lemma_sc_pow2_32_consts();
  lemma_sc_pow2_add32(0);
  lemma_sc_pow2_add32(32);
  lemma_sc_pow2_add32(64);
  lemma_sc_pow2_add32(96);
  lemma_sc_pow2_add32(128);
  lemma_sc_pow2_add32(160);
  lemma_sc_pow2_add32(192);
  lemma_sc_pow2_add32(224);
  lemma_sc_pow2_add32(256);
  lemma_sc_pow2_add32(288);
  lemma_sc_pow2_add32(320);
  lemma_sc_pow2_add32(352);
  /@ assert pow2(0) == pow2_32(0); @/
  /@ assert pow2(32) == pow2_32(1); @/
  /@ assert pow2(64) == pow2_32(2); @/
  /@ assert pow2(96) == pow2_32(3); @/
  /@ assert pow2(128) == pow2_32(4); @/
  /@ assert pow2(160) == pow2_32(5); @/
  /@ assert pow2(192) == pow2_32(6); @/
  /@ assert pow2(224) == pow2_32(7); @/
  /@ assert pow2(256) == pow2_32(8); @/
  /@ assert pow2(288) == pow2_32(9); @/
  /@ assert pow2(320) == pow2_32(10); @/
  /@ assert pow2(352) == pow2_32(11); @/
  /@ assert pow2(384) == pow2_32(12); @/
}

/@
  requires a.w[0] == 0xe9046565U && a.w[1] == 0x3b883202U &&
           a.w[2] == 0x6b7fc310U && a.w[3] == 0xcf3ab6afU &&
           a.w[4] == 0xac0425a7U && a.w[5] == 0x1f166e6cU &&
           a.w[6] == 0xed5456b3U && a.w[7] == 0x152f7109U &&
           a.w[8] == 0x50e641dfU && a.w[9] == 0x0f5d6f7eU &&
           a.w[10] == 0xa3386d28U && a.w[11] == 0x8cb91e82U;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_val(a) == N384_MOD;
@/
static void lemma_n_val(bp384_sc_t a) {
  lemma_sc_pow2_32_consts();
  /@ assert sc_val_prefix(a, 1) == a.w[0]; @/
  /@ assert sc_val_prefix(a, 2) == sc_val_prefix(a, 1) + a.w[1] * pow2_32(1); @/
  /@ assert sc_val_prefix(a, 3) == sc_val_prefix(a, 2) + a.w[2] * pow2_32(2); @/
  /@ assert sc_val_prefix(a, 4) == sc_val_prefix(a, 3) + a.w[3] * pow2_32(3); @/
  /@ assert sc_val_prefix(a, 5) == sc_val_prefix(a, 4) + a.w[4] * pow2_32(4); @/
  /@ assert sc_val_prefix(a, 6) == sc_val_prefix(a, 5) + a.w[5] * pow2_32(5); @/
  /@ assert sc_val_prefix(a, 7) == sc_val_prefix(a, 6) + a.w[6] * pow2_32(6); @/
  /@ assert sc_val_prefix(a, 8) == sc_val_prefix(a, 7) + a.w[7] * pow2_32(7); @/
  /@ assert sc_val_prefix(a, 9) == sc_val_prefix(a, 8) + a.w[8] * pow2_32(8); @/
  /@ assert sc_val_prefix(a, 10) == sc_val_prefix(a, 9) + a.w[9] * pow2_32(9); @/
  /@ assert sc_val_prefix(a, 11) == sc_val_prefix(a, 10) + a.w[10] * pow2_32(10); @/
  /@ assert sc_val_prefix(a, 12) == sc_val_prefix(a, 11) + a.w[11] * pow2_32(11); @/
}

/@
  requires a.w[0] == 0xde771c8eU && a.w[1] == 0xac4ed3a2U &&
           a.w[2] == 0x2f2b6b6eU && a.w[3] == 0x37264e20U &&
           a.w[4] == 0x9802688aU && a.w[5] == 0x2a927e3bU &&
           a.w[6] == 0x52d748ffU && a.w[7] == 0x574a74cbU &&
           a.w[8] == 0x65165fdbU && a.w[9] == 0x8f886dc9U &&
           a.w[10] == 0x614e97c2U && a.w[11] == 0x0ce8941aU;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_val(a) == BP384_N_R2_VAL;
@/
static void lemma_n_r2_val(bp384_sc_t a) {
  lemma_sc_pow2_32_consts();
  /@ assert sc_val_prefix(a, 1) == a.w[0]; @/
  /@ assert sc_val_prefix(a, 2) == sc_val_prefix(a, 1) + a.w[1] * pow2_32(1); @/
  /@ assert sc_val_prefix(a, 3) == sc_val_prefix(a, 2) + a.w[2] * pow2_32(2); @/
  /@ assert sc_val_prefix(a, 4) == sc_val_prefix(a, 3) + a.w[3] * pow2_32(3); @/
  /@ assert sc_val_prefix(a, 5) == sc_val_prefix(a, 4) + a.w[4] * pow2_32(4); @/
  /@ assert sc_val_prefix(a, 6) == sc_val_prefix(a, 5) + a.w[5] * pow2_32(5); @/
  /@ assert sc_val_prefix(a, 7) == sc_val_prefix(a, 6) + a.w[6] * pow2_32(6); @/
  /@ assert sc_val_prefix(a, 8) == sc_val_prefix(a, 7) + a.w[7] * pow2_32(7); @/
  /@ assert sc_val_prefix(a, 9) == sc_val_prefix(a, 8) + a.w[8] * pow2_32(8); @/
  /@ assert sc_val_prefix(a, 10) == sc_val_prefix(a, 9) + a.w[9] * pow2_32(9); @/
  /@ assert sc_val_prefix(a, 11) == sc_val_prefix(a, 10) + a.w[10] * pow2_32(10); @/
  /@ assert sc_val_prefix(a, 12) == sc_val_prefix(a, 11) + a.w[11] * pow2_32(11); @/
}

*/

/* ---- Internal constant-time helpers (standalone scalar TU) ---- */

/*@
  requires cond == 0 || cond == 1;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \forall integer i; 0 <= i < 12 ==> \result.w[i] == (cond == 0 ? a.w[i] : b.w[i]);
  ensures sc_val(\result) == (cond == 0 ? sc_val(a) : sc_val(b));
*/
static bp384_sc_t sc_select_raw(bp384_sc_t a, bp384_sc_t b, uint32_t cond) {
  bp384_sc_t res = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  uint32_t mask = 0U - (cond & 1U);
  /*@ assert cond == 0 ==> mask == 0; */
  /*@ assert cond == 1 ==> mask == 4294967295; */
  /*@
    loop invariant 0 <= i <= 12;
    loop invariant \forall integer k; 0 <= k < i ==> res.w[k] == (cond == 0 ? a.w[k] : b.w[k]);
    loop invariant sc_val_prefix(res, i) == (cond == 0 ? sc_val_prefix(a, i) : sc_val_prefix(b, i));
    loop assigns i, res;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_sc_t prev = res; */
    uint32_t diff = a.w[i] ^ b.w[i];
    res.w[i] = a.w[i] ^ (mask & diff);
    /*@ assert cond == 0 ==> res.w[i] == a.w[i]; */
    /*@ assert cond == 1 ==> res.w[i] == b.w[i]; */
    /*@ ghost
      int t = 0;
      /@
        loop invariant 0 <= t <= i;
        loop invariant sc_val_prefix(res, t) == sc_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert res.w[t] == prev.w[t]; @/
        /@ assert sc_val_prefix(res, t + 1) == sc_val_prefix(res, t) + res.w[t] * pow2_32(t); @/
        /@ assert sc_val_prefix(prev, t + 1) == sc_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
    */
    /*@ assert sc_val_prefix(res, i) == sc_val_prefix(prev, i); */
    /*@ assert sc_val_prefix(res, i + 1) == sc_val_prefix(res, i) + res.w[i] * pow2_32(i); */
    /*@ assert cond == 0 ==> sc_val_prefix(a, i + 1) == sc_val_prefix(a, i) + a.w[i] * pow2_32(i); */
    /*@ assert cond == 1 ==> sc_val_prefix(b, i + 1) == sc_val_prefix(b, i) + b.w[i] * pow2_32(i); */
  }
  return res;
}

/*@
  requires bit_idx < 384;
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
static uint32_t sc_shift_word_helper(uint32_t x, uint32_t bit_idx) {
  uint32_t shift = bit_idx % 32U;
  uint32_t shifted = x >> shift;
  /*@ ghost
    int lim = (int)(bit_idx / 32U);
    int sh = (int)shift;
    /@ assert lim == bit_idx / 32; @/
    /@ assert sh == bit_idx % 32; @/
    lemma_sc_pow2_32bit();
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
  bp384_u416_t t;
  uint32_t top;
} bp384_sc_u448_t;

/*@
  requires 0 <= t.w[12] <= 1;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result.top <= 1;
  ensures u416_val(\result.t) + \result.top * 4294967296 * BP384_R_VAL ==
          u416_val(t) + ai * sc_val(b);
*/
static bp384_sc_u448_t sc_cios_pass1(bp384_u416_t t, uint32_t ai, bp384_sc_t b) {
  bp384_sc_u448_t out;
  bp384_u416_t acc = t;
  uint64_t carry = 0ULL;
  /*@ ghost lemma_sc_pow2_32_consts(); */

  /*@
    loop invariant 0 <= j <= 12;
    loop invariant 0 <= carry <= 4294967295;
    loop invariant pow2_32(j) >= 1;
    loop invariant \forall integer idx; j <= idx < 13 ==> acc.w[idx] == t.w[idx];
    loop invariant u416_val_prefix(acc, j) + carry * pow2_32(j) ==
                   u416_val_prefix(t, j) + ai * sc_val_prefix(b, j);
    loop assigns j, carry, acc;
    loop variant 12 - j;
  */
  for (int j = 0; j < 12; j++) {
    /*@ ghost bp384_u416_t prev = acc; */
    /*@ ghost uint64_t carry_old = carry; */
    uint64_t prod = (uint64_t)ai * (uint64_t)b.w[j] + (uint64_t)acc.w[j] + carry;
    acc.w[j] = (uint32_t)(prod % 4294967296ULL);
    carry = prod / 4294967296ULL;
    /*@ ghost
      int u = 0;
      /@
        loop invariant 0 <= u <= j;
        loop invariant u416_val_prefix(acc, u) == u416_val_prefix(prev, u);
        loop assigns u;
        loop variant j - u;
      @/
      while (u < j) {
        /@ assert acc.w[u] == prev.w[u]; @/
        /@ assert u416_val_prefix(acc, u + 1) == u416_val_prefix(acc, u) + acc.w[u] * pow2_32(u); @/
        /@ assert u416_val_prefix(prev, u + 1) == u416_val_prefix(prev, u) + prev.w[u] * pow2_32(u); @/
        u++;
      }
    */
    /*@ assert u416_val_prefix(acc, j) == u416_val_prefix(prev, j); */
    /*@ assert u416_val_prefix(acc, j + 1) == u416_val_prefix(acc, j) + acc.w[j] * pow2_32(j); */
    /*@ assert u416_val_prefix(t, j + 1) == u416_val_prefix(t, j) + t.w[j] * pow2_32(j); */
    /*@ assert sc_val_prefix(b, j + 1) == sc_val_prefix(b, j) + b.w[j] * pow2_32(j); */
    /*@ assert pow2_32(j + 1) == 4294967296 * pow2_32(j); */
    /*@ assert prod == ai * b.w[j] + t.w[j] + carry_old; */
    /*@ assert prod == acc.w[j] + carry * 4294967296; */
    /*@ assert (carry * 4294967296) * pow2_32(j) == carry * pow2_32(j + 1); */
    /*@ assert prod * pow2_32(j) == acc.w[j] * pow2_32(j) + carry * pow2_32(j + 1); */
    /*@ assert prod * pow2_32(j) == ai * (b.w[j] * pow2_32(j)) + t.w[j] * pow2_32(j) + carry_old * pow2_32(j); */
  }

  uint64_t top1 = (uint64_t)acc.w[12] + carry;
  /*@ ghost bp384_u416_t prev12 = acc; */
  acc.w[12] = (uint32_t)(top1 % 4294967296ULL);
  uint32_t t13 = (uint32_t)(top1 / 4294967296ULL);
  /*@ ghost
    int u12 = 0;
    /@
      loop invariant 0 <= u12 <= 12;
      loop invariant u416_val_prefix(acc, u12) == u416_val_prefix(prev12, u12);
      loop assigns u12;
      loop variant 12 - u12;
    @/
    while (u12 < 12) {
      /@ assert acc.w[u12] == prev12.w[u12]; @/
      /@ assert u416_val_prefix(acc, u12 + 1) == u416_val_prefix(acc, u12) + acc.w[u12] * pow2_32(u12); @/
      /@ assert u416_val_prefix(prev12, u12 + 1) == u416_val_prefix(prev12, u12) + prev12.w[u12] * pow2_32(u12); @/
      u12++;
    }
  */
  /*@ assert u416_val_prefix(acc, 12) == u416_val_prefix(prev12, 12); */
  /*@ assert u416_val(acc) == u416_val_prefix(acc, 12) + acc.w[12] * BP384_R_VAL; */
  /*@ assert u416_val(t) == u416_val_prefix(t, 12) + t.w[12] * BP384_R_VAL; */
  /*@ assert top1 == t.w[12] + carry; */
  /*@ assert top1 == acc.w[12] + t13 * 4294967296; */
  /*@ assert top1 * BP384_R_VAL == acc.w[12] * BP384_R_VAL + t13 * (4294967296 * BP384_R_VAL); */
  /*@ assert top1 * BP384_R_VAL == t.w[12] * BP384_R_VAL + carry * BP384_R_VAL; */
  out.t = acc;
  out.top = t13;
  return out;
}

/*@
  requires t13 <= 1;
  requires sc_val(n) == N384_MOD;
  requires (q * n.w[0] + t_mid.w[0]) % 4294967296 == 0;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures 0 <= u416_val_prefix(\result, 12) < BP384_R_VAL;
  ensures 4294967296 * u416_val(\result) ==
          u416_val(t_mid) + t13 * 4294967296 * BP384_R_VAL + q * N384_MOD;
*/
static bp384_u416_t sc_cios_pass2(bp384_u416_t t_mid, uint32_t t13, uint32_t q, bp384_sc_t n) {
  bp384_u416_t acc = t_mid;
  /*@ ghost lemma_sc_pow2_32_consts(); */
  uint64_t prod0 = (uint64_t)q * (uint64_t)n.w[0] + (uint64_t)t_mid.w[0];
  uint64_t carry = prod0 / 4294967296ULL;
  /*@ assert u416_val_prefix(t_mid, 1) == t_mid.w[0]; */
  /*@ assert sc_val_prefix(n, 1) == n.w[0]; */
  /*@ assert u416_val_prefix(t_mid, 1) + q * sc_val_prefix(n, 1) == carry * 4294967296; */

  /*@
    loop invariant 1 <= j <= 12;
    loop invariant 0 <= carry <= 4294967295;
    loop invariant pow2_32(j) >= 1;
    loop invariant pow2_32(j - 1) >= 1;
    loop invariant 0 <= u416_val_prefix(acc, j - 1) < pow2_32(j - 1);
    loop invariant \forall integer idx; j <= idx < 13 ==> acc.w[idx] == t_mid.w[idx];
    loop invariant 4294967296 * u416_val_prefix(acc, j - 1) + carry * pow2_32(j) ==
                   u416_val_prefix(t_mid, j) + q * sc_val_prefix(n, j);
    loop assigns j, carry, acc;
    loop variant 12 - j;
  */
  for (int j = 1; j < 12; j++) {
    /*@ ghost bp384_u416_t prev = acc; */
    /*@ ghost uint64_t carry_old = carry; */
    uint64_t prod = (uint64_t)q * (uint64_t)n.w[j] + (uint64_t)acc.w[j] + carry;
    acc.w[j - 1] = (uint32_t)(prod % 4294967296ULL);
    carry = prod / 4294967296ULL;
    /*@ ghost
      int u = 0;
      /@
        loop invariant 0 <= u <= j - 1;
        loop invariant u416_val_prefix(acc, u) == u416_val_prefix(prev, u);
        loop assigns u;
        loop variant (j - 1) - u;
      @/
      while (u < j - 1) {
        /@ assert acc.w[u] == prev.w[u]; @/
        /@ assert u416_val_prefix(acc, u + 1) == u416_val_prefix(acc, u) + acc.w[u] * pow2_32(u); @/
        /@ assert u416_val_prefix(prev, u + 1) == u416_val_prefix(prev, u) + prev.w[u] * pow2_32(u); @/
        u++;
      }
    */
    /*@ assert u416_val_prefix(acc, j - 1) == u416_val_prefix(prev, j - 1); */
    /*@ assert u416_val_prefix(t_mid, j + 1) == u416_val_prefix(t_mid, j) + t_mid.w[j] * pow2_32(j); */
    /*@ assert sc_val_prefix(n, j + 1) == sc_val_prefix(n, j) + n.w[j] * pow2_32(j); */
    /*@ assert u416_val_prefix(acc, j) == u416_val_prefix(acc, j - 1) + acc.w[j - 1] * pow2_32(j - 1); */
    /*@ assert pow2_32(j) == 4294967296 * pow2_32(j - 1); */
    /*@ assert pow2_32(j + 1) == 4294967296 * pow2_32(j); */
    /*@ assert mul_box(4294967296 - (acc.w[j - 1] + 1), pow2_32(j - 1)) >= 0; */
    /*@ assert (acc.w[j - 1] + 1) * pow2_32(j - 1) <= pow2_32(j); */
    /*@ assert prod == q * n.w[j] + t_mid.w[j] + carry_old; */
    /*@ assert prod == acc.w[j - 1] + carry * 4294967296; */
    /*@ assert 4294967296 * (acc.w[j - 1] * pow2_32(j - 1)) == acc.w[j - 1] * pow2_32(j); */
    /*@ assert (carry * 4294967296) * pow2_32(j) == carry * pow2_32(j + 1); */
    /*@ assert prod * pow2_32(j) == acc.w[j - 1] * pow2_32(j) + carry * pow2_32(j + 1); */
    /*@ assert prod * pow2_32(j) == q * (n.w[j] * pow2_32(j)) + t_mid.w[j] * pow2_32(j) + carry_old * pow2_32(j); */
  }

  uint64_t top2 = (uint64_t)acc.w[12] + carry;
  /*@ ghost bp384_u416_t prev_end = acc; */
  acc.w[11] = (uint32_t)(top2 % 4294967296ULL);
  uint64_t next_t12 = (uint64_t)t13 + (top2 / 4294967296ULL);
  /*@ assert next_t12 <= 2; */
  acc.w[12] = (uint32_t)next_t12;
  /*@ ghost
    int u11 = 0;
    /@
      loop invariant 0 <= u11 <= 11;
      loop invariant u416_val_prefix(acc, u11) == u416_val_prefix(prev_end, u11);
      loop assigns u11;
      loop variant 11 - u11;
    @/
    while (u11 < 11) {
      /@ assert acc.w[u11] == prev_end.w[u11]; @/
      /@ assert u416_val_prefix(acc, u11 + 1) == u416_val_prefix(acc, u11) + acc.w[u11] * pow2_32(u11); @/
      /@ assert u416_val_prefix(prev_end, u11 + 1) == u416_val_prefix(prev_end, u11) + prev_end.w[u11] * pow2_32(u11); @/
      u11++;
    }
  */
  /*@ assert u416_val_prefix(acc, 11) == u416_val_prefix(prev_end, 11); */
  /*@ assert u416_val_prefix(acc, 12) == u416_val_prefix(acc, 11) + acc.w[11] * pow2_32(11); */
  /*@ assert acc.w[11] + 1 <= 4294967296; */
  /*@ assert (acc.w[11] + 1) * pow2_32(11) <= BP384_R_VAL; */
  /*@ assert u416_val(acc) == u416_val_prefix(acc, 12) + acc.w[12] * BP384_R_VAL; */
  /*@ assert u416_val(t_mid) == u416_val_prefix(t_mid, 12) + t_mid.w[12] * BP384_R_VAL; */
  /*@ assert 4294967296 * (acc.w[11] * pow2_32(11)) == acc.w[11] * BP384_R_VAL; */
  /*@ assert top2 == t_mid.w[12] + carry; */
  /*@ assert top2 == acc.w[11] + (next_t12 - t13) * 4294967296; */
  /*@ assert top2 * BP384_R_VAL == acc.w[11] * BP384_R_VAL + (next_t12 - t13) * (4294967296 * BP384_R_VAL); */
  /*@ assert top2 * BP384_R_VAL == t_mid.w[12] * BP384_R_VAL + carry * BP384_R_VAL; */
  return acc;
}

/*@
  requires sc_valid(a);
  requires bit_idx < 384;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == bit_at(sc_val(a), bit_idx);
*/
static uint32_t sc_get_bit(bp384_sc_t a, uint32_t bit_idx) {
  uint32_t limb_u = bit_idx / 32U;
  uint32_t shifted = sc_shift_word_helper(a.w[limb_u], bit_idx);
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
      loop invariant 0 <= sc_val_prefix(a, tb) < pow2_32(tb);
      loop assigns tb;
      loop variant limb - tb;
    @/
    while (tb < limb) {
      /@ assert sc_val_prefix(a, tb + 1) == sc_val_prefix(a, tb) + a.w[tb] * pow2_32(tb); @/
      /@ assert pow2_32(tb + 1) == 4294967296 * pow2_32(tb); @/
      /@ assert mul_box(4294967296 - (a.w[tb] + 1), pow2_32(tb)) >= 0; @/
      /@ assert (a.w[tb] + 1) * pow2_32(tb) <= pow2_32(tb + 1); @/
      tb++;
    }
    /@ assert sc_val_prefix(a, limb + 1) == sc_val_prefix(a, limb) + a.w[limb] * pow2_32(limb); @/
    bp384_sc_t hi = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
    int k = limb + 1;
    /@
      loop invariant limb + 1 <= k <= 12;
      loop invariant pow2_32(k - (limb + 1)) >= 1;
      loop invariant 0 <= sc_val_prefix(hi, k - (limb + 1));
      loop invariant pow2_32(k) <= pow2_32(limb + 1) * pow2_32(k - (limb + 1));
      loop invariant pow2_32(k) >= pow2_32(limb + 1) * pow2_32(k - (limb + 1));
      loop invariant sc_val_prefix(a, k) ==
                     sc_val_prefix(a, limb + 1) +
                     sc_val_prefix(hi, k - (limb + 1)) * pow2_32(limb + 1);
      loop assigns k, hi;
      loop variant 12 - k;
    @/
    while (k < 12) {
      /@ assert sc_val_prefix(a, k + 1) == sc_val_prefix(a, k) + a.w[k] * pow2_32(k); @/
      bp384_sc_t prev = hi;
      int idx = k - (limb + 1);
      hi.w[idx] = a.w[k];
      int t = 0;
      /@
        loop invariant 0 <= t <= idx;
        loop invariant sc_val_prefix(hi, t) == sc_val_prefix(prev, t);
        loop assigns t;
        loop variant idx - t;
      @/
      while (t < idx) {
        /@ assert hi.w[t] == prev.w[t]; @/
        /@ assert sc_val_prefix(hi, t + 1) == sc_val_prefix(hi, t) + hi.w[t] * pow2_32(t); @/
        /@ assert sc_val_prefix(prev, t + 1) == sc_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
      /@ assert sc_val_prefix(hi, idx) == sc_val_prefix(prev, idx); @/
      /@ assert sc_val_prefix(hi, idx + 1) == sc_val_prefix(hi, idx) + a.w[k] * pow2_32(idx); @/
      /@ assert pow2_32(k + 1) == 4294967296 * pow2_32(k); @/
      /@ assert pow2_32(idx + 1) == 4294967296 * pow2_32(idx); @/
      /@ assert pow2_32(k + 1) == pow2_32(limb + 1) * pow2_32(idx + 1); @/
      /@ assert (a.w[k] * pow2_32(idx)) * pow2_32(limb + 1) == a.w[k] * pow2_32(k); @/
      /@ assert sc_val_prefix(hi, idx + 1) * pow2_32(limb + 1) ==
                sc_val_prefix(hi, idx) * pow2_32(limb + 1) + a.w[k] * pow2_32(k); @/
      k++;
    }
    /@ assert sc_val(a) == sc_val_prefix(a, 12); @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              0 <= r_word <= pow2(shift) - 1; @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              mul_box(r_word, pow2_32(limb)) >= 0; @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              mul_box((pow2(shift) - 1) - r_word, pow2_32(limb)) >= 0; @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              (r_word + 1) * pow2_32(limb) <= pow2_32(limb) * pow2(shift); @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              0 <= sc_val_prefix(a, limb) + r_word * pow2_32(limb) < pow2(bit_idx); @/
    /@ assert pow2_32(limb + 1) == pow2(bit_idx) * pow2(32 - shift); @/
    /@ assert \let hi_val = sc_val_prefix(hi, 12 - (limb + 1));
              hi_val * pow2_32(limb + 1) == hi_val * (pow2(bit_idx) * pow2(32 - shift)); @/
    /@ assert \let hi_val = sc_val_prefix(hi, 12 - (limb + 1));
              hi_val * pow2_32(limb + 1) == (hi_val * pow2(32 - shift)) * pow2(bit_idx); @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              a.w[limb] * pow2_32(limb) == (shifted * pow2(shift)) * pow2_32(limb) + r_word * pow2_32(limb); @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              a.w[limb] * pow2_32(limb) == shifted * pow2(bit_idx) + r_word * pow2_32(limb); @/
    /@ assert \let hi_val = sc_val_prefix(hi, 12 - (limb + 1));
              (shifted + hi_val * pow2(32 - shift)) * pow2(bit_idx) ==
                shifted * pow2(bit_idx) + (hi_val * pow2(32 - shift)) * pow2(bit_idx); @/
    /@ assert \let hi_val = sc_val_prefix(hi, 12 - (limb + 1));
              \let r_word = a.w[limb] - shifted * pow2(shift);
              sc_val(a) ==
                (shifted + hi_val * pow2(32 - shift)) * pow2(bit_idx) +
                (sc_val_prefix(a, limb) + r_word * pow2_32(limb)); @/
    /@ assert \let hi_val = sc_val_prefix(hi, 12 - (limb + 1));
              mul_box(hi_val, pow2(32 - shift)) >= 0; @/
    /@ assert \let d = pow2(bit_idx); \let q1 = sc_val(a) / d; \let r_d = sc_val(a) % d;
              \let hi_val = sc_val_prefix(hi, 12 - (limb + 1));
              \let r_word = a.w[limb] - shifted * pow2(shift);
              \let q2 = shifted + hi_val * pow2(32 - shift);
              0 <= r_d < d && (q1 - q2) * d == (sc_val_prefix(a, limb) + r_word * pow2_32(limb)) - r_d; @/
    /@ assert \let d = pow2(bit_idx); \let q1 = sc_val(a) / d;
              \let hi_val = sc_val_prefix(hi, 12 - (limb + 1));
              \let q2 = shifted + hi_val * pow2(32 - shift);
              q1 >= q2 + 1 ==> mul_box(q1 - q2 - 1, d) >= 0; @/
    /@ assert \let d = pow2(bit_idx); \let q1 = sc_val(a) / d;
              \let hi_val = sc_val_prefix(hi, 12 - (limb + 1));
              \let q2 = shifted + hi_val * pow2(32 - shift);
              q1 <= q2 - 1 ==> mul_box(q2 - q1 - 1, d) >= 0; @/
    /@ assert sc_val(a) / pow2(bit_idx) == shifted + sc_val_prefix(hi, 12 - (limb + 1)) * pow2(32 - shift); @/
    /@ assert shifted == 2 * (shifted / 2) + (shifted % 2); @/
    /@ assert \let hi_val = sc_val_prefix(hi, 12 - (limb + 1));
              hi_val * pow2(32 - shift) == 2 * (hi_val * pow2(31 - shift)); @/
    /@ assert \let hi_val = sc_val_prefix(hi, 12 - (limb + 1));
              sc_val(a) / pow2(bit_idx) ==
                2 * ((shifted / 2) + hi_val * pow2(31 - shift)) + (shifted % 2); @/
    /@ assert (sc_val(a) / pow2(bit_idx)) % 2 == shifted % 2; @/
    /@ assert bit_at(sc_val(a), bit_idx) == (sc_val(a) / pow2(bit_idx)) % 2; @/
  */
  return shifted % 2U;
}

/* ---- Constants ---- */

bp384_sc_t bp384_sc_zero(void) {
  bp384_sc_t r = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  /*@ ghost lemma_sc_pow2_32_consts(); */
  /*@ assert sc_val_prefix(r, 1) == 0; */
  /*@ assert sc_val_prefix(r, 2) == 0; */
  /*@ assert sc_val_prefix(r, 3) == 0; */
  /*@ assert sc_val_prefix(r, 4) == 0; */
  /*@ assert sc_val_prefix(r, 5) == 0; */
  /*@ assert sc_val_prefix(r, 6) == 0; */
  /*@ assert sc_val_prefix(r, 7) == 0; */
  /*@ assert sc_val_prefix(r, 8) == 0; */
  /*@ assert sc_val_prefix(r, 9) == 0; */
  /*@ assert sc_val_prefix(r, 10) == 0; */
  /*@ assert sc_val_prefix(r, 11) == 0; */
  /*@ assert sc_val_prefix(r, 12) == 0; */
  return r;
}

bp384_sc_t bp384_sc_one(void) {
  bp384_sc_t r = { { 1U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  /*@ ghost lemma_sc_pow2_32_consts(); */
  /*@ assert sc_val_prefix(r, 1) == 1; */
  /*@ assert sc_val_prefix(r, 2) == 1; */
  /*@ assert sc_val_prefix(r, 3) == 1; */
  /*@ assert sc_val_prefix(r, 4) == 1; */
  /*@ assert sc_val_prefix(r, 5) == 1; */
  /*@ assert sc_val_prefix(r, 6) == 1; */
  /*@ assert sc_val_prefix(r, 7) == 1; */
  /*@ assert sc_val_prefix(r, 8) == 1; */
  /*@ assert sc_val_prefix(r, 9) == 1; */
  /*@ assert sc_val_prefix(r, 10) == 1; */
  /*@ assert sc_val_prefix(r, 11) == 1; */
  /*@ assert sc_val_prefix(r, 12) == 1; */
  return r;
}

/* ---- Predicates ---- */

uint32_t bp384_sc_is_canonical(bp384_sc_t a) {
  bp384_sc_t n = BP384_N_INIT;
  /*@ ghost bp384_sc_t d = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } }; */
  uint64_t borrow = 0ULL;

  /*@ ghost lemma_n_val(n); */
  /*@ ghost lemma_sc_pow2_32_consts(); */

  /*@
    loop invariant 0 <= i <= 12;
    loop invariant 0 <= borrow <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= sc_val_prefix(a, i);
    loop invariant 0 <= sc_val_prefix(d, i) < pow2_32(i);
    loop invariant sc_val_prefix(d, i) - borrow * pow2_32(i) == sc_val_prefix(a, i) - sc_val_prefix(n, i);
    loop assigns i, borrow, d;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_sc_t prev = d; */
    /*@ ghost uint64_t bor_old = borrow; */
    uint64_t sub = (uint64_t)n.w[i] + borrow;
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
        loop invariant sc_val_prefix(d, t) == sc_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert d.w[t] == prev.w[t]; @/
        /@ assert sc_val_prefix(d, t + 1) == sc_val_prefix(d, t) + d.w[t] * pow2_32(t); @/
        /@ assert sc_val_prefix(prev, t + 1) == sc_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
    */
    /*@ assert sc_val_prefix(d, i) == sc_val_prefix(prev, i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert sc_val_prefix(d, i + 1) == sc_val_prefix(d, i) + d.w[i] * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (d.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (d.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert sc_val_prefix(a, i + 1) == sc_val_prefix(a, i) + a.w[i] * pow2_32(i); */
    /*@ assert mul_box(a.w[i], pow2_32(i)) >= 0; */
    /*@ assert sc_val_prefix(n, i + 1) == sc_val_prefix(n, i) + n.w[i] * pow2_32(i); */
    /*@ assert sub == n.w[i] + bor_old; */
    /*@ assert d.w[i] + sub == a.w[i] + borrow * 4294967296; */
    /*@ assert (borrow * 4294967296) * pow2_32(i) == borrow * pow2_32(i + 1); */
    /*@ assert (d.w[i] + sub) * pow2_32(i) == a.w[i] * pow2_32(i) + borrow * pow2_32(i + 1); */
    /*@ assert (d.w[i] + sub) * pow2_32(i) == d.w[i] * pow2_32(i) + n.w[i] * pow2_32(i) + bor_old * pow2_32(i); */
  }
  /*@ assert borrow == 1 ==> 0 <= sc_val(a) < N384_MOD; */
  /*@ assert borrow == 0 ==> sc_val(a) >= N384_MOD; */
  return (uint32_t)borrow;
}

uint32_t bp384_sc_is_zero(bp384_sc_t a) {
  uint64_t acc = 0ULL;
  /*@
    loop invariant 0 <= i <= 12;
    loop invariant acc <= i * 4294967295;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= sc_val_prefix(a, i) < pow2_32(i);
    loop invariant acc == 0 <==> sc_val_prefix(a, i) == 0;
    loop assigns i, acc;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    acc += (uint64_t)a.w[i];
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert sc_val_prefix(a, i + 1) == sc_val_prefix(a, i) + a.w[i] * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (a.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (a.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
  }
  return (acc == 0ULL) ? 1U : 0U;
}

uint32_t bp384_sc_eq(bp384_sc_t a, bp384_sc_t b) {
  uint64_t diff = 0ULL;
  /*@
    loop invariant 0 <= i <= 12;
    loop invariant diff <= i * 4294967295;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= sc_val_prefix(a, i) < pow2_32(i);
    loop invariant 0 <= sc_val_prefix(b, i) < pow2_32(i);
    loop invariant diff == 0 <==> sc_val_prefix(a, i) == sc_val_prefix(b, i);
    loop assigns i, diff;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    uint64_t d = (a.w[i] >= b.w[i])
                     ? ((uint64_t)a.w[i] - (uint64_t)b.w[i])
                     : ((uint64_t)b.w[i] - (uint64_t)a.w[i]);
    diff += d;
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert sc_val_prefix(a, i + 1) == sc_val_prefix(a, i) + a.w[i] * pow2_32(i); */
    /*@ assert sc_val_prefix(b, i + 1) == sc_val_prefix(b, i) + b.w[i] * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (a.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (a.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert mul_box(4294967296 - (b.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (b.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert a.w[i] < b.w[i] ==> mul_box(b.w[i] - a.w[i] - 1, pow2_32(i)) >= 0; */
    /*@ assert a.w[i] < b.w[i] ==> sc_val_prefix(a, i + 1) < sc_val_prefix(b, i + 1); */
    /*@ assert b.w[i] < a.w[i] ==> mul_box(a.w[i] - b.w[i] - 1, pow2_32(i)) >= 0; */
    /*@ assert b.w[i] < a.w[i] ==> sc_val_prefix(b, i + 1) < sc_val_prefix(a, i + 1); */
  }
  return (diff == 0ULL) ? 1U : 0U;
}

/* ---- Modular addition and subtraction over F_n ---- */

bp384_sc_t bp384_sc_add(bp384_sc_t a, bp384_sc_t b) {
  bp384_sc_t n = BP384_N_INIT;
  bp384_sc_t s = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  bp384_sc_t d = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  uint64_t carry = 0ULL;

  /*@ ghost lemma_n_val(n); */
  /*@ ghost lemma_sc_pow2_32_consts(); */

  /*@
    loop invariant 0 <= i <= 12;
    loop invariant 0 <= carry <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= sc_val_prefix(s, i) < pow2_32(i);
    loop invariant sc_val_prefix(s, i) + carry * pow2_32(i) == sc_val_prefix(a, i) + sc_val_prefix(b, i);
    loop assigns i, carry, s;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_sc_t prev = s; */
    /*@ ghost uint64_t carry_old = carry; */
    uint64_t sum = (uint64_t)a.w[i] + (uint64_t)b.w[i] + carry;
    s.w[i] = (uint32_t)(sum % 4294967296ULL);
    carry = sum / 4294967296ULL;
    /*@ ghost
      int t = 0;
      /@
        loop invariant 0 <= t <= i;
        loop invariant sc_val_prefix(s, t) == sc_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert s.w[t] == prev.w[t]; @/
        /@ assert sc_val_prefix(s, t + 1) == sc_val_prefix(s, t) + s.w[t] * pow2_32(t); @/
        /@ assert sc_val_prefix(prev, t + 1) == sc_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
    */
    /*@ assert sc_val_prefix(s, i) == sc_val_prefix(prev, i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert sc_val_prefix(s, i + 1) == sc_val_prefix(s, i) + s.w[i] * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (s.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (s.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert sc_val_prefix(a, i + 1) == sc_val_prefix(a, i) + a.w[i] * pow2_32(i); */
    /*@ assert sc_val_prefix(b, i + 1) == sc_val_prefix(b, i) + b.w[i] * pow2_32(i); */
    /*@ assert sum == a.w[i] + b.w[i] + carry_old; */
    /*@ assert sum == s.w[i] + carry * 4294967296; */
    /*@ assert (carry * 4294967296) * pow2_32(i) == carry * pow2_32(i + 1); */
    /*@ assert sum * pow2_32(i) == s.w[i] * pow2_32(i) + carry * pow2_32(i + 1); */
    /*@ assert sum * pow2_32(i) == a.w[i] * pow2_32(i) + b.w[i] * pow2_32(i) + carry_old * pow2_32(i); */
  }

  uint64_t borrow = 0ULL;
  /*@
    loop invariant 0 <= i <= 12;
    loop invariant 0 <= borrow <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= sc_val_prefix(d, i) < pow2_32(i);
    loop invariant sc_val_prefix(d, i) - borrow * pow2_32(i) == sc_val_prefix(s, i) - sc_val_prefix(n, i);
    loop assigns i, borrow, d;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_sc_t prev = d; */
    /*@ ghost uint64_t bor_old = borrow; */
    uint64_t sub = (uint64_t)n.w[i] + borrow;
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
        loop invariant sc_val_prefix(d, t) == sc_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert d.w[t] == prev.w[t]; @/
        /@ assert sc_val_prefix(d, t + 1) == sc_val_prefix(d, t) + d.w[t] * pow2_32(t); @/
        /@ assert sc_val_prefix(prev, t + 1) == sc_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
    */
    /*@ assert sc_val_prefix(d, i) == sc_val_prefix(prev, i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert sc_val_prefix(d, i + 1) == sc_val_prefix(d, i) + d.w[i] * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (d.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (d.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert sc_val_prefix(s, i + 1) == sc_val_prefix(s, i) + s.w[i] * pow2_32(i); */
    /*@ assert sc_val_prefix(n, i + 1) == sc_val_prefix(n, i) + n.w[i] * pow2_32(i); */
    /*@ assert sub == n.w[i] + bor_old; */
    /*@ assert d.w[i] + sub == s.w[i] + borrow * 4294967296; */
    /*@ assert (borrow * 4294967296) * pow2_32(i) == borrow * pow2_32(i + 1); */
    /*@ assert (d.w[i] + sub) * pow2_32(i) == s.w[i] * pow2_32(i) + borrow * pow2_32(i + 1); */
    /*@ assert (d.w[i] + sub) * pow2_32(i) == d.w[i] * pow2_32(i) + n.w[i] * pow2_32(i) + bor_old * pow2_32(i); */
  }

  /*@ assert sc_val(d) + (carry - borrow) * BP384_R_VAL == sc_val(a) + sc_val(b) - N384_MOD; */
  uint32_t use_sub = (carry >= borrow) ? 1U : 0U;
  /*@ assert use_sub == 1 ==> carry == borrow && sc_val(d) == sc_val(a) + sc_val(b) - N384_MOD; */
  /*@ assert use_sub == 0 ==> carry == 0 && sc_val(s) == sc_val(a) + sc_val(b) && sc_val(s) < N384_MOD; */
  return sc_select_raw(s, d, use_sub);
}

bp384_sc_t bp384_sc_sub(bp384_sc_t a, bp384_sc_t b) {
  bp384_sc_t n = BP384_N_INIT;
  bp384_sc_t d = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  bp384_sc_t dn = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  uint64_t borrow = 0ULL;

  /*@ ghost lemma_n_val(n); */
  /*@ ghost lemma_sc_pow2_32_consts(); */

  /*@
    loop invariant 0 <= i <= 12;
    loop invariant 0 <= borrow <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= sc_val_prefix(d, i) < pow2_32(i);
    loop invariant sc_val_prefix(d, i) - borrow * pow2_32(i) == sc_val_prefix(a, i) - sc_val_prefix(b, i);
    loop assigns i, borrow, d;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_sc_t prev = d; */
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
        loop invariant sc_val_prefix(d, t) == sc_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert d.w[t] == prev.w[t]; @/
        /@ assert sc_val_prefix(d, t + 1) == sc_val_prefix(d, t) + d.w[t] * pow2_32(t); @/
        /@ assert sc_val_prefix(prev, t + 1) == sc_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
    */
    /*@ assert sc_val_prefix(d, i) == sc_val_prefix(prev, i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert sc_val_prefix(d, i + 1) == sc_val_prefix(d, i) + d.w[i] * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (d.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (d.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert sc_val_prefix(a, i + 1) == sc_val_prefix(a, i) + a.w[i] * pow2_32(i); */
    /*@ assert sc_val_prefix(b, i + 1) == sc_val_prefix(b, i) + b.w[i] * pow2_32(i); */
    /*@ assert sub == b.w[i] + bor_old; */
    /*@ assert d.w[i] + sub == a.w[i] + borrow * 4294967296; */
    /*@ assert (borrow * 4294967296) * pow2_32(i) == borrow * pow2_32(i + 1); */
    /*@ assert (d.w[i] + sub) * pow2_32(i) == a.w[i] * pow2_32(i) + borrow * pow2_32(i + 1); */
    /*@ assert (d.w[i] + sub) * pow2_32(i) == d.w[i] * pow2_32(i) + b.w[i] * pow2_32(i) + bor_old * pow2_32(i); */
  }

  uint64_t carry = 0ULL;
  /*@
    loop invariant 0 <= i <= 12;
    loop invariant 0 <= carry <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= sc_val_prefix(dn, i) < pow2_32(i);
    loop invariant sc_val_prefix(dn, i) + carry * pow2_32(i) == sc_val_prefix(d, i) + sc_val_prefix(n, i);
    loop assigns i, carry, dn;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_sc_t prev = dn; */
    /*@ ghost uint64_t carry_old = carry; */
    uint64_t sum = (uint64_t)d.w[i] + (uint64_t)n.w[i] + carry;
    dn.w[i] = (uint32_t)(sum % 4294967296ULL);
    carry = sum / 4294967296ULL;
    /*@ ghost
      int t = 0;
      /@
        loop invariant 0 <= t <= i;
        loop invariant sc_val_prefix(dn, t) == sc_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert dn.w[t] == prev.w[t]; @/
        /@ assert sc_val_prefix(dn, t + 1) == sc_val_prefix(dn, t) + dn.w[t] * pow2_32(t); @/
        /@ assert sc_val_prefix(prev, t + 1) == sc_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
    */
    /*@ assert sc_val_prefix(dn, i) == sc_val_prefix(prev, i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert sc_val_prefix(dn, i + 1) == sc_val_prefix(dn, i) + dn.w[i] * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (dn.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (dn.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert sc_val_prefix(d, i + 1) == sc_val_prefix(d, i) + d.w[i] * pow2_32(i); */
    /*@ assert sc_val_prefix(n, i + 1) == sc_val_prefix(n, i) + n.w[i] * pow2_32(i); */
    /*@ assert sum == d.w[i] + n.w[i] + carry_old; */
    /*@ assert sum == dn.w[i] + carry * 4294967296; */
    /*@ assert (carry * 4294967296) * pow2_32(i) == carry * pow2_32(i + 1); */
    /*@ assert sum * pow2_32(i) == dn.w[i] * pow2_32(i) + carry * pow2_32(i + 1); */
    /*@ assert sum * pow2_32(i) == d.w[i] * pow2_32(i) + n.w[i] * pow2_32(i) + carry_old * pow2_32(i); */
  }

  /*@ assert borrow == 0 ==> sc_val(d) == sc_val(a) - sc_val(b) && 0 <= sc_val(d) < N384_MOD; */
  /*@ assert borrow == 1 ==> carry == 1 && sc_val(dn) == sc_val(a) - sc_val(b) + N384_MOD && 0 <= sc_val(dn) < N384_MOD; */
  return sc_select_raw(d, dn, (uint32_t)borrow);
}

/* ---- Uniform CIOS Montgomery multiplication over F_n ---- */

/*@
  requires n0 == 0xe9046565U;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures ((integer)\result * (integer)n0 + (integer)t0) % 4294967296 == 0;
*/
static uint32_t sc_mont_q(uint32_t t0, uint32_t n0) {
  (void)n0;
  uint64_t q_prod = (uint64_t)t0 * (uint64_t)BP384_N_M0INV;
  uint32_t q = (uint32_t)(q_prod % 4294967296ULL);
  /*@ assert (integer)n0 * (integer)BP384_N_M0INV + 1 == 1415774024 * 4294967296; */
  /*@ assert q == q_prod % 4294967296; */
  /*@ assert \let q_div = q_prod / 4294967296;
             q == (integer)t0 * (integer)BP384_N_M0INV - q_div * 4294967296; */
  /*@ assert \let q_div = q_prod / 4294967296;
             (integer)q * (integer)n0 + (integer)t0 ==
               ((integer)t0 * 1415774024 - q_div * (integer)n0) * 4294967296; */
  return q;
}

bp384_sc_t bp384_sc_mont_mul(bp384_sc_t a, bp384_sc_t b) {
  bp384_sc_t n = BP384_N_INIT;
  bp384_u416_t t = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  /*@ ghost lemma_n_val(n); */
  /*@ ghost lemma_sc_pow2_32_consts(); */
  /*@ ghost bp384_sc_t q_acc = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } }; */
  /*@ assert 0 <= sc_val(b) < N384_MOD; */

  /*@
    loop invariant 0 <= i <= 12;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= sc_val_prefix(a, i) < pow2_32(i);
    loop invariant 0 <= sc_val_prefix(q_acc, i) < pow2_32(i);
    loop invariant 0 <= t.w[12] <= 1;
    loop invariant 0 <= u416_val(t) < 2 * N384_MOD;
    loop invariant u416_val(t) * pow2_32(i) == sc_val_prefix(a, i) * sc_val(b) + sc_val_prefix(q_acc, i) * N384_MOD;
    loop assigns i, t, q_acc;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_u416_t t_start = t; */
    bp384_sc_u448_t p1 = sc_cios_pass1(t, a.w[i], b);
    uint32_t t0 = p1.t.w[0];
    uint32_t q = sc_mont_q(t0, n.w[0]);
    t = sc_cios_pass2(p1.t, p1.top, q, n);
    /*@ assert 4294967296 * u416_val(t) ==
               u416_val(t_start) + a.w[i] * sc_val(b) + q * N384_MOD; */
    /*@ ghost
      bp384_sc_t prev_q = q_acc;
      q_acc.w[i] = q;
      int uq = 0;
      /@
        loop invariant 0 <= uq <= i;
        loop invariant sc_val_prefix(q_acc, uq) == sc_val_prefix(prev_q, uq);
        loop assigns uq;
        loop variant i - uq;
      @/
      while (uq < i) {
        /@ assert q_acc.w[uq] == prev_q.w[uq]; @/
        /@ assert sc_val_prefix(q_acc, uq + 1) == sc_val_prefix(q_acc, uq) + q_acc.w[uq] * pow2_32(uq); @/
        /@ assert sc_val_prefix(prev_q, uq + 1) == sc_val_prefix(prev_q, uq) + prev_q.w[uq] * pow2_32(uq); @/
        uq++;
      }
    */
    /*@ assert sc_val_prefix(q_acc, i) == sc_val_prefix(prev_q, i); */
    /*@ assert sc_val_prefix(a, i + 1) == sc_val_prefix(a, i) + a.w[i] * pow2_32(i); */
    /*@ assert sc_val_prefix(q_acc, i + 1) == sc_val_prefix(q_acc, i) + q * pow2_32(i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (a.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (a.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert mul_box(4294967296 - (q + 1), pow2_32(i)) >= 0; */
    /*@ assert (q + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert 0 <= sc_val_prefix(a, i + 1) <= pow2_32(i + 1) - 1; */
    /*@ assert 0 <= sc_val_prefix(q_acc, i + 1) <= pow2_32(i + 1) - 1; */
    /*@ assert u416_val(t) * pow2_32(i + 1) == (4294967296 * u416_val(t)) * pow2_32(i); */
    /*@ assert cong_box(4294967296 * u416_val(t), u416_val(t_start) + a.w[i] * sc_val(b) + q * N384_MOD, pow2_32(i)) == 0; */
    /*@ assert (u416_val(t_start) + a.w[i] * sc_val(b) + q * N384_MOD) * pow2_32(i) ==
               u416_val(t_start) * pow2_32(i) + (a.w[i] * pow2_32(i)) * sc_val(b) + (q * pow2_32(i)) * N384_MOD; */
    /*@ assert sc_val_prefix(a, i + 1) * sc_val(b) ==
               sc_val_prefix(a, i) * sc_val(b) + (a.w[i] * pow2_32(i)) * sc_val(b); */
    /*@ assert sc_val_prefix(q_acc, i + 1) * N384_MOD ==
               sc_val_prefix(q_acc, i) * N384_MOD + (q * pow2_32(i)) * N384_MOD; */
    /*@ assert u416_val(t) * pow2_32(i + 1) ==
               sc_val_prefix(a, i + 1) * sc_val(b) + sc_val_prefix(q_acc, i + 1) * N384_MOD; */
    /*@ assert mul_box((pow2_32(i + 1) - 1) - sc_val_prefix(a, i + 1), sc_val(b)) >= 0; */
    /*@ assert mul_box(pow2_32(i + 1) - 1, (N384_MOD - 1) - sc_val(b)) >= 0; */
    /*@ assert sc_val_prefix(a, i + 1) * sc_val(b) <= (pow2_32(i + 1) - 1) * (N384_MOD - 1); */
    /*@ assert mul_box((pow2_32(i + 1) - 1) - sc_val_prefix(q_acc, i + 1), N384_MOD) >= 0; */
    /*@ assert sc_val_prefix(q_acc, i + 1) * N384_MOD <= (pow2_32(i + 1) - 1) * N384_MOD; */
    /*@ assert (pow2_32(i + 1) - 1) * (N384_MOD - 1) + (pow2_32(i + 1) - 1) * N384_MOD < (2 * N384_MOD) * pow2_32(i + 1); */
    /*@ assert u416_val(t) * pow2_32(i + 1) < (2 * N384_MOD) * pow2_32(i + 1); */
    /*@ assert u416_val(t) >= 2 * N384_MOD ==> mul_box(u416_val(t) - 2 * N384_MOD, pow2_32(i + 1)) >= 0; */
    /*@ assert u416_val(t) < 2 * N384_MOD; */
    /*@ assert u416_val(t) == u416_val_prefix(t, 12) + t.w[12] * BP384_R_VAL; */
    /*@ assert t.w[12] <= 1; */
  }

  bp384_sc_t low_sc = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  bp384_sc_t sub_sc = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  uint64_t borrow = 0ULL;
  /*@
    loop invariant 0 <= j <= 12;
    loop invariant 0 <= borrow <= 1;
    loop invariant pow2_32(j) >= 1;
    loop invariant 0 <= sc_val_prefix(low_sc, j) < pow2_32(j);
    loop invariant 0 <= sc_val_prefix(sub_sc, j) < pow2_32(j);
    loop invariant sc_val_prefix(low_sc, j) == u416_val_prefix(t, j);
    loop invariant sc_val_prefix(sub_sc, j) - borrow * pow2_32(j) ==
                   sc_val_prefix(low_sc, j) - sc_val_prefix(n, j);
    loop assigns j, borrow, low_sc, sub_sc;
    loop variant 12 - j;
  */
  for (int j = 0; j < 12; j++) {
    /*@ ghost bp384_sc_t prev_low = low_sc; */
    /*@ ghost bp384_sc_t prev_sub = sub_sc; */
    /*@ ghost uint64_t bor_old = borrow; */
    low_sc.w[j] = t.w[j];
    uint64_t sub = (uint64_t)n.w[j] + borrow;
    if ((uint64_t)t.w[j] >= sub) {
      sub_sc.w[j] = (uint32_t)((uint64_t)t.w[j] - sub);
      borrow = 0ULL;
    } else {
      sub_sc.w[j] = (uint32_t)(4294967296ULL + (uint64_t)t.w[j] - sub);
      borrow = 1ULL;
    }
    /*@ ghost
      int u = 0;
      /@
        loop invariant 0 <= u <= j;
        loop invariant sc_val_prefix(low_sc, u) == sc_val_prefix(prev_low, u);
        loop invariant sc_val_prefix(sub_sc, u) == sc_val_prefix(prev_sub, u);
        loop assigns u;
        loop variant j - u;
      @/
      while (u < j) {
        /@ assert low_sc.w[u] == prev_low.w[u]; @/
        /@ assert sub_sc.w[u] == prev_sub.w[u]; @/
        /@ assert sc_val_prefix(low_sc, u + 1) == sc_val_prefix(low_sc, u) + low_sc.w[u] * pow2_32(u); @/
        /@ assert sc_val_prefix(prev_low, u + 1) == sc_val_prefix(prev_low, u) + prev_low.w[u] * pow2_32(u); @/
        /@ assert sc_val_prefix(sub_sc, u + 1) == sc_val_prefix(sub_sc, u) + sub_sc.w[u] * pow2_32(u); @/
        /@ assert sc_val_prefix(prev_sub, u + 1) == sc_val_prefix(prev_sub, u) + prev_sub.w[u] * pow2_32(u); @/
        u++;
      }
    */
    /*@ assert sc_val_prefix(low_sc, j) == sc_val_prefix(prev_low, j); */
    /*@ assert sc_val_prefix(sub_sc, j) == sc_val_prefix(prev_sub, j); */
    /*@ assert pow2_32(j + 1) == 4294967296 * pow2_32(j); */
    /*@ assert sc_val_prefix(low_sc, j + 1) == sc_val_prefix(low_sc, j) + low_sc.w[j] * pow2_32(j); */
    /*@ assert mul_box(4294967296 - (low_sc.w[j] + 1), pow2_32(j)) >= 0; */
    /*@ assert (low_sc.w[j] + 1) * pow2_32(j) <= pow2_32(j + 1); */
    /*@ assert u416_val_prefix(t, j + 1) == u416_val_prefix(t, j) + t.w[j] * pow2_32(j); */
    /*@ assert sc_val_prefix(sub_sc, j + 1) == sc_val_prefix(sub_sc, j) + sub_sc.w[j] * pow2_32(j); */
    /*@ assert mul_box(4294967296 - (sub_sc.w[j] + 1), pow2_32(j)) >= 0; */
    /*@ assert (sub_sc.w[j] + 1) * pow2_32(j) <= pow2_32(j + 1); */
    /*@ assert sc_val_prefix(n, j + 1) == sc_val_prefix(n, j) + n.w[j] * pow2_32(j); */
    /*@ assert sub == n.w[j] + bor_old; */
    /*@ assert sub_sc.w[j] + sub == low_sc.w[j] + borrow * 4294967296; */
    /*@ assert (borrow * 4294967296) * pow2_32(j) == borrow * pow2_32(j + 1); */
    /*@ assert (sub_sc.w[j] + sub) * pow2_32(j) == low_sc.w[j] * pow2_32(j) + borrow * pow2_32(j + 1); */
    /*@ assert (sub_sc.w[j] + sub) * pow2_32(j) == sub_sc.w[j] * pow2_32(j) + n.w[j] * pow2_32(j) + bor_old * pow2_32(j); */
  }

  /*@ assert u416_val(t) == sc_val(low_sc) + t.w[12] * BP384_R_VAL; */
  /*@ assert sc_val(sub_sc) + (t.w[12] - borrow) * BP384_R_VAL == u416_val(t) - N384_MOD; */
  uint32_t use_sub = ((uint64_t)t.w[12] >= borrow) ? 1U : 0U;
  /*@ assert use_sub == 1 ==> t.w[12] == borrow && sc_val(sub_sc) == u416_val(t) - N384_MOD && 0 <= sc_val(sub_sc) < N384_MOD; */
  /*@ assert use_sub == 0 ==> t.w[12] == 0 && sc_val(low_sc) == u416_val(t) && 0 <= sc_val(low_sc) < N384_MOD; */
  bp384_sc_t res = sc_select_raw(low_sc, sub_sc, use_sub);

  /*@ assert BP384_R_VAL * BP384_N_RINV_VAL == 1 + BP384_N_K_RINV * N384_MOD; */
  /*@ assert \let q_tot = (use_sub == 1) ? (sc_val(q_acc) - BP384_R_VAL) : sc_val(q_acc);
             sc_val(res) * BP384_R_VAL == sc_val(a) * sc_val(b) + q_tot * N384_MOD; */
  /*@ assert \let q_tot = (use_sub == 1) ? (sc_val(q_acc) - BP384_R_VAL) : sc_val(q_acc);
             \let k_wit = sc_val(res) * BP384_N_K_RINV - q_tot * BP384_N_RINV_VAL;
             sc_val(a) * sc_val(b) * BP384_N_RINV_VAL == sc_val(res) + k_wit * N384_MOD; */
  /*@ assert \let q_tot = (use_sub == 1) ? (sc_val(q_acc) - BP384_R_VAL) : sc_val(q_acc);
             \let k_wit = sc_val(res) * BP384_N_K_RINV - q_tot * BP384_N_RINV_VAL;
             \let prod = sc_val(a) * sc_val(b) * BP384_N_RINV_VAL;
             (prod / N384_MOD - k_wit) * N384_MOD == sc_val(res) - (prod % N384_MOD); */
  /*@ assert \let q_tot = (use_sub == 1) ? (sc_val(q_acc) - BP384_R_VAL) : sc_val(q_acc);
             \let k_wit = sc_val(res) * BP384_N_K_RINV - q_tot * BP384_N_RINV_VAL;
             \let prod = sc_val(a) * sc_val(b) * BP384_N_RINV_VAL;
             prod / N384_MOD == k_wit; */
  /*@ assert (sc_val(a) * sc_val(b) * BP384_N_RINV_VAL) % N384_MOD == sc_val(res); */
  return res;
}

bp384_sc_t bp384_sc_mul(bp384_sc_t a, bp384_sc_t b) {
  bp384_sc_t r2 = BP384_N_R2_MOD_INIT;
  /*@ ghost lemma_n_r2_val(r2); */
  bp384_sc_t t = bp384_sc_mont_mul(a, b);
  bp384_sc_t res = bp384_sc_mont_mul(t, r2);
  /*@
    assert \let ab = sc_val(a) * sc_val(b);
           \let q1 = (ab * BP384_N_RINV_VAL) / N384_MOD;
           \let q2 = (sc_val(t) * BP384_N_R2_VAL * BP384_N_RINV_VAL) / N384_MOD;
           \let k_rinv2 = 2 * BP384_N_K_RINV + BP384_N_K_RINV * BP384_N_K_RINV * N384_MOD;
           \let k_tot = q2 + q1 * BP384_N_R2_VAL * BP384_N_RINV_VAL
                        + ab * BP384_N_RINV_VAL * BP384_N_RINV_VAL * BP384_N_K_R2
                        - ab * k_rinv2;
           \let qq = ab / N384_MOD;
           \let rr = ab % N384_MOD;
           sc_val(t) == ab * BP384_N_RINV_VAL - q1 * N384_MOD &&
           sc_val(res) == sc_val(t) * BP384_N_R2_VAL * BP384_N_RINV_VAL - q2 * N384_MOD &&
           BP384_R_VAL * BP384_R_VAL == BP384_N_R2_VAL + BP384_N_K_R2 * N384_MOD &&
           BP384_R_VAL * BP384_N_RINV_VAL == 1 + BP384_N_K_RINV * N384_MOD &&
           (BP384_R_VAL * BP384_N_RINV_VAL) * (BP384_R_VAL * BP384_N_RINV_VAL) == 1 + k_rinv2 * N384_MOD &&
           ab == sc_val(res) + k_tot * N384_MOD &&
           (qq - k_tot) * N384_MOD == sc_val(res) - rr &&
           qq == k_tot &&
           rr == sc_val(res);
  */
  return res;
}

bp384_sc_t bp384_sc_sqr(bp384_sc_t a) {
  return bp384_sc_mul(a, a);
}

/* ---- Binary square-and-multiply Fermat inversion over F_n (matches FN_Pow_bits) ---- */

bp384_sc_t bp384_sc_inv(bp384_sc_t a) {
  bp384_sc_t nm2 = BP384_NM2_INIT;
  bp384_sc_t acc = bp384_sc_one();
  /*@ ghost
    lemma_sc_pow2_32_consts();
    lemma_sc_pow2_384();
    /@ assert pow2(384) == BP384_R_VAL; @/
    /@ assert sc_val_prefix(nm2, 1) == nm2.w[0]; @/
    /@ assert sc_val_prefix(nm2, 2) == sc_val_prefix(nm2, 1) + nm2.w[1] * pow2_32(1); @/
    /@ assert sc_val_prefix(nm2, 3) == sc_val_prefix(nm2, 2) + nm2.w[2] * pow2_32(2); @/
    /@ assert sc_val_prefix(nm2, 4) == sc_val_prefix(nm2, 3) + nm2.w[3] * pow2_32(3); @/
    /@ assert sc_val_prefix(nm2, 5) == sc_val_prefix(nm2, 4) + nm2.w[4] * pow2_32(4); @/
    /@ assert sc_val_prefix(nm2, 6) == sc_val_prefix(nm2, 5) + nm2.w[5] * pow2_32(5); @/
    /@ assert sc_val_prefix(nm2, 7) == sc_val_prefix(nm2, 6) + nm2.w[6] * pow2_32(6); @/
    /@ assert sc_val_prefix(nm2, 8) == sc_val_prefix(nm2, 7) + nm2.w[7] * pow2_32(7); @/
    /@ assert sc_val_prefix(nm2, 9) == sc_val_prefix(nm2, 8) + nm2.w[8] * pow2_32(8); @/
    /@ assert sc_val_prefix(nm2, 10) == sc_val_prefix(nm2, 9) + nm2.w[9] * pow2_32(9); @/
    /@ assert sc_val_prefix(nm2, 11) == sc_val_prefix(nm2, 10) + nm2.w[10] * pow2_32(10); @/
    /@ assert sc_val_prefix(nm2, 12) == sc_val_prefix(nm2, 11) + nm2.w[11] * pow2_32(11); @/
    /@ assert sc_val(nm2) == N384_MOD - 2; @/
  */

  /*@
    loop invariant 0 <= k <= 384;
    loop invariant pow2(384 - k) >= 1;
    loop invariant sc_valid(acc);
    loop invariant sc_val(acc) == FN_Pow_bits(sc_val(a), (N384_MOD - 2) / pow2(384 - k), k);
    loop assigns k, acc;
    loop variant 384 - k;
  */
  for (int k = 0; k < 384; k++) {
    uint32_t bit = sc_get_bit(nm2, (uint32_t)(383 - k));
    bp384_sc_t sq = bp384_sc_sqr(acc);
    bp384_sc_t mul = bp384_sc_mul(sq, a);
    acc = sc_select_raw(sq, mul, bit);
    /*@ ghost
      int tp = 0;
      /@
        loop invariant 0 <= tp <= 383 - k;
        loop invariant pow2(tp) >= 1;
        loop assigns tp;
        loop variant (383 - k) - tp;
      @/
      while (tp < 383 - k) {
        /@ assert pow2(tp + 1) == 2 * pow2(tp); @/
        tp++;
      }
      /@ assert pow2(384 - k) == 2 * pow2(383 - k); @/
      /@ assert bit == ((N384_MOD - 2) / pow2(383 - k)) % 2; @/
      /@ assert \let p2_next = pow2(383 - k);
                \let e_cur = (N384_MOD - 2) / pow2(384 - k);
                0 <= (N384_MOD - 2) - e_cur * (2 * p2_next) < 2 * p2_next; @/
      /@ assert \let p2_next = pow2(383 - k);
                \let e_cur = (N384_MOD - 2) / pow2(384 - k);
                \let rem_prev = (N384_MOD - 2) - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                0 <= rem_prev - b_val * p2_next < p2_next; @/
      /@ assert \let p2_next = pow2(383 - k);
                \let e_cur = (N384_MOD - 2) / pow2(384 - k);
                \let rem_prev = (N384_MOD - 2) - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                (N384_MOD - 2) == (2 * e_cur + b_val) * p2_next + (rem_prev - b_val * p2_next); @/
      /@ assert \let p2_next = pow2(383 - k);
                \let e_cur = (N384_MOD - 2) / pow2(384 - k);
                \let rem_prev = (N384_MOD - 2) - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                \let q1 = (N384_MOD - 2) / p2_next;
                \let r_d = (N384_MOD - 2) % p2_next;
                \let q2 = 2 * e_cur + b_val;
                0 <= r_d < p2_next && (q1 - q2) * p2_next == (rem_prev - b_val * p2_next) - r_d; @/
      /@ assert \let p2_next = pow2(383 - k);
                \let e_cur = (N384_MOD - 2) / pow2(384 - k);
                \let rem_prev = (N384_MOD - 2) - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                \let q1 = (N384_MOD - 2) / p2_next;
                \let q2 = 2 * e_cur + b_val;
                q1 >= q2 + 1 ==> mul_box(q1 - q2 - 1, p2_next) >= 0; @/
      /@ assert \let p2_next = pow2(383 - k);
                \let e_cur = (N384_MOD - 2) / pow2(384 - k);
                \let rem_prev = (N384_MOD - 2) - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                \let q1 = (N384_MOD - 2) / p2_next;
                \let q2 = 2 * e_cur + b_val;
                q1 <= q2 - 1 ==> mul_box(q2 - q1 - 1, p2_next) >= 0; @/
      /@ assert \let p2_next = pow2(383 - k);
                \let e_cur = (N384_MOD - 2) / pow2(384 - k);
                \let rem_prev = (N384_MOD - 2) - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                (N384_MOD - 2) / p2_next == 2 * e_cur + b_val; @/
      /@ assert ((N384_MOD - 2) / pow2(383 - k)) / 2 == (N384_MOD - 2) / pow2(384 - k); @/
      /@ assert ((N384_MOD - 2) / pow2(383 - k)) % 2 == bit; @/
      /@
        assert \let e_next = (N384_MOD - 2) / pow2(383 - k);
               FN_Pow_bits(sc_val(a), e_next, k + 1) ==
                 ((e_next % 2 == 1)
                    ? FN_Mul(FN_Sqr(FN_Pow_bits(sc_val(a), e_next / 2, k)), sc_val(a))
                    : FN_Sqr(FN_Pow_bits(sc_val(a), e_next / 2, k)));
      @/
    */
  }
  return acc;
}

/* ---- Conversions & Big-endian 48-byte serialization ---- */

bp384_sc_t bp384_sc_from_bytes_raw(bp384_bytes48_t in) {
  bp384_sc_t s = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  /*@ ghost lemma_sc_pow2_32_consts(); */

  /*@
    loop invariant 0 <= i <= 12;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= sc_val_prefix(s, i) < pow2_32(i);
    loop invariant bytes48_val(in) == bytes48_val_prefix(in, 48 - 4 * i) * pow2_32(i) + sc_val_prefix(s, i);
    loop assigns i, s;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_sc_t prev = s; */
    int base = 44 - 4 * i;
    uint32_t w = (uint32_t)in.b[base] * 16777216U +
                 (uint32_t)in.b[base + 1] * 65536U +
                 (uint32_t)in.b[base + 2] * 256U +
                 (uint32_t)in.b[base + 3];
    s.w[i] = w;
    /*@ assert bytes48_val_prefix(in, base + 4) == bytes48_val_prefix(in, base) * 4294967296 + w; */
    /*@ ghost
      int t = 0;
      /@
        loop invariant 0 <= t <= i;
        loop invariant sc_val_prefix(s, t) == sc_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert s.w[t] == prev.w[t]; @/
        /@ assert sc_val_prefix(s, t + 1) == sc_val_prefix(s, t) + s.w[t] * pow2_32(t); @/
        /@ assert sc_val_prefix(prev, t + 1) == sc_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
    */
    /*@ assert sc_val_prefix(s, i) == sc_val_prefix(prev, i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert sc_val_prefix(s, i + 1) == sc_val_prefix(s, i) + s.w[i] * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (s.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (s.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert bytes48_val_prefix(in, base + 4) * pow2_32(i) ==
               bytes48_val_prefix(in, base) * pow2_32(i + 1) + w * pow2_32(i); */
  }
  /*@ assert sc_val(s) == bytes48_val(in); */
  return s;
}

bp384_sc_t bp384_sc_from_bytes_mod_n(bp384_bytes48_t in) {
  bp384_sc_t n = BP384_N_INIT;
  bp384_sc_t s = bp384_sc_from_bytes_raw(in);
  bp384_sc_t d = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };

  /*@ ghost lemma_n_val(n); */
  /*@ ghost lemma_sc_pow2_32_consts(); */

  uint64_t borrow = 0ULL;
  /*@
    loop invariant 0 <= i <= 12;
    loop invariant 0 <= borrow <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= sc_val_prefix(d, i) < pow2_32(i);
    loop invariant sc_val_prefix(d, i) - borrow * pow2_32(i) == sc_val_prefix(s, i) - sc_val_prefix(n, i);
    loop assigns i, borrow, d;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_sc_t prev = d; */
    /*@ ghost uint64_t bor_old = borrow; */
    uint64_t sub = (uint64_t)n.w[i] + borrow;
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
        loop invariant sc_val_prefix(d, t) == sc_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert d.w[t] == prev.w[t]; @/
        /@ assert sc_val_prefix(d, t + 1) == sc_val_prefix(d, t) + d.w[t] * pow2_32(t); @/
        /@ assert sc_val_prefix(prev, t + 1) == sc_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
    */
    /*@ assert sc_val_prefix(d, i) == sc_val_prefix(prev, i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert sc_val_prefix(d, i + 1) == sc_val_prefix(d, i) + d.w[i] * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (d.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (d.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert sc_val_prefix(s, i + 1) == sc_val_prefix(s, i) + s.w[i] * pow2_32(i); */
    /*@ assert sc_val_prefix(n, i + 1) == sc_val_prefix(n, i) + n.w[i] * pow2_32(i); */
    /*@ assert sub == n.w[i] + bor_old; */
    /*@ assert d.w[i] + sub == s.w[i] + borrow * 4294967296; */
    /*@ assert (borrow * 4294967296) * pow2_32(i) == borrow * pow2_32(i + 1); */
    /*@ assert (d.w[i] + sub) * pow2_32(i) == s.w[i] * pow2_32(i) + borrow * pow2_32(i + 1); */
    /*@ assert (d.w[i] + sub) * pow2_32(i) == d.w[i] * pow2_32(i) + n.w[i] * pow2_32(i) + bor_old * pow2_32(i); */
  }

  uint32_t use_sub = (borrow == 0ULL) ? 1U : 0U;
  /*@ assert use_sub == 1 ==> sc_val(d) == sc_val(s) - N384_MOD && 0 <= sc_val(d) < N384_MOD; */
  /*@ assert use_sub == 0 ==> 0 <= sc_val(s) < N384_MOD; */
  return sc_select_raw(s, d, use_sub);
}

bp384_sc_t bp384_sc_from_fe_mod_n(bp384_fe_t a) {
  bp384_sc_t n = BP384_N_INIT;
  bp384_sc_t s = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  bp384_sc_t d = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };

  /*@ ghost lemma_n_val(n); */
  /*@ ghost lemma_sc_pow2_32_consts(); */

  /*@
    loop invariant 0 <= i <= 12;
    loop invariant pow2_32(i) >= 1;
    loop invariant sc_val_prefix(s, i) == fe_val_prefix(a, i);
    loop assigns i, s;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_sc_t prev = s; */
    s.w[i] = a.w[i];
    /*@ ghost
      int t = 0;
      /@
        loop invariant 0 <= t <= i;
        loop invariant sc_val_prefix(s, t) == sc_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert s.w[t] == prev.w[t]; @/
        /@ assert sc_val_prefix(s, t + 1) == sc_val_prefix(s, t) + s.w[t] * pow2_32(t); @/
        /@ assert sc_val_prefix(prev, t + 1) == sc_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
    */
    /*@ assert sc_val_prefix(s, i) == sc_val_prefix(prev, i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert sc_val_prefix(s, i + 1) == sc_val_prefix(s, i) + s.w[i] * pow2_32(i); */
    /*@ assert fe_val_prefix(a, i + 1) == fe_val_prefix(a, i) + a.w[i] * pow2_32(i); */
  }
  /*@ assert sc_val(s) == fe_val(a); */

  uint64_t borrow = 0ULL;
  /*@
    loop invariant 0 <= i <= 12;
    loop invariant 0 <= borrow <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= sc_val_prefix(d, i) < pow2_32(i);
    loop invariant sc_val_prefix(d, i) - borrow * pow2_32(i) == sc_val_prefix(s, i) - sc_val_prefix(n, i);
    loop assigns i, borrow, d;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_sc_t prev = d; */
    /*@ ghost uint64_t bor_old = borrow; */
    uint64_t sub = (uint64_t)n.w[i] + borrow;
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
        loop invariant sc_val_prefix(d, t) == sc_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert d.w[t] == prev.w[t]; @/
        /@ assert sc_val_prefix(d, t + 1) == sc_val_prefix(d, t) + d.w[t] * pow2_32(t); @/
        /@ assert sc_val_prefix(prev, t + 1) == sc_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
    */
    /*@ assert sc_val_prefix(d, i) == sc_val_prefix(prev, i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert sc_val_prefix(d, i + 1) == sc_val_prefix(d, i) + d.w[i] * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (d.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (d.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
    /*@ assert sc_val_prefix(s, i + 1) == sc_val_prefix(s, i) + s.w[i] * pow2_32(i); */
    /*@ assert sc_val_prefix(n, i + 1) == sc_val_prefix(n, i) + n.w[i] * pow2_32(i); */
    /*@ assert sub == n.w[i] + bor_old; */
    /*@ assert d.w[i] + sub == s.w[i] + borrow * 4294967296; */
    /*@ assert (borrow * 4294967296) * pow2_32(i) == borrow * pow2_32(i + 1); */
    /*@ assert (d.w[i] + sub) * pow2_32(i) == s.w[i] * pow2_32(i) + borrow * pow2_32(i + 1); */
    /*@ assert (d.w[i] + sub) * pow2_32(i) == d.w[i] * pow2_32(i) + n.w[i] * pow2_32(i) + bor_old * pow2_32(i); */
  }

  uint32_t use_sub = (borrow == 0ULL) ? 1U : 0U;
  /*@ assert use_sub == 1 ==> sc_val(d) == sc_val(s) - N384_MOD && 0 <= sc_val(d) < N384_MOD; */
  /*@ assert use_sub == 0 ==> 0 <= sc_val(s) < N384_MOD; */
  return sc_select_raw(s, d, use_sub);
}

bp384_fe_t bp384_sc_to_fe(bp384_sc_t a) {
  bp384_fe_t res = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  /*@
    loop invariant 0 <= i <= 12;
    loop invariant pow2_32(i) >= 1;
    loop invariant fe_val_prefix(res, i) == sc_val_prefix(a, i);
    loop assigns i, res;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_fe_t prev = res; */
    res.w[i] = a.w[i];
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
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert fe_val_prefix(res, i + 1) == fe_val_prefix(res, i) + res.w[i] * pow2_32(i); */
    /*@ assert sc_val_prefix(a, i + 1) == sc_val_prefix(a, i) + a.w[i] * pow2_32(i); */
  }
  return res;
}

bp384_bytes48_t bp384_sc_to_bytes(bp384_sc_t a) {
  bp384_bytes48_t out = { {
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U
  } };
  /*@ ghost lemma_sc_pow2_32_consts(); */

  /*@
    loop invariant 0 <= j <= 12;
    loop invariant pow2_32(12 - j) >= 1;
    loop invariant sc_val(a) == bytes48_val_prefix(out, 4 * j) * pow2_32(12 - j) + sc_val_prefix(a, 12 - j);
    loop assigns j, out;
    loop variant 12 - j;
  */
  for (int j = 0; j < 12; j++) {
    /*@ ghost bp384_bytes48_t prev = out; */
    uint32_t w = a.w[11 - j];
    int base = 4 * j;
    out.b[base]     = (uint8_t)(w / 16777216U);
    out.b[base + 1] = (uint8_t)((w / 65536U) % 256U);
    out.b[base + 2] = (uint8_t)((w / 256U) % 256U);
    out.b[base + 3] = (uint8_t)(w % 256U);
    /*@ ghost
      int t = 0;
      /@
        loop invariant 0 <= t <= base;
        loop invariant bytes48_val_prefix(out, t) == bytes48_val_prefix(prev, t);
        loop assigns t;
        loop variant base - t;
      @/
      while (t < base) {
        /@ assert out.b[t] == prev.b[t]; @/
        /@ assert bytes48_val_prefix(out, t + 1) == bytes48_val_prefix(out, t) * 256 + out.b[t]; @/
        /@ assert bytes48_val_prefix(prev, t + 1) == bytes48_val_prefix(prev, t) * 256 + prev.b[t]; @/
        t++;
      }
    */
    /*@ assert bytes48_val_prefix(out, base) == bytes48_val_prefix(prev, base); */
    /*@ assert (uint32_t)out.b[base] * 16777216 +
               (uint32_t)out.b[base + 1] * 65536 +
               (uint32_t)out.b[base + 2] * 256 +
               (uint32_t)out.b[base + 3] == w; */
    /*@ assert bytes48_val_prefix(out, 4 * j + 4) == bytes48_val_prefix(out, 4 * j) * 4294967296 + w; */
    /*@ assert pow2_32(12 - j) == 4294967296 * pow2_32(11 - j); */
    /*@ assert sc_val_prefix(a, 12 - j) == sc_val_prefix(a, 11 - j) + a.w[11 - j] * pow2_32(11 - j); */
    /*@ assert bytes48_val_prefix(out, 4 * j) * pow2_32(12 - j) ==
               (bytes48_val_prefix(out, 4 * j) * 4294967296) * pow2_32(11 - j); */
  }
  return out;
}
