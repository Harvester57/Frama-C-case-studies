/* brainpoolP384r1 (RFC 5639 Section 3.6) Layer 1 field arithmetic over F_p.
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
  ensures pow2_32(11) * 268435456 == BP384_POW2_380;
  ensures pow2_32(12) == BP384_R_VAL;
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
  requires 0 <= k <= 384;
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
  requires 0 <= k <= 352;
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
  ensures pow2(382) == 9850501549098619803069760025035903451269934817616361666987073351061430442874302652853566563721228910201656997576704;
  ensures pow2(384) == BP384_R_VAL;
@/
static void lemma_pow2_384(void) {
  lemma_pow2_32_consts();
  lemma_pow2_add32(0);
  lemma_pow2_add32(32);
  lemma_pow2_add32(64);
  lemma_pow2_add32(96);
  lemma_pow2_add32(128);
  lemma_pow2_add32(160);
  lemma_pow2_add32(192);
  lemma_pow2_add32(224);
  lemma_pow2_add32(256);
  lemma_pow2_add32(288);
  lemma_pow2_add32(320);
  lemma_pow2_add32(352);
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
  /@ assert pow2(384) == 2 * pow2(383); @/
  /@ assert pow2(383) == 2 * pow2(382); @/
}

/@
  requires a.w[0] == 0x3107ec53U && a.w[1] == 0x87470013U &&
           a.w[2] == 0x901d1a71U && a.w[3] == 0xacd3a729U &&
           a.w[4] == 0x7fb71123U && a.w[5] == 0x12b1da19U &&
           a.w[6] == 0xed5456b4U && a.w[7] == 0x152f7109U &&
           a.w[8] == 0x50e641dfU && a.w[9] == 0x0f5d6f7eU &&
           a.w[10] == 0xa3386d28U && a.w[11] == 0x8cb91e82U;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_val(a) == BP384_MOD;
@/
static void lemma_p_val(bp384_fe_t a) {
  lemma_pow2_32_consts();
  /@ assert fe_val_prefix(a, 1) == a.w[0]; @/
  /@ assert fe_val_prefix(a, 2) == fe_val_prefix(a, 1) + a.w[1] * pow2_32(1); @/
  /@ assert fe_val_prefix(a, 3) == fe_val_prefix(a, 2) + a.w[2] * pow2_32(2); @/
  /@ assert fe_val_prefix(a, 4) == fe_val_prefix(a, 3) + a.w[3] * pow2_32(3); @/
  /@ assert fe_val_prefix(a, 5) == fe_val_prefix(a, 4) + a.w[4] * pow2_32(4); @/
  /@ assert fe_val_prefix(a, 6) == fe_val_prefix(a, 5) + a.w[5] * pow2_32(5); @/
  /@ assert fe_val_prefix(a, 7) == fe_val_prefix(a, 6) + a.w[6] * pow2_32(6); @/
  /@ assert fe_val_prefix(a, 8) == fe_val_prefix(a, 7) + a.w[7] * pow2_32(7); @/
  /@ assert fe_val_prefix(a, 9) == fe_val_prefix(a, 8) + a.w[8] * pow2_32(8); @/
  /@ assert fe_val_prefix(a, 10) == fe_val_prefix(a, 9) + a.w[9] * pow2_32(9); @/
  /@ assert fe_val_prefix(a, 11) == fe_val_prefix(a, 10) + a.w[10] * pow2_32(10); @/
  /@ assert fe_val_prefix(a, 12) == fe_val_prefix(a, 11) + a.w[11] * pow2_32(11); @/
}

/@
  requires a.w[0] == 0x40b64bdeU && a.w[1] == 0x087cefffU &&
           a.w[2] == 0x3d7fd965U && a.w[3] == 0x53528334U &&
           a.w[4] == 0xc9940899U && a.w[5] == 0x8e28f99cU &&
           a.w[6] == 0x9918d5afU && a.w[7] == 0x62140191U &&
           a.w[8] == 0xa57e052cU && a.w[9] == 0xd5c6ef3bU &&
           a.w[10] == 0x178df842U && a.w[11] == 0x36bf6883U;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_val(a) == BP384_P_R2_VAL;
@/
static void lemma_p_r2_val(bp384_fe_t a) {
  lemma_pow2_32_consts();
  /@ assert fe_val_prefix(a, 1) == a.w[0]; @/
  /@ assert fe_val_prefix(a, 2) == fe_val_prefix(a, 1) + a.w[1] * pow2_32(1); @/
  /@ assert fe_val_prefix(a, 3) == fe_val_prefix(a, 2) + a.w[2] * pow2_32(2); @/
  /@ assert fe_val_prefix(a, 4) == fe_val_prefix(a, 3) + a.w[3] * pow2_32(3); @/
  /@ assert fe_val_prefix(a, 5) == fe_val_prefix(a, 4) + a.w[4] * pow2_32(4); @/
  /@ assert fe_val_prefix(a, 6) == fe_val_prefix(a, 5) + a.w[5] * pow2_32(5); @/
  /@ assert fe_val_prefix(a, 7) == fe_val_prefix(a, 6) + a.w[6] * pow2_32(6); @/
  /@ assert fe_val_prefix(a, 8) == fe_val_prefix(a, 7) + a.w[7] * pow2_32(7); @/
  /@ assert fe_val_prefix(a, 9) == fe_val_prefix(a, 8) + a.w[8] * pow2_32(8); @/
  /@ assert fe_val_prefix(a, 10) == fe_val_prefix(a, 9) + a.w[9] * pow2_32(9); @/
  /@ assert fe_val_prefix(a, 11) == fe_val_prefix(a, 10) + a.w[10] * pow2_32(10); @/
  /@ assert fe_val_prefix(a, 12) == fe_val_prefix(a, 11) + a.w[11] * pow2_32(11); @/
}

*/

/* ---- Internal pure-value helpers ---- */

/*@
  requires cond == 0 || cond == 1;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \forall integer i; 0 <= i < 12 ==> \result.w[i] == (cond == 0 ? a.w[i] : b.w[i]);
  ensures fe_val(\result) == (cond == 0 ? fe_val(a) : fe_val(b));
*/
static bp384_fe_t fe_select_raw(bp384_fe_t a, bp384_fe_t b, uint32_t cond) {
  bp384_fe_t res = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  uint32_t mask = 0U - (cond & 1U);
  /*@ assert cond == 0 ==> mask == 0; */
  /*@ assert cond == 1 ==> mask == 4294967295; */
  /*@
    loop invariant 0 <= i <= 12;
    loop invariant \forall integer k; 0 <= k < i ==> res.w[k] == (cond == 0 ? a.w[k] : b.w[k]);
    loop invariant fe_val_prefix(res, i) == (cond == 0 ? fe_val_prefix(a, i) : fe_val_prefix(b, i));
    loop assigns i, res;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_fe_t prev = res; */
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
  requires bit_idx < 416;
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
  bp384_u416_t t;
  uint32_t top;
} bp384_u448_t;

/*@
  requires 0 <= t.w[12] <= 1;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result.top <= 1;
  ensures u416_val(\result.t) + \result.top * 4294967296 * BP384_R_VAL ==
          u416_val(t) + ai * fe_val(b);
*/
static bp384_u448_t fe_cios_pass1(bp384_u416_t t, uint32_t ai, bp384_fe_t b) {
  bp384_u448_t out;
  bp384_u416_t acc = t;
  uint64_t carry = 0ULL;
  /*@ ghost lemma_pow2_32_consts(); */

  /*@
    loop invariant 0 <= j <= 12;
    loop invariant 0 <= carry <= 4294967295;
    loop invariant pow2_32(j) >= 1;
    loop invariant \forall integer idx; j <= idx < 13 ==> acc.w[idx] == t.w[idx];
    loop invariant u416_val_prefix(acc, j) + carry * pow2_32(j) ==
                   u416_val_prefix(t, j) + ai * fe_val_prefix(b, j);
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
    /*@ assert fe_val_prefix(b, j + 1) == fe_val_prefix(b, j) + b.w[j] * pow2_32(j); */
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
  requires fe_val(p) == BP384_MOD;
  requires (q * p.w[0] + t_mid.w[0]) % 4294967296 == 0;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures 0 <= u416_val_prefix(\result, 12) < BP384_R_VAL;
  ensures 4294967296 * u416_val(\result) ==
          u416_val(t_mid) + t13 * 4294967296 * BP384_R_VAL + q * BP384_MOD;
*/
static bp384_u416_t fe_cios_pass2(bp384_u416_t t_mid, uint32_t t13, uint32_t q, bp384_fe_t p) {
  bp384_u416_t acc = t_mid;
  /*@ ghost lemma_pow2_32_consts(); */
  uint64_t prod0 = (uint64_t)q * (uint64_t)p.w[0] + (uint64_t)t_mid.w[0];
  uint64_t carry = prod0 / 4294967296ULL;
  /*@ assert u416_val_prefix(t_mid, 1) == t_mid.w[0]; */
  /*@ assert fe_val_prefix(p, 1) == p.w[0]; */
  /*@ assert u416_val_prefix(t_mid, 1) + q * fe_val_prefix(p, 1) == carry * 4294967296; */

  /*@
    loop invariant 1 <= j <= 12;
    loop invariant 0 <= carry <= 4294967295;
    loop invariant pow2_32(j) >= 1;
    loop invariant pow2_32(j - 1) >= 1;
    loop invariant 0 <= u416_val_prefix(acc, j - 1) < pow2_32(j - 1);
    loop invariant \forall integer idx; j <= idx < 13 ==> acc.w[idx] == t_mid.w[idx];
    loop invariant 4294967296 * u416_val_prefix(acc, j - 1) + carry * pow2_32(j) ==
                   u416_val_prefix(t_mid, j) + q * fe_val_prefix(p, j);
    loop assigns j, carry, acc;
    loop variant 12 - j;
  */
  for (int j = 1; j < 12; j++) {
    /*@ ghost bp384_u416_t prev = acc; */
    /*@ ghost uint64_t carry_old = carry; */
    uint64_t prod = (uint64_t)q * (uint64_t)p.w[j] + (uint64_t)acc.w[j] + carry;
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
    /*@ assert fe_val_prefix(p, j + 1) == fe_val_prefix(p, j) + p.w[j] * pow2_32(j); */
    /*@ assert u416_val_prefix(acc, j) == u416_val_prefix(acc, j - 1) + acc.w[j - 1] * pow2_32(j - 1); */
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

/* ---- Constants ---- */

bp384_fe_t bp384_fe_zero(void) {
  bp384_fe_t r = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  /*@ ghost lemma_pow2_32_consts(); */
  /*@ assert fe_val_prefix(r, 1) == 0; */
  /*@ assert fe_val_prefix(r, 2) == 0; */
  /*@ assert fe_val_prefix(r, 3) == 0; */
  /*@ assert fe_val_prefix(r, 4) == 0; */
  /*@ assert fe_val_prefix(r, 5) == 0; */
  /*@ assert fe_val_prefix(r, 6) == 0; */
  /*@ assert fe_val_prefix(r, 7) == 0; */
  /*@ assert fe_val_prefix(r, 8) == 0; */
  /*@ assert fe_val_prefix(r, 9) == 0; */
  /*@ assert fe_val_prefix(r, 10) == 0; */
  /*@ assert fe_val_prefix(r, 11) == 0; */
  /*@ assert fe_val_prefix(r, 12) == 0; */
  return r;
}

bp384_fe_t bp384_fe_one(void) {
  bp384_fe_t r = { { 1U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  /*@ ghost lemma_pow2_32_consts(); */
  /*@ assert fe_val_prefix(r, 1) == 1; */
  /*@ assert fe_val_prefix(r, 2) == 1; */
  /*@ assert fe_val_prefix(r, 3) == 1; */
  /*@ assert fe_val_prefix(r, 4) == 1; */
  /*@ assert fe_val_prefix(r, 5) == 1; */
  /*@ assert fe_val_prefix(r, 6) == 1; */
  /*@ assert fe_val_prefix(r, 7) == 1; */
  /*@ assert fe_val_prefix(r, 8) == 1; */
  /*@ assert fe_val_prefix(r, 9) == 1; */
  /*@ assert fe_val_prefix(r, 10) == 1; */
  /*@ assert fe_val_prefix(r, 11) == 1; */
  /*@ assert fe_val_prefix(r, 12) == 1; */
  return r;
}

bp384_fe_t bp384_fe_a(void) {
  bp384_fe_t r = BP384_A_INIT;
  /*@ ghost lemma_pow2_32_consts(); */
  /*@ assert fe_val_prefix(r, 1) == r.w[0]; */
  /*@ assert fe_val_prefix(r, 2) == fe_val_prefix(r, 1) + r.w[1] * pow2_32(1); */
  /*@ assert fe_val_prefix(r, 3) == fe_val_prefix(r, 2) + r.w[2] * pow2_32(2); */
  /*@ assert fe_val_prefix(r, 4) == fe_val_prefix(r, 3) + r.w[3] * pow2_32(3); */
  /*@ assert fe_val_prefix(r, 5) == fe_val_prefix(r, 4) + r.w[4] * pow2_32(4); */
  /*@ assert fe_val_prefix(r, 6) == fe_val_prefix(r, 5) + r.w[5] * pow2_32(5); */
  /*@ assert fe_val_prefix(r, 7) == fe_val_prefix(r, 6) + r.w[6] * pow2_32(6); */
  /*@ assert fe_val_prefix(r, 8) == fe_val_prefix(r, 7) + r.w[7] * pow2_32(7); */
  /*@ assert fe_val_prefix(r, 9) == fe_val_prefix(r, 8) + r.w[8] * pow2_32(8); */
  /*@ assert fe_val_prefix(r, 10) == fe_val_prefix(r, 9) + r.w[9] * pow2_32(9); */
  /*@ assert fe_val_prefix(r, 11) == fe_val_prefix(r, 10) + r.w[10] * pow2_32(10); */
  /*@ assert fe_val_prefix(r, 12) == fe_val_prefix(r, 11) + r.w[11] * pow2_32(11); */
  return r;
}

bp384_fe_t bp384_fe_b(void) {
  bp384_fe_t r = BP384_B_INIT;
  /*@ ghost lemma_pow2_32_consts(); */
  /*@ assert fe_val_prefix(r, 1) == r.w[0]; */
  /*@ assert fe_val_prefix(r, 2) == fe_val_prefix(r, 1) + r.w[1] * pow2_32(1); */
  /*@ assert fe_val_prefix(r, 3) == fe_val_prefix(r, 2) + r.w[2] * pow2_32(2); */
  /*@ assert fe_val_prefix(r, 4) == fe_val_prefix(r, 3) + r.w[3] * pow2_32(3); */
  /*@ assert fe_val_prefix(r, 5) == fe_val_prefix(r, 4) + r.w[4] * pow2_32(4); */
  /*@ assert fe_val_prefix(r, 6) == fe_val_prefix(r, 5) + r.w[5] * pow2_32(5); */
  /*@ assert fe_val_prefix(r, 7) == fe_val_prefix(r, 6) + r.w[6] * pow2_32(6); */
  /*@ assert fe_val_prefix(r, 8) == fe_val_prefix(r, 7) + r.w[7] * pow2_32(7); */
  /*@ assert fe_val_prefix(r, 9) == fe_val_prefix(r, 8) + r.w[8] * pow2_32(8); */
  /*@ assert fe_val_prefix(r, 10) == fe_val_prefix(r, 9) + r.w[9] * pow2_32(9); */
  /*@ assert fe_val_prefix(r, 11) == fe_val_prefix(r, 10) + r.w[10] * pow2_32(10); */
  /*@ assert fe_val_prefix(r, 12) == fe_val_prefix(r, 11) + r.w[11] * pow2_32(11); */
  return r;
}

bp384_fe_t bp384_fe_b3(void) {
  bp384_fe_t r = BP384_B3_INIT;
  /*@ ghost lemma_pow2_32_consts(); */
  /*@ assert fe_val_prefix(r, 1) == r.w[0]; */
  /*@ assert fe_val_prefix(r, 2) == fe_val_prefix(r, 1) + r.w[1] * pow2_32(1); */
  /*@ assert fe_val_prefix(r, 3) == fe_val_prefix(r, 2) + r.w[2] * pow2_32(2); */
  /*@ assert fe_val_prefix(r, 4) == fe_val_prefix(r, 3) + r.w[3] * pow2_32(3); */
  /*@ assert fe_val_prefix(r, 5) == fe_val_prefix(r, 4) + r.w[4] * pow2_32(4); */
  /*@ assert fe_val_prefix(r, 6) == fe_val_prefix(r, 5) + r.w[5] * pow2_32(5); */
  /*@ assert fe_val_prefix(r, 7) == fe_val_prefix(r, 6) + r.w[6] * pow2_32(6); */
  /*@ assert fe_val_prefix(r, 8) == fe_val_prefix(r, 7) + r.w[7] * pow2_32(7); */
  /*@ assert fe_val_prefix(r, 9) == fe_val_prefix(r, 8) + r.w[8] * pow2_32(8); */
  /*@ assert fe_val_prefix(r, 10) == fe_val_prefix(r, 9) + r.w[9] * pow2_32(9); */
  /*@ assert fe_val_prefix(r, 11) == fe_val_prefix(r, 10) + r.w[10] * pow2_32(10); */
  /*@ assert fe_val_prefix(r, 12) == fe_val_prefix(r, 11) + r.w[11] * pow2_32(11); */
  return r;
}

bp384_fe_t bp384_fe_gx(void) {
  bp384_fe_t r = BP384_GX_INIT;
  /*@ ghost lemma_pow2_32_consts(); */
  /*@ assert fe_val_prefix(r, 1) == r.w[0]; */
  /*@ assert fe_val_prefix(r, 2) == fe_val_prefix(r, 1) + r.w[1] * pow2_32(1); */
  /*@ assert fe_val_prefix(r, 3) == fe_val_prefix(r, 2) + r.w[2] * pow2_32(2); */
  /*@ assert fe_val_prefix(r, 4) == fe_val_prefix(r, 3) + r.w[3] * pow2_32(3); */
  /*@ assert fe_val_prefix(r, 5) == fe_val_prefix(r, 4) + r.w[4] * pow2_32(4); */
  /*@ assert fe_val_prefix(r, 6) == fe_val_prefix(r, 5) + r.w[5] * pow2_32(5); */
  /*@ assert fe_val_prefix(r, 7) == fe_val_prefix(r, 6) + r.w[6] * pow2_32(6); */
  /*@ assert fe_val_prefix(r, 8) == fe_val_prefix(r, 7) + r.w[7] * pow2_32(7); */
  /*@ assert fe_val_prefix(r, 9) == fe_val_prefix(r, 8) + r.w[8] * pow2_32(8); */
  /*@ assert fe_val_prefix(r, 10) == fe_val_prefix(r, 9) + r.w[9] * pow2_32(9); */
  /*@ assert fe_val_prefix(r, 11) == fe_val_prefix(r, 10) + r.w[10] * pow2_32(10); */
  /*@ assert fe_val_prefix(r, 12) == fe_val_prefix(r, 11) + r.w[11] * pow2_32(11); */
  return r;
}

bp384_fe_t bp384_fe_gy(void) {
  bp384_fe_t r = BP384_GY_INIT;
  /*@ ghost lemma_pow2_32_consts(); */
  /*@ assert fe_val_prefix(r, 1) == r.w[0]; */
  /*@ assert fe_val_prefix(r, 2) == fe_val_prefix(r, 1) + r.w[1] * pow2_32(1); */
  /*@ assert fe_val_prefix(r, 3) == fe_val_prefix(r, 2) + r.w[2] * pow2_32(2); */
  /*@ assert fe_val_prefix(r, 4) == fe_val_prefix(r, 3) + r.w[3] * pow2_32(3); */
  /*@ assert fe_val_prefix(r, 5) == fe_val_prefix(r, 4) + r.w[4] * pow2_32(4); */
  /*@ assert fe_val_prefix(r, 6) == fe_val_prefix(r, 5) + r.w[5] * pow2_32(5); */
  /*@ assert fe_val_prefix(r, 7) == fe_val_prefix(r, 6) + r.w[6] * pow2_32(6); */
  /*@ assert fe_val_prefix(r, 8) == fe_val_prefix(r, 7) + r.w[7] * pow2_32(7); */
  /*@ assert fe_val_prefix(r, 9) == fe_val_prefix(r, 8) + r.w[8] * pow2_32(8); */
  /*@ assert fe_val_prefix(r, 10) == fe_val_prefix(r, 9) + r.w[9] * pow2_32(9); */
  /*@ assert fe_val_prefix(r, 11) == fe_val_prefix(r, 10) + r.w[10] * pow2_32(10); */
  /*@ assert fe_val_prefix(r, 12) == fe_val_prefix(r, 11) + r.w[11] * pow2_32(11); */
  return r;
}

/* ---- Predicates and bit operations ---- */

uint32_t bp384_fe_is_canonical(bp384_fe_t a) {
  bp384_fe_t p = BP384_P_INIT;
  /*@ ghost bp384_fe_t d = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } }; */
  uint64_t borrow = 0ULL;

  /*@ ghost lemma_p_val(p); */
  /*@ ghost lemma_pow2_32_consts(); */

  /*@
    loop invariant 0 <= i <= 12;
    loop invariant 0 <= borrow <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(a, i);
    loop invariant 0 <= fe_val_prefix(d, i) < pow2_32(i);
    loop invariant fe_val_prefix(d, i) - borrow * pow2_32(i) == fe_val_prefix(a, i) - fe_val_prefix(p, i);
    loop assigns i, borrow, d;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_fe_t prev = d; */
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
  /*@ assert borrow == 1 ==> 0 <= fe_val(a) < BP384_MOD; */
  /*@ assert borrow == 0 ==> fe_val(a) >= BP384_MOD; */
  return (uint32_t)borrow;
}

uint32_t bp384_fe_is_zero(bp384_fe_t a) {
  uint64_t acc = 0ULL;
  /*@
    loop invariant 0 <= i <= 12;
    loop invariant acc <= i * 4294967295;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(a, i) < pow2_32(i);
    loop invariant acc == 0 <==> fe_val_prefix(a, i) == 0;
    loop assigns i, acc;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    acc += (uint64_t)a.w[i];
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert fe_val_prefix(a, i + 1) == fe_val_prefix(a, i) + a.w[i] * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (a.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (a.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
  }
  return (acc == 0ULL) ? 1U : 0U;
}

uint32_t bp384_fe_is_one(bp384_fe_t a) {
  uint64_t diff = (a.w[0] >= 1U) ? ((uint64_t)a.w[0] - 1ULL) : 1ULL;
  /*@ assert fe_val_prefix(a, 1) == a.w[0]; */
  /*@ assert diff == 0 <==> fe_val_prefix(a, 1) == 1; */
  /*@
    loop invariant 1 <= i <= 12;
    loop invariant diff <= i * 4294967295;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(a, i) < pow2_32(i);
    loop invariant diff == 0 <==> fe_val_prefix(a, i) == 1;
    loop assigns i, diff;
    loop variant 12 - i;
  */
  for (int i = 1; i < 12; i++) {
    diff += (uint64_t)a.w[i];
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert fe_val_prefix(a, i + 1) == fe_val_prefix(a, i) + a.w[i] * pow2_32(i); */
    /*@ assert mul_box(4294967296 - (a.w[i] + 1), pow2_32(i)) >= 0; */
    /*@ assert (a.w[i] + 1) * pow2_32(i) <= pow2_32(i + 1); */
  }
  return (diff == 0ULL) ? 1U : 0U;
}

uint32_t bp384_fe_eq(bp384_fe_t a, bp384_fe_t b) {
  uint64_t diff = 0ULL;
  /*@
    loop invariant 0 <= i <= 12;
    loop invariant diff <= i * 4294967295;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(a, i) < pow2_32(i);
    loop invariant 0 <= fe_val_prefix(b, i) < pow2_32(i);
    loop invariant diff == 0 <==> fe_val_prefix(a, i) == fe_val_prefix(b, i);
    loop assigns i, diff;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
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

uint32_t bp384_fe_is_odd(bp384_fe_t a) {
  /*@ ghost
    int i = 1;
    /@
      loop invariant 1 <= i <= 12;
      loop invariant pow2_32(i) >= 1;
      loop invariant fe_val_prefix(a, i) >= 0;
      loop invariant fe_val_prefix(a, i) % 2 == a.w[0] % 2;
      loop assigns i;
      loop variant 12 - i;
    @/
    while (i < 12) {
      /@ assert fe_val_prefix(a, i + 1) == fe_val_prefix(a, i) + 2 * (a.w[i] * 2147483648 * pow2_32(i - 1)); @/
      i++;
    }
  */
  return a.w[0] % 2U;
}

uint32_t bp384_fe_get_bit(bp384_fe_t a, uint32_t bit_idx) {
  if (bit_idx >= 384U) {
    /*@ ghost
      lemma_pow2_32_consts();
      lemma_pow2_384();
      int extra = 0;
      int rem_bits = (int)(bit_idx - 384U);
      /@
        loop invariant 0 <= extra <= rem_bits;
        loop invariant pow2(384 + extra) >= BP384_R_VAL;
        loop assigns extra;
        loop variant rem_bits - extra;
      @/
      while (extra < rem_bits) {
        /@ assert pow2(384 + (extra + 1)) == 2 * pow2(384 + extra); @/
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
    bp384_fe_t hi = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
    int k = limb + 1;
    /@
      loop invariant limb + 1 <= k <= 12;
      loop invariant pow2_32(k - (limb + 1)) >= 1;
      loop invariant 0 <= fe_val_prefix(hi, k - (limb + 1));
      loop invariant pow2_32(k) <= pow2_32(limb + 1) * pow2_32(k - (limb + 1));
      loop invariant pow2_32(k) >= pow2_32(limb + 1) * pow2_32(k - (limb + 1));
      loop invariant fe_val_prefix(a, k) ==
                     fe_val_prefix(a, limb + 1) +
                     fe_val_prefix(hi, k - (limb + 1)) * pow2_32(limb + 1);
      loop assigns k, hi;
      loop variant 12 - k;
    @/
    while (k < 12) {
      /@ assert fe_val_prefix(a, k + 1) == fe_val_prefix(a, k) + a.w[k] * pow2_32(k); @/
      bp384_fe_t prev = hi;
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
    /@ assert fe_val(a) == fe_val_prefix(a, 12); @/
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
    /@ assert \let hi_val = fe_val_prefix(hi, 12 - (limb + 1));
              hi_val * pow2_32(limb + 1) == hi_val * (pow2(bit_idx) * pow2(32 - shift)); @/
    /@ assert \let hi_val = fe_val_prefix(hi, 12 - (limb + 1));
              hi_val * pow2_32(limb + 1) == (hi_val * pow2(32 - shift)) * pow2(bit_idx); @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              a.w[limb] * pow2_32(limb) == (shifted * pow2(shift)) * pow2_32(limb) + r_word * pow2_32(limb); @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              a.w[limb] * pow2_32(limb) == shifted * pow2(bit_idx) + r_word * pow2_32(limb); @/
    /@ assert \let hi_val = fe_val_prefix(hi, 12 - (limb + 1));
              (shifted + hi_val * pow2(32 - shift)) * pow2(bit_idx) ==
                shifted * pow2(bit_idx) + (hi_val * pow2(32 - shift)) * pow2(bit_idx); @/
    /@ assert \let hi_val = fe_val_prefix(hi, 12 - (limb + 1));
              \let r_word = a.w[limb] - shifted * pow2(shift);
              fe_val(a) ==
                (shifted + hi_val * pow2(32 - shift)) * pow2(bit_idx) +
                (fe_val_prefix(a, limb) + r_word * pow2_32(limb)); @/
    /@ assert \let hi_val = fe_val_prefix(hi, 12 - (limb + 1));
              mul_box(hi_val, pow2(32 - shift)) >= 0; @/
    /@ assert \let d = pow2(bit_idx); \let q1 = fe_val(a) / d; \let r_d = fe_val(a) % d;
              \let hi_val = fe_val_prefix(hi, 12 - (limb + 1));
              \let r_word = a.w[limb] - shifted * pow2(shift);
              \let q2 = shifted + hi_val * pow2(32 - shift);
              0 <= r_d < d && (q1 - q2) * d == (fe_val_prefix(a, limb) + r_word * pow2_32(limb)) - r_d; @/
    /@ assert \let d = pow2(bit_idx); \let q1 = fe_val(a) / d;
              \let hi_val = fe_val_prefix(hi, 12 - (limb + 1));
              \let q2 = shifted + hi_val * pow2(32 - shift);
              q1 >= q2 + 1 ==> mul_box(q1 - q2 - 1, d) >= 0; @/
    /@ assert \let d = pow2(bit_idx); \let q1 = fe_val(a) / d;
              \let hi_val = fe_val_prefix(hi, 12 - (limb + 1));
              \let q2 = shifted + hi_val * pow2(32 - shift);
              q1 <= q2 - 1 ==> mul_box(q2 - q1 - 1, d) >= 0; @/
    /@ assert fe_val(a) / pow2(bit_idx) == shifted + fe_val_prefix(hi, 12 - (limb + 1)) * pow2(32 - shift); @/
    /@ assert shifted == 2 * (shifted / 2) + (shifted % 2); @/
    /@ assert \let hi_val = fe_val_prefix(hi, 12 - (limb + 1));
              hi_val * pow2(32 - shift) == 2 * (hi_val * pow2(31 - shift)); @/
    /@ assert \let hi_val = fe_val_prefix(hi, 12 - (limb + 1));
              fe_val(a) / pow2(bit_idx) ==
                2 * ((shifted / 2) + hi_val * pow2(31 - shift)) + (shifted % 2); @/
    /@ assert (fe_val(a) / pow2(bit_idx)) % 2 == shifted % 2; @/
    /@ assert bit_at(fe_val(a), bit_idx) == (fe_val(a) / pow2(bit_idx)) % 2; @/
  */
  return shifted % 2U;
}

uint32_t bp384_fe_top4_bits(bp384_fe_t a) {
  uint32_t q = a.w[11] / 268435456U;
  /*@ ghost
    lemma_pow2_32_consts();
    int t = 0;
    /@
      loop invariant 0 <= t <= 11;
      loop invariant pow2_32(t) >= 1;
      loop invariant 0 <= fe_val_prefix(a, t) < pow2_32(t);
      loop assigns t;
      loop variant 11 - t;
    @/
    while (t < 11) {
      /@ assert fe_val_prefix(a, t + 1) == fe_val_prefix(a, t) + a.w[t] * pow2_32(t); @/
      /@ assert pow2_32(t + 1) == 4294967296 * pow2_32(t); @/
      /@ assert mul_box(4294967296 - (a.w[t] + 1), pow2_32(t)) >= 0; @/
      /@ assert (a.w[t] + 1) * pow2_32(t) <= pow2_32(t + 1); @/
      t++;
    }
    /@ assert \let r11 = a.w[11] - q * 268435456;
              \let rem = fe_val_prefix(a, 11) + r11 * pow2_32(11);
              0 <= r11 < 268435456 && 0 <= q < 16 && 0 <= rem < BP384_POW2_380 &&
              fe_val(a) == q * BP384_POW2_380 + rem; @/
    /@ assert fe_val(a) / BP384_POW2_380 == q; @/
  */
  return q;
}

bp384_u416_t bp384_fe_mul3(bp384_fe_t a) {
  bp384_u416_t res = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  uint64_t carry = 0ULL;
  /*@
    loop invariant 0 <= i <= 12;
    loop invariant 0 <= carry <= 2;
    loop invariant pow2_32(i) >= 1;
    loop invariant u416_val_prefix(res, i) + carry * pow2_32(i) == 3 * fe_val_prefix(a, i);
    loop assigns i, carry, res;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_u416_t prev = res; */
    /*@ ghost uint64_t carry_old = carry; */
    uint64_t prod = 3ULL * (uint64_t)a.w[i] + carry;
    res.w[i] = (uint32_t)(prod % 4294967296ULL);
    carry = prod / 4294967296ULL;
    /*@ ghost
      int t = 0;
      /@
        loop invariant 0 <= t <= i;
        loop invariant u416_val_prefix(res, t) == u416_val_prefix(prev, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert res.w[t] == prev.w[t]; @/
        /@ assert u416_val_prefix(res, t + 1) == u416_val_prefix(res, t) + res.w[t] * pow2_32(t); @/
        /@ assert u416_val_prefix(prev, t + 1) == u416_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
    */
    /*@ assert u416_val_prefix(res, i) == u416_val_prefix(prev, i); */
    /*@ assert u416_val_prefix(res, i + 1) == u416_val_prefix(res, i) + res.w[i] * pow2_32(i); */
    /*@ assert fe_val_prefix(a, i + 1) == fe_val_prefix(a, i) + a.w[i] * pow2_32(i); */
    /*@ assert pow2_32(i + 1) == 4294967296 * pow2_32(i); */
    /*@ assert prod == 3 * a.w[i] + carry_old; */
    /*@ assert prod == res.w[i] + carry * 4294967296; */
    /*@ assert (carry * 4294967296) * pow2_32(i) == carry * pow2_32(i + 1); */
    /*@ assert prod * pow2_32(i) == res.w[i] * pow2_32(i) + carry * pow2_32(i + 1); */
    /*@ assert prod * pow2_32(i) == 3 * (a.w[i] * pow2_32(i)) + carry_old * pow2_32(i); */
  }
  /*@ ghost bp384_u416_t prev12 = res; */
  res.w[12] = (uint32_t)carry;
  /*@ ghost
    int t12 = 0;
    /@
      loop invariant 0 <= t12 <= 12;
      loop invariant u416_val_prefix(res, t12) == u416_val_prefix(prev12, t12);
      loop assigns t12;
      loop variant 12 - t12;
    @/
    while (t12 < 12) {
      /@ assert res.w[t12] == prev12.w[t12]; @/
      /@ assert u416_val_prefix(res, t12 + 1) == u416_val_prefix(res, t12) + res.w[t12] * pow2_32(t12); @/
      /@ assert u416_val_prefix(prev12, t12 + 1) == u416_val_prefix(prev12, t12) + prev12.w[t12] * pow2_32(t12); @/
      t12++;
    }
  */
  /*@ assert u416_val_prefix(res, 12) == u416_val_prefix(prev12, 12); */
  /*@ assert u416_val_prefix(res, 13) == u416_val_prefix(res, 12) + res.w[12] * pow2_32(12); */
  return res;
}

uint32_t bp384_u416_get_bit(bp384_u416_t a, uint32_t bit_idx) {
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
      loop invariant 0 <= u416_val_prefix(a, tb) < pow2_32(tb);
      loop assigns tb;
      loop variant limb - tb;
    @/
    while (tb < limb) {
      /@ assert u416_val_prefix(a, tb + 1) == u416_val_prefix(a, tb) + a.w[tb] * pow2_32(tb); @/
      /@ assert pow2_32(tb + 1) == 4294967296 * pow2_32(tb); @/
      /@ assert mul_box(4294967296 - (a.w[tb] + 1), pow2_32(tb)) >= 0; @/
      /@ assert (a.w[tb] + 1) * pow2_32(tb) <= pow2_32(tb + 1); @/
      tb++;
    }
    /@ assert u416_val_prefix(a, limb + 1) == u416_val_prefix(a, limb) + a.w[limb] * pow2_32(limb); @/
    bp384_u416_t hi = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
    int k = limb + 1;
    /@
      loop invariant limb + 1 <= k <= 13;
      loop invariant pow2_32(k - (limb + 1)) >= 1;
      loop invariant 0 <= u416_val_prefix(hi, k - (limb + 1));
      loop invariant pow2_32(k) <= pow2_32(limb + 1) * pow2_32(k - (limb + 1));
      loop invariant pow2_32(k) >= pow2_32(limb + 1) * pow2_32(k - (limb + 1));
      loop invariant u416_val_prefix(a, k) ==
                     u416_val_prefix(a, limb + 1) +
                     u416_val_prefix(hi, k - (limb + 1)) * pow2_32(limb + 1);
      loop assigns k, hi;
      loop variant 13 - k;
    @/
    while (k < 13) {
      /@ assert u416_val_prefix(a, k + 1) == u416_val_prefix(a, k) + a.w[k] * pow2_32(k); @/
      bp384_u416_t prev = hi;
      int idx = k - (limb + 1);
      hi.w[idx] = a.w[k];
      int t = 0;
      /@
        loop invariant 0 <= t <= idx;
        loop invariant u416_val_prefix(hi, t) == u416_val_prefix(prev, t);
        loop assigns t;
        loop variant idx - t;
      @/
      while (t < idx) {
        /@ assert hi.w[t] == prev.w[t]; @/
        /@ assert u416_val_prefix(hi, t + 1) == u416_val_prefix(hi, t) + hi.w[t] * pow2_32(t); @/
        /@ assert u416_val_prefix(prev, t + 1) == u416_val_prefix(prev, t) + prev.w[t] * pow2_32(t); @/
        t++;
      }
      /@ assert u416_val_prefix(hi, idx) == u416_val_prefix(prev, idx); @/
      /@ assert u416_val_prefix(hi, idx + 1) == u416_val_prefix(hi, idx) + a.w[k] * pow2_32(idx); @/
      /@ assert pow2_32(k + 1) == 4294967296 * pow2_32(k); @/
      /@ assert pow2_32(idx + 1) == 4294967296 * pow2_32(idx); @/
      /@ assert pow2_32(k + 1) == pow2_32(limb + 1) * pow2_32(idx + 1); @/
      /@ assert (a.w[k] * pow2_32(idx)) * pow2_32(limb + 1) == a.w[k] * pow2_32(k); @/
      /@ assert u416_val_prefix(hi, idx + 1) * pow2_32(limb + 1) ==
                u416_val_prefix(hi, idx) * pow2_32(limb + 1) + a.w[k] * pow2_32(k); @/
      k++;
    }
    /@ assert u416_val(a) == u416_val_prefix(a, 13); @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              0 <= r_word <= pow2(shift) - 1; @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              mul_box(r_word, pow2_32(limb)) >= 0; @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              mul_box((pow2(shift) - 1) - r_word, pow2_32(limb)) >= 0; @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              (r_word + 1) * pow2_32(limb) <= pow2_32(limb) * pow2(shift); @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              0 <= u416_val_prefix(a, limb) + r_word * pow2_32(limb) < pow2(bit_idx); @/
    /@ assert pow2_32(limb + 1) == pow2(bit_idx) * pow2(32 - shift); @/
    /@ assert \let hi_val = u416_val_prefix(hi, 13 - (limb + 1));
              hi_val * pow2_32(limb + 1) == hi_val * (pow2(bit_idx) * pow2(32 - shift)); @/
    /@ assert \let hi_val = u416_val_prefix(hi, 13 - (limb + 1));
              hi_val * pow2_32(limb + 1) == (hi_val * pow2(32 - shift)) * pow2(bit_idx); @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              a.w[limb] * pow2_32(limb) == (shifted * pow2(shift)) * pow2_32(limb) + r_word * pow2_32(limb); @/
    /@ assert \let r_word = a.w[limb] - shifted * pow2(shift);
              a.w[limb] * pow2_32(limb) == shifted * pow2(bit_idx) + r_word * pow2_32(limb); @/
    /@ assert \let hi_val = u416_val_prefix(hi, 13 - (limb + 1));
              (shifted + hi_val * pow2(32 - shift)) * pow2(bit_idx) ==
                shifted * pow2(bit_idx) + (hi_val * pow2(32 - shift)) * pow2(bit_idx); @/
    /@ assert \let hi_val = u416_val_prefix(hi, 13 - (limb + 1));
              \let r_word = a.w[limb] - shifted * pow2(shift);
              u416_val(a) ==
                (shifted + hi_val * pow2(32 - shift)) * pow2(bit_idx) +
                (u416_val_prefix(a, limb) + r_word * pow2_32(limb)); @/
    /@ assert \let hi_val = u416_val_prefix(hi, 13 - (limb + 1));
              mul_box(hi_val, pow2(32 - shift)) >= 0; @/
    /@ assert \let d = pow2(bit_idx); \let q1 = u416_val(a) / d; \let r_d = u416_val(a) % d;
              \let hi_val = u416_val_prefix(hi, 13 - (limb + 1));
              \let r_word = a.w[limb] - shifted * pow2(shift);
              \let q2 = shifted + hi_val * pow2(32 - shift);
              0 <= r_d < d && (q1 - q2) * d == (u416_val_prefix(a, limb) + r_word * pow2_32(limb)) - r_d; @/
    /@ assert \let d = pow2(bit_idx); \let q1 = u416_val(a) / d;
              \let hi_val = u416_val_prefix(hi, 13 - (limb + 1));
              \let q2 = shifted + hi_val * pow2(32 - shift);
              q1 >= q2 + 1 ==> mul_box(q1 - q2 - 1, d) >= 0; @/
    /@ assert \let d = pow2(bit_idx); \let q1 = u416_val(a) / d;
              \let hi_val = u416_val_prefix(hi, 13 - (limb + 1));
              \let q2 = shifted + hi_val * pow2(32 - shift);
              q1 <= q2 - 1 ==> mul_box(q2 - q1 - 1, d) >= 0; @/
    /@ assert u416_val(a) / pow2(bit_idx) == shifted + u416_val_prefix(hi, 13 - (limb + 1)) * pow2(32 - shift); @/
    /@ assert shifted == 2 * (shifted / 2) + (shifted % 2); @/
    /@ assert \let hi_val = u416_val_prefix(hi, 13 - (limb + 1));
              hi_val * pow2(32 - shift) == 2 * (hi_val * pow2(31 - shift)); @/
    /@ assert \let hi_val = u416_val_prefix(hi, 13 - (limb + 1));
              u416_val(a) / pow2(bit_idx) ==
                2 * ((shifted / 2) + hi_val * pow2(31 - shift)) + (shifted % 2); @/
    /@ assert (u416_val(a) / pow2(bit_idx)) % 2 == shifted % 2; @/
    /@ assert bit_at(u416_val(a), bit_idx) == (u416_val(a) / pow2(bit_idx)) % 2; @/
  */
  return shifted % 2U;
}

/* ---- Modular addition, subtraction, negation ---- */

bp384_fe_t bp384_fe_add(bp384_fe_t a, bp384_fe_t b) {
  bp384_fe_t p = BP384_P_INIT;
  bp384_fe_t s = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  bp384_fe_t d = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  uint64_t carry = 0ULL;

  /*@ ghost lemma_p_val(p); */
  /*@ ghost lemma_pow2_32_consts(); */

  /*@
    loop invariant 0 <= i <= 12;
    loop invariant 0 <= carry <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(s, i) < pow2_32(i);
    loop invariant fe_val_prefix(s, i) + carry * pow2_32(i) == fe_val_prefix(a, i) + fe_val_prefix(b, i);
    loop assigns i, carry, s;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_fe_t prev = s; */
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
    loop invariant 0 <= i <= 12;
    loop invariant 0 <= borrow <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(d, i) < pow2_32(i);
    loop invariant fe_val_prefix(d, i) - borrow * pow2_32(i) == fe_val_prefix(s, i) - fe_val_prefix(p, i);
    loop assigns i, borrow, d;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_fe_t prev = d; */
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

  /*@ assert fe_val(d) + (carry - borrow) * BP384_R_VAL == fe_val(a) + fe_val(b) - BP384_MOD; */
  uint32_t use_sub = (carry >= borrow) ? 1U : 0U;
  /*@ assert use_sub == 1 ==> carry == borrow && fe_val(d) == fe_val(a) + fe_val(b) - BP384_MOD; */
  /*@ assert use_sub == 0 ==> carry == 0 && fe_val(s) == fe_val(a) + fe_val(b) && fe_val(s) < BP384_MOD; */
  return fe_select_raw(s, d, use_sub);
}

bp384_fe_t bp384_fe_sub(bp384_fe_t a, bp384_fe_t b) {
  bp384_fe_t p = BP384_P_INIT;
  bp384_fe_t d = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  bp384_fe_t dp = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  uint64_t borrow = 0ULL;

  /*@ ghost lemma_p_val(p); */
  /*@ ghost lemma_pow2_32_consts(); */

  /*@
    loop invariant 0 <= i <= 12;
    loop invariant 0 <= borrow <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(d, i) < pow2_32(i);
    loop invariant fe_val_prefix(d, i) - borrow * pow2_32(i) == fe_val_prefix(a, i) - fe_val_prefix(b, i);
    loop assigns i, borrow, d;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_fe_t prev = d; */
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
    loop invariant 0 <= i <= 12;
    loop invariant 0 <= carry <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(dp, i) < pow2_32(i);
    loop invariant fe_val_prefix(dp, i) + carry * pow2_32(i) == fe_val_prefix(d, i) + fe_val_prefix(p, i);
    loop assigns i, carry, dp;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_fe_t prev = dp; */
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

  /*@ assert borrow == 0 ==> fe_val(d) == fe_val(a) - fe_val(b) && 0 <= fe_val(d) < BP384_MOD; */
  /*@ assert borrow == 1 ==> carry == 1 && fe_val(dp) == fe_val(a) - fe_val(b) + BP384_MOD && 0 <= fe_val(dp) < BP384_MOD; */
  return fe_select_raw(d, dp, (uint32_t)borrow);
}

bp384_fe_t bp384_fe_neg(bp384_fe_t a) {
  bp384_fe_t z = bp384_fe_zero();
  return bp384_fe_sub(z, a);
}

/* ---- Uniform CIOS Montgomery multiplication over F_p ---- */

/*@
  requires p0 == 0x3107ec53U;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures ((integer)\result * (integer)p0 + (integer)t0) % 4294967296 == 0;
*/
static uint32_t fe_mont_q(uint32_t t0, uint32_t p0) {
  (void)p0;
  uint64_t q_prod = (uint64_t)t0 * (uint64_t)BP384_P_M0INV;
  uint32_t q = (uint32_t)(q_prod % 4294967296ULL);
  /*@ assert (integer)p0 * (integer)BP384_P_M0INV + 1 == 753903421 * 4294967296; */
  /*@ assert q == q_prod % 4294967296; */
  /*@ assert \let q_div = q_prod / 4294967296;
             q == (integer)t0 * (integer)BP384_P_M0INV - q_div * 4294967296; */
  /*@ assert \let q_div = q_prod / 4294967296;
             (integer)q * (integer)p0 + (integer)t0 ==
               ((integer)t0 * 753903421 - q_div * (integer)p0) * 4294967296; */
  return q;
}

bp384_fe_t bp384_fe_mont_mul(bp384_fe_t a, bp384_fe_t b) {
  bp384_fe_t p = BP384_P_INIT;
  bp384_u416_t t = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  /*@ ghost lemma_p_val(p); */
  /*@ ghost lemma_pow2_32_consts(); */
  /*@ ghost bp384_fe_t q_acc = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } }; */
  /*@ assert 0 <= fe_val(b) < BP384_MOD; */

  /*@
    loop invariant 0 <= i <= 12;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(a, i) < pow2_32(i);
    loop invariant 0 <= fe_val_prefix(q_acc, i) < pow2_32(i);
    loop invariant 0 <= t.w[12] <= 1;
    loop invariant 0 <= u416_val(t) < 2 * BP384_MOD;
    loop invariant u416_val(t) * pow2_32(i) == fe_val_prefix(a, i) * fe_val(b) + fe_val_prefix(q_acc, i) * BP384_MOD;
    loop assigns i, t, q_acc;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_u416_t t_start = t; */
    bp384_u448_t p1 = fe_cios_pass1(t, a.w[i], b);
    uint32_t t0 = p1.t.w[0];
    uint32_t q = fe_mont_q(t0, p.w[0]);
    t = fe_cios_pass2(p1.t, p1.top, q, p);
    /*@ assert 4294967296 * u416_val(t) ==
               u416_val(t_start) + a.w[i] * fe_val(b) + q * BP384_MOD; */
    /*@ ghost
      bp384_fe_t prev_q = q_acc;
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
    /*@ assert u416_val(t) * pow2_32(i + 1) == (4294967296 * u416_val(t)) * pow2_32(i); */
    /*@ assert cong_box(4294967296 * u416_val(t), u416_val(t_start) + a.w[i] * fe_val(b) + q * BP384_MOD, pow2_32(i)) == 0; */
    /*@ assert (u416_val(t_start) + a.w[i] * fe_val(b) + q * BP384_MOD) * pow2_32(i) ==
               u416_val(t_start) * pow2_32(i) + (a.w[i] * pow2_32(i)) * fe_val(b) + (q * pow2_32(i)) * BP384_MOD; */
    /*@ assert fe_val_prefix(a, i + 1) * fe_val(b) ==
               fe_val_prefix(a, i) * fe_val(b) + (a.w[i] * pow2_32(i)) * fe_val(b); */
    /*@ assert fe_val_prefix(q_acc, i + 1) * BP384_MOD ==
               fe_val_prefix(q_acc, i) * BP384_MOD + (q * pow2_32(i)) * BP384_MOD; */
    /*@ assert u416_val(t) * pow2_32(i + 1) ==
               fe_val_prefix(a, i + 1) * fe_val(b) + fe_val_prefix(q_acc, i + 1) * BP384_MOD; */
    /*@ assert mul_box((pow2_32(i + 1) - 1) - fe_val_prefix(a, i + 1), fe_val(b)) >= 0; */
    /*@ assert mul_box(pow2_32(i + 1) - 1, (BP384_MOD - 1) - fe_val(b)) >= 0; */
    /*@ assert fe_val_prefix(a, i + 1) * fe_val(b) <= (pow2_32(i + 1) - 1) * (BP384_MOD - 1); */
    /*@ assert mul_box((pow2_32(i + 1) - 1) - fe_val_prefix(q_acc, i + 1), BP384_MOD) >= 0; */
    /*@ assert fe_val_prefix(q_acc, i + 1) * BP384_MOD <= (pow2_32(i + 1) - 1) * BP384_MOD; */
    /*@ assert (pow2_32(i + 1) - 1) * (BP384_MOD - 1) + (pow2_32(i + 1) - 1) * BP384_MOD < (2 * BP384_MOD) * pow2_32(i + 1); */
    /*@ assert u416_val(t) * pow2_32(i + 1) < (2 * BP384_MOD) * pow2_32(i + 1); */
    /*@ assert u416_val(t) >= 2 * BP384_MOD ==> mul_box(u416_val(t) - 2 * BP384_MOD, pow2_32(i + 1)) >= 0; */
    /*@ assert u416_val(t) < 2 * BP384_MOD; */
    /*@ assert u416_val(t) == u416_val_prefix(t, 12) + t.w[12] * BP384_R_VAL; */
    /*@ assert t.w[12] <= 1; */
  }

  bp384_fe_t low_fe = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  bp384_fe_t sub_fe = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  uint64_t borrow = 0ULL;
  /*@
    loop invariant 0 <= j <= 12;
    loop invariant 0 <= borrow <= 1;
    loop invariant pow2_32(j) >= 1;
    loop invariant 0 <= fe_val_prefix(low_fe, j) < pow2_32(j);
    loop invariant 0 <= fe_val_prefix(sub_fe, j) < pow2_32(j);
    loop invariant fe_val_prefix(low_fe, j) == u416_val_prefix(t, j);
    loop invariant fe_val_prefix(sub_fe, j) - borrow * pow2_32(j) ==
                   fe_val_prefix(low_fe, j) - fe_val_prefix(p, j);
    loop assigns j, borrow, low_fe, sub_fe;
    loop variant 12 - j;
  */
  for (int j = 0; j < 12; j++) {
    /*@ ghost bp384_fe_t prev_low = low_fe; */
    /*@ ghost bp384_fe_t prev_sub = sub_fe; */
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
    /*@ assert u416_val_prefix(t, j + 1) == u416_val_prefix(t, j) + t.w[j] * pow2_32(j); */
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

  /*@ assert u416_val(t) == fe_val(low_fe) + t.w[12] * BP384_R_VAL; */
  /*@ assert fe_val(sub_fe) + (t.w[12] - borrow) * BP384_R_VAL == u416_val(t) - BP384_MOD; */
  uint32_t use_sub = ((uint64_t)t.w[12] >= borrow) ? 1U : 0U;
  /*@ assert use_sub == 1 ==> t.w[12] == borrow && fe_val(sub_fe) == u416_val(t) - BP384_MOD && 0 <= fe_val(sub_fe) < BP384_MOD; */
  /*@ assert use_sub == 0 ==> t.w[12] == 0 && fe_val(low_fe) == u416_val(t) && 0 <= fe_val(low_fe) < BP384_MOD; */
  bp384_fe_t res = fe_select_raw(low_fe, sub_fe, use_sub);

  /*@ assert BP384_R_VAL * BP384_P_RINV_VAL == 1 + BP384_P_K_RINV * BP384_MOD; */
  /*@ assert \let q_tot = (use_sub == 1) ? (fe_val(q_acc) - BP384_R_VAL) : fe_val(q_acc);
             fe_val(res) * BP384_R_VAL == fe_val(a) * fe_val(b) + q_tot * BP384_MOD; */
  /*@ assert \let q_tot = (use_sub == 1) ? (fe_val(q_acc) - BP384_R_VAL) : fe_val(q_acc);
             \let k_wit = fe_val(res) * BP384_P_K_RINV - q_tot * BP384_P_RINV_VAL;
             fe_val(a) * fe_val(b) * BP384_P_RINV_VAL == fe_val(res) + k_wit * BP384_MOD; */
  /*@ assert \let q_tot = (use_sub == 1) ? (fe_val(q_acc) - BP384_R_VAL) : fe_val(q_acc);
             \let k_wit = fe_val(res) * BP384_P_K_RINV - q_tot * BP384_P_RINV_VAL;
             \let prod = fe_val(a) * fe_val(b) * BP384_P_RINV_VAL;
             (prod / BP384_MOD - k_wit) * BP384_MOD == fe_val(res) - (prod % BP384_MOD); */
  /*@ assert \let q_tot = (use_sub == 1) ? (fe_val(q_acc) - BP384_R_VAL) : fe_val(q_acc);
             \let k_wit = fe_val(res) * BP384_P_K_RINV - q_tot * BP384_P_RINV_VAL;
             \let prod = fe_val(a) * fe_val(b) * BP384_P_RINV_VAL;
             prod / BP384_MOD == k_wit; */
  /*@ assert (fe_val(a) * fe_val(b) * BP384_P_RINV_VAL) % BP384_MOD == fe_val(res); */
  return res;
}

bp384_fe_t bp384_fe_mul(bp384_fe_t a, bp384_fe_t b) {
  bp384_fe_t r2 = BP384_P_R2_MOD_INIT;
  /*@ ghost lemma_p_r2_val(r2); */
  bp384_fe_t t = bp384_fe_mont_mul(a, b);
  bp384_fe_t res = bp384_fe_mont_mul(t, r2);
  /*@ assert BP384_R_VAL * BP384_R_VAL == BP384_P_R2_VAL + BP384_P_K_R2 * BP384_MOD; */
  /*@ assert BP384_R_VAL * BP384_P_RINV_VAL == 1 + BP384_P_K_RINV * BP384_MOD; */
  /*@ assert \let k_rinv2 = 2 * BP384_P_K_RINV + BP384_P_K_RINV * BP384_P_K_RINV * BP384_MOD;
             (BP384_R_VAL * BP384_P_RINV_VAL) * (BP384_R_VAL * BP384_P_RINV_VAL) == 1 + k_rinv2 * BP384_MOD; */
  /*@ assert \let k_rinv2 = 2 * BP384_P_K_RINV + BP384_P_K_RINV * BP384_P_K_RINV * BP384_MOD;
             \let k_prod = k_rinv2 - BP384_P_K_R2 * BP384_P_RINV_VAL * BP384_P_RINV_VAL;
             BP384_P_R2_VAL * BP384_P_RINV_VAL * BP384_P_RINV_VAL == 1 + k_prod * BP384_MOD; */
  /*@ assert \let ab = fe_val(a) * fe_val(b);
             \let q1 = (ab * BP384_P_RINV_VAL) / BP384_MOD;
             fe_val(t) == ab * BP384_P_RINV_VAL - q1 * BP384_MOD; */
  /*@ assert \let q2 = (fe_val(t) * BP384_P_R2_VAL * BP384_P_RINV_VAL) / BP384_MOD;
             fe_val(res) == fe_val(t) * BP384_P_R2_VAL * BP384_P_RINV_VAL - q2 * BP384_MOD; */
  /*@ assert \let ab = fe_val(a) * fe_val(b);
             \let q1 = (ab * BP384_P_RINV_VAL) / BP384_MOD;
             \let q2 = (fe_val(t) * BP384_P_R2_VAL * BP384_P_RINV_VAL) / BP384_MOD;
             \let k_rinv2 = 2 * BP384_P_K_RINV + BP384_P_K_RINV * BP384_P_K_RINV * BP384_MOD;
             \let k_prod = k_rinv2 - BP384_P_K_R2 * BP384_P_RINV_VAL * BP384_P_RINV_VAL;
             \let k_tot = q2 + q1 * BP384_P_R2_VAL * BP384_P_RINV_VAL - ab * k_prod;
             ab == fe_val(res) + k_tot * BP384_MOD; */
  /*@ assert \let ab = fe_val(a) * fe_val(b);
             \let q1 = (ab * BP384_P_RINV_VAL) / BP384_MOD;
             \let q2 = (fe_val(t) * BP384_P_R2_VAL * BP384_P_RINV_VAL) / BP384_MOD;
             \let k_rinv2 = 2 * BP384_P_K_RINV + BP384_P_K_RINV * BP384_P_K_RINV * BP384_MOD;
             \let k_prod = k_rinv2 - BP384_P_K_R2 * BP384_P_RINV_VAL * BP384_P_RINV_VAL;
             \let k_tot = q2 + q1 * BP384_P_R2_VAL * BP384_P_RINV_VAL - ab * k_prod;
             \let qq = ab / BP384_MOD;
             \let rr = ab % BP384_MOD;
             (qq - k_tot) * BP384_MOD == fe_val(res) - rr &&
             qq == k_tot &&
             rr == fe_val(res); */
  return res;
}

bp384_fe_t bp384_fe_sqr(bp384_fe_t a) {
  return bp384_fe_mul(a, a);
}

/* ---- Modular halving (division by 2 in F_p) ---- */

bp384_fe_t bp384_fe_div2(bp384_fe_t a) {
  bp384_fe_t p = BP384_P_INIT;
  bp384_fe_t sum_fe = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  bp384_fe_t res = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  uint32_t odd = bp384_fe_is_odd(a);
  uint32_t mask = 0U - odd;
  uint64_t carry = 0ULL;

  /*@ assert odd == 0 ==> mask == 0; */
  /*@ assert odd == 1 ==> mask == 4294967295; */
  /*@ ghost
    int ip = 1;
    /@
      loop invariant 1 <= ip <= 12;
      loop invariant pow2_32(ip) >= 1;
      loop invariant fe_val_prefix(a, ip) >= 0;
      loop invariant fe_val_prefix(a, ip) % 2 == a.w[0] % 2;
      loop assigns ip;
      loop variant 12 - ip;
    @/
    while (ip < 12) {
      /@ assert fe_val_prefix(a, ip + 1) == fe_val_prefix(a, ip) + a.w[ip] * pow2_32(ip); @/
      /@ assert pow2_32(ip) == 4294967296 * pow2_32(ip - 1); @/
      /@ assert fe_val_prefix(a, ip + 1) == fe_val_prefix(a, ip) + 2 * (a.w[ip] * 2147483648 * pow2_32(ip - 1)); @/
      ip++;
    }
  */
  /*@ assert a.w[0] % 2 == odd; */
  /*@ ghost lemma_p_val(p); */
  /*@ ghost lemma_pow2_32_consts(); */

  /*@
    loop invariant 0 <= i <= 12;
    loop invariant 0 <= carry <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant i >= 1 ==> sum_fe.w[0] % 2 == 0;
    loop invariant fe_val_prefix(sum_fe, i) + carry * pow2_32(i) ==
                   fe_val_prefix(a, i) + odd * fe_val_prefix(p, i);
    loop assigns i, carry, sum_fe;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_fe_t prev = sum_fe; */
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

  /*@ assert fe_val(sum_fe) + carry * BP384_R_VAL == fe_val(a) + odd * BP384_MOD; */
  /*@ assert sum_fe.w[0] % 2 == 0; */

  /*@
    loop invariant 0 <= i <= 12;
    loop invariant pow2_32(i) >= 1;
    loop invariant 2 * fe_val_prefix(res, i) ==
                   fe_val_prefix(sum_fe, i) +
                   ((i < 12) ? ((sum_fe.w[i] % 2) * pow2_32(i)) : (carry * BP384_R_VAL));
    loop assigns i, res;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_fe_t prev = res; */
    uint32_t next_bit = (i + 1 < 12) ? (sum_fe.w[i + 1] % 2U) : (uint32_t)carry;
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

  /*@ assert 2 * fe_val(res) == fe_val(a) + odd * BP384_MOD; */
  return res;
}

/* ---- Binary square-and-multiply Fermat inversion (matches FP_Pow_bits) ---- */

bp384_fe_t bp384_fe_inv(bp384_fe_t a) {
  bp384_fe_t pm2 = BP384_PM2_INIT;
  bp384_fe_t acc = bp384_fe_one();
  /*@ ghost
    lemma_pow2_32_consts();
    lemma_pow2_384();
    /@ assert pow2(384) == BP384_R_VAL; @/
    /@ assert fe_val_prefix(pm2, 1) == pm2.w[0]; @/
    /@ assert fe_val_prefix(pm2, 2) == fe_val_prefix(pm2, 1) + pm2.w[1] * pow2_32(1); @/
    /@ assert fe_val_prefix(pm2, 3) == fe_val_prefix(pm2, 2) + pm2.w[2] * pow2_32(2); @/
    /@ assert fe_val_prefix(pm2, 4) == fe_val_prefix(pm2, 3) + pm2.w[3] * pow2_32(3); @/
    /@ assert fe_val_prefix(pm2, 5) == fe_val_prefix(pm2, 4) + pm2.w[4] * pow2_32(4); @/
    /@ assert fe_val_prefix(pm2, 6) == fe_val_prefix(pm2, 5) + pm2.w[5] * pow2_32(5); @/
    /@ assert fe_val_prefix(pm2, 7) == fe_val_prefix(pm2, 6) + pm2.w[6] * pow2_32(6); @/
    /@ assert fe_val_prefix(pm2, 8) == fe_val_prefix(pm2, 7) + pm2.w[7] * pow2_32(7); @/
    /@ assert fe_val_prefix(pm2, 9) == fe_val_prefix(pm2, 8) + pm2.w[8] * pow2_32(8); @/
    /@ assert fe_val_prefix(pm2, 10) == fe_val_prefix(pm2, 9) + pm2.w[9] * pow2_32(9); @/
    /@ assert fe_val_prefix(pm2, 11) == fe_val_prefix(pm2, 10) + pm2.w[10] * pow2_32(10); @/
    /@ assert fe_val_prefix(pm2, 12) == fe_val_prefix(pm2, 11) + pm2.w[11] * pow2_32(11); @/
    /@ assert fe_val(pm2) == BP384_MOD - 2; @/
  */

  /*@
    loop invariant 0 <= k <= 384;
    loop invariant pow2(384 - k) >= 1;
    loop invariant fe_valid(acc);
    loop invariant fe_val(acc) == FP_Pow_bits(fe_val(a), (BP384_MOD - 2) / pow2(384 - k), k);
    loop assigns k, acc;
    loop variant 384 - k;
  */
  for (int k = 0; k < 384; k++) {
    uint32_t bit = bp384_fe_get_bit(pm2, (uint32_t)(383 - k));
    bp384_fe_t sq = bp384_fe_sqr(acc);
    bp384_fe_t mul = bp384_fe_mul(sq, a);
    acc = bp384_fe_cmov(sq, mul, bit);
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
      /@ assert \let p2_next = pow2(383 - k);
                \let e_cur = (BP384_MOD - 2) / pow2(384 - k);
                \let rem_prev = (BP384_MOD - 2) - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                e_cur >= 0 && 0 <= rem_prev - b_val * p2_next < p2_next &&
                (BP384_MOD - 2) == (2 * e_cur + b_val) * p2_next + (rem_prev - b_val * p2_next); @/
      /@ assert \let p2_next = pow2(383 - k);
                \let e_cur = (BP384_MOD - 2) / pow2(384 - k);
                \let rem_prev = (BP384_MOD - 2) - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                \let q1 = (BP384_MOD - 2) / p2_next;
                \let r_d = (BP384_MOD - 2) % p2_next;
                \let q2 = 2 * e_cur + b_val;
                0 <= r_d < p2_next && (q1 - q2) * p2_next == (rem_prev - b_val * p2_next) - r_d; @/
      /@ assert \let p2_next = pow2(383 - k);
                \let e_cur = (BP384_MOD - 2) / pow2(384 - k);
                \let rem_prev = (BP384_MOD - 2) - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                \let q1 = (BP384_MOD - 2) / p2_next;
                \let q2 = 2 * e_cur + b_val;
                q1 >= q2 + 1 ==> mul_box(q1 - q2 - 1, p2_next) >= 0; @/
      /@ assert \let p2_next = pow2(383 - k);
                \let e_cur = (BP384_MOD - 2) / pow2(384 - k);
                \let rem_prev = (BP384_MOD - 2) - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                \let q1 = (BP384_MOD - 2) / p2_next;
                \let q2 = 2 * e_cur + b_val;
                q1 <= q2 - 1 ==> mul_box(q2 - q1 - 1, p2_next) >= 0; @/
      /@ assert \let p2_next = pow2(383 - k);
                \let e_cur = (BP384_MOD - 2) / pow2(384 - k);
                \let rem_prev = (BP384_MOD - 2) - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                (BP384_MOD - 2) / p2_next == 2 * e_cur + b_val; @/
      /@ assert ((BP384_MOD - 2) / pow2(383 - k)) / 2 == (BP384_MOD - 2) / pow2(384 - k); @/
      /@ assert bit == ((BP384_MOD - 2) / pow2(383 - k)) % 2; @/
      /@
        assert \let e_next = (BP384_MOD - 2) / pow2(383 - k);
               FP_Pow_bits(fe_val(a), e_next, k + 1) ==
                 ((e_next % 2 == 1)
                    ? FP_Mul(FP_Sqr(FP_Pow_bits(fe_val(a), e_next / 2, k)), fe_val(a))
                    : FP_Sqr(FP_Pow_bits(fe_val(a), e_next / 2, k)));
      @/
    */
  }
  return acc;
}

/* ---- Binary square-and-multiply modular square root (382-bit (p + 1) / 4) ---- */

bp384_fe_t bp384_fe_mod_sqrt(bp384_fe_t c) {
  bp384_fe_t exp = BP384_SQRT_EXP_INIT;
  bp384_fe_t acc = bp384_fe_one();
  /*@ ghost
    lemma_pow2_32_consts();
    lemma_pow2_384();
    /@ assert fe_val_prefix(exp, 1) == exp.w[0]; @/
    /@ assert fe_val_prefix(exp, 2) == fe_val_prefix(exp, 1) + exp.w[1] * pow2_32(1); @/
    /@ assert fe_val_prefix(exp, 3) == fe_val_prefix(exp, 2) + exp.w[2] * pow2_32(2); @/
    /@ assert fe_val_prefix(exp, 4) == fe_val_prefix(exp, 3) + exp.w[3] * pow2_32(3); @/
    /@ assert fe_val_prefix(exp, 5) == fe_val_prefix(exp, 4) + exp.w[4] * pow2_32(4); @/
    /@ assert fe_val_prefix(exp, 6) == fe_val_prefix(exp, 5) + exp.w[5] * pow2_32(5); @/
    /@ assert fe_val_prefix(exp, 7) == fe_val_prefix(exp, 6) + exp.w[6] * pow2_32(6); @/
    /@ assert fe_val_prefix(exp, 8) == fe_val_prefix(exp, 7) + exp.w[7] * pow2_32(7); @/
    /@ assert fe_val_prefix(exp, 9) == fe_val_prefix(exp, 8) + exp.w[8] * pow2_32(8); @/
    /@ assert fe_val_prefix(exp, 10) == fe_val_prefix(exp, 9) + exp.w[9] * pow2_32(9); @/
    /@ assert fe_val_prefix(exp, 11) == fe_val_prefix(exp, 10) + exp.w[10] * pow2_32(10); @/
    /@ assert fe_val_prefix(exp, 12) == fe_val_prefix(exp, 11) + exp.w[11] * pow2_32(11); @/
    /@ assert fe_val(exp) == BP384_SQRT_EXP; @/
    /@ assert BP384_SQRT_EXP / pow2(382) == 0; @/
  */

  /*@
    loop invariant 0 <= k <= 382;
    loop invariant pow2(382 - k) >= 1;
    loop invariant fe_valid(acc);
    loop invariant fe_val(acc) == FP_Pow_bits(fe_val(c), BP384_SQRT_EXP / pow2(382 - k), k);
    loop assigns k, acc;
    loop variant 382 - k;
  */
  for (int k = 0; k < 382; k++) {
    uint32_t bit = bp384_fe_get_bit(exp, (uint32_t)(381 - k));
    bp384_fe_t sq = bp384_fe_sqr(acc);
    bp384_fe_t mul = bp384_fe_mul(sq, c);
    acc = bp384_fe_cmov(sq, mul, bit);
    /*@ ghost
      int tp = 0;
      /@
        loop invariant 0 <= tp <= 381 - k;
        loop invariant pow2(tp) >= 1;
        loop assigns tp;
        loop variant (381 - k) - tp;
      @/
      while (tp < 381 - k) {
        /@ assert pow2(tp + 1) == 2 * pow2(tp); @/
        tp++;
      }
      /@ assert pow2(382 - k) == 2 * pow2(381 - k); @/
      /@ assert \let p2_next = pow2(381 - k);
                \let e_cur = BP384_SQRT_EXP / pow2(382 - k);
                \let rem_prev = BP384_SQRT_EXP - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                e_cur >= 0 && 0 <= rem_prev - b_val * p2_next < p2_next &&
                BP384_SQRT_EXP == (2 * e_cur + b_val) * p2_next + (rem_prev - b_val * p2_next); @/
      /@ assert \let p2_next = pow2(381 - k);
                \let e_cur = BP384_SQRT_EXP / pow2(382 - k);
                \let rem_prev = BP384_SQRT_EXP - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                \let q1 = BP384_SQRT_EXP / p2_next;
                \let r_d = BP384_SQRT_EXP % p2_next;
                \let q2 = 2 * e_cur + b_val;
                0 <= r_d < p2_next && (q1 - q2) * p2_next == (rem_prev - b_val * p2_next) - r_d; @/
      /@ assert \let p2_next = pow2(381 - k);
                \let e_cur = BP384_SQRT_EXP / pow2(382 - k);
                \let rem_prev = BP384_SQRT_EXP - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                \let q1 = BP384_SQRT_EXP / p2_next;
                \let q2 = 2 * e_cur + b_val;
                q1 >= q2 + 1 ==> mul_box(q1 - q2 - 1, p2_next) >= 0; @/
      /@ assert \let p2_next = pow2(381 - k);
                \let e_cur = BP384_SQRT_EXP / pow2(382 - k);
                \let rem_prev = BP384_SQRT_EXP - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                \let q1 = BP384_SQRT_EXP / p2_next;
                \let q2 = 2 * e_cur + b_val;
                q1 <= q2 - 1 ==> mul_box(q2 - q1 - 1, p2_next) >= 0; @/
      /@ assert \let p2_next = pow2(381 - k);
                \let e_cur = BP384_SQRT_EXP / pow2(382 - k);
                \let rem_prev = BP384_SQRT_EXP - e_cur * (2 * p2_next);
                \let b_val = (rem_prev >= p2_next) ? 1 : 0;
                BP384_SQRT_EXP / p2_next == 2 * e_cur + b_val; @/
      /@ assert (BP384_SQRT_EXP / pow2(381 - k)) / 2 == BP384_SQRT_EXP / pow2(382 - k); @/
      /@ assert bit == (BP384_SQRT_EXP / pow2(381 - k)) % 2; @/
      /@
        assert \let e_next = BP384_SQRT_EXP / pow2(381 - k);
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

bp384_fe_t bp384_fe_cmov(bp384_fe_t a, bp384_fe_t b, uint32_t cond) {
  return fe_select_raw(a, b, cond);
}

/* ---- Big-endian 48-byte serialization ---- */

bp384_fe_t bp384_fe_from_bytes_raw(bp384_bytes48_t in) {
  bp384_fe_t s = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };
  /*@ ghost lemma_pow2_32_consts(); */

  /*@
    loop invariant 0 <= i <= 12;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(s, i) < pow2_32(i);
    loop invariant bytes48_val(in) == bytes48_val_prefix(in, 48 - 4 * i) * pow2_32(i) + fe_val_prefix(s, i);
    loop assigns i, s;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_fe_t prev = s; */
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
    /*@ assert bytes48_val_prefix(in, base + 4) * pow2_32(i) ==
               bytes48_val_prefix(in, base) * pow2_32(i + 1) + w * pow2_32(i); */
  }
  /*@ assert fe_val(s) == bytes48_val(in); */
  return s;
}

bp384_fe_t bp384_fe_from_bytes(bp384_bytes48_t in) {
  bp384_fe_t p = BP384_P_INIT;
  bp384_fe_t s = bp384_fe_from_bytes_raw(in);
  bp384_fe_t d = { { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U } };

  /*@ ghost lemma_p_val(p); */
  /*@ ghost lemma_pow2_32_consts(); */

  uint64_t borrow = 0ULL;
  /*@
    loop invariant 0 <= i <= 12;
    loop invariant 0 <= borrow <= 1;
    loop invariant pow2_32(i) >= 1;
    loop invariant 0 <= fe_val_prefix(d, i) < pow2_32(i);
    loop invariant fe_val_prefix(d, i) - borrow * pow2_32(i) == fe_val_prefix(s, i) - fe_val_prefix(p, i);
    loop assigns i, borrow, d;
    loop variant 12 - i;
  */
  for (int i = 0; i < 12; i++) {
    /*@ ghost bp384_fe_t prev = d; */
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
  /*@ assert use_sub == 1 ==> fe_val(d) == fe_val(s) - BP384_MOD && 0 <= fe_val(d) < BP384_MOD; */
  /*@ assert use_sub == 0 ==> 0 <= fe_val(s) < BP384_MOD; */
  return fe_select_raw(s, d, use_sub);
}

bp384_bytes48_t bp384_fe_to_bytes(bp384_fe_t a) {
  bp384_bytes48_t out = { {
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U
  } };
  /*@ ghost lemma_pow2_32_consts(); */

  /*@
    loop invariant 0 <= j <= 12;
    loop invariant pow2_32(12 - j) >= 1;
    loop invariant fe_val(a) == bytes48_val_prefix(out, 4 * j) * pow2_32(12 - j) + fe_val_prefix(a, 12 - j);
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
    /*@ assert fe_val_prefix(a, 12 - j) == fe_val_prefix(a, 11 - j) + a.w[11 - j] * pow2_32(11 - j); */
    /*@ assert pow2_32(12 - j) == 4294967296 * pow2_32(11 - j); */
    /*@ assert bytes48_val_prefix(out, 4 * j) * pow2_32(12 - j) ==
               (bytes48_val_prefix(out, 4 * j) * 4294967296) * pow2_32(11 - j); */
  }
  return out;
}
