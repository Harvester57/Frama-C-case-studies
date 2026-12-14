/* Closed, zero-axiom ACSL specification for NIST P-384 Layer 1 field (F_p)
 * and scalar (F_n) arithmetic.
 *
 * Pinned reference: NationalSecurityAgency/Foundation@main
 *   commit 470fd9bf109e5d6efe4d721bc1da618d67642bc9
 *   algorithms/ECDSA/p384.cry
 *
 * Zero axioms, zero uninterpreted symbols, zero nested C comments inside ACSL.
 */
#ifndef P384_FIELD_SPEC_H
#define P384_FIELD_SPEC_H

#include "p384_types.h"

/*@
  // NIST P-384 mathematical domain constants (exact decimal literals matching p384.cry)
  logic integer P384_MOD =
    39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319;

  logic integer N384_MOD =
    39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643;

  logic integer P384_B_VAL =
    27580193559959705877849011840389048093056905856361568521428707301988689241309860865136260764883745107765439761230575;

  logic integer P384_B3_VAL =
    3936568287090159208988955320879916669011239028153812228389535097474624180935841937314250118133359319573105337467087;

  logic integer P384_GX_VAL =
    26247035095799689268623156744566981891852923491109213387815615900925518854738050089022388053975719786650872476732087;

  logic integer P384_GY_VAL =
    8325710961489029985546751289520108179287853048861315594709205902480503199884419224438643760392947333078086511627871;

  logic integer P384_SQRT_EXP =
    9850501549098619803069760025035903451269934817616361666987073351061430442874217582261816522064734500465401743278080;

  // Radix and Montgomery Bezout witness constants (R = 2^384)
  logic integer P384_R_VAL =
    39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306816;

  logic integer P384_POW2_380 =
    2462625387274654950767440006258975862817483704404090416746768337765357610718575663213391640930307227550414249394176;

  logic integer P384_P_R2_VAL =
    115792089291236088764149366330485615516483229599873605960255493794524727083009;

  logic integer P384_P_RINV_VAL =
    183479889321925461653251752109332205360611897149516305954304919627392402791260477631193651879713439593005062;

  logic integer P384_P_K_R2 =
    39402006196394479212279040100143613805079739270465446667948293404245721771497550893781266421510893279751649007501313;

  logic integer P384_P_K_RINV =
    183479889321925461653251752109332205360611897149516305954304919627392402791262062194444675036228396293029889;

  logic integer P384_N_R2_VAL =
    1926889955270807207284364373743377144127886613064468223890781010531391223293594548775097723903321707631980877973929;

  logic integer P384_N_RINV_VAL =
    8213155180316830564023772752902517460134849974600554980379995049303147060140144611822562736815346652390458105321745;

  logic integer P384_N_K_R2 =
    39402006196394479212279040100143613805079739270465446667949681528863784143881157653429576201617536368058822326670989;

  logic integer P384_N_K_RINV =
    8213155180316830564023772752902517460134849974600554980380284397080032784934493329770855440631974914977521420196933;

  // Power-of-two helpers
  logic integer pow2(integer k) =
    (k <= 0) ? 1 : 2 * pow2(k - 1);

  logic integer pow2_32(integer k) =
    (k <= 0) ? 1 : 4294967296 * pow2_32(k - 1);

  logic integer bit_at(integer x, integer idx) =
    (idx < 0) ? 0 : ((x / pow2(idx)) % 2);

  // Value projections for little-endian 32-bit limbs and big-endian 48-byte strings
  logic integer fe_val_prefix(p384_fe_t a, integer k) =
    (k <= 0) ? 0 : fe_val_prefix(a, k - 1) + a.w[k - 1] * pow2_32(k - 1);

  logic integer fe_val(p384_fe_t a) = fe_val_prefix(a, 12);

  predicate fe_valid(p384_fe_t a) = 0 <= fe_val(a) < P384_MOD;

  logic integer sc_val_prefix(p384_sc_t a, integer k) =
    (k <= 0) ? 0 : sc_val_prefix(a, k - 1) + a.w[k - 1] * pow2_32(k - 1);

  logic integer sc_val(p384_sc_t a) = sc_val_prefix(a, 12);

  predicate sc_valid(p384_sc_t a) = 0 <= sc_val(a) < N384_MOD;

  logic integer u416_val_prefix(p384_u416_t a, integer k) =
    (k <= 0) ? 0 : u416_val_prefix(a, k - 1) + a.w[k - 1] * pow2_32(k - 1);

  logic integer u416_val(p384_u416_t a) = u416_val_prefix(a, 13);

  logic integer bytes48_val_prefix(p384_bytes48_t m, integer k) =
    (k <= 0) ? 0 : bytes48_val_prefix(m, k - 1) * 256 + m.b[k - 1];

  logic integer bytes48_val(p384_bytes48_t m) = bytes48_val_prefix(m, 48);

  // Closed F_p arithmetic
  logic integer FP_Add(integer a, integer b) = (a + b) % P384_MOD;
  logic integer FP_Sub(integer a, integer b) = ((a - b) % P384_MOD + P384_MOD) % P384_MOD;
  logic integer FP_Neg(integer a) = (a % P384_MOD == 0) ? 0 : (P384_MOD - (a % P384_MOD));
  logic integer FP_Mul(integer a, integer b) = (a * b) % P384_MOD;
  logic integer FP_Sqr(integer a) = (a * a) % P384_MOD;
  logic integer FP_Div2(integer a) = ((a % 2) == 0) ? (a / 2) : ((a + P384_MOD) / 2);

  logic integer FP_SqrN(integer a, integer n) =
    (n <= 0) ? (a % P384_MOD) : FP_Sqr(FP_SqrN(a, n - 1));

  // MSB-to-LSB binary square-and-multiply (proved equal to a^(e mod 2^nbits) mod p in Rocq)
  logic integer FP_Pow_bits(integer a, integer e, integer nbits) =
    (nbits <= 0) ? 1 :
      (\let prev = FP_Pow_bits(a, e / 2, nbits - 1);
       \let sq = FP_Sqr(prev);
       ((e % 2) == 1) ? FP_Mul(sq, a) : sq);

  logic integer FP_Inv(integer a) = FP_Pow_bits(a, P384_MOD - 2, 384);

  // Exact 16-step addition chain from Foundation p384.cry (proved equal to c^((p+1)/4) mod p in Rocq)
  logic integer FP_ModSqrt(integer c) =
    \let t1    = FP_Mul(FP_Sqr(c), c);
    \let t2    = FP_Mul(FP_SqrN(t1, 2), t1);
    \let t2_p  = FP_Mul(FP_Sqr(t2), c);
    \let t3    = FP_Mul(FP_SqrN(t2_p, 5), t2_p);
    \let t4    = FP_Mul(FP_SqrN(t3, 5), t2_p);
    \let t2_pp = FP_Mul(FP_SqrN(t4, 15), t4);
    \let t3_p  = FP_SqrN(t2_pp, 2);
    \let t1_p  = FP_Mul(t3_p, t1);
    \let t3_pp = FP_SqrN(t3_p, 28);
    \let t2_3p = FP_Mul(t2_pp, t3_pp);
    \let t3_3p = FP_Mul(FP_SqrN(t2_3p, 60), t2_3p);
    \let r     = FP_Mul(FP_SqrN(t3_3p, 120), t3_3p);
    \let r_p   = FP_Mul(FP_SqrN(r, 15), t4);
    \let r_pp  = FP_Mul(FP_SqrN(r_p, 33), t1_p);
    \let r_3p  = FP_Mul(FP_SqrN(r_pp, 64), c);
    FP_SqrN(r_3p, 30);

  // Closed F_n scalar arithmetic
  logic integer FN_Add(integer a, integer b) = (a + b) % N384_MOD;
  logic integer FN_Sub(integer a, integer b) = ((a - b) % N384_MOD + N384_MOD) % N384_MOD;
  logic integer FN_Mul(integer a, integer b) = (a * b) % N384_MOD;
  logic integer FN_Sqr(integer a) = (a * a) % N384_MOD;

  logic integer FN_Pow_bits(integer a, integer e, integer nbits) =
    (nbits <= 0) ? 1 :
      (\let prev = FN_Pow_bits(a, e / 2, nbits - 1);
       \let sq = FN_Sqr(prev);
       ((e % 2) == 1) ? FN_Mul(sq, a) : sq);

  logic integer FN_Inv(integer a) = FN_Pow_bits(a, N384_MOD - 2, 384);
*/

/* ---- Layer 1: F_p field operations (p384_field.c) ---- */

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == 0;
*/
p384_fe_t p384_fe_zero(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == 1;
*/
p384_fe_t p384_fe_one(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == P384_B_VAL;
*/
p384_fe_t p384_fe_b(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == P384_GX_VAL;
*/
p384_fe_t p384_fe_gx(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == P384_GY_VAL;
*/
p384_fe_t p384_fe_gy(void);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (fe_val(a) == 0 ? 1 : 0);
*/
uint32_t p384_fe_is_zero(p384_fe_t a);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (fe_val(a) == 1 ? 1 : 0);
*/
uint32_t p384_fe_is_one(p384_fe_t a);

/*@
  requires fe_valid(a);
  requires fe_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (fe_val(a) == fe_val(b) ? 1 : 0);
*/
uint32_t p384_fe_eq(p384_fe_t a, p384_fe_t b);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (fe_val(a) % 2);
*/
uint32_t p384_fe_is_odd(p384_fe_t a);

/*@
  requires fe_valid(a);
  requires bit_idx < 386;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == bit_at(fe_val(a), bit_idx);
*/
uint32_t p384_fe_get_bit(p384_fe_t a, uint32_t bit_idx);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (fe_val(a) / P384_POW2_380) % 16;
  ensures 0 <= \result < 16;
*/
uint32_t p384_fe_top4_bits(p384_fe_t a);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures u416_val(\result) == 3 * fe_val(a);
*/
p384_u416_t p384_fe_mul3(p384_fe_t a);

/*@
  requires bit_idx < 386;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == bit_at(u416_val(a), bit_idx);
*/
uint32_t p384_u416_get_bit(p384_u416_t a, uint32_t bit_idx);

/*@
  requires fe_valid(a);
  requires fe_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Add(fe_val(a), fe_val(b));
*/
p384_fe_t p384_fe_add(p384_fe_t a, p384_fe_t b);

/*@
  requires fe_valid(a);
  requires fe_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Sub(fe_val(a), fe_val(b));
*/
p384_fe_t p384_fe_sub(p384_fe_t a, p384_fe_t b);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Neg(fe_val(a));
*/
p384_fe_t p384_fe_neg(p384_fe_t a);

/*@
  requires fe_valid(a);
  requires fe_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == (fe_val(a) * fe_val(b) * P384_P_RINV_VAL) % P384_MOD;
*/
p384_fe_t p384_fe_mont_mul(p384_fe_t a, p384_fe_t b);

/*@
  requires fe_valid(a);
  requires fe_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Mul(fe_val(a), fe_val(b));
*/
p384_fe_t p384_fe_mul(p384_fe_t a, p384_fe_t b);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Sqr(fe_val(a));
*/
p384_fe_t p384_fe_sqr(p384_fe_t a);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Div2(fe_val(a));
  ensures (2 * fe_val(\result)) % P384_MOD == fe_val(a);
*/
p384_fe_t p384_fe_div2(p384_fe_t a);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Inv(fe_val(a));
*/
p384_fe_t p384_fe_inv(p384_fe_t a);

/*@
  requires fe_valid(c);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_ModSqrt(fe_val(c));
*/
p384_fe_t p384_fe_mod_sqrt(p384_fe_t c);

/*@
  requires fe_valid(a);
  requires fe_valid(b);
  requires cond == 0 || cond == 1;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == (cond == 0 ? fe_val(a) : fe_val(b));
*/
p384_fe_t p384_fe_cmov(p384_fe_t a, p384_fe_t b, uint32_t cond);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == bytes48_val(in) % P384_MOD;
*/
p384_fe_t p384_fe_from_bytes(p384_bytes48_t in);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures bytes48_val(\result) == fe_val(a);
*/
p384_bytes48_t p384_fe_to_bytes(p384_fe_t a);

/* ---- Layer 1: F_n scalar operations (p384_scalar.c) ---- */

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == 0;
*/
p384_sc_t p384_sc_zero(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == 1;
*/
p384_sc_t p384_sc_one(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (sc_val(a) < N384_MOD ? 1 : 0);
*/
uint32_t p384_sc_is_canonical(p384_sc_t a);

/*@
  requires sc_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (sc_val(a) == 0 ? 1 : 0);
*/
uint32_t p384_sc_is_zero(p384_sc_t a);

/*@
  requires sc_valid(a);
  requires sc_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (sc_val(a) == sc_val(b) ? 1 : 0);
*/
uint32_t p384_sc_eq(p384_sc_t a, p384_sc_t b);

/*@
  requires sc_valid(a);
  requires sc_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == FN_Add(sc_val(a), sc_val(b));
*/
p384_sc_t p384_sc_add(p384_sc_t a, p384_sc_t b);

/*@
  requires sc_valid(a);
  requires sc_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == FN_Sub(sc_val(a), sc_val(b));
*/
p384_sc_t p384_sc_sub(p384_sc_t a, p384_sc_t b);

/*@
  requires sc_valid(a);
  requires sc_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == (sc_val(a) * sc_val(b) * P384_N_RINV_VAL) % N384_MOD;
*/
p384_sc_t p384_sc_mont_mul(p384_sc_t a, p384_sc_t b);

/*@
  requires sc_valid(a);
  requires sc_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == FN_Mul(sc_val(a), sc_val(b));
*/
p384_sc_t p384_sc_mul(p384_sc_t a, p384_sc_t b);

/*@
  requires sc_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == FN_Sqr(sc_val(a));
*/
p384_sc_t p384_sc_sqr(p384_sc_t a);

/*@
  requires sc_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == FN_Inv(sc_val(a));
*/
p384_sc_t p384_sc_inv(p384_sc_t a);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == bytes48_val(in) % N384_MOD;
*/
p384_sc_t p384_sc_from_bytes_mod_n(p384_bytes48_t in);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == fe_val(a) % N384_MOD;
*/
p384_sc_t p384_sc_from_fe_mod_n(p384_fe_t a);

/*@
  requires sc_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == sc_val(a);
*/
p384_fe_t p384_sc_to_fe(p384_sc_t a);

/*@
  requires sc_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures bytes48_val(\result) == sc_val(a);
*/
p384_bytes48_t p384_sc_to_bytes(p384_sc_t a);

#endif
