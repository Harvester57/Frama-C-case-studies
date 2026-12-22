/* Closed, zero-axiom ACSL specification for brainpoolP256r1 Layer 1
 * field (F_p) and scalar (F_n) arithmetic.
 *
 * Standards:
 *   - RFC 5639 Section 3.4 (brainpoolP256r1)
 *   - BSI TR-03111 Version 2.10 (2018-06-01), Sections 3.2.1, 3.2.2, 4.1.3, 4.2.2
 *
 * Zero axioms, zero uninterpreted symbols, zero nested C comments inside ACSL.
 */
#ifndef BP256_FIELD_SPEC_H
#define BP256_FIELD_SPEC_H

#include "bp256_types.h"

/*@
  // brainpoolP256r1 mathematical domain constants (exact decimal literals)
  logic integer BP256_MOD =
    76884956397045344220809746629001649093037950200943055203735601445031516197751;

  logic integer N256_MOD =
    76884956397045344220809746629001649092737531784414529538755519063063536359079;

  logic integer BP256_A_VAL =
    56698187605326110043627228396178346077120614539475214109386828188763884139993;

  logic integer BP256_B_VAL =
    17577232497321838841075697789794520262950426058923084567046852300633325438902;

  logic integer BP256_B3_VAL =
    52731697491965516523227093369383560788851278176769253701140556901899976316706;

  logic integer BP256_GX_VAL =
    63243729749562333355292243550312970334778175571054726587095381623627144114786;

  logic integer BP256_GY_VAL =
    38218615093753523893122277964030810387585405539772602581557831887485717997975;

  logic integer BP256_SQRT_EXP =
    19221239099261336055202436657250412273259487550235763800933900361257879049438;

  // Radix and Montgomery Bezout witness constants (R = 2^256)
  logic integer BP256_R_VAL =
    115792089237316195423570985008687907853269984665640564039457584007913129639936;

  logic integer BP256_POW2_252 =
    7237005577332262213973186563042994240829374041602535252466099000494570602496;

  logic integer BP256_P_R2_VAL =
    32156023942637025802416326150350294763201129674314193653954843699886174919532;

  logic integer BP256_P_RINV_VAL =
    65852420663605644901734997783807806055610561339092913539307758511636918676198;

  logic integer BP256_P_K_R2 =
    174387923961388282544796128030122301613519952162626652983249816104974707383564;

  logic integer BP256_P_K_RINV =
    99176610448940081234239962604620387296694782240891269323188401864646672091577;

  logic integer BP256_N_R2_VAL =
    5042483004822901614874789568308983701303521148850175729145246489354481892518;

  logic integer BP256_N_RINV_VAL =
    17004526499804206167500431855266972408567603548881396709074877131595284923458;

  logic integer BP256_N_K_R2 =
    174387923961388282544796128030122301614201351313165684913003662805000631944982;

  logic integer BP256_N_K_RINV =
    25609556695792105329568841352745858137386889067322486274313983953959195512553;

  // Power-of-two helpers
  logic integer pow2(integer k) =
    (k <= 0) ? 1 : 2 * pow2(k - 1);

  logic integer pow2_32(integer k) =
    (k <= 0) ? 1 : 4294967296 * pow2_32(k - 1);

  logic integer bit_at(integer x, integer idx) =
    (idx < 0) ? 0 : ((x / pow2(idx)) % 2);

  // Value projections for little-endian 32-bit limbs and big-endian 32-byte strings
  logic integer fe_val_prefix(bp256_fe_t a, integer k) =
    (k <= 0) ? 0 : fe_val_prefix(a, k - 1) + a.w[k - 1] * pow2_32(k - 1);

  logic integer fe_val(bp256_fe_t a) = fe_val_prefix(a, 8);

  predicate fe_valid(bp256_fe_t a) = 0 <= fe_val(a) < BP256_MOD;

  logic integer sc_val_prefix(bp256_sc_t a, integer k) =
    (k <= 0) ? 0 : sc_val_prefix(a, k - 1) + a.w[k - 1] * pow2_32(k - 1);

  logic integer sc_val(bp256_sc_t a) = sc_val_prefix(a, 8);

  predicate sc_valid(bp256_sc_t a) = 0 <= sc_val(a) < N256_MOD;

  logic integer u288_val_prefix(bp256_u288_t a, integer k) =
    (k <= 0) ? 0 : u288_val_prefix(a, k - 1) + a.w[k - 1] * pow2_32(k - 1);

  logic integer u288_val(bp256_u288_t a) = u288_val_prefix(a, 9);

  logic integer bytes32_val_prefix(bp256_bytes32_t m, integer k) =
    (k <= 0) ? 0 : bytes32_val_prefix(m, k - 1) * 256 + m.b[k - 1];

  logic integer bytes32_val(bp256_bytes32_t m) = bytes32_val_prefix(m, 32);

  // Closed F_p arithmetic
  logic integer FP_Add(integer a, integer b) = (a + b) % BP256_MOD;
  logic integer FP_Sub(integer a, integer b) = ((a - b) % BP256_MOD + BP256_MOD) % BP256_MOD;
  logic integer FP_Neg(integer a) = (a % BP256_MOD == 0) ? 0 : (BP256_MOD - (a % BP256_MOD));
  logic integer FP_Mul(integer a, integer b) = (a * b) % BP256_MOD;
  logic integer FP_Sqr(integer a) = (a * a) % BP256_MOD;
  logic integer FP_Div2(integer a) = ((a % 2) == 0) ? (a / 2) : ((a + BP256_MOD) / 2);

  // MSB-to-LSB binary square-and-multiply (proved equal to a^(e mod 2^nbits) mod p in Rocq)
  logic integer FP_Pow_bits(integer a, integer e, integer nbits) =
    (nbits <= 0) ? 1 :
      (\let prev = FP_Pow_bits(a, e / 2, nbits - 1);
       \let sq = FP_Sqr(prev);
       ((e % 2) == 1) ? FP_Mul(sq, a) : sq);

  logic integer FP_Inv(integer a) = FP_Pow_bits(a, BP256_MOD - 2, 256);

  // Modular square root via 254-bit exponent (p + 1) / 4 (p == 3 mod 4)
  logic integer FP_ModSqrt(integer c) = FP_Pow_bits(c, BP256_SQRT_EXP, 254);

  // Closed F_n scalar arithmetic
  logic integer FN_Add(integer a, integer b) = (a + b) % N256_MOD;
  logic integer FN_Sub(integer a, integer b) = ((a - b) % N256_MOD + N256_MOD) % N256_MOD;
  logic integer FN_Mul(integer a, integer b) = (a * b) % N256_MOD;
  logic integer FN_Sqr(integer a) = (a * a) % N256_MOD;

  logic integer FN_Pow_bits(integer a, integer e, integer nbits) =
    (nbits <= 0) ? 1 :
      (\let prev = FN_Pow_bits(a, e / 2, nbits - 1);
       \let sq = FN_Sqr(prev);
       ((e % 2) == 1) ? FN_Mul(sq, a) : sq);

  logic integer FN_Inv(integer a) = FN_Pow_bits(a, N256_MOD - 2, 256);
*/

/* ---- Layer 1: F_p field operations (bp256_field.c) ---- */

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == 0;
*/
bp256_fe_t bp256_fe_zero(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == 1;
*/
bp256_fe_t bp256_fe_one(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == BP256_A_VAL;
*/
bp256_fe_t bp256_fe_a(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == BP256_B_VAL;
*/
bp256_fe_t bp256_fe_b(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == BP256_B3_VAL;
*/
bp256_fe_t bp256_fe_b3(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == BP256_GX_VAL;
*/
bp256_fe_t bp256_fe_gx(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == BP256_GY_VAL;
*/
bp256_fe_t bp256_fe_gy(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (fe_val(a) < BP256_MOD ? 1 : 0);
  ensures \result == 1 ==> fe_valid(a);
*/
uint32_t bp256_fe_is_canonical(bp256_fe_t a);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (fe_val(a) == 0 ? 1 : 0);
*/
uint32_t bp256_fe_is_zero(bp256_fe_t a);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (fe_val(a) == 1 ? 1 : 0);
*/
uint32_t bp256_fe_is_one(bp256_fe_t a);

/*@
  requires fe_valid(a);
  requires fe_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (fe_val(a) == fe_val(b) ? 1 : 0);
*/
uint32_t bp256_fe_eq(bp256_fe_t a, bp256_fe_t b);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (fe_val(a) % 2);
*/
uint32_t bp256_fe_is_odd(bp256_fe_t a);

/*@
  requires fe_valid(a);
  requires bit_idx < 258;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == bit_at(fe_val(a), bit_idx);
*/
uint32_t bp256_fe_get_bit(bp256_fe_t a, uint32_t bit_idx);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (fe_val(a) / BP256_POW2_252) % 16;
  ensures 0 <= \result < 16;
*/
uint32_t bp256_fe_top4_bits(bp256_fe_t a);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures u288_val(\result) == 3 * fe_val(a);
*/
bp256_u288_t bp256_fe_mul3(bp256_fe_t a);

/*@
  requires bit_idx < 258;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == bit_at(u288_val(a), bit_idx);
*/
uint32_t bp256_u288_get_bit(bp256_u288_t a, uint32_t bit_idx);

/*@
  requires fe_valid(a);
  requires fe_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Add(fe_val(a), fe_val(b));
*/
bp256_fe_t bp256_fe_add(bp256_fe_t a, bp256_fe_t b);

/*@
  requires fe_valid(a);
  requires fe_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Sub(fe_val(a), fe_val(b));
*/
bp256_fe_t bp256_fe_sub(bp256_fe_t a, bp256_fe_t b);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Neg(fe_val(a));
*/
bp256_fe_t bp256_fe_neg(bp256_fe_t a);

/*@
  requires fe_valid(a);
  requires fe_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == (fe_val(a) * fe_val(b) * BP256_P_RINV_VAL) % BP256_MOD;
*/
bp256_fe_t bp256_fe_mont_mul(bp256_fe_t a, bp256_fe_t b);

/*@
  requires fe_valid(a);
  requires fe_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Mul(fe_val(a), fe_val(b));
*/
bp256_fe_t bp256_fe_mul(bp256_fe_t a, bp256_fe_t b);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Sqr(fe_val(a));
*/
bp256_fe_t bp256_fe_sqr(bp256_fe_t a);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Div2(fe_val(a));
  ensures (2 * fe_val(\result)) % BP256_MOD == fe_val(a);
*/
bp256_fe_t bp256_fe_div2(bp256_fe_t a);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Inv(fe_val(a));
*/
bp256_fe_t bp256_fe_inv(bp256_fe_t a);

/*@
  requires fe_valid(c);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_ModSqrt(fe_val(c));
*/
bp256_fe_t bp256_fe_mod_sqrt(bp256_fe_t c);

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
bp256_fe_t bp256_fe_cmov(bp256_fe_t a, bp256_fe_t b, uint32_t cond);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == bytes32_val(in) % BP256_MOD;
*/
bp256_fe_t bp256_fe_from_bytes(bp256_bytes32_t in);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures 0 <= fe_val(\result) < BP256_R_VAL;
  ensures fe_val(\result) == bytes32_val(in);
*/
bp256_fe_t bp256_fe_from_bytes_raw(bp256_bytes32_t in);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures bytes32_val(\result) == fe_val(a);
*/
bp256_bytes32_t bp256_fe_to_bytes(bp256_fe_t a);

/* ---- Layer 1: F_n scalar operations (bp256_scalar.c) ---- */

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == 0;
*/
bp256_sc_t bp256_sc_zero(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == 1;
*/
bp256_sc_t bp256_sc_one(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (sc_val(a) < N256_MOD ? 1 : 0);
  ensures \result == 1 ==> sc_valid(a);
*/
uint32_t bp256_sc_is_canonical(bp256_sc_t a);

/*@
  requires sc_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (sc_val(a) == 0 ? 1 : 0);
*/
uint32_t bp256_sc_is_zero(bp256_sc_t a);

/*@
  requires sc_valid(a);
  requires sc_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (sc_val(a) == sc_val(b) ? 1 : 0);
*/
uint32_t bp256_sc_eq(bp256_sc_t a, bp256_sc_t b);

/*@
  requires sc_valid(a);
  requires sc_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == FN_Add(sc_val(a), sc_val(b));
*/
bp256_sc_t bp256_sc_add(bp256_sc_t a, bp256_sc_t b);

/*@
  requires sc_valid(a);
  requires sc_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == FN_Sub(sc_val(a), sc_val(b));
*/
bp256_sc_t bp256_sc_sub(bp256_sc_t a, bp256_sc_t b);

/*@
  requires sc_valid(a);
  requires sc_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == (sc_val(a) * sc_val(b) * BP256_N_RINV_VAL) % N256_MOD;
*/
bp256_sc_t bp256_sc_mont_mul(bp256_sc_t a, bp256_sc_t b);

/*@
  requires sc_valid(a);
  requires sc_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == FN_Mul(sc_val(a), sc_val(b));
*/
bp256_sc_t bp256_sc_mul(bp256_sc_t a, bp256_sc_t b);

/*@
  requires sc_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == FN_Sqr(sc_val(a));
*/
bp256_sc_t bp256_sc_sqr(bp256_sc_t a);

/*@
  requires sc_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == FN_Inv(sc_val(a));
*/
bp256_sc_t bp256_sc_inv(bp256_sc_t a);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == bytes32_val(in) % N256_MOD;
*/
bp256_sc_t bp256_sc_from_bytes_mod_n(bp256_bytes32_t in);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures 0 <= sc_val(\result) < BP256_R_VAL;
  ensures sc_val(\result) == bytes32_val(in);
*/
bp256_sc_t bp256_sc_from_bytes_raw(bp256_bytes32_t in);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == fe_val(a) % N256_MOD;
*/
bp256_sc_t bp256_sc_from_fe_mod_n(bp256_fe_t a);

/*@
  requires sc_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == sc_val(a);
*/
bp256_fe_t bp256_sc_to_fe(bp256_sc_t a);

/*@
  requires sc_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures bytes32_val(\result) == sc_val(a);
*/
bp256_bytes32_t bp256_sc_to_bytes(bp256_sc_t a);

#endif
