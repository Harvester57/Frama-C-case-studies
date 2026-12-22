/* Closed, zero-axiom ACSL specification for brainpoolP384r1 Layer 1
 * field (F_p) and scalar (F_n) arithmetic.
 *
 * Standards:
 *   - RFC 5639 Section 3.6 (brainpoolP384r1)
 *   - BSI TR-03111 Version 2.10 (2018-06-01), Sections 3.2.1, 3.2.2, 4.1.3, 4.2.2
 *
 * Zero axioms, zero uninterpreted symbols, zero nested C comments inside ACSL.
 */
#ifndef BP384_FIELD_SPEC_H
#define BP384_FIELD_SPEC_H

#include "bp384_types.h"

/*@
  // brainpoolP384r1 mathematical domain constants (exact decimal literals)
  logic integer BP384_MOD =
    21659270770119316173069236842332604979796116387017648600081618503821089934025961822236561982844534088440708417973331;

  logic integer N384_MOD =
    21659270770119316173069236842332604979796116387017648600075645274821611501358515537962695117368903252229601718723941;

  logic integer BP384_A_VAL =
    19048979039598244295279281525021548448223459855185222892089532512446337024935426033638342846977861914875721218402342;

  logic integer BP384_B_VAL =
    717131854892629093329172042053689661426642816397448020844407951239049616491589607702456460799758882466071646850065;

  logic integer BP384_B3_VAL =
    2151395564677887279987516126161068984279928449192344062533223853717148849474768823107369382399276647398214940550195;

  logic integer BP384_GX_VAL =
    4480579927441533893329522230328287337018133311029754539518372936441756157459087304048546502931308754738349656551198;

  logic integer BP384_GY_VAL =
    21354446258743982691371413536748675410974765754620216137225614281636810686961198361153695003859088327367976229294869;

  logic integer BP384_SQRT_EXP =
    5414817692529829043267309210583151244949029096754412150020404625955272483506490455559140495711133522110177104493333;

  // Radix and Montgomery Bezout witness constants (R = 2^384)
  logic integer BP384_R_VAL =
    39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306816;

  logic integer BP384_POW2_380 =
    2462625387274654950767440006258975862817483704404090416746768337765357610718575663213391640930307227550414249394176;

  logic integer BP384_P_R2_VAL =
    8426440471245252633769813172389484433593266400767424894588335915141804636542574616064446312964430783135855739816926;

  logic integer BP384_P_RINV_VAL =
    13863646018646209333740892011039825732170258578848704784842119099035683993228015464974137323991566552638561297681390;

  logic integer BP384_P_K_R2 =
    71679148793990373731590786781896100257488405667764085377632650348952964405541657849751335463234859159261926358411030;

  logic integer BP384_P_K_RINV =
    25220399713776161924014693785453247331399057856173556582263767240224753146379659388829900702524733970655301341202469;

  logic integer BP384_N_R2_VAL =
    1986801507845286886203566920717649485092811053575553065844690747095357827509222646301575274579209779744251795938446;

  logic integer BP384_N_RINV_VAL =
    8180747216125201899248449645362794072309746807122277740672793307030568556289218293196694011376468042074383794125853;

  logic integer BP384_N_K_R2 =
    71679148793990373731590786781896100257488405667764085377652418141450617095734575511168294756305611528032712533680010;

  logic integer BP384_N_K_RINV =
    14882211683026408858121699497283207946135817995053800148294431094188026308984045564297373481422154952516908501810067;

  // Power-of-two helpers
  logic integer pow2(integer k) =
    (k <= 0) ? 1 : 2 * pow2(k - 1);

  logic integer pow2_32(integer k) =
    (k <= 0) ? 1 : 4294967296 * pow2_32(k - 1);

  logic integer bit_at(integer x, integer idx) =
    (idx < 0) ? 0 : ((x / pow2(idx)) % 2);

  // Value projections for little-endian 32-bit limbs and big-endian 48-byte strings
  logic integer fe_val_prefix(bp384_fe_t a, integer k) =
    (k <= 0) ? 0 : fe_val_prefix(a, k - 1) + a.w[k - 1] * pow2_32(k - 1);

  logic integer fe_val(bp384_fe_t a) = fe_val_prefix(a, 12);

  predicate fe_valid(bp384_fe_t a) = 0 <= fe_val(a) < BP384_MOD;

  logic integer sc_val_prefix(bp384_sc_t a, integer k) =
    (k <= 0) ? 0 : sc_val_prefix(a, k - 1) + a.w[k - 1] * pow2_32(k - 1);

  logic integer sc_val(bp384_sc_t a) = sc_val_prefix(a, 12);

  predicate sc_valid(bp384_sc_t a) = 0 <= sc_val(a) < N384_MOD;

  logic integer u416_val_prefix(bp384_u416_t a, integer k) =
    (k <= 0) ? 0 : u416_val_prefix(a, k - 1) + a.w[k - 1] * pow2_32(k - 1);

  logic integer u416_val(bp384_u416_t a) = u416_val_prefix(a, 13);

  logic integer bytes48_val_prefix(bp384_bytes48_t m, integer k) =
    (k <= 0) ? 0 : bytes48_val_prefix(m, k - 1) * 256 + m.b[k - 1];

  logic integer bytes48_val(bp384_bytes48_t m) = bytes48_val_prefix(m, 48);

  // Closed F_p arithmetic
  logic integer FP_Add(integer a, integer b) = (a + b) % BP384_MOD;
  logic integer FP_Sub(integer a, integer b) = ((a - b) % BP384_MOD + BP384_MOD) % BP384_MOD;
  logic integer FP_Neg(integer a) = (a % BP384_MOD == 0) ? 0 : (BP384_MOD - (a % BP384_MOD));
  logic integer FP_Mul(integer a, integer b) = (a * b) % BP384_MOD;
  logic integer FP_Sqr(integer a) = (a * a) % BP384_MOD;
  logic integer FP_Div2(integer a) = ((a % 2) == 0) ? (a / 2) : ((a + BP384_MOD) / 2);

  // MSB-to-LSB binary square-and-multiply (proved equal to a^(e mod 2^nbits) mod p in Rocq)
  logic integer FP_Pow_bits(integer a, integer e, integer nbits) =
    (nbits <= 0) ? 1 :
      (\let prev = FP_Pow_bits(a, e / 2, nbits - 1);
       \let sq = FP_Sqr(prev);
       ((e % 2) == 1) ? FP_Mul(sq, a) : sq);

  logic integer FP_Inv(integer a) = FP_Pow_bits(a, BP384_MOD - 2, 384);

  // Modular square root via 382-bit exponent (p + 1) / 4 (p == 3 mod 4)
  logic integer FP_ModSqrt(integer c) = FP_Pow_bits(c, BP384_SQRT_EXP, 382);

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

/* ---- Layer 1: F_p field operations (bp384_field.c) ---- */

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == 0;
*/
bp384_fe_t bp384_fe_zero(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == 1;
*/
bp384_fe_t bp384_fe_one(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == BP384_A_VAL;
*/
bp384_fe_t bp384_fe_a(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == BP384_B_VAL;
*/
bp384_fe_t bp384_fe_b(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == BP384_B3_VAL;
*/
bp384_fe_t bp384_fe_b3(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == BP384_GX_VAL;
*/
bp384_fe_t bp384_fe_gx(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == BP384_GY_VAL;
*/
bp384_fe_t bp384_fe_gy(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (fe_val(a) < BP384_MOD ? 1 : 0);
  ensures \result == 1 ==> fe_valid(a);
*/
uint32_t bp384_fe_is_canonical(bp384_fe_t a);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (fe_val(a) == 0 ? 1 : 0);
*/
uint32_t bp384_fe_is_zero(bp384_fe_t a);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (fe_val(a) == 1 ? 1 : 0);
*/
uint32_t bp384_fe_is_one(bp384_fe_t a);

/*@
  requires fe_valid(a);
  requires fe_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (fe_val(a) == fe_val(b) ? 1 : 0);
*/
uint32_t bp384_fe_eq(bp384_fe_t a, bp384_fe_t b);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (fe_val(a) % 2);
*/
uint32_t bp384_fe_is_odd(bp384_fe_t a);

/*@
  requires fe_valid(a);
  requires bit_idx < 386;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == bit_at(fe_val(a), bit_idx);
*/
uint32_t bp384_fe_get_bit(bp384_fe_t a, uint32_t bit_idx);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (fe_val(a) / BP384_POW2_380) % 16;
  ensures 0 <= \result < 16;
*/
uint32_t bp384_fe_top4_bits(bp384_fe_t a);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures u416_val(\result) == 3 * fe_val(a);
*/
bp384_u416_t bp384_fe_mul3(bp384_fe_t a);

/*@
  requires bit_idx < 386;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == bit_at(u416_val(a), bit_idx);
*/
uint32_t bp384_u416_get_bit(bp384_u416_t a, uint32_t bit_idx);

/*@
  requires fe_valid(a);
  requires fe_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Add(fe_val(a), fe_val(b));
*/
bp384_fe_t bp384_fe_add(bp384_fe_t a, bp384_fe_t b);

/*@
  requires fe_valid(a);
  requires fe_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Sub(fe_val(a), fe_val(b));
*/
bp384_fe_t bp384_fe_sub(bp384_fe_t a, bp384_fe_t b);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Neg(fe_val(a));
*/
bp384_fe_t bp384_fe_neg(bp384_fe_t a);

/*@
  requires fe_valid(a);
  requires fe_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == (fe_val(a) * fe_val(b) * BP384_P_RINV_VAL) % BP384_MOD;
*/
bp384_fe_t bp384_fe_mont_mul(bp384_fe_t a, bp384_fe_t b);

/*@
  requires fe_valid(a);
  requires fe_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Mul(fe_val(a), fe_val(b));
*/
bp384_fe_t bp384_fe_mul(bp384_fe_t a, bp384_fe_t b);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Sqr(fe_val(a));
*/
bp384_fe_t bp384_fe_sqr(bp384_fe_t a);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Div2(fe_val(a));
  ensures (2 * fe_val(\result)) % BP384_MOD == fe_val(a);
*/
bp384_fe_t bp384_fe_div2(bp384_fe_t a);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_Inv(fe_val(a));
*/
bp384_fe_t bp384_fe_inv(bp384_fe_t a);

/*@
  requires fe_valid(c);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == FP_ModSqrt(fe_val(c));
*/
bp384_fe_t bp384_fe_mod_sqrt(bp384_fe_t c);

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
bp384_fe_t bp384_fe_cmov(bp384_fe_t a, bp384_fe_t b, uint32_t cond);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == bytes48_val(in) % BP384_MOD;
*/
bp384_fe_t bp384_fe_from_bytes(bp384_bytes48_t in);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures 0 <= fe_val(\result) < BP384_R_VAL;
  ensures fe_val(\result) == bytes48_val(in);
*/
bp384_fe_t bp384_fe_from_bytes_raw(bp384_bytes48_t in);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures bytes48_val(\result) == fe_val(a);
*/
bp384_bytes48_t bp384_fe_to_bytes(bp384_fe_t a);

/* ---- Layer 1: F_n scalar operations (bp384_scalar.c) ---- */

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == 0;
*/
bp384_sc_t bp384_sc_zero(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == 1;
*/
bp384_sc_t bp384_sc_one(void);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (sc_val(a) < N384_MOD ? 1 : 0);
  ensures \result == 1 ==> sc_valid(a);
*/
uint32_t bp384_sc_is_canonical(bp384_sc_t a);

/*@
  requires sc_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (sc_val(a) == 0 ? 1 : 0);
*/
uint32_t bp384_sc_is_zero(bp384_sc_t a);

/*@
  requires sc_valid(a);
  requires sc_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (sc_val(a) == sc_val(b) ? 1 : 0);
*/
uint32_t bp384_sc_eq(bp384_sc_t a, bp384_sc_t b);

/*@
  requires sc_valid(a);
  requires sc_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == FN_Add(sc_val(a), sc_val(b));
*/
bp384_sc_t bp384_sc_add(bp384_sc_t a, bp384_sc_t b);

/*@
  requires sc_valid(a);
  requires sc_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == FN_Sub(sc_val(a), sc_val(b));
*/
bp384_sc_t bp384_sc_sub(bp384_sc_t a, bp384_sc_t b);

/*@
  requires sc_valid(a);
  requires sc_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == (sc_val(a) * sc_val(b) * BP384_N_RINV_VAL) % N384_MOD;
*/
bp384_sc_t bp384_sc_mont_mul(bp384_sc_t a, bp384_sc_t b);

/*@
  requires sc_valid(a);
  requires sc_valid(b);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == FN_Mul(sc_val(a), sc_val(b));
*/
bp384_sc_t bp384_sc_mul(bp384_sc_t a, bp384_sc_t b);

/*@
  requires sc_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == FN_Sqr(sc_val(a));
*/
bp384_sc_t bp384_sc_sqr(bp384_sc_t a);

/*@
  requires sc_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == FN_Inv(sc_val(a));
*/
bp384_sc_t bp384_sc_inv(bp384_sc_t a);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == bytes48_val(in) % N384_MOD;
*/
bp384_sc_t bp384_sc_from_bytes_mod_n(bp384_bytes48_t in);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures 0 <= sc_val(\result) < BP384_R_VAL;
  ensures sc_val(\result) == bytes48_val(in);
*/
bp384_sc_t bp384_sc_from_bytes_raw(bp384_bytes48_t in);

/*@
  requires fe_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sc_valid(\result);
  ensures sc_val(\result) == fe_val(a) % N384_MOD;
*/
bp384_sc_t bp384_sc_from_fe_mod_n(bp384_fe_t a);

/*@
  requires sc_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures fe_valid(\result);
  ensures fe_val(\result) == sc_val(a);
*/
bp384_fe_t bp384_sc_to_fe(bp384_sc_t a);

/*@
  requires sc_valid(a);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures bytes48_val(\result) == sc_val(a);
*/
bp384_bytes48_t bp384_sc_to_bytes(bp384_sc_t a);

#endif
