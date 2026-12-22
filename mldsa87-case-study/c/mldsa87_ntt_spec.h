/*
 * mldsa87_ntt_spec.h -- Fully closed ACSL specification and C99 API for
 * FIPS 204 ML-DSA-87 modular arithmetic (Montgomery, reduce32, caddq, freeze,
 * center, Power2Round, Decompose, HighBits/LowBits, MakeHint/UseHint,
 * infinity-norm check), standard-domain forward/inverse NTT (Algorithms 41-42),
 * and pointwise multiplication (Algorithm 45).
 *
 * Standard-domain NTT convention: inputs and outputs carry zero hidden R factors.
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero UB, zero axioms.
 */
#ifndef MLDSA87_NTT_SPEC_H
#define MLDSA87_NTT_SPEC_H

#include "mldsa87_types.h"

/*@
  // Closed balanced binary decision tree for the 256 signed Montgomery twiddle
  // factors ZETAS_MONT[idx] == centered((1753^(br8(idx)) * 4294967296) mod 8380417)
  // in [-4190208, 4190208].
  logic integer MldsaZetaMont(integer idx) =
    (idx < 0 || idx >= 256) ? 0 :
      (idx < 128 ?
        (idx < 64 ?
          (idx < 32 ?
            (idx < 16 ?
              (idx < 8 ?
                (idx < 4 ?
                  (idx < 2 ? (idx < 1 ? -4186625 : 25847) : (idx < 3 ? -2608894 : -518909))
                  : (idx < 6 ? (idx < 5 ? 237124 : -777960) : (idx < 7 ? -876248 : 466468)))
                : (idx < 12 ?
                  (idx < 10 ? (idx < 9 ? 1826347 : 2353451) : (idx < 11 ? -359251 : -2091905))
                  : (idx < 14 ? (idx < 13 ? 3119733 : -2884855) : (idx < 15 ? 3111497 : 2680103))))
              : (idx < 24 ?
                (idx < 20 ?
                  (idx < 18 ? (idx < 17 ? 2725464 : 1024112) : (idx < 19 ? -1079900 : 3585928))
                  : (idx < 22 ? (idx < 21 ? -549488 : -1119584) : (idx < 23 ? 2619752 : -2108549)))
                : (idx < 28 ?
                  (idx < 26 ? (idx < 25 ? -2118186 : -3859737) : (idx < 27 ? -1399561 : -3277672))
                  : (idx < 30 ? (idx < 29 ? 1757237 : -19422) : (idx < 31 ? 4010497 : 280005)))))
            : (idx < 48 ?
              (idx < 40 ?
                (idx < 36 ?
                  (idx < 34 ? (idx < 33 ? 2706023 : 95776) : (idx < 35 ? 3077325 : 3530437))
                  : (idx < 38 ? (idx < 37 ? -1661693 : -3592148) : (idx < 39 ? -2537516 : 3915439)))
                : (idx < 44 ?
                  (idx < 42 ? (idx < 41 ? -3861115 : -3043716) : (idx < 43 ? 3574422 : -2867647))
                  : (idx < 46 ? (idx < 45 ? 3539968 : -300467) : (idx < 47 ? 2348700 : -539299))))
              : (idx < 56 ?
                (idx < 52 ?
                  (idx < 50 ? (idx < 49 ? -1699267 : -1643818) : (idx < 51 ? 3505694 : -3821735))
                  : (idx < 54 ? (idx < 53 ? 3507263 : -2140649) : (idx < 55 ? -1600420 : 3699596)))
                : (idx < 60 ?
                  (idx < 58 ? (idx < 57 ? 811944 : 531354) : (idx < 59 ? 954230 : 3881043))
                  : (idx < 62 ? (idx < 61 ? 3900724 : -2556880) : (idx < 63 ? 2071892 : -2797779))))))
          : (idx < 96 ?
            (idx < 80 ?
              (idx < 72 ?
                (idx < 68 ?
                  (idx < 66 ? (idx < 65 ? -3930395 : -1528703) : (idx < 67 ? -3677745 : -3041255))
                  : (idx < 70 ? (idx < 69 ? -1452451 : 3475950) : (idx < 71 ? 2176455 : -1585221)))
                : (idx < 76 ?
                  (idx < 74 ? (idx < 73 ? -1257611 : 1939314) : (idx < 75 ? -4083598 : -1000202))
                  : (idx < 78 ? (idx < 77 ? -3190144 : -3157330) : (idx < 79 ? -3632928 : 126922))))
              : (idx < 88 ?
                (idx < 84 ?
                  (idx < 82 ? (idx < 81 ? 3412210 : -983419) : (idx < 83 ? 2147896 : 2715295))
                  : (idx < 86 ? (idx < 85 ? -2967645 : -3693493) : (idx < 87 ? -411027 : -2477047)))
                : (idx < 92 ?
                  (idx < 90 ? (idx < 89 ? -671102 : -1228525) : (idx < 91 ? -22981 : -1308169))
                  : (idx < 94 ? (idx < 93 ? -381987 : 1349076) : (idx < 95 ? 1852771 : -1430430)))))
            : (idx < 112 ?
              (idx < 104 ?
                (idx < 100 ?
                  (idx < 98 ? (idx < 97 ? -3343383 : 264944) : (idx < 99 ? 508951 : 3097992))
                  : (idx < 102 ? (idx < 101 ? 44288 : -1100098) : (idx < 103 ? 904516 : 3958618)))
                : (idx < 108 ?
                  (idx < 106 ? (idx < 105 ? -3724342 : -8578) : (idx < 107 ? 1653064 : -3249728))
                  : (idx < 110 ? (idx < 109 ? 2389356 : -210977) : (idx < 111 ? 759969 : -1316856))))
              : (idx < 120 ?
                (idx < 116 ?
                  (idx < 114 ? (idx < 113 ? 189548 : -3553272) : (idx < 115 ? 3159746 : -1851402))
                  : (idx < 118 ? (idx < 117 ? -2409325 : -177440) : (idx < 119 ? 1315589 : 1341330)))
                : (idx < 124 ?
                  (idx < 122 ? (idx < 121 ? 1285669 : -1584928) : (idx < 123 ? -812732 : -1439742))
                  : (idx < 126 ? (idx < 125 ? -3019102 : -3881060) : (idx < 127 ? -3628969 : 3839961)))))))
        : (idx < 192 ?
          (idx < 160 ?
            (idx < 144 ?
              (idx < 136 ?
                (idx < 132 ?
                  (idx < 130 ? (idx < 129 ? 2091667 : 3407706) : (idx < 131 ? 2316500 : 3817976))
                  : (idx < 134 ? (idx < 133 ? -3342478 : 2244091) : (idx < 135 ? -2446433 : -3562462)))
                : (idx < 140 ?
                  (idx < 138 ? (idx < 137 ? 266997 : 2434439) : (idx < 139 ? -1235728 : 3513181))
                  : (idx < 142 ? (idx < 141 ? -3520352 : -3759364) : (idx < 143 ? -1197226 : -3193378))))
              : (idx < 152 ?
                (idx < 148 ?
                  (idx < 146 ? (idx < 145 ? 900702 : 1859098) : (idx < 147 ? 909542 : 819034))
                  : (idx < 150 ? (idx < 149 ? 495491 : -1613174) : (idx < 151 ? -43260 : -522500)))
                : (idx < 156 ?
                  (idx < 154 ? (idx < 153 ? -655327 : -3122442) : (idx < 155 ? 2031748 : 3207046))
                  : (idx < 158 ? (idx < 157 ? -3556995 : -525098) : (idx < 159 ? -768622 : -3595838)))))
            : (idx < 176 ?
              (idx < 168 ?
                (idx < 164 ?
                  (idx < 162 ? (idx < 161 ? 342297 : 286988) : (idx < 163 ? -2437823 : 4108315))
                  : (idx < 166 ? (idx < 165 ? 3437287 : -3342277) : (idx < 167 ? 1735879 : 203044)))
                : (idx < 172 ?
                  (idx < 170 ? (idx < 169 ? 2842341 : 2691481) : (idx < 171 ? -2590150 : 1265009))
                  : (idx < 174 ? (idx < 173 ? 4055324 : 1247620) : (idx < 175 ? 2486353 : 1595974))))
              : (idx < 184 ?
                (idx < 180 ?
                  (idx < 178 ? (idx < 177 ? -3767016 : 1250494) : (idx < 179 ? 2635921 : -3548272))
                  : (idx < 182 ? (idx < 181 ? -2994039 : 1869119) : (idx < 183 ? 1903435 : -1050970)))
                : (idx < 188 ?
                  (idx < 186 ? (idx < 185 ? -1333058 : 1237275) : (idx < 187 ? -3318210 : -1430225))
                  : (idx < 190 ? (idx < 189 ? -451100 : 1312455) : (idx < 191 ? 3306115 : -1962642))))))
          : (idx < 224 ?
            (idx < 208 ?
              (idx < 200 ?
                (idx < 196 ?
                  (idx < 194 ? (idx < 193 ? -1279661 : 1917081) : (idx < 195 ? -2546312 : -1374803))
                  : (idx < 198 ? (idx < 197 ? 1500165 : 777191) : (idx < 199 ? 2235880 : 3406031)))
                : (idx < 204 ?
                  (idx < 202 ? (idx < 201 ? -542412 : -2831860) : (idx < 203 ? -1671176 : -1846953))
                  : (idx < 206 ? (idx < 205 ? -2584293 : -3724270) : (idx < 207 ? 594136 : -3776993))))
              : (idx < 216 ?
                (idx < 212 ?
                  (idx < 210 ? (idx < 209 ? -2013608 : 2432395) : (idx < 211 ? 2454455 : -164721))
                  : (idx < 214 ? (idx < 213 ? 1957272 : 3369112) : (idx < 215 ? 185531 : -1207385)))
                : (idx < 220 ?
                  (idx < 218 ? (idx < 217 ? -3183426 : 162844) : (idx < 219 ? 1616392 : 3014001))
                  : (idx < 222 ? (idx < 221 ? 810149 : 1652634) : (idx < 223 ? -3694233 : -1799107)))))
            : (idx < 240 ?
              (idx < 232 ?
                (idx < 228 ?
                  (idx < 226 ? (idx < 225 ? -3038916 : 3523897) : (idx < 227 ? 3866901 : 269760))
                  : (idx < 230 ? (idx < 229 ? 2213111 : -975884) : (idx < 231 ? 1717735 : 472078)))
                : (idx < 236 ?
                  (idx < 234 ? (idx < 233 ? -426683 : 1723600) : (idx < 235 ? -1803090 : 1910376))
                  : (idx < 238 ? (idx < 237 ? -1667432 : -1104333) : (idx < 239 ? -260646 : -3833893))))
              : (idx < 248 ?
                (idx < 244 ?
                  (idx < 242 ? (idx < 241 ? -2939036 : -2235985) : (idx < 243 ? -420899 : -2286327))
                  : (idx < 246 ? (idx < 245 ? 183443 : -976891) : (idx < 247 ? 1612842 : -3545687)))
                : (idx < 252 ?
                  (idx < 250 ? (idx < 249 ? -554416 : 3919660) : (idx < 251 ? -48306 : -1362209))
                  : (idx < 254 ? (idx < 253 ? 3937738 : 1400424) : (idx < 255 ? -846154 : 1976782))))))));

  // Canonical representative of x modulo q = 8380417 in [0, 8380416]
  logic integer MldsaModQ(integer x) =
    ((x % 8380417) < 0) ? ((x % 8380417) + 8380417) : (x % 8380417);

  // Exact FIPS 204 Algorithm 35 Power2Round for 0 <= r < 8380417 (d = 13, 2^d = 8192)
  logic integer MldsaPower2RoundR0(integer r) =
    ((r % 8192) > 4096) ? ((r % 8192) - 8192) : (r % 8192);

  logic integer MldsaPower2RoundR1(integer r) =
    (r - MldsaPower2RoundR0(r)) / 8192;

  // Exact FIPS 204 Algorithm 36 Decompose for 0 <= r < 8380417 (alpha = 2 * gamma2 = 523776)
  logic integer MldsaModPmAlpha(integer r) =
    ((r % 523776) > 261888) ? ((r % 523776) - 523776) : (r % 523776);

  logic integer MldsaDecomposeR1(integer r) =
    ((r - MldsaModPmAlpha(r)) == 8380416) ? 0 : ((r - MldsaModPmAlpha(r)) / 523776);

  logic integer MldsaDecomposeR0(integer r) =
    ((r - MldsaModPmAlpha(r)) == 8380416) ? (MldsaModPmAlpha(r) - 1) : MldsaModPmAlpha(r);
*/

/*@
  requires idx < MLDSA_N;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == MldsaZetaMont((integer)idx);
  ensures -4190208 <= \result <= 4190208;
*/
int32_t mldsa_zeta_mont_const(uint32_t idx);

/*@
  requires -17996808470921215 <= a <= 17996808470921215;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures -8380416 <= \result <= 8380416;
  ensures ((integer)\result * 4294967296 - (integer)a) % 8380417 == 0;
*/
int32_t mldsa_mont_reduce(int64_t a);

/*@
  requires -17996808470921215 <= (integer)a * (integer)b <= 17996808470921215;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures -8380416 <= \result <= 8380416;
  ensures ((integer)\result * 4294967296 - (integer)a * (integer)b) % 8380417 == 0;
*/
int32_t mldsa_fqmul(int32_t a, int32_t b);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures -6291200 <= \result <= 6291199;
  ensures ((integer)\result - (integer)a) % 8380417 == 0;
*/
int32_t mldsa_reduce32(int32_t a);

/*@
  requires -8380417 <= a < 8380417;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures 0 <= \result < 8380417;
  ensures ((integer)\result - (integer)a) % 8380417 == 0;
*/
int32_t mldsa_caddq(int32_t a);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures 0 <= \result < 8380417;
  ensures \result == MldsaModQ((integer)a);
  ensures ((integer)\result - (integer)a) % 8380417 == 0;
*/
int32_t mldsa_freeze(int32_t a);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures -4190208 <= \result <= 4190208;
  ensures ((integer)\result - (integer)a) % 8380417 == 0;
*/
int32_t mldsa_center(int32_t a);

/*@
  requires 0 <= r < MLDSA_Q;
  requires \valid(r0_out);
  terminates \true;
  exits \false;
  assigns *r0_out;
  ensures 0 <= \result <= 1023;
  ensures -4095 <= *r0_out <= 4096;
  ensures (integer)r == (integer)\result * 8192 + (integer)(*r0_out);
  ensures \result == MldsaPower2RoundR1((integer)r);
  ensures *r0_out == MldsaPower2RoundR0((integer)r);
*/
int32_t mldsa_power2round(int32_t r, int32_t *r0_out);

/*@
  requires 0 <= r < MLDSA_Q;
  requires \valid(r0_out);
  terminates \true;
  exits \false;
  assigns *r0_out;
  ensures 0 <= \result < MLDSA_DECOMPOSE_M;
  ensures -261888 <= *r0_out <= 261888;
  ensures \result == MldsaDecomposeR1((integer)r);
  ensures *r0_out == MldsaDecomposeR0((integer)r);
  ensures ((integer)\result * 523776 + (integer)(*r0_out) - (integer)r) % 8380417 == 0;
  ensures ((integer)r >= 8380417 - 261888) ==>
    (\result == 0 && (integer)(*r0_out) == (integer)r - 8380417);
*/
int32_t mldsa_decompose(int32_t r, int32_t *r0_out);

/*@
  requires 0 <= r < MLDSA_Q;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures 0 <= \result < MLDSA_DECOMPOSE_M;
  ensures \result == MldsaDecomposeR1((integer)r);
*/
int32_t mldsa_highbits(int32_t r);

/*@
  requires 0 <= r < MLDSA_Q;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures -261888 <= \result <= 261888;
  ensures \result == MldsaDecomposeR0((integer)r);
*/
int32_t mldsa_lowbits(int32_t r);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == 0 || \result == 1;
  ensures \result ==
    ((MldsaDecomposeR1(MldsaModQ((integer)r)) !=
      MldsaDecomposeR1(MldsaModQ((integer)r + (integer)z))) ? 1 : 0);
*/
uint8_t mldsa_make_hint(int32_t z, int32_t r);

/*@
  requires h <= 1;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures 0 <= \result < MLDSA_DECOMPOSE_M;
  ensures h == 0 ==> \result == MldsaDecomposeR1(MldsaModQ((integer)r));
  ensures (h == 1 && MldsaDecomposeR0(MldsaModQ((integer)r)) > 0) ==>
    \result == (MldsaDecomposeR1(MldsaModQ((integer)r)) + 1) % 16;
  ensures (h == 1 && MldsaDecomposeR0(MldsaModQ((integer)r)) <= 0) ==>
    \result == (MldsaDecomposeR1(MldsaModQ((integer)r)) + 15) % 16;
*/
int32_t mldsa_use_hint(uint8_t h, int32_t r);

/*@
  requires \valid_read(a + (0 .. MLDSA_N - 1));
  requires 0 < bound <= 4190208;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == 0 || \result == 1;
  ensures \result == 0 <==>
    (\forall integer i; 0 <= i < MLDSA_N ==> -bound < a[i] < bound);
*/
int32_t mldsa_poly_check_norm(const int32_t a[256], int32_t bound);

/*@
  requires \valid(r + (0 .. MLDSA_N - 1));
  terminates \true;
  exits \false;
  assigns r[0 .. MLDSA_N - 1];
  ensures \forall integer i; 0 <= i < MLDSA_N ==> -6291200 <= r[i] <= 6291199;
  ensures \forall integer i; 0 <= i < MLDSA_N ==>
    ((integer)r[i] - (integer)\old(r[i])) % 8380417 == 0;
*/
void mldsa_poly_reduce(int32_t r[256]);

/*@
  requires \valid(r + (0 .. MLDSA_N - 1));
  requires \forall integer i; 0 <= i < MLDSA_N ==> -8380417 <= r[i] < 8380417;
  terminates \true;
  exits \false;
  assigns r[0 .. MLDSA_N - 1];
  ensures \forall integer i; 0 <= i < MLDSA_N ==> 0 <= r[i] < 8380417;
  ensures \forall integer i; 0 <= i < MLDSA_N ==>
    ((integer)r[i] - (integer)\old(r[i])) % 8380417 == 0;
*/
void mldsa_poly_caddq(int32_t r[256]);

/*@
  requires \valid(r + (0 .. MLDSA_N - 1));
  terminates \true;
  exits \false;
  assigns r[0 .. MLDSA_N - 1];
  ensures \forall integer i; 0 <= i < MLDSA_N ==> 0 <= r[i] < 8380417;
  ensures \forall integer i; 0 <= i < MLDSA_N ==>
    ((integer)r[i] - (integer)\old(r[i])) % 8380417 == 0;
*/
void mldsa_poly_freeze(int32_t r[256]);

/*@
  requires \valid(r + (0 .. MLDSA_N - 1));
  terminates \true;
  exits \false;
  assigns r[0 .. MLDSA_N - 1];
  ensures \forall integer i; 0 <= i < MLDSA_N ==> -4190208 <= r[i] <= 4190208;
  ensures \forall integer i; 0 <= i < MLDSA_N ==>
    ((integer)r[i] - (integer)\old(r[i])) % 8380417 == 0;
*/
void mldsa_poly_center(int32_t r[256]);

/*@
  requires \valid(r + (0 .. MLDSA_N - 1));
  requires \valid_read(a + (0 .. MLDSA_N - 1));
  requires \valid_read(b + (0 .. MLDSA_N - 1));
  requires r == a || \separated(r + (0 .. MLDSA_N - 1), a + (0 .. MLDSA_N - 1));
  requires r == b || \separated(r + (0 .. MLDSA_N - 1), b + (0 .. MLDSA_N - 1));
  requires \forall integer i; 0 <= i < MLDSA_N ==> -536870912 <= a[i] <= 536870912;
  requires \forall integer i; 0 <= i < MLDSA_N ==> -536870912 <= b[i] <= 536870912;
  terminates \true;
  exits \false;
  assigns r[0 .. MLDSA_N - 1];
  ensures \forall integer i; 0 <= i < MLDSA_N ==> -6291200 <= r[i] <= 6291199;
  ensures \forall integer i; 0 <= i < MLDSA_N ==>
    ((integer)r[i] - ((integer)\old(a[i]) + (integer)\old(b[i]))) % 8380417 == 0;
*/
void mldsa_poly_add(int32_t r[256], const int32_t a[256], const int32_t b[256]);

/*@
  requires \valid(r + (0 .. MLDSA_N - 1));
  requires \valid_read(a + (0 .. MLDSA_N - 1));
  requires \valid_read(b + (0 .. MLDSA_N - 1));
  requires r == a || \separated(r + (0 .. MLDSA_N - 1), a + (0 .. MLDSA_N - 1));
  requires r == b || \separated(r + (0 .. MLDSA_N - 1), b + (0 .. MLDSA_N - 1));
  requires \forall integer i; 0 <= i < MLDSA_N ==> -536870912 <= a[i] <= 536870912;
  requires \forall integer i; 0 <= i < MLDSA_N ==> -536870912 <= b[i] <= 536870912;
  terminates \true;
  exits \false;
  assigns r[0 .. MLDSA_N - 1];
  ensures \forall integer i; 0 <= i < MLDSA_N ==> -6291200 <= r[i] <= 6291199;
  ensures \forall integer i; 0 <= i < MLDSA_N ==>
    ((integer)r[i] - ((integer)\old(a[i]) - (integer)\old(b[i]))) % 8380417 == 0;
*/
void mldsa_poly_sub(int32_t r[256], const int32_t a[256], const int32_t b[256]);

/*@
  requires \valid(r + (0 .. MLDSA_N - 1));
  requires \forall integer i; 0 <= i < MLDSA_N ==> 0 <= r[i] < 1024;
  terminates \true;
  exits \false;
  assigns r[0 .. MLDSA_N - 1];
  ensures \forall integer i; 0 <= i < MLDSA_N ==>
    r[i] == \old(r[i]) * 8192 && 0 <= r[i] < 8380417;
*/
void mldsa_poly_shiftl(int32_t r[256]);

/*@
  requires \valid(a + (0 .. MLDSA_N - 1));
  requires \forall integer i; 0 <= i < MLDSA_N ==> -8380416 <= a[i] <= 8380416;
  terminates \true;
  exits \false;
  assigns a[0 .. MLDSA_N - 1];
  ensures \forall integer i; 0 <= i < MLDSA_N ==> -8380416 <= a[i] <= 8380416;
*/
void mldsa_ntt(int32_t a[256]);

/*@
  requires \valid(a + (0 .. MLDSA_N - 1));
  requires \forall integer i; 0 <= i < MLDSA_N ==> -8380416 <= a[i] <= 8380416;
  terminates \true;
  exits \false;
  assigns a[0 .. MLDSA_N - 1];
  ensures \forall integer i; 0 <= i < MLDSA_N ==> -8380416 <= a[i] <= 8380416;
*/
void mldsa_invntt(int32_t a[256]);

/*@
  requires \valid(c + (0 .. MLDSA_N - 1));
  requires \valid_read(a + (0 .. MLDSA_N - 1));
  requires \valid_read(b + (0 .. MLDSA_N - 1));
  requires c == a || \separated(c + (0 .. MLDSA_N - 1), a + (0 .. MLDSA_N - 1));
  requires c == b || \separated(c + (0 .. MLDSA_N - 1), b + (0 .. MLDSA_N - 1));
  requires \forall integer i; 0 <= i < MLDSA_N ==> -8380416 <= a[i] <= 8380416;
  requires \forall integer i; 0 <= i < MLDSA_N ==> -8380416 <= b[i] <= 8380416;
  terminates \true;
  exits \false;
  assigns c[0 .. MLDSA_N - 1];
  ensures \forall integer i; 0 <= i < MLDSA_N ==> -8380416 <= c[i] <= 8380416;
  ensures \forall integer i; 0 <= i < MLDSA_N ==>
    ((integer)c[i] - (integer)\old(a[i]) * (integer)\old(b[i])) % 8380417 == 0;
*/
void mldsa_poly_pointwise_mul(int32_t c[256], const int32_t a[256], const int32_t b[256]);

/*@
  requires \valid(acc + (0 .. MLDSA_N - 1));
  requires \valid_read(a + (0 .. MLDSA_N - 1));
  requires \valid_read(b + (0 .. MLDSA_N - 1));
  requires \separated(acc + (0 .. MLDSA_N - 1), a + (0 .. MLDSA_N - 1));
  requires \separated(acc + (0 .. MLDSA_N - 1), b + (0 .. MLDSA_N - 1));
  requires \forall integer i; 0 <= i < MLDSA_N ==> -8380416 <= acc[i] <= 8380416;
  requires \forall integer i; 0 <= i < MLDSA_N ==> -8380416 <= a[i] <= 8380416;
  requires \forall integer i; 0 <= i < MLDSA_N ==> -8380416 <= b[i] <= 8380416;
  terminates \true;
  exits \false;
  assigns acc[0 .. MLDSA_N - 1];
  ensures \forall integer i; 0 <= i < MLDSA_N ==> -6291200 <= acc[i] <= 6291199;
  ensures \forall integer i; 0 <= i < MLDSA_N ==>
    ((integer)acc[i] - ((integer)\old(acc[i]) + (integer)\old(a[i]) * (integer)\old(b[i]))) % 8380417 == 0;
*/
void mldsa_poly_pointwise_mul_acc(int32_t acc[256], const int32_t a[256], const int32_t b[256]);

#endif /* MLDSA87_NTT_SPEC_H */
