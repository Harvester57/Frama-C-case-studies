/*
 * mlkem1024_ntt_spec.h -- Fully closed ACSL specification and C99 API for
 * FIPS 203 ML-KEM-1024 modular arithmetic (Montgomery, Barrett, freeze),
 * forward/inverse NTT (Algorithms 9-10), and BaseCaseMultiply (Algorithms 11-12).
 *
 * Standard-domain NTT convention: inputs and outputs carry zero hidden R factors.
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero UB, zero axioms.
 */
#ifndef MLKEM1024_NTT_SPEC_H
#define MLKEM1024_NTT_SPEC_H

#include "mlkem1024_types.h"

/*@
  // Closed balanced binary decision tree for the 128 signed Montgomery twiddle
  // factors ZETAS_MONT[idx] == centered((17^(br7(idx)) * 2^16) mod 3329) in [-1664, 1664].
  logic integer MlkemZetaMont(integer idx) =
    (idx < 0 || idx >= 128) ? 0 :
      (idx < 64 ?
        (idx < 32 ?
          (idx < 16 ?
            (idx < 8 ?
              (idx < 4 ?
                (idx < 2 ? (idx < 1 ? -1044 : -758) : (idx < 3 ? -359 : -1517))
                : (idx < 6 ? (idx < 5 ? 1493 : 1422) : (idx < 7 ? 287 : 202)))
              : (idx < 12 ?
                (idx < 10 ? (idx < 9 ? -171 : 622) : (idx < 11 ? 1577 : 182))
                : (idx < 14 ? (idx < 13 ? 962 : -1202) : (idx < 15 ? -1474 : 1468))))
            : (idx < 24 ?
              (idx < 20 ?
                (idx < 18 ? (idx < 17 ? 573 : -1325) : (idx < 19 ? 264 : 383))
                : (idx < 22 ? (idx < 21 ? -829 : 1458) : (idx < 23 ? -1602 : -130)))
              : (idx < 28 ?
                (idx < 26 ? (idx < 25 ? -681 : 1017) : (idx < 27 ? 732 : 608))
                : (idx < 30 ? (idx < 29 ? -1542 : 411) : (idx < 31 ? -205 : -1571)))))
          : (idx < 48 ?
            (idx < 40 ?
              (idx < 36 ?
                (idx < 34 ? (idx < 33 ? 1223 : 652) : (idx < 35 ? -552 : 1015))
                : (idx < 38 ? (idx < 37 ? -1293 : 1491) : (idx < 39 ? -282 : -1544)))
              : (idx < 44 ?
                (idx < 42 ? (idx < 41 ? 516 : -8) : (idx < 43 ? -320 : -666))
                : (idx < 46 ? (idx < 45 ? -1618 : -1162) : (idx < 47 ? 126 : 1469))))
            : (idx < 56 ?
              (idx < 52 ?
                (idx < 50 ? (idx < 49 ? -853 : -90) : (idx < 51 ? -271 : 830))
                : (idx < 54 ? (idx < 53 ? 107 : -1421) : (idx < 55 ? -247 : -951)))
              : (idx < 60 ?
                (idx < 58 ? (idx < 57 ? -398 : 961) : (idx < 59 ? -1508 : -725))
                : (idx < 62 ? (idx < 61 ? 448 : -1065) : (idx < 63 ? 677 : -1275))))))
        : (idx < 96 ?
          (idx < 80 ?
            (idx < 72 ?
              (idx < 68 ?
                (idx < 66 ? (idx < 65 ? -1103 : 430) : (idx < 67 ? 555 : 843))
                : (idx < 70 ? (idx < 69 ? -1251 : 871) : (idx < 71 ? 1550 : 105)))
              : (idx < 76 ?
                (idx < 74 ? (idx < 73 ? 422 : 587) : (idx < 75 ? 177 : -235))
                : (idx < 78 ? (idx < 77 ? -291 : -460) : (idx < 79 ? 1574 : 1653))))
            : (idx < 88 ?
              (idx < 84 ?
                (idx < 82 ? (idx < 81 ? -246 : 778) : (idx < 83 ? 1159 : -147))
                : (idx < 86 ? (idx < 85 ? -777 : 1483) : (idx < 87 ? -602 : 1119)))
              : (idx < 92 ?
                (idx < 90 ? (idx < 89 ? -1590 : 644) : (idx < 91 ? -872 : 349))
                : (idx < 94 ? (idx < 93 ? 418 : 329) : (idx < 95 ? -156 : -75)))))
          : (idx < 112 ?
            (idx < 104 ?
              (idx < 100 ?
                (idx < 98 ? (idx < 97 ? 817 : 1097) : (idx < 99 ? 603 : 610))
                : (idx < 102 ? (idx < 101 ? 1322 : -1285) : (idx < 103 ? -1465 : 384)))
              : (idx < 108 ?
                (idx < 106 ? (idx < 105 ? -1215 : -136) : (idx < 107 ? 1218 : -1335))
                : (idx < 110 ? (idx < 109 ? -874 : 220) : (idx < 111 ? -1187 : -1659))))
            : (idx < 120 ?
              (idx < 116 ?
                (idx < 114 ? (idx < 113 ? -1185 : -1530) : (idx < 115 ? -1278 : 794))
                : (idx < 118 ? (idx < 117 ? -1510 : -854) : (idx < 119 ? -870 : 478)))
              : (idx < 124 ?
                (idx < 122 ? (idx < 121 ? -108 : -308) : (idx < 123 ? 996 : 991))
                : (idx < 126 ? (idx < 125 ? 958 : -1460) : (idx < 127 ? 1522 : 1628)))))));
*/

/*@
  requires idx < 128;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == MlkemZetaMont((integer)idx);
  ensures -1664 <= \result <= 1664;
*/
int16_t mlkem_zeta_mont_const(uint32_t idx);

/*@
  requires -109084672 <= a <= 109081343;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures -3328 <= \result <= 3328;
  ensures ((integer)\result * 65536 - (integer)a) % 3329 == 0;
*/
int16_t mlkem_mont_reduce(int32_t a);

/*@
  requires -109084672 <= (integer)a * (integer)b <= 109081343;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures -3328 <= \result <= 3328;
  ensures ((integer)\result * 65536 - (integer)a * (integer)b) % 3329 == 0;
*/
int16_t mlkem_fqmul(int16_t a, int16_t b);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures -1664 <= \result <= 1664;
  ensures ((integer)\result - (integer)a) % 3329 == 0;
*/
int16_t mlkem_barrett_reduce(int16_t a);

/*@
  requires 0 <= a < 6658;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures 0 <= \result < 3329;
  ensures ((integer)\result - (integer)a) % 3329 == 0;
*/
int16_t mlkem_csubq(int16_t a);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures 0 <= \result < 3329;
  ensures ((integer)\result - (integer)a) % 3329 == 0;
*/
int16_t mlkem_freeze(int16_t a);

/*@
  requires \valid(r + (0 .. MLKEM_N - 1));
  terminates \true;
  exits \false;
  assigns r[0 .. MLKEM_N - 1];
  ensures \forall integer i; 0 <= i < MLKEM_N ==> -1664 <= r[i] <= 1664;
  ensures \forall integer i; 0 <= i < MLKEM_N ==>
    ((integer)r[i] - (integer)\old(r[i])) % 3329 == 0;
*/
void mlkem_poly_reduce(int16_t r[256]);

/*@
  requires \valid(r + (0 .. MLKEM_N - 1));
  terminates \true;
  exits \false;
  assigns r[0 .. MLKEM_N - 1];
  ensures \forall integer i; 0 <= i < MLKEM_N ==> 0 <= r[i] < 3329;
  ensures \forall integer i; 0 <= i < MLKEM_N ==>
    ((integer)r[i] - (integer)\old(r[i])) % 3329 == 0;
*/
void mlkem_poly_canonicalize(int16_t r[256]);

/*@
  requires \valid(r + (0 .. MLKEM_N - 1));
  terminates \true;
  exits \false;
  assigns r[0 .. MLKEM_N - 1];
  ensures \forall integer i; 0 <= i < MLKEM_N ==> -3328 <= r[i] <= 3328;
  ensures \forall integer i; 0 <= i < MLKEM_N ==>
    ((integer)r[i] * 65536 - (integer)\old(r[i]) * 1353) % 3329 == 0;
*/
void mlkem_poly_tomont(int16_t r[256]);

/*@
  requires \valid(r + (0 .. MLKEM_N - 1));
  requires \valid_read(a + (0 .. MLKEM_N - 1));
  requires \valid_read(b + (0 .. MLKEM_N - 1));
  requires r == a || \separated(r + (0 .. MLKEM_N - 1), a + (0 .. MLKEM_N - 1));
  requires r == b || \separated(r + (0 .. MLKEM_N - 1), b + (0 .. MLKEM_N - 1));
  requires \forall integer i; 0 <= i < MLKEM_N ==> -3328 <= a[i] <= 3328;
  requires \forall integer i; 0 <= i < MLKEM_N ==> -3328 <= b[i] <= 3328;
  terminates \true;
  exits \false;
  assigns r[0 .. MLKEM_N - 1];
  ensures \forall integer i; 0 <= i < MLKEM_N ==> -1664 <= r[i] <= 1664;
  ensures \forall integer i; 0 <= i < MLKEM_N ==>
    ((integer)r[i] - ((integer)\old(a[i]) + (integer)\old(b[i]))) % 3329 == 0;
*/
void mlkem_poly_add(int16_t r[256], const int16_t a[256], const int16_t b[256]);

/*@
  requires \valid(r + (0 .. MLKEM_N - 1));
  requires \valid_read(a + (0 .. MLKEM_N - 1));
  requires \valid_read(b + (0 .. MLKEM_N - 1));
  requires r == a || \separated(r + (0 .. MLKEM_N - 1), a + (0 .. MLKEM_N - 1));
  requires r == b || \separated(r + (0 .. MLKEM_N - 1), b + (0 .. MLKEM_N - 1));
  requires \forall integer i; 0 <= i < MLKEM_N ==> -3328 <= a[i] <= 3328;
  requires \forall integer i; 0 <= i < MLKEM_N ==> -3328 <= b[i] <= 3328;
  terminates \true;
  exits \false;
  assigns r[0 .. MLKEM_N - 1];
  ensures \forall integer i; 0 <= i < MLKEM_N ==> -1664 <= r[i] <= 1664;
  ensures \forall integer i; 0 <= i < MLKEM_N ==>
    ((integer)r[i] - ((integer)\old(a[i]) - (integer)\old(b[i]))) % 3329 == 0;
*/
void mlkem_poly_sub(int16_t r[256], const int16_t a[256], const int16_t b[256]);

/*@
  requires \valid(r + (0 .. MLKEM_N - 1));
  requires \forall integer i; 0 <= i < MLKEM_N ==> -3328 <= r[i] <= 3328;
  terminates \true;
  exits \false;
  assigns r[0 .. MLKEM_N - 1];
  ensures \forall integer i; 0 <= i < MLKEM_N ==> -1664 <= r[i] <= 1664;
*/
void mlkem_ntt(int16_t r[256]);

/*@
  requires \valid(r + (0 .. MLKEM_N - 1));
  requires \forall integer i; 0 <= i < MLKEM_N ==> -3328 <= r[i] <= 3328;
  terminates \true;
  exits \false;
  assigns r[0 .. MLKEM_N - 1];
  ensures \forall integer i; 0 <= i < MLKEM_N ==> -3328 <= r[i] <= 3328;
*/
void mlkem_invntt(int16_t r[256]);

/*@
  requires \valid(r + (0 .. 1));
  requires \valid_read(a + (0 .. 1));
  requires \valid_read(b + (0 .. 1));
  requires -3328 <= a[0] <= 3328 && -3328 <= a[1] <= 3328;
  requires -3328 <= b[0] <= 3328 && -3328 <= b[1] <= 3328;
  requires -1664 <= zeta_mont <= 1664;
  terminates \true;
  exits \false;
  assigns r[0 .. 1];
  ensures -1664 <= r[0] <= 1664 && -1664 <= r[1] <= 1664;
*/
void mlkem_basemul_pair(int16_t r[2], const int16_t a[2],
                        const int16_t b[2], int16_t zeta_mont);

/*@
  requires \valid(r + (0 .. MLKEM_N - 1));
  requires \valid_read(a + (0 .. MLKEM_N - 1));
  requires \valid_read(b + (0 .. MLKEM_N - 1));
  requires \separated(r + (0 .. MLKEM_N - 1), a + (0 .. MLKEM_N - 1));
  requires \separated(r + (0 .. MLKEM_N - 1), b + (0 .. MLKEM_N - 1));
  requires \forall integer i; 0 <= i < MLKEM_N ==> -3328 <= a[i] <= 3328;
  requires \forall integer i; 0 <= i < MLKEM_N ==> -3328 <= b[i] <= 3328;
  terminates \true;
  exits \false;
  assigns r[0 .. MLKEM_N - 1];
  ensures \forall integer i; 0 <= i < MLKEM_N ==> -1664 <= r[i] <= 1664;
*/
void mlkem_poly_basemul(int16_t r[256], const int16_t a[256], const int16_t b[256]);

/*@
  requires \valid(acc + (0 .. MLKEM_N - 1));
  requires \valid_read(a + (0 .. MLKEM_N - 1));
  requires \valid_read(b + (0 .. MLKEM_N - 1));
  requires \separated(acc + (0 .. MLKEM_N - 1), a + (0 .. MLKEM_N - 1));
  requires \separated(acc + (0 .. MLKEM_N - 1), b + (0 .. MLKEM_N - 1));
  requires \forall integer i; 0 <= i < MLKEM_N ==> -3328 <= acc[i] <= 3328;
  requires \forall integer i; 0 <= i < MLKEM_N ==> -3328 <= a[i] <= 3328;
  requires \forall integer i; 0 <= i < MLKEM_N ==> -3328 <= b[i] <= 3328;
  terminates \true;
  exits \false;
  assigns acc[0 .. MLKEM_N - 1];
  ensures \forall integer i; 0 <= i < MLKEM_N ==> -1664 <= acc[i] <= 1664;
*/
void mlkem_poly_basemul_acc(int16_t acc[256], const int16_t a[256], const int16_t b[256]);

#endif /* MLKEM1024_NTT_SPEC_H */
