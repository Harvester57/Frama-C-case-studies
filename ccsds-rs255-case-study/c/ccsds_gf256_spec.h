/*
 * ccsds_gf256_spec.h -- Closed ACSL mathematical specification and public API
 * for Layer 1: CCSDS 131.0-B-5 GF(2^8) mod 0x187 arithmetic, Berlekamp
 * dual-basis transforms (gamma = alpha^117 = 0x4D), and palindromic RS(255,223)
 * generator polynomial coefficients.
 *
 * Pure ISO C99, zero uninterpreted logic symbols, fully closed definitions.
 */
#ifndef CCSDS_GF256_SPEC_H
#define CCSDS_GF256_SPEC_H

#include "ccsds_rs255_types.h"

/*@
  // GF(2^8) = GF(2)[x] / (x^8 + x^7 + x^2 + x + 1), low 8 bits 0x87
  logic integer CCSDS_GfXtime(integer x) =
    (((x << 1) & 0xff) ^ (((x & 0x80) != 0) ? 0x87 : 0));

  // Linear single-use Horner fold for GF(2^8) multiplication mod 0x187
  logic integer CCSDS_GfMul(integer a, integer b) =
    \let m7 = (((b >> 7) & 1) != 0) ? a : 0;
    \let m6 = (((m7 << 1) & 0xff) ^ (((m7 & 0x80) != 0) ? 0x87 : 0)) ^ ((((b >> 6) & 1) != 0) ? a : 0);
    \let m5 = (((m6 << 1) & 0xff) ^ (((m6 & 0x80) != 0) ? 0x87 : 0)) ^ ((((b >> 5) & 1) != 0) ? a : 0);
    \let m4 = (((m5 << 1) & 0xff) ^ (((m5 & 0x80) != 0) ? 0x87 : 0)) ^ ((((b >> 4) & 1) != 0) ? a : 0);
    \let m3 = (((m4 << 1) & 0xff) ^ (((m4 & 0x80) != 0) ? 0x87 : 0)) ^ ((((b >> 3) & 1) != 0) ? a : 0);
    \let m2 = (((m3 << 1) & 0xff) ^ (((m3 & 0x80) != 0) ? 0x87 : 0)) ^ ((((b >> 2) & 1) != 0) ? a : 0);
    \let m1 = (((m2 << 1) & 0xff) ^ (((m2 & 0x80) != 0) ? 0x87 : 0)) ^ ((((b >> 1) & 1) != 0) ? a : 0);
    (((m1 << 1) & 0xff) ^ (((m1 & 0x80) != 0) ? 0x87 : 0)) ^ ((((b >> 0) & 1) != 0) ? a : 0);

  // Closed 8-step MSB-first square-and-multiply exponentiation for uint8_t exp
  logic integer CCSDS_GfPowStep(integer acc, integer base, integer exp, integer bit) =
    \let sq = CCSDS_GfMul(acc, acc);
    (((exp >> bit) & 1) != 0) ? CCSDS_GfMul(sq, base) : sq;

  logic integer CCSDS_GfPow(integer base, integer exp) =
    \let r7 = CCSDS_GfPowStep(1, base, exp, 7);
    \let r6 = CCSDS_GfPowStep(r7, base, exp, 6);
    \let r5 = CCSDS_GfPowStep(r6, base, exp, 5);
    \let r4 = CCSDS_GfPowStep(r5, base, exp, 4);
    \let r3 = CCSDS_GfPowStep(r4, base, exp, 3);
    \let r2 = CCSDS_GfPowStep(r3, base, exp, 2);
    \let r1 = CCSDS_GfPowStep(r2, base, exp, 1);
    CCSDS_GfPowStep(r1, base, exp, 0);

  // Balanced binary decision tree for GF(2^8) mod 0x187 inverse (x^254, 0 -> 0)
  logic integer CCSDS_GfInv(integer x) =
    (x < 0 || x > 255) ? 0 :
      (x < 128 ?
        (x < 64 ?
          (x < 32 ?
            (x < 16 ?
              (x < 8 ? (x < 4 ? (x < 2 ? (x < 1 ? 0x00 : 0x01) : (x < 3 ? 0xc3 : 0x82)) : (x < 6 ? (x < 5 ? 0xa2 : 0x7e) : (x < 7 ? 0x41 : 0x5a))) : (x < 12 ? (x < 10 ? (x < 9 ? 0x51 : 0x36) : (x < 11 ? 0x3f : 0xac)) : (x < 14 ? (x < 13 ? 0xe3 : 0x68) : (x < 15 ? 0x2d : 0x2a))))
            : (x < 24 ? (x < 20 ? (x < 18 ? (x < 17 ? 0xeb : 0x9b) : (x < 19 ? 0x1b : 0x35)) : (x < 22 ? (x < 21 ? 0xdc : 0x1e) : (x < 23 ? 0x56 : 0xa5))) : (x < 28 ? (x < 26 ? (x < 25 ? 0xb2 : 0x74) : (x < 27 ? 0x34 : 0x12)) : (x < 30 ? (x < 29 ? 0xd5 : 0x64) : (x < 31 ? 0x15 : 0xdd)))))
          : (x < 48 ?
              (x < 40 ? (x < 36 ? (x < 34 ? (x < 33 ? 0xb6 : 0x4b) : (x < 35 ? 0x8e : 0xfb)) : (x < 38 ? (x < 37 ? 0xce : 0xe9) : (x < 39 ? 0xd9 : 0xa1))) : (x < 44 ? (x < 42 ? (x < 41 ? 0x6e : 0xdb) : (x < 43 ? 0x0f : 0x2c)) : (x < 46 ? (x < 45 ? 0x2b : 0x0e) : (x < 47 ? 0x91 : 0xf1))))
            : (x < 56 ? (x < 52 ? (x < 50 ? (x < 49 ? 0x59 : 0xd7) : (x < 51 ? 0x3a : 0xf4)) : (x < 54 ? (x < 53 ? 0x1a : 0x13) : (x < 55 ? 0x09 : 0x50))) : (x < 60 ? (x < 58 ? (x < 57 ? 0xa9 : 0x63) : (x < 59 ? 0x32 : 0xf5)) : (x < 62 ? (x < 61 ? 0xc9 : 0xcc) : (x < 63 ? 0xad : 0x0a))))))
        : (x < 96 ?
            (x < 80 ?
              (x < 72 ? (x < 68 ? (x < 66 ? (x < 65 ? 0x5b : 0x06) : (x < 67 ? 0xe6 : 0xf7)) : (x < 70 ? (x < 69 ? 0x47 : 0xbf) : (x < 71 ? 0xbe : 0x44))) : (x < 76 ? (x < 74 ? (x < 73 ? 0x67 : 0x7b) : (x < 75 ? 0xb7 : 0x21)) : (x < 78 ? (x < 77 ? 0xaf : 0x53) : (x < 79 ? 0x93 : 0xff))))
            : (x < 88 ? (x < 84 ? (x < 82 ? (x < 81 ? 0x37 : 0x08) : (x < 83 ? 0xae : 0x4d)) : (x < 86 ? (x < 85 ? 0xc4 : 0xd1) : (x < 87 ? 0x16 : 0xa4))) : (x < 92 ? (x < 90 ? (x < 89 ? 0xd6 : 0x30) : (x < 91 ? 0x07 : 0x40)) : (x < 94 ? (x < 93 ? 0x8b : 0x9d) : (x < 95 ? 0xbb : 0x8c)))))
          : (x < 112 ?
              (x < 104 ? (x < 100 ? (x < 98 ? (x < 97 ? 0xef : 0x81) : (x < 99 ? 0xa8 : 0x39)) : (x < 102 ? (x < 101 ? 0x1d : 0xd4) : (x < 103 ? 0x7a : 0x48))) : (x < 108 ? (x < 106 ? (x < 105 ? 0x0d : 0xe2) : (x < 107 ? 0xca : 0xb0)) : (x < 110 ? (x < 109 ? 0xc7 : 0xde) : (x < 111 ? 0x28 : 0xda))))
            : (x < 120 ? (x < 116 ? (x < 114 ? (x < 113 ? 0x97 : 0xd2) : (x < 115 ? 0xf2 : 0x84)) : (x < 118 ? (x < 117 ? 0x19 : 0xb3) : (x < 119 ? 0xb9 : 0x87))) : (x < 124 ? (x < 122 ? (x < 121 ? 0xa7 : 0xe4) : (x < 123 ? 0x66 : 0x49)) : (x < 126 ? (x < 125 ? 0x95 : 0x99) : (x < 127 ? 0x05 : 0xa3)))))))
      : (x < 192 ?
          (x < 160 ?
            (x < 144 ?
              (x < 136 ? (x < 132 ? (x < 130 ? (x < 129 ? 0xee : 0x61) : (x < 131 ? 0x03 : 0xc2)) : (x < 134 ? (x < 133 ? 0x73 : 0xf3) : (x < 135 ? 0xb8 : 0x77))) : (x < 140 ? (x < 138 ? (x < 137 ? 0xe0 : 0xf8) : (x < 139 ? 0x9c : 0x5c)) : (x < 142 ? (x < 141 ? 0x5f : 0xba) : (x < 143 ? 0x22 : 0xfa))))
            : (x < 152 ? (x < 148 ? (x < 146 ? (x < 145 ? 0xf0 : 0x2e) : (x < 147 ? 0xfe : 0x4e)) : (x < 150 ? (x < 149 ? 0x98 : 0x7c) : (x < 151 ? 0xd3 : 0x70))) : (x < 156 ? (x < 154 ? (x < 153 ? 0x94 : 0x7d) : (x < 155 ? 0xea : 0x11)) : (x < 158 ? (x < 157 ? 0x8a : 0x5d) : (x < 159 ? 0xbc : 0xec)))))
          : (x < 176 ?
              (x < 168 ? (x < 164 ? (x < 162 ? (x < 161 ? 0xd8 : 0x27) : (x < 163 ? 0x04 : 0x7f)) : (x < 166 ? (x < 165 ? 0x57 : 0x17) : (x < 167 ? 0xe5 : 0x78))) : (x < 172 ? (x < 170 ? (x < 169 ? 0x62 : 0x38) : (x < 171 ? 0xab : 0xaa)) : (x < 174 ? (x < 173 ? 0x0b : 0x3e) : (x < 175 ? 0x52 : 0x4c))))
            : (x < 184 ? (x < 180 ? (x < 178 ? (x < 177 ? 0x6b : 0xcb) : (x < 179 ? 0x18 : 0x75)) : (x < 182 ? (x < 181 ? 0xc0 : 0xfd) : (x < 183 ? 0x20 : 0x4a))) : (x < 188 ? (x < 186 ? (x < 185 ? 0x86 : 0x76) : (x < 187 ? 0x8d : 0x5e)) : (x < 190 ? (x < 189 ? 0x9e : 0xed) : (x < 191 ? 0x46 : 0x45))))))
        : (x < 224 ?
            (x < 208 ?
              (x < 200 ? (x < 196 ? (x < 194 ? (x < 193 ? 0xb4 : 0xfc) : (x < 195 ? 0x83 : 0x02)) : (x < 198 ? (x < 197 ? 0x54 : 0xd0) : (x < 199 ? 0xdf : 0x6c))) : (x < 204 ? (x < 202 ? (x < 201 ? 0xcd : 0x3c) : (x < 203 ? 0x6a : 0xb1)) : (x < 206 ? (x < 205 ? 0x3d : 0xc8) : (x < 207 ? 0x24 : 0xe8))))
            : (x < 216 ? (x < 212 ? (x < 210 ? (x < 209 ? 0xc5 : 0x55) : (x < 211 ? 0x71 : 0x96)) : (x < 214 ? (x < 213 ? 0x65 : 0x1c) : (x < 215 ? 0x58 : 0x31))) : (x < 220 ? (x < 218 ? (x < 217 ? 0xa0 : 0x26) : (x < 219 ? 0x6f : 0x29)) : (x < 222 ? (x < 221 ? 0x14 : 0x1f) : (x < 223 ? 0x6d : 0xc6)))))
          : (x < 240 ?
              (x < 232 ? (x < 228 ? (x < 226 ? (x < 225 ? 0x88 : 0xf9) : (x < 227 ? 0x69 : 0x0c)) : (x < 230 ? (x < 229 ? 0x79 : 0xa6) : (x < 231 ? 0x42 : 0xf6))) : (x < 236 ? (x < 234 ? (x < 233 ? 0xcf : 0x25) : (x < 235 ? 0x9a : 0x10)) : (x < 238 ? (x < 237 ? 0x9f : 0xbd) : (x < 239 ? 0x80 : 0x60))))
            : (x < 248 ? (x < 244 ? (x < 242 ? (x < 241 ? 0x90 : 0x2f) : (x < 243 ? 0x72 : 0x85)) : (x < 246 ? (x < 245 ? 0x33 : 0x3b) : (x < 247 ? 0xe7 : 0x43))) : (x < 252 ? (x < 250 ? (x < 249 ? 0x89 : 0xe1) : (x < 251 ? 0x8f : 0x23)) : (x < 254 ? (x < 253 ? 0xc1 : 0xb5) : (x < 255 ? 0x92 : 0x4f))))))));

  // Berlekamp dual-basis column vectors (4-way synced with check_spec_sync.py)
  logic integer CCSDS_TalConvToDual(integer j) =
    (j < 0 || j > 7) ? 0 :
      (j < 4 ?
        (j < 2 ? (j < 1 ? 0x8d : 0xef) : (j < 3 ? 0xec : 0x86))
      : (j < 6 ? (j < 5 ? 0xfa : 0x99) : (j < 7 ? 0xaf : 0x7b)));

  logic integer CCSDS_Tal1DualToConv(integer j) =
    (j < 0 || j > 7) ? 0 :
      (j < 4 ?
        (j < 2 ? (j < 1 ? 0xc5 : 0x42) : (j < 3 ? 0x2e : 0xfd))
      : (j < 6 ? (j < 5 ? 0xf0 : 0x79) : (j < 7 ? 0xac : 0xcc)));

  // Linear single-use Berlekamp dual-basis maps (Taltab / Tal1tab)
  logic integer CCSDS_ConvToDual(integer u) =
    ((((u >> 7) & 1) != 0) ? CCSDS_TalConvToDual(0) : 0) ^
    ((((u >> 6) & 1) != 0) ? CCSDS_TalConvToDual(1) : 0) ^
    ((((u >> 5) & 1) != 0) ? CCSDS_TalConvToDual(2) : 0) ^
    ((((u >> 4) & 1) != 0) ? CCSDS_TalConvToDual(3) : 0) ^
    ((((u >> 3) & 1) != 0) ? CCSDS_TalConvToDual(4) : 0) ^
    ((((u >> 2) & 1) != 0) ? CCSDS_TalConvToDual(5) : 0) ^
    ((((u >> 1) & 1) != 0) ? CCSDS_TalConvToDual(6) : 0) ^
    ((((u >> 0) & 1) != 0) ? CCSDS_TalConvToDual(7) : 0);

  logic integer CCSDS_DualToConv(integer z) =
    ((((z >> 7) & 1) != 0) ? CCSDS_Tal1DualToConv(0) : 0) ^
    ((((z >> 6) & 1) != 0) ? CCSDS_Tal1DualToConv(1) : 0) ^
    ((((z >> 5) & 1) != 0) ? CCSDS_Tal1DualToConv(2) : 0) ^
    ((((z >> 4) & 1) != 0) ? CCSDS_Tal1DualToConv(3) : 0) ^
    ((((z >> 3) & 1) != 0) ? CCSDS_Tal1DualToConv(4) : 0) ^
    ((((z >> 2) & 1) != 0) ? CCSDS_Tal1DualToConv(5) : 0) ^
    ((((z >> 1) & 1) != 0) ? CCSDS_Tal1DualToConv(6) : 0) ^
    ((((z >> 0) & 1) != 0) ? CCSDS_Tal1DualToConv(7) : 0);

  // Palindromic RS(255,223) generator polynomial g(x) leaves (c_0 .. c_16)
  logic integer CcsdsRsGenLeaf(integer i) =
    (i < 0 || i > 16) ? 0 :
      (i < 8 ?
        (i < 4 ?
          (i < 2 ? (i < 1 ? 0x01 : 0x5b) : (i < 3 ? 0x7f : 0x56))
        : (i < 6 ? (i < 5 ? 0x10 : 0x1e) : (i < 7 ? 0x0d : 0xeb)))
      : (i < 12 ?
          (i < 10 ? (i < 9 ? 0x61 : 0xa5) : (i < 11 ? 0x08 : 0x2a))
        : (i < 14 ? (i < 13 ? 0x36 : 0x56) : (i < 16 ? (i < 15 ? 0xab : 0x20) : 0x71))));

  logic integer CcsdsRsGenCoeff(integer i) =
    (i < 0 || i > 32) ? 0 :
      (i <= 16 ? CcsdsRsGenLeaf(i) : CcsdsRsGenLeaf(32 - i));
*/

/*@ terminates \true;
    exits \false;
    assigns \nothing;
    ensures \result == CCSDS_GfXtime(x);
*/
uint8_t ccsds_gf_xtime(uint8_t x);

/*@ terminates \true;
    exits \false;
    assigns \nothing;
    ensures \result == CCSDS_GfMul(a, b);
*/
uint8_t ccsds_gf_mul(uint8_t a, uint8_t b);

/*@ terminates \true;
    exits \false;
    assigns \nothing;
    ensures \result == CCSDS_GfMul(x, x);
*/
uint8_t ccsds_gf_sq(uint8_t x);

/*@ terminates \true;
    exits \false;
    assigns \nothing;
    ensures \result == CCSDS_GfPow(base, exp);
*/
uint8_t ccsds_gf_pow(uint8_t base, uint8_t exp);

/*@ terminates \true;
    exits \false;
    assigns \nothing;
    ensures \result == CCSDS_GfInv(x);
*/
uint8_t ccsds_gf_inv(uint8_t x);

/*@ terminates \true;
    exits \false;
    assigns \nothing;
    ensures \result == CCSDS_GfMul(a, CCSDS_GfInv(b));
*/
uint8_t ccsds_gf_div(uint8_t a, uint8_t b);

/*@ terminates \true;
    exits \false;
    assigns \nothing;
    ensures \result == CCSDS_ConvToDual(u);
    ensures CCSDS_DualToConv(\result) == u;
*/
uint8_t ccsds_conv_to_dual(uint8_t u);

/*@ terminates \true;
    exits \false;
    assigns \nothing;
    ensures \result == CCSDS_DualToConv(z);
    ensures CCSDS_ConvToDual(\result) == z;
*/
uint8_t ccsds_dual_to_conv(uint8_t z);

/*@ terminates \true;
    exits \false;
    assigns \nothing;
    ensures \result == CcsdsRsGenCoeff(i);
    ensures i <= 32 ==> \result == CcsdsRsGenCoeff(32 - i);
*/
uint8_t ccsds_rs_gen_coeff(uint8_t i);

#endif /* CCSDS_GF256_SPEC_H */
