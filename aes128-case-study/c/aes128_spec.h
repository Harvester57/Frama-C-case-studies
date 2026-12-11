/* Closed ACSL mathematical specification of AES-128 (FIPS-197 Sections 5.1-5.3),
 * transcribed directly from the pinned NSA Foundation Cryptol reference:
 *   - Fork:   https://github.com/manthonyaiello/Foundation
 *   - Tag:    spark-v1.0 (commit 502c5b393ad70b2116eefef75a6d201e5c4b0fcb)
 *   - Files:  algorithms/AES/{Types,GF28,SBox,KeyExpansion,Cipher,Main}.cry
 * Zero uninterpreted logic symbols and zero unproved axioms.
 */
#ifndef AES128_SPEC_H
#define AES128_SPEC_H

#include "aes128.h"

/*@
  logic integer AES_SBox(integer x) =
    (x < 0 || x > 255) ? 0 :
      (x < 128 ?
        (x < 64 ?
          (x < 32 ?
            (x < 16 ?
              (x < 8 ?
                (x < 4 ? (x < 2 ? (x < 1 ? 0x63 : 0x7c) : (x < 3 ? 0x77 : 0x7b)) : (x < 6 ? (x < 5 ? 0xf2 : 0x6b) : (x < 7 ? 0x6f : 0xc5)))
              : (x < 12 ? (x < 10 ? (x < 9 ? 0x30 : 0x01) : (x < 11 ? 0x67 : 0x2b)) : (x < 14 ? (x < 13 ? 0xfe : 0xd7) : (x < 15 ? 0xab : 0x76))))
            : (x < 24 ?
                (x < 20 ? (x < 18 ? (x < 17 ? 0xca : 0x82) : (x < 19 ? 0xc9 : 0x7d)) : (x < 22 ? (x < 21 ? 0xfa : 0x59) : (x < 23 ? 0x47 : 0xf0)))
              : (x < 28 ? (x < 26 ? (x < 25 ? 0xad : 0xd4) : (x < 27 ? 0xa2 : 0xaf)) : (x < 30 ? (x < 29 ? 0x9c : 0xa4) : (x < 31 ? 0x72 : 0xc0)))))
          : (x < 48 ?
              (x < 40 ?
                (x < 36 ? (x < 34 ? (x < 33 ? 0xb7 : 0xfd) : (x < 35 ? 0x93 : 0x26)) : (x < 38 ? (x < 37 ? 0x36 : 0x3f) : (x < 39 ? 0xf7 : 0xcc)))
              : (x < 44 ? (x < 42 ? (x < 41 ? 0x34 : 0xa5) : (x < 43 ? 0xe5 : 0xf1)) : (x < 46 ? (x < 45 ? 0x71 : 0xd8) : (x < 47 ? 0x31 : 0x15))))
            : (x < 56 ?
                (x < 52 ? (x < 50 ? (x < 49 ? 0x04 : 0xc7) : (x < 51 ? 0x23 : 0xc3)) : (x < 54 ? (x < 53 ? 0x18 : 0x96) : (x < 55 ? 0x05 : 0x9a)))
              : (x < 60 ? (x < 58 ? (x < 57 ? 0x07 : 0x12) : (x < 59 ? 0x80 : 0xe2)) : (x < 62 ? (x < 61 ? 0xeb : 0x27) : (x < 63 ? 0xb2 : 0x75))))))
        : (x < 96 ?
            (x < 80 ?
              (x < 72 ?
                (x < 68 ? (x < 66 ? (x < 65 ? 0x09 : 0x83) : (x < 67 ? 0x2c : 0x1a)) : (x < 70 ? (x < 69 ? 0x1b : 0x6e) : (x < 71 ? 0x5a : 0xa0)))
              : (x < 76 ? (x < 74 ? (x < 73 ? 0x52 : 0x3b) : (x < 75 ? 0xd6 : 0xb3)) : (x < 78 ? (x < 77 ? 0x29 : 0xe3) : (x < 79 ? 0x2f : 0x84))))
            : (x < 88 ?
                (x < 84 ? (x < 82 ? (x < 81 ? 0x53 : 0xd1) : (x < 83 ? 0x00 : 0xed)) : (x < 86 ? (x < 85 ? 0x20 : 0xfc) : (x < 87 ? 0xb1 : 0x5b)))
              : (x < 92 ? (x < 90 ? (x < 89 ? 0x6a : 0xcb) : (x < 91 ? 0xbe : 0x39)) : (x < 94 ? (x < 93 ? 0x4a : 0x4c) : (x < 95 ? 0x58 : 0xcf)))))
          : (x < 112 ?
              (x < 104 ?
                (x < 100 ? (x < 98 ? (x < 97 ? 0xd0 : 0xef) : (x < 99 ? 0xaa : 0xfb)) : (x < 102 ? (x < 101 ? 0x43 : 0x4d) : (x < 103 ? 0x33 : 0x85)))
              : (x < 108 ? (x < 106 ? (x < 105 ? 0x45 : 0xf9) : (x < 107 ? 0x02 : 0x7f)) : (x < 110 ? (x < 109 ? 0x50 : 0x3c) : (x < 111 ? 0x9f : 0xa8))))
            : (x < 120 ?
                (x < 116 ? (x < 114 ? (x < 113 ? 0x51 : 0xa3) : (x < 115 ? 0x40 : 0x8f)) : (x < 118 ? (x < 117 ? 0x92 : 0x9d) : (x < 119 ? 0x38 : 0xf5)))
              : (x < 124 ? (x < 122 ? (x < 121 ? 0xbc : 0xb6) : (x < 123 ? 0xda : 0x21)) : (x < 126 ? (x < 125 ? 0x10 : 0xff) : (x < 127 ? 0xf3 : 0xd2)))))))
      : (x < 192 ?
          (x < 160 ?
            (x < 144 ?
              (x < 136 ?
                (x < 132 ? (x < 130 ? (x < 129 ? 0xcd : 0x0c) : (x < 131 ? 0x13 : 0xec)) : (x < 134 ? (x < 133 ? 0x5f : 0x97) : (x < 135 ? 0x44 : 0x17)))
              : (x < 140 ? (x < 138 ? (x < 137 ? 0xc4 : 0xa7) : (x < 139 ? 0x7e : 0x3d)) : (x < 142 ? (x < 141 ? 0x64 : 0x5d) : (x < 143 ? 0x19 : 0x73))))
            : (x < 152 ?
                (x < 148 ? (x < 146 ? (x < 145 ? 0x60 : 0x81) : (x < 147 ? 0x4f : 0xdc)) : (x < 150 ? (x < 149 ? 0x22 : 0x2a) : (x < 151 ? 0x90 : 0x88)))
              : (x < 156 ? (x < 154 ? (x < 153 ? 0x46 : 0xee) : (x < 155 ? 0xb8 : 0x14)) : (x < 158 ? (x < 157 ? 0xde : 0x5e) : (x < 159 ? 0x0b : 0xdb)))))
          : (x < 176 ?
              (x < 168 ?
                (x < 164 ? (x < 162 ? (x < 161 ? 0xe0 : 0x32) : (x < 163 ? 0x3a : 0x0a)) : (x < 166 ? (x < 165 ? 0x49 : 0x06) : (x < 167 ? 0x24 : 0x5c)))
              : (x < 172 ? (x < 170 ? (x < 169 ? 0xc2 : 0xd3) : (x < 171 ? 0xac : 0x62)) : (x < 174 ? (x < 173 ? 0x91 : 0x95) : (x < 175 ? 0xe4 : 0x79))))
            : (x < 184 ?
                (x < 180 ? (x < 178 ? (x < 177 ? 0xe7 : 0xc8) : (x < 179 ? 0x37 : 0x6d)) : (x < 182 ? (x < 181 ? 0x8d : 0xd5) : (x < 183 ? 0x4e : 0xa9)))
              : (x < 188 ? (x < 186 ? (x < 185 ? 0x6c : 0x56) : (x < 187 ? 0xf4 : 0xea)) : (x < 190 ? (x < 189 ? 0x65 : 0x7a) : (x < 191 ? 0xae : 0x08))))))
        : (x < 224 ?
            (x < 208 ?
              (x < 200 ?
                (x < 196 ? (x < 194 ? (x < 193 ? 0xba : 0x78) : (x < 195 ? 0x25 : 0x2e)) : (x < 198 ? (x < 197 ? 0x1c : 0xa6) : (x < 199 ? 0xb4 : 0xc6)))
              : (x < 204 ? (x < 202 ? (x < 201 ? 0xe8 : 0xdd) : (x < 203 ? 0x74 : 0x1f)) : (x < 206 ? (x < 205 ? 0x4b : 0xbd) : (x < 207 ? 0x8b : 0x8a))))
            : (x < 216 ?
                (x < 212 ? (x < 210 ? (x < 209 ? 0x70 : 0x3e) : (x < 211 ? 0xb5 : 0x66)) : (x < 214 ? (x < 213 ? 0x48 : 0x03) : (x < 215 ? 0xf6 : 0x0e)))
              : (x < 220 ? (x < 218 ? (x < 217 ? 0x61 : 0x35) : (x < 219 ? 0x57 : 0xb9)) : (x < 222 ? (x < 221 ? 0x86 : 0xc1) : (x < 223 ? 0x1d : 0x9e)))))
          : (x < 240 ?
              (x < 232 ?
                (x < 228 ? (x < 226 ? (x < 225 ? 0xe1 : 0xf8) : (x < 227 ? 0x98 : 0x11)) : (x < 230 ? (x < 229 ? 0x69 : 0xd9) : (x < 231 ? 0x8e : 0x94)))
              : (x < 236 ? (x < 234 ? (x < 233 ? 0x9b : 0x1e) : (x < 235 ? 0x87 : 0xe9)) : (x < 238 ? (x < 237 ? 0xce : 0x55) : (x < 239 ? 0x28 : 0xdf))))
            : (x < 248 ?
                (x < 244 ? (x < 242 ? (x < 241 ? 0x8c : 0xa1) : (x < 243 ? 0x89 : 0x0d)) : (x < 246 ? (x < 245 ? 0xbf : 0xe6) : (x < 247 ? 0x42 : 0x68)))
              : (x < 252 ? (x < 250 ? (x < 249 ? 0x41 : 0x99) : (x < 251 ? 0x2d : 0x0f)) : (x < 254 ? (x < 253 ? 0xb0 : 0x54) : (x < 255 ? 0xbb : 0x16))))))));

  logic integer AES_InvSBox(integer x) =
    (x < 0 || x > 255) ? 0 :
      (x < 128 ?
        (x < 64 ?
          (x < 32 ?
            (x < 16 ?
              (x < 8 ?
                (x < 4 ? (x < 2 ? (x < 1 ? 0x52 : 0x09) : (x < 3 ? 0x6a : 0xd5)) : (x < 6 ? (x < 5 ? 0x30 : 0x36) : (x < 7 ? 0xa5 : 0x38)))
              : (x < 12 ? (x < 10 ? (x < 9 ? 0xbf : 0x40) : (x < 11 ? 0xa3 : 0x9e)) : (x < 14 ? (x < 13 ? 0x81 : 0xf3) : (x < 15 ? 0xd7 : 0xfb))))
            : (x < 24 ?
                (x < 20 ? (x < 18 ? (x < 17 ? 0x7c : 0xe3) : (x < 19 ? 0x39 : 0x82)) : (x < 22 ? (x < 21 ? 0x9b : 0x2f) : (x < 23 ? 0xff : 0x87)))
              : (x < 28 ? (x < 26 ? (x < 25 ? 0x34 : 0x8e) : (x < 27 ? 0x43 : 0x44)) : (x < 30 ? (x < 29 ? 0xc4 : 0xde) : (x < 31 ? 0xe9 : 0xcb)))))
          : (x < 48 ?
              (x < 40 ?
                (x < 36 ? (x < 34 ? (x < 33 ? 0x54 : 0x7b) : (x < 35 ? 0x94 : 0x32)) : (x < 38 ? (x < 37 ? 0xa6 : 0xc2) : (x < 39 ? 0x23 : 0x3d)))
              : (x < 44 ? (x < 42 ? (x < 41 ? 0xee : 0x4c) : (x < 43 ? 0x95 : 0x0b)) : (x < 46 ? (x < 45 ? 0x42 : 0xfa) : (x < 47 ? 0xc3 : 0x4e))))
            : (x < 56 ?
                (x < 52 ? (x < 50 ? (x < 49 ? 0x08 : 0x2e) : (x < 51 ? 0xa1 : 0x66)) : (x < 54 ? (x < 53 ? 0x28 : 0xd9) : (x < 55 ? 0x24 : 0xb2)))
              : (x < 60 ? (x < 58 ? (x < 57 ? 0x76 : 0x5b) : (x < 59 ? 0xa2 : 0x49)) : (x < 62 ? (x < 61 ? 0x6d : 0x8b) : (x < 63 ? 0xd1 : 0x25))))))
        : (x < 96 ?
            (x < 80 ?
              (x < 72 ?
                (x < 68 ? (x < 66 ? (x < 65 ? 0x72 : 0xf8) : (x < 67 ? 0xf6 : 0x64)) : (x < 70 ? (x < 69 ? 0x86 : 0x68) : (x < 71 ? 0x98 : 0x16)))
              : (x < 76 ? (x < 74 ? (x < 73 ? 0xd4 : 0xa4) : (x < 75 ? 0x5c : 0xcc)) : (x < 78 ? (x < 77 ? 0x5d : 0x65) : (x < 79 ? 0xb6 : 0x92))))
            : (x < 88 ?
                (x < 84 ? (x < 82 ? (x < 81 ? 0x6c : 0x70) : (x < 83 ? 0x48 : 0x50)) : (x < 86 ? (x < 85 ? 0xfd : 0xed) : (x < 87 ? 0xb9 : 0xda)))
              : (x < 92 ? (x < 90 ? (x < 89 ? 0x5e : 0x15) : (x < 91 ? 0x46 : 0x57)) : (x < 94 ? (x < 93 ? 0xa7 : 0x8d) : (x < 95 ? 0x9d : 0x84)))))
          : (x < 112 ?
              (x < 104 ?
                (x < 100 ? (x < 98 ? (x < 97 ? 0x90 : 0xd8) : (x < 99 ? 0xab : 0x00)) : (x < 102 ? (x < 101 ? 0x8c : 0xbc) : (x < 103 ? 0xd3 : 0x0a)))
              : (x < 108 ? (x < 106 ? (x < 105 ? 0xf7 : 0xe4) : (x < 107 ? 0x58 : 0x05)) : (x < 110 ? (x < 109 ? 0xb8 : 0xb3) : (x < 111 ? 0x45 : 0x06))))
            : (x < 120 ?
                (x < 116 ? (x < 114 ? (x < 113 ? 0xd0 : 0x2c) : (x < 115 ? 0x1e : 0x8f)) : (x < 118 ? (x < 117 ? 0xca : 0x3f) : (x < 119 ? 0x0f : 0x02)))
              : (x < 124 ? (x < 122 ? (x < 121 ? 0xc1 : 0xaf) : (x < 123 ? 0xbd : 0x03)) : (x < 126 ? (x < 125 ? 0x01 : 0x13) : (x < 127 ? 0x8a : 0x6b)))))))
      : (x < 192 ?
          (x < 160 ?
            (x < 144 ?
              (x < 136 ?
                (x < 132 ? (x < 130 ? (x < 129 ? 0x3a : 0x91) : (x < 131 ? 0x11 : 0x41)) : (x < 134 ? (x < 133 ? 0x4f : 0x67) : (x < 135 ? 0xdc : 0xea)))
              : (x < 140 ? (x < 138 ? (x < 137 ? 0x97 : 0xf2) : (x < 139 ? 0xcf : 0xce)) : (x < 142 ? (x < 141 ? 0xf0 : 0xb4) : (x < 143 ? 0xe6 : 0x73))))
            : (x < 152 ?
                (x < 148 ? (x < 146 ? (x < 145 ? 0x96 : 0xac) : (x < 147 ? 0x74 : 0x22)) : (x < 150 ? (x < 149 ? 0xe7 : 0xad) : (x < 151 ? 0x35 : 0x85)))
              : (x < 156 ? (x < 154 ? (x < 153 ? 0xe2 : 0xf9) : (x < 155 ? 0x37 : 0xe8)) : (x < 158 ? (x < 157 ? 0x1c : 0x75) : (x < 159 ? 0xdf : 0x6e)))))
          : (x < 176 ?
              (x < 168 ?
                (x < 164 ? (x < 162 ? (x < 161 ? 0x47 : 0xf1) : (x < 163 ? 0x1a : 0x71)) : (x < 166 ? (x < 165 ? 0x1d : 0x29) : (x < 167 ? 0xc5 : 0x89)))
              : (x < 172 ? (x < 170 ? (x < 169 ? 0x6f : 0xb7) : (x < 171 ? 0x62 : 0x0e)) : (x < 174 ? (x < 173 ? 0xaa : 0x18) : (x < 175 ? 0xbe : 0x1b))))
            : (x < 184 ?
                (x < 180 ? (x < 178 ? (x < 177 ? 0xfc : 0x56) : (x < 179 ? 0x3e : 0x4b)) : (x < 182 ? (x < 181 ? 0xc6 : 0xd2) : (x < 183 ? 0x79 : 0x20)))
              : (x < 188 ? (x < 186 ? (x < 185 ? 0x9a : 0xdb) : (x < 187 ? 0xc0 : 0xfe)) : (x < 190 ? (x < 189 ? 0x78 : 0xcd) : (x < 191 ? 0x5a : 0xf4))))))
        : (x < 224 ?
            (x < 208 ?
              (x < 200 ?
                (x < 196 ? (x < 194 ? (x < 193 ? 0x1f : 0xdd) : (x < 195 ? 0xa8 : 0x33)) : (x < 198 ? (x < 197 ? 0x88 : 0x07) : (x < 199 ? 0xc7 : 0x31)))
              : (x < 204 ? (x < 202 ? (x < 201 ? 0xb1 : 0x12) : (x < 203 ? 0x10 : 0x59)) : (x < 206 ? (x < 205 ? 0x27 : 0x80) : (x < 207 ? 0xec : 0x5f))))
            : (x < 216 ?
                (x < 212 ? (x < 210 ? (x < 209 ? 0x60 : 0x51) : (x < 211 ? 0x7f : 0xa9)) : (x < 214 ? (x < 213 ? 0x19 : 0xb5) : (x < 215 ? 0x4a : 0x0d)))
              : (x < 220 ? (x < 218 ? (x < 217 ? 0x2d : 0xe5) : (x < 219 ? 0x7a : 0x9f)) : (x < 222 ? (x < 221 ? 0x93 : 0xc9) : (x < 223 ? 0x9c : 0xef)))))
          : (x < 240 ?
              (x < 232 ?
                (x < 228 ? (x < 226 ? (x < 225 ? 0xa0 : 0xe0) : (x < 227 ? 0x3b : 0x4d)) : (x < 230 ? (x < 229 ? 0xae : 0x2a) : (x < 231 ? 0xf5 : 0xb0)))
              : (x < 236 ? (x < 234 ? (x < 233 ? 0xc8 : 0xeb) : (x < 235 ? 0xbb : 0x3c)) : (x < 238 ? (x < 237 ? 0x83 : 0x53) : (x < 239 ? 0x99 : 0x61))))
            : (x < 248 ?
                (x < 244 ? (x < 242 ? (x < 241 ? 0x17 : 0x2b) : (x < 243 ? 0x04 : 0x7e)) : (x < 246 ? (x < 245 ? 0xba : 0x77) : (x < 247 ? 0xd6 : 0x26)))
              : (x < 252 ? (x < 250 ? (x < 249 ? 0xe1 : 0x69) : (x < 251 ? 0x14 : 0x63)) : (x < 254 ? (x < 253 ? 0x55 : 0x21) : (x < 255 ? 0x0c : 0x7d))))))));

  logic integer AES_XTime(integer x) =
    (((x << 1) & 0xff) ^ (((x & 0x80) != 0) ? 0x1b : 0));

  logic integer AES_GFMul2(integer x) = AES_XTime(x);

  logic integer AES_GFMul3(integer x) = AES_XTime(x) ^ x;

  logic integer AES_GFMul9(integer x) =
    AES_XTime(AES_XTime(AES_XTime(x))) ^ x;

  logic integer AES_GFMul11(integer x) =
    AES_XTime(AES_XTime(AES_XTime(x))) ^ AES_XTime(x) ^ x;

  logic integer AES_GFMul13(integer x) =
    AES_XTime(AES_XTime(AES_XTime(x))) ^ AES_XTime(AES_XTime(x)) ^ x;

  logic integer AES_GFMul14(integer x) =
    AES_XTime(AES_XTime(AES_XTime(x))) ^ AES_XTime(AES_XTime(x)) ^ AES_XTime(x);

  logic integer AES_GFMulBit(integer a, integer b, integer bit) =
    (((b >> bit) & 1) != 0) ? a : 0;

  // Linear Horner GF(2^8) multiplication matching Foundation GF28.cry line 32
  logic integer AES_GFMul(integer a, integer b) =
    \let m7 = (((b >> 7) & 1) != 0) ? a : 0;
    \let m6 = (((m7 << 1) & 0xff) ^ (((m7 & 0x80) != 0) ? 0x1b : 0)) ^ ((((b >> 6) & 1) != 0) ? a : 0);
    \let m5 = (((m6 << 1) & 0xff) ^ (((m6 & 0x80) != 0) ? 0x1b : 0)) ^ ((((b >> 5) & 1) != 0) ? a : 0);
    \let m4 = (((m5 << 1) & 0xff) ^ (((m5 & 0x80) != 0) ? 0x1b : 0)) ^ ((((b >> 4) & 1) != 0) ? a : 0);
    \let m3 = (((m4 << 1) & 0xff) ^ (((m4 & 0x80) != 0) ? 0x1b : 0)) ^ ((((b >> 3) & 1) != 0) ? a : 0);
    \let m2 = (((m3 << 1) & 0xff) ^ (((m3 & 0x80) != 0) ? 0x1b : 0)) ^ ((((b >> 2) & 1) != 0) ? a : 0);
    \let m1 = (((m2 << 1) & 0xff) ^ (((m2 & 0x80) != 0) ? 0x1b : 0)) ^ ((((b >> 1) & 1) != 0) ? a : 0);
    (((m1 << 1) & 0xff) ^ (((m1 & 0x80) != 0) ? 0x1b : 0)) ^ ((((b >> 0) & 1) != 0) ? a : 0);

  logic integer AES_GFInv(integer x) =
    (x < 0 || x > 255) ? 0 :
      (x < 128 ?
        (x < 64 ?
          (x < 32 ?
            (x < 16 ?
              (x < 8 ?
                (x < 4 ? (x < 2 ? (x < 1 ? 0x00 : 0x01) : (x < 3 ? 0x8d : 0xf6)) : (x < 6 ? (x < 5 ? 0xcb : 0x52) : (x < 7 ? 0x7b : 0xd1)))
              : (x < 12 ? (x < 10 ? (x < 9 ? 0xe8 : 0x4f) : (x < 11 ? 0x29 : 0xc0)) : (x < 14 ? (x < 13 ? 0xb0 : 0xe1) : (x < 15 ? 0xe5 : 0xc7))))
            : (x < 24 ?
                (x < 20 ? (x < 18 ? (x < 17 ? 0x74 : 0xb4) : (x < 19 ? 0xaa : 0x4b)) : (x < 22 ? (x < 21 ? 0x99 : 0x2b) : (x < 23 ? 0x60 : 0x5f)))
              : (x < 28 ? (x < 26 ? (x < 25 ? 0x58 : 0x3f) : (x < 27 ? 0xfd : 0xcc)) : (x < 30 ? (x < 29 ? 0xff : 0x40) : (x < 31 ? 0xee : 0xb2)))))
          : (x < 48 ?
              (x < 40 ?
                (x < 36 ? (x < 34 ? (x < 33 ? 0x3a : 0x6e) : (x < 35 ? 0x5a : 0xf1)) : (x < 38 ? (x < 37 ? 0x55 : 0x4d) : (x < 39 ? 0xa8 : 0xc9)))
              : (x < 44 ? (x < 42 ? (x < 41 ? 0xc1 : 0x0a) : (x < 43 ? 0x98 : 0x15)) : (x < 46 ? (x < 45 ? 0x30 : 0x44) : (x < 47 ? 0xa2 : 0xc2))))
            : (x < 56 ?
                (x < 52 ? (x < 50 ? (x < 49 ? 0x2c : 0x45) : (x < 51 ? 0x92 : 0x6c)) : (x < 54 ? (x < 53 ? 0xf3 : 0x39) : (x < 55 ? 0x66 : 0x42)))
              : (x < 60 ? (x < 58 ? (x < 57 ? 0xf2 : 0x35) : (x < 59 ? 0x20 : 0x6f)) : (x < 62 ? (x < 61 ? 0x77 : 0xbb) : (x < 63 ? 0x59 : 0x19))))))
        : (x < 96 ?
            (x < 80 ?
              (x < 72 ?
                (x < 68 ? (x < 66 ? (x < 65 ? 0x1d : 0xfe) : (x < 67 ? 0x37 : 0x67)) : (x < 70 ? (x < 69 ? 0x2d : 0x31) : (x < 71 ? 0xf5 : 0x69)))
              : (x < 76 ? (x < 74 ? (x < 73 ? 0xa7 : 0x64) : (x < 75 ? 0xab : 0x13)) : (x < 78 ? (x < 77 ? 0x54 : 0x25) : (x < 79 ? 0xe9 : 0x09))))
            : (x < 88 ?
                (x < 84 ? (x < 82 ? (x < 81 ? 0xed : 0x5c) : (x < 83 ? 0x05 : 0xca)) : (x < 86 ? (x < 85 ? 0x4c : 0x24) : (x < 87 ? 0x87 : 0xbf)))
              : (x < 92 ? (x < 90 ? (x < 89 ? 0x18 : 0x3e) : (x < 91 ? 0x22 : 0xf0)) : (x < 94 ? (x < 93 ? 0x51 : 0xec) : (x < 95 ? 0x61 : 0x17)))))
          : (x < 112 ?
              (x < 104 ?
                (x < 100 ? (x < 98 ? (x < 97 ? 0x16 : 0x5e) : (x < 99 ? 0xaf : 0xd3)) : (x < 102 ? (x < 101 ? 0x49 : 0xa6) : (x < 103 ? 0x36 : 0x43)))
              : (x < 108 ? (x < 106 ? (x < 105 ? 0xf4 : 0x47) : (x < 107 ? 0x91 : 0xdf)) : (x < 110 ? (x < 109 ? 0x33 : 0x93) : (x < 111 ? 0x21 : 0x3b))))
            : (x < 120 ?
                (x < 116 ? (x < 114 ? (x < 113 ? 0x79 : 0xb7) : (x < 115 ? 0x97 : 0x85)) : (x < 118 ? (x < 117 ? 0x10 : 0xb5) : (x < 119 ? 0xba : 0x3c)))
              : (x < 124 ? (x < 122 ? (x < 121 ? 0xb6 : 0x70) : (x < 123 ? 0xd0 : 0x06)) : (x < 126 ? (x < 125 ? 0xa1 : 0xfa) : (x < 127 ? 0x81 : 0x82)))))))
      : (x < 192 ?
          (x < 160 ?
            (x < 144 ?
              (x < 136 ?
                (x < 132 ? (x < 130 ? (x < 129 ? 0x83 : 0x7e) : (x < 131 ? 0x7f : 0x80)) : (x < 134 ? (x < 133 ? 0x96 : 0x73) : (x < 135 ? 0xbe : 0x56)))
              : (x < 140 ? (x < 138 ? (x < 137 ? 0x9b : 0x9e) : (x < 139 ? 0x95 : 0xd9)) : (x < 142 ? (x < 141 ? 0xf7 : 0x02) : (x < 143 ? 0xb9 : 0xa4))))
            : (x < 152 ?
                (x < 148 ? (x < 146 ? (x < 145 ? 0xde : 0x6a) : (x < 147 ? 0x32 : 0x6d)) : (x < 150 ? (x < 149 ? 0xd8 : 0x8a) : (x < 151 ? 0x84 : 0x72)))
              : (x < 156 ? (x < 154 ? (x < 153 ? 0x2a : 0x14) : (x < 155 ? 0x9f : 0x88)) : (x < 158 ? (x < 157 ? 0xf9 : 0xdc) : (x < 159 ? 0x89 : 0x9a)))))
          : (x < 176 ?
              (x < 168 ?
                (x < 164 ? (x < 162 ? (x < 161 ? 0xfb : 0x7c) : (x < 163 ? 0x2e : 0xc3)) : (x < 166 ? (x < 165 ? 0x8f : 0xb8) : (x < 167 ? 0x65 : 0x48)))
              : (x < 172 ? (x < 170 ? (x < 169 ? 0x26 : 0xc8) : (x < 171 ? 0x12 : 0x4a)) : (x < 174 ? (x < 173 ? 0xce : 0xe7) : (x < 175 ? 0xd2 : 0x62))))
            : (x < 184 ?
                (x < 180 ? (x < 178 ? (x < 177 ? 0x0c : 0xe0) : (x < 179 ? 0x1f : 0xef)) : (x < 182 ? (x < 181 ? 0x11 : 0x75) : (x < 183 ? 0x78 : 0x71)))
              : (x < 188 ? (x < 186 ? (x < 185 ? 0xa5 : 0x8e) : (x < 187 ? 0x76 : 0x3d)) : (x < 190 ? (x < 189 ? 0xbd : 0xbc) : (x < 191 ? 0x86 : 0x57))))))
        : (x < 224 ?
            (x < 208 ?
              (x < 200 ?
                (x < 196 ? (x < 194 ? (x < 193 ? 0x0b : 0x28) : (x < 195 ? 0x2f : 0xa3)) : (x < 198 ? (x < 197 ? 0xda : 0xd4) : (x < 199 ? 0xe4 : 0x0f)))
              : (x < 204 ? (x < 202 ? (x < 201 ? 0xa9 : 0x27) : (x < 203 ? 0x53 : 0x04)) : (x < 206 ? (x < 205 ? 0x1b : 0xfc) : (x < 207 ? 0xac : 0xe6))))
            : (x < 216 ?
                (x < 212 ? (x < 210 ? (x < 209 ? 0x7a : 0x07) : (x < 211 ? 0xae : 0x63)) : (x < 214 ? (x < 213 ? 0xc5 : 0xdb) : (x < 215 ? 0xe2 : 0xea)))
              : (x < 220 ? (x < 218 ? (x < 217 ? 0x94 : 0x8b) : (x < 219 ? 0xc4 : 0xd5)) : (x < 222 ? (x < 221 ? 0x9d : 0xf8) : (x < 223 ? 0x90 : 0x6b)))))
          : (x < 240 ?
              (x < 232 ?
                (x < 228 ? (x < 226 ? (x < 225 ? 0xb1 : 0x0d) : (x < 227 ? 0xd6 : 0xeb)) : (x < 230 ? (x < 229 ? 0xc6 : 0x0e) : (x < 231 ? 0xcf : 0xad)))
              : (x < 236 ? (x < 234 ? (x < 233 ? 0x08 : 0x4e) : (x < 235 ? 0xd7 : 0xe3)) : (x < 238 ? (x < 237 ? 0x5d : 0x50) : (x < 239 ? 0x1e : 0xb3))))
            : (x < 248 ?
                (x < 244 ? (x < 242 ? (x < 241 ? 0x5b : 0x23) : (x < 243 ? 0x38 : 0x34)) : (x < 246 ? (x < 245 ? 0x68 : 0x46) : (x < 247 ? 0x03 : 0x8c)))
              : (x < 252 ? (x < 250 ? (x < 249 ? 0xdd : 0x9c) : (x < 251 ? 0x7d : 0xa0)) : (x < 254 ? (x < 253 ? 0xcd : 0x1a) : (x < 255 ? 0x41 : 0x1c))))))));

  logic integer AES_RotL8(integer y, integer k) =
    (((y << k) | (y >> (8 - k))) & 0xff);

  logic integer AES_Affine(integer y) =
    y ^ AES_RotL8(y, 1) ^ AES_RotL8(y, 2) ^ AES_RotL8(y, 3) ^ AES_RotL8(y, 4) ^ 0x63;

  logic integer AES_InvAffine(integer y) =
    AES_RotL8(y, 1) ^ AES_RotL8(y, 3) ^ AES_RotL8(y, 6) ^ 0x05;

  logic aes_word_t AES_WithWord(aes_word_t base, integer b0, integer b1, integer b2, integer b3) =
    { base \with .b0 = (uint8_t)b0, .b1 = (uint8_t)b1, .b2 = (uint8_t)b2, .b3 = (uint8_t)b3 };

  logic aes_block_t AES_WithBlock(aes_block_t base, aes_word_t c0, aes_word_t c1, aes_word_t c2, aes_word_t c3) =
    { base \with .c0 = c0, .c1 = c1, .c2 = c2, .c3 = c3 };

  logic aes_word_t AES_XorWord(aes_word_t a, aes_word_t b) =
    AES_WithWord(a, a.b0 ^ b.b0, a.b1 ^ b.b1, a.b2 ^ b.b2, a.b3 ^ b.b3);

  logic aes_word_t AES_RotWord(aes_word_t w) =
    AES_WithWord(w, w.b1, w.b2, w.b3, w.b0);

  logic aes_word_t AES_SubWord(aes_word_t w) =
    AES_WithWord(w, AES_SBox(w.b0), AES_SBox(w.b1), AES_SBox(w.b2), AES_SBox(w.b3));

  logic aes_word_t AES_InvSubWord(aes_word_t w) =
    AES_WithWord(w, AES_InvSBox(w.b0), AES_InvSBox(w.b1), AES_InvSBox(w.b2), AES_InvSBox(w.b3));

  logic aes_block_t AES_SubBytes(aes_block_t s) =
    AES_WithBlock(s,
      AES_SubWord(s.c0),
      AES_SubWord(s.c1),
      AES_SubWord(s.c2),
      AES_SubWord(s.c3));

  logic aes_block_t AES_InvSubBytes(aes_block_t s) =
    AES_WithBlock(s,
      AES_InvSubWord(s.c0),
      AES_InvSubWord(s.c1),
      AES_InvSubWord(s.c2),
      AES_InvSubWord(s.c3));

  logic aes_block_t AES_ShiftRows(aes_block_t s) =
    AES_WithBlock(s,
      AES_WithWord(s.c0, s.c0.b0, s.c1.b1, s.c2.b2, s.c3.b3),
      AES_WithWord(s.c1, s.c1.b0, s.c2.b1, s.c3.b2, s.c0.b3),
      AES_WithWord(s.c2, s.c2.b0, s.c3.b1, s.c0.b2, s.c1.b3),
      AES_WithWord(s.c3, s.c3.b0, s.c0.b1, s.c1.b2, s.c2.b3));

  logic aes_block_t AES_InvShiftRows(aes_block_t s) =
    AES_WithBlock(s,
      AES_WithWord(s.c0, s.c0.b0, s.c3.b1, s.c2.b2, s.c1.b3),
      AES_WithWord(s.c1, s.c1.b0, s.c0.b1, s.c3.b2, s.c2.b3),
      AES_WithWord(s.c2, s.c2.b0, s.c1.b1, s.c0.b2, s.c3.b3),
      AES_WithWord(s.c3, s.c3.b0, s.c2.b1, s.c1.b2, s.c0.b3));

  logic aes_word_t AES_MixWord(aes_word_t w) =
    AES_WithWord(w,
      AES_GFMul2(w.b0) ^ AES_GFMul3(w.b1) ^ w.b2 ^ w.b3,
      w.b0 ^ AES_GFMul2(w.b1) ^ AES_GFMul3(w.b2) ^ w.b3,
      w.b0 ^ w.b1 ^ AES_GFMul2(w.b2) ^ AES_GFMul3(w.b3),
      AES_GFMul3(w.b0) ^ w.b1 ^ w.b2 ^ AES_GFMul2(w.b3));

  logic aes_word_t AES_InvMixWord(aes_word_t w) =
    AES_WithWord(w,
      AES_GFMul14(w.b0) ^ AES_GFMul11(w.b1) ^ AES_GFMul13(w.b2) ^ AES_GFMul9(w.b3),
      AES_GFMul9(w.b0)  ^ AES_GFMul14(w.b1) ^ AES_GFMul11(w.b2) ^ AES_GFMul13(w.b3),
      AES_GFMul13(w.b0) ^ AES_GFMul9(w.b1)  ^ AES_GFMul14(w.b2) ^ AES_GFMul11(w.b3),
      AES_GFMul11(w.b0) ^ AES_GFMul13(w.b1) ^ AES_GFMul9(w.b2)  ^ AES_GFMul14(w.b3));

  logic aes_block_t AES_MixColumns(aes_block_t s) =
    AES_WithBlock(s,
      AES_MixWord(s.c0),
      AES_MixWord(s.c1),
      AES_MixWord(s.c2),
      AES_MixWord(s.c3));

  logic aes_block_t AES_InvMixColumns(aes_block_t s) =
    AES_WithBlock(s,
      AES_InvMixWord(s.c0),
      AES_InvMixWord(s.c1),
      AES_InvMixWord(s.c2),
      AES_InvMixWord(s.c3));

  logic aes_block_t AES_AddRoundKey(aes_block_t s, aes_block_t k) =
    AES_WithBlock(s,
      AES_XorWord(s.c0, k.c0),
      AES_XorWord(s.c1, k.c1),
      AES_XorWord(s.c2, k.c2),
      AES_XorWord(s.c3, k.c3));

  logic aes_block_t AES_KeyStep(aes_block_t k, integer rcon) =
    \let sw = AES_SubWord(AES_RotWord(k.c3));
    \let t  = AES_WithWord(sw, sw.b0 ^ rcon, sw.b1, sw.b2, sw.b3);
    \let w0 = AES_XorWord(k.c0, t);
    \let w1 = AES_XorWord(k.c1, w0);
    \let w2 = AES_XorWord(k.c2, w1);
    \let w3 = AES_XorWord(k.c3, w2);
    AES_WithBlock(k, w0, w1, w2, w3);

  logic aes_block_t AES_Round(aes_block_t s, aes_block_t rk) =
    AES_AddRoundKey(AES_MixColumns(AES_ShiftRows(AES_SubBytes(s))), rk);

  logic aes_block_t AES_FinalRound(aes_block_t s, aes_block_t rk) =
    AES_AddRoundKey(AES_ShiftRows(AES_SubBytes(s)), rk);

  logic aes_block_t AES_InvRound(aes_block_t s, aes_block_t rk) =
    AES_InvMixColumns(AES_AddRoundKey(AES_InvSubBytes(AES_InvShiftRows(s)), rk));

  logic aes_block_t AES_InvFinalRound(aes_block_t s, aes_block_t rk) =
    AES_AddRoundKey(AES_InvSubBytes(AES_InvShiftRows(s)), rk);

  logic aes_block_t AES128_Encrypt(aes_block_t pt, aes_block_t key) =
    \let k0  = key;
    \let k1  = AES_KeyStep(k0, 0x01);
    \let k2  = AES_KeyStep(k1, 0x02);
    \let k3  = AES_KeyStep(k2, 0x04);
    \let k4  = AES_KeyStep(k3, 0x08);
    \let k5  = AES_KeyStep(k4, 0x10);
    \let k6  = AES_KeyStep(k5, 0x20);
    \let k7  = AES_KeyStep(k6, 0x40);
    \let k8  = AES_KeyStep(k7, 0x80);
    \let k9  = AES_KeyStep(k8, 0x1b);
    \let k10 = AES_KeyStep(k9, 0x36);
    \let s0  = AES_AddRoundKey(pt, k0);
    \let s1  = AES_Round(s0, k1);
    \let s2  = AES_Round(s1, k2);
    \let s3  = AES_Round(s2, k3);
    \let s4  = AES_Round(s3, k4);
    \let s5  = AES_Round(s4, k5);
    \let s6  = AES_Round(s5, k6);
    \let s7  = AES_Round(s6, k7);
    \let s8  = AES_Round(s7, k8);
    \let s9  = AES_Round(s8, k9);
    AES_FinalRound(s9, k10);

  logic aes_block_t AES128_Decrypt(aes_block_t ct, aes_block_t key) =
    \let k0  = key;
    \let k1  = AES_KeyStep(k0, 0x01);
    \let k2  = AES_KeyStep(k1, 0x02);
    \let k3  = AES_KeyStep(k2, 0x04);
    \let k4  = AES_KeyStep(k3, 0x08);
    \let k5  = AES_KeyStep(k4, 0x10);
    \let k6  = AES_KeyStep(k5, 0x20);
    \let k7  = AES_KeyStep(k6, 0x40);
    \let k8  = AES_KeyStep(k7, 0x80);
    \let k9  = AES_KeyStep(k8, 0x1b);
    \let k10 = AES_KeyStep(k9, 0x36);
    \let s0  = AES_AddRoundKey(ct, k10);
    \let s1  = AES_InvRound(s0, k9);
    \let s2  = AES_InvRound(s1, k8);
    \let s3  = AES_InvRound(s2, k7);
    \let s4  = AES_InvRound(s3, k6);
    \let s5  = AES_InvRound(s4, k5);
    \let s6  = AES_InvRound(s5, k4);
    \let s7  = AES_InvRound(s6, k3);
    \let s8  = AES_InvRound(s7, k2);
    \let s9  = AES_InvRound(s8, k1);
    AES_InvFinalRound(s9, k0);
*/

#endif
