/* Closed, zero-axiom ACSL specification and verified ISO C99 API for Layer 1:
 * FIPS 197 AES-256 block cipher (table-based reference + table-free branchless
 * constant-time algebraic implementation), byte conversion helpers, and
 * constant-time zeroization.
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero ACSL axioms, zero nested C comments inside ACSL.
 */
#ifndef AES256_BLOCK_SPEC_H
#define AES256_BLOCK_SPEC_H

#include "aes256_gcm_types.h"

/*@
  // FIPS 197 Figure 7 S-Box closed balanced binary decision tree (0 axioms)
  logic integer AES256_SBox(integer x) =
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

  // FIPS 197 Figure 14 InvSBox closed balanced binary decision tree (0 axioms)
  logic integer AES256_InvSBox(integer x) =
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

  // GF(2^8) multiplicative inverse x^254 mod (x^8 + x^4 + x^3 + x + 1) closed tree
  logic integer AES256_GFInv(integer x) =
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

  logic integer AES256_XTime(integer x) =
    (((x << 1) & 0xff) ^ (((x & 0x80) != 0) ? 0x1b : 0));

  logic integer AES256_GFMul2(integer x) = AES256_XTime(x);

  logic integer AES256_GFMul3(integer x) = AES256_XTime(x) ^ x;

  logic integer AES256_GFMul9(integer x) =
    AES256_XTime(AES256_XTime(AES256_XTime(x))) ^ x;

  logic integer AES256_GFMul11(integer x) =
    AES256_XTime(AES256_XTime(AES256_XTime(x))) ^ AES256_XTime(x) ^ x;

  logic integer AES256_GFMul13(integer x) =
    AES256_XTime(AES256_XTime(AES256_XTime(x))) ^ AES256_XTime(AES256_XTime(x)) ^ x;

  logic integer AES256_GFMul14(integer x) =
    AES256_XTime(AES256_XTime(AES256_XTime(x))) ^ AES256_XTime(AES256_XTime(x)) ^ AES256_XTime(x);

  // Linear single-use Horner GF(2^8) multiplication (collapses in 1 Qed Wp.unfold)
  logic integer AES256_GFMul(integer a, integer b) =
    \let m7 = (((b >> 7) & 1) != 0) ? a : 0;
    \let m6 = (((m7 << 1) & 0xff) ^ (((m7 & 0x80) != 0) ? 0x1b : 0)) ^ ((((b >> 6) & 1) != 0) ? a : 0);
    \let m5 = (((m6 << 1) & 0xff) ^ (((m6 & 0x80) != 0) ? 0x1b : 0)) ^ ((((b >> 5) & 1) != 0) ? a : 0);
    \let m4 = (((m5 << 1) & 0xff) ^ (((m5 & 0x80) != 0) ? 0x1b : 0)) ^ ((((b >> 4) & 1) != 0) ? a : 0);
    \let m3 = (((m4 << 1) & 0xff) ^ (((m4 & 0x80) != 0) ? 0x1b : 0)) ^ ((((b >> 3) & 1) != 0) ? a : 0);
    \let m2 = (((m3 << 1) & 0xff) ^ (((m3 & 0x80) != 0) ? 0x1b : 0)) ^ ((((b >> 2) & 1) != 0) ? a : 0);
    \let m1 = (((m2 << 1) & 0xff) ^ (((m2 & 0x80) != 0) ? 0x1b : 0)) ^ ((((b >> 1) & 1) != 0) ? a : 0);
    (((m1 << 1) & 0xff) ^ (((m1 & 0x80) != 0) ? 0x1b : 0)) ^ ((((b >> 0) & 1) != 0) ? a : 0);

  logic integer AES256_RotL8(integer y, integer k) =
    (((y << k) | (y >> (8 - k))) & 0xff);

  logic integer AES256_Affine(integer y) =
    y ^ AES256_RotL8(y, 1) ^ AES256_RotL8(y, 2) ^ AES256_RotL8(y, 3) ^ AES256_RotL8(y, 4) ^ 0x63;

  logic integer AES256_InvAffine(integer y) =
    AES256_RotL8(y, 1) ^ AES256_RotL8(y, 3) ^ AES256_RotL8(y, 6) ^ 0x05;

  logic aes256_word_t AES256_WithWord(aes256_word_t base, integer b0, integer b1, integer b2, integer b3) =
    { base \with .b0 = (uint8_t)b0, .b1 = (uint8_t)b1, .b2 = (uint8_t)b2, .b3 = (uint8_t)b3 };

  logic aes256_block_t AES256_WithBlock(aes256_block_t base, aes256_word_t c0, aes256_word_t c1, aes256_word_t c2, aes256_word_t c3) =
    { base \with .c0 = c0, .c1 = c1, .c2 = c2, .c3 = c3 };

  logic aes256_word_t AES256_XorWord(aes256_word_t a, aes256_word_t b) =
    AES256_WithWord(a, a.b0 ^ b.b0, a.b1 ^ b.b1, a.b2 ^ b.b2, a.b3 ^ b.b3);

  logic aes256_word_t AES256_RotWord(aes256_word_t w) =
    AES256_WithWord(w, w.b1, w.b2, w.b3, w.b0);

  logic aes256_word_t AES256_SubWord(aes256_word_t w) =
    AES256_WithWord(w, AES256_SBox(w.b0), AES256_SBox(w.b1), AES256_SBox(w.b2), AES256_SBox(w.b3));

  logic aes256_word_t AES256_InvSubWord(aes256_word_t w) =
    AES256_WithWord(w, AES256_InvSBox(w.b0), AES256_InvSBox(w.b1), AES256_InvSBox(w.b2), AES256_InvSBox(w.b3));

  logic aes256_block_t AES256_SubBytes(aes256_block_t s) =
    AES256_WithBlock(s,
      AES256_SubWord(s.c0),
      AES256_SubWord(s.c1),
      AES256_SubWord(s.c2),
      AES256_SubWord(s.c3));

  logic aes256_block_t AES256_InvSubBytes(aes256_block_t s) =
    AES256_WithBlock(s,
      AES256_InvSubWord(s.c0),
      AES256_InvSubWord(s.c1),
      AES256_InvSubWord(s.c2),
      AES256_InvSubWord(s.c3));

  logic aes256_block_t AES256_ShiftRows(aes256_block_t s) =
    AES256_WithBlock(s,
      AES256_WithWord(s.c0, s.c0.b0, s.c1.b1, s.c2.b2, s.c3.b3),
      AES256_WithWord(s.c1, s.c1.b0, s.c2.b1, s.c3.b2, s.c0.b3),
      AES256_WithWord(s.c2, s.c2.b0, s.c3.b1, s.c0.b2, s.c1.b3),
      AES256_WithWord(s.c3, s.c3.b0, s.c0.b1, s.c1.b2, s.c2.b3));

  logic aes256_block_t AES256_InvShiftRows(aes256_block_t s) =
    AES256_WithBlock(s,
      AES256_WithWord(s.c0, s.c0.b0, s.c3.b1, s.c2.b2, s.c1.b3),
      AES256_WithWord(s.c1, s.c1.b0, s.c0.b1, s.c3.b2, s.c2.b3),
      AES256_WithWord(s.c2, s.c2.b0, s.c1.b1, s.c0.b2, s.c3.b3),
      AES256_WithWord(s.c3, s.c3.b0, s.c2.b1, s.c1.b2, s.c0.b3));

  logic aes256_word_t AES256_MixWord(aes256_word_t w) =
    AES256_WithWord(w,
      AES256_GFMul2(w.b0) ^ AES256_GFMul3(w.b1) ^ w.b2 ^ w.b3,
      w.b0 ^ AES256_GFMul2(w.b1) ^ AES256_GFMul3(w.b2) ^ w.b3,
      w.b0 ^ w.b1 ^ AES256_GFMul2(w.b2) ^ AES256_GFMul3(w.b3),
      AES256_GFMul3(w.b0) ^ w.b1 ^ w.b2 ^ AES256_GFMul2(w.b3));

  logic aes256_word_t AES256_InvMixWord(aes256_word_t w) =
    AES256_WithWord(w,
      AES256_GFMul14(w.b0) ^ AES256_GFMul11(w.b1) ^ AES256_GFMul13(w.b2) ^ AES256_GFMul9(w.b3),
      AES256_GFMul9(w.b0)  ^ AES256_GFMul14(w.b1) ^ AES256_GFMul11(w.b2) ^ AES256_GFMul13(w.b3),
      AES256_GFMul13(w.b0) ^ AES256_GFMul9(w.b1)  ^ AES256_GFMul14(w.b2) ^ AES256_GFMul11(w.b3),
      AES256_GFMul11(w.b0) ^ AES256_GFMul13(w.b1) ^ AES256_GFMul9(w.b2)  ^ AES256_GFMul14(w.b3));

  logic aes256_block_t AES256_MixColumns(aes256_block_t s) =
    AES256_WithBlock(s,
      AES256_MixWord(s.c0),
      AES256_MixWord(s.c1),
      AES256_MixWord(s.c2),
      AES256_MixWord(s.c3));

  logic aes256_block_t AES256_InvMixColumns(aes256_block_t s) =
    AES256_WithBlock(s,
      AES256_InvMixWord(s.c0),
      AES256_InvMixWord(s.c1),
      AES256_InvMixWord(s.c2),
      AES256_InvMixWord(s.c3));

  logic aes256_block_t AES256_AddRoundKey(aes256_block_t s, aes256_block_t k) =
    AES256_WithBlock(s,
      AES256_XorWord(s.c0, k.c0),
      AES256_XorWord(s.c1, k.c1),
      AES256_XorWord(s.c2, k.c2),
      AES256_XorWord(s.c3, k.c3));

  // FIPS 197 Section 5.2 AES-256 key expansion (Nk = 8, Nr = 14, 60 words = 15 blocks):
  // Even round keys rk[2j] (word index i % 8 == 0): RotWord + SubWord + Rcon[j-1]
  logic aes256_block_t AES256_KeyStepEven(aes256_block_t prev_even, aes256_block_t prev_odd, integer rcon) =
    \let sw = AES256_SubWord(AES256_RotWord(prev_odd.c3));
    \let t  = AES256_WithWord(sw, sw.b0 ^ rcon, sw.b1, sw.b2, sw.b3);
    \let w0 = AES256_XorWord(prev_even.c0, t);
    \let w1 = AES256_XorWord(prev_even.c1, w0);
    \let w2 = AES256_XorWord(prev_even.c2, w1);
    \let w3 = AES256_XorWord(prev_even.c3, w2);
    AES256_WithBlock(prev_even, w0, w1, w2, w3);

  // Odd round keys rk[2j+1] (word index i % 8 == 4): extra AES-256 SubWord only
  logic aes256_block_t AES256_KeyStepOdd(aes256_block_t prev_odd, aes256_block_t cur_even) =
    \let t  = AES256_SubWord(cur_even.c3);
    \let w0 = AES256_XorWord(prev_odd.c0, t);
    \let w1 = AES256_XorWord(prev_odd.c1, w0);
    \let w2 = AES256_XorWord(prev_odd.c2, w1);
    \let w3 = AES256_XorWord(prev_odd.c3, w2);
    AES256_WithBlock(prev_odd, w0, w1, w2, w3);

  logic aes256_block_t AES256_KeyBlock0(aes256_block_t base, aes256_key_t key) =
    AES256_WithBlock(base, key.w0, key.w1, key.w2, key.w3);

  logic aes256_block_t AES256_KeyBlock1(aes256_block_t base, aes256_key_t key) =
    AES256_WithBlock(base, key.w4, key.w5, key.w6, key.w7);

  predicate AES256_KeyExpand{L}(aes256_key_t key, aes256_rk_t *sched) =
    sched->rk[0]  == AES256_KeyBlock0(sched->rk[0], key) &&
    sched->rk[1]  == AES256_KeyBlock1(sched->rk[0], key) &&
    sched->rk[2]  == AES256_KeyStepEven(sched->rk[0],  sched->rk[1],  0x01) &&
    sched->rk[3]  == AES256_KeyStepOdd (sched->rk[1],  sched->rk[2]) &&
    sched->rk[4]  == AES256_KeyStepEven(sched->rk[2],  sched->rk[3],  0x02) &&
    sched->rk[5]  == AES256_KeyStepOdd (sched->rk[3],  sched->rk[4]) &&
    sched->rk[6]  == AES256_KeyStepEven(sched->rk[4],  sched->rk[5],  0x04) &&
    sched->rk[7]  == AES256_KeyStepOdd (sched->rk[5],  sched->rk[6]) &&
    sched->rk[8]  == AES256_KeyStepEven(sched->rk[6],  sched->rk[7],  0x08) &&
    sched->rk[9]  == AES256_KeyStepOdd (sched->rk[7],  sched->rk[8]) &&
    sched->rk[10] == AES256_KeyStepEven(sched->rk[8],  sched->rk[9],  0x10) &&
    sched->rk[11] == AES256_KeyStepOdd (sched->rk[9],  sched->rk[10]) &&
    sched->rk[12] == AES256_KeyStepEven(sched->rk[10], sched->rk[11], 0x20) &&
    sched->rk[13] == AES256_KeyStepOdd (sched->rk[11], sched->rk[12]) &&
    sched->rk[14] == AES256_KeyStepEven(sched->rk[12], sched->rk[13], 0x40);

  logic aes256_block_t AES256_Round(aes256_block_t s, aes256_block_t rk) =
    AES256_AddRoundKey(AES256_MixColumns(AES256_ShiftRows(AES256_SubBytes(s))), rk);

  logic aes256_block_t AES256_FinalRound(aes256_block_t s, aes256_block_t rk) =
    AES256_AddRoundKey(AES256_ShiftRows(AES256_SubBytes(s)), rk);

  logic aes256_block_t AES256_InvRound(aes256_block_t s, aes256_block_t rk) =
    AES256_InvMixColumns(AES256_AddRoundKey(AES256_InvSubBytes(AES256_InvShiftRows(s)), rk));

  logic aes256_block_t AES256_InvFinalRound(aes256_block_t s, aes256_block_t rk) =
    AES256_AddRoundKey(AES256_InvSubBytes(AES256_InvShiftRows(s)), rk);

  logic aes256_block_t AES256_EncryptRK15(
      aes256_block_t pt,
      aes256_block_t r0,  aes256_block_t r1,  aes256_block_t r2,
      aes256_block_t r3,  aes256_block_t r4,  aes256_block_t r5,
      aes256_block_t r6,  aes256_block_t r7,  aes256_block_t r8,
      aes256_block_t r9,  aes256_block_t r10, aes256_block_t r11,
      aes256_block_t r12, aes256_block_t r13, aes256_block_t r14) =
    \let s0  = AES256_AddRoundKey(pt, r0);
    \let s1  = AES256_Round(s0,  r1);
    \let s2  = AES256_Round(s1,  r2);
    \let s3  = AES256_Round(s2,  r3);
    \let s4  = AES256_Round(s3,  r4);
    \let s5  = AES256_Round(s4,  r5);
    \let s6  = AES256_Round(s5,  r6);
    \let s7  = AES256_Round(s6,  r7);
    \let s8  = AES256_Round(s7,  r8);
    \let s9  = AES256_Round(s8,  r9);
    \let s10 = AES256_Round(s9,  r10);
    \let s11 = AES256_Round(s10, r11);
    \let s12 = AES256_Round(s11, r12);
    \let s13 = AES256_Round(s12, r13);
    AES256_FinalRound(s13, r14);

  logic aes256_block_t AES256_EncryptRK{L}(aes256_block_t pt, aes256_rk_t *sched) =
    AES256_EncryptRK15(pt,
      sched->rk[0],  sched->rk[1],  sched->rk[2],  sched->rk[3],  sched->rk[4],
      sched->rk[5],  sched->rk[6],  sched->rk[7],  sched->rk[8],  sched->rk[9],
      sched->rk[10], sched->rk[11], sched->rk[12], sched->rk[13], sched->rk[14]);

  logic aes256_block_t AES256_DecryptRK{L}(aes256_block_t ct, aes256_rk_t *sched) =
    \let s0  = AES256_AddRoundKey(ct, sched->rk[14]);
    \let s1  = AES256_InvRound(s0,  sched->rk[13]);
    \let s2  = AES256_InvRound(s1,  sched->rk[12]);
    \let s3  = AES256_InvRound(s2,  sched->rk[11]);
    \let s4  = AES256_InvRound(s3,  sched->rk[10]);
    \let s5  = AES256_InvRound(s4,  sched->rk[9]);
    \let s6  = AES256_InvRound(s5,  sched->rk[8]);
    \let s7  = AES256_InvRound(s6,  sched->rk[7]);
    \let s8  = AES256_InvRound(s7,  sched->rk[6]);
    \let s9  = AES256_InvRound(s8,  sched->rk[5]);
    \let s10 = AES256_InvRound(s9,  sched->rk[4]);
    \let s11 = AES256_InvRound(s10, sched->rk[3]);
    \let s12 = AES256_InvRound(s11, sched->rk[2]);
    \let s13 = AES256_InvRound(s12, sched->rk[1]);
    AES256_InvFinalRound(s13, sched->rk[0]);

  logic aes256_block_t AES256_Encrypt(aes256_block_t pt, aes256_key_t key) =
    \let k0  = AES256_KeyBlock0(pt, key);
    \let k1  = AES256_KeyBlock1(pt, key);
    \let k2  = AES256_KeyStepEven(k0,  k1,  0x01);
    \let k3  = AES256_KeyStepOdd (k1,  k2);
    \let k4  = AES256_KeyStepEven(k2,  k3,  0x02);
    \let k5  = AES256_KeyStepOdd (k3,  k4);
    \let k6  = AES256_KeyStepEven(k4,  k5,  0x04);
    \let k7  = AES256_KeyStepOdd (k5,  k6);
    \let k8  = AES256_KeyStepEven(k6,  k7,  0x08);
    \let k9  = AES256_KeyStepOdd (k7,  k8);
    \let k10 = AES256_KeyStepEven(k8,  k9,  0x10);
    \let k11 = AES256_KeyStepOdd (k9,  k10);
    \let k12 = AES256_KeyStepEven(k10, k11, 0x20);
    \let k13 = AES256_KeyStepOdd (k11, k12);
    \let k14 = AES256_KeyStepEven(k12, k13, 0x40);
    \let s0  = AES256_AddRoundKey(pt, k0);
    \let s1  = AES256_Round(s0,  k1);
    \let s2  = AES256_Round(s1,  k2);
    \let s3  = AES256_Round(s2,  k3);
    \let s4  = AES256_Round(s3,  k4);
    \let s5  = AES256_Round(s4,  k5);
    \let s6  = AES256_Round(s5,  k6);
    \let s7  = AES256_Round(s6,  k7);
    \let s8  = AES256_Round(s7,  k8);
    \let s9  = AES256_Round(s8,  k9);
    \let s10 = AES256_Round(s9,  k10);
    \let s11 = AES256_Round(s10, k11);
    \let s12 = AES256_Round(s11, k12);
    \let s13 = AES256_Round(s12, k13);
    AES256_FinalRound(s13, k14);

  logic aes256_block_t AES256_Decrypt(aes256_block_t ct, aes256_key_t key) =
    \let k0  = AES256_KeyBlock0(ct, key);
    \let k1  = AES256_KeyBlock1(ct, key);
    \let k2  = AES256_KeyStepEven(k0,  k1,  0x01);
    \let k3  = AES256_KeyStepOdd (k1,  k2);
    \let k4  = AES256_KeyStepEven(k2,  k3,  0x02);
    \let k5  = AES256_KeyStepOdd (k3,  k4);
    \let k6  = AES256_KeyStepEven(k4,  k5,  0x04);
    \let k7  = AES256_KeyStepOdd (k5,  k6);
    \let k8  = AES256_KeyStepEven(k6,  k7,  0x08);
    \let k9  = AES256_KeyStepOdd (k7,  k8);
    \let k10 = AES256_KeyStepEven(k8,  k9,  0x10);
    \let k11 = AES256_KeyStepOdd (k9,  k10);
    \let k12 = AES256_KeyStepEven(k10, k11, 0x20);
    \let k13 = AES256_KeyStepOdd (k11, k12);
    \let k14 = AES256_KeyStepEven(k12, k13, 0x40);
    \let s0  = AES256_AddRoundKey(ct, k14);
    \let s1  = AES256_InvRound(s0,  k13);
    \let s2  = AES256_InvRound(s1,  k12);
    \let s3  = AES256_InvRound(s2,  k11);
    \let s4  = AES256_InvRound(s3,  k10);
    \let s5  = AES256_InvRound(s4,  k9);
    \let s6  = AES256_InvRound(s5,  k8);
    \let s7  = AES256_InvRound(s6,  k7);
    \let s8  = AES256_InvRound(s7,  k6);
    \let s9  = AES256_InvRound(s8,  k5);
    \let s10 = AES256_InvRound(s9,  k4);
    \let s11 = AES256_InvRound(s10, k3);
    \let s12 = AES256_InvRound(s11, k2);
    \let s13 = AES256_InvRound(s12, k1);
    AES256_InvFinalRound(s13, k0);

  predicate AES256_BlockIsZero(aes256_block_t b) =
    b.c0.b0 == 0 && b.c0.b1 == 0 && b.c0.b2 == 0 && b.c0.b3 == 0 &&
    b.c1.b0 == 0 && b.c1.b1 == 0 && b.c1.b2 == 0 && b.c1.b3 == 0 &&
    b.c2.b0 == 0 && b.c2.b1 == 0 && b.c2.b2 == 0 && b.c2.b3 == 0 &&
    b.c3.b0 == 0 && b.c3.b1 == 0 && b.c3.b2 == 0 && b.c3.b3 == 0;

  logic uint8_t AES256_BlockByte(aes256_block_t b, integer idx) =
    (idx == 0)  ? b.c0.b0 :
    (idx == 1)  ? b.c0.b1 :
    (idx == 2)  ? b.c0.b2 :
    (idx == 3)  ? b.c0.b3 :
    (idx == 4)  ? b.c1.b0 :
    (idx == 5)  ? b.c1.b1 :
    (idx == 6)  ? b.c1.b2 :
    (idx == 7)  ? b.c1.b3 :
    (idx == 8)  ? b.c2.b0 :
    (idx == 9)  ? b.c2.b1 :
    (idx == 10) ? b.c2.b2 :
    (idx == 11) ? b.c2.b3 :
    (idx == 12) ? b.c3.b0 :
    (idx == 13) ? b.c3.b1 :
    (idx == 14) ? b.c3.b2 :
    (idx == 15) ? b.c3.b3 :
                  (uint8_t)0;

  predicate AES256_BlockEqBytes{L}(aes256_block_t b, uint8_t *p) =
    p[0]  == b.c0.b0 && p[1]  == b.c0.b1 && p[2]  == b.c0.b2 && p[3]  == b.c0.b3 &&
    p[4]  == b.c1.b0 && p[5]  == b.c1.b1 && p[6]  == b.c1.b2 && p[7]  == b.c1.b3 &&
    p[8]  == b.c2.b0 && p[9]  == b.c2.b1 && p[10] == b.c2.b2 && p[11] == b.c2.b3 &&
    p[12] == b.c3.b0 && p[13] == b.c3.b1 && p[14] == b.c3.b2 && p[15] == b.c3.b3;
*/

/*@ ghost
  static const aes256_word_t  AES256_SPEC_WORD  = { 0U, 0U, 0U, 0U };
  static const aes256_block_t AES256_SPEC_BLOCK = {
    { 0U, 0U, 0U, 0U }, { 0U, 0U, 0U, 0U },
    { 0U, 0U, 0U, 0U }, { 0U, 0U, 0U, 0U }
  };
  static const aes256_key_t   AES256_SPEC_KEY   = {
    { 0U, 0U, 0U, 0U }, { 0U, 0U, 0U, 0U },
    { 0U, 0U, 0U, 0U }, { 0U, 0U, 0U, 0U },
    { 0U, 0U, 0U, 0U }, { 0U, 0U, 0U, 0U },
    { 0U, 0U, 0U, 0U }, { 0U, 0U, 0U, 0U }
  };
*/

/*@
  logic aes256_block_t AES256_BlockFromBytes{L}(uint8_t *p) =
    { AES256_SPEC_BLOCK \with
      .c0 = { AES256_SPEC_WORD \with .b0 = p[0],  .b1 = p[1],  .b2 = p[2],  .b3 = p[3]  },
      .c1 = { AES256_SPEC_WORD \with .b0 = p[4],  .b1 = p[5],  .b2 = p[6],  .b3 = p[7]  },
      .c2 = { AES256_SPEC_WORD \with .b0 = p[8],  .b1 = p[9],  .b2 = p[10], .b3 = p[11] },
      .c3 = { AES256_SPEC_WORD \with .b0 = p[12], .b1 = p[13], .b2 = p[14], .b3 = p[15] } };

  logic aes256_block_t AES256_ZeroBlock =
    { AES256_SPEC_BLOCK \with
      .c0 = { AES256_SPEC_WORD \with .b0 = (uint8_t)0, .b1 = (uint8_t)0, .b2 = (uint8_t)0, .b3 = (uint8_t)0 },
      .c1 = { AES256_SPEC_WORD \with .b0 = (uint8_t)0, .b1 = (uint8_t)0, .b2 = (uint8_t)0, .b3 = (uint8_t)0 },
      .c2 = { AES256_SPEC_WORD \with .b0 = (uint8_t)0, .b1 = (uint8_t)0, .b2 = (uint8_t)0, .b3 = (uint8_t)0 },
      .c3 = { AES256_SPEC_WORD \with .b0 = (uint8_t)0, .b1 = (uint8_t)0, .b2 = (uint8_t)0, .b3 = (uint8_t)0 } };

  logic aes256_block_t AES256_XorBlock(aes256_block_t a, aes256_block_t b) =
    AES256_AddRoundKey(a, b);

  logic aes256_key_t AES256_KeyFromBytes{L}(uint8_t *p) =
    { AES256_SPEC_KEY \with
      .w0 = { AES256_SPEC_WORD \with .b0 = p[0],  .b1 = p[1],  .b2 = p[2],  .b3 = p[3]  },
      .w1 = { AES256_SPEC_WORD \with .b0 = p[4],  .b1 = p[5],  .b2 = p[6],  .b3 = p[7]  },
      .w2 = { AES256_SPEC_WORD \with .b0 = p[8],  .b1 = p[9],  .b2 = p[10], .b3 = p[11] },
      .w3 = { AES256_SPEC_WORD \with .b0 = p[12], .b1 = p[13], .b2 = p[14], .b3 = p[15] },
      .w4 = { AES256_SPEC_WORD \with .b0 = p[16], .b1 = p[17], .b2 = p[18], .b3 = p[19] },
      .w5 = { AES256_SPEC_WORD \with .b0 = p[20], .b1 = p[21], .b2 = p[22], .b3 = p[23] },
      .w6 = { AES256_SPEC_WORD \with .b0 = p[24], .b1 = p[25], .b2 = p[26], .b3 = p[27] },
      .w7 = { AES256_SPEC_WORD \with .b0 = p[28], .b1 = p[29], .b2 = p[30], .b3 = p[31] } };
*/

/* ============================================================================
 * Public Verified C99 API Contracts
 * ============================================================================ */

/*@
  requires \valid_read(in + (0 .. AES256_BLOCK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result.c0.b0 == in[0]  && \result.c0.b1 == in[1]  && \result.c0.b2 == in[2]  && \result.c0.b3 == in[3];
  ensures \result.c1.b0 == in[4]  && \result.c1.b1 == in[5]  && \result.c1.b2 == in[6]  && \result.c1.b3 == in[7];
  ensures \result.c2.b0 == in[8]  && \result.c2.b1 == in[9]  && \result.c2.b2 == in[10] && \result.c2.b3 == in[11];
  ensures \result.c3.b0 == in[12] && \result.c3.b1 == in[13] && \result.c3.b2 == in[14] && \result.c3.b3 == in[15];
  ensures \result == AES256_BlockFromBytes(in);
*/
aes256_block_t aes256_block_from_bytes(const uint8_t in[16]);

/*@
  requires \valid(out + (0 .. AES256_BLOCK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. AES256_BLOCK_BYTES - 1];
  ensures out[0]  == blk.c0.b0 && out[1]  == blk.c0.b1 && out[2]  == blk.c0.b2 && out[3]  == blk.c0.b3;
  ensures out[4]  == blk.c1.b0 && out[5]  == blk.c1.b1 && out[6]  == blk.c1.b2 && out[7]  == blk.c1.b3;
  ensures out[8]  == blk.c2.b0 && out[9]  == blk.c2.b1 && out[10] == blk.c2.b2 && out[11] == blk.c2.b3;
  ensures out[12] == blk.c3.b0 && out[13] == blk.c3.b1 && out[14] == blk.c3.b2 && out[15] == blk.c3.b3;
  ensures \forall integer i; 0 <= i < 16 ==> out[i] == AES256_BlockByte(blk, i);
*/
void aes256_block_to_bytes(aes256_block_t blk, uint8_t out[16]);

/*@
  requires \valid_read(in + (0 .. AES256_KEY_BYTES - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result.w0.b0 == in[0]  && \result.w0.b1 == in[1]  && \result.w0.b2 == in[2]  && \result.w0.b3 == in[3];
  ensures \result.w1.b0 == in[4]  && \result.w1.b1 == in[5]  && \result.w1.b2 == in[6]  && \result.w1.b3 == in[7];
  ensures \result.w2.b0 == in[8]  && \result.w2.b1 == in[9]  && \result.w2.b2 == in[10] && \result.w2.b3 == in[11];
  ensures \result.w3.b0 == in[12] && \result.w3.b1 == in[13] && \result.w3.b2 == in[14] && \result.w3.b3 == in[15];
  ensures \result.w4.b0 == in[16] && \result.w4.b1 == in[17] && \result.w4.b2 == in[18] && \result.w4.b3 == in[19];
  ensures \result.w5.b0 == in[20] && \result.w5.b1 == in[21] && \result.w5.b2 == in[22] && \result.w5.b3 == in[23];
  ensures \result.w6.b0 == in[24] && \result.w6.b1 == in[25] && \result.w6.b2 == in[26] && \result.w6.b3 == in[27];
  ensures \result.w7.b0 == in[28] && \result.w7.b1 == in[29] && \result.w7.b2 == in[30] && \result.w7.b3 == in[31];
  ensures \result == AES256_KeyFromBytes(in);
*/
aes256_key_t aes256_key_from_bytes(const uint8_t in[32]);

/*@
  requires len > 0 ==> \valid(buf + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns buf[0 .. (len > 0 ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==> buf[i] == 0;
*/
void aes256_secure_zero(uint8_t *buf, size_t len);

/*@
  requires \valid(rk);
  terminates \true;
  exits \false;
  assigns *rk;
  ensures \forall integer r; 0 <= r <= AES256_ROUNDS ==> AES256_BlockIsZero(rk->rk[r]);
*/
void aes256_rk_zero(aes256_rk_t *rk);

/* Reference table-based AES-256 key expansion & block cipher (NOT constant-time:
 * uses secret-indexed lookup tables; exposed solely for KAT cross-checking). */

/*@
  requires \valid(out);
  terminates \true;
  exits \false;
  assigns *out;
  ensures AES256_KeyExpand(key, out);
*/
void aes256_key_expand_ref_unsafe(aes256_key_t key, aes256_rk_t *out);

/*@
  requires \valid_read(rk);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_EncryptRK(plaintext, rk);
*/
aes256_block_t aes256_encrypt_block_ref_unsafe(const aes256_rk_t *rk, aes256_block_t plaintext);

/*@
  requires \valid_read(rk);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_DecryptRK(ciphertext, rk);
*/
aes256_block_t aes256_decrypt_block_ref_unsafe(const aes256_rk_t *rk, aes256_block_t ciphertext);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_Encrypt(plaintext, key);
*/
aes256_block_t aes256_encrypt_oneshot_ref_unsafe(aes256_block_t plaintext, aes256_key_t key);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_Decrypt(ciphertext, key);
*/
aes256_block_t aes256_decrypt_oneshot_ref_unsafe(aes256_block_t ciphertext, aes256_key_t key);

/* Table-free, branchless, constant-time algebraic GF(2^8), S-Box & AES-256 */

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_GFMul(a, b);
*/
uint8_t aes256_gf_mul_ct(uint8_t a, uint8_t b);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_GFInv(x);
*/
uint8_t aes256_gf_inv_ct(uint8_t x);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_SBox(x);
*/
uint8_t aes256_sbox_ct(uint8_t x);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_InvSBox(x);
*/
uint8_t aes256_inv_sbox_ct(uint8_t x);

/*@
  requires \valid(out);
  terminates \true;
  exits \false;
  assigns *out;
  ensures AES256_KeyExpand(key, out);
*/
void aes256_key_expand_ct(aes256_key_t key, aes256_rk_t *out);

/*@
  requires \valid_read(rk);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_EncryptRK(plaintext, rk);
*/
aes256_block_t aes256_encrypt_block_ct(const aes256_rk_t *rk, aes256_block_t plaintext);

/*@
  requires \valid_read(rk);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_DecryptRK(ciphertext, rk);
*/
aes256_block_t aes256_decrypt_block_ct(const aes256_rk_t *rk, aes256_block_t ciphertext);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_Encrypt(plaintext, key);
*/
aes256_block_t aes256_encrypt_oneshot_ct(aes256_block_t plaintext, aes256_key_t key);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_Decrypt(ciphertext, key);
*/
aes256_block_t aes256_decrypt_oneshot_ct(aes256_block_t ciphertext, aes256_key_t key);

#endif /* AES256_BLOCK_SPEC_H */
