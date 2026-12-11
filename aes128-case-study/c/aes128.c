#include "aes128.h"
#include "aes128_spec.h"

static const uint8_t AES_SBOX[256] = {
  0x63U, 0x7cU, 0x77U, 0x7bU, 0xf2U, 0x6bU, 0x6fU, 0xc5U, 0x30U, 0x01U, 0x67U, 0x2bU, 0xfeU, 0xd7U, 0xabU, 0x76U,
  0xcaU, 0x82U, 0xc9U, 0x7dU, 0xfaU, 0x59U, 0x47U, 0xf0U, 0xadU, 0xd4U, 0xa2U, 0xafU, 0x9cU, 0xa4U, 0x72U, 0xc0U,
  0xb7U, 0xfdU, 0x93U, 0x26U, 0x36U, 0x3fU, 0xf7U, 0xccU, 0x34U, 0xa5U, 0xe5U, 0xf1U, 0x71U, 0xd8U, 0x31U, 0x15U,
  0x04U, 0xc7U, 0x23U, 0xc3U, 0x18U, 0x96U, 0x05U, 0x9aU, 0x07U, 0x12U, 0x80U, 0xe2U, 0xebU, 0x27U, 0xb2U, 0x75U,
  0x09U, 0x83U, 0x2cU, 0x1aU, 0x1bU, 0x6eU, 0x5aU, 0xa0U, 0x52U, 0x3bU, 0xd6U, 0xb3U, 0x29U, 0xe3U, 0x2fU, 0x84U,
  0x53U, 0xd1U, 0x00U, 0xedU, 0x20U, 0xfcU, 0xb1U, 0x5bU, 0x6aU, 0xcbU, 0xbeU, 0x39U, 0x4aU, 0x4cU, 0x58U, 0xcfU,
  0xd0U, 0xefU, 0xaaU, 0xfbU, 0x43U, 0x4dU, 0x33U, 0x85U, 0x45U, 0xf9U, 0x02U, 0x7fU, 0x50U, 0x3cU, 0x9fU, 0xa8U,
  0x51U, 0xa3U, 0x40U, 0x8fU, 0x92U, 0x9dU, 0x38U, 0xf5U, 0xbcU, 0xb6U, 0xdaU, 0x21U, 0x10U, 0xffU, 0xf3U, 0xd2U,
  0xcdU, 0x0cU, 0x13U, 0xecU, 0x5fU, 0x97U, 0x44U, 0x17U, 0xc4U, 0xa7U, 0x7eU, 0x3dU, 0x64U, 0x5dU, 0x19U, 0x73U,
  0x60U, 0x81U, 0x4fU, 0xdcU, 0x22U, 0x2aU, 0x90U, 0x88U, 0x46U, 0xeeU, 0xb8U, 0x14U, 0xdeU, 0x5eU, 0x0bU, 0xdbU,
  0xe0U, 0x32U, 0x3aU, 0x0aU, 0x49U, 0x06U, 0x24U, 0x5cU, 0xc2U, 0xd3U, 0xacU, 0x62U, 0x91U, 0x95U, 0xe4U, 0x79U,
  0xe7U, 0xc8U, 0x37U, 0x6dU, 0x8dU, 0xd5U, 0x4eU, 0xa9U, 0x6cU, 0x56U, 0xf4U, 0xeaU, 0x65U, 0x7aU, 0xaeU, 0x08U,
  0xbaU, 0x78U, 0x25U, 0x2eU, 0x1cU, 0xa6U, 0xb4U, 0xc6U, 0xe8U, 0xddU, 0x74U, 0x1fU, 0x4bU, 0xbdU, 0x8bU, 0x8aU,
  0x70U, 0x3eU, 0xb5U, 0x66U, 0x48U, 0x03U, 0xf6U, 0x0eU, 0x61U, 0x35U, 0x57U, 0xb9U, 0x86U, 0xc1U, 0x1dU, 0x9eU,
  0xe1U, 0xf8U, 0x98U, 0x11U, 0x69U, 0xd9U, 0x8eU, 0x94U, 0x9bU, 0x1eU, 0x87U, 0xe9U, 0xceU, 0x55U, 0x28U, 0xdfU,
  0x8cU, 0xa1U, 0x89U, 0x0dU, 0xbfU, 0xe6U, 0x42U, 0x68U, 0x41U, 0x99U, 0x2dU, 0x0fU, 0xb0U, 0x54U, 0xbbU, 0x16U
};

static const uint8_t AES_INV_SBOX[256] = {
  0x52U, 0x09U, 0x6aU, 0xd5U, 0x30U, 0x36U, 0xa5U, 0x38U, 0xbfU, 0x40U, 0xa3U, 0x9eU, 0x81U, 0xf3U, 0xd7U, 0xfbU,
  0x7cU, 0xe3U, 0x39U, 0x82U, 0x9bU, 0x2fU, 0xffU, 0x87U, 0x34U, 0x8eU, 0x43U, 0x44U, 0xc4U, 0xdeU, 0xe9U, 0xcbU,
  0x54U, 0x7bU, 0x94U, 0x32U, 0xa6U, 0xc2U, 0x23U, 0x3dU, 0xeeU, 0x4cU, 0x95U, 0x0bU, 0x42U, 0xfaU, 0xc3U, 0x4eU,
  0x08U, 0x2eU, 0xa1U, 0x66U, 0x28U, 0xd9U, 0x24U, 0xb2U, 0x76U, 0x5bU, 0xa2U, 0x49U, 0x6dU, 0x8bU, 0xd1U, 0x25U,
  0x72U, 0xf8U, 0xf6U, 0x64U, 0x86U, 0x68U, 0x98U, 0x16U, 0xd4U, 0xa4U, 0x5cU, 0xccU, 0x5dU, 0x65U, 0xb6U, 0x92U,
  0x6cU, 0x70U, 0x48U, 0x50U, 0xfdU, 0xedU, 0xb9U, 0xdaU, 0x5eU, 0x15U, 0x46U, 0x57U, 0xa7U, 0x8dU, 0x9dU, 0x84U,
  0x90U, 0xd8U, 0xabU, 0x00U, 0x8cU, 0xbcU, 0xd3U, 0x0aU, 0xf7U, 0xe4U, 0x58U, 0x05U, 0xb8U, 0xb3U, 0x45U, 0x06U,
  0xd0U, 0x2cU, 0x1eU, 0x8fU, 0xcaU, 0x3fU, 0x0fU, 0x02U, 0xc1U, 0xafU, 0xbdU, 0x03U, 0x01U, 0x13U, 0x8aU, 0x6bU,
  0x3aU, 0x91U, 0x11U, 0x41U, 0x4fU, 0x67U, 0xdcU, 0xeaU, 0x97U, 0xf2U, 0xcfU, 0xceU, 0xf0U, 0xb4U, 0xe6U, 0x73U,
  0x96U, 0xacU, 0x74U, 0x22U, 0xe7U, 0xadU, 0x35U, 0x85U, 0xe2U, 0xf9U, 0x37U, 0xe8U, 0x1cU, 0x75U, 0xdfU, 0x6eU,
  0x47U, 0xf1U, 0x1aU, 0x71U, 0x1dU, 0x29U, 0xc5U, 0x89U, 0x6fU, 0xb7U, 0x62U, 0x0eU, 0xaaU, 0x18U, 0xbeU, 0x1bU,
  0xfcU, 0x56U, 0x3eU, 0x4bU, 0xc6U, 0xd2U, 0x79U, 0x20U, 0x9aU, 0xdbU, 0xc0U, 0xfeU, 0x78U, 0xcdU, 0x5aU, 0xf4U,
  0x1fU, 0xddU, 0xa8U, 0x33U, 0x88U, 0x07U, 0xc7U, 0x31U, 0xb1U, 0x12U, 0x10U, 0x59U, 0x27U, 0x80U, 0xecU, 0x5fU,
  0x60U, 0x51U, 0x7fU, 0xa9U, 0x19U, 0xb5U, 0x4aU, 0x0dU, 0x2dU, 0xe5U, 0x7aU, 0x9fU, 0x93U, 0xc9U, 0x9cU, 0xefU,
  0xa0U, 0xe0U, 0x3bU, 0x4dU, 0xaeU, 0x2aU, 0xf5U, 0xb0U, 0xc8U, 0xebU, 0xbbU, 0x3cU, 0x83U, 0x53U, 0x99U, 0x61U,
  0x17U, 0x2bU, 0x04U, 0x7eU, 0xbaU, 0x77U, 0xd6U, 0x26U, 0xe1U, 0x69U, 0x14U, 0x63U, 0x55U, 0x21U, 0x0cU, 0x7dU
};

/* ============================================================================
 * Encryption building blocks (13 modular functions)
 * ============================================================================ */

/*@ assigns \nothing;
    ensures \result == AES_SBox(x);
*/
static uint8_t aes_sbox(uint8_t x) {
  return AES_SBOX[x];
}

/*@ assigns \nothing;
    ensures \result == AES_XTime(x);
*/
static uint8_t aes_xtime(uint8_t x) {
  uint8_t shifted = (uint8_t)(((uint32_t)x << 1U) & 0xFFU);
  uint8_t red = ((x & 0x80U) != 0U) ? (uint8_t)0x1BU : (uint8_t)0x00U;
  return (uint8_t)(shifted ^ red);
}

/*@ assigns \nothing;
    ensures \result == AES_RotWord(w);
*/
static aes_word_t aes_rot_word(aes_word_t w) {
  aes_word_t out;
  out.b0 = w.b1;
  out.b1 = w.b2;
  out.b2 = w.b3;
  out.b3 = w.b0;
  return out;
}

/*@ assigns \nothing;
    ensures \result == AES_SubWord(w);
*/
static aes_word_t aes_sub_word(aes_word_t w) {
  aes_word_t out;
  out.b0 = aes_sbox(w.b0);
  out.b1 = aes_sbox(w.b1);
  out.b2 = aes_sbox(w.b2);
  out.b3 = aes_sbox(w.b3);
  return out;
}

/*@ assigns \nothing;
    ensures \result == AES_SubBytes(s);
*/
static aes_block_t aes_sub_bytes(aes_block_t s) {
  aes_block_t out;
  out.c0 = aes_sub_word(s.c0);
  out.c1 = aes_sub_word(s.c1);
  out.c2 = aes_sub_word(s.c2);
  out.c3 = aes_sub_word(s.c3);
  return out;
}

/*@ assigns \nothing;
    ensures \result == AES_ShiftRows(s);
*/
static aes_block_t aes_shift_rows(aes_block_t s) {
  aes_block_t out;
  out.c0.b0 = s.c0.b0;
  out.c0.b1 = s.c1.b1;
  out.c0.b2 = s.c2.b2;
  out.c0.b3 = s.c3.b3;
  out.c1.b0 = s.c1.b0;
  out.c1.b1 = s.c2.b1;
  out.c1.b2 = s.c3.b2;
  out.c1.b3 = s.c0.b3;
  out.c2.b0 = s.c2.b0;
  out.c2.b1 = s.c3.b1;
  out.c2.b2 = s.c0.b2;
  out.c2.b3 = s.c1.b3;
  out.c3.b0 = s.c3.b0;
  out.c3.b1 = s.c0.b1;
  out.c3.b2 = s.c1.b2;
  out.c3.b3 = s.c2.b3;
  return out;
}

/*@ assigns \nothing;
    ensures \result == AES_MixWord(w);
*/
static aes_word_t aes_mix_word(aes_word_t w) {
  uint8_t x0 = aes_xtime(w.b0);
  uint8_t x1 = aes_xtime(w.b1);
  uint8_t x2 = aes_xtime(w.b2);
  uint8_t x3 = aes_xtime(w.b3);
  aes_word_t out;
  out.b0 = (uint8_t)(x0 ^ (uint8_t)(x1 ^ w.b1) ^ w.b2 ^ w.b3);
  out.b1 = (uint8_t)(w.b0 ^ x1 ^ (uint8_t)(x2 ^ w.b2) ^ w.b3);
  out.b2 = (uint8_t)(w.b0 ^ w.b1 ^ x2 ^ (uint8_t)(x3 ^ w.b3));
  out.b3 = (uint8_t)((uint8_t)(x0 ^ w.b0) ^ w.b1 ^ w.b2 ^ x3);
  return out;
}

/*@ assigns \nothing;
    ensures \result == AES_MixColumns(s);
*/
static aes_block_t aes_mix_columns(aes_block_t s) {
  aes_block_t out;
  out.c0 = aes_mix_word(s.c0);
  out.c1 = aes_mix_word(s.c1);
  out.c2 = aes_mix_word(s.c2);
  out.c3 = aes_mix_word(s.c3);
  return out;
}

/*@ assigns \nothing;
    ensures \result == AES_AddRoundKey(s, k);
*/
static aes_block_t aes_add_round_key(aes_block_t s, aes_block_t k) {
  aes_block_t out;
  out.c0.b0 = (uint8_t)(s.c0.b0 ^ k.c0.b0);
  out.c0.b1 = (uint8_t)(s.c0.b1 ^ k.c0.b1);
  out.c0.b2 = (uint8_t)(s.c0.b2 ^ k.c0.b2);
  out.c0.b3 = (uint8_t)(s.c0.b3 ^ k.c0.b3);
  out.c1.b0 = (uint8_t)(s.c1.b0 ^ k.c1.b0);
  out.c1.b1 = (uint8_t)(s.c1.b1 ^ k.c1.b1);
  out.c1.b2 = (uint8_t)(s.c1.b2 ^ k.c1.b2);
  out.c1.b3 = (uint8_t)(s.c1.b3 ^ k.c1.b3);
  out.c2.b0 = (uint8_t)(s.c2.b0 ^ k.c2.b0);
  out.c2.b1 = (uint8_t)(s.c2.b1 ^ k.c2.b1);
  out.c2.b2 = (uint8_t)(s.c2.b2 ^ k.c2.b2);
  out.c2.b3 = (uint8_t)(s.c2.b3 ^ k.c2.b3);
  out.c3.b0 = (uint8_t)(s.c3.b0 ^ k.c3.b0);
  out.c3.b1 = (uint8_t)(s.c3.b1 ^ k.c3.b1);
  out.c3.b2 = (uint8_t)(s.c3.b2 ^ k.c3.b2);
  out.c3.b3 = (uint8_t)(s.c3.b3 ^ k.c3.b3);
  return out;
}

/*@ assigns \nothing;
    ensures \result == AES_KeyStep(k, rcon);
*/
static aes_block_t aes_key_step(aes_block_t k, uint8_t rcon) {
  aes_word_t sw = aes_sub_word(aes_rot_word(k.c3));
  aes_word_t t;
  aes_block_t out;
  t.b0 = (uint8_t)(sw.b0 ^ rcon);
  t.b1 = sw.b1;
  t.b2 = sw.b2;
  t.b3 = sw.b3;
  out.c0.b0 = (uint8_t)(k.c0.b0 ^ t.b0);
  out.c0.b1 = (uint8_t)(k.c0.b1 ^ t.b1);
  out.c0.b2 = (uint8_t)(k.c0.b2 ^ t.b2);
  out.c0.b3 = (uint8_t)(k.c0.b3 ^ t.b3);
  out.c1.b0 = (uint8_t)(k.c1.b0 ^ out.c0.b0);
  out.c1.b1 = (uint8_t)(k.c1.b1 ^ out.c0.b1);
  out.c1.b2 = (uint8_t)(k.c1.b2 ^ out.c0.b2);
  out.c1.b3 = (uint8_t)(k.c1.b3 ^ out.c0.b3);
  out.c2.b0 = (uint8_t)(k.c2.b0 ^ out.c1.b0);
  out.c2.b1 = (uint8_t)(k.c2.b1 ^ out.c1.b1);
  out.c2.b2 = (uint8_t)(k.c2.b2 ^ out.c1.b2);
  out.c2.b3 = (uint8_t)(k.c2.b3 ^ out.c1.b3);
  out.c3.b0 = (uint8_t)(k.c3.b0 ^ out.c2.b0);
  out.c3.b1 = (uint8_t)(k.c3.b1 ^ out.c2.b1);
  out.c3.b2 = (uint8_t)(k.c3.b2 ^ out.c2.b2);
  out.c3.b3 = (uint8_t)(k.c3.b3 ^ out.c2.b3);
  return out;
}

/*@ assigns \nothing;
    ensures \result == AES_Round(s, rk);
*/
static aes_block_t aes_round(aes_block_t s, aes_block_t rk) {
  return aes_add_round_key(aes_mix_columns(aes_shift_rows(aes_sub_bytes(s))), rk);
}

/*@ assigns \nothing;
    ensures \result == AES_FinalRound(s, rk);
*/
static aes_block_t aes_final_round(aes_block_t s, aes_block_t rk) {
  return aes_add_round_key(aes_shift_rows(aes_sub_bytes(s)), rk);
}

/*@ assigns \nothing;
    ensures \result == AES128_Encrypt(plaintext, key);
*/
aes_block_t aes128_encrypt_block(aes_block_t plaintext, aes_block_t key) {
  aes_block_t k0 = key;
  aes_block_t k1 = aes_key_step(k0, 0x01U);
  aes_block_t k2 = aes_key_step(k1, 0x02U);
  aes_block_t k3 = aes_key_step(k2, 0x04U);
  aes_block_t k4 = aes_key_step(k3, 0x08U);
  aes_block_t k5 = aes_key_step(k4, 0x10U);
  aes_block_t k6 = aes_key_step(k5, 0x20U);
  aes_block_t k7 = aes_key_step(k6, 0x40U);
  aes_block_t k8 = aes_key_step(k7, 0x80U);
  aes_block_t k9 = aes_key_step(k8, 0x1BU);
  aes_block_t k10 = aes_key_step(k9, 0x36U);
  aes_block_t s = aes_add_round_key(plaintext, k0);
  s = aes_round(s, k1);
  s = aes_round(s, k2);
  s = aes_round(s, k3);
  s = aes_round(s, k4);
  s = aes_round(s, k5);
  s = aes_round(s, k6);
  s = aes_round(s, k7);
  s = aes_round(s, k8);
  s = aes_round(s, k9);
  return aes_final_round(s, k10);
}

/* ============================================================================
 * Decryption building blocks (12 modular functions)
 * ============================================================================ */

/*@ assigns \nothing;
    ensures \result == AES_InvSBox(x);
*/
static uint8_t aes_inv_sbox(uint8_t x) {
  return AES_INV_SBOX[x];
}

/*@ assigns \nothing;
    ensures \result == AES_GFMul9(x);
*/
static uint8_t aes_gf_mul9(uint8_t x) {
  uint8_t x2 = aes_xtime(x);
  uint8_t x4 = aes_xtime(x2);
  uint8_t x8 = aes_xtime(x4);
  return (uint8_t)(x8 ^ x);
}

/*@ assigns \nothing;
    ensures \result == AES_GFMul11(x);
*/
static uint8_t aes_gf_mul11(uint8_t x) {
  uint8_t x2 = aes_xtime(x);
  uint8_t x4 = aes_xtime(x2);
  uint8_t x8 = aes_xtime(x4);
  return (uint8_t)(x8 ^ x2 ^ x);
}

/*@ assigns \nothing;
    ensures \result == AES_GFMul13(x);
*/
static uint8_t aes_gf_mul13(uint8_t x) {
  uint8_t x2 = aes_xtime(x);
  uint8_t x4 = aes_xtime(x2);
  uint8_t x8 = aes_xtime(x4);
  return (uint8_t)(x8 ^ x4 ^ x);
}

/*@ assigns \nothing;
    ensures \result == AES_GFMul14(x);
*/
static uint8_t aes_gf_mul14(uint8_t x) {
  uint8_t x2 = aes_xtime(x);
  uint8_t x4 = aes_xtime(x2);
  uint8_t x8 = aes_xtime(x4);
  return (uint8_t)(x8 ^ x4 ^ x2);
}

/*@ assigns \nothing;
    ensures \result == AES_InvSubBytes(s);
*/
static aes_block_t aes_inv_sub_bytes(aes_block_t s) {
  aes_block_t out;
  out.c0.b0 = aes_inv_sbox(s.c0.b0);
  out.c0.b1 = aes_inv_sbox(s.c0.b1);
  out.c0.b2 = aes_inv_sbox(s.c0.b2);
  out.c0.b3 = aes_inv_sbox(s.c0.b3);
  out.c1.b0 = aes_inv_sbox(s.c1.b0);
  out.c1.b1 = aes_inv_sbox(s.c1.b1);
  out.c1.b2 = aes_inv_sbox(s.c1.b2);
  out.c1.b3 = aes_inv_sbox(s.c1.b3);
  out.c2.b0 = aes_inv_sbox(s.c2.b0);
  out.c2.b1 = aes_inv_sbox(s.c2.b1);
  out.c2.b2 = aes_inv_sbox(s.c2.b2);
  out.c2.b3 = aes_inv_sbox(s.c2.b3);
  out.c3.b0 = aes_inv_sbox(s.c3.b0);
  out.c3.b1 = aes_inv_sbox(s.c3.b1);
  out.c3.b2 = aes_inv_sbox(s.c3.b2);
  out.c3.b3 = aes_inv_sbox(s.c3.b3);
  return out;
}

/*@ assigns \nothing;
    ensures \result == AES_InvShiftRows(s);
*/
static aes_block_t aes_inv_shift_rows(aes_block_t s) {
  aes_block_t out;
  out.c0.b0 = s.c0.b0;
  out.c0.b1 = s.c3.b1;
  out.c0.b2 = s.c2.b2;
  out.c0.b3 = s.c1.b3;
  out.c1.b0 = s.c1.b0;
  out.c1.b1 = s.c0.b1;
  out.c1.b2 = s.c3.b2;
  out.c1.b3 = s.c2.b3;
  out.c2.b0 = s.c2.b0;
  out.c2.b1 = s.c1.b1;
  out.c2.b2 = s.c0.b2;
  out.c2.b3 = s.c3.b3;
  out.c3.b0 = s.c3.b0;
  out.c3.b1 = s.c2.b1;
  out.c3.b2 = s.c1.b2;
  out.c3.b3 = s.c0.b3;
  return out;
}

/*@ assigns \nothing;
    ensures \result == AES_InvMixWord(w);
*/
static aes_word_t aes_inv_mix_word(aes_word_t w) {
  aes_word_t out;
  out.b0 = (uint8_t)(aes_gf_mul14(w.b0) ^ aes_gf_mul11(w.b1) ^ aes_gf_mul13(w.b2) ^ aes_gf_mul9(w.b3));
  out.b1 = (uint8_t)(aes_gf_mul9(w.b0)  ^ aes_gf_mul14(w.b1) ^ aes_gf_mul11(w.b2) ^ aes_gf_mul13(w.b3));
  out.b2 = (uint8_t)(aes_gf_mul13(w.b0) ^ aes_gf_mul9(w.b1)  ^ aes_gf_mul14(w.b2) ^ aes_gf_mul11(w.b3));
  out.b3 = (uint8_t)(aes_gf_mul11(w.b0) ^ aes_gf_mul13(w.b1) ^ aes_gf_mul9(w.b2)  ^ aes_gf_mul14(w.b3));
  return out;
}

/*@ assigns \nothing;
    ensures \result == AES_InvMixColumns(s);
*/
static aes_block_t aes_inv_mix_columns(aes_block_t s) {
  aes_block_t out;
  out.c0 = aes_inv_mix_word(s.c0);
  out.c1 = aes_inv_mix_word(s.c1);
  out.c2 = aes_inv_mix_word(s.c2);
  out.c3 = aes_inv_mix_word(s.c3);
  return out;
}

/*@ assigns \nothing;
    ensures \result == AES_InvRound(s, rk);
*/
static aes_block_t aes_inv_round(aes_block_t s, aes_block_t rk) {
  return aes_inv_mix_columns(aes_add_round_key(aes_inv_sub_bytes(aes_inv_shift_rows(s)), rk));
}

/*@ assigns \nothing;
    ensures \result == AES_InvFinalRound(s, rk);
*/
static aes_block_t aes_inv_final_round(aes_block_t s, aes_block_t rk) {
  return aes_add_round_key(aes_inv_sub_bytes(aes_inv_shift_rows(s)), rk);
}

/*@ assigns \nothing;
    ensures \result == AES128_Decrypt(ciphertext, key);
*/
aes_block_t aes128_decrypt_block(aes_block_t ciphertext, aes_block_t key) {
  aes_block_t k0 = key;
  aes_block_t k1 = aes_key_step(k0, 0x01U);
  aes_block_t k2 = aes_key_step(k1, 0x02U);
  aes_block_t k3 = aes_key_step(k2, 0x04U);
  aes_block_t k4 = aes_key_step(k3, 0x08U);
  aes_block_t k5 = aes_key_step(k4, 0x10U);
  aes_block_t k6 = aes_key_step(k5, 0x20U);
  aes_block_t k7 = aes_key_step(k6, 0x40U);
  aes_block_t k8 = aes_key_step(k7, 0x80U);
  aes_block_t k9 = aes_key_step(k8, 0x1BU);
  aes_block_t k10 = aes_key_step(k9, 0x36U);
  aes_block_t s = aes_add_round_key(ciphertext, k10);
  s = aes_inv_round(s, k9);
  s = aes_inv_round(s, k8);
  s = aes_inv_round(s, k7);
  s = aes_inv_round(s, k6);
  s = aes_inv_round(s, k5);
  s = aes_inv_round(s, k4);
  s = aes_inv_round(s, k3);
  s = aes_inv_round(s, k2);
  s = aes_inv_round(s, k1);
  return aes_inv_final_round(s, k0);
}

/* ============================================================================
 * Constant-time, table-free, branchless algebraic S-box & block wrappers
 * ============================================================================ */

/*@ assigns \nothing;
    ensures \result == AES_XTime(x);
*/
static uint8_t aes_xtime_ct(uint8_t x) {
  uint32_t v = (uint32_t)x;
  uint32_t hi = (v >> 7U) & 1U;
  /*@ assert hi == 0 || hi == 1; */
  /*@ assert hi == 1 <==> (x & 0x80) != 0; */
  uint8_t mask = (uint8_t)((0U - hi) & 0x1BU);
  uint8_t shifted = (uint8_t)((v << 1U) & 0xFFU);
  return (uint8_t)(shifted ^ mask);
}

/*@ requires bit < 8;
    assigns \nothing;
    ensures \result == ((((b >> bit) & 1) != 0) ? val : 0);
*/
static uint8_t aes_gf_mul_bit_ct(uint8_t val, uint8_t b, uint8_t bit) {
  uint32_t sel = (((uint32_t)b) >> (uint32_t)bit) & 1U;
  /*@ assert sel == 0 || sel == 1; */
  uint8_t mask = (uint8_t)((0U - sel) & 0xFFU);
  return (uint8_t)(val & mask);
}

/*@ requires bit < 8;
    assigns \nothing;
    ensures \result == ((((acc << 1) & 0xff) ^ (((acc & 0x80) != 0) ? 0x1b : 0)) ^
                        ((((b >> bit) & 1) != 0) ? a : 0));
*/
static uint8_t aes_gf_mul_step_ct(uint8_t acc, uint8_t a, uint8_t b, uint8_t bit) {
  uint8_t xt = aes_xtime_ct(acc);
  uint8_t term = aes_gf_mul_bit_ct(a, b, bit);
  return (uint8_t)(xt ^ term);
}

/*@ assigns \nothing;
    ensures \result == AES_GFMul(a, b);
*/
uint8_t aes_gf_mul_ct(uint8_t a, uint8_t b) {
  uint8_t m = aes_gf_mul_bit_ct(a, b, 7U);
  m = aes_gf_mul_step_ct(m, a, b, 6U);
  m = aes_gf_mul_step_ct(m, a, b, 5U);
  m = aes_gf_mul_step_ct(m, a, b, 4U);
  m = aes_gf_mul_step_ct(m, a, b, 3U);
  m = aes_gf_mul_step_ct(m, a, b, 2U);
  m = aes_gf_mul_step_ct(m, a, b, 1U);
  return aes_gf_mul_step_ct(m, a, b, 0U);
}

/*@ assigns \nothing;
    ensures \result == AES_GFInv(x);
*/
uint8_t aes_gf_inv_ct(uint8_t x) {
  uint8_t x2 = aes_gf_mul_ct(x, x);
  uint8_t x3 = aes_gf_mul_ct(x2, x);
  uint8_t x6 = aes_gf_mul_ct(x3, x3);
  uint8_t x12 = aes_gf_mul_ct(x6, x6);
  uint8_t x14 = aes_gf_mul_ct(x12, x2);
  uint8_t x15 = aes_gf_mul_ct(x14, x);
  uint8_t x30 = aes_gf_mul_ct(x15, x15);
  uint8_t x60 = aes_gf_mul_ct(x30, x30);
  uint8_t x120 = aes_gf_mul_ct(x60, x60);
  uint8_t x240 = aes_gf_mul_ct(x120, x120);
  return aes_gf_mul_ct(x240, x14);
}

/*@ assigns \nothing;
    ensures \result == AES_SBox(x);
*/
uint8_t aes_sbox_ct(uint8_t x) {
  uint32_t y = (uint32_t)aes_gf_inv_ct(x);
  uint32_t r1 = ((y << 1U) | (y >> 7U)) & 0xFFU;
  uint32_t r2 = ((y << 2U) | (y >> 6U)) & 0xFFU;
  uint32_t r3 = ((y << 3U) | (y >> 5U)) & 0xFFU;
  uint32_t r4 = ((y << 4U) | (y >> 4U)) & 0xFFU;
  return (uint8_t)((y ^ r1 ^ r2 ^ r3 ^ r4 ^ 0x63U) & 0xFFU);
}

/*@ assigns \nothing;
    ensures \result == AES_InvSBox(x);
*/
uint8_t aes_inv_sbox_ct(uint8_t x) {
  uint32_t v = (uint32_t)x;
  uint32_t r1 = ((v << 1U) | (v >> 7U)) & 0xFFU;
  uint32_t r3 = ((v << 3U) | (v >> 5U)) & 0xFFU;
  uint32_t r6 = ((v << 6U) | (v >> 2U)) & 0xFFU;
  uint8_t pre = (uint8_t)((r1 ^ r3 ^ r6 ^ 0x05U) & 0xFFU);
  return aes_gf_inv_ct(pre);
}

/*@ assigns \nothing;
    ensures \result == AES_SubWord(w);
*/
static aes_word_t aes_sub_word_ct(aes_word_t w) {
  aes_word_t out;
  out.b0 = aes_sbox_ct(w.b0);
  out.b1 = aes_sbox_ct(w.b1);
  out.b2 = aes_sbox_ct(w.b2);
  out.b3 = aes_sbox_ct(w.b3);
  return out;
}

/*@ assigns \nothing;
    ensures \result == AES_SubBytes(s);
*/
static aes_block_t aes_sub_bytes_ct(aes_block_t s) {
  aes_block_t out;
  out.c0 = aes_sub_word_ct(s.c0);
  out.c1 = aes_sub_word_ct(s.c1);
  out.c2 = aes_sub_word_ct(s.c2);
  out.c3 = aes_sub_word_ct(s.c3);
  return out;
}

/*@ assigns \nothing;
    ensures \result == AES_InvSubBytes(s);
*/
static aes_block_t aes_inv_sub_bytes_ct(aes_block_t s) {
  aes_block_t out;
  out.c0.b0 = aes_inv_sbox_ct(s.c0.b0);
  out.c0.b1 = aes_inv_sbox_ct(s.c0.b1);
  out.c0.b2 = aes_inv_sbox_ct(s.c0.b2);
  out.c0.b3 = aes_inv_sbox_ct(s.c0.b3);
  out.c1.b0 = aes_inv_sbox_ct(s.c1.b0);
  out.c1.b1 = aes_inv_sbox_ct(s.c1.b1);
  out.c1.b2 = aes_inv_sbox_ct(s.c1.b2);
  out.c1.b3 = aes_inv_sbox_ct(s.c1.b3);
  out.c2.b0 = aes_inv_sbox_ct(s.c2.b0);
  out.c2.b1 = aes_inv_sbox_ct(s.c2.b1);
  out.c2.b2 = aes_inv_sbox_ct(s.c2.b2);
  out.c2.b3 = aes_inv_sbox_ct(s.c2.b3);
  out.c3.b0 = aes_inv_sbox_ct(s.c3.b0);
  out.c3.b1 = aes_inv_sbox_ct(s.c3.b1);
  out.c3.b2 = aes_inv_sbox_ct(s.c3.b2);
  out.c3.b3 = aes_inv_sbox_ct(s.c3.b3);
  return out;
}

/*@ assigns \nothing;
    ensures \result == AES_KeyStep(k, rcon);
*/
static aes_block_t aes_key_step_ct(aes_block_t k, uint8_t rcon) {
  aes_word_t sw = aes_sub_word_ct(aes_rot_word(k.c3));
  aes_word_t t;
  aes_block_t out;
  t.b0 = (uint8_t)(sw.b0 ^ rcon);
  t.b1 = sw.b1;
  t.b2 = sw.b2;
  t.b3 = sw.b3;
  out.c0.b0 = (uint8_t)(k.c0.b0 ^ t.b0);
  out.c0.b1 = (uint8_t)(k.c0.b1 ^ t.b1);
  out.c0.b2 = (uint8_t)(k.c0.b2 ^ t.b2);
  out.c0.b3 = (uint8_t)(k.c0.b3 ^ t.b3);
  out.c1.b0 = (uint8_t)(k.c1.b0 ^ out.c0.b0);
  out.c1.b1 = (uint8_t)(k.c1.b1 ^ out.c0.b1);
  out.c1.b2 = (uint8_t)(k.c1.b2 ^ out.c0.b2);
  out.c1.b3 = (uint8_t)(k.c1.b3 ^ out.c0.b3);
  out.c2.b0 = (uint8_t)(k.c2.b0 ^ out.c1.b0);
  out.c2.b1 = (uint8_t)(k.c2.b1 ^ out.c1.b1);
  out.c2.b2 = (uint8_t)(k.c2.b2 ^ out.c1.b2);
  out.c2.b3 = (uint8_t)(k.c2.b3 ^ out.c1.b3);
  out.c3.b0 = (uint8_t)(k.c3.b0 ^ out.c2.b0);
  out.c3.b1 = (uint8_t)(k.c3.b1 ^ out.c2.b1);
  out.c3.b2 = (uint8_t)(k.c3.b2 ^ out.c2.b2);
  out.c3.b3 = (uint8_t)(k.c3.b3 ^ out.c2.b3);
  return out;
}

/*@ assigns \nothing;
    ensures \result == AES_Round(s, rk);
*/
static aes_block_t aes_round_ct(aes_block_t s, aes_block_t rk) {
  return aes_add_round_key(aes_mix_columns(aes_shift_rows(aes_sub_bytes_ct(s))), rk);
}

/*@ assigns \nothing;
    ensures \result == AES_FinalRound(s, rk);
*/
static aes_block_t aes_final_round_ct(aes_block_t s, aes_block_t rk) {
  return aes_add_round_key(aes_shift_rows(aes_sub_bytes_ct(s)), rk);
}

/*@ assigns \nothing;
    ensures \result == AES_InvRound(s, rk);
*/
static aes_block_t aes_inv_round_ct(aes_block_t s, aes_block_t rk) {
  return aes_inv_mix_columns(aes_add_round_key(aes_inv_sub_bytes_ct(aes_inv_shift_rows(s)), rk));
}

/*@ assigns \nothing;
    ensures \result == AES_InvFinalRound(s, rk);
*/
static aes_block_t aes_inv_final_round_ct(aes_block_t s, aes_block_t rk) {
  return aes_add_round_key(aes_inv_sub_bytes_ct(aes_inv_shift_rows(s)), rk);
}

/*@ assigns \nothing;
    ensures \result == AES128_Encrypt(plaintext, key);
*/
aes_block_t aes128_encrypt_block_ct(aes_block_t plaintext, aes_block_t key) {
  aes_block_t k0 = key;
  aes_block_t k1 = aes_key_step_ct(k0, 0x01U);
  aes_block_t k2 = aes_key_step_ct(k1, 0x02U);
  aes_block_t k3 = aes_key_step_ct(k2, 0x04U);
  aes_block_t k4 = aes_key_step_ct(k3, 0x08U);
  aes_block_t k5 = aes_key_step_ct(k4, 0x10U);
  aes_block_t k6 = aes_key_step_ct(k5, 0x20U);
  aes_block_t k7 = aes_key_step_ct(k6, 0x40U);
  aes_block_t k8 = aes_key_step_ct(k7, 0x80U);
  aes_block_t k9 = aes_key_step_ct(k8, 0x1BU);
  aes_block_t k10 = aes_key_step_ct(k9, 0x36U);
  aes_block_t s = aes_add_round_key(plaintext, k0);
  s = aes_round_ct(s, k1);
  s = aes_round_ct(s, k2);
  s = aes_round_ct(s, k3);
  s = aes_round_ct(s, k4);
  s = aes_round_ct(s, k5);
  s = aes_round_ct(s, k6);
  s = aes_round_ct(s, k7);
  s = aes_round_ct(s, k8);
  s = aes_round_ct(s, k9);
  return aes_final_round_ct(s, k10);
}

/*@ assigns \nothing;
    ensures \result == AES128_Decrypt(ciphertext, key);
*/
aes_block_t aes128_decrypt_block_ct(aes_block_t ciphertext, aes_block_t key) {
  aes_block_t k0 = key;
  aes_block_t k1 = aes_key_step_ct(k0, 0x01U);
  aes_block_t k2 = aes_key_step_ct(k1, 0x02U);
  aes_block_t k3 = aes_key_step_ct(k2, 0x04U);
  aes_block_t k4 = aes_key_step_ct(k3, 0x08U);
  aes_block_t k5 = aes_key_step_ct(k4, 0x10U);
  aes_block_t k6 = aes_key_step_ct(k5, 0x20U);
  aes_block_t k7 = aes_key_step_ct(k6, 0x40U);
  aes_block_t k8 = aes_key_step_ct(k7, 0x80U);
  aes_block_t k9 = aes_key_step_ct(k8, 0x1BU);
  aes_block_t k10 = aes_key_step_ct(k9, 0x36U);
  aes_block_t s = aes_add_round_key(ciphertext, k10);
  s = aes_inv_round_ct(s, k9);
  s = aes_inv_round_ct(s, k8);
  s = aes_inv_round_ct(s, k7);
  s = aes_inv_round_ct(s, k6);
  s = aes_inv_round_ct(s, k5);
  s = aes_inv_round_ct(s, k4);
  s = aes_inv_round_ct(s, k3);
  s = aes_inv_round_ct(s, k2);
  s = aes_inv_round_ct(s, k1);
  return aes_inv_final_round_ct(s, k0);
}

/* ============================================================================
 * Deterministic Frama-C WP Proof Strategies for Constant-Time S-Box Closure
 * (0 axioms: exhaustively enumerates all 256 uint8_t values in WP Qed)
 * ============================================================================ */

/*@
  strategy FoldGFMul:
    \tactic("Wp.unfold", \ingoal(L_AES_GFMul(_,_)), \children(FoldGFMul)),
    \tactic("Wp.unfold", \ingoal(L_AES_GFInv(_)), \children(FoldGFMul)),
    \tactic("Wp.unfold", \ingoal(L_AES_SBox(_)), \children(FoldGFMul)),
    \tactic("Wp.unfold", \ingoal(L_AES_InvSBox(_)), \children(FoldGFMul)),
    \tactic("Wp.compute", \goal(_));

  strategy EnumInv:
    \tactic("Wp.range", \ingoal(L_AES_GFInv(x)), \select(x), \param("inf", 0), \param("sup", 255), \children(FoldGFMul));

  strategy EnumSBox:
    \tactic("Wp.range", \ingoal(L_AES_SBox(x)), \select(x), \param("inf", 0), \param("sup", 255), \children(FoldGFMul));

  strategy EnumInvSBox:
    \tactic("Wp.range", \ingoal(L_AES_InvSBox(x)), \select(x), \param("inf", 0), \param("sup", 255), \children(FoldGFMul));

  proof EnumInv: aes_gf_inv_ct;
  proof EnumSBox: aes_sbox_ct;
  proof EnumInvSBox: aes_inv_sbox_ct;
*/
