#ifndef AES128_H
#define AES128_H

#include <stdint.h>

typedef struct {
  uint8_t b0;
  uint8_t b1;
  uint8_t b2;
  uint8_t b3;
} aes_word_t;

typedef struct {
  aes_word_t c0;
  aes_word_t c1;
  aes_word_t c2;
  aes_word_t c3;
} aes_block_t;

aes_block_t aes128_encrypt_block(aes_block_t plaintext, aes_block_t key);
aes_block_t aes128_decrypt_block(aes_block_t ciphertext, aes_block_t key);

uint8_t aes_gf_mul_ct(uint8_t a, uint8_t b);
uint8_t aes_gf_inv_ct(uint8_t x);
uint8_t aes_sbox_ct(uint8_t x);
uint8_t aes_inv_sbox_ct(uint8_t x);
aes_block_t aes128_encrypt_block_ct(aes_block_t plaintext, aes_block_t key);
aes_block_t aes128_decrypt_block_ct(aes_block_t ciphertext, aes_block_t key);

#endif
