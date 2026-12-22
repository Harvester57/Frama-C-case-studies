(** * Adversarial Negative-Witness Refutation Theorems for AES-256-GCM & TLS 1.3 (0x1302)
 *
 * Nine machine-checked Rocq 9.2 non-vacuity and mutation-sensitivity witnesses:
 *   (1) Dropped AES-256 i mod 8 = 4 SubWord breaks FIPS 197 Appendix C.3
 *   (2) Corrupted 0xE1 GF(2^128) reduction constant breaks field multiplication / GHASH
 *   (3) inc32 carrying into upper 96-bit IV breaks upper-96-bit preservation on 0xFFFFFFFF
 *   (4) Byte-length instead of bit-length in GHASH length block breaks ACVP tag
 *   (5) 1-bit tag forgery rejected by gcm_open
 *   (6) 1-bit AAD forgery rejected by gcm_open
 *   (7) Wrong TLS 1.3 nonce XOR offset (iv[0..7] instead of iv[4..11]) disagrees with RFC 8446
 *   (8) All-zero TLSInnerPlaintext rejected by tls13_record_unprotect even with valid GCM tag
 *   (9) Sequence exhaustion (seq = 2^64 - 1) rejected by tls13_record_protect & unprotect
 *)

From Stdlib Require Import ZArith Bool List.
From Aes256GcmVerified Require Import Gf256 Aes256Spec Gf128Ghash Aes256GcmSpec.
Import ListNotations.
Open Scope Z_scope.

(** Witness 1: Dropping AES-256 i mod 8 = 4 SubWord breaks FIPS 197 Appendix C.3. *)
Definition aes256_key_step_odd_buggy (prev2 prev1 : aes_block) : aes_block :=
  let t  := bc3 prev1 in (* BUG: missing sub_word at i mod 8 = 4 *)
  let w0 := xor_word (bc0 prev2) t in
  let w1 := xor_word (bc1 prev2) w0 in
  let w2 := xor_word (bc2 prev2) w1 in
  let w3 := xor_word (bc3 prev2) w2 in
  mkBlock w0 w1 w2 w3.

Definition aes256_expand_key_no_odd_subword (k : aes256_key) : aes256_round_keys :=
  let k0  := mkBlock (kw0 k) (kw1 k) (kw2 k) (kw3 k) in
  let k1  := mkBlock (kw4 k) (kw5 k) (kw6 k) (kw7 k) in
  let k2  := aes256_key_step_even k0  k1  (nth 0 aes256_rcon7 0) in
  let k3  := aes256_key_step_odd_buggy k1 k2 in
  let k4  := aes256_key_step_even k2  k3  (nth 1 aes256_rcon7 0) in
  let k5  := aes256_key_step_odd_buggy k3 k4 in
  let k6  := aes256_key_step_even k4  k5  (nth 2 aes256_rcon7 0) in
  let k7  := aes256_key_step_odd_buggy k5 k6 in
  let k8  := aes256_key_step_even k6  k7  (nth 3 aes256_rcon7 0) in
  let k9  := aes256_key_step_odd_buggy k7 k8 in
  let k10 := aes256_key_step_even k8  k9  (nth 4 aes256_rcon7 0) in
  let k11 := aes256_key_step_odd_buggy k9 k10 in
  let k12 := aes256_key_step_even k10 k11 (nth 5 aes256_rcon7 0) in
  let k13 := aes256_key_step_odd_buggy k11 k12 in
  let k14 := aes256_key_step_even k12 k13 (nth 6 aes256_rcon7 0) in
  mkRoundKeys256 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14.

Theorem negative_witness_dropped_subword_mod8_4 :
  aes256_encrypt_with_rk fips197_c3_pt (aes256_expand_key_no_odd_subword fips197_c3_key)
  <> fips197_c3_ct.
Proof. vm_compute. discriminate. Qed.

(** Witness 2: Corrupted GF(2^128) reduction constant (0xE0 instead of 0xE1) breaks GHASH/mul. *)
Definition gf128_R_bad : Z := Z.shiftl 0xE000000000000000 64.

Definition gf128_step_v_bad (v : Z) : Z :=
  Z.lxor (Z.shiftr v 1) (if Z.testbit v 0 then gf128_R_bad else 0).

Fixpoint gf128_mul_loop_bad (n : nat) (x v z : Z) : Z :=
  match n with
  | O => z
  | S n' =>
      let z' := if Z.testbit x (Z.of_nat n') then Z.lxor z v else z in
      let v' := gf128_step_v_bad v in
      gf128_mul_loop_bad n' x v' z'
  end.

Definition gf128_mul_bad_R (x y : Z) : Z := gf128_mul_loop_bad 128 x y 0.

Theorem negative_witness_corrupted_gf128_R :
  gf128_mul_bad_R 0x00000000000000000000000000000001 0x40000000000000000000000000000000
  <> gf128_mul 0x00000000000000000000000000000001 0x40000000000000000000000000000000.
Proof. vm_compute. discriminate. Qed.

(** Witness 3: Naive 128-bit increment carrying into upper 96-bit IV breaks inc32 on 0xFFFFFFFF. *)
Definition inc32_buggy_carry (cb : Z) : Z :=
  Z.land (cb + 1) mask128.

Theorem negative_witness_inc32_carry_into_iv :
  let cb := 0x0123456789abcdef01234567ffffffff in
  Z.shiftr (inc32_buggy_carry cb) 32 <> Z.shiftr cb 32 /\
  inc32_buggy_carry cb <> inc32_u128 cb.
Proof. split; vm_compute; discriminate. Qed.

(** Witness 4: Byte-length instead of bit-length in GHASH length block breaks ACVP tag. *)
Definition gcm_len_block_bytes_buggy (aad_len ct_len : nat) : Z :=
  Z.lor (Z.shiftl (Z.land (Z.of_nat aad_len) mask64) 64)
        (Z.land (Z.of_nat ct_len) mask64). (* BUG: missing * 8 *)

Definition gcm_tag_buggy_bytelen (key : aes256_key) (iv aad ct : list Z) : list Z :=
  let rks := aes256_expand_key key in
  let H := aes256_encrypt_u128 rks 0 in
  let j0 := derive_j0 H iv in
  let s := ghash_blocks H (pad_to_blocks aad ++ pad_to_blocks ct ++ [gcm_len_block_bytes_buggy (length aad) (length ct)]) in
  u128_to_bytes (Z.lxor s (aes256_encrypt_u128 rks j0)).

Theorem negative_witness_ghash_byte_length_vs_bit_length :
  gcm_tag_buggy_bytelen kat_feff_key kat_ex5_iv kat_ex5_aad kat_ex5_ct <> kat_ex5_tag.
Proof. vm_compute. discriminate. Qed.

(** Witness 5: 1-bit tag forgery (LSB flip of tag byte 15) rejected by gcm_open. *)
Definition kat_ex5_tag_forged_1bit : list Z :=
  [0xe0; 0x97; 0x19; 0x5f; 0x45; 0x32; 0xda; 0x89;
   0x5f; 0xb9; 0x17; 0xa5; 0xa5; 0x5c; 0x6a; 0xa1]. (* 0xa0 -> 0xa1 *)

Theorem negative_witness_1bit_tag_forgery :
  gcm_open kat_feff_key kat_ex5_iv kat_ex5_aad kat_ex5_ct kat_ex5_tag_forged_1bit = None.
Proof. vm_compute. reflexivity. Qed.

(** Witness 6: 1-bit AAD forgery (MSB flip of AAD byte 0) rejected by gcm_open. *)
Definition kat_ex5_aad_forged_1bit : list Z :=
  [0xba; 0xd7; 0x7b; 0xb4; 0x0d; 0x7a; 0x36; 0x60; 0xa8; 0x9e;
   0xca; 0xf3; 0x24; 0x66; 0xef; 0x97; 0xf5; 0xd3; 0xd5; 0x85]. (* 0x3a -> 0xba *)

Theorem negative_witness_1bit_aad_forgery :
  gcm_open kat_feff_key kat_ex5_iv kat_ex5_aad_forged_1bit kat_ex5_ct kat_ex5_tag = None.
Proof. vm_compute. reflexivity. Qed.

(** Witness 7: Wrong TLS 1.3 nonce XOR offset (iv[0..7] instead of iv[4..11]) disagrees with RFC 8446. *)
Definition tls13_nonce_buggy_offset (iv : list Z) (seq : Z) : list Z :=
  xor_bytes iv (u64_to_bytes_be seq ++ [0; 0; 0; 0]). (* BUG: left-aligned instead of right-aligned *)

Theorem negative_witness_tls13_wrong_nonce_offset :
  tls13_nonce_buggy_offset cs6_client_app_iv 1 <> tls13_nonce cs6_client_app_iv 1.
Proof. vm_compute. discriminate. Qed.

(** Witness 8: All-zero TLSInnerPlaintext rejected by tls13_record_unprotect even with valid GCM tag. *)
Definition kat_tls13_allzero_aad : list Z := [0x17; 0x03; 0x03; 0x00; 0x20].

Definition kat_tls13_allzero_enc : list Z :=
  [0x72; 0x87; 0x45; 0xc7; 0xcf; 0xe8; 0xe0; 0x21; 0xf2; 0x53; 0x6f; 0x2e; 0x3c; 0xac; 0x7b; 0x56;
   0xbc; 0x83; 0x20; 0x29; 0xc6; 0xc7; 0xe5; 0x54; 0x5d; 0x67; 0x52; 0x8a; 0x84; 0xfc; 0x74; 0xe6].

Theorem negative_witness_tls13_all_zero_inner_plaintext :
  gcm_open cs6_client_app_key (tls13_nonce cs6_client_app_iv 5) kat_tls13_allzero_aad
           (firstn 16 kat_tls13_allzero_enc) (skipn 16 kat_tls13_allzero_enc) = Some (repeat 0 16) /\
  tls13_record_unprotect cs6_client_app_key cs6_client_app_iv 5 kat_tls13_allzero_aad kat_tls13_allzero_enc = None.
Proof. split; vm_compute; reflexivity. Qed.

(** Witness 9 (Bonus): Sequence exhaustion (seq = 2^64 - 1) rejected by protect and unprotect. *)
Theorem negative_witness_tls13_seq_exhausted :
  tls13_record_protect cs6_client_app_key cs6_client_app_iv 0xFFFFFFFFFFFFFFFF [0x74; 0x65; 0x73; 0x74] 23 0 = None /\
  tls13_record_unprotect cs6_client_app_key cs6_client_app_iv 0xFFFFFFFFFFFFFFFF kat_tls13_seq0_aad kat_tls13_seq0_enc = None.
Proof. split; vm_compute; reflexivity. Qed.
