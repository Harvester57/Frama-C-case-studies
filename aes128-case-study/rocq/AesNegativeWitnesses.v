(** * Adversarial Negative Witness Theorems for AES-128
 *
 * Machine-checked Rocq proofs demonstrating that single-bit mutations in
 * Rcon, ShiftRows, xtime, and the S-box break FIPS-197 Appendix C.1 and/or
 * round-trip invertibility, validating non-vacuity of the formal specification.
 *)

From Stdlib Require Import ZArith Bool List.
From Aes128Verified Require Import Gf256 AesSboxProof Aes128Spec.
Open Scope Z_scope.

(** Negative Witness 1: Mutated round-9 Rcon (0x1b -> 0x1c) breaks FIPS-197 C.1. *)
Definition aes128_encrypt_bad_rcon (pt key : aes_block) : aes_block :=
  let k0  := key in
  let k1  := key_step k0 0x01 in
  let k2  := key_step k1 0x02 in
  let k3  := key_step k2 0x04 in
  let k4  := key_step k3 0x08 in
  let k5  := key_step k4 0x10 in
  let k6  := key_step k5 0x20 in
  let k7  := key_step k6 0x40 in
  let k8  := key_step k7 0x80 in
  let k9  := key_step k8 0x1c in (* BUG: 0x1c instead of 0x1b *)
  let k10 := key_step k9 0x36 in
  let s0  := add_round_key pt k0 in
  let s1  := aes_round s0 k1 in
  let s2  := aes_round s1 k2 in
  let s3  := aes_round s2 k3 in
  let s4  := aes_round s3 k4 in
  let s5  := aes_round s4 k5 in
  let s6  := aes_round s5 k6 in
  let s7  := aes_round s6 k7 in
  let s8  := aes_round s7 k8 in
  let s9  := aes_round s8 k9 in
  aes_final_round s9 k10.

Theorem negative_witness_bad_rcon :
  aes128_encrypt_bad_rcon fips_app_c1_pt fips_app_c1_key <> fips_app_c1_ct.
Proof. vm_compute. discriminate. Qed.

(** Negative Witness 2: Swapped byte in ShiftRows breaks InvShiftRows invertibility. *)
Definition shift_rows_bad (s : aes_block) : aes_block :=
  mkBlock
    (mkWord (wb0 (bc0 s)) (wb1 (bc2 s)) (wb2 (bc2 s)) (wb3 (bc3 s))) (* BUG: bc2.b1 instead of bc1.b1 *)
    (mkWord (wb0 (bc1 s)) (wb1 (bc1 s)) (wb2 (bc3 s)) (wb3 (bc0 s)))
    (mkWord (wb0 (bc2 s)) (wb1 (bc3 s)) (wb2 (bc0 s)) (wb3 (bc1 s)))
    (mkWord (wb0 (bc3 s)) (wb1 (bc0 s)) (wb2 (bc1 s)) (wb3 (bc2 s))).

Theorem negative_witness_bad_shift_rows :
  inv_shift_rows (shift_rows_bad fips_app_c1_pt) <> fips_app_c1_pt.
Proof. vm_compute. discriminate. Qed.

(** Negative Witness 3: Missing 0x1b reduction in xtime breaks MDS invertibility. *)
Definition gf_xtime_bad (x : Z) : Z :=
  Z.land (Z.shiftl x 1) 255.

Definition mix_word_bad_xtime (w : aes_word) : aes_word :=
  let m2 x := gf_xtime_bad x in
  let m3 x := Z.lxor (gf_xtime_bad x) x in
  mkWord
    (gf_add (gf_add (gf_add (m2 (wb0 w)) (m3 (wb1 w))) (wb2 w)) (wb3 w))
    (gf_add (gf_add (gf_add (wb0 w) (m2 (wb1 w))) (m3 (wb2 w))) (wb3 w))
    (gf_add (gf_add (gf_add (wb0 w) (wb1 w)) (m2 (wb2 w))) (m3 (wb3 w)))
    (gf_add (gf_add (gf_add (m3 (wb0 w)) (wb1 w)) (wb2 w)) (m2 (wb3 w))).

Theorem negative_witness_bad_xtime :
  inv_mix_word (mix_word_bad_xtime (mkWord 0x80 0x01 0x02 0x03)) <>
  mkWord 0x80 0x01 0x02 0x03.
Proof. vm_compute. discriminate. Qed.

(** Negative Witness 4: Single-bit flip in SBox[0x53] (0xed -> 0xec) breaks bijection and algebraic spec. *)
Definition sbox_bad_1bit (x : Z) : Z :=
  if Z.eqb x 0x53 then 0xec else sbox_table x.

Theorem negative_witness_bad_sbox_alg :
  sbox_bad_1bit 0x53 <> sbox_alg 0x53.
Proof. vm_compute. discriminate. Qed.

Theorem negative_witness_bad_sbox_bijection :
  inv_sbox_table (sbox_bad_1bit 0x53) <> 0x53.
Proof. vm_compute. discriminate. Qed.
