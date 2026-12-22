(** * FIPS 197 AES-256 Pure Functional Specification and Universal Invertibility
 *
 * Formalizes 14-round AES-256 key expansion (Nk = 8, Nr = 14, 60 words / 15 round
 * keys, with RotWord/SubWord/Rcon at i mod 8 = 0 and SubWord at i mod 8 = 4),
 * aes256_encrypt_block, aes256_decrypt_block, universal invertibility over all
 * 2^384 valid (block, key256) pairs, and FIPS 197 Appendix C.3 + NIST SP 800-38A
 * Section F.1.5 + ACVP-AES-ECB-1.0 KAT theorems.
 *)

From Stdlib Require Import ZArith Bool List Lia.
From Aes256GcmVerified Require Import Gf256.
Import ListNotations.
Open Scope Z_scope.

(** 32-byte AES-256 key (8 column words, matching C aes256_key_t). *)
Record aes256_key : Type := mkKey256 {
  kw0 : aes_word;
  kw1 : aes_word;
  kw2 : aes_word;
  kw3 : aes_word;
  kw4 : aes_word;
  kw5 : aes_word;
  kw6 : aes_word;
  kw7 : aes_word
}.

Definition valid_key256 (k : aes256_key) : Prop :=
  valid_word (kw0 k) /\ valid_word (kw1 k) /\
  valid_word (kw2 k) /\ valid_word (kw3 k) /\
  valid_word (kw4 k) /\ valid_word (kw5 k) /\
  valid_word (kw6 k) /\ valid_word (kw7 k).

(** 15 expanded round keys (60 words = 240 bytes, matching C aes256_rk_t). *)
Record aes256_round_keys : Type := mkRoundKeys256 {
  rk0  : aes_block;
  rk1  : aes_block;
  rk2  : aes_block;
  rk3  : aes_block;
  rk4  : aes_block;
  rk5  : aes_block;
  rk6  : aes_block;
  rk7  : aes_block;
  rk8  : aes_block;
  rk9  : aes_block;
  rk10 : aes_block;
  rk11 : aes_block;
  rk12 : aes_block;
  rk13 : aes_block;
  rk14 : aes_block
}.

Definition valid_round_keys (r : aes256_round_keys) : Prop :=
  valid_block (rk0 r)  /\ valid_block (rk1 r)  /\ valid_block (rk2 r)  /\
  valid_block (rk3 r)  /\ valid_block (rk4 r)  /\ valid_block (rk5 r)  /\
  valid_block (rk6 r)  /\ valid_block (rk7 r)  /\ valid_block (rk8 r)  /\
  valid_block (rk9 r)  /\ valid_block (rk10 r) /\ valid_block (rk11 r) /\
  valid_block (rk12 r) /\ valid_block (rk13 r) /\ valid_block (rk14 r).

(** Block and key constructors from big-endian byte lists/tuples. *)
Definition block_of_bytes
  (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Z) : aes_block :=
  mkBlock
    (mkWord b0 b1 b2 b3)
    (mkWord b4 b5 b6 b7)
    (mkWord b8 b9 b10 b11)
    (mkWord b12 b13 b14 b15).

Definition key256_of_bytes
  (b0  b1  b2  b3  b4  b5  b6  b7  b8  b9  b10 b11 b12 b13 b14 b15
   b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : Z) : aes256_key :=
  mkKey256
    (mkWord b0  b1  b2  b3)
    (mkWord b4  b5  b6  b7)
    (mkWord b8  b9  b10 b11)
    (mkWord b12 b13 b14 b15)
    (mkWord b16 b17 b18 b19)
    (mkWord b20 b21 b22 b23)
    (mkWord b24 b25 b26 b27)
    (mkWord b28 b29 b30 b31).

(** Primitive AES state and word operations. *)
Definition xor_word (a b : aes_word) : aes_word :=
  mkWord
    (gf_add (wb0 a) (wb0 b))
    (gf_add (wb1 a) (wb1 b))
    (gf_add (wb2 a) (wb2 b))
    (gf_add (wb3 a) (wb3 b)).

Definition rot_word (w : aes_word) : aes_word :=
  mkWord (wb1 w) (wb2 w) (wb3 w) (wb0 w).

Definition sub_word (w : aes_word) : aes_word :=
  mkWord
    (sbox (wb0 w))
    (sbox (wb1 w))
    (sbox (wb2 w))
    (sbox (wb3 w)).

Definition inv_sub_word (w : aes_word) : aes_word :=
  mkWord
    (inv_sbox (wb0 w))
    (inv_sbox (wb1 w))
    (inv_sbox (wb2 w))
    (inv_sbox (wb3 w)).

Definition sub_bytes (s : aes_block) : aes_block :=
  mkBlock
    (sub_word (bc0 s))
    (sub_word (bc1 s))
    (sub_word (bc2 s))
    (sub_word (bc3 s)).

Definition inv_sub_bytes (s : aes_block) : aes_block :=
  mkBlock
    (inv_sub_word (bc0 s))
    (inv_sub_word (bc1 s))
    (inv_sub_word (bc2 s))
    (inv_sub_word (bc3 s)).

Definition shift_rows (s : aes_block) : aes_block :=
  mkBlock
    (mkWord (wb0 (bc0 s)) (wb1 (bc1 s)) (wb2 (bc2 s)) (wb3 (bc3 s)))
    (mkWord (wb0 (bc1 s)) (wb1 (bc2 s)) (wb2 (bc3 s)) (wb3 (bc0 s)))
    (mkWord (wb0 (bc2 s)) (wb1 (bc3 s)) (wb2 (bc0 s)) (wb3 (bc1 s)))
    (mkWord (wb0 (bc3 s)) (wb1 (bc0 s)) (wb2 (bc1 s)) (wb3 (bc2 s))).

Definition inv_shift_rows (s : aes_block) : aes_block :=
  mkBlock
    (mkWord (wb0 (bc0 s)) (wb1 (bc3 s)) (wb2 (bc2 s)) (wb3 (bc1 s)))
    (mkWord (wb0 (bc1 s)) (wb1 (bc0 s)) (wb2 (bc3 s)) (wb3 (bc2 s)))
    (mkWord (wb0 (bc2 s)) (wb1 (bc1 s)) (wb2 (bc0 s)) (wb3 (bc3 s)))
    (mkWord (wb0 (bc3 s)) (wb1 (bc2 s)) (wb2 (bc1 s)) (wb3 (bc0 s))).

Definition mix_columns (s : aes_block) : aes_block :=
  mkBlock
    (mix_word (bc0 s))
    (mix_word (bc1 s))
    (mix_word (bc2 s))
    (mix_word (bc3 s)).

Definition inv_mix_columns (s : aes_block) : aes_block :=
  mkBlock
    (inv_mix_word (bc0 s))
    (inv_mix_word (bc1 s))
    (inv_mix_word (bc2 s))
    (inv_mix_word (bc3 s)).

Definition add_round_key (s k : aes_block) : aes_block :=
  mkBlock
    (xor_word (bc0 s) (bc0 k))
    (xor_word (bc1 s) (bc1 k))
    (xor_word (bc2 s) (bc2 k))
    (xor_word (bc3 s) (bc3 k)).

(** FIPS 197 Section 5.2 AES-256 key expansion steps:
 *  - Even round keys (rk2, rk4, rk6, rk8, rk10, rk12, rk14; word index i mod 8 = 0):
 *    apply RotWord, SubWord, and Rcon to the last word of prev1.
 *  - Odd round keys (rk3, rk5, rk7, rk9, rk11, rk13; word index i mod 8 = 4):
 *    apply SubWord (no RotWord, no Rcon) to the last word of prev1.
 *)
Definition aes256_key_step_even (prev2 prev1 : aes_block) (rcon : Z) : aes_block :=
  let sw := sub_word (rot_word (bc3 prev1)) in
  let t  := mkWord (gf_add (wb0 sw) rcon) (wb1 sw) (wb2 sw) (wb3 sw) in
  let w0 := xor_word (bc0 prev2) t in
  let w1 := xor_word (bc1 prev2) w0 in
  let w2 := xor_word (bc2 prev2) w1 in
  let w3 := xor_word (bc3 prev2) w2 in
  mkBlock w0 w1 w2 w3.

Definition aes256_key_step_odd (prev2 prev1 : aes_block) : aes_block :=
  let t  := sub_word (bc3 prev1) in
  let w0 := xor_word (bc0 prev2) t in
  let w1 := xor_word (bc1 prev2) w0 in
  let w2 := xor_word (bc2 prev2) w1 in
  let w3 := xor_word (bc3 prev2) w2 in
  mkBlock w0 w1 w2 w3.

Definition aes256_expand_key (k : aes256_key) : aes256_round_keys :=
  let k0  := mkBlock (kw0 k) (kw1 k) (kw2 k) (kw3 k) in
  let k1  := mkBlock (kw4 k) (kw5 k) (kw6 k) (kw7 k) in
  let k2  := aes256_key_step_even k0  k1  (nth 0 aes256_rcon7 0) in
  let k3  := aes256_key_step_odd  k1  k2 in
  let k4  := aes256_key_step_even k2  k3  (nth 1 aes256_rcon7 0) in
  let k5  := aes256_key_step_odd  k3  k4 in
  let k6  := aes256_key_step_even k4  k5  (nth 2 aes256_rcon7 0) in
  let k7  := aes256_key_step_odd  k5  k6 in
  let k8  := aes256_key_step_even k6  k7  (nth 3 aes256_rcon7 0) in
  let k9  := aes256_key_step_odd  k7  k8 in
  let k10 := aes256_key_step_even k8  k9  (nth 4 aes256_rcon7 0) in
  let k11 := aes256_key_step_odd  k9  k10 in
  let k12 := aes256_key_step_even k10 k11 (nth 5 aes256_rcon7 0) in
  let k13 := aes256_key_step_odd  k11 k12 in
  let k14 := aes256_key_step_even k12 k13 (nth 6 aes256_rcon7 0) in
  mkRoundKeys256 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14.

Definition aes_round (s rk : aes_block) : aes_block :=
  add_round_key (mix_columns (shift_rows (sub_bytes s))) rk.

Definition aes_final_round (s rk : aes_block) : aes_block :=
  add_round_key (shift_rows (sub_bytes s)) rk.

Definition aes_inv_round (s rk : aes_block) : aes_block :=
  inv_mix_columns (add_round_key (inv_sub_bytes (inv_shift_rows s)) rk).

Definition aes_inv_final_round (s rk : aes_block) : aes_block :=
  add_round_key (inv_sub_bytes (inv_shift_rows s)) rk.

Definition aes256_encrypt_with_rk (pt : aes_block) (r : aes256_round_keys) : aes_block :=
  let s0  := add_round_key pt  (rk0 r)  in
  let s1  := aes_round s0  (rk1 r)  in
  let s2  := aes_round s1  (rk2 r)  in
  let s3  := aes_round s2  (rk3 r)  in
  let s4  := aes_round s3  (rk4 r)  in
  let s5  := aes_round s4  (rk5 r)  in
  let s6  := aes_round s5  (rk6 r)  in
  let s7  := aes_round s6  (rk7 r)  in
  let s8  := aes_round s7  (rk8 r)  in
  let s9  := aes_round s8  (rk9 r)  in
  let s10 := aes_round s9  (rk10 r) in
  let s11 := aes_round s10 (rk11 r) in
  let s12 := aes_round s11 (rk12 r) in
  let s13 := aes_round s12 (rk13 r) in
  aes_final_round s13 (rk14 r).

Definition aes256_decrypt_with_rk (ct : aes_block) (r : aes256_round_keys) : aes_block :=
  let s0  := add_round_key ct  (rk14 r) in
  let s1  := aes_inv_round s0  (rk13 r) in
  let s2  := aes_inv_round s1  (rk12 r) in
  let s3  := aes_inv_round s2  (rk11 r) in
  let s4  := aes_inv_round s3  (rk10 r) in
  let s5  := aes_inv_round s4  (rk9 r)  in
  let s6  := aes_inv_round s5  (rk8 r)  in
  let s7  := aes_inv_round s6  (rk7 r)  in
  let s8  := aes_inv_round s7  (rk6 r)  in
  let s9  := aes_inv_round s8  (rk5 r)  in
  let s10 := aes_inv_round s9  (rk4 r)  in
  let s11 := aes_inv_round s10 (rk3 r)  in
  let s12 := aes_inv_round s11 (rk2 r)  in
  let s13 := aes_inv_round s12 (rk1 r)  in
  aes_inv_final_round s13 (rk0 r).

Definition aes256_encrypt_block (pt : aes_block) (key : aes256_key) : aes_block :=
  aes256_encrypt_with_rk pt (aes256_expand_key key).

Definition aes256_decrypt_block (ct : aes_block) (key : aes256_key) : aes_block :=
  aes256_decrypt_with_rk ct (aes256_expand_key key).

(** Validity preservation lemmas. *)
Lemma xor_word_valid : forall a b : aes_word,
  valid_word a -> valid_word b -> valid_word (xor_word a b).
Proof.
  intros [a0 a1 a2 a3] [b0 b1 b2 b3] [Ha0 [Ha1 [Ha2 Ha3]]] [Hb0 [Hb1 [Hb2 Hb3]]].
  unfold xor_word, valid_word; simpl.
  split; [| split; [| split]]; apply gf_add_bound; assumption.
Qed.

Lemma rot_word_valid : forall w : aes_word,
  valid_word w -> valid_word (rot_word w).
Proof.
  intros [b0 b1 b2 b3] [H0 [H1 [H2 H3]]].
  unfold rot_word, valid_word; simpl. split; [| split; [| split]]; assumption.
Qed.

Lemma sub_word_valid : forall w : aes_word,
  valid_word w -> valid_word (sub_word w).
Proof.
  intros [b0 b1 b2 b3] [H0 [H1 [H2 H3]]].
  unfold sub_word, valid_word; simpl.
  split; [| split; [| split]]; apply sbox_bound; assumption.
Qed.

Lemma inv_sub_word_valid : forall w : aes_word,
  valid_word w -> valid_word (inv_sub_word w).
Proof.
  intros [b0 b1 b2 b3] [H0 [H1 [H2 H3]]].
  unfold inv_sub_word, valid_word; simpl.
  split; [| split; [| split]]; apply inv_sbox_bound; assumption.
Qed.

Lemma sub_bytes_valid : forall s : aes_block,
  valid_block s -> valid_block (sub_bytes s).
Proof.
  intros [c0 c1 c2 c3] [H0 [H1 [H2 H3]]].
  unfold sub_bytes, valid_block; simpl.
  split; [| split; [| split]]; apply sub_word_valid; assumption.
Qed.

Lemma inv_sub_bytes_valid : forall s : aes_block,
  valid_block s -> valid_block (inv_sub_bytes s).
Proof.
  intros [c0 c1 c2 c3] [H0 [H1 [H2 H3]]].
  unfold inv_sub_bytes, valid_block; simpl.
  split; [| split; [| split]]; apply inv_sub_word_valid; assumption.
Qed.

Lemma shift_rows_valid : forall s : aes_block,
  valid_block s -> valid_block (shift_rows s).
Proof.
  intros [[a0 a1 a2 a3] [b0 b1 b2 b3] [c0 c1 c2 c3] [d0 d1 d2 d3]]
         [[Ha0 [Ha1 [Ha2 Ha3]]] [[Hb0 [Hb1 [Hb2 Hb3]]]
          [[Hc0 [Hc1 [Hc2 Hc3]]] [Hd0 [Hd1 [Hd2 Hd3]]]]]].
  unfold shift_rows, valid_block, valid_word; simpl.
  split; [| split; [| split]]; (split; [| split; [| split]]); assumption.
Qed.

Lemma inv_shift_rows_valid : forall s : aes_block,
  valid_block s -> valid_block (inv_shift_rows s).
Proof.
  intros [[a0 a1 a2 a3] [b0 b1 b2 b3] [c0 c1 c2 c3] [d0 d1 d2 d3]]
         [[Ha0 [Ha1 [Ha2 Ha3]]] [[Hb0 [Hb1 [Hb2 Hb3]]]
          [[Hc0 [Hc1 [Hc2 Hc3]]] [Hd0 [Hd1 [Hd2 Hd3]]]]]].
  unfold inv_shift_rows, valid_block, valid_word; simpl.
  split; [| split; [| split]]; (split; [| split; [| split]]); assumption.
Qed.

Lemma mix_columns_valid : forall s : aes_block,
  valid_block s -> valid_block (mix_columns s).
Proof.
  intros [c0 c1 c2 c3] [H0 [H1 [H2 H3]]].
  unfold mix_columns, valid_block; simpl.
  split; [| split; [| split]]; apply mix_word_valid; assumption.
Qed.

Lemma inv_mix_columns_valid : forall s : aes_block,
  valid_block s -> valid_block (inv_mix_columns s).
Proof.
  intros [c0 c1 c2 c3] [H0 [H1 [H2 H3]]].
  unfold inv_mix_columns, valid_block; simpl.
  split; [| split; [| split]]; apply inv_mix_word_valid; assumption.
Qed.

Lemma add_round_key_valid : forall s k : aes_block,
  valid_block s -> valid_block k -> valid_block (add_round_key s k).
Proof.
  intros [s0 s1 s2 s3] [k0 k1 k2 k3] [Hs0 [Hs1 [Hs2 Hs3]]] [Hk0 [Hk1 [Hk2 Hk3]]].
  unfold add_round_key, valid_block; simpl.
  split; [| split; [| split]]; apply xor_word_valid; assumption.
Qed.

Lemma aes256_key_step_even_valid : forall prev2 prev1 : aes_block, forall rcon : Z,
  valid_block prev2 -> valid_block prev1 -> valid_byte rcon ->
  valid_block (aes256_key_step_even prev2 prev1 rcon).
Proof.
  intros [a0 a1 a2 a3] [b0 b1 b2 b3] rcon [Ha0 [Ha1 [Ha2 Ha3]]] [Hb0 [Hb1 [Hb2 Hb3]]] Hr.
  unfold aes256_key_step_even; simpl.
  pose proof (sub_word_valid (rot_word b3) (rot_word_valid b3 Hb3)) as [Hs0 [Hs1 [Hs2 Hs3]]].
  assert (Ht : valid_word (mkWord (gf_add (wb0 (sub_word (rot_word b3))) rcon)
                                  (wb1 (sub_word (rot_word b3)))
                                  (wb2 (sub_word (rot_word b3)))
                                  (wb3 (sub_word (rot_word b3))))).
  { unfold valid_word; simpl; split; [| split; [| split]];
      [apply gf_add_bound; assumption | assumption | assumption | assumption]. }
  pose proof (xor_word_valid a0 _ Ha0 Ht) as Hw0.
  pose proof (xor_word_valid a1 _ Ha1 Hw0) as Hw1.
  pose proof (xor_word_valid a2 _ Ha2 Hw1) as Hw2.
  pose proof (xor_word_valid a3 _ Ha3 Hw2) as Hw3.
  unfold valid_block; simpl; split; [| split; [| split]]; assumption.
Qed.

Lemma aes256_key_step_odd_valid : forall prev2 prev1 : aes_block,
  valid_block prev2 -> valid_block prev1 ->
  valid_block (aes256_key_step_odd prev2 prev1).
Proof.
  intros [a0 a1 a2 a3] [b0 b1 b2 b3] [Ha0 [Ha1 [Ha2 Ha3]]] [Hb0 [Hb1 [Hb2 Hb3]]].
  unfold aes256_key_step_odd; simpl.
  pose proof (sub_word_valid b3 Hb3) as Ht.
  pose proof (xor_word_valid a0 _ Ha0 Ht) as Hw0.
  pose proof (xor_word_valid a1 _ Ha1 Hw0) as Hw1.
  pose proof (xor_word_valid a2 _ Ha2 Hw1) as Hw2.
  pose proof (xor_word_valid a3 _ Ha3 Hw2) as Hw3.
  unfold valid_block; simpl; split; [| split; [| split]]; assumption.
Qed.

Lemma aes256_expand_key_valid : forall k : aes256_key,
  valid_key256 k -> valid_round_keys (aes256_expand_key k).
Proof.
  intros [w0 w1 w2 w3 w4 w5 w6 w7] [H0 [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]]].
  unfold aes256_expand_key, valid_round_keys; simpl.
  set (k0  := mkBlock w0 w1 w2 w3).
  set (k1  := mkBlock w4 w5 w6 w7).
  set (k2  := aes256_key_step_even k0  k1  0x01).
  set (k3  := aes256_key_step_odd  k1  k2).
  set (k4  := aes256_key_step_even k2  k3  0x02).
  set (k5  := aes256_key_step_odd  k3  k4).
  set (k6  := aes256_key_step_even k4  k5  0x04).
  set (k7  := aes256_key_step_odd  k5  k6).
  set (k8  := aes256_key_step_even k6  k7  0x08).
  set (k9  := aes256_key_step_odd  k7  k8).
  set (k10 := aes256_key_step_even k8  k9  0x10).
  set (k11 := aes256_key_step_odd  k9  k10).
  set (k12 := aes256_key_step_even k10 k11 0x20).
  set (k13 := aes256_key_step_odd  k11 k12).
  set (k14 := aes256_key_step_even k12 k13 0x40).
  assert (Hk0  : valid_block k0)  by (unfold k0, valid_block; simpl; auto).
  assert (Hk1  : valid_block k1)  by (unfold k1, valid_block; simpl; auto).
  assert (Hk2  : valid_block k2)  by (apply aes256_key_step_even_valid; [exact Hk0  | exact Hk1  | unfold valid_byte; lia]).
  assert (Hk3  : valid_block k3)  by (apply aes256_key_step_odd_valid;  [exact Hk1  | exact Hk2]).
  assert (Hk4  : valid_block k4)  by (apply aes256_key_step_even_valid; [exact Hk2  | exact Hk3  | unfold valid_byte; lia]).
  assert (Hk5  : valid_block k5)  by (apply aes256_key_step_odd_valid;  [exact Hk3  | exact Hk4]).
  assert (Hk6  : valid_block k6)  by (apply aes256_key_step_even_valid; [exact Hk4  | exact Hk5  | unfold valid_byte; lia]).
  assert (Hk7  : valid_block k7)  by (apply aes256_key_step_odd_valid;  [exact Hk5  | exact Hk6]).
  assert (Hk8  : valid_block k8)  by (apply aes256_key_step_even_valid; [exact Hk6  | exact Hk7  | unfold valid_byte; lia]).
  assert (Hk9  : valid_block k9)  by (apply aes256_key_step_odd_valid;  [exact Hk7  | exact Hk8]).
  assert (Hk10 : valid_block k10) by (apply aes256_key_step_even_valid; [exact Hk8  | exact Hk9  | unfold valid_byte; lia]).
  assert (Hk11 : valid_block k11) by (apply aes256_key_step_odd_valid;  [exact Hk9  | exact Hk10]).
  assert (Hk12 : valid_block k12) by (apply aes256_key_step_even_valid; [exact Hk10 | exact Hk11 | unfold valid_byte; lia]).
  assert (Hk13 : valid_block k13) by (apply aes256_key_step_odd_valid;  [exact Hk11 | exact Hk12]).
  assert (Hk14 : valid_block k14) by (apply aes256_key_step_even_valid; [exact Hk12 | exact Hk13 | unfold valid_byte; lia]).
  repeat (split; [assumption |]); exact Hk14.
Qed.

Lemma aes_round_valid : forall s rk : aes_block,
  valid_block s -> valid_block rk -> valid_block (aes_round s rk).
Proof.
  intros s rk Hs Hrk. unfold aes_round.
  apply add_round_key_valid; [apply mix_columns_valid, shift_rows_valid, sub_bytes_valid; exact Hs | exact Hrk].
Qed.

Lemma aes_final_round_valid : forall s rk : aes_block,
  valid_block s -> valid_block rk -> valid_block (aes_final_round s rk).
Proof.
  intros s rk Hs Hrk. unfold aes_final_round.
  apply add_round_key_valid; [apply shift_rows_valid, sub_bytes_valid; exact Hs | exact Hrk].
Qed.

Lemma aes_inv_round_valid : forall s rk : aes_block,
  valid_block s -> valid_block rk -> valid_block (aes_inv_round s rk).
Proof.
  intros s rk Hs Hrk. unfold aes_inv_round.
  apply inv_mix_columns_valid, add_round_key_valid;
    [apply inv_sub_bytes_valid, inv_shift_rows_valid; exact Hs | exact Hrk].
Qed.

Lemma aes_inv_final_round_valid : forall s rk : aes_block,
  valid_block s -> valid_block rk -> valid_block (aes_inv_final_round s rk).
Proof.
  intros s rk Hs Hrk. unfold aes_inv_final_round.
  apply add_round_key_valid; [apply inv_sub_bytes_valid, inv_shift_rows_valid; exact Hs | exact Hrk].
Qed.

Lemma aes256_encrypt_with_rk_valid : forall pt r,
  valid_block pt -> valid_round_keys r -> valid_block (aes256_encrypt_with_rk pt r).
Proof.
  intros pt r Hpt [H0 [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 H14]]]]]]]]]]]]]].
  unfold aes256_encrypt_with_rk.
  apply aes_final_round_valid; [| exact H14].
  repeat (apply aes_round_valid; [| assumption]).
  apply add_round_key_valid; assumption.
Qed.

Lemma aes256_encrypt_block_valid : forall pt key,
  valid_block pt -> valid_key256 key -> valid_block (aes256_encrypt_block pt key).
Proof.
  intros pt key Hpt Hk.
  apply aes256_encrypt_with_rk_valid; [exact Hpt | apply aes256_expand_key_valid; exact Hk].
Qed.

(** Component-level invertibility theorems. *)
Lemma xor_word_cancel : forall a b : aes_word,
  xor_word (xor_word a b) b = a.
Proof.
  intros [a0 a1 a2 a3] [b0 b1 b2 b3].
  unfold xor_word; simpl.
  rewrite !gf_add_cancel. reflexivity.
Qed.

Theorem add_round_key_involutive : forall s k : aes_block,
  add_round_key (add_round_key s k) k = s.
Proof.
  intros [s0 s1 s2 s3] [k0 k1 k2 k3].
  unfold add_round_key; simpl.
  rewrite !xor_word_cancel. reflexivity.
Qed.

Theorem inv_sub_bytes_sub_bytes_id : forall s : aes_block,
  valid_block s -> inv_sub_bytes (sub_bytes s) = s.
Proof.
  intros [[a0 a1 a2 a3] [b0 b1 b2 b3] [c0 c1 c2 c3] [d0 d1 d2 d3]]
         [[Ha0 [Ha1 [Ha2 Ha3]]] [[Hb0 [Hb1 [Hb2 Hb3]]]
          [[Hc0 [Hc1 [Hc2 Hc3]]] [Hd0 [Hd1 [Hd2 Hd3]]]]]].
  unfold inv_sub_bytes, sub_bytes, inv_sub_word, sub_word; simpl.
  rewrite !inv_sbox_sbox_id; try assumption. reflexivity.
Qed.

Theorem sub_bytes_inv_sub_bytes_id : forall s : aes_block,
  valid_block s -> sub_bytes (inv_sub_bytes s) = s.
Proof.
  intros [[a0 a1 a2 a3] [b0 b1 b2 b3] [c0 c1 c2 c3] [d0 d1 d2 d3]]
         [[Ha0 [Ha1 [Ha2 Ha3]]] [[Hb0 [Hb1 [Hb2 Hb3]]]
          [[Hc0 [Hc1 [Hc2 Hc3]]] [Hd0 [Hd1 [Hd2 Hd3]]]]]].
  unfold sub_bytes, inv_sub_bytes, sub_word, inv_sub_word; simpl.
  rewrite !sbox_inv_sbox_id; try assumption. reflexivity.
Qed.

Theorem inv_shift_rows_shift_rows_id : forall s : aes_block,
  inv_shift_rows (shift_rows s) = s.
Proof.
  intros [[a0 a1 a2 a3] [b0 b1 b2 b3] [c0 c1 c2 c3] [d0 d1 d2 d3]].
  reflexivity.
Qed.

Theorem shift_rows_inv_shift_rows_id : forall s : aes_block,
  shift_rows (inv_shift_rows s) = s.
Proof.
  intros [[a0 a1 a2 a3] [b0 b1 b2 b3] [c0 c1 c2 c3] [d0 d1 d2 d3]].
  reflexivity.
Qed.

Theorem inv_mix_columns_mix_columns_id : forall s : aes_block,
  valid_block s -> inv_mix_columns (mix_columns s) = s.
Proof.
  intros [c0 c1 c2 c3] [H0 [H1 [H2 H3]]].
  unfold inv_mix_columns, mix_columns; simpl.
  rewrite !inv_mix_word_mix_word_id; try assumption. reflexivity.
Qed.

Theorem mix_columns_inv_mix_columns_id : forall s : aes_block,
  valid_block s -> mix_columns (inv_mix_columns s) = s.
Proof.
  intros [c0 c1 c2 c3] [H0 [H1 [H2 H3]]].
  unfold mix_columns, inv_mix_columns; simpl.
  rewrite !mix_word_inv_mix_word_id; try assumption. reflexivity.
Qed.

Lemma inv_round_cancels_round : forall s rk : aes_block,
  valid_block s -> valid_block rk ->
  aes_inv_round (shift_rows (sub_bytes (aes_round s rk))) rk = shift_rows (sub_bytes s).
Proof.
  intros s rk Hs Hrk.
  unfold aes_inv_round, aes_round.
  pose proof (shift_rows_valid _ (sub_bytes_valid _ Hs)) as Hsr.
  pose proof (add_round_key_valid _ _ (mix_columns_valid _ Hsr) Hrk) as Hmid.
  rewrite inv_shift_rows_shift_rows_id.
  rewrite (inv_sub_bytes_sub_bytes_id _ Hmid).
  rewrite add_round_key_involutive.
  rewrite (inv_mix_columns_mix_columns_id _ Hsr).
  reflexivity.
Qed.

Lemma round_cancels_inv_round : forall s rk : aes_block,
  valid_block s -> valid_block rk ->
  aes_round (inv_sub_bytes (inv_shift_rows (aes_inv_round s rk))) rk =
  inv_sub_bytes (inv_shift_rows s).
Proof.
  intros s rk Hs Hrk.
  unfold aes_round, aes_inv_round.
  pose proof (inv_sub_bytes_valid _ (inv_shift_rows_valid _ Hs)) as His.
  pose proof (add_round_key_valid _ _ His Hrk) as Hark.
  pose proof (inv_mix_columns_valid _ Hark) as Himc.
  rewrite (sub_bytes_inv_sub_bytes_id _ (inv_shift_rows_valid _ Himc)).
  rewrite shift_rows_inv_shift_rows_id.
  rewrite (mix_columns_inv_mix_columns_id _ Hark).
  rewrite add_round_key_involutive.
  reflexivity.
Qed.

(** Universal 14-round invertibility over arbitrary valid round keys. *)
Theorem aes256_decrypt_encrypt_rk_id : forall pt r,
  valid_block pt -> valid_round_keys r ->
  aes256_decrypt_with_rk (aes256_encrypt_with_rk pt r) r = pt.
Proof.
  intros pt r Hpt [Hk0 [Hk1 [Hk2 [Hk3 [Hk4 [Hk5 [Hk6 [Hk7 [Hk8 [Hk9 [Hk10 [Hk11 [Hk12 [Hk13 Hk14]]]]]]]]]]]]]].
  unfold aes256_decrypt_with_rk, aes256_encrypt_with_rk.
  set (s0  := add_round_key pt (rk0 r)).
  set (s1  := aes_round s0  (rk1 r)).
  set (s2  := aes_round s1  (rk2 r)).
  set (s3  := aes_round s2  (rk3 r)).
  set (s4  := aes_round s3  (rk4 r)).
  set (s5  := aes_round s4  (rk5 r)).
  set (s6  := aes_round s5  (rk6 r)).
  set (s7  := aes_round s6  (rk7 r)).
  set (s8  := aes_round s7  (rk8 r)).
  set (s9  := aes_round s8  (rk9 r)).
  set (s10 := aes_round s9  (rk10 r)).
  set (s11 := aes_round s10 (rk11 r)).
  set (s12 := aes_round s11 (rk12 r)).
  assert (Hs0  : valid_block s0)  by (apply add_round_key_valid; assumption).
  assert (Hs1  : valid_block s1)  by (apply aes_round_valid; assumption).
  assert (Hs2  : valid_block s2)  by (apply aes_round_valid; assumption).
  assert (Hs3  : valid_block s3)  by (apply aes_round_valid; assumption).
  assert (Hs4  : valid_block s4)  by (apply aes_round_valid; assumption).
  assert (Hs5  : valid_block s5)  by (apply aes_round_valid; assumption).
  assert (Hs6  : valid_block s6)  by (apply aes_round_valid; assumption).
  assert (Hs7  : valid_block s7)  by (apply aes_round_valid; assumption).
  assert (Hs8  : valid_block s8)  by (apply aes_round_valid; assumption).
  assert (Hs9  : valid_block s9)  by (apply aes_round_valid; assumption).
  assert (Hs10 : valid_block s10) by (apply aes_round_valid; assumption).
  assert (Hs11 : valid_block s11) by (apply aes_round_valid; assumption).
  assert (Hs12 : valid_block s12) by (apply aes_round_valid; assumption).
  unfold aes_final_round.
  rewrite add_round_key_involutive.
  rewrite (inv_round_cancels_round s12 (rk13 r) Hs12 Hk13).
  unfold s12. rewrite (inv_round_cancels_round s11 (rk12 r) Hs11 Hk12).
  unfold s11. rewrite (inv_round_cancels_round s10 (rk11 r) Hs10 Hk11).
  unfold s10. rewrite (inv_round_cancels_round s9  (rk10 r) Hs9  Hk10).
  unfold s9.  rewrite (inv_round_cancels_round s8  (rk9 r)  Hs8  Hk9).
  unfold s8.  rewrite (inv_round_cancels_round s7  (rk8 r)  Hs7  Hk8).
  unfold s7.  rewrite (inv_round_cancels_round s6  (rk7 r)  Hs6  Hk7).
  unfold s6.  rewrite (inv_round_cancels_round s5  (rk6 r)  Hs5  Hk6).
  unfold s5.  rewrite (inv_round_cancels_round s4  (rk5 r)  Hs4  Hk5).
  unfold s4.  rewrite (inv_round_cancels_round s3  (rk4 r)  Hs3  Hk4).
  unfold s3.  rewrite (inv_round_cancels_round s2  (rk3 r)  Hs2  Hk3).
  unfold s2.  rewrite (inv_round_cancels_round s1  (rk2 r)  Hs1  Hk2).
  unfold s1.  rewrite (inv_round_cancels_round s0  (rk1 r)  Hs0  Hk1).
  unfold aes_inv_final_round.
  rewrite inv_shift_rows_shift_rows_id.
  rewrite (inv_sub_bytes_sub_bytes_id s0 Hs0).
  unfold s0.
  rewrite add_round_key_involutive.
  reflexivity.
Qed.

Theorem aes256_encrypt_decrypt_rk_id : forall ct r,
  valid_block ct -> valid_round_keys r ->
  aes256_encrypt_with_rk (aes256_decrypt_with_rk ct r) r = ct.
Proof.
  intros ct r Hct [Hk0 [Hk1 [Hk2 [Hk3 [Hk4 [Hk5 [Hk6 [Hk7 [Hk8 [Hk9 [Hk10 [Hk11 [Hk12 [Hk13 Hk14]]]]]]]]]]]]]].
  unfold aes256_encrypt_with_rk, aes256_decrypt_with_rk.
  set (t0  := add_round_key ct (rk14 r)).
  set (t1  := aes_inv_round t0  (rk13 r)).
  set (t2  := aes_inv_round t1  (rk12 r)).
  set (t3  := aes_inv_round t2  (rk11 r)).
  set (t4  := aes_inv_round t3  (rk10 r)).
  set (t5  := aes_inv_round t4  (rk9 r)).
  set (t6  := aes_inv_round t5  (rk8 r)).
  set (t7  := aes_inv_round t6  (rk7 r)).
  set (t8  := aes_inv_round t7  (rk6 r)).
  set (t9  := aes_inv_round t8  (rk5 r)).
  set (t10 := aes_inv_round t9  (rk4 r)).
  set (t11 := aes_inv_round t10 (rk3 r)).
  set (t12 := aes_inv_round t11 (rk2 r)).
  assert (Ht0  : valid_block t0)  by (apply add_round_key_valid; assumption).
  assert (Ht1  : valid_block t1)  by (apply aes_inv_round_valid; assumption).
  assert (Ht2  : valid_block t2)  by (apply aes_inv_round_valid; assumption).
  assert (Ht3  : valid_block t3)  by (apply aes_inv_round_valid; assumption).
  assert (Ht4  : valid_block t4)  by (apply aes_inv_round_valid; assumption).
  assert (Ht5  : valid_block t5)  by (apply aes_inv_round_valid; assumption).
  assert (Ht6  : valid_block t6)  by (apply aes_inv_round_valid; assumption).
  assert (Ht7  : valid_block t7)  by (apply aes_inv_round_valid; assumption).
  assert (Ht8  : valid_block t8)  by (apply aes_inv_round_valid; assumption).
  assert (Ht9  : valid_block t9)  by (apply aes_inv_round_valid; assumption).
  assert (Ht10 : valid_block t10) by (apply aes_inv_round_valid; assumption).
  assert (Ht11 : valid_block t11) by (apply aes_inv_round_valid; assumption).
  assert (Ht12 : valid_block t12) by (apply aes_inv_round_valid; assumption).
  unfold aes_inv_final_round.
  rewrite add_round_key_involutive.
  rewrite (round_cancels_inv_round t12 (rk1 r)  Ht12 Hk1).
  unfold t12. rewrite (round_cancels_inv_round t11 (rk2 r)  Ht11 Hk2).
  unfold t11. rewrite (round_cancels_inv_round t10 (rk3 r)  Ht10 Hk3).
  unfold t10. rewrite (round_cancels_inv_round t9  (rk4 r)  Ht9  Hk4).
  unfold t9.  rewrite (round_cancels_inv_round t8  (rk5 r)  Ht8  Hk5).
  unfold t8.  rewrite (round_cancels_inv_round t7  (rk6 r)  Ht7  Hk6).
  unfold t7.  rewrite (round_cancels_inv_round t6  (rk7 r)  Ht6  Hk7).
  unfold t6.  rewrite (round_cancels_inv_round t5  (rk8 r)  Ht5  Hk8).
  unfold t5.  rewrite (round_cancels_inv_round t4  (rk9 r)  Ht4  Hk9).
  unfold t4.  rewrite (round_cancels_inv_round t3  (rk10 r) Ht3  Hk10).
  unfold t3.  rewrite (round_cancels_inv_round t2  (rk11 r) Ht2  Hk11).
  unfold t2.  rewrite (round_cancels_inv_round t1  (rk12 r) Ht1  Hk12).
  unfold t1.  rewrite (round_cancels_inv_round t0  (rk13 r) Ht0  Hk13).
  unfold aes_final_round.
  rewrite (sub_bytes_inv_sub_bytes_id _ (inv_shift_rows_valid t0 Ht0)).
  rewrite shift_rows_inv_shift_rows_id.
  unfold t0.
  rewrite add_round_key_involutive.
  reflexivity.
Qed.

(** Headline Theorems: Universal AES-256 Invertibility over all 2^384 (block, key256) pairs. *)
Theorem aes256_decrypt_encrypt_id : forall pt : aes_block, forall key : aes256_key,
  valid_block pt -> valid_key256 key ->
  aes256_decrypt_block (aes256_encrypt_block pt key) key = pt.
Proof.
  intros pt key Hpt Hk.
  unfold aes256_decrypt_block, aes256_encrypt_block.
  apply aes256_decrypt_encrypt_rk_id; [exact Hpt | apply aes256_expand_key_valid; exact Hk].
Qed.

Theorem aes256_encrypt_decrypt_id : forall ct : aes_block, forall key : aes256_key,
  valid_block ct -> valid_key256 key ->
  aes256_encrypt_block (aes256_decrypt_block ct key) key = ct.
Proof.
  intros ct key Hct Hk.
  unfold aes256_encrypt_block, aes256_decrypt_block.
  apply aes256_encrypt_decrypt_rk_id; [exact Hct | apply aes256_expand_key_valid; exact Hk].
Qed.

(** * FIPS 197 Appendix C.3 and NIST SP 800-38A Section F.1.5 KAT Theorems *)

Definition fips197_c3_key : aes256_key :=
  key256_of_bytes
    0x00 0x01 0x02 0x03 0x04 0x05 0x06 0x07 0x08 0x09 0x0a 0x0b 0x0c 0x0d 0x0e 0x0f
    0x10 0x11 0x12 0x13 0x14 0x15 0x16 0x17 0x18 0x19 0x1a 0x1b 0x1c 0x1d 0x1e 0x1f.

Definition fips197_c3_pt : aes_block :=
  block_of_bytes
    0x00 0x11 0x22 0x33 0x44 0x55 0x66 0x77 0x88 0x99 0xaa 0xbb 0xcc 0xdd 0xee 0xff.

Definition fips197_c3_ct : aes_block :=
  block_of_bytes
    0x8e 0xa2 0xb7 0xca 0x51 0x67 0x45 0xbf 0xea 0xfc 0x49 0x90 0x4b 0x49 0x60 0x89.

Theorem fips197_appendix_c3_encrypt :
  aes256_encrypt_block fips197_c3_pt fips197_c3_key = fips197_c3_ct.
Proof. vm_compute. reflexivity. Qed.

Theorem fips197_appendix_c3_decrypt :
  aes256_decrypt_block fips197_c3_ct fips197_c3_key = fips197_c3_pt.
Proof. vm_compute. reflexivity. Qed.

Definition sp800_38a_key : aes256_key :=
  key256_of_bytes
    0x60 0x3d 0xeb 0x10 0x15 0xca 0x71 0xbe 0x2b 0x73 0xae 0xf0 0x85 0x7d 0x77 0x81
    0x1f 0x35 0x2c 0x07 0x3b 0x61 0x08 0xd7 0x2d 0x98 0x10 0xa3 0x09 0x14 0xdf 0xf4.

Definition sp800_38a_b1_pt : aes_block :=
  block_of_bytes
    0x6b 0xc1 0xbe 0xe2 0x2e 0x40 0x9f 0x96 0xe9 0x3d 0x7e 0x11 0x73 0x93 0x17 0x2a.

Definition sp800_38a_b1_ct : aes_block :=
  block_of_bytes
    0xf3 0xee 0xd1 0xbd 0xb5 0xd2 0xa0 0x3c 0x06 0x4b 0x5a 0x7e 0x3d 0xb1 0x81 0xf8.

Definition sp800_38a_b4_pt : aes_block :=
  block_of_bytes
    0xf6 0x9f 0x24 0x45 0xdf 0x4f 0x9b 0x17 0xad 0x2b 0x41 0x7b 0xe6 0x6c 0x37 0x10.

Definition sp800_38a_b4_ct : aes_block :=
  block_of_bytes
    0x23 0x30 0x4b 0x7a 0x39 0xf9 0xf3 0xff 0x06 0x7d 0x8d 0x8f 0x9e 0x24 0xec 0xc7.

Theorem sp800_38a_f15_blk1_encrypt :
  aes256_encrypt_block sp800_38a_b1_pt sp800_38a_key = sp800_38a_b1_ct.
Proof. vm_compute. reflexivity. Qed.

Theorem sp800_38a_f15_blk1_decrypt :
  aes256_decrypt_block sp800_38a_b1_ct sp800_38a_key = sp800_38a_b1_pt.
Proof. vm_compute. reflexivity. Qed.

Theorem sp800_38a_f15_blk4_encrypt :
  aes256_encrypt_block sp800_38a_b4_pt sp800_38a_key = sp800_38a_b4_ct.
Proof. vm_compute. reflexivity. Qed.

Theorem sp800_38a_f15_blk4_decrypt :
  aes256_decrypt_block sp800_38a_b4_ct sp800_38a_key = sp800_38a_b4_pt.
Proof. vm_compute. reflexivity. Qed.

Definition acvp_zero_key : aes256_key :=
  key256_of_bytes
    0x00 0x00 0x00 0x00 0x00 0x00 0x00 0x00 0x00 0x00 0x00 0x00 0x00 0x00 0x00 0x00
    0x00 0x00 0x00 0x00 0x00 0x00 0x00 0x00 0x00 0x00 0x00 0x00 0x00 0x00 0x00 0x00.

Definition acvp_tg9_tc635_pt : aes_block :=
  block_of_bytes
    0x01 0x47 0x30 0xf8 0x0a 0xc6 0x25 0xfe 0x84 0xf0 0x26 0xc6 0x0b 0xfd 0x54 0x7d.

Definition acvp_tg9_tc635_ct : aes_block :=
  block_of_bytes
    0x5c 0x9d 0x84 0x4e 0xd4 0x6f 0x98 0x85 0x08 0x5e 0x5d 0x6a 0x4f 0x94 0xc7 0xd7.

Theorem acvp_ecb256_tg9_tc635_encrypt :
  aes256_encrypt_block acvp_tg9_tc635_pt acvp_zero_key = acvp_tg9_tc635_ct.
Proof. vm_compute. reflexivity. Qed.
