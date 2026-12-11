(** * AES-128 Pure Functional Specification and End-to-End Invertibility (FIPS-197 Section 5)
 *
 * Pure Rocq 9.2 mirror of:
 *   - NSA Foundation Cryptol: algorithms/AES/{Types,KeyExpansion,Cipher,Main,Tests}.cry
 *     (tag spark-v1.0, commit 502c5b393ad70b2116eefef75a6d201e5c4b0fcb)
 *   - Closed ACSL specification: c/aes128_spec.h
 *
 * Proves:
 *   1. aes128_decrypt (aes128_encrypt pt key) key = pt  for all 2^256 (pt, key) pairs
 *   2. aes128_encrypt (aes128_decrypt ct key) key = ct  for all 2^256 (ct, key) pairs
 *   3. Exact FIPS-197 Appendix B, Appendix C.1, and Foundation AES128Example theorems.
 *)

From Stdlib Require Import ZArith Bool List Lia.
From Aes128Verified Require Import Gf256 AesSboxProof.
Import ListNotations.
Open Scope Z_scope.

(** Helper constructor from 16 column-major bytes matching Foundation Block. *)
Definition block_of_bytes
  (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Z) : aes_block :=
  mkBlock
    (mkWord b0 b1 b2 b3)
    (mkWord b4 b5 b6 b7)
    (mkWord b8 b9 b10 b11)
    (mkWord b12 b13 b14 b15).

(** Round constants for AES-128 rounds 1..10 (FIPS-197 Section 5.2, Foundation Rcon). *)
Definition rcon_10 : list Z :=
  [0x01; 0x02; 0x04; 0x08; 0x10; 0x20; 0x40; 0x80; 0x1b; 0x36].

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
    (sbox_table (wb0 w))
    (sbox_table (wb1 w))
    (sbox_table (wb2 w))
    (sbox_table (wb3 w)).

Definition inv_sub_word (w : aes_word) : aes_word :=
  mkWord
    (inv_sbox_table (wb0 w))
    (inv_sbox_table (wb1 w))
    (inv_sbox_table (wb2 w))
    (inv_sbox_table (wb3 w)).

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

Definition key_step (k : aes_block) (rcon : Z) : aes_block :=
  let sw := sub_word (rot_word (bc3 k)) in
  let t  := mkWord (gf_add (wb0 sw) rcon) (wb1 sw) (wb2 sw) (wb3 sw) in
  let w0 := xor_word (bc0 k) t in
  let w1 := xor_word (bc1 k) w0 in
  let w2 := xor_word (bc2 k) w1 in
  let w3 := xor_word (bc3 k) w2 in
  mkBlock w0 w1 w2 w3.

Definition aes_round (s rk : aes_block) : aes_block :=
  add_round_key (mix_columns (shift_rows (sub_bytes s))) rk.

Definition aes_final_round (s rk : aes_block) : aes_block :=
  add_round_key (shift_rows (sub_bytes s)) rk.

Definition aes_inv_round (s rk : aes_block) : aes_block :=
  inv_mix_columns (add_round_key (inv_sub_bytes (inv_shift_rows s)) rk).

Definition aes_inv_final_round (s rk : aes_block) : aes_block :=
  add_round_key (inv_sub_bytes (inv_shift_rows s)) rk.

Definition aes128_encrypt (pt key : aes_block) : aes_block :=
  let k0  := key in
  let k1  := key_step k0 0x01 in
  let k2  := key_step k1 0x02 in
  let k3  := key_step k2 0x04 in
  let k4  := key_step k3 0x08 in
  let k5  := key_step k4 0x10 in
  let k6  := key_step k5 0x20 in
  let k7  := key_step k6 0x40 in
  let k8  := key_step k7 0x80 in
  let k9  := key_step k8 0x1b in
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

Definition aes128_decrypt (ct key : aes_block) : aes_block :=
  let k0  := key in
  let k1  := key_step k0 0x01 in
  let k2  := key_step k1 0x02 in
  let k3  := key_step k2 0x04 in
  let k4  := key_step k3 0x08 in
  let k5  := key_step k4 0x10 in
  let k6  := key_step k5 0x20 in
  let k7  := key_step k6 0x40 in
  let k8  := key_step k7 0x80 in
  let k9  := key_step k8 0x1b in
  let k10 := key_step k9 0x36 in
  let s0  := add_round_key ct k10 in
  let s1  := aes_inv_round s0 k9 in
  let s2  := aes_inv_round s1 k8 in
  let s3  := aes_inv_round s2 k7 in
  let s4  := aes_inv_round s3 k6 in
  let s5  := aes_inv_round s4 k5 in
  let s6  := aes_inv_round s5 k4 in
  let s7  := aes_inv_round s6 k3 in
  let s8  := aes_inv_round s7 k2 in
  let s9  := aes_inv_round s8 k1 in
  aes_inv_final_round s9 k0.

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

Lemma key_step_valid : forall k : aes_block, forall rcon : Z,
  valid_block k -> valid_byte rcon -> valid_block (key_step k rcon).
Proof.
  intros [c0 c1 c2 c3] rcon [H0 [H1 [H2 H3]]] Hr.
  unfold key_step; simpl.
  pose proof (sub_word_valid (rot_word c3) (rot_word_valid c3 H3)) as Hsw.
  destruct Hsw as [Hs0 [Hs1 [Hs2 Hs3]]].
  assert (Ht : valid_word (mkWord (gf_add (wb0 (sub_word (rot_word c3))) rcon)
                                  (wb1 (sub_word (rot_word c3)))
                                  (wb2 (sub_word (rot_word c3)))
                                  (wb3 (sub_word (rot_word c3))))).
  { unfold valid_word; simpl; split; [| split; [| split]];
      [apply gf_add_bound; assumption | assumption | assumption | assumption]. }
  pose proof (xor_word_valid c0 _ H0 Ht) as Hw0.
  pose proof (xor_word_valid c1 _ H1 Hw0) as Hw1.
  pose proof (xor_word_valid c2 _ H2 Hw1) as Hw2.
  pose proof (xor_word_valid c3 _ H3 Hw2) as Hw3.
  unfold valid_block; simpl; split; [| split; [| split]]; assumption.
Qed.

Lemma aes_round_valid : forall s rk : aes_block,
  valid_block s -> valid_block rk -> valid_block (aes_round s rk).
Proof.
  intros s rk Hs Hrk. unfold aes_round.
  apply add_round_key_valid; [apply mix_columns_valid, shift_rows_valid, sub_bytes_valid; exact Hs | exact Hrk].
Qed.

Lemma aes_inv_round_valid : forall s rk : aes_block,
  valid_block s -> valid_block rk -> valid_block (aes_inv_round s rk).
Proof.
  intros s rk Hs Hrk. unfold aes_inv_round.
  apply inv_mix_columns_valid, add_round_key_valid;
    [apply inv_sub_bytes_valid, inv_shift_rows_valid; exact Hs | exact Hrk].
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

(** Single-round cancellation lemmas connecting Cipher and InvCipher. *)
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

(** Headline Theorem 1: End-to-End Invertibility Decrypt(Encrypt(pt, key), key) = pt
 *  over all 2^256 (plaintext, key) pairs. *)
Theorem aes128_decrypt_encrypt_id : forall pt key : aes_block,
  valid_block pt -> valid_block key ->
  aes128_decrypt (aes128_encrypt pt key) key = pt.
Proof.
  intros pt key Hpt Hk0.
  unfold aes128_decrypt, aes128_encrypt.
  set (k1  := key_step key 0x01).
  set (k2  := key_step k1  0x02).
  set (k3  := key_step k2  0x04).
  set (k4  := key_step k3  0x08).
  set (k5  := key_step k4  0x10).
  set (k6  := key_step k5  0x20).
  set (k7  := key_step k6  0x40).
  set (k8  := key_step k7  0x80).
  set (k9  := key_step k8  0x1b).
  set (k10 := key_step k9  0x36).
  assert (Hk1  : valid_block k1)  by (apply key_step_valid; [exact Hk0 | unfold valid_byte; lia]).
  assert (Hk2  : valid_block k2)  by (apply key_step_valid; [exact Hk1 | unfold valid_byte; lia]).
  assert (Hk3  : valid_block k3)  by (apply key_step_valid; [exact Hk2 | unfold valid_byte; lia]).
  assert (Hk4  : valid_block k4)  by (apply key_step_valid; [exact Hk3 | unfold valid_byte; lia]).
  assert (Hk5  : valid_block k5)  by (apply key_step_valid; [exact Hk4 | unfold valid_byte; lia]).
  assert (Hk6  : valid_block k6)  by (apply key_step_valid; [exact Hk5 | unfold valid_byte; lia]).
  assert (Hk7  : valid_block k7)  by (apply key_step_valid; [exact Hk6 | unfold valid_byte; lia]).
  assert (Hk8  : valid_block k8)  by (apply key_step_valid; [exact Hk7 | unfold valid_byte; lia]).
  assert (Hk9  : valid_block k9)  by (apply key_step_valid; [exact Hk8 | unfold valid_byte; lia]).
  set (s0 := add_round_key pt key).
  set (s1 := aes_round s0 k1).
  set (s2 := aes_round s1 k2).
  set (s3 := aes_round s2 k3).
  set (s4 := aes_round s3 k4).
  set (s5 := aes_round s4 k5).
  set (s6 := aes_round s5 k6).
  set (s7 := aes_round s6 k7).
  set (s8 := aes_round s7 k8).
  assert (Hs0 : valid_block s0) by (apply add_round_key_valid; assumption).
  assert (Hs1 : valid_block s1) by (apply aes_round_valid; assumption).
  assert (Hs2 : valid_block s2) by (apply aes_round_valid; assumption).
  assert (Hs3 : valid_block s3) by (apply aes_round_valid; assumption).
  assert (Hs4 : valid_block s4) by (apply aes_round_valid; assumption).
  assert (Hs5 : valid_block s5) by (apply aes_round_valid; assumption).
  assert (Hs6 : valid_block s6) by (apply aes_round_valid; assumption).
  assert (Hs7 : valid_block s7) by (apply aes_round_valid; assumption).
  assert (Hs8 : valid_block s8) by (apply aes_round_valid; assumption).
  unfold aes_final_round.
  rewrite add_round_key_involutive.
  rewrite (inv_round_cancels_round s8 k9 Hs8 Hk9).
  unfold s8. rewrite (inv_round_cancels_round s7 k8 Hs7 Hk8).
  unfold s7. rewrite (inv_round_cancels_round s6 k7 Hs6 Hk7).
  unfold s6. rewrite (inv_round_cancels_round s5 k6 Hs5 Hk6).
  unfold s5. rewrite (inv_round_cancels_round s4 k5 Hs4 Hk5).
  unfold s4. rewrite (inv_round_cancels_round s3 k4 Hs3 Hk4).
  unfold s3. rewrite (inv_round_cancels_round s2 k3 Hs2 Hk3).
  unfold s2. rewrite (inv_round_cancels_round s1 k2 Hs1 Hk2).
  unfold s1. rewrite (inv_round_cancels_round s0 k1 Hs0 Hk1).
  unfold aes_inv_final_round.
  rewrite inv_shift_rows_shift_rows_id.
  rewrite (inv_sub_bytes_sub_bytes_id s0 Hs0).
  unfold s0.
  rewrite add_round_key_involutive.
  reflexivity.
Qed.

(** Headline Theorem 2: Dual End-to-End Invertibility Encrypt(Decrypt(ct, key), key) = ct
 *  over all 2^256 (ciphertext, key) pairs. *)
Theorem aes128_encrypt_decrypt_id : forall ct key : aes_block,
  valid_block ct -> valid_block key ->
  aes128_encrypt (aes128_decrypt ct key) key = ct.
Proof.
  intros ct key Hct Hk0.
  unfold aes128_encrypt, aes128_decrypt.
  set (k1  := key_step key 0x01).
  set (k2  := key_step k1  0x02).
  set (k3  := key_step k2  0x04).
  set (k4  := key_step k3  0x08).
  set (k5  := key_step k4  0x10).
  set (k6  := key_step k5  0x20).
  set (k7  := key_step k6  0x40).
  set (k8  := key_step k7  0x80).
  set (k9  := key_step k8  0x1b).
  set (k10 := key_step k9  0x36).
  assert (Hk1  : valid_block k1)  by (apply key_step_valid; [exact Hk0 | unfold valid_byte; lia]).
  assert (Hk2  : valid_block k2)  by (apply key_step_valid; [exact Hk1 | unfold valid_byte; lia]).
  assert (Hk3  : valid_block k3)  by (apply key_step_valid; [exact Hk2 | unfold valid_byte; lia]).
  assert (Hk4  : valid_block k4)  by (apply key_step_valid; [exact Hk3 | unfold valid_byte; lia]).
  assert (Hk5  : valid_block k5)  by (apply key_step_valid; [exact Hk4 | unfold valid_byte; lia]).
  assert (Hk6  : valid_block k6)  by (apply key_step_valid; [exact Hk5 | unfold valid_byte; lia]).
  assert (Hk7  : valid_block k7)  by (apply key_step_valid; [exact Hk6 | unfold valid_byte; lia]).
  assert (Hk8  : valid_block k8)  by (apply key_step_valid; [exact Hk7 | unfold valid_byte; lia]).
  assert (Hk9  : valid_block k9)  by (apply key_step_valid; [exact Hk8 | unfold valid_byte; lia]).
  assert (Hk10 : valid_block k10) by (apply key_step_valid; [exact Hk9 | unfold valid_byte; lia]).
  set (t0 := add_round_key ct k10).
  set (t1 := aes_inv_round t0 k9).
  set (t2 := aes_inv_round t1 k8).
  set (t3 := aes_inv_round t2 k7).
  set (t4 := aes_inv_round t3 k6).
  set (t5 := aes_inv_round t4 k5).
  set (t6 := aes_inv_round t5 k4).
  set (t7 := aes_inv_round t6 k3).
  set (t8 := aes_inv_round t7 k2).
  assert (Ht0 : valid_block t0) by (apply add_round_key_valid; assumption).
  assert (Ht1 : valid_block t1) by (apply aes_inv_round_valid; assumption).
  assert (Ht2 : valid_block t2) by (apply aes_inv_round_valid; assumption).
  assert (Ht3 : valid_block t3) by (apply aes_inv_round_valid; assumption).
  assert (Ht4 : valid_block t4) by (apply aes_inv_round_valid; assumption).
  assert (Ht5 : valid_block t5) by (apply aes_inv_round_valid; assumption).
  assert (Ht6 : valid_block t6) by (apply aes_inv_round_valid; assumption).
  assert (Ht7 : valid_block t7) by (apply aes_inv_round_valid; assumption).
  assert (Ht8 : valid_block t8) by (apply aes_inv_round_valid; assumption).
  unfold aes_inv_final_round.
  rewrite add_round_key_involutive.
  rewrite (round_cancels_inv_round t8 k1 Ht8 Hk1).
  unfold t8. rewrite (round_cancels_inv_round t7 k2 Ht7 Hk2).
  unfold t7. rewrite (round_cancels_inv_round t6 k3 Ht6 Hk3).
  unfold t6. rewrite (round_cancels_inv_round t5 k4 Ht5 Hk4).
  unfold t5. rewrite (round_cancels_inv_round t4 k5 Ht4 Hk5).
  unfold t4. rewrite (round_cancels_inv_round t3 k6 Ht3 Hk6).
  unfold t3. rewrite (round_cancels_inv_round t2 k7 Ht2 Hk7).
  unfold t2. rewrite (round_cancels_inv_round t1 k8 Ht1 Hk8).
  unfold t1. rewrite (round_cancels_inv_round t0 k9 Ht0 Hk9).
  unfold aes_final_round.
  rewrite (sub_bytes_inv_sub_bytes_id _ (inv_shift_rows_valid t0 Ht0)).
  rewrite shift_rows_inv_shift_rows_id.
  unfold t0.
  rewrite add_round_key_involutive.
  reflexivity.
Qed.

(** FIPS-197 Appendix B Test Vector (also Foundation Tests.cry CipherExample). *)
Definition fips_app_b_pt : aes_block :=
  block_of_bytes 0x32 0x43 0xf6 0xa8 0x88 0x5a 0x30 0x8d
                 0x31 0x31 0x98 0xa2 0xe0 0x37 0x07 0x34.
Definition fips_app_b_key : aes_block :=
  block_of_bytes 0x2b 0x7e 0x15 0x16 0x28 0xae 0xd2 0xa6
                 0xab 0xf7 0x15 0x88 0x09 0xcf 0x4f 0x3c.
Definition fips_app_b_ct : aes_block :=
  block_of_bytes 0x39 0x25 0x84 0x1d 0x02 0xdc 0x09 0xfb
                 0xdc 0x11 0x85 0x97 0x19 0x6a 0x0b 0x32.

Theorem fips197_appendix_b_encrypt :
  aes128_encrypt fips_app_b_pt fips_app_b_key = fips_app_b_ct.
Proof. vm_compute. reflexivity. Qed.

Theorem fips197_appendix_b_decrypt :
  aes128_decrypt fips_app_b_ct fips_app_b_key = fips_app_b_pt.
Proof. vm_compute. reflexivity. Qed.

(** FIPS-197 Appendix C.1 AES-128 Test Vector. *)
Definition fips_app_c1_pt : aes_block :=
  block_of_bytes 0x00 0x11 0x22 0x33 0x44 0x55 0x66 0x77
                 0x88 0x99 0xaa 0xbb 0xcc 0xdd 0xee 0xff.
Definition fips_app_c1_key : aes_block :=
  block_of_bytes 0x00 0x01 0x02 0x03 0x04 0x05 0x06 0x07
                 0x08 0x09 0x0a 0x0b 0x0c 0x0d 0x0e 0x0f.
Definition fips_app_c1_ct : aes_block :=
  block_of_bytes 0x69 0xc4 0xe0 0xd8 0x6a 0x7b 0x04 0x30
                 0xd8 0xcd 0xb7 0x80 0x70 0xb4 0xc5 0x5a.

Theorem fips197_appendix_c1_encrypt :
  aes128_encrypt fips_app_c1_pt fips_app_c1_key = fips_app_c1_ct.
Proof. vm_compute. reflexivity. Qed.

Theorem fips197_appendix_c1_decrypt :
  aes128_decrypt fips_app_c1_ct fips_app_c1_key = fips_app_c1_pt.
Proof. vm_compute. reflexivity. Qed.

(** Foundation Tests.cry AES128Example (NIST SP 800-38A F.1.1 Block 1). *)
Definition foundation_ex1_pt : aes_block :=
  block_of_bytes 0x6b 0xc1 0xbe 0xe2 0x2e 0x40 0x9f 0x96
                 0xe9 0x3d 0x7e 0x11 0x73 0x93 0x17 0x2a.
Definition foundation_ex1_ct : aes_block :=
  block_of_bytes 0x3a 0xd7 0x7b 0xb4 0x0d 0x7a 0x36 0x60
                 0xa8 0x9e 0xca 0xf3 0x24 0x66 0xef 0x97.

Theorem foundation_aes128_example_b1_encrypt :
  aes128_encrypt foundation_ex1_pt fips_app_b_key = foundation_ex1_ct.
Proof. vm_compute. reflexivity. Qed.

Theorem foundation_aes128_example_b1_decrypt :
  aes128_decrypt foundation_ex1_ct fips_app_b_key = foundation_ex1_pt.
Proof. vm_compute. reflexivity. Qed.
