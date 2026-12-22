(** * NIST SP 800-38D AES-256-GCM and RFC 8446 Section 5.2/5.3/5.4 TLS 1.3 (0x1302)
 *
 * Pure functional Rocq 9.2 specification and universal correctness/security
 * theorems for:
 *   - SP 800-38D derive_j0 (96-bit and general IVs), gctr, gcm_seal, gcm_open
 *   - RFC 8446 Section 5.2/5.3/5.4 tls13_nonce, tls13_aad, tls13_record_protect,
 *     tls13_record_unprotect
 *   - Universal theorems:
 *       * gcm_open_seal_id
 *       * gcm_open_rejects_forged_tag
 *       * tls13_nonce_injective
 *       * tls13_unprotect_protect_id
 *       * tls13_unprotect_rejects_all_zero_inner
 *       * tls13_protect_rejects_seq_exhausted
 *       * tls13_unprotect_rejects_seq_exhausted
 *   - Official NIST ACVP AES-256-GCM KATs (96-bit IV, non-96-bit IV, inc32
 *     wraparound) and RFC 8446 TLS 1.3 0x1302 KATs wired to Case Study #6 keys.
 *)

From Stdlib Require Import ZArith Bool List Lia.
From Aes256GcmVerified Require Import Gf256 Aes256Spec Gf128Ghash.
Import ListNotations.
Open Scope Z_scope.

(** * Byte-List Encoding, Conversion, and XOR Utilities *)

Fixpoint bytes_to_Z_be_acc (acc : Z) (bs : list Z) {struct bs} : Z :=
  match bs with
  | [] => acc
  | b :: rest => bytes_to_Z_be_acc (Z.lor (Z.shiftl acc 8) (Z.land b 255)) rest
  end.

Definition bytes_to_Z_be (bs : list Z) : Z := bytes_to_Z_be_acc 0 bs.

Definition u128_to_bytes (x : Z) : list Z :=
  [ Z.land (Z.shiftr x 120) 255; Z.land (Z.shiftr x 112) 255;
    Z.land (Z.shiftr x 104) 255; Z.land (Z.shiftr x 96)  255;
    Z.land (Z.shiftr x 88)  255; Z.land (Z.shiftr x 80)  255;
    Z.land (Z.shiftr x 72)  255; Z.land (Z.shiftr x 64)  255;
    Z.land (Z.shiftr x 56)  255; Z.land (Z.shiftr x 48)  255;
    Z.land (Z.shiftr x 40)  255; Z.land (Z.shiftr x 32)  255;
    Z.land (Z.shiftr x 24)  255; Z.land (Z.shiftr x 16)  255;
    Z.land (Z.shiftr x 8)   255; Z.land x                255 ].

Definition u64_to_bytes_be (x : Z) : list Z :=
  [ Z.land (Z.shiftr x 56) 255; Z.land (Z.shiftr x 48) 255;
    Z.land (Z.shiftr x 40) 255; Z.land (Z.shiftr x 32) 255;
    Z.land (Z.shiftr x 24) 255; Z.land (Z.shiftr x 16) 255;
    Z.land (Z.shiftr x 8)  255; Z.land x               255 ].

Definition u128_to_block (x : Z) : aes_block :=
  block_of_bytes
    (Z.land (Z.shiftr x 120) 255) (Z.land (Z.shiftr x 112) 255)
    (Z.land (Z.shiftr x 104) 255) (Z.land (Z.shiftr x 96)  255)
    (Z.land (Z.shiftr x 88)  255) (Z.land (Z.shiftr x 80)  255)
    (Z.land (Z.shiftr x 72)  255) (Z.land (Z.shiftr x 64)  255)
    (Z.land (Z.shiftr x 56)  255) (Z.land (Z.shiftr x 48)  255)
    (Z.land (Z.shiftr x 40)  255) (Z.land (Z.shiftr x 32)  255)
    (Z.land (Z.shiftr x 24)  255) (Z.land (Z.shiftr x 16)  255)
    (Z.land (Z.shiftr x 8)   255) (Z.land x                255).

Definition block_to_u128 (b : aes_block) : Z :=
  bytes_to_Z_be
    [ wb0 (bc0 b); wb1 (bc0 b); wb2 (bc0 b); wb3 (bc0 b);
      wb0 (bc1 b); wb1 (bc1 b); wb2 (bc1 b); wb3 (bc1 b);
      wb0 (bc2 b); wb1 (bc2 b); wb2 (bc2 b); wb3 (bc2 b);
      wb0 (bc3 b); wb1 (bc3 b); wb2 (bc3 b); wb3 (bc3 b) ].

Definition aes256_encrypt_u128 (rks : aes256_round_keys) (x : Z) : Z :=
  block_to_u128 (aes256_encrypt_with_rk (u128_to_block x) rks).

Fixpoint xor_bytes (a b : list Z) : list Z :=
  match a, b with
  | x :: xs, y :: ys => Z.lxor x y :: xor_bytes xs ys
  | _, _ => []
  end.

Lemma xor_bytes_length : forall a b,
  (length a <= length b)%nat -> length (xor_bytes a b) = length a.
Proof.
  induction a as [| x xs IH]; intros [| y ys] Hlen; simpl in *; try lia; try reflexivity.
  f_equal; apply IH; lia.
Qed.

Lemma xor_bytes_comm : forall a b, xor_bytes a b = xor_bytes b a.
Proof.
  induction a as [| x xs IH]; intros [| y ys]; simpl; try reflexivity.
  rewrite Z.lxor_comm, IH. reflexivity.
Qed.

Lemma xor_bytes_involutive : forall a b,
  (length a <= length b)%nat -> xor_bytes (xor_bytes a b) b = a.
Proof.
  induction a as [| x xs IH]; intros [| y ys] Hlen; simpl in *; try lia; try reflexivity.
  rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r, IH by lia. reflexivity.
Qed.

Fixpoint bytes_eqb (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => Z.eqb x y && bytes_eqb xs ys
  | _, _ => false
  end.

Lemma bytes_eqb_eq : forall a b, bytes_eqb a b = true <-> a = b.
Proof.
  induction a as [| x xs IH]; intros [| y ys]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - rewrite andb_true_iff, Z.eqb_eq, IH in H. destruct H as [-> ->]. reflexivity.
  - inversion H; subst. rewrite andb_true_iff, Z.eqb_eq, IH. split; reflexivity.
Qed.

Lemma bytes_eqb_refl : forall a, bytes_eqb a a = true.
Proof. intro a. apply bytes_eqb_eq. reflexivity. Qed.

Lemma bytes_to_Z_u64_id : forall s : Z,
  valid_u64 s -> bytes_to_Z_be (u64_to_bytes_be s) = s.
Proof.
  intros s Hs.
  unfold bytes_to_Z_be, u64_to_bytes_be; cbn [bytes_to_Z_be_acc].
  apply Z.bits_inj'; intros k Hk.
  assert (Hbyte : forall v b, 0 <= b ->
    Z.testbit (Z.land v 255) b = if b <? 8 then Z.testbit v b else false).
  { intros v b Hb. change 255 with (Z.ones 8). rewrite Z.land_spec.
    destruct (Z.ltb_spec b 8) as [Hlt | Hge].
    - rewrite Z.ones_spec_low by lia. apply andb_true_r.
    - rewrite Z.ones_spec_high by lia. apply andb_false_r. }
  assert (Hstep : forall acc x b, 0 <= b ->
    Z.testbit (Z.lor (Z.shiftl acc 8) (Z.land (Z.land x 255) 255)) b =
    if b <? 8 then Z.testbit x b else Z.testbit acc (b - 8)).
  { intros acc x b Hb.
    rewrite Z.lor_spec, Z.shiftl_spec, !Hbyte by lia.
    destruct (Z.ltb_spec b 8) as [Hlt | Hge].
    - rewrite Z.testbit_neg_r by lia. reflexivity.
    - rewrite orb_false_r. reflexivity. }
  rewrite !Hstep by lia.
  destruct (Z.ltb_spec k 8); [reflexivity |].
  rewrite Hstep by lia. destruct (Z.ltb_spec (k - 8) 8); [rewrite Z.shiftr_spec by lia; f_equal; lia |].
  rewrite Hstep by lia. destruct (Z.ltb_spec (k - 8 - 8) 8); [rewrite Z.shiftr_spec by lia; f_equal; lia |].
  rewrite Hstep by lia. destruct (Z.ltb_spec (k - 8 - 8 - 8) 8); [rewrite Z.shiftr_spec by lia; f_equal; lia |].
  rewrite Hstep by lia. destruct (Z.ltb_spec (k - 8 - 8 - 8 - 8) 8); [rewrite Z.shiftr_spec by lia; f_equal; lia |].
  rewrite Hstep by lia. destruct (Z.ltb_spec (k - 8 - 8 - 8 - 8 - 8) 8); [rewrite Z.shiftr_spec by lia; f_equal; lia |].
  rewrite Hstep by lia. destruct (Z.ltb_spec (k - 8 - 8 - 8 - 8 - 8 - 8) 8); [rewrite Z.shiftr_spec by lia; f_equal; lia |].
  rewrite Hstep by lia. destruct (Z.ltb_spec (k - 8 - 8 - 8 - 8 - 8 - 8 - 8) 8); [rewrite Z.shiftr_spec by lia; f_equal; lia |].
  rewrite Z.bits_0. symmetry. apply (valid_u64_testbit_hi s k Hs ltac:(lia)).
Qed.

(** * SP 800-38D Block Padding, J0 Derivation, GCTR, GCM Seal, and GCM Open *)

Fixpoint pad_to_blocks_aux (fuel : nat) (bs : list Z) : list Z :=
  match fuel, bs with
  | O, _ => []
  | _, [] => []
  | S fuel', _ =>
      let chunk := firstn 16 bs in
      let rest := skipn 16 bs in
      let blk := chunk ++ repeat 0 (16 - length chunk) in
      bytes_to_Z_be blk :: pad_to_blocks_aux fuel' rest
  end.

Definition pad_to_blocks (bs : list Z) : list Z :=
  pad_to_blocks_aux (length bs) bs.

Definition derive_j0 (H : Z) (iv : list Z) : Z :=
  if Nat.eqb (length iv) 12 then
    Z.lor (Z.shiftl (bytes_to_Z_be iv) 32) 1
  else
    let len_blk := Z.land (Z.of_nat (length iv) * 8) mask64 in
    ghash_blocks H (pad_to_blocks iv ++ [len_blk]).

Fixpoint gctr_aux (fuel : nat) (rks : aes256_round_keys) (cb : Z) (x : list Z) : list Z :=
  match fuel, x with
  | O, _ => []
  | _, [] => []
  | S fuel', _ =>
      let chunk := firstn 16 x in
      let rest := skipn 16 x in
      let ks := u128_to_bytes (aes256_encrypt_u128 rks cb) in
      xor_bytes chunk ks ++ gctr_aux fuel' rks (inc32_u128 cb) rest
  end.

Definition gctr_with_rk (rks : aes256_round_keys) (icb : Z) (x : list Z) : list Z :=
  gctr_aux (length x) rks icb x.

Definition gctr (key : aes256_key) (icb : Z) (x : list Z) : list Z :=
  gctr_with_rk (aes256_expand_key key) icb x.

Definition gcm_len_block (aad_len ct_len : nat) : Z :=
  Z.lor (Z.shiftl (Z.land (Z.of_nat aad_len * 8) mask64) 64)
        (Z.land (Z.of_nat ct_len * 8) mask64).

Definition gcm_ghash_input (aad ct : list Z) : list Z :=
  pad_to_blocks aad ++ pad_to_blocks ct ++ [gcm_len_block (length aad) (length ct)].

Definition gcm_compute_tag_with_rk (rks : aes256_round_keys) (H j0 : Z) (aad ct : list Z) : list Z :=
  let s := ghash_blocks H (gcm_ghash_input aad ct) in
  let ek_j0 := aes256_encrypt_u128 rks j0 in
  u128_to_bytes (Z.lxor s ek_j0).

Definition gcm_seal (key : aes256_key) (iv aad pt : list Z) : list Z * list Z :=
  let rks := aes256_expand_key key in
  let H := aes256_encrypt_u128 rks 0 in
  let j0 := derive_j0 H iv in
  let ct := gctr_with_rk rks (inc32_u128 j0) pt in
  let tag := gcm_compute_tag_with_rk rks H j0 aad ct in
  (ct, tag).

Definition gcm_open (key : aes256_key) (iv aad ct tag : list Z) : option (list Z) :=
  if Nat.eqb (length iv) 0 || negb (Nat.eqb (length tag) 16) then None
  else
    let rks := aes256_expand_key key in
    let H := aes256_encrypt_u128 rks 0 in
    let j0 := derive_j0 H iv in
    let expected_tag := gcm_compute_tag_with_rk rks H j0 aad ct in
    if bytes_eqb expected_tag tag then
      Some (gctr_with_rk rks (inc32_u128 j0) ct)
    else None.

Lemma u128_to_bytes_length : forall x : Z, length (u128_to_bytes x) = 16%nat.
Proof. intro x. reflexivity. Qed.

Lemma gcm_compute_tag_with_rk_length : forall rks H j0 aad ct,
  length (gcm_compute_tag_with_rk rks H j0 aad ct) = 16%nat.
Proof. intros. unfold gcm_compute_tag_with_rk. apply u128_to_bytes_length. Qed.

Lemma gctr_aux_S_cons : forall fuel rks cb b xs,
  gctr_aux (S fuel) rks cb (b :: xs) =
  xor_bytes (firstn 16 (b :: xs)) (u128_to_bytes (aes256_encrypt_u128 rks cb)) ++
  gctr_aux fuel rks (inc32_u128 cb) (skipn 16 (b :: xs)).
Proof. reflexivity. Qed.

(** GCTR length preservation and exact involutivity. *)
Lemma gctr_aux_length : forall fuel rks cb x,
  (length x <= fuel)%nat -> length (gctr_aux fuel rks cb x) = length x.
Proof.
  induction fuel as [| fuel' IH]; intros rks cb x Hlen.
  - destruct x; [reflexivity | simpl in Hlen; lia].
  - destruct x as [| b xs]; [reflexivity |].
    rewrite gctr_aux_S_cons, length_app.
    assert (Hch_le : (length (firstn 16 (b :: xs)) <= length (u128_to_bytes (aes256_encrypt_u128 rks cb)))%nat).
    { rewrite u128_to_bytes_length, length_firstn. lia. }
    rewrite xor_bytes_length by exact Hch_le.
    rewrite IH.
    + rewrite length_firstn, length_skipn. lia.
    + rewrite length_skipn. cbn [length] in *. lia.
Qed.

Lemma gctr_with_rk_length : forall rks icb x,
  length (gctr_with_rk rks icb x) = length x.
Proof.
  intros rks icb x. unfold gctr_with_rk. apply gctr_aux_length; lia.
Qed.

Lemma gctr_aux_involutive : forall fuel rks cb x,
  (length x <= fuel)%nat ->
  gctr_aux fuel rks cb (gctr_aux fuel rks cb x) = x.
Proof.
  induction fuel as [| fuel' IH]; intros rks cb x Hlen.
  - destruct x; [reflexivity | simpl in Hlen; lia].
  - destruct x as [| b xs]; [reflexivity |].
    rewrite gctr_aux_S_cons.
    set (x0 := b :: xs) in *.
    set (chunk := firstn 16 x0).
    set (rest := skipn 16 x0).
    set (ks := u128_to_bytes (aes256_encrypt_u128 rks cb)).
    set (y_head := xor_bytes chunk ks).
    set (y_tail := gctr_aux fuel' rks (inc32_u128 cb) rest).
    assert (Hch_len : length chunk = Nat.min 16 (length x0)) by (unfold chunk; apply length_firstn).
    assert (Hks_len : length ks = 16%nat) by (unfold ks; apply u128_to_bytes_length).
    assert (Hyh_len : length y_head = length chunk) by (unfold y_head; apply xor_bytes_length; lia).
    assert (Hrest_len : length rest = (length x0 - 16)%nat) by (unfold rest; apply length_skipn).
    assert (Hnonempty : y_head ++ y_tail <> []).
    { intro Heq. apply app_eq_nil in Heq as [Hyh _].
      assert (length y_head = 0%nat) by (rewrite Hyh; reflexivity).
      unfold x0 in Hch_len; cbn [length] in Hch_len; lia. }
    destruct (y_head ++ y_tail) as [| y0 ys] eqn:Hy; [contradiction |].
    rewrite gctr_aux_S_cons, <- Hy.
    assert (Hf16 : firstn 16 (y_head ++ y_tail) = y_head).
    { destruct (le_lt_dec 16 (length x0)) as [Hge16 | Hlt16].
      - rewrite firstn_app, Hyh_len, Hch_len.
        replace (Nat.min 16 (length x0)) with 16%nat by lia.
        replace (16 - 16)%nat with 0%nat by lia.
        rewrite firstn_all2 by lia. cbn [firstn]; apply app_nil_r.
      - assert (Hrest_nil : rest = []) by (apply length_zero_iff_nil; lia).
        assert (Hyt_nil : y_tail = []) by (unfold y_tail; rewrite Hrest_nil; destruct fuel'; reflexivity).
        rewrite Hyt_nil, app_nil_r. apply firstn_all2; lia. }
    assert (Hs16 : skipn 16 (y_head ++ y_tail) = y_tail).
    { destruct (le_lt_dec 16 (length x0)) as [Hge16 | Hlt16].
      - rewrite skipn_app, Hyh_len, Hch_len.
        replace (Nat.min 16 (length x0)) with 16%nat by lia.
        replace (16 - 16)%nat with 0%nat by lia.
        rewrite skipn_all2 by lia. reflexivity.
      - assert (Hrest_nil : rest = []) by (apply length_zero_iff_nil; lia).
        assert (Hyt_nil : y_tail = []) by (unfold y_tail; rewrite Hrest_nil; destruct fuel'; reflexivity).
        rewrite Hyt_nil, app_nil_r. apply skipn_all2; lia. }
    rewrite Hf16, Hs16.
    fold ks.
    unfold y_head, y_tail.
    rewrite xor_bytes_involutive by lia.
    rewrite IH by (rewrite Hrest_len; unfold x0 in *; cbn [length] in *; lia).
    unfold chunk, rest. apply firstn_skipn.
Qed.

Theorem gctr_with_rk_involutive : forall rks icb x,
  gctr_with_rk rks icb (gctr_with_rk rks icb x) = x.
Proof.
  intros rks icb x. unfold gctr_with_rk.
  rewrite gctr_aux_length by lia.
  apply gctr_aux_involutive; lia.
Qed.

(** Headline Theorem: Universal AES-256-GCM Seal-Open Identity. *)
Theorem gcm_open_seal_id : forall key iv aad pt ct tag,
  (length iv > 0)%nat ->
  gcm_seal key iv aad pt = (ct, tag) ->
  gcm_open key iv aad ct tag = Some pt.
Proof.
  intros key iv aad pt ct tag Hiv Hseal.
  unfold gcm_seal in Hseal. inversion Hseal; subst; clear Hseal.
  unfold gcm_open.
  destruct (Nat.eqb (length iv) 0) eqn:Hiv0.
  - apply Nat.eqb_eq in Hiv0; lia.
  - cbn [orb].
    rewrite gcm_compute_tag_with_rk_length. cbn [Nat.eqb negb].
    rewrite bytes_eqb_refl.
    f_equal. apply gctr_with_rk_involutive.
Qed.

(** Headline Theorem: Universal AES-256-GCM Forged-Tag Rejection. *)
Theorem gcm_open_rejects_forged_tag : forall key iv aad ct tag,
  let rks := aes256_expand_key key in
  let H := aes256_encrypt_u128 rks 0 in
  let j0 := derive_j0 H iv in
  tag <> gcm_compute_tag_with_rk rks H j0 aad ct ->
  gcm_open key iv aad ct tag = None.
Proof.
  intros key iv aad ct tag rks H j0 Hne.
  unfold gcm_open.
  destruct (Nat.eqb (length iv) 0 || negb (Nat.eqb (length tag) 16)); [reflexivity |].
  fold rks H j0.
  destruct (bytes_eqb (gcm_compute_tag_with_rk rks H j0 aad ct) tag) eqn:Heq; [| reflexivity].
  apply bytes_eqb_eq in Heq. symmetry in Heq. contradiction.
Qed.

(** * RFC 8446 Section 5.2 / 5.3 / 5.4 TLS 1.3 (0x1302) Record Protection *)

Definition tls13_max_seq : Z := 0xFFFFFFFFFFFFFFFF.
Definition tls13_max_plaintext_bytes : nat := 16384%nat.
Definition tls13_max_inner_plaintext_bytes : nat := 16385%nat.
Definition tls13_max_ciphertext_bytes : nat := 16640%nat.
Definition tls13_max_gcm_encrypted_record_bytes : nat :=
  (tls13_max_inner_plaintext_bytes + 16)%nat. (* 16401 <= 16640 *)

Definition tls13_nonce (iv : list Z) (seq : Z) : list Z :=
  xor_bytes iv ([0; 0; 0; 0] ++ u64_to_bytes_be seq).

Definition tls13_aad (enc_len : nat) : list Z :=
  [ 0x17; 0x03; 0x03; Z.land (Z.shiftr (Z.of_nat enc_len) 8) 255; Z.land (Z.of_nat enc_len) 255 ].

Fixpoint strip_leading_zeros (rev_bs : list Z) (pad : nat) : option (list Z * Z * nat) :=
  match rev_bs with
  | [] => None
  | b :: rest =>
      if Z.eqb b 0 then strip_leading_zeros rest (S pad)
      else Some (rev rest, b, pad)
  end.

Definition tls13_strip_padding (inner : list Z) : option (list Z * Z * nat) :=
  strip_leading_zeros (rev inner) 0.

Definition tls13_record_protect
  (key : aes256_key) (iv : list Z) (seq : Z)
  (content : list Z) (content_type : Z) (pad_len : nat)
  : option (list Z * list Z * list Z * Z) :=
  if negb (Nat.eqb (length iv) 12) ||
     (seq <? 0) || (tls13_max_seq <=? seq) ||
     (content_type <=? 0) || (255 <? content_type) then None
  else
    let inner := content ++ [content_type] ++ repeat 0 pad_len in
    let enc_len := (length inner + 16)%nat in
    if (tls13_max_gcm_encrypted_record_bytes <? enc_len)%nat then None
    else
      let aad := tls13_aad enc_len in
      let nonce := tls13_nonce iv seq in
      let '(ct, tag) := gcm_seal key nonce aad inner in
      Some (aad, nonce, ct ++ tag, seq + 1).

Definition tls13_record_unprotect
  (key : aes256_key) (iv : list Z) (seq : Z)
  (aad encrypted_record : list Z)
  : option (list Z * Z * nat * Z) :=
  if negb (Nat.eqb (length iv) 12) ||
     (seq <? 0) || (tls13_max_seq <=? seq) ||
     negb (Nat.eqb (length aad) 5) ||
     (length encrypted_record <? 17)%nat ||
     (tls13_max_gcm_encrypted_record_bytes <? length encrypted_record)%nat then None
  else
    if negb (bytes_eqb aad (tls13_aad (length encrypted_record))) then None
    else
      let nonce := tls13_nonce iv seq in
      let ct_len := (length encrypted_record - 16)%nat in
      let ct := firstn ct_len encrypted_record in
      let tag := skipn ct_len encrypted_record in
      match gcm_open key nonce aad ct tag with
      | None => None
      | Some inner =>
          match tls13_strip_padding inner with
          | None => None
          | Some (content, content_type, pad_len) =>
              Some (content, content_type, pad_len, seq + 1)
          end
      end.

(** Headline Theorem: RFC 8446 Section 5.3 Nonce Injectivity over all 2^64 sequences. *)
Theorem tls13_nonce_injective : forall iv seq1 seq2,
  length iv = 12%nat ->
  valid_u64 seq1 -> valid_u64 seq2 ->
  seq1 <> seq2 ->
  tls13_nonce iv seq1 <> tls13_nonce iv seq2.
Proof.
  intros iv seq1 seq2 Hiv Hs1 Hs2 Hne Heq.
  apply Hne.
  unfold tls13_nonce in Heq.
  assert (Hcancel : xor_bytes ([0; 0; 0; 0] ++ u64_to_bytes_be seq1) iv =
                    xor_bytes ([0; 0; 0; 0] ++ u64_to_bytes_be seq2) iv).
  { rewrite (xor_bytes_comm _ iv), (xor_bytes_comm _ iv). exact Heq. }
  apply (f_equal (fun l => xor_bytes l iv)) in Hcancel.
  rewrite !xor_bytes_involutive in Hcancel by (cbn [app length u64_to_bytes_be]; rewrite Hiv; lia).
  apply app_inv_head in Hcancel.
  apply (f_equal bytes_to_Z_be) in Hcancel.
  rewrite !bytes_to_Z_u64_id in Hcancel by assumption.
  exact Hcancel.
Qed.

Lemma rev_repeat : forall (A : Type) (x : A) (n : nat),
  rev (repeat x n) = repeat x n.
Proof.
  intros A x n. induction n as [| n' IH]; simpl; [reflexivity |].
  rewrite IH. clear IH. induction n' as [| m IHm]; simpl; [reflexivity | f_equal; exact IHm].
Qed.

Lemma strip_leading_zeros_repeat : forall n rest acc,
  strip_leading_zeros (repeat 0 n ++ rest) acc =
  strip_leading_zeros rest (n + acc).
Proof.
  induction n as [| n' IH]; intros rest acc; simpl.
  - reflexivity.
  - rewrite IH. f_equal; lia.
Qed.

Lemma tls13_strip_padding_roundtrip : forall content ct_byte pad_len,
  ct_byte <> 0 ->
  tls13_strip_padding (content ++ [ct_byte] ++ repeat 0 pad_len) =
  Some (content, ct_byte, pad_len).
Proof.
  intros content ct_byte pad_len Hnz.
  unfold tls13_strip_padding.
  rewrite !rev_app_distr, rev_repeat. simpl rev.
  rewrite <- app_assoc.
  rewrite strip_leading_zeros_repeat.
  simpl strip_leading_zeros.
  destruct (Z.eqb ct_byte 0) eqn:Hz.
  - apply Z.eqb_eq in Hz; contradiction.
  - rewrite rev_involutive, Nat.add_0_r. reflexivity.
Qed.

Lemma tls13_strip_padding_all_zeros : forall n : nat,
  tls13_strip_padding (repeat 0 n) = None.
Proof.
  intro n. unfold tls13_strip_padding.
  rewrite rev_repeat.
  replace (repeat 0 n) with (repeat 0 n ++ []) by apply app_nil_r.
  rewrite strip_leading_zeros_repeat. reflexivity.
Qed.

Lemma firstn_app_len : forall (A : Type) (l1 l2 : list A),
  firstn (length l1) (l1 ++ l2) = l1.
Proof.
  intros A l1 l2. rewrite firstn_app, Nat.sub_diag, firstn_all. apply app_nil_r.
Qed.

Lemma skipn_app_len : forall (A : Type) (l1 l2 : list A),
  skipn (length l1) (l1 ++ l2) = l2.
Proof.
  intros A l1 l2. rewrite skipn_app, Nat.sub_diag, skipn_all. reflexivity.
Qed.

(** Headline Theorem: Universal RFC 8446 Section 5.2/5.3 Protect-Unprotect Identity. *)
Theorem tls13_unprotect_protect_id :
  forall key iv seq content content_type pad_len aad nonce enc next_seq,
    tls13_record_protect key iv seq content content_type pad_len =
      Some (aad, nonce, enc, next_seq) ->
    tls13_record_unprotect key iv seq aad enc =
      Some (content, content_type, pad_len, next_seq).
Proof.
  intros key iv seq content content_type pad_len aad nonce enc next_seq Hprot.
  unfold tls13_record_protect in Hprot.
  destruct (negb (Nat.eqb (length iv) 12)) eqn:Hiv; [discriminate | cbn [orb] in Hprot].
  destruct (seq <? 0) eqn:Hseq0; [discriminate | cbn [orb] in Hprot].
  destruct (tls13_max_seq <=? seq) eqn:Hseqm; [discriminate | cbn [orb] in Hprot].
  destruct (content_type <=? 0) eqn:Hct0; [discriminate | cbn [orb] in Hprot].
  destruct (255 <? content_type) eqn:Hctm; [discriminate |].
  set (inner := content ++ [content_type] ++ repeat 0 pad_len) in *.
  set (enc_len := (length inner + 16)%nat) in *.
  destruct (tls13_max_gcm_encrypted_record_bytes <? enc_len)%nat eqn:Hmax; [discriminate |].
  destruct (gcm_seal key (tls13_nonce iv seq) (tls13_aad enc_len) inner) as [ct tag] eqn:Hseal.
  inversion Hprot; subst; clear Hprot.
  assert (Hiv12 : length iv = 12%nat).
  { destruct (Nat.eqb (length iv) 12) eqn:E; [apply Nat.eqb_eq in E; exact E | discriminate]. }
  assert (Hct_len : length ct = length inner).
  { unfold gcm_seal in Hseal. inversion Hseal; subst. apply gctr_with_rk_length. }
  assert (Htag_len : length tag = 16%nat).
  { unfold gcm_seal in Hseal. inversion Hseal; subst. apply gcm_compute_tag_with_rk_length. }
  assert (Henc_len : length (ct ++ tag) = enc_len).
  { rewrite length_app, Hct_len, Htag_len. reflexivity. }
  assert (Hinner_pos : (length inner >= 1)%nat).
  { unfold inner. rewrite !length_app; cbn [length]; lia. }
  unfold tls13_record_unprotect.
  rewrite Hiv, Hseq0, Hseqm, Henc_len.
  assert (Haad5 : length (tls13_aad enc_len) = 5%nat) by reflexivity.
  rewrite Haad5.
  assert (Hge17 : (enc_len <? 17)%nat = false) by (apply Nat.ltb_ge; unfold enc_len; lia).
  rewrite Hge17, Hmax. cbn [orb negb Nat.eqb].
  rewrite bytes_eqb_refl. cbn [negb].
  replace (enc_len - 16)%nat with (length ct) by (unfold enc_len; lia).
  rewrite firstn_app_len, skipn_app_len.
  assert (Hnonce_len : (length (tls13_nonce iv seq) > 0)%nat).
  { unfold tls13_nonce. rewrite xor_bytes_length; [rewrite Hiv12; lia | cbn [app length u64_to_bytes_be]; rewrite Hiv12; lia]. }
  rewrite (gcm_open_seal_id key (tls13_nonce iv seq) (tls13_aad enc_len) inner ct tag Hnonce_len Hseal).
  assert (Hct_nz : content_type <> 0) by (apply Z.leb_gt in Hct0; lia).
  unfold inner.
  rewrite (tls13_strip_padding_roundtrip content content_type pad_len Hct_nz).
  reflexivity.
Qed.

(** Headline Theorem: RFC 8446 Section 5.4 rejects all-zero TLSInnerPlaintext
 *  even when the AES-256-GCM tag is cryptographically valid. *)
Theorem tls13_unprotect_rejects_all_zero_inner :
  forall key iv seq n aad ct tag,
    length iv = 12%nat ->
    (n >= 1)%nat ->
    gcm_seal key (tls13_nonce iv seq) aad (repeat 0 n) = (ct, tag) ->
    tls13_record_unprotect key iv seq aad (ct ++ tag) = None.
Proof.
  intros key iv seq n aad ct tag Hiv12 Hn Hseal.
  unfold tls13_record_unprotect.
  destruct (negb (Nat.eqb (length iv) 12) || (seq <? 0) || (tls13_max_seq <=? seq) ||
            negb (Nat.eqb (length aad) 5) || (length (ct ++ tag) <? 17)%nat ||
            (tls13_max_gcm_encrypted_record_bytes <? length (ct ++ tag))%nat); [reflexivity |].
  destruct (negb (bytes_eqb aad (tls13_aad (length (ct ++ tag))))); [reflexivity |].
  assert (Hct_len : length ct = n).
  { unfold gcm_seal in Hseal. inversion Hseal; subst.
    rewrite gctr_with_rk_length, repeat_length. reflexivity. }
  assert (Htag_len : length tag = 16%nat).
  { unfold gcm_seal in Hseal. inversion Hseal; subst. apply gcm_compute_tag_with_rk_length. }
  replace (length (ct ++ tag) - 16)%nat with (length ct) by (rewrite length_app, Htag_len; lia).
  rewrite firstn_app_len, skipn_app_len.
  assert (Hnonce_len : (length (tls13_nonce iv seq) > 0)%nat).
  { unfold tls13_nonce. rewrite xor_bytes_length; [rewrite Hiv12; lia | cbn [app length u64_to_bytes_be]; rewrite Hiv12; lia]. }
  rewrite (gcm_open_seal_id key (tls13_nonce iv seq) aad (repeat 0 n) ct tag Hnonce_len Hseal).
  rewrite tls13_strip_padding_all_zeros.
  reflexivity.
Qed.

(** Headline Theorems: RFC 8446 Section 5.3 Sequence-Number Exhaustion Guards. *)
Theorem tls13_protect_rejects_seq_exhausted :
  forall key iv content content_type pad_len,
    tls13_record_protect key iv tls13_max_seq content content_type pad_len = None.
Proof.
  intros. unfold tls13_record_protect.
  rewrite Z.leb_refl. repeat rewrite orb_true_r. repeat rewrite orb_true_l. reflexivity.
Qed.

Theorem tls13_unprotect_rejects_seq_exhausted :
  forall key iv aad enc,
    tls13_record_unprotect key iv tls13_max_seq aad enc = None.
Proof.
  intros. unfold tls13_record_unprotect.
  rewrite Z.leb_refl. repeat rewrite orb_true_r. repeat rewrite orb_true_l. reflexivity.
Qed.

(** * Official NIST ACVP AES-256-GCM and RFC 8446 TLS 1.3 (0x1302) Golden KATs *)

(** Vector 1: NIST SP 800-38D / McGrew-Viega TC 13 (96-bit zero IV, empty AAD/PT). *)
Definition kat_tc13_iv : list Z := repeat 0 12.
Definition kat_tc13_tag : list Z :=
  [0x53; 0x0f; 0x8a; 0xfb; 0xc7; 0x45; 0x36; 0xb9;
   0xa9; 0x63; 0xb4; 0xf1; 0xc4; 0xcb; 0x73; 0x8b].

Theorem kat_gcm_mcgrew_tc13_seal :
  gcm_seal acvp_zero_key kat_tc13_iv [] [] = ([], kat_tc13_tag).
Proof. vm_compute. reflexivity. Qed.

(** Vector 2: NIST SP 800-38D / McGrew-Viega TC 14 (96-bit zero IV, 16B zero PT). *)
Definition kat_tc14_ct : list Z :=
  [0xce; 0xa7; 0x40; 0x3d; 0x4d; 0x60; 0x6b; 0x6e;
   0x07; 0x4e; 0xc5; 0xd3; 0xba; 0xf3; 0x9d; 0x18].
Definition kat_tc14_tag : list Z :=
  [0xd0; 0xd1; 0xc8; 0xa7; 0x99; 0x99; 0x6b; 0xf0;
   0x26; 0x5b; 0x98; 0xb5; 0xd4; 0x8a; 0xb9; 0x19].

Theorem kat_gcm_mcgrew_tc14_seal :
  gcm_seal acvp_zero_key kat_tc13_iv [] (repeat 0 16) = (kat_tc14_ct, kat_tc14_tag).
Proof. vm_compute. reflexivity. Qed.

(** Vector 3: NIST ACVP CAVS 256 Ex5 (96-bit IV, unaligned 20B AAD + 60B PT). *)
Definition kat_feff_key : aes256_key :=
  key256_of_bytes
    0xfe 0xff 0xe9 0x92 0x86 0x65 0x73 0x1c 0x6d 0x6a 0x8f 0x94 0x67 0x30 0x83 0x08
    0xfe 0xff 0xe9 0x92 0x86 0x65 0x73 0x1c 0x6d 0x6a 0x8f 0x94 0x67 0x30 0x83 0x08.

Definition kat_ex5_iv : list Z :=
  [0xca; 0xfe; 0xba; 0xbe; 0xfa; 0xce; 0xdb; 0xad; 0xde; 0xca; 0xf8; 0x88].

Definition kat_ex5_aad : list Z :=
  [0x3a; 0xd7; 0x7b; 0xb4; 0x0d; 0x7a; 0x36; 0x60; 0xa8; 0x9e;
   0xca; 0xf3; 0x24; 0x66; 0xef; 0x97; 0xf5; 0xd3; 0xd5; 0x85].

Definition kat_ex5_pt : list Z :=
  [0xd9; 0x31; 0x32; 0x25; 0xf8; 0x84; 0x06; 0xe5; 0xa5; 0x59; 0x09; 0xc5; 0xaf; 0xf5; 0x26; 0x9a;
   0x86; 0xa7; 0xa9; 0x53; 0x15; 0x34; 0xf7; 0xda; 0x2e; 0x4c; 0x30; 0x3d; 0x8a; 0x31; 0x8a; 0x72;
   0x1c; 0x3c; 0x0c; 0x95; 0x95; 0x68; 0x09; 0x53; 0x2f; 0xcf; 0x0e; 0x24; 0x49; 0xa6; 0xb5; 0x25;
   0xb1; 0x6a; 0xed; 0xf5; 0xaa; 0x0d; 0xe6; 0x57; 0xba; 0x63; 0x7b; 0x39].

Definition kat_ex5_ct : list Z :=
  [0x52; 0x2d; 0xc1; 0xf0; 0x99; 0x56; 0x7d; 0x07; 0xf4; 0x7f; 0x37; 0xa3; 0x2a; 0x84; 0x42; 0x7d;
   0x64; 0x3a; 0x8c; 0xdc; 0xbf; 0xe5; 0xc0; 0xc9; 0x75; 0x98; 0xa2; 0xbd; 0x25; 0x55; 0xd1; 0xaa;
   0x8c; 0xb0; 0x8e; 0x48; 0x59; 0x0d; 0xbb; 0x3d; 0xa7; 0xb0; 0x8b; 0x10; 0x56; 0x82; 0x88; 0x38;
   0xc5; 0xf6; 0x1e; 0x63; 0x93; 0xba; 0x7a; 0x0a; 0xbc; 0xc9; 0xf6; 0x62].

Definition kat_ex5_tag : list Z :=
  [0xe0; 0x97; 0x19; 0x5f; 0x45; 0x32; 0xda; 0x89;
   0x5f; 0xb9; 0x17; 0xa5; 0xa5; 0x5c; 0x6a; 0xa0].

Theorem kat_gcm_acvp_cavs256_ex5_seal :
  gcm_seal kat_feff_key kat_ex5_iv kat_ex5_aad kat_ex5_pt = (kat_ex5_ct, kat_ex5_tag).
Proof. vm_compute. reflexivity. Qed.

Theorem kat_gcm_acvp_cavs256_ex5_open :
  gcm_open kat_feff_key kat_ex5_iv kat_ex5_aad kat_ex5_ct kat_ex5_tag = Some kat_ex5_pt.
Proof. vm_compute. reflexivity. Qed.

(** Vector 4: NIST SP 800-38D / McGrew-Viega TC 17 (non-96-bit 64-bit IV). *)
Definition kat_tc17_iv : list Z :=
  [0xca; 0xfe; 0xba; 0xbe; 0xfa; 0xce; 0xdb; 0xad].

Definition kat_tc17_aad : list Z :=
  [0xfe; 0xed; 0xfa; 0xce; 0xde; 0xad; 0xbe; 0xef; 0xfe; 0xed;
   0xfa; 0xce; 0xde; 0xad; 0xbe; 0xef; 0xab; 0xad; 0xda; 0xd2].

Definition kat_tc17_ct : list Z :=
  [0xc3; 0x76; 0x2d; 0xf1; 0xca; 0x78; 0x7d; 0x32; 0xae; 0x47; 0xc1; 0x3b; 0xf1; 0x98; 0x44; 0xcb;
   0xaf; 0x1a; 0xe1; 0x4d; 0x0b; 0x97; 0x6a; 0xfa; 0xc5; 0x2f; 0xf7; 0xd7; 0x9b; 0xba; 0x9d; 0xe0;
   0xfe; 0xb5; 0x82; 0xd3; 0x39; 0x34; 0xa4; 0xf0; 0x95; 0x4c; 0xc2; 0x36; 0x3b; 0xc7; 0x3f; 0x78;
   0x62; 0xac; 0x43; 0x0e; 0x64; 0xab; 0xe4; 0x99; 0xf4; 0x7c; 0x9b; 0x1f].

Definition kat_tc17_tag : list Z :=
  [0x3a; 0x33; 0x7d; 0xbf; 0x46; 0xa7; 0x92; 0xc4;
   0x5e; 0x45; 0x49; 0x13; 0xfe; 0x2e; 0xa8; 0xf2].

Theorem kat_gcm_mcgrew_tc17_iv64_seal :
  gcm_seal kat_feff_key kat_tc17_iv kat_tc17_aad kat_ex5_pt = (kat_tc17_ct, kat_tc17_tag).
Proof. vm_compute. reflexivity. Qed.

(** Vector 5: SP 800-38D non-96-bit 128-bit IV exercising inc32 0xFFFFFFFE->0xFFFFFFFF->0x00000000. *)
Definition kat_wrap_iv : list Z :=
  [0xc6; 0x9d; 0xc6; 0x2c; 0x1b; 0x48; 0x50; 0x94;
   0x39; 0x62; 0x31; 0xb4; 0x36; 0xd2; 0xd5; 0x24].

Definition kat_wrap_aad : list Z :=
  [0xfe; 0xed; 0xfa; 0xce; 0xde; 0xad; 0xbe; 0xef; 0x01; 0x02;
   0x03; 0x04; 0x05; 0x06; 0x07; 0x08; 0x09; 0x0a; 0x0b].

Definition kat_wrap_pt : list Z :=
  [0x00; 0x11; 0x22; 0x33; 0x44; 0x55; 0x66; 0x77; 0x88; 0x99; 0xaa; 0xbb; 0xcc; 0xdd; 0xee; 0xff;
   0x10; 0x21; 0x32; 0x43; 0x54; 0x65; 0x76; 0x87; 0x98; 0xa9; 0xba; 0xcb; 0xdc; 0xed; 0xfe; 0x0f;
   0x20; 0x31; 0x42; 0x53; 0x64; 0x75; 0x86; 0x97; 0xa8; 0xb9; 0xca; 0xdb; 0xec; 0xfd; 0x0e; 0x1f;
   0xde; 0xad; 0xbe; 0xef; 0x42].

Definition kat_wrap_ct : list Z :=
  [0xca; 0xe2; 0x12; 0xa2; 0xd4; 0xd6; 0x90; 0xb5; 0xb9; 0x58; 0x39; 0x1f; 0xd5; 0x9e; 0x30; 0xef;
   0xca; 0x2e; 0xb4; 0xce; 0x3b; 0xaf; 0x9c; 0x3a; 0xe3; 0xf5; 0x20; 0xf8; 0x26; 0x6d; 0x70; 0xdf;
   0xb5; 0xec; 0xc0; 0xee; 0x15; 0xaa; 0x44; 0x2d; 0x25; 0x31; 0x72; 0x49; 0x69; 0xdf; 0x65; 0xcf;
   0x42; 0x92; 0x32; 0xeb; 0xee].

Definition kat_wrap_tag : list Z :=
  [0x11; 0x7e; 0xa7; 0xed; 0xa8; 0x7d; 0xc2; 0xef;
   0x4a; 0x32; 0x9e; 0x51; 0x2b; 0xab; 0x6c; 0x12].

Theorem kat_gcm_inc32_wraparound_j0 :
  derive_j0 (aes256_encrypt_u128 (aes256_expand_key sp800_38a_key) 0) kat_wrap_iv =
  0x0123456789abcdef01234567fffffffe.
Proof. vm_compute. reflexivity. Qed.

Theorem kat_gcm_inc32_wraparound_seal :
  gcm_seal sp800_38a_key kat_wrap_iv kat_wrap_aad kat_wrap_pt = (kat_wrap_ct, kat_wrap_tag).
Proof. vm_compute. reflexivity. Qed.

(** Vector 6: RFC 8446 0x1302 TLS 1.3 client_app seq=0 unpadded (Case Study #6 derived key/IV). *)
Definition cs6_client_app_key : aes256_key :=
  key256_of_bytes
    0x7d 0x0e 0x78 0xaf 0x4c 0x22 0x7d 0x3f 0xb2 0xf0 0xe1 0xf3 0x68 0x67 0x3e 0x40
    0xa6 0x68 0x93 0x7c 0xb5 0xc3 0x12 0x8e 0x23 0x76 0x00 0x4d 0x08 0x2b 0xd8 0x5d.

Definition cs6_client_app_iv : list Z :=
  [0x81; 0xcd; 0x8f; 0x52; 0xc9; 0x7e; 0x29; 0xf8; 0x4d; 0x46; 0x90; 0xde].

Definition kat_tls13_seq0_content : list Z :=
  [0x47; 0x45; 0x54; 0x20; 0x2f; 0x76; 0x65; 0x72; 0x69; 0x66; 0x69; 0x65; 0x64; 0x2d;
   0x63; 0x39; 0x39; 0x20; 0x48; 0x54; 0x54; 0x50; 0x2f; 0x31; 0x2e; 0x31; 0x0d; 0x0a].

Definition kat_tls13_seq0_aad : list Z := [0x17; 0x03; 0x03; 0x00; 0x2d].

Definition kat_tls13_seq0_enc : list Z :=
  [0x2d; 0xbe; 0x61; 0xc9; 0x3c; 0x59; 0xa2; 0x07; 0x6f; 0x70; 0x6b; 0x53; 0x1c; 0x04; 0xdc; 0x65;
   0x95; 0x47; 0x6f; 0xb5; 0xd0; 0x83; 0x08; 0x0e; 0xeb; 0x55; 0x21; 0x42; 0xa9; 0x38; 0x1a; 0x42;
   0xa1; 0x5f; 0x40; 0xa4; 0xac; 0x41; 0x3f; 0xff; 0x2d; 0x2c; 0x85; 0x2a; 0x8c].

Theorem kat_tls13_client_app_seq0_protect :
  tls13_record_protect cs6_client_app_key cs6_client_app_iv 0 kat_tls13_seq0_content 23 0 =
  Some (kat_tls13_seq0_aad, cs6_client_app_iv, kat_tls13_seq0_enc, 1).
Proof. vm_compute. reflexivity. Qed.

Theorem kat_tls13_client_app_seq0_unprotect :
  tls13_record_unprotect cs6_client_app_key cs6_client_app_iv 0 kat_tls13_seq0_aad kat_tls13_seq0_enc =
  Some (kat_tls13_seq0_content, 23, 0%nat, 1).
Proof. vm_compute. reflexivity. Qed.

(** Vector 7: RFC 8446 0x1302 TLS 1.3 client_app seq=1 padded (13 zero pad bytes). *)
Definition kat_tls13_seq1_content : list Z :=
  [0x53; 0x65; 0x63; 0x50; 0x33; 0x38; 0x34; 0x72; 0x31; 0x4d; 0x4c; 0x4b; 0x45; 0x4d;
   0x31; 0x30; 0x32; 0x34; 0x2b; 0x41; 0x45; 0x53; 0x32; 0x35; 0x36; 0x47; 0x43; 0x4d].

Definition kat_tls13_seq1_nonce : list Z :=
  [0x81; 0xcd; 0x8f; 0x52; 0xc9; 0x7e; 0x29; 0xf8; 0x4d; 0x46; 0x90; 0xdf].

Definition kat_tls13_seq1_aad : list Z := [0x17; 0x03; 0x03; 0x00; 0x3a].

Definition kat_tls13_seq1_enc : list Z :=
  [0x7b; 0xec; 0x8b; 0x57; 0x40; 0xfb; 0xf3; 0x54; 0x1c; 0x10; 0x83; 0xac; 0x8d; 0xba; 0x05; 0xe9;
   0xb1; 0x45; 0xee; 0xbb; 0xbc; 0xc0; 0x98; 0x12; 0x48; 0x2b; 0x25; 0xf7; 0x4d; 0xc8; 0xf9; 0xd7;
   0xfa; 0xcb; 0x7a; 0xc9; 0xfc; 0x17; 0xd0; 0x0a; 0xeb; 0x2a; 0x40; 0xd6; 0x9d; 0x4c; 0xcb; 0x37;
   0xdf; 0x8b; 0x47; 0x14; 0x75; 0xf4; 0x1e; 0x18; 0x66; 0x6d].

Theorem kat_tls13_client_app_seq1_protect :
  tls13_record_protect cs6_client_app_key cs6_client_app_iv 1 kat_tls13_seq1_content 23 13 =
  Some (kat_tls13_seq1_aad, kat_tls13_seq1_nonce, kat_tls13_seq1_enc, 2).
Proof. vm_compute. reflexivity. Qed.

Theorem kat_tls13_client_app_seq1_unprotect :
  tls13_record_unprotect cs6_client_app_key cs6_client_app_iv 1 kat_tls13_seq1_aad kat_tls13_seq1_enc =
  Some (kat_tls13_seq1_content, 23, 13%nat, 2).
Proof. vm_compute. reflexivity. Qed.

(** Vector 8: RFC 8446 0x1302 TLS 1.3 server_app seq=2 empty-content padded handshake (0x16). *)
Definition cs6_server_app_key : aes256_key :=
  key256_of_bytes
    0xee 0xed 0x9c 0x10 0x23 0x12 0x93 0xe4 0x1e 0xba 0x09 0xeb 0x2f 0x52 0xf7 0x4f
    0x97 0x8b 0xc0 0xa7 0xa0 0x04 0x3d 0xfb 0xf0 0x22 0x2c 0x54 0xab 0x02 0x28 0x9f.

Definition cs6_server_app_iv : list Z :=
  [0x98; 0x7e; 0xac; 0x94; 0x0e; 0xd5; 0xec; 0xe1; 0xf0; 0xf4; 0xfa; 0x6c].

Definition kat_tls13_srv2_nonce : list Z :=
  [0x98; 0x7e; 0xac; 0x94; 0x0e; 0xd5; 0xec; 0xe1; 0xf0; 0xf4; 0xfa; 0x6e].

Definition kat_tls13_srv2_aad : list Z := [0x17; 0x03; 0x03; 0x00; 0x18].

Definition kat_tls13_srv2_enc : list Z :=
  [0x5c; 0x4e; 0x68; 0x6b; 0x73; 0xd0; 0x06; 0xad; 0xdf; 0x0e; 0xd3; 0xcd;
   0x27; 0x0e; 0xb3; 0x47; 0xce; 0x36; 0x0e; 0x39; 0xf8; 0xb5; 0xd3; 0x7c].

Theorem kat_tls13_server_app_seq2_protect :
  tls13_record_protect cs6_server_app_key cs6_server_app_iv 2 [] 22 7 =
  Some (kat_tls13_srv2_aad, kat_tls13_srv2_nonce, kat_tls13_srv2_enc, 3).
Proof. vm_compute. reflexivity. Qed.

Theorem kat_tls13_server_app_seq2_unprotect :
  tls13_record_unprotect cs6_server_app_key cs6_server_app_iv 2 kat_tls13_srv2_aad kat_tls13_srv2_enc =
  Some ([], 22, 7%nat, 3).
Proof. vm_compute. reflexivity. Qed.
