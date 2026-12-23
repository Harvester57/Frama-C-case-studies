(** * CCSDS 355.0-B-2 TC/TM Security Framing Specification and Universal Proofs
 *
 * Composes Aes256GcmVerified (Case Study #8) and CcsdsRs255Verified (Case Study #7)
 * over SdlsSaSpec to formalize and prove:
 *   - CCSDS 232.0-B-4 TC 5-byte primary header pack/unpack round-trip
 *   - CCSDS 355.0-B-2 TC and TM AAD Bitmask (ABM), including TM byte-2 MCFC
 *     and byte-1 OCF-bit mutability invariance
 *   - Fail-closed TX ARSN exhaustion at UINT32_MAX (no TX wraparound, F-02)
 *   - TC ApplySecurity / ProcessSecurity universal round-trips across all 4
 *     service modes (AEAD, AUTH, ENC, CLEAR)
 *   - TM ApplySecurity / ProcessSecurity universal round-trips across all 4
 *     service modes (AEAD/AUTH with MCFC mutation + FECF recomputation, ENC,
 *     CLEAR, and AEAD with arbitrary valid secondary header tm_sec_hdr_flag = 1)
 *   - Universal fail-closed security theorems: any-error ARSN preservation
 *     (quantified over all rc <> SDLS_OK), replay rejection, TC length-underflow
 *     CVE rejection, and TM oversized/invalid secondary-header CVE rejection
 *)

From Stdlib Require Import ZArith Bool List Lia.
From Aes256GcmVerified Require Import Gf256 Aes256Spec Aes256GcmSpec.
From CcsdsRs255Verified Require Import CcsdsFrameSpec.
From CcsdsSdlsEpVerified Require Import SdlsSaSpec.
Import ListNotations.
Open Scope Z_scope.

(** * AES-256 Key Conversion & 12-Byte Nonce Construction *)

Definition bytes_to_aes256_key (bs : list Z) : aes256_key :=
  match bs with
  | [b0;  b1;  b2;  b3;  b4;  b5;  b6;  b7;
     b8;  b9;  b10; b11; b12; b13; b14; b15;
     b16; b17; b18; b19; b20; b21; b22; b23;
     b24; b25; b26; b27; b28; b29; b30; b31] =>
      key256_of_bytes
        b0  b1  b2  b3  b4  b5  b6  b7
        b8  b9  b10 b11 b12 b13 b14 b15
        b16 b17 b18 b19 b20 b21 b22 b23
        b24 b25 b26 b27 b28 b29 b30 b31
  | _ =>
      key256_of_bytes
        0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
        0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  end.

Definition sdls_make_nonce (iv_prefix : list Z) (arsn : Z) : list Z :=
  iv_prefix ++ u32_to_be arsn.

Lemma sdls_make_nonce_len : forall iv_prefix arsn,
  length iv_prefix = 8%nat -> length (sdls_make_nonce iv_prefix arsn) = 12%nat.
Proof.
  intros iv arsn Hlen. unfold sdls_make_nonce, u32_to_be.
  rewrite length_app, Hlen. reflexivity.
Qed.

Definition sdls_tag_len (svc : Z) : nat :=
  if (svc =? SDLS_SVC_AEAD) || (svc =? SDLS_SVC_AUTH) then 16%nat else 0%nat.

(** * Byte-Validity and GCTR Involutivity Lemmas *)

Lemma z_lxor_byte_valid : forall a b : Z,
  valid_byte_z a -> valid_byte_z b -> valid_byte_z (Z.lxor a b).
Proof.
  intros a b [Ha0 Ha1] [Hb0 Hb1]. unfold valid_byte_z.
  assert (Hnn : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; lia).
  split; [exact Hnn |].
  destruct (Z.eq_dec (Z.lxor a b) 0) as [-> | Hnz]; [lia |].
  assert (Hpos : 0 < Z.lxor a b) by lia.
  change 256 with (2 ^ 8).
  apply Z.log2_lt_pow2; [exact Hpos |].
  destruct (Z_lt_ge_dec (Z.log2 (Z.lxor a b)) 8) as [Hlt | Hge]; [exact Hlt |].
  pose proof (Z.bit_log2 _ Hpos) as Hbl.
  rewrite Z.lxor_spec in Hbl.
  rewrite (sdls_ubound_testbit_hi a 8 (Z.log2 (Z.lxor a b)) ltac:(lia) ltac:(change (2^8) with 256; lia) ltac:(lia)) in Hbl.
  rewrite (sdls_ubound_testbit_hi b 8 (Z.log2 (Z.lxor a b)) ltac:(lia) ltac:(change (2^8) with 256; lia) ltac:(lia)) in Hbl.
  discriminate.
Qed.

Lemma u128_to_bytes_valid : forall x : Z,
  Forall valid_byte_z (u128_to_bytes x).
Proof.
  intro x. unfold u128_to_bytes. repeat constructor; apply sdls_land_255_bound.
Qed.

Lemma xor_bytes_valid : forall a b : list Z,
  Forall valid_byte_z a -> Forall valid_byte_z b -> Forall valid_byte_z (xor_bytes a b).
Proof.
  induction a as [| x xs IH]; intros [| y ys] Ha Hb; simpl;
    try (apply Forall_nil).
  inversion Ha; subst. inversion Hb; subst.
  apply Forall_cons; [apply z_lxor_byte_valid; assumption | apply IH; assumption].
Qed.

Lemma Forall_firstn : forall (A : Type) (P : A -> Prop) (n : nat) (l : list A),
  Forall P l -> Forall P (firstn n l).
Proof.
  intros A P n l H. rewrite <- (firstn_skipn n l) in H.
  apply Forall_app in H as [H1 _]. exact H1.
Qed.

Lemma Forall_skipn : forall (A : Type) (P : A -> Prop) (n : nat) (l : list A),
  Forall P l -> Forall P (skipn n l).
Proof.
  intros A P n l H. rewrite <- (firstn_skipn n l) in H.
  apply Forall_app in H as [_ H2]. exact H2.
Qed.

Lemma gctr_aux_valid : forall fuel rks cb x,
  Forall valid_byte_z x -> Forall valid_byte_z (gctr_aux fuel rks cb x).
Proof.
  induction fuel as [| f IH]; intros rks cb x Hx; [constructor |].
  destruct x as [| b rest]; [constructor |].
  rewrite gctr_aux_S_cons. apply Forall_app; split.
  - apply xor_bytes_valid; [apply Forall_firstn; exact Hx | apply u128_to_bytes_valid].
  - apply IH. apply Forall_skipn; exact Hx.
Qed.

Lemma gcm_seal_valid_bytes : forall key iv aad pt ct tag,
  Forall valid_byte_z pt ->
  gcm_seal key iv aad pt = (ct, tag) ->
  Forall valid_byte_z ct /\ Forall valid_byte_z tag.
Proof.
  intros key iv aad pt ct tag Hpt Hseal.
  unfold gcm_seal in Hseal. inversion Hseal; subst; clear Hseal.
  split.
  - unfold gctr_with_rk. apply gctr_aux_valid. exact Hpt.
  - unfold gcm_compute_tag_with_rk. apply u128_to_bytes_valid.
Qed.

Lemma gcm_seal_enc_involutive : forall key iv pt ct tag1 pt' tag2,
  gcm_seal key iv [] pt = (ct, tag1) ->
  gcm_seal key iv [] ct = (pt', tag2) ->
  pt' = pt.
Proof.
  intros key iv pt ct tag1 pt' tag2 H1 H2.
  unfold gcm_seal in H1, H2. inversion H1; inversion H2; subst.
  apply gctr_with_rk_involutive.
Qed.

(** * CCSDS 232.0-B-4 TC Transfer Frame Primary Header (5 Bytes) *)

Record sdls_tc_hdr : Type := mkTcHdr {
  tc_tfvn          : Z;
  tc_bypass        : Z;
  tc_ctrl_cmd      : Z;
  tc_spare         : Z;
  tc_scid          : Z;
  tc_vcid          : Z;
  tc_frame_len     : Z;
  tc_frame_seq_num : Z
}.

Definition valid_tc_hdr (h : sdls_tc_hdr) : Prop :=
  0 <= tc_tfvn h < 4 /\
  0 <= tc_bypass h < 2 /\
  0 <= tc_ctrl_cmd h < 2 /\
  0 <= tc_spare h < 4 /\
  0 <= tc_scid h < 1024 /\
  0 <= tc_vcid h < 64 /\
  0 <= tc_frame_len h < 1024 /\
  0 <= tc_frame_seq_num h < 256.

Definition tc_pack_hdr (h : sdls_tc_hdr) : list Z :=
  let b0 := Z.lor (Z.shiftl (Z.land (tc_tfvn h) 3) 6)
            (Z.lor (Z.shiftl (Z.land (tc_bypass h) 1) 5)
            (Z.lor (Z.shiftl (Z.land (tc_ctrl_cmd h) 1) 4)
            (Z.lor (Z.shiftl (Z.land (tc_spare h) 3) 2)
                   (Z.land (Z.shiftr (tc_scid h) 8) 3)))) in
  let b1 := Z.land (tc_scid h) 255 in
  let b2 := Z.lor (Z.shiftl (Z.land (tc_vcid h) 63) 2)
                  (Z.land (Z.shiftr (tc_frame_len h) 8) 3) in
  let b3 := Z.land (tc_frame_len h) 255 in
  let b4 := Z.land (tc_frame_seq_num h) 255 in
  [b0; b1; b2; b3; b4].

Definition tc_unpack_hdr (bs : list Z) : option sdls_tc_hdr :=
  match bs with
  | [b0; b1; b2; b3; b4] =>
      let b0' := Z.land b0 255 in
      let b1' := Z.land b1 255 in
      let b2' := Z.land b2 255 in
      let b3' := Z.land b3 255 in
      let b4' := Z.land b4 255 in
      Some (mkTcHdr
        (Z.land (Z.shiftr b0' 6) 3)
        (Z.land (Z.shiftr b0' 5) 1)
        (Z.land (Z.shiftr b0' 4) 1)
        (Z.land (Z.shiftr b0' 2) 3)
        (Z.lor (Z.shiftl (Z.land b0' 3) 8) b1')
        (Z.land (Z.shiftr b2' 2) 63)
        (Z.lor (Z.shiftl (Z.land b2' 3) 8) b3')
        b4')
  | _ => None
  end.

Lemma tc_pack_hdr_valid : forall h : sdls_tc_hdr,
  Forall valid_byte_z (tc_pack_hdr h).
Proof.
  intro h. unfold tc_pack_hdr.
  assert (Hmask : forall x k, 0 <= k -> 0 <= Z.land x (Z.ones k) < 2 ^ k).
  { intros x k Hk. rewrite Z.land_ones by exact Hk. apply Z.mod_pos_bound.
    apply Z.pow_pos_nonneg; lia. }
  assert (Hb_from_bits : forall v, 0 <= v -> (forall n, 8 <= n -> Z.testbit v n = false) -> valid_byte_z v).
  { intros v Hnn Hhi. unfold valid_byte_z; split; [exact Hnn |].
    destruct (Z.eq_dec v 0) as [-> | Hnz]; [lia |].
    assert (Hpos : 0 < v) by lia.
    change 256 with (2 ^ 8). apply Z.log2_lt_pow2; [exact Hpos |].
    destruct (Z_lt_ge_dec (Z.log2 v) 8) as [Hlt | Hge]; [exact Hlt |].
    pose proof (Z.bit_log2 v Hpos) as Hbl. rewrite (Hhi (Z.log2 v) ltac:(lia)) in Hbl. discriminate. }
  apply Forall_cons; [| apply Forall_cons; [apply sdls_land_255_bound |
  apply Forall_cons; [| apply Forall_cons; [apply sdls_land_255_bound |
  apply Forall_cons; [apply sdls_land_255_bound | apply Forall_nil]]]]].
  - pose proof (Hmask (tc_tfvn h) 2 ltac:(lia)) as Htf.
    pose proof (Hmask (tc_bypass h) 1 ltac:(lia)) as Hby.
    pose proof (Hmask (tc_ctrl_cmd h) 1 ltac:(lia)) as Hcc.
    pose proof (Hmask (tc_spare h) 2 ltac:(lia)) as Hsp.
    pose proof (Hmask (Z.shiftr (tc_scid h) 8) 2 ltac:(lia)) as Hsc.
    change (Z.ones 2) with 3 in *. change (Z.ones 1) with 1 in *.
    change (2 ^ 2) with 4 in *. change (2 ^ 1) with 2 in *.
    apply Hb_from_bits.
    + repeat (apply Z.lor_nonneg; split); try apply Z.shiftl_nonneg; lia.
    + intros n Hn. rewrite !Z.lor_spec, !Z.shiftl_spec by lia.
      rewrite (sdls_ubound_testbit_hi (Z.land (tc_tfvn h) 3) 2 (n - 6) ltac:(lia) Htf ltac:(lia)),
              (sdls_ubound_testbit_hi (Z.land (tc_bypass h) 1) 1 (n - 5) ltac:(lia) Hby ltac:(lia)),
              (sdls_ubound_testbit_hi (Z.land (tc_ctrl_cmd h) 1) 1 (n - 4) ltac:(lia) Hcc ltac:(lia)),
              (sdls_ubound_testbit_hi (Z.land (tc_spare h) 3) 2 (n - 2) ltac:(lia) Hsp ltac:(lia)),
              (sdls_ubound_testbit_hi (Z.land (Z.shiftr (tc_scid h) 8) 3) 2 n ltac:(lia) Hsc ltac:(lia)).
      reflexivity.
  - pose proof (Hmask (tc_vcid h) 6 ltac:(lia)) as Hvc.
    pose proof (Hmask (Z.shiftr (tc_frame_len h) 8) 2 ltac:(lia)) as Hfl.
    change (Z.ones 6) with 63 in *. change (Z.ones 2) with 3 in *.
    change (2 ^ 6) with 64 in *. change (2 ^ 2) with 4 in *.
    apply Hb_from_bits.
    + apply Z.lor_nonneg; split; [apply Z.shiftl_nonneg; lia | lia].
    + intros n Hn. rewrite Z.lor_spec, Z.shiftl_spec by lia.
      rewrite (sdls_ubound_testbit_hi (Z.land (tc_vcid h) 63) 6 (n - 2) ltac:(lia) Hvc ltac:(lia)),
              (sdls_ubound_testbit_hi (Z.land (Z.shiftr (tc_frame_len h) 8) 3) 2 n ltac:(lia) Hfl ltac:(lia)).
      reflexivity.
Qed.

(** Headline Universal Theorem: CCSDS 232.0-B-4 TC Primary Header pack/unpack round-trip. *)
Theorem tc_hdr_roundtrip : forall h : sdls_tc_hdr,
  valid_tc_hdr h -> tc_unpack_hdr (tc_pack_hdr h) = Some h.
Proof.
  intros [tf byp cc sp sc vc fl fsn] [Htf [Hbyp [Hcc [Hsp [Hsc [Hvc [Hfl Hfsn]]]]]]]; simpl in *.
  pose proof (tc_pack_hdr_valid (mkTcHdr tf byp cc sp sc vc fl fsn)) as Hbytes.
  unfold tc_pack_hdr in Hbytes; simpl in Hbytes.
  inversion Hbytes as [| ? ? Hb0 Hbytes1]; subst.
  inversion Hbytes1 as [| ? ? Hb1 Hbytes2]; subst.
  inversion Hbytes2 as [| ? ? Hb2 Hbytes3]; subst.
  inversion Hbytes3 as [| ? ? Hb3 Hbytes4]; subst.
  inversion Hbytes4 as [| ? ? Hb4 _]; subst.
  unfold tc_pack_hdr, tc_unpack_hdr; simpl.
  assert (Hland_b : forall x, valid_byte_z x -> Z.land x 255 = x).
  { intros x Hx. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
    apply Z.mod_small. unfold valid_byte_z in Hx; change (2^8) with 256; lia. }
  rewrite (Hland_b _ Hb0), (Hland_b _ Hb1), (Hland_b _ Hb2), (Hland_b _ Hb3), (Hland_b _ Hb4).
  rewrite (Hland_b fsn Hfsn).
  rewrite (z_land_mask_id tf 3 2 ltac:(lia) eq_refl Htf),
          (z_land_mask_id byp 1 1 ltac:(lia) eq_refl Hbyp),
          (z_land_mask_id cc 1 1 ltac:(lia) eq_refl Hcc),
          (z_land_mask_id sp 3 2 ltac:(lia) eq_refl Hsp),
          (z_land_mask_id vc 63 6 ltac:(lia) eq_refl Hvc).
  assert (Hsc_hi : 0 <= Z.shiftr sc 8 < 4).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  assert (Hfl_hi : 0 <= Z.shiftr fl 8 < 4).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  rewrite (z_land_mask_id (Z.shiftr sc 8) 3 2 ltac:(lia) eq_refl Hsc_hi),
          (z_land_mask_id (Z.shiftr fl 8) 3 2 ltac:(lia) eq_refl Hfl_hi).
  f_equal; f_equal.
  - apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hn | Hnn]; [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 3 2 n ltac:(lia) eq_refl).
    destruct (Z.ltb_spec n 2).
    + rewrite Z.shiftr_spec, !Z.lor_spec, !Z.shiftl_spec by lia.
      replace (n + 6 - 6) with n by lia.
      rewrite (sdls_ubound_testbit_hi byp 1 (n + 6 - 5) ltac:(lia) Hbyp ltac:(lia)),
              (sdls_ubound_testbit_hi cc 1 (n + 6 - 4) ltac:(lia) Hcc ltac:(lia)),
              (sdls_ubound_testbit_hi sp 2 (n + 6 - 2) ltac:(lia) Hsp ltac:(lia)),
              (sdls_ubound_testbit_hi (Z.shiftr sc 8) 2 (n + 6) ltac:(lia) Hsc_hi ltac:(lia)),
              !orb_false_r.
      reflexivity.
    + symmetry. apply (sdls_ubound_testbit_hi tf 2 n ltac:(lia) Htf ltac:(lia)).
  - apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hn | Hnn]; [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 1 1 n ltac:(lia) eq_refl).
    destruct (Z.ltb_spec n 1).
    + rewrite Z.shiftr_spec, !Z.lor_spec, !Z.shiftl_spec by lia.
      replace (n + 5 - 5) with n by lia.
      rewrite (Z.testbit_neg_r tf (n + 5 - 6) ltac:(lia)),
              (sdls_ubound_testbit_hi cc 1 (n + 5 - 4) ltac:(lia) Hcc ltac:(lia)),
              (sdls_ubound_testbit_hi sp 2 (n + 5 - 2) ltac:(lia) Hsp ltac:(lia)),
              (sdls_ubound_testbit_hi (Z.shiftr sc 8) 2 (n + 5) ltac:(lia) Hsc_hi ltac:(lia)),
              orb_false_l, !orb_false_r.
      reflexivity.
    + symmetry. apply (sdls_ubound_testbit_hi byp 1 n ltac:(lia) Hbyp ltac:(lia)).
  - apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hn | Hnn]; [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 1 1 n ltac:(lia) eq_refl).
    destruct (Z.ltb_spec n 1).
    + rewrite Z.shiftr_spec, !Z.lor_spec, !Z.shiftl_spec by lia.
      replace (n + 4 - 4) with n by lia.
      rewrite (Z.testbit_neg_r tf (n + 4 - 6) ltac:(lia)),
              (Z.testbit_neg_r byp (n + 4 - 5) ltac:(lia)),
              (sdls_ubound_testbit_hi sp 2 (n + 4 - 2) ltac:(lia) Hsp ltac:(lia)),
              (sdls_ubound_testbit_hi (Z.shiftr sc 8) 2 (n + 4) ltac:(lia) Hsc_hi ltac:(lia)),
              !orb_false_l, !orb_false_r.
      reflexivity.
    + symmetry. apply (sdls_ubound_testbit_hi cc 1 n ltac:(lia) Hcc ltac:(lia)).
  - apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hn | Hnn]; [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 3 2 n ltac:(lia) eq_refl).
    destruct (Z.ltb_spec n 2).
    + rewrite Z.shiftr_spec, !Z.lor_spec, !Z.shiftl_spec by lia.
      replace (n + 2 - 2) with n by lia.
      rewrite (Z.testbit_neg_r tf (n + 2 - 6) ltac:(lia)),
              (Z.testbit_neg_r byp (n + 2 - 5) ltac:(lia)),
              (Z.testbit_neg_r cc (n + 2 - 4) ltac:(lia)),
              (sdls_ubound_testbit_hi (Z.shiftr sc 8) 2 (n + 2) ltac:(lia) Hsc_hi ltac:(lia)),
              !orb_false_l, orb_false_r.
      reflexivity.
    + symmetry. apply (sdls_ubound_testbit_hi sp 2 n ltac:(lia) Hsp ltac:(lia)).
  - apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hn | Hnn]; [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite Z.lor_spec, sdls_land_255_spec.
    destruct (Z.ltb_spec n 8).
    + rewrite Z.shiftl_spec_low by lia. reflexivity.
    + rewrite orb_false_r, Z.shiftl_spec by lia.
      rewrite (z_land_mask_testbit _ 3 2 (n - 8) ltac:(lia) eq_refl).
      destruct (Z.ltb_spec (n - 8) 2).
      * rewrite !Z.lor_spec, !Z.shiftl_spec by lia.
        rewrite (Z.testbit_neg_r tf (n - 8 - 6) ltac:(lia)),
                (Z.testbit_neg_r byp (n - 8 - 5) ltac:(lia)),
                (Z.testbit_neg_r cc (n - 8 - 4) ltac:(lia)),
                (Z.testbit_neg_r sp (n - 8 - 2) ltac:(lia)),
                !orb_false_l, Z.shiftr_spec by lia.
        f_equal; lia.
      * symmetry. apply (sdls_ubound_testbit_hi sc 10 n ltac:(lia) Hsc ltac:(lia)).
  - apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hn | Hnn]; [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 63 6 n ltac:(lia) eq_refl).
    destruct (Z.ltb_spec n 6).
    + rewrite Z.shiftr_spec, Z.lor_spec, Z.shiftl_spec by lia.
      replace (n + 2 - 2) with n by lia.
      rewrite (sdls_ubound_testbit_hi (Z.shiftr fl 8) 2 (n + 2) ltac:(lia) Hfl_hi ltac:(lia)),
              orb_false_r.
      reflexivity.
    + symmetry. apply (sdls_ubound_testbit_hi vc 6 n ltac:(lia) Hvc ltac:(lia)).
  - apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hn | Hnn]; [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite Z.lor_spec, sdls_land_255_spec.
    destruct (Z.ltb_spec n 8).
    + rewrite Z.shiftl_spec_low by lia. reflexivity.
    + rewrite orb_false_r, Z.shiftl_spec by lia.
      rewrite (z_land_mask_testbit _ 3 2 (n - 8) ltac:(lia) eq_refl).
      destruct (Z.ltb_spec (n - 8) 2).
      * rewrite Z.lor_spec, Z.shiftl_spec by lia.
        rewrite (Z.testbit_neg_r vc (n - 8 - 2) ltac:(lia)), orb_false_l, Z.shiftr_spec by lia.
        f_equal; lia.
      * symmetry. apply (sdls_ubound_testbit_hi fl 10 n ltac:(lia) Hfl ltac:(lia)).
Qed.

(** * CCSDS 355.0-B-2 AAD Bitmask (ABM) *)

Definition sdls_tc_abm : list Z := [0xFF; 0xFF; 0xFF; 0xFF; 0xFF].
Definition sdls_tm_abm : list Z := [0xFF; 0xFE; 0x00; 0xFF; 0xFF; 0xFF].

Fixpoint apply_abm (abm bs : list Z) : list Z :=
  match abm, bs with
  | [], _ => bs
  | m :: ms, b :: xs => Z.land b m :: apply_abm ms xs
  | _ :: _, [] => []
  end.

(** Headline Theorem: TM ABM masks MCFC (byte 2) and OCF flag (bit 0 of byte 1),
 *  enabling VC-to-MC multiplexing without invalidating the AES-256-GCM tag. *)
Theorem tm_abm_mcfc_ocf_invariant : forall h : tm_hdr, forall new_mc new_ocf : Z, forall rest : list Z,
  let h' := mkTmHdr (tm_tf_version h) (tm_scid h) (tm_vcid h) new_ocf
                    new_mc (tm_vc_frame_cnt h) (tm_sec_hdr_flag h)
                    (tm_sync_flag h) (tm_pkt_order_flag h) (tm_seg_len_id h) (tm_fhp h) in
  apply_abm sdls_tm_abm (tm_pack_hdr h' ++ rest) =
  apply_abm sdls_tm_abm (tm_pack_hdr h ++ rest).
Proof.
  intros [tf sc vc ocf mc vfc sh sy po sl fhp] new_mc new_ocf rest.
  unfold sdls_tm_abm, tm_pack_hdr; cbn [apply_abm app tm_tf_version tm_scid tm_vcid
    tm_ocf_flag tm_mc_frame_cnt tm_vc_frame_cnt tm_sec_hdr_flag tm_sync_flag
    tm_pkt_order_flag tm_seg_len_id tm_fhp].
  f_equal; [| f_equal; [| f_equal]].
  - apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hn | Hnn]; [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite !Z.land_spec, !Z.shiftr_spec by lia.
    rewrite !Z.lor_spec, !Z.shiftl_spec by lia.
    rewrite (z_land_mask_testbit new_ocf 0x01 1 (n + 8) ltac:(lia) eq_refl),
            (z_land_mask_testbit ocf 0x01 1 (n + 8) ltac:(lia) eq_refl).
    destruct (Z.ltb_spec (n + 8) 1); [lia | reflexivity].
  - apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hn | Hnn]; [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite !Z.land_spec.
    destruct (Z.eq_dec n 0) as [-> | Hnz].
    + change (Z.testbit 254 0) with false. rewrite !andb_false_r. reflexivity.
    + rewrite !Z.lor_spec, !Z.shiftl_spec by lia.
      rewrite (z_land_mask_testbit new_ocf 0x01 1 n ltac:(lia) eq_refl),
              (z_land_mask_testbit ocf 0x01 1 n ltac:(lia) eq_refl).
      destruct (Z.ltb_spec n 1); [lia | reflexivity].
  - rewrite !Z.land_0_r. reflexivity.
Qed.

(** * Operational SA Lookup & Active Session Key Retrieval *)

Definition find_operational_sa (ctx : sdls_ctx) (g : sdls_gvcid) : option sdls_sa :=
  find (fun sa => (sa_state sa =? SA_OPERATIONAL) && gvcid_eqb (sa_gvcid sa) g) (ctx_sas ctx).

Lemma find_some_nth : forall (A : Type) (p : A -> bool) (l : list A) (x : A),
  find p l = Some x -> exists i, nth_error l i = Some x /\ p x = true.
Proof.
  intros A p l. induction l as [| a xs IH]; intros x H; simpl in H; [discriminate |].
  destruct (p a) eqn:Hpa.
  - inversion H; subst. exists 0%nat; split; [reflexivity | exact Hpa].
  - destruct (IH x H) as [i [Hnth Hpx]]. exists (S i); split; assumption.
Qed.

Lemma find_operational_sa_unique : forall ctx spi sa g,
  ctx_valid ctx ->
  get_sa ctx spi = Some sa ->
  sa_state sa = SA_OPERATIONAL ->
  sa_gvcid sa = g ->
  find_operational_sa ctx g = Some sa.
Proof.
  intros ctx spi sa g [Hls [Hlk [Hsa [Hke [Huniq _]]]]] Hget Hop Hg.
  apply get_sa_some_bounds in Hget as [Hspi Hnth].
  unfold find_operational_sa.
  destruct (find (fun s => (sa_state s =? SA_OPERATIONAL) && gvcid_eqb (sa_gvcid s) g) (ctx_sas ctx))
    as [sa0 |] eqn:Hfind.
  - apply find_some_nth in Hfind as [j [Hnth0 Hp0]].
    rewrite andb_true_iff, Z.eqb_eq, gvcid_eqb_eq in Hp0.
    destruct Hp0 as [Hop0 Hg0].
    destruct (Nat.eq_dec j (Z.to_nat spi)) as [-> | Hneq].
    + rewrite Hnth in Hnth0. inversion Hnth0. reflexivity.
    + exfalso. apply (Huniq j (Z.to_nat spi) sa0 sa Hneq Hnth0 Hnth Hop0 Hop).
      rewrite Hg0, Hg. reflexivity.
  - exfalso.
    pose proof (find_none _ _ Hfind sa (nth_error_In _ _ _ _ Hnth)) as Hfalse.
    cbv beta in Hfalse.
    rewrite Hop, Hg, Z.eqb_refl in Hfalse.
    assert (Hgrefl : gvcid_eqb g g = true) by (apply gvcid_eqb_eq; reflexivity).
    rewrite Hgrefl in Hfalse. discriminate.
Qed.

Definition get_active_sa_key (ctx : sdls_ctx) (sa : sdls_sa) : Z * list Z :=
  if sa_svc sa =? SDLS_SVC_CLEAR then (SDLS_OK, repeat 0 32)
  else match get_key ctx (sa_ekid sa) with
       | None => (SDLS_ERR_KEY_NOT_FOUND, [])
       | Some ke =>
           if negb (ke_type ke =? KEY_TYPE_SESSION) then (SDLS_ERR_KEY_TYPE, [])
           else if ke_state ke =? KEY_ACTIVE then (SDLS_OK, ke_bytes ke)
           else (SDLS_ERR_KEY_STATE, [])
       end.

(** * CCSDS 355.0-B-2 TC ApplySecurity & ProcessSecurity *)

Definition tc_apply_security (ctx : sdls_ctx) (plain_frame : list Z)
  : Z * sdls_ctx * list Z :=
  if (length plain_frame <? 5)%nat then (SDLS_ERR_FRAME_TOO_SHORT, ctx, [])
  else if (1024 <? length plain_frame)%nat then (SDLS_ERR_FRAME_TOO_LONG, ctx, [])
  else
    match tc_unpack_hdr (firstn 5 plain_frame) with
    | None => (SDLS_ERR_INVALID_HEADER, ctx, [])
    | Some hdr =>
        if negb ((tc_tfvn hdr =? 0) && (tc_spare hdr =? 0)) then
          (SDLS_ERR_INVALID_HEADER, ctx, [])
        else if negb (tc_ctrl_cmd hdr =? 0) then
          (SDLS_ERR_CTRL_CMD_FRAME, ctx, [])
        else if negb (tc_frame_len hdr + 1 =? Z.of_nat (length plain_frame)) then
          (SDLS_ERR_FRAME_LEN_MISMATCH, ctx, [])
        else
          let g := mkGvcid SDLS_DIR_TC (tc_tfvn hdr) (tc_scid hdr) (tc_vcid hdr) in
          match find_operational_sa ctx g with
          | None =>
              (SDLS_ERR_SA_NOT_FOUND,
               ctx_log_event ctx SDLS_EID_SPI_INVALID 0 SDLS_ERR_SA_NOT_FOUND false, [])
          | Some sa =>
              let svc := sa_svc sa in
              let tag_len := sdls_tag_len svc in
              let pt := skipn 5 plain_frame in
              let out_len := (5 + 6 + length pt + tag_len)%nat in
              if (1024 <? out_len)%nat then (SDLS_ERR_FRAME_TOO_LONG, ctx, [])
              else
                let '(k_rc, key_bs) := get_active_sa_key ctx sa in
                if negb (k_rc =? SDLS_OK) then (k_rc, ctx, [])
                else if sa_arsn sa =? SDLS_UINT32_MAX then
                  (SDLS_ERR_ARSN_EXHAUSTED, ctx, [])
                else
                  let next_arsn := sa_arsn sa + 1 in
                  let new_hdr := mkTcHdr (tc_tfvn hdr) (tc_bypass hdr) (tc_ctrl_cmd hdr)
                                         (tc_spare hdr) (tc_scid hdr) (tc_vcid hdr)
                                         (Z.of_nat out_len - 1) (tc_frame_seq_num hdr) in
                  let prefix := tc_pack_hdr new_hdr ++ u16_to_be (sa_spi sa) ++ u32_to_be next_arsn in
                  let key := bytes_to_aes256_key key_bs in
                  let nonce := sdls_make_nonce (sa_iv_prefix sa) next_arsn in
                  let sa' := mkSa (sa_spi sa) (sa_state sa) (sa_svc sa) (sa_lpid sa)
                                  (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                                  next_arsn (sa_arsnw sa) in
                  if svc =? SDLS_SVC_CLEAR then
                    (SDLS_OK, set_sa ctx (sa_spi sa) sa', prefix ++ pt)
                  else if svc =? SDLS_SVC_ENC then
                    let '(ct, _) := gcm_seal key nonce [] pt in
                    (SDLS_OK, set_sa ctx (sa_spi sa) sa', prefix ++ ct)
                  else if svc =? SDLS_SVC_AUTH then
                    let aad := apply_abm sdls_tc_abm (prefix ++ pt) in
                    let '(_, tag) := gcm_seal key nonce aad [] in
                    (SDLS_OK, set_sa ctx (sa_spi sa) sa', prefix ++ pt ++ tag)
                  else if svc =? SDLS_SVC_AEAD then
                    let aad := apply_abm sdls_tc_abm prefix in
                    let '(ct, tag) := gcm_seal key nonce aad pt in
                    (SDLS_OK, set_sa ctx (sa_spi sa) sa', prefix ++ ct ++ tag)
                  else (SDLS_ERR_INVALID_ARG, ctx, [])
          end
    end.

Definition tc_process_security (ctx : sdls_ctx) (sec_frame : list Z)
  : Z * sdls_ctx * option (sdls_tc_hdr * Z * list Z) :=
  if (length sec_frame <? 5)%nat then (SDLS_ERR_FRAME_TOO_SHORT, ctx, None)
  else if (1024 <? length sec_frame)%nat then (SDLS_ERR_FRAME_TOO_LONG, ctx, None)
  else
    match tc_unpack_hdr (firstn 5 sec_frame) with
    | None => (SDLS_ERR_INVALID_HEADER, ctx, None)
    | Some hdr =>
        if negb ((tc_tfvn hdr =? 0) && (tc_spare hdr =? 0)) then
          (SDLS_ERR_INVALID_HEADER, ctx, None)
        else if negb (tc_ctrl_cmd hdr =? 0) then
          (SDLS_ERR_CTRL_CMD_FRAME, ctx, None)
        else if negb (tc_frame_len hdr + 1 =? Z.of_nat (length sec_frame)) then
          (SDLS_ERR_FRAME_LEN_MISMATCH, ctx, None)
        else if (length sec_frame <? 11)%nat then
          (SDLS_ERR_UNDERFLOW, ctx, None)
        else
          let spi := be_to_u16 (nth 5 sec_frame 0) (nth 6 sec_frame 0) in
          let rx_arsn := be_to_u32 (nth 7 sec_frame 0) (nth 8 sec_frame 0)
                                   (nth 9 sec_frame 0) (nth 10 sec_frame 0) in
          match get_sa ctx spi with
          | None =>
              (SDLS_ERR_SA_NOT_FOUND,
               ctx_log_event ctx SDLS_EID_SPI_INVALID spi SDLS_ERR_SA_NOT_FOUND false, None)
          | Some sa =>
              if negb (sa_state sa =? SA_OPERATIONAL) then
                (SDLS_ERR_SA_STATE,
                 ctx_log_event ctx SDLS_EID_SA_STATE_ERR spi SDLS_ERR_SA_STATE false, None)
              else
                let g := mkGvcid SDLS_DIR_TC (tc_tfvn hdr) (tc_scid hdr) (tc_vcid hdr) in
                if negb (gvcid_eqb (sa_gvcid sa) g) then
                  (SDLS_ERR_SA_GVCID_MISMATCH, ctx, None)
                else
                  let svc := sa_svc sa in
                  let tag_len := sdls_tag_len svc in
                  if (length sec_frame <? 11 + tag_len)%nat then
                    (SDLS_ERR_UNDERFLOW, ctx, None)
                  else
                    let '(k_rc, key_bs) := get_active_sa_key ctx sa in
                    if negb (k_rc =? SDLS_OK) then (k_rc, ctx, None)
                    else
                      let prefix := firstn 11 sec_frame in
                      let payload_len := (length sec_frame - 11 - tag_len)%nat in
                      let payload := firstn payload_len (skipn 11 sec_frame) in
                      let tag := skipn (11 + payload_len) sec_frame in
                      let key := bytes_to_aes256_key key_bs in
                      let nonce := sdls_make_nonce (sa_iv_prefix sa) rx_arsn in
                      let auth_res : Z * option (list Z) :=
                        if svc =? SDLS_SVC_CLEAR then (SDLS_OK, Some payload)
                        else if svc =? SDLS_SVC_ENC then
                          let '(pt, _) := gcm_seal key nonce [] payload in
                          (SDLS_OK, Some pt)
                        else if svc =? SDLS_SVC_AUTH then
                          let aad := apply_abm sdls_tc_abm (prefix ++ payload) in
                          match gcm_open key nonce aad [] tag with
                          | None => (SDLS_ERR_AUTH_FAILED, None)
                          | Some _ => (SDLS_OK, Some payload)
                          end
                        else if svc =? SDLS_SVC_AEAD then
                          let aad := apply_abm sdls_tc_abm prefix in
                          match gcm_open key nonce aad payload tag with
                          | None => (SDLS_ERR_AUTH_FAILED, None)
                          | Some pt => (SDLS_OK, Some pt)
                          end
                        else (SDLS_ERR_INVALID_ARG, None) in
                      match auth_res with
                      | (rc, None) =>
                          let ctx' :=
                            if rc =? SDLS_ERR_AUTH_FAILED
                            then ctx_log_event ctx SDLS_EID_AUTH_ERR spi SDLS_ERR_AUTH_FAILED true
                            else ctx in
                          (rc, ctx', None)
                      | (_, Some pt) =>
                          if negb (arsn_in_window rx_arsn (sa_arsn sa) (sa_arsnw sa)) then
                            (SDLS_ERR_REPLAY,
                             ctx_log_event ctx SDLS_EID_REPLAY_ERR spi SDLS_ERR_REPLAY true, None)
                          else
                            let sa' := mkSa (sa_spi sa) (sa_state sa) (sa_svc sa) (sa_lpid sa)
                                            (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                                            rx_arsn (sa_arsnw sa) in
                            (SDLS_OK, set_sa ctx spi sa', Some (hdr, spi, pt))
                      end
          end
    end.

(** * CCSDS 132.0-B-3 / 355.0-B-2 TM ApplySecurity & ProcessSecurity *)

Definition parse_tm_sec_hdr_len (frame : list Z) (h : tm_hdr) : Z * nat :=
  if tm_sec_hdr_flag h =? 0 then (SDLS_OK, 0%nat)
  else if (length frame <=? 6)%nat then (SDLS_ERR_BAD_SEC_HDR, 0%nat)
  else
    let sh_id := nth 6 frame 0 in
    let shvn := Z.land (Z.shiftr sh_id 6) 3 in
    if negb (shvn =? 0) then (SDLS_ERR_BAD_SEC_HDR, 0%nat)
    else
      let sh_len := Z.to_nat (Z.land sh_id 63 + 1) in
      if (64 <? sh_len)%nat then (SDLS_ERR_BAD_SEC_HDR, 0%nat)
      else (SDLS_OK, sh_len).

Definition tm_apply_security (ctx : sdls_ctx) (h : tm_hdr) (sec_hdr payload : list Z)
  : Z * sdls_ctx * list Z :=
  if negb ((tm_tf_version h =? 0) && (0 <=? tm_scid h) && (tm_scid h <=? 1023) &&
           (0 <=? tm_vcid h) && (tm_vcid h <=? 7)) then
    (SDLS_ERR_INVALID_HEADER, ctx, [])
  else
    let sh_ok :=
      if tm_sec_hdr_flag h =? 0 then Nat.eqb (length sec_hdr) 0
      else if tm_sec_hdr_flag h =? 1 then
        match sec_hdr with
        | [] => false
        | sh0 :: _ =>
            Nat.leb (length sec_hdr) 64 &&
            (Z.land (Z.shiftr sh0 6) 3 =? 0) &&
            (Z.land sh0 63 + 1 =? Z.of_nat (length sec_hdr))
        end
      else false in
    if negb sh_ok then (SDLS_ERR_BAD_SEC_HDR, ctx, [])
    else
      let g := mkGvcid SDLS_DIR_TM (tm_tf_version h) (tm_scid h) (tm_vcid h) in
      match find_operational_sa ctx g with
      | None =>
          (SDLS_ERR_SA_NOT_FOUND,
           ctx_log_event ctx SDLS_EID_SPI_INVALID 0 SDLS_ERR_SA_NOT_FOUND false, [])
      | Some sa =>
          let svc := sa_svc sa in
          let tag_len := sdls_tag_len svc in
          let data_off := (6 + length sec_hdr + 6)%nat in
          if (223 <? data_off + tag_len + 2)%nat then (SDLS_ERR_BAD_SEC_HDR, ctx, [])
          else
            let expected_pt_len := (223 - data_off - tag_len - 2)%nat in
            if negb (Nat.eqb (length payload) expected_pt_len) then
              (SDLS_ERR_FRAME_LEN_MISMATCH, ctx, [])
            else
              let '(k_rc, key_bs) := get_active_sa_key ctx sa in
              if negb (k_rc =? SDLS_OK) then (k_rc, ctx, [])
              else if sa_arsn sa =? SDLS_UINT32_MAX then
                (SDLS_ERR_ARSN_EXHAUSTED, ctx, [])
              else
                let next_arsn := sa_arsn sa + 1 in
                let prefix := tm_pack_hdr h ++ sec_hdr ++ u16_to_be (sa_spi sa) ++ u32_to_be next_arsn in
                let key := bytes_to_aes256_key key_bs in
                let nonce := sdls_make_nonce (sa_iv_prefix sa) next_arsn in
                let body_opt : option (list Z) :=
                  if svc =? SDLS_SVC_CLEAR then Some (prefix ++ payload)
                  else if svc =? SDLS_SVC_ENC then
                    let '(ct, _) := gcm_seal key nonce [] payload in
                    Some (prefix ++ ct)
                  else if svc =? SDLS_SVC_AUTH then
                    let aad := apply_abm sdls_tm_abm (prefix ++ payload) in
                    let '(_, tag) := gcm_seal key nonce aad [] in
                    Some (prefix ++ payload ++ tag)
                  else if svc =? SDLS_SVC_AEAD then
                    let aad := apply_abm sdls_tm_abm prefix in
                    let '(ct, tag) := gcm_seal key nonce aad payload in
                    Some (prefix ++ ct ++ tag)
                  else None in
                match body_opt with
                | None => (SDLS_ERR_INVALID_ARG, ctx, [])
                | Some body =>
                    let fecf := crc16_ccitt body in
                    let out := body ++ u16_to_be fecf in
                    let sa' := mkSa (sa_spi sa) (sa_state sa) (sa_svc sa) (sa_lpid sa)
                                    (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                                    next_arsn (sa_arsnw sa) in
                    (SDLS_OK, set_sa ctx (sa_spi sa) sa', out)
                end
      end.

Definition tm_process_security (ctx : sdls_ctx) (frame : list Z)
  : Z * sdls_ctx * option (tm_hdr * Z * list Z) :=
  if (length frame <? 6)%nat then (SDLS_ERR_FRAME_TOO_SHORT, ctx, None)
  else
    match tm_unpack_hdr (firstn 6 frame) with
    | None => (SDLS_ERR_INVALID_HEADER, ctx, None)
    | Some h =>
        if negb (tm_tf_version h =? 0) then (SDLS_ERR_INVALID_HEADER, ctx, None)
        else
          let '(sh_rc, sh_len) := parse_tm_sec_hdr_len frame h in
          if negb (sh_rc =? SDLS_OK) then (sh_rc, ctx, None)
          else if (length frame <? 6 + sh_len + 6 + 2)%nat then
            (SDLS_ERR_BAD_SEC_HDR, ctx, None)
          else if negb (Nat.eqb (length frame) 223) then
            (SDLS_ERR_FRAME_LEN_MISMATCH, ctx, None)
          else
            let body := firstn 221 frame in
            let expected_fecf := crc16_ccitt body in
            let got_fecf := be_to_u16 (nth 221 frame 0) (nth 222 frame 0) in
            if negb (expected_fecf =? got_fecf) then
              (SDLS_ERR_BAD_FECF,
               ctx_log_event ctx SDLS_EID_FECF_ERR 0 SDLS_ERR_BAD_FECF false, None)
            else
              let sec_off := (6 + sh_len)%nat in
              let spi := be_to_u16 (nth sec_off frame 0) (nth (sec_off + 1) frame 0) in
              let rx_arsn := be_to_u32 (nth (sec_off + 2) frame 0) (nth (sec_off + 3) frame 0)
                                       (nth (sec_off + 4) frame 0) (nth (sec_off + 5) frame 0) in
              match get_sa ctx spi with
              | None =>
                  (SDLS_ERR_SA_NOT_FOUND,
                   ctx_log_event ctx SDLS_EID_SPI_INVALID spi SDLS_ERR_SA_NOT_FOUND false, None)
              | Some sa =>
                  if negb (sa_state sa =? SA_OPERATIONAL) then
                    (SDLS_ERR_SA_STATE,
                     ctx_log_event ctx SDLS_EID_SA_STATE_ERR spi SDLS_ERR_SA_STATE false, None)
                  else
                    let g := mkGvcid SDLS_DIR_TM (tm_tf_version h) (tm_scid h) (tm_vcid h) in
                    if negb (gvcid_eqb (sa_gvcid sa) g) then
                      (SDLS_ERR_SA_GVCID_MISMATCH, ctx, None)
                    else
                      let svc := sa_svc sa in
                      let tag_len := sdls_tag_len svc in
                      let data_off := (sec_off + 6)%nat in
                      if (223 <? data_off + tag_len + 2)%nat then
                        (SDLS_ERR_BAD_SEC_HDR, ctx, None)
                      else
                        let '(k_rc, key_bs) := get_active_sa_key ctx sa in
                        if negb (k_rc =? SDLS_OK) then (k_rc, ctx, None)
                        else
                          let mac_off := (223 - 2 - tag_len)%nat in
                          let prefix := firstn data_off frame in
                          let payload := firstn (mac_off - data_off) (skipn data_off frame) in
                          let tag := firstn tag_len (skipn mac_off frame) in
                          let key := bytes_to_aes256_key key_bs in
                          let nonce := sdls_make_nonce (sa_iv_prefix sa) rx_arsn in
                          let auth_res : Z * option (list Z) :=
                            if svc =? SDLS_SVC_CLEAR then (SDLS_OK, Some payload)
                            else if svc =? SDLS_SVC_ENC then
                              let '(pt, _) := gcm_seal key nonce [] payload in
                              (SDLS_OK, Some pt)
                            else if svc =? SDLS_SVC_AUTH then
                              let aad := apply_abm sdls_tm_abm (prefix ++ payload) in
                              match gcm_open key nonce aad [] tag with
                              | None => (SDLS_ERR_AUTH_FAILED, None)
                              | Some _ => (SDLS_OK, Some payload)
                              end
                            else if svc =? SDLS_SVC_AEAD then
                              let aad := apply_abm sdls_tm_abm prefix in
                              match gcm_open key nonce aad payload tag with
                              | None => (SDLS_ERR_AUTH_FAILED, None)
                              | Some pt => (SDLS_OK, Some pt)
                              end
                            else (SDLS_ERR_INVALID_ARG, None) in
                          match auth_res with
                          | (rc, None) =>
                              let ctx' :=
                                if rc =? SDLS_ERR_AUTH_FAILED
                                then ctx_log_event ctx SDLS_EID_AUTH_ERR spi SDLS_ERR_AUTH_FAILED true
                                else ctx in
                              (rc, ctx', None)
                          | (_, Some pt) =>
                              if negb (arsn_in_window rx_arsn (sa_arsn sa) (sa_arsnw sa)) then
                                (SDLS_ERR_REPLAY,
                                 ctx_log_event ctx SDLS_EID_REPLAY_ERR spi SDLS_ERR_REPLAY true, None)
                              else
                                let sa' := mkSa (sa_spi sa) (sa_state sa) (sa_svc sa) (sa_lpid sa)
                                                (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                                                rx_arsn (sa_arsnw sa) in
                                (SDLS_OK, set_sa ctx spi sa', Some (h, spi, pt))
                          end
              end
    end.

(** * Helper Lemmas for Frame Round-Trip Proofs *)

Lemma arsn_succ_in_window : forall arsn arsnw : Z,
  valid_u32_z arsn ->
  arsn <> SDLS_UINT32_MAX ->
  0 <= arsnw <= SDLS_ARSNW_MAX ->
  arsn_in_window (arsn + 1) arsn arsnw = true.
Proof.
  intros arsn arsnw Hvalid Hne Hw.
  destruct (Z.eq_dec arsnw 0) as [-> | Hnz]; [reflexivity |].
  replace (arsn + 1) with ((arsn + 1) mod u32_mod)
    by (apply Z.mod_small; unfold valid_u32_z, SDLS_UINT32_MAX, u32_mod in *; lia).
  apply arsn_forward_accepted; lia.
Qed.

Lemma tc_unpack_hdr_valid : forall bs h,
  tc_unpack_hdr bs = Some h -> valid_tc_hdr h.
Proof.
  intros bs h H.
  destruct bs as [| b0 [| b1 [| b2 [| b3 [| b4 [| ? ?]]]]]]; try discriminate.
  unfold tc_unpack_hdr in H. inversion H; subst; clear H.
  unfold valid_tc_hdr; simpl.
  assert (Hmask : forall x k, 0 <= k -> 0 <= Z.land x (Z.ones k) < 2 ^ k).
  { intros x k Hk. rewrite Z.land_ones by exact Hk. apply Z.mod_pos_bound.
    apply Z.pow_pos_nonneg; lia. }
  assert (Hlor10 : forall hi lo, 0 <= hi < 4 -> 0 <= lo < 256 -> 0 <= Z.lor (Z.shiftl hi 8) lo < 1024).
  { intros hi lo Hhi Hlo.
    assert (Hnn : 0 <= Z.lor (Z.shiftl hi 8) lo) by (apply Z.lor_nonneg; split; [apply Z.shiftl_nonneg; lia | lia]).
    split; [exact Hnn |].
    destruct (Z.eq_dec (Z.lor (Z.shiftl hi 8) lo) 0) as [-> | Hnz]; [lia |].
    assert (Hpos : 0 < Z.lor (Z.shiftl hi 8) lo) by lia.
    change 1024 with (2 ^ 10). apply Z.log2_lt_pow2; [exact Hpos |].
    destruct (Z_lt_ge_dec (Z.log2 (Z.lor (Z.shiftl hi 8) lo)) 10) as [Hlt | Hge]; [exact Hlt |].
    pose proof (Z.bit_log2 _ Hpos) as Hbl.
    assert (Hbit : forall k, 10 <= k -> Z.testbit (Z.lor (Z.shiftl hi 8) lo) k = false).
    { intros k Hk. rewrite Z.lor_spec, Z.shiftl_spec by lia.
      rewrite (sdls_ubound_testbit_hi hi 2 (k - 8) ltac:(lia) ltac:(change (2^2) with 4; lia) ltac:(lia)),
              (sdls_ubound_testbit_hi lo 8 k ltac:(lia) ltac:(change (2^8) with 256; lia) ltac:(lia)).
      reflexivity. }
    rewrite (Hbit (Z.log2 (Z.lor (Z.shiftl hi 8) lo)) ltac:(lia)) in Hbl. discriminate. }
  repeat split;
    try (apply (Hmask _ 2 ltac:(lia)));
    try (apply (Hmask _ 1 ltac:(lia)));
    try (apply (Hmask _ 6 ltac:(lia)));
    try (apply (Hmask _ 8 ltac:(lia)));
    try (apply Hlor10; [apply (Hmask _ 2 ltac:(lia)) | apply (Hmask _ 8 ltac:(lia))]).
Qed.

Lemma firstn_app_prefix : forall (A : Type) (l1 l2 : list A) (n : nat),
  n = length l1 -> firstn n (l1 ++ l2) = l1.
Proof. intros A l1 l2 n ->. apply firstn_app_len. Qed.

Lemma skipn_app_prefix : forall (A : Type) (l1 l2 : list A) (n : nat),
  n = length l1 -> skipn n (l1 ++ l2) = l2.
Proof. intros A l1 l2 n ->. apply skipn_app_len. Qed.

Ltac contra_rc H :=
  exfalso;
  cbv iota in H;
  match type of H with
  | (?a, _, _) = (?b, _, _) =>
      assert (Hrc_eq : a = b) by (inversion H; reflexivity);
      cbv in Hrc_eq; discriminate Hrc_eq
  end.

Lemma find_operational_sa_ctx_props : forall ctx g sa,
  ctx_valid ctx ->
  find_operational_sa ctx g = Some sa ->
  get_sa ctx (sa_spi sa) = Some sa /\
  sa_state sa = SA_OPERATIONAL /\
  sa_gvcid sa = g /\
  0 <= sa_spi sa < SDLS_MAX_SAS /\
  length (sa_iv_prefix sa) = 8%nat /\
  valid_u32_z (sa_arsn sa) /\
  0 <= sa_arsnw sa <= SDLS_ARSNW_MAX.
Proof.
  intros ctx g sa [Hls [Hlk [Hsa_all _]]] Hfind.
  unfold find_operational_sa in Hfind.
  apply find_some_nth in Hfind as [spi_idx [Hnth Hp]].
  rewrite andb_true_iff, Z.eqb_eq, gvcid_eqb_eq in Hp.
  destruct Hp as [Hop Hg].
  pose proof (Hsa_all spi_idx sa Hnth) as [Hspi_eq [_ [_ [_ [_ [_ [Hiv_len [_ [Harsn_v Harsnw_b]]]]]]]]].
  assert (Hspi_b : 0 <= sa_spi sa < SDLS_MAX_SAS).
  { pose proof (nth_error_in_bounds _ _ _ _ Hnth). rewrite Hls in *. unfold SDLS_MAX_SAS; lia. }
  assert (Hget : get_sa ctx (sa_spi sa) = Some sa).
  { unfold get_sa.
    replace ((0 <=? sa_spi sa) && (sa_spi sa <? SDLS_MAX_SAS)) with true
      by (symmetry; rewrite andb_true_iff, Z.leb_le, Z.ltb_lt; exact Hspi_b).
    replace (Z.to_nat (sa_spi sa)) with spi_idx by lia. exact Hnth. }
  split; [exact Hget | split; [exact Hop | split; [exact Hg | split; [exact Hspi_b |
  split; [exact Hiv_len | split; [exact Harsn_v | exact Harsnw_b]]]]]].
Qed.

(** * Headline Universal Security & Round-Trip Theorems *)

(** Headline Theorem (F-02): TC ApplySecurity fails closed on ARSN = UINT32_MAX without mutating ctx_sas. *)
Theorem tc_apply_rejects_arsn_exhausted : forall ctx plain hdr sa rc ctx' out,
  tc_unpack_hdr (firstn 5 plain) = Some hdr ->
  find_operational_sa ctx (mkGvcid SDLS_DIR_TC (tc_tfvn hdr) (tc_scid hdr) (tc_vcid hdr)) = Some sa ->
  sa_arsn sa = SDLS_UINT32_MAX ->
  tc_apply_security ctx plain = (rc, ctx', out) ->
  rc <> SDLS_OK /\ out = [] /\ ctx_sas ctx' = ctx_sas ctx.
Proof.
  intros ctx plain hdr sa rc ctx' out Hhdr Hfind Hexh Happ.
  unfold tc_apply_security in Happ.
  destruct (length plain <? 5)%nat; [inversion Happ; subst; repeat split; try reflexivity; unfold SDLS_ERR_FRAME_TOO_SHORT, SDLS_OK; lia |].
  destruct (1024 <? length plain)%nat; [inversion Happ; subst; repeat split; try reflexivity; unfold SDLS_ERR_FRAME_TOO_LONG, SDLS_OK; lia |].
  rewrite Hhdr in Happ.
  destruct (negb ((tc_tfvn hdr =? 0) && (tc_spare hdr =? 0))); [inversion Happ; subst; repeat split; try reflexivity; unfold SDLS_ERR_INVALID_HEADER, SDLS_OK; lia |].
  destruct (negb (tc_ctrl_cmd hdr =? 0)); [inversion Happ; subst; repeat split; try reflexivity; unfold SDLS_ERR_CTRL_CMD_FRAME, SDLS_OK; lia |].
  destruct (negb (tc_frame_len hdr + 1 =? Z.of_nat (length plain))); [inversion Happ; subst; repeat split; try reflexivity; unfold SDLS_ERR_FRAME_LEN_MISMATCH, SDLS_OK; lia |].
  rewrite Hfind in Happ.
  cbv zeta in Happ.
  destruct (1024 <? 5 + 6 + length (skipn 5 plain) + sdls_tag_len (sa_svc sa))%nat;
    [inversion Happ; subst; repeat split; try reflexivity; unfold SDLS_ERR_FRAME_TOO_LONG, SDLS_OK; lia |].
  destruct (get_active_sa_key ctx sa) as [k_rc key_bs].
  destruct (negb (k_rc =? SDLS_OK)) eqn:Hkrc;
    [apply negb_true_iff, Z.eqb_neq in Hkrc; inversion Happ; subst; repeat split; assumption || reflexivity |].
  rewrite Hexh, Z.eqb_refl in Happ.
  inversion Happ; subst. repeat split; try reflexivity; unfold SDLS_ERR_ARSN_EXHAUSTED, SDLS_OK; lia.
Qed.

(** Headline Theorem (F-02): TM ApplySecurity fails closed on ARSN = UINT32_MAX without mutating ctx_sas. *)
Theorem tm_apply_rejects_arsn_exhausted : forall ctx h sec_hdr payload sa rc ctx' out,
  find_operational_sa ctx (mkGvcid SDLS_DIR_TM (tm_tf_version h) (tm_scid h) (tm_vcid h)) = Some sa ->
  sa_arsn sa = SDLS_UINT32_MAX ->
  tm_apply_security ctx h sec_hdr payload = (rc, ctx', out) ->
  rc <> SDLS_OK /\ out = [] /\ ctx_sas ctx' = ctx_sas ctx.
Proof.
  intros ctx h sec_hdr payload sa rc ctx' out Hfind Hexh Happ.
  unfold tm_apply_security in Happ.
  destruct (negb ((tm_tf_version h =? 0) && (0 <=? tm_scid h) && (tm_scid h <=? 1023) &&
                  (0 <=? tm_vcid h) && (tm_vcid h <=? 7)));
    [inversion Happ; subst; repeat split; try reflexivity; unfold SDLS_ERR_INVALID_HEADER, SDLS_OK; lia |].
  cbv zeta in Happ.
  match type of Happ with
  | (if negb ?sh then _ else _) = _ =>
      destruct (negb sh); [inversion Happ; subst; repeat split; try reflexivity; unfold SDLS_ERR_BAD_SEC_HDR, SDLS_OK; lia |]
  end.
  rewrite Hfind in Happ.
  cbv zeta in Happ.
  destruct (223 <? 6 + length sec_hdr + 6 + sdls_tag_len (sa_svc sa) + 2)%nat;
    [inversion Happ; subst; repeat split; try reflexivity; unfold SDLS_ERR_BAD_SEC_HDR, SDLS_OK; lia |].
  destruct (negb (length payload =? 223 - (6 + length sec_hdr + 6) - sdls_tag_len (sa_svc sa) - 2)%nat);
    [inversion Happ; subst; repeat split; try reflexivity; unfold SDLS_ERR_FRAME_LEN_MISMATCH, SDLS_OK; lia |].
  destruct (get_active_sa_key ctx sa) as [k_rc key_bs].
  destruct (negb (k_rc =? SDLS_OK)) eqn:Hkrc;
    [apply negb_true_iff, Z.eqb_neq in Hkrc; inversion Happ; subst; repeat split; assumption || reflexivity |].
  rewrite Hexh, Z.eqb_refl in Happ.
  inversion Happ; subst. repeat split; try reflexivity; unfold SDLS_ERR_ARSN_EXHAUSTED, SDLS_OK; lia.
Qed.

(** Headline Theorem: TC AEAD (AES-256-GCM) ApplySecurity -> ProcessSecurity round-trip. *)
Theorem tc_aead_roundtrip : forall ctx plain ctx_tx prot sa,
  ctx_valid ctx ->
  sa_svc sa = SDLS_SVC_AEAD ->
  tc_apply_security ctx plain = (SDLS_OK, ctx_tx, prot) ->
  (exists hdr, tc_unpack_hdr (firstn 5 plain) = Some hdr /\
    find_operational_sa ctx (mkGvcid SDLS_DIR_TC (tc_tfvn hdr) (tc_scid hdr) (tc_vcid hdr)) = Some sa) ->
  exists hdr_p ctx_rx,
    tc_process_security ctx prot = (SDLS_OK, ctx_rx, Some (hdr_p, sa_spi sa, skipn 5 plain)) /\
    ctx_sas ctx_rx = ctx_sas ctx_tx.
Proof.
  intros ctx plain ctx_tx prot sa Hval Hsvc Happ [hdr [Hhdr Hfind]].
  unfold tc_apply_security in Happ.
  destruct (length plain <? 5)%nat eqn:Hshort; [contra_rc Happ |].
  destruct (1024 <? length plain)%nat eqn:Hlong; [contra_rc Happ |].
  rewrite Hhdr in Happ.
  destruct (negb ((tc_tfvn hdr =? 0) && (tc_spare hdr =? 0))) eqn:Htfsp; [contra_rc Happ |].
  destruct (negb (tc_ctrl_cmd hdr =? 0)) eqn:Hcc; [contra_rc Happ |].
  destruct (negb (tc_frame_len hdr + 1 =? Z.of_nat (length plain))) eqn:Hfl; [contra_rc Happ |].
  rewrite Hfind, Hsvc in Happ.
  replace (sdls_tag_len SDLS_SVC_AEAD) with 16%nat in Happ by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_CLEAR) with false in Happ by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_ENC) with false in Happ by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_AUTH) with false in Happ by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_AEAD) with true in Happ by reflexivity.
  cbv zeta in Happ.
  set (pt := skipn 5 plain) in *.
  set (out_len := (5 + 6 + length pt + 16)%nat) in *.
  destruct (1024 <? out_len)%nat eqn:Hout_hi; [contra_rc Happ |].
  destruct (get_active_sa_key ctx sa) as [k_rc key_bs] eqn:Hkey.
  destruct (negb (k_rc =? SDLS_OK)) eqn:Hkrc; [apply negb_true_iff, Z.eqb_neq in Hkrc; inversion Happ; subst; contradiction |].
  destruct (sa_arsn sa =? SDLS_UINT32_MAX) eqn:Hexh; [contra_rc Happ |].
  apply Z.eqb_neq in Hexh.
  set (next_arsn := sa_arsn sa + 1) in *.
  set (new_hdr := mkTcHdr (tc_tfvn hdr) (tc_bypass hdr) (tc_ctrl_cmd hdr)
                          (tc_spare hdr) (tc_scid hdr) (tc_vcid hdr)
                          (Z.of_nat out_len - 1) (tc_frame_seq_num hdr)) in *.
  set (prefix := tc_pack_hdr new_hdr ++ u16_to_be (sa_spi sa) ++ u32_to_be next_arsn) in *.
  set (aad := apply_abm sdls_tc_abm prefix) in *.
  set (nonce := sdls_make_nonce (sa_iv_prefix sa) next_arsn) in *.
  destruct (gcm_seal (bytes_to_aes256_key key_bs) nonce aad pt) as [ct tag] eqn:Hseal.
  assert (Hprot_eq : prefix ++ ct ++ tag = prot) by (inversion Happ; reflexivity).
  assert (Hctx_tx : set_sa ctx (sa_spi sa) (mkSa (sa_spi sa) (sa_state sa) SDLS_SVC_AEAD (sa_lpid sa)
                                                 (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                                                 next_arsn (sa_arsnw sa)) = ctx_tx)
    by (inversion Happ; reflexivity).
  clear Happ.
  destruct (find_operational_sa_ctx_props ctx _ sa Hval Hfind) as [Hget_sa [Hop_sa [Hg_sa [Hspi_b [Hiv_len [Harsn_v Harsnw_b]]]]]].
  assert (Hnext_v : valid_u32_z next_arsn) by (unfold next_arsn, valid_u32_z, SDLS_UINT32_MAX, u32_mod in *; lia).
  assert (Hct_len : length ct = length pt) by (unfold gcm_seal in Hseal; inversion Hseal; subst; apply gctr_with_rk_length).
  assert (Htag_len : length tag = 16%nat) by (unfold gcm_seal in Hseal; inversion Hseal; subst; apply gcm_compute_tag_with_rk_length).
  assert (Hpref_len : length prefix = 11%nat) by (unfold prefix; rewrite !length_app; reflexivity).
  assert (Hprot_len : length prot = out_len) by (rewrite <- Hprot_eq, !length_app, Hpref_len, Hct_len, Htag_len; unfold out_len; lia).
  assert (Hnewhdr_val : valid_tc_hdr new_hdr).
  { pose proof (tc_unpack_hdr_valid _ _ Hhdr) as [? [? [? [? [? [? [? ?]]]]]]].
    apply Nat.ltb_ge in Hout_hi.
    unfold valid_tc_hdr, new_hdr, out_len in *;
      cbn [tc_tfvn tc_bypass tc_ctrl_cmd tc_spare tc_scid tc_vcid tc_frame_len tc_frame_seq_num].
    repeat split; lia. }
  assert (Hf5 : firstn 5 prot = tc_pack_hdr new_hdr).
  { rewrite <- Hprot_eq. unfold prefix. rewrite <- !app_assoc. apply firstn_app_prefix. reflexivity. }
  assert (Hf11 : firstn 11 prot = prefix) by (rewrite <- Hprot_eq; apply firstn_app_prefix; symmetry; exact Hpref_len).
  assert (Hs11 : skipn 11 prot = ct ++ tag) by (rewrite <- Hprot_eq; apply skipn_app_prefix; symmetry; exact Hpref_len).
  assert (Hspi_dec : be_to_u16 (nth 5 prot 0) (nth 6 prot 0) = sa_spi sa).
  { rewrite <- Hprot_eq. unfold prefix. rewrite <- !app_assoc.
    rewrite !(app_nth2 (tc_pack_hdr new_hdr)) by (cbn [tc_pack_hdr length]; lia).
    cbn [tc_pack_hdr length Nat.sub u16_to_be app nth].
    apply be_to_u16_roundtrip. unfold valid_u16_z, SDLS_MAX_SAS in *; lia. }
  assert (Harsn_dec : be_to_u32 (nth 7 prot 0) (nth 8 prot 0) (nth 9 prot 0) (nth 10 prot 0) = next_arsn).
  { rewrite <- Hprot_eq. unfold prefix. rewrite <- !app_assoc.
    rewrite !(app_nth2 (tc_pack_hdr new_hdr)) by (cbn [tc_pack_hdr length]; lia).
    cbn [tc_pack_hdr length Nat.sub u16_to_be u32_to_be app nth].
    apply be_to_u32_roundtrip. exact Hnext_v. }
  exists new_hdr, (set_sa ctx (sa_spi sa) (mkSa (sa_spi sa) (sa_state sa) (sa_svc sa) (sa_lpid sa)
                                                 (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                                                 next_arsn (sa_arsnw sa))).
  split; [| rewrite <- Hctx_tx, Hsvc; reflexivity].
  unfold tc_process_security.
  rewrite Hprot_len.
  replace (out_len <? 5)%nat with false by (symmetry; apply Nat.ltb_ge; unfold out_len; lia).
  rewrite Hout_hi, Hf5, (tc_hdr_roundtrip new_hdr Hnewhdr_val).
  unfold new_hdr at 1 2 3 4 5 6 7; cbn [tc_tfvn tc_spare tc_ctrl_cmd tc_frame_len tc_scid tc_vcid].
  rewrite Htfsp, Hcc.
  replace (Z.of_nat out_len - 1 + 1 =? Z.of_nat out_len) with true by (symmetry; apply Z.eqb_eq; lia).
  cbn [negb].
  replace (out_len <? 11)%nat with false by (symmetry; apply Nat.ltb_ge; unfold out_len; lia).
  rewrite Hspi_dec, Harsn_dec, Hget_sa, Hop_sa, Z.eqb_refl; cbn [negb].
  rewrite Hg_sa.
  replace (gvcid_eqb (mkGvcid SDLS_DIR_TC (tc_tfvn hdr) (tc_scid hdr) (tc_vcid hdr))
                     (mkGvcid SDLS_DIR_TC (tc_tfvn hdr) (tc_scid hdr) (tc_vcid hdr))) with true
    by (symmetry; apply gvcid_eqb_eq; reflexivity).
  cbn [negb]. rewrite Hsvc.
  replace (sdls_tag_len SDLS_SVC_AEAD) with 16%nat by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_CLEAR) with false by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_ENC) with false by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_AUTH) with false by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_AEAD) with true by reflexivity.
  replace (out_len <? 11 + 16)%nat with false by (symmetry; apply Nat.ltb_ge; unfold out_len; lia).
  rewrite Hkey, Hkrc, Hf11, Hs11.
  replace (out_len - 11 - 16)%nat with (length ct) by (unfold out_len; lia).
  rewrite firstn_app_len.
  assert (Htag_dec : skipn (11 + length ct) prot = tag).
  { rewrite <- Hprot_eq, app_assoc.
    replace (11 + length ct)%nat with (length (prefix ++ ct)) by (rewrite length_app, Hpref_len; lia).
    apply skipn_app_len. }
  rewrite Htag_dec. fold aad nonce.
  assert (Hnonce_pos : (length nonce > 0)%nat) by (unfold nonce; rewrite sdls_make_nonce_len by exact Hiv_len; lia).
  rewrite (gcm_open_seal_id _ nonce aad pt ct tag Hnonce_pos Hseal).
  replace (arsn_in_window next_arsn (sa_arsn sa) (sa_arsnw sa)) with true
    by (unfold next_arsn; symmetry; apply arsn_succ_in_window; assumption).
  cbn [negb]. reflexivity.
Qed.

(** Headline Theorem: TC Clear Mode ApplySecurity -> ProcessSecurity round-trip. *)
Theorem tc_clear_roundtrip : forall ctx plain ctx_tx prot sa,
  ctx_valid ctx ->
  sa_svc sa = SDLS_SVC_CLEAR ->
  tc_apply_security ctx plain = (SDLS_OK, ctx_tx, prot) ->
  (exists hdr, tc_unpack_hdr (firstn 5 plain) = Some hdr /\
    find_operational_sa ctx (mkGvcid SDLS_DIR_TC (tc_tfvn hdr) (tc_scid hdr) (tc_vcid hdr)) = Some sa) ->
  exists hdr_p ctx_rx,
    tc_process_security ctx prot = (SDLS_OK, ctx_rx, Some (hdr_p, sa_spi sa, skipn 5 plain)) /\
    ctx_sas ctx_rx = ctx_sas ctx_tx.
Proof.
  intros ctx plain ctx_tx prot sa Hval Hsvc Happ [hdr [Hhdr Hfind]].
  unfold tc_apply_security in Happ.
  destruct (length plain <? 5)%nat; [contra_rc Happ |].
  destruct (1024 <? length plain)%nat; [contra_rc Happ |].
  rewrite Hhdr in Happ.
  destruct (negb ((tc_tfvn hdr =? 0) && (tc_spare hdr =? 0))) eqn:Htfsp; [contra_rc Happ |].
  destruct (negb (tc_ctrl_cmd hdr =? 0)) eqn:Hcc; [contra_rc Happ |].
  destruct (negb (tc_frame_len hdr + 1 =? Z.of_nat (length plain))) eqn:Hfl; [contra_rc Happ |].
  rewrite Hfind, Hsvc in Happ.
  replace (sdls_tag_len SDLS_SVC_CLEAR) with 0%nat in Happ by reflexivity.
  replace (SDLS_SVC_CLEAR =? SDLS_SVC_CLEAR) with true in Happ by reflexivity.
  cbv zeta in Happ.
  set (pt := skipn 5 plain) in *.
  set (out_len := (5 + 6 + length pt + 0)%nat) in *.
  destruct (1024 <? out_len)%nat eqn:Hout_hi; [contra_rc Happ |].
  destruct (get_active_sa_key ctx sa) as [k_rc key_bs] eqn:Hkey.
  destruct (negb (k_rc =? SDLS_OK)) eqn:Hkrc; [apply negb_true_iff, Z.eqb_neq in Hkrc; inversion Happ; subst; contradiction |].
  destruct (sa_arsn sa =? SDLS_UINT32_MAX) eqn:Hexh; [contra_rc Happ |].
  apply Z.eqb_neq in Hexh.
  set (next_arsn := sa_arsn sa + 1) in *.
  set (new_hdr := mkTcHdr (tc_tfvn hdr) (tc_bypass hdr) (tc_ctrl_cmd hdr)
                          (tc_spare hdr) (tc_scid hdr) (tc_vcid hdr)
                          (Z.of_nat out_len - 1) (tc_frame_seq_num hdr)) in *.
  set (prefix := tc_pack_hdr new_hdr ++ u16_to_be (sa_spi sa) ++ u32_to_be next_arsn) in *.
  assert (Hprot_eq : prefix ++ pt = prot) by (inversion Happ; reflexivity).
  assert (Hctx_tx : set_sa ctx (sa_spi sa) (mkSa (sa_spi sa) (sa_state sa) SDLS_SVC_CLEAR (sa_lpid sa)
                                                 (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                                                 next_arsn (sa_arsnw sa)) = ctx_tx)
    by (inversion Happ; reflexivity).
  clear Happ.
  destruct (find_operational_sa_ctx_props ctx _ sa Hval Hfind) as [Hget_sa [Hop_sa [Hg_sa [Hspi_b [_ [Harsn_v Harsnw_b]]]]]].
  assert (Hnext_v : valid_u32_z next_arsn) by (unfold next_arsn, valid_u32_z, SDLS_UINT32_MAX, u32_mod in *; lia).
  assert (Hpref_len : length prefix = 11%nat) by (unfold prefix; rewrite !length_app; reflexivity).
  assert (Hprot_len : length prot = out_len) by (rewrite <- Hprot_eq, length_app, Hpref_len; unfold out_len; lia).
  assert (Hnewhdr_val : valid_tc_hdr new_hdr).
  { pose proof (tc_unpack_hdr_valid _ _ Hhdr) as [? [? [? [? [? [? [? ?]]]]]]].
    apply Nat.ltb_ge in Hout_hi.
    unfold valid_tc_hdr, new_hdr, out_len in *;
      cbn [tc_tfvn tc_bypass tc_ctrl_cmd tc_spare tc_scid tc_vcid tc_frame_len tc_frame_seq_num].
    repeat split; lia. }
  assert (Hf5 : firstn 5 prot = tc_pack_hdr new_hdr).
  { rewrite <- Hprot_eq. unfold prefix. rewrite <- !app_assoc. apply firstn_app_prefix. reflexivity. }
  assert (Hs11 : skipn 11 prot = pt) by (rewrite <- Hprot_eq; apply skipn_app_prefix; symmetry; exact Hpref_len).
  assert (Hspi_dec : be_to_u16 (nth 5 prot 0) (nth 6 prot 0) = sa_spi sa).
  { rewrite <- Hprot_eq. unfold prefix. rewrite <- !app_assoc.
    rewrite !(app_nth2 (tc_pack_hdr new_hdr)) by (cbn [tc_pack_hdr length]; lia).
    cbn [tc_pack_hdr length Nat.sub u16_to_be app nth].
    apply be_to_u16_roundtrip. unfold valid_u16_z, SDLS_MAX_SAS in *; lia. }
  assert (Harsn_dec : be_to_u32 (nth 7 prot 0) (nth 8 prot 0) (nth 9 prot 0) (nth 10 prot 0) = next_arsn).
  { rewrite <- Hprot_eq. unfold prefix. rewrite <- !app_assoc.
    rewrite !(app_nth2 (tc_pack_hdr new_hdr)) by (cbn [tc_pack_hdr length]; lia).
    cbn [tc_pack_hdr length Nat.sub u16_to_be u32_to_be app nth].
    apply be_to_u32_roundtrip. exact Hnext_v. }
  exists new_hdr, (set_sa ctx (sa_spi sa) (mkSa (sa_spi sa) (sa_state sa) (sa_svc sa) (sa_lpid sa)
                                                 (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                                                 next_arsn (sa_arsnw sa))).
  split; [| rewrite <- Hctx_tx, Hsvc; reflexivity].
  unfold tc_process_security.
  rewrite Hprot_len.
  replace (out_len <? 5)%nat with false by (symmetry; apply Nat.ltb_ge; unfold out_len; lia).
  rewrite Hout_hi, Hf5, (tc_hdr_roundtrip new_hdr Hnewhdr_val).
  unfold new_hdr at 1 2 3 4 5 6 7; cbn [tc_tfvn tc_spare tc_ctrl_cmd tc_frame_len tc_scid tc_vcid].
  rewrite Htfsp, Hcc.
  replace (Z.of_nat out_len - 1 + 1 =? Z.of_nat out_len) with true by (symmetry; apply Z.eqb_eq; lia).
  cbn [negb].
  replace (out_len <? 11)%nat with false by (symmetry; apply Nat.ltb_ge; unfold out_len; lia).
  rewrite Hspi_dec, Harsn_dec, Hget_sa, Hop_sa, Z.eqb_refl; cbn [negb].
  rewrite Hg_sa.
  replace (gvcid_eqb (mkGvcid SDLS_DIR_TC (tc_tfvn hdr) (tc_scid hdr) (tc_vcid hdr))
                     (mkGvcid SDLS_DIR_TC (tc_tfvn hdr) (tc_scid hdr) (tc_vcid hdr))) with true
    by (symmetry; apply gvcid_eqb_eq; reflexivity).
  cbn [negb]. rewrite Hsvc.
  replace (sdls_tag_len SDLS_SVC_CLEAR) with 0%nat by reflexivity.
  replace (SDLS_SVC_CLEAR =? SDLS_SVC_CLEAR) with true by reflexivity.
  replace (out_len <? 11 + 0)%nat with false by (symmetry; apply Nat.ltb_ge; unfold out_len; lia).
  rewrite Hkey, Hkrc, Hs11.
  replace (out_len - 11 - 0)%nat with (length pt) by (unfold out_len; lia).
  rewrite firstn_all.
  replace (arsn_in_window next_arsn (sa_arsn sa) (sa_arsnw sa)) with true
    by (unfold next_arsn; symmetry; apply arsn_succ_in_window; assumption).
  cbn [negb]. reflexivity.
Qed.

(** Headline Theorem (F-09): TC AUTH (GMAC) ApplySecurity -> ProcessSecurity round-trip. *)
Theorem tc_auth_roundtrip : forall ctx plain ctx_tx prot sa,
  ctx_valid ctx ->
  sa_svc sa = SDLS_SVC_AUTH ->
  tc_apply_security ctx plain = (SDLS_OK, ctx_tx, prot) ->
  (exists hdr, tc_unpack_hdr (firstn 5 plain) = Some hdr /\
    find_operational_sa ctx (mkGvcid SDLS_DIR_TC (tc_tfvn hdr) (tc_scid hdr) (tc_vcid hdr)) = Some sa) ->
  exists hdr_p ctx_rx,
    tc_process_security ctx prot = (SDLS_OK, ctx_rx, Some (hdr_p, sa_spi sa, skipn 5 plain)) /\
    ctx_sas ctx_rx = ctx_sas ctx_tx.
Proof.
  intros ctx plain ctx_tx prot sa Hval Hsvc Happ [hdr [Hhdr Hfind]].
  unfold tc_apply_security in Happ.
  destruct (length plain <? 5)%nat; [contra_rc Happ |].
  destruct (1024 <? length plain)%nat; [contra_rc Happ |].
  rewrite Hhdr in Happ.
  destruct (negb ((tc_tfvn hdr =? 0) && (tc_spare hdr =? 0))) eqn:Htfsp; [contra_rc Happ |].
  destruct (negb (tc_ctrl_cmd hdr =? 0)) eqn:Hcc; [contra_rc Happ |].
  destruct (negb (tc_frame_len hdr + 1 =? Z.of_nat (length plain))) eqn:Hfl; [contra_rc Happ |].
  rewrite Hfind, Hsvc in Happ.
  replace (sdls_tag_len SDLS_SVC_AUTH) with 16%nat in Happ by reflexivity.
  replace (SDLS_SVC_AUTH =? SDLS_SVC_CLEAR) with false in Happ by reflexivity.
  replace (SDLS_SVC_AUTH =? SDLS_SVC_ENC) with false in Happ by reflexivity.
  replace (SDLS_SVC_AUTH =? SDLS_SVC_AUTH) with true in Happ by reflexivity.
  cbv zeta in Happ.
  set (pt := skipn 5 plain) in *.
  set (out_len := (5 + 6 + length pt + 16)%nat) in *.
  destruct (1024 <? out_len)%nat eqn:Hout_hi; [contra_rc Happ |].
  destruct (get_active_sa_key ctx sa) as [k_rc key_bs] eqn:Hkey.
  destruct (negb (k_rc =? SDLS_OK)) eqn:Hkrc; [apply negb_true_iff, Z.eqb_neq in Hkrc; inversion Happ; subst; contradiction |].
  destruct (sa_arsn sa =? SDLS_UINT32_MAX) eqn:Hexh; [contra_rc Happ |].
  apply Z.eqb_neq in Hexh.
  set (next_arsn := sa_arsn sa + 1) in *.
  set (new_hdr := mkTcHdr (tc_tfvn hdr) (tc_bypass hdr) (tc_ctrl_cmd hdr)
                          (tc_spare hdr) (tc_scid hdr) (tc_vcid hdr)
                          (Z.of_nat out_len - 1) (tc_frame_seq_num hdr)) in *.
  set (prefix := tc_pack_hdr new_hdr ++ u16_to_be (sa_spi sa) ++ u32_to_be next_arsn) in *.
  set (aad := apply_abm sdls_tc_abm (prefix ++ pt)) in *.
  set (nonce := sdls_make_nonce (sa_iv_prefix sa) next_arsn) in *.
  destruct (gcm_seal (bytes_to_aes256_key key_bs) nonce aad []) as [ct0 tag] eqn:Hseal.
  assert (Hprot_eq : prefix ++ pt ++ tag = prot) by (inversion Happ; reflexivity).
  assert (Hctx_tx : set_sa ctx (sa_spi sa) (mkSa (sa_spi sa) (sa_state sa) SDLS_SVC_AUTH (sa_lpid sa)
                                                 (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                                                 next_arsn (sa_arsnw sa)) = ctx_tx)
    by (inversion Happ; reflexivity).
  clear Happ.
  destruct (find_operational_sa_ctx_props ctx _ sa Hval Hfind) as [Hget_sa [Hop_sa [Hg_sa [Hspi_b [Hiv_len [Harsn_v Harsnw_b]]]]]].
  assert (Hnext_v : valid_u32_z next_arsn) by (unfold next_arsn, valid_u32_z, SDLS_UINT32_MAX, u32_mod in *; lia).
  assert (Hct0_nil : ct0 = []) by (unfold gcm_seal in Hseal; inversion Hseal; reflexivity).
  assert (Htag_len : length tag = 16%nat) by (unfold gcm_seal in Hseal; inversion Hseal; subst; apply gcm_compute_tag_with_rk_length).
  assert (Hpref_len : length prefix = 11%nat) by (unfold prefix; rewrite !length_app; reflexivity).
  assert (Hprot_len : length prot = out_len) by (rewrite <- Hprot_eq, !length_app, Hpref_len, Htag_len; unfold out_len; lia).
  assert (Hnewhdr_val : valid_tc_hdr new_hdr).
  { pose proof (tc_unpack_hdr_valid _ _ Hhdr) as [? [? [? [? [? [? [? ?]]]]]]].
    apply Nat.ltb_ge in Hout_hi.
    unfold valid_tc_hdr, new_hdr, out_len in *;
      cbn [tc_tfvn tc_bypass tc_ctrl_cmd tc_spare tc_scid tc_vcid tc_frame_len tc_frame_seq_num].
    repeat split; lia. }
  assert (Hf5 : firstn 5 prot = tc_pack_hdr new_hdr).
  { rewrite <- Hprot_eq. unfold prefix. rewrite <- !app_assoc. apply firstn_app_prefix. reflexivity. }
  assert (Hf11 : firstn 11 prot = prefix) by (rewrite <- Hprot_eq; apply firstn_app_prefix; symmetry; exact Hpref_len).
  assert (Hs11 : skipn 11 prot = pt ++ tag) by (rewrite <- Hprot_eq; apply skipn_app_prefix; symmetry; exact Hpref_len).
  assert (Hspi_dec : be_to_u16 (nth 5 prot 0) (nth 6 prot 0) = sa_spi sa).
  { rewrite <- Hprot_eq. unfold prefix. rewrite <- !app_assoc.
    rewrite !(app_nth2 (tc_pack_hdr new_hdr)) by (cbn [tc_pack_hdr length]; lia).
    cbn [tc_pack_hdr length Nat.sub u16_to_be app nth].
    apply be_to_u16_roundtrip. unfold valid_u16_z, SDLS_MAX_SAS in *; lia. }
  assert (Harsn_dec : be_to_u32 (nth 7 prot 0) (nth 8 prot 0) (nth 9 prot 0) (nth 10 prot 0) = next_arsn).
  { rewrite <- Hprot_eq. unfold prefix. rewrite <- !app_assoc.
    rewrite !(app_nth2 (tc_pack_hdr new_hdr)) by (cbn [tc_pack_hdr length]; lia).
    cbn [tc_pack_hdr length Nat.sub u16_to_be u32_to_be app nth].
    apply be_to_u32_roundtrip. exact Hnext_v. }
  exists new_hdr, (set_sa ctx (sa_spi sa) (mkSa (sa_spi sa) (sa_state sa) (sa_svc sa) (sa_lpid sa)
                                                 (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                                                 next_arsn (sa_arsnw sa))).
  split; [| rewrite <- Hctx_tx, Hsvc; reflexivity].
  unfold tc_process_security.
  rewrite Hprot_len.
  replace (out_len <? 5)%nat with false by (symmetry; apply Nat.ltb_ge; unfold out_len; lia).
  rewrite Hout_hi, Hf5, (tc_hdr_roundtrip new_hdr Hnewhdr_val).
  unfold new_hdr at 1 2 3 4 5 6 7; cbn [tc_tfvn tc_spare tc_ctrl_cmd tc_frame_len tc_scid tc_vcid].
  rewrite Htfsp, Hcc.
  replace (Z.of_nat out_len - 1 + 1 =? Z.of_nat out_len) with true by (symmetry; apply Z.eqb_eq; lia).
  cbn [negb].
  replace (out_len <? 11)%nat with false by (symmetry; apply Nat.ltb_ge; unfold out_len; lia).
  rewrite Hspi_dec, Harsn_dec, Hget_sa, Hop_sa, Z.eqb_refl; cbn [negb].
  rewrite Hg_sa.
  replace (gvcid_eqb (mkGvcid SDLS_DIR_TC (tc_tfvn hdr) (tc_scid hdr) (tc_vcid hdr))
                     (mkGvcid SDLS_DIR_TC (tc_tfvn hdr) (tc_scid hdr) (tc_vcid hdr))) with true
    by (symmetry; apply gvcid_eqb_eq; reflexivity).
  cbn [negb]. rewrite Hsvc.
  replace (sdls_tag_len SDLS_SVC_AUTH) with 16%nat by reflexivity.
  replace (SDLS_SVC_AUTH =? SDLS_SVC_CLEAR) with false by reflexivity.
  replace (SDLS_SVC_AUTH =? SDLS_SVC_ENC) with false by reflexivity.
  replace (SDLS_SVC_AUTH =? SDLS_SVC_AUTH) with true by reflexivity.
  replace (out_len <? 11 + 16)%nat with false by (symmetry; apply Nat.ltb_ge; unfold out_len; lia).
  rewrite Hkey, Hkrc, Hf11, Hs11.
  replace (out_len - 11 - 16)%nat with (length pt) by (unfold out_len; lia).
  rewrite firstn_app_len.
  assert (Htag_dec : skipn (11 + length pt) prot = tag).
  { rewrite <- Hprot_eq, app_assoc.
    replace (11 + length pt)%nat with (length (prefix ++ pt)) by (rewrite length_app, Hpref_len; lia).
    apply skipn_app_len. }
  rewrite Htag_dec. fold aad nonce.
  assert (Hnonce_pos : (length nonce > 0)%nat) by (unfold nonce; rewrite sdls_make_nonce_len by exact Hiv_len; lia).
  subst ct0.
  rewrite (gcm_open_seal_id _ nonce aad [] [] tag Hnonce_pos Hseal).
  replace (arsn_in_window next_arsn (sa_arsn sa) (sa_arsnw sa)) with true
    by (unfold next_arsn; symmetry; apply arsn_succ_in_window; assumption).
  cbn [negb]. reflexivity.
Qed.

(** Headline Theorem (F-09): TC ENC (AES-256-GCTR) ApplySecurity -> ProcessSecurity round-trip. *)
Theorem tc_enc_roundtrip : forall ctx plain ctx_tx prot sa,
  ctx_valid ctx ->
  sa_svc sa = SDLS_SVC_ENC ->
  tc_apply_security ctx plain = (SDLS_OK, ctx_tx, prot) ->
  (exists hdr, tc_unpack_hdr (firstn 5 plain) = Some hdr /\
    find_operational_sa ctx (mkGvcid SDLS_DIR_TC (tc_tfvn hdr) (tc_scid hdr) (tc_vcid hdr)) = Some sa) ->
  exists hdr_p ctx_rx,
    tc_process_security ctx prot = (SDLS_OK, ctx_rx, Some (hdr_p, sa_spi sa, skipn 5 plain)) /\
    ctx_sas ctx_rx = ctx_sas ctx_tx.
Proof.
  intros ctx plain ctx_tx prot sa Hval Hsvc Happ [hdr [Hhdr Hfind]].
  unfold tc_apply_security in Happ.
  destruct (length plain <? 5)%nat; [contra_rc Happ |].
  destruct (1024 <? length plain)%nat; [contra_rc Happ |].
  rewrite Hhdr in Happ.
  destruct (negb ((tc_tfvn hdr =? 0) && (tc_spare hdr =? 0))) eqn:Htfsp; [contra_rc Happ |].
  destruct (negb (tc_ctrl_cmd hdr =? 0)) eqn:Hcc; [contra_rc Happ |].
  destruct (negb (tc_frame_len hdr + 1 =? Z.of_nat (length plain))) eqn:Hfl; [contra_rc Happ |].
  rewrite Hfind, Hsvc in Happ.
  replace (sdls_tag_len SDLS_SVC_ENC) with 0%nat in Happ by reflexivity.
  replace (SDLS_SVC_ENC =? SDLS_SVC_CLEAR) with false in Happ by reflexivity.
  replace (SDLS_SVC_ENC =? SDLS_SVC_ENC) with true in Happ by reflexivity.
  cbv zeta in Happ.
  set (pt := skipn 5 plain) in *.
  set (out_len := (5 + 6 + length pt + 0)%nat) in *.
  destruct (1024 <? out_len)%nat eqn:Hout_hi; [contra_rc Happ |].
  destruct (get_active_sa_key ctx sa) as [k_rc key_bs] eqn:Hkey.
  destruct (negb (k_rc =? SDLS_OK)) eqn:Hkrc; [apply negb_true_iff, Z.eqb_neq in Hkrc; inversion Happ; subst; contradiction |].
  destruct (sa_arsn sa =? SDLS_UINT32_MAX) eqn:Hexh; [contra_rc Happ |].
  apply Z.eqb_neq in Hexh.
  set (next_arsn := sa_arsn sa + 1) in *.
  set (new_hdr := mkTcHdr (tc_tfvn hdr) (tc_bypass hdr) (tc_ctrl_cmd hdr)
                          (tc_spare hdr) (tc_scid hdr) (tc_vcid hdr)
                          (Z.of_nat out_len - 1) (tc_frame_seq_num hdr)) in *.
  set (prefix := tc_pack_hdr new_hdr ++ u16_to_be (sa_spi sa) ++ u32_to_be next_arsn) in *.
  set (nonce := sdls_make_nonce (sa_iv_prefix sa) next_arsn) in *.
  destruct (gcm_seal (bytes_to_aes256_key key_bs) nonce [] pt) as [ct tag1] eqn:Hseal.
  assert (Hprot_eq : prefix ++ ct = prot) by (inversion Happ; reflexivity).
  assert (Hctx_tx : set_sa ctx (sa_spi sa) (mkSa (sa_spi sa) (sa_state sa) SDLS_SVC_ENC (sa_lpid sa)
                                                 (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                                                 next_arsn (sa_arsnw sa)) = ctx_tx)
    by (inversion Happ; reflexivity).
  clear Happ.
  destruct (find_operational_sa_ctx_props ctx _ sa Hval Hfind) as [Hget_sa [Hop_sa [Hg_sa [Hspi_b [_ [Harsn_v Harsnw_b]]]]]].
  assert (Hnext_v : valid_u32_z next_arsn) by (unfold next_arsn, valid_u32_z, SDLS_UINT32_MAX, u32_mod in *; lia).
  assert (Hct_len : length ct = length pt) by (unfold gcm_seal in Hseal; inversion Hseal; subst; apply gctr_with_rk_length).
  assert (Hpref_len : length prefix = 11%nat) by (unfold prefix; rewrite !length_app; reflexivity).
  assert (Hprot_len : length prot = out_len) by (rewrite <- Hprot_eq, length_app, Hpref_len, Hct_len; unfold out_len; lia).
  assert (Hnewhdr_val : valid_tc_hdr new_hdr).
  { pose proof (tc_unpack_hdr_valid _ _ Hhdr) as [? [? [? [? [? [? [? ?]]]]]]].
    apply Nat.ltb_ge in Hout_hi.
    unfold valid_tc_hdr, new_hdr, out_len in *;
      cbn [tc_tfvn tc_bypass tc_ctrl_cmd tc_spare tc_scid tc_vcid tc_frame_len tc_frame_seq_num].
    repeat split; lia. }
  assert (Hf5 : firstn 5 prot = tc_pack_hdr new_hdr).
  { rewrite <- Hprot_eq. unfold prefix. rewrite <- !app_assoc. apply firstn_app_prefix. reflexivity. }
  assert (Hs11 : skipn 11 prot = ct) by (rewrite <- Hprot_eq; apply skipn_app_prefix; symmetry; exact Hpref_len).
  assert (Hspi_dec : be_to_u16 (nth 5 prot 0) (nth 6 prot 0) = sa_spi sa).
  { rewrite <- Hprot_eq. unfold prefix. rewrite <- !app_assoc.
    rewrite !(app_nth2 (tc_pack_hdr new_hdr)) by (cbn [tc_pack_hdr length]; lia).
    cbn [tc_pack_hdr length Nat.sub u16_to_be app nth].
    apply be_to_u16_roundtrip. unfold valid_u16_z, SDLS_MAX_SAS in *; lia. }
  assert (Harsn_dec : be_to_u32 (nth 7 prot 0) (nth 8 prot 0) (nth 9 prot 0) (nth 10 prot 0) = next_arsn).
  { rewrite <- Hprot_eq. unfold prefix. rewrite <- !app_assoc.
    rewrite !(app_nth2 (tc_pack_hdr new_hdr)) by (cbn [tc_pack_hdr length]; lia).
    cbn [tc_pack_hdr length Nat.sub u16_to_be u32_to_be app nth].
    apply be_to_u32_roundtrip. exact Hnext_v. }
  exists new_hdr, (set_sa ctx (sa_spi sa) (mkSa (sa_spi sa) (sa_state sa) (sa_svc sa) (sa_lpid sa)
                                                 (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                                                 next_arsn (sa_arsnw sa))).
  split; [| rewrite <- Hctx_tx, Hsvc; reflexivity].
  unfold tc_process_security.
  rewrite Hprot_len.
  replace (out_len <? 5)%nat with false by (symmetry; apply Nat.ltb_ge; unfold out_len; lia).
  rewrite Hout_hi, Hf5, (tc_hdr_roundtrip new_hdr Hnewhdr_val).
  unfold new_hdr at 1 2 3 4 5 6 7; cbn [tc_tfvn tc_spare tc_ctrl_cmd tc_frame_len tc_scid tc_vcid].
  rewrite Htfsp, Hcc.
  replace (Z.of_nat out_len - 1 + 1 =? Z.of_nat out_len) with true by (symmetry; apply Z.eqb_eq; lia).
  cbn [negb].
  replace (out_len <? 11)%nat with false by (symmetry; apply Nat.ltb_ge; unfold out_len; lia).
  rewrite Hspi_dec, Harsn_dec, Hget_sa, Hop_sa, Z.eqb_refl; cbn [negb].
  rewrite Hg_sa.
  replace (gvcid_eqb (mkGvcid SDLS_DIR_TC (tc_tfvn hdr) (tc_scid hdr) (tc_vcid hdr))
                     (mkGvcid SDLS_DIR_TC (tc_tfvn hdr) (tc_scid hdr) (tc_vcid hdr))) with true
    by (symmetry; apply gvcid_eqb_eq; reflexivity).
  cbn [negb]. rewrite Hsvc.
  replace (sdls_tag_len SDLS_SVC_ENC) with 0%nat by reflexivity.
  replace (SDLS_SVC_ENC =? SDLS_SVC_CLEAR) with false by reflexivity.
  replace (SDLS_SVC_ENC =? SDLS_SVC_ENC) with true by reflexivity.
  replace (out_len <? 11 + 0)%nat with false by (symmetry; apply Nat.ltb_ge; unfold out_len; lia).
  rewrite Hkey, Hkrc, Hs11.
  replace (out_len - 11 - 0)%nat with (length ct) by (unfold out_len; lia).
  rewrite firstn_all. fold nonce.
  destruct (gcm_seal (bytes_to_aes256_key key_bs) nonce [] ct) as [pt' tag2] eqn:Hdec.
  rewrite (gcm_seal_enc_involutive _ _ _ _ _ _ _ Hseal Hdec).
  replace (arsn_in_window next_arsn (sa_arsn sa) (sa_arsnw sa)) with true
    by (unfold next_arsn; symmetry; apply arsn_succ_in_window; assumption).
  cbn [negb]. reflexivity.
Qed.

(** Helper: TM ApplySecurity output frame is a valid 223-byte TM frame with valid FECF. *)
Lemma tm_apply_security_frame_props : forall ctx h sec_hdr payload ctx_tx frame,
  valid_tm_hdr h ->
  Forall valid_byte_z sec_hdr ->
  Forall valid_byte_z payload ->
  tm_apply_security ctx h sec_hdr payload = (SDLS_OK, ctx_tx, frame) ->
  length frame = 223%nat /\
  Forall CcsdsGf256.valid_byte frame /\
  exists fecf, tm_unpack_frame_len 223 frame = Some (h, skipn 6 (firstn 221 frame), fecf).
Proof.
  intros ctx h sec_hdr payload ctx_tx frame Hhv Hshv Hptv Happ.
  unfold tm_apply_security in Happ.
  destruct Hhv as [Htf [Hsc [Hvc [Hocf [Hmc [Hvfc [Hsh [Hsy [Hpo [Hsl Hfhp]]]]]]]]]].
  replace ((tm_tf_version h =? 0) && (0 <=? tm_scid h) && (tm_scid h <=? 1023) &&
           (0 <=? tm_vcid h) && (tm_vcid h <=? 7)) with true in Happ
    by (symmetry; rewrite !andb_true_iff, Z.eqb_eq, !Z.leb_le; lia).
  cbn [negb] in Happ. cbv zeta in Happ.
  match type of Happ with
  | (if negb ?sh then _ else _) = _ => destruct (negb sh); [contra_rc Happ |]
  end.
  destruct (find_operational_sa ctx _) as [sa |] eqn:Hfind; [| contra_rc Happ].
  cbv zeta in Happ.
  set (svc := sa_svc sa) in *.
  set (tag_len := sdls_tag_len svc) in *.
  set (data_off := (6 + length sec_hdr + 6)%nat) in *.
  destruct (223 <? data_off + tag_len + 2)%nat eqn:Hdo; [contra_rc Happ |].
  destruct (negb (length payload =? 223 - data_off - tag_len - 2)%nat) eqn:Hpl; [contra_rc Happ |].
  apply Nat.ltb_ge in Hdo. apply negb_false_iff, Nat.eqb_eq in Hpl.
  destruct (get_active_sa_key ctx sa) as [k_rc key_bs] eqn:Hkey.
  destruct (negb (k_rc =? SDLS_OK)) eqn:Hkrc; [apply negb_true_iff, Z.eqb_neq in Hkrc; inversion Happ; subst; contradiction |].
  destruct (sa_arsn sa =? SDLS_UINT32_MAX); [contra_rc Happ |].
  set (next_arsn := sa_arsn sa + 1) in *.
  set (prefix := tm_pack_hdr h ++ sec_hdr ++ u16_to_be (sa_spi sa) ++ u32_to_be next_arsn) in *.
  assert (Hpref_len : length prefix = data_off)
    by (unfold prefix, data_off; rewrite !length_app; cbn [tm_pack_hdr u16_to_be u32_to_be length]; lia).
  assert (Hpref_v : Forall valid_byte_z prefix).
  { unfold prefix. repeat (apply Forall_app; split).
    - apply tm_pack_hdr_valid.
    - exact Hshv.
    - apply u16_to_be_valid.
    - apply u32_to_be_valid. }
  assert (Hbody_ex : exists body,
    body ++ u16_to_be (crc16_ccitt body) = frame /\
    length body = 221%nat /\ Forall valid_byte_z body /\ firstn 6 body = tm_pack_hdr h).
  { destruct (svc =? SDLS_SVC_CLEAR) eqn:Hcl; cbv iota in Happ.
    - apply Z.eqb_eq in Hcl.
      assert (Htl : tag_len = 0%nat) by (unfold tag_len; rewrite Hcl; reflexivity).
      exists (prefix ++ payload). inversion Happ; subst.
      split; [reflexivity | split; [rewrite length_app, Hpref_len, Hpl; lia | split; [apply Forall_app; split; assumption | unfold prefix; rewrite <- !app_assoc; apply firstn_app_prefix; reflexivity]]].
    - destruct (svc =? SDLS_SVC_ENC) eqn:Hen; cbv iota in Happ.
      + apply Z.eqb_eq in Hen.
        assert (Htl : tag_len = 0%nat) by (unfold tag_len; rewrite Hen; reflexivity).
        match type of Happ with
        | context[gcm_seal ?k ?n ?a ?p] => destruct (gcm_seal k n a p) as [ct tag] eqn:Hseal
        end.
        cbv iota in Happ. exists (prefix ++ ct). inversion Happ; subst.
        pose proof (gcm_seal_valid_bytes _ _ _ _ _ _ Hptv Hseal) as [Hctv _].
        assert (Hctl : length ct = length payload) by (unfold gcm_seal in Hseal; inversion Hseal; subst; apply gctr_with_rk_length).
        split; [reflexivity | split; [rewrite length_app, Hpref_len, Hctl, Hpl; lia | split; [apply Forall_app; split; assumption | unfold prefix; rewrite <- !app_assoc; apply firstn_app_prefix; reflexivity]]].
      + destruct (svc =? SDLS_SVC_AUTH) eqn:Hau; cbv iota in Happ.
        * apply Z.eqb_eq in Hau.
          assert (Htl : tag_len = 16%nat) by (unfold tag_len; rewrite Hau; reflexivity).
          match type of Happ with
          | context[gcm_seal ?k ?n ?a ?p] => destruct (gcm_seal k n a p) as [ct tag] eqn:Hseal
          end.
          cbv iota in Happ. exists (prefix ++ payload ++ tag). inversion Happ; subst.
          pose proof (gcm_seal_valid_bytes _ _ _ _ _ _ ltac:(constructor) Hseal) as [_ Htagv].
          assert (Htagl : length tag = 16%nat) by (unfold gcm_seal in Hseal; inversion Hseal; subst; apply gcm_compute_tag_with_rk_length).
          split; [reflexivity | split; [rewrite !length_app, Hpref_len, Hpl, Htagl; lia | split; [apply Forall_app; split; [exact Hpref_v | apply Forall_app; split; assumption] | unfold prefix; rewrite <- !app_assoc; apply firstn_app_prefix; reflexivity]]].
        * destruct (svc =? SDLS_SVC_AEAD) eqn:Hae; cbv iota in Happ; [| contra_rc Happ].
          apply Z.eqb_eq in Hae.
          assert (Htl : tag_len = 16%nat) by (unfold tag_len; rewrite Hae; reflexivity).
          match type of Happ with
          | context[gcm_seal ?k ?n ?a ?p] => destruct (gcm_seal k n a p) as [ct tag] eqn:Hseal
          end.
          cbv iota in Happ. exists (prefix ++ ct ++ tag). inversion Happ; subst.
          pose proof (gcm_seal_valid_bytes _ _ _ _ _ _ Hptv Hseal) as [Hctv Htagv].
          assert (Hctl : length ct = length payload) by (unfold gcm_seal in Hseal; inversion Hseal; subst; apply gctr_with_rk_length).
          assert (Htagl : length tag = 16%nat) by (unfold gcm_seal in Hseal; inversion Hseal; subst; apply gcm_compute_tag_with_rk_length).
          split; [reflexivity | split; [rewrite !length_app, Hpref_len, Hctl, Hpl, Htagl; lia | split; [apply Forall_app; split; [exact Hpref_v | apply Forall_app; split; assumption] | unfold prefix; rewrite <- !app_assoc; apply firstn_app_prefix; reflexivity]]]. }
  destruct Hbody_ex as [body [Hframe_eq [Hbl [Hbv Hf6b]]]].
  assert (Hfl223 : length frame = 223%nat) by (rewrite <- Hframe_eq, length_app, Hbl; reflexivity).
  assert (Hf221 : firstn 221 frame = body) by (rewrite <- Hframe_eq; apply firstn_app_prefix; symmetry; exact Hbl).
  assert (Hfecf_v : valid_u16 (crc16_ccitt body))
    by (unfold crc16_ccitt; apply crc16_fold_bound; [unfold crc16_init, valid_u16; lia | exact Hbv]).
  split; [exact Hfl223 |].
  split; [rewrite <- Hframe_eq; apply Forall_app; split; [exact Hbv | apply u16_to_be_valid] |].
  exists (crc16_ccitt body).
  unfold tm_unpack_frame_len.
  rewrite Hfl223. cbn [Nat.leb Nat.eqb Nat.sub negb orb].
  rewrite Hf221.
  assert (Hnth221 : nth 221 frame 0 = Z.land (Z.shiftr (crc16_ccitt body) 8) 255).
  { rewrite <- Hframe_eq, app_nth2 by (rewrite Hbl; lia). rewrite Hbl; reflexivity. }
  assert (Hnth222 : nth 222 frame 0 = Z.land (crc16_ccitt body) 255).
  { rewrite <- Hframe_eq, app_nth2 by (rewrite Hbl; lia). rewrite Hbl; reflexivity. }
  rewrite Hnth221, Hnth222.
  change 255 with 0xff.
  rewrite (u16_recombine (crc16_ccitt body) Hfecf_v), Z.eqb_refl; cbn [negb].
  rewrite Hf6b, (tm_hdr_roundtrip h ltac:(unfold valid_tm_hdr; repeat split; lia)), Htf; cbn [Z.eqb negb].
  reflexivity.
Qed.

(** Headline Theorem: TM AEAD (AES-256-GCM + CRC-16 FECF) ApplySecurity -> ProcessSecurity
 *  universal round-trip INCLUDING arbitrary MCFC (byte 2) mutation and FECF recomputation. *)
Theorem tm_aead_roundtrip_mcfc_mutable : forall ctx h payload ctx_tx frame sa new_mcfc,
  ctx_valid ctx ->
  valid_tm_hdr h ->
  tm_sec_hdr_flag h = 0 ->
  Forall valid_byte_z payload ->
  0 <= new_mcfc < 256 ->
  sa_svc sa = SDLS_SVC_AEAD ->
  find_operational_sa ctx (mkGvcid SDLS_DIR_TM (tm_tf_version h) (tm_scid h) (tm_vcid h)) = Some sa ->
  tm_apply_security ctx h [] payload = (SDLS_OK, ctx_tx, frame) ->
  let body_mut := list_set 2 new_mcfc (firstn 221 frame) in
  let frame_mut := body_mut ++ u16_to_be (crc16_ccitt body_mut) in
  let h_mut := mkTmHdr (tm_tf_version h) (tm_scid h) (tm_vcid h) (tm_ocf_flag h)
                       new_mcfc (tm_vc_frame_cnt h) (tm_sec_hdr_flag h)
                       (tm_sync_flag h) (tm_pkt_order_flag h) (tm_seg_len_id h) (tm_fhp h) in
  exists ctx_rx,
    tm_process_security ctx frame_mut = (SDLS_OK, ctx_rx, Some (h_mut, sa_spi sa, payload)) /\
    ctx_sas ctx_rx = ctx_sas ctx_tx.
Proof.
  intros ctx h payload ctx_tx frame sa new_mcfc Hval Hhv Hsh0 Hptv Hmc Hsvc Hfind Happ.
  unfold tm_apply_security in Happ.
  destruct Hhv as [Htf [Hsc [Hvc [Hocf [Hmc0 [Hvfc [Hsh [Hsy [Hpo [Hsl Hfhp]]]]]]]]]].
  replace ((tm_tf_version h =? 0) && (0 <=? tm_scid h) && (tm_scid h <=? 1023) &&
           (0 <=? tm_vcid h) && (tm_vcid h <=? 7)) with true in Happ
    by (symmetry; rewrite !andb_true_iff, Z.eqb_eq, !Z.leb_le; lia).
  rewrite Hsh0 in Happ. cbn [Z.eqb negb length Nat.eqb] in Happ.
  rewrite Hfind, Hsvc in Happ.
  replace (sdls_tag_len SDLS_SVC_AEAD) with 16%nat in Happ by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_CLEAR) with false in Happ by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_ENC) with false in Happ by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_AUTH) with false in Happ by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_AEAD) with true in Happ by reflexivity.
  cbv zeta in Happ. cbn [Nat.add Nat.sub] in Happ.
  replace (223 <? 30)%nat with false in Happ by reflexivity.
  destruct (Nat.eqb (length payload) 193) eqn:Hpl; [| cbn [negb] in Happ; contra_rc Happ].
  apply Nat.eqb_eq in Hpl. cbn [negb] in Happ.
  destruct (get_active_sa_key ctx sa) as [k_rc key_bs] eqn:Hkey.
  destruct (negb (k_rc =? SDLS_OK)) eqn:Hkrc; [apply negb_true_iff, Z.eqb_neq in Hkrc; inversion Happ; subst; contradiction |].
  destruct (sa_arsn sa =? SDLS_UINT32_MAX) eqn:Hexh; [contra_rc Happ |].
  apply Z.eqb_neq in Hexh.
  set (next_arsn := sa_arsn sa + 1) in *.
  set (prefix := tm_pack_hdr h ++ [] ++ u16_to_be (sa_spi sa) ++ u32_to_be next_arsn) in *.
  set (aad := apply_abm sdls_tm_abm prefix) in *.
  set (nonce := sdls_make_nonce (sa_iv_prefix sa) next_arsn) in *.
  destruct (gcm_seal (bytes_to_aes256_key key_bs) nonce aad payload) as [ct tag] eqn:Hseal.
  assert (Hframe_eq : (prefix ++ ct ++ tag) ++ u16_to_be (crc16_ccitt (prefix ++ ct ++ tag)) = frame)
    by (inversion Happ; reflexivity).
  assert (Hctx_tx : set_sa ctx (sa_spi sa) (mkSa (sa_spi sa) (sa_state sa) SDLS_SVC_AEAD (sa_lpid sa)
                                                 (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                                                 next_arsn (sa_arsnw sa)) = ctx_tx)
    by (inversion Happ; reflexivity).
  clear Happ.
  set (h_mut := mkTmHdr (tm_tf_version h) (tm_scid h) (tm_vcid h) (tm_ocf_flag h)
                        new_mcfc (tm_vc_frame_cnt h) (tm_sec_hdr_flag h)
                        (tm_sync_flag h) (tm_pkt_order_flag h) (tm_seg_len_id h) (tm_fhp h)).
  set (prefix_mut := tm_pack_hdr h_mut ++ u16_to_be (sa_spi sa) ++ u32_to_be next_arsn).
  destruct (find_operational_sa_ctx_props ctx _ sa Hval Hfind) as [Hget_sa [Hop_sa [Hg_sa [Hspi_b [Hiv_len [Harsn_v Harsnw_b]]]]]].
  assert (Hnext_v : valid_u32_z next_arsn) by (unfold next_arsn, valid_u32_z, SDLS_UINT32_MAX, u32_mod in *; lia).
  assert (Hct_len : length ct = 193%nat) by (unfold gcm_seal in Hseal; inversion Hseal; subst; rewrite gctr_with_rk_length; exact Hpl).
  assert (Htag_len : length tag = 16%nat) by (unfold gcm_seal in Hseal; inversion Hseal; subst; apply gcm_compute_tag_with_rk_length).
  assert (Hpref_len : length prefix = 12%nat) by (unfold prefix; rewrite !length_app; reflexivity).
  assert (Hprefm_len : length prefix_mut = 12%nat) by (unfold prefix_mut; rewrite !length_app; reflexivity).
  assert (Hbody_len : length (prefix ++ ct ++ tag) = 221%nat) by (rewrite !length_app, Hpref_len, Hct_len, Htag_len; reflexivity).
  assert (Hf221 : firstn 221 frame = prefix ++ ct ++ tag) by (rewrite <- Hframe_eq; apply firstn_app_prefix; symmetry; exact Hbody_len).
  assert (Hlist_set_2 : list_set 2 new_mcfc (prefix ++ ct ++ tag) = prefix_mut ++ ct ++ tag).
  { unfold prefix, prefix_mut, tm_pack_hdr, h_mut; simpl.
    replace (Z.land new_mcfc 255) with new_mcfc; [reflexivity |].
    change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
    symmetry. apply Z.mod_small. change (2^8) with 256; lia. }
  cbv zeta. rewrite Hf221, Hlist_set_2.
  set (body_mut := prefix_mut ++ ct ++ tag).
  set (fecf_mut := crc16_ccitt body_mut).
  remember (body_mut ++ u16_to_be fecf_mut) as frame_mut eqn:Hfm_eq.
  assert (Hbm_len : length body_mut = 221%nat) by (unfold body_mut; rewrite !length_app, Hprefm_len, Hct_len, Htag_len; reflexivity).
  assert (Hfm_len : length frame_mut = 223%nat) by (rewrite Hfm_eq, length_app, Hbm_len; reflexivity).
  assert (Hbm_valid : Forall CcsdsGf256.valid_byte body_mut).
  { pose proof (gcm_seal_valid_bytes _ _ _ _ _ _ Hptv Hseal) as [Hctv Htagv].
    unfold body_mut, prefix_mut.
    repeat (apply Forall_app; split); [apply tm_pack_hdr_valid | apply u16_to_be_valid | apply u32_to_be_valid | exact Hctv | exact Htagv]. }
  assert (Hfecf_u16 : valid_u16_z fecf_mut)
    by (unfold fecf_mut, crc16_ccitt; exact (crc16_fold_bound body_mut crc16_init ltac:(unfold crc16_init, valid_u16; lia) Hbm_valid)).
  assert (Hhmut_valid : valid_tm_hdr h_mut).
  { unfold valid_tm_hdr, h_mut;
      cbn [tm_tf_version tm_scid tm_vcid tm_ocf_flag tm_mc_frame_cnt tm_vc_frame_cnt
           tm_sec_hdr_flag tm_sync_flag tm_pkt_order_flag tm_seg_len_id tm_fhp]; repeat split; lia. }
  assert (Hf6 : firstn 6 frame_mut = tm_pack_hdr h_mut)
    by (rewrite Hfm_eq; unfold body_mut, prefix_mut; rewrite <- !app_assoc; apply firstn_app_prefix; reflexivity).
  assert (Hf221_mut : firstn 221 frame_mut = body_mut) by (rewrite Hfm_eq; apply firstn_app_prefix; symmetry; exact Hbm_len).
  assert (Hfecf_dec : be_to_u16 (nth 221 frame_mut 0) (nth 222 frame_mut 0) = fecf_mut).
  { rewrite Hfm_eq, !app_nth2 by (rewrite Hbm_len; lia). rewrite Hbm_len; cbn [Nat.sub u16_to_be nth].
    apply be_to_u16_roundtrip. exact Hfecf_u16. }
  assert (Hspi_dec : be_to_u16 (nth 6 frame_mut 0) (nth 7 frame_mut 0) = sa_spi sa).
  { rewrite Hfm_eq; unfold body_mut, prefix_mut; rewrite <- !app_assoc.
    rewrite !(app_nth2 (tm_pack_hdr h_mut)) by (cbn [tm_pack_hdr length]; lia).
    cbn [tm_pack_hdr length Nat.sub u16_to_be app nth].
    apply be_to_u16_roundtrip. unfold valid_u16_z, SDLS_MAX_SAS in *; lia. }
  assert (Harsn_dec : be_to_u32 (nth 8 frame_mut 0) (nth 9 frame_mut 0) (nth 10 frame_mut 0) (nth 11 frame_mut 0) = next_arsn).
  { rewrite Hfm_eq; unfold body_mut, prefix_mut; rewrite <- !app_assoc.
    rewrite !(app_nth2 (tm_pack_hdr h_mut)) by (cbn [tm_pack_hdr length]; lia).
    cbn [tm_pack_hdr length Nat.sub u16_to_be u32_to_be app nth].
    apply be_to_u32_roundtrip. exact Hnext_v. }
  assert (Haad_eq : apply_abm sdls_tm_abm prefix_mut = aad).
  { unfold aad, prefix, prefix_mut; cbn [app].
    apply (tm_abm_mcfc_ocf_invariant h new_mcfc (tm_ocf_flag h) (u16_to_be (sa_spi sa) ++ u32_to_be next_arsn)). }
  exists (set_sa ctx (sa_spi sa) (mkSa (sa_spi sa) (sa_state sa) (sa_svc sa) (sa_lpid sa)
                                       (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                                       next_arsn (sa_arsnw sa))).
  split; [| rewrite <- Hctx_tx, Hsvc; reflexivity].
  unfold tm_process_security.
  rewrite Hfm_len, Hf6, (tm_hdr_roundtrip h_mut Hhmut_valid).
  replace (223 <? 6)%nat with false by reflexivity.
  replace (223 =? 223)%nat with true by reflexivity. cbn [negb].
  unfold h_mut at 1 2 3 4 5; cbn [tm_tf_version tm_sec_hdr_flag tm_scid tm_vcid].
  rewrite Htf, Hsh0. unfold parse_tm_sec_hdr_len; cbn [tm_sec_hdr_flag Z.eqb negb Nat.add].
  replace (223 <? 14)%nat with false by reflexivity.
  rewrite Hf221_mut. fold fecf_mut. rewrite Hfecf_dec, Z.eqb_refl; cbn [negb].
  rewrite Hspi_dec, Harsn_dec, Hget_sa, Hop_sa, Z.eqb_refl; cbn [negb].
  rewrite Hg_sa, Htf.
  replace (gvcid_eqb (mkGvcid SDLS_DIR_TM 0 (tm_scid h) (tm_vcid h))
                     (mkGvcid SDLS_DIR_TM 0 (tm_scid h) (tm_vcid h))) with true
    by (symmetry; apply gvcid_eqb_eq; reflexivity).
  cbn [negb]. rewrite Hsvc.
  replace (sdls_tag_len SDLS_SVC_AEAD) with 16%nat by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_CLEAR) with false by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_ENC) with false by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_AUTH) with false by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_AEAD) with true by reflexivity.
  cbn [Nat.add Nat.sub].
  replace (223 <? 30)%nat with false by reflexivity.
  rewrite Hkey, Hkrc.
  assert (Hf12 : firstn 12 frame_mut = prefix_mut)
    by (rewrite Hfm_eq; unfold body_mut; rewrite <- app_assoc; apply firstn_app_prefix; symmetry; exact Hprefm_len).
  assert (Hpl_dec : firstn 193 (skipn 12 frame_mut) = ct).
  { rewrite Hfm_eq; unfold body_mut; rewrite <- !app_assoc.
    rewrite (skipn_app_prefix _ prefix_mut _ 12 (eq_sym Hprefm_len)).
    apply firstn_app_prefix; symmetry; exact Hct_len. }
  assert (Htag_dec : firstn 16 (skipn 205 frame_mut) = tag).
  { rewrite Hfm_eq; unfold body_mut; rewrite app_assoc.
    replace 205%nat with (length (prefix_mut ++ ct)) by (rewrite length_app, Hprefm_len, Hct_len; reflexivity).
    rewrite <- app_assoc, skipn_app_len. apply firstn_app_prefix; symmetry; exact Htag_len. }
  rewrite Hf12, Hpl_dec, Htag_dec, Haad_eq. fold nonce.
  assert (Hnonce_pos : (length nonce > 0)%nat) by (unfold nonce; rewrite sdls_make_nonce_len by exact Hiv_len; lia).
  rewrite (gcm_open_seal_id _ nonce aad payload ct tag Hnonce_pos Hseal).
  replace (arsn_in_window next_arsn (sa_arsn sa) (sa_arsnw sa)) with true
    by (unfold next_arsn; symmetry; apply arsn_succ_in_window; assumption).
  cbn [negb]. reflexivity.
Qed.

(** Headline Theorem (F-09): TM AUTH (GMAC + CRC-16 FECF) ApplySecurity -> ProcessSecurity
 *  universal round-trip INCLUDING arbitrary MCFC mutation and FECF recomputation. *)
Theorem tm_auth_roundtrip_mcfc_mutable : forall ctx h payload ctx_tx frame sa new_mcfc,
  ctx_valid ctx ->
  valid_tm_hdr h ->
  tm_sec_hdr_flag h = 0 ->
  Forall valid_byte_z payload ->
  0 <= new_mcfc < 256 ->
  sa_svc sa = SDLS_SVC_AUTH ->
  find_operational_sa ctx (mkGvcid SDLS_DIR_TM (tm_tf_version h) (tm_scid h) (tm_vcid h)) = Some sa ->
  tm_apply_security ctx h [] payload = (SDLS_OK, ctx_tx, frame) ->
  let body_mut := list_set 2 new_mcfc (firstn 221 frame) in
  let frame_mut := body_mut ++ u16_to_be (crc16_ccitt body_mut) in
  let h_mut := mkTmHdr (tm_tf_version h) (tm_scid h) (tm_vcid h) (tm_ocf_flag h)
                       new_mcfc (tm_vc_frame_cnt h) (tm_sec_hdr_flag h)
                       (tm_sync_flag h) (tm_pkt_order_flag h) (tm_seg_len_id h) (tm_fhp h) in
  exists ctx_rx,
    tm_process_security ctx frame_mut = (SDLS_OK, ctx_rx, Some (h_mut, sa_spi sa, payload)) /\
    ctx_sas ctx_rx = ctx_sas ctx_tx.
Proof.
  intros ctx h payload ctx_tx frame sa new_mcfc Hval Hhv Hsh0 Hptv Hmc Hsvc Hfind Happ.
  unfold tm_apply_security in Happ.
  destruct Hhv as [Htf [Hsc [Hvc [Hocf [Hmc0 [Hvfc [Hsh [Hsy [Hpo [Hsl Hfhp]]]]]]]]]].
  replace ((tm_tf_version h =? 0) && (0 <=? tm_scid h) && (tm_scid h <=? 1023) &&
           (0 <=? tm_vcid h) && (tm_vcid h <=? 7)) with true in Happ
    by (symmetry; rewrite !andb_true_iff, Z.eqb_eq, !Z.leb_le; lia).
  rewrite Hsh0 in Happ. cbn [Z.eqb negb length Nat.eqb] in Happ.
  rewrite Hfind, Hsvc in Happ.
  replace (sdls_tag_len SDLS_SVC_AUTH) with 16%nat in Happ by reflexivity.
  replace (SDLS_SVC_AUTH =? SDLS_SVC_CLEAR) with false in Happ by reflexivity.
  replace (SDLS_SVC_AUTH =? SDLS_SVC_ENC) with false in Happ by reflexivity.
  replace (SDLS_SVC_AUTH =? SDLS_SVC_AUTH) with true in Happ by reflexivity.
  cbv zeta in Happ. cbn [Nat.add Nat.sub] in Happ.
  replace (223 <? 30)%nat with false in Happ by reflexivity.
  destruct (Nat.eqb (length payload) 193) eqn:Hpl; [| cbn [negb] in Happ; contra_rc Happ].
  apply Nat.eqb_eq in Hpl. cbn [negb] in Happ.
  destruct (get_active_sa_key ctx sa) as [k_rc key_bs] eqn:Hkey.
  destruct (negb (k_rc =? SDLS_OK)) eqn:Hkrc; [apply negb_true_iff, Z.eqb_neq in Hkrc; inversion Happ; subst; contradiction |].
  destruct (sa_arsn sa =? SDLS_UINT32_MAX) eqn:Hexh; [contra_rc Happ |].
  apply Z.eqb_neq in Hexh.
  set (next_arsn := sa_arsn sa + 1) in *.
  set (prefix := tm_pack_hdr h ++ [] ++ u16_to_be (sa_spi sa) ++ u32_to_be next_arsn) in *.
  set (aad := apply_abm sdls_tm_abm (prefix ++ payload)) in *.
  set (nonce := sdls_make_nonce (sa_iv_prefix sa) next_arsn) in *.
  destruct (gcm_seal (bytes_to_aes256_key key_bs) nonce aad []) as [ct0 tag] eqn:Hseal.
  assert (Hframe_eq : (prefix ++ payload ++ tag) ++ u16_to_be (crc16_ccitt (prefix ++ payload ++ tag)) = frame)
    by (inversion Happ; reflexivity).
  assert (Hctx_tx : set_sa ctx (sa_spi sa) (mkSa (sa_spi sa) (sa_state sa) SDLS_SVC_AUTH (sa_lpid sa)
                                                 (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                                                 next_arsn (sa_arsnw sa)) = ctx_tx)
    by (inversion Happ; reflexivity).
  clear Happ.
  set (h_mut := mkTmHdr (tm_tf_version h) (tm_scid h) (tm_vcid h) (tm_ocf_flag h)
                        new_mcfc (tm_vc_frame_cnt h) (tm_sec_hdr_flag h)
                        (tm_sync_flag h) (tm_pkt_order_flag h) (tm_seg_len_id h) (tm_fhp h)).
  set (prefix_mut := tm_pack_hdr h_mut ++ u16_to_be (sa_spi sa) ++ u32_to_be next_arsn).
  destruct (find_operational_sa_ctx_props ctx _ sa Hval Hfind) as [Hget_sa [Hop_sa [Hg_sa [Hspi_b [Hiv_len [Harsn_v Harsnw_b]]]]]].
  assert (Hnext_v : valid_u32_z next_arsn) by (unfold next_arsn, valid_u32_z, SDLS_UINT32_MAX, u32_mod in *; lia).
  assert (Hct0_nil : ct0 = []) by (unfold gcm_seal in Hseal; inversion Hseal; reflexivity).
  assert (Htag_len : length tag = 16%nat) by (unfold gcm_seal in Hseal; inversion Hseal; subst; apply gcm_compute_tag_with_rk_length).
  assert (Hpref_len : length prefix = 12%nat) by (unfold prefix; rewrite !length_app; reflexivity).
  assert (Hprefm_len : length prefix_mut = 12%nat) by (unfold prefix_mut; rewrite !length_app; reflexivity).
  assert (Hbody_len : length (prefix ++ payload ++ tag) = 221%nat) by (rewrite !length_app, Hpref_len, Hpl, Htag_len; reflexivity).
  assert (Hf221 : firstn 221 frame = prefix ++ payload ++ tag) by (rewrite <- Hframe_eq; apply firstn_app_prefix; symmetry; exact Hbody_len).
  assert (Hlist_set_2 : list_set 2 new_mcfc (prefix ++ payload ++ tag) = prefix_mut ++ payload ++ tag).
  { unfold prefix, prefix_mut, tm_pack_hdr, h_mut; simpl.
    replace (Z.land new_mcfc 255) with new_mcfc; [reflexivity |].
    change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
    symmetry. apply Z.mod_small. change (2^8) with 256; lia. }
  cbv zeta. rewrite Hf221, Hlist_set_2.
  set (body_mut := prefix_mut ++ payload ++ tag).
  set (fecf_mut := crc16_ccitt body_mut).
  remember (body_mut ++ u16_to_be fecf_mut) as frame_mut eqn:Hfm_eq.
  assert (Hbm_len : length body_mut = 221%nat) by (unfold body_mut; rewrite !length_app, Hprefm_len, Hpl, Htag_len; reflexivity).
  assert (Hfm_len : length frame_mut = 223%nat) by (rewrite Hfm_eq, length_app, Hbm_len; reflexivity).
  assert (Hbm_valid : Forall CcsdsGf256.valid_byte body_mut).
  { pose proof (gcm_seal_valid_bytes _ _ _ _ _ _ ltac:(constructor) Hseal) as [_ Htagv].
    unfold body_mut, prefix_mut.
    repeat (apply Forall_app; split); [apply tm_pack_hdr_valid | apply u16_to_be_valid | apply u32_to_be_valid | exact Hptv | exact Htagv]. }
  assert (Hfecf_u16 : valid_u16_z fecf_mut)
    by (unfold fecf_mut, crc16_ccitt; exact (crc16_fold_bound body_mut crc16_init ltac:(unfold crc16_init, valid_u16; lia) Hbm_valid)).
  assert (Hhmut_valid : valid_tm_hdr h_mut).
  { unfold valid_tm_hdr, h_mut;
      cbn [tm_tf_version tm_scid tm_vcid tm_ocf_flag tm_mc_frame_cnt tm_vc_frame_cnt
           tm_sec_hdr_flag tm_sync_flag tm_pkt_order_flag tm_seg_len_id tm_fhp]; repeat split; lia. }
  assert (Hf6 : firstn 6 frame_mut = tm_pack_hdr h_mut)
    by (rewrite Hfm_eq; unfold body_mut, prefix_mut; rewrite <- !app_assoc; apply firstn_app_prefix; reflexivity).
  assert (Hf221_mut : firstn 221 frame_mut = body_mut) by (rewrite Hfm_eq; apply firstn_app_prefix; symmetry; exact Hbm_len).
  assert (Hfecf_dec : be_to_u16 (nth 221 frame_mut 0) (nth 222 frame_mut 0) = fecf_mut).
  { rewrite Hfm_eq, !app_nth2 by (rewrite Hbm_len; lia). rewrite Hbm_len; cbn [Nat.sub u16_to_be nth].
    apply be_to_u16_roundtrip. exact Hfecf_u16. }
  assert (Hspi_dec : be_to_u16 (nth 6 frame_mut 0) (nth 7 frame_mut 0) = sa_spi sa).
  { rewrite Hfm_eq; unfold body_mut, prefix_mut; rewrite <- !app_assoc.
    rewrite !(app_nth2 (tm_pack_hdr h_mut)) by (cbn [tm_pack_hdr length]; lia).
    cbn [tm_pack_hdr length Nat.sub u16_to_be app nth].
    apply be_to_u16_roundtrip. unfold valid_u16_z, SDLS_MAX_SAS in *; lia. }
  assert (Harsn_dec : be_to_u32 (nth 8 frame_mut 0) (nth 9 frame_mut 0) (nth 10 frame_mut 0) (nth 11 frame_mut 0) = next_arsn).
  { rewrite Hfm_eq; unfold body_mut, prefix_mut; rewrite <- !app_assoc.
    rewrite !(app_nth2 (tm_pack_hdr h_mut)) by (cbn [tm_pack_hdr length]; lia).
    cbn [tm_pack_hdr length Nat.sub u16_to_be u32_to_be app nth].
    apply be_to_u32_roundtrip. exact Hnext_v. }
  assert (Haad_eq : apply_abm sdls_tm_abm (prefix_mut ++ payload) = aad).
  { unfold aad, prefix, prefix_mut; cbn [app]. rewrite <- !app_assoc.
    apply (tm_abm_mcfc_ocf_invariant h new_mcfc (tm_ocf_flag h) (u16_to_be (sa_spi sa) ++ u32_to_be next_arsn ++ payload)). }
  exists (set_sa ctx (sa_spi sa) (mkSa (sa_spi sa) (sa_state sa) (sa_svc sa) (sa_lpid sa)
                                       (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                                       next_arsn (sa_arsnw sa))).
  split; [| rewrite <- Hctx_tx, Hsvc; reflexivity].
  unfold tm_process_security.
  rewrite Hfm_len, Hf6, (tm_hdr_roundtrip h_mut Hhmut_valid).
  replace (223 <? 6)%nat with false by reflexivity.
  replace (223 =? 223)%nat with true by reflexivity. cbn [negb].
  unfold h_mut at 1 2 3 4 5; cbn [tm_tf_version tm_sec_hdr_flag tm_scid tm_vcid].
  rewrite Htf, Hsh0. unfold parse_tm_sec_hdr_len; cbn [tm_sec_hdr_flag Z.eqb negb Nat.add].
  replace (223 <? 14)%nat with false by reflexivity.
  rewrite Hf221_mut. fold fecf_mut. rewrite Hfecf_dec, Z.eqb_refl; cbn [negb].
  rewrite Hspi_dec, Harsn_dec, Hget_sa, Hop_sa, Z.eqb_refl; cbn [negb].
  rewrite Hg_sa, Htf.
  replace (gvcid_eqb (mkGvcid SDLS_DIR_TM 0 (tm_scid h) (tm_vcid h))
                     (mkGvcid SDLS_DIR_TM 0 (tm_scid h) (tm_vcid h))) with true
    by (symmetry; apply gvcid_eqb_eq; reflexivity).
  cbn [negb]. rewrite Hsvc.
  replace (sdls_tag_len SDLS_SVC_AUTH) with 16%nat by reflexivity.
  replace (SDLS_SVC_AUTH =? SDLS_SVC_CLEAR) with false by reflexivity.
  replace (SDLS_SVC_AUTH =? SDLS_SVC_ENC) with false by reflexivity.
  replace (SDLS_SVC_AUTH =? SDLS_SVC_AUTH) with true by reflexivity.
  cbn [Nat.add Nat.sub].
  replace (223 <? 30)%nat with false by reflexivity.
  rewrite Hkey, Hkrc.
  assert (Hf12 : firstn 12 frame_mut = prefix_mut)
    by (rewrite Hfm_eq; unfold body_mut; rewrite <- app_assoc; apply firstn_app_prefix; symmetry; exact Hprefm_len).
  assert (Hpl_dec : firstn 193 (skipn 12 frame_mut) = payload).
  { rewrite Hfm_eq; unfold body_mut; rewrite <- !app_assoc.
    rewrite (skipn_app_prefix _ prefix_mut _ 12 (eq_sym Hprefm_len)).
    apply firstn_app_prefix; symmetry; exact Hpl. }
  assert (Htag_dec : firstn 16 (skipn 205 frame_mut) = tag).
  { rewrite Hfm_eq; unfold body_mut; rewrite app_assoc.
    replace 205%nat with (length (prefix_mut ++ payload)) by (rewrite length_app, Hprefm_len, Hpl; reflexivity).
    rewrite <- app_assoc, skipn_app_len. apply firstn_app_prefix; symmetry; exact Htag_len. }
  rewrite Hf12, Hpl_dec, Htag_dec, Haad_eq. fold nonce.
  assert (Hnonce_pos : (length nonce > 0)%nat) by (unfold nonce; rewrite sdls_make_nonce_len by exact Hiv_len; lia).
  subst ct0.
  rewrite (gcm_open_seal_id _ nonce aad [] [] tag Hnonce_pos Hseal).
  replace (arsn_in_window next_arsn (sa_arsn sa) (sa_arsnw sa)) with true
    by (unfold next_arsn; symmetry; apply arsn_succ_in_window; assumption).
  cbn [negb]. reflexivity.
Qed.

(** Headline Theorem (F-09): TM ENC (AES-256-GCTR + CRC-16 FECF) ApplySecurity -> ProcessSecurity round-trip. *)
Theorem tm_enc_roundtrip : forall ctx h payload ctx_tx frame sa,
  ctx_valid ctx ->
  valid_tm_hdr h ->
  tm_sec_hdr_flag h = 0 ->
  Forall valid_byte_z payload ->
  sa_svc sa = SDLS_SVC_ENC ->
  find_operational_sa ctx (mkGvcid SDLS_DIR_TM (tm_tf_version h) (tm_scid h) (tm_vcid h)) = Some sa ->
  tm_apply_security ctx h [] payload = (SDLS_OK, ctx_tx, frame) ->
  exists ctx_rx,
    tm_process_security ctx frame = (SDLS_OK, ctx_rx, Some (h, sa_spi sa, payload)) /\
    ctx_sas ctx_rx = ctx_sas ctx_tx.
Proof.
  intros ctx h payload ctx_tx frame sa Hval Hhv Hsh0 Hptv Hsvc Hfind Happ.
  unfold tm_apply_security in Happ.
  pose proof Hhv as Hhv_copy.
  destruct Hhv as [Htf [Hsc [Hvc [Hocf [Hmc0 [Hvfc [Hsh [Hsy [Hpo [Hsl Hfhp]]]]]]]]]].
  replace ((tm_tf_version h =? 0) && (0 <=? tm_scid h) && (tm_scid h <=? 1023) &&
           (0 <=? tm_vcid h) && (tm_vcid h <=? 7)) with true in Happ
    by (symmetry; rewrite !andb_true_iff, Z.eqb_eq, !Z.leb_le; lia).
  rewrite Hsh0 in Happ. cbn [Z.eqb negb length Nat.eqb] in Happ.
  rewrite Hfind, Hsvc in Happ.
  replace (sdls_tag_len SDLS_SVC_ENC) with 0%nat in Happ by reflexivity.
  replace (SDLS_SVC_ENC =? SDLS_SVC_CLEAR) with false in Happ by reflexivity.
  replace (SDLS_SVC_ENC =? SDLS_SVC_ENC) with true in Happ by reflexivity.
  cbv zeta in Happ. cbn [Nat.add Nat.sub] in Happ.
  replace (223 <? 14)%nat with false in Happ by reflexivity.
  destruct (Nat.eqb (length payload) 209) eqn:Hpl; [| cbn [negb] in Happ; contra_rc Happ].
  apply Nat.eqb_eq in Hpl. cbn [negb] in Happ.
  destruct (get_active_sa_key ctx sa) as [k_rc key_bs] eqn:Hkey.
  destruct (negb (k_rc =? SDLS_OK)) eqn:Hkrc; [apply negb_true_iff, Z.eqb_neq in Hkrc; inversion Happ; subst; contradiction |].
  destruct (sa_arsn sa =? SDLS_UINT32_MAX) eqn:Hexh; [contra_rc Happ |].
  apply Z.eqb_neq in Hexh.
  set (next_arsn := sa_arsn sa + 1) in *.
  set (prefix := tm_pack_hdr h ++ [] ++ u16_to_be (sa_spi sa) ++ u32_to_be next_arsn) in *.
  set (nonce := sdls_make_nonce (sa_iv_prefix sa) next_arsn) in *.
  destruct (gcm_seal (bytes_to_aes256_key key_bs) nonce [] payload) as [ct tag1] eqn:Hseal.
  assert (Hframe_eq : (prefix ++ ct) ++ u16_to_be (crc16_ccitt (prefix ++ ct)) = frame)
    by (inversion Happ; reflexivity).
  assert (Hctx_tx : set_sa ctx (sa_spi sa) (mkSa (sa_spi sa) (sa_state sa) SDLS_SVC_ENC (sa_lpid sa)
                                                 (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                                                 next_arsn (sa_arsnw sa)) = ctx_tx)
    by (inversion Happ; reflexivity).
  clear Happ.
  destruct (find_operational_sa_ctx_props ctx _ sa Hval Hfind) as [Hget_sa [Hop_sa [Hg_sa [Hspi_b [_ [Harsn_v Harsnw_b]]]]]].
  assert (Hnext_v : valid_u32_z next_arsn) by (unfold next_arsn, valid_u32_z, SDLS_UINT32_MAX, u32_mod in *; lia).
  assert (Hct_len : length ct = 209%nat) by (unfold gcm_seal in Hseal; inversion Hseal; subst; rewrite gctr_with_rk_length; exact Hpl).
  assert (Hpref_len : length prefix = 12%nat) by (unfold prefix; rewrite !length_app; reflexivity).
  set (body := prefix ++ ct) in *.
  set (fecf := crc16_ccitt body) in *.
  assert (Hb_len : length body = 221%nat) by (unfold body; rewrite length_app, Hpref_len, Hct_len; reflexivity).
  assert (Hf_len : length frame = 223%nat) by (rewrite <- Hframe_eq, length_app, Hb_len; reflexivity).
  assert (Hb_valid : Forall CcsdsGf256.valid_byte body).
  { pose proof (gcm_seal_valid_bytes _ _ _ _ _ _ Hptv Hseal) as [Hctv _].
    unfold body, prefix; cbn [app].
    repeat (apply Forall_app; split); [apply tm_pack_hdr_valid | apply u16_to_be_valid | apply u32_to_be_valid | exact Hctv]. }
  assert (Hfecf_u16 : valid_u16_z fecf)
    by (unfold fecf, crc16_ccitt; exact (crc16_fold_bound body crc16_init ltac:(unfold crc16_init, valid_u16; lia) Hb_valid)).
  assert (Hf6 : firstn 6 frame = tm_pack_hdr h)
    by (rewrite <- Hframe_eq; unfold body, prefix; rewrite <- !app_assoc; apply firstn_app_prefix; reflexivity).
  assert (Hf221 : firstn 221 frame = body) by (rewrite <- Hframe_eq; apply firstn_app_prefix; symmetry; exact Hb_len).
  assert (Hfecf_dec : be_to_u16 (nth 221 frame 0) (nth 222 frame 0) = fecf).
  { rewrite <- Hframe_eq, !app_nth2 by (rewrite Hb_len; lia). rewrite Hb_len; cbn [Nat.sub u16_to_be nth].
    apply be_to_u16_roundtrip. exact Hfecf_u16. }
  assert (Hspi_dec : be_to_u16 (nth 6 frame 0) (nth 7 frame 0) = sa_spi sa).
  { rewrite <- Hframe_eq; unfold body, prefix; cbn [app]; rewrite <- !app_assoc.
    rewrite !(app_nth2 (tm_pack_hdr h)) by (cbn [tm_pack_hdr length]; lia).
    cbn [tm_pack_hdr length Nat.sub u16_to_be app nth].
    apply be_to_u16_roundtrip. unfold valid_u16_z, SDLS_MAX_SAS in *; lia. }
  assert (Harsn_dec : be_to_u32 (nth 8 frame 0) (nth 9 frame 0) (nth 10 frame 0) (nth 11 frame 0) = next_arsn).
  { rewrite <- Hframe_eq; unfold body, prefix; cbn [app]; rewrite <- !app_assoc.
    rewrite !(app_nth2 (tm_pack_hdr h)) by (cbn [tm_pack_hdr length]; lia).
    cbn [tm_pack_hdr length Nat.sub u16_to_be u32_to_be app nth].
    apply be_to_u32_roundtrip. exact Hnext_v. }
  exists (set_sa ctx (sa_spi sa) (mkSa (sa_spi sa) (sa_state sa) (sa_svc sa) (sa_lpid sa)
                                       (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                                       next_arsn (sa_arsnw sa))).
  split; [| rewrite <- Hctx_tx, Hsvc; reflexivity].
  unfold tm_process_security.
  rewrite Hf_len, Hf6, (tm_hdr_roundtrip h Hhv_copy).
  replace (223 <? 6)%nat with false by reflexivity.
  replace (223 =? 223)%nat with true by reflexivity. cbn [negb].
  rewrite Htf. unfold parse_tm_sec_hdr_len; rewrite Hsh0; cbn [Z.eqb negb Nat.add].
  replace (223 <? 14)%nat with false by reflexivity.
  rewrite Hf221. fold fecf. rewrite Hfecf_dec, Z.eqb_refl; cbn [negb].
  rewrite Hspi_dec, Harsn_dec, Hget_sa, Hop_sa, Z.eqb_refl; cbn [negb].
  rewrite Hg_sa, Htf.
  replace (gvcid_eqb (mkGvcid SDLS_DIR_TM 0 (tm_scid h) (tm_vcid h))
                     (mkGvcid SDLS_DIR_TM 0 (tm_scid h) (tm_vcid h))) with true
    by (symmetry; apply gvcid_eqb_eq; reflexivity).
  cbn [negb]. rewrite Hsvc.
  replace (sdls_tag_len SDLS_SVC_ENC) with 0%nat by reflexivity.
  replace (SDLS_SVC_ENC =? SDLS_SVC_CLEAR) with false by reflexivity.
  replace (SDLS_SVC_ENC =? SDLS_SVC_ENC) with true by reflexivity.
  cbn [Nat.add Nat.sub].
  replace (223 <? 14)%nat with false by reflexivity.
  rewrite Hkey, Hkrc.
  assert (Hpl_dec : firstn 209 (skipn 12 frame) = ct).
  { rewrite <- Hframe_eq; unfold body; rewrite <- !app_assoc.
    rewrite (skipn_app_prefix _ prefix _ 12 (eq_sym Hpref_len)).
    apply firstn_app_prefix; symmetry; exact Hct_len. }
  rewrite Hpl_dec. fold nonce.
  destruct (gcm_seal (bytes_to_aes256_key key_bs) nonce [] ct) as [pt' tag2] eqn:Hdec.
  rewrite (gcm_seal_enc_involutive _ _ _ _ _ _ _ Hseal Hdec).
  replace (arsn_in_window next_arsn (sa_arsn sa) (sa_arsnw sa)) with true
    by (unfold next_arsn; symmetry; apply arsn_succ_in_window; assumption).
  cbn [negb]. reflexivity.
Qed.

(** Headline Theorem (F-09): TM AEAD ApplySecurity -> ProcessSecurity universal round-trip
 *  with arbitrary valid TM Secondary Header (tm_sec_hdr_flag = 1, 1..64 bytes) and MCFC mutation. *)
Theorem tm_aead_roundtrip_with_sec_hdr : forall ctx h sec_hdr payload ctx_tx frame sa new_mcfc,
  ctx_valid ctx ->
  valid_tm_hdr h ->
  tm_sec_hdr_flag h = 1 ->
  Forall valid_byte_z sec_hdr ->
  Forall valid_byte_z payload ->
  0 <= new_mcfc < 256 ->
  sa_svc sa = SDLS_SVC_AEAD ->
  find_operational_sa ctx (mkGvcid SDLS_DIR_TM (tm_tf_version h) (tm_scid h) (tm_vcid h)) = Some sa ->
  tm_apply_security ctx h sec_hdr payload = (SDLS_OK, ctx_tx, frame) ->
  let body_mut := list_set 2 new_mcfc (firstn 221 frame) in
  let frame_mut := body_mut ++ u16_to_be (crc16_ccitt body_mut) in
  let h_mut := mkTmHdr (tm_tf_version h) (tm_scid h) (tm_vcid h) (tm_ocf_flag h)
                       new_mcfc (tm_vc_frame_cnt h) (tm_sec_hdr_flag h)
                       (tm_sync_flag h) (tm_pkt_order_flag h) (tm_seg_len_id h) (tm_fhp h) in
  exists ctx_rx,
    tm_process_security ctx frame_mut = (SDLS_OK, ctx_rx, Some (h_mut, sa_spi sa, payload)) /\
    ctx_sas ctx_rx = ctx_sas ctx_tx.
Proof.
  intros ctx h sec_hdr payload ctx_tx frame sa new_mcfc Hval Hhv Hsh1 Hshv Hptv Hmc Hsvc Hfind Happ.
  unfold tm_apply_security in Happ.
  destruct Hhv as [Htf [Hsc [Hvc [Hocf [Hmc0 [Hvfc [Hsh [Hsy [Hpo [Hsl Hfhp]]]]]]]]]].
  replace ((tm_tf_version h =? 0) && (0 <=? tm_scid h) && (tm_scid h <=? 1023) &&
           (0 <=? tm_vcid h) && (tm_vcid h <=? 7)) with true in Happ
    by (symmetry; rewrite !andb_true_iff, Z.eqb_eq, !Z.leb_le; lia).
  rewrite Hsh1 in Happ.
  replace (1 =? 0) with false in Happ by reflexivity.
  replace (1 =? 1) with true in Happ by reflexivity.
  cbn [negb] in Happ.
  destruct sec_hdr as [| sh0 sh_rest]; [cbv zeta in Happ; cbv iota in Happ; cbn [negb] in Happ; cbv iota in Happ; contra_rc Happ |].
  cbv zeta in Happ; cbv iota in Happ.
  destruct (negb ((length (sh0 :: sh_rest) <=? 64)%nat &&
                  (Z.land (Z.shiftr sh0 6) 3 =? 0) &&
                  (Z.land sh0 63 + 1 =? Z.of_nat (length (sh0 :: sh_rest))))) eqn:Hshchk; [contra_rc Happ |].
  apply negb_false_iff in Hshchk.
  rewrite !andb_true_iff, Nat.leb_le, !Z.eqb_eq in Hshchk.
  destruct Hshchk as [[Hsh_le64 Hshvn0] Hshlen_eq].
  set (sh_len := length (sh0 :: sh_rest)) in *.
  rewrite Hfind, Hsvc in Happ.
  replace (sdls_tag_len SDLS_SVC_AEAD) with 16%nat in Happ by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_CLEAR) with false in Happ by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_ENC) with false in Happ by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_AUTH) with false in Happ by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_AEAD) with true in Happ by reflexivity.
  set (data_off := (6 + sh_len + 6)%nat) in *.
  destruct (223 <? data_off + 16 + 2)%nat eqn:Hdo; [contra_rc Happ |].
  destruct (negb (length payload =? 223 - data_off - 16 - 2)%nat) eqn:Hpl; [contra_rc Happ |].
  apply Nat.ltb_ge in Hdo. apply negb_false_iff, Nat.eqb_eq in Hpl.
  destruct (get_active_sa_key ctx sa) as [k_rc key_bs] eqn:Hkey.
  destruct (negb (k_rc =? SDLS_OK)) eqn:Hkrc; [apply negb_true_iff, Z.eqb_neq in Hkrc; inversion Happ; subst; contradiction |].
  destruct (sa_arsn sa =? SDLS_UINT32_MAX) eqn:Hexh; [contra_rc Happ |].
  apply Z.eqb_neq in Hexh.
  cbv iota in Happ.
  set (next_arsn := sa_arsn sa + 1) in *.
  set (prefix := tm_pack_hdr h ++ (sh0 :: sh_rest) ++ u16_to_be (sa_spi sa) ++ u32_to_be next_arsn) in *.
  set (aad := apply_abm sdls_tm_abm prefix) in *.
  set (nonce := sdls_make_nonce (sa_iv_prefix sa) next_arsn) in *.
  destruct (gcm_seal (bytes_to_aes256_key key_bs) nonce aad payload) as [ct tag] eqn:Hseal.
  cbv iota in Happ.
  assert (Hframe_eq : (prefix ++ ct ++ tag) ++ u16_to_be (crc16_ccitt (prefix ++ ct ++ tag)) = frame)
    by (inversion Happ; reflexivity).
  assert (Hctx_tx : set_sa ctx (sa_spi sa) (mkSa (sa_spi sa) (sa_state sa) SDLS_SVC_AEAD (sa_lpid sa)
                                                 (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                                                 next_arsn (sa_arsnw sa)) = ctx_tx)
    by (inversion Happ; reflexivity).
  clear Happ.
  set (h_mut := mkTmHdr (tm_tf_version h) (tm_scid h) (tm_vcid h) (tm_ocf_flag h)
                        new_mcfc (tm_vc_frame_cnt h) (tm_sec_hdr_flag h)
                        (tm_sync_flag h) (tm_pkt_order_flag h) (tm_seg_len_id h) (tm_fhp h)).
  set (prefix_mut := tm_pack_hdr h_mut ++ (sh0 :: sh_rest) ++ u16_to_be (sa_spi sa) ++ u32_to_be next_arsn).
  destruct (find_operational_sa_ctx_props ctx _ sa Hval Hfind) as [Hget_sa [Hop_sa [Hg_sa [Hspi_b [Hiv_len [Harsn_v Harsnw_b]]]]]].
  assert (Hnext_v : valid_u32_z next_arsn) by (unfold next_arsn, valid_u32_z, SDLS_UINT32_MAX, u32_mod in *; lia).
  assert (Hct_len : length ct = (223 - data_off - 16 - 2)%nat)
    by (unfold gcm_seal in Hseal; inversion Hseal; subst; rewrite gctr_with_rk_length; exact Hpl).
  assert (Htag_len : length tag = 16%nat) by (unfold gcm_seal in Hseal; inversion Hseal; subst; apply gcm_compute_tag_with_rk_length).
  assert (Hpref_len : length prefix = data_off)
    by (unfold prefix, data_off, sh_len; rewrite !length_app; cbn [tm_pack_hdr u16_to_be u32_to_be length]; lia).
  assert (Hprefm_len : length prefix_mut = data_off)
    by (unfold prefix_mut, data_off, sh_len; rewrite !length_app; cbn [tm_pack_hdr u16_to_be u32_to_be length]; lia).
  assert (Hbody_len : length (prefix ++ ct ++ tag) = 221%nat)
    by (rewrite !length_app, Hpref_len, Hct_len, Htag_len; lia).
  assert (Hf221 : firstn 221 frame = prefix ++ ct ++ tag)
    by (rewrite <- Hframe_eq; apply firstn_app_prefix; symmetry; exact Hbody_len).
  assert (Hlist_set_2 : list_set 2 new_mcfc (prefix ++ ct ++ tag) = prefix_mut ++ ct ++ tag).
  { unfold prefix, prefix_mut, tm_pack_hdr, h_mut; simpl.
    replace (Z.land new_mcfc 255) with new_mcfc; [reflexivity |].
    change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
    symmetry. apply Z.mod_small. change (2^8) with 256; lia. }
  cbv zeta. rewrite Hf221, Hlist_set_2.
  set (body_mut := prefix_mut ++ ct ++ tag).
  set (fecf_mut := crc16_ccitt body_mut).
  remember (body_mut ++ u16_to_be fecf_mut) as frame_mut eqn:Hfm_eq.
  assert (Hbm_len : length body_mut = 221%nat)
    by (unfold body_mut; rewrite !length_app, Hprefm_len, Hct_len, Htag_len; lia).
  assert (Hfm_len : length frame_mut = 223%nat) by (rewrite Hfm_eq, length_app, Hbm_len; reflexivity).
  assert (Hbm_valid : Forall CcsdsGf256.valid_byte body_mut).
  { pose proof (gcm_seal_valid_bytes _ _ _ _ _ _ Hptv Hseal) as [Hctv Htagv].
    unfold body_mut, prefix_mut.
    repeat (apply Forall_app; split);
      [apply tm_pack_hdr_valid | exact Hshv | apply u16_to_be_valid | apply u32_to_be_valid | exact Hctv | exact Htagv]. }
  assert (Hfecf_u16 : valid_u16_z fecf_mut)
    by (unfold fecf_mut, crc16_ccitt; exact (crc16_fold_bound body_mut crc16_init ltac:(unfold crc16_init, valid_u16; lia) Hbm_valid)).
  assert (Hhmut_valid : valid_tm_hdr h_mut).
  { unfold valid_tm_hdr, h_mut;
      cbn [tm_tf_version tm_scid tm_vcid tm_ocf_flag tm_mc_frame_cnt tm_vc_frame_cnt
           tm_sec_hdr_flag tm_sync_flag tm_pkt_order_flag tm_seg_len_id tm_fhp]; repeat split; lia. }
  assert (Hf6 : firstn 6 frame_mut = tm_pack_hdr h_mut)
    by (rewrite Hfm_eq; unfold body_mut, prefix_mut; rewrite <- !app_assoc; apply firstn_app_prefix; reflexivity).
  assert (Hf221_mut : firstn 221 frame_mut = body_mut) by (rewrite Hfm_eq; apply firstn_app_prefix; symmetry; exact Hbm_len).
  assert (Hnth6 : nth 6 frame_mut 0 = sh0).
  { rewrite Hfm_eq; unfold body_mut, prefix_mut; rewrite <- !app_assoc.
    rewrite app_nth2 by (cbn [tm_pack_hdr length]; lia). reflexivity. }
  assert (Hparse_sh : parse_tm_sec_hdr_len frame_mut h_mut = (SDLS_OK, sh_len)).
  { unfold parse_tm_sec_hdr_len.
    unfold h_mut; cbn [tm_sec_hdr_flag]. rewrite Hsh1, Hfm_len, Hnth6, Hshvn0, Hshlen_eq.
    cbn [Z.eqb Nat.leb negb]. rewrite Nat2Z.id.
    replace (64 <? sh_len)%nat with false by (symmetry; apply Nat.ltb_ge; exact Hsh_le64).
    reflexivity. }
  assert (Hfecf_dec : be_to_u16 (nth 221 frame_mut 0) (nth 222 frame_mut 0) = fecf_mut).
  { rewrite Hfm_eq, !app_nth2 by (rewrite Hbm_len; lia). rewrite Hbm_len; cbn [Nat.sub u16_to_be nth].
    apply be_to_u16_roundtrip. exact Hfecf_u16. }
  assert (Hpre6_len : length (tm_pack_hdr h_mut ++ (sh0 :: sh_rest)) = (6 + sh_len)%nat)
    by (rewrite length_app; change (length (tm_pack_hdr h_mut)) with 6%nat; unfold sh_len; reflexivity).
  assert (Hspi_dec : be_to_u16 (nth (6 + sh_len) frame_mut 0) (nth (6 + sh_len + 1) frame_mut 0) = sa_spi sa).
  { rewrite Hfm_eq; unfold body_mut, prefix_mut; rewrite <- !app_assoc.
    rewrite (app_assoc (tm_pack_hdr h_mut) (sh0 :: sh_rest)).
    repeat (rewrite (app_nth2 (tm_pack_hdr h_mut ++ (sh0 :: sh_rest))) by (rewrite Hpre6_len; lia)).
    rewrite Hpre6_len, Nat.sub_diag.
    replace (6 + sh_len + 1 - (6 + sh_len))%nat with 1%nat by lia.
    cbn [u16_to_be app nth].
    apply be_to_u16_roundtrip. unfold valid_u16_z, SDLS_MAX_SAS in *; lia. }
  assert (Harsn_dec : be_to_u32 (nth (6 + sh_len + 2) frame_mut 0) (nth (6 + sh_len + 3) frame_mut 0)
                                (nth (6 + sh_len + 4) frame_mut 0) (nth (6 + sh_len + 5) frame_mut 0) = next_arsn).
  { rewrite Hfm_eq; unfold body_mut, prefix_mut; rewrite <- !app_assoc.
    rewrite (app_assoc (tm_pack_hdr h_mut) (sh0 :: sh_rest)).
    repeat (rewrite (app_nth2 (tm_pack_hdr h_mut ++ (sh0 :: sh_rest))) by (rewrite Hpre6_len; lia)).
    rewrite Hpre6_len.
    replace (6 + sh_len + 2 - (6 + sh_len))%nat with 2%nat by lia.
    replace (6 + sh_len + 3 - (6 + sh_len))%nat with 3%nat by lia.
    replace (6 + sh_len + 4 - (6 + sh_len))%nat with 4%nat by lia.
    replace (6 + sh_len + 5 - (6 + sh_len))%nat with 5%nat by lia.
    cbn [u16_to_be u32_to_be app nth].
    apply be_to_u32_roundtrip. exact Hnext_v. }
  assert (Haad_eq : apply_abm sdls_tm_abm prefix_mut = aad).
  { unfold aad, prefix, prefix_mut.
    apply (tm_abm_mcfc_ocf_invariant h new_mcfc (tm_ocf_flag h) ((sh0 :: sh_rest) ++ u16_to_be (sa_spi sa) ++ u32_to_be next_arsn)). }
  exists (set_sa ctx (sa_spi sa) (mkSa (sa_spi sa) (sa_state sa) (sa_svc sa) (sa_lpid sa)
                                       (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                                       next_arsn (sa_arsnw sa))).
  split; [| rewrite <- Hctx_tx, Hsvc; reflexivity].
  unfold tm_process_security.
  rewrite Hfm_len, Hf6, (tm_hdr_roundtrip h_mut Hhmut_valid).
  replace (223 <? 6)%nat with false by reflexivity.
  replace (223 =? 223)%nat with true by reflexivity. cbn [negb].
  rewrite Hparse_sh.
  unfold h_mut at 1 2 3 4; cbn [tm_tf_version tm_scid tm_vcid].
  rewrite Htf. cbn [Z.eqb negb].
  replace (223 <? 6 + sh_len + 6 + 2)%nat with false by (symmetry; apply Nat.ltb_ge; unfold data_off in Hdo; lia).
  rewrite Hf221_mut. fold fecf_mut. rewrite Hfecf_dec, Z.eqb_refl; cbn [negb].
  rewrite Hspi_dec, Harsn_dec, Hget_sa, Hop_sa, Z.eqb_refl; cbn [negb].
  rewrite Hg_sa, Htf.
  replace (gvcid_eqb (mkGvcid SDLS_DIR_TM 0 (tm_scid h) (tm_vcid h))
                     (mkGvcid SDLS_DIR_TM 0 (tm_scid h) (tm_vcid h))) with true
    by (symmetry; apply gvcid_eqb_eq; reflexivity).
  cbn [negb]. rewrite Hsvc.
  replace (sdls_tag_len SDLS_SVC_AEAD) with 16%nat by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_CLEAR) with false by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_ENC) with false by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_AUTH) with false by reflexivity.
  replace (SDLS_SVC_AEAD =? SDLS_SVC_AEAD) with true by reflexivity.
  fold data_off.
  replace (223 <? data_off + 16 + 2)%nat with false by (symmetry; apply Nat.ltb_ge; exact Hdo).
  rewrite Hkey, Hkrc.
  assert (Hfdo : firstn data_off frame_mut = prefix_mut)
    by (rewrite Hfm_eq; unfold body_mut; rewrite <- app_assoc; apply firstn_app_prefix; symmetry; exact Hprefm_len).
  assert (Hpl_dec : firstn (223 - 2 - 16 - data_off) (skipn data_off frame_mut) = ct).
  { rewrite Hfm_eq; unfold body_mut; rewrite <- !app_assoc.
    rewrite (skipn_app_prefix _ prefix_mut _ data_off (eq_sym Hprefm_len)).
    apply firstn_app_prefix; rewrite Hct_len; lia. }
  assert (Htag_dec : firstn 16 (skipn (223 - 2 - 16) frame_mut) = tag).
  { rewrite Hfm_eq; unfold body_mut; rewrite app_assoc.
    replace (223 - 2 - 16)%nat with (length (prefix_mut ++ ct)) by (rewrite length_app, Hprefm_len, Hct_len; lia).
    rewrite <- app_assoc, skipn_app_len. apply firstn_app_prefix; symmetry; exact Htag_len. }
  rewrite Hfdo, Hpl_dec, Htag_dec, Haad_eq. fold nonce.
  assert (Hnonce_pos : (length nonce > 0)%nat) by (unfold nonce; rewrite sdls_make_nonce_len by exact Hiv_len; lia).
  rewrite (gcm_open_seal_id _ nonce aad payload ct tag Hnonce_pos Hseal).
  replace (arsn_in_window next_arsn (sa_arsn sa) (sa_arsnw sa)) with true
    by (unfold next_arsn; symmetry; apply arsn_succ_in_window; assumption).
  cbn [negb]. reflexivity.
Qed.

(** Headline Theorem (F-09 strengthened): ANY TC ProcessSecurity failure (rc <> SDLS_OK,
 *  including forged tags, replay, underflow, or key/SA errors) NEVER mutates ctx_sas. *)
Theorem tc_forged_tag_preserves_arsn : forall ctx sec_frame rc ctx' res,
  rc <> SDLS_OK ->
  tc_process_security ctx sec_frame = (rc, ctx', res) ->
  res = None /\ ctx_sas ctx' = ctx_sas ctx.
Proof.
  intros ctx sec_frame rc ctx' res Hne H.
  unfold tc_process_security in H.
  destruct (length sec_frame <? 5)%nat; [inversion H; subst; split; reflexivity |].
  destruct (1024 <? length sec_frame)%nat; [inversion H; subst; split; reflexivity |].
  destruct (tc_unpack_hdr (firstn 5 sec_frame)) as [hdr |]; [| inversion H; subst; split; reflexivity].
  destruct (negb ((tc_tfvn hdr =? 0) && (tc_spare hdr =? 0))); [inversion H; subst; split; reflexivity |].
  destruct (negb (tc_ctrl_cmd hdr =? 0)); [inversion H; subst; split; reflexivity |].
  destruct (negb (tc_frame_len hdr + 1 =? Z.of_nat (length sec_frame))); [inversion H; subst; split; reflexivity |].
  destruct (length sec_frame <? 11)%nat; [inversion H; subst; split; reflexivity |].
  destruct (get_sa ctx (be_to_u16 (nth 5 sec_frame 0) (nth 6 sec_frame 0))) as [sa |];
    [| inversion H; subst; split; reflexivity].
  destruct (negb (sa_state sa =? SA_OPERATIONAL)); [inversion H; subst; split; reflexivity |].
  destruct (negb (gvcid_eqb (sa_gvcid sa) (mkGvcid SDLS_DIR_TC (tc_tfvn hdr) (tc_scid hdr) (tc_vcid hdr))));
    [inversion H; subst; split; reflexivity |].
  destruct (length sec_frame <? 11 + sdls_tag_len (sa_svc sa))%nat; [inversion H; subst; split; reflexivity |].
  destruct (get_active_sa_key ctx sa) as [k_rc key_bs].
  destruct (negb (k_rc =? SDLS_OK)); [inversion H; subst; split; reflexivity |].
  cbv zeta in H.
  match type of H with
  | match ?ar with _ => _ end = _ => destruct ar as [arc [pt |]]
  end.
  - destruct (negb (arsn_in_window _ _ _));
      [inversion H; subst; split; reflexivity | inversion H; subst; contradiction].
  - inversion H; subst. split; [reflexivity | destruct (rc =? SDLS_ERR_AUTH_FAILED); reflexivity].
Qed.

(** Headline Theorem (F-09 strengthened): ANY TM ProcessSecurity failure (rc <> SDLS_OK,
 *  including forged tags, bad FECF, replay, or secondary-header errors) NEVER mutates ctx_sas. *)
Theorem tm_forged_tag_preserves_arsn : forall ctx frame rc ctx' res,
  rc <> SDLS_OK ->
  tm_process_security ctx frame = (rc, ctx', res) ->
  res = None /\ ctx_sas ctx' = ctx_sas ctx.
Proof.
  intros ctx frame rc ctx' res Hne H.
  unfold tm_process_security in H.
  destruct (length frame <? 6)%nat; [inversion H; subst; split; reflexivity |].
  destruct (tm_unpack_hdr (firstn 6 frame)) as [h |]; [| inversion H; subst; split; reflexivity].
  destruct (negb (tm_tf_version h =? 0)); [inversion H; subst; split; reflexivity |].
  destruct (parse_tm_sec_hdr_len frame h) as [sh_rc sh_len].
  destruct (negb (sh_rc =? SDLS_OK)); [inversion H; subst; split; reflexivity |].
  destruct (length frame <? 6 + sh_len + 6 + 2)%nat; [inversion H; subst; split; reflexivity |].
  destruct (negb (Nat.eqb (length frame) 223)); [inversion H; subst; split; reflexivity |].
  destruct (negb (crc16_ccitt (firstn 221 frame) =? be_to_u16 (nth 221 frame 0) (nth 222 frame 0)));
    [inversion H; subst; split; reflexivity |].
  destruct (get_sa ctx (be_to_u16 (nth (6 + sh_len) frame 0) (nth (6 + sh_len + 1) frame 0))) as [sa |];
    [| inversion H; subst; split; reflexivity].
  destruct (negb (sa_state sa =? SA_OPERATIONAL)); [inversion H; subst; split; reflexivity |].
  destruct (negb (gvcid_eqb (sa_gvcid sa) (mkGvcid SDLS_DIR_TM (tm_tf_version h) (tm_scid h) (tm_vcid h))));
    [inversion H; subst; split; reflexivity |].
  destruct (223 <? 6 + sh_len + 6 + sdls_tag_len (sa_svc sa) + 2)%nat; [inversion H; subst; split; reflexivity |].
  destruct (get_active_sa_key ctx sa) as [k_rc key_bs].
  destruct (negb (k_rc =? SDLS_OK)); [inversion H; subst; split; reflexivity |].
  cbv zeta in H.
  match type of H with
  | match ?ar with _ => _ end = _ => destruct ar as [arc [pt |]]
  end.
  - destruct (negb (arsn_in_window _ _ _));
      [inversion H; subst; split; reflexivity | inversion H; subst; contradiction].
  - inversion H; subst. split; [reflexivity | destruct (rc =? SDLS_ERR_AUTH_FAILED); reflexivity].
Qed.

(** Headline Theorem: TC replay (rx_arsn = sa_arsn with arsnw > 0) can NEVER succeed. *)
Theorem tc_process_rejects_replay : forall ctx sec_frame spi sa rc ctx' res,
  be_to_u16 (nth 5 sec_frame 0) (nth 6 sec_frame 0) = spi ->
  get_sa ctx spi = Some sa ->
  0 < sa_arsnw sa ->
  be_to_u32 (nth 7 sec_frame 0) (nth 8 sec_frame 0) (nth 9 sec_frame 0) (nth 10 sec_frame 0) = sa_arsn sa ->
  tc_process_security ctx sec_frame = (rc, ctx', res) ->
  rc <> SDLS_OK /\ res = None /\ ctx_sas ctx' = ctx_sas ctx.
Proof.
  intros ctx sec_frame spi sa rc ctx' res Hspi Hget Hw Hrx Hproc.
  unfold tc_process_security in Hproc.
  destruct (length sec_frame <? 5)%nat; [inversion Hproc; subst; repeat split; try reflexivity; unfold SDLS_ERR_FRAME_TOO_SHORT, SDLS_OK; lia |].
  destruct (1024 <? length sec_frame)%nat; [inversion Hproc; subst; repeat split; try reflexivity; unfold SDLS_ERR_FRAME_TOO_LONG, SDLS_OK; lia |].
  destruct (tc_unpack_hdr (firstn 5 sec_frame)) as [hdr |]; [| inversion Hproc; subst; repeat split; try reflexivity; unfold SDLS_ERR_INVALID_HEADER, SDLS_OK; lia].
  destruct (negb ((tc_tfvn hdr =? 0) && (tc_spare hdr =? 0))); [inversion Hproc; subst; repeat split; try reflexivity; unfold SDLS_ERR_INVALID_HEADER, SDLS_OK; lia |].
  destruct (negb (tc_ctrl_cmd hdr =? 0)); [inversion Hproc; subst; repeat split; try reflexivity; unfold SDLS_ERR_CTRL_CMD_FRAME, SDLS_OK; lia |].
  destruct (negb (tc_frame_len hdr + 1 =? Z.of_nat (length sec_frame))); [inversion Hproc; subst; repeat split; try reflexivity; unfold SDLS_ERR_FRAME_LEN_MISMATCH, SDLS_OK; lia |].
  destruct (length sec_frame <? 11)%nat; [inversion Hproc; subst; repeat split; try reflexivity; unfold SDLS_ERR_UNDERFLOW, SDLS_OK; lia |].
  rewrite Hspi, Hrx, Hget in Hproc.
  destruct (negb (sa_state sa =? SA_OPERATIONAL)); [inversion Hproc; subst; repeat split; try reflexivity; unfold SDLS_ERR_SA_STATE, SDLS_OK; lia |].
  destruct (negb (gvcid_eqb (sa_gvcid sa) (mkGvcid SDLS_DIR_TC (tc_tfvn hdr) (tc_scid hdr) (tc_vcid hdr)))); [inversion Hproc; subst; repeat split; try reflexivity; unfold SDLS_ERR_SA_GVCID_MISMATCH, SDLS_OK; lia |].
  destruct (length sec_frame <? 11 + sdls_tag_len (sa_svc sa))%nat; [inversion Hproc; subst; repeat split; try reflexivity; unfold SDLS_ERR_UNDERFLOW, SDLS_OK; lia |].
  destruct (get_active_sa_key ctx sa) as [k_rc key_bs].
  destruct (negb (k_rc =? SDLS_OK)) eqn:Hkrc.
  { apply negb_true_iff, Z.eqb_neq in Hkrc. inversion Hproc; subst. repeat split; assumption || reflexivity. }
  cbv zeta in Hproc.
  match type of Hproc with
  | match ?ar with _ => _ end = _ => destruct ar as [arc [pt |]] eqn:Har
  end.
  - rewrite (arsn_replay_rejected (sa_arsn sa) (sa_arsnw sa) Hw) in Hproc.
    cbn [negb] in Hproc. inversion Hproc; subst.
    split; [unfold SDLS_ERR_REPLAY, SDLS_OK; lia | split; reflexivity].
  - assert (Hne : arc <> SDLS_OK).
    { destruct (sa_svc sa =? SDLS_SVC_CLEAR); [inversion Har |].
      destruct (sa_svc sa =? SDLS_SVC_ENC); [destruct (gcm_seal _ _ _ _); inversion Har |].
      destruct (sa_svc sa =? SDLS_SVC_AUTH); [destruct (gcm_open _ _ _ _ _); inversion Har; unfold SDLS_ERR_AUTH_FAILED, SDLS_OK; lia |].
      destruct (sa_svc sa =? SDLS_SVC_AEAD); [destruct (gcm_open _ _ _ _ _); inversion Har; unfold SDLS_ERR_AUTH_FAILED, SDLS_OK; lia |].
      inversion Har; unfold SDLS_ERR_INVALID_ARG, SDLS_OK; lia. }
    inversion Hproc; subst.
    split; [exact Hne | split; [reflexivity | destruct (rc =? SDLS_ERR_AUTH_FAILED); reflexivity]].
Qed.

(** Headline Theorem: TC frame-length underflow CVE rejection (Crypto_TC underflow). *)
Theorem tc_process_rejects_underflow_cve : forall ctx sec_frame hdr spi sa,
  tc_unpack_hdr (firstn 5 sec_frame) = Some hdr ->
  tc_tfvn hdr = 0 -> tc_spare hdr = 0 -> tc_ctrl_cmd hdr = 0 ->
  tc_frame_len hdr + 1 = Z.of_nat (length sec_frame) ->
  be_to_u16 (nth 5 sec_frame 0) (nth 6 sec_frame 0) = spi ->
  get_sa ctx spi = Some sa ->
  sa_state sa = SA_OPERATIONAL ->
  sa_gvcid sa = mkGvcid SDLS_DIR_TC 0 (tc_scid hdr) (tc_vcid hdr) ->
  (sa_svc sa = SDLS_SVC_AEAD \/ sa_svc sa = SDLS_SVC_AUTH) ->
  (5 <= length sec_frame < 27)%nat ->
  tc_process_security ctx sec_frame = (SDLS_ERR_UNDERFLOW, ctx, None).
Proof.
  intros ctx sec_frame hdr spi sa Hhdr Htf Hsp Hcc Hfl Hspi Hget Hop Hg Hsvc Hlen.
  unfold tc_process_security.
  replace (length sec_frame <? 5)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
  replace (1024 <? length sec_frame)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
  rewrite Hhdr, Htf, Hsp, Hcc, Hfl, !Z.eqb_refl; cbn [Z.eqb andb negb].
  destruct (length sec_frame <? 11)%nat eqn:Hlt11; [reflexivity |].
  rewrite Hspi, Hget, Hop, Z.eqb_refl, Hg; cbn [negb].
  replace (gvcid_eqb (mkGvcid SDLS_DIR_TC 0 (tc_scid hdr) (tc_vcid hdr))
                     (mkGvcid SDLS_DIR_TC 0 (tc_scid hdr) (tc_vcid hdr))) with true
    by (symmetry; apply gvcid_eqb_eq; reflexivity).
  cbn [negb].
  assert (Htl : sdls_tag_len (sa_svc sa) = 16%nat) by (destruct Hsvc as [-> | ->]; reflexivity).
  rewrite Htl.
  replace (length sec_frame <? 11 + 16)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
  reflexivity.
Qed.

(** Headline Theorem: TM oversized / invalid secondary-header CVE rejection (Crypto_TM overflow). *)
Theorem tm_process_rejects_oversized_sec_hdr_cve : forall ctx frame h,
  (6 <= length frame)%nat ->
  tm_unpack_hdr (firstn 6 frame) = Some h ->
  tm_tf_version h = 0 ->
  tm_sec_hdr_flag h = 1 ->
  ((length frame <= 6)%nat \/
   Z.land (Z.shiftr (nth 6 frame 0) 6) 3 <> 0 \/
   (length frame < 6 + Z.to_nat (Z.land (nth 6 frame 0%Z) 63 + 1)%Z + 6 + 2)%nat) ->
  tm_process_security ctx frame = (SDLS_ERR_BAD_SEC_HDR, ctx, None).
Proof.
  intros ctx frame h Hge6 Hhdr Htf Hsh1 Hbad.
  unfold tm_process_security.
  replace (length frame <? 6)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
  rewrite Hhdr, Htf; cbn [Z.eqb negb].
  unfold parse_tm_sec_hdr_len. rewrite Hsh1; cbn [Z.eqb].
  destruct (length frame <=? 6)%nat eqn:Hle6; [reflexivity |].
  destruct (negb (Z.land (Z.shiftr (nth 6 frame 0) 6) 3 =? 0)) eqn:Hshvn; [reflexivity |].
  destruct (64 <? Z.to_nat (Z.land (nth 6 frame 0%Z) 63 + 1)%Z)%nat eqn:Hgt64; [reflexivity |].
  cbn [Z.eqb negb].
  destruct Hbad as [H1 | [H2 | H3]].
  - apply Nat.leb_gt in Hle6; lia.
  - apply negb_false_iff, Z.eqb_eq in Hshvn; contradiction.
  - replace (length frame <? 6 + Z.to_nat (Z.land (nth 6 frame 0%Z) 63 + 1)%Z + 6 + 2)%nat with true
      by (symmetry; apply Nat.ltb_lt; exact H3).
    reflexivity.
Qed.
