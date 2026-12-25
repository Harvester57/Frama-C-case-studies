(** * ITU-T X.690 Strict DER Codec & Utility Specification (ANSSI x509-parser)
 *
 * Purely constructive Rocq 9.2 specification of the core DER primitives and
 * utility functions from ANSSI-FR/x509-parser (c/x509-common.c, c/x509-utils.c):
 *   - Canonical DER length encoding & decoding (short form + 1..4B long forms)
 *   - Identifier + Length TLV header parsing with strict bounds & tag checks
 *   - Minimal signed two's-complement DER INTEGER parsing & uniqueness
 *   - Canonical DER BOOLEAN (0x00 / 0xFF only) & exact DER NULL (0x05 0x00)
 *   - Bit-packed comparable u64 timestamp monotonicity
 *   - Byte-buffer comparison (bufs_differ) equivalence to list equality
 *
 * Zero Admitted, zero custom axioms, 100% Closed under the global context.
 *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
Import ListNotations.

Open Scope Z_scope.

(** ** Locked ASN.1 Constants (synchronized with c/x509-common.h) *)

Definition CLASS_UNIVERSAL : Z := 0.
Definition CLASS_APPLICATION : Z := 1.
Definition CLASS_CONTEXT_SPECIFIC : Z := 2.
Definition CLASS_PRIVATE : Z := 3.

Definition ASN1_TYPE_BOOLEAN : Z := 1.
Definition ASN1_TYPE_INTEGER : Z := 2.
Definition ASN1_TYPE_BIT_STRING : Z := 3.
Definition ASN1_TYPE_OCTET_STRING : Z := 4.
Definition ASN1_TYPE_NULL : Z := 5.
Definition ASN1_TYPE_OID : Z := 6.
Definition ASN1_TYPE_ENUMERATED : Z := 10.
Definition ASN1_TYPE_SEQUENCE : Z := 16.
Definition ASN1_TYPE_SET : Z := 17.
Definition ASN1_TYPE_PRINTABLESTRING : Z := 19.
Definition ASN1_TYPE_T61STRING : Z := 20.
Definition ASN1_TYPE_IA5STRING : Z := 22.
Definition ASN1_TYPE_UTCTIME : Z := 23.
Definition ASN1_TYPE_GENERALIZEDTIME : Z := 24.

(** ** Byte Predicates & Buffer Comparison *)

Definition byte_ok (b : Z) : Prop := 0 <= b < 256.
Definition byte_ok_b (b : Z) : bool := (0 <=? b) && (b <? 256).
Arguments byte_ok_b : simpl never.
Definition bytes_ok (bs : list Z) : Prop := Forall byte_ok bs.

Lemma byte_ok_b_iff : forall b : Z, byte_ok_b b = true <-> byte_ok b.
Proof.
  intro b. unfold byte_ok_b, byte_ok.
  rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. tauto.
Qed.

Lemma forallb_byte_ok_iff : forall bs : list Z,
  forallb byte_ok_b bs = true <-> bytes_ok bs.
Proof.
  intro bs. unfold bytes_ok. rewrite Forall_forall, forallb_forall.
  split; intros H x Hx; apply byte_ok_b_iff; auto.
Qed.

Fixpoint bufs_differ (b1 b2 : list Z) : bool :=
  match b1, b2 with
  | [], [] => false
  | x :: xs, y :: ys => negb (Z.eqb x y) || bufs_differ xs ys
  | _, _ => true
  end.

Definition bufs_differ_n (b1 b2 : list Z) (n : nat) : bool :=
  bufs_differ (firstn n b1) (firstn n b2).

Theorem bufs_differ_iff_neq :
  forall (b1 b2 : list Z),
    length b1 = length b2 ->
    (bufs_differ b1 b2 = false <-> b1 = b2).
Proof.
  induction b1 as [| x xs IH]; intros [| y ys] Hlen; simpl in *.
  - split; reflexivity.
  - discriminate.
  - discriminate.
  - inversion Hlen as [Hlen'].
    rewrite Bool.orb_false_iff, Bool.negb_false_iff, Z.eqb_eq.
    rewrite (IH ys Hlen').
    split.
    + intros [-> ->]. reflexivity.
    + intro Heq. inversion Heq. split; reflexivity.
Qed.

(** ** Canonical DER Length Codec (ITU-T X.690 Section 8.1.3) *)

Definition encode_der_len (v : Z) : list Z :=
  if v <? 128 then
    [v]
  else if v <? 256 then
    [129; v]
  else if v <? 65536 then
    [130; v / 256; v mod 256]
  else if v <? 16777216 then
    [131; v / 65536; (v / 256) mod 256; v mod 256]
  else
    [132; (v / 16777216) mod 256; (v / 65536) mod 256; (v / 256) mod 256; v mod 256].

Definition get_length_hdr (buf : list Z) : option (Z * nat) :=
  match buf with
  | [] => None
  | b0 :: rest =>
      if negb (byte_ok_b b0) then None
      else if b0 <? 128 then
        Some (b0, 1%nat)
      else if b0 =? 128 then
        None
      else if b0 =? 129 then
        match rest with
        | b1 :: _ =>
            if byte_ok_b b1 && (128 <=? b1) then Some (b1, 2%nat)
            else None
        | _ => None
        end
      else if b0 =? 130 then
        match rest with
        | b1 :: b2 :: _ =>
            let val := b1 * 256 + b2 in
            if byte_ok_b b1 && byte_ok_b b2 && (256 <=? val) then Some (val, 3%nat)
            else None
        | _ => None
        end
      else if b0 =? 131 then
        match rest with
        | b1 :: b2 :: b3 :: _ =>
            let val := b1 * 65536 + b2 * 256 + b3 in
            if byte_ok_b b1 && byte_ok_b b2 && byte_ok_b b3 && (65536 <=? val) then
              Some (val, 4%nat)
            else None
        | _ => None
        end
      else if b0 =? 132 then
        match rest with
        | b1 :: b2 :: b3 :: b4 :: _ =>
            let val := b1 * 16777216 + b2 * 65536 + b3 * 256 + b4 in
            if byte_ok_b b1 && byte_ok_b b2 && byte_ok_b b3 && byte_ok_b b4 && (16777216 <=? val) then
              Some (val, 5%nat)
            else None
        | _ => None
        end
      else None
  end.

Definition get_length (buf : list Z) : option (Z * nat) :=
  match get_length_hdr buf with
  | Some (adv, eaten) =>
      if Z.of_nat eaten + adv <=? Z.of_nat (length buf) then
        Some (adv, eaten)
      else None
  | None => None
  end.

Lemma get_length_hdr_bounds :
  forall (buf : list Z) (v : Z) (eaten : nat),
    get_length_hdr buf = Some (v, eaten) ->
    0 <= v < 4294967296 /\ (1 <= eaten <= 5)%nat /\ (eaten <= length buf)%nat.
Proof.
  intros [| b0 rest] v eaten H; unfold get_length_hdr in H; try discriminate.
  destruct (byte_ok_b b0) eqn:Hb0; [| discriminate].
  cbv iota zeta in H. simpl negb in H. cbv iota zeta in H.
  apply byte_ok_b_iff in Hb0. unfold byte_ok in Hb0.
  destruct (b0 <? 128) eqn:Hlt128.
  - apply Z.ltb_lt in Hlt128. cbv iota in H. injection H as <- <-. cbn [length]; lia.
  - destruct (b0 =? 128) eqn:Heq128; [cbv iota in H; discriminate |].
    destruct (b0 =? 129) eqn:Heq129.
    + destruct rest as [| b1 r1]; cbv iota zeta in H; try discriminate.
      destruct (byte_ok_b b1 && (128 <=? b1)) eqn:Hc; cbv iota in H; [| discriminate].
      apply Bool.andb_true_iff in Hc as [Hb1 Hmin].
      apply byte_ok_b_iff in Hb1. apply Z.leb_le in Hmin.
      injection H as <- <-. unfold byte_ok in Hb1. cbn [length]; lia.
    + destruct (b0 =? 130) eqn:Heq130.
      * destruct rest as [| b1 [| b2 r2]]; cbv iota zeta in H; try discriminate.
        destruct (byte_ok_b b1 && byte_ok_b b2 && (256 <=? b1 * 256 + b2)) eqn:Hc; cbv iota in H; [| discriminate].
        apply Bool.andb_true_iff in Hc as [Hc1 Hmin].
        apply Bool.andb_true_iff in Hc1 as [Hb1 Hb2].
        apply byte_ok_b_iff in Hb1. apply byte_ok_b_iff in Hb2.
        apply Z.leb_le in Hmin. injection H as <- <-. unfold byte_ok in *. cbn [length]; lia.
      * destruct (b0 =? 131) eqn:Heq131.
        -- destruct rest as [| b1 [| b2 [| b3 r3]]]; cbv iota zeta in H; try discriminate.
           destruct (byte_ok_b b1 && byte_ok_b b2 && byte_ok_b b3 && (65536 <=? b1 * 65536 + b2 * 256 + b3)) eqn:Hc; cbv iota in H; [| discriminate].
           apply Bool.andb_true_iff in Hc as [Hc1 Hmin].
           apply Bool.andb_true_iff in Hc1 as [Hc2 Hb3].
           apply Bool.andb_true_iff in Hc2 as [Hb1 Hb2].
           apply byte_ok_b_iff in Hb1. apply byte_ok_b_iff in Hb2. apply byte_ok_b_iff in Hb3.
           apply Z.leb_le in Hmin. injection H as <- <-. unfold byte_ok in *. cbn [length]; lia.
        -- destruct (b0 =? 132) eqn:Heq132; [| cbv iota in H; discriminate].
           destruct rest as [| b1 [| b2 [| b3 [| b4 r4]]]]; cbv iota zeta in H; try discriminate.
           destruct (byte_ok_b b1 && byte_ok_b b2 && byte_ok_b b3 && byte_ok_b b4 &&
                     (16777216 <=? b1 * 16777216 + b2 * 65536 + b3 * 256 + b4)) eqn:Hc; cbv iota in H; [| discriminate].
           apply Bool.andb_true_iff in Hc as [Hc1 Hmin].
           apply Bool.andb_true_iff in Hc1 as [Hc2 Hb4].
           apply Bool.andb_true_iff in Hc2 as [Hc3 Hb3].
           apply Bool.andb_true_iff in Hc3 as [Hb1 Hb2].
           apply byte_ok_b_iff in Hb1. apply byte_ok_b_iff in Hb2.
           apply byte_ok_b_iff in Hb3. apply byte_ok_b_iff in Hb4.
           apply Z.leb_le in Hmin. injection H as <- <-. unfold byte_ok in *. cbn [length]; lia.
Qed.

Lemma get_length_hdr_app :
  forall (buf extra : list Z) (v : Z) (eaten : nat),
    get_length_hdr buf = Some (v, eaten) ->
    get_length_hdr (buf ++ extra) = Some (v, eaten).
Proof.
  intros [| b0 rest] extra v eaten H; simpl in H; try discriminate.
  simpl. destruct (byte_ok_b b0); simpl in *; [| discriminate].
  destruct (b0 <? 128); [exact H |].
  destruct (b0 =? 128); [discriminate |].
  destruct (b0 =? 129).
  - destruct rest as [| b1 r1]; [discriminate | exact H].
  - destruct (b0 =? 130).
    + destruct rest as [| b1 [| b2 r2]]; try discriminate; exact H.
    + destruct (b0 =? 131).
      * destruct rest as [| b1 [| b2 [| b3 r3]]]; try discriminate; exact H.
      * destruct (b0 =? 132); [| discriminate].
        destruct rest as [| b1 [| b2 [| b3 [| b4 r4]]]]; try discriminate; exact H.
Qed.

Lemma get_length_bounds :
  forall (buf : list Z) (v : Z) (eaten : nat),
    get_length buf = Some (v, eaten) ->
    0 <= v < 4294967296 /\ (1 <= eaten <= 5)%nat /\ Z.of_nat eaten + v <= Z.of_nat (length buf).
Proof.
  intros buf v eaten H. unfold get_length in H.
  destruct (get_length_hdr buf) as [[v' e'] |] eqn:Hh; [| discriminate].
  destruct (Z.of_nat e' + v' <=? Z.of_nat (length buf)) eqn:Hle; [| discriminate].
  inversion H; subst. apply Z.leb_le in Hle.
  apply get_length_hdr_bounds in Hh as [Hv [He _]].
  split; [exact Hv | split; [exact He | exact Hle]].
Qed.

Theorem der_len_encode_decode_id :
  forall (v : Z) (payload : list Z),
    0 <= v < 4294967296 ->
    v <= Z.of_nat (length payload) ->
    get_length (encode_der_len v ++ payload) = Some (v, length (encode_der_len v)).
Proof.
  intros v payload Hv Hpay.
  unfold get_length, get_length_hdr, encode_der_len.
  destruct (v <? 128) eqn:H1.
  - pose proof (proj1 (Z.ltb_lt v 128) H1) as H1lt.
    cbv iota zeta; cbn [app length].
    replace (byte_ok_b v) with true by (symmetry; apply byte_ok_b_iff; unfold byte_ok; lia).
    rewrite H1. simpl negb. cbv iota.
    replace (Z.of_nat 1 + v <=? Z.of_nat (S (length payload))) with true
      by (symmetry; apply Z.leb_le; lia).
    reflexivity.
  - apply Z.ltb_ge in H1.
    destruct (v <? 256) eqn:H2.
    + apply Z.ltb_lt in H2.
      cbv iota zeta; cbn [app length].
      change (negb (byte_ok_b 129)) with false.
      change (129 <? 128) with false. change (129 =? 128) with false. change (129 =? 129) with true.
      cbv iota.
      replace (byte_ok_b v) with true by (symmetry; apply byte_ok_b_iff; unfold byte_ok; lia).
      replace (128 <=? v) with true by (symmetry; apply Z.leb_le; lia).
      cbn [andb]; cbv iota.
      replace (Z.of_nat 2 + v <=? Z.of_nat (S (S (length payload)))) with true
        by (symmetry; apply Z.leb_le; lia).
      reflexivity.
    + apply Z.ltb_ge in H2.
      destruct (v <? 65536) eqn:H3.
      * apply Z.ltb_lt in H3.
        cbv iota zeta; cbn [app length].
        change (negb (byte_ok_b 130)) with false.
        change (130 <? 128) with false. change (130 =? 128) with false.
        change (130 =? 129) with false. change (130 =? 130) with true.
        cbv iota zeta.
        assert (Hq : 0 <= v / 256 < 256) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
        assert (Hr : 0 <= v mod 256 < 256) by (apply Z.mod_pos_bound; lia).
        assert (Hdiv : (v / 256) * 256 + v mod 256 = v) by (pose proof (Z.div_mod v 256 ltac:(lia)); lia).
        replace (byte_ok_b (v / 256)) with true by (symmetry; apply byte_ok_b_iff; unfold byte_ok; lia).
        replace (byte_ok_b (v mod 256)) with true by (symmetry; apply byte_ok_b_iff; unfold byte_ok; lia).
        rewrite Hdiv.
        replace (256 <=? v) with true by (symmetry; apply Z.leb_le; lia).
        cbn [andb]; cbv iota.
        replace (Z.of_nat 3 + v <=? Z.of_nat (S (S (S (length payload))))) with true
          by (symmetry; apply Z.leb_le; lia).
        reflexivity.
      * apply Z.ltb_ge in H3.
        destruct (v <? 16777216) eqn:H4.
        -- apply Z.ltb_lt in H4.
           cbv iota zeta; cbn [app length].
           change (negb (byte_ok_b 131)) with false.
           change (131 <? 128) with false. change (131 =? 128) with false.
           change (131 =? 129) with false. change (131 =? 130) with false.
           change (131 =? 131) with true.
           cbv iota zeta.
           assert (Hb1 : 0 <= v / 65536 < 256) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
           assert (Hb2 : 0 <= (v / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
           assert (Hb3 : 0 <= v mod 256 < 256) by (apply Z.mod_pos_bound; lia).
           assert (Hrec : (v / 65536) * 65536 + ((v / 256) mod 256) * 256 + v mod 256 = v).
           { pose proof (Z.div_mod v 256 ltac:(lia)) as E1.
             pose proof (Z.div_mod (v / 256) 256 ltac:(lia)) as E2.
             rewrite Z.div_div in E2 by lia.
             change (256 * 256) with 65536 in E2. lia. }
           replace (byte_ok_b (v / 65536)) with true by (symmetry; apply byte_ok_b_iff; unfold byte_ok; lia).
           replace (byte_ok_b ((v / 256) mod 256)) with true by (symmetry; apply byte_ok_b_iff; unfold byte_ok; lia).
           replace (byte_ok_b (v mod 256)) with true by (symmetry; apply byte_ok_b_iff; unfold byte_ok; lia).
           rewrite Hrec.
           replace (65536 <=? v) with true by (symmetry; apply Z.leb_le; lia).
           cbn [andb]; cbv iota.
           replace (Z.of_nat 4 + v <=? Z.of_nat (S (S (S (S (length payload)))))) with true
             by (symmetry; apply Z.leb_le; lia).
           reflexivity.
        -- apply Z.ltb_ge in H4.
           cbv iota zeta; cbn [app length].
           change (negb (byte_ok_b 132)) with false.
           change (132 <? 128) with false. change (132 =? 128) with false.
           change (132 =? 129) with false. change (132 =? 130) with false.
           change (132 =? 131) with false. change (132 =? 132) with true.
           cbv iota zeta.
           assert (Hb1 : 0 <= (v / 16777216) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
           assert (Hb2 : 0 <= (v / 65536) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
           assert (Hb3 : 0 <= (v / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
           assert (Hb4 : 0 <= v mod 256 < 256) by (apply Z.mod_pos_bound; lia).
           assert (Hq4 : 0 <= v / 16777216 < 256) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
           assert (Hmod1 : (v / 16777216) mod 256 = v / 16777216) by (apply Z.mod_small; lia).
           assert (Hrec : ((v / 16777216) mod 256) * 16777216 + ((v / 65536) mod 256) * 65536
                          + ((v / 256) mod 256) * 256 + v mod 256 = v).
           { rewrite Hmod1.
             pose proof (Z.div_mod v 256 ltac:(lia)) as E1.
             pose proof (Z.div_mod (v / 256) 256 ltac:(lia)) as E2.
             pose proof (Z.div_mod (v / 65536) 256 ltac:(lia)) as E3.
             rewrite Z.div_div in E2 by lia.
             rewrite Z.div_div in E3 by lia.
             change (256 * 256) with 65536 in E2.
             change (65536 * 256) with 16777216 in E3. lia. }
           replace (byte_ok_b ((v / 16777216) mod 256)) with true by (symmetry; apply byte_ok_b_iff; unfold byte_ok; lia).
           replace (byte_ok_b ((v / 65536) mod 256)) with true by (symmetry; apply byte_ok_b_iff; unfold byte_ok; lia).
           replace (byte_ok_b ((v / 256) mod 256)) with true by (symmetry; apply byte_ok_b_iff; unfold byte_ok; lia).
           replace (byte_ok_b (v mod 256)) with true by (symmetry; apply byte_ok_b_iff; unfold byte_ok; lia).
           rewrite Hrec.
           replace (16777216 <=? v) with true by (symmetry; apply Z.leb_le; lia).
           cbn [andb]; cbv iota.
           replace (Z.of_nat 5 + v <=? Z.of_nat (S (S (S (S (S (length payload))))))) with true
             by (symmetry; apply Z.leb_le; lia).
           reflexivity.
Qed.

Theorem der_len_canonical_unique :
  forall (buf : list Z) (v : Z) (eaten : nat),
    get_length buf = Some (v, eaten) ->
    firstn eaten buf = encode_der_len v.
Proof.
  intros [| b0 rest] v eaten H; unfold get_length, get_length_hdr in H; try discriminate.
  destruct (byte_ok_b b0) eqn:Hb0; [| discriminate].
  simpl negb in H. cbv iota zeta in H.
  apply byte_ok_b_iff in Hb0. unfold byte_ok in Hb0.
  destruct (b0 <? 128) eqn:Hlt128.
  - cbv iota zeta in H.
    destruct (Z.of_nat 1 + b0 <=? Z.of_nat (length (b0 :: rest))); cbv iota in H; [| discriminate].
    injection H as <- <-. apply Z.ltb_lt in Hlt128.
    unfold encode_der_len. rewrite (proj2 (Z.ltb_lt b0 128) Hlt128). reflexivity.
  - destruct (b0 =? 128) eqn:Heq128; [cbv iota in H; discriminate |].
    destruct (b0 =? 129) eqn:Heq129.
    + apply Z.eqb_eq in Heq129; subst.
      destruct rest as [| b1 r1]; cbv iota zeta in H; try discriminate.
      destruct (byte_ok_b b1 && (128 <=? b1)) eqn:Hc; cbv iota in H; [| discriminate].
      destruct (Z.of_nat 2 + b1 <=? Z.of_nat (length (129 :: b1 :: r1))); cbv iota in H; [| discriminate].
      injection H as <- <-.
      apply Bool.andb_true_iff in Hc as [Hb1 Hmin].
      apply byte_ok_b_iff in Hb1. apply Z.leb_le in Hmin. unfold byte_ok in Hb1.
      unfold encode_der_len.
      replace (b1 <? 128) with false by (symmetry; apply Z.ltb_ge; lia).
      replace (b1 <? 256) with true by (symmetry; apply Z.ltb_lt; lia).
      reflexivity.
    + destruct (b0 =? 130) eqn:Heq130.
      * apply Z.eqb_eq in Heq130; subst.
        destruct rest as [| b1 [| b2 r2]]; cbv iota zeta in H; try discriminate.
        destruct (byte_ok_b b1 && byte_ok_b b2 && (256 <=? b1 * 256 + b2)) eqn:Hc; cbv iota in H; [| discriminate].
        destruct (Z.of_nat 3 + (b1 * 256 + b2) <=? Z.of_nat (length (130 :: b1 :: b2 :: r2))); cbv iota in H; [| discriminate].
        injection H as <- <-.
        apply Bool.andb_true_iff in Hc as [Hc1 Hmin].
        apply Bool.andb_true_iff in Hc1 as [Hb1 Hb2].
        apply byte_ok_b_iff in Hb1. apply byte_ok_b_iff in Hb2.
        apply Z.leb_le in Hmin. unfold byte_ok in *.
        unfold encode_der_len.
        replace (b1 * 256 + b2 <? 128) with false by (symmetry; apply Z.ltb_ge; lia).
        replace (b1 * 256 + b2 <? 256) with false by (symmetry; apply Z.ltb_ge; lia).
        replace (b1 * 256 + b2 <? 65536) with true by (symmetry; apply Z.ltb_lt; lia).
        cbn [firstn]. f_equal. f_equal.
        -- apply Z.div_unique with (r := b2); lia.
        -- f_equal. apply Z.mod_unique with (q := b1); lia.
      * destruct (b0 =? 131) eqn:Heq131.
        -- apply Z.eqb_eq in Heq131; subst.
           destruct rest as [| b1 [| b2 [| b3 r3]]]; cbv iota zeta in H; try discriminate.
           destruct (byte_ok_b b1 && byte_ok_b b2 && byte_ok_b b3 && (65536 <=? b1 * 65536 + b2 * 256 + b3)) eqn:Hc; cbv iota in H; [| discriminate].
           destruct (Z.of_nat 4 + (b1 * 65536 + b2 * 256 + b3) <=? Z.of_nat (length (131 :: b1 :: b2 :: b3 :: r3))); cbv iota in H; [| discriminate].
           injection H as <- <-.
           apply Bool.andb_true_iff in Hc as [Hc1 Hmin].
           apply Bool.andb_true_iff in Hc1 as [Hc2 Hb3].
           apply Bool.andb_true_iff in Hc2 as [Hb1 Hb2].
           apply byte_ok_b_iff in Hb1. apply byte_ok_b_iff in Hb2. apply byte_ok_b_iff in Hb3.
           apply Z.leb_le in Hmin. unfold byte_ok in *.
           set (val := b1 * 65536 + b2 * 256 + b3).
           unfold encode_der_len.
           replace (val <? 128) with false by (symmetry; apply Z.ltb_ge; lia).
           replace (val <? 256) with false by (symmetry; apply Z.ltb_ge; lia).
           replace (val <? 65536) with false by (symmetry; apply Z.ltb_ge; lia).
           replace (val <? 16777216) with true by (symmetry; apply Z.ltb_lt; lia).
           assert (Hd1 : val / 65536 = b1) by (symmetry; apply Z.div_unique with (r := b2 * 256 + b3); lia).
           assert (Hd2 : val / 256 = b1 * 256 + b2) by (symmetry; apply Z.div_unique with (r := b3); lia).
           assert (Hm2 : (val / 256) mod 256 = b2) by (rewrite Hd2; symmetry; apply Z.mod_unique with (q := b1); lia).
           assert (Hm3 : val mod 256 = b3) by (symmetry; apply Z.mod_unique with (q := b1 * 256 + b2); lia).
           cbn [firstn]. rewrite Hd1, Hm2, Hm3. reflexivity.
        -- destruct (b0 =? 132) eqn:Heq132; [| cbv iota in H; discriminate].
           apply Z.eqb_eq in Heq132; subst.
           destruct rest as [| b1 [| b2 [| b3 [| b4 r4]]]]; cbv iota zeta in H; try discriminate.
           destruct (byte_ok_b b1 && byte_ok_b b2 && byte_ok_b b3 && byte_ok_b b4 &&
                     (16777216 <=? b1 * 16777216 + b2 * 65536 + b3 * 256 + b4)) eqn:Hc; cbv iota in H; [| discriminate].
           destruct (Z.of_nat 5 + (b1 * 16777216 + b2 * 65536 + b3 * 256 + b4) <=?
                     Z.of_nat (length (132 :: b1 :: b2 :: b3 :: b4 :: r4))); cbv iota in H; [| discriminate].
           injection H as <- <-.
           apply Bool.andb_true_iff in Hc as [Hc1 Hmin].
           apply Bool.andb_true_iff in Hc1 as [Hc2 Hb4].
           apply Bool.andb_true_iff in Hc2 as [Hc3 Hb3].
           apply Bool.andb_true_iff in Hc3 as [Hb1 Hb2].
           apply byte_ok_b_iff in Hb1. apply byte_ok_b_iff in Hb2.
           apply byte_ok_b_iff in Hb3. apply byte_ok_b_iff in Hb4.
           apply Z.leb_le in Hmin. unfold byte_ok in *.
           set (val := b1 * 16777216 + b2 * 65536 + b3 * 256 + b4).
           unfold encode_der_len.
           replace (val <? 128) with false by (symmetry; apply Z.ltb_ge; lia).
           replace (val <? 256) with false by (symmetry; apply Z.ltb_ge; lia).
           replace (val <? 65536) with false by (symmetry; apply Z.ltb_ge; lia).
           replace (val <? 16777216) with false by (symmetry; apply Z.ltb_ge; lia).
           assert (Hd1 : val / 16777216 = b1) by (symmetry; apply Z.div_unique with (r := b2 * 65536 + b3 * 256 + b4); lia).
           assert (Hm1 : (val / 16777216) mod 256 = b1) by (rewrite Hd1; apply Z.mod_small; lia).
           assert (Hd2 : val / 65536 = b1 * 256 + b2) by (symmetry; apply Z.div_unique with (r := b3 * 256 + b4); lia).
           assert (Hm2 : (val / 65536) mod 256 = b2) by (rewrite Hd2; symmetry; apply Z.mod_unique with (q := b1); lia).
           assert (Hd3 : val / 256 = b1 * 65536 + b2 * 256 + b3) by (symmetry; apply Z.div_unique with (r := b4); lia).
           assert (Hm3 : (val / 256) mod 256 = b3) by (rewrite Hd3; symmetry; apply Z.mod_unique with (q := b1 * 256 + b2); lia).
           assert (Hm4 : val mod 256 = b4) by (symmetry; apply Z.mod_unique with (q := b1 * 65536 + b2 * 256 + b3); lia).
           cbn [firstn]. rewrite Hm1, Hm2, Hm3, Hm4. reflexivity.
Qed.

Theorem der_len_rejects_indefinite_0x80 :
  forall (rest : list Z),
    get_length (128 :: rest) = None.
Proof.
  intro rest. reflexivity.
Qed.

Theorem der_len_rejects_nonminimal_1b :
  forall (b1 : Z) (rest : list Z),
    0 <= b1 < 128 ->
    get_length (129 :: b1 :: rest) = None.
Proof.
  intros b1 rest Hb1. unfold get_length, get_length_hdr. simpl.
  replace (128 <=? b1) with false by (symmetry; apply Z.leb_gt; lia).
  rewrite Bool.andb_false_r. reflexivity.
Qed.

Theorem der_len_rejects_nonminimal_2b :
  forall (b1 b2 : Z) (rest : list Z),
    byte_ok b1 -> byte_ok b2 ->
    256 * b1 + b2 < 256 ->
    get_length (130 :: b1 :: b2 :: rest) = None.
Proof.
  intros b1 b2 rest Hb1 Hb2 Hlt. unfold get_length, get_length_hdr.
  cbv iota zeta.
  change (negb (byte_ok_b 130)) with false.
  change (130 <? 128) with false. change (130 =? 128) with false.
  change (130 =? 129) with false. change (130 =? 130) with true.
  cbv iota.
  replace (256 <=? b1 * 256 + b2) with false by (symmetry; apply Z.leb_gt; lia).
  rewrite Bool.andb_false_r. reflexivity.
Qed.

Theorem der_len_rejects_nonminimal_3b :
  forall (b1 b2 b3 : Z) (rest : list Z),
    byte_ok b1 -> byte_ok b2 -> byte_ok b3 ->
    65536 * b1 + 256 * b2 + b3 < 65536 ->
    get_length (131 :: b1 :: b2 :: b3 :: rest) = None.
Proof.
  intros b1 b2 b3 rest Hb1 Hb2 Hb3 Hlt. unfold get_length, get_length_hdr.
  cbv iota zeta.
  change (negb (byte_ok_b 131)) with false.
  change (131 <? 128) with false. change (131 =? 128) with false.
  change (131 =? 129) with false. change (131 =? 130) with false.
  change (131 =? 131) with true.
  cbv iota.
  replace (65536 <=? b1 * 65536 + b2 * 256 + b3) with false by (symmetry; apply Z.leb_gt; lia).
  rewrite Bool.andb_false_r. reflexivity.
Qed.

Theorem der_len_rejects_nonminimal_4b :
  forall (b1 b2 b3 b4 : Z) (rest : list Z),
    byte_ok b1 -> byte_ok b2 -> byte_ok b3 -> byte_ok b4 ->
    16777216 * b1 + 65536 * b2 + 256 * b3 + b4 < 16777216 ->
    get_length (132 :: b1 :: b2 :: b3 :: b4 :: rest) = None.
Proof.
  intros b1 b2 b3 b4 rest Hb1 Hb2 Hb3 Hb4 Hlt. unfold get_length, get_length_hdr.
  cbv iota zeta.
  change (negb (byte_ok_b 132)) with false.
  change (132 <? 128) with false. change (132 =? 128) with false.
  change (132 =? 129) with false. change (132 =? 130) with false.
  change (132 =? 131) with false. change (132 =? 132) with true.
  cbv iota.
  replace (16777216 <=? b1 * 16777216 + b2 * 65536 + b3 * 256 + b4) with false
    by (symmetry; apply Z.leb_gt; lia).
  rewrite Bool.andb_false_r. reflexivity.
Qed.

(** ** DER Identifier & TLV Header Parsing *)

Definition get_identifier_high_tag (bs : list Z) : option (Z * nat) :=
  match bs with
  | b1 :: rest1 =>
      if negb (byte_ok_b b1) then None
      else if b1 <? 128 then
        if b1 <? 31 then None else Some (b1, 1%nat)
      else
        match rest1 with
        | b2 :: rest2 =>
            if negb (byte_ok_b b2) then None
            else
              let t2 := (b1 - 128) * 128 + (b2 mod 128) in
              if b2 <? 128 then
                if t2 <? 31 then None else Some (t2, 2%nat)
              else
                match rest2 with
                | b3 :: rest3 =>
                    if negb (byte_ok_b b3) then None
                    else
                      let t3 := t2 * 128 + (b3 mod 128) in
                      if b3 <? 128 then
                        if t3 <? 31 then None else Some (t3, 3%nat)
                      else
                        match rest3 with
                        | b4 :: _ =>
                            if negb (byte_ok_b b4) then None
                            else if b4 <? 128 then
                              let t4 := t3 * 128 + b4 in
                              if t4 <? 31 then None else Some (t4, 4%nat)
                            else None
                        | [] => None
                        end
                | [] => None
                end
        | [] => None
        end
  | [] => None
  end.

Definition get_identifier (buf : list Z) : option (Z * Z * Z * nat) :=
  match buf with
  | [] => None
  | b0 :: rest =>
      if negb (byte_ok_b b0) then None
      else
        let cls := b0 / 64 in
        let pc := (b0 / 32) mod 2 in
        let tag := b0 mod 32 in
        if tag =? 31 then
          match get_identifier_high_tag rest with
          | Some (htag, hlen) => Some (cls, pc, htag, (1 + hlen)%nat)
          | None => None
          end
        else
          Some (cls, pc, tag, 1%nat)
  end.

Lemma get_identifier_high_tag_bounds :
  forall bs tag n,
    get_identifier_high_tag bs = Some (tag, n) ->
    (1 <= n <= 4)%nat /\ (n <= length bs)%nat.
Proof.
  intros [| b1 r1] tag n H; simpl in H; [discriminate |].
  destruct (byte_ok_b b1); simpl in H; [| discriminate].
  destruct (b1 <? 128).
  - destruct (b1 <? 31); [discriminate | inversion H; subst; simpl; lia].
  - destruct r1 as [| b2 r2]; [discriminate |]. cbv iota zeta in H.
    destruct (byte_ok_b b2); simpl in H; [| discriminate].
    destruct (b2 <? 128).
    + destruct ((b1 - 128) * 128 + b2 mod 128 <? 31); [discriminate | inversion H; subst; simpl; lia].
    + destruct r2 as [| b3 r3]; [discriminate |]. cbv iota zeta in H.
      destruct (byte_ok_b b3); simpl in H; [| discriminate].
      destruct (b3 <? 128).
      * destruct (((b1 - 128) * 128 + b2 mod 128) * 128 + b3 mod 128 <? 31);
          [discriminate | inversion H; subst; simpl; lia].
      * destruct r3 as [| b4 r4]; [discriminate |]. cbv iota zeta in H.
        destruct (byte_ok_b b4); simpl in H; [| discriminate].
        destruct (b4 <? 128); [| discriminate].
        destruct ((((b1 - 128) * 128 + b2 mod 128) * 128 + b3 mod 128) * 128 + b4 <? 31);
          [discriminate | inversion H; subst; simpl; lia].
Qed.

Lemma get_identifier_high_tag_app :
  forall bs extra tag n,
    get_identifier_high_tag bs = Some (tag, n) ->
    get_identifier_high_tag (bs ++ extra) = Some (tag, n).
Proof.
  intros [| b1 r1] extra tag n H; simpl in H; [discriminate |].
  simpl. destruct (byte_ok_b b1); simpl in *; [| discriminate].
  destruct (b1 <? 128); [exact H |].
  destruct r1 as [| b2 r2]; [discriminate |].
  simpl. destruct (byte_ok_b b2); simpl in *; [| discriminate].
  destruct (b2 <? 128); [exact H |].
  destruct r2 as [| b3 r3]; [discriminate |].
  simpl. destruct (byte_ok_b b3); simpl in *; [| discriminate].
  destruct (b3 <? 128); [exact H |].
  destruct r3 as [| b4 r4]; [discriminate | exact H].
Qed.

Lemma get_identifier_bounds :
  forall buf cls pc tag n,
    get_identifier buf = Some (cls, pc, tag, n) ->
    (1 <= n <= 5)%nat /\ (n <= length buf)%nat.
Proof.
  intros [| b0 rest] cls pc tag n H; simpl in H; [discriminate |].
  destruct (byte_ok_b b0); simpl in H; [| discriminate].
  destruct (b0 mod 32 =? 31).
  - destruct (get_identifier_high_tag rest) as [[ht hn] |] eqn:Hh; [| discriminate].
    inversion H; subst.
    apply get_identifier_high_tag_bounds in Hh. simpl; lia.
  - inversion H; subst. simpl; lia.
Qed.

Lemma get_identifier_app :
  forall buf extra cls pc tag n,
    get_identifier buf = Some (cls, pc, tag, n) ->
    get_identifier (buf ++ extra) = Some (cls, pc, tag, n).
Proof.
  intros [| b0 rest] extra cls pc tag n H; simpl in H; [discriminate |].
  simpl. destruct (byte_ok_b b0); simpl in *; [| discriminate].
  destruct (b0 mod 32 =? 31); [| exact H].
  destruct (get_identifier_high_tag rest) as [[ht hn] |] eqn:Hh; [| discriminate].
  rewrite (get_identifier_high_tag_app rest extra ht hn Hh). exact H.
Qed.

Definition parse_id_len (buf : list Z) (exp_class exp_type : Z) : option (nat * nat) :=
  match get_identifier buf with
  | Some (cls, _pc, tag, id_len) =>
      if (cls =? exp_class) && (tag =? exp_type) then
        match get_length (skipn id_len buf) with
        | Some (adv_len, l_len) =>
            let hdr := (id_len + l_len)%nat in
            let clen := Z.to_nat adv_len in
            if Nat.leb (hdr + clen) (length buf) then
              Some (hdr, clen)
            else None
        | None => None
        end
      else None
  | None => None
  end.

Theorem der_id_len_bounds :
  forall (buf : list Z) (exp_class exp_type : Z) (hdr clen : nat),
    parse_id_len buf exp_class exp_type = Some (hdr, clen) ->
    (0 < hdr)%nat /\
    (hdr + clen <= length buf)%nat /\
    exists pc id_len,
      get_identifier buf = Some (exp_class, pc, exp_type, id_len) /\
      (id_len < hdr)%nat.
Proof.
  intros buf exp_class exp_type hdr clen H.
  unfold parse_id_len in H.
  destruct (get_identifier buf) as [[[[cls pc] tag] id_len] |] eqn:Hid; [| discriminate].
  destruct ((cls =? exp_class) && (tag =? exp_type)) eqn:Htag; [| discriminate].
  apply Bool.andb_true_iff in Htag as [Hcls Hty].
  apply Z.eqb_eq in Hcls; apply Z.eqb_eq in Hty; subst.
  destruct (get_length (skipn id_len buf)) as [[adv_len l_len] |] eqn:Hlen; [| discriminate].
  destruct (Nat.leb (id_len + l_len + Z.to_nat adv_len) (length buf)) eqn:Hle; [| discriminate].
  inversion H; subst.
  apply Nat.leb_le in Hle.
  pose proof (get_identifier_bounds _ _ _ _ _ Hid) as [Hidb _].
  apply get_length_bounds in Hlen as [_ [Hlb _]].
  repeat split; try lia.
  exists pc, id_len. split; [reflexivity | lia].
Qed.

Lemma parse_id_len_app :
  forall (buf extra : list Z) (exp_class exp_type : Z) (hdr clen : nat),
    parse_id_len buf exp_class exp_type = Some (hdr, clen) ->
    parse_id_len (buf ++ extra) exp_class exp_type = Some (hdr, clen).
Proof.
  intros buf extra exp_class exp_type hdr clen H.
  unfold parse_id_len in *.
  destruct (get_identifier buf) as [[[[cls pc] tag] id_len] |] eqn:Hid; [| discriminate].
  rewrite (get_identifier_app buf extra cls pc tag id_len Hid).
  destruct ((cls =? exp_class) && (tag =? exp_type)); [| discriminate].
  destruct (get_length (skipn id_len buf)) as [[adv_len l_len] |] eqn:Hgl; [| discriminate].
  destruct (Nat.leb (id_len + l_len + Z.to_nat adv_len) (length buf)) eqn:Hle; [| discriminate].
  inversion H; subst.
  apply Nat.leb_le in Hle.
  pose proof (get_identifier_bounds buf cls pc tag id_len Hid) as [_ Hid_le].
  unfold get_length in Hgl.
  destruct (get_length_hdr (skipn id_len buf)) as [[v' e'] |] eqn:Hhdr; [| discriminate].
  destruct (Z.of_nat e' + v' <=? Z.of_nat (length (skipn id_len buf))) eqn:Hgl_le; [| discriminate].
  inversion Hgl; subst.
  apply Z.leb_le in Hgl_le.
  rewrite skipn_app.
  replace (id_len - length buf)%nat with 0%nat by lia.
  simpl.
  unfold get_length.
  rewrite (get_length_hdr_app (skipn id_len buf) extra adv_len l_len Hhdr).
  rewrite length_app.
  replace (Z.of_nat l_len + adv_len <=? Z.of_nat (length (skipn id_len buf) + length extra)) with true
    by (symmetry; apply Z.leb_le; lia).
  rewrite length_app.
  replace (Nat.leb (id_len + l_len + Z.to_nat adv_len) (length buf + length extra)) with true
    by (symmetry; apply Nat.leb_le; lia).
  reflexivity.
Qed.

(** ** Minimal Signed Two's-Complement DER INTEGER (ITU-T X.690 Section 8.3.2) *)

Fixpoint decode_uint_be (bs : list Z) : Z :=
  match bs with
  | [] => 0
  | b :: rest => b * (2 ^ (8 * Z.of_nat (length rest))) + decode_uint_be rest
  end.

Definition decode_sint_be (bs : list Z) : Z :=
  match bs with
  | [] => 0
  | b :: rest =>
      if b <? 128 then decode_uint_be (b :: rest)
      else decode_uint_be (b :: rest) - 2 ^ (8 * Z.of_nat (length (b :: rest)))
  end.

Definition check_minimal_int_bytes (val : list Z) : bool :=
  match val with
  | [] => false
  | [b] => byte_ok_b b
  | b0 :: b1 :: rest =>
      forallb byte_ok_b (b0 :: b1 :: rest) &&
      negb ((b0 =? 0) && (b1 <? 128)) &&
      negb ((b0 =? 255) && (128 <=? b1))
  end.

Definition parse_integer (buf : list Z) (exp_class exp_type : Z) (non_negative : bool)
  : option (nat * nat) :=
  match parse_id_len buf exp_class exp_type with
  | Some (hdr, dlen) =>
      if Nat.eqb dlen 0 then None
      else
        let val := firstn dlen (skipn hdr buf) in
        if negb (check_minimal_int_bytes val) then None
        else if non_negative then
          match val with
          | b0 :: _ => if 128 <=? b0 then None else Some (hdr, dlen)
          | [] => None
          end
        else Some (hdr, dlen)
  | None => None
  end.

Lemma decode_uint_be_bounds :
  forall bs,
    bytes_ok bs ->
    0 <= decode_uint_be bs < 2 ^ (8 * Z.of_nat (length bs)).
Proof.
  induction bs as [| b rest IH]; intro Hok.
  - simpl. lia.
  - inversion Hok as [| ? ? Hb Hrest]; subst.
    specialize (IH Hrest).
    unfold byte_ok in Hb.
    cbn [decode_uint_be length].
    replace (8 * Z.of_nat (S (length rest)))
      with (8 + 8 * Z.of_nat (length rest)) by lia.
    rewrite Z.pow_add_r by lia.
    change (2 ^ 8) with 256.
    nia.
Qed.

Lemma decode_uint_be_inj :
  forall bs1 bs2,
    bytes_ok bs1 ->
    bytes_ok bs2 ->
    length bs1 = length bs2 ->
    decode_uint_be bs1 = decode_uint_be bs2 ->
    bs1 = bs2.
Proof.
  induction bs1 as [| b1 r1 IH]; intros [| b2 r2] Hok1 Hok2 Hlen Heq; cbn [decode_uint_be length] in *; try discriminate.
  - reflexivity.
  - inversion Hlen as [Hlen'].
    inversion Hok1 as [| ? ? Hb1 Hr1]; subst.
    inversion Hok2 as [| ? ? Hb2 Hr2]; subst.
    rewrite Hlen' in Heq.
    pose proof (decode_uint_be_bounds r1 Hr1) as Hr1b.
    pose proof (decode_uint_be_bounds r2 Hr2) as Hr2b.
    rewrite Hlen' in Hr1b.
    assert (Hpow : 0 < 2 ^ (8 * Z.of_nat (length r2))) by (apply Z.pow_pos_nonneg; lia).
    assert (Hb : b1 = b2) by nia.
    subst b2.
    assert (Hr : decode_uint_be r1 = decode_uint_be r2) by lia.
    f_equal. apply IH; assumption.
Qed.

Lemma minimal_int_bytes_ok :
  forall bs, check_minimal_int_bytes bs = true -> bytes_ok bs /\ (1 <= length bs)%nat.
Proof.
  intros [| b0 [| b1 rest]] H; unfold check_minimal_int_bytes in H.
  - discriminate.
  - apply byte_ok_b_iff in H. split; [apply Forall_cons; [exact H | apply Forall_nil] | cbn [length]; lia].
  - apply Bool.andb_true_iff in H as [H1 _].
    apply Bool.andb_true_iff in H1 as [Hok _].
    apply forallb_byte_ok_iff in Hok.
    split; [exact Hok | cbn [length]; lia].
Qed.

Lemma minimal_int_range :
  forall bs,
    check_minimal_int_bytes bs = true ->
    match bs with
    | [] => False
    | [b] => -128 <= decode_sint_be [b] < 128
    | b0 :: b1 :: rest =>
        let k := 8 * Z.of_nat (length (b1 :: rest)) - 1 in
        let m := 8 * Z.of_nat (length (b0 :: b1 :: rest)) - 1 in
        (2 ^ k <= decode_sint_be (b0 :: b1 :: rest) < 2 ^ m) \/
        (- 2 ^ m <= decode_sint_be (b0 :: b1 :: rest) < - 2 ^ k)
    end.
Proof.
  intros [| b0 [| b1 rest]] H; unfold check_minimal_int_bytes in H.
  - discriminate.
  - apply byte_ok_b_iff in H. unfold byte_ok in H.
    unfold decode_sint_be, decode_uint_be. simpl.
    destruct (b0 <? 128) eqn:Hlt; [apply Z.ltb_lt in Hlt | apply Z.ltb_ge in Hlt]; lia.
  - apply Bool.andb_true_iff in H as [H1 Hnff].
    apply Bool.andb_true_iff in H1 as [Hok Hn00].
    apply forallb_byte_ok_iff in Hok.
    inversion Hok as [| ? ? Hb0 Hrest1]; subst.
    inversion Hrest1 as [| ? ? Hb1 Hrest]; subst.
    unfold byte_ok in Hb0, Hb1.
    pose proof (decode_uint_be_bounds rest Hrest) as Hrb.
    set (r := Z.of_nat (length rest)).
    set (P := 2 ^ (8 * r)).
    assert (HP : 0 < P) by (unfold P; apply Z.pow_pos_nonneg; lia).
    unfold decode_sint_be. cbn [decode_uint_be length].
    replace (8 * Z.of_nat (S (length rest))) with (8 + 8 * r) by lia.
    replace (8 * Z.of_nat (S (S (length rest)))) with (16 + 8 * r) by lia.
    replace (8 + 8 * r - 1) with (7 + 8 * r) by lia.
    replace (16 + 8 * r - 1) with (15 + 8 * r) by lia.
    rewrite !Z.pow_add_r by lia.
    change (2 ^ 7) with 128. change (2 ^ 8) with 256.
    change (2 ^ 15) with 32768. change (2 ^ 16) with 65536.
    fold r in Hrb. fold P in Hrb. fold r. fold P.
    destruct (b0 <? 128) eqn:Hlt.
    + left. apply Z.ltb_lt in Hlt.
      apply Bool.negb_true_iff, Bool.andb_false_iff in Hn00.
      destruct Hn00 as [Hb0_ne | Hb1_ge].
      * apply Z.eqb_neq in Hb0_ne. nia.
      * apply Z.ltb_ge in Hb1_ge. nia.
    + right. apply Z.ltb_ge in Hlt.
      apply Bool.negb_true_iff, Bool.andb_false_iff in Hnff.
      destruct Hnff as [Hb0_ne | Hb1_lt].
      * apply Z.eqb_neq in Hb0_ne. nia.
      * apply Z.leb_gt in Hb1_lt. nia.
Qed.

Lemma pow2_strict_mono : forall a b, 0 <= a < b -> 2 ^ a < 2 ^ b.
Proof.
  intros a b [Ha Hab]. apply Z.pow_lt_mono_r; lia.
Qed.

Lemma minimal_int_same_length :
  forall bs1 bs2,
    check_minimal_int_bytes bs1 = true ->
    check_minimal_int_bytes bs2 = true ->
    decode_sint_be bs1 = decode_sint_be bs2 ->
    length bs1 = length bs2.
Proof.
  intros bs1 bs2 H1 H2 Heq.
  pose proof (minimal_int_range bs1 H1) as R1.
  pose proof (minimal_int_range bs2 H2) as R2.
  destruct (Nat.eq_dec (length bs1) (length bs2)) as [Heql | Hneq]; [exact Heql |].
  assert (Habs : forall x y,
    check_minimal_int_bytes x = true ->
    check_minimal_int_bytes y = true ->
    decode_sint_be x = decode_sint_be y ->
    (length x < length y)%nat -> False).
  { intros x y Hx Hy Hxy Hlt.
    pose proof (minimal_int_range x Hx) as Rx.
    pose proof (minimal_int_range y Hy) as Ry.
    destruct x as [| x0 [| x1 xr]]; [contradiction | | ];
    destruct y as [| y0 [| y1 yr]]; try (simpl in Hlt; lia).
    - simpl in Hlt. cbv zeta in Ry.
      assert (Hp : 128 <= 2 ^ (8 * Z.of_nat (length (y1 :: yr)) - 1)).
      { change 128 with (2 ^ 7). apply Z.pow_le_mono_r; cbn [length]; lia. }
      lia.
    - simpl in Hlt. cbv zeta in Rx, Ry.
      assert (Hp : 2 ^ (8 * Z.of_nat (length (x0 :: x1 :: xr)) - 1) <=
                   2 ^ (8 * Z.of_nat (length (y1 :: yr)) - 1)).
      { apply Z.pow_le_mono_r; cbn [length]; lia. }
      lia. }
  destruct (proj1 (Nat.lt_gt_cases (length bs1) (length bs2)) Hneq) as [Hlt | Hgt].
  - exfalso. exact (Habs bs1 bs2 H1 H2 Heq Hlt).
  - exfalso. exact (Habs bs2 bs1 H2 H1 (eq_sym Heq) Hgt).
Qed.

Lemma minimal_der_int_injective :
  forall bs1 bs2,
    check_minimal_int_bytes bs1 = true ->
    check_minimal_int_bytes bs2 = true ->
    decode_sint_be bs1 = decode_sint_be bs2 ->
    bs1 = bs2.
Proof.
  intros bs1 bs2 H1 H2 Heq.
  pose proof (minimal_int_same_length bs1 bs2 H1 H2 Heq) as Hlen.
  pose proof (minimal_int_bytes_ok bs1 H1) as [Hok1 _].
  pose proof (minimal_int_bytes_ok bs2 H2) as [Hok2 _].
  destruct bs1 as [| b1 r1]; [simpl in H1; discriminate |].
  destruct bs2 as [| b2 r2]; [simpl in H2; discriminate |].
  apply decode_uint_be_inj; try assumption.
  unfold decode_sint_be in Heq.
  rewrite Hlen in Heq.
  pose proof (decode_uint_be_bounds (b1 :: r1) Hok1) as U1.
  pose proof (decode_uint_be_bounds (b2 :: r2) Hok2) as U2.
  rewrite Hlen in U1.
  destruct (b1 <? 128) eqn:Hlt1; destruct (b2 <? 128) eqn:Hlt2; lia.
Qed.

Theorem der_int_canonical_unique :
  forall (buf1 buf2 : list Z) (cls ty : Z) (nn1 nn2 : bool)
         (hdr1 dlen1 hdr2 dlen2 : nat),
    parse_integer buf1 cls ty nn1 = Some (hdr1, dlen1) ->
    parse_integer buf2 cls ty nn2 = Some (hdr2, dlen2) ->
    decode_sint_be (firstn dlen1 (skipn hdr1 buf1)) =
    decode_sint_be (firstn dlen2 (skipn hdr2 buf2)) ->
    firstn dlen1 (skipn hdr1 buf1) = firstn dlen2 (skipn hdr2 buf2).
Proof.
  intros buf1 buf2 cls ty nn1 nn2 hdr1 dlen1 hdr2 dlen2 Hp1 Hp2 Heq.
  unfold parse_integer in Hp1, Hp2.
  destruct (parse_id_len buf1 cls ty) as [[h1 d1] |] eqn:Hid1; [| discriminate].
  destruct (Nat.eqb d1 0); [discriminate |].
  destruct (check_minimal_int_bytes (firstn d1 (skipn h1 buf1))) eqn:Hm1; simpl in Hp1; [| discriminate].
  destruct (parse_id_len buf2 cls ty) as [[h2 d2] |] eqn:Hid2; [| discriminate].
  destruct (Nat.eqb d2 0); [discriminate |].
  destruct (check_minimal_int_bytes (firstn d2 (skipn h2 buf2))) eqn:Hm2; simpl in Hp2; [| discriminate].
  assert (Eh1 : h1 = hdr1 /\ d1 = dlen1).
  { destruct nn1; [destruct (firstn d1 (skipn h1 buf1)) as [| b0 r0]; [discriminate | destruct (128 <=? b0); [discriminate |]] |];
    inversion Hp1; auto. }
  assert (Eh2 : h2 = hdr2 /\ d2 = dlen2).
  { destruct nn2; [destruct (firstn d2 (skipn h2 buf2)) as [| b0 r0]; [discriminate | destruct (128 <=? b0); [discriminate |]] |];
    inversion Hp2; auto. }
  destruct Eh1 as [-> ->]. destruct Eh2 as [-> ->].
  apply minimal_der_int_injective; assumption.
Qed.

Theorem der_int_rejects_redundant_padding :
  forall (buf : list Z) (cls ty : Z) (nn : bool) (hdr dlen : nat) (b0 b1 : Z) (rest : list Z),
    parse_id_len buf cls ty = Some (hdr, dlen) ->
    firstn dlen (skipn hdr buf) = b0 :: b1 :: rest ->
    ((b0 = 0 /\ b1 < 128) \/ (b0 = 255 /\ 128 <= b1)) ->
    parse_integer buf cls ty nn = None.
Proof.
  intros buf cls ty nn hdr dlen b0 b1 rest Hid Hval Hpad.
  unfold parse_integer. rewrite Hid.
  destruct (Nat.eqb dlen 0) eqn:Hz; [reflexivity |].
  rewrite Hval. unfold check_minimal_int_bytes.
  destruct Hpad as [[Hb0 Hlt] | [Hb0 Hge]]; subst b0.
  - replace (0 =? 0) with true by reflexivity.
    replace (b1 <? 128) with true by (symmetry; apply Z.ltb_lt; lia).
    simpl. rewrite Bool.andb_false_r. reflexivity.
  - replace (255 =? 255) with true by reflexivity.
    replace (128 <=? b1) with true by (symmetry; apply Z.leb_le; lia).
    simpl. rewrite Bool.andb_false_r. reflexivity.
Qed.

(** ** Canonical DER BOOLEAN (ITU-T X.690 Section 11.1) & Exact DER NULL *)

Definition parse_boolean (buf : list Z) : option nat :=
  match buf with
  | b0 :: b1 :: b2 :: _ =>
      if (b0 =? ASN1_TYPE_BOOLEAN) && (b1 =? 1) && ((b2 =? 0) || (b2 =? 255))
      then Some 3%nat
      else None
  | _ => None
  end.

Theorem der_bool_canonical_only_00_ff :
  forall (buf : list Z) (eaten : nat),
    parse_boolean buf = Some eaten <->
    eaten = 3%nat /\
    exists b2 rest, buf = ASN1_TYPE_BOOLEAN :: 1 :: b2 :: rest /\ (b2 = 0 \/ b2 = 255).
Proof.
  intros buf eaten. split.
  - intro H. unfold parse_boolean in H.
    destruct buf as [| b0 [| b1 [| b2 rest]]]; try discriminate.
    destruct ((b0 =? ASN1_TYPE_BOOLEAN) && (b1 =? 1) && ((b2 =? 0) || (b2 =? 255))) eqn:Hc;
      [| discriminate].
    inversion H; subst.
    apply Bool.andb_true_iff in Hc as [H12 Hb2].
    apply Bool.andb_true_iff in H12 as [Hb0 Hb1].
    apply Z.eqb_eq in Hb0. apply Z.eqb_eq in Hb1.
    apply Bool.orb_true_iff in Hb2 as [Hb2 | Hb2]; apply Z.eqb_eq in Hb2; subst.
    + split; [reflexivity | exists 0, rest; auto].
    + split; [reflexivity | exists 255, rest; auto].
  - intros [-> [b2 [rest [-> [-> | ->]]]]]; reflexivity.
Qed.

Definition parse_null (buf : list Z) : option nat :=
  match buf with
  | [b0; b1] =>
      if (b0 =? ASN1_TYPE_NULL) && (b1 =? 0) then Some 2%nat else None
  | _ => None
  end.

Theorem der_null_exact_05_00 :
  forall (buf : list Z) (eaten : nat),
    parse_null buf = Some eaten <->
    buf = [5; 0] /\ eaten = 2%nat.
Proof.
  intros buf eaten. split.
  - intro H. unfold parse_null in H.
    destruct buf as [| b0 [| b1 [| b2 rest]]]; try discriminate.
    destruct ((b0 =? ASN1_TYPE_NULL) && (b1 =? 0)) eqn:Hc; [| discriminate].
    inversion H; subst.
    apply Bool.andb_true_iff in Hc as [Hb0 Hb1].
    apply Z.eqb_eq in Hb0. apply Z.eqb_eq in Hb1. subst.
    split; reflexivity.
  - intros [-> ->]. reflexivity.
Qed.

(** ** Bit-Packed Comparable Timestamp Monotonicity (x509-common.c) *)

Definition time_components_to_comparable_u64 (y mo d h mi s : Z) : Z :=
  s + mi * 256 + h * 65536 + d * 16777216 + mo * 4294967296 + y * 1099511627776.

Definition valid_time_components (y mo d h mi s : Z) : Prop :=
  0 <= y <= 9999 /\ 1 <= mo <= 12 /\ 1 <= d <= 31 /\
  0 <= h <= 23 /\ 0 <= mi <= 59 /\ 0 <= s <= 59.

Definition time_lex_lt (y1 mo1 d1 h1 mi1 s1 y2 mo2 d2 h2 mi2 s2 : Z) : Prop :=
  y1 < y2 \/
  (y1 = y2 /\ (mo1 < mo2 \/
  (mo1 = mo2 /\ (d1 < d2 \/
  (d1 = d2 /\ (h1 < h2 \/
  (h1 = h2 /\ (mi1 < mi2 \/
  (mi1 = mi2 /\ s1 < s2))))))))).

Theorem time_u64_strictly_monotonic :
  forall y1 mo1 d1 h1 mi1 s1 y2 mo2 d2 h2 mi2 s2,
    valid_time_components y1 mo1 d1 h1 mi1 s1 ->
    valid_time_components y2 mo2 d2 h2 mi2 s2 ->
    (time_lex_lt y1 mo1 d1 h1 mi1 s1 y2 mo2 d2 h2 mi2 s2 <->
     time_components_to_comparable_u64 y1 mo1 d1 h1 mi1 s1 <
     time_components_to_comparable_u64 y2 mo2 d2 h2 mi2 s2).
Proof.
  intros y1 mo1 d1 h1 mi1 s1 y2 mo2 d2 h2 mi2 s2 H1 H2.
  unfold valid_time_components, time_lex_lt, time_components_to_comparable_u64 in *.
  lia.
Qed.
