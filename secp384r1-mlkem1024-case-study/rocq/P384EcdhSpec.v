(** * NIST P-384 SEC 1 Uncompressed Point Codec and SP 800-56A Constant-Time ECDH
 *
 * Track B: Rocq 9.2 (Stdlib + P384Verified).
 * Zero admitted proofs, zero custom axioms, closed under the global context.
 *
 * Composes P384Verified ({P384Prime, EcGroupLaw, EcJacobian, P384EcdsaProof})
 * without modifying p384-case-study/ and proves:
 *   1. Exact 48-byte big-endian constants p384_p_be, p384_n_be (p384_p_n_be_spec).
 *   2. Exact 48-byte big-endian integer codec round-trip bijectivity on [0, 2^384)
 *      (bytes48_be_roundtrip).
 *   3. SEC 1 Section 2.3.3/2.3.4 97-byte uncompressed point encode/decode
 *      round-trip (p384_uncompressed_roundtrip) and strict fail-closed rejection
 *      of wrong tag (p384_uncompressed_rejects_bad_tag), non-canonical coordinates
 *      >= P384 (p384_uncompressed_rejects_noncanonical), and off-curve points
 *      (p384_uncompressed_rejects_off_curve).
 *   4. Prime-order generator non-degeneracy: forall 1 <= d < N384, [d]G <> O
 *      (p384_gen_mul_nonzero).
 *   5. Constant-time equivalence of RCB complete-addition ECDH to affine group
 *      scalar multiplication (p384_ecdh_ct_equiv).
 *   6. Universal SP 800-56A Diffie-Hellman commutativity and non-degeneracy
 *      for all valid scalars 1 <= d_c, d_s < N384 (p384_ecdh_commutativity).
 *)

From Stdlib Require Import ZArith Znumtheory Bool List Lia PeanoNat.
From P384Verified Require Import P384Prime EcGroupLaw EcJacobian.
Import ListNotations.

Open Scope Z_scope.

(* ========================================================================= *)
(* 0. NIST P-384 Curve Facts and Generator Order (from P384Prime/EcJacobian) *)
(* ========================================================================= *)

Lemma p384_gt3 : P384 > 3.
Proof. unfold P384. lia. Qed.

Lemma p384_odd : P384 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.

Lemma p384_ns_feq : ~ feq P384 (4 * (-27) + 27 * B384 * B384) 0.
Proof.
  intros [H]. rewrite Z.mod_0_l in H by (unfold P384; lia).
  exact (p384_non_singular_simple H).
Qed.

Lemma p384_no2_feq : forall x, ~ feq P384 (x * x * x - 3 * x + B384) 0.
Proof.
  intros x [H]. rewrite Z.mod_0_l in H by (unfold P384; lia).
  exact (p384_no_2_torsion x H).
Qed.

Lemma n384_lt_2_384 : N384 < 2 ^ 384.
Proof. unfold N384. apply Z.ltb_lt. vm_cast_no_check (eq_refl true). Qed.

Lemma n384_pos : 0 < N384.
Proof. unfold N384. lia. Qed.

Definition G_aff  : aff_pt  := AffPt GX384 GY384.
Definition G_proj : proj_pt := mkProj GX384 GY384 1.

Lemma G_on_curve : on_curve P384 B384 G_aff.
Proof. unfold G_aff, on_curve, curve_rhs. exact G_on_curve_eq. Qed.

Lemma G_proj_on_curve : proj_on_curve P384 B384 G_proj.
Proof.
  change G_proj with (ec_projectify G_aff).
  apply (ec_projectify_sound P384 p384_prime p384_gt3 B384 G_aff G_on_curve).
Qed.

Lemma G_proj_to_aff : proj_to_aff P384 G_proj = G_aff.
Proof.
  change G_proj with (ec_projectify G_aff).
  apply (ec_projectify_sound P384 p384_prime p384_gt3 B384 G_aff G_on_curve).
Qed.

Lemma G_order_n : aff_mul P384 N384 G_aff = AffInf.
Proof.
  destruct (ec_mult_sound P384 p384_prime p384_gt3 p384_odd B384 p384_ns_feq
              N384 G_proj (conj (Z.lt_le_incl _ _ n384_pos) n384_lt_2_384) G_proj_on_curve)
    as [_ Haff].
  rewrite G_proj_to_aff in Haff.
  rewrite <- Haff.
  unfold proj_to_aff, ec_affinify.
  assert (Hz0 : pz (ec_mult P384 N384 G_proj) = 0) by (vm_cast_no_check (eq_refl 0)).
  rewrite Hz0. reflexivity.
Qed.

(* ========================================================================= *)
(* 1. Locked P-384 ECDH Constants (4-way synced with C99, ACSL, Python)      *)
(* ========================================================================= *)

Definition p384_coord_bytes : nat := 48%nat.
Definition p384_scalar_bytes : nat := 48%nat.
Definition p384_uncompressed_tag : Z := 0x04.
Definition p384_uncompressed_bytes : nat := 97%nat.
Definition p384_ecdh_ss_bytes : nat := 48%nat.

Definition p384_p_be : list Z :=
  [ 0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff;
    0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff;
    0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff;
    0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0xfe;
    0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
    0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff ].

Definition p384_n_be : list Z :=
  [ 0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff;
    0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff;
    0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff;
    0xc7; 0x63; 0x4d; 0x81; 0xf4; 0x37; 0x2d; 0xdf;
    0x58; 0x1a; 0x0d; 0xb2; 0x48; 0xb0; 0xa7; 0x7a;
    0xec; 0xec; 0x19; 0x6a; 0xcc; 0xc5; 0x29; 0x73 ].

(* ========================================================================= *)
(* 2. Big-Endian 48-Byte Codec                                               *)
(* ========================================================================= *)

Fixpoint bytes_be_to_Z_aux (acc : Z) (bs : list Z) : Z :=
  match bs with
  | [] => acc
  | b :: tl => bytes_be_to_Z_aux (acc * 256 + b) tl
  end.

Definition bytes_be_to_Z (bs : list Z) : Z :=
  bytes_be_to_Z_aux 0 bs.

Fixpoint Z_to_bytes_le (n : nat) (v : Z) : list Z :=
  match n with
  | O => []
  | S n' => (v mod 256) :: Z_to_bytes_le n' (v / 256)
  end.

Definition Z_to_bytes_be (n : nat) (v : Z) : list Z :=
  rev (Z_to_bytes_le n v).

Definition bytes48_be_encode (v : Z) : list Z :=
  Z_to_bytes_be 48%nat v.

Arguments bytes48_be_encode v : simpl never.

Definition bytes48_be_decode (bs : list Z) : Z :=
  bytes_be_to_Z bs.

Lemma bytes_be_to_Z_aux_app : forall l1 l2 acc,
  bytes_be_to_Z_aux acc (l1 ++ l2) = bytes_be_to_Z_aux (bytes_be_to_Z_aux acc l1) l2.
Proof.
  induction l1 as [| b tl IH]; intros l2 acc; simpl; [reflexivity | apply IH].
Qed.

Lemma bytes_be_to_Z_aux_shift : forall bs acc,
  bytes_be_to_Z_aux acc bs = acc * 256 ^ Z.of_nat (length bs) + bytes_be_to_Z_aux 0 bs.
Proof.
  induction bs as [| b tl IH]; intros acc; cbn [bytes_be_to_Z_aux length].
  - change (256 ^ Z.of_nat 0) with 1. lia.
  - rewrite Z.mul_0_l, Z.add_0_l.
    rewrite IH, (IH b).
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    ring.
Qed.

Lemma bytes_be_to_Z_snoc : forall bs b,
  bytes_be_to_Z (bs ++ [b]) = bytes_be_to_Z bs * 256 + b.
Proof.
  intros bs b. unfold bytes_be_to_Z.
  rewrite bytes_be_to_Z_aux_app. reflexivity.
Qed.

Lemma bytes_be_to_Z_bounds : forall bs,
  Forall (fun b => 0 <= b < 256) bs ->
  0 <= bytes_be_to_Z bs < 256 ^ Z.of_nat (length bs).
Proof.
  induction bs as [| b tl IH]; intro Hfa; unfold bytes_be_to_Z in *; cbn [bytes_be_to_Z_aux length] in *.
  - change (256 ^ Z.of_nat 0) with 1. lia.
  - inversion Hfa as [| ? ? Hb Htl]; subst.
    specialize (IH Htl).
    rewrite Z.mul_0_l, Z.add_0_l.
    rewrite bytes_be_to_Z_aux_shift, Nat2Z.inj_succ, Z.pow_succ_r by lia.
    nia.
Qed.

Lemma length_Z_to_bytes_le : forall n v,
  length (Z_to_bytes_le n v) = n.
Proof.
  induction n as [| n' IH]; intros v; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma length_Z_to_bytes_be : forall n v,
  length (Z_to_bytes_be n v) = n.
Proof.
  intros n v. unfold Z_to_bytes_be.
  rewrite length_rev. apply length_Z_to_bytes_le.
Qed.

Lemma Z_to_bytes_le_valid : forall n v,
  Forall (fun b => 0 <= b < 256) (Z_to_bytes_le n v).
Proof.
  induction n as [| n' IH]; intros v; simpl; [constructor |].
  constructor; [apply Z.mod_pos_bound; lia | apply IH].
Qed.

Lemma Z_to_bytes_be_valid : forall n v,
  Forall (fun b => 0 <= b < 256) (Z_to_bytes_be n v).
Proof.
  intros n v. unfold Z_to_bytes_be.
  rewrite Forall_forall. intros b Hin.
  rewrite <- in_rev in Hin.
  pose proof (Z_to_bytes_le_valid n v) as Hle.
  rewrite Forall_forall in Hle.
  apply Hle; exact Hin.
Qed.

Lemma bytes_be_decode_encode : forall n v,
  0 <= v < 256 ^ Z.of_nat n ->
  bytes_be_to_Z (Z_to_bytes_be n v) = v.
Proof.
  induction n as [| n' IH]; intros v Hv.
  - unfold bytes_be_to_Z, Z_to_bytes_be in *. simpl in *. lia.
  - unfold Z_to_bytes_be in *. simpl Z_to_bytes_le. simpl rev.
    rewrite bytes_be_to_Z_snoc.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hv by lia.
    pose proof (Z.div_mod v 256 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound v 256 ltac:(lia)) as Hmod.
    assert (Hdiv : 0 <= v / 256 < 256 ^ Z.of_nat n').
    { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
    rewrite IH by exact Hdiv. lia.
Qed.

Lemma bytes_be_encode_decode : forall bs,
  Forall (fun b => 0 <= b < 256) bs ->
  Z_to_bytes_be (length bs) (bytes_be_to_Z bs) = bs.
Proof.
  intros bs. induction bs as [| b bs' IH] using rev_ind; intros Hfa.
  - reflexivity.
  - apply Forall_app in Hfa. destruct Hfa as [Hbs' Hb].
    inversion Hb as [| ? ? Hb_rng _]; subst.
    rewrite length_app; cbn [length]; rewrite Nat.add_1_r.
    rewrite bytes_be_to_Z_snoc.
    unfold Z_to_bytes_be in *. simpl Z_to_bytes_le. simpl rev.
    assert (Hmod : (bytes_be_to_Z bs' * 256 + b) mod 256 = b).
    { rewrite Z.add_comm, Z_mod_plus_full. apply Z.mod_small; exact Hb_rng. }
    assert (Hdiv : (bytes_be_to_Z bs' * 256 + b) / 256 = bytes_be_to_Z bs').
    { rewrite Z.add_comm, Z_div_plus_full by lia.
      rewrite Z.div_small by exact Hb_rng. lia. }
    rewrite Hmod, Hdiv, IH by exact Hbs'.
    reflexivity.
Qed.

Lemma pow256_48_eq_pow2_384 : 256 ^ Z.of_nat 48 = 2 ^ 384.
Proof. change 256 with (2 ^ 8). rewrite <- Z.pow_mul_r by lia. reflexivity. Qed.

Lemma bytes48_be_encode_len : forall v,
  length (bytes48_be_encode v) = 48%nat.
Proof. intro v. apply length_Z_to_bytes_be. Qed.

Lemma bytes48_be_encode_valid : forall v,
  Forall (fun b => 0 <= b < 256) (bytes48_be_encode v).
Proof. intro v. apply Z_to_bytes_be_valid. Qed.

Theorem p384_p_n_be_spec :
  length p384_p_be = 48%nat /\
  length p384_n_be = 48%nat /\
  bytes48_be_decode p384_p_be = P384 /\
  bytes48_be_decode p384_n_be = N384.
Proof.
  split; [reflexivity |].
  split; [reflexivity |].
  split; [vm_cast_no_check (eq_refl P384) | vm_cast_no_check (eq_refl N384)].
Qed.

Theorem bytes48_be_roundtrip :
  (forall v, 0 <= v < 2 ^ 384 -> bytes48_be_decode (bytes48_be_encode v) = v) /\
  (forall bs, length bs = 48%nat -> Forall (fun b => 0 <= b < 256) bs ->
    bytes48_be_encode (bytes48_be_decode bs) = bs).
Proof.
  split.
  - intros v Hv. unfold bytes48_be_decode, bytes48_be_encode.
    apply bytes_be_decode_encode. rewrite pow256_48_eq_pow2_384. exact Hv.
  - intros bs Hlen Hfa. unfold bytes48_be_decode, bytes48_be_encode.
    rewrite <- Hlen. apply bytes_be_encode_decode; exact Hfa.
Qed.

(* ========================================================================= *)
(* 3. SEC 1 Uncompressed 97-Byte Point Codec (Strict Canonical < P384)       *)
(* ========================================================================= *)

Definition is_valid_scalar_Z (d : Z) : bool :=
  andb (Z.leb 1 d) (Z.ltb d N384).

Definition is_valid_scalar_bytes (sk : list Z) : bool :=
  andb (Nat.eqb (length sk) 48%nat) (is_valid_scalar_Z (bytes48_be_decode sk)).

Definition is_on_curve_aff_b (x y : Z) : bool :=
  andb (andb (Z.leb 0 x) (Z.ltb x P384))
    (andb (andb (Z.leb 0 y) (Z.ltb y P384))
          (Z.eqb (fsqr P384 y) (curve_rhs P384 B384 x))).

Lemma is_on_curve_aff_b_iff : forall x y,
  is_on_curve_aff_b x y = true <-> on_curve P384 B384 (AffPt x y).
Proof.
  intros x y. unfold is_on_curve_aff_b, on_curve.
  rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt, Z.eqb_eq.
  tauto.
Qed.

Definition p384_uncompressed_encode (P : aff_pt) : option (list Z) :=
  match P with
  | AffInf => None
  | AffPt x y =>
      if is_on_curve_aff_b x y then
        Some (p384_uncompressed_tag :: bytes48_be_encode x ++ bytes48_be_encode y)
      else None
  end.

Definition p384_uncompressed_decode (pk : list Z) : option aff_pt :=
  if negb (Nat.eqb (length pk) 97%nat) then None
  else
    match pk with
    | [] => None
    | tag :: rest =>
        if negb (Z.eqb tag p384_uncompressed_tag) then None
        else
          let xb := firstn 48 rest in
          let yb := skipn 48 rest in
          let x := bytes48_be_decode xb in
          let y := bytes48_be_decode yb in
          if andb (andb (Z.leb 0 x) (Z.ltb x P384))
                  (andb (Z.leb 0 y) (Z.ltb y P384)) then
            if Z.eqb (fsqr P384 y) (curve_rhs P384 B384 x) then
              Some (AffPt x y)
            else None
          else None
    end.

Lemma p384_lt_2_384 : P384 < 2 ^ 384.
Proof. unfold P384. apply Z.ltb_lt. vm_cast_no_check (eq_refl true). Qed.

Lemma Some_inj : forall {A : Type} (x y : A), Some x = Some y -> x = y.
Proof. intros A x y H. congruence. Qed.

Lemma length_cons_app : forall {A : Type} (x : A) (l1 l2 : list A),
  length (x :: l1 ++ l2) = S (length l1 + length l2).
Proof. intros A x l1 l2. simpl. f_equal. apply length_app. Qed.

Lemma p384_uncompressed_encode_props : forall P bs,
  p384_uncompressed_encode P = Some bs ->
  length bs = 97%nat /\ Forall (fun b => 0 <= b < 256) bs.
Proof.
  intros [| x y] bs H; unfold p384_uncompressed_encode in H; [discriminate |].
  destruct (is_on_curve_aff_b x y) eqn:Hoc; [| discriminate].
  apply Some_inj in H; subst bs.
  split.
  - rewrite length_cons_app, !bytes48_be_encode_len. reflexivity.
  - constructor; [unfold p384_uncompressed_tag; lia |].
    apply Forall_app; split; apply bytes48_be_encode_valid.
Qed.

Lemma p384_uncompressed_decode_on_curve : forall pk P,
  p384_uncompressed_decode pk = Some P ->
  on_curve P384 B384 P /\ P <> AffInf.
Proof.
  intros pk P H. unfold p384_uncompressed_decode in H.
  destruct (Nat.eqb (length pk) 97%nat); [| discriminate].
  destruct pk as [| tag rest]; [discriminate |].
  destruct (Z.eqb tag p384_uncompressed_tag); [| discriminate].
  cbv zeta in H.
  destruct (andb (andb (Z.leb 0 (bytes48_be_decode (firstn 48 rest)))
                       (Z.ltb (bytes48_be_decode (firstn 48 rest)) P384))
                 (andb (Z.leb 0 (bytes48_be_decode (skipn 48 rest)))
                       (Z.ltb (bytes48_be_decode (skipn 48 rest)) P384))) eqn:Hcan; [| discriminate].
  destruct (Z.eqb (fsqr P384 (bytes48_be_decode (skipn 48 rest)))
                  (curve_rhs P384 B384 (bytes48_be_decode (firstn 48 rest)))) eqn:Hcur; [| discriminate].
  apply Some_inj in H; subst P.
  rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt in Hcan.
  rewrite Z.eqb_eq in Hcur.
  split; [unfold on_curve; split; [lia | split; [lia | exact Hcur]] | discriminate].
Qed.

Lemma firstn_app_exact : forall {A : Type} (n : nat) (l1 l2 : list A),
  length l1 = n -> firstn n (l1 ++ l2) = l1.
Proof.
  intros A n l1 l2 H.
  rewrite firstn_app, H, Nat.sub_diag, firstn_O, app_nil_r, <- H, firstn_all.
  reflexivity.
Qed.

Lemma skipn_app_exact : forall {A : Type} (n : nat) (l1 l2 : list A),
  length l1 = n -> skipn n (l1 ++ l2) = l2.
Proof.
  intros A n l1 l2 H.
  rewrite skipn_app, H, Nat.sub_diag, skipn_O, <- H, skipn_all.
  reflexivity.
Qed.

Theorem p384_uncompressed_roundtrip : forall x y,
  on_curve P384 B384 (AffPt x y) ->
  exists bs,
    p384_uncompressed_encode (AffPt x y) = Some bs /\
    length bs = 97%nat /\
    p384_uncompressed_decode bs = Some (AffPt x y).
Proof.
  intros x y Hoc.
  assert (Hb : is_on_curve_aff_b x y = true) by (apply is_on_curve_aff_b_iff; exact Hoc).
  destruct Hoc as [Hx [Hy Hcur]].
  pose proof p384_lt_2_384 as Hp_lt.
  exists (p384_uncompressed_tag :: bytes48_be_encode x ++ bytes48_be_encode y).
  split; [unfold p384_uncompressed_encode; rewrite Hb; reflexivity |].
  assert (Hlen : length (p384_uncompressed_tag :: bytes48_be_encode x ++ bytes48_be_encode y) = 97%nat).
  { rewrite length_cons_app, !bytes48_be_encode_len. reflexivity. }
  split; [exact Hlen |].
  unfold p384_uncompressed_decode.
  rewrite Hlen. cbn [Nat.eqb negb].
  rewrite Z.eqb_refl. cbn [negb].
  rewrite firstn_app_exact by apply bytes48_be_encode_len.
  rewrite skipn_app_exact by apply bytes48_be_encode_len.
  rewrite (proj1 bytes48_be_roundtrip x ltac:(lia)).
  rewrite (proj1 bytes48_be_roundtrip y ltac:(lia)).
  assert (Hcan : andb (andb (Z.leb 0 x) (Z.ltb x P384))
                      (andb (Z.leb 0 y) (Z.ltb y P384)) = true).
  { rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt. lia. }
  rewrite Hcan, Hcur, Z.eqb_refl.
  reflexivity.
Qed.

Theorem p384_uncompressed_rejects_bad_tag : forall tag rest,
  tag <> p384_uncompressed_tag ->
  p384_uncompressed_decode (tag :: rest) = None.
Proof.
  intros tag rest Hne. unfold p384_uncompressed_decode.
  destruct (Nat.eqb (length (tag :: rest)) 97%nat); [| reflexivity].
  destruct (Z.eqb_spec tag p384_uncompressed_tag); [contradiction | reflexivity].
Qed.

Theorem p384_uncompressed_rejects_noncanonical : forall pk,
  length pk = 97%nat ->
  (P384 <= bytes48_be_decode (firstn 48 (skipn 1 pk)) \/
   P384 <= bytes48_be_decode (skipn 49 pk)) ->
  p384_uncompressed_decode pk = None.
Proof.
  intros pk Hlen Hnc.
  destruct pk as [| tag rest]; [simpl in Hlen; lia |].
  unfold p384_uncompressed_decode.
  rewrite Hlen. cbn [Nat.eqb negb].
  destruct (Z.eqb tag p384_uncompressed_tag); [| reflexivity].
  change (skipn 1 (tag :: rest)) with rest in Hnc.
  change (skipn 49 (tag :: rest)) with (skipn 48 rest) in Hnc.
  destruct Hnc as [Hx | Hy].
  - assert (Hf : Z.ltb (bytes48_be_decode (firstn 48 rest)) P384 = false)
      by (apply Z.ltb_ge; lia).
    rewrite Hf, andb_false_r, andb_false_l. reflexivity.
  - assert (Hf : Z.ltb (bytes48_be_decode (skipn 48 rest)) P384 = false)
      by (apply Z.ltb_ge; lia).
    rewrite Hf, !andb_false_r. reflexivity.
Qed.

Theorem p384_uncompressed_rejects_off_curve : forall pk x y,
  length pk = 97%nat ->
  bytes48_be_decode (firstn 48 (skipn 1 pk)) = x ->
  bytes48_be_decode (skipn 49 pk) = y ->
  ~ on_curve P384 B384 (AffPt x y) ->
  p384_uncompressed_decode pk = None.
Proof.
  intros pk x y Hlen Hx Hy Hnoc.
  destruct (p384_uncompressed_decode pk) as [P |] eqn:Hdec; [| reflexivity].
  exfalso.
  destruct (p384_uncompressed_decode_on_curve pk P Hdec) as [Hoc _].
  destruct pk as [| tag rest]; [simpl in Hlen; lia |].
  unfold p384_uncompressed_decode in Hdec.
  rewrite Hlen in Hdec. cbn [Nat.eqb negb] in Hdec.
  destruct (Z.eqb tag p384_uncompressed_tag); [| discriminate].
  change (skipn 1 (tag :: rest)) with rest in Hx.
  change (skipn 49 (tag :: rest)) with (skipn 48 rest) in Hy.
  rewrite Hx, Hy in Hdec.
  destruct (andb (andb (Z.leb 0 x) (Z.ltb x P384))
                 (andb (Z.leb 0 y) (Z.ltb y P384))); [| discriminate].
  destruct (Z.eqb (fsqr P384 y) (curve_rhs P384 B384 x)); [| discriminate].
  injection Hdec as <-. exact (Hnoc Hoc).
Qed.

(* ========================================================================= *)
(* 4. SP 800-56A P-384 ECDH Specification (CT, Affine, and Fast Jacobian)    *)
(* ========================================================================= *)

Definition p384_ecdh_pubkey_ct (sk : list Z) : option (list Z) :=
  if negb (is_valid_scalar_bytes sk) then None
  else
    let d := bytes48_be_decode sk in
    let Q_proj := ec_mult_ct P384 B384 d G_proj in
    p384_uncompressed_encode (proj_to_aff P384 Q_proj).

Definition p384_ecdh_pubkey_aff (sk : list Z) : option (list Z) :=
  if negb (is_valid_scalar_bytes sk) then None
  else
    let d := bytes48_be_decode sk in
    p384_uncompressed_encode (aff_mul P384 d G_aff).

Definition p384_ecdh_pubkey_fast (sk : list Z) : option (list Z) :=
  if negb (is_valid_scalar_bytes sk) then None
  else
    let d := bytes48_be_decode sk in
    let Q_proj := ec_mult P384 d G_proj in
    p384_uncompressed_encode (proj_to_aff P384 Q_proj).

Definition p384_ecdh_shared_secret_ct (sk peer_pk : list Z) : option (list Z) :=
  if negb (is_valid_scalar_bytes sk) then None
  else
    match p384_uncompressed_decode peer_pk with
    | None => None
    | Some peer_aff =>
        let d := bytes48_be_decode sk in
        let S_proj := ec_mult_ct P384 B384 d (ec_projectify peer_aff) in
        match proj_to_aff P384 S_proj with
        | AffInf => None
        | AffPt x _ => Some (bytes48_be_encode x)
        end
    end.

Definition p384_ecdh_shared_secret_aff (sk peer_pk : list Z) : option (list Z) :=
  if negb (is_valid_scalar_bytes sk) then None
  else
    match p384_uncompressed_decode peer_pk with
    | None => None
    | Some peer_aff =>
        let d := bytes48_be_decode sk in
        match aff_mul P384 d peer_aff with
        | AffInf => None
        | AffPt x _ => Some (bytes48_be_encode x)
        end
    end.

Definition p384_ecdh_shared_secret_fast (sk peer_pk : list Z) : option (list Z) :=
  if negb (is_valid_scalar_bytes sk) then None
  else
    match p384_uncompressed_decode peer_pk with
    | None => None
    | Some peer_aff =>
        let d := bytes48_be_decode sk in
        let S_proj := ec_mult P384 d (ec_projectify peer_aff) in
        match proj_to_aff P384 S_proj with
        | AffInf => None
        | AffPt x _ => Some (bytes48_be_encode x)
        end
    end.

(** Canonical ECDH API names match the constant-time RCB implementation. *)
Definition p384_ecdh_pubkey : list Z -> option (list Z) := p384_ecdh_pubkey_ct.
Definition p384_ecdh_shared_secret : list Z -> list Z -> option (list Z) :=
  p384_ecdh_shared_secret_ct.

(* ========================================================================= *)
(* 5. Universal Group-Order, CT Equivalence, and ECDH Commutativity Proofs   *)
(* ========================================================================= *)

Theorem p384_gen_mul_nonzero : forall d,
  1 <= d < N384 ->
  aff_mul P384 d G_aff <> AffInf.
Proof.
  intros d Hd Hinf.
  pose proof n384_pos as Hnpos.
  pose proof (fn_inv_correct d ltac:(lia)) as Hinv.
  assert (H1 : aff_mul P384 (FN_Inv d) (aff_mul P384 d G_aff) = AffInf).
  { rewrite Hinf. apply aff_mul_inf. }
  rewrite <- (aff_mul_mul P384 p384_prime p384_gt3 B384 p384_ns_feq
                (FN_Inv d) d G_aff G_on_curve) in H1.
  rewrite Z.mul_comm in H1.
  rewrite (aff_mul_mod_order P384 p384_prime p384_gt3 B384 p384_ns_feq
             N384 (d * FN_Inv d) G_aff G_on_curve ltac:(lia) G_order_n) in H1.
  rewrite Hinv in H1.
  change (aff_mul P384 1 G_aff) with G_aff in H1.
  unfold G_aff in H1. discriminate.
Qed.

Lemma is_valid_scalar_bytes_bounds : forall sk,
  is_valid_scalar_bytes sk = true ->
  length sk = 48%nat /\ 1 <= bytes48_be_decode sk < N384 /\ 0 <= bytes48_be_decode sk < 2 ^ 384.
Proof.
  intros sk Hv. unfold is_valid_scalar_bytes, is_valid_scalar_Z in Hv.
  rewrite !andb_true_iff, Nat.eqb_eq, Z.leb_le, Z.ltb_lt in Hv.
  pose proof n384_lt_2_384 as Hnlt.
  lia.
Qed.

Lemma p384_ecdh_pubkey_ct_eq_fast : forall sk,
  p384_ecdh_pubkey_ct sk = p384_ecdh_pubkey_fast sk.
Proof.
  intros sk. unfold p384_ecdh_pubkey_ct, p384_ecdh_pubkey_fast.
  destruct (is_valid_scalar_bytes sk) eqn:Hv; [| reflexivity].
  destruct (is_valid_scalar_bytes_bounds sk Hv) as [_ [_ Hd]].
  destruct (ec_mult_ct_sound P384 p384_prime p384_gt3 B384 p384_ns_feq p384_no2_feq
              (bytes48_be_decode sk) G_proj Hd G_proj_on_curve) as [_ Hct].
  destruct (ec_mult_sound P384 p384_prime p384_gt3 p384_odd B384 p384_ns_feq
              (bytes48_be_decode sk) G_proj Hd G_proj_on_curve) as [_ Hstd].
  cbv zeta. rewrite Hct, Hstd. reflexivity.
Qed.

Lemma p384_ecdh_shared_secret_ct_eq_fast : forall sk peer_pk,
  p384_ecdh_shared_secret_ct sk peer_pk = p384_ecdh_shared_secret_fast sk peer_pk.
Proof.
  intros sk peer_pk. unfold p384_ecdh_shared_secret_ct, p384_ecdh_shared_secret_fast.
  destruct (is_valid_scalar_bytes sk) eqn:Hv; [| reflexivity].
  destruct (is_valid_scalar_bytes_bounds sk Hv) as [_ [_ Hd]].
  destruct (p384_uncompressed_decode peer_pk) as [peer_aff |] eqn:Hdec; [| reflexivity].
  destruct (p384_uncompressed_decode_on_curve peer_pk peer_aff Hdec) as [Hoc _].
  destruct (ec_projectify_sound P384 p384_prime p384_gt3 B384 peer_aff Hoc) as [Hp_oc _].
  destruct (ec_mult_ct_sound P384 p384_prime p384_gt3 B384 p384_ns_feq p384_no2_feq
              (bytes48_be_decode sk) (ec_projectify peer_aff) Hd Hp_oc) as [_ Hct].
  destruct (ec_mult_sound P384 p384_prime p384_gt3 p384_odd B384 p384_ns_feq
              (bytes48_be_decode sk) (ec_projectify peer_aff) Hd Hp_oc) as [_ Hstd].
  cbv zeta. rewrite Hct, Hstd. reflexivity.
Qed.

Theorem p384_ecdh_ct_equiv : forall sk peer_pk,
  p384_ecdh_pubkey_ct sk = p384_ecdh_pubkey_aff sk /\
  p384_ecdh_shared_secret_ct sk peer_pk = p384_ecdh_shared_secret_aff sk peer_pk.
Proof.
  intros sk peer_pk. split.
  - unfold p384_ecdh_pubkey_ct, p384_ecdh_pubkey_aff.
    destruct (is_valid_scalar_bytes sk) eqn:Hv; [| reflexivity].
    destruct (is_valid_scalar_bytes_bounds sk Hv) as [_ [_ Hd]].
    destruct (ec_mult_ct_sound P384 p384_prime p384_gt3 B384 p384_ns_feq p384_no2_feq
                (bytes48_be_decode sk) G_proj Hd G_proj_on_curve) as [_ Hct].
    cbv zeta. rewrite Hct, G_proj_to_aff. reflexivity.
  - unfold p384_ecdh_shared_secret_ct, p384_ecdh_shared_secret_aff.
    destruct (is_valid_scalar_bytes sk) eqn:Hv; [| reflexivity].
    destruct (is_valid_scalar_bytes_bounds sk Hv) as [_ [_ Hd]].
    destruct (p384_uncompressed_decode peer_pk) as [peer_aff |] eqn:Hdec; [| reflexivity].
    destruct (p384_uncompressed_decode_on_curve peer_pk peer_aff Hdec) as [Hoc _].
    destruct (ec_projectify_sound P384 p384_prime p384_gt3 B384 peer_aff Hoc) as [Hp_oc Hp_aff].
    destruct (ec_mult_ct_sound P384 p384_prime p384_gt3 B384 p384_ns_feq p384_no2_feq
                (bytes48_be_decode sk) (ec_projectify peer_aff) Hd Hp_oc) as [_ Hct].
    cbv zeta. rewrite Hct, Hp_aff. reflexivity.
Qed.

Lemma p384_ecdh_pubkey_valid_some : forall sk,
  is_valid_scalar_bytes sk = true ->
  exists pk x y,
    aff_mul P384 (bytes48_be_decode sk) G_aff = AffPt x y /\
    on_curve P384 B384 (AffPt x y) /\
    p384_ecdh_pubkey sk = Some pk /\
    length pk = 97%nat /\
    p384_uncompressed_decode pk = Some (AffPt x y).
Proof.
  intros sk Hv.
  destruct (is_valid_scalar_bytes_bounds sk Hv) as [_ [Hd _]].
  pose proof (aff_mul_on_curve P384 p384_prime p384_gt3 B384
                (bytes48_be_decode sk) G_aff G_on_curve) as Hoc.
  pose proof (p384_gen_mul_nonzero (bytes48_be_decode sk) Hd) as Hnz.
  destruct (aff_mul P384 (bytes48_be_decode sk) G_aff) as [| x y] eqn:Emul; [contradiction |].
  destruct (p384_uncompressed_roundtrip x y Hoc) as [pk [Henc [Hlen Hdec]]].
  exists pk, x, y.
  split; [reflexivity |].
  split; [exact Hoc |].
  split; [| split; [exact Hlen | exact Hdec]].
  unfold p384_ecdh_pubkey.
  rewrite (proj1 (p384_ecdh_ct_equiv sk [])).
  unfold p384_ecdh_pubkey_aff. rewrite Hv. cbn [negb].
  rewrite Emul. exact Henc.
Qed.

Theorem p384_ecdh_commutativity : forall sk_c sk_s,
  is_valid_scalar_bytes sk_c = true ->
  is_valid_scalar_bytes sk_s = true ->
  exists pk_c pk_s ss,
    p384_ecdh_pubkey sk_c = Some pk_c /\
    p384_ecdh_pubkey sk_s = Some pk_s /\
    p384_ecdh_shared_secret sk_c pk_s = Some ss /\
    p384_ecdh_shared_secret sk_s pk_c = Some ss /\
    length pk_c = 97%nat /\
    length pk_s = 97%nat /\
    length ss = 48%nat.
Proof.
  intros sk_c sk_s Hc Hs.
  destruct (is_valid_scalar_bytes_bounds sk_c Hc) as [_ [Hdc _]].
  destruct (is_valid_scalar_bytes_bounds sk_s Hs) as [_ [Hds _]].
  destruct (p384_ecdh_pubkey_valid_some sk_c Hc) as [pk_c [xc [yc [Emc [_ [Hpkc [Hlenc Hdecc]]]]]]].
  destruct (p384_ecdh_pubkey_valid_some sk_s Hs) as [pk_s [xs [ys [Ems [_ [Hpks [Hlens Hdecs]]]]]]].
  set (dc := bytes48_be_decode sk_c) in *.
  set (ds := bytes48_be_decode sk_s) in *.
  pose proof n384_pos as Hnpos.
  assert (Hprod_mod_nz : (dc * ds) mod N384 <> 0).
  { intro H0.
    destruct (prime_mul_zero N384 dc ds n384_prime H0) as [Hz | Hz];
      rewrite Z.mod_small in Hz by lia; lia. }
  pose proof (Z.mod_pos_bound (dc * ds) N384 ltac:(lia)) as Hpm_rng.
  assert (Hprod_nz : aff_mul P384 (dc * ds) G_aff <> AffInf).
  { rewrite (aff_mul_mod_order P384 p384_prime p384_gt3 B384 p384_ns_feq
               N384 (dc * ds) G_aff G_on_curve ltac:(lia) G_order_n).
    apply p384_gen_mul_nonzero; lia. }
  destruct (aff_mul P384 (dc * ds) G_aff) as [| x_ss y_ss] eqn:Ess; [contradiction |].
  exists pk_c, pk_s, (bytes48_be_encode x_ss).
  split; [exact Hpkc |].
  split; [exact Hpks |].
  split; [| split; [| split; [exact Hlenc | split; [exact Hlens | apply bytes48_be_encode_len]]]].
  - unfold p384_ecdh_shared_secret.
    rewrite (proj2 (p384_ecdh_ct_equiv sk_c pk_s)).
    unfold p384_ecdh_shared_secret_aff.
    rewrite Hc. cbn [negb]. rewrite Hdecs.
    fold dc. rewrite <- Ems.
    rewrite <- (aff_mul_mul P384 p384_prime p384_gt3 B384 p384_ns_feq dc ds G_aff G_on_curve).
    rewrite Ess. reflexivity.
  - unfold p384_ecdh_shared_secret.
    rewrite (proj2 (p384_ecdh_ct_equiv sk_s pk_c)).
    unfold p384_ecdh_shared_secret_aff.
    rewrite Hs. cbn [negb]. rewrite Hdecc.
    fold ds. rewrite <- Emc.
    rewrite <- (aff_mul_mul P384 p384_prime p384_gt3 B384 p384_ns_feq ds dc G_aff G_on_curve).
    rewrite Z.mul_comm, Ess. reflexivity.
Qed.

(* ========================================================================= *)
(* 6. Concrete NIST ACVP P-384 CDH KAT (ECDSA-KeyGen-FIPS186-5 tc13 x tc14)  *)
(* ========================================================================= *)

Definition kat_client_ec_sk : list Z :=
  [ 0x95; 0x8b; 0xae; 0xcc; 0xb7; 0xbb; 0x95; 0x3a; 0xa9; 0x2f; 0xce; 0x3a; 0x13; 0x6a; 0x7b; 0x8a;
    0x68; 0x00; 0x1c; 0x4e; 0xd0; 0x0c; 0xf7; 0xda; 0x6f; 0xcf; 0x83; 0xc0; 0xf5; 0x52; 0x63; 0x6d;
    0x00; 0x63; 0xe7; 0xc8; 0xa5; 0x11; 0xcc; 0x45; 0x53; 0x4f; 0x1a; 0x7f; 0x0f; 0x7d; 0xd9; 0x59 ].

Definition kat_client_ec_pk : list Z :=
  [ 0x04; 0x19; 0xf3; 0x24; 0xcf; 0x1c; 0xbc; 0x7d; 0x17; 0xc1; 0x28; 0x4f; 0x1d; 0x88; 0x7e; 0xec;
    0xaf; 0xb1; 0xe1; 0x1f; 0x4c; 0x97; 0x09; 0x56; 0x6b; 0x30; 0x94; 0xfe; 0x31; 0x52; 0xf6; 0x3f;
    0xdb; 0xc9; 0x37; 0x01; 0x8f; 0x93; 0x91; 0x8b; 0x80; 0xa8; 0x4d; 0x4a; 0x9f; 0xfb; 0x8e; 0x13;
    0x2c; 0x75; 0xa6; 0x6d; 0x98; 0x3f; 0x39; 0xcc; 0xa1; 0xdd; 0xde; 0xbb; 0x88; 0x19; 0x69; 0xad;
    0xea; 0xbe; 0x03; 0xb8; 0xc8; 0x4b; 0x16; 0xe9; 0xe8; 0xb1; 0xde; 0x4b; 0x79; 0xba; 0x3c; 0x41;
    0x70; 0x11; 0x45; 0x76; 0x2e; 0xb9; 0x0c; 0xc5; 0x9c; 0x5f; 0x61; 0xf5; 0x68; 0xd0; 0x60; 0x1c;
    0x08 ].

Definition kat_server_ec_sk : list Z :=
  [ 0x0a; 0x77; 0xba; 0xc0; 0x23; 0x15; 0x65; 0xa2; 0xca; 0x93; 0x62; 0xa9; 0xe0; 0xda; 0xb6; 0xa2;
    0xf0; 0xfa; 0xa8; 0xc2; 0x87; 0x38; 0x01; 0xde; 0x57; 0x9f; 0x5d; 0x3d; 0xcf; 0x43; 0x26; 0xbb;
    0x52; 0xe9; 0x50; 0x01; 0xc4; 0x72; 0x7a; 0xc0; 0x7c; 0xb0; 0x38; 0x16; 0xfb; 0x4a; 0xe3; 0xb8 ].

Definition kat_server_ec_pk : list Z :=
  [ 0x04; 0xd4; 0x5e; 0xd1; 0xa3; 0x9a; 0x25; 0x7b; 0x54; 0x13; 0x75; 0x36; 0xf2; 0x5a; 0x20; 0xec;
    0x87; 0xfc; 0x25; 0x72; 0xb8; 0x7f; 0x47; 0x72; 0x92; 0x18; 0x69; 0x56; 0x63; 0x4b; 0x5d; 0xad;
    0x2d; 0xfa; 0x41; 0x31; 0xd2; 0x96; 0x4b; 0x66; 0x72; 0x89; 0xd6; 0xe8; 0x68; 0x1e; 0x16; 0x93;
    0xd1; 0x4f; 0x60; 0x60; 0xf0; 0x54; 0x37; 0x1c; 0x3a; 0x19; 0x12; 0xd7; 0x2c; 0xe4; 0x7e; 0x1d;
    0x1e; 0xe4; 0x1b; 0x1a; 0x34; 0x4f; 0xa2; 0x88; 0x8e; 0x34; 0x9a; 0xf8; 0xc0; 0xe2; 0xcd; 0xe6;
    0xba; 0xf8; 0x63; 0x8b; 0xb5; 0x4e; 0xe7; 0x78; 0x1e; 0xe8; 0x2f; 0xf6; 0x06; 0xe5; 0xaf; 0x95;
    0x37 ].

Definition kat_ss_ecdh : list Z :=
  [ 0xda; 0x91; 0xfc; 0x9e; 0x1e; 0xa9; 0x70; 0xfe; 0xa9; 0xe7; 0xc2; 0x0e; 0xb4; 0xa8; 0xd9; 0xf8;
    0x46; 0xd4; 0xe7; 0xe4; 0xeb; 0xc3; 0x3a; 0xc1; 0x57; 0xf1; 0x9e; 0xae; 0x43; 0xd3; 0x9c; 0xd0;
    0x2d; 0xba; 0x1f; 0xc9; 0x05; 0x49; 0xc3; 0xd4; 0xb9; 0x92; 0xd7; 0x60; 0x01; 0x27; 0x76; 0x74 ].

Theorem p384_ecdh_acvp_kat :
  p384_ecdh_pubkey kat_client_ec_sk = Some kat_client_ec_pk /\
  p384_ecdh_pubkey kat_server_ec_sk = Some kat_server_ec_pk /\
  p384_ecdh_shared_secret kat_client_ec_sk kat_server_ec_pk = Some kat_ss_ecdh /\
  p384_ecdh_shared_secret kat_server_ec_sk kat_client_ec_pk = Some kat_ss_ecdh.
Proof.
  assert (Hpkc : p384_ecdh_pubkey kat_client_ec_sk = Some kat_client_ec_pk).
  { unfold p384_ecdh_pubkey. rewrite p384_ecdh_pubkey_ct_eq_fast.
    vm_cast_no_check (eq_refl (Some kat_client_ec_pk)). }
  assert (Hpks : p384_ecdh_pubkey kat_server_ec_sk = Some kat_server_ec_pk).
  { unfold p384_ecdh_pubkey. rewrite p384_ecdh_pubkey_ct_eq_fast.
    vm_cast_no_check (eq_refl (Some kat_server_ec_pk)). }
  assert (Hssc : p384_ecdh_shared_secret kat_client_ec_sk kat_server_ec_pk = Some kat_ss_ecdh).
  { unfold p384_ecdh_shared_secret. rewrite p384_ecdh_shared_secret_ct_eq_fast.
    vm_cast_no_check (eq_refl (Some kat_ss_ecdh)). }
  assert (Hvc : is_valid_scalar_bytes kat_client_ec_sk = true) by (vm_cast_no_check (eq_refl true)).
  assert (Hvs : is_valid_scalar_bytes kat_server_ec_sk = true) by (vm_cast_no_check (eq_refl true)).
  destruct (p384_ecdh_commutativity kat_client_ec_sk kat_server_ec_sk Hvc Hvs)
    as [pk_c [pk_s [ss [E1 [E2 [E3 [E4 _]]]]]]].
  rewrite Hpkc in E1. apply Some_inj in E1. subst pk_c.
  rewrite Hpks in E2. apply Some_inj in E2. subst pk_s.
  rewrite Hssc in E3. apply Some_inj in E3. subst ss.
  split; [exact Hpkc | split; [exact Hpks | split; [exact Hssc | exact E4]]].
Qed.
