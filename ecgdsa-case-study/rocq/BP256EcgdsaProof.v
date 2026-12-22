(** * BSI TR-03111 v2.10 ECGDSA over RFC 5639 brainpoolP256r1:
 *   Soundness, Constant-Time Equivalence, Point & Signature Codecs, and KAT1-3
 *
 * Track B (Rocq 9.2, zero axioms, zero Admitted, zero classical logic).
 *
 * Proves:
 *   - Generator curve membership G_on_curve and prime order G_order_n: [BP256_N]G = O
 *   - Non-infinity of every non-trivial multiple [m]G (0 < m < BP256_N)
 *   - Universal BSI TR-03111 / SEC 1 compressed point round-trip (decompress_correct)
 *   - Universal 65-byte uncompressed point round-trip (uncompressed_roundtrip_correct)
 *   - Universal 64-byte plain R || S signature round-trip (plain_sig_roundtrip_correct)
 *   - Universal CT equivalence ecgdsa_public_key_ct_equiv and ecgdsa_sign_ct_equiv
 *   - Universal BSI TR-03111 ECGDSA sign-verify soundness:
 *       ecgdsa_sign_verify_sound and ecgdsa_sign_ct_verify_sound
 *   - Concrete manifest KAT1, KAT2, KAT3 keygen, sign, and verify theorems
 *)

From Stdlib Require Import ZArith Znumtheory Bool List Lia.
From BP256Verified Require Import BP256Field BP256Prime EcGroupLaw EcJacobian.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. brainpoolP256r1 Curve Instantiation and Generator Order *)

Lemma bp256_p_gt3 : BP256_P > 3.
Proof. unfold BP256_P. lia. Qed.

Lemma bp256_p_odd : BP256_P mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.

Lemma bp256_p_lt_R256 : BP256_P < R256.
Proof. unfold BP256_P, R256. lia. Qed.

Lemma bp256_n_lt_R256 : BP256_N < R256.
Proof. unfold BP256_N, R256. lia. Qed.

Lemma bp256_ns_feq : ~ feq BP256_P (4 * BP256_A * BP256_A * BP256_A + 27 * BP256_B * BP256_B) 0.
Proof.
  intros [H]. rewrite Z.mod_0_l in H by (unfold BP256_P; lia).
  exact (bp256_non_singular H).
Qed.

Lemma bp256_no2_feq : forall x, ~ feq BP256_P (x * x * x + BP256_A * x + BP256_B) 0.
Proof.
  intros x [H]. rewrite Z.mod_0_l in H by (unfold BP256_P; lia).
  exact (bp256_no_2_torsion x H).
Qed.

Lemma bp256_n_lt_2_256 : BP256_N < 2 ^ 256.
Proof. unfold BP256_N. apply Z.ltb_lt. vm_compute. reflexivity. Qed.

Lemma bp256_n_pos : 0 < BP256_N.
Proof. unfold BP256_N. lia. Qed.

Definition G_aff  : aff_pt  := AffPt BP256_GX BP256_GY.
Definition G_proj : proj_pt := mkProj BP256_GX BP256_GY 1.

Theorem G_on_curve : on_curve BP256_P BP256_A BP256_B G_aff.
Proof.
  unfold G_aff, on_curve, curve_rhs. exact G_on_curve_bounds_eq.
Qed.

Theorem G_proj_on_curve : proj_on_curve BP256_P BP256_A BP256_B G_proj.
Proof.
  change G_proj with (ec_projectify G_aff).
  apply (ec_projectify_sound BP256_P bp256_p_prime bp256_p_gt3 BP256_A BP256_B G_aff G_on_curve).
Qed.

Lemma G_proj_to_aff : proj_to_aff BP256_P G_proj = G_aff.
Proof.
  change G_proj with (ec_projectify G_aff).
  apply (ec_projectify_sound BP256_P bp256_p_prime bp256_p_gt3 BP256_A BP256_B G_aff G_on_curve).
Qed.

Theorem G_order_n : aff_mul BP256_P BP256_A BP256_N G_aff = AffInf.
Proof.
  destruct (ec_mult_naf_sound BP256_P bp256_p_prime bp256_p_gt3 bp256_p_odd BP256_A BP256_B bp256_ns_feq
              BP256_N G_proj (conj (Z.lt_le_incl _ _ bp256_n_pos) bp256_n_lt_2_256) G_proj_on_curve)
    as [_ Haff].
  rewrite G_proj_to_aff in Haff.
  rewrite <- Haff.
  unfold proj_to_aff, ec_affinify.
  assert (Hz0 : pz (ec_mult_naf BP256_P BP256_A BP256_N G_proj) = 0) by (vm_cast_no_check (eq_refl 0)).
  rewrite Hz0. reflexivity.
Qed.

Lemma G_mul_nonzero_not_inf : forall m,
  0 < m < BP256_N ->
  aff_mul BP256_P BP256_A m G_aff <> AffInf.
Proof.
  intros m Hm Hinf.
  pose proof (fn_inv_correct m Hm) as Hinv.
  assert (H1 : aff_mul BP256_P BP256_A 1 G_aff = AffInf).
  { rewrite <- Hinv.
    rewrite <- (aff_mul_mod_order BP256_P bp256_p_prime bp256_p_gt3 BP256_A BP256_B bp256_ns_feq
                  BP256_N (m * FN_Inv m) G_aff G_on_curve ltac:(pose proof bp256_n_pos; lia) G_order_n).
    rewrite Z.mul_comm.
    rewrite (aff_mul_mul BP256_P bp256_p_prime bp256_p_gt3 BP256_A BP256_B bp256_ns_feq
               (FN_Inv m) m G_aff G_on_curve).
    rewrite Hinf, aff_mul_inf. reflexivity. }
  rewrite aff_mul_1 in H1. unfold G_aff in H1. discriminate.
Qed.

Lemma fn_inv_nz_bounds : forall d,
  0 < d < BP256_N -> 0 < FN_Inv d < BP256_N.
Proof.
  intros d Hd.
  pose proof bp256_n_pos as Hnpos.
  pose proof (fn_inv_correct d Hd) as Hinv.
  assert (Hb : 0 <= FN_Inv d < BP256_N).
  { rewrite fn_inv_eq_finv. apply finv_bounds; unfold BP256_N; lia. }
  assert (Hnz : FN_Inv d <> 0).
  { intro H0. rewrite H0, Z.mul_0_r, Z.mod_0_l in Hinv by lia. lia. }
  lia.
Qed.

(** ** 2. BSI TR-03111 Sections 3.2.1-3.2.2 Point Codecs and Section 5.2.1.2 Plain Signature Codec *)

Definition ec_compress (P : aff_pt) : option (Z * Z) :=
  match P with
  | AffInf => None
  | AffPt x y => Some (2 + (y mod 2), x)
  end.

Definition ec_decompress (tag x_raw : Z) : option aff_pt :=
  if andb (orb (Z.eqb tag 2) (Z.eqb tag 3))
          (andb (Z.leb 0 x_raw) (Z.ltb x_raw BP256_P)) then
    let t0 := curve_rhs BP256_P BP256_A BP256_B x_raw in
    let t1 := FP_ModSqrt t0 in
    if Z.eqb (FP_Sqr t1) t0 then
      let y := if Z.eqb (t1 mod 2) (tag mod 2) then t1 else fneg BP256_P t1 in
      Some (AffPt x_raw y)
    else None
  else None.

Theorem decompress_correct : forall x y,
  on_curve BP256_P BP256_A BP256_B (AffPt x y) ->
  ec_decompress (2 + (y mod 2)) x = Some (AffPt x y).
Proof.
  intros x y [Hx [Hy Hcur]].
  unfold ec_decompress.
  pose proof (Z.mod_pos_bound y 2 ltac:(lia)) as Hy2.
  assert (Htag : orb (Z.eqb (2 + y mod 2) 2) (Z.eqb (2 + y mod 2) 3) = true).
  { assert (Hc : y mod 2 = 0 \/ y mod 2 = 1) by lia. destruct Hc as [H0 | H0]; rewrite H0; reflexivity. }
  assert (Hxchk : andb (Z.leb 0 x) (Z.ltb x BP256_P) = true).
  { rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. exact Hx. }
  rewrite Htag, Hxchk. cbn [andb].
  assert (Hcur' : curve_rhs BP256_P BP256_A BP256_B x = FP_Sqr y) by (symmetry; exact Hcur).
  assert (Ht1_sq : FP_Sqr (FP_ModSqrt (FP_Sqr y)) = FP_Sqr y) by (apply mp_mod_sqrt_correct; exact Hy).
  assert (Ht1_b : 0 <= FP_ModSqrt (FP_Sqr y) < BP256_P) by apply fp_mod_sqrt_bounds.
  assert (Htag_mod : (2 + y mod 2) mod 2 = y mod 2).
  { assert (Hc : y mod 2 = 0 \/ y mod 2 = 1) by lia. destruct Hc as [H0 | H0]; rewrite H0; reflexivity. }
  cbv zeta. rewrite Hcur', Ht1_sq, Z.eqb_refl, Htag_mod.
  generalize (FP_ModSqrt (FP_Sqr y)) Ht1_sq Ht1_b. clear - Hx Hy Hcur' Hy2.
  intros t1 Ht1_sq Ht1_b.
  assert (Hsq_feq : feq BP256_P (t1 * t1) (y * y)) by (constructor; exact Ht1_sq).
  assert (Hy_nz : y <> 0).
  { intro Hy0. subst y. apply (bp256_no2_feq x).
    rewrite <- (feq_curve_rhs BP256_P bp256_p_prime bp256_p_gt3 BP256_A BP256_B x), Hcur'.
    constructor. reflexivity. }
  assert (Hneg_y : fneg BP256_P y = BP256_P - y).
  { unfold fneg. rewrite (Z.mod_small y BP256_P Hy). destruct (Z.eqb_spec y 0); [lia | reflexivity]. }
  assert (Hneg_parity : (BP256_P - y) mod 2 <> y mod 2).
  { intro Heq. assert (H1 : (BP256_P - y) mod 2 = (1 - y mod 2) mod 2)
      by (rewrite Zminus_mod, bp256_p_odd; reflexivity).
    rewrite H1 in Heq. assert (Hc : y mod 2 = 0 \/ y mod 2 = 1) by lia.
    destruct Hc as [H0 | H0]; rewrite H0 in Heq; discriminate. }
  destruct (feq_sq_eq BP256_P bp256_p_prime bp256_p_gt3 t1 y Hsq_feq) as [Heq | Hopp].
  - assert (E : t1 = y) by (apply (feq_canon BP256_P); assumption).
    rewrite E, Z.eqb_refl. reflexivity.
  - assert (E : t1 = fneg BP256_P y).
    { apply (feq_canon BP256_P);
        [exact Ht1_b | apply (fneg_bounds BP256_P bp256_p_gt3) | rewrite (feq_fneg BP256_P bp256_p_gt3); exact Hopp]. }
    rewrite E, Hneg_y.
    destruct (Z.eqb_spec ((BP256_P - y) mod 2) (y mod 2)) as [Habs | _]; [exfalso; exact (Hneg_parity Habs) |].
    rewrite <- Hneg_y, (fneg_involutive BP256_P bp256_p_prime bp256_p_gt3 y Hy). reflexivity.
Qed.

(** 65-byte uncompressed point encoding: 0x04 || I2OS(X) || I2OS(Y) *)
Definition ec_encode_uncompressed (P : aff_pt) : option (list Z) :=
  match P with
  | AffInf => None
  | AffPt x y => Some (4 :: I2OS x ++ I2OS y)
  end.

Definition ec_decode_uncompressed (bs : list Z) : option aff_pt :=
  match bs with
  | tag :: rest =>
      if andb (Z.eqb tag 4) (Nat.eqb (length rest) 64%nat) then
        let x := OS2I (firstn 32 rest) in
        let y := OS2I (skipn 32 rest) in
        if andb (andb (Z.leb 0 x) (Z.ltb x BP256_P))
                (andb (Z.leb 0 y) (Z.ltb y BP256_P)) then
          if Z.eqb (fsqr BP256_P y) (curve_rhs BP256_P BP256_A BP256_B x) then
            Some (AffPt x y)
          else None
        else None
      else None
  | [] => None
  end.

Lemma firstn_app_exact : forall (A : Type) (l1 l2 : list A),
  firstn (length l1) (l1 ++ l2) = l1.
Proof.
  intros A l1 l2. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.

Lemma skipn_app_exact : forall (A : Type) (l1 l2 : list A),
  skipn (length l1) (l1 ++ l2) = l2.
Proof.
  intros A l1 l2. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

Theorem uncompressed_roundtrip_correct : forall x y,
  on_curve BP256_P BP256_A BP256_B (AffPt x y) ->
  let bs := 4 :: I2OS x ++ I2OS y in
  ec_encode_uncompressed (AffPt x y) = Some bs /\
  length bs = 65%nat /\
  valid_bytes bs /\
  ec_decode_uncompressed bs = Some (AffPt x y).
Proof.
  intros x y [Hx [Hy Hcur]].
  pose proof bp256_p_lt_R256 as Hpr.
  destruct (os2i_i2os_roundtrip x ltac:(lia)) as [Hlenx [Hvalx Hosx]].
  destruct (os2i_i2os_roundtrip y ltac:(lia)) as [Hleny [Hvaly Hosy]].
  cbv zeta.
  split; [reflexivity |].
  split; [cbn [length]; rewrite length_app, Hlenx, Hleny; reflexivity |].
  split.
  - unfold valid_bytes. constructor; [lia | apply Forall_app; split; assumption].
  - unfold ec_decode_uncompressed.
    rewrite length_app, Hlenx, Hleny. cbn [Z.eqb Pos.eqb Nat.eqb Nat.add andb]. cbv zeta.
    replace 32%nat with (length (I2OS x)) by exact Hlenx.
    rewrite firstn_app_exact, skipn_app_exact.
    rewrite Hosx, Hosy.
    assert (Hchk : andb (andb (Z.leb 0 x) (Z.ltb x BP256_P))
                        (andb (Z.leb 0 y) (Z.ltb y BP256_P)) = true).
    { rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt. lia. }
    rewrite Hchk, Hcur, Z.eqb_refl. reflexivity.
Qed.

(** 64-byte plain signature encoding (BSI TR-03111 Section 5.2.1.2): I2OS(r) || I2OS(s) *)
Definition ecgdsa_sig_to_plain (r s : Z) : list Z :=
  I2OS r ++ I2OS s.

Definition ecgdsa_sig_from_plain (bs : list Z) : option (Z * Z) :=
  if Nat.eqb (length bs) 64%nat then
    let r := OS2I (firstn 32 bs) in
    let s := OS2I (skipn 32 bs) in
    if andb (andb (Z.ltb 0 r) (Z.ltb r BP256_N))
            (andb (Z.ltb 0 s) (Z.ltb s BP256_N)) then
      Some (r, s)
    else None
  else None.

Theorem plain_sig_roundtrip_correct : forall r s,
  0 < r < BP256_N -> 0 < s < BP256_N ->
  let bs := ecgdsa_sig_to_plain r s in
  length bs = 64%nat /\
  valid_bytes bs /\
  ecgdsa_sig_from_plain bs = Some (r, s).
Proof.
  intros r s Hr Hs.
  pose proof bp256_n_lt_R256 as Hnr.
  destruct (os2i_i2os_roundtrip r ltac:(lia)) as [Hlenr [Hvalr Hosr]].
  destruct (os2i_i2os_roundtrip s ltac:(lia)) as [Hlens [Hvals Hoss]].
  cbv zeta. unfold ecgdsa_sig_to_plain.
  split; [rewrite length_app, Hlenr, Hlens; reflexivity |].
  split; [unfold valid_bytes; apply Forall_app; split; assumption |].
  unfold ecgdsa_sig_from_plain.
  rewrite length_app, Hlenr, Hlens. cbn [Nat.eqb Nat.add]. cbv zeta.
  replace 32%nat with (length (I2OS r)) by exact Hlenr.
  rewrite firstn_app_exact, skipn_app_exact.
  rewrite Hosr, Hoss.
  assert (Hchk : andb (andb (Z.ltb 0 r) (Z.ltb r BP256_N))
                      (andb (Z.ltb 0 s) (Z.ltb s BP256_N)) = true).
  { rewrite !Bool.andb_true_iff, !Z.ltb_lt. lia. }
  rewrite Hchk. reflexivity.
Qed.

(** ** 3. BSI TR-03111 v2.10 ECGDSA Specification (Standard & Constant-Time) *)

Definition private_to_public (d : Z) : proj_pt :=
  ec_mult_naf BP256_P BP256_A (FN_Inv d) G_proj.

Definition private_to_public_ct (d : Z) : proj_pt :=
  ec_mult_ct BP256_P BP256_A BP256_B (FN_Inv d) G_proj.

Definition ecgdsa_public_key (d : Z) : option proj_pt :=
  if andb (Z.ltb 0 d) (Z.ltb d BP256_N) then Some (private_to_public d)
  else None.

Definition ecgdsa_public_key_ct (d : Z) : option proj_pt :=
  if andb (Z.ltb 0 d) (Z.ltb d BP256_N) then Some (private_to_public_ct d)
  else None.

Definition ecgdsa_sign (h d k : Z) : option (Z * Z) :=
  if negb (andb (andb (Z.ltb 0 d) (Z.ltb d BP256_N))
                (andb (Z.ltb 0 k) (Z.ltb k BP256_N))) then None
  else
    let Q := ec_mult_naf BP256_P BP256_A k G_proj in
    match proj_to_aff BP256_P Q with
    | AffInf => None
    | AffPt qx _ =>
        let r := qx mod BP256_N in
        if Z.eqb r 0 then None
        else
          let e := h mod BP256_N in
          let s := FN_Mul (FN_Sub (FN_Mul k r) e) d in
          if Z.eqb s 0 then None
          else Some (r, s)
    end.

Definition ecgdsa_sign_ct (h d k : Z) : option (Z * Z) :=
  if negb (andb (andb (Z.ltb 0 d) (Z.ltb d BP256_N))
                (andb (Z.ltb 0 k) (Z.ltb k BP256_N))) then None
  else
    let Q := ec_mult_ct BP256_P BP256_A BP256_B k G_proj in
    match proj_to_aff BP256_P Q with
    | AffInf => None
    | AffPt qx _ =>
        let r := qx mod BP256_N in
        if Z.eqb r 0 then None
        else
          let e := h mod BP256_N in
          let s := FN_Mul (FN_Sub (FN_Mul k r) e) d in
          if Z.eqb s 0 then None
          else Some (r, s)
    end.

Definition ecgdsa_verify (h r s : Z) (PA : proj_pt) : bool :=
  if andb (andb (Z.ltb 0 r) (Z.ltb r BP256_N))
          (andb (Z.ltb 0 s) (Z.ltb s BP256_N)) then
    if Z.eqb (pz PA) 0 then false
    else
      let e := h mod BP256_N in
      let r_inv := FN_Inv r in
      let u1 := FN_Mul r_inv e in
      let u2 := FN_Mul r_inv s in
      let Q := ec_twin_mult BP256_P BP256_A u1 G_proj u2 PA in
      match proj_to_aff BP256_P Q with
      | AffInf => false
      | AffPt x1 _ => Z.eqb (x1 mod BP256_N) r
      end
  else false.

(** ** 4. Constant-Time Equivalence and Universal ECGDSA Sign-Verify Soundness *)

Lemma private_to_public_sound : forall d,
  0 < d < BP256_N ->
  proj_on_curve BP256_P BP256_A BP256_B (private_to_public d) /\
  proj_to_aff BP256_P (private_to_public d) = aff_mul BP256_P BP256_A (FN_Inv d) G_aff.
Proof.
  intros d Hd. unfold private_to_public.
  pose proof bp256_n_lt_2_256 as Hnlt.
  generalize (FN_Inv d) (fn_inv_nz_bounds d Hd).
  intros d_inv Hdinv_b.
  destruct (ec_mult_naf_sound BP256_P bp256_p_prime bp256_p_gt3 bp256_p_odd BP256_A BP256_B bp256_ns_feq
              d_inv G_proj ltac:(lia) G_proj_on_curve) as [Hoc Haff].
  rewrite G_proj_to_aff in Haff. split; assumption.
Qed.

Lemma private_to_public_ct_sound : forall d,
  0 < d < BP256_N ->
  proj_on_curve BP256_P BP256_A BP256_B (private_to_public_ct d) /\
  proj_to_aff BP256_P (private_to_public_ct d) = aff_mul BP256_P BP256_A (FN_Inv d) G_aff.
Proof.
  intros d Hd. unfold private_to_public_ct.
  pose proof bp256_n_lt_2_256 as Hnlt.
  generalize (FN_Inv d) (fn_inv_nz_bounds d Hd).
  intros d_inv Hdinv_b.
  destruct (ec_mult_ct_sound BP256_P bp256_p_prime bp256_p_gt3 BP256_A BP256_B bp256_ns_feq bp256_no2_feq
              d_inv G_proj ltac:(lia) G_proj_on_curve) as [Hoc Haff].
  rewrite G_proj_to_aff in Haff. split; assumption.
Qed.

Theorem ecgdsa_public_key_ct_equiv : forall d,
  0 < d < BP256_N ->
  proj_to_aff BP256_P (private_to_public_ct d) = proj_to_aff BP256_P (private_to_public d).
Proof.
  intros d Hd.
  destruct (private_to_public_ct_sound d Hd) as [_ Hct].
  destruct (private_to_public_sound d Hd) as [_ Hstd].
  congruence.
Qed.

Theorem ecgdsa_sign_ct_equiv : forall h d k,
  ecgdsa_sign_ct h d k = ecgdsa_sign h d k.
Proof.
  intros h d k. unfold ecgdsa_sign_ct, ecgdsa_sign.
  destruct (andb (andb (Z.ltb 0 d) (Z.ltb d BP256_N))
                 (andb (Z.ltb 0 k) (Z.ltb k BP256_N))) eqn:Hchk; [| reflexivity].
  cbn [negb].
  rewrite !Bool.andb_true_iff, !Z.ltb_lt in Hchk.
  pose proof bp256_n_lt_2_256 as Hnlt.
  destruct (ec_mult_ct_sound BP256_P bp256_p_prime bp256_p_gt3 BP256_A BP256_B bp256_ns_feq bp256_no2_feq
              k G_proj ltac:(lia) G_proj_on_curve) as [_ Hct].
  destruct (ec_mult_naf_sound BP256_P bp256_p_prime bp256_p_gt3 bp256_p_odd BP256_A BP256_B bp256_ns_feq
              k G_proj ltac:(lia) G_proj_on_curve) as [_ Hstd].
  cbv zeta. rewrite Hct, <- Hstd. reflexivity.
Qed.

Lemma ecgdsa_verify_proj_compat : forall h r s PA1 PA2,
  proj_on_curve BP256_P BP256_A BP256_B PA1 ->
  proj_on_curve BP256_P BP256_A BP256_B PA2 ->
  proj_to_aff BP256_P PA1 = proj_to_aff BP256_P PA2 ->
  ecgdsa_verify h r s PA1 = ecgdsa_verify h r s PA2.
Proof.
  intros h r s PA1 PA2 HPA1 HPA2 Heq.
  unfold ecgdsa_verify.
  destruct (andb (andb (Z.ltb 0 r) (Z.ltb r BP256_N))
                 (andb (Z.ltb 0 s) (Z.ltb s BP256_N))); [| reflexivity].
  destruct (Z.eqb_spec (pz PA1) 0) as [Hz1 | Hz1];
  destruct (Z.eqb_spec (pz PA2) 0) as [Hz2 | Hz2].
  - reflexivity.
  - exfalso. unfold proj_to_aff, ec_affinify in Heq.
    rewrite Hz1 in Heq. destruct (Z.eqb_spec (pz PA2) 0); [lia | discriminate].
  - exfalso. unfold proj_to_aff, ec_affinify in Heq.
    rewrite Hz2 in Heq. destruct (Z.eqb_spec (pz PA1) 0); [lia | discriminate].
  - pose proof bp256_n_pos as Hnpos. pose proof bp256_n_lt_2_256 as Hnlt.
    cbv zeta. generalize (FN_Inv r). intro r_inv.
    assert (Hu1 : 0 <= FN_Mul r_inv (h mod BP256_N) < 2 ^ 256).
    { unfold FN_Mul, fmul. pose proof (Z.mod_pos_bound (r_inv * (h mod BP256_N)) BP256_N ltac:(lia)). lia. }
    assert (Hu2 : 0 <= FN_Mul r_inv s < 2 ^ 256).
    { unfold FN_Mul, fmul. pose proof (Z.mod_pos_bound (r_inv * s) BP256_N ltac:(lia)). lia. }
    destruct (ec_twin_mult_sound BP256_P bp256_p_prime bp256_p_gt3 bp256_p_odd BP256_A BP256_B bp256_ns_feq
                _ G_proj _ PA1 Hu1 Hu2 G_proj_on_curve HPA1) as [_ H1].
    destruct (ec_twin_mult_sound BP256_P bp256_p_prime bp256_p_gt3 bp256_p_odd BP256_A BP256_B bp256_ns_feq
                _ G_proj _ PA2 Hu1 Hu2 G_proj_on_curve HPA2) as [_ H2].
    rewrite H1, H2, Heq. reflexivity.
Qed.

Theorem ecgdsa_sign_verify_sound : forall h d k r s,
  1 <= d < BP256_N -> 1 <= k < BP256_N ->
  ecgdsa_sign h d k = Some (r, s) ->
  ecgdsa_verify h r s (private_to_public d) = true.
Proof.
  intros h d k r s Hd Hk Hsign.
  pose proof bp256_n_pos as Hnpos. pose proof bp256_n_lt_2_256 as Hnlt.
  unfold ecgdsa_sign in Hsign.
  assert (Hdk_chk : andb (andb (Z.ltb 0 d) (Z.ltb d BP256_N))
                         (andb (Z.ltb 0 k) (Z.ltb k BP256_N)) = true).
  { rewrite !Bool.andb_true_iff, !Z.ltb_lt. lia. }
  rewrite Hdk_chk in Hsign. cbn [negb] in Hsign. cbv zeta in Hsign.
  destruct (proj_to_aff BP256_P (ec_mult_naf BP256_P BP256_A k G_proj)) as [| qx qy] eqn:EQ; [discriminate |].
  remember (qx mod BP256_N) as r0 eqn:Er0.
  destruct (Z.eqb_spec r0 0) as [Hr0 | Hrnz]; [discriminate |].
  remember (h mod BP256_N) as e eqn:Ee.
  remember (FN_Mul (FN_Sub (FN_Mul k r0) e) d) as s0 eqn:Es0.
  destruct (Z.eqb_spec s0 0) as [Hs0 | Hsnz]; [discriminate |].
  injection Hsign as Er Es. subst r s.
  assert (Hr_bounds : 0 < r0 < BP256_N).
  { pose proof (Z.mod_pos_bound qx BP256_N ltac:(lia)) as Hb. rewrite <- Er0 in Hb. lia. }
  assert (Hs_bounds : 0 < s0 < BP256_N).
  { pose proof (Z.mod_pos_bound (FN_Sub (FN_Mul k r0) e * d) BP256_N ltac:(lia)) as Hb.
    change ((FN_Sub (FN_Mul k r0) e * d) mod BP256_N) with (FN_Mul (FN_Sub (FN_Mul k r0) e) d) in Hb.
    rewrite <- Es0 in Hb. lia. }
  destruct (private_to_public_sound d ltac:(lia)) as [HPA_oc HPA_aff].
  destruct (ec_mult_naf_sound BP256_P bp256_p_prime bp256_p_gt3 bp256_p_odd BP256_A BP256_B bp256_ns_feq
              k G_proj ltac:(lia) G_proj_on_curve) as [_ HQ_aff].
  unfold ecgdsa_verify.
  assert (Hchk : andb (andb (Z.ltb 0 r0) (Z.ltb r0 BP256_N))
                      (andb (Z.ltb 0 s0) (Z.ltb s0 BP256_N)) = true).
  { rewrite !Bool.andb_true_iff, !Z.ltb_lt. lia. }
  rewrite Hchk.
  assert (HPA_znz : pz (private_to_public d) <> 0).
  { intro Hz0.
    assert (Hinf : proj_to_aff BP256_P (private_to_public d) = AffInf)
      by (unfold proj_to_aff, ec_affinify; rewrite Hz0; reflexivity).
    rewrite HPA_aff in Hinf.
    exact (G_mul_nonzero_not_inf (FN_Inv d) (fn_inv_nz_bounds d ltac:(lia)) Hinf). }
  destruct (Z.eqb_spec (pz (private_to_public d)) 0); [lia |].
  cbv zeta. rewrite <- Ee.
  generalize (FN_Inv r0) (fn_inv_correct r0 Hr_bounds).
  intros r_inv Hrinv.
  remember (FN_Mul r_inv e) as u1 eqn:Eu1.
  remember (FN_Mul r_inv s0) as u2 eqn:Eu2.
  assert (Hu1_b : 0 <= u1 < 2 ^ 256)
    by (rewrite Eu1; unfold FN_Mul, fmul; pose proof (Z.mod_pos_bound (r_inv * e) BP256_N ltac:(lia)); lia).
  assert (Hu2_b : 0 <= u2 < 2 ^ 256)
    by (rewrite Eu2; unfold FN_Mul, fmul; pose proof (Z.mod_pos_bound (r_inv * s0) BP256_N ltac:(lia)); lia).
  destruct (ec_twin_mult_sound BP256_P bp256_p_prime bp256_p_gt3 bp256_p_odd BP256_A BP256_B bp256_ns_feq
              u1 G_proj u2 (private_to_public d) Hu1_b Hu2_b G_proj_on_curve HPA_oc) as [_ HQ1_aff].
  rewrite HQ1_aff, HPA_aff, G_proj_to_aff.
  generalize (FN_Inv d) (fn_inv_correct d ltac:(lia)).
  intros d_inv Hdinv.
  rewrite (aff_mul_hom BP256_P bp256_p_prime bp256_p_gt3 BP256_A BP256_B bp256_ns_feq
             u1 u2 d_inv G_aff G_on_curve).
  rewrite (aff_mul_mod_order BP256_P bp256_p_prime bp256_p_gt3 BP256_A BP256_B bp256_ns_feq
             BP256_N (u1 + u2 * d_inv) G_aff G_on_curve ltac:(lia) G_order_n).
  (* Modular scalar algebra in F_{BP256_N}: (u1 + u2 * d^-1) mod BP256_N = k *)
  assert (Hs_dinv : (s0 * d_inv) mod BP256_N = (k * r0 - e) mod BP256_N).
  { rewrite Es0. unfold FN_Mul, FN_Sub, fmul, fsub.
    rewrite Zmult_mod_idemp_l.
    rewrite <- Z.mul_assoc, Z.mul_mod by lia.
    rewrite Hdinv, Z.mul_1_r, !Z.mod_mod by lia.
    rewrite Zminus_mod_idemp_l. reflexivity. }
  assert (Hcomb : (u1 + u2 * d_inv) mod BP256_N = k).
  { rewrite Eu1, Eu2. unfold FN_Mul, fmul.
    rewrite Z.add_mod by lia.
    rewrite Z.mod_mod by lia.
    rewrite Zmult_mod_idemp_l.
    rewrite <- Z.add_mod by lia.
    replace (r_inv * e + r_inv * s0 * d_inv) with (r_inv * (e + s0 * d_inv)) by ring.
    rewrite Z.mul_mod by lia.
    rewrite (Z.add_mod e (s0 * d_inv)) by lia.
    rewrite Hs_dinv.
    rewrite <- Z.add_mod by lia.
    replace (e + (k * r0 - e)) with (k * r0) by ring.
    rewrite <- Z.mul_mod by lia.
    replace (r_inv * (k * r0)) with (k * (r0 * r_inv)) by ring.
    rewrite Z.mul_mod by lia.
    rewrite Hrinv.
    rewrite Z.mul_1_r, Z.mod_mod, Z.mod_small by lia. reflexivity. }
  rewrite Hcomb.
  rewrite G_proj_to_aff in HQ_aff.
  rewrite <- HQ_aff, EQ, <- Er0. apply Z.eqb_refl.
Qed.

Theorem ecgdsa_sign_ct_verify_sound : forall h d k r s,
  1 <= d < BP256_N -> 1 <= k < BP256_N ->
  ecgdsa_sign_ct h d k = Some (r, s) ->
  ecgdsa_verify h r s (private_to_public_ct d) = true.
Proof.
  intros h d k r s Hd Hk Hsign.
  rewrite ecgdsa_sign_ct_equiv in Hsign.
  destruct (private_to_public_ct_sound d ltac:(lia)) as [HPA_ct_oc _].
  destruct (private_to_public_sound d ltac:(lia)) as [HPA_std_oc _].
  rewrite (ecgdsa_verify_proj_compat h r s (private_to_public_ct d) (private_to_public d)
             HPA_ct_oc HPA_std_oc (ecgdsa_public_key_ct_equiv d ltac:(lia))).
  apply (ecgdsa_sign_verify_sound h d k r s Hd Hk Hsign).
Qed.

(** ** 5. BSI TR-03111 v2.10 brainpoolP256r1 Known-Answer Tests (KAT1, KAT2, KAT3) *)

(* KAT1: "BSI TR-03111 ECGDSA brainpoolP256r1 test vector 1" (even-Y 0x02, digest < n) *)
Definition KAT1_E  : Z := 0xa56e21e2a0bbf24d871708231a64c562e8bf9a1ec1deb6611bb01207df45335c.
Definition KAT1_D  : Z := 0x048573d3cfbe38611d5901bea3c599198e35a3a0452f4e129ca89b2ab87d1c0d.
Definition KAT1_K  : Z := 0x5f7b3be0586ec70262166831a614170c73d6305c853b8c97b1dc4893a60d9da7.
Definition KAT1_R  : Z := 0x285c09e99a0a16dc55dc6c6bd9f066c07c99d32d559998d4d7f5994d9649fd9e.
Definition KAT1_S  : Z := 0x9e37e7ddfb4701ca360268687c203b61eae7a65fad99acf4d60087c013880d87.
Definition KAT1_PX : Z := 0x00c9d1bb39300852afcd73c8e6b9ccbce1bb8f3d3b6114847e10aec263897b38.
Definition KAT1_PY : Z := 0x5b78a371e9358193b75a5324dca0c8a6e3f8abaddedfaa45ba44899b63d62dde.

Theorem kat1_bp256_pubkey :
  proj_to_aff BP256_P (private_to_public KAT1_D) = AffPt KAT1_PX KAT1_PY.
Proof. vm_cast_no_check (eq_refl (AffPt KAT1_PX KAT1_PY)). Qed.

Theorem kat1_bp256_pubkey_ct :
  proj_to_aff BP256_P (private_to_public_ct KAT1_D) = AffPt KAT1_PX KAT1_PY.
Proof.
  rewrite (ecgdsa_public_key_ct_equiv KAT1_D
    ltac:(split; [unfold KAT1_D; lia | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)])).
  exact kat1_bp256_pubkey.
Qed.

Theorem kat1_bp256_sign :
  ecgdsa_sign KAT1_E KAT1_D KAT1_K = Some (KAT1_R, KAT1_S).
Proof. vm_cast_no_check (eq_refl (Some (KAT1_R, KAT1_S))). Qed.

Theorem kat1_bp256_sign_ct :
  ecgdsa_sign_ct KAT1_E KAT1_D KAT1_K = Some (KAT1_R, KAT1_S).
Proof.
  rewrite ecgdsa_sign_ct_equiv. exact kat1_bp256_sign.
Qed.

Theorem kat1_bp256_verify :
  ecgdsa_verify KAT1_E KAT1_R KAT1_S (private_to_public KAT1_D) = true.
Proof.
  assert (HD_b : 0 < KAT1_D < BP256_N)
    by (split; [unfold KAT1_D; lia | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)]).
  destruct (private_to_public_sound KAT1_D HD_b) as [HPA_oc _].
  assert (HPAaff_oc : on_curve BP256_P BP256_A BP256_B (AffPt KAT1_PX KAT1_PY)).
  { rewrite <- kat1_bp256_pubkey.
    apply (proj_to_aff_on_curve BP256_P bp256_p_prime bp256_p_gt3 BP256_A BP256_B _ HPA_oc). }
  destruct (ec_projectify_sound BP256_P bp256_p_prime bp256_p_gt3 BP256_A BP256_B _ HPAaff_oc) as [HPAp_oc HPAp_aff].
  rewrite (ecgdsa_verify_proj_compat KAT1_E KAT1_R KAT1_S (private_to_public KAT1_D)
             (ec_projectify (AffPt KAT1_PX KAT1_PY)) HPA_oc HPAp_oc
             ltac:(rewrite HPAp_aff; exact kat1_bp256_pubkey)).
  vm_cast_no_check (eq_refl true).
Qed.

(* KAT2: "BSI TR-03111 ECGDSA brainpoolP256r1 test vector 2" (odd-Y 0x03, digest < n) *)
Definition KAT2_E  : Z := 0x4c74026f0c26c2352331f97a0713f224bb665d0ccb7633c700e283b48db18c93.
Definition KAT2_D  : Z := 0x4bdbbe1786068e5cd0b027e6ab2d7a99359a0299e357fea4157dc7a56f12f8a6.
Definition KAT2_K  : Z := 0x4968fe54cd5c93f92e3d585466d80c12a286ddf2765ca3a5d5b4929d210f79e8.
Definition KAT2_R  : Z := 0x341aa469c056e6549ebe399653cdcf6fc38df7baa7817d0a4359fb18b9cb4066.
Definition KAT2_S  : Z := 0x1801c99f2b7fcd2946543302f9d6a01c7d1c6e85f67c89e148bc92cf340c2b68.
Definition KAT2_PX : Z := 0x925f47bf3a3e99a290ed92994d248687d91e39104ef3deb785c121fb33025ab9.
Definition KAT2_PY : Z := 0x80ee08988d1168796eb7b5c36068bff9b5b45b8a1d798e3c40ef30587ea588bd.

Theorem kat2_bp256_pubkey :
  proj_to_aff BP256_P (private_to_public KAT2_D) = AffPt KAT2_PX KAT2_PY.
Proof. vm_cast_no_check (eq_refl (AffPt KAT2_PX KAT2_PY)). Qed.

Theorem kat2_bp256_sign :
  ecgdsa_sign KAT2_E KAT2_D KAT2_K = Some (KAT2_R, KAT2_S).
Proof. vm_cast_no_check (eq_refl (Some (KAT2_R, KAT2_S))). Qed.

Theorem kat2_bp256_verify :
  ecgdsa_verify KAT2_E KAT2_R KAT2_S (private_to_public KAT2_D) = true.
Proof.
  apply (ecgdsa_sign_verify_sound KAT2_E KAT2_D KAT2_K KAT2_R KAT2_S).
  - split; [unfold KAT2_D; lia | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)].
  - split; [unfold KAT2_K; lia | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)].
  - exact kat2_bp256_sign.
Qed.

(* KAT3: FIPS 180-4 "abc" exercising e = OS2I(H) mod n reduction (digest >= n) *)
Definition KAT3_H_RAW : Z := 0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad.
Definition KAT3_E     : Z := 0x107cbee3ed13262e02db364dc02a94b223c9e6ffe0b5d3a523f2f0df5ab7bf06.
Definition KAT3_D     : Z := 0x3e66bd4f14d78d370ccb902fb8e247abf2ac06538db1580c8975ae29e7d1fc6a.
Definition KAT3_K     : Z := 0x050f9eb348ce2d2e4cc77ef525a79fca23246316715523517bc9f0f6f64804c5.
Definition KAT3_R     : Z := 0x3d988ee323905ef9f35e50f2c49002762d398e9c2702f2cff0474a8724f4e46c.
Definition KAT3_S     : Z := 0x15d78ce554b197027ce65c1be6d242c12074981513e5e56009cc4155345a60df.
Definition KAT3_PX    : Z := 0x187f2d2c1261be8767f6b7ced21b8ea721224051c1c9b85c2a01c02069ba4bf4.
Definition KAT3_PY    : Z := 0x0d850e35627533e21d5c5b51388c043424c2e5d9acb42dd1a65e5e084799a80d.

Theorem kat3_bp256_pubkey :
  proj_to_aff BP256_P (private_to_public KAT3_D) = AffPt KAT3_PX KAT3_PY.
Proof. vm_cast_no_check (eq_refl (AffPt KAT3_PX KAT3_PY)). Qed.

Theorem kat3_bp256_sign :
  ecgdsa_sign KAT3_H_RAW KAT3_D KAT3_K = Some (KAT3_R, KAT3_S).
Proof. vm_cast_no_check (eq_refl (Some (KAT3_R, KAT3_S))). Qed.

Theorem kat3_bp256_verify :
  ecgdsa_verify KAT3_H_RAW KAT3_R KAT3_S (private_to_public KAT3_D) = true.
Proof.
  apply (ecgdsa_sign_verify_sound KAT3_H_RAW KAT3_D KAT3_K KAT3_R KAT3_S).
  - split; [unfold KAT3_D; lia | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)].
  - split; [unfold KAT3_K; lia | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)].
  - exact kat3_bp256_sign.
Qed.
