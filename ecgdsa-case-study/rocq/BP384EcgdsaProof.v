(** * BSI TR-03111 v2.10 ECGDSA over RFC 5639 brainpoolP384r1:
 *   Soundness, Constant-Time Equivalence, Point & Signature Codecs, and KAT1-3
 *
 * Track B (Rocq 9.2, zero axioms, zero Admitted, zero classical logic).
 *
 * Proves:
 *   - Generator curve membership G384_on_curve and prime order G384_order_n: [BP384_N]G384 = O
 *   - Non-infinity of every non-trivial multiple [m]G384 (0 < m < BP384_N)
 *   - Universal BSI TR-03111 / SEC 1 compressed point round-trip (decompress384_correct)
 *   - Universal 97-byte uncompressed point round-trip (uncompressed384_roundtrip_correct)
 *   - Universal 96-byte plain R || S signature round-trip (plain_sig384_roundtrip_correct)
 *   - Universal CT equivalence ecgdsa384_public_key_ct_equiv and ecgdsa384_sign_ct_equiv
 *   - Universal BSI TR-03111 ECGDSA sign-verify soundness:
 *       ecgdsa384_sign_verify_sound and ecgdsa384_sign_ct_verify_sound
 *   - Concrete manifest KAT1, KAT2, KAT3 keygen, sign, and verify theorems
 *)

From Stdlib Require Import ZArith Znumtheory Bool List Lia Setoid Morphisms Ring.
From BP256Verified Require Import BP256Field BP256Prime BP384Field BP384Prime EcGroupLaw EcJacobian.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. brainpoolP384r1 Curve Instantiation, Fast Mixed-Jacobian Certificate, and Generator Order *)

Lemma bp384_p_gt3 : BP384_P > 3.
Proof. unfold BP384_P. lia. Qed.

Lemma bp384_p_odd : BP384_P mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.

Lemma bp384_p_lt_R384 : BP384_P < R384.
Proof. unfold BP384_P, R384. lia. Qed.

Lemma bp384_n_lt_R384 : BP384_N < R384.
Proof. unfold BP384_N, R384. lia. Qed.

Lemma bp384_ns_feq : ~ feq BP384_P (4 * BP384_A * BP384_A * BP384_A + 27 * BP384_B * BP384_B) 0.
Proof.
  intros [H]. rewrite Z.mod_0_l in H by (unfold BP384_P; lia).
  exact (bp384_non_singular H).
Qed.

Lemma bp384_no2_feq : forall x, ~ feq BP384_P (x * x * x + BP384_A * x + BP384_B) 0.
Proof.
  intros x [H]. rewrite Z.mod_0_l in H by (unfold BP384_P; lia).
  exact (bp384_no_2_torsion x H).
Qed.

Lemma bp384_n_lt_2_384 : BP384_N < 2 ^ 384.
Proof. unfold BP384_N. apply Z.ltb_lt. vm_compute. reflexivity. Qed.

Lemma bp384_n_pos : 0 < BP384_N.
Proof. unfold BP384_N. lia. Qed.

Definition G384_aff  : aff_pt  := AffPt BP384_GX BP384_GY.
Definition G384_proj : proj_pt := mkProj BP384_GX BP384_GY 1.

Theorem G384_on_curve : on_curve BP384_P BP384_A BP384_B G384_aff.
Proof.
  unfold G384_aff, on_curve, curve_rhs. exact G384_on_curve_bounds_eq.
Qed.

Theorem G384_proj_on_curve : proj_on_curve BP384_P BP384_A BP384_B G384_proj.
Proof.
  change G384_proj with (ec_projectify G384_aff).
  apply (ec_projectify_sound BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B G384_aff G384_on_curve).
Qed.

Lemma G384_proj_to_aff : proj_to_aff BP384_P G384_proj = G384_aff.
Proof.
  change G384_proj with (ec_projectify G384_aff).
  apply (ec_projectify_sound BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B G384_aff G384_on_curve).
Qed.

(** Fast mixed Jacobian-affine certificate checker for [k]G384 = (ax, ay), reusing
    ecpp_jmul_pos_sound from BP384Prime (avoids modular inversion and redundant mod p reductions). *)

Definition bp384_jmul_check (k ax ay : Z) : bool :=
  let R := ecpp_jmul_pos BP384_P BP384_A BP384_GX BP384_GY (Z.to_pos k) in
  let X := ej_x R in
  let Y := ej_y R in
  let Z0 := ej_z R in
  let acc := ej_acc R in
  andb (Z.eqb (Z.gcd acc BP384_P) 1)
    (andb (Z.eqb ((X - ax * Z0 * Z0) mod BP384_P) 0)
          (Z.eqb ((Y - ay * Z0 * Z0 * Z0) mod BP384_P) 0)).

Section Bp384JmulCert.
  Local Instance bp384_feq_eq : Equivalence (feq BP384_P) := feq_equiv BP384_P.
  Local Instance bp384_Zadd_feq : Proper (feq BP384_P ==> feq BP384_P ==> feq BP384_P) Z.add := Zadd_feq_compat BP384_P bp384_p_gt3.
  Local Instance bp384_Zsub_feq : Proper (feq BP384_P ==> feq BP384_P ==> feq BP384_P) Z.sub := Zsub_feq_compat BP384_P.
  Local Instance bp384_Zmul_feq : Proper (feq BP384_P ==> feq BP384_P ==> feq BP384_P) Z.mul := Zmul_feq_compat BP384_P bp384_p_gt3.
  Local Instance bp384_Zopp_feq : Proper (feq BP384_P ==> feq BP384_P) Z.opp := Zopp_feq_compat BP384_P bp384_p_gt3.

  Add Ring Bp384_Fp_ring : (feq_ring_theory BP384_P)
    (morphism (feq_ring_morph BP384_P), constants [Zcst]).

  Lemma bp384_aff_mul_cert : forall k ax ay,
    0 < k -> 0 <= ax < BP384_P -> 0 <= ay < BP384_P ->
    bp384_jmul_check k ax ay = true ->
    aff_mul BP384_P BP384_A k G384_aff = AffPt ax ay.
  Proof.
    intros k ax ay Hk Hax Hay Hchk.
    unfold bp384_jmul_check in Hchk.
    remember (ecpp_jmul_pos BP384_P BP384_A BP384_GX BP384_GY (Z.to_pos k)) as R eqn:ER.
    rewrite !Bool.andb_true_iff, !Z.eqb_eq in Hchk.
    destruct Hchk as [Hgcd [HX HY]].
    pose proof bp384_p_gt3 as Hp3.
    assert (HG_mod : AffPt (BP384_GX mod BP384_P) (BP384_GY mod BP384_P) = G384_aff).
    { destruct G384_on_curve as [Hgx [Hgy _]]. unfold G384_aff.
      rewrite !Z.mod_small by assumption. reflexivity. }
    assert (HG_cur : on_curve BP384_P BP384_A BP384_B (AffPt (BP384_GX mod BP384_P) (BP384_GY mod BP384_P)))
      by (rewrite HG_mod; exact G384_on_curve).
    assert (Hacc_nz : ~ feq BP384_P (ej_acc R) 0).
    { intros [Ha0]. rewrite Z.mod_0_l in Ha0 by lia.
      assert (Hd1 : (BP384_P | ej_acc R)) by (apply Z.mod_divide; lia || exact Ha0).
      assert (Hdg : (BP384_P | Z.gcd (ej_acc R) BP384_P)) by (apply Z.gcd_greatest; [exact Hd1 | apply Z.divide_refl]).
      rewrite Hgcd in Hdg. apply Z.divide_pos_le in Hdg; lia. }
    assert (Hrep : ej_represents BP384_P R (aff_mul_pos BP384_P BP384_A (Z.to_pos k) (AffPt (BP384_GX mod BP384_P) (BP384_GY mod BP384_P)))).
    { rewrite ER.
      eapply (ecpp_jmul_pos_sound BP384_P BP384_P BP384_A BP384_B);
        [lia | exact bp384_p_prime | exact bp384_p_gt3 | apply Z.divide_refl | exact HG_cur | rewrite <- ER; exact Hacc_nz]. }
    rewrite HG_mod in Hrep.
    assert (Hk_eq : aff_mul BP384_P BP384_A k G384_aff = aff_mul_pos BP384_P BP384_A (Z.to_pos k) G384_aff).
    { assert (Hp : k = Z.pos (Z.to_pos k)) by lia. rewrite Hp at 1. reflexivity. }
    rewrite <- Hk_eq in Hrep.
    assert (Hk_cur : on_curve BP384_P BP384_A BP384_B (aff_mul BP384_P BP384_A k G384_aff))
      by (apply (aff_mul_on_curve BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B); exact G384_on_curve).
    destruct (aff_mul BP384_P BP384_A k G384_aff) as [| x' y']; [destruct Hrep as [_ Hf]; contradiction |].
    destruct Hrep as [HZ [Hx' Hy']].
    destruct Hk_cur as [Hx'_b [Hy'_b _]].
    assert (HX0 : feq BP384_P (ej_x R - ax * ej_z R * ej_z R) 0)
      by (constructor; rewrite Z.mod_0_l by lia; exact HX).
    assert (HY0 : feq BP384_P (ej_y R - ay * ej_z R * ej_z R * ej_z R) 0)
      by (constructor; rewrite Z.mod_0_l by lia; exact HY).
    assert (HZ2_nz : ~ feq BP384_P (ej_z R * ej_z R) 0)
      by (apply (feq_mul_nz BP384_P bp384_p_prime bp384_p_gt3); exact HZ).
    assert (HZ3_nz : ~ feq BP384_P (ej_z R * ej_z R * ej_z R) 0)
      by (apply (feq_mul_nz BP384_P bp384_p_prime bp384_p_gt3); assumption).
    f_equal.
    - apply (feq_canon BP384_P); [exact Hx'_b | exact Hax |].
      apply (feq_move_0 BP384_P bp384_p_prime bp384_p_gt3).
      assert (Hmul : feq BP384_P ((x' - ax) * (ej_z R * ej_z R)) 0).
      { setoid_replace ((x' - ax) * (ej_z R * ej_z R))
          with ((x' * ej_z R * ej_z R) - ax * ej_z R * ej_z R) by ring.
        rewrite <- Hx'. exact HX0. }
      destruct (feq_mul_eq0 BP384_P bp384_p_prime bp384_p_gt3 _ _ Hmul) as [H0 | Habs];
        [exact H0 | exfalso; exact (HZ2_nz Habs)].
    - apply (feq_canon BP384_P); [exact Hy'_b | exact Hay |].
      apply (feq_move_0 BP384_P bp384_p_prime bp384_p_gt3).
      assert (Hmul : feq BP384_P ((y' - ay) * (ej_z R * ej_z R * ej_z R)) 0).
      { setoid_replace ((y' - ay) * (ej_z R * ej_z R * ej_z R))
          with ((y' * ej_z R * ej_z R * ej_z R) - ay * ej_z R * ej_z R * ej_z R) by ring.
        rewrite <- Hy'. exact HY0. }
      destruct (feq_mul_eq0 BP384_P bp384_p_prime bp384_p_gt3 _ _ Hmul) as [H0 | Habs];
        [exact H0 | exfalso; exact (HZ3_nz Habs)].
  Qed.
End Bp384JmulCert.

Theorem G384_order_n : aff_mul BP384_P BP384_A BP384_N G384_aff = AffInf.
Proof.
  assert (Hnm1 : aff_mul BP384_P BP384_A (BP384_N - 1) G384_aff = AffPt BP384_GX (BP384_P - BP384_GY)).
  { apply bp384_aff_mul_cert;
      [unfold BP384_N; lia
      | unfold BP384_GX, BP384_P; lia
      | unfold BP384_GY, BP384_P; lia
      | vm_cast_no_check (eq_refl true)]. }
  assert (Hneg : AffPt BP384_GX (BP384_P - BP384_GY) = aff_neg BP384_P G384_aff).
  { unfold aff_neg, G384_aff, fneg.
    assert (Hmod : BP384_GY mod BP384_P = BP384_GY) by (apply Z.mod_small; unfold BP384_GY, BP384_P; lia).
    rewrite Hmod.
    destruct (Z.eqb_spec BP384_GY 0); [unfold BP384_GY in e; lia | reflexivity]. }
  replace BP384_N with ((BP384_N - 1) + 1) by lia.
  rewrite (aff_mul_add BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B bp384_ns_feq
             (BP384_N - 1) 1 G384_aff G384_on_curve).
  rewrite aff_mul_1, Hnm1, Hneg.
  apply (aff_add_inv_l BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B G384_aff G384_on_curve).
Qed.

Lemma G384_mul_nonzero_not_inf : forall m,
  0 < m < BP384_N ->
  aff_mul BP384_P BP384_A m G384_aff <> AffInf.
Proof.
  intros m Hm Hinf.
  pose proof (fn384_inv_correct m Hm) as Hinv.
  assert (H1 : aff_mul BP384_P BP384_A 1 G384_aff = AffInf).
  { rewrite <- Hinv.
    rewrite <- (aff_mul_mod_order BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B bp384_ns_feq
                  BP384_N (m * FN384_Inv m) G384_aff G384_on_curve ltac:(pose proof bp384_n_pos; lia) G384_order_n).
    rewrite Z.mul_comm.
    rewrite (aff_mul_mul BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B bp384_ns_feq
               (FN384_Inv m) m G384_aff G384_on_curve).
    rewrite Hinf, aff_mul_inf. reflexivity. }
  rewrite aff_mul_1 in H1. unfold G384_aff in H1. discriminate.
Qed.

Lemma fn384_inv_nz_bounds : forall d,
  0 < d < BP384_N -> 0 < FN384_Inv d < BP384_N.
Proof.
  intros d Hd.
  pose proof bp384_n_pos as Hnpos.
  pose proof (fn384_inv_correct d Hd) as Hinv.
  assert (Hb : 0 <= FN384_Inv d < BP384_N).
  { rewrite fn384_inv_eq_finv. apply finv_bounds; unfold BP384_N; lia. }
  assert (Hnz : FN384_Inv d <> 0).
  { intro H0. rewrite H0, Z.mul_0_r, Z.mod_0_l in Hinv by lia. lia. }
  lia.
Qed.

Lemma fn384_inv_unique : forall a b,
  0 < a < BP384_N -> 0 <= b < BP384_N ->
  (a * b) mod BP384_N = 1 ->
  FN384_Inv a = b.
Proof.
  intros a b Ha Hb Hab.
  pose proof bp384_n_pos as Hnpos.
  generalize (FN384_Inv a) (fn384_inv_correct a Ha) (fn384_inv_nz_bounds a Ha).
  intros a_inv Hinv Hinv_b.
  transitivity ((1 * a_inv) mod BP384_N).
  - rewrite Z.mul_1_l, Z.mod_small by lia. reflexivity.
  - rewrite <- Hab, Zmult_mod_idemp_l.
    replace (a * b * a_inv) with (b * (a * a_inv)) by ring.
    rewrite Z.mul_mod by lia.
    rewrite Hinv, Z.mul_1_r, Z.mod_mod, Z.mod_small by lia.
    reflexivity.
Qed.

(** ** 2. BSI TR-03111 Sections 3.2.1-3.2.2 Point Codecs and Section 5.2.1.2 Plain Signature Codec *)

Definition ec_compress384 (P : aff_pt) : option (Z * Z) :=
  match P with
  | AffInf => None
  | AffPt x y => Some (2 + (y mod 2), x)
  end.

Definition ec_decompress384 (tag x_raw : Z) : option aff_pt :=
  if andb (orb (Z.eqb tag 2) (Z.eqb tag 3))
          (andb (Z.leb 0 x_raw) (Z.ltb x_raw BP384_P)) then
    let t0 := curve_rhs BP384_P BP384_A BP384_B x_raw in
    let t1 := FP384_ModSqrt t0 in
    if Z.eqb (FP384_Sqr t1) t0 then
      let y := if Z.eqb (t1 mod 2) (tag mod 2) then t1 else fneg BP384_P t1 in
      Some (AffPt x_raw y)
    else None
  else None.

Theorem decompress384_correct : forall x y,
  on_curve BP384_P BP384_A BP384_B (AffPt x y) ->
  ec_decompress384 (2 + (y mod 2)) x = Some (AffPt x y).
Proof.
  intros x y [Hx [Hy Hcur]].
  unfold ec_decompress384.
  pose proof (Z.mod_pos_bound y 2 ltac:(lia)) as Hy2.
  assert (Htag : orb (Z.eqb (2 + y mod 2) 2) (Z.eqb (2 + y mod 2) 3) = true).
  { assert (Hc : y mod 2 = 0 \/ y mod 2 = 1) by lia. destruct Hc as [H0 | H0]; rewrite H0; reflexivity. }
  assert (Hxchk : andb (Z.leb 0 x) (Z.ltb x BP384_P) = true).
  { rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. exact Hx. }
  rewrite Htag, Hxchk. cbn [andb].
  assert (Hcur' : curve_rhs BP384_P BP384_A BP384_B x = FP384_Sqr y) by (symmetry; exact Hcur).
  assert (Ht1_sq : FP384_Sqr (FP384_ModSqrt (FP384_Sqr y)) = FP384_Sqr y) by (apply mp_mod_sqrt_384_correct; exact Hy).
  assert (Ht1_b : 0 <= FP384_ModSqrt (FP384_Sqr y) < BP384_P) by apply fp384_mod_sqrt_bounds.
  assert (Htag_mod : (2 + y mod 2) mod 2 = y mod 2).
  { assert (Hc : y mod 2 = 0 \/ y mod 2 = 1) by lia. destruct Hc as [H0 | H0]; rewrite H0; reflexivity. }
  cbv zeta. rewrite Hcur', Ht1_sq, Z.eqb_refl, Htag_mod.
  generalize (FP384_ModSqrt (FP384_Sqr y)) Ht1_sq Ht1_b. clear - Hx Hy Hcur' Hy2.
  intros t1 Ht1_sq Ht1_b.
  assert (Hsq_feq : feq BP384_P (t1 * t1) (y * y)) by (constructor; exact Ht1_sq).
  assert (Hy_nz : y <> 0).
  { intro Hy0. subst y. apply (bp384_no2_feq x).
    rewrite <- (feq_curve_rhs BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B x), Hcur'.
    constructor. reflexivity. }
  assert (Hneg_y : fneg BP384_P y = BP384_P - y).
  { unfold fneg. rewrite (Z.mod_small y BP384_P Hy). destruct (Z.eqb_spec y 0); [lia | reflexivity]. }
  assert (Hneg_parity : (BP384_P - y) mod 2 <> y mod 2).
  { intro Heq. assert (H1 : (BP384_P - y) mod 2 = (1 - y mod 2) mod 2)
      by (rewrite Zminus_mod, bp384_p_odd; reflexivity).
    rewrite H1 in Heq. assert (Hc : y mod 2 = 0 \/ y mod 2 = 1) by lia.
    destruct Hc as [H0 | H0]; rewrite H0 in Heq; discriminate. }
  destruct (feq_sq_eq BP384_P bp384_p_prime bp384_p_gt3 t1 y Hsq_feq) as [Heq | Hopp].
  - assert (E : t1 = y) by (apply (feq_canon BP384_P); assumption).
    rewrite E, Z.eqb_refl. reflexivity.
  - assert (E : t1 = fneg BP384_P y).
    { apply (feq_canon BP384_P);
        [exact Ht1_b | apply (fneg_bounds BP384_P bp384_p_gt3) | rewrite (feq_fneg BP384_P bp384_p_gt3); exact Hopp]. }
    rewrite E, Hneg_y.
    destruct (Z.eqb_spec ((BP384_P - y) mod 2) (y mod 2)) as [Habs | _]; [exfalso; exact (Hneg_parity Habs) |].
    rewrite <- Hneg_y, (fneg_involutive BP384_P bp384_p_prime bp384_p_gt3 y Hy). reflexivity.
Qed.

(** 97-byte uncompressed point encoding: 0x04 || I2OS_384(X) || I2OS_384(Y) *)
Definition ec_encode_uncompressed384 (P : aff_pt) : option (list Z) :=
  match P with
  | AffInf => None
  | AffPt x y => Some (4 :: I2OS_384 x ++ I2OS_384 y)
  end.

Definition ec_decode_uncompressed384 (bs : list Z) : option aff_pt :=
  match bs with
  | tag :: rest =>
      if andb (Z.eqb tag 4) (Nat.eqb (length rest) 96%nat) then
        let x := OS2I (firstn 48 rest) in
        let y := OS2I (skipn 48 rest) in
        if andb (andb (Z.leb 0 x) (Z.ltb x BP384_P))
                (andb (Z.leb 0 y) (Z.ltb y BP384_P)) then
          if Z.eqb (fsqr BP384_P y) (curve_rhs BP384_P BP384_A BP384_B x) then
            Some (AffPt x y)
          else None
        else None
      else None
  | [] => None
  end.

Lemma firstn_app_exact384 : forall (A : Type) (l1 l2 : list A),
  firstn (length l1) (l1 ++ l2) = l1.
Proof.
  intros A l1 l2. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.

Lemma skipn_app_exact384 : forall (A : Type) (l1 l2 : list A),
  skipn (length l1) (l1 ++ l2) = l2.
Proof.
  intros A l1 l2. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

Theorem uncompressed384_roundtrip_correct : forall x y,
  on_curve BP384_P BP384_A BP384_B (AffPt x y) ->
  let bs := 4 :: I2OS_384 x ++ I2OS_384 y in
  ec_encode_uncompressed384 (AffPt x y) = Some bs /\
  length bs = 97%nat /\
  valid_bytes bs /\
  ec_decode_uncompressed384 bs = Some (AffPt x y).
Proof.
  intros x y [Hx [Hy Hcur]].
  pose proof bp384_p_lt_R384 as Hpr.
  destruct (os2i_i2os_384_roundtrip x ltac:(lia)) as [Hlenx [Hvalx Hosx]].
  destruct (os2i_i2os_384_roundtrip y ltac:(lia)) as [Hleny [Hvaly Hosy]].
  cbv zeta.
  split; [reflexivity |].
  split; [cbn [length]; rewrite length_app, Hlenx, Hleny; reflexivity |].
  split.
  - unfold valid_bytes. constructor; [lia | apply Forall_app; split; assumption].
  - unfold ec_decode_uncompressed384.
    rewrite length_app, Hlenx, Hleny. cbn [Z.eqb Pos.eqb Nat.eqb Nat.add andb]. cbv zeta.
    replace 48%nat with (length (I2OS_384 x)) by exact Hlenx.
    rewrite firstn_app_exact384, skipn_app_exact384.
    rewrite Hosx, Hosy.
    assert (Hchk : andb (andb (Z.leb 0 x) (Z.ltb x BP384_P))
                        (andb (Z.leb 0 y) (Z.ltb y BP384_P)) = true).
    { rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt. lia. }
    rewrite Hchk, Hcur, Z.eqb_refl. reflexivity.
Qed.

(** 96-byte plain signature encoding (BSI TR-03111 Section 5.2.1.2): I2OS_384(r) || I2OS_384(s) *)
Definition ecgdsa384_sig_to_plain (r s : Z) : list Z :=
  I2OS_384 r ++ I2OS_384 s.

Definition ecgdsa384_sig_from_plain (bs : list Z) : option (Z * Z) :=
  if Nat.eqb (length bs) 96%nat then
    let r := OS2I (firstn 48 bs) in
    let s := OS2I (skipn 48 bs) in
    if andb (andb (Z.ltb 0 r) (Z.ltb r BP384_N))
            (andb (Z.ltb 0 s) (Z.ltb s BP384_N)) then
      Some (r, s)
    else None
  else None.

Theorem plain_sig384_roundtrip_correct : forall r s,
  0 < r < BP384_N -> 0 < s < BP384_N ->
  let bs := ecgdsa384_sig_to_plain r s in
  length bs = 96%nat /\
  valid_bytes bs /\
  ecgdsa384_sig_from_plain bs = Some (r, s).
Proof.
  intros r s Hr Hs.
  pose proof bp384_n_lt_R384 as Hnr.
  destruct (os2i_i2os_384_roundtrip r ltac:(lia)) as [Hlenr [Hvalr Hosr]].
  destruct (os2i_i2os_384_roundtrip s ltac:(lia)) as [Hlens [Hvals Hoss]].
  cbv zeta. unfold ecgdsa384_sig_to_plain.
  split; [rewrite length_app, Hlenr, Hlens; reflexivity |].
  split; [unfold valid_bytes; apply Forall_app; split; assumption |].
  unfold ecgdsa384_sig_from_plain.
  rewrite length_app, Hlenr, Hlens. cbn [Nat.eqb Nat.add]. cbv zeta.
  replace 48%nat with (length (I2OS_384 r)) by exact Hlenr.
  rewrite firstn_app_exact384, skipn_app_exact384.
  rewrite Hosr, Hoss.
  assert (Hchk : andb (andb (Z.ltb 0 r) (Z.ltb r BP384_N))
                      (andb (Z.ltb 0 s) (Z.ltb s BP384_N)) = true).
  { rewrite !Bool.andb_true_iff, !Z.ltb_lt. lia. }
  rewrite Hchk. reflexivity.
Qed.

(** ** 3. BSI TR-03111 v2.10 ECGDSA Specification (Standard & Constant-Time) *)

Definition private_to_public384 (d : Z) : proj_pt :=
  ec_mult_naf_384 BP384_P BP384_A (FN384_Inv d) G384_proj.

Definition private_to_public384_ct (d : Z) : proj_pt :=
  ec_mult_ct_384 BP384_P BP384_A BP384_B (FN384_Inv d) G384_proj.

Definition ecgdsa384_public_key (d : Z) : option proj_pt :=
  if andb (Z.ltb 0 d) (Z.ltb d BP384_N) then Some (private_to_public384 d)
  else None.

Definition ecgdsa384_public_key_ct (d : Z) : option proj_pt :=
  if andb (Z.ltb 0 d) (Z.ltb d BP384_N) then Some (private_to_public384_ct d)
  else None.

Definition ecgdsa384_sign (h d k : Z) : option (Z * Z) :=
  if negb (andb (andb (Z.ltb 0 d) (Z.ltb d BP384_N))
                (andb (Z.ltb 0 k) (Z.ltb k BP384_N))) then None
  else
    let Q := ec_mult_naf_384 BP384_P BP384_A k G384_proj in
    match proj_to_aff BP384_P Q with
    | AffInf => None
    | AffPt qx _ =>
        let r := qx mod BP384_N in
        if Z.eqb r 0 then None
        else
          let e := h mod BP384_N in
          let s := FN384_Mul (FN384_Sub (FN384_Mul k r) e) d in
          if Z.eqb s 0 then None
          else Some (r, s)
    end.

Definition ecgdsa384_sign_ct (h d k : Z) : option (Z * Z) :=
  if negb (andb (andb (Z.ltb 0 d) (Z.ltb d BP384_N))
                (andb (Z.ltb 0 k) (Z.ltb k BP384_N))) then None
  else
    let Q := ec_mult_ct_384 BP384_P BP384_A BP384_B k G384_proj in
    match proj_to_aff BP384_P Q with
    | AffInf => None
    | AffPt qx _ =>
        let r := qx mod BP384_N in
        if Z.eqb r 0 then None
        else
          let e := h mod BP384_N in
          let s := FN384_Mul (FN384_Sub (FN384_Mul k r) e) d in
          if Z.eqb s 0 then None
          else Some (r, s)
    end.

Definition ecgdsa384_verify (h r s : Z) (PA : proj_pt) : bool :=
  if andb (andb (Z.ltb 0 r) (Z.ltb r BP384_N))
          (andb (Z.ltb 0 s) (Z.ltb s BP384_N)) then
    if Z.eqb (pz PA) 0 then false
    else
      let e := h mod BP384_N in
      let r_inv := FN384_Inv r in
      let u1 := FN384_Mul r_inv e in
      let u2 := FN384_Mul r_inv s in
      let Q := ec_twin_mult_384 BP384_P BP384_A u1 G384_proj u2 PA in
      match proj_to_aff BP384_P Q with
      | AffInf => false
      | AffPt x1 _ => Z.eqb (x1 mod BP384_N) r
      end
  else false.

(** ** 4. Constant-Time Equivalence and Universal ECGDSA Sign-Verify Soundness *)

Lemma private_to_public384_sound : forall d,
  0 < d < BP384_N ->
  proj_on_curve BP384_P BP384_A BP384_B (private_to_public384 d) /\
  proj_to_aff BP384_P (private_to_public384 d) = aff_mul BP384_P BP384_A (FN384_Inv d) G384_aff.
Proof.
  intros d Hd. unfold private_to_public384.
  pose proof bp384_n_lt_2_384 as Hnlt.
  generalize (FN384_Inv d) (fn384_inv_nz_bounds d Hd).
  intros d_inv Hdinv_b.
  destruct (ec_mult_naf_384_sound BP384_P bp384_p_prime bp384_p_gt3 bp384_p_odd BP384_A BP384_B bp384_ns_feq
              d_inv G384_proj ltac:(lia) G384_proj_on_curve) as [Hoc Haff].
  rewrite G384_proj_to_aff in Haff. split; assumption.
Qed.

Lemma private_to_public384_ct_sound : forall d,
  0 < d < BP384_N ->
  proj_on_curve BP384_P BP384_A BP384_B (private_to_public384_ct d) /\
  proj_to_aff BP384_P (private_to_public384_ct d) = aff_mul BP384_P BP384_A (FN384_Inv d) G384_aff.
Proof.
  intros d Hd. unfold private_to_public384_ct.
  pose proof bp384_n_lt_2_384 as Hnlt.
  generalize (FN384_Inv d) (fn384_inv_nz_bounds d Hd).
  intros d_inv Hdinv_b.
  destruct (ec_mult_ct_384_sound BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B bp384_ns_feq bp384_no2_feq
              d_inv G384_proj ltac:(lia) G384_proj_on_curve) as [Hoc Haff].
  rewrite G384_proj_to_aff in Haff. split; assumption.
Qed.

Theorem ecgdsa384_public_key_ct_equiv : forall d,
  0 < d < BP384_N ->
  proj_to_aff BP384_P (private_to_public384_ct d) = proj_to_aff BP384_P (private_to_public384 d).
Proof.
  intros d Hd.
  destruct (private_to_public384_ct_sound d Hd) as [_ Hct].
  destruct (private_to_public384_sound d Hd) as [_ Hstd].
  congruence.
Qed.

Theorem ecgdsa384_sign_ct_equiv : forall h d k,
  ecgdsa384_sign_ct h d k = ecgdsa384_sign h d k.
Proof.
  intros h d k. unfold ecgdsa384_sign_ct, ecgdsa384_sign.
  destruct (andb (andb (Z.ltb 0 d) (Z.ltb d BP384_N))
                 (andb (Z.ltb 0 k) (Z.ltb k BP384_N))) eqn:Hchk; [| reflexivity].
  cbn [negb].
  rewrite !Bool.andb_true_iff, !Z.ltb_lt in Hchk.
  pose proof bp384_n_lt_2_384 as Hnlt.
  destruct (ec_mult_ct_384_sound BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B bp384_ns_feq bp384_no2_feq
              k G384_proj ltac:(lia) G384_proj_on_curve) as [_ Hct].
  destruct (ec_mult_naf_384_sound BP384_P bp384_p_prime bp384_p_gt3 bp384_p_odd BP384_A BP384_B bp384_ns_feq
              k G384_proj ltac:(lia) G384_proj_on_curve) as [_ Hstd].
  cbv zeta. rewrite Hct, <- Hstd. reflexivity.
Qed.

Lemma ecgdsa384_verify_proj_compat : forall h r s PA1 PA2,
  proj_on_curve BP384_P BP384_A BP384_B PA1 ->
  proj_on_curve BP384_P BP384_A BP384_B PA2 ->
  proj_to_aff BP384_P PA1 = proj_to_aff BP384_P PA2 ->
  ecgdsa384_verify h r s PA1 = ecgdsa384_verify h r s PA2.
Proof.
  intros h r s PA1 PA2 HPA1 HPA2 Heq.
  unfold ecgdsa384_verify.
  destruct (andb (andb (Z.ltb 0 r) (Z.ltb r BP384_N))
                 (andb (Z.ltb 0 s) (Z.ltb s BP384_N))); [| reflexivity].
  destruct (Z.eqb_spec (pz PA1) 0) as [Hz1 | Hz1];
  destruct (Z.eqb_spec (pz PA2) 0) as [Hz2 | Hz2].
  - reflexivity.
  - exfalso. unfold proj_to_aff, ec_affinify in Heq.
    rewrite Hz1 in Heq. destruct (Z.eqb_spec (pz PA2) 0); [lia | discriminate].
  - exfalso. unfold proj_to_aff, ec_affinify in Heq.
    rewrite Hz2 in Heq. destruct (Z.eqb_spec (pz PA1) 0); [lia | discriminate].
  - pose proof bp384_n_pos as Hnpos. pose proof bp384_n_lt_2_384 as Hnlt.
    cbv zeta. generalize (FN384_Inv r). intro r_inv.
    assert (Hu1 : 0 <= FN384_Mul r_inv (h mod BP384_N) < 2 ^ 384).
    { unfold FN384_Mul, fmul. pose proof (Z.mod_pos_bound (r_inv * (h mod BP384_N)) BP384_N ltac:(lia)). lia. }
    assert (Hu2 : 0 <= FN384_Mul r_inv s < 2 ^ 384).
    { unfold FN384_Mul, fmul. pose proof (Z.mod_pos_bound (r_inv * s) BP384_N ltac:(lia)). lia. }
    destruct (ec_twin_mult_384_sound BP384_P bp384_p_prime bp384_p_gt3 bp384_p_odd BP384_A BP384_B bp384_ns_feq
                _ G384_proj _ PA1 Hu1 Hu2 G384_proj_on_curve HPA1) as [_ H1].
    destruct (ec_twin_mult_384_sound BP384_P bp384_p_prime bp384_p_gt3 bp384_p_odd BP384_A BP384_B bp384_ns_feq
                _ G384_proj _ PA2 Hu1 Hu2 G384_proj_on_curve HPA2) as [_ H2].
    rewrite H1, H2, Heq. reflexivity.
Qed.

Theorem ecgdsa384_sign_verify_sound : forall h d k r s,
  1 <= d < BP384_N -> 1 <= k < BP384_N ->
  ecgdsa384_sign h d k = Some (r, s) ->
  ecgdsa384_verify h r s (private_to_public384 d) = true.
Proof.
  intros h d k r s Hd Hk Hsign.
  pose proof bp384_n_pos as Hnpos. pose proof bp384_n_lt_2_384 as Hnlt.
  unfold ecgdsa384_sign in Hsign.
  assert (Hdk_chk : andb (andb (Z.ltb 0 d) (Z.ltb d BP384_N))
                         (andb (Z.ltb 0 k) (Z.ltb k BP384_N)) = true).
  { rewrite !Bool.andb_true_iff, !Z.ltb_lt. lia. }
  rewrite Hdk_chk in Hsign. cbn [negb] in Hsign. cbv zeta in Hsign.
  destruct (proj_to_aff BP384_P (ec_mult_naf_384 BP384_P BP384_A k G384_proj)) as [| qx qy] eqn:EQ; [discriminate |].
  remember (qx mod BP384_N) as r0 eqn:Er0.
  destruct (Z.eqb_spec r0 0) as [Hr0 | Hrnz]; [discriminate |].
  remember (h mod BP384_N) as e eqn:Ee.
  remember (FN384_Mul (FN384_Sub (FN384_Mul k r0) e) d) as s0 eqn:Es0.
  destruct (Z.eqb_spec s0 0) as [Hs0 | Hsnz]; [discriminate |].
  injection Hsign as Er Es. subst r s.
  assert (Hr_bounds : 0 < r0 < BP384_N).
  { pose proof (Z.mod_pos_bound qx BP384_N ltac:(lia)) as Hb. rewrite <- Er0 in Hb. lia. }
  assert (Hs_bounds : 0 < s0 < BP384_N).
  { pose proof (Z.mod_pos_bound (FN384_Sub (FN384_Mul k r0) e * d) BP384_N ltac:(lia)) as Hb.
    change ((FN384_Sub (FN384_Mul k r0) e * d) mod BP384_N) with (FN384_Mul (FN384_Sub (FN384_Mul k r0) e) d) in Hb.
    rewrite <- Es0 in Hb. lia. }
  destruct (private_to_public384_sound d ltac:(lia)) as [HPA_oc HPA_aff].
  destruct (ec_mult_naf_384_sound BP384_P bp384_p_prime bp384_p_gt3 bp384_p_odd BP384_A BP384_B bp384_ns_feq
              k G384_proj ltac:(lia) G384_proj_on_curve) as [_ HQ_aff].
  unfold ecgdsa384_verify.
  assert (Hchk : andb (andb (Z.ltb 0 r0) (Z.ltb r0 BP384_N))
                      (andb (Z.ltb 0 s0) (Z.ltb s0 BP384_N)) = true).
  { rewrite !Bool.andb_true_iff, !Z.ltb_lt. lia. }
  rewrite Hchk.
  assert (HPA_znz : pz (private_to_public384 d) <> 0).
  { intro Hz0.
    assert (Hinf : proj_to_aff BP384_P (private_to_public384 d) = AffInf)
      by (unfold proj_to_aff, ec_affinify; rewrite Hz0; reflexivity).
    rewrite HPA_aff in Hinf.
    exact (G384_mul_nonzero_not_inf (FN384_Inv d) (fn384_inv_nz_bounds d ltac:(lia)) Hinf). }
  destruct (Z.eqb_spec (pz (private_to_public384 d)) 0); [lia |].
  cbv zeta. rewrite <- Ee.
  generalize (FN384_Inv r0) (fn384_inv_correct r0 Hr_bounds).
  intros r_inv Hrinv.
  remember (FN384_Mul r_inv e) as u1 eqn:Eu1.
  remember (FN384_Mul r_inv s0) as u2 eqn:Eu2.
  assert (Hu1_b : 0 <= u1 < 2 ^ 384)
    by (rewrite Eu1; unfold FN384_Mul, fmul; pose proof (Z.mod_pos_bound (r_inv * e) BP384_N ltac:(lia)); lia).
  assert (Hu2_b : 0 <= u2 < 2 ^ 384)
    by (rewrite Eu2; unfold FN384_Mul, fmul; pose proof (Z.mod_pos_bound (r_inv * s0) BP384_N ltac:(lia)); lia).
  destruct (ec_twin_mult_384_sound BP384_P bp384_p_prime bp384_p_gt3 bp384_p_odd BP384_A BP384_B bp384_ns_feq
              u1 G384_proj u2 (private_to_public384 d) Hu1_b Hu2_b G384_proj_on_curve HPA_oc) as [_ HQ1_aff].
  rewrite HQ1_aff, HPA_aff, G384_proj_to_aff.
  generalize (FN384_Inv d) (fn384_inv_correct d ltac:(lia)).
  intros d_inv Hdinv.
  rewrite (aff_mul_hom BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B bp384_ns_feq
             u1 u2 d_inv G384_aff G384_on_curve).
  rewrite (aff_mul_mod_order BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B bp384_ns_feq
             BP384_N (u1 + u2 * d_inv) G384_aff G384_on_curve ltac:(lia) G384_order_n).
  (* Modular scalar algebra in F_{BP384_N}: (u1 + u2 * d^-1) mod BP384_N = k *)
  assert (Hs_dinv : (s0 * d_inv) mod BP384_N = (k * r0 - e) mod BP384_N).
  { rewrite Es0. unfold FN384_Mul, FN384_Sub, fmul, fsub.
    rewrite Zmult_mod_idemp_l.
    rewrite <- Z.mul_assoc, Z.mul_mod by lia.
    rewrite Hdinv, Z.mul_1_r, !Z.mod_mod by lia.
    rewrite Zminus_mod_idemp_l. reflexivity. }
  assert (Hcomb : (u1 + u2 * d_inv) mod BP384_N = k).
  { rewrite Eu1, Eu2. unfold FN384_Mul, fmul.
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
  rewrite G384_proj_to_aff in HQ_aff.
  rewrite <- HQ_aff, EQ, <- Er0. apply Z.eqb_refl.
Qed.

Theorem ecgdsa384_sign_ct_verify_sound : forall h d k r s,
  1 <= d < BP384_N -> 1 <= k < BP384_N ->
  ecgdsa384_sign_ct h d k = Some (r, s) ->
  ecgdsa384_verify h r s (private_to_public384_ct d) = true.
Proof.
  intros h d k r s Hd Hk Hsign.
  rewrite ecgdsa384_sign_ct_equiv in Hsign.
  destruct (private_to_public384_ct_sound d ltac:(lia)) as [HPA_ct_oc _].
  destruct (private_to_public384_sound d ltac:(lia)) as [HPA_std_oc _].
  rewrite (ecgdsa384_verify_proj_compat h r s (private_to_public384_ct d) (private_to_public384 d)
             HPA_ct_oc HPA_std_oc (ecgdsa384_public_key_ct_equiv d ltac:(lia))).
  apply (ecgdsa384_sign_verify_sound h d k r s Hd Hk Hsign).
Qed.

(** ** 5. BSI TR-03111 v2.10 brainpoolP384r1 Known-Answer Tests (KAT1, KAT2, KAT3) *)

Lemma private_to_public384_cert : forall d d_inv px py,
  0 < d < BP384_N -> 0 < d_inv < BP384_N ->
  0 <= px < BP384_P -> 0 <= py < BP384_P ->
  (d * d_inv) mod BP384_N = 1 ->
  bp384_jmul_check d_inv px py = true ->
  proj_to_aff BP384_P (private_to_public384 d) = AffPt px py.
Proof.
  intros d d_inv px py Hd Hdinv Hpx Hpy Hmul Hchk.
  destruct (private_to_public384_sound d Hd) as [_ Haff].
  rewrite Haff.
  rewrite (fn384_inv_unique d d_inv Hd ltac:(lia) Hmul).
  apply bp384_aff_mul_cert; [lia | exact Hpx | exact Hpy | exact Hchk].
Qed.

Lemma ec_mult_naf_384_G_cert : forall k qx qy,
  0 < k < BP384_N -> 0 <= qx < BP384_P -> 0 <= qy < BP384_P ->
  bp384_jmul_check k qx qy = true ->
  proj_to_aff BP384_P (ec_mult_naf_384 BP384_P BP384_A k G384_proj) = AffPt qx qy.
Proof.
  intros k qx qy Hk Hqx Hqy Hchk.
  pose proof bp384_n_lt_2_384 as Hnlt.
  destruct (ec_mult_naf_384_sound BP384_P bp384_p_prime bp384_p_gt3 bp384_p_odd BP384_A BP384_B bp384_ns_feq
              k G384_proj ltac:(lia) G384_proj_on_curve) as [_ Haff].
  rewrite Haff, G384_proj_to_aff.
  apply bp384_aff_mul_cert; [lia | exact Hqx | exact Hqy | exact Hchk].
Qed.

(* KAT1: "BSI TR-03111 ECGDSA brainpoolP384r1 test vector 1a" (even-Y 0x02, digest < n) *)
Definition KAT1_384_E     : Z := 0x336aefaba8468560b0b193151bf34ea6ba3951d7f930027b8799d09bc37d99b79d75c3b812bb26efbd41f3ea22d8223a.
Definition KAT1_384_D     : Z := 0x028427a6a57a4f2469d6c284ca8e3b4e17608413194ed4832a4871d6ced56dded28f6453632dab0f66316ba2d471780f.
Definition KAT1_384_D_INV : Z := 0x2d6fa781481d3da75a2d5985804a30c74de10dda06ac873c2b49738d2be0e0cd790d1513c68b5f17e76f115e49e957f9.
Definition KAT1_384_K     : Z := 0x6330fc266d53ef49c1fd63ac3afb51c8be3ee6ab8caecdb9030dd048c231bfb70a36c8bb2f406d51dc9955d50d14d7cb.
Definition KAT1_384_R     : Z := 0x67cb02a0a55d606aa77050972f1b8035da39444ce4d64987acd474b613e73e3c78ed7019084467e5655f4071902ca95d.
Definition KAT1_384_S     : Z := 0x6be0518397f3dffd766f5b8d7374a2c75831765b338863720ce0fa1186e955f59e06ca065477c44a4b1a9e25d84a5a42.
Definition KAT1_384_PX    : Z := 0x0f05896e52101626d3df91d2de4b1308da0aa93727c35ceb357c1e32f15a9d0438f1b6f151522192f053e3f0be22e167.
Definition KAT1_384_PY    : Z := 0x12f25d9f4ec10a6b0e05e7e481f6f8bede2741a088ae315997aac6337f55b5100db9fcb13fc7e63f3a11c85675501bda.
Definition KAT1_384_QX    : Z := 0x67cb02a0a55d606aa77050972f1b8035da39444ce4d64987acd474b613e73e3c78ed7019084467e5655f4071902ca95d.
Definition KAT1_384_QY    : Z := 0x2be93bbd721d478be6e98317542eb0f57454266ba9c8194f0a123420da0df99cc744f4a6c52ca9c2c2135fa6ecb40729.

Theorem kat1_bp384_pubkey :
  proj_to_aff BP384_P (private_to_public384 KAT1_384_D) = AffPt KAT1_384_PX KAT1_384_PY.
Proof.
  apply (private_to_public384_cert KAT1_384_D KAT1_384_D_INV KAT1_384_PX KAT1_384_PY);
    [unfold KAT1_384_D, BP384_N; lia
    | unfold KAT1_384_D_INV, BP384_N; lia
    | unfold KAT1_384_PX, BP384_P; lia
    | unfold KAT1_384_PY, BP384_P; lia
    | vm_cast_no_check (eq_refl 1)
    | vm_cast_no_check (eq_refl true)].
Qed.

Theorem kat1_bp384_pubkey_ct :
  proj_to_aff BP384_P (private_to_public384_ct KAT1_384_D) = AffPt KAT1_384_PX KAT1_384_PY.
Proof.
  rewrite (ecgdsa384_public_key_ct_equiv KAT1_384_D
    ltac:(split; [unfold KAT1_384_D; lia | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)])).
  exact kat1_bp384_pubkey.
Qed.

Lemma kat1_bp384_kG :
  proj_to_aff BP384_P (ec_mult_naf_384 BP384_P BP384_A KAT1_384_K G384_proj) = AffPt KAT1_384_QX KAT1_384_QY.
Proof.
  apply ec_mult_naf_384_G_cert;
    [unfold KAT1_384_K, BP384_N; lia
    | unfold KAT1_384_QX, BP384_P; lia
    | unfold KAT1_384_QY, BP384_P; lia
    | vm_cast_no_check (eq_refl true)].
Qed.

Theorem kat1_bp384_sign :
  ecgdsa384_sign KAT1_384_E KAT1_384_D KAT1_384_K = Some (KAT1_384_R, KAT1_384_S).
Proof.
  unfold ecgdsa384_sign. cbv zeta. rewrite kat1_bp384_kG.
  vm_cast_no_check (eq_refl (Some (KAT1_384_R, KAT1_384_S))).
Qed.

Theorem kat1_bp384_sign_ct :
  ecgdsa384_sign_ct KAT1_384_E KAT1_384_D KAT1_384_K = Some (KAT1_384_R, KAT1_384_S).
Proof.
  rewrite ecgdsa384_sign_ct_equiv. exact kat1_bp384_sign.
Qed.

Theorem kat1_bp384_verify :
  ecgdsa384_verify KAT1_384_E KAT1_384_R KAT1_384_S (private_to_public384 KAT1_384_D) = true.
Proof.
  apply (ecgdsa384_sign_verify_sound KAT1_384_E KAT1_384_D KAT1_384_K KAT1_384_R KAT1_384_S).
  - split; [unfold KAT1_384_D; lia | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)].
  - split; [unfold KAT1_384_K; lia | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)].
  - exact kat1_bp384_sign.
Qed.

(* KAT2: "BSI TR-03111 ECGDSA brainpoolP384r1 test vector 2" (odd-Y 0x03, digest < n) *)
Definition KAT2_384_E     : Z := 0x0d6d794cbac9b8f6076ca4f157aeacd12e8aef8fe293d88e6d823dc7b8a4b397a12d66527ffad71f1fba2d0275b495c1.
Definition KAT2_384_D     : Z := 0x0bbf05417be3277d65bdb007927e363c4c40ae4f2bda400def104f3c478fd5390840eae82f39b7c2dd54a1d423fe77ad.
Definition KAT2_384_D_INV : Z := 0x11dac784ac3db12dd7dbd907b9a135ffc65371a80d03791dbc3e505971a31fa611018140fd5bd9967916f7aa8633ff11.
Definition KAT2_384_K     : Z := 0x4d30ce6fd11409a563b70e50287f9e2d59b1bb0a96fc45f2d7f9aa8299cd17c041d45d6829963e1f0dd33a6d3678f0e9.
Definition KAT2_384_R     : Z := 0x39970742d98653608e5c2c36b9aca2b700582d0e0ac1ebb2c4469de6bad6b8bf25fa23418ba90e8dd84dd312439e4045.
Definition KAT2_384_S     : Z := 0x57dc0489417fabf4b547f56b3aee74c47d62f5caba65d520c8a7bcc3a3d311ba5966858008543898b3597d40604fd2d6.
Definition KAT2_384_PX    : Z := 0x03c0d84136d24df7d03a35766fa26c3507fb0816fd91834cefb6be123cc3f6f1f1a5c978b9062cb161d2af9f71c3bec2.
Definition KAT2_384_PY    : Z := 0x569c0b25c8a492b177b9c023c9f560ee977485112311b5d1cea2c13c8489590976583d384967d29deab43ac648308281.
Definition KAT2_384_QX    : Z := 0x39970742d98653608e5c2c36b9aca2b700582d0e0ac1ebb2c4469de6bad6b8bf25fa23418ba90e8dd84dd312439e4045.
Definition KAT2_384_QY    : Z := 0x1cebfa5317a9db0b875e1e0c54b3b528389261f28240a306712e48712420e6dbd269c37f8b36ef4a546b6476fd3786eb.

Theorem kat2_bp384_pubkey :
  proj_to_aff BP384_P (private_to_public384 KAT2_384_D) = AffPt KAT2_384_PX KAT2_384_PY.
Proof.
  apply (private_to_public384_cert KAT2_384_D KAT2_384_D_INV KAT2_384_PX KAT2_384_PY);
    [unfold KAT2_384_D, BP384_N; lia
    | unfold KAT2_384_D_INV, BP384_N; lia
    | unfold KAT2_384_PX, BP384_P; lia
    | unfold KAT2_384_PY, BP384_P; lia
    | vm_cast_no_check (eq_refl 1)
    | vm_cast_no_check (eq_refl true)].
Qed.

Lemma kat2_bp384_kG :
  proj_to_aff BP384_P (ec_mult_naf_384 BP384_P BP384_A KAT2_384_K G384_proj) = AffPt KAT2_384_QX KAT2_384_QY.
Proof.
  apply ec_mult_naf_384_G_cert;
    [unfold KAT2_384_K, BP384_N; lia
    | unfold KAT2_384_QX, BP384_P; lia
    | unfold KAT2_384_QY, BP384_P; lia
    | vm_cast_no_check (eq_refl true)].
Qed.

Theorem kat2_bp384_sign :
  ecgdsa384_sign KAT2_384_E KAT2_384_D KAT2_384_K = Some (KAT2_384_R, KAT2_384_S).
Proof.
  unfold ecgdsa384_sign. cbv zeta. rewrite kat2_bp384_kG.
  vm_cast_no_check (eq_refl (Some (KAT2_384_R, KAT2_384_S))).
Qed.

Theorem kat2_bp384_verify :
  ecgdsa384_verify KAT2_384_E KAT2_384_R KAT2_384_S (private_to_public384 KAT2_384_D) = true.
Proof.
  apply (ecgdsa384_sign_verify_sound KAT2_384_E KAT2_384_D KAT2_384_K KAT2_384_R KAT2_384_S).
  - split; [unfold KAT2_384_D; lia | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)].
  - split; [unfold KAT2_384_K; lia | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)].
  - exact kat2_bp384_sign.
Qed.

(* KAT3: FIPS 180-4 "abc" exercising e = OS2I(H) mod n reduction (digest >= n) *)
Definition KAT3_384_H_RAW : Z := 0xcb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7.
Definition KAT3_384_E     : Z := 0x3e4756bca26af163a642cdeb49e00e2811fcc1a1218a7aaffb74f1ed97fb3645b14b507c366809131d32ba9e4bc3c042.
Definition KAT3_384_D     : Z := 0x52baa0a1f7082f9875559ba185e00e242c9343ee8a12716b85f8e789974fe62c45170f0f445af4e4b921528840fd564f.
Definition KAT3_384_D_INV : Z := 0x0ede3a5f7c076c23f7feb170a0c5f5ededc9810d303d352c1bbf75e8826ee0774d1e5606d0f54ec25ee5f4ecc02e3e38.
Definition KAT3_384_K     : Z := 0x6e32a2b6445751b750a5d680d1580dbc9c69bed38982b1f22ca3845b590380deafba032dc5cf69bb5ce0d8fa53b04da8.
Definition KAT3_384_R     : Z := 0x87867625f91e8438a987b2b06ca7877be1256739af3cb3aec75119b17899517479898af44b69a13974fae4dd8e41db3d.
Definition KAT3_384_S     : Z := 0x61e074608484d1a48be644304dd0a0dcf7ac8e605a9bc95cd9d04bd8a7247be115bac53bdcf92ba579b25265b79e5aee.
Definition KAT3_384_PX    : Z := 0x8c8710e5c14defd53910289de23a7b9a8e8495e0f7276f133de2b4c1016f224670e0fd7207775a603e5a0ab3e09aa0a0.
Definition KAT3_384_PY    : Z := 0x5518590ce74fe6f0ed56797b1414a8ce08c2ab3571d88b93b801519acd556a9f4539a29dd7e954eb8e75cf85f7dcf2ee.
Definition KAT3_384_QX    : Z := 0x87867625f91e8438a987b2b06ca7877be1256739af3cb3aec75119b17899517479898af44b69a13974fae4dd8e41db3d.
Definition KAT3_384_QY    : Z := 0x531154e26f40b54b49f336726f3ca31a76bc631cd094c7d9720f62c743cf13c19e9ef19705d8f478922631f430ca75ae.

Theorem kat3_bp384_pubkey :
  proj_to_aff BP384_P (private_to_public384 KAT3_384_D) = AffPt KAT3_384_PX KAT3_384_PY.
Proof.
  apply (private_to_public384_cert KAT3_384_D KAT3_384_D_INV KAT3_384_PX KAT3_384_PY);
    [unfold KAT3_384_D, BP384_N; lia
    | unfold KAT3_384_D_INV, BP384_N; lia
    | unfold KAT3_384_PX, BP384_P; lia
    | unfold KAT3_384_PY, BP384_P; lia
    | vm_cast_no_check (eq_refl 1)
    | vm_cast_no_check (eq_refl true)].
Qed.

Lemma kat3_bp384_kG :
  proj_to_aff BP384_P (ec_mult_naf_384 BP384_P BP384_A KAT3_384_K G384_proj) = AffPt KAT3_384_QX KAT3_384_QY.
Proof.
  apply ec_mult_naf_384_G_cert;
    [unfold KAT3_384_K, BP384_N; lia
    | unfold KAT3_384_QX, BP384_P; lia
    | unfold KAT3_384_QY, BP384_P; lia
    | vm_cast_no_check (eq_refl true)].
Qed.

Theorem kat3_bp384_sign :
  ecgdsa384_sign KAT3_384_H_RAW KAT3_384_D KAT3_384_K = Some (KAT3_384_R, KAT3_384_S).
Proof.
  unfold ecgdsa384_sign. cbv zeta. rewrite kat3_bp384_kG.
  vm_cast_no_check (eq_refl (Some (KAT3_384_R, KAT3_384_S))).
Qed.

Theorem kat3_bp384_verify :
  ecgdsa384_verify KAT3_384_H_RAW KAT3_384_R KAT3_384_S (private_to_public384 KAT3_384_D) = true.
Proof.
  apply (ecgdsa384_sign_verify_sound KAT3_384_H_RAW KAT3_384_D KAT3_384_K KAT3_384_R KAT3_384_S).
  - split; [unfold KAT3_384_D; lia | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)].
  - split; [unfold KAT3_384_K; lia | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)].
  - exact kat3_bp384_sign.
Qed.
