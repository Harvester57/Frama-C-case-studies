(** * Concrete Negative-Witness Theorems for BSI TR-03111 ECGDSA over brainpoolP384r1
 *
 * Track B (Rocq 9.2, zero axioms, zero Admitted, zero classical logic).
 *
 * Demonstrates via 8 concrete counterexamples that each specification guard,
 * domain parameter, and signing formula sign is genuinely load-bearing:
 *   1. negative_witness_bp384_r_zero_rejected        : r = 0 is rejected by ecgdsa384_verify
 *   2. negative_witness_bp384_s_zero_rejected        : s = 0 is rejected by ecgdsa384_verify
 *   3. negative_witness_bp384_r_ge_n_rejected        : r >= BP384_N is rejected by ecgdsa384_verify
 *   4. negative_witness_bp384_s_ge_n_rejected        : s >= BP384_N is rejected (yet accepted if bounds check is omitted)
 *   5. negative_witness_bp384_d_zero_keygen_rejected : d = 0 is rejected by keygen (std & CT) and sign
 *   6. negative_witness_bp384_wrong_a_minus3         : substituting a = -3 (mod p) breaks G384 on-curve and [2]G384
 *   7. negative_witness_bp384_swapped_sign_plus_e    : using (k*r + e)*d instead of (k*r - e)*d fails verification
 *   8. negative_witness_bp384_tampered_sig_rejected  : tampering KAT1_384_S -> KAT1_384_S + 1 or KAT1_384_R + 1 fails verification
 *)

From Stdlib Require Import ZArith Bool List Lia.
From BP256Verified Require Import BP256Prime BP384Prime EcGroupLaw EcJacobian BP384EcgdsaProof.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. r = 0 Rejected *)

Theorem negative_witness_bp384_r_zero_rejected :
  ecgdsa384_verify KAT1_384_E 0 KAT1_384_S (private_to_public384 KAT1_384_D) = false.
Proof.
  unfold ecgdsa384_verify. reflexivity.
Qed.

(** ** 2. s = 0 Rejected *)

Theorem negative_witness_bp384_s_zero_rejected :
  ecgdsa384_verify KAT1_384_E KAT1_384_R 0 (private_to_public384 KAT1_384_D) = false.
Proof.
  unfold ecgdsa384_verify.
  assert (Hbf : andb (andb (Z.ltb 0 KAT1_384_R) (Z.ltb KAT1_384_R BP384_N))
                     (andb (Z.ltb 0 0) (Z.ltb 0 BP384_N)) = false)
    by (vm_cast_no_check (eq_refl false)).
  rewrite Hbf. reflexivity.
Qed.

(** ** 3. r >= BP384_N Rejected *)

Theorem negative_witness_bp384_r_ge_n_rejected :
  ecgdsa384_verify KAT1_384_E (KAT1_384_R + BP384_N) KAT1_384_S (private_to_public384 KAT1_384_D) = false /\
  ecgdsa384_verify KAT1_384_E BP384_N KAT1_384_S (private_to_public384 KAT1_384_D) = false.
Proof.
  split; unfold ecgdsa384_verify.
  - assert (Hbf : andb (andb (Z.ltb 0 (KAT1_384_R + BP384_N)) (Z.ltb (KAT1_384_R + BP384_N) BP384_N))
                       (andb (Z.ltb 0 KAT1_384_S) (Z.ltb KAT1_384_S BP384_N)) = false)
      by (vm_cast_no_check (eq_refl false)).
    rewrite Hbf. reflexivity.
  - assert (Hbf : andb (andb (Z.ltb 0 BP384_N) (Z.ltb BP384_N BP384_N))
                       (andb (Z.ltb 0 KAT1_384_S) (Z.ltb KAT1_384_S BP384_N)) = false)
      by (vm_cast_no_check (eq_refl false)).
    rewrite Hbf. reflexivity.
Qed.

(** ** 4. s >= BP384_N Rejected (and Accepted if Bounds Check Is Omitted) *)

Definition ecgdsa384_verify_unchecked_bounds (h r s : Z) (PA : proj_pt) : bool :=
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
    end.

Lemma fn384_mul_add_n_r : forall u s,
  FN384_Mul u (s + BP384_N) = FN384_Mul u s.
Proof.
  intros u s. unfold FN384_Mul, fmul.
  pose proof bp384_n_pos as Hnpos.
  replace (u * (s + BP384_N)) with (u * s + u * BP384_N) by ring.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma ecgdsa384_verify_eq_unchecked : forall h r s PA,
  andb (andb (Z.ltb 0 r) (Z.ltb r BP384_N)) (andb (Z.ltb 0 s) (Z.ltb s BP384_N)) = true ->
  ecgdsa384_verify h r s PA = ecgdsa384_verify_unchecked_bounds h r s PA.
Proof.
  intros h r s PA Hb. unfold ecgdsa384_verify, ecgdsa384_verify_unchecked_bounds.
  rewrite Hb. reflexivity.
Qed.

Lemma ecgdsa384_verify_unchecked_add_n : forall h r s PA,
  ecgdsa384_verify_unchecked_bounds h r (s + BP384_N) PA =
  ecgdsa384_verify_unchecked_bounds h r s PA.
Proof.
  intros h r s PA. unfold ecgdsa384_verify_unchecked_bounds.
  rewrite fn384_mul_add_n_r. reflexivity.
Qed.

Theorem negative_witness_bp384_s_ge_n_rejected :
  let PA := private_to_public384 KAT1_384_D in
  let s_bad := KAT1_384_S + BP384_N in
  ecgdsa384_verify_unchecked_bounds KAT1_384_E KAT1_384_R s_bad PA = true /\
  ecgdsa384_verify KAT1_384_E KAT1_384_R s_bad PA = false /\
  ecgdsa384_verify KAT1_384_E KAT1_384_R BP384_N PA = false.
Proof.
  cbv zeta.
  split.
  - rewrite ecgdsa384_verify_unchecked_add_n.
    rewrite <- ecgdsa384_verify_eq_unchecked by (vm_cast_no_check (eq_refl true)).
    exact kat1_bp384_verify.
  - split; unfold ecgdsa384_verify.
    + assert (Hbf : andb (andb (Z.ltb 0 KAT1_384_R) (Z.ltb KAT1_384_R BP384_N))
                         (andb (Z.ltb 0 (KAT1_384_S + BP384_N)) (Z.ltb (KAT1_384_S + BP384_N) BP384_N)) = false)
        by (vm_cast_no_check (eq_refl false)).
      rewrite Hbf. reflexivity.
    + assert (Hbf : andb (andb (Z.ltb 0 KAT1_384_R) (Z.ltb KAT1_384_R BP384_N))
                         (andb (Z.ltb 0 BP384_N) (Z.ltb BP384_N BP384_N)) = false)
        by (vm_cast_no_check (eq_refl false)).
      rewrite Hbf. reflexivity.
Qed.

(** ** 5. d = 0 Keygen and Sign Rejected *)

Theorem negative_witness_bp384_d_zero_keygen_rejected :
  ecgdsa384_public_key 0 = None /\
  ecgdsa384_public_key_ct 0 = None /\
  ecgdsa384_sign KAT1_384_E 0 KAT1_384_K = None /\
  ecgdsa384_sign_ct KAT1_384_E 0 KAT1_384_K = None.
Proof.
  repeat split; reflexivity.
Qed.

(** ** 6. Wrong Curve Parameter a = -3 (mod p) Instead of BP384_A *)

Definition aff_pt_eqb384 (P Q : aff_pt) : bool :=
  match P, Q with
  | AffInf, AffInf => true
  | AffPt x1 y1, AffPt x2 y2 => andb (Z.eqb x1 x2) (Z.eqb y1 y2)
  | _, _ => false
  end.

Lemma aff_pt_eqb384_refl : forall P, aff_pt_eqb384 P P = true.
Proof. intros [| x y]; simpl; [reflexivity | rewrite !Z.eqb_refl; reflexivity]. Qed.

Theorem negative_witness_bp384_wrong_a_minus3 :
  ~ on_curve BP384_P (BP384_P - 3) BP384_B G384_aff /\
  proj_to_aff BP384_P (ec_jdouble BP384_P (BP384_P - 3) G384_proj) <>
    aff_add BP384_P BP384_A G384_aff G384_aff.
Proof.
  split.
  - unfold on_curve, G384_aff. intros [_ [_ Heq]].
    assert (Hne : Z.eqb (fsqr BP384_P BP384_GY) (curve_rhs BP384_P (BP384_P - 3) BP384_B BP384_GX) = false)
      by (vm_cast_no_check (eq_refl false)).
    rewrite Heq, Z.eqb_refl in Hne. discriminate.
  - intro H.
    assert (Hne : aff_pt_eqb384 (proj_to_aff BP384_P (ec_jdouble BP384_P (BP384_P - 3) G384_proj))
                                (aff_add BP384_P BP384_A G384_aff G384_aff) = false)
      by (vm_cast_no_check (eq_refl false)).
    rewrite H, aff_pt_eqb384_refl in Hne. discriminate.
Qed.

(** ** Algebraic Rejection Helpers for Witnesses 7 & 8 *)

Definition KAT1_384_R_INV : Z :=
  0x89e7cf66706bd985cf1737378fdfe5f932a65b219ebc0d735e706c64d9feec0a6a48ca7a54597c46e8d92650b5398bff.

Lemma mod_bp384_n_unique_x : forall x r,
  0 <= x < BP384_P ->
  0 <= r < BP384_N ->
  BP384_P <= r + BP384_N ->
  x mod BP384_N = r ->
  x = r.
Proof.
  intros x r Hx Hr Hge Hmod.
  pose proof bp384_n_pos as Hnpos.
  pose proof (Z.div_mod x BP384_N ltac:(lia)) as Hdm.
  rewrite Hmod in Hdm.
  assert (Hq : x / BP384_N >= 0) by (pose proof (Z.div_pos x BP384_N ltac:(lia) ltac:(lia)); lia).
  assert (Hq0 : x / BP384_N = 0).
  { destruct (Z_le_gt_dec 1 (x / BP384_N)) as [H1 | H0]; [| lia].
    assert (Hmul : BP384_N * 1 <= BP384_N * (x / BP384_N)) by (apply Z.mul_le_mono_nonneg_l; lia).
    lia. }
  lia.
Qed.

Lemma ecgdsa384_verify_false_same_r_kat1 : forall s_bad,
  0 < s_bad < BP384_N ->
  let k_bad := (FN384_Mul KAT1_384_R_INV (KAT1_384_E mod BP384_N) +
                FN384_Mul KAT1_384_R_INV s_bad * KAT1_384_D_INV) mod BP384_N in
  (k_bad - KAT1_384_K) mod BP384_N <> 0 ->
  (k_bad + KAT1_384_K) mod BP384_N <> 0 ->
  ecgdsa384_verify KAT1_384_E KAT1_384_R s_bad (private_to_public384 KAT1_384_D) = false.
Proof.
  intros s_bad Hs k_bad Hne_sub Hne_add.
  pose proof bp384_n_pos as Hnpos. pose proof bp384_n_lt_2_384 as Hnlt.
  assert (HD_b : 0 < KAT1_384_D < BP384_N) by (unfold KAT1_384_D, BP384_N; lia).
  assert (HK_b : 0 < KAT1_384_K < BP384_N) by (unfold KAT1_384_K, BP384_N; lia).
  assert (HR_b : 0 < KAT1_384_R < BP384_N) by (unfold KAT1_384_R, BP384_N; lia).
  assert (HR_inv_eq : FN384_Inv KAT1_384_R = KAT1_384_R_INV).
  { apply fn384_inv_unique;
      [exact HR_b | unfold KAT1_384_R_INV, BP384_N; lia | vm_cast_no_check (eq_refl 1)]. }
  assert (HD_inv_eq : FN384_Inv KAT1_384_D = KAT1_384_D_INV).
  { apply fn384_inv_unique;
      [exact HD_b | unfold KAT1_384_D_INV, BP384_N; lia | vm_cast_no_check (eq_refl 1)]. }
  generalize (private_to_public384 KAT1_384_D) (private_to_public384_sound KAT1_384_D HD_b).
  intros PA [HPA_oc HPA_aff].
  rewrite HD_inv_eq in HPA_aff.
  destruct (ecgdsa384_verify KAT1_384_E KAT1_384_R s_bad PA) eqn:Hv;
    [exfalso | reflexivity].
  unfold ecgdsa384_verify in Hv.
  destruct (andb (andb (Z.ltb 0 KAT1_384_R) (Z.ltb KAT1_384_R BP384_N))
                 (andb (Z.ltb 0 s_bad) (Z.ltb s_bad BP384_N))); [| discriminate].
  destruct (Z.eqb (pz PA) 0); [discriminate |].
  cbv zeta in Hv.
  rewrite HR_inv_eq in Hv.
  set (u1 := FN384_Mul KAT1_384_R_INV (KAT1_384_E mod BP384_N)) in *.
  set (u2 := FN384_Mul KAT1_384_R_INV s_bad) in *.
  assert (Hu1_b : 0 <= u1 < 2 ^ 384)
    by (unfold u1, FN384_Mul, fmul; pose proof (Z.mod_pos_bound (KAT1_384_R_INV * (KAT1_384_E mod BP384_N)) BP384_N ltac:(lia)); lia).
  assert (Hu2_b : 0 <= u2 < 2 ^ 384)
    by (unfold u2, FN384_Mul, fmul; pose proof (Z.mod_pos_bound (KAT1_384_R_INV * s_bad) BP384_N ltac:(lia)); lia).
  destruct (ec_twin_mult_384_sound BP384_P bp384_p_prime bp384_p_gt3 bp384_p_odd BP384_A BP384_B bp384_ns_feq
              u1 G384_proj u2 PA Hu1_b Hu2_b G384_proj_on_curve HPA_oc)
    as [HQ_oc HQ_aff].
  rewrite HQ_aff, HPA_aff, G384_proj_to_aff in Hv.
  rewrite (aff_mul_hom BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B bp384_ns_feq
             u1 u2 KAT1_384_D_INV G384_aff G384_on_curve) in Hv.
  rewrite (aff_mul_mod_order BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B bp384_ns_feq
             BP384_N (u1 + u2 * KAT1_384_D_INV) G384_aff G384_on_curve ltac:(lia) G384_order_n) in Hv.
  replace ((u1 + u2 * KAT1_384_D_INV) mod BP384_N) with k_bad in Hv by reflexivity.
  clearbody k_bad. clear HQ_oc HQ_aff Hu1_b Hu2_b u1 u2.
  destruct (aff_mul BP384_P BP384_A k_bad G384_aff) as [| x1 y1] eqn:Ekbad; [discriminate |].
  apply Z.eqb_eq in Hv.
  assert (Hkbad_cur : on_curve BP384_P BP384_A BP384_B (AffPt x1 y1)).
  { rewrite <- Ekbad. apply (aff_mul_on_curve BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B); exact G384_on_curve. }
  assert (Hx1_eq : x1 = KAT1_384_R).
  { destruct Hkbad_cur as [Hx1_b _].
    apply mod_bp384_n_unique_x; [exact Hx1_b | lia | unfold BP384_P, KAT1_384_R, BP384_N; lia | exact Hv]. }
  subst x1.
  assert (HkG_aff : aff_mul BP384_P BP384_A KAT1_384_K G384_aff = AffPt KAT1_384_R KAT1_384_QY).
  { destruct (ec_mult_naf_384_sound BP384_P bp384_p_prime bp384_p_gt3 bp384_p_odd BP384_A BP384_B bp384_ns_feq
                KAT1_384_K G384_proj ltac:(lia) G384_proj_on_curve) as [_ Haff].
    rewrite G384_proj_to_aff in Haff. rewrite <- Haff.
    exact kat1_bp384_kG. }
  assert (HkG_cur : on_curve BP384_P BP384_A BP384_B (AffPt KAT1_384_R KAT1_384_QY)).
  { rewrite <- HkG_aff. apply (aff_mul_on_curve BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B); exact G384_on_curve. }
  destruct (same_x_y_cases BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B KAT1_384_R y1 KAT1_384_QY Hkbad_cur HkG_cur)
    as [Hy_eq | Hy_opp].
  - subst y1.
    assert (Hinf : aff_mul BP384_P BP384_A ((k_bad - KAT1_384_K) mod BP384_N) G384_aff = AffInf).
    { rewrite <- (aff_mul_mod_order BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B bp384_ns_feq
                    BP384_N (k_bad - KAT1_384_K) G384_aff G384_on_curve ltac:(lia) G384_order_n).
      rewrite (aff_mul_sub BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B bp384_ns_feq
                 k_bad KAT1_384_K G384_aff G384_on_curve).
      rewrite Ekbad, HkG_aff.
      apply (aff_add_inv_r BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B _ HkG_cur). }
    pose proof (Z.mod_pos_bound (k_bad - KAT1_384_K) BP384_N ltac:(lia)) as Hb.
    exact (G384_mul_nonzero_not_inf ((k_bad - KAT1_384_K) mod BP384_N) ltac:(lia) Hinf).
  - assert (Hinf : aff_mul BP384_P BP384_A ((k_bad + KAT1_384_K) mod BP384_N) G384_aff = AffInf).
    { rewrite <- (aff_mul_mod_order BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B bp384_ns_feq
                    BP384_N (k_bad + KAT1_384_K) G384_aff G384_on_curve ltac:(lia) G384_order_n).
      rewrite (aff_mul_add BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B bp384_ns_feq
                 k_bad KAT1_384_K G384_aff G384_on_curve).
      rewrite Ekbad, HkG_aff, Hy_opp.
      change (AffPt KAT1_384_R (fneg BP384_P KAT1_384_QY)) with (aff_neg BP384_P (AffPt KAT1_384_R KAT1_384_QY)).
      apply (aff_add_inv_l BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B _ HkG_cur). }
    pose proof (Z.mod_pos_bound (k_bad + KAT1_384_K) BP384_N ltac:(lia)) as Hb.
    exact (G384_mul_nonzero_not_inf ((k_bad + KAT1_384_K) mod BP384_N) ltac:(lia) Hinf).
Qed.

Lemma ecgdsa384_verify_false_nonresidue_r : forall h r s PA,
  proj_on_curve BP384_P BP384_A BP384_B PA ->
  0 < r < BP384_N ->
  BP384_P <= r + BP384_N ->
  zpow_mod (curve_rhs BP384_P BP384_A BP384_B r) ((BP384_P - 1) / 2) BP384_P = BP384_P - 1 ->
  ecgdsa384_verify h r s PA = false.
Proof.
  intros h r s PA HPA Hr Hge Hleg.
  destruct (ecgdsa384_verify h r s PA) eqn:Hv; [exfalso | reflexivity].
  pose proof bp384_n_pos as Hnpos. pose proof bp384_n_lt_2_384 as Hnlt.
  pose proof bp384_p_gt3 as Hp3.
  unfold ecgdsa384_verify in Hv.
  destruct (andb (andb (Z.ltb 0 r) (Z.ltb r BP384_N))
                 (andb (Z.ltb 0 s) (Z.ltb s BP384_N))); [| discriminate].
  destruct (Z.eqb (pz PA) 0); [discriminate |].
  cbv zeta in Hv.
  revert Hv. generalize (FN384_Inv r). intros r_inv Hv.
  set (u1 := FN384_Mul r_inv (h mod BP384_N)) in *.
  set (u2 := FN384_Mul r_inv s) in *.
  assert (Hu1_b : 0 <= u1 < 2 ^ 384)
    by (unfold u1, FN384_Mul, fmul; pose proof (Z.mod_pos_bound (r_inv * (h mod BP384_N)) BP384_N ltac:(lia)); lia).
  assert (Hu2_b : 0 <= u2 < 2 ^ 384)
    by (unfold u2, FN384_Mul, fmul; pose proof (Z.mod_pos_bound (r_inv * s) BP384_N ltac:(lia)); lia).
  destruct (ec_twin_mult_384_sound BP384_P bp384_p_prime bp384_p_gt3 bp384_p_odd BP384_A BP384_B bp384_ns_feq
              u1 G384_proj u2 PA Hu1_b Hu2_b G384_proj_on_curve HPA) as [HQ_oc _].
  pose proof (proj_to_aff_on_curve BP384_P bp384_p_prime bp384_p_gt3 BP384_A BP384_B _ HQ_oc) as Haff_cur.
  set (Qaff := proj_to_aff BP384_P (ec_twin_mult_384 BP384_P BP384_A u1 G384_proj u2 PA)) in Hv, Haff_cur.
  clearbody Qaff. clear HQ_oc Hu1_b Hu2_b u1 u2.
  destruct Qaff as [| x1 y1]; [discriminate |].
  apply Z.eqb_eq in Hv.
  destruct Haff_cur as [Hx1_b [Hy1_b Hcur]].
  assert (Hx1_eq : x1 = r) by (apply mod_bp384_n_unique_x; lia || exact Hv).
  subst x1.
  assert (Hhalf_pos : 0 < (BP384_P - 1) / 2) by (apply Z.div_str_pos; unfold BP384_P; lia).
  assert (Hy1_nz : y1 <> 0).
  { intro Hy0. subst y1.
    unfold fsqr in Hcur. rewrite Z.mul_0_l, Z.mod_0_l in Hcur by lia.
    rewrite <- Hcur in Hleg.
    rewrite zpow_mod_spec in Hleg by lia.
    rewrite Z.pow_0_l in Hleg by lia.
    rewrite Z.mod_0_l in Hleg by lia.
    lia. }
  rewrite zpow_mod_spec in Hleg by lia.
  rewrite <- Hcur in Hleg. unfold fsqr in Hleg.
  rewrite zpow_mod_base_compat in Hleg by lia.
  replace (y1 * y1) with (y1 ^ 2) in Hleg by (change (y1 ^ 2) with (y1 * (y1 * 1)); ring).
  rewrite <- Z.pow_mul_r in Hleg by lia.
  assert (Hexp : 2 * ((BP384_P - 1) / 2) = BP384_P - 1) by (unfold BP384_P; vm_compute; reflexivity).
  rewrite Hexp in Hleg.
  rewrite (fermat_little_theorem BP384_P y1 bp384_p_prime ltac:(lia)) in Hleg.
  lia.
Qed.

(** ** 7. Swapped Sign (+e Instead of -e) in ECGDSA Signing Fails Verification *)

Definition ecgdsa384_sign_plus_e_bug (h d k : Z) : option (Z * Z) :=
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
          (* BUG: FN384_Add instead of FN384_Sub in s = (k*r - e)*d mod n *)
          let s := FN384_Mul (FN384_Add (FN384_Mul k r) e) d in
          if Z.eqb s 0 then None
          else Some (r, s)
    end.

Definition KAT1_384_S_PLUS_E : Z := FN384_Mul (FN384_Add (FN384_Mul KAT1_384_K KAT1_384_R) KAT1_384_E) KAT1_384_D.

Theorem negative_witness_bp384_swapped_sign_plus_e :
  ecgdsa384_sign_plus_e_bug KAT1_384_E KAT1_384_D KAT1_384_K = Some (KAT1_384_R, KAT1_384_S_PLUS_E) /\
  ecgdsa384_verify KAT1_384_E KAT1_384_R KAT1_384_S_PLUS_E (private_to_public384 KAT1_384_D) = false.
Proof.
  split.
  - unfold ecgdsa384_sign_plus_e_bug. cbv zeta. rewrite kat1_bp384_kG.
    vm_cast_no_check (eq_refl (Some (KAT1_384_R, KAT1_384_S_PLUS_E))).
  - apply ecgdsa384_verify_false_same_r_kat1;
      [split; apply Z.ltb_lt; vm_cast_no_check (eq_refl true)
      | intro H; vm_compute in H; discriminate
      | intro H; vm_compute in H; discriminate].
Qed.

(** ** 8. Tampered Signature Fails Verification *)

Theorem negative_witness_bp384_tampered_sig_rejected :
  ecgdsa384_verify KAT1_384_E KAT1_384_R (KAT1_384_S + 1) (private_to_public384 KAT1_384_D) = false /\
  ecgdsa384_verify KAT1_384_E (KAT1_384_R + 1) KAT1_384_S (private_to_public384 KAT1_384_D) = false.
Proof.
  split.
  - apply ecgdsa384_verify_false_same_r_kat1;
      [split; apply Z.ltb_lt; vm_cast_no_check (eq_refl true)
      | intro H; vm_compute in H; discriminate
      | intro H; vm_compute in H; discriminate].
  - apply ecgdsa384_verify_false_nonresidue_r;
      [apply (proj1 (private_to_public384_sound KAT1_384_D ltac:(unfold KAT1_384_D, BP384_N; lia)))
      | unfold KAT1_384_R, BP384_N; lia
      | unfold BP384_P, KAT1_384_R, BP384_N; lia
      | vm_cast_no_check (eq_refl (BP384_P - 1))].
Qed.
