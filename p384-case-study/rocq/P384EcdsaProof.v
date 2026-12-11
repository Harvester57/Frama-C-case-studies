(** * NIST P-384 ECDSA Soundness, Constant-Time Equivalence, Point Compression, and Foundation KATs
 *
 * Track B (Rocq 9.2, zero axioms, zero Admitted, zero classical logic).
 *
 * Proves:
 *   - Generator order theorem G_order_n: [N384]G = O
 *   - Universal SEC 1 compression/decompression round-trip decompress_correct
 *   - Universal CT equivalence ecdsa_public_key_ct_equiv and ecdsa_sign_ct_equiv
 *   - Universal FIPS 186-5 ECDSA sign-verify soundness:
 *       ecdsa_sign_verify_sound and ecdsa_sign_ct_verify_sound
 *   - Concrete NSA Foundation tests/p384.cry KAT theorems:
 *       foundation_p384_pubkey, foundation_p384_pubkey_ct,
 *       foundation_p384_sign, foundation_p384_sign_ct, foundation_p384_verify
 *)

From Stdlib Require Import ZArith Znumtheory Bool List Lia.
From P384Verified Require Import P384Prime EcGroupLaw EcJacobian.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. NIST P-384 Curve Instantiation and Generator Order *)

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
Proof. unfold N384. apply Z.ltb_lt. vm_compute. reflexivity. Qed.

Lemma n384_pos : 0 < N384.
Proof. unfold N384. lia. Qed.

Definition G_aff  : aff_pt  := AffPt GX384 GY384.
Definition G_proj : proj_pt := mkProj GX384 GY384 1.

Theorem G_on_curve : on_curve P384 B384 G_aff.
Proof.
  unfold G_aff, on_curve, curve_rhs. exact G_on_curve_eq.
Qed.

Theorem G_proj_on_curve : proj_on_curve P384 B384 G_proj.
Proof.
  change G_proj with (ec_projectify G_aff).
  apply (ec_projectify_sound P384 p384_prime p384_gt3 B384 G_aff G_on_curve).
Qed.

Lemma G_proj_to_aff : proj_to_aff P384 G_proj = G_aff.
Proof.
  change G_proj with (ec_projectify G_aff).
  apply (ec_projectify_sound P384 p384_prime p384_gt3 B384 G_aff G_on_curve).
Qed.

Theorem G_order_n : aff_mul P384 N384 G_aff = AffInf.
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

(** ** 2. SEC 1 Point Compression and Decompression (Routines 2.2.3 & 2.2.4) *)

Definition ec_compress (P : aff_pt) : option (Z * Z) :=
  match P with
  | AffInf => None
  | AffPt x y => Some (2 + (y mod 2), x)
  end.

Definition ec_decompress (tag x_raw : Z) : option aff_pt :=
  if orb (Z.eqb tag 2) (Z.eqb tag 3) then
    let rx := x_raw mod P384 in
    let t0 := curve_rhs P384 B384 rx in
    let t1 := FP_ModSqrt t0 in
    if Z.eqb (FP_Sqr t1) t0 then
      let y := if Z.eqb (t1 mod 2) (tag mod 2) then t1 else fneg P384 t1 in
      Some (AffPt rx y)
    else None
  else None.

Theorem decompress_correct : forall x y,
  on_curve P384 B384 (AffPt x y) ->
  ec_decompress (2 + (y mod 2)) x = Some (AffPt x y).
Proof.
  intros x y [Hx [Hy Hcur]].
  unfold ec_decompress.
  pose proof (Z.mod_pos_bound y 2 ltac:(lia)) as Hy2.
  assert (Htag : orb (Z.eqb (2 + y mod 2) 2) (Z.eqb (2 + y mod 2) 3) = true).
  { assert (Hc : y mod 2 = 0 \/ y mod 2 = 1) by lia. destruct Hc as [H0 | H0]; rewrite H0; reflexivity. }
  rewrite Htag, (Z.mod_small x P384 Hx).
  assert (Hcur' : curve_rhs P384 B384 x = FP_Sqr y) by (symmetry; exact Hcur).
  assert (Hsq_b : 0 <= FP_Sqr y < P384) by (unfold FP_Sqr, fsqr; apply Z.mod_pos_bound; unfold P384; lia).
  assert (Ht1_sq : FP_Sqr (FP_ModSqrt (FP_Sqr y)) = FP_Sqr y) by (apply mp_mod_sqrt_correct; exact Hy).
  assert (Ht1_b : 0 <= FP_ModSqrt (FP_Sqr y) < P384).
  { rewrite mp_mod_sqrt_chain_eq_pow by exact Hsq_b. apply Z.mod_pos_bound; unfold P384; lia. }
  assert (Htag_mod : (2 + y mod 2) mod 2 = y mod 2).
  { assert (Hc : y mod 2 = 0 \/ y mod 2 = 1) by lia. destruct Hc as [H0 | H0]; rewrite H0; reflexivity. }
  cbv zeta. rewrite Hcur', Ht1_sq, Z.eqb_refl, Htag_mod.
  generalize (FP_ModSqrt (FP_Sqr y)) Ht1_sq Ht1_b. clear - Hx Hy Hcur' Hy2.
  intros t1 Ht1_sq Ht1_b.
  assert (Hsq_feq : feq P384 (t1 * t1) (y * y)) by (constructor; exact Ht1_sq).
  assert (Hy_nz : y <> 0).
  { intro Hy0. subst y. apply (p384_no2_feq x).
    rewrite <- (feq_curve_rhs P384 p384_prime p384_gt3 B384 x), Hcur'. constructor. reflexivity. }
  assert (Hneg_y : fneg P384 y = P384 - y).
  { unfold fneg. rewrite (Z.mod_small y P384 Hy). destruct (Z.eqb_spec y 0); [lia | reflexivity]. }
  assert (Hneg_parity : (P384 - y) mod 2 <> y mod 2).
  { intro Heq. assert (H1 : (P384 - y) mod 2 = (1 - y mod 2) mod 2) by (rewrite Zminus_mod, p384_odd; reflexivity).
    rewrite H1 in Heq. assert (Hc : y mod 2 = 0 \/ y mod 2 = 1) by lia.
    destruct Hc as [H0 | H0]; rewrite H0 in Heq; discriminate. }
  destruct (feq_sq_eq P384 p384_prime p384_gt3 t1 y Hsq_feq) as [Heq | Hopp].
  - assert (E : t1 = y) by (apply (feq_canon P384); assumption).
    rewrite E, Z.eqb_refl. reflexivity.
  - assert (E : t1 = fneg P384 y).
    { apply (feq_canon P384); [exact Ht1_b | apply (fneg_bounds P384 p384_gt3) | rewrite (feq_fneg P384 p384_gt3); exact Hopp]. }
    rewrite E, Hneg_y.
    destruct (Z.eqb_spec ((P384 - y) mod 2) (y mod 2)) as [Habs | _]; [exfalso; exact (Hneg_parity Habs) |].
    rewrite <- Hneg_y, (fneg_involutive P384 p384_prime p384_gt3 y Hy). reflexivity.
Qed.

(** ** 3. Pre-Hashed FIPS 186-5 ECDSA Specification (Standard & Constant-Time) *)

Definition private_to_public (d : Z) : proj_pt :=
  ec_mult P384 d G_proj.

Definition private_to_public_ct (d : Z) : proj_pt :=
  ec_mult_ct P384 B384 d G_proj.

Definition ecdsa_sign (h d k : Z) : option (Z * Z) :=
  if orb (Z.eqb d 0) (Z.eqb k 0) then None
  else
    let R := ec_mult P384 k G_proj in
    match proj_to_aff P384 R with
    | AffInf => None
    | AffPt rx _ =>
        let r := rx mod N384 in
        if Z.eqb r 0 then None
        else
          let e := h mod N384 in
          let s := FN_Mul (FN_Inv k) (FN_Add e (FN_Mul r d)) in
          if Z.eqb s 0 then None
          else Some (r, s)
    end.

Definition ecdsa_sign_ct (h d k : Z) : option (Z * Z) :=
  if orb (Z.eqb d 0) (Z.eqb k 0) then None
  else
    let R := ec_mult_ct P384 B384 k G_proj in
    match proj_to_aff P384 R with
    | AffInf => None
    | AffPt rx _ =>
        let r := rx mod N384 in
        if Z.eqb r 0 then None
        else
          let e := h mod N384 in
          let s := FN_Mul (FN_Inv k) (FN_Add e (FN_Mul r d)) in
          if Z.eqb s 0 then None
          else Some (r, s)
    end.

Definition ecdsa_verify (h r s : Z) (Q : proj_pt) : bool :=
  if andb (andb (Z.ltb 0 r) (Z.ltb r N384))
          (andb (Z.ltb 0 s) (Z.ltb s N384)) then
    let e := h mod N384 in
    let s_inv := FN_Inv s in
    let u := FN_Mul e s_inv in
    let v := FN_Mul r s_inv in
    let R1 := ec_twin_mult P384 u G_proj v Q in
    match proj_to_aff P384 R1 with
    | AffInf => false
    | AffPt x1 _ => Z.eqb (x1 mod N384) r
    end
  else false.

(** ** 4. Constant-Time Equivalence and Universal ECDSA Sign-Verify Soundness *)

Theorem ecdsa_public_key_ct_equiv : forall d,
  0 <= d < 2 ^ 384 ->
  proj_to_aff P384 (private_to_public_ct d) = proj_to_aff P384 (private_to_public d).
Proof.
  intros d Hd. unfold private_to_public_ct, private_to_public.
  destruct (ec_mult_ct_sound P384 p384_prime p384_gt3 B384 p384_ns_feq p384_no2_feq d G_proj Hd G_proj_on_curve) as [_ Hct].
  destruct (ec_mult_sound P384 p384_prime p384_gt3 p384_odd B384 p384_ns_feq d G_proj Hd G_proj_on_curve) as [_ Hstd].
  congruence.
Qed.

Theorem ecdsa_sign_ct_equiv : forall h d k,
  0 <= k < 2 ^ 384 ->
  ecdsa_sign_ct h d k = ecdsa_sign h d k.
Proof.
  intros h d k Hk. unfold ecdsa_sign_ct, ecdsa_sign.
  destruct (orb (Z.eqb d 0) (Z.eqb k 0)); [reflexivity |].
  pose proof (ecdsa_public_key_ct_equiv k Hk) as Heq.
  unfold private_to_public_ct, private_to_public in Heq.
  cbv zeta. rewrite Heq. reflexivity.
Qed.

Lemma ecdsa_verify_proj_compat : forall h r s Q1 Q2,
  proj_on_curve P384 B384 Q1 ->
  proj_on_curve P384 B384 Q2 ->
  proj_to_aff P384 Q1 = proj_to_aff P384 Q2 ->
  ecdsa_verify h r s Q1 = ecdsa_verify h r s Q2.
Proof.
  intros h r s Q1 Q2 HQ1 HQ2 Heq.
  unfold ecdsa_verify.
  destruct (andb (andb (Z.ltb 0 r) (Z.ltb r N384))
                 (andb (Z.ltb 0 s) (Z.ltb s N384))); [| reflexivity].
  pose proof n384_pos as Hnpos. pose proof n384_lt_2_384 as Hnlt.
  assert (Hu : 0 <= FN_Mul (h mod N384) (FN_Inv s) < 2 ^ 384).
  { unfold FN_Mul, fmul. pose proof (Z.mod_pos_bound ((h mod N384) * FN_Inv s) N384 ltac:(lia)). lia. }
  assert (Hv : 0 <= FN_Mul r (FN_Inv s) < 2 ^ 384).
  { unfold FN_Mul, fmul. pose proof (Z.mod_pos_bound (r * FN_Inv s) N384 ltac:(lia)). lia. }
  destruct (ec_twin_mult_sound P384 p384_prime p384_gt3 p384_odd B384 p384_ns_feq
              _ G_proj _ Q1 Hu Hv G_proj_on_curve HQ1) as [_ H1].
  destruct (ec_twin_mult_sound P384 p384_prime p384_gt3 p384_odd B384 p384_ns_feq
              _ G_proj _ Q2 Hu Hv G_proj_on_curve HQ2) as [_ H2].
  cbv zeta. rewrite H1, H2, Heq. reflexivity.
Qed.

Theorem ecdsa_sign_verify_sound : forall h d k r s,
  1 <= d < N384 -> 1 <= k < N384 ->
  ecdsa_sign h d k = Some (r, s) ->
  ecdsa_verify h r s (private_to_public d) = true.
Proof.
  intros h d k r s Hd Hk Hsign.
  pose proof n384_pos as Hnpos. pose proof n384_lt_2_384 as Hnlt.
  unfold ecdsa_sign in Hsign.
  destruct (Z.eqb_spec d 0); [lia |].
  destruct (Z.eqb_spec k 0); [lia |].
  cbn [orb] in Hsign. cbv zeta in Hsign.
  destruct (proj_to_aff P384 (ec_mult P384 k G_proj)) as [| rx ry] eqn:ER; [discriminate |].
  remember (rx mod N384) as r0 eqn:Er0.
  destruct (Z.eqb_spec r0 0) as [Hr0 | Hrnz]; [discriminate |].
  revert Hsign.
  generalize (FN_Inv k) (fn_inv_correct k ltac:(lia)).
  intros k_inv Hkinv Hsign.
  remember (h mod N384) as e eqn:Ee.
  remember (FN_Mul k_inv (FN_Add e (FN_Mul r0 d))) as s0 eqn:Es0.
  destruct (Z.eqb_spec s0 0) as [Hs0 | Hsnz]; [discriminate |].
  injection Hsign as Er Es. subst r s.
  assert (Hr_bounds : 0 < r0 < N384).
  { pose proof (Z.mod_pos_bound rx N384 ltac:(lia)) as Hb. rewrite <- Er0 in Hb. lia. }
  assert (Hs_bounds : 0 < s0 < N384).
  { pose proof (Z.mod_pos_bound (k_inv * FN_Add e (FN_Mul r0 d)) N384 ltac:(lia)) as Hb.
    change ((k_inv * FN_Add e (FN_Mul r0 d)) mod N384) with (FN_Mul k_inv (FN_Add e (FN_Mul r0 d))) in Hb.
    rewrite <- Es0 in Hb. lia. }
  unfold ecdsa_verify.
  assert (Hchk : andb (andb (Z.ltb 0 r0) (Z.ltb r0 N384))
                      (andb (Z.ltb 0 s0) (Z.ltb s0 N384)) = true).
  { rewrite !Bool.andb_true_iff, !Z.ltb_lt. lia. }
  rewrite Hchk. cbv zeta. rewrite <- Ee.
  generalize (FN_Inv s0) (fn_inv_correct s0 Hs_bounds).
  intros s_inv Hsinv.
  remember (FN_Mul e s_inv) as u eqn:Eu.
  remember (FN_Mul r0 s_inv) as v eqn:Ev.
  assert (Hu_b : 0 <= u < 2 ^ 384) by (rewrite Eu; unfold FN_Mul, fmul; pose proof (Z.mod_pos_bound (e * s_inv) N384 ltac:(lia)); lia).
  assert (Hv_b : 0 <= v < 2 ^ 384) by (rewrite Ev; unfold FN_Mul, fmul; pose proof (Z.mod_pos_bound (r0 * s_inv) N384 ltac:(lia)); lia).
  destruct (ec_mult_sound P384 p384_prime p384_gt3 p384_odd B384 p384_ns_feq
              d G_proj ltac:(lia) G_proj_on_curve) as [HQ_oc HQ_aff].
  destruct (ec_mult_sound P384 p384_prime p384_gt3 p384_odd B384 p384_ns_feq
              k G_proj ltac:(lia) G_proj_on_curve) as [_ HR_aff].
  destruct (ec_twin_mult_sound P384 p384_prime p384_gt3 p384_odd B384 p384_ns_feq
              u G_proj v (private_to_public d) Hu_b Hv_b G_proj_on_curve HQ_oc) as [_ HR1_aff].
  rewrite HR1_aff. unfold private_to_public. rewrite HQ_aff, !G_proj_to_aff.
  rewrite (aff_mul_hom P384 p384_prime p384_gt3 B384 p384_ns_feq u v d G_aff G_on_curve).
  rewrite (aff_mul_mod_order P384 p384_prime p384_gt3 B384 p384_ns_feq N384 (u + v * d) G_aff G_on_curve ltac:(lia) G_order_n).
  (* Modular scalar algebra in F_{N384}: (u + v * d) mod N384 = k *)
  assert (Hks : (k * s0) mod N384 = (e + r0 * d) mod N384).
  { rewrite Es0. unfold FN_Mul, FN_Add, fmul, fadd.
    rewrite Zmult_mod_idemp_r.
    rewrite Z.mul_assoc, Z.mul_mod by lia.
    rewrite Hkinv, Z.mul_1_l, !Z.mod_mod by lia.
    rewrite Zplus_mod_idemp_r. reflexivity. }
  assert (Huvd : (u + v * d) mod N384 = k).
  { rewrite Eu, Ev. unfold FN_Mul, fmul.
    rewrite Z.add_mod by lia.
    rewrite Z.mod_mod by lia.
    rewrite Zmult_mod_idemp_l.
    rewrite <- Z.add_mod by lia.
    replace (e * s_inv + r0 * s_inv * d) with ((e + r0 * d) * s_inv) by ring.
    rewrite (Z.mul_mod (e + r0 * d) s_inv), <- Hks, <- Z.mul_mod by lia.
    replace (k * s0 * s_inv) with (k * (s0 * s_inv)) by ring.
    rewrite (Z.mul_mod k (s0 * s_inv)), Hsinv by lia.
    rewrite Z.mul_1_r, Z.mod_mod, Z.mod_small by lia. reflexivity. }
  rewrite Huvd.
  rewrite G_proj_to_aff in HR_aff.
  rewrite <- HR_aff, ER, <- Er0. apply Z.eqb_refl.
Qed.

Theorem ecdsa_sign_ct_verify_sound : forall h d k r s,
  1 <= d < N384 -> 1 <= k < N384 ->
  ecdsa_sign_ct h d k = Some (r, s) ->
  ecdsa_verify h r s (private_to_public_ct d) = true.
Proof.
  intros h d k r s Hd Hk Hsign.
  pose proof n384_lt_2_384 as Hnlt.
  rewrite (ecdsa_sign_ct_equiv h d k ltac:(lia)) in Hsign.
  destruct (ec_mult_ct_sound P384 p384_prime p384_gt3 B384 p384_ns_feq p384_no2_feq
              d G_proj ltac:(lia) G_proj_on_curve) as [HQct_oc _].
  destruct (ec_mult_sound P384 p384_prime p384_gt3 p384_odd B384 p384_ns_feq
              d G_proj ltac:(lia) G_proj_on_curve) as [HQstd_oc _].
  rewrite (ecdsa_verify_proj_compat h r s (private_to_public_ct d) (private_to_public d)
             HQct_oc HQstd_oc (ecdsa_public_key_ct_equiv d ltac:(lia))).
  apply (ecdsa_sign_verify_sound h d k r s Hd Hk Hsign).
Qed.

(** ** 5. NSA Foundation tests/p384.cry Known-Answer Tests *)

(* Precomputed SHA-384(M) for tests/p384.cry message M *)
Definition KAT_H  : Z := 0x0031a452d6164d904bb5724c878280231eae705c29ce9d4bc7d58e020e1085f17eebcc1a38f0ed0bf2b344d81fbd896825.
Definition KAT_D  : Z := 0x201b432d8df14324182d6261db3e4b3f46a8284482d52e370da41e6cbdf45ec2952f5db7ccbce3bc29449f4fb080ac97.
Definition KAT_K  : Z := 0xdcedabf85978e090f733c6e16646fa34df9ded6e5ce28c6676a00f58a25283db8885e16ce5bf97f917c81e1f25c9c771.
Definition KAT_R  : Z := 0x50835a9251bad008106177ef004b091a1e4235cd0da84fff54542b0ed755c1d6f251609d14ecf18f9e1ddfe69b946e32.
Definition KAT_S  : Z := 0x0475f3d30c6463b646e8d3bf2455830314611cbde404be518b14464fdb195fdcc92eb222e61f426a4a592c00a6a89721.
Definition KAT_QX : Z := 0xc2b47944fb5de342d03285880177ca5f7d0f2fcad7678cce4229d6e1932fcac11bfc3c3e97d942a3c56bf34123013dbf.
Definition KAT_QY : Z := 0x37257906a8223866eda0743c519616a76a758ae58aee81c5fd35fbf3a855b7754a36d4a0672df95d6c44a81cf7620c2d.

Theorem foundation_p384_pubkey :
  proj_to_aff P384 (private_to_public KAT_D) = AffPt KAT_QX KAT_QY.
Proof. vm_cast_no_check (eq_refl (AffPt KAT_QX KAT_QY)). Qed.

Theorem foundation_p384_pubkey_ct :
  proj_to_aff P384 (private_to_public_ct KAT_D) = AffPt KAT_QX KAT_QY.
Proof.
  rewrite (ecdsa_public_key_ct_equiv KAT_D
    ltac:(split; [unfold KAT_D; lia | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)])).
  exact foundation_p384_pubkey.
Qed.

Theorem foundation_p384_sign :
  ecdsa_sign KAT_H KAT_D KAT_K = Some (KAT_R, KAT_S).
Proof. vm_cast_no_check (eq_refl (Some (KAT_R, KAT_S))). Qed.

Theorem foundation_p384_sign_ct :
  ecdsa_sign_ct KAT_H KAT_D KAT_K = Some (KAT_R, KAT_S).
Proof.
  rewrite ecdsa_sign_ct_equiv.
  - exact foundation_p384_sign.
  - split; [unfold KAT_K; lia | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)].
Qed.

Theorem foundation_p384_verify :
  ecdsa_verify KAT_H KAT_R KAT_S (private_to_public KAT_D) = true.
Proof.
  assert (HQ_oc : proj_on_curve P384 B384 (private_to_public KAT_D)).
  { unfold private_to_public.
    apply (ec_mult_sound P384 p384_prime p384_gt3 p384_odd B384 p384_ns_feq
             KAT_D G_proj ltac:(split; [unfold KAT_D; lia | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)])
             G_proj_on_curve). }
  assert (HQaff_oc : on_curve P384 B384 (AffPt KAT_QX KAT_QY)).
  { rewrite <- foundation_p384_pubkey.
    apply (proj_to_aff_on_curve P384 p384_prime p384_gt3 B384 _ HQ_oc). }
  destruct (ec_projectify_sound P384 p384_prime p384_gt3 B384 _ HQaff_oc) as [HQp_oc HQp_aff].
  rewrite (ecdsa_verify_proj_compat KAT_H KAT_R KAT_S (private_to_public KAT_D)
             (ec_projectify (AffPt KAT_QX KAT_QY)) HQ_oc HQp_oc
             ltac:(rewrite HQp_aff; exact foundation_p384_pubkey)).
  vm_cast_no_check (eq_refl true).
Qed.
