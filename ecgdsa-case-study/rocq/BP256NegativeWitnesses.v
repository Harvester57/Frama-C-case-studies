(** * Concrete Negative-Witness Theorems for BSI TR-03111 ECGDSA over brainpoolP256r1
 *
 * Track B (Rocq 9.2, zero axioms, zero Admitted, zero classical logic).
 *
 * Demonstrates via 8 concrete counterexamples that each specification guard,
 * domain parameter, and signing formula sign is genuinely load-bearing:
 *   1. negative_witness_r_zero_rejected       : r = 0 is rejected by ecgdsa_verify
 *   2. negative_witness_s_zero_rejected       : s = 0 is rejected by ecgdsa_verify
 *   3. negative_witness_r_ge_n_rejected       : r >= BP256_N is rejected by ecgdsa_verify
 *   4. negative_witness_s_ge_n_rejected       : s >= BP256_N is rejected (yet accepted if bounds check is omitted)
 *   5. negative_witness_d_zero_keygen_rejected: d = 0 is rejected by keygen (std & CT) and sign
 *   6. negative_witness_wrong_a_minus3        : substituting a = -3 (mod p) breaks G on-curve and [2]G
 *   7. negative_witness_swapped_sign_plus_e   : using (k*r + e)*d instead of (k*r - e)*d fails verification
 *   8. negative_witness_tampered_sig_rejected : tampering KAT1_S -> KAT1_S + 1 fails verification
 *)

From Stdlib Require Import ZArith Bool List Lia.
From BP256Verified Require Import BP256Prime EcGroupLaw EcJacobian BP256EcgdsaProof.
Import ListNotations.
Open Scope Z_scope.

(** Helper: projective public key for KAT1 with Z = 1 (avoids redundant scalar mult in vm_compute) *)
Definition KAT1_PA_proj : proj_pt := ec_projectify (AffPt KAT1_PX KAT1_PY).

Lemma kat1_pa_proj_compat : forall h r s,
  ecgdsa_verify h r s (private_to_public KAT1_D) = ecgdsa_verify h r s KAT1_PA_proj.
Proof.
  intros h r s.
  assert (HD_b : 0 < KAT1_D < BP256_N)
    by (split; [unfold KAT1_D; lia | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)]).
  destruct (private_to_public_sound KAT1_D HD_b) as [HPA_oc _].
  assert (HPAaff_oc : on_curve BP256_P BP256_A BP256_B (AffPt KAT1_PX KAT1_PY)).
  { rewrite <- kat1_bp256_pubkey.
    apply (proj_to_aff_on_curve BP256_P bp256_p_prime bp256_p_gt3 BP256_A BP256_B _ HPA_oc). }
  destruct (ec_projectify_sound BP256_P bp256_p_prime bp256_p_gt3 BP256_A BP256_B _ HPAaff_oc) as [HPAp_oc HPAp_aff].
  apply (ecgdsa_verify_proj_compat h r s (private_to_public KAT1_D) KAT1_PA_proj HPA_oc HPAp_oc).
  unfold KAT1_PA_proj. rewrite HPAp_aff. exact kat1_bp256_pubkey.
Qed.

(** ** 1. r = 0 Rejected *)

Theorem negative_witness_r_zero_rejected :
  ecgdsa_verify KAT1_E 0 KAT1_S (private_to_public KAT1_D) = false.
Proof.
  unfold ecgdsa_verify. reflexivity.
Qed.

(** ** 2. s = 0 Rejected *)

Theorem negative_witness_s_zero_rejected :
  ecgdsa_verify KAT1_E KAT1_R 0 (private_to_public KAT1_D) = false.
Proof.
  unfold ecgdsa_verify.
  assert (Hbf : andb (andb (Z.ltb 0 KAT1_R) (Z.ltb KAT1_R BP256_N))
                     (andb (Z.ltb 0 0) (Z.ltb 0 BP256_N)) = false)
    by (vm_cast_no_check (eq_refl false)).
  rewrite Hbf. reflexivity.
Qed.

(** ** 3. r >= BP256_N Rejected *)

Theorem negative_witness_r_ge_n_rejected :
  ecgdsa_verify KAT1_E (KAT1_R + BP256_N) KAT1_S (private_to_public KAT1_D) = false /\
  ecgdsa_verify KAT1_E BP256_N KAT1_S (private_to_public KAT1_D) = false.
Proof.
  split; unfold ecgdsa_verify.
  - assert (Hbf : andb (andb (Z.ltb 0 (KAT1_R + BP256_N)) (Z.ltb (KAT1_R + BP256_N) BP256_N))
                       (andb (Z.ltb 0 KAT1_S) (Z.ltb KAT1_S BP256_N)) = false)
      by (vm_cast_no_check (eq_refl false)).
    rewrite Hbf. reflexivity.
  - assert (Hbf : andb (andb (Z.ltb 0 BP256_N) (Z.ltb BP256_N BP256_N))
                       (andb (Z.ltb 0 KAT1_S) (Z.ltb KAT1_S BP256_N)) = false)
      by (vm_cast_no_check (eq_refl false)).
    rewrite Hbf. reflexivity.
Qed.

(** ** 4. s >= BP256_N Rejected (and Accepted if Bounds Check Is Omitted) *)

Definition ecgdsa_verify_unchecked_bounds (h r s : Z) (PA : proj_pt) : bool :=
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
    end.

Lemma fn_mul_add_n_r : forall u s,
  FN_Mul u (s + BP256_N) = FN_Mul u s.
Proof.
  intros u s. unfold FN_Mul, fmul.
  pose proof bp256_n_pos as Hnpos.
  replace (u * (s + BP256_N)) with (u * s + u * BP256_N) by ring.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma ecgdsa_verify_eq_unchecked : forall h r s PA,
  andb (andb (Z.ltb 0 r) (Z.ltb r BP256_N)) (andb (Z.ltb 0 s) (Z.ltb s BP256_N)) = true ->
  ecgdsa_verify h r s PA = ecgdsa_verify_unchecked_bounds h r s PA.
Proof.
  intros h r s PA Hb. unfold ecgdsa_verify, ecgdsa_verify_unchecked_bounds.
  rewrite Hb. reflexivity.
Qed.

Lemma ecgdsa_verify_unchecked_add_n : forall h r s PA,
  ecgdsa_verify_unchecked_bounds h r (s + BP256_N) PA =
  ecgdsa_verify_unchecked_bounds h r s PA.
Proof.
  intros h r s PA. unfold ecgdsa_verify_unchecked_bounds.
  rewrite fn_mul_add_n_r. reflexivity.
Qed.

Theorem negative_witness_s_ge_n_rejected :
  let PA := private_to_public KAT1_D in
  let s_bad := KAT1_S + BP256_N in
  ecgdsa_verify_unchecked_bounds KAT1_E KAT1_R s_bad PA = true /\
  ecgdsa_verify KAT1_E KAT1_R s_bad PA = false /\
  ecgdsa_verify KAT1_E KAT1_R BP256_N PA = false.
Proof.
  cbv zeta.
  split.
  - rewrite ecgdsa_verify_unchecked_add_n.
    rewrite <- ecgdsa_verify_eq_unchecked by (vm_cast_no_check (eq_refl true)).
    exact kat1_bp256_verify.
  - split; unfold ecgdsa_verify.
    + assert (Hbf : andb (andb (Z.ltb 0 KAT1_R) (Z.ltb KAT1_R BP256_N))
                         (andb (Z.ltb 0 (KAT1_S + BP256_N)) (Z.ltb (KAT1_S + BP256_N) BP256_N)) = false)
        by (vm_cast_no_check (eq_refl false)).
      rewrite Hbf. reflexivity.
    + assert (Hbf : andb (andb (Z.ltb 0 KAT1_R) (Z.ltb KAT1_R BP256_N))
                         (andb (Z.ltb 0 BP256_N) (Z.ltb BP256_N BP256_N)) = false)
        by (vm_cast_no_check (eq_refl false)).
      rewrite Hbf. reflexivity.
Qed.

(** ** 5. d = 0 Keygen and Sign Rejected *)

Theorem negative_witness_d_zero_keygen_rejected :
  ecgdsa_public_key 0 = None /\
  ecgdsa_public_key_ct 0 = None /\
  ecgdsa_sign KAT1_E 0 KAT1_K = None /\
  ecgdsa_sign_ct KAT1_E 0 KAT1_K = None.
Proof.
  repeat split; reflexivity.
Qed.

(** ** 6. Wrong Curve Parameter a = -3 (mod p) Instead of BP256_A *)

Definition aff_pt_eqb (P Q : aff_pt) : bool :=
  match P, Q with
  | AffInf, AffInf => true
  | AffPt x1 y1, AffPt x2 y2 => andb (Z.eqb x1 x2) (Z.eqb y1 y2)
  | _, _ => false
  end.

Lemma aff_pt_eqb_refl : forall P, aff_pt_eqb P P = true.
Proof. intros [| x y]; simpl; [reflexivity | rewrite !Z.eqb_refl; reflexivity]. Qed.

Theorem negative_witness_wrong_a_minus3 :
  ~ on_curve BP256_P (BP256_P - 3) BP256_B G_aff /\
  proj_to_aff BP256_P (ec_jdouble BP256_P (BP256_P - 3) G_proj) <>
    aff_add BP256_P BP256_A G_aff G_aff.
Proof.
  split.
  - unfold on_curve, G_aff. intros [_ [_ Heq]].
    assert (Hne : Z.eqb (fsqr BP256_P BP256_GY) (curve_rhs BP256_P (BP256_P - 3) BP256_B BP256_GX) = false)
      by (vm_cast_no_check (eq_refl false)).
    rewrite Heq, Z.eqb_refl in Hne. discriminate.
  - intro H.
    assert (Hne : aff_pt_eqb (proj_to_aff BP256_P (ec_jdouble BP256_P (BP256_P - 3) G_proj))
                             (aff_add BP256_P BP256_A G_aff G_aff) = false)
      by (vm_cast_no_check (eq_refl false)).
    rewrite H, aff_pt_eqb_refl in Hne. discriminate.
Qed.

(** ** 7. Swapped Sign (+e Instead of -e) in ECGDSA Signing Fails Verification *)

Definition ecgdsa_sign_plus_e_bug (h d k : Z) : option (Z * Z) :=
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
          (* BUG: FN_Add instead of FN_Sub in s = (k*r - e)*d mod n *)
          let s := FN_Mul (FN_Add (FN_Mul k r) e) d in
          if Z.eqb s 0 then None
          else Some (r, s)
    end.

Definition KAT1_S_PLUS_E : Z := FN_Mul (FN_Add (FN_Mul KAT1_K KAT1_R) KAT1_E) KAT1_D.

Theorem negative_witness_swapped_sign_plus_e :
  ecgdsa_sign_plus_e_bug KAT1_E KAT1_D KAT1_K = Some (KAT1_R, KAT1_S_PLUS_E) /\
  ecgdsa_verify KAT1_E KAT1_R KAT1_S_PLUS_E (private_to_public KAT1_D) = false.
Proof.
  split.
  - vm_cast_no_check (eq_refl (Some (KAT1_R, KAT1_S_PLUS_E))).
  - rewrite kat1_pa_proj_compat.
    vm_cast_no_check (eq_refl false).
Qed.

(** ** 8. Tampered Signature Fails Verification *)

Theorem negative_witness_tampered_sig_rejected :
  ecgdsa_verify KAT1_E KAT1_R (KAT1_S + 1) (private_to_public KAT1_D) = false /\
  ecgdsa_verify KAT1_E (KAT1_R + 1) KAT1_S (private_to_public KAT1_D) = false.
Proof.
  split; rewrite kat1_pa_proj_compat; vm_cast_no_check (eq_refl false).
Qed.
