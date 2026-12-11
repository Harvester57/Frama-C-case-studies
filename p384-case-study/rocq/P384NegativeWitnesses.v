(** * Concrete Negative-Witness Theorems for NIST P-384 ECDSA
 *
 * Track B (Rocq 9.2, zero axioms, zero Admitted, zero classical logic).
 *
 * Demonstrates via concrete counterexamples that each specification guard and
 * algebraic constant is genuinely load-bearing:
 *   1. negative_witness_skipped_rs_bounds   : omitting 0 < r, s < N384 accepts forged s = KAT_S + N384
 *   2. negative_witness_wrong_b             : mutating B384 -> B384 + 1 breaks G on-curve membership
 *   3. negative_witness_bad_ec_double_const : mutating 3 -> 2 in EC_Double breaks [2]G
 *   4. negative_witness_broken_mod_sqrt_step: mutating final fsqrn 30 -> 29 breaks FP_ModSqrt(4)^2 = 4
 *   5. negative_witness_off_by_one_ec_mult  : mutating 385 -> 384 steps in EC_Mult breaks [2]G
 *   6. negative_witness_dropped_limb_carry  : dropping limb-0 carry breaks 0xFFFFFFFF + 1 = 2^32
 *)

From Stdlib Require Import ZArith Bool List Lia.
From P384Verified Require Import P384Prime EcGroupLaw EcJacobian P384EcdsaProof.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Skipped r/s Bounds Check in ECDSA Verification *)

Definition ecdsa_verify_unchecked_bounds (h r s : Z) (Q : proj_pt) : bool :=
  let e := h mod N384 in
  let s_inv := FN_Inv s in
  let u := FN_Mul e s_inv in
  let v := FN_Mul r s_inv in
  let R1 := ec_twin_mult P384 u G_proj v Q in
  match proj_to_aff P384 R1 with
  | AffInf => false
  | AffPt x1 _ => Z.eqb (x1 mod N384) r
  end.

Lemma fn_inv_add_n384 : forall s, FN_Inv (s + N384) = FN_Inv s.
Proof.
  intro s.
  pose proof n384_pos as Hnpos. pose proof n384_lt_2_384 as Hnlt.
  assert (Hn2 : N384 > 2) by (unfold N384; lia).
  unfold FN_Inv, FN_Pow_bits.
  rewrite !fpow_bits_eq_zpow_mod by lia.
  rewrite !zpow_mod_spec by lia.
  rewrite <- (zpow_mod_base_compat N384 (s + N384) (N384 - 2) ltac:(lia) ltac:(lia)).
  rewrite <- (zpow_mod_base_compat N384 s (N384 - 2) ltac:(lia) ltac:(lia)).
  replace (s + N384) with (s + 1 * N384) by ring.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma ecdsa_verify_eq_unchecked : forall h r s Q,
  andb (andb (Z.ltb 0 r) (Z.ltb r N384)) (andb (Z.ltb 0 s) (Z.ltb s N384)) = true ->
  ecdsa_verify h r s Q = ecdsa_verify_unchecked_bounds h r s Q.
Proof.
  intros h r s Q Hb. unfold ecdsa_verify, ecdsa_verify_unchecked_bounds.
  rewrite Hb. reflexivity.
Qed.

Lemma ecdsa_verify_unchecked_add_n384 : forall h r s Q,
  ecdsa_verify_unchecked_bounds h r (s + N384) Q = ecdsa_verify_unchecked_bounds h r s Q.
Proof.
  intros h r s Q. unfold ecdsa_verify_unchecked_bounds.
  rewrite fn_inv_add_n384. reflexivity.
Qed.

Theorem negative_witness_skipped_rs_bounds :
  let Q := private_to_public KAT_D in
  let s_bad := KAT_S + N384 in
  ecdsa_verify_unchecked_bounds KAT_H KAT_R s_bad Q = true /\
  ecdsa_verify KAT_H KAT_R s_bad Q = false /\
  ecdsa_verify KAT_H 0 0 Q = false.
Proof.
  cbv zeta.
  split.
  - rewrite ecdsa_verify_unchecked_add_n384.
    rewrite <- ecdsa_verify_eq_unchecked by (vm_cast_no_check (eq_refl true)).
    exact foundation_p384_verify.
  - split.
    + unfold ecdsa_verify.
      assert (Hbf : andb (andb (Z.ltb 0 KAT_R) (Z.ltb KAT_R N384))
                         (andb (Z.ltb 0 (KAT_S + N384)) (Z.ltb (KAT_S + N384) N384)) = false)
        by (vm_cast_no_check (eq_refl false)).
      rewrite Hbf. reflexivity.
    + unfold ecdsa_verify. reflexivity.
Qed.

(** ** 2. Wrong Curve Parameter b *)

Theorem negative_witness_wrong_b :
  ~ on_curve P384 (B384 + 1) G_aff.
Proof.
  unfold on_curve, G_aff.
  intros [_ [_ Heq]].
  assert (Hne : Z.eqb (fsqr P384 GY384) (curve_rhs P384 (B384 + 1) GX384) = false)
    by (vm_cast_no_check (eq_refl false)).
  rewrite Heq, Z.eqb_refl in Hne. discriminate.
Qed.

(** ** 3. Bad Constant in Jacobian Doubling (3 -> 2) *)

Definition aff_pt_eqb (P Q : aff_pt) : bool :=
  match P, Q with
  | AffInf, AffInf => true
  | AffPt x1 y1, AffPt x2 y2 => andb (Z.eqb x1 x2) (Z.eqb y1 y2)
  | _, _ => false
  end.

Lemma aff_pt_eqb_refl : forall P, aff_pt_eqb P P = true.
Proof. intros [| x y]; simpl; [reflexivity | rewrite !Z.eqb_refl; reflexivity]. Qed.

Definition ec_double_bad (S : proj_pt) : proj_pt :=
  if Z.eqb (pz S) 0 then proj_O
  else
    let sx := px S in let sy := py S in let sz := pz S in
    let r7  := fsqr P384 sz in
    let r8  := fsub P384 sx r7 in
    let r9  := fadd P384 sx r7 in
    let r10 := fmul P384 r9 r8 in
    let r11 := fmul2 P384 r10 in (* BUG: fmul2 instead of fmul3 *)
    let r12 := fmul P384 sz sy in
    let r13 := fmul2 P384 r12 in
    let r14 := fsqr P384 sy in
    let r15 := fmul P384 sx r14 in
    let r16 := fmul4 P384 r15 in
    let r17 := fsqr P384 r11 in
    let r18 := fsub P384 r17 (fmul2 P384 r16) in
    let r19 := fsqr P384 r14 in
    let r20 := fmul8 P384 r19 in
    let r21 := fsub P384 r16 r18 in
    let r22 := fmul P384 r11 r21 in
    let r23 := fsub P384 r22 r20 in
    mkProj r18 r23 r13.

Theorem negative_witness_bad_ec_double_const :
  proj_to_aff P384 (ec_double_bad G_proj) <> aff_add P384 G_aff G_aff.
Proof.
  intro H.
  assert (Hne : aff_pt_eqb (proj_to_aff P384 (ec_double_bad G_proj)) (aff_add P384 G_aff G_aff) = false)
    by (vm_cast_no_check (eq_refl false)).
  rewrite H, aff_pt_eqb_refl in Hne. discriminate.
Qed.

(** ** 4. Broken Modular Square-Root Addition-Chain Step (30 -> 29) *)

Definition FP_ModSqrt_bad (c : Z) : Z :=
  let t1    := FP_Mul (FP_Sqr c) c in
  let t2    := FP_Mul (FP_SqrN t1 2) t1 in
  let t2_p  := FP_Mul (FP_Sqr t2) c in
  let t3    := FP_Mul (FP_SqrN t2_p 5) t2_p in
  let t4    := FP_Mul (FP_SqrN t3 5) t2_p in
  let t2_pp := FP_Mul (FP_SqrN t4 15) t4 in
  let t3_p  := FP_SqrN t2_pp 2 in
  let t1_p  := FP_Mul t3_p t1 in
  let t3_pp := FP_SqrN t3_p 28 in
  let t2_3p := FP_Mul t2_pp t3_pp in
  let t3_3p := FP_Mul (FP_SqrN t2_3p 60) t2_3p in
  let r     := FP_Mul (FP_SqrN t3_3p 120) t3_3p in
  let r_p   := FP_Mul (FP_SqrN r 15) t4 in
  let r_pp  := FP_Mul (FP_SqrN r_p 33) t1_p in
  let r_3p  := FP_Mul (FP_SqrN r_pp 64) c in
  FP_SqrN r_3p 29. (* BUG: 29 squarings instead of 30 *)

Theorem negative_witness_broken_mod_sqrt_step :
  FP_Sqr (FP_ModSqrt_bad (FP_Sqr 2)) <> FP_Sqr 2.
Proof.
  intro H.
  assert (Hne : Z.eqb (FP_Sqr (FP_ModSqrt_bad (FP_Sqr 2))) (FP_Sqr 2) = false)
    by (vm_cast_no_check (eq_refl false)).
  rewrite H, Z.eqb_refl in Hne. discriminate.
Qed.

(** ** 5. Off-by-One Loop Bound in 3k-NAF Scalar Multiplication (385 -> 384) *)

Definition ec_mult_off_by_one (d : Z) (S : proj_pt) : proj_pt :=
  if orb (Z.eqb d 0) (Z.eqb (pz S) 0) then proj_O
  else if Z.eqb d 1 then S
  else
    let Sp := if Z.eqb (pz S) 1 then S else ec_projectify (ec_affinify P384 S) in
    ec_mult_loop P384 d Sp 384. (* BUG: 384 steps instead of 385 *)

Theorem negative_witness_off_by_one_ec_mult :
  proj_to_aff P384 (ec_mult_off_by_one 2 G_proj) <> aff_mul P384 2 G_aff.
Proof.
  intro H.
  assert (Hne : aff_pt_eqb (proj_to_aff P384 (ec_mult_off_by_one 2 G_proj)) (aff_mul P384 2 G_aff) = false)
    by (vm_cast_no_check (eq_refl false)).
  rewrite H, aff_pt_eqb_refl in Hne. discriminate.
Qed.

(** ** 6. Dropped Carry Across 32-Bit Limbs *)

Definition B32 : Z := 2 ^ 32.

Fixpoint limbs_val (ls : list Z) : Z :=
  match ls with
  | [] => 0
  | w :: ws => w + B32 * limbs_val ws
  end.

Definition add12_dropped_carry0 (a b : list Z) : list Z :=
  match a, b with
  | a0 :: a1 :: ar, b0 :: b1 :: br =>
      let s0 := (a0 + b0) mod B32 in
      (* BUG: carry (a0 + b0) / B32 is dropped before limb 1 *)
      let s1 := (a1 + b1) mod B32 in
      s0 :: s1 :: ar
  | _, _ => []
  end.

Theorem negative_witness_dropped_limb_carry :
  let a := [B32 - 1; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] in
  let b := [1; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] in
  limbs_val (add12_dropped_carry0 a b) <> limbs_val a + limbs_val b.
Proof.
  cbv zeta. intro H.
  assert (Hne : Z.eqb (limbs_val (add12_dropped_carry0
                                    [B32 - 1; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0]
                                    [1; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0]))
                      (limbs_val [B32 - 1; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] +
                       limbs_val [1; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0]) = false)
    by (vm_cast_no_check (eq_refl false)).
  rewrite H, Z.eqb_refl in Hne. discriminate.
Qed.
