(** * Jacobian & Complete Homogeneous (RCB 2016 Alg 1) Projective Arithmetic for Arbitrary-a Short Weierstrass Curves
 *
 * Track B (Rocq 9.2, zero axioms, zero Admitted, zero classical logic).
 *
 * Formal counterparts of c/bp256_curve_spec.h, c/bp256_curve.c,
 * c/bp384_curve_spec.h, and c/bp384_curve.c:
 *   - Arbitrary-a Jacobian doubling (M = 3*X^2 + a*Z^4), Jacobian addition,
 *     full addition and subtraction
 *   - 257-step and 385-step 3k-NAF signed binary scalar multiplication
 *     (ec_mult_naf, ec_mult_naf_384)
 *   - 257-step and 385-step Solinas 6-bit sliding-window twin multiplication
 *     (ec_twin_mult, ec_twin_mult_384)
 *   - Renes-Costello-Batina 2016 Algorithm 1 (ePrint 2015/1060) complete
 *     homogeneous projective addition for arbitrary a (ec_rcb_add)
 *   - 256-step and 384-step branchless constant-time scalar multiplication
 *     (ec_mult_ct, ec_mult_ct_384)
 *
 * Proves soundness with respect to the arbitrary-a affine group law in EcGroupLaw.v:
 *   - ec_projectify_sound, ec_affinify_sound
 *   - ec_jdouble_sound, ec_jadd_sound, ec_jadd_full_sound, ec_jsub_full_sound
 *   - ec_mult_naf_sound, ec_mult_naf_384_sound
 *   - ec_twin_mult_sound, ec_twin_mult_384_sound
 *   - ec_jac_to_hom_sound, ec_hom_to_jac_sound, ec_rcb_add_sound (under no_2_torsion)
 *   - ec_mult_ct_sound, ec_mult_ct_384_sound
 *)

From Stdlib Require Import ZArith Znumtheory Bool List Lia Setoid Morphisms Ring Field.
From BP256Verified Require Import BP256Prime EcGroupLaw.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Fast Bit Extraction Equivalence *)

Definition bit_at (x idx : Z) : Z :=
  Z.b2z (Z.testbit x idx).

Lemma bit_at_spec : forall x idx,
  0 <= idx -> bit_at x idx = (x / (2 ^ idx)) mod 2.
Proof. intros x idx Hidx. apply Z.testbit_spec'; exact Hidx. Qed.

Lemma bit_at_01 : forall x idx, bit_at x idx = 0 \/ bit_at x idx = 1.
Proof. intros x idx. unfold bit_at. destruct (Z.testbit x idx); auto. Qed.

Lemma div_pow2_step : forall x i,
  0 <= i ->
  x / 2 ^ i = 2 * (x / 2 ^ (i + 1)) + bit_at x i.
Proof.
  intros x i Hi.
  rewrite bit_at_spec by exact Hi.
  replace (2 ^ (i + 1)) with (2 ^ i * 2).
  2:{ rewrite Z.pow_add_r, Z.pow_1_r by lia. reflexivity. }
  rewrite <- Z.div_div by (pose proof (Z.pow_pos_nonneg 2 i ltac:(lia) Hi); lia).
  apply Z.div_mod. lia.
Qed.

(** ** 2. Projective (Jacobian) and Homogeneous Point Representations *)

Record proj_pt : Type := mkProj { px : Z; py : Z; pz : Z }.
Record hom_pt  : Type := mkHom  { hx : Z; hy : Z; hz : Z }.

Definition proj_O : proj_pt := mkProj 1 1 0.
Definition hom_O  : hom_pt  := mkHom  0 1 0.

Section EcJacobianTheory.
  Variable p : Z.
  Hypothesis Hp : prime p.
  Hypothesis Hp3 : p > 3.
  Hypothesis Hp_odd : p mod 2 = 1.
  Variable a b : Z.
  Hypothesis Hns : ~ feq p (4 * a * a * a + 27 * b * b) 0.

  Local Instance feq_eq_inst : Equivalence (feq p) := feq_equiv p.
  Local Instance Zadd_feq_inst : Proper (feq p ==> feq p ==> feq p) Z.add := Zadd_feq_compat p Hp3.
  Local Instance Zsub_feq_inst : Proper (feq p ==> feq p ==> feq p) Z.sub := Zsub_feq_compat p.
  Local Instance Zmul_feq_inst : Proper (feq p ==> feq p ==> feq p) Z.mul := Zmul_feq_compat p Hp3.
  Local Instance Zopp_feq_inst : Proper (feq p ==> feq p) Z.opp := Zopp_feq_compat p Hp3.
  Local Instance finv_feq_inst : Proper (feq p ==> feq p) (finv p) := finv_feq_compat p Hp3.
  Local Instance fdiv_feq_inst : Proper (feq p ==> feq p ==> feq p) (fdiv p) := fdiv_feq_compat p Hp3.
  Local Instance fadd_feq_inst : Proper (feq p ==> feq p ==> feq p) (fadd p).
  Proof. intros ? ? Ha ? ? Hb; rewrite !(feq_fadd p Hp3), Ha, Hb; reflexivity. Qed.
  Local Instance fsub_feq_inst : Proper (feq p ==> feq p ==> feq p) (fsub p).
  Proof. intros ? ? Ha ? ? Hb; rewrite !(feq_fsub p Hp3), Ha, Hb; reflexivity. Qed.
  Local Instance fneg_feq_inst : Proper (feq p ==> feq p) (fneg p).
  Proof. intros ? ? Ha; rewrite !(feq_fneg p Hp3), Ha; reflexivity. Qed.
  Local Instance fmul_feq_inst : Proper (feq p ==> feq p ==> feq p) (fmul p).
  Proof. intros ? ? Ha ? ? Hb; rewrite !(feq_fmul p Hp3), Ha, Hb; reflexivity. Qed.
  Local Instance fsqr_feq_inst : Proper (feq p ==> feq p) (fsqr p).
  Proof. intros ? ? Ha; rewrite !(feq_fsqr p Hp3), Ha; reflexivity. Qed.
  Local Instance fmul2_feq_inst : Proper (feq p ==> feq p) (fmul2 p).
  Proof. intros ? ? Ha; rewrite !(feq_fmul2 p Hp Hp3), Ha; reflexivity. Qed.
  Local Instance fmul3_feq_inst : Proper (feq p ==> feq p) (fmul3 p).
  Proof. intros ? ? Ha; rewrite !(feq_fmul3 p Hp Hp3), Ha; reflexivity. Qed.
  Local Instance fmul4_feq_inst : Proper (feq p ==> feq p) (fmul4 p).
  Proof. intros ? ? Ha; rewrite !(feq_fmul4 p Hp Hp3), Ha; reflexivity. Qed.
  Local Instance fmul8_feq_inst : Proper (feq p ==> feq p) (fmul8 p).
  Proof. intros ? ? Ha; rewrite !(feq_fmul8 p Hp Hp3), Ha; reflexivity. Qed.

  Add Field Fp_field : (feq_field_theory p Hp Hp3)
    (morphism (feq_ring_morph p), constants [Zcst]).

  Ltac norm_feq :=
    repeat (rewrite (feq_fadd p Hp3)
         || rewrite (feq_fsub p Hp3)
         || rewrite (feq_fneg p Hp3)
         || rewrite (feq_fmul p Hp3)
         || rewrite (feq_fsqr p Hp3)
         || rewrite (feq_fmul2 p Hp Hp3)
         || rewrite (feq_fmul3 p Hp Hp3)
         || rewrite (feq_fmul4 p Hp Hp3)
         || rewrite (feq_fmul8 p Hp Hp3)
         || rewrite (feq_mod_l p Hp3)).

  Lemma fdiv2_bounds : forall u, 0 <= u < p -> 0 <= fdiv2 p u < p.
  Proof.
    intros u Hu. unfold fdiv2.
    destruct (Z.eqb_spec (u mod 2) 0).
    - split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
    - split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
  Qed.

  Lemma feq_fdiv2 : forall u, feq p (2 * fdiv2 p u) u.
  Proof.
    intros u. unfold fdiv2.
    destruct (Z.eqb_spec (u mod 2) 0) as [Hev | Hodd].
    - assert (H : 2 * (u / 2) = u) by (pose proof (Z.div_mod u 2 ltac:(lia)); lia).
      rewrite H. reflexivity.
    - pose proof (Z.mod_pos_bound u 2 ltac:(lia)) as Hb.
      assert (Hu1 : u mod 2 = 1) by lia.
      assert (Hsum : (u + p) mod 2 = 0).
      { rewrite Z.add_mod, Hu1, Hp_odd by lia. reflexivity. }
      assert (H : 2 * ((u + p) / 2) = u + p) by (pose proof (Z.div_mod (u + p) 2 ltac:(lia)); lia).
      rewrite H. constructor. rewrite Z.add_mod, Z.mod_same, Z.add_0_r, Z.mod_mod by lia. reflexivity.
  Qed.

  Lemma feq_fdiv2_val : forall u, feq p (fdiv2 p u) (fdiv p u 2).
  Proof.
    intro u.
    setoid_replace (fdiv2 p u) with (fdiv p (2 * fdiv2 p u) 2) by (field; exact (feq_2_nz p Hp3)).
    rewrite feq_fdiv2. reflexivity.
  Qed.

  Lemma fadd_bounds : forall x y, 0 <= fadd p x y < p. Proof. intros; apply Z.mod_pos_bound; lia. Qed.
  Lemma fsub_bounds : forall x y, 0 <= fsub p x y < p. Proof. intros; apply Z.mod_pos_bound; lia. Qed.
  Lemma fmul_bounds : forall x y, 0 <= fmul p x y < p. Proof. intros; apply Z.mod_pos_bound; lia. Qed.
  Lemma fsqr_bounds : forall x, 0 <= fsqr p x < p. Proof. intro; apply Z.mod_pos_bound; lia. Qed.
  Lemma fmul2_bounds : forall x, 0 <= fmul2 p x < p. Proof. intro; apply fadd_bounds. Qed.
  Lemma fmul3_bounds : forall x, 0 <= fmul3 p x < p. Proof. intro; apply fadd_bounds. Qed.
  Lemma fmul4_bounds : forall x, 0 <= fmul4 p x < p. Proof. intro; apply fadd_bounds. Qed.
  Lemma fmul8_bounds : forall x, 0 <= fmul8 p x < p. Proof. intro; apply fadd_bounds. Qed.
  Lemma fdiv_bounds : forall x y, 0 <= fdiv p x y < p. Proof. intros; apply fmul_bounds. Qed.

  Lemma feq_nz_of_canon : forall z, 0 <= z < p -> z <> 0 -> ~ feq p z 0.
  Proof.
    intros z Hz Hne H0. apply Hne. apply (feq_canon p); [exact Hz | lia | exact H0].
  Qed.

  (** ** 3. Jacobian Validity, Curve Membership, and Abstraction *)

  Definition proj_valid (P : proj_pt) : Prop :=
    0 <= px P < p /\ 0 <= py P < p /\ 0 <= pz P < p.

  Definition proj_on_curve (P : proj_pt) : Prop :=
    proj_valid P /\
    (pz P = 0 \/
     (pz P <> 0 /\
      feq p (py P * py P)
            (px P * px P * px P
             + a * px P * (pz P * pz P * pz P * pz P)
             + b * (pz P * pz P * pz P * pz P * pz P * pz P)))).

  Definition ec_projectify (P : aff_pt) : proj_pt :=
    match P with
    | AffInf => proj_O
    | AffPt x y => mkProj x y 1
    end.

  Definition ec_affinify (P : proj_pt) : aff_pt :=
    if Z.eqb (pz P) 0 then AffInf
    else
      let lam := finv p (pz P) in
      let lam2 := fsqr p lam in
      let lam3 := fmul p lam2 lam in
      AffPt (fmul p lam2 (px P)) (fmul p lam3 (py P)).

  Definition proj_to_aff (P : proj_pt) : aff_pt := ec_affinify P.

  Lemma proj_O_on_curve : proj_on_curve proj_O.
  Proof.
    split; [unfold proj_valid, proj_O; simpl; lia | left; reflexivity].
  Qed.

  Lemma proj_to_aff_O : proj_to_aff proj_O = AffInf.
  Proof. reflexivity. Qed.

  Lemma proj_to_aff_nz_coords : forall P,
    proj_valid P -> pz P <> 0 ->
    exists ax ay,
      proj_to_aff P = AffPt ax ay /\
      0 <= ax < p /\ 0 <= ay < p /\
      feq p (px P) (ax * pz P * pz P) /\
      feq p (py P) (ay * pz P * pz P * pz P).
  Proof.
    intros [x y z] [Hx [Hy Hz]] Hznz. simpl in *.
    unfold proj_to_aff, ec_affinify. simpl.
    destruct (Z.eqb_spec z 0); [lia |].
    assert (Hz_feq : ~ feq p z 0) by (apply feq_nz_of_canon; assumption).
    eexists _, _. split; [reflexivity |].
    split; [apply fmul_bounds |].
    split; [apply fmul_bounds |].
    split; norm_feq; field; exact Hz_feq.
  Qed.

  Lemma proj_to_aff_eq_pt : forall P ax ay,
    proj_valid P -> pz P <> 0 ->
    0 <= ax < p -> 0 <= ay < p ->
    feq p (px P) (ax * pz P * pz P) ->
    feq p (py P) (ay * pz P * pz P * pz P) ->
    proj_to_aff P = AffPt ax ay.
  Proof.
    intros [x y z] ax ay [Hx [Hy Hz]] Hznz Hax Hay Hx_eq Hy_eq. simpl in *.
    unfold proj_to_aff, ec_affinify. simpl.
    destruct (Z.eqb_spec z 0); [lia |].
    assert (Hz_feq : ~ feq p z 0) by (apply feq_nz_of_canon; assumption).
    f_equal.
    - apply (feq_canon p); [apply fmul_bounds | exact Hax |].
      norm_feq. rewrite Hx_eq. field. exact Hz_feq.
    - apply (feq_canon p); [apply fmul_bounds | exact Hay |].
      norm_feq. rewrite Hy_eq. field. exact Hz_feq.
  Qed.

  Lemma proj_to_aff_on_curve : forall P,
    proj_on_curve P -> on_curve p a b (proj_to_aff P).
  Proof.
    intros P [Hv [Hz0 | [Hznz Hc]]].
    - unfold proj_to_aff, ec_affinify. rewrite Hz0. simpl. exact I.
    - destruct (proj_to_aff_nz_coords P Hv Hznz) as [ax [ay [Haff [Hax [Hay [Hx_eq Hy_eq]]]]]].
      rewrite Haff. split; [exact Hax | split; [exact Hay |]].
      assert (Hz_feq : ~ feq p (pz P) 0) by (apply feq_nz_of_canon; [destruct Hv as [_ [_ ?]]; exact H | exact Hznz]).
      apply (feq_canon p); [apply fsqr_bounds | apply fadd_bounds |].
      rewrite (feq_fsqr p Hp3), (feq_curve_rhs p Hp Hp3 a b).
      assert (Hmul : feq p (ay * ay * (pz P * pz P * pz P * pz P * pz P * pz P))
                           ((ax * ax * ax + a * ax + b) * (pz P * pz P * pz P * pz P * pz P * pz P))).
      { setoid_replace (ay * ay * (pz P * pz P * pz P * pz P * pz P * pz P))
          with ((ay * pz P * pz P * pz P) * (ay * pz P * pz P * pz P)) by ring.
        rewrite <- Hy_eq, Hc, Hx_eq. ring. }
      setoid_replace (ay * ay) with (fdiv p (ay * ay * (pz P * pz P * pz P * pz P * pz P * pz P))
                                            (pz P * pz P * pz P * pz P * pz P * pz P))
        by (field; exact Hz_feq).
      rewrite Hmul. field. exact Hz_feq.
  Qed.

  Lemma proj_on_curve_of_aff : forall P,
    proj_valid P -> on_curve p a b (proj_to_aff P) -> proj_on_curve P.
  Proof.
    intros P Hv Hoc. split; [exact Hv |].
    destruct (Z.eq_dec (pz P) 0) as [Hz0 | Hznz]; [left; exact Hz0 | right; split; [exact Hznz |]].
    destruct (proj_to_aff_nz_coords P Hv Hznz) as [ax [ay [Haff [Hax [Hay [Hx_eq Hy_eq]]]]]].
    rewrite Haff in Hoc.
    pose proof (on_curve_feq p Hp Hp3 a b ax ay Hoc) as Hca.
    rewrite Hx_eq, Hy_eq.
    setoid_replace ((ay * pz P * pz P * pz P) * (ay * pz P * pz P * pz P))
      with ((ay * ay) * (pz P * pz P * pz P * pz P * pz P * pz P)) by ring.
    rewrite Hca. ring.
  Qed.

  Theorem ec_projectify_sound : forall A,
    on_curve p a b A ->
    proj_on_curve (ec_projectify A) /\ proj_to_aff (ec_projectify A) = A.
  Proof.
    intros [| x y] HA.
    - split; [exact proj_O_on_curve | reflexivity].
    - destruct HA as [Hx [Hy Hc]].
      assert (Hv : proj_valid (mkProj x y 1)) by (unfold proj_valid; simpl; lia).
      assert (Haff : proj_to_aff (mkProj x y 1) = AffPt x y).
      { apply proj_to_aff_eq_pt; [exact Hv | simpl; lia | exact Hx | exact Hy | simpl; ring | simpl; ring]. }
      split; [simpl; apply proj_on_curve_of_aff; [exact Hv | rewrite Haff; split; [exact Hx | split; [exact Hy | exact Hc]]] | exact Haff].
  Qed.

  Theorem ec_affinify_sound : forall P,
    proj_on_curve P ->
    on_curve p a b (ec_affinify P) /\ ec_affinify P = proj_to_aff P.
  Proof.
    intros P HP. split; [apply proj_to_aff_on_curve; exact HP | reflexivity].
  Qed.

  (** ** 4. Arbitrary-a Jacobian Doubling (M = 3*X^2 + a*Z^4) and Addition *)

  Definition ec_jdouble (S : proj_pt) : proj_pt :=
    if Z.eqb (pz S) 0 then proj_O
    else
      let sx := px S in let sy := py S in let sz := pz S in
      let z2 := fsqr p sz in
      let z4 := fsqr p z2 in
      let x2 := fsqr p sx in
      let m_val := fadd p (fmul3 p x2) (fmul p a z4) in
      let z3 := fmul2 p (fmul p sy sz) in
      let y2 := fsqr p sy in
      let s_val := fmul4 p (fmul p sx y2) in
      let x3 := fsub p (fsqr p m_val) (fmul2 p s_val) in
      let y4_8 := fmul8 p (fsqr p y2) in
      let y3 := fsub p (fmul p m_val (fsub p s_val x3)) y4_8 in
      mkProj x3 y3 z3.

  Lemma ec_jdouble_valid : forall S, proj_valid (ec_jdouble S).
  Proof.
    intros [sx sy sz]. unfold ec_jdouble, proj_valid. simpl.
    destruct (Z.eqb_spec sz 0); simpl; [lia |].
    split; [apply fsub_bounds | split; [apply fsub_bounds | apply fmul2_bounds]].
  Qed.

  Theorem ec_jdouble_sound : forall S,
    proj_on_curve S ->
    proj_on_curve (ec_jdouble S) /\
    proj_to_aff (ec_jdouble S) = aff_add p a (proj_to_aff S) (proj_to_aff S).
  Proof.
    intros S HS.
    assert (Hv_res : proj_valid (ec_jdouble S)) by apply ec_jdouble_valid.
    assert (Haff_eq : proj_to_aff (ec_jdouble S) = aff_add p a (proj_to_aff S) (proj_to_aff S)).
    { destruct HS as [Hv [Hz0 | [Hznz Hc]]].
      - unfold ec_jdouble, proj_to_aff, ec_affinify. rewrite Hz0. reflexivity.
      - destruct (proj_to_aff_nz_coords S Hv Hznz) as [x1 [y1 [HSaff [Hx1 [Hy1 [Hsx Hsy]]]]]].
        rewrite HSaff.
        assert (Hz_feq : ~ feq p (pz S) 0) by (apply feq_nz_of_canon; [destruct Hv as [_ [_ ?]]; exact H | exact Hznz]).
        unfold ec_jdouble.
        destruct (Z.eqb_spec (pz S) 0); [lia |].
        cbn [aff_add]. rewrite Z.eqb_refl.
        remember (fmul2 p (fmul p (py S) (pz S))) as z3 eqn:Ez3.
        assert (Hz3_feq : feq p z3 (2 * y1 * (pz S * pz S * pz S * pz S))).
        { rewrite Ez3. norm_feq. rewrite Hsy. ring. }
        destruct (Z.eqb_spec y1 (fneg p y1)) as [Hy0_eq | Hy_nz].
        + assert (Hy1_0 : feq p y1 0).
          { assert (H2y : feq p (2 * y1) 0).
            { setoid_replace (2 * y1) with (y1 - (- y1)) by ring.
              rewrite <- (feq_fneg p Hp3 y1), <- Hy0_eq. ring. }
            destruct (feq_mul_eq0 p Hp Hp3 2 y1 H2y) as [H2 | H0];
              [exfalso; exact (feq_2_nz p Hp3 H2) | exact H0]. }
          assert (Hz3_0 : z3 = 0).
          { apply (feq_canon p); [rewrite Ez3; apply fmul2_bounds | lia |].
            rewrite Hz3_feq, Hy1_0. ring. }
          cbv zeta. unfold proj_to_aff, ec_affinify. cbn [pz px py]. try rewrite <- Ez3. rewrite Hz3_0. reflexivity.
        + assert (Hy1_nz : ~ feq p y1 0).
          { intro H0. apply Hy_nz.
            assert (Hy10 : y1 = 0) by (apply (feq_canon p); [exact Hy1 | lia | exact H0]).
            subst y1. unfold fneg. rewrite Z.mod_0_l by lia. reflexivity. }
          assert (Hz3_nz : z3 <> 0).
          { intro H0.
            assert (Hfeq0 : feq p (2 * y1 * (pz S * pz S * pz S * pz S)) 0)
              by (rewrite <- Hz3_feq, H0; reflexivity).
            apply (feq_mul_nz p Hp Hp3 (2 * y1) (pz S * pz S * pz S * pz S)).
            - apply (feq_mul_nz p Hp Hp3); [exact (feq_2_nz p Hp3) | exact Hy1_nz].
            - repeat apply (feq_mul_nz p Hp Hp3); exact Hz_feq.
            - exact Hfeq0. }
          cbv zeta.
          apply proj_to_aff_eq_pt.
          * unfold proj_valid. cbn [px py pz].
            split; [apply fsub_bounds | split; [apply fsub_bounds | rewrite Ez3; apply fmul2_bounds]].
          * cbn [pz]. exact Hz3_nz.
          * apply fsub_bounds.
          * apply fsub_bounds.
          * cbn [px py pz]. rewrite Hz3_feq. norm_feq. rewrite Hsx, Hsy. field. split; [exact Hy1_nz | exact (feq_2_nz p Hp3)].
          * cbn [px py pz]. rewrite Hz3_feq. norm_feq. rewrite Hsx, Hsy. field. split; [exact Hy1_nz | exact (feq_2_nz p Hp3)]. }
    split; [apply proj_on_curve_of_aff; [exact Hv_res | rewrite Haff_eq; apply (aff_add_on_curve p Hp Hp3 a b); apply proj_to_aff_on_curve; exact HS] | exact Haff_eq].
  Qed.

  Definition ec_jadd (S T : proj_pt) : proj_pt :=
    let sx := px S in let sy := py S in let sz := pz S in
    let tx := px T in let ty := py T in let tz := pz T in
    let r4 := fsqr p tz in let r5 := fmul p sx r4 in let r6 := fmul p tz r4 in
    let r7 := fmul p sy r6 in let r25 := fmul p sz tz in
    let t1 := if Z.eqb tz 1 then sx else r5 in
    let t2 := if Z.eqb tz 1 then sy else r7 in
    let t3 := if Z.eqb tz 1 then sz else r25 in
    let r9 := fsqr p sz in let r10 := fmul p tx r9 in let r11 := fmul p sz r9 in
    let r12 := fmul p ty r11 in let r13 := fsub p t1 r10 in let r14 := fsub p t2 r12 in
    if Z.eqb r13 0 then
      if Z.eqb r14 0 then mkProj 0 0 0 else proj_O
    else
      let r22 := fsub p (fmul2 p t1) r13 in let r23 := fsub p (fmul2 p t2) r14 in
      let r27 := fmul p t3 r13 in let r28 := fsqr p r13 in let r29 := fmul p r13 r28 in
      let r30 := fmul p r22 r28 in let r31 := fsqr p r14 in let r32 := fsub p r31 r30 in
      let r33 := fsub p r30 (fmul2 p r32) in let r34 := fmul p r14 r33 in
      let r35 := fmul p r23 r29 in let r36 := fsub p r34 r35 in
      mkProj r32 (fdiv2 p r36) r27.

  Lemma ec_jadd_valid : forall S T, proj_valid (ec_jadd S T).
  Proof.
    intros [sx sy sz] [tx ty tz]. unfold ec_jadd, proj_valid. simpl.
    destruct (Z.eqb _ 0); [destruct (Z.eqb _ 0); simpl; lia |].
    simpl. split; [apply fsub_bounds | split; [apply fdiv2_bounds, fsub_bounds | apply fmul_bounds]].
  Qed.

  Theorem ec_jadd_sound : forall S T,
    proj_on_curve S -> proj_on_curve T ->
    pz S <> 0 -> pz T <> 0 ->
    (proj_to_aff S = proj_to_aff T -> ec_jadd S T = mkProj 0 0 0) /\
    (proj_to_aff S <> proj_to_aff T ->
       ec_jadd S T <> mkProj 0 0 0 /\
       proj_on_curve (ec_jadd S T) /\
       proj_to_aff (ec_jadd S T) = aff_add p a (proj_to_aff S) (proj_to_aff T)).
  Proof.
    intros S T HS HT Hsz Htz.
    destruct HS as [HvS HS_c]. destruct HT as [HvT HT_c].
    destruct (proj_to_aff_nz_coords S HvS Hsz) as [x1 [y1 [HSaff [Hx1 [Hy1 [Hsx Hsy]]]]]].
    destruct (proj_to_aff_nz_coords T HvT Htz) as [x2 [y2 [HTaff [Hx2 [Hy2 [Htx Hty]]]]]].
    assert (Hsz_f : ~ feq p (pz S) 0) by (apply feq_nz_of_canon; [destruct HvS as [_ [_ ?]]; exact H | exact Hsz]).
    assert (Htz_f : ~ feq p (pz T) 0) by (apply feq_nz_of_canon; [destruct HvT as [_ [_ ?]]; exact H | exact Htz]).
    assert (HZ_f : ~ feq p (pz S * pz T) 0) by (apply (feq_mul_nz p Hp Hp3); assumption).
    unfold ec_jadd.
    set (t1 := if Z.eqb (pz T) 1 then px S else fmul p (px S) (fsqr p (pz T))).
    set (t2 := if Z.eqb (pz T) 1 then py S else fmul p (py S) (fmul p (pz T) (fsqr p (pz T)))).
    set (t3 := if Z.eqb (pz T) 1 then pz S else fmul p (pz S) (pz T)).
    assert (Ht1 : feq p t1 (x1 * (pz S * pz T) * (pz S * pz T))).
    { unfold t1. destruct (Z.eqb_spec (pz T) 1) as [E1 | _]; [rewrite Hsx, E1; ring | norm_feq; rewrite Hsx; ring]. }
    assert (Ht2 : feq p t2 (y1 * (pz S * pz T) * (pz S * pz T) * (pz S * pz T))).
    { unfold t2. destruct (Z.eqb_spec (pz T) 1) as [E1 | _]; [rewrite Hsy, E1; ring | norm_feq; rewrite Hsy; ring]. }
    assert (Ht3 : feq p t3 (pz S * pz T)).
    { unfold t3. destruct (Z.eqb_spec (pz T) 1) as [E1 | _]; [rewrite E1; ring | norm_feq; ring]. }
    set (r10 := fmul p (px T) (fsqr p (pz S))).
    set (r12 := fmul p (py T) (fmul p (pz S) (fsqr p (pz S)))).
    assert (Hr10 : feq p r10 (x2 * (pz S * pz T) * (pz S * pz T))) by (unfold r10; norm_feq; rewrite Htx; ring).
    assert (Hr12 : feq p r12 (y2 * (pz S * pz T) * (pz S * pz T) * (pz S * pz T))) by (unfold r12; norm_feq; rewrite Hty; ring).
    set (r13 := fsub p t1 r10).
    set (r14 := fsub p t2 r12).
    assert (Hr13 : feq p r13 ((x1 - x2) * (pz S * pz T) * (pz S * pz T))).
    { unfold r13. norm_feq. rewrite Ht1, Hr10. ring. }
    assert (Hr14 : feq p r14 ((y1 - y2) * (pz S * pz T) * (pz S * pz T) * (pz S * pz T))).
    { unfold r14. norm_feq. rewrite Ht2, Hr12. ring. }
    assert (Hr13_iff : r13 = 0 <-> x1 = x2).
    { split.
      - intro H0. apply (feq_canon p); [exact Hx1 | exact Hx2 |].
        apply (feq_move_0 p Hp Hp3).
        assert (Hfeq0 : feq p ((x1 - x2) * ((pz S * pz T) * (pz S * pz T))) 0).
        { setoid_replace ((x1 - x2) * ((pz S * pz T) * (pz S * pz T)))
            with ((x1 - x2) * (pz S * pz T) * (pz S * pz T)) by ring.
          rewrite <- Hr13, H0. reflexivity. }
        destruct (feq_mul_eq0 p Hp Hp3 _ _ Hfeq0) as [Hx0 | HZ0]; [exact Hx0 |].
        exfalso. exact (feq_mul_nz p Hp Hp3 _ _ HZ_f HZ_f HZ0).
      - intro Hx. apply (feq_canon p); [unfold r13; apply fsub_bounds | lia |].
        rewrite Hr13, Hx. ring. }
    assert (Hr14_iff : r14 = 0 <-> y1 = y2).
    { split.
      - intro H0. apply (feq_canon p); [exact Hy1 | exact Hy2 |].
        apply (feq_move_0 p Hp Hp3).
        assert (Hfeq0 : feq p ((y1 - y2) * ((pz S * pz T) * ((pz S * pz T) * (pz S * pz T)))) 0).
        { setoid_replace ((y1 - y2) * ((pz S * pz T) * ((pz S * pz T) * (pz S * pz T))))
            with ((y1 - y2) * (pz S * pz T) * (pz S * pz T) * (pz S * pz T)) by ring.
          rewrite <- Hr14, H0. reflexivity. }
        destruct (feq_mul_eq0 p Hp Hp3 _ _ Hfeq0) as [Hy0 | HZ0]; [exact Hy0 |].
        exfalso. exact (feq_mul_nz p Hp Hp3 _ _ HZ_f (feq_mul_nz p Hp Hp3 _ _ HZ_f HZ_f) HZ0).
      - intro Hy. apply (feq_canon p); [unfold r14; apply fsub_bounds | lia |].
        rewrite Hr14, Hy. ring. }
    split.
    - intro Heq. rewrite HSaff, HTaff in Heq. injection Heq as Hx Hy.
      assert (E13 : r13 = 0) by (apply Hr13_iff; exact Hx).
      assert (E14 : r14 = 0) by (apply Hr14_iff; exact Hy).
      cbv zeta. fold t1 t2 t3 r10 r12 r13 r14. rewrite E13, E14. reflexivity.
    - intro Hneq. rewrite HSaff, HTaff in Hneq.
      cbv zeta. fold t1 t2 t3 r10 r12 r13 r14.
      destruct (Z.eqb_spec r13 0) as [E13 | H13nz].
      + assert (Hx : x1 = x2) by (apply Hr13_iff; exact E13).
        destruct (Z.eqb_spec r14 0) as [E14 | H14nz].
        * exfalso. apply Hneq. f_equal; [exact Hx | apply Hr14_iff; exact E14].
        * assert (Hy : y1 <> y2) by (intro Hy; apply H14nz, Hr14_iff; exact Hy).
          assert (HocS : on_curve p a b (AffPt x1 y1))
            by (rewrite <- HSaff; apply proj_to_aff_on_curve; split; assumption).
          assert (HocT : on_curve p a b (AffPt x2 y2))
            by (rewrite <- HTaff; apply proj_to_aff_on_curve; split; assumption).
          subst x2.
          destruct (same_x_y_cases p Hp Hp3 a b x1 y1 y2 HocS HocT) as [Heq | Hopp]; [lia |].
          split; [discriminate |].
          split; [exact proj_O_on_curve |].
          rewrite HSaff, HTaff. cbn [aff_add]. rewrite Z.eqb_refl.
          rewrite Hopp, Z.eqb_refl. reflexivity.
      + assert (Hx : x1 <> x2) by (intro Hx; apply H13nz, Hr13_iff; exact Hx).
        assert (Hdx : ~ feq p (x2 - x1) 0) by (apply (feq_sub_nz p Hp Hp3); lia).
        set (r27 := fmul p t3 r13).
        assert (Hr27_f : feq p r27 ((x1 - x2) * (pz S * pz T) * (pz S * pz T) * (pz S * pz T))).
        { unfold r27. norm_feq. rewrite Ht3, Hr13. ring. }
        assert (Hr27_nz : r27 <> 0).
        { intro H0.
          assert (Hfeq0 : feq p ((x2 - x1) * ((pz S * pz T) * ((pz S * pz T) * (pz S * pz T)))) 0).
          { setoid_replace ((x2 - x1) * ((pz S * pz T) * ((pz S * pz T) * (pz S * pz T))))
              with (- ((x1 - x2) * (pz S * pz T) * (pz S * pz T) * (pz S * pz T))) by ring.
            rewrite <- Hr27_f, H0. ring. }
          destruct (feq_mul_eq0 p Hp Hp3 _ _ Hfeq0) as [Hd | HZ]; [exact (Hdx Hd) |].
          exact (feq_mul_nz p Hp Hp3 _ _ HZ_f (feq_mul_nz p Hp Hp3 _ _ HZ_f HZ_f) HZ). }
        set (res := mkProj
          (fsub p (fsqr p r14) (fmul p (fsub p (fmul2 p t1) r13) (fsqr p r13)))
          (fdiv2 p (fsub p (fmul p r14 (fsub p (fmul p (fsub p (fmul2 p t1) r13) (fsqr p r13))
                                             (fmul2 p (fsub p (fsqr p r14) (fmul p (fsub p (fmul2 p t1) r13) (fsqr p r13))))))
                           (fmul p (fsub p (fmul2 p t2) r14) (fmul p r13 (fsqr p r13)))))
          r27).
        assert (Hv_res : proj_valid res).
        { unfold proj_valid, res. simpl.
          split; [apply fsub_bounds | split; [apply fdiv2_bounds, fsub_bounds | unfold r27; apply fmul_bounds]]. }
        assert (Haff_res : proj_to_aff res = aff_add p a (proj_to_aff S) (proj_to_aff T)).
        { rewrite HSaff, HTaff. cbn [aff_add].
          destruct (Z.eqb_spec x1 x2); [lia |].
          cbv zeta.
          apply proj_to_aff_eq_pt; [exact Hv_res | exact Hr27_nz | apply fsub_bounds | apply fsub_bounds | |].
          - simpl. norm_feq. rewrite Hr27_f, Hr14, Ht1, Hr13.
            field. exact Hdx.
          - simpl. rewrite feq_fdiv2_val. norm_feq. rewrite Hr27_f, Hr14, Ht1, Ht2, Hr13.
            field. split; [exact Hdx | exact (feq_2_nz p Hp3)]. }
        split; [intro H; injection H as _ _ H0; exact (Hr27_nz H0) |].
        split.
        * apply proj_on_curve_of_aff; [exact Hv_res |].
          rewrite Haff_res. apply (aff_add_on_curve p Hp Hp3 a b);
            apply proj_to_aff_on_curve; split; assumption.
        * exact Haff_res.
  Qed.

  Definition ec_jadd_full (S T : proj_pt) : proj_pt :=
    if Z.eqb (pz S) 0 then T
    else if Z.eqb (pz T) 0 then S
    else
      let R := ec_jadd S T in
      if andb (Z.eqb (px R) 0) (andb (Z.eqb (py R) 0) (Z.eqb (pz R) 0)) then
        ec_jdouble S
      else R.

  Definition ec_jsub_full (S T : proj_pt) : proj_pt :=
    ec_jadd_full S (mkProj (px T) (fneg p (py T)) (pz T)).

  Theorem ec_jadd_full_sound : forall S T,
    proj_on_curve S -> proj_on_curve T ->
    proj_on_curve (ec_jadd_full S T) /\
    proj_to_aff (ec_jadd_full S T) = aff_add p a (proj_to_aff S) (proj_to_aff T).
  Proof.
    intros S T HS HT. unfold ec_jadd_full.
    destruct (Z.eqb_spec (pz S) 0) as [Hsz0 | Hsz].
    - split; [exact HT |].
      replace (proj_to_aff S) with AffInf by (unfold proj_to_aff, ec_affinify; rewrite Hsz0; reflexivity).
      reflexivity.
    - destruct (Z.eqb_spec (pz T) 0) as [Htz0 | Htz].
      + split; [exact HS |].
        replace (proj_to_aff T) with AffInf by (unfold proj_to_aff, ec_affinify; rewrite Htz0; reflexivity).
        rewrite aff_add_id_r. reflexivity.
      + destruct (ec_jadd_sound S T HS HT Hsz Htz) as [Heq Hneq].
        destruct (aff_pt_eq_dec (proj_to_aff S) (proj_to_aff T)) as [Hs_eq | Hs_neq].
        * rewrite (Heq Hs_eq). simpl. rewrite <- Hs_eq. apply ec_jdouble_sound; exact HS.
        * destruct (Hneq Hs_neq) as [Hnz [Hoc Haff]].
          assert (Hb0 : andb (Z.eqb (px (ec_jadd S T)) 0)
                             (andb (Z.eqb (py (ec_jadd S T)) 0) (Z.eqb (pz (ec_jadd S T)) 0)) = false).
          { destruct (ec_jadd S T) as [rx ry rz] eqn:ER. simpl.
            destruct (Z.eqb_spec rx 0); [| reflexivity].
            destruct (Z.eqb_spec ry 0); [| reflexivity].
            destruct (Z.eqb_spec rz 0); [| reflexivity].
            subst. exfalso. exact (Hnz eq_refl). }
          rewrite Hb0. split; assumption.
  Qed.

  Lemma proj_neg_sound : forall T,
    proj_on_curve T ->
    proj_on_curve (mkProj (px T) (fneg p (py T)) (pz T)) /\
    proj_to_aff (mkProj (px T) (fneg p (py T)) (pz T)) = aff_neg p (proj_to_aff T).
  Proof.
    intros T HT.
    assert (Hv : proj_valid (mkProj (px T) (fneg p (py T)) (pz T))).
    { destruct HT as [[Hx [Hy Hz]] _]. unfold proj_valid. simpl.
      split; [exact Hx | split; [apply (fneg_bounds p Hp3) | exact Hz]]. }
    assert (Haff : proj_to_aff (mkProj (px T) (fneg p (py T)) (pz T)) = aff_neg p (proj_to_aff T)).
    { destruct (Z.eq_dec (pz T) 0) as [Hz0 | Hznz].
      - unfold proj_to_aff, ec_affinify. simpl. rewrite Hz0. reflexivity.
      - destruct HT as [HvT _].
        destruct (proj_to_aff_nz_coords T HvT Hznz) as [ax [ay [HTaff [Hax [Hay [Htx Hty]]]]]].
        rewrite HTaff. cbn [aff_neg].
        apply proj_to_aff_eq_pt; [exact Hv | exact Hznz | exact Hax | apply (fneg_bounds p Hp3) | simpl; exact Htx |].
        simpl. norm_feq. rewrite Hty. ring. }
    split; [apply proj_on_curve_of_aff; [exact Hv | rewrite Haff; apply (aff_neg_on_curve p Hp Hp3 a b); apply proj_to_aff_on_curve; exact HT] | exact Haff].
  Qed.

  Theorem ec_jsub_full_sound : forall S T,
    proj_on_curve S -> proj_on_curve T ->
    proj_on_curve (ec_jsub_full S T) /\
    proj_to_aff (ec_jsub_full S T) = aff_add p a (proj_to_aff S) (aff_neg p (proj_to_aff T)).
  Proof.
    intros S T HS HT. unfold ec_jsub_full.
    destruct (proj_neg_sound T HT) as [Hneg_oc Hneg_aff].
    destruct (ec_jadd_full_sound S _ HS Hneg_oc) as [Hoc Haff].
    rewrite Hneg_aff in Haff. split; assumption.
  Qed.

  (** ** 5. 257-Step 3k-NAF Signed Binary Scalar Multiplication *)

  Definition ec_mult_naf_step (R Sp : proj_pt) (d bit_idx : Z) : proj_pt :=
    let D := ec_jdouble R in
    let hi := bit_at (3 * d) bit_idx in
    let ki := bit_at d bit_idx in
    if andb (Z.eqb hi 1) (Z.eqb ki 0) then ec_jadd_full D Sp
    else if andb (Z.eqb hi 0) (Z.eqb ki 1) then ec_jsub_full D Sp
    else D.

  Fixpoint ec_mult_naf_loop (d : Z) (Sp : proj_pt) (step : nat) : proj_pt :=
    match step with
    | O => proj_O
    | S s =>
        let R := ec_mult_naf_loop d Sp s in
        ec_mult_naf_step R Sp d (257 - Z.of_nat s)
    end.

  Definition ec_mult_naf (d : Z) (S : proj_pt) : proj_pt :=
    if orb (Z.eqb d 0) (Z.eqb (pz S) 0) then proj_O
    else if Z.eqb d 1 then S
    else
      let Sp := if Z.eqb (pz S) 1 then S else ec_projectify (ec_affinify S) in
      ec_mult_naf_loop d Sp 257.

  Lemma ec_mult_naf_loop_invariant : forall d Sp step,
    0 <= d < 2 ^ 256 -> (step <= 257)%nat ->
    proj_on_curve Sp ->
    let R := ec_mult_naf_loop d Sp step in
    proj_on_curve R /\
    proj_to_aff R =
      aff_mul p a (3 * d / 2 ^ (258 - Z.of_nat step) - d / 2 ^ (258 - Z.of_nat step)) (proj_to_aff Sp).
  Proof.
    intros d Sp step Hd Hle HSp.
    induction step as [| s IH].
    - cbn [ec_mult_naf_loop Z.of_nat]. rewrite Z.sub_0_r.
      assert (H3d : 3 * d / 2 ^ 258 = 0).
      { apply Z.div_small. assert (2 ^ 258 = 4 * 2 ^ 256) by (change 258 with (2 + 256); rewrite Z.pow_add_r by lia; reflexivity). lia. }
      assert (Hd0 : d / 2 ^ 258 = 0).
      { apply Z.div_small. assert (2 ^ 258 = 4 * 2 ^ 256) by (change 258 with (2 + 256); rewrite Z.pow_add_r by lia; reflexivity). lia. }
      rewrite H3d, Hd0. split; [exact proj_O_on_curve | reflexivity].
    - destruct (IH ltac:(lia)) as [HR_oc HR_aff].
      cbn [ec_mult_naf_loop]. unfold ec_mult_naf_step. cbv zeta.
      remember (ec_mult_naf_loop d Sp s) as R eqn:ER.
      remember (257 - Z.of_nat s) as i eqn:Ei.
      assert (Hi : 0 <= i) by lia.
      assert (Hi1 : 258 - Z.of_nat s = i + 1) by lia.
      assert (Hi0 : 258 - Z.of_nat (S s) = i) by lia.
      rewrite Hi0. rewrite Hi1 in HR_aff.
      remember (3 * d / 2 ^ (i + 1) - d / 2 ^ (i + 1)) as q eqn:Eq.
      assert (Hstep_arith :
        3 * d / 2 ^ i - d / 2 ^ i = 2 * q + (bit_at (3 * d) i - bit_at d i)).
      { rewrite Eq, (div_pow2_step (3 * d) i Hi), (div_pow2_step d i Hi). lia. }
      assert (HSp_aff : on_curve p a b (proj_to_aff Sp)) by (apply proj_to_aff_on_curve; exact HSp).
      destruct (ec_jdouble_sound R HR_oc) as [HD_oc HD_aff].
      rewrite HR_aff in HD_aff.
      assert (HD_mul : proj_to_aff (ec_jdouble R) = aff_mul p a (2 * q) (proj_to_aff Sp)).
      { rewrite HD_aff, <- (aff_mul_add p Hp Hp3 a b Hns q q _ HSp_aff). f_equal. lia. }
      destruct (bit_at_01 (3 * d) i) as [Hh | Hh];
      destruct (bit_at_01 d i) as [Hk | Hk];
      rewrite Hh, Hk in *; cbn [Z.eqb Pos.eqb andb].
      + split; [exact HD_oc | rewrite HD_mul, Hstep_arith; f_equal; lia].
      + destruct (ec_jsub_full_sound (ec_jdouble R) Sp HD_oc HSp) as [Hres_oc Hres_aff].
        split; [exact Hres_oc |].
        rewrite Hres_aff, HD_mul, Hstep_arith.
        replace (2 * q + (0 - 1)) with (2 * q - 1) by lia.
        rewrite (aff_mul_sub p Hp Hp3 a b Hns (2 * q) 1 _ HSp_aff), aff_mul_1. reflexivity.
      + destruct (ec_jadd_full_sound (ec_jdouble R) Sp HD_oc HSp) as [Hres_oc Hres_aff].
        split; [exact Hres_oc |].
        rewrite Hres_aff, HD_mul, Hstep_arith.
        replace (2 * q + (1 - 0)) with (2 * q + 1) by lia.
        rewrite (aff_mul_add p Hp Hp3 a b Hns (2 * q) 1 _ HSp_aff), aff_mul_1. reflexivity.
      + split; [exact HD_oc | rewrite HD_mul, Hstep_arith; f_equal; lia].
  Qed.

  Theorem ec_mult_naf_sound : forall d S,
    0 <= d < 2 ^ 256 -> proj_on_curve S ->
    proj_on_curve (ec_mult_naf d S) /\
    proj_to_aff (ec_mult_naf d S) = aff_mul p a d (proj_to_aff S).
  Proof.
    intros d S Hd HS. unfold ec_mult_naf.
    destruct (Z.eqb_spec d 0) as [Hd0 | Hdnz].
    - subst d. simpl. split; [exact proj_O_on_curve | reflexivity].
    - destruct (Z.eqb_spec (pz S) 0) as [Hsz0 | Hsznz].
      + simpl. split; [exact proj_O_on_curve |].
        replace (proj_to_aff S) with AffInf by (unfold proj_to_aff, ec_affinify; rewrite Hsz0; reflexivity).
        rewrite aff_mul_inf. reflexivity.
      + cbn [orb]. destruct (Z.eqb_spec d 1) as [Hd1 | Hdne1].
        * subst d. rewrite aff_mul_1. split; [exact HS | reflexivity].
        * assert (HSp : proj_on_curve (if Z.eqb (pz S) 1 then S else ec_projectify (ec_affinify S)) /\
                        proj_to_aff (if Z.eqb (pz S) 1 then S else ec_projectify (ec_affinify S)) = proj_to_aff S).
          { destruct (Z.eqb_spec (pz S) 1); [split; [exact HS | reflexivity] |].
            apply ec_projectify_sound. apply proj_to_aff_on_curve; exact HS. }
          destruct HSp as [HSp_oc HSp_aff].
          destruct (ec_mult_naf_loop_invariant d _ 257 Hd ltac:(lia) HSp_oc) as [Hres_oc Hres_aff].
          split; [exact Hres_oc |].
          cbv zeta. rewrite Hres_aff, HSp_aff. f_equal.
          replace (258 - Z.of_nat 257) with 1 by lia.
          change (2 ^ 1) with 2.
          pose proof (Z.div_mod d 2 ltac:(lia)) as Hdm.
          pose proof (Z.mod_pos_bound d 2 ltac:(lia)) as Hmb.
          assert (H3d : 3 * d / 2 = 3 * (d / 2) + (d mod 2)).
          { assert (Hmod : d mod 2 = 0 \/ d mod 2 = 1) by lia.
            destruct Hmod as [Hm | Hm].
            - replace (3 * d) with ((3 * (d / 2)) * 2) by lia. rewrite Z.div_mul by lia. lia.
            - replace (3 * d) with (1 + (3 * (d / 2) + 1) * 2) by lia.
              rewrite Z.div_add, (Z.div_small 1 2) by lia. lia. }
          lia.
  Qed.

  (** ** 5b. 385-Step 3k-NAF Signed Binary Scalar Multiplication (384-bit Scalars) *)

  Fixpoint ec_mult_naf_loop_384 (d : Z) (Sp : proj_pt) (step : nat) : proj_pt :=
    match step with
    | O => proj_O
    | S s =>
        let R := ec_mult_naf_loop_384 d Sp s in
        ec_mult_naf_step R Sp d (385 - Z.of_nat s)
    end.

  Definition ec_mult_naf_384 (d : Z) (S : proj_pt) : proj_pt :=
    if orb (Z.eqb d 0) (Z.eqb (pz S) 0) then proj_O
    else if Z.eqb d 1 then S
    else
      let Sp := if Z.eqb (pz S) 1 then S else ec_projectify (ec_affinify S) in
      ec_mult_naf_loop_384 d Sp 385.

  Lemma ec_mult_naf_loop_384_invariant : forall d Sp step,
    0 <= d < 2 ^ 384 -> (step <= 385)%nat ->
    proj_on_curve Sp ->
    let R := ec_mult_naf_loop_384 d Sp step in
    proj_on_curve R /\
    proj_to_aff R =
      aff_mul p a (3 * d / 2 ^ (386 - Z.of_nat step) - d / 2 ^ (386 - Z.of_nat step)) (proj_to_aff Sp).
  Proof.
    intros d Sp step Hd Hle HSp.
    induction step as [| s IH].
    - cbn [ec_mult_naf_loop_384 Z.of_nat]. rewrite Z.sub_0_r.
      assert (H3d : 3 * d / 2 ^ 386 = 0).
      { apply Z.div_small. assert (2 ^ 386 = 4 * 2 ^ 384) by (change 386 with (2 + 384); rewrite Z.pow_add_r by lia; reflexivity). lia. }
      assert (Hd0 : d / 2 ^ 386 = 0).
      { apply Z.div_small. assert (2 ^ 386 = 4 * 2 ^ 384) by (change 386 with (2 + 384); rewrite Z.pow_add_r by lia; reflexivity). lia. }
      rewrite H3d, Hd0. split; [exact proj_O_on_curve | reflexivity].
    - destruct (IH ltac:(lia)) as [HR_oc HR_aff].
      cbn [ec_mult_naf_loop_384]. unfold ec_mult_naf_step. cbv zeta.
      remember (ec_mult_naf_loop_384 d Sp s) as R eqn:ER.
      remember (385 - Z.of_nat s) as i eqn:Ei.
      assert (Hi : 0 <= i) by lia.
      assert (Hi1 : 386 - Z.of_nat s = i + 1) by lia.
      assert (Hi0 : 386 - Z.of_nat (S s) = i) by lia.
      rewrite Hi0. rewrite Hi1 in HR_aff.
      remember (3 * d / 2 ^ (i + 1) - d / 2 ^ (i + 1)) as q eqn:Eq.
      assert (Hstep_arith :
        3 * d / 2 ^ i - d / 2 ^ i = 2 * q + (bit_at (3 * d) i - bit_at d i)).
      { rewrite Eq, (div_pow2_step (3 * d) i Hi), (div_pow2_step d i Hi). lia. }
      assert (HSp_aff : on_curve p a b (proj_to_aff Sp)) by (apply proj_to_aff_on_curve; exact HSp).
      destruct (ec_jdouble_sound R HR_oc) as [HD_oc HD_aff].
      rewrite HR_aff in HD_aff.
      assert (HD_mul : proj_to_aff (ec_jdouble R) = aff_mul p a (2 * q) (proj_to_aff Sp)).
      { rewrite HD_aff, <- (aff_mul_add p Hp Hp3 a b Hns q q _ HSp_aff). f_equal. lia. }
      destruct (bit_at_01 (3 * d) i) as [Hh | Hh];
      destruct (bit_at_01 d i) as [Hk | Hk];
      rewrite Hh, Hk in *; cbn [Z.eqb Pos.eqb andb].
      + split; [exact HD_oc | rewrite HD_mul, Hstep_arith; f_equal; lia].
      + destruct (ec_jsub_full_sound (ec_jdouble R) Sp HD_oc HSp) as [Hres_oc Hres_aff].
        split; [exact Hres_oc |].
        rewrite Hres_aff, HD_mul, Hstep_arith.
        replace (2 * q + (0 - 1)) with (2 * q - 1) by lia.
        rewrite (aff_mul_sub p Hp Hp3 a b Hns (2 * q) 1 _ HSp_aff), aff_mul_1. reflexivity.
      + destruct (ec_jadd_full_sound (ec_jdouble R) Sp HD_oc HSp) as [Hres_oc Hres_aff].
        split; [exact Hres_oc |].
        rewrite Hres_aff, HD_mul, Hstep_arith.
        replace (2 * q + (1 - 0)) with (2 * q + 1) by lia.
        rewrite (aff_mul_add p Hp Hp3 a b Hns (2 * q) 1 _ HSp_aff), aff_mul_1. reflexivity.
      + split; [exact HD_oc | rewrite HD_mul, Hstep_arith; f_equal; lia].
  Qed.

  Theorem ec_mult_naf_384_sound : forall d S,
    0 <= d < 2 ^ 384 -> proj_on_curve S ->
    proj_on_curve (ec_mult_naf_384 d S) /\
    proj_to_aff (ec_mult_naf_384 d S) = aff_mul p a d (proj_to_aff S).
  Proof.
    intros d S Hd HS. unfold ec_mult_naf_384.
    destruct (Z.eqb_spec d 0) as [Hd0 | Hdnz].
    - subst d. simpl. split; [exact proj_O_on_curve | reflexivity].
    - destruct (Z.eqb_spec (pz S) 0) as [Hsz0 | Hsznz].
      + simpl. split; [exact proj_O_on_curve |].
        replace (proj_to_aff S) with AffInf by (unfold proj_to_aff, ec_affinify; rewrite Hsz0; reflexivity).
        rewrite aff_mul_inf. reflexivity.
      + cbn [orb]. destruct (Z.eqb_spec d 1) as [Hd1 | Hdne1].
        * subst d. rewrite aff_mul_1. split; [exact HS | reflexivity].
        * assert (HSp : proj_on_curve (if Z.eqb (pz S) 1 then S else ec_projectify (ec_affinify S)) /\
                        proj_to_aff (if Z.eqb (pz S) 1 then S else ec_projectify (ec_affinify S)) = proj_to_aff S).
          { destruct (Z.eqb_spec (pz S) 1); [split; [exact HS | reflexivity] |].
            apply ec_projectify_sound. apply proj_to_aff_on_curve; exact HS. }
          destruct HSp as [HSp_oc HSp_aff].
          destruct (ec_mult_naf_loop_384_invariant d _ 385 Hd ltac:(lia) HSp_oc) as [Hres_oc Hres_aff].
          split; [exact Hres_oc |].
          cbv zeta. rewrite Hres_aff, HSp_aff. f_equal.
          replace (386 - Z.of_nat 385) with 1 by lia.
          change (2 ^ 1) with 2.
          pose proof (Z.div_mod d 2 ltac:(lia)) as Hdm.
          pose proof (Z.mod_pos_bound d 2 ltac:(lia)) as Hmb.
          assert (H3d : 3 * d / 2 = 3 * (d / 2) + (d mod 2)).
          { assert (Hmod : d mod 2 = 0 \/ d mod 2 = 1) by lia.
            destruct Hmod as [Hm | Hm].
            - replace (3 * d) with ((3 * (d / 2)) * 2) by lia. rewrite Z.div_mul by lia. lia.
            - replace (3 * d) with (1 + (3 * (d / 2) + 1) * 2) by lia.
              rewrite Z.div_add, (Z.div_small 1 2) by lia. lia. }
          lia.
  Qed.

  (** ** 6. 257-Step Solinas Twin Multiplication *)

  Definition ec_twin_F (t : Z) : Z :=
    if andb (Z.leb 18 t) (Z.ltb t 22) then 9
    else if andb (Z.leb 14 t) (Z.ltb t 18) then 10
    else if andb (Z.leb 22 t) (Z.ltb t 24) then 11
    else if andb (Z.leb 4 t) (Z.ltb t 12) then 14
    else 12.

  Definition ec_twin_H (c : Z) : Z :=
    if Z.eqb (c / 32) 0 then c mod 32 else 31 - (c mod 32).

  Definition ec_twin_U (c h_self h_other : Z) : Z :=
    if Z.ltb h_self (ec_twin_F h_other) then 0
    else if Z.eqb (c / 32) 0 then 1 else -1.

  Definition ec_twin_next_c (c u ek : Z) : Z :=
    let b_u  := if Z.eqb u 0 then 0 else 1 in
    let b_c1 := (c / 16) mod 2 in
    let msb  := if Z.eqb b_u b_c1 then 0 else 1 in
    msb * 32 + (c mod 16) * 2 + ek.

  Definition ec_twin_step_pt (R : proj_pt) (u0 u1 : Z) (S T SpT SmT : proj_pt) : proj_pt :=
    let D := ec_jdouble R in
    if andb (Z.eqb u0 (-1)) (Z.eqb u1 (-1)) then ec_jsub_full D SpT
    else if andb (Z.eqb u0 (-1)) (Z.eqb u1 0) then ec_jsub_full D S
    else if andb (Z.eqb u0 (-1)) (Z.eqb u1 1) then ec_jsub_full D SmT
    else if andb (Z.eqb u0 0) (Z.eqb u1 (-1)) then ec_jsub_full D T
    else if andb (Z.eqb u0 0) (Z.eqb u1 1) then ec_jadd_full D T
    else if andb (Z.eqb u0 1) (Z.eqb u1 (-1)) then ec_jadd_full D SmT
    else if andb (Z.eqb u0 1) (Z.eqb u1 0) then ec_jadd_full D S
    else if andb (Z.eqb u0 1) (Z.eqb u1 1) then ec_jadd_full D SpT
    else D.

  Fixpoint ec_twin_loop (d0 d1 : Z) (S T SpT SmT : proj_pt) (step : nat) : Z * Z * proj_pt :=
    match step with
    | O => (Z.shiftr d0 252 mod 16, Z.shiftr d1 252 mod 16, proj_O)
    | S s =>
        let '(c0, c1, R) := ec_twin_loop d0 d1 S T SpT SmT s in
        let h0 := ec_twin_H c0 in
        let h1 := ec_twin_H c1 in
        let u0 := ec_twin_U c0 h0 h1 in
        let u1 := ec_twin_U c1 h1 h0 in
        let e0k := if Nat.ltb s 252 then bit_at d0 (251 - Z.of_nat s) else 0 in
        let e1k := if Nat.ltb s 252 then bit_at d1 (251 - Z.of_nat s) else 0 in
        (ec_twin_next_c c0 u0 e0k,
         ec_twin_next_c c1 u1 e1k,
         ec_twin_step_pt R u0 u1 S T SpT SmT)
    end.

  Definition ec_twin_mult (d0 : Z) (S : proj_pt) (d1 : Z) (T : proj_pt) : proj_pt :=
    let SpT := ec_jadd_full S T in
    let SmT := ec_jsub_full S T in
    snd (ec_twin_loop d0 d1 S T SpT SmT 257).

  Definition signed6 (c : Z) : Z :=
    if Z.leb 32 c then c - 64 else c.

  Lemma ec_twin_F_bounds : forall t, 9 <= ec_twin_F t <= 14.
  Proof.
    intro t. unfold ec_twin_F.
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; lia.
  Qed.

  Lemma ec_twin_next_c_invariant : forall c h_other ek,
    0 <= c < 64 -> c <> 32 ->
    (ek = 0 \/ ek = 1) ->
    let u := ec_twin_U c (ec_twin_H c) h_other in
    let c' := ec_twin_next_c c u ek in
    (u = -1 \/ u = 0 \/ u = 1) /\
    0 <= c' < 64 /\ c' <> 32 /\
    signed6 c' = 2 * signed6 c - 32 * u + ek.
  Proof.
    intros c h_other ek Hc Hc32 Hek.
    pose proof (ec_twin_F_bounds h_other) as HF.
    unfold ec_twin_U, ec_twin_H, ec_twin_next_c, signed6. cbv zeta.
    remember (ec_twin_F h_other) as F eqn:EF.
    assert (Hq : (0 <= c < 16) \/ (16 <= c < 32) \/ (32 < c < 48) \/ (48 <= c < 64)) by lia.
    destruct Hq as [Q0 | [Q1 | [Q2 | Q3]]].
    - replace (c / 32) with 0 by (symmetry; apply Z.div_small; lia);
      replace (c / 16) with 0 by (symmetry; apply Z.div_small; lia);
      replace (c mod 32) with c by (symmetry; apply Z.mod_small; lia);
      replace (c mod 16) with c by (symmetry; apply Z.mod_small; lia);
      change (0 mod 2) with 0; cbn [Z.eqb Pos.eqb];
      destruct (Z.ltb_spec c F); cbn [Z.eqb Pos.eqb]; destruct Hek as [He | He]; subst ek;
      repeat match goal with |- context [Z.leb ?u ?v] => destruct (Z.leb_spec u v) end; lia.
    - replace (c / 32) with 0 by (symmetry; apply Z.div_small; lia);
      replace (c / 16) with 1 by (symmetry; replace c with (1 * 16 + (c - 16)) by lia; rewrite Z.div_add_l, Z.div_small by lia; lia);
      replace (c mod 32) with c by (symmetry; apply Z.mod_small; lia);
      replace (c mod 16) with (c - 16) by (symmetry; replace c with ((c - 16) + 1 * 16) by lia; rewrite Z.mod_add, Z.mod_small by lia; lia);
      change (1 mod 2) with 1; cbn [Z.eqb Pos.eqb];
      destruct (Z.ltb_spec c F); [lia |]; cbn [Z.eqb Pos.eqb]; destruct Hek as [He | He]; subst ek;
      repeat match goal with |- context [Z.leb ?u ?v] => destruct (Z.leb_spec u v) end; lia.
    - replace (c / 32) with 1 by (symmetry; replace c with (1 * 32 + (c - 32)) by lia; rewrite Z.div_add_l, Z.div_small by lia; lia);
      replace (c / 16) with 2 by (symmetry; replace c with (2 * 16 + (c - 32)) by lia; rewrite Z.div_add_l, Z.div_small by lia; lia);
      replace (c mod 32) with (c - 32) by (symmetry; replace c with ((c - 32) + 1 * 32) by lia; rewrite Z.mod_add, Z.mod_small by lia; lia);
      replace (c mod 16) with (c - 32) by (symmetry; replace c with ((c - 32) + 2 * 16) by lia; rewrite Z.mod_add, Z.mod_small by lia; lia);
      change (2 mod 2) with 0; cbn [Z.eqb Pos.eqb];
      destruct (Z.ltb_spec (31 - (c - 32)) F); [lia |]; cbn [Z.eqb Pos.eqb]; destruct Hek as [He | He]; subst ek;
      repeat match goal with |- context [Z.leb ?u ?v] => destruct (Z.leb_spec u v) end; lia.
    - replace (c / 32) with 1 by (symmetry; replace c with (1 * 32 + (c - 32)) by lia; rewrite Z.div_add_l, Z.div_small by lia; lia);
      replace (c / 16) with 3 by (symmetry; replace c with (3 * 16 + (c - 48)) by lia; rewrite Z.div_add_l, Z.div_small by lia; lia);
      replace (c mod 32) with (c - 32) by (symmetry; replace c with ((c - 32) + 1 * 32) by lia; rewrite Z.mod_add, Z.mod_small by lia; lia);
      replace (c mod 16) with (c - 48) by (symmetry; replace c with ((c - 48) + 3 * 16) by lia; rewrite Z.mod_add, Z.mod_small by lia; lia);
      change (3 mod 2) with 1; cbn [Z.eqb Pos.eqb];
      destruct (Z.ltb_spec (31 - (c - 32)) F); cbn [Z.eqb Pos.eqb]; destruct Hek as [He | He]; subst ek;
      repeat match goal with |- context [Z.leb ?u ?v] => destruct (Z.leb_spec u v) end; lia.
  Qed.

  Lemma ec_twin_next_c_div_pow2 : forall c u k,
    0 <= k <= 4 -> (2 ^ k | c) ->
    (2 ^ (k + 1) | ec_twin_next_c c u 0).
  Proof.
    intros c u k Hk [m Hm].
    unfold ec_twin_next_c. rewrite Z.add_0_r.
    assert (Hpow : 2 ^ (k + 1) = 2 ^ k * 2) by (rewrite Z.pow_add_r, Z.pow_1_r by lia; reflexivity).
    assert (Hdiv32 : (2 ^ (k + 1) | 32)).
    { assert (Hsub : 0 <= 5 - (k + 1)) by lia.
      exists (2 ^ (5 - (k + 1))).
      rewrite <- Z.pow_add_r by lia. replace (5 - (k + 1) + (k + 1)) with 5 by lia. reflexivity. }
    assert (Hdiv16 : (2 ^ k | 16)).
    { exists (2 ^ (4 - k)). rewrite <- Z.pow_add_r by lia. replace (4 - k + k) with 4 by lia. reflexivity. }
    assert (Hc16 : (2 ^ k | c mod 16)).
    { pose proof (Z.div_mod c 16 ltac:(lia)) as Hdm.
      destruct Hdiv16 as [q Hq].
      exists (m - q * (c / 16)).
      assert (Hc_mod : c mod 16 = c - 16 * (c / 16)) by lia.
      rewrite Hc_mod, Hm at 1. rewrite Hq at 1.
      rewrite Z.mul_sub_distr_r, <- Z.mul_assoc, (Z.mul_comm (2 ^ k) (c / 16)), Z.mul_assoc. reflexivity. }
    destruct Hc16 as [r Hr].
    apply Z.divide_add_r.
    - apply Z.divide_mul_r; exact Hdiv32.
    - exists r. rewrite Hr, Hpow, Z.mul_assoc. reflexivity.
  Qed.

  Definition twin_prefix (d : Z) (s : nat) : Z :=
    if Nat.leb s 252 then d / 2 ^ (252 - Z.of_nat s)
    else d * 2 ^ (Z.of_nat s - 252).

  Lemma twin_prefix_step : forall d s,
    twin_prefix d (S s) =
      2 * twin_prefix d s + (if Nat.ltb s 252 then bit_at d (251 - Z.of_nat s) else 0).
  Proof.
    intros d s. unfold twin_prefix.
    destruct (Nat.ltb_spec s 252) as [Hlt | Hge].
    - assert (L1 : Nat.leb (S s) 252 = true) by (apply Nat.leb_le; lia).
      assert (L2 : Nat.leb s 252 = true) by (apply Nat.leb_le; lia).
      rewrite L1, L2.
      replace (252 - Z.of_nat (S s)) with (251 - Z.of_nat s) by lia.
      replace (252 - Z.of_nat s) with ((251 - Z.of_nat s) + 1) by lia.
      apply div_pow2_step; lia.
    - assert (L1 : Nat.leb (S s) 252 = false) by (apply Nat.leb_gt; lia).
      rewrite L1, Z.add_0_r.
      destruct (Nat.eq_dec s 252) as [E252 | Hgt].
      + subst s. cbn [Nat.leb Z.of_nat]. replace (252 - 252) with 0 by lia.
        replace (253 - 252) with 1 by lia. change (2 ^ 0) with 1. change (2 ^ 1) with 2.
        rewrite Z.div_1_r. lia.
      + assert (L2 : Nat.leb s 252 = false) by (apply Nat.leb_gt; lia).
        rewrite L2.
        replace (Z.of_nat (S s) - 252) with ((Z.of_nat s - 252) + 1) by lia.
        rewrite Z.pow_add_r, Z.pow_1_r by lia.
        rewrite (Z.mul_comm (2 ^ (Z.of_nat s - 252)) 2), Z.mul_assoc, (Z.mul_comm d 2), <- Z.mul_assoc. reflexivity.
  Qed.

  Lemma ec_twin_step_pt_sound : forall R u0 u1 S T SpT SmT,
    proj_on_curve R -> proj_on_curve S -> proj_on_curve T ->
    proj_on_curve SpT -> proj_on_curve SmT ->
    proj_to_aff SpT = aff_add p a (proj_to_aff S) (proj_to_aff T) ->
    proj_to_aff SmT = aff_add p a (proj_to_aff S) (aff_neg p (proj_to_aff T)) ->
    (u0 = -1 \/ u0 = 0 \/ u0 = 1) ->
    (u1 = -1 \/ u1 = 0 \/ u1 = 1) ->
    proj_on_curve (ec_twin_step_pt R u0 u1 S T SpT SmT) /\
    proj_to_aff (ec_twin_step_pt R u0 u1 S T SpT SmT) =
      aff_add p a (aff_add p a (proj_to_aff R) (proj_to_aff R))
        (aff_add p a (aff_mul p a u0 (proj_to_aff S)) (aff_mul p a u1 (proj_to_aff T))).
  Proof.
    intros R u0 u1 S T SpT SmT HR HS HT HSpT HSmT HSpTa HSmTa Hu0 Hu1.
    assert (HocR : on_curve p a b (proj_to_aff R)) by (apply proj_to_aff_on_curve; exact HR).
    assert (HocS : on_curve p a b (proj_to_aff S)) by (apply proj_to_aff_on_curve; exact HS).
    assert (HocT : on_curve p a b (proj_to_aff T)) by (apply proj_to_aff_on_curve; exact HT).
    destruct (ec_jdouble_sound R HR) as [HD_oc HD_aff].
    unfold ec_twin_step_pt.
    destruct Hu0 as [E0 | [E0 | E0]]; destruct Hu1 as [E1 | [E1 | E1]]; subst u0 u1; simpl.
    - destruct (ec_jsub_full_sound _ _ HD_oc HSpT) as [Hoc Haff]; split; [exact Hoc | rewrite Haff, HD_aff, HSpTa, (aff_neg_add p Hp Hp3 a b) by assumption; reflexivity].
    - destruct (ec_jsub_full_sound _ _ HD_oc HS) as [Hoc Haff]; split; [exact Hoc | rewrite Haff, HD_aff, aff_add_id_r; reflexivity].
    - destruct (ec_jsub_full_sound _ _ HD_oc HSmT) as [Hoc Haff]; split; [exact Hoc | rewrite Haff, HD_aff, HSmTa, (aff_neg_add p Hp Hp3 a b), (aff_neg_involutive p Hp Hp3 a b) by (assumption || apply (aff_neg_on_curve p Hp Hp3 a b); assumption); reflexivity].
    - destruct (ec_jsub_full_sound _ _ HD_oc HT) as [Hoc Haff]; split; [exact Hoc | rewrite Haff, HD_aff; reflexivity].
    - split; [exact HD_oc | rewrite HD_aff, aff_add_id_r; reflexivity].
    - destruct (ec_jadd_full_sound _ _ HD_oc HT) as [Hoc Haff]; split; [exact Hoc | rewrite Haff, HD_aff; reflexivity].
    - destruct (ec_jadd_full_sound _ _ HD_oc HSmT) as [Hoc Haff]; split; [exact Hoc | rewrite Haff, HD_aff, HSmTa; reflexivity].
    - destruct (ec_jadd_full_sound _ _ HD_oc HS) as [Hoc Haff]; split; [exact Hoc | rewrite Haff, HD_aff, aff_add_id_r; reflexivity].
    - destruct (ec_jadd_full_sound _ _ HD_oc HSpT) as [Hoc Haff]; split; [exact Hoc | rewrite Haff, HD_aff, HSpTa; reflexivity].
  Qed.

  Lemma ec_twin_loop_invariant : forall d0 d1 S T SpT SmT step,
    0 <= d0 < 2 ^ 256 -> 0 <= d1 < 2 ^ 256 -> (step <= 257)%nat ->
    proj_on_curve S -> proj_on_curve T ->
    proj_on_curve SpT -> proj_on_curve SmT ->
    proj_to_aff SpT = aff_add p a (proj_to_aff S) (proj_to_aff T) ->
    proj_to_aff SmT = aff_add p a (proj_to_aff S) (aff_neg p (proj_to_aff T)) ->
    let '(c0, c1, R) := ec_twin_loop d0 d1 S T SpT SmT step in
    0 <= c0 < 64 /\ c0 <> 32 /\
    0 <= c1 < 64 /\ c1 <> 32 /\
    ((252 <= step)%nat -> (2 ^ (Z.of_nat step - 252) | c0) /\ (2 ^ (Z.of_nat step - 252) | c1)) /\
    proj_on_curve R /\
    exists A0 A1,
      32 * A0 + signed6 c0 = twin_prefix d0 step /\
      32 * A1 + signed6 c1 = twin_prefix d1 step /\
      proj_to_aff R = aff_add p a (aff_mul p a A0 (proj_to_aff S)) (aff_mul p a A1 (proj_to_aff T)).
  Proof.
    intros d0 d1 P0 T SpT SmT step Hd0 Hd1 Hle HS HT HSpT HSmT HSpTa HSmTa.
    assert (HocS : on_curve p a b (proj_to_aff P0)) by (apply proj_to_aff_on_curve; exact HS).
    assert (HocT : on_curve p a b (proj_to_aff T)) by (apply proj_to_aff_on_curve; exact HT).
    induction step as [| s IH].
    - cbn [ec_twin_loop]. unfold twin_prefix. cbn [Nat.leb Z.of_nat]. rewrite Z.sub_0_r.
      rewrite !Z.shiftr_div_pow2 by lia.
      assert (Hpow : 2 ^ 256 = 16 * 2 ^ 252) by (change 256 with (4 + 252); rewrite Z.pow_add_r by lia; reflexivity).
      assert (H0 : 0 <= d0 / 2 ^ 252 < 16) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
      assert (H1 : 0 <= d1 / 2 ^ 252 < 16) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
      rewrite !Z.mod_small by lia.
      unfold signed6.
      destruct (Z.leb_spec 32 (d0 / 2 ^ 252)); [lia |].
      destruct (Z.leb_spec 32 (d1 / 2 ^ 252)); [lia |].
      split; [lia | split; [lia | split; [lia | split; [lia |]]]].
      split; [lia | split; [exact proj_O_on_curve |]].
      exists 0, 0. cbn [aff_mul aff_add]. split; [lia | split; [lia | reflexivity]].
    - cbn [ec_twin_loop]. specialize (IH ltac:(lia)).
      destruct (ec_twin_loop d0 d1 P0 T SpT SmT s) as [[c0 c1] R] in *.
      destruct IH as (Hc0 & Hc0_32 & Hc1 & Hc1_32 & Hdiv & HR_oc & A0 & A1 & HA0 & HA1 & HR_aff).
      set (u0 := ec_twin_U c0 (ec_twin_H c0) (ec_twin_H c1)).
      set (u1 := ec_twin_U c1 (ec_twin_H c1) (ec_twin_H c0)).
      set (e0k := if Nat.ltb s 252 then bit_at d0 (251 - Z.of_nat s) else 0).
      set (e1k := if Nat.ltb s 252 then bit_at d1 (251 - Z.of_nat s) else 0).
      assert (He0 : e0k = 0 \/ e0k = 1) by (unfold e0k; destruct (Nat.ltb s 252); [apply bit_at_01 | left; reflexivity]).
      assert (He1 : e1k = 0 \/ e1k = 1) by (unfold e1k; destruct (Nat.ltb s 252); [apply bit_at_01 | left; reflexivity]).
      destruct (ec_twin_next_c_invariant c0 (ec_twin_H c1) e0k Hc0 Hc0_32 He0) as (Hu0 & Hc0' & Hc0'_32 & Hs0').
      destruct (ec_twin_next_c_invariant c1 (ec_twin_H c0) e1k Hc1 Hc1_32 He1) as (Hu1 & Hc1' & Hc1'_32 & Hs1').
      fold u0 in Hu0, Hc0', Hc0'_32, Hs0'. fold u1 in Hu1, Hc1', Hc1'_32, Hs1'.
      destruct (ec_twin_step_pt_sound R u0 u1 P0 T SpT SmT HR_oc HS HT HSpT HSmT HSpTa HSmTa Hu0 Hu1) as [HR'_oc HR'_aff].
      split; [exact Hc0' | split; [exact Hc0'_32 | split; [exact Hc1' | split; [exact Hc1'_32 |]]]].
      split.
      + intros Hge.
        destruct (Nat.eq_dec (S s) 252) as [E252 | Hgt252].
        * replace (Z.of_nat (S s) - 252) with 0 by lia. change (2 ^ 0) with 1.
          split; apply Z.divide_1_l.
        * assert (Hs252 : (252 <= s)%nat) by lia.
          destruct (Hdiv Hs252) as [Hd0p Hd1p].
          assert (Hlt_f : Nat.ltb s 252 = false) by (apply Nat.ltb_ge; lia).
          assert (Ee0 : e0k = 0) by (unfold e0k; rewrite Hlt_f; reflexivity).
          assert (Ee1 : e1k = 0) by (unfold e1k; rewrite Hlt_f; reflexivity).
          rewrite Ee0, Ee1.
          replace (Z.of_nat (S s) - 252) with ((Z.of_nat s - 252) + 1) by lia.
          split; apply ec_twin_next_c_div_pow2; lia || assumption.
      + split; [exact HR'_oc |].
        exists (2 * A0 + u0), (2 * A1 + u1).
        assert (Hpref0 : twin_prefix d0 (S s) = 2 * twin_prefix d0 s + e0k) by apply twin_prefix_step.
        assert (Hpref1 : twin_prefix d1 (S s) = 2 * twin_prefix d1 s + e1k) by apply twin_prefix_step.
        split; [lia | split; [lia |]].
        rewrite HR'_aff, HR_aff.
        set (PS := proj_to_aff P0). set (PT := proj_to_aff T).
        assert (Hmo : forall k P, on_curve p a b P -> on_curve p a b (aff_mul p a k P))
          by (intros; apply (aff_mul_on_curve p Hp Hp3 a b); assumption).
        assert (Hao : forall P Q, on_curve p a b P -> on_curve p a b Q -> on_curve p a b (aff_add p a P Q))
          by (intros; apply (aff_add_on_curve p Hp Hp3 a b); assumption).
        rewrite (aff_mul_add p Hp Hp3 a b Hns (2 * A0) u0 PS HocS).
        rewrite (aff_mul_add p Hp Hp3 a b Hns (2 * A1) u1 PT HocT).
        replace (2 * A0) with (A0 + A0) by lia.
        replace (2 * A1) with (A1 + A1) by lia.
        rewrite (aff_mul_add p Hp Hp3 a b Hns A0 A0 PS HocS).
        rewrite (aff_mul_add p Hp Hp3 a b Hns A1 A1 PT HocT).
        set (X0 := aff_mul p a A0 PS). set (X1 := aff_mul p a A1 PT).
        set (Y0 := aff_mul p a u0 PS). set (Y1 := aff_mul p a u1 PT).
        assert (HX0 : on_curve p a b X0) by (apply Hmo; exact HocS).
        assert (HX1 : on_curve p a b X1) by (apply Hmo; exact HocT).
        assert (HY0 : on_curve p a b Y0) by (apply Hmo; exact HocS).
        assert (HY1 : on_curve p a b Y1) by (apply Hmo; exact HocT).
        rewrite !(aff_add_assoc p Hp Hp3 a b Hns) by (repeat (assumption || apply Hao)).
        f_equal.
        rewrite <- (aff_add_assoc p Hp Hp3 a b Hns X1 X0) by (repeat (assumption || apply Hao)).
        rewrite (aff_add_comm p Hp Hp3 a b X1 X0) by assumption.
        rewrite (aff_add_assoc p Hp Hp3 a b Hns X0 X1) by (repeat (assumption || apply Hao)).
        f_equal.
        rewrite <- (aff_add_assoc p Hp Hp3 a b Hns X1 X1) by (repeat (assumption || apply Hao)).
        rewrite <- (aff_add_assoc p Hp Hp3 a b Hns (aff_add p a X1 X1) Y0 Y1) by (repeat (assumption || apply Hao)).
        rewrite (aff_add_comm p Hp Hp3 a b (aff_add p a X1 X1) Y0) by (repeat (assumption || apply Hao)).
        rewrite !(aff_add_assoc p Hp Hp3 a b Hns) by (repeat (assumption || apply Hao)).
        reflexivity.
  Qed.

  Theorem ec_twin_mult_sound : forall d0 S d1 T,
    0 <= d0 < 2 ^ 256 -> 0 <= d1 < 2 ^ 256 ->
    proj_on_curve S -> proj_on_curve T ->
    proj_on_curve (ec_twin_mult d0 S d1 T) /\
    proj_to_aff (ec_twin_mult d0 S d1 T) =
      aff_add p a (aff_mul p a d0 (proj_to_aff S)) (aff_mul p a d1 (proj_to_aff T)).
  Proof.
    intros d0 S d1 T Hd0 Hd1 HS HT.
    unfold ec_twin_mult.
    destruct (ec_jadd_full_sound S T HS HT) as [HSpT HSpTa].
    destruct (ec_jsub_full_sound S T HS HT) as [HSmT HSmTa].
    pose proof (ec_twin_loop_invariant d0 d1 S T _ _ 257 Hd0 Hd1 ltac:(lia) HS HT HSpT HSmT HSpTa HSmTa) as Hinv.
    destruct (ec_twin_loop d0 d1 S T (ec_jadd_full S T) (ec_jsub_full S T) 257) as [[c0 c1] R] in *.
    destruct Hinv as (Hc0 & Hc0_32 & Hc1 & Hc1_32 & Hdiv & HR_oc & A0 & A1 & HA0 & HA1 & HR_aff).
    destruct (Hdiv ltac:(lia)) as [[q0 Hq0] [q1 Hq1]].
    replace (Z.of_nat 257 - 252) with 5 in Hq0, Hq1 by lia.
    change (2 ^ 5) with 32 in Hq0, Hq1.
    assert (Ec0 : c0 = 0) by lia.
    assert (Ec1 : c1 = 0) by lia.
    rewrite Ec0 in HA0. rewrite Ec1 in HA1.
    assert (Hs0 : signed6 0 = 0) by reflexivity.
    assert (Hp0 : twin_prefix d0 257 = d0 * 32) by (unfold twin_prefix; reflexivity).
    assert (Hp1 : twin_prefix d1 257 = d1 * 32) by (unfold twin_prefix; reflexivity).
    rewrite Hs0, Hp0 in HA0. rewrite Hs0, Hp1 in HA1.
    assert (EA0 : A0 = d0) by lia.
    assert (EA1 : A1 = d1) by lia.
    subst A0 A1. cbn [snd]. split; assumption.
  Qed.

  (** ** 6b. 385-Step Solinas Twin Multiplication (384-bit Scalars) *)

  Fixpoint ec_twin_loop_384 (d0 d1 : Z) (S T SpT SmT : proj_pt) (step : nat) : Z * Z * proj_pt :=
    match step with
    | O => (Z.shiftr d0 380 mod 16, Z.shiftr d1 380 mod 16, proj_O)
    | S s =>
        let '(c0, c1, R) := ec_twin_loop_384 d0 d1 S T SpT SmT s in
        let h0 := ec_twin_H c0 in
        let h1 := ec_twin_H c1 in
        let u0 := ec_twin_U c0 h0 h1 in
        let u1 := ec_twin_U c1 h1 h0 in
        let e0k := if Nat.ltb s 380 then bit_at d0 (379 - Z.of_nat s) else 0 in
        let e1k := if Nat.ltb s 380 then bit_at d1 (379 - Z.of_nat s) else 0 in
        (ec_twin_next_c c0 u0 e0k,
         ec_twin_next_c c1 u1 e1k,
         ec_twin_step_pt R u0 u1 S T SpT SmT)
    end.

  Definition ec_twin_mult_384 (d0 : Z) (S : proj_pt) (d1 : Z) (T : proj_pt) : proj_pt :=
    let SpT := ec_jadd_full S T in
    let SmT := ec_jsub_full S T in
    snd (ec_twin_loop_384 d0 d1 S T SpT SmT 385).

  Definition twin_prefix_384 (d : Z) (s : nat) : Z :=
    if Nat.leb s 380 then d / 2 ^ (380 - Z.of_nat s)
    else d * 2 ^ (Z.of_nat s - 380).

  Lemma twin_prefix_384_step : forall d s,
    twin_prefix_384 d (S s) =
      2 * twin_prefix_384 d s + (if Nat.ltb s 380 then bit_at d (379 - Z.of_nat s) else 0).
  Proof.
    intros d s. unfold twin_prefix_384.
    destruct (Nat.ltb_spec s 380) as [Hlt | Hge].
    - assert (L1 : Nat.leb (S s) 380 = true) by (apply Nat.leb_le; lia).
      assert (L2 : Nat.leb s 380 = true) by (apply Nat.leb_le; lia).
      rewrite L1, L2.
      replace (380 - Z.of_nat (S s)) with (379 - Z.of_nat s) by lia.
      replace (380 - Z.of_nat s) with ((379 - Z.of_nat s) + 1) by lia.
      apply div_pow2_step; lia.
    - assert (L1 : Nat.leb (S s) 380 = false) by (apply Nat.leb_gt; lia).
      rewrite L1, Z.add_0_r.
      destruct (Nat.eq_dec s 380) as [E380 | Hgt].
      + subst s. cbn [Nat.leb Z.of_nat]. replace (380 - 380) with 0 by lia.
        replace (381 - 380) with 1 by lia. change (2 ^ 0) with 1. change (2 ^ 1) with 2.
        rewrite Z.div_1_r. lia.
      + assert (L2 : Nat.leb s 380 = false) by (apply Nat.leb_gt; lia).
        rewrite L2.
        replace (Z.of_nat (S s) - 380) with ((Z.of_nat s - 380) + 1) by lia.
        rewrite Z.pow_add_r, Z.pow_1_r by lia.
        rewrite (Z.mul_comm (2 ^ (Z.of_nat s - 380)) 2), Z.mul_assoc, (Z.mul_comm d 2), <- Z.mul_assoc. reflexivity.
  Qed.

  Lemma ec_twin_loop_384_invariant : forall d0 d1 S T SpT SmT step,
    0 <= d0 < 2 ^ 384 -> 0 <= d1 < 2 ^ 384 -> (step <= 385)%nat ->
    proj_on_curve S -> proj_on_curve T ->
    proj_on_curve SpT -> proj_on_curve SmT ->
    proj_to_aff SpT = aff_add p a (proj_to_aff S) (proj_to_aff T) ->
    proj_to_aff SmT = aff_add p a (proj_to_aff S) (aff_neg p (proj_to_aff T)) ->
    let '(c0, c1, R) := ec_twin_loop_384 d0 d1 S T SpT SmT step in
    0 <= c0 < 64 /\ c0 <> 32 /\
    0 <= c1 < 64 /\ c1 <> 32 /\
    ((380 <= step)%nat -> (2 ^ (Z.of_nat step - 380) | c0) /\ (2 ^ (Z.of_nat step - 380) | c1)) /\
    proj_on_curve R /\
    exists A0 A1,
      32 * A0 + signed6 c0 = twin_prefix_384 d0 step /\
      32 * A1 + signed6 c1 = twin_prefix_384 d1 step /\
      proj_to_aff R = aff_add p a (aff_mul p a A0 (proj_to_aff S)) (aff_mul p a A1 (proj_to_aff T)).
  Proof.
    intros d0 d1 P0 T SpT SmT step Hd0 Hd1 Hle HS HT HSpT HSmT HSpTa HSmTa.
    assert (HocS : on_curve p a b (proj_to_aff P0)) by (apply proj_to_aff_on_curve; exact HS).
    assert (HocT : on_curve p a b (proj_to_aff T)) by (apply proj_to_aff_on_curve; exact HT).
    induction step as [| s IH].
    - cbn [ec_twin_loop_384]. unfold twin_prefix_384. cbn [Nat.leb Z.of_nat]. rewrite Z.sub_0_r.
      rewrite !Z.shiftr_div_pow2 by lia.
      assert (Hpow : 2 ^ 384 = 16 * 2 ^ 380) by (change 384 with (4 + 380); rewrite Z.pow_add_r by lia; reflexivity).
      assert (H0 : 0 <= d0 / 2 ^ 380 < 16) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
      assert (H1 : 0 <= d1 / 2 ^ 380 < 16) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
      rewrite !Z.mod_small by lia.
      unfold signed6.
      destruct (Z.leb_spec 32 (d0 / 2 ^ 380)); [lia |].
      destruct (Z.leb_spec 32 (d1 / 2 ^ 380)); [lia |].
      split; [lia | split; [lia | split; [lia | split; [lia |]]]].
      split; [lia | split; [exact proj_O_on_curve |]].
      exists 0, 0. cbn [aff_mul aff_add]. split; [lia | split; [lia | reflexivity]].
    - cbn [ec_twin_loop_384]. specialize (IH ltac:(lia)).
      destruct (ec_twin_loop_384 d0 d1 P0 T SpT SmT s) as [[c0 c1] R] in *.
      destruct IH as (Hc0 & Hc0_32 & Hc1 & Hc1_32 & Hdiv & HR_oc & A0 & A1 & HA0 & HA1 & HR_aff).
      set (u0 := ec_twin_U c0 (ec_twin_H c0) (ec_twin_H c1)).
      set (u1 := ec_twin_U c1 (ec_twin_H c1) (ec_twin_H c0)).
      set (e0k := if Nat.ltb s 380 then bit_at d0 (379 - Z.of_nat s) else 0).
      set (e1k := if Nat.ltb s 380 then bit_at d1 (379 - Z.of_nat s) else 0).
      assert (He0 : e0k = 0 \/ e0k = 1) by (unfold e0k; destruct (Nat.ltb s 380); [apply bit_at_01 | left; reflexivity]).
      assert (He1 : e1k = 0 \/ e1k = 1) by (unfold e1k; destruct (Nat.ltb s 380); [apply bit_at_01 | left; reflexivity]).
      destruct (ec_twin_next_c_invariant c0 (ec_twin_H c1) e0k Hc0 Hc0_32 He0) as (Hu0 & Hc0' & Hc0'_32 & Hs0').
      destruct (ec_twin_next_c_invariant c1 (ec_twin_H c0) e1k Hc1 Hc1_32 He1) as (Hu1 & Hc1' & Hc1'_32 & Hs1').
      fold u0 in Hu0, Hc0', Hc0'_32, Hs0'. fold u1 in Hu1, Hc1', Hc1'_32, Hs1'.
      destruct (ec_twin_step_pt_sound R u0 u1 P0 T SpT SmT HR_oc HS HT HSpT HSmT HSpTa HSmTa Hu0 Hu1) as [HR'_oc HR'_aff].
      split; [exact Hc0' | split; [exact Hc0'_32 | split; [exact Hc1' | split; [exact Hc1'_32 |]]]].
      split.
      + intros Hge.
        destruct (Nat.eq_dec (S s) 380) as [E380 | Hgt380].
        * replace (Z.of_nat (S s) - 380) with 0 by lia. change (2 ^ 0) with 1.
          split; apply Z.divide_1_l.
        * assert (Hs380 : (380 <= s)%nat) by lia.
          destruct (Hdiv Hs380) as [Hd0p Hd1p].
          assert (Hlt_f : Nat.ltb s 380 = false) by (apply Nat.ltb_ge; lia).
          assert (Ee0 : e0k = 0) by (unfold e0k; rewrite Hlt_f; reflexivity).
          assert (Ee1 : e1k = 0) by (unfold e1k; rewrite Hlt_f; reflexivity).
          rewrite Ee0, Ee1.
          replace (Z.of_nat (S s) - 380) with ((Z.of_nat s - 380) + 1) by lia.
          split; apply ec_twin_next_c_div_pow2; lia || assumption.
      + split; [exact HR'_oc |].
        exists (2 * A0 + u0), (2 * A1 + u1).
        assert (Hpref0 : twin_prefix_384 d0 (S s) = 2 * twin_prefix_384 d0 s + e0k) by apply twin_prefix_384_step.
        assert (Hpref1 : twin_prefix_384 d1 (S s) = 2 * twin_prefix_384 d1 s + e1k) by apply twin_prefix_384_step.
        split; [lia | split; [lia |]].
        rewrite HR'_aff, HR_aff.
        set (PS := proj_to_aff P0). set (PT := proj_to_aff T).
        assert (Hmo : forall k P, on_curve p a b P -> on_curve p a b (aff_mul p a k P))
          by (intros; apply (aff_mul_on_curve p Hp Hp3 a b); assumption).
        assert (Hao : forall P Q, on_curve p a b P -> on_curve p a b Q -> on_curve p a b (aff_add p a P Q))
          by (intros; apply (aff_add_on_curve p Hp Hp3 a b); assumption).
        rewrite (aff_mul_add p Hp Hp3 a b Hns (2 * A0) u0 PS HocS).
        rewrite (aff_mul_add p Hp Hp3 a b Hns (2 * A1) u1 PT HocT).
        replace (2 * A0) with (A0 + A0) by lia.
        replace (2 * A1) with (A1 + A1) by lia.
        rewrite (aff_mul_add p Hp Hp3 a b Hns A0 A0 PS HocS).
        rewrite (aff_mul_add p Hp Hp3 a b Hns A1 A1 PT HocT).
        set (X0 := aff_mul p a A0 PS). set (X1 := aff_mul p a A1 PT).
        set (Y0 := aff_mul p a u0 PS). set (Y1 := aff_mul p a u1 PT).
        assert (HX0 : on_curve p a b X0) by (apply Hmo; exact HocS).
        assert (HX1 : on_curve p a b X1) by (apply Hmo; exact HocT).
        assert (HY0 : on_curve p a b Y0) by (apply Hmo; exact HocS).
        assert (HY1 : on_curve p a b Y1) by (apply Hmo; exact HocT).
        rewrite !(aff_add_assoc p Hp Hp3 a b Hns) by (repeat (assumption || apply Hao)).
        f_equal.
        rewrite <- (aff_add_assoc p Hp Hp3 a b Hns X1 X0) by (repeat (assumption || apply Hao)).
        rewrite (aff_add_comm p Hp Hp3 a b X1 X0) by assumption.
        rewrite (aff_add_assoc p Hp Hp3 a b Hns X0 X1) by (repeat (assumption || apply Hao)).
        f_equal.
        rewrite <- (aff_add_assoc p Hp Hp3 a b Hns X1 X1) by (repeat (assumption || apply Hao)).
        rewrite <- (aff_add_assoc p Hp Hp3 a b Hns (aff_add p a X1 X1) Y0 Y1) by (repeat (assumption || apply Hao)).
        rewrite (aff_add_comm p Hp Hp3 a b (aff_add p a X1 X1) Y0) by (repeat (assumption || apply Hao)).
        rewrite !(aff_add_assoc p Hp Hp3 a b Hns) by (repeat (assumption || apply Hao)).
        reflexivity.
  Qed.

  Theorem ec_twin_mult_384_sound : forall d0 S d1 T,
    0 <= d0 < 2 ^ 384 -> 0 <= d1 < 2 ^ 384 ->
    proj_on_curve S -> proj_on_curve T ->
    proj_on_curve (ec_twin_mult_384 d0 S d1 T) /\
    proj_to_aff (ec_twin_mult_384 d0 S d1 T) =
      aff_add p a (aff_mul p a d0 (proj_to_aff S)) (aff_mul p a d1 (proj_to_aff T)).
  Proof.
    intros d0 S d1 T Hd0 Hd1 HS HT.
    unfold ec_twin_mult_384.
    destruct (ec_jadd_full_sound S T HS HT) as [HSpT HSpTa].
    destruct (ec_jsub_full_sound S T HS HT) as [HSmT HSmTa].
    pose proof (ec_twin_loop_384_invariant d0 d1 S T _ _ 385 Hd0 Hd1 ltac:(lia) HS HT HSpT HSmT HSpTa HSmTa) as Hinv.
    destruct (ec_twin_loop_384 d0 d1 S T (ec_jadd_full S T) (ec_jsub_full S T) 385) as [[c0 c1] R] in *.
    destruct Hinv as (Hc0 & Hc0_32 & Hc1 & Hc1_32 & Hdiv & HR_oc & A0 & A1 & HA0 & HA1 & HR_aff).
    destruct (Hdiv ltac:(lia)) as [[q0 Hq0] [q1 Hq1]].
    replace (Z.of_nat 385 - 380) with 5 in Hq0, Hq1 by lia.
    change (2 ^ 5) with 32 in Hq0, Hq1.
    assert (Ec0 : c0 = 0) by lia.
    assert (Ec1 : c1 = 0) by lia.
    rewrite Ec0 in HA0. rewrite Ec1 in HA1.
    assert (Hs0 : signed6 0 = 0) by reflexivity.
    assert (Hp0 : twin_prefix_384 d0 385 = d0 * 32) by (unfold twin_prefix_384; reflexivity).
    assert (Hp1 : twin_prefix_384 d1 385 = d1 * 32) by (unfold twin_prefix_384; reflexivity).
    rewrite Hs0, Hp0 in HA0. rewrite Hs0, Hp1 in HA1.
    assert (EA0 : A0 = d0) by lia.
    assert (EA1 : A1 = d1) by lia.
    subst A0 A1. cbn [snd]. split; assumption.
  Qed.

  (** ** 7. Renes-Costello-Batina 2016 Algorithm 1 (ePrint 2015/1060) Complete Homogeneous Addition & 256/384-Step EC_MultCT *)

  Definition hom_valid (H : hom_pt) : Prop :=
    0 <= hx H < p /\ 0 <= hy H < p /\ 0 <= hz H < p.

  Definition hom_on_curve (H : hom_pt) : Prop :=
    hom_valid H /\
    ((hz H = 0 /\ hx H = 0 /\ hy H <> 0) \/
     (hz H <> 0 /\
      feq p (hy H * hy H * hz H)
            (hx H * hx H * hx H + a * hx H * hz H * hz H + b * hz H * hz H * hz H))).

  Definition hom_to_aff (H : hom_pt) : aff_pt :=
    if Z.eqb (hz H) 0 then AffInf
    else AffPt (fdiv p (hx H) (hz H)) (fdiv p (hy H) (hz H)).

  Definition ec_jac_to_hom (S : proj_pt) : hom_pt :=
    if Z.eqb (pz S) 0 then hom_O
    else
      let sz2 := fsqr p (pz S) in
      let sz3 := fmul p sz2 (pz S) in
      mkHom (fmul p (px S) (pz S)) (py S) sz3.

  Definition ec_hom_to_jac (H : hom_pt) : proj_pt :=
    if Z.eqb (hz H) 0 then proj_O
    else
      let hz2 := fsqr p (hz H) in
      mkProj (fmul p (hx H) (hz H)) (fmul p (hy H) hz2) (hz H).

  Definition ec_rcb_add (P Q : hom_pt) : hom_pt :=
    let x1 := hx P in let y1 := hy P in let z1 := hz P in
    let x2 := hx Q in let y2 := hy Q in let z2 := hz Q in
    let b3 := fmul3 p b in
    let t0_0 := fmul p x1 x2 in
    let t1_0 := fmul p y1 y2 in
    let t2_0 := fmul p z1 z2 in
    let t3_0 := fadd p x1 y1 in
    let t4_0 := fadd p x2 y2 in
    let t3_1 := fmul p t3_0 t4_0 in
    let t4_1 := fadd p t0_0 t1_0 in
    let t3_2 := fsub p t3_1 t4_1 in
    let t4_2 := fadd p x1 z1 in
    let t5_0 := fadd p x2 z2 in
    let t4_3 := fmul p t4_2 t5_0 in
    let t5_1 := fadd p t0_0 t2_0 in
    let t4_4 := fsub p t4_3 t5_1 in
    let t5_2 := fadd p y1 z1 in
    let x3_0 := fadd p y2 z2 in
    let t5_3 := fmul p t5_2 x3_0 in
    let x3_1 := fadd p t1_0 t2_0 in
    let t5_4 := fsub p t5_3 x3_1 in
    let z3_0 := fmul p a t4_4 in
    let x3_2 := fmul p b3 t2_0 in
    let z3_1 := fadd p x3_2 z3_0 in
    let x3_3 := fsub p t1_0 z3_1 in
    let z3_2 := fadd p t1_0 z3_1 in
    let y3_0 := fmul p x3_3 z3_2 in
    let t1_1 := fadd p t0_0 t0_0 in
    let t1_2 := fadd p t1_1 t0_0 in
    let t2_1 := fmul p a t2_0 in
    let t4_5 := fmul p b3 t4_4 in
    let t1_3 := fadd p t1_2 t2_1 in
    let t2_2 := fsub p t0_0 t2_1 in
    let t2_3 := fmul p a t2_2 in
    let t4_6 := fadd p t4_5 t2_3 in
    let t0_1 := fmul p t1_3 t4_6 in
    let y3_1 := fadd p y3_0 t0_1 in
    let t0_2 := fmul p t5_4 t4_6 in
    let x3_4 := fmul p t3_2 x3_3 in
    let x3_5 := fsub p x3_4 t0_2 in
    let t0_3 := fmul p t3_2 t1_3 in
    let z3_3 := fmul p t5_4 z3_2 in
    let z3_4 := fadd p z3_3 t0_3 in
    mkHom x3_5 y3_1 z3_4.

  Definition ec_mult_ct_step (R P : hom_pt) (bit_val : Z) : hom_pt :=
    let D := ec_rcb_add R R in
    let A := ec_rcb_add D P in
    if Z.eqb bit_val 0 then D else A.

  Fixpoint ec_mult_ct_loop (d : Z) (P : hom_pt) (step : nat) : hom_pt :=
    match step with
    | O => hom_O
    | S s =>
        let R := ec_mult_ct_loop d P s in
        ec_mult_ct_step R P (bit_at d (255 - Z.of_nat s))
    end.

  Definition ec_mult_ct (d : Z) (S : proj_pt) : proj_pt :=
    let P := ec_jac_to_hom S in
    let H := ec_mult_ct_loop d P 256 in
    ec_hom_to_jac H.

  Fixpoint ec_mult_ct_loop_384 (d : Z) (P : hom_pt) (step : nat) : hom_pt :=
    match step with
    | O => hom_O
    | S s =>
        let R := ec_mult_ct_loop_384 d P s in
        ec_mult_ct_step R P (bit_at d (383 - Z.of_nat s))
    end.

  Definition ec_mult_ct_384 (d : Z) (S : proj_pt) : proj_pt :=
    let P := ec_jac_to_hom S in
    let H := ec_mult_ct_loop_384 d P 384 in
    ec_hom_to_jac H.

  Lemma hom_O_on_curve : hom_on_curve hom_O.
  Proof.
    split; [unfold hom_valid, hom_O; simpl; lia | left; simpl; lia].
  Qed.

  Lemma hom_to_aff_nz_coords : forall H,
    hom_valid H -> hz H <> 0 ->
    exists ax ay,
      hom_to_aff H = AffPt ax ay /\
      0 <= ax < p /\ 0 <= ay < p /\
      feq p (hx H) (ax * hz H) /\
      feq p (hy H) (ay * hz H).
  Proof.
    intros [x y z] [Hx [Hy Hz]] Hznz. simpl in *.
    unfold hom_to_aff. simpl. destruct (Z.eqb_spec z 0); [lia |].
    assert (Hz_f : ~ feq p z 0) by (apply feq_nz_of_canon; assumption).
    eexists _, _. split; [reflexivity |].
    split; [apply fdiv_bounds | split; [apply fdiv_bounds |]].
    split; field; exact Hz_f.
  Qed.

  Lemma hom_to_aff_eq_pt : forall H ax ay,
    hom_valid H -> hz H <> 0 ->
    0 <= ax < p -> 0 <= ay < p ->
    feq p (hx H) (ax * hz H) ->
    feq p (hy H) (ay * hz H) ->
    hom_to_aff H = AffPt ax ay.
  Proof.
    intros [x y z] ax ay [Hx [Hy Hz]] Hznz Hax Hay Hx_eq Hy_eq. simpl in *.
    unfold hom_to_aff. simpl. destruct (Z.eqb_spec z 0); [lia |].
    assert (Hz_f : ~ feq p z 0) by (apply feq_nz_of_canon; assumption).
    f_equal.
    - apply (feq_canon p); [apply fdiv_bounds | exact Hax |].
      rewrite Hx_eq. field. exact Hz_f.
    - apply (feq_canon p); [apply fdiv_bounds | exact Hay |].
      rewrite Hy_eq. field. exact Hz_f.
  Qed.

  Lemma hom_to_aff_on_curve : forall H,
    hom_on_curve H -> on_curve p a b (hom_to_aff H).
  Proof.
    intros H [Hv [[Hz0 _] | [Hznz Hc]]].
    - unfold hom_to_aff. rewrite Hz0. simpl. exact I.
    - destruct (hom_to_aff_nz_coords H Hv Hznz) as [ax [ay [Haff [Hax [Hay [Hx_eq Hy_eq]]]]]].
      rewrite Haff. split; [exact Hax | split; [exact Hay |]].
      assert (Hz_f : ~ feq p (hz H) 0) by (apply feq_nz_of_canon; [destruct Hv as [_ [_ ?]]; exact H0 | exact Hznz]).
      apply (feq_canon p); [apply fsqr_bounds | apply fadd_bounds |].
      rewrite (feq_fsqr p Hp3), (feq_curve_rhs p Hp Hp3 a b).
      assert (Hmul : feq p (ay * ay * (hz H * hz H * hz H))
                           ((ax * ax * ax + a * ax + b) * (hz H * hz H * hz H))).
      { setoid_replace (ay * ay * (hz H * hz H * hz H)) with ((ay * hz H) * (ay * hz H) * hz H) by ring.
        rewrite <- Hy_eq, Hc, Hx_eq. ring. }
      setoid_replace (ay * ay) with (fdiv p (ay * ay * (hz H * hz H * hz H)) (hz H * hz H * hz H))
        by (field; exact Hz_f).
      rewrite Hmul. field. exact Hz_f.
  Qed.

  Lemma hom_on_curve_of_aff_nz : forall H,
    hom_valid H -> hz H <> 0 -> on_curve p a b (hom_to_aff H) -> hom_on_curve H.
  Proof.
    intros H Hv Hznz Hoc. split; [exact Hv | right; split; [exact Hznz |]].
    destruct (hom_to_aff_nz_coords H Hv Hznz) as [ax [ay [Haff [Hax [Hay [Hx_eq Hy_eq]]]]]].
    rewrite Haff in Hoc.
    pose proof (on_curve_feq p Hp Hp3 a b ax ay Hoc) as Hca.
    rewrite Hx_eq, Hy_eq.
    setoid_replace ((ay * hz H) * (ay * hz H) * hz H) with ((ay * ay) * (hz H * hz H * hz H)) by ring.
    rewrite Hca. ring.
  Qed.

  Theorem ec_jac_to_hom_sound : forall S,
    proj_on_curve S ->
    hom_on_curve (ec_jac_to_hom S) /\ hom_to_aff (ec_jac_to_hom S) = proj_to_aff S.
  Proof.
    intros S HS. unfold ec_jac_to_hom.
    destruct (Z.eqb_spec (pz S) 0) as [Hz0 | Hznz].
    - split; [exact hom_O_on_curve |].
      unfold hom_to_aff, proj_to_aff, ec_affinify. rewrite Hz0. reflexivity.
    - destruct HS as [HvS HS_c].
      destruct (proj_to_aff_nz_coords S HvS Hznz) as [ax [ay [HSaff [Hax [Hay [Hsx Hsy]]]]]].
      assert (Hz_f : ~ feq p (pz S) 0) by (apply feq_nz_of_canon; [destruct HvS as [_ [_ ?]]; exact H | exact Hznz]).
      set (sz3 := fmul p (fsqr p (pz S)) (pz S)).
      assert (Hsz3_f : feq p sz3 (pz S * pz S * pz S)) by (unfold sz3; norm_feq; ring).
      assert (Hsz3_nz : sz3 <> 0).
      { intro H0. apply (feq_mul_nz p Hp Hp3 (pz S) (pz S * pz S));
          [exact Hz_f | apply (feq_mul_nz p Hp Hp3); exact Hz_f |].
        setoid_replace (pz S * (pz S * pz S)) with (pz S * pz S * pz S) by ring.
        rewrite <- Hsz3_f, H0. reflexivity. }
      assert (Hv : hom_valid (mkHom (fmul p (px S) (pz S)) (py S) sz3)).
      { unfold hom_valid. simpl. destruct HvS as [_ [Hy _]].
        split; [apply fmul_bounds | split; [exact Hy | unfold sz3; apply fmul_bounds]]. }
      assert (Haff : hom_to_aff (mkHom (fmul p (px S) (pz S)) (py S) sz3) = proj_to_aff S).
      { rewrite HSaff. apply hom_to_aff_eq_pt; [exact Hv | exact Hsz3_nz | exact Hax | exact Hay | |].
        - simpl. norm_feq. rewrite Hsz3_f, Hsx. ring.
        - simpl. rewrite Hsz3_f, Hsy. ring. }
      split; [apply hom_on_curve_of_aff_nz; [exact Hv | exact Hsz3_nz | rewrite Haff; apply proj_to_aff_on_curve; split; assumption] | exact Haff].
  Qed.

  Theorem ec_hom_to_jac_sound : forall H,
    hom_on_curve H ->
    proj_on_curve (ec_hom_to_jac H) /\ proj_to_aff (ec_hom_to_jac H) = hom_to_aff H.
  Proof.
    intros H HH. unfold ec_hom_to_jac.
    destruct (Z.eqb_spec (hz H) 0) as [Hz0 | Hznz].
    - split; [exact proj_O_on_curve |].
      unfold hom_to_aff, proj_to_aff, ec_affinify. rewrite Hz0. reflexivity.
    - destruct HH as [HvH HH_c].
      destruct (hom_to_aff_nz_coords H HvH Hznz) as [ax [ay [HHaff [Hax [Hay [Hhx Hhy]]]]]].
      assert (Hv : proj_valid (mkProj (fmul p (hx H) (hz H)) (fmul p (hy H) (fsqr p (hz H))) (hz H))).
      { unfold proj_valid. simpl. destruct HvH as [_ [_ Hz]].
        split; [apply fmul_bounds | split; [apply fmul_bounds | exact Hz]]. }
      assert (Haff : proj_to_aff (mkProj (fmul p (hx H) (hz H)) (fmul p (hy H) (fsqr p (hz H))) (hz H)) = hom_to_aff H).
      { rewrite HHaff. apply proj_to_aff_eq_pt; [exact Hv | exact Hznz | exact Hax | exact Hay | |].
        - simpl. norm_feq. rewrite Hhx. ring.
        - simpl. norm_feq. rewrite Hhy. ring. }
      split; [apply proj_on_curve_of_aff; [exact Hv | rewrite Haff; apply hom_to_aff_on_curve; split; assumption] | exact Haff].
  Qed.

  Lemma ec_rcb_add_valid : forall P Q, hom_valid (ec_rcb_add P Q).
  Proof.
    intros P Q. unfold ec_rcb_add, hom_valid. simpl.
    split; [apply fsub_bounds | split; [apply fadd_bounds | apply fadd_bounds]].
  Qed.

  (** Polynomial form of RCB 2016 Algorithm 1 coordinates (matches ec_rcb_add mod p) *)
  Definition rcb_X (x1 y1 z1 x2 y2 z2 : Z) : Z :=
    let t0 := x1 * x2 in let t1 := y1 * y2 in let t2 := z1 * z2 in
    let t3 := (x1 + y1) * (x2 + y2) - (t0 + t1) in
    let t4 := (x1 + z1) * (x2 + z2) - (t0 + t2) in
    let t5 := (y1 + z1) * (y2 + z2) - (t1 + t2) in
    let z3b := 3 * b * t2 + a * t4 in
    let x3b := t1 - z3b in
    let t4b := 3 * b * t4 + a * (t0 - a * t2) in
    t3 * x3b - t5 * t4b.

  Definition rcb_Y (x1 y1 z1 x2 y2 z2 : Z) : Z :=
    let t0 := x1 * x2 in let t1 := y1 * y2 in let t2 := z1 * z2 in
    let t4 := (x1 + z1) * (x2 + z2) - (t0 + t2) in
    let z3b := 3 * b * t2 + a * t4 in
    let x3b := t1 - z3b in
    let z3c := t1 + z3b in
    let t1b := 3 * t0 + a * t2 in
    let t4b := 3 * b * t4 + a * (t0 - a * t2) in
    x3b * z3c + t1b * t4b.

  Definition rcb_Z (x1 y1 z1 x2 y2 z2 : Z) : Z :=
    let t0 := x1 * x2 in let t1 := y1 * y2 in let t2 := z1 * z2 in
    let t3 := (x1 + y1) * (x2 + y2) - (t0 + t1) in
    let t4 := (x1 + z1) * (x2 + z2) - (t0 + t2) in
    let t5 := (y1 + z1) * (y2 + z2) - (t1 + t2) in
    let z3b := 3 * b * t2 + a * t4 in
    let z3c := t1 + z3b in
    let t1b := 3 * t0 + a * t2 in
    t5 * z3c + t3 * t1b.

  Local Instance rcb_X_feq_inst : Proper (feq p ==> feq p ==> feq p ==> feq p ==> feq p ==> feq p ==> feq p) rcb_X.
  Proof. intros x1 x1' Ex1 y1 y1' Ey1 z1 z1' Ez1 x2 x2' Ex2 y2 y2' Ey2 z2 z2' Ez2. unfold rcb_X. rewrite Ex1, Ey1, Ez1, Ex2, Ey2, Ez2. reflexivity. Qed.
  Local Instance rcb_Y_feq_inst : Proper (feq p ==> feq p ==> feq p ==> feq p ==> feq p ==> feq p ==> feq p) rcb_Y.
  Proof. intros x1 x1' Ex1 y1 y1' Ey1 z1 z1' Ez1 x2 x2' Ex2 y2 y2' Ey2 z2 z2' Ez2. unfold rcb_Y. rewrite Ex1, Ey1, Ez1, Ex2, Ey2, Ez2. reflexivity. Qed.
  Local Instance rcb_Z_feq_inst : Proper (feq p ==> feq p ==> feq p ==> feq p ==> feq p ==> feq p ==> feq p) rcb_Z.
  Proof. intros x1 x1' Ex1 y1 y1' Ey1 z1 z1' Ez1 x2 x2' Ex2 y2 y2' Ey2 z2 z2' Ez2. unfold rcb_Z. rewrite Ex1, Ey1, Ez1, Ex2, Ey2, Ez2. reflexivity. Qed.

  Lemma ec_rcb_add_poly : forall P Q,
    feq p (hx (ec_rcb_add P Q)) (rcb_X (hx P) (hy P) (hz P) (hx Q) (hy Q) (hz Q)) /\
    feq p (hy (ec_rcb_add P Q)) (rcb_Y (hx P) (hy P) (hz P) (hx Q) (hy Q) (hz Q)) /\
    feq p (hz (ec_rcb_add P Q)) (rcb_Z (hx P) (hy P) (hz P) (hx Q) (hy Q) (hz Q)).
  Proof.
    intros [x1 y1 z1] [x2 y2 z2]. unfold ec_rcb_add, rcb_X, rcb_Y, rcb_Z. cbn [hx hy hz]. cbv zeta.
    split; [norm_feq; ring | split; norm_feq; ring].
  Qed.

  Lemma rcb_bihomog : forall s1 s2 x1 y1 z1 x2 y2 z2,
    feq p (rcb_X (s1 * x1) (s1 * y1) (s1 * z1) (s2 * x2) (s2 * y2) (s2 * z2))
          ((s1 * s1 * s2 * s2) * rcb_X x1 y1 z1 x2 y2 z2) /\
    feq p (rcb_Y (s1 * x1) (s1 * y1) (s1 * z1) (s2 * x2) (s2 * y2) (s2 * z2))
          ((s1 * s1 * s2 * s2) * rcb_Y x1 y1 z1 x2 y2 z2) /\
    feq p (rcb_Z (s1 * x1) (s1 * y1) (s1 * z1) (s2 * x2) (s2 * y2) (s2 * z2))
          ((s1 * s1 * s2 * s2) * rcb_Z x1 y1 z1 x2 y2 z2).
  Proof.
    intros. unfold rcb_X, rcb_Y, rcb_Z. split; [ring | split; ring].
  Qed.

  Section CompleteAdditionNo2Torsion.
    Hypothesis Hno2 : forall x, ~ feq p (x * x * x + a * x + b) 0.

    Lemma no2tor_y_nz : forall x y,
      on_curve p a b (AffPt x y) -> ~ feq p y 0.
    Proof.
      intros x y Hoc Hy0.
      pose proof (on_curve_feq p Hp Hp3 a b x y Hoc) as Hc.
      apply (Hno2 x). rewrite <- Hc, Hy0. ring.
    Qed.

    Lemma ec_rcb_add_comm : forall P Q, ec_rcb_add P Q = ec_rcb_add Q P.
    Proof.
      intros P Q.
      destruct (ec_rcb_add_poly P Q) as [HX1 [HY1 HZ1]].
      destruct (ec_rcb_add_poly Q P) as [HX2 [HY2 HZ2]].
      pose proof (ec_rcb_add_valid P Q) as [Hx1 [Hy1 Hz1]].
      pose proof (ec_rcb_add_valid Q P) as [Hx2 [Hy2 Hz2]].
      destruct (ec_rcb_add P Q) as [rx1 ry1 rz1]; destruct (ec_rcb_add Q P) as [rx2 ry2 rz2]; simpl in *.
      f_equal; apply (feq_canon p); try assumption;
        [rewrite HX1, HX2; unfold rcb_X | rewrite HY1, HY2; unfold rcb_Y | rewrite HZ1, HZ2; unfold rcb_Z]; ring.
    Qed.

    Theorem ec_rcb_add_sound : forall P Q,
      hom_on_curve P -> hom_on_curve Q ->
      hom_on_curve (ec_rcb_add P Q) /\
      hom_to_aff (ec_rcb_add P Q) = aff_add p a (hom_to_aff P) (hom_to_aff Q).
    Proof.
      assert (Hinf_l : forall P Q,
        hom_valid P -> hz P = 0 -> hx P = 0 -> hy P <> 0 ->
        hom_valid Q -> hz Q <> 0 -> hom_on_curve Q ->
        hom_on_curve (ec_rcb_add P Q) /\
        hom_to_aff (ec_rcb_add P Q) = hom_to_aff Q).
      { intros P Q HvP HzP0 HxP0 HyPnz HvQ HzQnz HQ_oc.
        assert (Hv_res : hom_valid (ec_rcb_add P Q)) by apply ec_rcb_add_valid.
        destruct (ec_rcb_add_poly P Q) as [HRX [HRY HRZ]].
        destruct (hom_to_aff_nz_coords Q HvQ HzQnz) as [x2 [y2 [HQaff [Hx2 [Hy2 [Hqx Hqy]]]]]].
        assert (HyP_f : ~ feq p (hy P) 0) by (apply feq_nz_of_canon; [destruct HvP as [_ [? _]]; exact H | exact HyPnz]).
        assert (HzQ_f : ~ feq p (hz Q) 0) by (apply feq_nz_of_canon; [destruct HvQ as [_ [_ ?]]; exact H | exact HzQnz]).
        assert (HocQ : on_curve p a b (AffPt x2 y2)) by (rewrite <- HQaff; apply hom_to_aff_on_curve; exact HQ_oc).
        assert (Hy2_f : ~ feq p y2 0) by (apply (no2tor_y_nz x2 y2 HocQ)).
        set (S := hy P * hy P * hz Q * hz Q).
        assert (HS_f : ~ feq p S 0) by (unfold S; repeat apply (feq_mul_nz p Hp Hp3); assumption).
        destruct (rcb_bihomog (hy P) (hz Q) 0 1 0 x2 y2 1) as [HbhX [HbhY HbhZ]].
        assert (HX : feq p (hx (ec_rcb_add P Q)) (S * y2 * x2)) by
          (rewrite HRX, HxP0, HzP0, Hqx, Hqy; setoid_replace (rcb_X 0 (hy P) 0 (x2 * hz Q) (y2 * hz Q) (hz Q)) with (rcb_X (hy P * 0) (hy P * 1) (hy P * 0) (hz Q * x2) (hz Q * y2) (hz Q * 1)) by (unfold rcb_X; ring); rewrite HbhX; unfold S, rcb_X; ring).
        assert (HY : feq p (hy (ec_rcb_add P Q)) (S * y2 * y2)) by
          (rewrite HRY, HxP0, HzP0, Hqx, Hqy; setoid_replace (rcb_Y 0 (hy P) 0 (x2 * hz Q) (y2 * hz Q) (hz Q)) with (rcb_Y (hy P * 0) (hy P * 1) (hy P * 0) (hz Q * x2) (hz Q * y2) (hz Q * 1)) by (unfold rcb_Y; ring); rewrite HbhY; unfold S, rcb_Y; ring).
        assert (HZ : feq p (hz (ec_rcb_add P Q)) (S * y2)) by
          (rewrite HRZ, HxP0, HzP0, Hqx, Hqy; setoid_replace (rcb_Z 0 (hy P) 0 (x2 * hz Q) (y2 * hz Q) (hz Q)) with (rcb_Z (hy P * 0) (hy P * 1) (hy P * 0) (hz Q * x2) (hz Q * y2) (hz Q * 1)) by (unfold rcb_Z; ring); rewrite HbhZ; unfold S, rcb_Z; ring).
        assert (Hres_znz : hz (ec_rcb_add P Q) <> 0) by (intro H0; apply (feq_mul_nz p Hp Hp3 S y2 HS_f Hy2_f); rewrite <- HZ, H0; reflexivity).
        assert (Haff : hom_to_aff (ec_rcb_add P Q) = hom_to_aff Q) by
          (rewrite HQaff; apply hom_to_aff_eq_pt; [exact Hv_res | exact Hres_znz | exact Hx2 | exact Hy2 | rewrite HX, HZ; ring | rewrite HY, HZ; ring]).
        split; [apply hom_on_curve_of_aff_nz; [exact Hv_res | exact Hres_znz | rewrite Haff, HQaff; exact HocQ] | exact Haff]. }
      intros P Q HP HQ.
      assert (Hv_res : hom_valid (ec_rcb_add P Q)) by apply ec_rcb_add_valid.
      destruct (ec_rcb_add_poly P Q) as [HRX [HRY HRZ]].
      destruct HP as [HvP [[HzP0 [HxP0 HyPnz]] | [HzPnz HcP]]];
      destruct HQ as [HvQ [[HzQ0 [HxQ0 HyQnz]] | [HzQnz HcQ]]].
      - (* Case 1: O + O = O *)
        assert (HyP_f : ~ feq p (hy P) 0) by (apply feq_nz_of_canon; [destruct HvP as [_ [? _]]; exact H | exact HyPnz]).
        assert (HyQ_f : ~ feq p (hy Q) 0) by (apply feq_nz_of_canon; [destruct HvQ as [_ [? _]]; exact H | exact HyQnz]).
        rewrite HxP0, HzP0, HxQ0, HzQ0 in HRX, HRY, HRZ. unfold rcb_X, rcb_Y, rcb_Z in HRX, HRY, HRZ.
        assert (EX0 : hx (ec_rcb_add P Q) = 0) by (apply (feq_canon p); [destruct Hv_res; assumption | lia | rewrite HRX; ring]).
        assert (EZ0 : hz (ec_rcb_add P Q) = 0) by (apply (feq_canon p); [destruct Hv_res as [_ [_ ?]]; assumption | lia | rewrite HRZ; ring]).
        assert (EYnz : hy (ec_rcb_add P Q) <> 0).
        { intro H0. assert (Hfeq : feq p ((hy P * hy Q) * (hy P * hy Q)) 0) by (rewrite <- H0, HRY; ring).
          assert (Hpq : ~ feq p (hy P * hy Q) 0) by (apply (feq_mul_nz p Hp Hp3); assumption).
          exact (feq_mul_nz p Hp Hp3 _ _ Hpq Hpq Hfeq). }
        split; [split; [exact Hv_res | left; auto] | unfold hom_to_aff; rewrite EZ0, HzP0, HzQ0; reflexivity].
      - (* Case 2: O + Q = Q *)
        destruct (Hinf_l P Q HvP HzP0 HxP0 HyPnz HvQ HzQnz (conj HvQ (or_intror (conj HzQnz HcQ)))) as [Hoc Haff].
        split; [exact Hoc | replace (hom_to_aff P) with AffInf by (unfold hom_to_aff; rewrite HzP0; reflexivity); rewrite aff_add_id_l; exact Haff].
      - (* Case 3: P + O = P (by commutativity of ec_rcb_add) *)
        rewrite ec_rcb_add_comm.
        destruct (Hinf_l Q P HvQ HzQ0 HxQ0 HyQnz HvP HzPnz (conj HvP (or_intror (conj HzPnz HcP)))) as [Hoc Haff].
        split; [exact Hoc | replace (hom_to_aff Q) with AffInf by (unfold hom_to_aff; rewrite HzQ0; reflexivity); rewrite aff_add_id_r; exact Haff].
      - (* Case 4: Both finite P = (x1, y1), Q = (x2, y2) *)
        destruct (hom_to_aff_nz_coords P HvP HzPnz) as [x1 [y1 [HPaff [Hx1 [Hy1 [Hpx Hpy]]]]]].
        destruct (hom_to_aff_nz_coords Q HvQ HzQnz) as [x2 [y2 [HQaff [Hx2 [Hy2 [Hqx Hqy]]]]]].
        assert (HzP_f : ~ feq p (hz P) 0) by (apply feq_nz_of_canon; [destruct HvP as [_ [_ ?]]; exact H | exact HzPnz]).
        assert (HzQ_f : ~ feq p (hz Q) 0) by (apply feq_nz_of_canon; [destruct HvQ as [_ [_ ?]]; exact H | exact HzQnz]).
        assert (HocP : on_curve p a b (AffPt x1 y1)) by (rewrite <- HPaff; apply hom_to_aff_on_curve; split; [exact HvP | right; split; assumption]).
        assert (HocQ : on_curve p a b (AffPt x2 y2)) by (rewrite <- HQaff; apply hom_to_aff_on_curve; split; [exact HvQ | right; split; assumption]).
        assert (Hy1_f : ~ feq p y1 0) by (apply (no2tor_y_nz x1 y1 HocP)).
        assert (Hy2_f : ~ feq p y2 0) by (apply (no2tor_y_nz x2 y2 HocQ)).
        pose proof (on_curve_feq p Hp Hp3 a b x1 y1 HocP) as Hc1.
        pose proof (on_curve_feq p Hp Hp3 a b x2 y2 HocQ) as Hc2.
        set (S := hz P * hz P * hz Q * hz Q).
        assert (HS_f : ~ feq p S 0) by (unfold S; repeat apply (feq_mul_nz p Hp Hp3); assumption).
        destruct (rcb_bihomog (hz P) (hz Q) x1 y1 1 x2 y2 1) as [HbhX0 [HbhY0 HbhZ0]].
        assert (HbhX : feq p (hx (ec_rcb_add P Q)) (S * rcb_X x1 y1 1 x2 y2 1)) by
          (rewrite HRX, Hpx, Hpy, Hqx, Hqy; setoid_replace (rcb_X (x1 * hz P) (y1 * hz P) (hz P) (x2 * hz Q) (y2 * hz Q) (hz Q)) with (rcb_X (hz P * x1) (hz P * y1) (hz P * 1) (hz Q * x2) (hz Q * y2) (hz Q * 1)) by (unfold rcb_X; ring); rewrite HbhX0; unfold S; ring).
        assert (HbhY : feq p (hy (ec_rcb_add P Q)) (S * rcb_Y x1 y1 1 x2 y2 1)) by
          (rewrite HRY, Hpx, Hpy, Hqx, Hqy; setoid_replace (rcb_Y (x1 * hz P) (y1 * hz P) (hz P) (x2 * hz Q) (y2 * hz Q) (hz Q)) with (rcb_Y (hz P * x1) (hz P * y1) (hz P * 1) (hz Q * x2) (hz Q * y2) (hz Q * 1)) by (unfold rcb_Y; ring); rewrite HbhY0; unfold S; ring).
        assert (HbhZ : feq p (hz (ec_rcb_add P Q)) (S * rcb_Z x1 y1 1 x2 y2 1)) by
          (rewrite HRZ, Hpx, Hpy, Hqx, Hqy; setoid_replace (rcb_Z (x1 * hz P) (y1 * hz P) (hz P) (x2 * hz Q) (y2 * hz Q) (hz Q)) with (rcb_Z (hz P * x1) (hz P * y1) (hz P * 1) (hz Q * x2) (hz Q * y2) (hz Q * 1)) by (unfold rcb_Z; ring); rewrite HbhZ0; unfold S; ring).
        assert (Hb_elim : feq p b (y1 * y1 - x1 * x1 * x1 - a * x1)) by (rewrite Hc1; ring).
        destruct (Z.eq_dec x1 x2) as [Hx_eq | Hx_neq].
        * subst x2.
          destruct (same_x_y_cases p Hp Hp3 a b x1 y1 y2 HocP HocQ) as [Hy_eq | Hy_opp].
          -- (* Subcase 4a: Doubling P = Q *)
             subst y2.
             assert (HZ_id : feq p (rcb_Z x1 y1 1 x1 y1 1) (8 * y1 * y1 * y1)) by (unfold rcb_Z; rewrite Hb_elim; ring).
             assert (H8 : ~ feq p 8 0) by (setoid_replace 8 with (2 * (2 * 2)) by ring; repeat apply (feq_mul_nz p Hp Hp3); exact (feq_2_nz p Hp3)).
             assert (HZ_nz : hz (ec_rcb_add P Q) <> 0) by
               (intro H0; apply (feq_mul_nz p Hp Hp3 S (8 * y1 * y1 * y1)); [exact HS_f | repeat apply (feq_mul_nz p Hp Hp3); assumption | rewrite <- HZ_id, <- HbhZ, H0; reflexivity]).
             assert (Haff : hom_to_aff (ec_rcb_add P Q) = aff_add p a (hom_to_aff P) (hom_to_aff Q)).
             { rewrite HPaff, HQaff. cbn [aff_add]. rewrite Z.eqb_refl.
               destruct (Z.eqb_spec y1 (fneg p y1)) as [Habs | _].
               { exfalso. apply Hy1_f.
                 assert (H2y : feq p (2 * y1) 0) by (setoid_replace (2 * y1) with (y1 - (- y1)) by ring; rewrite <- (feq_fneg p Hp3 y1), <- Habs; ring).
                 destruct (feq_mul_eq0 p Hp Hp3 2 y1 H2y) as [H2 | H0]; [exfalso; exact (feq_2_nz p Hp3 H2) | exact H0]. }
               cbv zeta.
               apply hom_to_aff_eq_pt; [exact Hv_res | exact HZ_nz | apply fsub_bounds | apply fsub_bounds | |];
                 [rewrite HbhX, HbhZ, HZ_id; unfold rcb_X | rewrite HbhY, HbhZ, HZ_id; unfold rcb_Y];
                 (rewrite Hb_elim; norm_feq; field; split; [exact Hy1_f | exact (feq_2_nz p Hp3)]). }
             split; [apply hom_on_curve_of_aff_nz; [exact Hv_res | exact HZ_nz | rewrite Haff; apply (aff_add_on_curve p Hp Hp3 a b); rewrite HPaff || rewrite HQaff; assumption] | exact Haff].
          -- (* Subcase 4b: Inverse P = -Q -> X3 = 0, Z3 = 0, Y3 = S * (2*y1)^3 * y_{2P} <> 0 *)
             assert (Hy2_eq : feq p y2 (- y1)) by (rewrite Hy_opp, (feq_fneg p Hp3 y2); ring).
             assert (EX0 : hx (ec_rcb_add P Q) = 0) by (apply (feq_canon p); [destruct Hv_res; assumption | lia | rewrite HbhX; unfold rcb_X; rewrite Hy2_eq, Hb_elim; ring]).
             assert (EZ0 : hz (ec_rcb_add P Q) = 0) by (apply (feq_canon p); [destruct Hv_res as [_ [_ ?]]; assumption | lia | rewrite HbhZ; unfold rcb_Z; rewrite Hy2_eq, Hb_elim; ring]).
             assert (H2P_oc : on_curve p a b (aff_add p a (AffPt x1 y1) (AffPt x1 y1))) by (apply (aff_add_on_curve p Hp Hp3 a b); exact HocP).
             set (l2 := fdiv p (3 * x1 * x1 + a) (2 * y1)).
             assert (H2P_fin : exists x2p y2p, aff_add p a (AffPt x1 y1) (AffPt x1 y1) = AffPt x2p y2p /\ feq p y2p (l2 * (x1 - (l2 * l2 - 2 * x1)) - y1)).
             { cbn [aff_add]. rewrite Z.eqb_refl.
               destruct (Z.eqb_spec y1 (fneg p y1)) as [Habs | _].
               { exfalso. apply Hy1_f.
                 assert (H2y : feq p (2 * y1) 0) by (setoid_replace (2 * y1) with (y1 - (- y1)) by ring; rewrite <- (feq_fneg p Hp3 y1), <- Habs; ring).
                 destruct (feq_mul_eq0 p Hp Hp3 2 y1 H2y) as [H2 | H0]; [exfalso; exact (feq_2_nz p Hp3 H2) | exact H0]. }
               cbv zeta. eexists _, _. split; [reflexivity | unfold l2; norm_feq; field; split; [exact Hy1_f | exact (feq_2_nz p Hp3)]]. }
             destruct H2P_fin as [x2p [y2p [E2P Hy2p_eq]]]. rewrite E2P in H2P_oc.
             assert (Hy2p_nz : ~ feq p y2p 0) by (apply (no2tor_y_nz x2p y2p H2P_oc)).
             assert (EY_id : feq p (rcb_Y x1 y1 1 x1 y2 1) (8 * y1 * y1 * y1 * y2p)) by
               (unfold rcb_Y; rewrite Hy2_eq, Hb_elim, Hy2p_eq; unfold l2; field; split; [exact Hy1_f | exact (feq_2_nz p Hp3)]).
             assert (H8 : ~ feq p 8 0) by (setoid_replace 8 with (2 * (2 * 2)) by ring; repeat apply (feq_mul_nz p Hp Hp3); exact (feq_2_nz p Hp3)).
             assert (EYnz : hy (ec_rcb_add P Q) <> 0) by
               (intro H0; apply (feq_mul_nz p Hp Hp3 S (8 * y1 * y1 * y1 * y2p)); [exact HS_f | repeat apply (feq_mul_nz p Hp Hp3); assumption | rewrite <- EY_id, <- HbhY, H0; reflexivity]).
             split; [split; [exact Hv_res | left; auto] | rewrite HPaff, HQaff; unfold hom_to_aff; rewrite EZ0; cbn [Z.eqb aff_add]; rewrite Z.eqb_refl, Hy_opp, Z.eqb_refl; reflexivity].
        * (* Subcase 4c: Distinct x1 <> x2 -> Z3 = S * (x2 - x1)^3 * y_{P - Q} <> 0 *)
          assert (Hdx : ~ feq p (x2 - x1) 0) by (apply (feq_sub_nz p Hp Hp3); lia).
          assert (HPmQ_oc : on_curve p a b (aff_add p a (AffPt x1 y1) (aff_neg p (AffPt x2 y2))))
            by (apply (aff_add_on_curve p Hp Hp3 a b); [exact HocP | apply (aff_neg_on_curve p Hp Hp3 a b); exact HocQ]).
          set (lm := fdiv p (- y2 - y1) (x2 - x1)). set (lp := fdiv p (y2 - y1) (x2 - x1)).
          assert (HPmQ_fin : exists xm ym, aff_add p a (AffPt x1 y1) (aff_neg p (AffPt x2 y2)) = AffPt xm ym /\ feq p ym (lm * (x1 - (lm * lm - x1 - x2)) - y1)).
          { cbn [aff_neg aff_add]. destruct (Z.eqb_spec x1 x2); [lia |].
            cbv zeta. eexists _, _. split; [reflexivity | unfold lm; norm_feq; field; exact Hdx]. }
          destruct HPmQ_fin as [xm [ym [EPmQ Hym_eq]]]. rewrite EPmQ in HPmQ_oc.
          assert (Hym_nz : ~ feq p ym 0) by (apply (no2tor_y_nz xm ym HPmQ_oc)).
          set (S2 := y1 * y1 + (x2 * x2 * x2 - x1 * x1 * x1) + a * (x2 - x1)).
          assert (Hy2_sq : feq p (y2 * y2) S2) by (unfold S2; rewrite Hc2, Hb_elim; ring).
          set (dx := x2 - x1).
          set (AZ := 3 * y1 * S2 + y1 * y1 * y1 - y1 * dx * dx * (2 * x1 + x2) - y1 * dx * dx * dx).
          set (BZ := S2 + 3 * y1 * y1 - dx * dx * (2 * x1 + x2)).
          assert (Hym_lin : feq p (dx * dx * dx * ym) (AZ + BZ * y2)).
          { rewrite Hym_eq.
            setoid_replace (dx * dx * dx * (lm * (x1 - (lm * lm - x1 - x2)) - y1))
              with ((3 * y1 * (y2 * y2) + y1 * y1 * y1 - y1 * dx * dx * (2 * x1 + x2) - y1 * dx * dx * dx) + ((y2 * y2) + 3 * y1 * y1 - dx * dx * (2 * x1 + x2)) * y2)
              by (unfold dx, lm; field; exact Hdx).
            rewrite !Hy2_sq. unfold AZ, BZ. ring. }
          assert (HZ_id : feq p (rcb_Z x1 y1 1 x2 y2 1) (dx * dx * dx * ym)).
          { rewrite Hym_lin.
            setoid_replace (rcb_Z x1 y1 1 x2 y2 1)
              with (y1 * (y2 * y2) + y1 * y1 * y2 + (y1 + y2) * (3 * b + a * (x1 + x2)) + (x1 * y2 + x2 * y1) * (3 * x1 * x2 + a))
              by (unfold rcb_Z; ring).
            rewrite Hy2_sq, Hb_elim. unfold AZ, BZ, S2, dx. ring. }
          assert (HZ_nz : hz (ec_rcb_add P Q) <> 0) by
            (intro H0; apply (feq_mul_nz p Hp Hp3 S (dx * dx * dx * ym)); [exact HS_f | repeat apply (feq_mul_nz p Hp Hp3); unfold dx; assumption | rewrite <- HZ_id, <- HbhZ, H0; reflexivity]).
          assert (Haff : hom_to_aff (ec_rcb_add P Q) = aff_add p a (hom_to_aff P) (hom_to_aff Q)).
          { rewrite HPaff, HQaff. cbn [aff_add]. destruct (Z.eqb_spec x1 x2); [lia |]. cbv zeta.
            apply hom_to_aff_eq_pt; [exact Hv_res | exact HZ_nz | apply fsub_bounds | apply fsub_bounds | |].
            - rewrite HbhX, HbhZ, HZ_id. norm_feq. fold lp.
              set (Ax := S2 + y1 * y1 - (x1 + x2) * dx * dx). set (Bx := - 2 * y1).
              assert (Hx_lin : feq p (dx * dx * (lp * lp - x1 - x2)) (Ax + Bx * y2)).
              { setoid_replace (dx * dx * (lp * lp - x1 - x2)) with ((y2 * y2) + y1 * y1 - (x1 + x2) * dx * dx + (- 2 * y1) * y2) by (unfold dx, lp; field; exact Hdx).
                rewrite Hy2_sq. unfold Ax, Bx. ring. }
              assert (HrcbX_lin : feq p (rcb_X x1 y1 1 x2 y2 1)
                (x1 * y1 * S2 + x2 * y1 * y1 * y2 - (x1 * y2 + x2 * y1) * (3 * b + a * (x1 + x2)) - (y1 + y2) * (3 * b * (x1 + x2) + a * (x1 * x2 - a)))).
              { setoid_replace (rcb_X x1 y1 1 x2 y2 1)
                  with (x1 * y1 * (y2 * y2) + x2 * y1 * y1 * y2 - (x1 * y2 + x2 * y1) * (3 * b + a * (x1 + x2)) - (y1 + y2) * (3 * b * (x1 + x2) + a * (x1 * x2 - a)))
                  by (unfold rcb_X; ring).
                rewrite Hy2_sq. reflexivity. }
              assert (Hprod : feq p (dx * dx * rcb_X x1 y1 1 x2 y2 1) ((Ax + Bx * y2) * (AZ + BZ * y2))) by
                (setoid_replace ((Ax + Bx * y2) * (AZ + BZ * y2)) with ((Ax * AZ + Bx * BZ * (y2 * y2)) + (Ax * BZ + Bx * AZ) * y2) by ring; rewrite Hy2_sq, HrcbX_lin, Hb_elim; unfold Ax, Bx, AZ, BZ, S2, dx; ring).
              assert (Heq_x : feq p (rcb_X x1 y1 1 x2 y2 1) ((lp * lp - x1 - x2) * (dx * dx * dx * ym))).
              { setoid_replace ((lp * lp - x1 - x2) * (dx * dx * dx * ym)) with (fdiv p ((dx * dx * (lp * lp - x1 - x2)) * (dx * dx * dx * ym)) (dx * dx)) by (unfold dx; field; exact Hdx).
                rewrite Hx_lin, Hym_lin, <- Hprod. unfold dx. field. exact Hdx. }
              rewrite Heq_x. ring.
            - rewrite HbhY, HbhZ, HZ_id. norm_feq. fold lp.
              set (Ay := 3 * y1 * S2 + y1 * y1 * y1 - y1 * dx * dx * (2 * x1 + x2) - y1 * dx * dx * dx).
              set (By := - S2 - 3 * y1 * y1 + dx * dx * (2 * x1 + x2)).
              assert (Hy_lin : feq p (dx * dx * dx * (lp * (x1 - (lp * lp - x1 - x2)) - y1)) (Ay + By * y2)).
              { setoid_replace (dx * dx * dx * (lp * (x1 - (lp * lp - x1 - x2)) - y1)) with ((3 * y1 * (y2 * y2) + y1 * y1 * y1 - y1 * dx * dx * (2 * x1 + x2) - y1 * dx * dx * dx) + (- (y2 * y2) - 3 * y1 * y1 + dx * dx * (2 * x1 + x2)) * y2) by (unfold dx, lp; field; exact Hdx).
                rewrite !Hy2_sq. unfold Ay, By. ring. }
              assert (HrcbY_lin : feq p (rcb_Y x1 y1 1 x2 y2 1)
                (y1 * y1 * S2 - (3 * b + a * (x1 + x2)) * (3 * b + a * (x1 + x2)) + (3 * x1 * x2 + a) * (3 * b * (x1 + x2) + a * (x1 * x2 - a)))).
              { setoid_replace (rcb_Y x1 y1 1 x2 y2 1)
                  with (y1 * y1 * (y2 * y2) - (3 * b + a * (x1 + x2)) * (3 * b + a * (x1 + x2)) + (3 * x1 * x2 + a) * (3 * b * (x1 + x2) + a * (x1 * x2 - a)))
                  by (unfold rcb_Y; ring).
                rewrite Hy2_sq. reflexivity. }
              assert (Hprod : feq p (dx * dx * dx * rcb_Y x1 y1 1 x2 y2 1) ((Ay + By * y2) * (AZ + BZ * y2))) by
                (setoid_replace ((Ay + By * y2) * (AZ + BZ * y2)) with ((Ay * AZ + By * BZ * (y2 * y2)) + (Ay * BZ + By * AZ) * y2) by ring; rewrite Hy2_sq, HrcbY_lin, Hb_elim; unfold Ay, By, AZ, BZ, S2, dx; ring).
              assert (Heq_y : feq p (rcb_Y x1 y1 1 x2 y2 1) ((lp * (x1 - (lp * lp - x1 - x2)) - y1) * (dx * dx * dx * ym))).
              { setoid_replace ((lp * (x1 - (lp * lp - x1 - x2)) - y1) * (dx * dx * dx * ym)) with (fdiv p ((dx * dx * dx * (lp * (x1 - (lp * lp - x1 - x2)) - y1)) * (dx * dx * dx * ym)) (dx * dx * dx)) by (unfold dx; field; exact Hdx).
                rewrite Hy_lin, Hym_lin, <- Hprod. unfold dx. field. exact Hdx. }
              rewrite Heq_y. ring. }
          split; [apply hom_on_curve_of_aff_nz; [exact Hv_res | exact HZ_nz | rewrite Haff; apply (aff_add_on_curve p Hp Hp3 a b); rewrite HPaff || rewrite HQaff; assumption] | exact Haff].
    Qed.

    Lemma ec_mult_ct_loop_invariant : forall d P step,
      0 <= d < 2 ^ 256 -> (step <= 256)%nat ->
      hom_on_curve P ->
      let R := ec_mult_ct_loop d P step in
      hom_on_curve R /\
      hom_to_aff R = aff_mul p a (d / 2 ^ (256 - Z.of_nat step)) (hom_to_aff P).
    Proof.
      intros d P step Hd Hle HP.
      assert (HP_aff : on_curve p a b (hom_to_aff P)) by (apply hom_to_aff_on_curve; exact HP).
      induction step as [| s IH].
      - cbn [ec_mult_ct_loop Z.of_nat]. rewrite Z.sub_0_r, Z.div_small by exact Hd. split; [exact hom_O_on_curve | reflexivity].
      - destruct (IH ltac:(lia)) as [HR_oc HR_aff].
        cbn [ec_mult_ct_loop]. unfold ec_mult_ct_step. cbv zeta.
        remember (ec_mult_ct_loop d P s) as R eqn:ER.
        remember (255 - Z.of_nat s) as i eqn:Ei.
        assert (Hi : 0 <= i) by lia.
        assert (Hi1 : 256 - Z.of_nat s = i + 1) by lia.
        assert (Hi0 : 256 - Z.of_nat (S s) = i) by lia.
        rewrite Hi0. rewrite Hi1 in HR_aff.
        destruct (ec_rcb_add_sound R R HR_oc HR_oc) as [HD_oc HD_aff].
        destruct (ec_rcb_add_sound (ec_rcb_add R R) P HD_oc HP) as [HA_oc HA_aff].
        rewrite HR_aff in HD_aff.
        assert (HD_mul : hom_to_aff (ec_rcb_add R R) = aff_mul p a (2 * (d / 2 ^ (i + 1))) (hom_to_aff P)).
        { rewrite HD_aff, <- (aff_mul_add p Hp Hp3 a b Hns _ _ _ HP_aff). f_equal. lia. }
        rewrite (div_pow2_step d i Hi).
        destruct (bit_at_01 d i) as [Hb0 | Hb1]; [rewrite Hb0 | rewrite Hb1]; cbn [Z.eqb Z.compare].
        + split; [exact HD_oc | rewrite HD_mul; f_equal; lia].
        + split; [exact HA_oc | rewrite HA_aff, HD_mul, (aff_mul_add p Hp Hp3 a b Hns _ 1 _ HP_aff), aff_mul_1; reflexivity].
    Qed.

    Theorem ec_mult_ct_sound : forall d S,
      0 <= d < 2 ^ 256 -> proj_on_curve S ->
      proj_on_curve (ec_mult_ct d S) /\
      proj_to_aff (ec_mult_ct d S) = aff_mul p a d (proj_to_aff S).
    Proof.
      intros d S Hd HS. unfold ec_mult_ct.
      destruct (ec_jac_to_hom_sound S HS) as [HP_oc HP_aff].
      destruct (ec_mult_ct_loop_invariant d _ 256 Hd ltac:(lia) HP_oc) as [HH_oc HH_aff].
      destruct (ec_hom_to_jac_sound _ HH_oc) as [HR_oc HR_aff].
      split; [exact HR_oc |].
      rewrite HR_aff, HH_aff, HP_aff.
      replace (256 - Z.of_nat 256) with 0 by lia.
      change (2 ^ 0) with 1. rewrite Z.div_1_r. reflexivity.
    Qed.

    Lemma ec_mult_ct_loop_384_invariant : forall d P step,
      0 <= d < 2 ^ 384 -> (step <= 384)%nat ->
      hom_on_curve P ->
      let R := ec_mult_ct_loop_384 d P step in
      hom_on_curve R /\
      hom_to_aff R = aff_mul p a (d / 2 ^ (384 - Z.of_nat step)) (hom_to_aff P).
    Proof.
      intros d P step Hd Hle HP.
      assert (HP_aff : on_curve p a b (hom_to_aff P)) by (apply hom_to_aff_on_curve; exact HP).
      induction step as [| s IH].
      - cbn [ec_mult_ct_loop_384 Z.of_nat]. rewrite Z.sub_0_r, Z.div_small by exact Hd. split; [exact hom_O_on_curve | reflexivity].
      - destruct (IH ltac:(lia)) as [HR_oc HR_aff].
        cbn [ec_mult_ct_loop_384]. unfold ec_mult_ct_step. cbv zeta.
        remember (ec_mult_ct_loop_384 d P s) as R eqn:ER.
        remember (383 - Z.of_nat s) as i eqn:Ei.
        assert (Hi : 0 <= i) by lia.
        assert (Hi1 : 384 - Z.of_nat s = i + 1) by lia.
        assert (Hi0 : 384 - Z.of_nat (S s) = i) by lia.
        rewrite Hi0. rewrite Hi1 in HR_aff.
        destruct (ec_rcb_add_sound R R HR_oc HR_oc) as [HD_oc HD_aff].
        destruct (ec_rcb_add_sound (ec_rcb_add R R) P HD_oc HP) as [HA_oc HA_aff].
        rewrite HR_aff in HD_aff.
        assert (HD_mul : hom_to_aff (ec_rcb_add R R) = aff_mul p a (2 * (d / 2 ^ (i + 1))) (hom_to_aff P)).
        { rewrite HD_aff, <- (aff_mul_add p Hp Hp3 a b Hns _ _ _ HP_aff). f_equal. lia. }
        rewrite (div_pow2_step d i Hi).
        destruct (bit_at_01 d i) as [Hb0 | Hb1]; [rewrite Hb0 | rewrite Hb1]; cbn [Z.eqb Z.compare].
        + split; [exact HD_oc | rewrite HD_mul; f_equal; lia].
        + split; [exact HA_oc | rewrite HA_aff, HD_mul, (aff_mul_add p Hp Hp3 a b Hns _ 1 _ HP_aff), aff_mul_1; reflexivity].
    Qed.

    Theorem ec_mult_ct_384_sound : forall d S,
      0 <= d < 2 ^ 384 -> proj_on_curve S ->
      proj_on_curve (ec_mult_ct_384 d S) /\
      proj_to_aff (ec_mult_ct_384 d S) = aff_mul p a d (proj_to_aff S).
    Proof.
      intros d S Hd HS. unfold ec_mult_ct_384.
      destruct (ec_jac_to_hom_sound S HS) as [HP_oc HP_aff].
      destruct (ec_mult_ct_loop_384_invariant d _ 384 Hd ltac:(lia) HP_oc) as [HH_oc HH_aff].
      destruct (ec_hom_to_jac_sound _ HH_oc) as [HR_oc HR_aff].
      split; [exact HR_oc |].
      rewrite HR_aff, HH_aff, HP_aff.
      replace (384 - Z.of_nat 384) with 0 by lia.
      change (2 ^ 0) with 1. rewrite Z.div_1_r. reflexivity.
    Qed.

  End CompleteAdditionNo2Torsion.

End EcJacobianTheory.
