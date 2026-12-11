(** * Generic Short Weierstrass (a = -3) Affine Group Law over Prime Field F_p
 *
 * Track B (Rocq 9.2, zero axioms, zero Admitted, zero classical logic).
 *
 * Proves for any prime p > 3 and non-singular b (4*(-3)^3 + 27*b^2 mod p <> 0):
 *   - Setoid field structure feq p with ring/field tactics
 *   - Closure, identity, inverse, commutativity, cancellation, associativity
 *   - Signed integer scalar multiplication aff_mul, homomorphism
 *     [u]P + [v]([d]P) = [u + v*d]P, and aff_mul_mod_order
 *)

From Stdlib Require Import ZArith Znumtheory Bool List Lia Setoid Morphisms Ring Field.
From P384Verified Require Import P384Prime.
Import ListNotations.
Open Scope Z_scope.

(** ** 3. Setoid Field Structure for F_p *)

Record feq (p a b : Z) : Prop := mkFeq { feq_val : a mod p = b mod p }.

Section PrimeFieldAlgebra.
  Variable p : Z.
  Hypothesis Hp : prime p.
  Hypothesis Hp3 : p > 3.

  Global Instance feq_equiv : Equivalence (feq p).
  Proof.
    constructor; [intros x; constructor; reflexivity | intros x y [H]; constructor; symmetry; exact H | intros x y z [H1] [H2]; constructor; congruence].
  Qed.
  Global Instance Zadd_feq_compat : Proper (feq p ==> feq p ==> feq p) Z.add.
  Proof. intros a1 a2 [Ha] b1 b2 [Hb]. constructor. rewrite Z.add_mod, Ha, Hb, <- Z.add_mod by lia. reflexivity. Qed.
  Global Instance Zsub_feq_compat : Proper (feq p ==> feq p ==> feq p) Z.sub.
  Proof. intros a1 a2 [Ha] b1 b2 [Hb]. constructor. rewrite Zminus_mod, Ha, Hb, <- Zminus_mod by lia. reflexivity. Qed.
  Global Instance Zmul_feq_compat : Proper (feq p ==> feq p ==> feq p) Z.mul.
  Proof. intros a1 a2 [Ha] b1 b2 [Hb]. constructor. rewrite Z.mul_mod, Ha, Hb, <- Z.mul_mod by lia. reflexivity. Qed.
  Global Instance Zopp_feq_compat : Proper (feq p ==> feq p) Z.opp.
  Proof. intros a1 a2 [Ha]. constructor. rewrite <- !fneg_mod by lia. unfold fneg. rewrite Ha. reflexivity. Qed.
  Global Instance finv_feq_compat : Proper (feq p ==> feq p) (finv p).
  Proof.
    intros a1 a2 [Ha]. constructor.
    rewrite <- (finv_mod_compat p a1 ltac:(lia)), <- (finv_mod_compat p a2 ltac:(lia)), Ha. reflexivity.
  Qed.
  Global Instance fdiv_feq_compat : Proper (feq p ==> feq p ==> feq p) (fdiv p).
  Proof.
    intros a1 a2 [Ha] b1 b2 [Hb]. constructor. unfold fdiv, fmul.
    rewrite !Z.mod_mod, Z.mul_mod, Ha by lia.
    rewrite <- (finv_mod_compat p b1 ltac:(lia)), Hb, (finv_mod_compat p b2 ltac:(lia)), <- Z.mul_mod by lia. reflexivity.
  Qed.

  Lemma feq_ring_theory : ring_theory 0 1 Z.add Z.mul Z.sub Z.opp (feq p).
  Proof.
    constructor; intros; constructor; f_equal; ring.
  Qed.

  Lemma feq_field_theory : field_theory 0 1 Z.add Z.mul Z.sub Z.opp (fdiv p) (finv p) (feq p).
  Proof.
    constructor.
    - exact feq_ring_theory.
    - intros [H]. rewrite Z.mod_small in H by lia. rewrite Z.mod_small in H by lia. lia.
    - intros x y. constructor. unfold fdiv, fmul. rewrite Z.mod_mod by lia. reflexivity.
    - intros x Hx. constructor.
      assert (Hxnz : x mod p <> 0).
      { intro H0. apply Hx. constructor. rewrite Z.mod_0_l by lia. exact H0. }
      pose proof (Z.mod_pos_bound x p ltac:(lia)) as Hb.
      rewrite Z.mul_comm, Z.mul_mod by lia.
      rewrite <- (finv_mod_compat p x ltac:(lia)).
      rewrite Zmult_mod_idemp_r.
      rewrite finv_spec by (assumption || lia).
      rewrite Z.mod_small by lia. reflexivity.
  Qed.

  Lemma feq_ring_morph :
    ring_morph 0 1 Z.add Z.mul Z.sub Z.opp (feq p)
               0 1 Z.add Z.mul Z.sub Z.opp Z.eqb (fun x => x).
  Proof.
    constructor; intros; try reflexivity.
    apply Z.eqb_eq in H. subst. reflexivity.
  Qed.

  Add Field Fp_field : feq_field_theory (morphism feq_ring_morph, constants [Zcst]).

  Lemma feq_canon : forall a b, 0 <= a < p -> 0 <= b < p -> feq p a b -> a = b.
  Proof. intros a b Ha Hb [Heq]. rewrite !Z.mod_small in Heq by lia. exact Heq. Qed.
  Lemma feq_mod_l : forall a, feq p (a mod p) a.
  Proof. intros a. constructor. apply Z.mod_mod; lia. Qed.
  Lemma feq_fadd : forall a b, feq p (fadd p a b) (a + b).
  Proof. intros a b. apply feq_mod_l. Qed.
  Lemma feq_fsub : forall a b, feq p (fsub p a b) (a - b).
  Proof. intros a b. apply feq_mod_l. Qed.
  Lemma feq_fneg : forall a, feq p (fneg p a) (- a).
  Proof. intros a. constructor. rewrite fneg_mod by lia. rewrite Z.mod_mod by lia. reflexivity. Qed.
  Lemma feq_fmul : forall a b, feq p (fmul p a b) (a * b).
  Proof. intros a b. apply feq_mod_l. Qed.
  Lemma feq_fsqr : forall a, feq p (fsqr p a) (a * a).
  Proof. intro a. apply feq_mod_l. Qed.
  Lemma feq_fmul2 : forall a, feq p (fmul2 p a) (2 * a).
  Proof. intro a. unfold fmul2. rewrite feq_fadd. ring. Qed.
  Lemma feq_fmul3 : forall a, feq p (fmul3 p a) (3 * a).
  Proof. intro a. unfold fmul3. rewrite !feq_fadd. ring. Qed.
  Lemma feq_fmul4 : forall a, feq p (fmul4 p a) (4 * a).
  Proof. intro a. unfold fmul4. rewrite !feq_fmul2. ring. Qed.
  Lemma feq_fmul8 : forall a, feq p (fmul8 p a) (8 * a).
  Proof. intro a. unfold fmul8. rewrite feq_fmul2, feq_fmul4. ring. Qed.
  Lemma feq_2_nz : ~ feq p 2 0.
  Proof. intros [H]. rewrite !Z.mod_small in H by lia. lia. Qed.
  Lemma feq_3_nz : ~ feq p 3 0.
  Proof. intros [H]. rewrite !Z.mod_small in H by lia. lia. Qed.

  Lemma feq_mul_nz : forall a b, ~ feq p a 0 -> ~ feq p b 0 -> ~ feq p (a * b) 0.
  Proof.
    intros a b Ha Hb [Hab]. rewrite Z.mod_0_l in Hab by lia.
    destruct (prime_mul_zero p a b Hp Hab) as [H0 | H0];
      [apply Ha | apply Hb]; constructor; rewrite Z.mod_0_l by lia; exact H0.
  Qed.

  Lemma feq_mul_eq0 : forall a b, feq p (a * b) 0 -> feq p a 0 \/ feq p b 0.
  Proof.
    intros a b [H0]. rewrite Z.mod_0_l in H0 by lia.
    destruct (prime_mul_zero p a b Hp H0) as [H | H];
      [left | right]; constructor; rewrite Z.mod_0_l by lia; exact H.
  Qed.

  Lemma feq_sq_eq : forall a b, feq p (a * a) (b * b) -> feq p a b \/ feq p a (- b).
  Proof.
    intros a b Hsq.
    assert (H0 : feq p ((a - b) * (a + b)) 0).
    { setoid_replace ((a - b) * (a + b)) with (a * a - b * b) by ring. rewrite Hsq. ring. }
    destruct (feq_mul_eq0 _ _ H0) as [Hm | Hp'].
    - left. setoid_replace a with ((a - b) + b) by ring. rewrite Hm. ring.
    - right. setoid_replace a with ((a + b) - b) by ring. rewrite Hp'. ring.
  Qed.

  Lemma feq_sub_nz : forall a b, 0 <= a < p -> 0 <= b < p -> a <> b -> ~ feq p (a - b) 0.
  Proof.
    intros a b Ha Hb Hne H0. apply Hne. apply feq_canon; [exact Ha | exact Hb |].
    setoid_replace a with ((a - b) + b) by ring. rewrite H0. ring.
  Qed.

  Lemma feq_move_0 : forall u v, feq p (u - v) 0 -> feq p u v.
  Proof. intros u v H. setoid_replace u with ((u - v) + v) by ring. rewrite H. ring. Qed.
  Lemma fneg_bounds : forall y, 0 <= fneg p y < p.
  Proof. intro y. rewrite fneg_mod by lia. apply Z.mod_pos_bound; lia. Qed.
  Lemma fneg_involutive : forall y, 0 <= y < p -> fneg p (fneg p y) = y.
  Proof. intros y Hy. apply feq_canon; [apply fneg_bounds | exact Hy |]. rewrite !feq_fneg. ring. Qed.

  (** ** 4. Generic Short Weierstrass (a = -3) Affine Curve Group Law *)

  Variable b : Z.
  Hypothesis Hns : ~ feq p (4 * (-27) + 27 * b * b) 0.

  Definition curve_rhs (x : Z) : Z :=
    fadd p (fsub p (fmul p (fsqr p x) x) (fmul3 p x)) b.

  Lemma feq_curve_rhs : forall x,
    feq p (curve_rhs x) (x * x * x - 3 * x + b).
  Proof.
    intro x. unfold curve_rhs, fmul3.
    repeat (rewrite feq_fadd || rewrite feq_fsub || rewrite feq_fmul || rewrite feq_fsqr). ring.
  Qed.

  Inductive aff_pt : Type :=
  | AffInf : aff_pt
  | AffPt : Z -> Z -> aff_pt.

  Definition on_curve (P : aff_pt) : Prop :=
    match P with
    | AffInf => True
    | AffPt x y =>
        0 <= x < p /\ 0 <= y < p /\ fsqr p y = curve_rhs x
    end.

  Lemma on_curve_feq : forall x y,
    on_curve (AffPt x y) -> feq p (y * y) (x * x * x - 3 * x + b).
  Proof.
    intros x y [Hx [Hy Heq]].
    rewrite <- feq_fsqr, Heq. apply feq_curve_rhs.
  Qed.

  Definition aff_neg (P : aff_pt) : aff_pt :=
    match P with
    | AffInf => AffInf
    | AffPt x y => AffPt x (fneg p y)
    end.

  Definition aff_add (P Q : aff_pt) : aff_pt :=
    match P, Q with
    | AffInf, _ => Q
    | _, AffInf => P
    | AffPt x1 y1, AffPt x2 y2 =>
        if Z.eqb x1 x2 then
          if Z.eqb y1 (fneg p y2) then AffInf
          else
            let num := fsub p (fmul3 p (fsqr p x1)) 3 in
            let den := fmul2 p y1 in
            let lam := fdiv p num den in
            let x3 := fsub p (fsqr p lam) (fmul2 p x1) in
            let y3 := fsub p (fmul p lam (fsub p x1 x3)) y1 in
            AffPt x3 y3
        else
          let lam := fdiv p (fsub p y2 y1) (fsub p x2 x1) in
          let x3 := fsub p (fsub p (fsqr p lam) x1) x2 in
          let y3 := fsub p (fmul p lam (fsub p x1 x3)) y1 in
          AffPt x3 y3
    end.

  Ltac norm_feq :=
    repeat (
      rewrite feq_fadd || rewrite feq_fsub || rewrite feq_fneg ||
      rewrite feq_fmul || rewrite feq_fsqr ||
      rewrite feq_fmul2 || rewrite feq_fmul3 || rewrite feq_fmul4 || rewrite feq_fmul8 ||
      rewrite feq_curve_rhs).

  Lemma aff_neg_on_curve : forall P, on_curve P -> on_curve (aff_neg P).
  Proof.
    intros [| x y] HP; simpl in *; [trivial |].
    destruct HP as [Hx [Hy Heq]].
    repeat split; try lia; try apply fneg_bounds.
    apply feq_canon; [apply Z.mod_pos_bound; lia | apply Z.mod_pos_bound; lia |].
    rewrite feq_fsqr, feq_fneg.
    setoid_replace ((- y) * (- y)) with (y * y) by ring.
    rewrite <- feq_fsqr, Heq. reflexivity.
  Qed.

  Lemma aff_neg_involutive : forall P, on_curve P -> aff_neg (aff_neg P) = P.
  Proof.
    intros [| x y] HP; simpl in *; [reflexivity |].
    destruct HP as [_ [Hy _]]. rewrite fneg_involutive by exact Hy. reflexivity.
  Qed.

  Lemma same_x_y_cases : forall x y1 y2,
    on_curve (AffPt x y1) -> on_curve (AffPt x y2) ->
    y1 = y2 \/ y1 = fneg p y2.
  Proof.
    intros x y1 y2 H1 H2.
    assert (He1 := on_curve_feq _ _ H1).
    assert (He2 := on_curve_feq _ _ H2).
    destruct H1 as [Hx1 [Hy1 _]]. destruct H2 as [_ [Hy2 _]].
    assert (Hsq : feq p (y1 * y1) (y2 * y2)) by (rewrite He1, He2; reflexivity).
    destruct (feq_sq_eq y1 y2 Hsq) as [Heq | Hopp].
    - left. apply feq_canon; assumption.
    - right. apply feq_canon; [exact Hy1 | apply fneg_bounds |].
      rewrite feq_fneg. exact Hopp.
  Qed.

  Lemma non_singular_no_double_root : forall x1,
    feq p (x1 * x1 * x1 - 3 * x1 + b) 0 ->
    feq p (3 * x1 * x1 - 3) 0 -> False.
  Proof.
    intros x1 Hroot Hder.
    assert (Hx2 : feq p (x1 * x1) 1).
    { assert (H3 : feq p (3 * (x1 * x1 - 1)) 0).
      { setoid_replace (3 * (x1 * x1 - 1)) with (3 * x1 * x1 - 3) by ring. exact Hder. }
      destruct (feq_mul_eq0 _ _ H3) as [H30 | H10]; [exfalso; exact (feq_3_nz H30) |].
      apply feq_move_0; exact H10. }
    assert (Hb_eq : feq p b (2 * x1)).
    { apply feq_move_0.
      setoid_replace (b - 2 * x1) with ((x1 * x1 * x1 - 3 * x1 + b) - x1 * (x1 * x1 - 1)) by ring.
      rewrite Hroot, Hx2. ring. }
    apply Hns. rewrite Hb_eq.
    setoid_replace (4 * -27 + 27 * (2 * x1) * (2 * x1)) with (108 * (x1 * x1 - 1)) by ring.
    rewrite Hx2. ring.
  Qed.

  Lemma aff_double_on_curve_feq : forall x1 y1 lam x3 y3,
    feq p (y1 * y1) (x1 * x1 * x1 - 3 * x1 + b) ->
    feq p (lam * (2 * y1)) (3 * x1 * x1 - 3) ->
    feq p x3 (lam * lam - 2 * x1) ->
    feq p y3 (lam * (x1 - x3) - y1) ->
    feq p (y3 * y3) (x3 * x3 * x3 - 3 * x3 + b).
  Proof.
    intros x1 y1 lam x3 y3 He1 Hlam Hx3 Hy3.
    assert (Hb : feq p b (y1 * y1 - x1 * x1 * x1 + 3 * x1)) by (rewrite He1; ring).
    rewrite Hy3, Hx3, Hb.
    apply feq_move_0.
    setoid_replace ((lam * (x1 - (lam * lam - 2 * x1)) - y1) * (lam * (x1 - (lam * lam - 2 * x1)) - y1) -
      ((lam * lam - 2 * x1) * (lam * lam - 2 * x1) * (lam * lam - 2 * x1) - 3 * (lam * lam - 2 * x1) +
       (y1 * y1 - x1 * x1 * x1 + 3 * x1)))
      with ((lam * lam - 3 * x1) * (lam * (2 * y1) - (3 * x1 * x1 - 3))) by ring.
    rewrite Hlam. ring.
  Qed.

  Lemma aff_chord_on_curve_feq : forall x1 y1 x2 y2 lam x3 y3,
    ~ feq p (x2 - x1) 0 ->
    feq p (y1 * y1) (x1 * x1 * x1 - 3 * x1 + b) ->
    feq p (y2 * y2) (x2 * x2 * x2 - 3 * x2 + b) ->
    feq p (lam * (x2 - x1)) (y2 - y1) ->
    feq p x3 (lam * lam - x1 - x2) ->
    feq p y3 (lam * (x1 - x3) - y1) ->
    feq p (y3 * y3) (x3 * x3 * x3 - 3 * x3 + b).
  Proof.
    intros x1 y1 x2 y2 lam x3 y3 Hdx He1 He2 Hlam Hx3 Hy3.
    assert (Hb1 : feq p b (y1 * y1 - x1 * x1 * x1 + 3 * x1)) by (rewrite He1; ring).
    assert (Hlam_y : feq p (lam * (y2 + y1)) (x2 * x2 + x2 * x1 + x1 * x1 - 3)).
    { assert (Hmul : feq p ((x2 - x1) * (lam * (y2 + y1) - (x2 * x2 + x2 * x1 + x1 * x1 - 3))) 0).
      { setoid_replace ((x2 - x1) * (lam * (y2 + y1) - (x2 * x2 + x2 * x1 + x1 * x1 - 3)))
          with ((lam * (x2 - x1)) * (y2 + y1) - (x2 - x1) * (x2 * x2 + x2 * x1 + x1 * x1 - 3)) by ring.
        rewrite Hlam.
        setoid_replace ((y2 - y1) * (y2 + y1)) with (y2 * y2 - y1 * y1) by ring.
        rewrite He2, He1. ring. }
      destruct (feq_mul_eq0 _ _ Hmul) as [Habs | Hok]; [contradiction |].
      apply feq_move_0; exact Hok. }
    assert (H2y1 : feq p (2 * lam * y1) (x2 * x2 + x2 * x1 + x1 * x1 - 3 - lam * lam * (x2 - x1))).
    { setoid_replace (2 * lam * y1) with (lam * (y2 + y1) - lam * (y2 - y1)) by ring.
      rewrite Hlam_y, <- Hlam. ring. }
    rewrite Hy3, Hb1.
    setoid_replace ((lam * (x1 - x3) - y1) * (lam * (x1 - x3) - y1))
      with (lam * lam * (x1 - x3) * (x1 - x3) - (2 * lam * y1) * (x1 - x3) + y1 * y1) by ring.
    rewrite H2y1, Hx3. ring.
  Qed.

  Lemma aff_add_on_curve : forall P Q,
    on_curve P -> on_curve Q -> on_curve (aff_add P Q).
  Proof.
    intros [| x1 y1] [| x2 y2] HP HQ; try assumption.
    assert (He1 := on_curve_feq _ _ HP).
    assert (He2 := on_curve_feq _ _ HQ).
    cbn [on_curve aff_add aff_neg] in *.
    destruct HP as [Hx1 [Hy1 Hc1]].
    destruct HQ as [Hx2 [Hy2 Hc2]].
    destruct (Z.eqb_spec x1 x2) as [Hx | Hx].
    - subst x2.
      destruct (Z.eqb_spec y1 (fneg p y2)) as [Hy | Hy]; [exact I |].
      assert (Hy12 : y1 = y2).
      { destruct (same_x_y_cases x1 y1 y2 (conj Hx1 (conj Hy1 Hc1)) (conj Hx1 (conj Hy2 Hc2))) as [Heq | Hopp];
          [exact Heq | exfalso; apply Hy; exact Hopp]. }
      subst y2.
      assert (Hy1_nz : ~ feq p y1 0).
      { intro H0. apply Hy.
        assert (y1 = 0) by (apply feq_canon; [exact Hy1 | lia | exact H0]).
        subst y1. unfold fneg. rewrite Z.mod_0_l by lia. reflexivity. }
      assert (Hden_nz : ~ feq p (2 * y1) 0) by (apply feq_mul_nz; [apply feq_2_nz | exact Hy1_nz]).
      cbv zeta.
      remember (fdiv p (fsub p (fmul3 p (fsqr p x1)) 3) (fmul2 p y1)) as lam eqn:Elam.
      remember (fsub p (fsqr p lam) (fmul2 p x1)) as x3 eqn:Ex3.
      remember (fsub p (fmul p lam (fsub p x1 x3)) y1) as y3 eqn:Ey3.
      split; [rewrite Ex3; apply Z.mod_pos_bound; lia
             | split; [rewrite Ey3; apply Z.mod_pos_bound; lia |]].
      apply feq_canon; [apply Z.mod_pos_bound; lia | apply Z.mod_pos_bound; lia |].
      rewrite feq_fsqr, feq_curve_rhs.
      eapply aff_double_on_curve_feq with (lam := lam).
      + exact He1.
      + rewrite Elam. norm_feq. field. split; [exact Hy1_nz | exact feq_2_nz].
      + rewrite Ex3. norm_feq. ring.
      + rewrite Ey3. norm_feq. ring.
    - assert (Hdx_nz : ~ feq p (x2 - x1) 0) by (apply feq_sub_nz; lia).
      cbv zeta.
      remember (fdiv p (fsub p y2 y1) (fsub p x2 x1)) as lam eqn:Elam.
      remember (fsub p (fsub p (fsqr p lam) x1) x2) as x3 eqn:Ex3.
      remember (fsub p (fmul p lam (fsub p x1 x3)) y1) as y3 eqn:Ey3.
      split; [rewrite Ex3; apply Z.mod_pos_bound; lia
             | split; [rewrite Ey3; apply Z.mod_pos_bound; lia |]].
      apply feq_canon; [apply Z.mod_pos_bound; lia | apply Z.mod_pos_bound; lia |].
      rewrite feq_fsqr, feq_curve_rhs.
      eapply aff_chord_on_curve_feq with (lam := lam).
      + exact Hdx_nz.
      + exact He1.
      + exact He2.
      + rewrite Elam. norm_feq. field. exact Hdx_nz.
      + rewrite Ex3. norm_feq. ring.
      + rewrite Ey3. norm_feq. ring.
  Qed.

  Lemma aff_add_id_l : forall P, aff_add AffInf P = P.
  Proof. intros [| x y]; reflexivity. Qed.

  Lemma aff_add_id_r : forall P, aff_add P AffInf = P.
  Proof. intros [| x y]; reflexivity. Qed.

  Lemma aff_add_inv_r : forall P, on_curve P -> aff_add P (aff_neg P) = AffInf.
  Proof.
    intros [| x y] HP; [reflexivity |].
    cbn [on_curve aff_add aff_neg] in *. destruct HP as [Hx [Hy _]].
    rewrite Z.eqb_refl, fneg_involutive by exact Hy.
    rewrite Z.eqb_refl. reflexivity.
  Qed.

  Lemma aff_add_comm : forall P Q,
    on_curve P -> on_curve Q -> aff_add P Q = aff_add Q P.
  Proof.
    intros [| x1 y1] [| x2 y2] HP HQ; try reflexivity.
    assert (He1 := on_curve_feq _ _ HP).
    assert (He2 := on_curve_feq _ _ HQ).
    cbn [on_curve aff_add aff_neg] in *.
    destruct HP as [Hx1 [Hy1 Hc1]].
    destruct HQ as [Hx2 [Hy2 Hc2]].
    destruct (Z.eqb_spec x1 x2) as [Hx | Hx].
    - subst x2. rewrite Z.eqb_refl.
      destruct (Z.eqb_spec y1 (fneg p y2)) as [Hy | Hy].
      + subst y1. rewrite fneg_involutive by exact Hy2. rewrite Z.eqb_refl. reflexivity.
      + destruct (Z.eqb_spec y2 (fneg p y1)) as [Hy' | Hy'].
        * exfalso. apply Hy. subst y2. symmetry. apply fneg_involutive; exact Hy1.
        * assert (Hy12 : y1 = y2).
          { destruct (same_x_y_cases x1 y1 y2 (conj Hx1 (conj Hy1 Hc1)) (conj Hx1 (conj Hy2 Hc2))) as [Heq | Hopp];
              [exact Heq | exfalso; apply Hy; exact Hopp]. }
          subst y2. reflexivity.
    - assert (Hne21 : (x2 =? x1) = false) by (apply Z.eqb_neq; lia).
      rewrite Hne21.
      assert (Hdx1 : ~ feq p (x2 - x1) 0) by (apply feq_sub_nz; lia).
      assert (Hdx2 : ~ feq p (x1 - x2) 0) by (apply feq_sub_nz; lia).
      cbv zeta.
      remember (fdiv p (fsub p y2 y1) (fsub p x2 x1)) as lam1 eqn:Elam1.
      remember (fdiv p (fsub p y1 y2) (fsub p x1 x2)) as lam2 eqn:Elam2.
      assert (Hl12 : feq p lam1 lam2) by (rewrite Elam1, Elam2; norm_feq; field; split; assumption).
      assert (Hl1 : feq p (lam1 * (x2 - x1)) (y2 - y1)) by (rewrite Elam1; norm_feq; field; exact Hdx1).
      f_equal.
      + apply feq_canon; [apply Z.mod_pos_bound; lia | apply Z.mod_pos_bound; lia |].
        norm_feq. rewrite Hl12. ring.
      + apply feq_canon; [apply Z.mod_pos_bound; lia | apply Z.mod_pos_bound; lia |].
        norm_feq. rewrite <- Hl12.
        apply feq_move_0.
        setoid_replace ((lam1 * (x1 - (lam1 * lam1 - x1 - x2)) - y1) - (lam1 * (x2 - (lam1 * lam1 - x2 - x1)) - y2))
          with (-(lam1 * (x2 - x1) - (y2 - y1))) by ring.
        rewrite Hl1. ring.
  Qed.

  Lemma aff_add_inv_l : forall P, on_curve P -> aff_add (aff_neg P) P = AffInf.
  Proof.
    intros P HP. rewrite aff_add_comm by (assumption || apply aff_neg_on_curve; assumption).
    apply aff_add_inv_r; exact HP.
  Qed.

  Lemma aff_neg_add : forall P Q,
    on_curve P -> on_curve Q ->
    aff_neg (aff_add P Q) = aff_add (aff_neg P) (aff_neg Q).
  Proof.
    intros [| x1 y1] [| x2 y2] HP HQ; try reflexivity.
    assert (He1 := on_curve_feq _ _ HP).
    assert (He2 := on_curve_feq _ _ HQ).
    cbn [on_curve aff_add aff_neg] in *.
    destruct HP as [Hx1 [Hy1 Hc1]].
    destruct HQ as [Hx2 [Hy2 Hc2]].
    assert (Hny1 : 0 <= fneg p y1 < p) by apply fneg_bounds.
    assert (Hny2 : 0 <= fneg p y2 < p) by apply fneg_bounds.
    destruct (Z.eqb_spec x1 x2) as [Hx | Hx].
    - subst x2.
      destruct (Z.eqb_spec y1 (fneg p y2)) as [Hy | Hy].
      + subst y1. rewrite !fneg_involutive by exact Hy2. rewrite Z.eqb_refl. reflexivity.
      + rewrite fneg_involutive by exact Hy2.
        destruct (Z.eqb_spec (fneg p y1) y2) as [Hy' | Hy'].
        * exfalso. apply Hy. rewrite <- Hy', fneg_involutive by exact Hy1. reflexivity.
        * assert (Hy12 : y1 = y2).
          { destruct (same_x_y_cases x1 y1 y2 (conj Hx1 (conj Hy1 Hc1)) (conj Hx1 (conj Hy2 Hc2))) as [Heq | Hopp];
              [exact Heq | exfalso; apply Hy; exact Hopp]. }
          subst y2.
          assert (Hy1_nz : ~ feq p y1 0).
          { intro H0. apply Hy.
            assert (y1 = 0) by (apply feq_canon; [exact Hy1 | lia | exact H0]).
            subst y1. unfold fneg. rewrite Z.mod_0_l by lia. reflexivity. }
          assert (Hd1 : ~ feq p (y1 + y1) 0).
          { intro H0. apply (feq_mul_nz 2 y1 feq_2_nz Hy1_nz).
            setoid_replace (2 * y1) with (y1 + y1) by ring. exact H0. }
          assert (Hd2 : ~ feq p (- y1 + - y1) 0).
          { intro H0. apply Hd1. setoid_replace (y1 + y1) with (- (- y1 + - y1)) by ring.
            rewrite H0. ring. }
          cbv zeta. cbn [aff_neg].
          remember (fdiv p (fsub p (fmul3 p (fsqr p x1)) 3) (fmul2 p y1)) as lam1 eqn:Elam1.
          remember (fdiv p (fsub p (fmul3 p (fsqr p x1)) 3) (fmul2 p (fneg p y1))) as lam2 eqn:Elam2.
          assert (Hl12 : feq p lam2 (- lam1)).
          { rewrite Elam1, Elam2. norm_feq. field.
            repeat split; try exact feq_2_nz; try exact Hy1_nz.
            intro H0. apply Hy1_nz. setoid_replace y1 with (- (- y1)) by ring. rewrite H0. ring. }
          f_equal.
          -- apply feq_canon; [apply Z.mod_pos_bound; lia | apply Z.mod_pos_bound; lia |].
             norm_feq. rewrite Hl12. ring.
          -- apply feq_canon; [apply fneg_bounds | apply Z.mod_pos_bound; lia |].
             norm_feq. rewrite Hl12. ring.
    - assert (Hdx : ~ feq p (x2 - x1) 0) by (apply feq_sub_nz; lia).
      cbv zeta. cbn [aff_neg].
      remember (fdiv p (fsub p y2 y1) (fsub p x2 x1)) as lam1 eqn:Elam1.
      remember (fdiv p (fsub p (fneg p y2) (fneg p y1)) (fsub p x2 x1)) as lam2 eqn:Elam2.
      assert (Hl12 : feq p lam2 (- lam1)).
      { rewrite Elam1, Elam2. norm_feq. field. exact Hdx. }
      f_equal.
      + apply feq_canon; [apply Z.mod_pos_bound; lia | apply Z.mod_pos_bound; lia |].
        norm_feq. rewrite Hl12. ring.
      + apply feq_canon; [apply fneg_bounds | apply Z.mod_pos_bound; lia |].
        norm_feq. rewrite Hl12. ring.
  Qed.

  (** Cancellation law: (-P) + (P + Q) = Q *)
  Lemma aff_add_cancel_l : forall P Q,
    on_curve P -> on_curve Q ->
    aff_add (aff_neg P) (aff_add P Q) = Q.
  Proof.
    intros [| x1 y1] [| x2 y2] HP HQ.
    - reflexivity.
    - reflexivity.
    - rewrite aff_add_id_r. apply aff_add_inv_l; exact HP.
    - assert (He1 := on_curve_feq _ _ HP).
      assert (He2 := on_curve_feq _ _ HQ).
      assert (Hny1 : 0 <= fneg p y1 < p) by apply fneg_bounds.
      destruct HP as [Hx1 [Hy1 Hc1]].
      destruct HQ as [Hx2 [Hy2 Hc2]].
      simpl aff_add at 2.
      destruct (Z.eqb_spec x1 x2) as [Hx | Hx].
      + subst x2.
        destruct (Z.eqb_spec y1 (fneg p y2)) as [Hy | Hy].
        * simpl. subst y1. rewrite fneg_involutive by exact Hy2. reflexivity.
        * assert (Hy12 : y1 = y2).
          { destruct (same_x_y_cases x1 y1 y2 (conj Hx1 (conj Hy1 Hc1)) (conj Hx1 (conj Hy2 Hc2))) as [Heq | Hopp];
              [exact Heq | exfalso; apply Hy; exact Hopp]. }
          subst y2.
          assert (Hy1_nz : ~ feq p y1 0).
          { intro H0. apply Hy.
            assert (y1 = 0) by (apply feq_canon; [exact Hy1 | lia | exact H0]).
            subst y1. unfold fneg. rewrite Z.mod_0_l by lia. reflexivity. }
          assert (H2y1_nz : ~ feq p (2 * y1) 0) by (apply feq_mul_nz; [apply feq_2_nz | exact Hy1_nz]).
          cbv zeta.
          remember (fdiv p (fsub p (fmul3 p (fsqr p x1)) 3) (fmul2 p y1)) as lam eqn:Elam.
          remember (fsub p (fsqr p lam) (fmul2 p x1)) as x3 eqn:Ex3.
          remember (fsub p (fmul p lam (fsub p x1 x3)) y1) as y3 eqn:Ey3.
          assert (Hx3_b : 0 <= x3 < p) by (rewrite Ex3; apply Z.mod_pos_bound; lia).
          assert (Hy3_b : 0 <= y3 < p) by (rewrite Ey3; apply Z.mod_pos_bound; lia).
          assert (Hx3_feq : feq p x3 (lam * lam - 2 * x1)) by (rewrite Ex3; norm_feq; ring).
          assert (Hy3_feq : feq p y3 (lam * (x1 - x3) - y1)) by (rewrite Ey3; norm_feq; ring).
          cbn [aff_neg aff_add].
          destruct (Z.eqb_spec x1 x3) as [Hx13 | Hx13].
          -- assert (Hy3_eq : y3 = fneg p y1).
             { apply feq_canon; [exact Hy3_b | exact Hny1 |].
               rewrite Hy3_feq, <- Hx13, feq_fneg. ring. }
             destruct (Z.eqb_spec (fneg p y1) (fneg p y3)) as [Hneg | Hneg].
             ++ exfalso. rewrite Hy3_eq, fneg_involutive in Hneg by exact Hy1.
                apply Hy. symmetry. exact Hneg.
             ++ assert (Hlam_sq : feq p (lam * lam) (3 * x1)).
                { assert (H1 : feq p x3 x1) by (rewrite Hx13; reflexivity).
                  setoid_replace (lam * lam) with ((lam * lam - 2 * x1) + 2 * x1) by ring.
                  rewrite <- Hx3_feq, H1. ring. }
                assert (Hlam_val : feq p (lam * (2 * y1)) (3 * (x1 * x1) - 3)).
                { rewrite Elam. norm_feq. field. split; [exact Hy1_nz | exact feq_2_nz]. }
                cbv zeta.
                remember (fdiv p (fsub p (fmul3 p (fsqr p x1)) 3) (fmul2 p (fneg p y1))) as lam' eqn:Elam'.
                assert (Hlam_neg : feq p lam' (- lam)).
                { rewrite Elam'. norm_feq.
                  assert (Hny1_nz : ~ feq p (- y1) 0).
                  { intro H0. apply Hy1_nz. setoid_replace y1 with (- (- y1)) by ring. rewrite H0. ring. }
                  assert (Hmul : feq p ((2 * - y1) * (- lam)) (3 * (x1 * x1) - 3)).
                  { setoid_replace ((2 * - y1) * (- lam)) with (lam * (2 * y1)) by ring. exact Hlam_val. }
                  rewrite <- Hmul. field. split; [exact Hny1_nz | exact feq_2_nz]. }
                f_equal.
                ** apply feq_canon; [apply Z.mod_pos_bound; lia | exact Hx1 |].
                   norm_feq. rewrite Hlam_neg.
                   setoid_replace ((- lam) * (- lam) - 2 * x1) with (lam * lam - 2 * x1) by ring.
                   rewrite Hlam_sq. ring.
                ** apply feq_canon; [apply Z.mod_pos_bound; lia | exact Hy1 |].
                   norm_feq. rewrite Hlam_neg.
                   setoid_replace ((- lam) * (- lam) - 2 * x1) with (lam * lam - 2 * x1) by ring.
                   rewrite Hlam_sq. ring.
          -- assert (Hdx : ~ feq p (x3 - x1) 0) by (apply feq_sub_nz; lia).
             cbv zeta.
             remember (fdiv p (fsub p y3 (fneg p y1)) (fsub p x3 x1)) as lam2 eqn:Elam2.
             assert (Hlam2 : feq p lam2 (- lam)).
             { rewrite Elam2. norm_feq.
               assert (Hy3m : feq p (y3 - (- y1)) ((- lam) * (x3 - x1))) by (rewrite Hy3_feq; ring).
               rewrite Hy3m. field. exact Hdx. }
             f_equal.
             ++ apply feq_canon; [apply Z.mod_pos_bound; lia | exact Hx1 |].
                norm_feq. rewrite Hlam2, Hx3_feq. ring.
             ++ apply feq_canon; [apply Z.mod_pos_bound; lia | exact Hy1 |].
                norm_feq. rewrite Hlam2, Hx3_feq. ring.
      + assert (Hdx : ~ feq p (x2 - x1) 0) by (apply feq_sub_nz; lia).
        cbv zeta.
        remember (fdiv p (fsub p y2 y1) (fsub p x2 x1)) as lam eqn:Elam.
        remember (fsub p (fsub p (fsqr p lam) x1) x2) as x3 eqn:Ex3.
        remember (fsub p (fmul p lam (fsub p x1 x3)) y1) as y3 eqn:Ey3.
        assert (Hx3_b : 0 <= x3 < p) by (rewrite Ex3; apply Z.mod_pos_bound; lia).
        assert (Hy3_b : 0 <= y3 < p) by (rewrite Ey3; apply Z.mod_pos_bound; lia).
        assert (Hx3_feq : feq p x3 (lam * lam - x1 - x2)) by (rewrite Ex3; norm_feq; ring).
        assert (Hy3_feq : feq p y3 (lam * (x1 - x3) - y1)) by (rewrite Ey3; norm_feq; ring).
        assert (Hlam_eq : feq p (lam * (x2 - x1)) (y2 - y1)) by (rewrite Elam; norm_feq; field; exact Hdx).
        cbn [aff_neg aff_add].
        destruct (Z.eqb_spec x1 x3) as [Hx13 | Hx13].
        * assert (Hy3_eq : y3 = fneg p y1).
          { apply feq_canon; [exact Hy3_b | exact Hny1 |].
            rewrite Hy3_feq, <- Hx13, feq_fneg. ring. }
          assert (Hlam_sq : feq p (lam * lam) (2 * x1 + x2)).
          { assert (H1 : feq p x3 x1) by (rewrite Hx13; reflexivity).
            setoid_replace (lam * lam) with ((lam * lam - x1 - x2) + (x1 + x2)) by ring.
            rewrite <- Hx3_feq, H1. ring. }
          assert (Hslope : feq p (lam * (2 * y1)) (3 * x1 * x1 - 3)).
          { assert (Hmul : feq p ((x2 - x1) * (lam * (y2 + y1) - (x2 * x2 + x2 * x1 + x1 * x1 - 3))) 0).
            { setoid_replace ((x2 - x1) * (lam * (y2 + y1) - (x2 * x2 + x2 * x1 + x1 * x1 - 3)))
                with ((lam * (x2 - x1)) * (y2 + y1) - (x2 - x1) * (x2 * x2 + x2 * x1 + x1 * x1 - 3)) by ring.
              rewrite Hlam_eq.
              setoid_replace ((y2 - y1) * (y2 + y1)) with (y2 * y2 - y1 * y1) by ring.
              rewrite He2, He1. ring. }
            destruct (feq_mul_eq0 _ _ Hmul) as [Habs | Hok]; [contradiction |].
            assert (H0 : feq p (lam * (y2 + y1)) (x2 * x2 + x2 * x1 + x1 * x1 - 3))
              by (apply feq_move_0; exact Hok).
            setoid_replace (lam * (2 * y1)) with (lam * (y2 + y1) - lam * (y2 - y1)) by ring.
            rewrite H0, <- Hlam_eq.
            setoid_replace (x2 * x2 + x2 * x1 + x1 * x1 - 3 - lam * (lam * (x2 - x1)))
              with (x2 * x2 + x2 * x1 + x1 * x1 - 3 - (lam * lam) * (x2 - x1)) by ring.
            rewrite Hlam_sq. ring. }
          destruct (Z.eqb_spec (fneg p y1) (fneg p y3)) as [Hy0 | Hny0].
          -- exfalso.
             rewrite Hy3_eq, fneg_involutive in Hy0 by exact Hy1.
             assert (Hy1_0 : feq p y1 0).
             { assert (H2 : feq p (2 * y1) 0).
               { setoid_replace (2 * y1) with (y1 + y1) by ring.
                 rewrite <- Hy0 at 1. rewrite feq_fneg. ring. }
               destruct (feq_mul_eq0 _ _ H2) as [H20 | Hy]; [exfalso; exact (feq_2_nz H20) | exact Hy]. }
             apply (non_singular_no_double_root x1).
             ++ rewrite <- He1, Hy1_0. ring.
             ++ rewrite <- Hslope, Hy1_0. ring.
          -- assert (Hy1_nz : ~ feq p y1 0).
             { intro H0. apply Hny0. rewrite Hy3_eq, fneg_involutive by exact Hy1.
               assert (y1 = 0) by (apply feq_canon; [exact Hy1 | lia | exact H0]).
               subst y1. unfold fneg. rewrite Z.mod_0_l by lia. reflexivity. }
             assert (Hny1_nz : ~ feq p (- y1) 0).
             { intro H0. apply Hy1_nz. setoid_replace y1 with (- (- y1)) by ring. rewrite H0. ring. }
             cbv zeta.
             remember (fdiv p (fsub p (fmul3 p (fsqr p x1)) 3) (fmul2 p (fneg p y1))) as lam' eqn:Elam'.
             assert (Hlam_neg : feq p lam' (- lam)).
             { rewrite Elam'. norm_feq.
               assert (Hmul : feq p ((2 * - y1) * (- lam)) (3 * (x1 * x1) - 3)).
               { setoid_replace ((2 * - y1) * (- lam)) with (lam * (2 * y1)) by ring.
                 rewrite Hslope. ring. }
               rewrite <- Hmul. field. split; [exact Hny1_nz | exact feq_2_nz]. }
             f_equal.
             ++ apply feq_canon; [apply Z.mod_pos_bound; lia | exact Hx2 |].
                norm_feq. rewrite Hlam_neg.
                setoid_replace ((- lam) * (- lam) - 2 * x1) with (lam * lam - 2 * x1) by ring.
                rewrite Hlam_sq. ring.
             ++ apply feq_canon; [apply Z.mod_pos_bound; lia | exact Hy2 |].
                norm_feq. rewrite Hlam_neg.
                setoid_replace ((- lam) * (- lam) - 2 * x1) with (lam * lam - 2 * x1) by ring.
                rewrite Hlam_sq.
                setoid_replace ((- lam) * (x1 - (2 * x1 + x2 - 2 * x1)) - - y1) with (lam * (x2 - x1) + y1) by ring.
                rewrite Hlam_eq. ring.
        * assert (Hdx3 : ~ feq p (x3 - x1) 0) by (apply feq_sub_nz; lia).
          cbv zeta.
          remember (fdiv p (fsub p y3 (fneg p y1)) (fsub p x3 x1)) as lam2 eqn:Elam2.
          assert (Hlam2 : feq p lam2 (- lam)).
          { rewrite Elam2. norm_feq.
            assert (Hy3m : feq p (y3 - (- y1)) ((- lam) * (x3 - x1))) by (rewrite Hy3_feq; ring).
            rewrite Hy3m. field. exact Hdx3. }
          f_equal.
          -- apply feq_canon; [apply Z.mod_pos_bound; lia | exact Hx2 |].
             norm_feq. rewrite Hlam2, Hx3_feq. ring.
          -- apply feq_canon; [apply Z.mod_pos_bound; lia | exact Hy2 |].
             norm_feq. rewrite Hlam2, Hx3_feq.
             apply feq_move_0.
             setoid_replace ((- lam) * (x1 - ((- lam) * (- lam) - x1 - (lam * lam - x1 - x2))) - - y1 - y2)
               with (lam * (x2 - x1) - (y2 - y1)) by ring.
             rewrite Hlam_eq. ring.
  Qed.

  Lemma aff_add_cancel_r : forall P Q,
    on_curve P -> on_curve Q ->
    aff_add (aff_add P Q) (aff_neg Q) = P.
  Proof.
    intros P Q HP HQ.
    rewrite aff_add_comm by (apply aff_add_on_curve || apply aff_neg_on_curve; assumption).
    rewrite (aff_add_comm P Q) by assumption.
    apply aff_add_cancel_l; assumption.
  Qed.

  Lemma aff_add_eq_inf_iff : forall P Q,
    on_curve P -> on_curve Q ->
    (aff_add P Q = AffInf <-> Q = aff_neg P).
  Proof.
    intros P Q HP HQ. split; intro H.
    - rewrite <- (aff_add_cancel_l P Q HP HQ), H, aff_add_id_r. reflexivity.
    - subst Q. apply aff_add_inv_r; exact HP.
  Qed.

  Lemma aff_add_eq_l_iff : forall P Q,
    on_curve P -> on_curve Q ->
    (aff_add P Q = P -> Q = AffInf).
  Proof.
    intros P Q HP HQ H.
    rewrite <- (aff_add_cancel_l P Q HP HQ), H, aff_add_inv_l by exact HP.
    reflexivity.
  Qed.

  (** Helper: (2P) + (2P) = P + (P + 2P) when all intermediate points are finite. *)
  Lemma aff_add_assoc_2P_2P : forall x1 y1,
    on_curve (AffPt x1 y1) ->
    let P := AffPt x1 y1 in
    aff_add (aff_add P P) (aff_add P P) = aff_add P (aff_add P (aff_add P P)).
  Proof.
    intros x1 y1 HP P.
    assert (H2P : on_curve (aff_add P P)) by (apply aff_add_on_curve; exact HP).
    destruct (aff_add P P) as [| x2 y2] eqn:E2P.
    - rewrite aff_add_id_l, aff_add_id_r, E2P. reflexivity.
    - assert (H3P : on_curve (aff_add P (AffPt x2 y2))) by (apply aff_add_on_curve; assumption).
      destruct (aff_add P (AffPt x2 y2)) as [| x3 y3] eqn:E3P.
      + (* P + 2P = O => 2P = -P *)
        assert (H2P_neg : AffPt x2 y2 = aff_neg P).
        { apply (aff_add_eq_inf_iff P (AffPt x2 y2)); assumption. }
        rewrite H2P_neg, aff_add_id_r.
        rewrite <- aff_neg_add by exact HP.
        rewrite E2P, H2P_neg, aff_neg_involutive by exact HP. reflexivity.
      + (* Check if 2P + 2P = O (order 4) *)
        destruct (aff_add (AffPt x2 y2) (AffPt x2 y2)) as [| x4 y4] eqn:E4P.
        * (* 2P = -2P => 2P + 2P = O. Then P + 3P = P + (P + 2P). Wait: we need P + 3P = O! *)
          assert (H2P_ord2 : AffPt x2 y2 = aff_neg (AffPt x2 y2)).
          { apply (aff_add_eq_inf_iff (AffPt x2 y2) (AffPt x2 y2)); assumption. }
          (* Since 2P = -2P, P + 3P = P + (P + (-2P)) = P + (P + (-P - P)) ... wait:
             2P = P + P = -(P + P) = (-P) + (-P).
             So P + 2P = P + ((-P) + (-P)) = -P by cancel_l!
             Wait: does E3P give 3P = -P? Let's check directly! *)
          assert (H3P_neg : AffPt x3 y3 = aff_neg P).
          { rewrite <- E3P, H2P_ord2, <- E2P, aff_neg_add by exact HP.
            (* P + ((-P) + (-P)) = -P by cancel_l on (-P) *)
            replace P with (aff_neg (aff_neg P)) at 1 by (apply aff_neg_involutive; exact HP).
            apply aff_add_cancel_l; apply aff_neg_on_curve; exact HP. }
          rewrite H3P_neg, aff_add_inv_r by exact HP. reflexivity.
        * assert (H4P : on_curve (AffPt x4 y4)) by (rewrite <- E4P; apply aff_add_on_curve; exact H2P).
          (* All of P, 2P, 3P, 4P are finite! *)
          (* Check x1 = x2? Impossible since 2P = +-P -> 2P=P => P=O; 2P=-P => 3P=O! *)
          assert (Hx12 : x1 <> x2).
          { intro Hx. subst x2.
            destruct (same_x_y_cases x1 y1 y2 HP H2P) as [Heq | Hopp].
            - subst y2. assert (P = AffInf) by (apply (aff_add_eq_l_iff P P HP HP); exact E2P).
              discriminate.
            - assert (AffPt x1 y2 = aff_neg P).
              { unfold P. cbn [aff_neg]. rewrite Hopp, fneg_involutive by (destruct H2P; lia). reflexivity. }
              rewrite H, aff_add_inv_r in E3P by exact HP. discriminate. }
          (* Check x1 = x3? If x1 = x3:
             y1 = y3 => P + 2P = P => 2P = O (contradicts E2P)
             y1 = -y3 => 3P = -P => 4P = O? Wait: if 3P = -P, then P + 2P = -P => 2P = (-P) + (-P) = -2P => 4P = O (contradicts E4P)! *)
          assert (Hx13 : x1 <> x3).
          { intro Hx. subst x3.
            destruct (same_x_y_cases x1 y1 y3 HP H3P) as [Heq | Hopp].
            - subst y3.
              assert (AffPt x2 y2 = AffInf) by (apply (aff_add_eq_l_iff P (AffPt x2 y2) HP H2P); exact E3P).
              discriminate.
            - assert (H3n : AffPt x1 y3 = aff_neg P).
              { unfold P. cbn [aff_neg]. rewrite Hopp, fneg_involutive by (destruct H3P; lia). reflexivity. }
              assert (H2n : AffPt x2 y2 = aff_neg (AffPt x2 y2)).
              { rewrite <- (aff_add_cancel_l P (AffPt x2 y2) HP H2P) at 1.
                rewrite E3P, H3n, <- aff_neg_add by exact HP. rewrite E2P. reflexivity. }
              assert (Habs : aff_add (AffPt x2 y2) (AffPt x2 y2) = AffInf).
              { rewrite H2n at 2. apply aff_add_inv_r; exact H2P. }
              congruence. }
          (* Unfold P+P = (x2,y2), P+(x2,y2) = (x3,y3), (x2,y2)+(x2,y2) = (x4,y4), P+(x3,y3) *)
          destruct HP as [Hx1 [Hy1 Hc1]].
          destruct H2P as [Hx2 [Hy2 Hc2]].
          destruct H3P as [Hx3 [Hy3 Hc3]].
          destruct H4P as [Hx4 [Hy4 Hc4]].
          assert (Hy1_nz : ~ feq p y1 0).
          { intro H0.
            assert (Hy10 : y1 = 0) by (apply feq_canon; [exact Hy1 | lia | exact H0]).
            subst y1. unfold P in E2P. cbn [aff_add] in E2P. rewrite Z.eqb_refl in E2P.
            unfold fneg in E2P. rewrite Z.mod_0_l in E2P by lia. discriminate. }
          assert (Hy2_nz : ~ feq p y2 0).
          { intro H0.
            assert (Hy20 : y2 = 0) by (apply feq_canon; [exact Hy2 | lia | exact H0]).
            subst y2. cbn [aff_add] in E4P. rewrite Z.eqb_refl in E4P.
            unfold fneg in E4P. rewrite Z.mod_0_l in E4P by lia. discriminate. }
          assert (H2y1_nz : ~ feq p (2 * y1) 0) by (apply feq_mul_nz; [apply feq_2_nz | exact Hy1_nz]).
          assert (H2y2_nz : ~ feq p (2 * y2) 0) by (apply feq_mul_nz; [apply feq_2_nz | exact Hy2_nz]).
          assert (Hdx12 : ~ feq p (x2 - x1) 0) by (apply feq_sub_nz; lia).
          assert (Hdx13 : ~ feq p (x3 - x1) 0) by (apply feq_sub_nz; lia).
          (* Extract feq formulas for x2, y2, x3, y3, x4, y4 keeping L1 opaque! *)
          remember (fdiv p (3 * x1 * x1 - 3) (2 * y1)) as L1 eqn:EL1.
          assert (HL1 : feq p (L1 * (2 * y1)) (3 * x1 * x1 - 3)).
          { rewrite EL1. field. split; [exact Hy1_nz | exact feq_2_nz]. }
          assert (H3_eq_L1 : feq p 3 (3 * x1 * x1 - 2 * y1 * L1)).
          { setoid_replace (3 * x1 * x1 - 2 * y1 * L1) with (3 * x1 * x1 - L1 * (2 * y1)) by ring.
            rewrite HL1. ring. }
          assert (H2_eq : feq p x2 (L1 * L1 - 2 * x1) /\ feq p y2 (L1 * (x1 - x2) - y1)).
          { unfold P in E2P. cbn [aff_add] in E2P. rewrite Z.eqb_refl in E2P.
            destruct (Z.eqb_spec y1 (fneg p y1)) as [Habs | _]; [discriminate |].
            cbv zeta in E2P. injection E2P as Ex2 Ey2.
            split.
            - rewrite <- Ex2. norm_feq.
              setoid_replace (3 * (x1 * x1) - 3) with (3 * x1 * x1 - 3) by ring.
              rewrite <- EL1. ring.
            - rewrite <- Ey2, Ex2. norm_feq.
              setoid_replace (3 * (x1 * x1) - 3) with (3 * x1 * x1 - 3) by ring.
              rewrite <- EL1. ring. }
          assert (H3_eq :
            let lam2 := fdiv p (y2 - y1) (x2 - x1) in
            feq p x3 (lam2 * lam2 - x1 - x2) /\ feq p y3 (lam2 * (x1 - x3) - y1)).
          { unfold P in E3P. cbn [aff_add] in E3P.
            destruct (Z.eqb_spec x1 x2); [lia |].
            cbv zeta in E3P. injection E3P as Ex3 Ey3.
            split; [rewrite <- Ex3 | rewrite <- Ey3, Ex3]; norm_feq; ring. }
          assert (H4_eq :
            let lam4 := fdiv p (3 * x2 * x2 - 3) (2 * y2) in
            feq p x4 (lam4 * lam4 - 2 * x2) /\ feq p y4 (lam4 * (x2 - x4) - y2)).
          { cbn [aff_add] in E4P. rewrite Z.eqb_refl in E4P.
            destruct (Z.eqb_spec y2 (fneg p y2)) as [Habs | _]; [discriminate |].
            cbv zeta in E4P. injection E4P as Ex4 Ey4.
            split.
            - rewrite <- Ex4. norm_feq.
              setoid_replace (3 * (x2 * x2) - 3) with (3 * x2 * x2 - 3) by ring. ring.
            - rewrite <- Ey4, Ex4. norm_feq.
              setoid_replace (3 * (x2 * x2) - 3) with (3 * x2 * x2 - 3) by ring. ring. }
          unfold P. cbn [aff_add].
          destruct (Z.eqb_spec x1 x3); [lia |].
          destruct H2_eq as [Ex2 Ey2].
          destruct H3_eq as [Ex3 Ey3].
          destruct H4_eq as [Ex4 Ey4].
          cbv zeta in Ex3, Ey3, Ex4, Ey4.
          cbv zeta.
          set (X2 := L1 * L1 - 2 * x1).
          set (Y2 := L1 * (x1 - X2) - y1).
          assert (EY2 : feq p y2 Y2) by (unfold Y2; rewrite Ey2, Ex2; reflexivity).
          set (L2 := fdiv p (Y2 - y1) (X2 - x1)).
          set (X3 := L2 * L2 - x1 - X2).
          set (Y3 := L2 * (x1 - X3) - y1).
          assert (EX3 : feq p x3 X3) by (unfold X3, L2; rewrite Ex3, Ex2, EY2; reflexivity).
          assert (EY3 : feq p y3 Y3) by (unfold Y3, L2; rewrite Ey3, EX3, Ex2, EY2; reflexivity).
          assert (HY2_nz : ~ feq p Y2 0) by (rewrite <- EY2; exact Hy2_nz).
          assert (HDX12 : ~ feq p (X2 - x1) 0) by (unfold X2; rewrite <- Ex2; exact Hdx12).
          assert (HDX13 : ~ feq p (X3 - x1) 0) by (rewrite <- EX3; exact Hdx13).
          f_equal.
          -- apply feq_canon; [exact Hx4 | apply Z.mod_pos_bound; lia |].
             norm_feq. rewrite Ex4.
             setoid_replace (3 * x2 * x2 - 3) with (3 * x2 * x2 - (3 * x1 * x1 - 2 * y1 * L1))
               by (rewrite <- H3_eq_L1; ring).
             rewrite Ex2, EY2, EX3, EY3.
             unfold Y3, X3, L2, Y2, X2 in *.
             field. repeat split; try exact feq_2_nz; try exact HY2_nz; try exact HDX12.
             intro Hnum. apply HDX13.
             match goal with |- feq p ?E 0 =>
               destruct (feq_mul_eq0 ((L1 * L1 - 2 * x1 - x1) * (L1 * L1 - 2 * x1 - x1)) E
                 ltac:(rewrite <- Hnum; field; exact HDX12)) as [Hd | Hok];
                 [exfalso; exact (feq_mul_nz _ _ HDX12 HDX12 Hd) | exact Hok]
             end.
          -- apply feq_canon; [exact Hy4 | apply Z.mod_pos_bound; lia |].
             remember (fdiv p (fsub p y3 y1) (fsub p x3 x1)) as lam3 eqn:Elam3.
             assert (HL3 : feq p lam3 (fdiv p (Y3 - y1) (X3 - x1))).
             { rewrite Elam3. norm_feq. apply fdiv_feq_compat; [rewrite EY3 | rewrite EX3]; reflexivity. }
             remember (fdiv p (3 * x2 * x2 - 3) (2 * y2)) as lam4 eqn:Elam4.
             assert (HL4 : feq p lam4 (fdiv p (3 * X2 * X2 - (3 * x1 * x1 - 2 * y1 * L1)) (2 * Y2))).
             { rewrite Elam4. apply fdiv_feq_compat.
               - rewrite Ex2. setoid_replace (3 * (L1 * L1 - 2 * x1) * (L1 * L1 - 2 * x1) - 3)
                   with (3 * X2 * X2 - 3) by (unfold X2; ring).
                 rewrite H3_eq_L1 at 2. ring.
               - rewrite EY2. reflexivity. }
             norm_feq.
             assert (Ey4' : feq p y4 (lam4 * (X2 - (lam4 * lam4 - 2 * X2)) - Y2)).
             { rewrite Ey4, Ex4. rewrite Ex2, EY2. unfold X2. reflexivity. }
             rewrite Ey4', HL4, HL3, EX3.
             unfold Y3, X3, L2, Y2, X2 in *.
             field. repeat split; try exact feq_2_nz; try exact HY2_nz; try exact HDX12.
             intro Hnum. apply HDX13.
             match goal with |- feq p ?E 0 =>
               destruct (feq_mul_eq0 ((L1 * L1 - 2 * x1 - x1) * (L1 * L1 - 2 * x1 - x1)) E
                 ltac:(rewrite <- Hnum; field; exact HDX12)) as [Hd | Hok];
                 [exfalso; exact (feq_mul_nz _ _ HDX12 HDX12 Hd) | exact Hok]
             end.
  Qed.

  (** Helper: (A + A) + B = A + (A + B) for all A, B on the curve. *)
  Lemma aff_add_assoc_dup : forall A B,
    on_curve A -> on_curve B ->
    aff_add (aff_add A A) B = aff_add A (aff_add A B).
  Proof.
    intros A B HA HB.
    destruct A as [| x1 y1]; [reflexivity |].
    destruct B as [| x2 y2]; [rewrite !aff_add_id_r; reflexivity |].
    (* Check if A + A = O *)
    destruct (aff_add (AffPt x1 y1) (AffPt x1 y1)) as [| x2a y2a] eqn:E2A.
    - assert (HA_neg : AffPt x1 y1 = aff_neg (AffPt x1 y1))
        by (apply (aff_add_eq_inf_iff _ _ HA HA); exact E2A).
      rewrite aff_add_id_l. rewrite HA_neg at 1.
      rewrite aff_add_cancel_l by assumption. reflexivity.
    - (* Check if A + B = O *)
      destruct (aff_add (AffPt x1 y1) (AffPt x2 y2)) as [| xab yab] eqn:EAB.
      + assert (HB_neg : AffPt x2 y2 = aff_neg (AffPt x1 y1))
          by (apply (aff_add_eq_inf_iff _ _ HA HB); exact EAB).
        rewrite aff_add_id_r, HB_neg, <- E2A, aff_add_cancel_r by exact HA. reflexivity.
      + (* Check if 2A + B = O *)
        assert (H2A : on_curve (AffPt x2a y2a)) by (rewrite <- E2A; apply aff_add_on_curve; exact HA).
        assert (HAB : on_curve (AffPt xab yab)) by (rewrite <- EAB; apply aff_add_on_curve; assumption).
        destruct (aff_add (AffPt x2a y2a) (AffPt x2 y2)) as [| xl yl] eqn:EL.
        * (* 2A = -B => B = -2A => A + B = A + ((-A) + (-A)) = -A => A + (A + B) = O! *)
          assert (HB_neg2A : AffPt x2 y2 = aff_neg (AffPt x2a y2a))
            by (apply (aff_add_eq_inf_iff _ _ H2A HB); exact EL).
          assert (HAB_negA : AffPt xab yab = aff_neg (AffPt x1 y1)).
          { rewrite <- EAB, HB_neg2A, <- E2A, aff_neg_add by exact HA.
            replace (AffPt x1 y1) with (aff_neg (aff_neg (AffPt x1 y1))) at 1
              by (apply aff_neg_involutive; exact HA).
            apply aff_add_cancel_l; apply aff_neg_on_curve; exact HA. }
          rewrite HAB_negA, aff_add_inv_r by exact HA. reflexivity.
        * (* Check if A + (A + B) = O *)
          destruct (aff_add (AffPt x1 y1) (AffPt xab yab)) as [| xr yr] eqn:ER.
          -- (* A + B = -A => B = (-A) + (-A) = -2A => 2A + B = O (contradicts EL) *)
             assert (HAB_negA : AffPt xab yab = aff_neg (AffPt x1 y1))
               by (apply (aff_add_eq_inf_iff _ _ HA HAB); exact ER).
             assert (HB_neg2A : AffPt x2 y2 = aff_neg (AffPt x2a y2a)).
             { rewrite <- (aff_add_cancel_l (AffPt x1 y1) (AffPt x2 y2) HA HB).
               rewrite EAB, HAB_negA, <- aff_neg_add by exact HA. rewrite E2A. reflexivity. }
             rewrite HB_neg2A, aff_add_inv_r in EL by exact H2A. discriminate.
          -- (* Check if x1 = x2 (i.e. B = A or B = -A) *)
             destruct (Z.eq_dec x1 x2) as [Hx12 | Hx12].
             ++ subst x2.
                destruct (same_x_y_cases x1 y1 y2 HA HB) as [Heq | Hopp].
                ** subst y2. rewrite <- EL, <- ER, <- EAB, <- E2A.
                   apply aff_add_comm; [apply aff_add_on_curve; exact HA | exact HA].
                ** assert (AffPt x1 y2 = aff_neg (AffPt x1 y1)).
                   { cbn [aff_neg]. rewrite Hopp, fneg_involutive by (destruct HB; lia). reflexivity. }
                   rewrite H, aff_add_inv_r in EAB by exact HA. discriminate.
             ++ (* Check if x2a = x2 (i.e. B = 2A or B = -2A) *)
                destruct (Z.eq_dec x2a x2) as [Hx2a2 | Hx2a2].
                ** subst x2.
                   destruct (same_x_y_cases x2a y2a y2 H2A HB) as [Heq | Hopp].
                   --- subst y2. rewrite <- EL, <- ER, <- EAB, <- E2A.
                       apply aff_add_assoc_2P_2P; exact HA.
                   --- assert (AffPt x2a y2 = aff_neg (AffPt x2a y2a)).
                       { cbn [aff_neg]. rewrite Hopp, fneg_involutive by (destruct HB; lia). reflexivity. }
                       rewrite H, aff_add_inv_r in EL by exact H2A. discriminate.
                ** (* Check if x1 = xab (i.e. A + B = A or A + B = -A) *)
                   destruct (Z.eq_dec x1 xab) as [Hx1ab | Hx1ab].
                   --- subst xab.
                       destruct (same_x_y_cases x1 y1 yab HA HAB) as [Heq | Hopp].
                       +++ subst yab.
                           assert (AffPt x2 y2 = AffInf)
                             by (apply (aff_add_eq_l_iff _ _ HA HB); exact EAB).
                           discriminate.
                       +++ assert (AffPt x1 yab = aff_neg (AffPt x1 y1)).
                           { cbn [aff_neg]. rewrite Hopp, fneg_involutive by (destruct HAB; lia). reflexivity. }
                           rewrite H, aff_add_inv_r in ER by exact HA. discriminate.
                   --- (* Generic 2A + B = A + (A + B): all denominators nonzero and lam1 <> lam2! *)
                       assert (He1 := on_curve_feq _ _ HA).
                       assert (He2 := on_curve_feq _ _ HB).
                       assert (HL : on_curve (AffPt xl yl)) by (rewrite <- EL; apply aff_add_on_curve; assumption).
                       assert (HR : on_curve (AffPt xr yr)) by (rewrite <- ER; apply aff_add_on_curve; assumption).
                       destruct HA as [Hx1 [Hy1 _]].
                       destruct HB as [Hx2 [Hy2 _]].
                       destruct H2A as [Hx2a [Hy2a _]].
                       destruct HAB as [Hxab [Hyab _]].
                       destruct HL as [Hxl [Hyl _]].
                       destruct HR as [Hxr [Hyr _]].
                       assert (Hy1_nz : ~ feq p y1 0).
                       { intro H0.
                         assert (y1 = 0) by (apply feq_canon; [exact Hy1 | lia | exact H0]).
                         subst y1. cbn [aff_add] in E2A. rewrite Z.eqb_refl in E2A.
                         unfold fneg in E2A. rewrite Z.mod_0_l in E2A by lia. discriminate. }
                       assert (H2y1_nz : ~ feq p (2 * y1) 0) by (apply feq_mul_nz; [apply feq_2_nz | exact Hy1_nz]).
                       assert (Hdx12 : ~ feq p (x2 - x1) 0) by (apply feq_sub_nz; lia).
                       assert (Hdx2a2 : ~ feq p (x2 - x2a) 0) by (apply feq_sub_nz; lia).
                       assert (Hdx1ab : ~ feq p (xab - x1) 0) by (apply feq_sub_nz; lia).
                       remember (fdiv p (3 * x1 * x1 - 3) (2 * y1)) as lam1 eqn:Elam1.
                       remember (fdiv p (y2 - y1) (x2 - x1)) as lam2 eqn:Elam2.
                       assert (Hlam1 : feq p (lam1 * (2 * y1)) (3 * x1 * x1 - 3))
                         by (rewrite Elam1; field; split; [exact Hy1_nz | exact feq_2_nz]).
                       assert (Hlam2 : feq p (lam2 * (x2 - x1)) (y2 - y1))
                         by (rewrite Elam2; field; exact Hdx12).
                       assert (Ex2a : feq p x2a (lam1 * lam1 - 2 * x1)).
                       { cbn [aff_add] in E2A. rewrite Z.eqb_refl in E2A.
                         destruct (Z.eqb_spec y1 (fneg p y1)); [discriminate |].
                         cbv zeta in E2A. injection E2A as Ex _. rewrite <- Ex. norm_feq.
                         setoid_replace (3 * (x1 * x1) - 3) with (3 * x1 * x1 - 3) by ring.
                         rewrite <- Elam1. ring. }
                       assert (Ey2a : feq p y2a (lam1 * (x1 - x2a) - y1)).
                       { cbn [aff_add] in E2A. rewrite Z.eqb_refl in E2A.
                         destruct (Z.eqb_spec y1 (fneg p y1)); [discriminate |].
                         cbv zeta in E2A. injection E2A as Ex Ey. rewrite <- Ey, Ex. norm_feq.
                         setoid_replace (3 * (x1 * x1) - 3) with (3 * x1 * x1 - 3) by ring.
                         rewrite <- Elam1. ring. }
                       assert (Exab : feq p xab (lam2 * lam2 - x1 - x2)).
                       { cbn [aff_add] in EAB. destruct (Z.eqb_spec x1 x2); [lia |].
                         cbv zeta in EAB. injection EAB as Ex _. rewrite <- Ex. norm_feq.
                         rewrite <- Elam2. ring. }
                       assert (Eyab : feq p yab (lam2 * (x1 - xab) - y1)).
                       { cbn [aff_add] in EAB. destruct (Z.eqb_spec x1 x2); [lia |].
                         cbv zeta in EAB. injection EAB as Ex Ey. rewrite <- Ey, Ex. norm_feq.
                         rewrite <- Elam2. ring. }
                       (* Express 2*y1*lam2 without y2 and b! *)
                       assert (H2y1_lam2 : feq p (2 * y1 * lam2) (x2 * x2 + x2 * x1 + x1 * x1 - 3 - lam2 * lam2 * (x2 - x1))).
                       { assert (Hmul : feq p ((x2 - x1) * (lam2 * (y2 + y1) - (x2 * x2 + x2 * x1 + x1 * x1 - 3))) 0).
                         { setoid_replace ((x2 - x1) * (lam2 * (y2 + y1) - (x2 * x2 + x2 * x1 + x1 * x1 - 3)))
                             with ((lam2 * (x2 - x1)) * (y2 + y1) - (x2 - x1) * (x2 * x2 + x2 * x1 + x1 * x1 - 3)) by ring.
                           rewrite Hlam2.
                           setoid_replace ((y2 - y1) * (y2 + y1)) with (y2 * y2 - y1 * y1) by ring.
                           rewrite He2, He1. ring. }
                         destruct (feq_mul_eq0 _ _ Hmul) as [Habs | Hok]; [contradiction |].
                         assert (H0 : feq p (lam2 * (y2 + y1)) (x2 * x2 + x2 * x1 + x1 * x1 - 3))
                           by (apply feq_move_0; exact Hok).
                         setoid_replace (2 * y1 * lam2) with (lam2 * (y2 + y1) - lam2 * (y2 - y1)) by ring.
                         rewrite H0, <- Hlam2. ring. }
                       (* Prove lam2 - lam1 <> 0 (otherwise x2 = x2a!) *)
                       assert (Hdl_nz : ~ feq p (lam2 - lam1) 0).
                       { intro Hdl.
                         assert (Hl12 : feq p lam2 lam1) by (apply feq_move_0; exact Hdl).
                         assert (Hdiff0 : feq p ((x2 - x1) * (x2 - (lam1 * lam1 - 2 * x1))) 0).
                         { rewrite Hl12 in H2y1_lam2.
                           setoid_replace ((x2 - x1) * (x2 - (lam1 * lam1 - 2 * x1)))
                             with ((x2 * x2 + x2 * x1 + x1 * x1 - 3 - lam1 * lam1 * (x2 - x1)) - (3 * x1 * x1 - 3)) by ring.
                           rewrite <- H2y1_lam2, <- Hlam1. ring. }
                         destruct (feq_mul_eq0 _ _ Hdiff0) as [Habs | Hx2_eq]; [contradiction |].
                         apply Hdx2a2. rewrite Ex2a. exact Hx2_eq. }
                       (* Solve for y1 and y2 in terms of x1, x2, lam1, lam2! *)
                       assert (Hy1_sol : feq p y1
                         (fdiv p ((x2 * x2 + x2 * x1 + x1 * x1 - 3 - lam2 * lam2 * (x2 - x1)) - (3 * x1 * x1 - 3))
                                 (2 * (lam2 - lam1)))).
                       { assert (Hnum : feq p (2 * (lam2 - lam1) * y1)
                           ((x2 * x2 + x2 * x1 + x1 * x1 - 3 - lam2 * lam2 * (x2 - x1)) - (3 * x1 * x1 - 3))).
                         { setoid_replace (2 * (lam2 - lam1) * y1) with (2 * y1 * lam2 - lam1 * (2 * y1)) by ring.
                           rewrite H2y1_lam2, Hlam1. ring. }
                         rewrite <- Hnum. field. split; [exact Hdl_nz | exact feq_2_nz]. }
                       assert (Hy2_sol : feq p y2 (y1 + lam2 * (x2 - x1))) by (rewrite Hlam2; ring).
                       (* Extract xl, yl, xr, yr and close by pure field! *)
                       cbn [aff_add] in EL. destruct (Z.eqb_spec x2a x2); [lia |].
                       cbv zeta in EL. injection EL as Exl Eyl.
                       cbn [aff_add] in ER. destruct (Z.eqb_spec x1 xab); [lia |].
                       cbv zeta in ER. injection ER as Exr Eyr.
                       set (X2a := lam1 * lam1 - 2 * x1).
                       set (Xab := lam2 * lam2 - x1 - x2).
                       set (Y1s := fdiv p ((x2 * x2 + x2 * x1 + x1 * x1 - 3 - lam2 * lam2 * (x2 - x1)) - (3 * x1 * x1 - 3))
                                          (2 * (lam2 - lam1))).
                       set (Y2s := Y1s + lam2 * (x2 - x1)).
                       set (Y2a := lam1 * (x1 - X2a) - Y1s).
                       set (Yab := lam2 * (x1 - Xab) - Y1s).
                       assert (EY2a : feq p y2a Y2a) by (unfold Y2a, X2a; rewrite Ey2a, Ex2a, Hy1_sol; reflexivity).
                       assert (EYab : feq p yab Yab) by (unfold Yab, Xab; rewrite Eyab, Exab, Hy1_sol; reflexivity).
                       assert (EY2 : feq p y2 Y2s) by (unfold Y2s; rewrite Hy2_sol, Hy1_sol; reflexivity).
                       remember (fdiv p (fsub p y2 y2a) (fsub p x2 x2a)) as lamL eqn:ElamL.
                       remember (fdiv p (fsub p yab y1) (fsub p xab x1)) as lamR eqn:ElamR.
                       assert (HLamL : feq p lamL (fdiv p (Y2s - Y2a) (x2 - X2a))).
                       { rewrite ElamL. norm_feq. apply fdiv_feq_compat; [rewrite EY2, EY2a | rewrite Ex2a]; reflexivity. }
                       assert (HLamR : feq p lamR (fdiv p (Yab - Y1s) (Xab - x1))).
                       { rewrite ElamR. norm_feq. apply fdiv_feq_compat; [rewrite EYab, Hy1_sol | rewrite Exab]; reflexivity. }
                       assert (Hxl_feq : feq p xl (lamL * lamL - X2a - x2)).
                       { rewrite <- Exl. norm_feq. rewrite Ex2a. unfold X2a. reflexivity. }
                       assert (Hxr_feq : feq p xr (lamR * lamR - x1 - Xab)).
                       { rewrite <- Exr. norm_feq. rewrite Exab. unfold Xab. reflexivity. }
                       assert (Hyl_feq : feq p yl (lamL * (X2a - (lamL * lamL - X2a - x2)) - Y2a)).
                       { rewrite <- Eyl, Exl. norm_feq. rewrite Hxl_feq, Ex2a, EY2a. unfold X2a. reflexivity. }
                       assert (Hyr_feq : feq p yr (lamR * (x1 - (lamR * lamR - x1 - Xab)) - Y1s)).
                       { rewrite <- Eyr, Exr. norm_feq. rewrite Hxr_feq, Hy1_sol. reflexivity. }
                       assert (HD1 : ~ feq p (x2 - X2a) 0) by (unfold X2a; rewrite <- Ex2a; exact Hdx2a2).
                       assert (HD2 : ~ feq p (Xab - x1) 0) by (unfold Xab; rewrite <- Exab; exact Hdx1ab).
                       f_equal.
                       +++ apply feq_canon; [exact Hxl | exact Hxr |].
                           rewrite Hxl_feq, Hxr_feq, HLamL, HLamR.
                           unfold Y2a, Yab, Y2s, Y1s, X2a, Xab in *.
                           field. repeat split; try exact feq_2_nz; assumption.
                       +++ apply feq_canon; [exact Hyl | exact Hyr |].
                           rewrite Hyl_feq, Hyr_feq, HLamL, HLamR.
                           unfold Y2a, Yab, Y2s, Y1s, X2a, Xab in *.
                           field. repeat split; try exact feq_2_nz; assumption.
  Qed.

  Ltac oc :=
    repeat (assumption || apply aff_add_on_curve || apply aff_neg_on_curve).

  (** Full Weierstrass Affine Associativity *)
  Theorem aff_add_assoc : forall P Q R,
    on_curve P -> on_curve Q -> on_curve R ->
    aff_add (aff_add P Q) R = aff_add P (aff_add Q R).
  Proof.
    intros P Q R HP HQ HR.
    destruct P as [| x1 y1]; [reflexivity |].
    destruct Q as [| x2 y2]; [rewrite aff_add_id_r, aff_add_id_l; reflexivity |].
    destruct R as [| x3 y3]; [rewrite !aff_add_id_r; reflexivity |].
    set (P := AffPt x1 y1). set (Q := AffPt x2 y2). set (R := AffPt x3 y3).
    (* Handle P = R via commutativity! *)
    destruct (Z.eq_dec x1 x3) as [Hx13 | Hx13].
    { subst x3. destruct (same_x_y_cases x1 y1 y3 HP HR) as [Heq | Hopp].
      - subst y3. unfold P, Q, R. rewrite aff_add_comm by oc.
        rewrite (aff_add_comm (AffPt x1 y1) (AffPt x2 y2)) by oc. reflexivity.
      - (* R = -P: (P + Q) + (-P) = Q = P + (Q + (-P)) *)
        assert (HR_neg : R = aff_neg P).
        { unfold P, R. cbn [aff_neg]. rewrite Hopp, fneg_involutive by (destruct HR; lia). reflexivity. }
        rewrite HR_neg, aff_add_comm by oc.
        rewrite aff_add_cancel_l by oc.
        rewrite (aff_add_comm Q (aff_neg P)) by oc.
        replace P with (aff_neg (aff_neg P)) at 1 by (apply aff_neg_involutive; exact HP).
        rewrite aff_add_cancel_l by oc. reflexivity. }
    (* Handle P = +-Q via aff_add_assoc_dup / cancel_l *)
    destruct (Z.eq_dec x1 x2) as [Hx12 | Hx12].
    { subst x2. destruct (same_x_y_cases x1 y1 y2 HP HQ) as [Heq | Hopp].
      - subst y2. apply aff_add_assoc_dup; assumption.
      - assert (HQ_neg : Q = aff_neg P).
        { unfold P, Q. cbn [aff_neg]. rewrite Hopp, fneg_involutive by (destruct HQ; lia). reflexivity. }
        rewrite HQ_neg, aff_add_inv_r, aff_add_id_l by oc.
        replace P with (aff_neg (aff_neg P)) at 1 by (apply aff_neg_involutive; exact HP).
        rewrite aff_add_cancel_l by oc. reflexivity. }
    (* Handle Q = +-R via symmetry + aff_add_assoc_dup / cancel_r *)
    destruct (Z.eq_dec x2 x3) as [Hx23 | Hx23].
    { subst x3. destruct (same_x_y_cases x2 y2 y3 HQ HR) as [Heq | Hopp].
      - subst y3. change R with Q.
        rewrite (aff_add_comm (aff_add P Q) Q) by oc.
        rewrite (aff_add_comm P Q) by oc.
        rewrite <- aff_add_assoc_dup by oc.
        rewrite aff_add_comm by oc. reflexivity.
      - assert (HR_neg : R = aff_neg Q).
        { unfold Q, R. cbn [aff_neg]. rewrite Hopp, fneg_involutive by (destruct HR; lia). reflexivity. }
        rewrite HR_neg, aff_add_inv_r, aff_add_id_r, aff_add_cancel_r by oc. reflexivity. }
    (* Now P, Q, R have pairwise distinct x-coordinates! *)
    assert (HPQ : on_curve (aff_add P Q)) by oc.
    assert (HQR : on_curve (aff_add Q R)) by oc.
    destruct (aff_add P Q) as [| x12 y12] eqn:EPQ.
    { exfalso. unfold P, Q in EPQ. cbn [aff_add] in EPQ. destruct (Z.eqb_spec x1 x2); [lia | discriminate]. }
    destruct (aff_add Q R) as [| x23 y23] eqn:EQR.
    { exfalso. unfold Q, R in EQR. cbn [aff_add] in EQR. destruct (Z.eqb_spec x2 x3); [lia | discriminate]. }
    (* Handle x12 = x3 (P + Q = +-R) *)
    destruct (Z.eq_dec x12 x3) as [Hx123 | Hx123].
    { subst x3. destruct (same_x_y_cases x12 y12 y3 HPQ HR) as [Heq | Hopp].
      - (* P + Q = R => Q = R + (-P): reduce to aff_add_assoc_dup + cancel_l! *)
        subst y3.
        assert (HQ_eq : Q = aff_add (aff_neg P) R).
        { rewrite <- (aff_add_cancel_l P Q HP HQ), EPQ. reflexivity. }
        assert (HQR_eq : AffPt x23 y23 = aff_add (aff_neg P) (aff_add R R)).
        { rewrite <- EQR, HQ_eq.
          rewrite (aff_add_comm (aff_neg P) R) by oc.
          rewrite (aff_add_comm (aff_add R (aff_neg P)) R) by oc.
          rewrite <- aff_add_assoc_dup by oc.
          rewrite aff_add_comm by oc.
          reflexivity. }
        rewrite HQR_eq.
        replace P with (aff_neg (aff_neg P)) at 1 by (apply aff_neg_involutive; exact HP).
        rewrite aff_add_cancel_l by oc.
        reflexivity.
      - (* P + Q = -R => LHS = O; prove RHS = O! *)
        assert (HR_neg : R = aff_neg (AffPt x12 y12)).
        { unfold R. cbn [aff_neg]. rewrite Hopp, fneg_involutive by (destruct HR; lia). reflexivity. }
        rewrite HR_neg, aff_add_inv_r by oc.
        assert (HQ_eq : Q = aff_add (aff_neg P) (aff_neg R)).
        { rewrite <- (aff_add_cancel_l P Q HP HQ), EPQ, HR_neg, aff_neg_involutive by oc.
          reflexivity. }
        assert (HQR_eq : AffPt x23 y23 = aff_neg P).
        { rewrite <- EQR, HQ_eq.
          replace R with (aff_neg (aff_neg R)) at 2 by (apply aff_neg_involutive; exact HR).
          apply aff_add_cancel_r; oc. }
        rewrite HQR_eq, aff_add_inv_r by oc. reflexivity. }
    (* Handle x1 = x23 (Q + R = +-P) symmetrically! *)
    destruct (Z.eq_dec x1 x23) as [Hx123' | Hx123'].
    { subst x23. destruct (same_x_y_cases x1 y1 y23 HP HQR) as [Heq | Hopp].
      - subst y23.
        assert (HQ_eq : Q = aff_add P (aff_neg R)).
        { rewrite <- (aff_add_cancel_r Q R HQ HR), EQR. reflexivity. }
        assert (HPQ_eq : AffPt x12 y12 = aff_add (aff_add P P) (aff_neg R)).
        { rewrite <- EPQ, HQ_eq, <- aff_add_assoc_dup by oc.
          reflexivity. }
        rewrite HPQ_eq.
        replace R with (aff_neg (aff_neg R)) at 2 by (apply aff_neg_involutive; exact HR).
        rewrite aff_add_cancel_r by oc.
        reflexivity.
      - assert (HQR_neg : AffPt x1 y23 = aff_neg P).
        { unfold P. cbn [aff_neg]. rewrite Hopp, fneg_involutive by (destruct HQR; lia). reflexivity. }
        rewrite HQR_neg, aff_add_inv_r by oc.
        assert (HQ_eq : Q = aff_add (aff_neg P) (aff_neg R)).
        { rewrite <- (aff_add_cancel_r Q R HQ HR), EQR, HQR_neg. reflexivity. }
        assert (HPQ_eq : AffPt x12 y12 = aff_neg R).
        { rewrite <- EPQ, HQ_eq.
          replace P with (aff_neg (aff_neg P)) at 1 by (apply aff_neg_involutive; exact HP).
          apply aff_add_cancel_l; oc. }
        rewrite HPQ_eq, aff_add_inv_l by oc. reflexivity. }
    (* Generic case: x1<>x2, x2<>x3, x1<>x3, x12<>x3, x1<>x23! *)
    assert (He1 := on_curve_feq _ _ HP).
    assert (He2 := on_curve_feq _ _ HQ).
    assert (He3 := on_curve_feq _ _ HR).
    destruct HP as [Hx1 [Hy1 _]].
    destruct HQ as [Hx2 [Hy2 _]].
    destruct HR as [Hx3 [Hy3 _]].
    destruct HPQ as [Hx12b [Hy12b _]].
    destruct HQR as [Hx23b [Hy23b _]].
    assert (Hdx12 : ~ feq p (x2 - x1) 0) by (apply feq_sub_nz; lia).
    assert (Hdx23 : ~ feq p (x3 - x2) 0) by (apply feq_sub_nz; lia).
    assert (Hdx13 : ~ feq p (x3 - x1) 0) by (apply feq_sub_nz; lia).
    assert (Hdx12_3 : ~ feq p (x3 - x12) 0) by (apply feq_sub_nz; lia).
    assert (Hdx1_23 : ~ feq p (x23 - x1) 0) by (apply feq_sub_nz; lia).
    remember (fdiv p (y2 - y1) (x2 - x1)) as lam1 eqn:Elam1.
    remember (fdiv p (y3 - y2) (x3 - x2)) as lam2 eqn:Elam2.
    assert (Hlam1 : feq p (lam1 * (x2 - x1)) (y2 - y1)) by (rewrite Elam1; field; exact Hdx12).
    assert (Hlam2 : feq p (lam2 * (x3 - x2)) (y3 - y2)) by (rewrite Elam2; field; exact Hdx23).
    assert (Ex12 : feq p x12 (lam1 * lam1 - x1 - x2)).
    { unfold P, Q in EPQ. cbn [aff_add] in EPQ. destruct (Z.eqb_spec x1 x2); [lia |].
      cbv zeta in EPQ. injection EPQ as Ex _. rewrite <- Ex. norm_feq. rewrite <- Elam1. ring. }
    assert (Ey12 : feq p y12 (lam1 * (x1 - x12) - y1)).
    { unfold P, Q in EPQ. cbn [aff_add] in EPQ. destruct (Z.eqb_spec x1 x2); [lia |].
      cbv zeta in EPQ. injection EPQ as Ex Ey. rewrite <- Ey, Ex. norm_feq. rewrite <- Elam1. ring. }
    assert (Ex23 : feq p x23 (lam2 * lam2 - x2 - x3)).
    { unfold Q, R in EQR. cbn [aff_add] in EQR. destruct (Z.eqb_spec x2 x3); [lia |].
      cbv zeta in EQR. injection EQR as Ex _. rewrite <- Ex. norm_feq. rewrite <- Elam2. ring. }
    assert (Ey23 : feq p y23 (lam2 * (x2 - x23) - y2)).
    { unfold Q, R in EQR. cbn [aff_add] in EQR. destruct (Z.eqb_spec x2 x3); [lia |].
      cbv zeta in EQR. injection EQR as Ex Ey. rewrite <- Ey, Ex. norm_feq. rewrite <- Elam2. ring. }
    assert (H2y1_lam1 : feq p (2 * y1 * lam1) (x2 * x2 + x2 * x1 + x1 * x1 - 3 - lam1 * lam1 * (x2 - x1))).
    { assert (Hmul : feq p ((x2 - x1) * (lam1 * (y2 + y1) - (x2 * x2 + x2 * x1 + x1 * x1 - 3))) 0).
      { setoid_replace ((x2 - x1) * (lam1 * (y2 + y1) - (x2 * x2 + x2 * x1 + x1 * x1 - 3)))
          with ((lam1 * (x2 - x1)) * (y2 + y1) - (x2 - x1) * (x2 * x2 + x2 * x1 + x1 * x1 - 3)) by ring.
        rewrite Hlam1. setoid_replace ((y2 - y1) * (y2 + y1)) with (y2 * y2 - y1 * y1) by ring.
        rewrite He2, He1. ring. }
      destruct (feq_mul_eq0 _ _ Hmul) as [Habs | Hok]; [contradiction |].
      assert (H0 : feq p (lam1 * (y2 + y1)) (x2 * x2 + x2 * x1 + x1 * x1 - 3))
        by (apply feq_move_0; exact Hok).
      setoid_replace (2 * y1 * lam1) with (lam1 * (y2 + y1) - lam1 * (y2 - y1)) by ring.
      rewrite H0, <- Hlam1. ring. }
    assert (H2y2_lam2 : feq p (2 * y2 * lam2) (x3 * x3 + x3 * x2 + x2 * x2 - 3 - lam2 * lam2 * (x3 - x2))).
    { assert (Hmul : feq p ((x3 - x2) * (lam2 * (y3 + y2) - (x3 * x3 + x3 * x2 + x2 * x2 - 3))) 0).
      { setoid_replace ((x3 - x2) * (lam2 * (y3 + y2) - (x3 * x3 + x3 * x2 + x2 * x2 - 3)))
          with ((lam2 * (x3 - x2)) * (y3 + y2) - (x3 - x2) * (x3 * x3 + x3 * x2 + x2 * x2 - 3)) by ring.
        rewrite Hlam2. setoid_replace ((y3 - y2) * (y3 + y2)) with (y3 * y3 - y2 * y2) by ring.
        rewrite He3, He2. ring. }
      destruct (feq_mul_eq0 _ _ Hmul) as [Habs | Hok]; [contradiction |].
      assert (H0 : feq p (lam2 * (y3 + y2)) (x3 * x3 + x3 * x2 + x2 * x2 - 3))
        by (apply feq_move_0; exact Hok).
      setoid_replace (2 * y2 * lam2) with (lam2 * (y3 + y2) - lam2 * (y3 - y2)) by ring.
      rewrite H0, <- Hlam2. ring. }
    assert (Hy2_sol : feq p y2 (y1 + lam1 * (x2 - x1))) by (rewrite Hlam1; ring).
    assert (Hy3_sol : feq p y3 (y2 + lam2 * (x3 - x2))) by (rewrite Hlam2; ring).
    assert (H2y1_dl : feq p (2 * (lam2 - lam1) * y1)
      ((x3 * x3 + x3 * x2 + x2 * x2 - 3 - lam2 * lam2 * (x3 - x2))
       - 2 * lam1 * lam2 * (x2 - x1)
       - (x2 * x2 + x2 * x1 + x1 * x1 - 3 - lam1 * lam1 * (x2 - x1)))).
    { setoid_replace (2 * (lam2 - lam1) * y1)
        with (2 * (y1 + lam1 * (x2 - x1)) * lam2 - 2 * lam1 * lam2 * (x2 - x1) - 2 * y1 * lam1) by ring.
      rewrite <- Hy2_sol, H2y2_lam2, H2y1_lam1. ring. }
    assert (Hdl_nz : ~ feq p (lam2 - lam1) 0).
    { intro Hdl.
      assert (Hl12 : feq p lam2 lam1) by (apply feq_move_0; exact Hdl).
      assert (H0 : feq p ((x3 - x1) * (x3 - (lam1 * lam1 - x1 - x2))) 0).
      { rewrite Hl12 in H2y1_dl.
        setoid_replace ((x3 - x1) * (x3 - (lam1 * lam1 - x1 - x2)))
          with (((x3 * x3 + x3 * x2 + x2 * x2 - 3 - lam1 * lam1 * (x3 - x2))
                 - 2 * lam1 * lam1 * (x2 - x1)
                 - (x2 * x2 + x2 * x1 + x1 * x1 - 3 - lam1 * lam1 * (x2 - x1)))) by ring.
        rewrite <- H2y1_dl. ring. }
      destruct (feq_mul_eq0 _ _ H0) as [Habs | Hx3_eq]; [contradiction |].
      apply Hdx12_3. rewrite Ex12. exact Hx3_eq. }
    assert (Hy1_sol : feq p y1
      (fdiv p ((x3 * x3 + x3 * x2 + x2 * x2 - 3 - lam2 * lam2 * (x3 - x2))
               - 2 * lam1 * lam2 * (x2 - x1)
               - (x2 * x2 + x2 * x1 + x1 * x1 - 3 - lam1 * lam1 * (x2 - x1)))
              (2 * (lam2 - lam1)))).
    { rewrite <- H2y1_dl. field. split; [exact Hdl_nz | exact feq_2_nz]. }
    unfold P, R. cbn [aff_add].
    destruct (Z.eqb_spec x12 x3); [lia |].
    destruct (Z.eqb_spec x1 x23); [lia |].
    cbv zeta.
    set (X12 := lam1 * lam1 - x1 - x2).
    set (X23 := lam2 * lam2 - x2 - x3).
    set (Y1s := fdiv p ((x3 * x3 + x3 * x2 + x2 * x2 - 3 - lam2 * lam2 * (x3 - x2))
                        - 2 * lam1 * lam2 * (x2 - x1)
                        - (x2 * x2 + x2 * x1 + x1 * x1 - 3 - lam1 * lam1 * (x2 - x1)))
                       (2 * (lam2 - lam1))).
    set (Y2s := Y1s + lam1 * (x2 - x1)).
    set (Y3s := Y2s + lam2 * (x3 - x2)).
    set (Y12 := lam1 * (x1 - X12) - Y1s).
    set (Y23 := lam2 * (x2 - X23) - Y2s).
    assert (EY2 : feq p y2 Y2s) by (unfold Y2s; rewrite Hy2_sol, Hy1_sol; reflexivity).
    assert (EY3 : feq p y3 Y3s) by (unfold Y3s; rewrite Hy3_sol, EY2; reflexivity).
    assert (EY12 : feq p y12 Y12) by (unfold Y12, X12; rewrite Ey12, Ex12, Hy1_sol; reflexivity).
    assert (EY23 : feq p y23 Y23) by (unfold Y23, X23; rewrite Ey23, Ex23, EY2; reflexivity).
    remember (fdiv p (fsub p y3 y12) (fsub p x3 x12)) as lamL eqn:ElamL.
    remember (fdiv p (fsub p y23 y1) (fsub p x23 x1)) as lamR eqn:ElamR.
    assert (HLamL : feq p lamL (fdiv p (Y3s - Y12) (x3 - X12))).
    { rewrite ElamL. norm_feq. apply fdiv_feq_compat; [rewrite EY3, EY12 | rewrite Ex12]; reflexivity. }
    assert (HLamR : feq p lamR (fdiv p (Y23 - Y1s) (X23 - x1))).
    { rewrite ElamR. norm_feq. apply fdiv_feq_compat; [rewrite EY23, Hy1_sol | rewrite Ex23]; reflexivity. }
    assert (HD1 : ~ feq p (x3 - X12) 0) by (unfold X12; rewrite <- Ex12; exact Hdx12_3).
    assert (HD2 : ~ feq p (X23 - x1) 0) by (unfold X23; rewrite <- Ex23; exact Hdx1_23).
    f_equal.
    - apply feq_canon; [apply Z.mod_pos_bound; lia | apply Z.mod_pos_bound; lia |].
      norm_feq. rewrite Ex12, Ex23, HLamL, HLamR.
      unfold Y12, Y23, Y3s, Y2s, Y1s, X12, X23 in *.
      field. repeat split; try exact feq_2_nz; assumption.
    - apply feq_canon; [apply Z.mod_pos_bound; lia | apply Z.mod_pos_bound; lia |].
      norm_feq.
      assert (Hxl_eq : feq p (lamL * lamL - x12 - x3) (lamL * lamL - X12 - x3))
        by (rewrite Ex12; unfold X12; reflexivity).
      assert (Hxr_eq : feq p (lamR * lamR - x1 - x23) (lamR * lamR - x1 - X23))
        by (rewrite Ex23; unfold X23; reflexivity).
      rewrite Hxl_eq, Hxr_eq, Ex12, EY12, Hy1_sol, HLamL, HLamR.
      unfold Y12, Y23, Y3s, Y2s, Y1s, X12, X23 in *.
      field. repeat split; try exact feq_2_nz; assumption.
  Qed.

  (** ** 5. Scalar Multiplication and Group Homomorphism *)

  Fixpoint aff_mul_pos (k : positive) (P : aff_pt) : aff_pt :=
    match k with
    | xH => P
    | xO k' =>
        let Q := aff_mul_pos k' P in
        aff_add Q Q
    | xI k' =>
        let Q := aff_mul_pos k' P in
        aff_add (aff_add Q Q) P
    end.

  Definition aff_mul (k : Z) (P : aff_pt) : aff_pt :=
    match k with
    | Z0 => AffInf
    | Zpos pk => aff_mul_pos pk P
    | Zneg pk => aff_neg (aff_mul_pos pk P)
    end.

  Lemma aff_mul_pos_on_curve : forall k P,
    on_curve P -> on_curve (aff_mul_pos k P).
  Proof.
    induction k as [k' IH | k' IH |]; intros P HP; simpl;
      repeat apply aff_add_on_curve; try apply IH; exact HP.
  Qed.

  Lemma aff_mul_on_curve : forall k P,
    on_curve P -> on_curve (aff_mul k P).
  Proof.
    intros [| pk | pk] P HP; simpl.
    - trivial.
    - apply aff_mul_pos_on_curve; exact HP.
    - apply aff_neg_on_curve, aff_mul_pos_on_curve; exact HP.
  Qed.

  Lemma aff_mul_pos_succ : forall k P,
    on_curve P ->
    aff_mul_pos (Pos.succ k) P = aff_add (aff_mul_pos k P) P.
  Proof.
    induction k as [k' IH | k' IH |]; intros P HP; simpl.
    - rewrite IH by exact HP.
      set (Q := aff_mul_pos k' P).
      assert (HQ : on_curve Q) by (apply aff_mul_pos_on_curve; exact HP).
      rewrite aff_add_assoc by oc.
      rewrite <- (aff_add_assoc P Q P) by oc.
      rewrite (aff_add_comm P Q) by oc.
      rewrite (aff_add_assoc Q P P) by oc.
      rewrite <- !aff_add_assoc by oc.
      reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.

  Lemma aff_mul_pos_add : forall a c P,
    on_curve P ->
    aff_mul_pos (a + c)%positive P = aff_add (aff_mul_pos a P) (aff_mul_pos c P).
  Proof.
    intros a c P HP.
    induction a as [| a' IH] using Pos.peano_ind.
    - rewrite Pos.add_1_l, aff_mul_pos_succ by exact HP.
      apply aff_add_comm; [apply aff_mul_pos_on_curve; exact HP | exact HP].
    - rewrite Pos.add_succ_l, !aff_mul_pos_succ, IH by exact HP.
      assert (Ha : on_curve (aff_mul_pos a' P)) by (apply aff_mul_pos_on_curve; exact HP).
      assert (Hc : on_curve (aff_mul_pos c P)) by (apply aff_mul_pos_on_curve; exact HP).
      rewrite aff_add_assoc by assumption.
      rewrite (aff_add_comm (aff_mul_pos c P) P) by assumption.
      rewrite <- aff_add_assoc by assumption.
      reflexivity.
  Qed.

  Lemma aff_mul_0 : forall P, aff_mul 0 P = AffInf.
  Proof. reflexivity. Qed.

  Lemma aff_mul_1 : forall P, aff_mul 1 P = P.
  Proof. reflexivity. Qed.

  Lemma aff_mul_neg : forall k P,
    on_curve P -> aff_mul (- k) P = aff_neg (aff_mul k P).
  Proof.
    intros [| pk | pk] P HP; simpl; [reflexivity | reflexivity |].
    rewrite aff_neg_involutive by (apply aff_mul_pos_on_curve; exact HP). reflexivity.
  Qed.

  Lemma aff_mul_inf : forall k, aff_mul k AffInf = AffInf.
  Proof.
    assert (Hpos : forall pk, aff_mul_pos pk AffInf = AffInf).
    { induction pk as [pk' IH | pk' IH |]; simpl; rewrite ?IH; reflexivity. }
    intros [| pk | pk]; simpl; rewrite ?Hpos; reflexivity.
  Qed.

  Lemma aff_mul_pos_sub_helper : forall a c P,
    on_curve P ->
    aff_mul (Z.pos a - Z.pos c) P = aff_add (aff_mul_pos a P) (aff_neg (aff_mul_pos c P)).
  Proof.
    intros a c P HP.
    destruct (Pos.compare_spec a c) as [Heq | Hlt | Hgt].
    - subst c. rewrite Z.sub_diag. simpl.
      rewrite aff_add_inv_r by (apply aff_mul_pos_on_curve; exact HP). reflexivity.
    - assert (Hsub : Z.pos a - Z.pos c = Z.neg (c - a)%positive) by lia.
      rewrite Hsub. simpl.
      assert (Hc : c = (a + (c - a))%positive) by lia.
      rewrite Hc at 2. rewrite aff_mul_pos_add, aff_neg_add by (repeat (apply aff_mul_pos_on_curve || exact HP)).
      rewrite <- aff_add_assoc, aff_add_inv_r, aff_add_id_l
        by (repeat (apply aff_neg_on_curve || apply aff_mul_pos_on_curve || exact HP)).
      reflexivity.
    - assert (Hsub : Z.pos a - Z.pos c = Z.pos (a - c)%positive) by lia.
      rewrite Hsub. simpl.
      assert (Ha : a = ((a - c) + c)%positive) by lia.
      rewrite Ha at 2. rewrite aff_mul_pos_add by exact HP.
      rewrite aff_add_assoc, aff_add_inv_r, aff_add_id_r
        by (repeat (apply aff_neg_on_curve || apply aff_mul_pos_on_curve || exact HP)).
      reflexivity.
  Qed.

  Theorem aff_mul_add : forall u v P,
    on_curve P ->
    aff_mul (u + v) P = aff_add (aff_mul u P) (aff_mul v P).
  Proof.
    intros [| pu | pu] [| pv | pv] P HP; simpl.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - rewrite aff_add_id_r. reflexivity.
    - apply aff_mul_pos_add; exact HP.
    - replace (Z.pos pu + Z.neg pv) with (Z.pos pu - Z.pos pv) by lia.
      apply aff_mul_pos_sub_helper; exact HP.
    - rewrite aff_add_id_r. reflexivity.
    - replace (Z.neg pu + Z.pos pv) with (Z.pos pv - Z.pos pu) by lia.
      rewrite aff_add_comm by (repeat (apply aff_neg_on_curve || apply aff_mul_pos_on_curve || exact HP)).
      apply aff_mul_pos_sub_helper; exact HP.
    - rewrite aff_mul_pos_add, aff_neg_add by (repeat (apply aff_mul_pos_on_curve || exact HP)).
      reflexivity.
  Qed.

  Theorem aff_mul_sub : forall u v P,
    on_curve P ->
    aff_mul (u - v) P = aff_add (aff_mul u P) (aff_neg (aff_mul v P)).
  Proof.
    intros u v P HP.
    replace (u - v) with (u + (- v)) by lia.
    rewrite aff_mul_add, aff_mul_neg by exact HP. reflexivity.
  Qed.

  Lemma aff_mul_pos_mul : forall a c P,
    on_curve P ->
    aff_mul_pos (a * c)%positive P = aff_mul_pos a (aff_mul_pos c P).
  Proof.
    intros a c P HP.
    induction a as [| a' IH] using Pos.peano_ind.
    - rewrite Pos.mul_1_l. reflexivity.
    - rewrite Pos.mul_succ_l, aff_mul_pos_add by exact HP.
      rewrite aff_mul_pos_succ by (apply aff_mul_pos_on_curve; exact HP).
      rewrite IH. apply aff_add_comm; [apply aff_mul_pos_on_curve | apply aff_mul_pos_on_curve, aff_mul_pos_on_curve]; exact HP.
  Qed.

  Lemma aff_mul_neg_pt : forall k P,
    on_curve P -> aff_mul k (aff_neg P) = aff_neg (aff_mul k P).
  Proof.
    assert (Hpos : forall pk P, on_curve P -> aff_mul_pos pk (aff_neg P) = aff_neg (aff_mul_pos pk P)).
    { induction pk as [pk' IH | pk' IH |]; intros P HP; simpl.
      - rewrite IH, <- !aff_neg_add by (repeat (apply aff_add_on_curve || apply aff_mul_pos_on_curve || exact HP)).
        reflexivity.
      - rewrite IH by exact HP. rewrite <- aff_neg_add by (apply aff_mul_pos_on_curve; exact HP). reflexivity.
      - reflexivity. }
    intros [| pk | pk] P HP; simpl.
    - reflexivity.
    - apply Hpos; exact HP.
    - rewrite Hpos by exact HP. reflexivity.
  Qed.

  Theorem aff_mul_mul : forall u v P,
    on_curve P ->
    aff_mul (u * v) P = aff_mul u (aff_mul v P).
  Proof.
    intros [| pu | pu] [| pv | pv] P HP; simpl; try reflexivity.
    - change (aff_mul_pos pu AffInf) with (aff_mul (Z.pos pu) AffInf). rewrite aff_mul_inf. reflexivity.
    - apply aff_mul_pos_mul; exact HP.
    - rewrite aff_mul_pos_mul by exact HP.
      symmetry. change (aff_mul_pos pu (aff_neg (aff_mul_pos pv P)))
        with (aff_mul (Z.pos pu) (aff_neg (aff_mul_pos pv P))).
      rewrite aff_mul_neg_pt by (apply aff_mul_pos_on_curve; exact HP). reflexivity.
    - change (aff_neg (aff_mul_pos pu AffInf)) with (aff_mul (Z.neg pu) AffInf). rewrite aff_mul_inf. reflexivity.
    - rewrite aff_mul_pos_mul by exact HP. reflexivity.
    - rewrite aff_mul_pos_mul by exact HP.
      change (aff_mul_pos pu (aff_neg (aff_mul_pos pv P)))
        with (aff_mul (Z.pos pu) (aff_neg (aff_mul_pos pv P))).
      rewrite aff_mul_neg_pt by (apply aff_mul_pos_on_curve; exact HP).
      rewrite aff_neg_involutive by (apply aff_mul_on_curve, aff_mul_pos_on_curve; exact HP).
      reflexivity.
  Qed.

  Theorem aff_mul_hom : forall u v d P,
    on_curve P ->
    aff_add (aff_mul u P) (aff_mul v (aff_mul d P)) = aff_mul (u + v * d) P.
  Proof.
    intros u v d P HP.
    rewrite <- aff_mul_mul by exact HP.
    rewrite <- aff_mul_add by exact HP.
    reflexivity.
  Qed.

  Theorem aff_mul_mod_order : forall n k P,
    on_curve P -> n > 0 ->
    aff_mul n P = AffInf ->
    aff_mul k P = aff_mul (k mod n) P.
  Proof.
    intros n k P HP Hn Hord.
    rewrite (Z.div_mod k n ltac:(lia)) at 1.
    rewrite aff_mul_add by exact HP.
    rewrite Z.mul_comm, aff_mul_mul by exact HP.
    rewrite Hord, aff_mul_inf, aff_add_id_l. reflexivity.
  Qed.

End PrimeFieldAlgebra.

Lemma aff_pt_eq_dec : forall P Q : aff_pt, {P = Q} + {P <> Q}.
Proof. decide equality; apply Z.eq_dec. Qed.
