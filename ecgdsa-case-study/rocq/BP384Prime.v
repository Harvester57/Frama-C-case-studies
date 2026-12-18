(** * RFC 5639 brainpoolP384r1 Prime Field, Constructive ECPP + Pocklington Primality Certificates,
 *   Fermat Inverse, No 2-Torsion Certificate, and Modular Square Root
 *
 * Track B (Rocq 9.2, zero axioms, zero Admitted, zero classical logic).
 *
 * Proves constructively:
 *   - Constructive Goldwasser-Kilian ECPP theorem (ecpp_prime) using mixed Jacobian-affine
 *     arithmetic with denominator product accumulation and elementary curve-point counting
 *     over F_r (via EcGroupLaw and NoDup_incl_length; zero axioms, zero Admitted)
 *   - Machine-checked primality of RFC 5639 brainpoolP384r1 base field prime BP384_P
 *     (16 nodes: 4 ECPP + 5 pocklington_1 + 3 pocklington_2 + 4 small leaves)
 *     and group order BP384_N
 *     (12 nodes: 3 ECPP + 6 pocklington_1 + 1 pocklington_2 + 2 small leaves)
 *   - Constructive modular inverse correctness over F_{BP384_P} and F_{BP384_N}
 *   - BP384_P mod 4 = 3, BP384_B3 = 3*BP384_B mod BP384_P, non-singularity of brainpoolP384r1,
 *     and absence of 2-torsion points (H_NO2TOR_384 certificate in F_p[x]/(x^3 + a*x + b))
 *   - Universal square-root correctness mp_mod_sqrt_384_correct via 382-bit FP384_ModSqrt
 *   - Generator G384 on curve brainpoolP384r1
 *)

From Stdlib Require Import ZArith Znumtheory Bool List Lia Setoid Morphisms Ring Field.
From BP256Verified Require Import BP256Prime EcGroupLaw.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Constructive Goldwasser-Kilian ECPP Theorem (Zero Axioms) *)

Record ecpp_jpt : Type := mkEJ {
  ej_x : Z;
  ej_y : Z;
  ej_z : Z;
  ej_acc : Z
}.

Definition ecpp_jdbl (n a : Z) (P : ecpp_jpt) : ecpp_jpt :=
  let X := ej_x P in
  let Y := ej_y P in
  let Z0 := ej_z P in
  let acc := ej_acc P in
  let acc' := (acc * Y) mod n in
  let Y2 := (Y * Y) mod n in
  let S := (4 * X * Y2) mod n in
  let Z2 := (Z0 * Z0) mod n in
  let Z4 := (Z2 * Z2) mod n in
  let M := (3 * X * X + a * Z4) mod n in
  let X3 := (M * M - 2 * S) mod n in
  let Y4 := (Y2 * Y2) mod n in
  let Y3 := (M * (S - X3) - 8 * Y4) mod n in
  let Z3 := (2 * Y * Z0) mod n in
  mkEJ X3 Y3 Z3 acc'.

Definition ecpp_jadd_aff (n qx qy : Z) (P : ecpp_jpt) : ecpp_jpt :=
  let X1 := ej_x P in
  let Y1 := ej_y P in
  let Z1 := ej_z P in
  let acc := ej_acc P in
  let Z1sq := (Z1 * Z1) mod n in
  let U2 := (qx * Z1sq) mod n in
  let S2 := ((qy * Z1sq) mod n * Z1) mod n in
  let H := U2 - X1 in
  let R := S2 - Y1 in
  let acc' := (acc * H) mod n in
  let H2 := (H * H) mod n in
  let H3 := (H2 * H) mod n in
  let U1H2 := (X1 * H2) mod n in
  let X3 := (R * R - H3 - 2 * U1H2) mod n in
  let Y3 := (R * (U1H2 - X3) - Y1 * H3) mod n in
  let Z3 := (Z1 * H) mod n in
  mkEJ X3 Y3 Z3 acc'.

Fixpoint ecpp_jmul_pos (n a qx qy : Z) (k : positive) : ecpp_jpt :=
  match k with
  | xH => mkEJ (qx mod n) (qy mod n) 1 1
  | xO k' => ecpp_jdbl n a (ecpp_jmul_pos n a qx qy k')
  | xI k' => ecpp_jadd_aff n qx qy (ecpp_jdbl n a (ecpp_jmul_pos n a qx qy k'))
  end.

Definition ecpp_check_q (n a q qx qy : Z) : bool :=
  let R := ecpp_jmul_pos n a qx qy (Z.to_pos (q - 1)) in
  let X := ej_x R in
  let Y := ej_y R in
  let Z0 := ej_z R in
  let acc := ej_acc R in
  andb (Z.eqb (Z.gcd acc n) 1)
    (andb (Z.eqb ((X - qx * Z0 * Z0) mod n) 0)
          (Z.eqb ((Y + qy * Z0 * Z0 * Z0) mod n) 0)).

Definition ej_represents (r : Z) (P : ecpp_jpt) (A : aff_pt) : Prop :=
  ~ feq r (ej_z P) 0 /\
  match A with
  | AffInf => False
  | AffPt x y =>
      feq r (ej_x P) (x * ej_z P * ej_z P) /\
      feq r (ej_y P) (y * ej_z P * ej_z P * ej_z P)
  end.

Definition pt_code (r : Z) (P : aff_pt) : nat :=
  match P with
  | AffInf => O
  | AffPt x y => Z.to_nat (2 * x + (if Z.leb y ((r - 1) / 2) then 0 else 1))
  end.

Section EcppSoundness.
  Variable n r a b : Z.
  Hypothesis Hn : n > 1.
  Hypothesis Hr : prime r.
  Hypothesis Hr3 : r > 3.
  Hypothesis Hrn : (r | n).
  Hypothesis Hns : ~ feq r (4 * a * a * a + 27 * b * b) 0.

  Local Instance ecpp_feq_eq : Equivalence (feq r) := feq_equiv r.
  Local Instance ecpp_Zadd_feq : Proper (feq r ==> feq r ==> feq r) Z.add := Zadd_feq_compat r Hr3.
  Local Instance ecpp_Zsub_feq : Proper (feq r ==> feq r ==> feq r) Z.sub := Zsub_feq_compat r.
  Local Instance ecpp_Zmul_feq : Proper (feq r ==> feq r ==> feq r) Z.mul := Zmul_feq_compat r Hr3.
  Local Instance ecpp_Zopp_feq : Proper (feq r ==> feq r) Z.opp := Zopp_feq_compat r Hr3.
  Local Instance ecpp_finv_feq : Proper (feq r ==> feq r) (finv r) := finv_feq_compat r Hr3.
  Local Instance ecpp_fdiv_feq : Proper (feq r ==> feq r ==> feq r) (fdiv r) := fdiv_feq_compat r Hr3.

  Add Field Ecpp_Fp_field : (feq_field_theory r Hr Hr3)
    (morphism (feq_ring_morph r), constants [Zcst]).

  Lemma feq_mod_n_r : forall u, feq r (u mod n) u.
  Proof.
    intro u. constructor.
    destruct Hrn as [k Hk].
    pose proof (Z.div_mod u n ltac:(lia)) as Hdm.
    assert (Hu : u = u mod n + (k * (u / n)) * r).
    { rewrite Hdm at 1. rewrite Hk at 1. rewrite Z.add_comm. f_equal.
      rewrite <- Z.mul_assoc, (Z.mul_comm r (u / n)), Z.mul_assoc. reflexivity. }
    rewrite Hu at 2.
    rewrite Z.mod_add by lia.
    reflexivity.
  Qed.

  Lemma mod_n_0_feq_r : forall u, u mod n = 0 -> feq r u 0.
  Proof.
    intros u Hu.
    assert (H1 := feq_mod_n_r u).
    rewrite Hu in H1. symmetry. exact H1.
  Qed.

  Lemma gcd_1_mod_r_nz : forall u, Z.gcd u n = 1 -> ~ feq r u 0.
  Proof.
    intros u Hg [Hu0].
    rewrite Z.mod_0_l in Hu0 by lia.
    assert (Hru : (r | u)) by (apply Z.mod_divide; lia || exact Hu0).
    assert (Hrg : (r | Z.gcd u n)) by (apply Z.gcd_greatest; assumption).
    rewrite Hg in Hrg. apply Z.divide_pos_le in Hrg; lia.
  Qed.

  Lemma acc_mul_nz : forall acc d,
    ~ feq r ((acc * d) mod n) 0 -> ~ feq r acc 0 /\ ~ feq r d 0.
  Proof.
    intros acc d Hnz.
    rewrite feq_mod_n_r in Hnz.
    split; intro H0; apply Hnz; rewrite H0; ring.
  Qed.

  Lemma r_odd : r mod 2 = 1.
  Proof.
    pose proof (Z.mod_pos_bound r 2 ltac:(lia)) as Hb.
    destruct (Z.eq_dec (r mod 2) 0) as [Hev | Hodd]; [| lia].
    exfalso.
    assert (H2r : (2 | r)) by (apply Z.mod_divide; lia || exact Hev).
    apply prime_alt in Hr. destruct Hr as [_ Hnd].
    exact (Hnd 2 ltac:(lia) H2r).
  Qed.

  Lemma ecpp_jdbl_sound : forall P x y,
    on_curve r a b (AffPt x y) ->
    ej_represents r P (AffPt x y) ->
    ~ feq r (ej_acc (ecpp_jdbl n a P)) 0 ->
    ~ feq r (ej_acc P) 0 /\
    ej_represents r (ecpp_jdbl n a P) (aff_add r a (AffPt x y) (AffPt x y)).
  Proof.
    intros P x y Hcur [Hz [Hx Hy]] Hacc.
    unfold ecpp_jdbl in Hacc |- *. simpl ej_acc in Hacc.
    destruct (acc_mul_nz (ej_acc P) (ej_y P) Hacc) as [HaccP HYnz].
    split; [exact HaccP |].
    assert (Hynz : ~ feq r y 0).
    { intro Hy0. apply HYnz. rewrite Hy, Hy0. ring. }
    assert (Hy_ne_neg : y <> fneg r y).
    { intro Heq. apply Hynz.
      assert (H2y : feq r (2 * y) 0).
      { setoid_replace (2 * y) with (y + y) by ring.
        rewrite Heq at 2. rewrite (feq_fneg r Hr3). ring. }
      destruct (feq_mul_eq0 r Hr Hr3 2 y H2y) as [H2 | H0]; [exfalso; exact (feq_2_nz r Hr3 H2) | exact H0]. }
    unfold aff_add. rewrite Z.eqb_refl.
    destruct (Z.eqb_spec y (fneg r y)) as [Habs | _]; [exfalso; exact (Hy_ne_neg Habs) |].
    unfold ej_represents. cbv zeta. cbn [ej_x ej_y ej_z].
    assert (H2nz : ~ feq r 2 0) by (apply feq_2_nz; exact Hr3).
    assert (H2ynz : ~ feq r (2 * y) 0) by (apply (feq_mul_nz r Hr Hr3); assumption).
    assert (HZ3nz : ~ feq r ((2 * ej_y P * ej_z P) mod n) 0).
    { rewrite feq_mod_n_r.
      apply (feq_mul_nz r Hr Hr3); [apply (feq_mul_nz r Hr Hr3); assumption | exact Hz]. }
    split; [exact HZ3nz |].
    set (lam := fdiv r (fadd r (fmul3 r (fsqr r x)) a) (fmul2 r y)).
    assert (Hlam : feq r lam (fdiv r (3 * x * x + a) (2 * y))).
    { unfold lam. apply ecpp_fdiv_feq.
      - rewrite (feq_fadd r Hr3), (feq_fmul3 r Hr Hr3), (feq_fsqr r Hr3). ring.
      - rewrite (feq_fmul2 r Hr Hr3). ring. }
    split.
    - cbv zeta.
      set (Y2 := (ej_y P * ej_y P) mod n).
      set (S := (4 * ej_x P * Y2) mod n).
      set (Z2 := (ej_z P * ej_z P) mod n).
      set (Z4 := (Z2 * Z2) mod n).
      set (M := (3 * ej_x P * ej_x P + a * Z4) mod n).
      set (X3 := (M * M - 2 * S) mod n).
      set (Z3 := (2 * ej_y P * ej_z P) mod n).
      assert (HY2 : feq r Y2 (ej_y P * ej_y P)) by apply feq_mod_n_r.
      assert (HS  : feq r S (4 * ej_x P * Y2)) by apply feq_mod_n_r.
      assert (HZ2 : feq r Z2 (ej_z P * ej_z P)) by apply feq_mod_n_r.
      assert (HZ4 : feq r Z4 (Z2 * Z2)) by apply feq_mod_n_r.
      assert (HM  : feq r M (3 * ej_x P * ej_x P + a * Z4)) by apply feq_mod_n_r.
      assert (HX3 : feq r X3 (M * M - 2 * S)) by apply feq_mod_n_r.
      assert (HZ3 : feq r Z3 (2 * ej_y P * ej_z P)) by apply feq_mod_n_r.
      fold lam.
      rewrite (feq_fsub r Hr3), (feq_fsqr r Hr3), (feq_fmul2 r Hr Hr3).
      rewrite HX3, HZ3, HM, HS, HY2, HZ4, HZ2, Hx, Hy, Hlam.
      field. split; assumption.
    - cbv zeta.
      set (Y2 := (ej_y P * ej_y P) mod n).
      set (S := (4 * ej_x P * Y2) mod n).
      set (Z2 := (ej_z P * ej_z P) mod n).
      set (Z4 := (Z2 * Z2) mod n).
      set (M := (3 * ej_x P * ej_x P + a * Z4) mod n).
      set (X3 := (M * M - 2 * S) mod n).
      set (Y4 := (Y2 * Y2) mod n).
      set (Y3 := (M * (S - X3) - 8 * Y4) mod n).
      set (Z3 := (2 * ej_y P * ej_z P) mod n).
      assert (HY2 : feq r Y2 (ej_y P * ej_y P)) by apply feq_mod_n_r.
      assert (HS  : feq r S (4 * ej_x P * Y2)) by apply feq_mod_n_r.
      assert (HZ2 : feq r Z2 (ej_z P * ej_z P)) by apply feq_mod_n_r.
      assert (HZ4 : feq r Z4 (Z2 * Z2)) by apply feq_mod_n_r.
      assert (HM  : feq r M (3 * ej_x P * ej_x P + a * Z4)) by apply feq_mod_n_r.
      assert (HX3 : feq r X3 (M * M - 2 * S)) by apply feq_mod_n_r.
      assert (HY4 : feq r Y4 (Y2 * Y2)) by apply feq_mod_n_r.
      assert (HY3 : feq r Y3 (M * (S - X3) - 8 * Y4)) by apply feq_mod_n_r.
      assert (HZ3 : feq r Z3 (2 * ej_y P * ej_z P)) by apply feq_mod_n_r.
      fold lam.
      rewrite (feq_fsub r Hr3), (feq_fmul r Hr3), (feq_fsub r Hr3),
              (feq_fsub r Hr3), (feq_fsqr r Hr3), (feq_fmul2 r Hr Hr3).
      rewrite HY3, HX3, HZ3, HM, HS, HY4, HY2, HZ4, HZ2, Hx, Hy, Hlam.
      field. split; assumption.
  Qed.

  Lemma ecpp_jadd_aff_sound : forall P x1 y1 qx qy,
    on_curve r a b (AffPt x1 y1) ->
    on_curve r a b (AffPt (qx mod r) (qy mod r)) ->
    ej_represents r P (AffPt x1 y1) ->
    ~ feq r (ej_acc (ecpp_jadd_aff n qx qy P)) 0 ->
    ~ feq r (ej_acc P) 0 /\
    ej_represents r (ecpp_jadd_aff n qx qy P) (aff_add r a (AffPt x1 y1) (AffPt (qx mod r) (qy mod r))).
  Proof.
    intros P x1 y1 qx qy Hcur1 Hcur2 [Hz1 [Hx1 Hy1]] Hacc.
    set (x2 := qx mod r). set (y2 := qy mod r).
    assert (Hqx : feq r qx x2) by (symmetry; apply feq_mod_l; exact Hr3).
    assert (Hqy : feq r qy y2) by (symmetry; apply feq_mod_l; exact Hr3).
    unfold ecpp_jadd_aff in Hacc |- *. simpl ej_acc in Hacc.
    destruct (acc_mul_nz (ej_acc P) _ Hacc) as [HaccP HHnz].
    split; [exact HaccP |].
    assert (Hdx_nz : ~ feq r (x2 - x1) 0).
    { intro H0. apply HHnz.
      set (Z1sq := (ej_z P * ej_z P) mod n).
      set (U2 := (qx * Z1sq) mod n).
      assert (HZ1sq : feq r Z1sq (ej_z P * ej_z P)) by apply feq_mod_n_r.
      assert (HU2 : feq r U2 (qx * Z1sq)) by apply feq_mod_n_r.
      rewrite HU2, HZ1sq, Hqx, Hx1.
      setoid_replace (x2 * (ej_z P * ej_z P) - x1 * ej_z P * ej_z P)
        with ((x2 - x1) * ej_z P * ej_z P) by ring.
      rewrite H0. ring. }
    assert (Hx_ne : x1 <> x2).
    { intro Heq. apply Hdx_nz. rewrite Heq. ring. }
    unfold aff_add.
    destruct (Z.eqb_spec x1 x2) as [Habs | _]; [exfalso; exact (Hx_ne Habs) |].
    unfold ej_represents. cbv zeta. cbn [ej_x ej_y ej_z].
    assert (HZ3nz : ~ feq r ((ej_z P * ((qx * ((ej_z P * ej_z P) mod n)) mod n - ej_x P)) mod n) 0).
    { rewrite feq_mod_n_r. apply (feq_mul_nz r Hr Hr3); [exact Hz1 | exact HHnz]. }
    split; [exact HZ3nz |].
    set (lam := fdiv r (fsub r y2 y1) (fsub r x2 x1)).
    assert (Hlam : feq r lam (fdiv r (y2 - y1) (x2 - x1))).
    { unfold lam. apply ecpp_fdiv_feq; apply feq_fsub; exact Hr3. }
    split.
    - cbv zeta.
      set (Z1sq := (ej_z P * ej_z P) mod n).
      set (U2 := (qx * Z1sq) mod n).
      set (S2 := ((qy * Z1sq) mod n * ej_z P) mod n).
      set (H := U2 - ej_x P).
      set (R := S2 - ej_y P).
      set (H2 := (H * H) mod n).
      set (H3 := (H2 * H) mod n).
      set (U1H2 := (ej_x P * H2) mod n).
      set (X3 := (R * R - H3 - 2 * U1H2) mod n).
      set (Z3 := (ej_z P * H) mod n).
      assert (HZ1sq : feq r Z1sq (ej_z P * ej_z P)) by apply feq_mod_n_r.
      assert (HU2 : feq r U2 (qx * Z1sq)) by apply feq_mod_n_r.
      assert (HS2 : feq r S2 (qy * Z1sq * ej_z P))
        by (unfold S2; rewrite feq_mod_n_r, (feq_mod_n_r (qy * Z1sq)); reflexivity).
      assert (HH : feq r H (U2 - ej_x P)) by reflexivity.
      assert (HR : feq r R (S2 - ej_y P)) by reflexivity.
      assert (HH2 : feq r H2 (H * H)) by apply feq_mod_n_r.
      assert (HH3 : feq r H3 (H2 * H)) by apply feq_mod_n_r.
      assert (HU1H2 : feq r U1H2 (ej_x P * H2)) by apply feq_mod_n_r.
      assert (HX3 : feq r X3 (R * R - H3 - 2 * U1H2)) by apply feq_mod_n_r.
      assert (HZ3 : feq r Z3 (ej_z P * H)) by apply feq_mod_n_r.
      fold lam.
      rewrite !(feq_fsub r Hr3), (feq_fsqr r Hr3).
      rewrite HX3, HZ3, HR, HH3, HU1H2, HH2, HH, HU2, HS2, HZ1sq, Hx1, Hy1, Hqx, Hqy, Hlam.
      field. exact Hdx_nz.
    - cbv zeta.
      set (Z1sq := (ej_z P * ej_z P) mod n).
      set (U2 := (qx * Z1sq) mod n).
      set (S2 := ((qy * Z1sq) mod n * ej_z P) mod n).
      set (H := U2 - ej_x P).
      set (R := S2 - ej_y P).
      set (H2 := (H * H) mod n).
      set (H3 := (H2 * H) mod n).
      set (U1H2 := (ej_x P * H2) mod n).
      set (X3 := (R * R - H3 - 2 * U1H2) mod n).
      set (Y3 := (R * (U1H2 - X3) - ej_y P * H3) mod n).
      set (Z3 := (ej_z P * H) mod n).
      assert (HZ1sq : feq r Z1sq (ej_z P * ej_z P)) by apply feq_mod_n_r.
      assert (HU2 : feq r U2 (qx * Z1sq)) by apply feq_mod_n_r.
      assert (HS2 : feq r S2 (qy * Z1sq * ej_z P))
        by (unfold S2; rewrite feq_mod_n_r, (feq_mod_n_r (qy * Z1sq)); reflexivity).
      assert (HH : feq r H (U2 - ej_x P)) by reflexivity.
      assert (HR : feq r R (S2 - ej_y P)) by reflexivity.
      assert (HH2 : feq r H2 (H * H)) by apply feq_mod_n_r.
      assert (HH3 : feq r H3 (H2 * H)) by apply feq_mod_n_r.
      assert (HU1H2 : feq r U1H2 (ej_x P * H2)) by apply feq_mod_n_r.
      assert (HX3 : feq r X3 (R * R - H3 - 2 * U1H2)) by apply feq_mod_n_r.
      assert (HY3 : feq r Y3 (R * (U1H2 - X3) - ej_y P * H3)) by apply feq_mod_n_r.
      assert (HZ3 : feq r Z3 (ej_z P * H)) by apply feq_mod_n_r.
      fold lam.
      rewrite (feq_fsub r Hr3), (feq_fmul r Hr3), (feq_fsub r Hr3),
              (feq_fsub r Hr3), (feq_fsub r Hr3), (feq_fsqr r Hr3).
      rewrite HY3, HX3, HZ3, HR, HH3, HU1H2, HH2, HH, HU2, HS2, HZ1sq, Hx1, Hy1, Hqx, Hqy, Hlam.
      field. exact Hdx_nz.
  Qed.

  Lemma ecpp_jmul_pos_sound : forall qx qy k,
    on_curve r a b (AffPt (qx mod r) (qy mod r)) ->
    ~ feq r (ej_acc (ecpp_jmul_pos n a qx qy k)) 0 ->
    ej_represents r (ecpp_jmul_pos n a qx qy k) (aff_mul_pos r a k (AffPt (qx mod r) (qy mod r))).
  Proof.
    intros qx qy k HQ.
    induction k as [k' IH | k' IH |]; intro Hacc.
    - simpl ecpp_jmul_pos in Hacc |- *.
      simpl aff_mul_pos.
      set (T := ecpp_jmul_pos n a qx qy k') in *.
      set (Q := AffPt (qx mod r) (qy mod r)) in *.
      set (Tk := aff_mul_pos r a k' Q) in *.
      set (T2 := aff_add r a Tk Tk) in *.
      assert (Hacc_dbl : ~ feq r (ej_acc (ecpp_jdbl n a T)) 0).
      { unfold ecpp_jadd_aff in Hacc. simpl ej_acc in Hacc.
        exact (proj1 (acc_mul_nz _ _ Hacc)). }
      assert (Hacc_T : ~ feq r (ej_acc T) 0).
      { unfold ecpp_jdbl in Hacc_dbl. simpl ej_acc in Hacc_dbl.
        exact (proj1 (acc_mul_nz _ _ Hacc_dbl)). }
      specialize (IH Hacc_T).
      assert (HTk_cur : on_curve r a b Tk) by (apply (aff_mul_pos_on_curve r Hr Hr3 a b); exact HQ).
      destruct Tk as [| x1 y1]; [destruct IH as [_ Hfalse]; contradiction |].
      destruct (ecpp_jdbl_sound T x1 y1 HTk_cur IH Hacc_dbl) as [_ Hdbl_rep].
      assert (HT2_cur : on_curve r a b T2)
        by (apply (aff_add_on_curve r Hr Hr3 a b); exact HTk_cur).
      fold T2 in Hdbl_rep.
      destruct T2 as [| x2 y2]; [destruct Hdbl_rep as [_ Hfalse]; contradiction |].
      exact (proj2 (ecpp_jadd_aff_sound (ecpp_jdbl n a T) x2 y2 qx qy HT2_cur HQ Hdbl_rep Hacc)).
    - simpl ecpp_jmul_pos in Hacc |- *.
      simpl aff_mul_pos.
      set (T := ecpp_jmul_pos n a qx qy k') in *.
      set (Q := AffPt (qx mod r) (qy mod r)) in *.
      set (Tk := aff_mul_pos r a k' Q) in *.
      assert (Hacc_T : ~ feq r (ej_acc T) 0).
      { unfold ecpp_jdbl in Hacc. simpl ej_acc in Hacc.
        exact (proj1 (acc_mul_nz _ _ Hacc)). }
      specialize (IH Hacc_T).
      assert (HTk_cur : on_curve r a b Tk) by (apply (aff_mul_pos_on_curve r Hr Hr3 a b); exact HQ).
      destruct Tk as [| x1 y1]; [destruct IH as [_ Hfalse]; contradiction |].
      exact (proj2 (ecpp_jdbl_sound T x1 y1 HTk_cur IH Hacc)).
    - simpl ecpp_jmul_pos. simpl aff_mul_pos.
      unfold ej_represents. cbv zeta. cbn [ej_x ej_y ej_z].
      split.
      + intros [H1]. rewrite Z.mod_small, Z.mod_0_l in H1 by lia. lia.
      + split; rewrite feq_mod_n_r, (feq_mod_l r Hr3); ring.
  Qed.

  Lemma ec_prime_order_nonzero : forall q Q k,
    prime q -> q > 2 ->
    on_curve r a b Q ->
    Q <> AffInf ->
    aff_mul r a q Q = AffInf ->
    0 < k < q ->
    aff_mul r a k Q <> AffInf.
  Proof.
    intros q Q k Hq Hq2 HQ HQnz Hord Hk Hkinf.
    assert (Hinv : (k * finv q k) mod q = 1) by (apply finv_spec; [exact Hq | exact Hq2 | exact Hk]).
    assert (H1 : aff_mul r a 1 Q = AffInf).
    { rewrite <- Hinv.
      rewrite <- (aff_mul_mod_order r Hr Hr3 a b Hns q (k * finv q k) Q HQ ltac:(lia) Hord).
      rewrite Z.mul_comm, (aff_mul_mul r Hr Hr3 a b Hns (finv q k) k Q HQ).
      rewrite Hkinf, aff_mul_inf. reflexivity. }
    rewrite aff_mul_1 in H1. exact (HQnz H1).
  Qed.

  Lemma ec_prime_order_distinct : forall q Q i j,
    prime q -> q > 2 ->
    on_curve r a b Q ->
    Q <> AffInf ->
    aff_mul r a q Q = AffInf ->
    0 < i < q -> 0 < j < q ->
    aff_mul r a i Q = aff_mul r a j Q -> i = j.
  Proof.
    intros q Q i j Hq Hq2 HQ HQnz Hord Hi Hj Heq.
    destruct (Z.compare_spec i j) as [He | Hlt | Hgt]; [exact He | | ].
    - exfalso.
      apply (ec_prime_order_nonzero q Q (j - i) Hq Hq2 HQ HQnz Hord ltac:(lia)).
      rewrite (aff_mul_sub r Hr Hr3 a b Hns j i Q HQ).
      rewrite <- Heq.
      apply (aff_add_inv_r r Hr Hr3 a b); apply (aff_mul_on_curve r Hr Hr3 a b); exact HQ.
    - exfalso.
      apply (ec_prime_order_nonzero q Q (i - j) Hq Hq2 HQ HQnz Hord ltac:(lia)).
      rewrite (aff_mul_sub r Hr Hr3 a b Hns i j Q HQ).
      rewrite Heq.
      apply (aff_add_inv_r r Hr Hr3 a b); apply (aff_mul_on_curve r Hr Hr3 a b); exact HQ.
  Qed.

  Lemma pt_code_lt : forall x y,
    on_curve r a b (AffPt x y) ->
    (pt_code r (AffPt x y) < Z.to_nat (2 * r))%nat.
  Proof.
    intros x y [Hx [Hy _]].
    unfold pt_code.
    destruct (Z.leb y ((r - 1) / 2)); lia.
  Qed.

  Lemma pt_code_inj : forall x1 y1 x2 y2,
    on_curve r a b (AffPt x1 y1) ->
    on_curve r a b (AffPt x2 y2) ->
    pt_code r (AffPt x1 y1) = pt_code r (AffPt x2 y2) ->
    AffPt x1 y1 = AffPt x2 y2.
  Proof.
    intros x1 y1 x2 y2 H1 H2 Hcode.
    assert (Hx1 : 0 <= x1 < r) by (destruct H1; assumption).
    assert (Hy1 : 0 <= y1 < r) by (destruct H1 as [_ [? _]]; assumption).
    assert (Hx2 : 0 <= x2 < r) by (destruct H2; assumption).
    assert (Hy2 : 0 <= y2 < r) by (destruct H2 as [_ [? _]]; assumption).
    unfold pt_code in Hcode.
    set (b1 := if Z.leb y1 ((r - 1) / 2) then 0 else 1) in *.
    set (b2 := if Z.leb y2 ((r - 1) / 2) then 0 else 1) in *.
    assert (Hb1 : b1 = 0 \/ b1 = 1) by (unfold b1; destruct (Z.leb y1 ((r - 1) / 2)); auto).
    assert (Hb2 : b2 = 0 \/ b2 = 1) by (unfold b2; destruct (Z.leb y2 ((r - 1) / 2)); auto).
    assert (Heqz : 2 * x1 + b1 = 2 * x2 + b2) by lia.
    assert (Hx : x1 = x2) by lia.
    assert (Hb : b1 = b2) by lia.
    subst x2.
    destruct (same_x_y_cases r Hr Hr3 a b x1 y1 y2 H1 H2) as [Hyeq | Hyopp].
    - subst y2. reflexivity.
    - destruct (Z.eq_dec y2 0) as [Hy20 | Hy2nz].
      + subst y2. unfold fneg in Hyopp. rewrite Z.mod_0_l in Hyopp by lia.
        simpl in Hyopp. subst y1. reflexivity.
      + assert (Hfneg : fneg r y2 = r - y2).
        { unfold fneg. rewrite Z.mod_small by lia.
          destruct (Z.eqb_spec y2 0); [lia | reflexivity]. }
        rewrite Hfneg in Hyopp.
        pose proof r_odd as Hrodd.
        pose proof (Z.div_mod (r - 1) 2 ltac:(lia)) as Hdm.
        assert (Hrm1_even : (r - 1) mod 2 = 0).
        { rewrite Zminus_mod, Hrodd. vm_compute. reflexivity. }
        assert (Hr_eq : r = 2 * ((r - 1) / 2) + 1) by lia.
        unfold b1, b2 in Hb.
        destruct (Z.leb_spec y1 ((r - 1) / 2)); destruct (Z.leb_spec y2 ((r - 1) / 2)); lia.
  Qed.

  Lemma nodup_map_inj : forall (A B : Type) (f : A -> B) (l : list A),
    NoDup l ->
    (forall u v, In u l -> In v l -> f u = f v -> u = v) ->
    NoDup (map f l).
  Proof.
    intros A B f l Hnd.
    induction l as [| h tl IH]; intro Hinj; [constructor |].
    inversion Hnd as [| ? ? Hnin Hndtl]; subst.
    simpl map. constructor.
    - intro Hin. apply in_map_iff in Hin. destruct Hin as [v [Heq Hv]].
      assert (Hvh : v = h) by (apply Hinj; [right; exact Hv | left; reflexivity | exact Heq]).
      subst v. exact (Hnin Hv).
    - apply IH; [exact Hndtl |].
      intros u v Hu Hv. apply Hinj; right; assumption.
  Qed.

  Lemma ec_prime_order_le_2r : forall q Q,
    prime q -> q > 2 ->
    on_curve r a b Q ->
    Q <> AffInf ->
    aff_mul r a q Q = AffInf ->
    q - 1 <= 2 * r.
  Proof.
    intros q Q Hq Hq2 HQ HQnz Hord.
    set (f := fun k : nat => pt_code r (aff_mul r a (Z.of_nat k) Q)).
    set (src := seq 1 (Z.to_nat (q - 1))).
    set (dst := seq 0 (Z.to_nat (2 * r))).
    assert (Hnd : NoDup (map f src)).
    { apply nodup_map_inj; [apply seq_NoDup |].
      intros u v Hu Hv Heq.
      unfold src in Hu, Hv. rewrite in_seq in Hu, Hv.
      assert (Hu_rng : 0 < Z.of_nat u < q) by lia.
      assert (Hv_rng : 0 < Z.of_nat v < q) by lia.
      assert (Hmu_cur : on_curve r a b (aff_mul r a (Z.of_nat u) Q))
        by (apply (aff_mul_on_curve r Hr Hr3 a b); exact HQ).
      assert (Hmv_cur : on_curve r a b (aff_mul r a (Z.of_nat v) Q))
        by (apply (aff_mul_on_curve r Hr Hr3 a b); exact HQ).
      assert (Hmu_nz : aff_mul r a (Z.of_nat u) Q <> AffInf)
        by (apply (ec_prime_order_nonzero q Q _ Hq Hq2 HQ HQnz Hord Hu_rng)).
      assert (Hmv_nz : aff_mul r a (Z.of_nat v) Q <> AffInf)
        by (apply (ec_prime_order_nonzero q Q _ Hq Hq2 HQ HQnz Hord Hv_rng)).
      unfold f in Heq.
      destruct (aff_mul r a (Z.of_nat u) Q) as [| xu yu] eqn:Eu; [contradiction |].
      destruct (aff_mul r a (Z.of_nat v) Q) as [| xv yv] eqn:Ev; [contradiction |].
      assert (Hpt_eq : AffPt xu yu = AffPt xv yv) by (apply pt_code_inj; assumption).
      rewrite <- Eu, <- Ev in Hpt_eq.
      assert (Hz_eq : Z.of_nat u = Z.of_nat v)
        by (apply (ec_prime_order_distinct q Q _ _ Hq Hq2 HQ HQnz Hord Hu_rng Hv_rng Hpt_eq)).
      lia. }
    assert (Hincl : incl (map f src) dst).
    { intros c Hc. apply in_map_iff in Hc. destruct Hc as [k [Hk Hin]].
      unfold src in Hin. rewrite in_seq in Hin.
      assert (Hk_rng : 0 < Z.of_nat k < q) by lia.
      assert (Hmk_cur : on_curve r a b (aff_mul r a (Z.of_nat k) Q))
        by (apply (aff_mul_on_curve r Hr Hr3 a b); exact HQ).
      assert (Hmk_nz : aff_mul r a (Z.of_nat k) Q <> AffInf)
        by (apply (ec_prime_order_nonzero q Q _ Hq Hq2 HQ HQnz Hord Hk_rng)).
      unfold dst. rewrite in_seq. subst c. unfold f.
      destruct (aff_mul r a (Z.of_nat k) Q) as [| xk yk]; [contradiction |].
      pose proof (pt_code_lt xk yk Hmk_cur). lia. }
    pose proof (NoDup_incl_length Hnd Hincl) as Hlen.
    rewrite length_map in Hlen. unfold src, dst in Hlen.
    rewrite !length_seq in Hlen. lia.
  Qed.

  Lemma ecpp_check_implies_order : forall q qx qy,
    prime q -> q > 2 ->
    (qy * qy - (qx * qx * qx + a * qx + b)) mod n = 0 ->
    ecpp_check_q n a q qx qy = true ->
    q - 1 <= 2 * r.
  Proof.
    intros q qx qy Hq Hq2 Hon Hchk.
    unfold ecpp_check_q in Hchk.
    remember (ecpp_jmul_pos n a qx qy (Z.to_pos (q - 1))) as R eqn:ER.
    rewrite !Bool.andb_true_iff, !Z.eqb_eq in Hchk.
    destruct Hchk as [Hgcd [HX HY]].
    set (Q := AffPt (qx mod r) (qy mod r)).
    assert (HQ : on_curve r a b Q).
    { unfold Q, on_curve.
      split; [apply Z.mod_pos_bound; lia |].
      split; [apply Z.mod_pos_bound; lia |].
      apply (feq_canon r); [apply Z.mod_pos_bound; lia | apply Z.mod_pos_bound; lia |].
      rewrite (feq_fsqr r Hr3), (feq_curve_rhs r Hr Hr3 a b), !(feq_mod_l r Hr3).
      apply (feq_move_0 r Hr Hr3). exact (mod_n_0_feq_r _ Hon). }
    assert (Hacc_nz : ~ feq r (ej_acc R) 0) by (apply gcd_1_mod_r_nz; exact Hgcd).
    assert (Hrep : ej_represents r R (aff_mul_pos r a (Z.to_pos (q - 1)) Q)).
    { rewrite ER. apply ecpp_jmul_pos_sound; [exact HQ | rewrite <- ER; exact Hacc_nz]. }
    assert (Hqm1_eq : aff_mul r a (q - 1) Q = aff_mul_pos r a (Z.to_pos (q - 1)) Q).
    { assert (Hp : q - 1 = Z.pos (Z.to_pos (q - 1))) by lia.
      rewrite Hp at 1. reflexivity. }
    rewrite <- Hqm1_eq in Hrep.
    assert (Hqm1_cur : on_curve r a b (aff_mul r a (q - 1) Q))
      by (apply (aff_mul_on_curve r Hr Hr3 a b); exact HQ).
    assert (Hqm1_neg : aff_mul r a (q - 1) Q = aff_neg r Q).
    { destruct (aff_mul r a (q - 1) Q) as [| x' y']; [destruct Hrep as [_ Hf]; contradiction |].
      destruct Hrep as [HZ [Hx' Hy']].
      destruct Hqm1_cur as [Hx'_b [Hy'_b _]].
      assert (HX0 : feq r (ej_x R - qx * ej_z R * ej_z R) 0) by (apply mod_n_0_feq_r; exact HX).
      assert (HY0 : feq r (ej_y R + qy * ej_z R * ej_z R * ej_z R) 0) by (apply mod_n_0_feq_r; exact HY).
      assert (HZ2_nz : ~ feq r (ej_z R * ej_z R) 0) by (apply (feq_mul_nz r Hr Hr3); exact HZ).
      assert (HZ3_nz : ~ feq r (ej_z R * ej_z R * ej_z R) 0) by (apply (feq_mul_nz r Hr Hr3); assumption).
      assert (Hxeq : feq r x' (qx mod r)).
      { assert (Hmul : feq r ((x' - qx mod r) * (ej_z R * ej_z R)) 0).
        { rewrite (feq_mod_l r Hr3).
          setoid_replace ((x' - qx) * (ej_z R * ej_z R))
            with ((x' * ej_z R * ej_z R) - qx * ej_z R * ej_z R) by ring.
          rewrite <- Hx'. exact HX0. }
        destruct (feq_mul_eq0 r Hr Hr3 _ _ Hmul) as [H0 | Habs]; [| exfalso; exact (HZ2_nz Habs)].
        apply (feq_move_0 r Hr Hr3); exact H0. }
      assert (Hyeq : feq r y' (fneg r (qy mod r))).
      { assert (Hmul : feq r ((y' - fneg r (qy mod r)) * (ej_z R * ej_z R * ej_z R)) 0).
        { rewrite (feq_fneg r Hr3), (feq_mod_l r Hr3).
          setoid_replace ((y' - - qy) * (ej_z R * ej_z R * ej_z R))
            with ((y' * ej_z R * ej_z R * ej_z R) + qy * ej_z R * ej_z R * ej_z R) by ring.
          rewrite <- Hy'. exact HY0. }
        destruct (feq_mul_eq0 r Hr Hr3 _ _ Hmul) as [H0 | Habs]; [| exfalso; exact (HZ3_nz Habs)].
        apply (feq_move_0 r Hr Hr3); exact H0. }
      unfold Q, aff_neg. f_equal.
      - apply (feq_canon r); [exact Hx'_b | apply Z.mod_pos_bound; lia | exact Hxeq].
      - apply (feq_canon r); [exact Hy'_b | apply (fneg_bounds r Hr3) | exact Hyeq]. }
    assert (Hord : aff_mul r a q Q = AffInf).
    { replace q with ((q - 1) + 1) by lia.
      rewrite (aff_mul_add r Hr Hr3 a b Hns (q - 1) 1 Q HQ).
      rewrite Hqm1_neg, aff_mul_1.
      apply (aff_add_inv_l r Hr Hr3 a b); exact HQ. }
    apply (ec_prime_order_le_2r q Q Hq Hq2 HQ ltac:(unfold Q; discriminate) Hord).
  Qed.

End EcppSoundness.

Theorem ecpp_prime : forall n a b q qx qy,
  n > 1 ->
  prime q ->
  q > 2 ->
  Z.gcd 6 n = 1 ->
  Z.gcd (4 * a * a * a + 27 * b * b) n = 1 ->
  (qy * qy - (qx * qx * qx + a * qx + b)) mod n = 0 ->
  4 * n < (q - 1) * (q - 1) ->
  ecpp_check_q n a q qx qy = true ->
  prime n.
Proof.
  intros n a b q qx qy Hn Hq Hq2 Hgcd6 HgcdD Hon Hbound Hchk.
  apply prime_alt. split; [lia |].
  intros g Hg Hgn.
  destruct Hgn as [m Hm].
  assert (Hm2 : 1 < m).
  { destruct (Z_lt_ge_dec 1 m); [exact l | exfalso].
    assert (m * g <= 1 * g) by (apply Z.mul_le_mono_nonneg_r; lia). lia. }
  assert (Hsmall : exists s, 1 < s /\ (s | n) /\ s * s <= n).
  { destruct (Z_le_gt_dec g m) as [Hle | Hgt].
    - exists g. repeat split; [lia | exists m; exact Hm |].
      assert (g * g <= m * g) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
    - exists m. repeat split; [lia | exists g; rewrite Z.mul_comm; exact Hm |].
      assert (m * m <= m * g) by (apply Z.mul_le_mono_nonneg_l; lia). lia. }
  destruct Hsmall as [s [Hs [Hsn Hs2]]].
  destruct (exists_prime_div s Hs) as [r [Hr Hrs]].
  assert (Hrn : (r | n)) by (eapply Z.divide_trans; [exact Hrs | exact Hsn]).
  assert (Hr2 : 2 <= r) by (destruct Hr; lia).
  assert (Hr_le_s : r <= s) by (apply Z.divide_pos_le; [lia | exact Hrs]).
  assert (Hr_sq : r * r <= n).
  { assert (r * r <= s * s) by (apply Z.mul_le_mono_nonneg; lia). lia. }
  assert (Hr3 : r > 3).
  { destruct (Z_lt_ge_dec 3 r); [lia | exfalso].
    assert (Hr6 : (r | 6)).
    { assert (Hc : r = 2 \/ r = 3) by lia.
      destruct Hc as [H2 | H3]; subst r; [exists 3 | exists 2]; reflexivity. }
    assert (Hrg : (r | Z.gcd 6 n)) by (apply Z.gcd_greatest; assumption).
    rewrite Hgcd6 in Hrg. apply Z.divide_pos_le in Hrg; lia. }
  assert (Hns : ~ feq r (4 * a * a * a + 27 * b * b) 0).
  { apply (gcd_1_mod_r_nz n r Hr3 Hrn). exact HgcdD. }
  pose proof (ecpp_check_implies_order n r a b Hn Hr Hr3 Hrn Hns q qx qy Hq Hq2 Hon Hchk) as Hle2r.
  assert (Hsq_le : (q - 1) * (q - 1) <= (2 * r) * (2 * r)) by (apply Z.mul_le_mono_nonneg; lia).
  lia.
Qed.

(** ** 2. RFC 5639 brainpoolP384r1 Domain Constants (exact match to TR03111_RFC5639_BP384_MANIFEST.json) *)

Definition BP384_P : Z :=
  21659270770119316173069236842332604979796116387017648600081618503821089934025961822236561982844534088440708417973331.

Definition BP384_N : Z :=
  21659270770119316173069236842332604979796116387017648600075645274821611501358515537962695117368903252229601718723941.

Definition BP384_A : Z :=
  19048979039598244295279281525021548448223459855185222892089532512446337024935426033638342846977861914875721218402342.

Definition BP384_B : Z :=
  717131854892629093329172042053689661426642816397448020844407951239049616491589607702456460799758882466071646850065.

Definition BP384_B3 : Z :=
  2151395564677887279987516126161068984279928449192344062533223853717148849474768823107369382399276647398214940550195.

Definition BP384_GX : Z :=
  4480579927441533893329522230328287337018133311029754539518372936441756157459087304048546502931308754738349656551198.

Definition BP384_GY : Z :=
  21354446258743982691371413536748675410974765754620216137225614281636810686961198361153695003859088327367976229294869.

Definition BP384_SQRT_EXP : Z :=
  5414817692529829043267309210583151244949029096754412150020404625955272483506490455559140495711133522110177104493333.

(** Concrete brainpoolP384r1 F_p and F_n operations *)
Definition FP384_Add (a b : Z) : Z := fadd BP384_P a b.
Definition FP384_Sub (a b : Z) : Z := fsub BP384_P a b.
Definition FP384_Neg (a : Z) : Z := fneg BP384_P a.
Definition FP384_Mul (a b : Z) : Z := fmul BP384_P a b.
Definition FP384_Sqr (a : Z) : Z := fsqr BP384_P a.
Definition FP384_Div2 (a : Z) : Z := fdiv2 BP384_P a.
Definition FP384_SqrN (a : Z) (n : nat) : Z := fsqrn BP384_P a n.
Definition FP384_Pow_bits (a e : Z) (nbits : nat) : Z := fpow_bits BP384_P a e nbits.
Definition FP384_Inv (a : Z) : Z := fpow_bits BP384_P a (BP384_P - 2) 384.
Definition FP384_ModSqrt (c : Z) : Z := fpow_bits BP384_P c BP384_SQRT_EXP 382.

Definition FN384_Add (a b : Z) : Z := fadd BP384_N a b.
Definition FN384_Sub (a b : Z) : Z := fsub BP384_N a b.
Definition FN384_Mul (a b : Z) : Z := fmul BP384_N a b.
Definition FN384_Sqr (a : Z) : Z := fsqr BP384_N a.
Definition FN384_Pow_bits (a e : Z) (nbits : nat) : Z := fpow_bits BP384_N a e nbits.
Definition FN384_Inv (a : Z) : Z := fpow_bits BP384_N a (BP384_N - 2) 384.

(** ** 3. Constructive ECPP + Pocklington Primality Proofs for BP384_P and BP384_N *)

Ltac prove_small_prime_384 :=
  apply (small_prime_cert _ 35); [lia | lia | vm_compute; reflexivity].

Ltac prove_pock1_384 q Hq :=
  apply (pocklington_1 _ 2 q);
  [apply Z.gt_lt_iff, Z.ltb_lt; vm_cast_no_check (eq_refl true)
  | exact Hq
  | vm_cast_no_check (eq_refl 0)
  | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)
  | vm_cast_no_check (eq_refl 1)
  | vm_cast_no_check (eq_refl 1)].

Ltac prove_pock2_384 q1 Hq1 q2 Hq2 :=
  apply (pocklington_2 _ 2 q1 q2);
  [apply Z.gt_lt_iff, Z.ltb_lt; vm_cast_no_check (eq_refl true)
  | exact Hq1 | exact Hq2
  | intro; discriminate
  | vm_cast_no_check (eq_refl 0)
  | vm_cast_no_check (eq_refl 0)
  | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)
  | vm_cast_no_check (eq_refl 1)
  | vm_cast_no_check (eq_refl 1)
  | vm_cast_no_check (eq_refl 1)].

Ltac prove_ecpp a b q Hq qx qy :=
  apply (ecpp_prime _ a b q qx qy);
  [apply Z.gt_lt_iff, Z.ltb_lt; vm_cast_no_check (eq_refl true)
  | exact Hq
  | apply Z.gt_lt_iff, Z.ltb_lt; vm_cast_no_check (eq_refl true)
  | vm_cast_no_check (eq_refl 1)
  | vm_cast_no_check (eq_refl 1)
  | vm_cast_no_check (eq_refl 0)
  | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)
  | vm_cast_no_check (eq_refl true)].

(* BP384_P tree: 16 nodes (4 small leaves, 5 pocklington_1, 3 pocklington_2, 4 ECPP) *)

Lemma prime_17  : prime 17.  Proof. prove_small_prime_384. Qed.
Lemma prime_7   : prime 7.   Proof. prove_small_prime_384. Qed.
Lemma prime_179 : prime 179. Proof. prove_small_prime_384. Qed.
Lemma prime_13  : prime 13.  Proof. prove_small_prime_384. Qed.

Lemma prime_p_pock_1 : prime 2381.
Proof. prove_pock2_384 17 prime_17 7 prime_7. Qed.

Lemma prime_p_pock_2 : prime 5576303.
Proof. prove_pock1_384 2381 prime_p_pock_1. Qed.

Lemma prime_p_pock_3 : prime 479562059.
Proof. prove_pock1_384 5576303 prime_p_pock_2. Qed.

Lemma prime_p_pock_4 : prime 41887.
Proof. prove_pock2_384 179 prime_179 13 prime_13. Qed.

Lemma prime_p_pock_5 : prime 28489218741825111247.
Proof. prove_pock2_384 479562059 prime_p_pock_3 41887 prime_p_pock_4. Qed.

Lemma prime_p_pock_6 : prime 520474095469401649389242521.
Proof. prove_pock1_384 28489218741825111247 prime_p_pock_5. Qed.

Lemma prime_p_pock_7 : prime 760581868463411228680066091331919892076877.
Proof. prove_pock1_384 520474095469401649389242521 prime_p_pock_6. Qed.

Lemma prime_p_pock_8 : prime 5743462485005814332722023162480407864548681439063.
Proof. prove_pock1_384 760581868463411228680066091331919892076877 prime_p_pock_7. Qed.

Lemma prime_p_ecpp_1 : prime 13254428941574102204155938913797859643291448110353671191857.
Proof.
  prove_ecpp
    (-264)
    1694
    5743462485005814332722023162480407864548681439063
    prime_p_pock_8
    11834178071965198337412943105136871802739760118882230192105
    5774875629780625973395016675920496942169075619165546877252.
Qed.

Lemma prime_p_ecpp_2 : prime 3995635499024210784665909577591775348385726651726485216750953364693784044588878123361.
Proof.
  prove_ecpp
    1570824432675747574673503179530647783553691371931342445485532030591750654330744445943
    1047216288450498383115668786353765189035794247954228296990354687061167102887162963962
    13254428941574102204155938913797859643291448110353671191857
    prime_p_ecpp_1
    3934937775298618111499218743104210480109621367929153320815671541261174266545912055680
    2529412716527192344142166409345669367201199701243202558009983249589567857551935854636.
Qed.

Lemma prime_p_ecpp_3 : prime 14670032200221100090235047442106499079669797922019779898586920492365588559596588001459870679772081.
Proof.
  prove_ecpp
    (-270)
    1512
    3995635499024210784665909577591775348385726651726485216750953364693784044588878123361
    prime_p_ecpp_2
    9212195590842859026694035966647645501720338818357156288180045631515669617735373380732295113369348
    4791516764393930619923287375173838972732776045544048849903271736065367443056251198829288638781062.
Qed.

Theorem bp384_p_prime : prime BP384_P.
Proof.
  unfold BP384_P.
  prove_ecpp
    (-117920)
    15585808
    14670032200221100090235047442106499079669797922019779898586920492365588559596588001459870679772081
    prime_p_ecpp_3
    16709849107098068806676789583491810303094464993364776858974287320231727099912048890591160538392559810495744374490144
    6938853090225531608441083223081534573249488018006121861534575291328269024724390370688010696507755692499079504440061.
Qed.

(* BP384_N tree: 12 nodes (2 small leaves, 6 pocklington_1, 1 pocklington_2, 3 ECPP) *)

Lemma prime_839 : prime 839. Proof. prove_small_prime_384. Qed.
Lemma prime_223 : prime 223. Proof. prove_small_prime_384. Qed.

Lemma prime_n_pock_1 : prime 10069.
Proof. prove_pock1_384 839 prime_839. Qed.

Lemma prime_n_pock_2 : prime 1449937.
Proof. prove_pock1_384 10069 prime_n_pock_1. Qed.

Lemma prime_n_pock_3 : prime 27029592159797.
Proof. prove_pock2_384 1449937 prime_n_pock_2 223 prime_223. Qed.

Lemma prime_n_pock_4 : prime 193369702311187739.
Proof. prove_pock1_384 27029592159797 prime_n_pock_3. Qed.

Lemma prime_n_pock_5 : prime 26261503047368096373779271797469977.
Proof. prove_pock1_384 193369702311187739 prime_n_pock_4. Qed.

Lemma prime_n_pock_6 : prime 61802786528553989266296728149759291434642205738118107.
Proof. prove_pock1_384 26261503047368096373779271797469977 prime_n_pock_5. Qed.

Lemma prime_n_pock_7 : prime 22411500140788844104662635016478876477831516357279666146622620917.
Proof. prove_pock1_384 61802786528553989266296728149759291434642205738118107 prime_n_pock_6. Qed.

Lemma prime_n_ecpp_1 : prime 20279669569618703460057729846468149954857786770777685603205342913809464829.
Proof.
  prove_ecpp
    1
    0
    22411500140788844104662635016478876477831516357279666146622620917
    prime_n_pock_7
    14957663211784385439657296639988620063992404832968461148177315656605894991
    6323224478651128802653954980389526142455012576034489100812244681432497088.
Qed.

Lemma prime_n_ecpp_2 : prime 66278655205976389751350294229495156930502029120716347445668948549217084848471210663899261009810683.
Proof.
  prove_ecpp
    42671022968898666345934044873148446796702011772812055777296525254872645926800126712289728300077401
    34801812223206091877461961754366210085435339323510625221172384156757832952909765395086550730166307
    20279669569618703460057729846468149954857786770777685603205342913809464829
    prime_n_ecpp_1
    54260698590142249874171211969466033875733440969592136482835189616388752270505251749914547109989587
    37591840693221046302225132102775860170639118010053520273537673757390691562375688576942030273368866.
Qed.

Theorem bp384_n_prime : prime BP384_N.
Proof.
  unfold BP384_N.
  prove_ecpp
    4090651982420929134820979270768131343325194394623290207700320637907945380856522700547191439570941473141793553368000
    12673959566601010904117717975135043451032297988503603143625642608817797674928202113383820291884223048265591977398647
    66278655205976389751350294229495156930502029120716347445668948549217084848471210663899261009810683
    prime_n_ecpp_2
    9020733987637225165886915705594606302956524390349612117134749286897300753681072947941481040363445053975416745032004
    19820504179460182941577121518414241928075151557468342252934915928688255246081791592764316123822005169779736744609791.
Qed.

(** ** 4. Fermat Inverse Correctness for F_{BP384_P} and F_{BP384_N} *)

Lemma fp384_inv_eq_finv : forall a, FP384_Inv a = finv BP384_P a.
Proof.
  intro a. unfold FP384_Inv, finv.
  apply fpow_bits_eq_zpow_mod; [unfold BP384_P; lia |].
  split; [unfold BP384_P; lia |].
  change (2 ^ Z.of_nat 384) with (2 ^ 384).
  assert (Hlt : BP384_P - 2 < 2 ^ 384) by (unfold BP384_P; vm_compute; reflexivity).
  exact Hlt.
Qed.

Lemma fn384_inv_eq_finv : forall a, FN384_Inv a = finv BP384_N a.
Proof.
  intro a. unfold FN384_Inv, finv.
  apply fpow_bits_eq_zpow_mod; [unfold BP384_N; lia |].
  split; [unfold BP384_N; lia |].
  change (2 ^ Z.of_nat 384) with (2 ^ 384).
  assert (Hlt : BP384_N - 2 < 2 ^ 384) by (unfold BP384_N; vm_compute; reflexivity).
  exact Hlt.
Qed.

Theorem fp384_inv_correct : forall a,
  0 < a < BP384_P -> (a * FP384_Inv a) mod BP384_P = 1.
Proof.
  intros a Ha. rewrite fp384_inv_eq_finv.
  apply finv_spec; [exact bp384_p_prime | unfold BP384_P; lia | exact Ha].
Qed.

Theorem fn384_inv_correct : forall a,
  0 < a < BP384_N -> (a * FN384_Inv a) mod BP384_N = 1.
Proof.
  intros a Ha. rewrite fn384_inv_eq_finv.
  apply finv_spec; [exact bp384_n_prime | unfold BP384_N; lia | exact Ha].
Qed.

(** ** 5. brainpoolP384r1 Curve Properties, No 2-Torsion Certificate, and ModSqrt *)

Theorem bp384_p_mod_4 : BP384_P mod 4 = 3.
Proof. vm_compute. reflexivity. Qed.

Theorem bp384_b3_eq : BP384_B3 = (3 * BP384_B) mod BP384_P.
Proof. vm_compute. reflexivity. Qed.

Theorem bp384_non_singular :
  (4 * BP384_A * BP384_A * BP384_A + 27 * BP384_B * BP384_B) mod BP384_P <> 0.
Proof. intro H. vm_compute in H. discriminate. Qed.

Theorem G384_on_curve_eq :
  (BP384_GY * BP384_GY) mod BP384_P =
  (BP384_GX * BP384_GX * BP384_GX + BP384_A * BP384_GX + BP384_B) mod BP384_P.
Proof. vm_compute. reflexivity. Qed.

Theorem G384_on_curve_bounds_eq :
  0 <= BP384_GX < BP384_P /\ 0 <= BP384_GY < BP384_P /\
  FP384_Sqr BP384_GY = FP384_Add (FP384_Add (FP384_Mul (FP384_Sqr BP384_GX) BP384_GX) (FP384_Mul BP384_A BP384_GX)) BP384_B.
Proof.
  split; [unfold BP384_GX, BP384_P; lia |
  split; [unfold BP384_GY, BP384_P; lia | vm_compute; reflexivity]].
Qed.

(** Constructive certificate that f(x) = x^3 + BP384_A*x + BP384_B has NO roots in F_{BP384_P}
    (absence of 2-torsion points, required for completeness of Renes-Costello-Batina 2016 Alg 1).
    Proof: in F_{BP384_P}[x] / (f(x)), (x^BP384_P - x) * H_NO2TOR_384 = (1, 0, 0). *)

Definition poly3_384_mul (u v : poly3) : poly3 :=
  let '(u0, u1, u2) := u in
  let '(v0, v1, v2) := v in
  let c0 := u0 * v0 in
  let c1 := u0 * v1 + u1 * v0 in
  let c2 := u0 * v2 + u1 * v1 + u2 * v0 in
  let c3 := u1 * v2 + u2 * v1 in
  let c4 := u2 * v2 in
  ((c0 - BP384_B * c3) mod BP384_P,
   (c1 - BP384_A * c3 - BP384_B * c4) mod BP384_P,
   (c2 - BP384_A * c4) mod BP384_P).

Definition poly3_384_sqr (u : poly3) : poly3 :=
  let '(u0, u1, u2) := u in
  let c0 := u0 * u0 in
  let c1 := 2 * u0 * u1 in
  let c2 := 2 * u0 * u2 + u1 * u1 in
  let c3 := 2 * u1 * u2 in
  let c4 := u2 * u2 in
  ((c0 - BP384_B * c3) mod BP384_P,
   (c1 - BP384_A * c3 - BP384_B * c4) mod BP384_P,
   (c2 - BP384_A * c4) mod BP384_P).

Definition poly3_384_mul_x (u : poly3) : poly3 :=
  let '(u0, u1, u2) := u in
  ((- BP384_B * u2) mod BP384_P, (u0 - BP384_A * u2) mod BP384_P, u1 mod BP384_P).

Fixpoint poly3_384_pow_x_pos (e : positive) : poly3 :=
  match e with
  | xH => (0, 1, 0)
  | xO e' =>
      let r := poly3_384_pow_x_pos e' in
      poly3_384_sqr r
  | xI e' =>
      let r := poly3_384_pow_x_pos e' in
      poly3_384_mul_x (poly3_384_sqr r)
  end.

Definition poly3_384_sub_x (u : poly3) : poly3 :=
  let '(u0, u1, u2) := u in
  (u0 mod BP384_P, (u1 - 1) mod BP384_P, u2 mod BP384_P).

Definition poly3_384_eval (r : Z) (u : poly3) : Z :=
  let '(u0, u1, u2) := u in
  (u0 + u1 * r + u2 * r * r) mod BP384_P.

Definition H_NO2TOR_384 : poly3 :=
  (18045346159989301294719205289786962596468003789292587159741834949006371209014629163014746348076599162029150578683262,
   1976113098210081074617925902571799281931794102930411075466637102904693541261693854282593756972459711385728480861278,
   4643256948357306801182104578797069499791313285794868896678261438458615860465573791712519540292328347437871877550575).

Lemma poly3_384_eval_mul : forall r u v,
  (r * r * r + BP384_A * r + BP384_B) mod BP384_P = 0 ->
  poly3_384_eval r (poly3_384_mul u v) = (poly3_384_eval r u * poly3_384_eval r v) mod BP384_P.
Proof.
  intros r [[u0 u1] u2] [[v0 v1] v2] Hroot.
  assert (Hp : BP384_P > 0) by (unfold BP384_P; lia).
  apply Z.mod_divide in Hroot; [| lia].
  destruct Hroot as [q Hq].
  unfold poly3_384_mul, poly3_384_eval.
  rewrite <- Z.mul_mod by lia.
  assert (Hmod : forall a b c,
    (a mod BP384_P + b mod BP384_P * r + c mod BP384_P * r * r) mod BP384_P =
    (a + b * r + c * r * r) mod BP384_P).
  { intros a b c.
    pose proof (Z.div_mod a BP384_P ltac:(lia)) as Ha.
    pose proof (Z.div_mod b BP384_P ltac:(lia)) as Hb.
    pose proof (Z.div_mod c BP384_P ltac:(lia)) as Hc.
    assert (Heq : a + b * r + c * r * r =
                  (a mod BP384_P + b mod BP384_P * r + c mod BP384_P * r * r) +
                  (a / BP384_P + b / BP384_P * r + c / BP384_P * r * r) * BP384_P)
      by (rewrite Ha at 1; rewrite Hb at 1; rewrite Hc at 1; ring).
    rewrite Heq, Z.mod_add by lia. reflexivity. }
  rewrite Hmod.
  set (c3 := u1 * v2 + u2 * v1).
  set (c4 := u2 * v2).
  assert (Hdiff :
    (u0 + u1 * r + u2 * r * r) * (v0 + v1 * r + v2 * r * r) =
    (u0 * v0 - BP384_B * c3 + (u0 * v1 + u1 * v0 - BP384_A * c3 - BP384_B * c4) * r +
     (u0 * v2 + u1 * v1 + u2 * v0 - BP384_A * c4) * r * r) +
    ((c3 + c4 * r) * q) * BP384_P).
  { assert (Hrc : r * r * r = - BP384_A * r - BP384_B + q * BP384_P) by lia.
    unfold c3, c4.
    transitivity (u0 * v0 + (u0 * v1 + u1 * v0) * r + (u0 * v2 + u1 * v1 + u2 * v0) * r * r +
                  (u1 * v2 + u2 * v1) * (r * r * r) + u2 * v2 * r * (r * r * r)); [ring |].
    rewrite Hrc. ring. }
  rewrite Hdiff, Z.mod_add by lia. reflexivity.
Qed.

Lemma poly3_384_sqr_eq_mul : forall u, poly3_384_sqr u = poly3_384_mul u u.
Proof.
  intros [[u0 u1] u2]. unfold poly3_384_sqr, poly3_384_mul.
  f_equal; [f_equal |]; f_equal; ring.
Qed.

Lemma poly3_384_mul_x_eq_mul : forall u, poly3_384_mul_x u = poly3_384_mul u (0, 1, 0).
Proof.
  intros [[u0 u1] u2]. unfold poly3_384_mul_x, poly3_384_mul.
  f_equal; [f_equal |]; f_equal; ring.
Qed.

Lemma poly3_384_eval_pow_x : forall r pe,
  (r * r * r + BP384_A * r + BP384_B) mod BP384_P = 0 ->
  poly3_384_eval r (poly3_384_pow_x_pos pe) = (r ^ Z.pos pe) mod BP384_P.
Proof.
  intros r pe Hroot.
  assert (Hp : BP384_P > 0) by (unfold BP384_P; lia).
  induction pe as [pe' IH | pe' IH |].
  - simpl poly3_384_pow_x_pos.
    rewrite poly3_384_mul_x_eq_mul, poly3_384_sqr_eq_mul.
    rewrite !poly3_384_eval_mul by exact Hroot.
    rewrite IH.
    change (poly3_384_eval r (0, 1, 0)) with ((0 + 1 * r + 0 * r * r) mod BP384_P).
    replace (0 + 1 * r + 0 * r * r) with r by ring.
    replace (Z.pos pe'~1) with (Z.pos pe' + Z.pos pe' + 1) by lia.
    rewrite !Z.pow_add_r by lia. rewrite Z.pow_1_r.
    rewrite <- (Z.mul_mod (r ^ Z.pos pe') (r ^ Z.pos pe') BP384_P) by lia.
    rewrite <- Z.mul_mod by lia. reflexivity.
  - simpl poly3_384_pow_x_pos.
    rewrite poly3_384_sqr_eq_mul, poly3_384_eval_mul by exact Hroot.
    rewrite IH.
    replace (Z.pos pe'~0) with (Z.pos pe' + Z.pos pe') by lia.
    rewrite Z.pow_add_r by lia.
    rewrite <- Z.mul_mod by lia. reflexivity.
  - simpl poly3_384_pow_x_pos. unfold poly3_384_eval.
    rewrite Z.pow_1_r. f_equal. ring.
Qed.

Lemma poly3_384_no2tor_cert :
  poly3_384_mul (poly3_384_sub_x (poly3_384_pow_x_pos (Z.to_pos BP384_P))) H_NO2TOR_384 = (1, 0, 0).
Proof. vm_cast_no_check (eq_refl (1, 0, 0)). Qed.

Theorem bp384_no_2_torsion : forall x,
  (x * x * x + BP384_A * x + BP384_B) mod BP384_P <> 0.
Proof.
  intros x Hroot.
  assert (Hp : BP384_P > 1) by (unfold BP384_P; lia).
  assert (Hpos : Z.pos (Z.to_pos BP384_P) = BP384_P) by (unfold BP384_P; vm_compute; reflexivity).
  assert (Hxp : poly3_384_eval x (poly3_384_pow_x_pos (Z.to_pos BP384_P)) = x mod BP384_P).
  { rewrite poly3_384_eval_pow_x by exact Hroot.
    rewrite Hpos. apply fermat_pow_p; exact bp384_p_prime. }
  assert (Hsub0 : poly3_384_eval x (poly3_384_sub_x (poly3_384_pow_x_pos (Z.to_pos BP384_P))) = 0).
  { destruct (poly3_384_pow_x_pos (Z.to_pos BP384_P)) as [[u0 u1] u2] eqn:Ep.
    unfold poly3_384_sub_x, poly3_384_eval in *.
    assert (Hmod : (u0 mod BP384_P + (u1 - 1) mod BP384_P * x + u2 mod BP384_P * x * x) mod BP384_P =
                   ((u0 + u1 * x + u2 * x * x) - x) mod BP384_P).
    { pose proof (Z.div_mod u0 BP384_P ltac:(lia)) as H0.
      pose proof (Z.div_mod (u1 - 1) BP384_P ltac:(lia)) as H1.
      pose proof (Z.div_mod u2 BP384_P ltac:(lia)) as H2.
      assert (Heq : (u0 + u1 * x + u2 * x * x) - x =
                    (u0 mod BP384_P + (u1 - 1) mod BP384_P * x + u2 mod BP384_P * x * x) +
                    (u0 / BP384_P + (u1 - 1) / BP384_P * x + u2 / BP384_P * x * x) * BP384_P)
        by (transitivity (u0 + (u1 - 1) * x + u2 * x * x); [ring | rewrite H0 at 1; rewrite H1 at 1; rewrite H2 at 1; ring]).
      rewrite Heq, Z.mod_add by lia. reflexivity. }
    rewrite Hmod, Zminus_mod, Hxp, Z.sub_diag, Z.mod_0_l by lia. reflexivity. }
  assert (H1 := f_equal (poly3_384_eval x) poly3_384_no2tor_cert).
  rewrite poly3_384_eval_mul, Hsub0, Z.mul_0_l, Z.mod_0_l in H1 by (exact Hroot || lia).
  unfold poly3_384_eval in H1.
  replace (1 + 0 * x + 0 * x * x) with 1 in H1 by ring.
  rewrite Z.mod_small in H1 by lia. lia.
Qed.

(** Modular square root correctness for p = 3 mod 4 (382-bit exponent) *)

Lemma fp384_sqr_pow : forall c e,
  0 <= e ->
  FP384_Sqr ((c ^ e) mod BP384_P) = (c ^ (2 * e)) mod BP384_P.
Proof.
  intros c e He. unfold FP384_Sqr, fsqr.
  rewrite <- Z.mul_mod by (unfold BP384_P; lia).
  replace (2 * e) with (e + e) by lia.
  rewrite Z.pow_add_r by lia. reflexivity.
Qed.

Theorem fp384_mod_sqrt_eq_pow : forall c,
  FP384_ModSqrt c = (c ^ BP384_SQRT_EXP) mod BP384_P.
Proof.
  intro c. unfold FP384_ModSqrt.
  rewrite fpow_bits_spec by (unfold BP384_P, BP384_SQRT_EXP; lia).
  change (2 ^ Z.of_nat 382) with (2 ^ 382).
  assert (Hsmall : BP384_SQRT_EXP mod 2 ^ 382 = BP384_SQRT_EXP)
    by (unfold BP384_SQRT_EXP; vm_compute; reflexivity).
  rewrite Hsmall. reflexivity.
Qed.

Theorem fp384_mod_sqrt_bounds : forall c,
  0 <= FP384_ModSqrt c < BP384_P.
Proof.
  intro c. rewrite fp384_mod_sqrt_eq_pow.
  apply Z.mod_pos_bound. unfold BP384_P; lia.
Qed.

Theorem mp_mod_sqrt_384_correct : forall x,
  0 <= x < BP384_P ->
  FP384_Sqr (FP384_ModSqrt (FP384_Sqr x)) = FP384_Sqr x.
Proof.
  intros x Hx.
  assert (Hp : BP384_P > 1) by (unfold BP384_P; lia).
  assert (H4 : 4 * BP384_SQRT_EXP = BP384_P + 1) by (unfold BP384_SQRT_EXP, BP384_P; lia).
  destruct (Z.eq_dec x 0) as [Hx0 | Hxnz].
  - subst x.
    assert (Hsq0 : FP384_Sqr 0 = 0) by (vm_compute; reflexivity).
    rewrite Hsq0, fp384_mod_sqrt_eq_pow.
    rewrite Z.pow_0_l by (unfold BP384_SQRT_EXP; lia).
    rewrite Z.mod_0_l by lia.
    exact Hsq0.
  - rewrite fp384_mod_sqrt_eq_pow.
    rewrite fp384_sqr_pow by (unfold BP384_SQRT_EXP; lia).
    unfold FP384_Sqr, fsqr.
    rewrite zpow_mod_base_compat by (unfold BP384_SQRT_EXP; lia).
    replace (x * x) with (x ^ 2) by (change (x ^ 2) with (x * (x * 1)); ring).
    rewrite <- Z.pow_mul_r by (unfold BP384_SQRT_EXP; lia).
    replace (2 * (2 * BP384_SQRT_EXP)) with ((BP384_P - 1) + 2) by lia.
    rewrite Z.pow_add_r by (unfold BP384_P; lia).
    rewrite Z.mul_mod by lia.
    rewrite (fermat_little_theorem BP384_P x bp384_p_prime ltac:(lia)).
    rewrite Z.mul_1_l, Z.mod_mod by lia. reflexivity.
Qed.
