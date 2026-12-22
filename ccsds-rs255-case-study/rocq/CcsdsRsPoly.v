(** * CCSDS 131.0-B-5 RS(255,223) Generator Polynomial, Systematic Encoders, and Syndromes
 *
 * Formalizes:
 *   - Palindromic generator polynomial g(x) (33 coefficients, roots alpha^{11*j}, j=112..143)
 *   - Systematic conventional-basis and Berlekamp dual-basis LFSR encoders
 *   - Syndrome evaluation and universal zero-syndrome proof over all 256^223 messages
 *   - Universal dual-basis encoder equivalence
 *)

From Stdlib Require Import ZArith Bool List Lia.
From CcsdsRs255Verified Require Import CcsdsGf256.
Import ListNotations.
Open Scope Z_scope.

(** Exact 4-way synchronized RS(255,223) generator polynomial g(x) = sum_{i=0}^{32} g_i x^i. *)
Definition rs_gen_poly : list Z :=
  [0x01; 0x5b; 0x7f; 0x56; 0x10; 0x1e; 0x0d; 0xeb;
   0x61; 0xa5; 0x08; 0x2a; 0x36; 0x56; 0xab; 0x20;
   0x71; 0x20; 0xab; 0x56; 0x36; 0x2a; 0x08; 0xa5;
   0x61; 0xeb; 0x0d; 0x1e; 0x10; 0x56; 0x7f; 0x5b;
   0x01].

Definition rs_gen_low : list Z := tl (rev rs_gen_poly).

(** Elementwise binary map over equal-length lists. *)
Fixpoint map2 {A B C : Type} (f : A -> B -> C) (xs : list A) (ys : list B) : list C :=
  match xs, ys with
  | x :: xr, y :: yr => f x y :: map2 f xr yr
  | _, _ => []
  end.

Lemma map2_length : forall {A B C : Type} (f : A -> B -> C) (xs : list A) (ys : list B),
  length (map2 f xs ys) = Nat.min (length xs) (length ys).
Proof.
  intros A B C f xs. induction xs as [| x xr IH]; intros [| y yr]; simpl; auto.
Qed.

Lemma Forall_map2 : forall {A B C : Type} (P : A -> Prop) (Q : B -> Prop) (R : C -> Prop)
  (f : A -> B -> C) (xs : list A) (ys : list B),
  (forall a b, P a -> Q b -> R (f a b)) ->
  Forall P xs -> Forall Q ys -> Forall R (map2 f xs ys).
Proof.
  intros A B C P Q R f xs. induction xs as [| x xr IH]; intros [| y yr] Hf Hx Hy; simpl; auto.
  inversion Hx; inversion Hy; subst. constructor; auto.
Qed.

Lemma map2_gf_add_comm : forall xs ys : list Z,
  map2 gf_add xs ys = map2 gf_add ys xs.
Proof.
  induction xs as [| x xr IH]; intros [| y yr]; simpl; try reflexivity.
  rewrite gf_add_comm, IH. reflexivity.
Qed.

Lemma map2_gf_add_0_r : forall xs : list Z,
  map2 gf_add xs (repeat 0 (length xs)) = xs.
Proof.
  induction xs as [| x xr IH]; simpl; [reflexivity |].
  rewrite gf_add_0_r, IH. reflexivity.
Qed.

Lemma map2_gf_add_0_l : forall xs : list Z,
  map2 gf_add (repeat 0 (length xs)) xs = xs.
Proof.
  intro xs. rewrite map2_gf_add_comm. apply map2_gf_add_0_r.
Qed.

Lemma map2_gf_add_self : forall xs : list Z,
  map2 gf_add xs xs = repeat 0 (length xs).
Proof.
  induction xs as [| x xr IH]; simpl; [reflexivity |].
  rewrite gf_add_self, IH. reflexivity.
Qed.

Lemma map2_gf_add_cancel : forall xs ys : list Z,
  length xs = length ys ->
  map2 gf_add (map2 gf_add xs ys) ys = xs.
Proof.
  induction xs as [| x xr IH]; intros [| y yr] Hlen; simpl in *; try discriminate; [reflexivity |].
  rewrite gf_add_cancel, IH; [reflexivity | lia].
Qed.

Lemma map2_gf_add_eq_repeat_0 : forall xs ys : list Z,
  length xs = length ys ->
  map2 gf_add xs ys = repeat 0 (length xs) ->
  xs = ys.
Proof.
  induction xs as [| x xr IH]; intros [| y yr] Hlen H; simpl in *; try discriminate; [reflexivity |].
  injection H as Hxy Hrest.
  rewrite gf_add_eq_0 in Hxy. subst.
  f_equal. apply IH; [lia | exact Hrest].
Qed.

Lemma Forall_repeat : forall {A : Type} (P : A -> Prop) (a : A) (n : nat),
  P a -> Forall P (repeat a n).
Proof.
  intros A P a n Ha. induction n; simpl; constructor; assumption.
Qed.

Lemma Forall_app_iff : forall {A : Type} (P : A -> Prop) (l1 l2 : list A),
  Forall P (l1 ++ l2) <-> Forall P l1 /\ Forall P l2.
Proof.
  intros A P l1 l2. induction l1 as [| x xr IH]; simpl; split; intro H.
  - split; [constructor | exact H].
  - destruct H; exact H0.
  - inversion H; subst. apply IH in H3. destruct H3. split; [constructor |]; assumption.
  - destruct H as [H1 H2]. inversion H1; subst. constructor; [exact H3 | apply IH; split; assumption].
Qed.

Lemma Forall_map_iff : forall {A B : Type} (P : B -> Prop) (f : A -> B) (xs : list A),
  Forall P (map f xs) <-> Forall (fun x => P (f x)) xs.
Proof.
  intros A B P f xs. induction xs as [| x xr IH]; simpl; split; intro H.
  - constructor.
  - constructor.
  - inversion H; subst. constructor; [exact H2 | apply IH; exact H3].
  - inversion H; subst. constructor; [exact H2 | apply IH; exact H3].
Qed.

(** * Polynomial Evaluation (MSB-first / Horner's Rule) *)

Fixpoint poly_eval_horner (acc : Z) (cs : list Z) (x : Z) : Z :=
  match cs with
  | [] => acc
  | c :: rest => poly_eval_horner (gf_add (gf_mul acc x) c) rest x
  end.

Definition poly_eval_msb (cs : list Z) (x : Z) : Z :=
  poly_eval_horner 0 cs x.

Lemma poly_eval_horner_bound : forall cs : list Z, forall acc x : Z,
  valid_byte acc -> Forall valid_byte cs -> valid_byte x ->
  valid_byte (poly_eval_horner acc cs x).
Proof.
  induction cs as [| c rest IH]; intros acc x Hacc Hcs Hx; simpl.
  - exact Hacc.
  - inversion Hcs; subst.
    apply IH; [apply gf_add_bound; [apply gf_mul_bound; assumption | assumption] | assumption | exact Hx].
Qed.

Lemma poly_eval_msb_bound : forall cs : list Z, forall x : Z,
  Forall valid_byte cs -> valid_byte x -> valid_byte (poly_eval_msb cs x).
Proof.
  intros cs x Hcs Hx. unfold poly_eval_msb.
  apply poly_eval_horner_bound; [unfold valid_byte; lia | exact Hcs | exact Hx].
Qed.

Lemma poly_eval_horner_app : forall a b : list Z, forall acc x : Z,
  poly_eval_horner acc (a ++ b) x = poly_eval_horner (poly_eval_horner acc a x) b x.
Proof.
  induction a as [| c rest IH]; intros b acc x; simpl; [reflexivity |].
  apply IH.
Qed.

Lemma poly_eval_horner_shift : forall cs : list Z, forall acc x : Z,
  valid_byte acc -> Forall valid_byte cs -> valid_byte x ->
  poly_eval_horner acc cs x =
  gf_add (gf_mul acc (gf_pow x (length cs))) (poly_eval_msb cs x).
Proof.
  induction cs as [| c rest IH]; intros acc x Hacc Hcs Hx; simpl.
  - unfold poly_eval_msb; simpl.
    rewrite gf_mul_1_r, gf_add_0_r; [reflexivity | exact Hacc].
  - inversion Hcs as [| ? ? Hc Hrest]; subst.
    pose proof (gf_mul_bound acc x Hacc Hx) as Hax.
    pose proof (gf_add_bound _ _ Hax Hc) as Haxc.
    pose proof (gf_pow_bound x (length rest) Hx) as Hpx.
    rewrite (IH (gf_add (gf_mul acc x) c) x Haxc Hrest Hx).
    unfold poly_eval_msb at 2. simpl.
    rewrite (gf_mul_0_l x Hx), gf_add_0_l.
    rewrite (IH c x Hc Hrest Hx).
    rewrite (gf_mul_distrib_r (gf_mul acc x) c (gf_pow x (length rest)) Hax Hc Hpx).
    rewrite (gf_mul_assoc acc x (gf_pow x (length rest)) Hacc Hx Hpx).
    rewrite gf_add_assoc. reflexivity.
Qed.

Lemma poly_eval_msb_app : forall a b : list Z, forall x : Z,
  Forall valid_byte a -> Forall valid_byte b -> valid_byte x ->
  poly_eval_msb (a ++ b) x =
  gf_add (gf_mul (poly_eval_msb a x) (gf_pow x (length b))) (poly_eval_msb b x).
Proof.
  intros a b x Ha Hb Hx.
  unfold poly_eval_msb at 1.
  rewrite poly_eval_horner_app.
  apply poly_eval_horner_shift; [apply poly_eval_msb_bound; assumption | exact Hb | exact Hx].
Qed.

Lemma poly_eval_msb_cons : forall c : Z, forall cs : list Z, forall x : Z,
  valid_byte c -> Forall valid_byte cs -> valid_byte x ->
  poly_eval_msb (c :: cs) x =
  gf_add (gf_mul c (gf_pow x (length cs))) (poly_eval_msb cs x).
Proof.
  intros c cs x Hc Hcs Hx.
  unfold poly_eval_msb at 1. simpl.
  rewrite (gf_mul_0_l x Hx), gf_add_0_l.
  apply poly_eval_horner_shift; assumption.
Qed.

Lemma poly_eval_msb_repeat_0 : forall n : nat, forall x : Z,
  valid_byte x -> poly_eval_msb (repeat 0 n) x = 0.
Proof.
  induction n as [| k IH]; intros x Hx; simpl.
  - reflexivity.
  - rewrite poly_eval_msb_cons; [| unfold valid_byte; lia | apply Forall_repeat; unfold valid_byte; lia | exact Hx].
    rewrite gf_mul_0_l; [| apply gf_pow_bound; exact Hx].
    rewrite gf_add_0_l. apply IH; exact Hx.
Qed.

Lemma poly_eval_msb_linear : forall a b : list Z, forall x : Z,
  length a = length b ->
  Forall valid_byte a -> Forall valid_byte b -> valid_byte x ->
  poly_eval_msb (map2 gf_add a b) x = gf_add (poly_eval_msb a x) (poly_eval_msb b x).
Proof.
  induction a as [| ca ar IH]; intros [| cb br] x Hlen Ha Hb Hx; simpl in *; try discriminate.
  - reflexivity.
  - inversion Ha as [| ? ? Hca Har]; inversion Hb as [| ? ? Hcb Hbr]; subst.
    rewrite poly_eval_msb_cons;
      [| apply gf_add_bound; assumption | apply (Forall_map2 _ _ _ gf_add _ _ gf_add_bound); assumption | exact Hx].
    rewrite (poly_eval_msb_cons ca ar x Hca Har Hx).
    rewrite (poly_eval_msb_cons cb br x Hcb Hbr Hx).
    rewrite map2_length. replace (Nat.min (length ar) (length br)) with (length ar) by lia.
    replace (length br) with (length ar) by lia.
    rewrite (IH br x ltac:(lia) Har Hbr Hx).
    rewrite (gf_mul_distrib_r ca cb (gf_pow x (length ar)) Hca Hcb (gf_pow_bound x (length ar) Hx)).
    apply gf_add_interchange.
Qed.

Lemma poly_eval_msb_scale : forall cs : list Z, forall k x : Z,
  valid_byte k -> Forall valid_byte cs -> valid_byte x ->
  poly_eval_msb (map (gf_mul k) cs) x = gf_mul k (poly_eval_msb cs x).
Proof.
  induction cs as [| c rest IH]; intros k x Hk Hcs Hx; simpl.
  - symmetry. apply gf_mul_0_r; exact Hk.
  - inversion Hcs as [| ? ? Hc Hrest]; subst.
    rewrite poly_eval_msb_cons;
      [| apply gf_mul_bound; assumption | apply Forall_map_iff; eapply Forall_impl; [| exact Hrest]; intros y Hy; apply gf_mul_bound; assumption | exact Hx].
    rewrite (poly_eval_msb_cons c rest x Hc Hrest Hx).
    rewrite length_map.
    rewrite (IH k x Hk Hrest Hx).
    rewrite (gf_mul_distrib_l k _ _ Hk (gf_mul_bound c _ Hc (gf_pow_bound x (length rest) Hx)) (poly_eval_msb_bound rest x Hrest Hx)).
    rewrite (gf_mul_assoc k c (gf_pow x (length rest)) Hk Hc (gf_pow_bound x (length rest) Hx)).
    reflexivity.
Qed.

(** * Generator Polynomial Palindromicity and 32 Roots *)

Theorem rs_gen_poly_palindromic : rev rs_gen_poly = rs_gen_poly.
Proof. vm_compute. reflexivity. Qed.

Lemma rs_gen_poly_valid : Forall valid_byte rs_gen_poly.
Proof.
  unfold rs_gen_poly, valid_byte.
  repeat constructor; lia.
Qed.

Lemma rs_gen_low_valid : Forall valid_byte rs_gen_low.
Proof.
  unfold rs_gen_low. rewrite rs_gen_poly_palindromic.
  unfold rs_gen_poly, valid_byte; simpl.
  repeat constructor; lia.
Qed.

Lemma rs_gen_low_length : length rs_gen_low = 32%nat.
Proof. vm_compute. reflexivity. Qed.

(** The 32 consecutive CCSDS RS evaluation roots beta^{112+i} = alpha^{11*(112+i)}. *)
Definition rs_root (i : nat) : Z :=
  gf_pow_fast gf_beta ((112 + i) mod 255).

Lemma rs_root_eq_beta : forall i : nat,
  rs_root i = gf_pow gf_beta (112 + i).
Proof.
  intro i. unfold rs_root.
  assert (Hbv : valid_byte gf_beta) by (unfold gf_beta, valid_byte; lia).
  assert (Hbnz : gf_beta <> 0) by (unfold gf_beta; discriminate).
  rewrite gf_pow_fast_eq; [| exact Hbv].
  symmetry. apply gf_pow_mod_255; assumption.
Qed.

Lemma rs_root_eq_alpha : forall i : nat,
  rs_root i = gf_pow gf_alpha (11 * (112 + i)).
Proof.
  intro i. rewrite rs_root_eq_beta.
  rewrite <- gf_beta_eq.
  apply gf_pow_mul. unfold gf_alpha, valid_byte; lia.
Qed.

Lemma rs_root_bound : forall i : nat, valid_byte (rs_root i).
Proof.
  intro i. rewrite rs_root_eq_beta.
  apply gf_pow_bound. unfold gf_beta, valid_byte; lia.
Qed.

Theorem rs_gen_poly_roots : forall j : nat,
  (112 <= j < 144)%nat ->
  poly_eval_msb rs_gen_poly (gf_pow gf_alpha (11 * j)) = 0.
Proof.
  intros j Hj.
  assert (Hav : valid_byte gf_alpha) by (unfold gf_alpha, valid_byte; lia).
  assert (Hanz : gf_alpha <> 0) by (unfold gf_alpha; discriminate).
  rewrite (gf_pow_mod_255 gf_alpha (11 * j) Hav Hanz).
  rewrite <- (gf_pow_fast_eq gf_alpha ((11 * j) mod 255) Hav).
  assert (H : forallb (fun jj =>
    Z.eqb (poly_eval_msb rs_gen_poly (gf_pow_fast gf_alpha ((11 * jj) mod 255))) 0)
    (seq 112 32) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H.
  apply Z.eqb_eq, H. apply in_seq; lia.
Qed.

Lemma rs_gen_poly_root_i : forall i : nat,
  (i < 32)%nat -> poly_eval_msb rs_gen_poly (rs_root i) = 0.
Proof.
  intros i Hi. rewrite rs_root_eq_alpha.
  apply rs_gen_poly_roots. lia.
Qed.

(** * Systematic RS(255,223) Conventional and Dual-Basis Encoders *)

Definition rs_lfsr_step (parity : list Z) (sym : Z) : list Z :=
  let fb := gf_add sym (hd 0 parity) in
  map2 gf_add (tl parity ++ [0]) (map (gf_mul fb) rs_gen_low).

Definition rs_encode_conv_parity (msg : list Z) : list Z :=
  fold_left rs_lfsr_step msg (repeat 0 32).

Definition rs_encode_conv (msg : list Z) : list Z :=
  msg ++ rs_encode_conv_parity msg.

Definition rs_encode_dual_parity (msg : list Z) : list Z :=
  map conv_to_dual (rs_encode_conv_parity (map dual_to_conv msg)).

Definition rs_encode_dual (msg : list Z) : list Z :=
  msg ++ rs_encode_dual_parity msg.

Definition rs_syndromes (cw : list Z) : list Z :=
  map (fun i => poly_eval_msb cw (rs_root i)) (seq 0 32).

Definition all_zero_syndromes (cw : list Z) : Prop :=
  rs_syndromes cw = repeat 0 32.

Definition valid_codeword (cw : list Z) : Prop :=
  length cw = 255%nat /\ Forall valid_byte cw /\ all_zero_syndromes cw.

Lemma rs_lfsr_step_length : forall p : list Z, forall sym : Z,
  length p = 32%nat -> length (rs_lfsr_step p sym) = 32%nat.
Proof.
  intros p sym Hp. unfold rs_lfsr_step.
  rewrite map2_length, length_app, length_map, rs_gen_low_length.
  destruct p as [| p0 pr]; simpl in *; [discriminate | lia].
Qed.

Lemma rs_lfsr_step_valid : forall p : list Z, forall sym : Z,
  Forall valid_byte p -> valid_byte sym ->
  Forall valid_byte (rs_lfsr_step p sym).
Proof.
  intros p sym Hp Hsym. unfold rs_lfsr_step.
  assert (Hhd : valid_byte (hd 0 p)).
  { destruct p; simpl; [unfold valid_byte; lia | inversion Hp; assumption]. }
  assert (Htl : Forall valid_byte (tl p)).
  { destruct p; simpl; [constructor | inversion Hp; assumption]. }
  pose proof (gf_add_bound sym (hd 0 p) Hsym Hhd) as Hfb.
  apply (Forall_map2 _ _ _ gf_add _ _ gf_add_bound).
  - apply Forall_app_iff; split; [exact Htl | constructor; [unfold valid_byte; lia | constructor]].
  - apply Forall_map_iff. eapply Forall_impl; [| exact rs_gen_low_valid].
    intros g Hg. apply gf_mul_bound; assumption.
Qed.

Lemma fold_lfsr_length : forall msg p : list Z,
  length p = 32%nat -> length (fold_left rs_lfsr_step msg p) = 32%nat.
Proof.
  induction msg as [| s rest IH]; intros p Hp; simpl; [exact Hp |].
  apply IH, rs_lfsr_step_length; exact Hp.
Qed.

Lemma fold_lfsr_valid : forall msg p : list Z,
  Forall valid_byte msg -> Forall valid_byte p ->
  Forall valid_byte (fold_left rs_lfsr_step msg p).
Proof.
  induction msg as [| s rest IH]; intros p Hmsg Hp; simpl; [exact Hp |].
  inversion Hmsg; subst.
  apply IH; [assumption | apply rs_lfsr_step_valid; assumption].
Qed.

Lemma rs_encode_conv_parity_length : forall msg : list Z,
  length (rs_encode_conv_parity msg) = 32%nat.
Proof.
  intro msg. unfold rs_encode_conv_parity.
  apply fold_lfsr_length. rewrite repeat_length. reflexivity.
Qed.

Lemma rs_encode_conv_parity_valid : forall msg : list Z,
  Forall valid_byte msg -> Forall valid_byte (rs_encode_conv_parity msg).
Proof.
  intros msg Hmsg. unfold rs_encode_conv_parity.
  apply fold_lfsr_valid; [exact Hmsg | apply Forall_repeat; unfold valid_byte; lia].
Qed.

(** Key one-step algebraic invariant of the systematic LFSR at any root r of g(x). *)
Lemma rs_lfsr_step_eval_root : forall p : list Z, forall sym r : Z,
  length p = 32%nat -> Forall valid_byte p -> valid_byte sym -> valid_byte r ->
  poly_eval_msb rs_gen_poly r = 0 ->
  poly_eval_msb (rs_lfsr_step p sym) r =
  gf_add (gf_mul (poly_eval_msb p r) r) (gf_mul sym (gf_pow r 32)).
Proof.
  intros p sym r Hp Hpv Hsym Hr Hroot.
  destruct p as [| p0 pr]; simpl in Hp; [discriminate |].
  inversion Hpv as [| ? ? Hp0 Hpr]; subst.
  assert (Hpr_len : length pr = 31%nat) by lia.
  unfold rs_lfsr_step; cbn [hd tl].
  set (fb := gf_add sym p0).
  assert (Hfb : valid_byte fb) by (apply gf_add_bound; assumption).
  assert (Hlen_eq : length (pr ++ [0]) = length (map (gf_mul fb) rs_gen_low)).
  { rewrite length_app, length_map, rs_gen_low_length, Hpr_len; simpl; lia. }
  assert (Hpr0 : Forall valid_byte (pr ++ [0])).
  { apply Forall_app_iff; split; [exact Hpr | constructor; [unfold valid_byte; lia | constructor]]. }
  assert (Hglow_sc : Forall valid_byte (map (gf_mul fb) rs_gen_low)).
  { apply Forall_map_iff. eapply Forall_impl; [| exact rs_gen_low_valid].
    intros g Hg. apply gf_mul_bound; assumption. }
  rewrite (poly_eval_msb_linear _ _ r Hlen_eq Hpr0 Hglow_sc Hr).
  rewrite (poly_eval_msb_scale rs_gen_low fb r Hfb rs_gen_low_valid Hr).
  (* Evaluate poly_eval_msb rs_gen_low r = gf_pow r 32 from g(r) = 0 *)
  assert (Hglow_eval : poly_eval_msb rs_gen_low r = gf_pow r 32).
  { assert (Hgen_cons : rs_gen_poly = 1 :: rs_gen_low).
    { unfold rs_gen_low. rewrite rs_gen_poly_palindromic. reflexivity. }
    rewrite Hgen_cons in Hroot.
    rewrite poly_eval_msb_cons in Hroot; [| unfold valid_byte; lia | exact rs_gen_low_valid | exact Hr].
    rewrite rs_gen_low_length in Hroot.
    rewrite gf_mul_1_l in Hroot; [| apply gf_pow_bound; exact Hr].
    rewrite gf_add_eq_0 in Hroot. symmetry; exact Hroot. }
  rewrite Hglow_eval.
  (* Expand poly_eval_msb (p0 :: pr) r before evaluating [0] *)
  rewrite (poly_eval_msb_cons p0 pr r Hp0 Hpr Hr).
  rewrite Hpr_len.
  (* Evaluate poly_eval_msb (pr ++ [0]) r = gf_mul (poly_eval_msb pr r) r *)
  rewrite (poly_eval_msb_app pr [0] r Hpr ltac:(constructor; [unfold valid_byte; lia | constructor]) Hr).
  replace (length [0]) with 1%nat by reflexivity.
  replace (poly_eval_msb [0] r) with 0 by (unfold poly_eval_msb; simpl; rewrite (gf_mul_0_l r Hr), gf_add_0_l; reflexivity).
  replace (gf_pow r 1) with r by (simpl; symmetry; apply gf_mul_1_r; exact Hr).
  rewrite gf_add_0_r.
  pose proof (gf_pow_bound r 31 Hr) as Hr31.
  pose proof (gf_pow_bound r 32 Hr) as Hr32.
  pose proof (poly_eval_msb_bound pr r Hpr Hr) as Hpr_val.
  rewrite (gf_mul_distrib_r (gf_mul p0 (gf_pow r 31)) (poly_eval_msb pr r) r
    (gf_mul_bound p0 _ Hp0 Hr31) Hpr_val Hr).
  rewrite (gf_mul_assoc p0 (gf_pow r 31) r Hp0 Hr31 Hr).
  replace (gf_mul (gf_pow r 31) r) with (gf_pow r 32).
  2:{ rewrite (gf_pow_S r 31). apply gf_mul_comm; [exact Hr | exact Hr31]. }
  unfold fb.
  rewrite (gf_mul_distrib_r sym p0 (gf_pow r 32) Hsym Hp0 Hr32).
  rewrite (gf_add_comm (gf_mul p0 (gf_pow r 32)) (gf_mul (poly_eval_msb pr r) r)).
  rewrite gf_add_assoc. f_equal.
  apply gf_add_comm.
Qed.

Lemma fold_lfsr_eval_root : forall msg p : list Z, forall acc_eval r : Z,
  length p = 32%nat -> Forall valid_byte msg -> Forall valid_byte p ->
  valid_byte acc_eval -> valid_byte r ->
  poly_eval_msb rs_gen_poly r = 0 ->
  poly_eval_msb p r = gf_mul acc_eval (gf_pow r 32) ->
  poly_eval_msb (fold_left rs_lfsr_step msg p) r =
  gf_mul (poly_eval_horner acc_eval msg r) (gf_pow r 32).
Proof.
  induction msg as [| sym rest IH]; intros p acc_eval r Hp Hmsg Hpv Hacc Hr Hroot Hinv; cbn [fold_left poly_eval_horner].
  - exact Hinv.
  - inversion Hmsg as [| ? ? Hsym Hrest]; subst.
    apply IH; try assumption.
    + apply rs_lfsr_step_length; exact Hp.
    + apply rs_lfsr_step_valid; assumption.
    + apply gf_add_bound; [apply gf_mul_bound; assumption | exact Hsym].
    + rewrite (rs_lfsr_step_eval_root p sym r Hp Hpv Hsym Hr Hroot).
      rewrite Hinv.
      pose proof (gf_pow_bound r 32 Hr) as Hr32.
      rewrite (gf_mul_assoc acc_eval (gf_pow r 32) r Hacc Hr32 Hr).
      rewrite (gf_mul_comm (gf_pow r 32) r Hr32 Hr).
      rewrite <- (gf_mul_assoc acc_eval r (gf_pow r 32) Hacc Hr Hr32).
      symmetry. apply gf_mul_distrib_r; [apply gf_mul_bound; assumption | exact Hsym | exact Hr32].
Qed.

Lemma rs_encode_conv_zero_at_root : forall msg : list Z, forall r : Z,
  Forall valid_byte msg -> valid_byte r ->
  poly_eval_msb rs_gen_poly r = 0 ->
  poly_eval_msb (rs_encode_conv msg) r = 0.
Proof.
  intros msg r Hmsg Hr Hroot.
  unfold rs_encode_conv, rs_encode_conv_parity.
  pose proof (rs_encode_conv_parity_valid msg Hmsg) as Hpv.
  unfold rs_encode_conv_parity in Hpv.
  rewrite (poly_eval_msb_app msg _ r Hmsg Hpv Hr).
  rewrite fold_lfsr_length; [| rewrite repeat_length; reflexivity].
  rewrite (fold_lfsr_eval_root msg (repeat 0 32) 0 r).
  - unfold poly_eval_msb. apply gf_add_self.
  - rewrite repeat_length; reflexivity.
  - exact Hmsg.
  - apply Forall_repeat; unfold valid_byte; lia.
  - unfold valid_byte; lia.
  - exact Hr.
  - exact Hroot.
  - rewrite (poly_eval_msb_repeat_0 32 r Hr).
    symmetry. apply gf_mul_0_l, gf_pow_bound; exact Hr.
Qed.

(** Headline Universal Theorem: every systematic RS(255,223) codeword has all 32 syndromes = 0. *)
Theorem rs_encode_zero_syndromes : forall msg : list Z,
  length msg = 223%nat -> Forall valid_byte msg ->
  rs_syndromes (rs_encode_conv msg) = repeat 0 32.
Proof.
  intros msg _ Hmsg.
  unfold rs_syndromes.
  assert (Hgen : forall n start : nat, (start + n <= 32)%nat ->
    map (fun i => poly_eval_msb (rs_encode_conv msg) (rs_root i)) (seq start n) = repeat 0 n).
  { induction n as [| k IH]; intros start Hbd; simpl; [reflexivity |].
    rewrite (rs_encode_conv_zero_at_root msg (rs_root start) Hmsg (rs_root_bound start) (rs_gen_poly_root_i start ltac:(lia))).
    f_equal. apply IH; lia. }
  apply Hgen; lia.
Qed.

Theorem rs_encode_conv_valid_codeword : forall msg : list Z,
  length msg = 223%nat -> Forall valid_byte msg ->
  valid_codeword (rs_encode_conv msg).
Proof.
  intros msg Hlen Hmsg.
  unfold valid_codeword, all_zero_syndromes.
  split; [| split].
  - unfold rs_encode_conv. rewrite length_app, rs_encode_conv_parity_length, Hlen. reflexivity.
  - unfold rs_encode_conv. apply Forall_app_iff; split; [exact Hmsg | apply rs_encode_conv_parity_valid; exact Hmsg].
  - apply rs_encode_zero_syndromes; assumption.
Qed.

(** Universal Dual-Basis Encoder Equivalence. *)
Theorem rs_dual_encode_equiv : forall msg : list Z,
  Forall valid_byte msg ->
  rs_encode_dual msg = map conv_to_dual (rs_encode_conv (map dual_to_conv msg)).
Proof.
  intros msg Hmsg.
  unfold rs_encode_dual, rs_encode_conv, rs_encode_dual_parity.
  rewrite map_app. f_equal.
  rewrite map_map.
  induction msg as [| x xr IH]; simpl; [reflexivity |].
  inversion Hmsg as [| ? ? Hx Hxr]; subst.
  rewrite (conv_to_dual_dual_to_conv_id x Hx).
  f_equal. apply IH; exact Hxr.
Qed.

(** Linearity of syndrome evaluation (used for minimum distance and error decoding). *)
Lemma rs_syndromes_linear : forall a b : list Z,
  length a = length b ->
  Forall valid_byte a -> Forall valid_byte b ->
  rs_syndromes (map2 gf_add a b) = map2 gf_add (rs_syndromes a) (rs_syndromes b).
Proof.
  intros a b Hlen Ha Hb.
  unfold rs_syndromes.
  generalize (seq 0 32) as idxs.
  induction idxs as [| i rest IH]; simpl; [reflexivity |].
  rewrite (poly_eval_msb_linear a b (rs_root i) Hlen Ha Hb (rs_root_bound i)).
  f_equal. exact IH.
Qed.

Lemma rs_syndromes_repeat_0 : forall n : nat,
  rs_syndromes (repeat 0 n) = repeat 0 32.
Proof.
  intro n. unfold rs_syndromes.
  assert (Hgen : forall m start : nat,
    map (fun i => poly_eval_msb (repeat 0 n) (rs_root i)) (seq start m) = repeat 0 m).
  { induction m as [| k IH]; intro start; simpl; [reflexivity |].
    rewrite (poly_eval_msb_repeat_0 n (rs_root start) (rs_root_bound start)).
    f_equal. apply IH. }
  apply Hgen.
Qed.
