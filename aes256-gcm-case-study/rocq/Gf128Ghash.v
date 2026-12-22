(** * NIST SP 800-38D GF(2^128) Field Arithmetic, Constant-Time (hi, lo) Equivalence,
 *   GHASH Block-Append Linearity, and inc32 Preservation / Wraparound
 *
 * Formalizes GF(2^128) = F_2[t] / (t^128 + t^7 + t^2 + t + 1) in SP 800-38D
 * bit-reflected representation (where bit 127 - k is the coefficient of t^k,
 * the multiplicative identity 1 is 0x80000000000000000000000000000000, and the
 * reduction polynomial upper 64 bits are 0xE100000000000000 = 16212958658533785600).
 *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

(** Domain predicates and locked SP 800-38D constants. *)
Definition valid_u32  (x : Z) : Prop := 0 <= x < 2 ^ 32.
Definition valid_u64  (x : Z) : Prop := 0 <= x < 2 ^ 64.
Definition valid_u96  (x : Z) : Prop := 0 <= x < 2 ^ 96.
Definition valid_u128 (x : Z) : Prop := 0 <= x < 2 ^ 128.

Definition mask32  : Z := 0xFFFFFFFF.
Definition mask64  : Z := 0xFFFFFFFFFFFFFFFF.
Definition mask128 : Z := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF.

(** Locked GF(2^128) reduction constant matching C GCM_GF128_R_HI and check_spec_sync.py. *)
Definition gf128_R_hi : Z := 0xE100000000000000.
Definition gf128_R    : Z := Z.shiftl gf128_R_hi 64.
Definition gf128_one  : Z := 0x80000000000000000000000000000000.

(** Split 64-bit representation matching C gf128_t (zero __uint128_t). *)
Record gf128 : Type := mkGf128 {
  gf_hi : Z;
  gf_lo : Z
}.

Definition valid_gf128 (a : gf128) : Prop :=
  valid_u64 (gf_hi a) /\ valid_u64 (gf_lo a).

Definition gf128_to_Z (a : gf128) : Z :=
  Z.lor (Z.shiftl (gf_hi a) 64) (gf_lo a).

Definition Z_to_gf128 (x : Z) : gf128 :=
  mkGf128 (Z.land (Z.shiftr x 64) mask64) (Z.land x mask64).

(** Generic bit-width bounding lemmas. *)
Lemma valid_pow2_testbit_hi : forall k x n : Z,
  0 <= k -> 0 <= x < 2 ^ k -> k <= n -> Z.testbit x n = false.
Proof.
  intros k x n Hk [Hlo Hhi] Hn.
  destruct (Z.eq_dec x 0) as [-> | Hnz].
  - apply Z.bits_0.
  - apply Z.bits_above_log2; [exact Hlo |].
    assert (Hlog : Z.log2 x < k) by (apply Z.log2_lt_pow2; lia).
    lia.
Qed.

Lemma valid_pow2_from_bits : forall k x : Z,
  0 <= k -> 0 <= x ->
  (forall n : Z, k <= n -> Z.testbit x n = false) ->
  0 <= x < 2 ^ k.
Proof.
  intros k x Hk Hnonneg Hhi.
  split; [exact Hnonneg |].
  destruct (Z.eq_dec x 0) as [-> | Hnz].
  - apply Z.pow_pos_nonneg; lia.
  - assert (Hpos : 0 < x) by lia.
    assert (Hlt : Z.log2 x < k).
    { destruct (Z_lt_ge_dec (Z.log2 x) k) as [H | H]; [exact H |].
      pose proof (Z.bit_log2 x Hpos) as Hb.
      rewrite (Hhi (Z.log2 x) ltac:(lia)) in Hb. discriminate. }
    apply Z.log2_lt_pow2 in Hlt; [exact Hlt | exact Hpos].
Qed.

Lemma valid_u64_testbit_hi : forall x n : Z,
  valid_u64 x -> 64 <= n -> Z.testbit x n = false.
Proof. intros x n Hx Hn. apply (valid_pow2_testbit_hi 64); [lia | exact Hx | exact Hn]. Qed.

Lemma valid_u128_testbit_hi : forall x n : Z,
  valid_u128 x -> 128 <= n -> Z.testbit x n = false.
Proof. intros x n Hx Hn. apply (valid_pow2_testbit_hi 128); [lia | exact Hx | exact Hn]. Qed.

Lemma mask64_testbit : forall n : Z,
  0 <= n -> Z.testbit mask64 n = (n <? 64).
Proof.
  intros n Hn.
  change mask64 with (Z.ones 64).
  destruct (Z.ltb_spec n 64) as [Hlt | Hge].
  - apply Z.ones_spec_low; lia.
  - apply Z.ones_spec_high; lia.
Qed.

Lemma mask32_testbit : forall n : Z,
  0 <= n -> Z.testbit mask32 n = (n <? 32).
Proof.
  intros n Hn.
  change mask32 with (Z.ones 32).
  destruct (Z.ltb_spec n 32) as [Hlt | Hge].
  - apply Z.ones_spec_low; lia.
  - apply Z.ones_spec_high; lia.
Qed.

Lemma gf128_R_valid : valid_u128 gf128_R.
Proof. unfold valid_u128, gf128_R, gf128_R_hi. split; [vm_compute; discriminate | vm_compute; reflexivity]. Qed.

Lemma gf128_one_valid : valid_u128 gf128_one.
Proof. unfold valid_u128, gf128_one. split; [vm_compute; discriminate | vm_compute; reflexivity]. Qed.

Lemma gf128_one_eq_pow2 : gf128_one = 2 ^ 127.
Proof. vm_compute. reflexivity. Qed.

Lemma gf128_to_Z_valid : forall a : gf128,
  valid_gf128 a -> valid_u128 (gf128_to_Z a).
Proof.
  intros [hi lo] [Hhi Hlo].
  unfold gf128_to_Z, valid_u128; cbn [gf_hi gf_lo] in *.
  apply (valid_pow2_from_bits 128); [lia | |].
  - apply Z.lor_nonneg; split; [rewrite Z.shiftl_mul_pow2 by lia; unfold valid_u64 in Hhi; lia | unfold valid_u64 in Hlo; lia].
  - intros n Hn.
    rewrite Z.lor_spec, Z.shiftl_spec by lia.
    rewrite (valid_u64_testbit_hi hi (n - 64) Hhi ltac:(lia)).
    rewrite (valid_u64_testbit_hi lo n Hlo ltac:(lia)).
    reflexivity.
Qed.

Lemma gf128_to_Z_testbit : forall a : gf128, forall n : Z,
  valid_gf128 a -> 0 <= n ->
  Z.testbit (gf128_to_Z a) n =
  if n <? 64 then Z.testbit (gf_lo a) n else Z.testbit (gf_hi a) (n - 64).
Proof.
  intros [hi lo] n [Hhi Hlo] Hn.
  unfold gf128_to_Z; cbn [gf_hi gf_lo] in *.
  rewrite Z.lor_spec, Z.shiftl_spec by lia.
  destruct (Z.ltb_spec n 64) as [Hlt | Hge].
  - rewrite Z.testbit_neg_r by lia. reflexivity.
  - rewrite (valid_u64_testbit_hi lo n Hlo Hge), orb_false_r. reflexivity.
Qed.

Lemma Z_to_gf128_valid : forall x : Z, valid_gf128 (Z_to_gf128 x).
Proof.
  intros x. unfold valid_gf128, Z_to_gf128; cbn [gf_hi gf_lo].
  change mask64 with (Z.ones 64).
  rewrite !Z.land_ones by lia.
  split; unfold valid_u64; apply Z.mod_pos_bound; lia.
Qed.

Lemma gf128_to_Z_Z_to_gf128 : forall x : Z,
  valid_u128 x -> gf128_to_Z (Z_to_gf128 x) = x.
Proof.
  intros x Hx.
  apply Z.bits_inj'; intros n Hn.
  rewrite gf128_to_Z_testbit by (try apply Z_to_gf128_valid; exact Hn).
  unfold Z_to_gf128; cbn [gf_hi gf_lo].
  destruct (Z.ltb_spec n 64) as [Hlt | Hge].
  - rewrite Z.land_spec, mask64_testbit by lia.
    destruct (Z.ltb_spec n 64); [apply andb_true_r | lia].
  - rewrite Z.land_spec, Z.shiftr_spec, mask64_testbit by lia.
    replace (n - 64 + 64) with n by lia.
    destruct (Z.ltb_spec (n - 64) 64) as [Hlt2 | Hge2].
    + apply andb_true_r.
    + rewrite andb_false_r. symmetry. apply (valid_u128_testbit_hi x n Hx); lia.
Qed.

(** * GF(2^128) Addition and Reflected Multiplication (SP 800-38D Algorithm 1) *)

Definition gf128_add (a b : Z) : Z := Z.lxor a b.

Lemma gf128_add_valid : forall a b : Z,
  valid_u128 a -> valid_u128 b -> valid_u128 (gf128_add a b).
Proof.
  intros a b Ha Hb. unfold gf128_add, valid_u128 in *.
  apply (valid_pow2_from_bits 128); [lia | apply Z.lxor_nonneg; lia |].
  intros n Hn. rewrite Z.lxor_spec, (valid_u128_testbit_hi a n Ha Hn), (valid_u128_testbit_hi b n Hb Hn).
  reflexivity.
Qed.

Theorem gf128_add_comm : forall a b : Z, gf128_add a b = gf128_add b a.
Proof. intros a b. unfold gf128_add. apply Z.lxor_comm. Qed.

Theorem gf128_add_assoc : forall a b c : Z,
  gf128_add (gf128_add a b) c = gf128_add a (gf128_add b c).
Proof. intros a b c. unfold gf128_add. apply Z.lxor_assoc. Qed.

Lemma lxor_interchange : forall a b c d : Z,
  Z.lxor (Z.lxor a b) (Z.lxor c d) = Z.lxor (Z.lxor a c) (Z.lxor b d).
Proof.
  intros a b c d.
  rewrite !Z.lxor_assoc. f_equal.
  rewrite <- !Z.lxor_assoc. f_equal.
  apply Z.lxor_comm.
Qed.

Lemma lxor_cancel_l : forall v a b : Z,
  Z.lxor (Z.lxor v a) (Z.lxor v b) = Z.lxor a b.
Proof.
  intros v a b.
  rewrite lxor_interchange, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity.
Qed.

(** Multiplication by t modulo t^128 + t^7 + t^2 + t + 1 in reflected order. *)
Definition gf128_step_v (v : Z) : Z :=
  Z.lxor (Z.shiftr v 1) (if Z.testbit v 0 then gf128_R else 0).

Lemma gf128_step_v_0 : gf128_step_v 0 = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma gf128_step_v_valid : forall v : Z,
  valid_u128 v -> valid_u128 (gf128_step_v v).
Proof.
  intros v Hv. unfold gf128_step_v.
  apply gf128_add_valid.
  - apply (valid_pow2_from_bits 128); [lia | apply Z.shiftr_nonneg; unfold valid_u128 in Hv; lia |].
    intros n Hn. rewrite Z.shiftr_spec by lia. apply (valid_u128_testbit_hi v (n + 1) Hv ltac:(lia)).
  - destruct (Z.testbit v 0); [exact gf128_R_valid | unfold valid_u128; lia].
Qed.

Lemma gf128_step_v_lxor : forall a b : Z,
  gf128_step_v (Z.lxor a b) = Z.lxor (gf128_step_v a) (gf128_step_v b).
Proof.
  intros a b.
  apply Z.bits_inj'; intros k Hk.
  unfold gf128_step_v.
  rewrite !Z.lxor_spec, !Z.shiftr_spec by lia.
  rewrite !Z.lxor_spec.
  destruct (Z.testbit a 0), (Z.testbit b 0); simpl;
    rewrite ?Z.bits_0;
    destruct (Z.testbit a (k + 1)), (Z.testbit b (k + 1)), (Z.testbit gf128_R k); reflexivity.
Qed.

Fixpoint gf128_mul_loop (n : nat) (x v z : Z) : Z :=
  match n with
  | O => z
  | S n' =>
      let z' := if Z.testbit x (Z.of_nat n') then Z.lxor z v else z in
      let v' := gf128_step_v v in
      gf128_mul_loop n' x v' z'
  end.

Definition gf128_mul (x y : Z) : Z :=
  gf128_mul_loop 128 x y 0.

Lemma gf128_mul_loop_valid : forall n x v z,
  valid_u128 v -> valid_u128 z -> valid_u128 (gf128_mul_loop n x v z).
Proof.
  induction n as [| n' IH]; intros x v z Hv Hz; simpl.
  - exact Hz.
  - apply IH; [apply gf128_step_v_valid; exact Hv |].
    destruct (Z.testbit x (Z.of_nat n')); [apply gf128_add_valid; assumption | exact Hz].
Qed.

Theorem gf128_mul_valid : forall x y : Z,
  valid_u128 y -> valid_u128 (gf128_mul x y).
Proof.
  intros x y Hy. unfold gf128_mul.
  apply gf128_mul_loop_valid; [exact Hy | unfold valid_u128; lia].
Qed.

Lemma gf128_mul_loop_acc : forall n x v z,
  gf128_mul_loop n x v z = Z.lxor z (gf128_mul_loop n x v 0).
Proof.
  induction n as [| n' IH]; intros x v z; simpl.
  - rewrite Z.lxor_0_r. reflexivity.
  - destruct (Z.testbit x (Z.of_nat n')).
    + rewrite ?Z.lxor_0_l, IH, (IH x (gf128_step_v v) v), Z.lxor_assoc. reflexivity.
    + rewrite IH. reflexivity.
Qed.

Lemma gf128_mul_loop_0_r : forall n x,
  gf128_mul_loop n x 0 0 = 0.
Proof.
  induction n as [| n' IH]; intro x; simpl.
  - reflexivity.
  - rewrite gf128_step_v_0, ?Z.lxor_0_r.
    destruct (Z.testbit x (Z.of_nat n')); apply IH.
Qed.

Lemma gf128_mul_loop_zero_bits : forall n x v,
  (forall j : nat, (j < n)%nat -> Z.testbit x (Z.of_nat j) = false) ->
  gf128_mul_loop n x v 0 = 0.
Proof.
  induction n as [| n' IH]; intros x v Hz; simpl.
  - reflexivity.
  - rewrite (Hz n' ltac:(lia)).
    apply IH; intros j Hj; apply Hz; lia.
Qed.

Theorem gf128_mul_0_l : forall y : Z, gf128_mul 0 y = 0.
Proof.
  intro y. unfold gf128_mul.
  apply gf128_mul_loop_zero_bits; intros j _; apply Z.bits_0.
Qed.

Theorem gf128_mul_0_r : forall x : Z, gf128_mul x 0 = 0.
Proof. intro x. unfold gf128_mul. apply gf128_mul_loop_0_r. Qed.

Lemma gf128_mul_loop_distrib_r : forall n x1 x2 v,
  gf128_mul_loop n (Z.lxor x1 x2) v 0 =
  Z.lxor (gf128_mul_loop n x1 v 0) (gf128_mul_loop n x2 v 0).
Proof.
  induction n as [| n' IH]; intros x1 x2 v; simpl.
  - reflexivity.
  - rewrite Z.lxor_spec.
    destruct (Z.testbit x1 (Z.of_nat n')), (Z.testbit x2 (Z.of_nat n')); simpl.
    + rewrite ?Z.lxor_0_l, (gf128_mul_loop_acc n' x1), (gf128_mul_loop_acc n' x2).
      rewrite lxor_cancel_l. apply IH.
    + rewrite ?Z.lxor_0_l, (gf128_mul_loop_acc n' (Z.lxor x1 x2)), (gf128_mul_loop_acc n' x1).
      rewrite IH, Z.lxor_assoc. reflexivity.
    + rewrite ?Z.lxor_0_l, (gf128_mul_loop_acc n' (Z.lxor x1 x2)), (gf128_mul_loop_acc n' x2).
      rewrite IH, Z.lxor_comm, Z.lxor_assoc, (Z.lxor_comm _ v), <- Z.lxor_assoc.
      f_equal; apply Z.lxor_comm.
    + apply IH.
Qed.

Lemma gf128_mul_loop_distrib_l : forall n x v1 v2,
  gf128_mul_loop n x (Z.lxor v1 v2) 0 =
  Z.lxor (gf128_mul_loop n x v1 0) (gf128_mul_loop n x v2 0).
Proof.
  induction n as [| n' IH]; intros x v1 v2; simpl.
  - reflexivity.
  - rewrite gf128_step_v_lxor.
    destruct (Z.testbit x (Z.of_nat n')).
    + rewrite ?Z.lxor_0_l, (gf128_mul_loop_acc n' x (Z.lxor _ _)),
              (gf128_mul_loop_acc n' x (gf128_step_v v1)),
              (gf128_mul_loop_acc n' x (gf128_step_v v2)).
      rewrite IH, lxor_interchange. reflexivity.
    + apply IH.
Qed.

Theorem gf128_mul_distrib_r : forall a b c : Z,
  gf128_mul (gf128_add a b) c = gf128_add (gf128_mul a c) (gf128_mul b c).
Proof. intros a b c. unfold gf128_mul, gf128_add. apply gf128_mul_loop_distrib_r. Qed.

Theorem gf128_mul_distrib_l : forall a b c : Z,
  gf128_mul a (gf128_add b c) = gf128_add (gf128_mul a b) (gf128_mul a c).
Proof. intros a b c. unfold gf128_mul, gf128_add. apply gf128_mul_loop_distrib_l. Qed.

Lemma gf128_step_v_mul_loop : forall n x v,
  gf128_step_v (gf128_mul_loop n x v 0) = gf128_mul_loop n x (gf128_step_v v) 0.
Proof.
  induction n as [| n' IH]; intros x v; simpl.
  - exact gf128_step_v_0.
  - destruct (Z.testbit x (Z.of_nat n')).
    + rewrite ?Z.lxor_0_l, gf128_mul_loop_acc, gf128_step_v_lxor, IH, <- gf128_mul_loop_acc.
      reflexivity.
    + apply IH.
Qed.

Lemma iter_S_r : forall (A : Type) (f : A -> A) (n : nat) (x : A),
  Nat.iter (S n) f x = Nat.iter n f (f x).
Proof.
  intros A f n. induction n as [| n' IH]; intro x; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma iter_add : forall (A : Type) (f : A -> A) (m n : nat) (x : A),
  Nat.iter (m + n) f x = Nat.iter m f (Nat.iter n f x).
Proof.
  intros A f m. induction m as [| m' IH]; intros n x; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma gf128_iter_step_v_mul : forall k x y,
  Nat.iter k gf128_step_v (gf128_mul x y) = gf128_mul x (Nat.iter k gf128_step_v y).
Proof.
  induction k as [| k' IH]; intros x y; simpl.
  - reflexivity.
  - rewrite IH. unfold gf128_mul. apply gf128_step_v_mul_loop.
Qed.

Lemma gf128_mul_loop_pow2 : forall n k v,
  (k < n)%nat ->
  gf128_mul_loop n (2 ^ Z.of_nat k) v 0 = Nat.iter (n - 1 - k) gf128_step_v v.
Proof.
  induction n as [| n' IH]; intros k v Hlt; [lia |].
  simpl.
  destruct (Nat.eq_dec k n') as [-> | Hne].
  - rewrite Z.pow2_bits_true by lia.
    rewrite ?Z.lxor_0_l, gf128_mul_loop_acc.
    rewrite gf128_mul_loop_zero_bits by (intros j Hj; apply Z.pow2_bits_false; lia).
    rewrite Z.lxor_0_r.
    replace (n' - 0 - n')%nat with 0%nat by lia. reflexivity.
  - rewrite Z.pow2_bits_false by lia.
    rewrite IH by lia.
    replace (n' - 0 - k)%nat with (S (n' - 1 - k))%nat by lia.
    symmetry. apply iter_S_r.
Qed.

Lemma gf128_mul_pow2_l : forall k y,
  (k < 128)%nat ->
  gf128_mul (2 ^ Z.of_nat k) y = Nat.iter (127 - k) gf128_step_v y.
Proof.
  intros k y Hk. unfold gf128_mul.
  rewrite gf128_mul_loop_pow2 by lia. reflexivity.
Qed.

Theorem gf128_mul_one_l : forall y : Z, gf128_mul gf128_one y = y.
Proof.
  intro y. rewrite gf128_one_eq_pow2.
  change 127 with (Z.of_nat 127).
  rewrite gf128_mul_pow2_l by lia.
  reflexivity.
Qed.

Lemma gf128_iter_step_v_one : forall i : nat,
  (i < 128)%nat ->
  Nat.iter i gf128_step_v gf128_one = 2 ^ Z.of_nat (127 - i).
Proof.
  induction i as [| i' IH]; intro Hi.
  - simpl. exact gf128_one_eq_pow2.
  - simpl Nat.iter. rewrite IH by lia.
    unfold gf128_step_v.
    rewrite Z.pow2_bits_false by lia.
    rewrite Z.lxor_0_r.
    rewrite Z.shiftr_div_pow2 by lia.
    rewrite <- Z.pow_sub_r by lia.
    f_equal; lia.
Qed.

Lemma gf128_mul_comm_basis : forall i j : nat,
  (i < 128)%nat -> (j < 128)%nat ->
  gf128_mul (2 ^ Z.of_nat i) (2 ^ Z.of_nat j) =
  gf128_mul (2 ^ Z.of_nat j) (2 ^ Z.of_nat i).
Proof.
  intros i j Hi Hj.
  rewrite !gf128_mul_pow2_l by lia.
  replace j with (127 - (127 - j))%nat at 1 by lia.
  replace i with (127 - (127 - i))%nat at 2 by lia.
  rewrite <- (gf128_iter_step_v_one (127 - j) ltac:(lia)).
  rewrite <- (gf128_iter_step_v_one (127 - i) ltac:(lia)).
  rewrite <- !iter_add.
  replace ((127 - i) + (127 - j))%nat with ((127 - j) + (127 - i))%nat by lia.
  reflexivity.
Qed.

(** Symbolic 128-bit F_2-basis induction principle (zero enumeration blowup). *)
Lemma bits_induction_aux : forall (P : Z -> Prop),
  P 0 ->
  (forall k : nat, (k < 128)%nat -> P (2 ^ Z.of_nat k)) ->
  (forall a b : Z, valid_u128 a -> valid_u128 b -> P a -> P b -> P (Z.lxor a b)) ->
  forall (n : nat) (x : Z), (n <= 128)%nat -> 0 <= x < 2 ^ Z.of_nat n -> P x.
Proof.
  intros P H0 Hbit Hxor n.
  induction n as [| n' IH]; intros x Hn Hx.
  - simpl in Hx. replace x with 0 by lia. exact H0.
  - set (lo := Z.land x (Z.ones (Z.of_nat n'))).
    set (hi := if Z.testbit x (Z.of_nat n') then 2 ^ Z.of_nat n' else 0).
    assert (Heq : x = Z.lxor lo hi).
    { apply Z.bits_inj'; intros b Hb.
      rewrite Z.lxor_spec. unfold lo, hi.
      rewrite Z.land_spec.
      destruct (Z.ltb_spec b (Z.of_nat n')) as [Hlt | Hge].
      - rewrite Z.ones_spec_low by lia. rewrite andb_true_r.
        destruct (Z.testbit x (Z.of_nat n')).
        + rewrite Z.pow2_bits_false by lia. symmetry; apply xorb_false_r.
        + rewrite Z.bits_0. symmetry; apply xorb_false_r.
      - rewrite Z.ones_spec_high by lia. rewrite andb_false_r, xorb_false_l.
        destruct (Z.eq_dec b (Z.of_nat n')) as [-> | Hne].
        + destruct (Z.testbit x (Z.of_nat n')).
          * symmetry. apply Z.pow2_bits_true; lia.
          * symmetry. apply Z.bits_0.
        + rewrite (valid_pow2_testbit_hi (Z.of_nat (S n')) x b ltac:(lia) Hx ltac:(lia)).
          destruct (Z.testbit x (Z.of_nat n')).
          * symmetry. apply Z.pow2_bits_false; lia.
          * symmetry. apply Z.bits_0. }
    assert (Hlo_lt : 0 <= lo < 2 ^ Z.of_nat n').
    { unfold lo. rewrite Z.land_ones by lia. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia. }
    assert (Hpow_le : 2 ^ Z.of_nat n' <= 2 ^ 128) by (apply Z.pow_le_mono_r; lia).
    assert (Hlo_u128 : valid_u128 lo) by (unfold valid_u128; lia).
    assert (Hhi_u128 : valid_u128 hi).
    { unfold hi, valid_u128. destruct (Z.testbit x (Z.of_nat n')).
      - split; [apply Z.pow_nonneg; lia | apply Z.pow_lt_mono_r; lia].
      - lia. }
    rewrite Heq. apply Hxor; [exact Hlo_u128 | exact Hhi_u128 | |].
    + apply IH; [lia | exact Hlo_lt].
    + unfold hi. destruct (Z.testbit x (Z.of_nat n')); [apply Hbit; lia | exact H0].
Qed.

Lemma bits_induction : forall (P : Z -> Prop),
  P 0 ->
  (forall k : nat, (k < 128)%nat -> P (2 ^ Z.of_nat k)) ->
  (forall a b : Z, valid_u128 a -> valid_u128 b -> P a -> P b -> P (Z.lxor a b)) ->
  forall x : Z, valid_u128 x -> P x.
Proof.
  intros P H0 Hbit Hxor x Hx.
  apply (bits_induction_aux P H0 Hbit Hxor 128 x ltac:(lia)).
  exact Hx.
Qed.

Theorem gf128_mul_comm : forall x y : Z,
  valid_u128 x -> valid_u128 y -> gf128_mul x y = gf128_mul y x.
Proof.
  intros x y Hx Hy.
  revert y Hy.
  apply (bits_induction (fun a => forall b, valid_u128 b -> gf128_mul a b = gf128_mul b a));
    [| | | exact Hx].
  - intros b _. rewrite gf128_mul_0_l, gf128_mul_0_r. reflexivity.
  - intros i Hi b Hb.
    apply (bits_induction (fun c => gf128_mul (2 ^ Z.of_nat i) c = gf128_mul c (2 ^ Z.of_nat i)));
      [| | | exact Hb].
    + rewrite gf128_mul_0_l, gf128_mul_0_r. reflexivity.
    + intros j Hj. apply gf128_mul_comm_basis; assumption.
    + intros c1 c2 _ _ IH1 IH2.
      change Z.lxor with gf128_add.
      rewrite gf128_mul_distrib_l, gf128_mul_distrib_r, IH1, IH2. reflexivity.
  - intros a1 a2 _ _ IH1 IH2 b Hb.
    change Z.lxor with gf128_add.
    rewrite gf128_mul_distrib_r, gf128_mul_distrib_l, (IH1 b Hb), (IH2 b Hb). reflexivity.
Qed.

Theorem gf128_mul_one_r : forall x : Z,
  valid_u128 x -> gf128_mul x gf128_one = x.
Proof.
  intros x Hx. rewrite gf128_mul_comm; [apply gf128_mul_one_l | exact Hx | exact gf128_one_valid].
Qed.

Theorem gf128_mul_assoc : forall a b c : Z,
  valid_u128 a -> valid_u128 b -> valid_u128 c ->
  gf128_mul (gf128_mul a b) c = gf128_mul a (gf128_mul b c).
Proof.
  intros a b c Ha Hb Hc.
  apply (bits_induction (fun x => gf128_mul (gf128_mul x b) c = gf128_mul x (gf128_mul b c)));
    [| | | exact Ha].
  - rewrite !gf128_mul_0_l. reflexivity.
  - intros i Hi.
    rewrite !gf128_mul_pow2_l by lia.
    assert (Hiter_b : valid_u128 (Nat.iter (127 - i) gf128_step_v b)).
    { clear Hi. induction (127 - i)%nat as [| m IH]; [exact Hb | simpl; apply gf128_step_v_valid; exact IH]. }
    rewrite (gf128_mul_comm _ c Hiter_b Hc).
    rewrite <- gf128_iter_step_v_mul.
    rewrite (gf128_mul_comm c b Hc Hb).
    reflexivity.
  - intros x1 x2 _ _ IH1 IH2.
    change Z.lxor with gf128_add.
    rewrite !gf128_mul_distrib_r, IH1, IH2. reflexivity.
Qed.

(** * Equivalence with Textbook Carryless Polynomial Multiplication mod (t^128 + t^7 + t^2 + t + 1) *)

Fixpoint poly_reflect_aux (n : nat) (x : Z) : Z :=
  match n with
  | O => 0
  | S n' =>
      Z.lor (if Z.testbit x (Z.of_nat (127 - n')) then Z.shiftl 1 (Z.of_nat n') else 0)
            (poly_reflect_aux n' x)
  end.

Definition poly_reflect128 (x : Z) : Z := poly_reflect_aux 128 x.

Lemma poly_reflect_aux_nonneg : forall n x, 0 <= poly_reflect_aux n x.
Proof.
  induction n as [| n' IH]; intro x; simpl; [lia |].
  apply Z.lor_nonneg; split; [destruct (Z.testbit x _); [rewrite Z.shiftl_mul_pow2, Z.mul_1_l by lia; apply Z.pow_nonneg; lia | lia] | apply IH].
Qed.

Lemma poly_reflect_aux_testbit : forall n x k,
  (n <= 128)%nat -> 0 <= k ->
  Z.testbit (poly_reflect_aux n x) k =
  if k <? Z.of_nat n then Z.testbit x (127 - k) else false.
Proof.
  induction n as [| n' IH]; intros x k Hn Hk; cbn [poly_reflect_aux].
  - destruct (Z.ltb_spec k (Z.of_nat 0)); [lia | apply Z.bits_0].
  - rewrite Z.lor_spec, IH by lia.
    destruct (Z.eq_dec k (Z.of_nat n')) as [-> | Hne].
    + destruct (Z.ltb_spec (Z.of_nat n') (Z.of_nat n')); [lia |].
      destruct (Z.ltb_spec (Z.of_nat n') (Z.of_nat (S n'))); [| lia].
      rewrite orb_false_r.
      replace (Z.of_nat (127 - n')) with (127 - Z.of_nat n') by lia.
      destruct (Z.testbit x (127 - Z.of_nat n')).
      * rewrite Z.shiftl_spec, Z.sub_diag by lia. reflexivity.
      * apply Z.bits_0.
    + assert (Hhi0 : Z.testbit (if Z.testbit x (Z.of_nat (127 - n')) then Z.shiftl 1 (Z.of_nat n') else 0) k = false).
      { destruct (Z.testbit x _); [| apply Z.bits_0].
        rewrite Z.shiftl_spec by lia.
        destruct (Z.ltb_spec (k - Z.of_nat n') 0) as [Hneg | Hnonneg].
        - apply Z.testbit_neg_r; exact Hneg.
        - change 1 with (2 ^ 0). apply Z.pow2_bits_false; lia. }
      rewrite Hhi0, orb_false_l.
      destruct (Z.ltb_spec k (Z.of_nat n')), (Z.ltb_spec k (Z.of_nat (S n'))); try lia; reflexivity.
Qed.

Lemma poly_reflect128_testbit : forall x k,
  0 <= k ->
  Z.testbit (poly_reflect128 x) k = if k <? 128 then Z.testbit x (127 - k) else false.
Proof.
  intros x k Hk. unfold poly_reflect128.
  apply poly_reflect_aux_testbit; lia.
Qed.

Lemma poly_reflect128_valid : forall x : Z, valid_u128 (poly_reflect128 x).
Proof.
  intro x. apply (valid_pow2_from_bits 128); [lia | apply poly_reflect_aux_nonneg |].
  intros n Hn. rewrite poly_reflect128_testbit by lia.
  destruct (Z.ltb_spec n 128); [lia | reflexivity].
Qed.

Lemma poly_reflect128_lxor : forall a b : Z,
  poly_reflect128 (Z.lxor a b) = Z.lxor (poly_reflect128 a) (poly_reflect128 b).
Proof.
  intros a b. apply Z.bits_inj'; intros k Hk.
  rewrite Z.lxor_spec, !poly_reflect128_testbit by lia.
  destruct (Z.ltb_spec k 128); [apply Z.lxor_spec | reflexivity].
Qed.

Lemma poly_reflect128_0 : poly_reflect128 0 = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma poly_reflect128_pow2 : forall k : nat,
  (k < 128)%nat ->
  poly_reflect128 (2 ^ Z.of_nat k) = 2 ^ Z.of_nat (127 - k).
Proof.
  intros k Hk. apply Z.bits_inj'; intros b Hb.
  rewrite poly_reflect128_testbit by lia.
  replace (Z.of_nat (127 - k)) with (127 - Z.of_nat k) by lia.
  destruct (Z.ltb_spec b 128) as [Hlt | Hge].
  - destruct (Z.eq_dec (127 - b) (Z.of_nat k)) as [Heq | Hne].
    + rewrite Heq, Z.pow2_bits_true by lia.
      replace b with (127 - Z.of_nat k) by lia.
      rewrite Z.pow2_bits_true by lia. reflexivity.
    + rewrite Z.pow2_bits_false by lia.
      rewrite Z.pow2_bits_false by lia. reflexivity.
  - symmetry. apply Z.pow2_bits_false; lia.
Qed.

Fixpoint poly_clmul_aux (n : nat) (a b : Z) : Z :=
  match n with
  | O => 0
  | S n' =>
      let rest := poly_clmul_aux n' a b in
      if Z.testbit a (Z.of_nat n') then Z.lxor rest (Z.shiftl b (Z.of_nat n')) else rest
  end.

Definition poly_clmul (a b : Z) : Z := poly_clmul_aux 128 a b.

Lemma poly_clmul_aux_lxor_l : forall n a1 a2 b,
  poly_clmul_aux n (Z.lxor a1 a2) b = Z.lxor (poly_clmul_aux n a1 b) (poly_clmul_aux n a2 b).
Proof.
  induction n as [| n' IH]; intros a1 a2 b; simpl; [reflexivity |].
  rewrite Z.lxor_spec, IH.
  destruct (Z.testbit a1 (Z.of_nat n')), (Z.testbit a2 (Z.of_nat n')); simpl.
  - rewrite lxor_interchange, Z.lxor_nilpotent, Z.lxor_0_r. reflexivity.
  - rewrite !Z.lxor_assoc. f_equal. apply Z.lxor_comm.
  - rewrite Z.lxor_assoc. reflexivity.
  - reflexivity.
Qed.

Lemma poly_clmul_aux_0_l : forall n b, poly_clmul_aux n 0 b = 0.
Proof.
  induction n as [| n' IH]; intro b; simpl; [reflexivity | rewrite Z.bits_0; apply IH].
Qed.

Lemma poly_clmul_aux_zero_bits : forall n a b,
  (forall j : nat, (j < n)%nat -> Z.testbit a (Z.of_nat j) = false) ->
  poly_clmul_aux n a b = 0.
Proof.
  induction n as [| n' IH]; intros a b Hz; simpl; [reflexivity |].
  rewrite (Hz n' ltac:(lia)). apply IH; intros j Hj; apply Hz; lia.
Qed.

Lemma poly_clmul_pow2_l : forall k b,
  (k < 128)%nat ->
  poly_clmul (2 ^ Z.of_nat k) b = Z.shiftl b (Z.of_nat k).
Proof.
  intros k b Hk. unfold poly_clmul.
  assert (Hgen : forall n, (k < n)%nat -> poly_clmul_aux n (2 ^ Z.of_nat k) b = Z.shiftl b (Z.of_nat k)).
  { induction n as [| n' IH]; intro Hlt; [lia | simpl].
    destruct (Nat.eq_dec k n') as [-> | Hne].
    - rewrite Z.pow2_bits_true by lia.
      rewrite poly_clmul_aux_zero_bits by (intros j Hj; apply Z.pow2_bits_false; lia).
      apply Z.lxor_0_l.
    - rewrite Z.pow2_bits_false by lia. apply IH; lia. }
  apply Hgen; exact Hk.
Qed.

(** Irreducible polynomial P(t) = t^128 + t^7 + t^2 + t + 1. *)
Definition gcm_poly_mod : Z := 0x100000000000000000000000000000087.

Fixpoint poly_mod_aux (steps : nat) (p : Z) : Z :=
  match steps with
  | O => p
  | S s =>
      let deg := 128 + Z.of_nat s in
      let p' := if Z.testbit p deg then Z.lxor p (Z.shiftl gcm_poly_mod (Z.of_nat s)) else p in
      poly_mod_aux s p'
  end.

Definition poly_mod_gcm (p : Z) : Z := poly_mod_aux 128 p.

Definition gf128_mul_poly (x y : Z) : Z :=
  poly_reflect128 (poly_mod_gcm (poly_clmul (poly_reflect128 x) (poly_reflect128 y))).

Lemma poly_mod_aux_lxor : forall s p q,
  poly_mod_aux s (Z.lxor p q) = Z.lxor (poly_mod_aux s p) (poly_mod_aux s q).
Proof.
  induction s as [| s' IH]; intros p q; cbn [poly_mod_aux]; [reflexivity |].
  rewrite Z.lxor_spec.
  destruct (Z.testbit p (128 + Z.of_nat s')), (Z.testbit q (128 + Z.of_nat s')); cbn [xorb].
  - rewrite <- IH. f_equal. symmetry. rewrite lxor_interchange, Z.lxor_nilpotent, Z.lxor_0_r. reflexivity.
  - rewrite <- IH. f_equal. rewrite !Z.lxor_assoc. f_equal. apply Z.lxor_comm.
  - rewrite <- IH. f_equal. apply Z.lxor_assoc.
  - apply IH.
Qed.

Lemma poly_mod_aux_0 : forall s, poly_mod_aux s 0 = 0.
Proof.
  induction s as [| s' IH]; cbn [poly_mod_aux]; [reflexivity | rewrite Z.bits_0; exact IH].
Qed.

Lemma poly_mod_aux_id_small : forall s p,
  valid_u128 p -> poly_mod_aux s p = p.
Proof.
  induction s as [| s' IH]; intros p Hp; cbn [poly_mod_aux]; [reflexivity |].
  rewrite (valid_u128_testbit_hi p (128 + Z.of_nat s') Hp ltac:(lia)).
  apply IH; exact Hp.
Qed.

Lemma poly_mod_aux_shift1 : forall s p,
  poly_mod_aux (S s) (Z.shiftl p 1) = poly_mod_aux 1 (Z.shiftl (poly_mod_aux s p) 1).
Proof.
  induction s as [| s' IH]; intro p; [reflexivity |].
  change (poly_mod_aux (S (S s')) (Z.shiftl p 1)) with
    (poly_mod_aux (S s')
      (if Z.testbit (Z.shiftl p 1) (128 + Z.of_nat (S s'))
       then Z.lxor (Z.shiftl p 1) (Z.shiftl gcm_poly_mod (Z.of_nat (S s')))
       else Z.shiftl p 1)).
  change (poly_mod_aux (S s') p) with
    (poly_mod_aux s'
      (if Z.testbit p (128 + Z.of_nat s')
       then Z.lxor p (Z.shiftl gcm_poly_mod (Z.of_nat s'))
       else p)).
  rewrite Z.shiftl_spec by lia.
  replace (128 + Z.of_nat (S s') - 1) with (128 + Z.of_nat s') by lia.
  destruct (Z.testbit p (128 + Z.of_nat s')).
  - assert (Hsh : Z.lxor (Z.shiftl p 1) (Z.shiftl gcm_poly_mod (Z.of_nat (S s'))) =
                  Z.shiftl (Z.lxor p (Z.shiftl gcm_poly_mod (Z.of_nat s'))) 1).
    { apply Z.bits_inj'; intros k Hk.
      rewrite Z.lxor_spec, !Z.shiftl_spec by lia.
      destruct (Z.ltb_spec (k - 1) 0) as [Hneg | Hnonneg].
      - rewrite !Z.testbit_neg_r by lia. reflexivity.
      - rewrite Z.lxor_spec, Z.shiftl_spec by lia.
        replace (k - 1 - Z.of_nat s') with (k - Z.of_nat (S s')) by lia. reflexivity. }
    rewrite Hsh. apply IH.
  - apply IH.
Qed.

Lemma poly_mod_aux_extra_step : forall s p,
  Z.testbit p (128 + Z.of_nat s) = false ->
  poly_mod_aux (S s) p = poly_mod_aux s p.
Proof.
  intros s p Hbit. cbn [poly_mod_aux]. rewrite Hbit. reflexivity.
Qed.

Lemma gcm_poly_mod_reflect_bits : forall k : Z,
  0 <= k < 128 -> Z.testbit gcm_poly_mod (127 - k) = Z.testbit gf128_R k.
Proof.
  intros k Hk.
  assert (H : forallb (fun i => Bool.eqb (Z.testbit gcm_poly_mod (127 - i)) (Z.testbit gf128_R i))
                      (map Z.of_nat (seq 0 128)) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in H.
  assert (Hin : In k (map Z.of_nat (seq 0 128))).
  { apply in_map_iff. exists (Z.to_nat k). split; [apply Z2Nat.id; lia | apply in_seq; lia]. }
  apply eqb_prop, H, Hin.
Qed.

Lemma poly_reflect_step1 : forall v : Z,
  valid_u128 v ->
  poly_reflect128 (poly_mod_aux 1 (Z.shiftl (poly_reflect128 v) 1)) = gf128_step_v v.
Proof.
  intros v Hv.
  apply Z.bits_inj'; intros k Hk.
  rewrite poly_reflect128_testbit by lia.
  destruct (Z.ltb_spec k 128) as [Hlt | Hge].
  - cbn [poly_mod_aux].
    change (Z.of_nat 0) with 0. rewrite Z.add_0_r, Z.shiftl_0_r.
    rewrite Z.shiftl_spec by lia.
    change (128 - 1) with 127.
    rewrite poly_reflect128_testbit by lia.
    change (127 <? 128) with true. change (127 - 127) with 0.
    unfold gf128_step_v.
    rewrite Z.lxor_spec, Z.shiftr_spec by lia.
    destruct (Z.testbit v 0).
    + rewrite Z.lxor_spec, Z.shiftl_spec by lia.
      rewrite (gcm_poly_mod_reflect_bits k ltac:(lia)).
      f_equal.
      destruct (Z.eq_dec k 127) as [-> | Hne].
      * change (127 - 127 - 1) with (-1).
        rewrite Z.testbit_neg_r by lia.
        symmetry. apply (valid_u128_testbit_hi v 128 Hv ltac:(lia)).
      * rewrite poly_reflect128_testbit by lia.
        destruct (Z.ltb_spec (127 - k - 1) 128); [| lia].
        f_equal; lia.
    + rewrite Z.bits_0, xorb_false_r, Z.shiftl_spec by lia.
      destruct (Z.eq_dec k 127) as [-> | Hne].
      * change (127 - 127 - 1) with (-1).
        rewrite Z.testbit_neg_r by lia.
        symmetry. apply (valid_u128_testbit_hi v 128 Hv ltac:(lia)).
      * rewrite poly_reflect128_testbit by lia.
        destruct (Z.ltb_spec (127 - k - 1) 128); [| lia].
        f_equal; lia.
  - symmetry. apply (valid_u128_testbit_hi (gf128_step_v v) k (gf128_step_v_valid v Hv) Hge).
Qed.

Lemma poly_mod_aux_valid_1 : forall q : Z,
  valid_u128 q -> valid_u128 (poly_mod_aux 1 (Z.shiftl q 1)).
Proof.
  intros q Hq. cbn [poly_mod_aux]. change (Z.of_nat 0) with 0. rewrite Z.add_0_r, Z.shiftl_0_r.
  apply (valid_pow2_from_bits 128); [lia | |].
  - destruct (Z.testbit (Z.shiftl q 1) 128).
    + apply Z.lxor_nonneg; split; intro;
        [unfold gcm_poly_mod; vm_compute; discriminate | apply Z.shiftl_nonneg; unfold valid_u128 in Hq; lia].
    + apply Z.shiftl_nonneg; unfold valid_u128 in Hq; lia.
  - intros n Hn.
    rewrite Z.shiftl_spec by lia.
    destruct (Z.eq_dec n 128) as [-> | Hne].
    + destruct (Z.testbit q (128 - 1)) eqn:Hb.
      * rewrite Z.lxor_spec, Z.shiftl_spec by lia.
        rewrite Hb.
        assert (Hbit128 : Z.testbit gcm_poly_mod 128 = true) by (vm_compute; reflexivity).
        rewrite Hbit128. reflexivity.
      * rewrite Z.shiftl_spec by lia. exact Hb.
    + assert (Hqhi : Z.testbit (Z.shiftl q 1) n = false).
      { rewrite Z.shiftl_spec by lia. apply (valid_u128_testbit_hi q (n - 1) Hq ltac:(lia)). }
      assert (Hmhi : Z.testbit gcm_poly_mod n = false).
      { apply (valid_pow2_testbit_hi 129 gcm_poly_mod n ltac:(lia)); [| lia].
        unfold gcm_poly_mod; split; [vm_compute; discriminate | vm_compute; reflexivity]. }
      destruct (Z.testbit q (128 - 1)).
      * rewrite Z.lxor_spec, Hqhi, Hmhi. reflexivity.
      * exact Hqhi.
Qed.

Lemma poly_reflect_involutive : forall x : Z,
  valid_u128 x -> poly_reflect128 (poly_reflect128 x) = x.
Proof.
  intros x Hx. apply Z.bits_inj'; intros k Hk.
  rewrite poly_reflect128_testbit by lia.
  destruct (Z.ltb_spec k 128) as [Hlt | Hge].
  - rewrite poly_reflect128_testbit by lia.
    destruct (Z.ltb_spec (127 - k) 128); [f_equal; lia | lia].
  - symmetry. apply (valid_u128_testbit_hi x k Hx Hge).
Qed.

Lemma poly_mod_gcm_shift_iter : forall k y,
  (k < 128)%nat -> valid_u128 y ->
  poly_reflect128 (poly_mod_gcm (Z.shiftl (poly_reflect128 y) (Z.of_nat k))) =
  Nat.iter k gf128_step_v y.
Proof.
  induction k as [| k' IH]; intros y Hk Hy.
  - cbn [Nat.iter Z.of_nat]. rewrite Z.shiftl_0_r. unfold poly_mod_gcm.
    rewrite poly_mod_aux_id_small by apply poly_reflect128_valid.
    apply poly_reflect_involutive; exact Hy.
  - simpl Nat.iter.
    replace (Z.shiftl (poly_reflect128 y) (Z.of_nat (S k')))
       with (Z.shiftl (Z.shiftl (poly_reflect128 y) (Z.of_nat k')) 1).
    2:{ rewrite Z.shiftl_shiftl by lia. f_equal; lia. }
    unfold poly_mod_gcm.
    assert (Hbit256 : Z.testbit (Z.shiftl (Z.shiftl (poly_reflect128 y) (Z.of_nat k')) 1) (128 + Z.of_nat 128) = false).
    { rewrite !Z.shiftl_spec by lia.
      rewrite poly_reflect128_testbit by lia.
      destruct (Z.ltb_spec (128 + Z.of_nat 128 - 1 - Z.of_nat k') 128); [lia | reflexivity]. }
    rewrite <- (poly_mod_aux_extra_step 128 _ Hbit256).
    rewrite poly_mod_aux_shift1.
    set (q := poly_mod_aux 128 (Z.shiftl (poly_reflect128 y) (Z.of_nat k'))).
    assert (Hq_eq : q = poly_reflect128 (Nat.iter k' gf128_step_v y)).
    { rewrite <- (IH y ltac:(lia) Hy).
      symmetry. apply poly_reflect_involutive.
      (* q is valid_u128 because poly_mod_gcm reduces < 2^256 to < 2^128 *)
      clear Hbit256.
      assert (Hq_small : valid_u128 q).
      { assert (Hrec : forall m, (m < 128)%nat -> valid_u128 (poly_mod_aux 128 (Z.shiftl (poly_reflect128 y) (Z.of_nat m)))).
        { induction m as [| m' IHm]; intro Hm.
          - change (Z.of_nat 0) with 0. rewrite Z.shiftl_0_r, poly_mod_aux_id_small; apply poly_reflect128_valid.
          - replace (Z.shiftl (poly_reflect128 y) (Z.of_nat (S m')))
               with (Z.shiftl (Z.shiftl (poly_reflect128 y) (Z.of_nat m')) 1)
              by (rewrite Z.shiftl_shiftl by lia; f_equal; lia).
            assert (Hb : Z.testbit (Z.shiftl (Z.shiftl (poly_reflect128 y) (Z.of_nat m')) 1) (128 + Z.of_nat 128) = false).
            { rewrite !Z.shiftl_spec by lia. rewrite poly_reflect128_testbit by lia.
              destruct (Z.ltb_spec (128 + Z.of_nat 128 - 1 - Z.of_nat m') 128); [lia | reflexivity]. }
            rewrite <- (poly_mod_aux_extra_step 128 _ Hb), poly_mod_aux_shift1.
            apply poly_mod_aux_valid_1, IHm; lia. }
        apply Hrec; lia. }
      exact Hq_small. }
    rewrite Hq_eq.
    apply poly_reflect_step1.
    clear IH Hbit256 Hq_eq q.
    induction k' as [| m IHm]; [exact Hy | simpl; apply gf128_step_v_valid; apply IHm; lia].
Qed.

Theorem gf128_mul_eq_poly_mul : forall x y : Z,
  valid_u128 x -> valid_u128 y ->
  gf128_mul x y = gf128_mul_poly x y.
Proof.
  intros x y Hx Hy.
  apply (bits_induction (fun a => gf128_mul a y = gf128_mul_poly a y)); [| | | exact Hx].
  - rewrite gf128_mul_0_l. unfold gf128_mul_poly, poly_clmul, poly_mod_gcm.
    rewrite poly_reflect128_0, poly_clmul_aux_0_l, poly_mod_aux_0, poly_reflect128_0. reflexivity.
  - intros k Hk.
    rewrite gf128_mul_pow2_l by lia.
    unfold gf128_mul_poly.
    rewrite poly_reflect128_pow2 by lia.
    rewrite poly_clmul_pow2_l by lia.
    symmetry. apply poly_mod_gcm_shift_iter; [lia | exact Hy].
  - intros a1 a2 _ _ IH1 IH2.
    change Z.lxor with gf128_add at 1.
    rewrite gf128_mul_distrib_r. unfold gf128_add.
    rewrite IH1, IH2.
    unfold gf128_mul_poly, poly_clmul, poly_mod_gcm.
    rewrite poly_reflect128_lxor, poly_clmul_aux_lxor_l, poly_mod_aux_lxor, poly_reflect128_lxor.
    reflexivity.
Qed.

(** * Branchless Constant-Time (hi, lo) C Implementation Equivalence *)

Definition ct_mask64 (bit : Z) : Z :=
  Z.land (- bit) mask64.

Lemma ct_mask64_0 : ct_mask64 0 = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma ct_mask64_1 : ct_mask64 1 = mask64.
Proof. vm_compute. reflexivity. Qed.

Definition gf128_ct_step (bit : Z) (v z : gf128) : gf128 * gf128 :=
  let m := ct_mask64 bit in
  let z_hi := Z.lxor (gf_hi z) (Z.land (gf_hi v) m) in
  let z_lo := Z.lxor (gf_lo z) (Z.land (gf_lo v) m) in
  let lsb := Z.land (gf_lo v) 1 in
  let rm := ct_mask64 lsb in
  let carry := Z.land (gf_hi v) 1 in
  let v_lo := Z.land (Z.lor (Z.shiftr (gf_lo v) 1) (Z.shiftl carry 63)) mask64 in
  let v_hi := Z.land (Z.lxor (Z.shiftr (gf_hi v) 1) (Z.land gf128_R_hi rm)) mask64 in
  (mkGf128 v_hi v_lo, mkGf128 z_hi z_lo).

Fixpoint gf128_ct_loop64 (n : nat) (w : Z) (v z : gf128) : gf128 * gf128 :=
  match n with
  | O => (v, z)
  | S n' =>
      let bit := Z.land (Z.shiftr w (Z.of_nat n')) 1 in
      let '(v', z') := gf128_ct_step bit v z in
      gf128_ct_loop64 n' w v' z'
  end.

Definition gf128_mul_ct (x y : gf128) : gf128 :=
  let '(v1, z1) := gf128_ct_loop64 64 (gf_hi x) y (mkGf128 0 0) in
  let '(_, z2)  := gf128_ct_loop64 64 (gf_lo x) v1 z1 in
  z2.

Lemma land_1_eq : forall x : Z,
  Z.land x 1 = if Z.testbit x 0 then 1 else 0.
Proof.
  intro x. apply Z.bits_inj'; intros k Hk.
  rewrite Z.land_spec.
  destruct (Z.eq_dec k 0) as [-> | Hne].
  - change (Z.testbit 1 0) with true. rewrite andb_true_r.
    destruct (Z.testbit x 0); reflexivity.
  - assert (H1 : Z.testbit 1 k = false) by (change 1 with (2 ^ 0); apply Z.pow2_bits_false; lia).
    rewrite H1, andb_false_r.
    destruct (Z.testbit x 0); [symmetry; exact H1 | symmetry; apply Z.bits_0].
Qed.

Lemma land_mask64_id : forall x : Z,
  valid_u64 x -> Z.land x mask64 = x.
Proof.
  intros x Hx. apply Z.bits_inj'; intros k Hk.
  rewrite Z.land_spec, mask64_testbit by lia.
  destruct (Z.ltb_spec k 64); [apply andb_true_r | rewrite andb_false_r; symmetry; apply (valid_u64_testbit_hi x k Hx); lia].
Qed.

Lemma land_mask64_valid : forall x : Z, valid_u64 (Z.land x mask64).
Proof.
  intro x. change mask64 with (Z.ones 64). rewrite Z.land_ones by lia.
  unfold valid_u64; apply Z.mod_pos_bound; lia.
Qed.

Lemma gf128_ct_step_spec : forall (b : bool) (v z : gf128),
  valid_gf128 v -> valid_gf128 z ->
  let '(v', z') := gf128_ct_step (if b then 1 else 0) v z in
  valid_gf128 v' /\ valid_gf128 z' /\
  gf128_to_Z v' = gf128_step_v (gf128_to_Z v) /\
  gf128_to_Z z' = if b then Z.lxor (gf128_to_Z z) (gf128_to_Z v) else gf128_to_Z z.
Proof.
  intros b [vhi vlo] [zhi zlo] [Hvhi Hvlo] [Hzhi Hzlo].
  unfold gf128_ct_step; cbn [gf_hi gf_lo] in *.
  assert (Hz_val : valid_gf128
    (mkGf128 (Z.lxor zhi (Z.land vhi (ct_mask64 (if b then 1 else 0))))
             (Z.lxor zlo (Z.land vlo (ct_mask64 (if b then 1 else 0)))))).
  { destruct b; rewrite ?ct_mask64_1, ?ct_mask64_0, ?Z.land_0_r, ?Z.lxor_0_r, ?(land_mask64_id vhi Hvhi), ?(land_mask64_id vlo Hvlo).
    - split; cbn [gf_hi gf_lo].
      + apply (valid_pow2_from_bits 64); [lia | apply Z.lxor_nonneg; unfold valid_u64 in *; split; intro; lia |].
        intros n Hn; rewrite Z.lxor_spec, (valid_u64_testbit_hi zhi n Hzhi Hn), (valid_u64_testbit_hi vhi n Hvhi Hn); reflexivity.
      + apply (valid_pow2_from_bits 64); [lia | apply Z.lxor_nonneg; unfold valid_u64 in *; split; intro; lia |].
        intros n Hn; rewrite Z.lxor_spec, (valid_u64_testbit_hi zlo n Hzlo Hn), (valid_u64_testbit_hi vlo n Hvlo Hn); reflexivity.
    - split; assumption. }
  assert (Hv_val : valid_gf128
    (mkGf128 (Z.land (Z.lxor (Z.shiftr vhi 1) (Z.land gf128_R_hi (ct_mask64 (Z.land vlo 1)))) mask64)
             (Z.land (Z.lor (Z.shiftr vlo 1) (Z.shiftl (Z.land vhi 1) 63)) mask64))).
  { split; cbn [gf_hi gf_lo]; apply land_mask64_valid. }
  split; [exact Hv_val | split; [exact Hz_val | split]].
  - (* v' matches gf128_step_v *)
    apply Z.bits_inj'; intros k Hk.
    rewrite gf128_to_Z_testbit by (assumption || exact Hk).
    unfold gf128_step_v.
    rewrite Z.lxor_spec, Z.shiftr_spec by lia.
    rewrite (gf128_to_Z_testbit (mkGf128 vhi vlo) (k + 1) (conj Hvhi Hvlo) ltac:(lia)).
    rewrite (gf128_to_Z_testbit (mkGf128 vhi vlo) 0 (conj Hvhi Hvlo) ltac:(lia)).
    cbn [gf_hi gf_lo]. change (0 <? 64) with true.
    rewrite (land_1_eq vlo), (land_1_eq vhi).
    destruct (Z.ltb_spec k 64) as [Hlt | Hge].
    + rewrite Z.land_spec, mask64_testbit, Z.lor_spec, Z.shiftr_spec, Z.shiftl_spec by lia.
      destruct (Z.ltb_spec k 64); [rewrite andb_true_r | lia].
      assert (Hr_lo : Z.testbit (if Z.testbit vlo 0 then gf128_R else 0) k = false).
      { destruct (Z.testbit vlo 0); [| apply Z.bits_0].
        unfold gf128_R. rewrite Z.shiftl_spec by lia. apply Z.testbit_neg_r; lia. }
      rewrite Hr_lo, xorb_false_r.
      destruct (Z.eq_dec k 63) as [-> | Hne].
      * change (63 + 1 <? 64) with false. change (63 + 1 - 64) with 0. change (63 + 1) with 64.
        rewrite (valid_u64_testbit_hi vlo 64 Hvlo ltac:(lia)), orb_false_l.
        change (63 - 63) with 0. destruct (Z.testbit vhi 0); reflexivity.
      * destruct (Z.ltb_spec (k + 1) 64); [| lia].
        rewrite (Z.testbit_neg_r _ (k - 63) ltac:(lia)), orb_false_r. reflexivity.
    + rewrite Z.land_spec, mask64_testbit by lia.
      destruct (Z.ltb_spec (k - 64) 64) as [Hlt2 | Hge2].
      * rewrite andb_true_r, Z.lxor_spec, Z.shiftr_spec, Z.land_spec by lia.
        destruct (Z.ltb_spec (k + 1) 64); [lia |].
        replace (k - 64 + 1) with (k + 1 - 64) by lia.
        f_equal.
        destruct (Z.testbit vlo 0).
        -- rewrite ct_mask64_1, mask64_testbit by lia.
           destruct (Z.ltb_spec (k - 64) 64); [rewrite andb_true_r | lia].
           unfold gf128_R. rewrite Z.shiftl_spec by lia. reflexivity.
        -- rewrite ct_mask64_0, !Z.bits_0, andb_false_r. reflexivity.
      * rewrite andb_false_r.
        destruct (Z.ltb_spec (k + 1) 64); [lia |].
        rewrite (valid_u64_testbit_hi vhi (k + 1 - 64) Hvhi ltac:(lia)), xorb_false_l.
        destruct (Z.testbit vlo 0); [| symmetry; apply Z.bits_0].
        symmetry. apply (valid_u128_testbit_hi gf128_R k gf128_R_valid ltac:(lia)).
  - (* z' matches conditional XOR *)
    apply Z.bits_inj'; intros k Hk.
    rewrite gf128_to_Z_testbit by (assumption || exact Hk).
    destruct b.
    + rewrite ct_mask64_1, (land_mask64_id vhi Hvhi), (land_mask64_id vlo Hvlo).
      rewrite Z.lxor_spec, (gf128_to_Z_testbit (mkGf128 zhi zlo) k (conj Hzhi Hzlo) Hk),
              (gf128_to_Z_testbit (mkGf128 vhi vlo) k (conj Hvhi Hvlo) Hk).
      cbn [gf_hi gf_lo]. destruct (k <? 64); apply Z.lxor_spec.
    + rewrite ct_mask64_0, !Z.land_0_r, !Z.lxor_0_r.
      rewrite (gf128_to_Z_testbit (mkGf128 zhi zlo) k (conj Hzhi Hzlo) Hk).
      reflexivity.
Qed.

Lemma gf128_ct_loop64_lo : forall (n : nat) (x v z : gf128),
  (n <= 64)%nat -> valid_gf128 x -> valid_gf128 v -> valid_gf128 z ->
  let '(v', z') := gf128_ct_loop64 n (gf_lo x) v z in
  valid_gf128 v' /\ valid_gf128 z' /\
  gf128_to_Z z' = gf128_mul_loop n (gf128_to_Z x) (gf128_to_Z v) (gf128_to_Z z).
Proof.
  induction n as [| n' IH]; intros x v z Hn Hx Hv Hz; cbn [gf128_ct_loop64 gf128_mul_loop Nat.iter].
  - split; [exact Hv | split; [exact Hz | reflexivity]].
  - rewrite land_1_eq, Z.shiftr_spec by lia.
    replace (0 + Z.of_nat n') with (Z.of_nat n') by lia.
    pose proof (gf128_ct_step_spec (Z.testbit (gf_lo x) (Z.of_nat n')) v z Hv Hz) as Hst.
    destruct (gf128_ct_step _ v z) as [v1 z1].
    destruct Hst as [Hv1 [Hz1 [Hv1_eq Hz1_eq]]].
    pose proof (IH x v1 z1 ltac:(lia) Hx Hv1 Hz1) as Hrec.
    destruct (gf128_ct_loop64 n' (gf_lo x) v1 z1) as [v2 z2].
    destruct Hrec as [Hv2 [Hz2 Hz2_eq]].
    split; [exact Hv2 | split; [exact Hz2 |]].
    rewrite Hz2_eq, Hv1_eq, Hz1_eq.
    rewrite (gf128_to_Z_testbit x (Z.of_nat n') Hx ltac:(lia)).
    destruct (Z.ltb_spec (Z.of_nat n') 64); [reflexivity | lia].
Qed.

Lemma gf128_mul_loop_split : forall (m n : nat) (x v z : Z),
  gf128_mul_loop (m + n) x v z =
  gf128_mul_loop n x (Nat.iter m gf128_step_v v)
                     (gf128_mul_loop m (Z.shiftr x (Z.of_nat n)) v z).
Proof.
  induction m as [| m' IH]; intros n x v z; cbn [Nat.add gf128_mul_loop Nat.iter].
  - reflexivity.
  - rewrite Z.shiftr_spec by lia.
    replace (Z.of_nat m' + Z.of_nat n) with (Z.of_nat (m' + n)) by lia.
    rewrite iter_S_r. apply IH.
Qed.

Lemma gf128_ct_loop64_hi : forall (n : nat) (x v z : gf128),
  (n <= 64)%nat -> valid_gf128 x -> valid_gf128 v -> valid_gf128 z ->
  let '(v', z') := gf128_ct_loop64 n (gf_hi x) v z in
  valid_gf128 v' /\ valid_gf128 z' /\
  gf128_to_Z v' = Nat.iter n gf128_step_v (gf128_to_Z v) /\
  gf128_to_Z z' = gf128_mul_loop n (Z.shiftr (gf128_to_Z x) 64) (gf128_to_Z v) (gf128_to_Z z).
Proof.
  induction n as [| n' IH]; intros x v z Hn Hx Hv Hz; cbn [gf128_ct_loop64 gf128_mul_loop Nat.iter].
  - split; [exact Hv | split; [exact Hz | split; reflexivity]].
  - rewrite land_1_eq, Z.shiftr_spec by lia.
    replace (0 + Z.of_nat n') with (Z.of_nat n') by lia.
    pose proof (gf128_ct_step_spec (Z.testbit (gf_hi x) (Z.of_nat n')) v z Hv Hz) as Hst.
    destruct (gf128_ct_step _ v z) as [v1 z1].
    destruct Hst as [Hv1 [Hz1 [Hv1_eq Hz1_eq]]].
    pose proof (IH x v1 z1 ltac:(lia) Hx Hv1 Hz1) as Hrec.
    destruct (gf128_ct_loop64 n' (gf_hi x) v1 z1) as [v2 z2].
    destruct Hrec as [Hv2 [Hz2 [Hv2_eq Hz2_eq]]].
    split; [exact Hv2 | split; [exact Hz2 | split]].
    + rewrite Hv2_eq, Hv1_eq, iter_S_r. reflexivity.
    + rewrite Hz2_eq, Hv1_eq, Hz1_eq.
      rewrite Z.shiftr_spec by lia.
      rewrite (gf128_to_Z_testbit x (Z.of_nat n' + 64) Hx ltac:(lia)).
      destruct (Z.ltb_spec (Z.of_nat n' + 64) 64); [lia |].
      replace (Z.of_nat n' + 64 - 64) with (Z.of_nat n') by lia.
      reflexivity.
Qed.

(** Headline Theorem: Constant-time 64-bit split (hi, lo) GF(2^128) multiplication
 *  equals SP 800-38D Algorithm 1 over all 2^256 pairs. *)
Theorem gf128_mul_ct_eq_mul : forall x y : gf128,
  valid_gf128 x -> valid_gf128 y ->
  gf128_to_Z (gf128_mul_ct x y) = gf128_mul (gf128_to_Z x) (gf128_to_Z y).
Proof.
  intros x y Hx Hy.
  unfold gf128_mul_ct, gf128_mul.
  assert (Hz0 : valid_gf128 (mkGf128 0 0)) by (unfold valid_gf128, valid_u64; cbn [gf_hi gf_lo]; lia).
  pose proof (gf128_ct_loop64_hi 64 x y (mkGf128 0 0) ltac:(lia) Hx Hy Hz0) as Hhi.
  destruct (gf128_ct_loop64 64 (gf_hi x) y (mkGf128 0 0)) as [v1 z1].
  destruct Hhi as [Hv1 [Hz1 [Hv1_eq Hz1_eq]]].
  pose proof (gf128_ct_loop64_lo 64 x v1 z1 ltac:(lia) Hx Hv1 Hz1) as Hlo.
  destruct (gf128_ct_loop64 64 (gf_lo x) v1 z1) as [v2 z2].
  destruct Hlo as [_ [_ Hz2_eq]].
  rewrite Hz2_eq, Hv1_eq, Hz1_eq.
  replace (gf128_to_Z (mkGf128 0 0)) with 0 by (vm_compute; reflexivity).
  change 64 with (Z.of_nat 64).
  rewrite <- (gf128_mul_loop_split 64 64 (gf128_to_Z x) (gf128_to_Z y) 0).
  reflexivity.
Qed.

(** Headline Theorem: Constant-time 64-bit split (hi, lo) GF(2^128) multiplication
 *  equals textbook polynomial multiplication mod (t^128 + t^7 + t^2 + t + 1)
 *  over all 2^256 pairs. *)
Theorem gf128_mul_ct_eq_poly : forall x y : gf128,
  valid_gf128 x -> valid_gf128 y ->
  gf128_to_Z (gf128_mul_ct x y) = gf128_mul_poly (gf128_to_Z x) (gf128_to_Z y).
Proof.
  intros x y Hx Hy.
  rewrite (gf128_mul_ct_eq_mul x y Hx Hy).
  apply gf128_mul_eq_poly_mul; apply gf128_to_Z_valid; assumption.
Qed.

(** * GHASH Specification and Block-Append Linearity (SP 800-38D Section 6.4) *)

Fixpoint ghash_blocks_acc (H acc : Z) (xs : list Z) {struct xs} : Z :=
  match xs with
  | [] => acc
  | b :: rest => ghash_blocks_acc H (gf128_mul (gf128_add acc b) H) rest
  end.

Definition ghash_blocks (H : Z) (xs : list Z) : Z :=
  ghash_blocks_acc H 0 xs.

Theorem ghash_blocks_acc_app : forall H acc xs ys,
  ghash_blocks_acc H acc (xs ++ ys) =
  ghash_blocks_acc H (ghash_blocks_acc H acc xs) ys.
Proof.
  intros H acc xs ys. revert acc.
  induction xs as [| b rest IH]; intro acc; cbn [app ghash_blocks_acc].
  - reflexivity.
  - apply IH.
Qed.

Theorem ghash_blocks_snoc : forall H xs b,
  ghash_blocks H (xs ++ [b]) = gf128_mul (gf128_add (ghash_blocks H xs) b) H.
Proof.
  intros H xs b. unfold ghash_blocks.
  rewrite ghash_blocks_acc_app. cbn [ghash_blocks_acc]. reflexivity.
Qed.

Theorem ghash_blocks_valid : forall H xs,
  valid_u128 H -> valid_u128 (ghash_blocks H xs).
Proof.
  intros H xs HH. unfold ghash_blocks.
  assert (Hgen : forall acc, valid_u128 acc -> valid_u128 (ghash_blocks_acc H acc xs)).
  { induction xs as [| b rest IH]; intros acc Hacc; cbn [ghash_blocks_acc].
    - exact Hacc.
    - apply IH. apply gf128_mul_valid; exact HH. }
  apply Hgen; unfold valid_u128; lia.
Qed.

(** * SP 800-38D Section 6.2 inc32 Upper-96-Bit Preservation & Wraparound *)

Definition inc32_u128 (cb : Z) : Z :=
  let hi96 := Z.shiftl (Z.shiftr cb 32) 32 in
  let lo32 := Z.land (Z.land cb mask32 + 1) mask32 in
  Z.lor hi96 lo32.

Lemma inc32_u128_valid : forall cb : Z,
  valid_u128 cb -> valid_u128 (inc32_u128 cb).
Proof.
  intros cb Hcb. unfold inc32_u128.
  apply (valid_pow2_from_bits 128); [lia | |].
  - apply Z.lor_nonneg; split.
    + apply Z.shiftl_nonneg; apply Z.shiftr_nonneg; unfold valid_u128 in Hcb; lia.
    + change mask32 with (Z.ones 32). rewrite Z.land_ones by lia.
      pose proof (Z.mod_pos_bound (Z.land cb (Z.ones 32) + 1) (2 ^ 32) ltac:(lia)). lia.
  - intros n Hn.
    rewrite Z.lor_spec, Z.shiftl_spec, Z.shiftr_spec by lia.
    replace (n - 32 + 32) with n by lia.
    rewrite (valid_u128_testbit_hi cb n Hcb Hn).
    rewrite Z.land_spec, mask32_testbit by lia.
    destruct (Z.ltb_spec n 32); [lia | rewrite andb_false_r; reflexivity].
Qed.

Theorem inc32_preserves_upper96 : forall cb : Z,
  valid_u128 cb ->
  Z.shiftr (inc32_u128 cb) 32 = Z.shiftr cb 32.
Proof.
  intros cb Hcb.
  apply Z.bits_inj'; intros k Hk.
  unfold inc32_u128.
  rewrite Z.shiftr_spec, Z.lor_spec, Z.shiftl_spec, Z.shiftr_spec by lia.
  replace (k + 32 - 32 + 32) with (k + 32) by lia.
  rewrite Z.land_spec, mask32_testbit by lia.
  destruct (Z.ltb_spec (k + 32) 32); [lia |].
  rewrite andb_false_r, orb_false_r.
  rewrite Z.shiftr_spec by lia. reflexivity.
Qed.

Theorem inc32_lower32_mod : forall cb : Z,
  Z.land (inc32_u128 cb) mask32 = (Z.land cb mask32 + 1) mod 2 ^ 32.
Proof.
  intro cb.
  unfold inc32_u128.
  assert (Hbits : Z.land (Z.lor (Z.shiftl (Z.shiftr cb 32) 32) (Z.land (Z.land cb mask32 + 1) mask32)) mask32 =
                  Z.land (Z.land cb mask32 + 1) mask32).
  { apply Z.bits_inj'; intros k Hk.
    rewrite !Z.land_spec, Z.lor_spec, mask32_testbit by lia.
    destruct (Z.ltb_spec k 32) as [Hlt | Hge].
    - rewrite Z.shiftl_spec, Z.testbit_neg_r by lia.
      rewrite orb_false_l, Z.land_spec, mask32_testbit by lia.
      destruct (Z.ltb_spec k 32); [rewrite !andb_true_r; reflexivity | lia].
    - rewrite !andb_false_r. reflexivity. }
  rewrite Hbits. change mask32 with (Z.ones 32). rewrite Z.land_ones by lia. reflexivity.
Qed.

Theorem inc32_wraparound_exact : forall iv96 : Z,
  valid_u96 iv96 ->
  inc32_u128 (Z.lor (Z.shiftl iv96 32) 0xFFFFFFFE) = Z.lor (Z.shiftl iv96 32) 0xFFFFFFFF /\
  inc32_u128 (Z.lor (Z.shiftl iv96 32) 0xFFFFFFFF) = Z.lor (Z.shiftl iv96 32) 0x00000000.
Proof.
  intros iv96 Hiv.
  assert (Hsh : forall lo, 0 <= lo < 2 ^ 32 -> Z.shiftr (Z.lor (Z.shiftl iv96 32) lo) 32 = iv96).
  { intros lo Hlo. apply Z.bits_inj'; intros k Hk.
    rewrite Z.shiftr_spec, Z.lor_spec, Z.shiftl_spec by lia.
    replace (k + 32 - 32) with k by lia.
    rewrite (valid_pow2_testbit_hi 32 lo (k + 32) ltac:(lia) Hlo ltac:(lia)), orb_false_r.
    reflexivity. }
  assert (Hlo : forall lo, 0 <= lo < 2 ^ 32 -> Z.land (Z.lor (Z.shiftl iv96 32) lo) mask32 = lo).
  { intros lo Hlo. apply Z.bits_inj'; intros k Hk.
    rewrite Z.land_spec, Z.lor_spec, mask32_testbit by lia.
    destruct (Z.ltb_spec k 32) as [Hlt | Hge].
    - rewrite Z.shiftl_spec, Z.testbit_neg_r by lia.
      rewrite orb_false_l, andb_true_r. reflexivity.
    - rewrite andb_false_r. symmetry.
      apply (valid_pow2_testbit_hi 32 lo k ltac:(lia) Hlo Hge). }
  unfold inc32_u128; split.
  - rewrite (Hsh 0xFFFFFFFE ltac:(lia)), (Hlo 0xFFFFFFFE ltac:(lia)).
    replace (Z.land (0xFFFFFFFE + 1) mask32) with 0xFFFFFFFF by (vm_compute; reflexivity).
    reflexivity.
  - rewrite (Hsh 0xFFFFFFFF ltac:(lia)), (Hlo 0xFFFFFFFF ltac:(lia)).
    replace (Z.land (0xFFFFFFFF + 1) mask32) with 0x00000000 by (vm_compute; reflexivity).
    reflexivity.
Qed.
