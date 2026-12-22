(** * FIPS 204 ML-DSA-87 Field Arithmetic, Reduction, Rounding, and Hint Proofs
 *
 * Track B: Rocq 9.2 (Stdlib).
 * Zero admitted proofs, zero custom axioms, closed under the global context.
 *
 * Proves:
 *   1. Primality of q = 8380417 (q_prime : prime 8380417).
 *   2. Primitive 512th root of unity zeta = 1753 mod 8380417
 *      (zeta_pow_256_neg_one, zeta_order_512).
 *   3. Exact signed Montgomery reduction modulo q = 8380417 with R = 2^32
 *      (mont_reduce_spec, mont_reduce_mod_q, mont_reduce_bound).
 *   4. Signed shift reduction reduce32 over int32_t into [-6291200, 6291199]
 *      (reduce32_mod_q, reduce32_bound) and canonical freeze (freeze_canonical).
 *   5. Constant-time Power2Round equivalence and reconstruction
 *      (power2round_ct_eq_spec, power2round_reconstruct).
 *   6. Division-free constant-time Decompose equivalence and reconstruction
 *      covering both normal and corner case r >= q - gamma2
 *      (decompose_ct_eq_spec, decompose_reconstruct).
 *   7. Universal MakeHint / UseHint correctness for all 0 <= r < q and
 *      |z| <= gamma2 (make_hint_use_hint_correct), plus stability of HighBits
 *      under small perturbations (highbits_add_small_eq).
 *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat Znumtheory.
Import ListNotations.

Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Locked FIPS 204 ML-DSA-87 Parameters and Arithmetic Constants          *)
(* ========================================================================= *)

Definition mldsa_q : Z := 8380417.
Definition mldsa_half_q : Z := 4190208.
Definition mldsa_n : nat := 256%nat.
Definition mldsa_k : nat := 8%nat.
Definition mldsa_l : nat := 7%nat.
Definition mldsa_d : nat := 13%nat.
Definition mldsa_tau : nat := 60%nat.
Definition mldsa_gamma1 : Z := 524288.
Definition mldsa_gamma2 : Z := 261888.
Definition mldsa_eta : Z := 2.
Definition mldsa_beta : Z := 120.
Definition mldsa_omega : nat := 75%nat.
Definition mldsa_zeta : Z := 1753.

Definition mldsa_pk_bytes : nat := (32 + 320 * mldsa_k)%nat.
Definition mldsa_sk_bytes : nat := (128 + 96 * (mldsa_l + mldsa_k) + 416 * mldsa_k)%nat.
Definition mldsa_sig_bytes : nat := (64 + 640 * mldsa_l + mldsa_omega + mldsa_k)%nat.
Definition mldsa_xof_max_blocks : nat := 128%nat.
Definition mldsa_sign_max_attempts : nat := 1024%nat.

Definition mont_r : Z := 4294967296.
Definition qinv_u32 : Z := 58728449.
Definition mont_r_mod_q : Z := 4193792.
Definition mont_r2_mod_q : Z := 2365951.
Definition mont_rinv_mod_q : Z := 8265825.

Definition f_invntt_std : Z := 8347681.
Definition f_invntt_mont : Z := 16382.
Definition f_invntt_r2 : Z := 41978.

Definition decompose_alpha : Z := 523776.
Definition decompose_m : Z := 16.
Definition decompose_mul : Z := 1025.
Definition reduce32_bias : Z := 4194304.
Definition power2round_half : Z := 4096.

(* ========================================================================= *)
(* 2. Primality of q = 8380417                                               *)
(* ========================================================================= *)

Fixpoint check_no_divisors_step (p : Z) (cur : Z) (steps : nat) : bool :=
  match steps with
  | O => true
  | S s' => negb (Z.eqb (p mod cur) 0) && check_no_divisors_step p (cur + 1) s'
  end.

Lemma check_no_divisors_step_correct : forall p cur steps d,
  check_no_divisors_step p cur steps = true ->
  cur <= d < cur + Z.of_nat steps ->
  p mod d <> 0.
Proof.
  intros p cur steps.
  revert cur.
  induction steps as [| s' IH]; intros cur d Hchk Hrange.
  - lia.
  - simpl in Hchk.
    apply andb_prop in Hchk. destruct Hchk as [Hcur Hrest].
    rewrite negb_true_iff, Z.eqb_neq in Hcur.
    destruct (Z.eq_dec d cur) as [-> | Hne].
    + exact Hcur.
    + apply (IH (cur + 1) d Hrest). lia.
Qed.

Lemma check_8380417_no_small_divisors :
  check_no_divisors_step 8380417 2 2894%nat = true.
Proof. vm_compute; reflexivity. Qed.

Theorem mldsa87_params_spec :
  mldsa_q = 8380417 /\
  mldsa_half_q = (mldsa_q - 1) / 2 /\
  mldsa_n = 256%nat /\
  mldsa_k = 8%nat /\
  mldsa_l = 7%nat /\
  mldsa_d = 13%nat /\
  mldsa_tau = 60%nat /\
  mldsa_gamma1 = 2 ^ 19 /\
  mldsa_gamma2 = (mldsa_q - 1) / 32 /\
  mldsa_eta = 2 /\
  mldsa_beta = Z.of_nat mldsa_tau * mldsa_eta /\
  mldsa_omega = 75%nat /\
  mldsa_zeta = 1753 /\
  mldsa_pk_bytes = 2592%nat /\
  mldsa_sk_bytes = 4896%nat /\
  mldsa_sig_bytes = 4627%nat /\
  mont_r = 2 ^ 32 /\
  (mldsa_q * qinv_u32) mod mont_r = 1 /\
  mont_r mod mldsa_q = mont_r_mod_q /\
  (mont_r * mont_r) mod mldsa_q = mont_r2_mod_q /\
  (mont_r * mont_rinv_mod_q) mod mldsa_q = 1 /\
  (f_invntt_std * Z.of_nat mldsa_n) mod mldsa_q = 1 /\
  (f_invntt_std * mont_r) mod mldsa_q = f_invntt_mont /\
  (f_invntt_std * mont_r * mont_r) mod mldsa_q = f_invntt_r2 /\
  decompose_alpha = 2 * mldsa_gamma2 /\
  decompose_m = (mldsa_q - 1) / decompose_alpha /\
  power2round_half = 2 ^ (Z.of_nat mldsa_d - 1).
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem q_prime : prime mldsa_q.
Proof.
  unfold mldsa_q.
  apply prime_alt.
  split; [lia |].
  intros n Hn Hdiv.
  destruct Hdiv as [k Hk].
  assert (Hk_pos : 1 < k) by nia.
  assert (Hsmall : n <= 2895 \/ k <= 2895) by nia.
  destruct Hsmall as [Hle | Hle].
  - assert (Hnd : 8380417 mod n <> 0).
    { apply (check_no_divisors_step_correct 8380417 2 2894%nat n
               check_8380417_no_small_divisors). lia. }
    apply Hnd. rewrite Hk. apply Z_mod_mult.
  - assert (Hnd : 8380417 mod k <> 0).
    { apply (check_no_divisors_step_correct 8380417 2 2894%nat k
               check_8380417_no_small_divisors). lia. }
    apply Hnd. rewrite Hk, Z.mul_comm. apply Z_mod_mult.
Qed.

(* ========================================================================= *)
(* 3. Primitive 512th Root of Unity: zeta = 1753 mod 8380417                 *)
(* ========================================================================= *)

Fixpoint pow_mod_nat (a : Z) (e : nat) (m : Z) : Z :=
  match e with
  | O => 1 mod m
  | S e' => (a * pow_mod_nat a e' m) mod m
  end.

Lemma pow_mod_nat_correct : forall a e m,
  0 < m ->
  pow_mod_nat a e m = (a ^ Z.of_nat e) mod m.
Proof.
  intros a e m Hm.
  induction e as [| e' IH].
  - simpl. reflexivity.
  - simpl pow_mod_nat.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    rewrite IH.
    rewrite Zmult_mod_idemp_r.
    reflexivity.
Qed.

Lemma pow_mod_1753_256 : pow_mod_nat 1753 256%nat 8380417 = 8380416.
Proof. vm_compute; reflexivity. Qed.

Lemma pow_mod_1753_512 : pow_mod_nat 1753 512%nat 8380417 = 1.
Proof. vm_compute; reflexivity. Qed.

Theorem zeta_pow_256_neg_one : (mldsa_zeta ^ Z.of_nat mldsa_n) mod mldsa_q = mldsa_q - 1.
Proof.
  unfold mldsa_zeta, mldsa_n, mldsa_q.
  rewrite <- pow_mod_nat_correct by lia.
  exact pow_mod_1753_256.
Qed.

Fixpoint check_powers_ne_one (n : nat) (acc : Z) : bool :=
  match n with
  | O => true
  | S n' => negb (Z.eqb acc 1) && check_powers_ne_one n' ((1753 * acc) mod 8380417)
  end.

Lemma check_powers_ne_one_correct : forall n acc j,
  0 <= acc < 8380417 ->
  check_powers_ne_one n acc = true ->
  (j < n)%nat ->
  (acc * 1753 ^ Z.of_nat j) mod 8380417 <> 1.
Proof.
  induction n as [| n' IH]; intros acc j Hacc Hchk Hj.
  - lia.
  - simpl in Hchk.
    apply andb_prop in Hchk. destruct Hchk as [Hne Hrest].
    rewrite negb_true_iff, Z.eqb_neq in Hne.
    destruct j as [| j'].
    + simpl. rewrite Z.mul_1_r, Z.mod_small by lia. exact Hne.
    + rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      replace (acc * (1753 * 1753 ^ Z.of_nat j')) with ((1753 * acc) * 1753 ^ Z.of_nat j') by ring.
      rewrite <- Zmult_mod_idemp_l.
      apply IH; [apply Z.mod_pos_bound; lia | exact Hrest | lia].
Qed.

Lemma check_1753_powers_ne_one :
  check_powers_ne_one 511%nat 1753 = true.
Proof. vm_compute; reflexivity. Qed.

Theorem zeta_order_512 :
  (mldsa_zeta ^ (2 * Z.of_nat mldsa_n)) mod mldsa_q = 1 /\
  forall k : Z, 1 <= k < 2 * Z.of_nat mldsa_n -> (mldsa_zeta ^ k) mod mldsa_q <> 1.
Proof.
  unfold mldsa_zeta, mldsa_n, mldsa_q.
  split.
  - change (2 * Z.of_nat 256) with (Z.of_nat 512%nat).
    rewrite <- pow_mod_nat_correct by lia.
    exact pow_mod_1753_512.
  - intros k Hk.
    replace k with (1 + Z.of_nat (Z.to_nat (k - 1))) by lia.
    rewrite Z.pow_add_r by lia.
    rewrite Z.pow_1_r.
    apply (check_powers_ne_one_correct 511%nat 1753 (Z.to_nat (k - 1))).
    + lia.
    + exact check_1753_powers_ne_one.
    + lia.
Qed.

(* ========================================================================= *)
(* 4. Signed Montgomery Reduction (R = 2^32, q = 8380417)                    *)
(* ========================================================================= *)

Definition mont_reduce (a : Z) : Z :=
  let u := (a * qinv_u32) mod mont_r in
  let t := if Z.leb (mont_r / 2) u then u - mont_r else u in
  (a - t * mldsa_q) / mont_r.

Definition fqmul (a b : Z) : Z := mont_reduce (a * b).

Lemma mont_reduce_spec : forall a : Z,
  exists t : Z,
    -2147483648 <= t <= 2147483647 /\
    mont_r * mont_reduce a = a - t * mldsa_q.
Proof.
  intros a.
  unfold mont_reduce, qinv_u32, mldsa_q, mont_r.
  change (4294967296 / 2) with 2147483648.
  set (u := (a * 58728449) mod 4294967296).
  assert (Hu_rng : 0 <= u < 4294967296) by (apply Z.mod_pos_bound; lia).
  set (t := if Z.leb 2147483648 u then u - 4294967296 else u).
  exists t.
  assert (Ht_rng : -2147483648 <= t <= 2147483647).
  { subst t. destruct (Z.leb 2147483648 u) eqn:Hle;
      [apply Z.leb_le in Hle | apply Z.leb_gt in Hle]; lia. }
  split; [exact Ht_rng |].
  assert (Ht_mod : (a - t * 8380417) mod 4294967296 = 0).
  {
    assert (Htu : t mod 4294967296 = u).
    { subst t. destruct (Z.leb 2147483648 u) eqn:Hle.
      - apply Z.leb_le in Hle.
        replace (u - 4294967296) with (u + (-1) * 4294967296) by ring.
        rewrite Z_mod_plus_full. apply Z.mod_small. lia.
      - apply Z.leb_gt in Hle. apply Z.mod_small. lia. }
    rewrite <- Zminus_mod_idemp_r.
    rewrite <- Zmult_mod_idemp_l.
    rewrite Htu.
    subst u.
    rewrite Zmult_mod_idemp_l, Zminus_mod_idemp_r.
    replace (a - a * 58728449 * 8380417) with ((-114592 * a) * 4294967296) by ring.
    apply Z_mod_mult.
  }
  pose proof (Z_div_exact_2 (a - t * 8380417) 4294967296 ltac:(lia) Ht_mod) as Hex.
  lia.
Qed.

Theorem mont_reduce_mod_q : forall a : Z,
  (mont_reduce a * mont_r - a) mod mldsa_q = 0.
Proof.
  intros a.
  destruct (mont_reduce_spec a) as [t [_ Heq]].
  unfold mont_r, mldsa_q in *.
  replace (mont_reduce a * 4294967296 - a) with ((-t) * 8380417) by lia.
  apply Z_mod_mult.
Qed.

Lemma mont_reduce_congr_rinv : forall a : Z,
  (mont_reduce a - a * mont_rinv_mod_q) mod mldsa_q = 0.
Proof.
  intros a.
  destruct (mont_reduce_spec a) as [t [_ Heq]].
  unfold mont_rinv_mod_q, mont_r, mldsa_q in *.
  (* 8265825 * 4294967296 = 4236238847 * 8380417 + 1 *)
  replace (mont_reduce a - a * 8265825)
    with ((4294967296 * mont_reduce a - a) * 8265825 -
          (mont_reduce a * 4236238847) * 8380417) by ring.
  rewrite Heq.
  replace ((a - t * 8380417 - a) * 8265825 - mont_reduce a * 4236238847 * 8380417)
    with ((-t * 8265825 - mont_reduce a * 4236238847) * 8380417) by ring.
  apply Z_mod_mult.
Qed.

Theorem mont_reduce_bound : forall a : Z,
  -mldsa_q * (mont_r / 2) <= a <= mldsa_q * (mont_r / 2 - 1) ->
  -(mldsa_q - 1) <= mont_reduce a <= mldsa_q - 1.
Proof.
  intros a Ha.
  destruct (mont_reduce_spec a) as [t [Ht Heq]].
  unfold mldsa_q, mont_r in *.
  change (4294967296 / 2) with 2147483648 in *.
  lia.
Qed.

(* ========================================================================= *)
(* 5. Signed reduce32 and Canonical Freeze                                   *)
(* ========================================================================= *)

Definition reduce32 (a : Z) : Z :=
  let t := (a + reduce32_bias) / 8388608 in
  a - t * mldsa_q.

Theorem reduce32_mod_q : forall a : Z,
  (reduce32 a - a) mod 8380417 = 0.
Proof.
  intros a.
  unfold reduce32, mldsa_q.
  set (t := (a + reduce32_bias) / 8388608).
  replace (a - t * 8380417 - a) with ((-t) * 8380417) by ring.
  apply Z_mod_mult.
Qed.

Theorem reduce32_bound : forall a : Z,
  -2147483648 <= a <= 2147483647 ->
  -6291200 <= reduce32 a <= 6291199.
Proof.
  intros a Ha.
  unfold reduce32, reduce32_bias, mldsa_q.
  set (num := a + 4194304).
  pose proof (Z_div_mod_eq_full num 8388608) as Hdm.
  pose proof (Z.mod_pos_bound num 8388608 ltac:(lia)) as Hmod.
  set (t := num / 8388608) in *.
  set (r := num mod 8388608) in *.
  lia.
Qed.

Definition caddq (a : Z) : Z :=
  if Z.ltb a 0 then a + mldsa_q else a.

Definition freeze (a : Z) : Z :=
  caddq (reduce32 a).

Theorem freeze_canonical : forall a : Z,
  -2147483648 <= a <= 2147483647 ->
  0 <= freeze a < 8380417 /\ (freeze a - a) mod 8380417 = 0.
Proof.
  intros a Ha.
  unfold freeze, caddq, mldsa_q.
  pose proof (reduce32_bound a Ha) as Hb.
  pose proof (reduce32_mod_q a) as Hm.
  destruct (Z.ltb (reduce32 a) 0) eqn:Hlt.
  - apply Z.ltb_lt in Hlt.
    split; [lia |].
    replace (reduce32 a + 8380417 - a) with ((reduce32 a - a) + 1 * 8380417) by ring.
    rewrite Z_mod_plus_full. exact Hm.
  - apply Z.ltb_ge in Hlt.
    split; [lia | exact Hm].
Qed.

(* ========================================================================= *)
(* 6. Centered Reduction, Power2Round, Decompose, HighBits, LowBits          *)
(* ========================================================================= *)

Definition mod_pm (r alpha : Z) : Z :=
  let v := r mod alpha in
  if Z.ltb (alpha / 2) v then v - alpha else v.

Definition to_centered (x : Z) : Z :=
  let v := x mod mldsa_q in
  if Z.ltb mldsa_half_q v then v - mldsa_q else v.

Definition power2round_spec (r : Z) : Z * Z :=
  let rp := r mod mldsa_q in
  let two_d := 2 ^ Z.of_nat mldsa_d in
  let r0 := mod_pm rp two_d in
  ((rp - r0) / two_d, r0).

Definition power2round_ct (r : Z) : Z * Z :=
  let two_d := 2 ^ Z.of_nat mldsa_d in
  let r1 := (r + power2round_half - 1) / two_d in
  (r1, r - r1 * two_d).

Theorem power2round_ct_eq_spec : forall r : Z,
  0 <= r < mldsa_q ->
  power2round_ct r = power2round_spec r.
Proof.
  intros r Hr.
  unfold power2round_ct, power2round_spec, mod_pm, power2round_half, mldsa_q, mldsa_d in *.
  change (2 ^ Z.of_nat 13) with 8192.
  rewrite (Z.mod_small r 8380417) by lia.
  change (8192 / 2) with 4096.
  pose proof (Z_div_mod_eq_full r 8192) as Hdm.
  pose proof (Z.mod_pos_bound r 8192 ltac:(lia)) as Hmod.
  set (q0 := r / 8192) in *.
  set (rem := r mod 8192) in *.
  destruct (Z.ltb 4096 rem) eqn:Hgt.
  - apply Z.ltb_lt in Hgt.
    assert (H1 : (r + 4096 - 1) / 8192 = q0 + 1).
    { symmetry. apply (Z.div_unique (r + 4096 - 1) 8192 (q0 + 1) (rem - 4097)); lia. }
    assert (H2 : (r - (rem - 8192)) / 8192 = q0 + 1).
    { symmetry. apply (Z.div_unique (r - (rem - 8192)) 8192 (q0 + 1) 0); lia. }
    rewrite H1, H2. f_equal; lia.
  - apply Z.ltb_ge in Hgt.
    assert (H1 : (r + 4096 - 1) / 8192 = q0).
    { symmetry. apply (Z.div_unique (r + 4096 - 1) 8192 q0 (rem + 4095)); lia. }
    assert (H2 : (r - rem) / 8192 = q0).
    { symmetry. apply (Z.div_unique (r - rem) 8192 q0 0); lia. }
    rewrite H1, H2. f_equal; lia.
Qed.

Theorem power2round_reconstruct : forall r : Z,
  0 <= r < mldsa_q ->
  let '(r1, r0) := power2round_spec r in
  r = r1 * (2 ^ Z.of_nat mldsa_d) + r0 /\ -power2round_half < r0 <= power2round_half /\ 0 <= r1 <= 1023.
Proof.
  intros r Hr.
  rewrite <- power2round_ct_eq_spec by exact Hr.
  unfold power2round_ct, power2round_half, mldsa_q, mldsa_d in *.
  change (2 ^ Z.of_nat 13) with 8192.
  set (r1 := (r + 4096 - 1) / 8192).
  pose proof (Z_div_mod_eq_full (r + 4096 - 1) 8192) as Hdm.
  pose proof (Z.mod_pos_bound (r + 4096 - 1) 8192 ltac:(lia)) as Hmod.
  fold r1 in Hdm.
  lia.
Qed.

Definition decompose_spec (r : Z) : Z * Z :=
  let rp := r mod mldsa_q in
  let r0 := mod_pm rp decompose_alpha in
  if Z.eqb (rp - r0) (mldsa_q - 1) then
    (0, r0 - 1)
  else
    ((rp - r0) / decompose_alpha, r0).

Definition decompose_ct (r : Z) : Z * Z :=
  let a1 := (r + 127) / 128 in
  let a1 := ((a1 * decompose_mul + 2097152) / 4194304) mod decompose_m in
  let a0 := r - a1 * decompose_alpha in
  let a0 := if Z.ltb mldsa_half_q a0 then a0 - mldsa_q else a0 in
  (a1, a0).

Definition highbits (r : Z) : Z := fst (decompose_spec r).
Definition lowbits (r : Z) : Z := snd (decompose_spec r).

Lemma decompose_spec_characterize : forall r : Z,
  0 <= r < 8380417 ->
  let k := r / 523776 in
  let rem := r mod 523776 in
  decompose_spec r =
    if Z.ltb 261888 rem then
      if Z.eqb k 15 then (0, rem - 523776 - 1) else (k + 1, rem - 523776)
    else
      if Z.eqb k 16 then (0, -1) else (k, rem).
Proof.
  intros r Hr k rem.
  unfold decompose_spec, mod_pm, decompose_alpha, mldsa_q.
  rewrite (Z.mod_small r 8380417) by lia.
  change (523776 / 2) with 261888.
  change (8380417 - 1) with 8380416.
  pose proof (Z_div_mod_eq_full r 523776) as Hdm.
  pose proof (Z.mod_pos_bound r 523776 ltac:(lia)) as Hmod.
  fold k rem in Hdm, Hmod |- *.
  assert (Hk_rng : 0 <= k <= 16) by lia.
  destruct (Z.ltb 261888 rem) eqn:Hgt.
  - apply Z.ltb_lt in Hgt.
    assert (Hk_le15 : k <= 15) by lia.
    destruct (Z.eqb k 15) eqn:Hk15.
    + apply Z.eqb_eq in Hk15. subst k.
      assert (Heq : r - (rem - 523776) = 8380416) by lia.
      rewrite Heq. reflexivity.
    + apply Z.eqb_neq in Hk15.
      assert (Hne : Z.eqb (r - (rem - 523776)) 8380416 = false) by (apply Z.eqb_neq; lia).
      rewrite Hne.
      assert (Hdiv : (r - (rem - 523776)) / 523776 = k + 1).
      { symmetry. apply (Z.div_unique (r - (rem - 523776)) 523776 (k + 1) 0); lia. }
      rewrite Hdiv. reflexivity.
  - apply Z.ltb_ge in Hgt.
    destruct (Z.eqb k 16) eqn:Hk16.
    + apply Z.eqb_eq in Hk16.
      assert (Hrem0 : rem = 0) by lia.
      assert (Heq : r - rem = 8380416) by lia.
      rewrite Heq, Hrem0. reflexivity.
    + apply Z.eqb_neq in Hk16.
      assert (Hne : Z.eqb (r - rem) 8380416 = false) by (apply Z.eqb_neq; lia).
      rewrite Hne.
      assert (Hdiv : (r - rem) / 523776 = k).
      { symmetry. apply (Z.div_unique (r - rem) 523776 k 0); lia. }
      rewrite Hdiv. reflexivity.
Qed.

Theorem decompose_ct_eq_spec : forall r : Z,
  0 <= r < mldsa_q ->
  decompose_ct r = decompose_spec r.
Proof.
  intros r Hr.
  unfold mldsa_q in Hr.
  rewrite decompose_spec_characterize by exact Hr.
  unfold decompose_ct, decompose_mul, decompose_alpha, decompose_m, mldsa_half_q, mldsa_q.
  cbv zeta.
  set (k := r / 523776).
  set (rem := r mod 523776).
  pose proof (Z_div_mod_eq_full r 523776) as Hdm.
  pose proof (Z.mod_pos_bound r 523776 ltac:(lia)) as Hmod.
  fold k rem in Hdm, Hmod |- *.
  assert (Hk_rng : 0 <= k <= 16) by lia.
  set (u := (rem + 127) / 128).
  pose proof (Z_div_mod_eq_full (rem + 127) 128) as Hudm.
  pose proof (Z.mod_pos_bound (rem + 127) 128 ltac:(lia)) as Humod.
  fold u in Hudm.
  assert (Ha1_0 : (r + 127) / 128 = 4092 * k + u).
  { symmetry.
    apply (Z.div_unique (r + 127) 128 (4092 * k + u) ((rem + 127) mod 128)); lia. }
  rewrite Ha1_0.
  destruct (Z.ltb 261888 rem) eqn:Hgt.
  - apply Z.ltb_lt in Hgt.
    assert (Hk_le15 : k <= 15) by lia.
    assert (Hu_rng : 2047 <= u <= 4092) by lia.
    assert (Hq2 : ((4092 * k + u) * 1025 + 2097152) / 4194304 = k + 1).
    { symmetry.
      apply (Z.div_unique ((4092 * k + u) * 1025 + 2097152) 4194304
                          (k + 1) (1025 * u - 2097152 - 4 * k)); lia. }
    rewrite Hq2.
    destruct (Z.eqb k 15) eqn:Hk15.
    + apply Z.eqb_eq in Hk15. rewrite Hk15.
      change ((15 + 1) mod 16) with 0.
      assert (Hgt_half : Z.ltb 4190208 (r - 0 * 523776) = true) by (apply Z.ltb_lt; lia).
      rewrite Hgt_half. f_equal; lia.
    + apply Z.eqb_neq in Hk15.
      rewrite (Z.mod_small (k + 1) 16) by lia.
      assert (Hle_half : Z.ltb 4190208 (r - (k + 1) * 523776) = false) by (apply Z.ltb_ge; lia).
      rewrite Hle_half. f_equal; lia.
  - apply Z.ltb_ge in Hgt.
    destruct (Z.eqb k 16) eqn:Hk16.
    + apply Z.eqb_eq in Hk16.
      assert (Hr_eq : r = 8380416) by lia.
      assert (Hrem0 : rem = 0) by lia.
      assert (Hu0 : u = 0) by (unfold u; rewrite Hrem0; reflexivity).
      rewrite Hk16, Hu0, Hr_eq. vm_compute; reflexivity.
    + apply Z.eqb_neq in Hk16.
      assert (Hk_le15 : k <= 15) by lia.
      assert (Hu_rng : 0 <= u <= 2046) by lia.
      assert (Hq2 : ((4092 * k + u) * 1025 + 2097152) / 4194304 = k).
      { symmetry.
        apply (Z.div_unique ((4092 * k + u) * 1025 + 2097152) 4194304
                            k (1025 * u + 2097152 - 4 * k)); lia. }
      rewrite Hq2.
      rewrite (Z.mod_small k 16) by lia.
      assert (Hle_half : Z.ltb 4190208 (r - k * 523776) = false) by (apply Z.ltb_ge; lia).
      rewrite Hle_half. f_equal; lia.
Qed.

Theorem decompose_reconstruct : forall r : Z,
  0 <= r < mldsa_q ->
  let '(r1, r0) := decompose_spec r in
  0 <= r1 < decompose_m /\
  -mldsa_gamma2 <= r0 <= mldsa_gamma2 /\
  (r1 * decompose_alpha + r0 - r) mod mldsa_q = 0 /\
  (r1 <> 0 -> -mldsa_gamma2 < r0 <= mldsa_gamma2) /\
  (mldsa_q - mldsa_gamma2 <= r -> r1 = 0 /\ r0 = r - mldsa_q).
Proof.
  intros r Hr.
  unfold mldsa_q, mldsa_gamma2, decompose_m, decompose_alpha in *.
  rewrite decompose_spec_characterize by exact Hr.
  set (k := r / 523776).
  set (rem := r mod 523776).
  pose proof (Z_div_mod_eq_full r 523776) as Hdm.
  pose proof (Z.mod_pos_bound r 523776 ltac:(lia)) as Hmod.
  fold k rem in Hdm, Hmod |- *.
  destruct (Z.ltb 261888 rem) eqn:Hgt.
  - apply Z.ltb_lt in Hgt.
    destruct (Z.eqb k 15) eqn:Hk15.
    + apply Z.eqb_eq in Hk15.
      repeat split; try lia.
      * replace (0 * 523776 + (rem - 523776 - 1) - r) with ((-1) * 8380417) by lia.
        apply Z_mod_mult.
    + apply Z.eqb_neq in Hk15.
      repeat split; try lia.
      replace ((k + 1) * 523776 + (rem - 523776) - r) with 0 by lia. reflexivity.
  - apply Z.ltb_ge in Hgt.
    destruct (Z.eqb k 16) eqn:Hk16.
    + apply Z.eqb_eq in Hk16.
      repeat split; try lia.
      replace (0 * 523776 + -1 - r) with ((-1) * 8380417) by lia.
      apply Z_mod_mult.
    + apply Z.eqb_neq in Hk16.
      repeat split; try lia.
      replace (k * 523776 + rem - r) with 0 by lia. reflexivity.
Qed.

(* ========================================================================= *)
(* 7. Universal MakeHint / UseHint Correctness & HighBits Stability          *)
(* ========================================================================= *)

Definition make_hint (z r : Z) : Z :=
  if Z.eqb (highbits r) (highbits ((r + z) mod mldsa_q)) then 0 else 1.

Definition use_hint (h r : Z) : Z :=
  let '(r1, r0) := decompose_spec r in
  if Z.eqb h 1 then
    if Z.ltb 0 r0 then (r1 + 1) mod decompose_m
    else (r1 - 1) mod decompose_m
  else r1.

Lemma highbits_of_decomp : forall r1 r0 : Z,
  0 <= r1 < 16 ->
  -261888 <= r0 <= 261888 ->
  (r1 <> 0 -> -261888 < r0) ->
  highbits ((r1 * 523776 + r0) mod 8380417) = r1.
Proof.
  intros r1 r0 Hr1 Hr0 Hnz.
  unfold highbits.
  set (x := (r1 * 523776 + r0) mod 8380417).
  assert (Hx_rng : 0 <= x < 8380417) by (apply Z.mod_pos_bound; lia).
  rewrite decompose_spec_characterize by exact Hx_rng.
  destruct (Z.eq_dec r1 0) as [-> | Hr1_nz].
  - destruct (Z.leb 0 r0) eqn:Hpos.
    + apply Z.leb_le in Hpos.
      assert (Hx : x = r0) by (unfold x; rewrite Z.mod_small; lia).
      rewrite Hx.
      assert (Hk : r0 / 523776 = 0) by (apply Z.div_small; lia).
      assert (Hrem : r0 mod 523776 = r0) by (apply Z.mod_small; lia).
      rewrite Hk, Hrem.
      assert (Hle : Z.ltb 261888 r0 = false) by (apply Z.ltb_ge; lia).
      rewrite Hle. reflexivity.
    + apply Z.leb_gt in Hpos.
      assert (Hx : x = 8380417 + r0).
      { unfold x. replace (0 * 523776 + r0) with ((8380417 + r0) + (-1) * 8380417) by ring.
        rewrite Z_mod_plus_full, Z.mod_small; lia. }
      rewrite Hx.
      destruct (Z.eq_dec r0 (-1)) as [-> | Hne1].
      * vm_compute; reflexivity.
      * assert (Hk : (8380417 + r0) / 523776 = 15).
        { symmetry. apply (Z.div_unique (8380417 + r0) 523776 15 (523777 + r0)); lia. }
        assert (Hrem : (8380417 + r0) mod 523776 = 523777 + r0).
        { symmetry. apply (Z.mod_unique (8380417 + r0) 523776 15 (523777 + r0)); lia. }
        rewrite Hk, Hrem.
        assert (Hgt : Z.ltb 261888 (523777 + r0) = true) by (apply Z.ltb_lt; lia).
        rewrite Hgt. reflexivity.
  - specialize (Hnz Hr1_nz).
    assert (Hx : x = r1 * 523776 + r0) by (unfold x; rewrite Z.mod_small; lia).
    rewrite Hx.
    destruct (Z.leb 0 r0) eqn:Hpos.
    + apply Z.leb_le in Hpos.
      assert (Hk : (r1 * 523776 + r0) / 523776 = r1).
      { symmetry. apply (Z.div_unique (r1 * 523776 + r0) 523776 r1 r0); lia. }
      assert (Hrem : (r1 * 523776 + r0) mod 523776 = r0).
      { symmetry. apply (Z.mod_unique (r1 * 523776 + r0) 523776 r1 r0); lia. }
      rewrite Hk, Hrem.
      assert (Hle : Z.ltb 261888 r0 = false) by (apply Z.ltb_ge; lia).
      assert (Hne16 : Z.eqb r1 16 = false) by (apply Z.eqb_neq; lia).
      rewrite Hle, Hne16. reflexivity.
    + apply Z.leb_gt in Hpos.
      assert (Hk : (r1 * 523776 + r0) / 523776 = r1 - 1).
      { symmetry. apply (Z.div_unique (r1 * 523776 + r0) 523776 (r1 - 1) (523776 + r0)); lia. }
      assert (Hrem : (r1 * 523776 + r0) mod 523776 = 523776 + r0).
      { symmetry. apply (Z.mod_unique (r1 * 523776 + r0) 523776 (r1 - 1) (523776 + r0)); lia. }
      rewrite Hk, Hrem.
      assert (Hgt : Z.ltb 261888 (523776 + r0) = true) by (apply Z.ltb_lt; lia).
      assert (Hne15 : Z.eqb (r1 - 1) 15 = false) by (apply Z.eqb_neq; lia).
      rewrite Hgt, Hne15. simpl; lia.
Qed.

Lemma highbits_add_decomp_step : forall r1 r0 z : Z,
  0 <= r1 < 16 ->
  -261888 <= r0 <= 261888 ->
  (r1 <> 0 -> -261888 < r0) ->
  -261888 <= z <= 261888 ->
  let hb := highbits ((r1 * 523776 + r0 + z) mod 8380417) in
  hb = r1 \/
  (0 < r0 /\ hb = (r1 + 1) mod 16) \/
  (r0 <= 0 /\ hb = (r1 - 1) mod 16).
Proof.
  intros r1 r0 z Hr1 Hr0 Hnz Hz hb.
  unfold hb.
  destruct (Z.ltb 0 r0) eqn:Hr0_pos.
  - (* r0 > 0: r0 + z in [-261887, 523776] *)
    apply Z.ltb_lt in Hr0_pos.
    destruct (Z.leb (r0 + z) 261888) eqn:Hstay.
    + apply Z.leb_le in Hstay.
      left.
      replace (r1 * 523776 + r0 + z) with (r1 * 523776 + (r0 + z)) by ring.
      apply highbits_of_decomp; lia.
    + apply Z.leb_gt in Hstay.
      right; left. split; [lia |].
      destruct (Z.eq_dec r1 15) as [-> | Hr1_lt].
      * change ((15 + 1) mod 16) with 0.
        replace ((15 * 523776 + r0 + z) mod 8380417)
          with ((0 * 523776 + (r0 + z - 523777)) mod 8380417).
        -- apply highbits_of_decomp; lia.
        -- replace (15 * 523776 + r0 + z) with ((0 * 523776 + (r0 + z - 523777)) + 1 * 8380417) by ring.
           symmetry; apply Z_mod_plus_full.
      * rewrite (Z.mod_small (r1 + 1) 16) by lia.
        replace (r1 * 523776 + r0 + z) with ((r1 + 1) * 523776 + (r0 + z - 523776)) by ring.
        apply highbits_of_decomp; lia.
  - (* r0 <= 0: r0 + z in [-523776, 261888] *)
    apply Z.ltb_ge in Hr0_pos.
    destruct (Z.eq_dec r1 0) as [-> | Hr1_nz].
    + destruct (Z.leb (-261888) (r0 + z)) eqn:Hstay.
      * apply Z.leb_le in Hstay.
        left.
        replace (0 * 523776 + r0 + z) with (0 * 523776 + (r0 + z)) by ring.
        apply highbits_of_decomp; lia.
      * apply Z.leb_gt in Hstay.
        right; right. split; [lia |].
        change ((0 - 1) mod 16) with 15.
        replace ((0 * 523776 + r0 + z) mod 8380417)
          with ((15 * 523776 + (r0 + z + 523777)) mod 8380417).
        -- apply highbits_of_decomp; lia.
        -- replace (0 * 523776 + r0 + z) with ((15 * 523776 + (r0 + z + 523777)) + (-1) * 8380417) by ring.
           symmetry; apply Z_mod_plus_full.
    + specialize (Hnz Hr1_nz).
      destruct (Z.ltb (-261888) (r0 + z)) eqn:Hstay.
      * apply Z.ltb_lt in Hstay.
        left.
        replace (r1 * 523776 + r0 + z) with (r1 * 523776 + (r0 + z)) by ring.
        apply highbits_of_decomp; lia.
      * apply Z.ltb_ge in Hstay.
        right; right. split; [lia |].
        rewrite (Z.mod_small (r1 - 1) 16) by lia.
        replace (r1 * 523776 + r0 + z) with ((r1 - 1) * 523776 + (r0 + z + 523776)) by ring.
        apply highbits_of_decomp; lia.
Qed.

Theorem make_hint_use_hint_correct : forall r z : Z,
  0 <= r < mldsa_q ->
  -mldsa_gamma2 <= z <= mldsa_gamma2 ->
  use_hint (make_hint z r) r = highbits ((r + z) mod mldsa_q).
Proof.
  intros r z Hr Hz.
  unfold mldsa_q, mldsa_gamma2 in *.
  unfold use_hint, make_hint, highbits, decompose_m, mldsa_q.
  pose proof (decompose_reconstruct r Hr) as Hdec.
  unfold decompose_m, decompose_alpha, mldsa_q, mldsa_gamma2 in Hdec.
  destruct (decompose_spec r) as [r1 r0] eqn:Hd.
  simpl fst in *.
  destruct Hdec as [Hr1 [Hr0 [Hmod [Hnz _]]]].
  assert (Hrz_eq : (r + z) mod 8380417 = (r1 * 523776 + r0 + z) mod 8380417).
  { symmetry.
    replace (r1 * 523776 + r0 + z) with ((r1 * 523776 + r0 - r) + (r + z)) by ring.
    rewrite <- Zplus_mod_idemp_l, Hmod, Z.add_0_l. reflexivity. }
  destruct (Z.eqb r1 (fst (decompose_spec ((r + z) mod 8380417)))) eqn:Heq.
  - apply Z.eqb_eq in Heq. change (Z.eqb 0 1) with false. exact Heq.
  - apply Z.eqb_neq in Heq.
    change (Z.eqb 1 1) with true.
    pose proof (highbits_add_decomp_step r1 r0 z Hr1 Hr0 ltac:(intros H; specialize (Hnz H); lia) Hz) as Hstep.
    unfold highbits in Hstep.
    rewrite <- Hrz_eq in Hstep.
    destruct Hstep as [Hsame | [[Hpos Hinc] | [Hnonpos Hdec1]]].
    + exfalso; apply Heq; symmetry; exact Hsame.
    + rewrite (proj2 (Z.ltb_lt 0 r0) Hpos). symmetry; exact Hinc.
    + rewrite (proj2 (Z.ltb_ge 0 r0) Hnonpos). symmetry; exact Hdec1.
Qed.

Theorem highbits_add_small_eq : forall r e : Z,
  0 <= r < mldsa_q ->
  Z.abs (lowbits r) < mldsa_gamma2 - mldsa_beta ->
  Z.abs e <= mldsa_beta ->
  highbits ((r + e) mod mldsa_q) = highbits r.
Proof.
  intros r e Hr Hlow He.
  unfold mldsa_q, mldsa_gamma2, mldsa_beta in *.
  unfold highbits, lowbits in *.
  pose proof (decompose_reconstruct r Hr) as Hdec.
  unfold decompose_m, decompose_alpha, mldsa_q, mldsa_gamma2 in Hdec.
  destruct (decompose_spec r) as [r1 r0] eqn:Hd.
  simpl fst in *; simpl snd in *.
  destruct Hdec as [Hr1 [Hr0 [Hmod [Hnz _]]]].
  assert (Hre_eq : (r + e) mod 8380417 = (r1 * 523776 + (r0 + e)) mod 8380417).
  { symmetry.
    replace (r1 * 523776 + (r0 + e)) with ((r1 * 523776 + r0 - r) + (r + e)) by ring.
    rewrite <- Zplus_mod_idemp_l, Hmod, Z.add_0_l. reflexivity. }
  rewrite Hre_eq.
  apply highbits_of_decomp; lia.
Qed.
