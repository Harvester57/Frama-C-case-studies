(** * RFC 5639 brainpoolP256r1 Prime Field, Constructive Primality Certificates, Fermat's Little Theorem, and Modular Square Root
 *
 * Track B (Rocq 9.2, zero axioms, zero Admitted, zero classical logic).
 *
 * Proves constructively:
 *   - Generic modular field operations, zpow_mod, fpow_bits, fsqrn, fdiv2
 *   - Constructive Fermat's Little Theorem for any prime p
 *   - Constructive Pocklington primality theorem (1-factor and 2-factor)
 *   - Machine-checked primality of RFC 5639 brainpoolP256r1 base field prime BP256_P (13 nodes)
 *     and group order BP256_N (9 nodes) via Phase 0 pure-Pocklington factor trees (base a = 2)
 *   - Constructive modular inverse correctness over F_{BP256_P} and F_{BP256_N}
 *   - BP256_P mod 4 = 3, non-singularity of brainpoolP256r1, and absence of 2-torsion points
 *     (irreducibility certificate of x^3 + BP256_A*x + BP256_B over F_{BP256_P})
 *   - Universal square-root correctness mp_mod_sqrt_correct via FP_ModSqrt
 *   - Generator G on curve brainpoolP256r1
 *)

From Stdlib Require Import ZArith Znumtheory Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Generic Prime Field Arithmetic *)

Definition fadd (p a b : Z) : Z := (a + b) mod p.
Definition fsub (p a b : Z) : Z := (a - b) mod p.
Definition fneg (p a : Z) : Z := if Z.eqb (a mod p) 0 then 0 else p - (a mod p).
Definition fmul (p a b : Z) : Z := (a * b) mod p.
Definition fsqr (p a : Z) : Z := (a * a) mod p.
Definition fdiv2 (p a : Z) : Z := if Z.eqb (a mod 2) 0 then a / 2 else (a + p) / 2.

Definition fmul2 (p x : Z) : Z := fadd p x x.
Definition fmul3 (p x : Z) : Z := fadd p (fadd p x x) x.
Definition fmul4 (p x : Z) : Z := fmul2 p (fmul2 p x).
Definition fmul8 (p x : Z) : Z := fmul2 p (fmul4 p x).

Fixpoint fsqrn (p a : Z) (n : nat) : Z :=
  match n with
  | O => a mod p
  | S n' => fsqr p (fsqrn p a n')
  end.

Fixpoint fpow_bits (p a e : Z) (nbits : nat) : Z :=
  match nbits with
  | O => 1 mod p
  | S n' =>
      let prev := fpow_bits p a (e / 2) n' in
      let sq := fsqr p prev in
      if Z.eqb (e mod 2) 1 then fmul p sq a else sq
  end.

Fixpoint zpow_mod_pos (a : Z) (e : positive) (m : Z) : Z :=
  match e with
  | xH => a mod m
  | xO e' =>
      let r := zpow_mod_pos a e' m in
      (r * r) mod m
  | xI e' =>
      let r := zpow_mod_pos a e' m in
      (((r * r) mod m) * a) mod m
  end.

Definition zpow_mod (a e m : Z) : Z :=
  match e with
  | Z0 => 1 mod m
  | Zpos pe => zpow_mod_pos a pe m
  | Zneg _ => 0
  end.

Definition finv (p a : Z) : Z := zpow_mod a (p - 2) p.
Definition fdiv (p a b : Z) : Z := fmul p a (finv p b).

Lemma zpow_mod_pos_spec : forall a pe m,
  m > 0 -> zpow_mod_pos a pe m = (a ^ Zpos pe) mod m.
Proof.
  intros a pe m Hm.
  induction pe as [pe' IH | pe' IH |].
  - simpl zpow_mod_pos. rewrite IH.
    replace (Z.pos pe'~1) with (Z.pos pe' + Z.pos pe' + 1) by lia.
    rewrite !Z.pow_add_r by lia. rewrite Z.pow_1_r.
    rewrite <- Z.mul_mod by lia.
    rewrite Zmult_mod_idemp_l. reflexivity.
  - simpl zpow_mod_pos. rewrite IH.
    replace (Z.pos pe'~0) with (Z.pos pe' + Z.pos pe') by lia.
    rewrite Z.pow_add_r by lia.
    rewrite <- Z.mul_mod by lia. reflexivity.
  - simpl zpow_mod_pos. rewrite Z.pow_1_r. reflexivity.
Qed.

Lemma zpow_mod_spec : forall a e m,
  m > 0 -> 0 <= e -> zpow_mod a e m = (a ^ e) mod m.
Proof.
  intros a e m Hm He.
  destruct e as [| pe | ne].
  - reflexivity.
  - apply zpow_mod_pos_spec; lia.
  - lia.
Qed.

Lemma fpow_bits_spec : forall p a nbits e,
  p > 1 -> 0 <= e ->
  fpow_bits p a e nbits = (a ^ (e mod (2 ^ Z.of_nat nbits))) mod p.
Proof.
  intros p a nbits.
  induction nbits as [| n' IH]; intros e Hp He.
  - simpl. rewrite Z.mod_1_r, Z.pow_0_r. reflexivity.
  - simpl fpow_bits.
    rewrite IH by (lia || apply Z.div_pos; lia).
    assert (Hpow : 2 ^ Z.of_nat (S n') = 2 * 2 ^ Z.of_nat n').
    { rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. }
    assert (Hpos : 0 < 2 ^ Z.of_nat n') by (apply Z.pow_pos_nonneg; lia).
    assert (Hmod : e mod (2 ^ Z.of_nat (S n')) =
                   2 * ((e / 2) mod (2 ^ Z.of_nat n')) + (e mod 2)).
    { rewrite Hpow.
      assert (Heq : e = 2 * (e / 2) + e mod 2) by (apply Z.div_mod; lia).
      assert (Hrem : 0 <= e mod 2 < 2) by (apply Z.mod_pos_bound; lia).
      assert (Hdm : e / 2 = (2 ^ Z.of_nat n') * ((e / 2) / (2 ^ Z.of_nat n')) +
                            (e / 2) mod (2 ^ Z.of_nat n')) by (apply Z.div_mod; lia).
      assert (Hdmr : 0 <= (e / 2) mod (2 ^ Z.of_nat n') < 2 ^ Z.of_nat n')
        by (apply Z.mod_pos_bound; lia).
      assert (Hlhs : e = (2 * ((e / 2) mod (2 ^ Z.of_nat n')) + e mod 2) +
                         ((e / 2) / (2 ^ Z.of_nat n')) * (2 * 2 ^ Z.of_nat n')) by lia.
      rewrite Hlhs at 1.
      rewrite Z.mod_add by lia.
      rewrite Z.mod_small by lia. reflexivity. }
    assert (Hmb : 0 <= (e / 2) mod (2 ^ Z.of_nat n')) by (apply Z.mod_pos_bound; lia).
    assert (Hr : e mod 2 = 0 \/ e mod 2 = 1).
    { pose proof (Z.mod_pos_bound e 2 ltac:(lia)). lia. }
    unfold fsqr, fmul.
    rewrite <- Z.mul_mod by lia.
    rewrite <- Z.pow_add_r by lia.
    replace ((e / 2) mod 2 ^ Z.of_nat n' + (e / 2) mod 2 ^ Z.of_nat n')
      with (2 * ((e / 2) mod 2 ^ Z.of_nat n')) by lia.
    rewrite Hmod.
    destruct Hr as [Hr0 | Hr1].
    + rewrite Hr0. change (0 =? 1) with false. rewrite Z.add_0_r. reflexivity.
    + rewrite Hr1. change (1 =? 1) with true. rewrite Zmult_mod_idemp_l.
      rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. reflexivity.
Qed.

Lemma fpow_bits_eq_zpow_mod : forall p a e nbits,
  p > 1 -> 0 <= e < 2 ^ Z.of_nat nbits ->
  fpow_bits p a e nbits = zpow_mod a e p.
Proof.
  intros p a e nbits Hp He.
  rewrite fpow_bits_spec by lia.
  rewrite (Z.mod_small e) by lia.
  rewrite zpow_mod_spec by lia.
  reflexivity.
Qed.

Lemma fsqrn_spec : forall p a n,
  p > 0 -> fsqrn p a n = (a ^ (2 ^ Z.of_nat n)) mod p.
Proof.
  intros p a n Hp.
  induction n as [| n' IH].
  - simpl fsqrn. rewrite Z.pow_0_r, Z.pow_1_r. reflexivity.
  - simpl fsqrn. rewrite IH. unfold fsqr.
    rewrite <- Z.mul_mod by lia.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    assert (Hpos : 0 <= 2 ^ Z.of_nat n') by (apply Z.pow_nonneg; lia).
    rewrite <- Z.pow_add_r by lia.
    f_equal. f_equal. lia.
Qed.

Lemma zpow_mod_base_compat : forall m a e,
  m > 0 -> 0 <= e -> ((a mod m) ^ e) mod m = (a ^ e) mod m.
Proof.
  intros m a e Hm He.
  replace e with (Z.of_nat (Z.to_nat e)) by lia.
  induction (Z.to_nat e) as [| n IH].
  - reflexivity.
  - rewrite Nat2Z.inj_succ, !Z.pow_succ_r by lia.
    rewrite Z.mul_mod by lia.
    rewrite Z.mod_mod by lia.
    rewrite IH.
    rewrite <- Z.mul_mod by lia. reflexivity.
Qed.

Lemma fneg_mod : forall p a, p > 0 -> fneg p a = (- a) mod p.
Proof.
  intros p a Hp. unfold fneg.
  destruct (Z.eqb_spec (a mod p) 0) as [H0 | Hnz].
  - assert (Hdiv : (p | a)) by (apply Z.mod_divide; lia).
    destruct Hdiv as [k Hk]. subst a.
    replace (- (k * p)) with ((- k) * p) by lia.
    rewrite Z.mod_mul by lia. reflexivity.
  - pose proof (Z.mod_pos_bound a p ltac:(lia)) as Hb.
    assert (Heq : - a = (- (a / p) - 1) * p + (p - a mod p)).
    { pose proof (Z.div_mod a p ltac:(lia)). lia. }
    rewrite Heq, Z.add_comm, Z.mod_add by lia.
    rewrite (Z.mod_small (p - a mod p)) by lia. reflexivity.
Qed.

Lemma fdiv2_spec : forall p a,
  p > 2 -> p mod 2 = 1 -> 0 <= a < p ->
  0 <= fdiv2 p a < p /\ (2 * fdiv2 p a) mod p = a.
Proof.
  intros p a Hp Hodd Ha. unfold fdiv2.
  destruct (Z.eqb_spec (a mod 2) 0) as [Hev | Hno].
  - pose proof (Z.div_mod a 2 ltac:(lia)).
    split; [lia |].
    replace (2 * (a / 2)) with a by lia.
    apply Z.mod_small; lia.
  - pose proof (Z.mod_pos_bound a 2 ltac:(lia)).
    assert (Ha1 : a mod 2 = 1) by lia.
    pose proof (Z.div_mod a 2 ltac:(lia)).
    pose proof (Z.div_mod p 2 ltac:(lia)).
    assert (Hsum : (a + p) / 2 = a / 2 + p / 2 + 1).
    { replace (a + p) with (2 * (a / 2 + p / 2 + 1)) by lia.
      rewrite Z.mul_comm, Z.div_mul by lia. reflexivity. }
    rewrite Hsum.
    split; [lia |].
    replace (2 * (a / 2 + p / 2 + 1)) with (a + 1 * p) by lia.
    rewrite Z.mod_add by lia.
    apply Z.mod_small; lia.
Qed.

(** ** 2. Constructive Fermat's Little Theorem (via Binomial Theorem) *)

Fixpoint fact_Z (n : nat) : Z :=
  match n with
  | O => 1
  | S n' => Z.of_nat (S n') * fact_Z n'
  end.

Fixpoint choose_Z (n k : nat) : Z :=
  match n, k with
  | _, O => 1
  | O, S _ => 0
  | S n', S k' => choose_Z n' k' + choose_Z n' (S k')
  end.

Lemma choose_Z_0 : forall n, choose_Z n 0 = 1.
Proof. destruct n; reflexivity. Qed.

Lemma choose_Z_gt : forall n k, (n < k)%nat -> choose_Z n k = 0.
Proof.
  induction n as [| n' IH]; intros k Hlt; destruct k as [| k']; simpl; try lia.
  rewrite !IH by lia. lia.
Qed.

Lemma choose_Z_diag : forall n, choose_Z n n = 1.
Proof.
  induction n as [| n' IH]; simpl; [reflexivity |].
  rewrite IH, choose_Z_gt by lia. lia.
Qed.

Lemma choose_Z_fact : forall n k,
  (k <= n)%nat ->
  choose_Z n k * fact_Z k * fact_Z (n - k) = fact_Z n.
Proof.
  induction n as [| n' IH]; intros k Hle.
  - assert (k = 0%nat) by lia. subst. reflexivity.
  - destruct k as [| k'].
    + change (choose_Z (S n') 0) with 1. change (fact_Z 0) with 1. rewrite Nat.sub_0_r. ring.
    + destruct (Nat.eq_dec k' n') as [Heq | Hneq].
      * subst k'. rewrite choose_Z_diag, Nat.sub_diag. change (fact_Z 0) with 1. ring.
      * simpl choose_Z.
        replace (S n' - S k')%nat with (n' - k')%nat by lia.
        assert (H1 := IH k' ltac:(lia)).
        assert (H2 := IH (S k') ltac:(lia)).
        assert (Hsub : (n' - k' = S (n' - S k'))%nat) by lia.
        assert (Hfact_sub : fact_Z (n' - k') = Z.of_nat (n' - k') * fact_Z (n' - S k')).
        { rewrite Hsub at 1.
          change (fact_Z (S (n' - S k'))) with (Z.of_nat (S (n' - S k')) * fact_Z (n' - S k')).
          f_equal. lia. }
        change (fact_Z (S n')) with (Z.of_nat (S n') * fact_Z n').
        rewrite Hfact_sub.
        assert (Hfk : fact_Z (S k') = Z.of_nat (S k') * fact_Z k') by reflexivity.
        rewrite Hfk in H2 |- *.
        assert (Hlhs :
          (choose_Z n' k' + choose_Z n' (S k')) * (Z.of_nat (S k') * fact_Z k') *
            (Z.of_nat (n' - k') * fact_Z (n' - S k')) =
          Z.of_nat (S k') * (choose_Z n' k' * fact_Z k' * fact_Z (n' - k')) +
          Z.of_nat (n' - k') * (choose_Z n' (S k') * (Z.of_nat (S k') * fact_Z k') * fact_Z (n' - S k'))).
        { rewrite Hfact_sub. ring. }
        rewrite Hlhs, H1, H2.
        replace (Z.of_nat (S k') * fact_Z n' + Z.of_nat (n' - k') * fact_Z n')
          with ((Z.of_nat (S k') + Z.of_nat (n' - k')) * fact_Z n') by ring.
        replace (Z.of_nat (S k') + Z.of_nat (n' - k')) with (Z.of_nat (S n')) by lia.
        reflexivity.
Qed.

Lemma prime_rel_prime_fact : forall p k,
  prime p -> (Z.of_nat k < p) -> Z.coprime p (fact_Z k).
Proof.
  intros p k Hp Hlt.
  apply prime_alt in Hp.
  induction k as [| k' IH].
  - change (fact_Z 0) with 1. unfold Z.coprime. rewrite Z.gcd_1_r. reflexivity.
  - change (fact_Z (S k')) with (Z.of_nat (S k') * fact_Z k').
    apply Z.coprime_mul_r.
    + apply Z.coprime_prime_small; [exact Hp | lia].
    + apply IH; lia.
Qed.

Lemma prime_divides_choose : forall p k,
  prime p -> (0 < k)%nat -> (Z.of_nat k < p) ->
  (p | choose_Z (Z.to_nat p) k).
Proof.
  intros p k Hp Hk0 Hkp.
  assert (Hp2 : 2 <= p) by (destruct Hp; lia).
  set (n := Z.to_nat p).
  assert (Hn : Z.of_nat n = p) by (unfold n; lia).
  assert (Hcf := choose_Z_fact n k ltac:(lia)).
  assert (Hp_div_fn : (p | fact_Z n)).
  { destruct n as [| n']; [lia |].
    change (fact_Z (S n')) with (Z.of_nat (S n') * fact_Z n').
    rewrite Hn. exists (fact_Z n'). ring. }
  rewrite <- Hcf in Hp_div_fn.
  assert (Hrp1 : Z.coprime p (fact_Z k)) by (apply prime_rel_prime_fact; [exact Hp | lia]).
  assert (Hrp2 : Z.coprime p (fact_Z (n - k))) by (apply prime_rel_prime_fact; [exact Hp | lia]).
  assert (Hrp12 : Z.coprime p (fact_Z k * fact_Z (n - k)))
    by (apply Z.coprime_mul_r; assumption).
  replace (choose_Z n k * fact_Z k * fact_Z (n - k))
    with ((fact_Z k * fact_Z (n - k)) * choose_Z n k) in Hp_div_fn by ring.
  eapply Z.gauss; [exact Hp_div_fn | exact Hrp12].
Qed.

Fixpoint binom_sum (a : Z) (n k : nat) : Z :=
  match k with
  | O => choose_Z n 0 * a ^ 0
  | S k' => binom_sum a n k' + choose_Z n (S k') * a ^ Z.of_nat (S k')
  end.

Lemma binom_sum_shift : forall a n k,
  binom_sum a (S n) (S k) =
    binom_sum a n (S k) + a * binom_sum a n k.
Proof.
  intros a n k.
  induction k as [| k' IH].
  - destruct n; [unfold binom_sum, choose_Z; rewrite Z.pow_0_r, Z.pow_1_r; ring |].
    change (binom_sum a (S (S n)) 1) with (choose_Z (S (S n)) 0 * a ^ 0 + choose_Z (S (S n)) 1 * a ^ 1).
    change (binom_sum a (S n) 1) with (choose_Z (S n) 0 * a ^ 0 + choose_Z (S n) 1 * a ^ 1).
    change (binom_sum a (S n) 0) with (choose_Z (S n) 0 * a ^ 0).
    change (choose_Z (S (S n)) 1) with (choose_Z (S n) 0 + choose_Z (S n) 1).
    rewrite !choose_Z_0, Z.pow_0_r, Z.pow_1_r. ring.
  - change (binom_sum a (S n) (S (S k')))
      with (binom_sum a (S n) (S k') +
            choose_Z (S n) (S (S k')) * a ^ Z.of_nat (S (S k'))).
    rewrite IH.
    change (binom_sum a n (S (S k')))
      with (binom_sum a n (S k') +
            choose_Z n (S (S k')) * a ^ Z.of_nat (S (S k'))).
    change (binom_sum a n (S k'))
      with (binom_sum a n k' +
            choose_Z n (S k') * a ^ Z.of_nat (S k')).
    change (choose_Z (S n) (S (S k'))) with (choose_Z n (S k') + choose_Z n (S (S k'))).
    replace (a ^ Z.of_nat (S (S k'))) with (a * a ^ Z.of_nat (S k')).
    2:{ rewrite (Nat2Z.inj_succ (S k')), Z.pow_succ_r by lia. reflexivity. }
    ring.
Qed.

Lemma binomial_one_plus : forall a n,
  (a + 1) ^ Z.of_nat n = binom_sum a n n.
Proof.
  intros a n.
  induction n as [| n' IH].
  - reflexivity.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    rewrite IH.
    rewrite binom_sum_shift.
    change (binom_sum a n' (S n'))
      with (binom_sum a n' n' + choose_Z n' (S n') * a ^ Z.of_nat (S n')).
    rewrite choose_Z_gt by lia.
    ring.
Qed.

Lemma binom_mid_div : forall p a k,
  prime p -> (0 < k)%nat -> (Z.of_nat k < p) ->
  (p | binom_sum a (Z.to_nat p) k - 1).
Proof.
  intros p a k Hp Hk0 Hkp.
  induction k as [| k' IH]; [lia |].
  destruct k' as [| k''].
  - change (binom_sum a (Z.to_nat p) 1)
      with (choose_Z (Z.to_nat p) 0 * a ^ 0 + choose_Z (Z.to_nat p) 1 * a ^ 1).
    rewrite choose_Z_0, Z.pow_0_r, Z.pow_1_r.
    replace (1 * 1 + choose_Z (Z.to_nat p) 1 * a - 1)
      with (choose_Z (Z.to_nat p) 1 * a) by ring.
    apply Z.divide_mul_l. apply prime_divides_choose; [exact Hp | lia | lia].
  - change (binom_sum a (Z.to_nat p) (S (S k'')))
      with (binom_sum a (Z.to_nat p) (S k'') +
            choose_Z (Z.to_nat p) (S (S k'')) * a ^ Z.of_nat (S (S k''))).
    replace (binom_sum a (Z.to_nat p) (S k'') +
             choose_Z (Z.to_nat p) (S (S k'')) * a ^ Z.of_nat (S (S k'')) - 1)
      with ((binom_sum a (Z.to_nat p) (S k'') - 1) +
            choose_Z (Z.to_nat p) (S (S k'')) * a ^ Z.of_nat (S (S k''))) by ring.
    apply Z.divide_add_r.
    + apply IH; lia.
    + apply Z.divide_mul_l. apply prime_divides_choose; [exact Hp | lia | lia].
Qed.

Lemma freshman_dream_succ : forall p a,
  prime p -> ((a + 1) ^ p) mod p = (a ^ p + 1) mod p.
Proof.
  intros p a Hp.
  assert (Hp2 : 2 <= p) by (destruct Hp; lia).
  remember (Z.to_nat p) as n eqn:En.
  assert (Hn : Z.of_nat n = p) by lia.
  rewrite <- Hn. rewrite binomial_one_plus.
  destruct n as [| n']; [lia |].
  change (binom_sum a (S n') (S n'))
    with (binom_sum a (S n') n' + choose_Z (S n') (S n') * a ^ Z.of_nat (S n')).
  rewrite choose_Z_diag.
  assert (Hmid : (p | binom_sum a (S n') n' - 1)).
  { rewrite En. apply binom_mid_div; [exact Hp | lia | lia]. }
  destruct Hmid as [q Hq].
  replace (binom_sum a (S n') n' + 1 * a ^ Z.of_nat (S n'))
    with ((a ^ Z.of_nat (S n') + 1) + q * p) by lia.
  rewrite Hn, Z.mod_add by lia. reflexivity.
Qed.

Lemma fermat_pow_p_nat : forall p (k : nat),
  prime p -> (Z.of_nat k ^ p) mod p = (Z.of_nat k) mod p.
Proof.
  intros p k Hp.
  assert (Hp2 : 2 <= p) by (destruct Hp; lia).
  induction k as [| k' IH].
  - simpl. rewrite Z.pow_0_l by lia. reflexivity.
  - rewrite Nat2Z.inj_succ.
    replace (Z.succ (Z.of_nat k')) with (Z.of_nat k' + 1) by lia.
    rewrite freshman_dream_succ by exact Hp.
    rewrite <- Zplus_mod_idemp_l, IH, Zplus_mod_idemp_l.
    reflexivity.
Qed.

Theorem fermat_little_theorem : forall p a,
  prime p -> 0 < a < p -> (a ^ (p - 1)) mod p = 1.
Proof.
  intros p a Hp Ha.
  assert (Hp2 : 2 <= p) by (destruct Hp; lia).
  assert (Hnat : (a ^ p) mod p = a mod p).
  { replace a with (Z.of_nat (Z.to_nat a)) by lia.
    apply fermat_pow_p_nat; exact Hp. }
  assert (Hdiv : (p | a ^ p - a)).
  { apply Z.mod_divide; [lia |].
    rewrite Zminus_mod, Hnat, Z.sub_diag, Z.mod_0_l by lia. reflexivity. }
  replace (a ^ p - a) with (a * (a ^ (p - 1) - 1)) in Hdiv.
  2:{ rewrite Z.mul_sub_distr_l, Z.mul_1_r.
      replace (a * a ^ (p - 1)) with (a ^ 1 * a ^ (p - 1)) by (rewrite Z.pow_1_r; ring).
      rewrite <- Z.pow_add_r by lia. f_equal. f_equal. lia. }
  assert (Hrp : Z.coprime p a) by (apply Z.coprime_prime_small; [apply prime_alt; exact Hp | lia]).
  assert (Hdiv2 : (p | a ^ (p - 1) - 1)) by (eapply Z.gauss; [exact Hdiv | exact Hrp]).
  destruct Hdiv2 as [q Hq].
  replace (a ^ (p - 1)) with (1 + q * p) by lia.
  rewrite Z.mod_add by lia.
  apply Z.mod_small; lia.
Qed.

Theorem fermat_pow_p : forall p a,
  prime p -> (a ^ p) mod p = a mod p.
Proof.
  intros p a Hp.
  assert (Hp2 : 2 <= p) by (destruct Hp; lia).
  rewrite <- zpow_mod_base_compat by lia.
  pose proof (Z.mod_pos_bound a p ltac:(lia)) as Hb.
  replace (a mod p) with (Z.of_nat (Z.to_nat (a mod p))) by lia.
  rewrite fermat_pow_p_nat by exact Hp.
  replace (Z.of_nat (Z.to_nat (a mod p))) with (a mod p) by lia.
  rewrite Z.mod_mod by lia. reflexivity.
Qed.

Theorem finv_spec : forall p a,
  prime p -> p > 2 -> 0 < a < p ->
  (a * finv p a) mod p = 1.
Proof.
  intros p a Hp Hp2 Ha.
  unfold finv. rewrite zpow_mod_spec by lia.
  rewrite Zmult_mod_idemp_r.
  replace (a * a ^ (p - 2)) with (a ^ (p - 1)).
  2:{ replace (p - 1) with (1 + (p - 2)) by lia.
      rewrite Z.pow_add_r, Z.pow_1_r by lia. reflexivity. }
  apply fermat_little_theorem; assumption.
Qed.

Theorem finv_bounds : forall p a,
  p > 1 -> 0 <= finv p a < p.
Proof.
  intros p a Hp. unfold finv.
  destruct (Z_le_gt_dec 0 (p - 2)) as [Hge | Hlt].
  - rewrite zpow_mod_spec by lia. apply Z.mod_pos_bound; lia.
  - destruct (p - 2) eqn:E; simpl; lia.
Qed.

Lemma finv_mod_compat : forall p a,
  p > 2 -> finv p (a mod p) = finv p a.
Proof.
  intros p a Hp. unfold finv.
  rewrite !zpow_mod_spec by lia.
  apply zpow_mod_base_compat; lia.
Qed.

Lemma prime_mul_zero : forall p a b,
  prime p -> (a * b) mod p = 0 -> a mod p = 0 \/ b mod p = 0.
Proof.
  intros p a b Hp H0.
  assert (Hp0 : p > 0) by (destruct Hp; lia).
  apply Z.mod_divide in H0; [| lia].
  apply prime_alt in Hp.
  apply (Z.divide_prime_mul a b p Hp) in H0.
  destruct H0 as [Ha | Hb]; [left | right]; (apply Z.mod_divide; [lia | assumption]).
Qed.

(** ** 3. Constructive Primality: Trial Division & Pocklington Certificates *)

Fixpoint no_div_fuel (n d : Z) (fuel : nat) : bool :=
  match fuel with
  | O => true
  | S fuel' =>
      if Z.ltb n (d * d) then true
      else if Z.eqb (n mod d) 0 then false
      else no_div_fuel n (d + 1) fuel'
  end.

Lemma no_div_fuel_sound : forall n fuel d,
  n > 1 -> 2 <= d -> n < (d + Z.of_nat fuel) * (d + Z.of_nat fuel) ->
  no_div_fuel n d fuel = true ->
  forall k, d <= k -> k * k <= n -> ~ (k | n).
Proof.
  intros n fuel.
  induction fuel as [| fuel' IH]; intros d Hn Hd Hbound Htrue k Hdk Hk2 Hdiv.
  - simpl in Hbound. nia.
  - simpl in Htrue.
    destruct (Z.ltb_spec n (d * d)) as [Hlt | Hge].
    + nia.
    + destruct (Z.eqb_spec (n mod d) 0) as [H0 | Hnz]; [discriminate |].
      destruct (Z.eq_dec k d) as [Heq | Hneq].
      * subst k. apply Hnz. apply Z.mod_divide; [lia | exact Hdiv].
      * apply (IH (d + 1) Hn ltac:(lia) ltac:(rewrite Nat2Z.inj_succ in Hbound; nia) Htrue k ltac:(lia) Hk2 Hdiv).
Qed.

Lemma small_prime_cert : forall n fuel,
  n > 1 -> n < (2 + Z.of_nat fuel) * (2 + Z.of_nat fuel) ->
  no_div_fuel n 2 fuel = true ->
  prime n.
Proof.
  intros n fuel Hn Hbound Htrue.
  assert (Hnodiv : forall k, 2 <= k -> k * k <= n -> ~ (k | n))
    by (apply (no_div_fuel_sound n fuel 2); lia || exact Htrue).
  apply prime_alt. split; [lia |].
  intros k Hk Hdiv.
  destruct Hdiv as [m Hm].
  assert (Hm2 : 2 <= m) by nia.
  destruct (Z_le_gt_dec (k * k) n) as [Hle | Hgt].
  - exact (Hnodiv k ltac:(lia) Hle (ex_intro _ m Hm)).
  - assert (Hm_sq : m * m <= n) by nia.
    exact (Hnodiv m Hm2 Hm_sq (ex_intro _ k (eq_trans Hm (Z.mul_comm m k)))).
Qed.

Lemma exists_prime_div_aux : forall bound m,
  1 < m -> m <= Z.of_nat bound -> exists r, prime r /\ (r | m).
Proof.
  induction bound as [| b' IH]; intros m Hm Hle; [lia |].
  assert (Hdec : (exists d, 2 <= d < m /\ (d | m)) \/ (forall d, 2 <= d < m -> ~ (d | m))).
  { cut (forall k, (k <= Z.to_nat m)%nat ->
         (exists d, 2 <= d < Z.of_nat k /\ (d | m)) \/ (forall d, 2 <= d < Z.of_nat k -> ~ (d | m))).
    { intro H. specialize (H (Z.to_nat m) ltac:(lia)).
      rewrite Z2Nat.id in H by lia. exact H. }
    induction k as [| k' IHk]; intros Hkle.
    - right. intros d Hd. lia.
    - destruct (IHk ltac:(lia)) as [[d [Hd Hdiv]] | Hno].
      + left. exists d. split; [lia | exact Hdiv].
      + destruct (Z_lt_ge_dec (Z.of_nat k') 2) as [Hlt2 | Hge2].
        * right. intros d Hd. lia.
        * destruct (Z.eqb_spec (m mod Z.of_nat k') 0) as [H0 | Hnz].
          -- left. exists (Z.of_nat k'). split; [lia | apply Z.mod_divide; lia || exact H0].
          -- right. intros d Hd Hdiv.
             destruct (Z.eq_dec d (Z.of_nat k')) as [Heq | Hneq].
             ++ subst d. apply Hnz. apply Z.mod_divide; [lia | exact Hdiv].
             ++ exact (Hno d ltac:(lia) Hdiv). }
  destruct Hdec as [[d [Hd Hdiv]] | Hno].
  - destruct (IH d ltac:(lia) ltac:(lia)) as [r [Hpr Hrd]].
    exists r. split; [exact Hpr | eapply Z.divide_trans; eauto].
  - exists m. split; [| apply Z.divide_refl].
    apply prime_alt. split; [lia |].
    intros k Hk Hdiv. exact (Hno k ltac:(lia) Hdiv).
Qed.

Lemma exists_prime_div : forall m, 1 < m -> exists r, prime r /\ (r | m).
Proof.
  intros m Hm. apply (exists_prime_div_aux (Z.to_nat m) m Hm). lia.
Qed.

Lemma zpow_mod_1_pow : forall r a e k,
  r > 1 -> 0 <= e -> 0 <= k ->
  (a ^ e) mod r = 1 ->
  (a ^ (e * k)) mod r = 1.
Proof.
  intros r a e k Hr He Hk H1.
  rewrite Z.pow_mul_r by lia.
  rewrite <- zpow_mod_base_compat by lia.
  rewrite H1, Z.pow_1_l by lia.
  apply Z.mod_small; lia.
Qed.

Lemma order_prime_div : forall r q a e,
  prime r -> prime q -> e > 0 ->
  (q | e) ->
  (a ^ e) mod r = 1 ->
  (a ^ (e / q)) mod r <> 1 ->
  (q | r - 1).
Proof.
  intros r q a e Hr Hq He Hqe Hae Hne.
  assert (Hr2 : 2 <= r) by (destruct Hr; lia).
  assert (Hq2 : 2 <= q) by (destruct Hq; lia).
  destruct (Z.eqb_spec ((r - 1) mod q) 0) as [Hdiv0 | Hndiv].
  - apply Z.mod_divide; lia || exact Hdiv0.
  - exfalso.
    assert (Hrp_qr : Z.coprime q (r - 1)).
    { apply Z.coprime_prime_l; [apply prime_alt; exact Hq |].
      intro Hdiv. apply Hndiv. apply Z.mod_divide; [lia | exact Hdiv]. }
    remember (e / q) as e' eqn:He'_def.
    assert (He_eq : e = q * e').
    { destruct Hqe as [k Hk]. rewrite He'_def, Hk, Z.div_mul by lia. lia. }
    assert (He'_pos : 0 < e').
    { destruct (Z_lt_ge_dec 0 e'); [exact l | exfalso].
      assert (q * e' <= 0) by (apply Z.mul_nonneg_nonpos; lia). lia. }
    remember (Z.gcd e (r - 1)) as g eqn:Hg_def.
    assert (Hge : (g | e)) by (rewrite Hg_def; apply Z.gcd_divide_l).
    assert (Hgr : (g | r - 1)) by (rewrite Hg_def; apply Z.gcd_divide_r).
    assert (Hg_pos : 0 < g).
    { pose proof (Z.gcd_nonneg e (r - 1)).
      assert (g <> 0) by (intro H0; rewrite Hg_def in H0; apply Z.gcd_eq_0_l in H0; lia). lia. }
    assert (Hrp_qg : Z.coprime q g).
    { apply Z.coprime_prime_l; [apply prime_alt; exact Hq |].
      intro Hqg.
      assert (Hqr : (q | r - 1)) by (eapply Z.divide_trans; [exact Hqg | exact Hgr]).
      apply Hndiv. apply Z.mod_divide; [lia | exact Hqr]. }
    assert (Hge' : (g | e')).
    { rewrite He_eq in Hge. eapply Z.gauss; [exact Hge | apply Z.Symmetric_coprime; exact Hrp_qg]. }
    assert (Har_nz : a mod r <> 0).
    { intro H0. rewrite <- zpow_mod_base_compat, H0, Z.pow_0_l in Hae by lia.
      rewrite Z.mod_0_l in Hae by lia. lia. }
    assert (Hferm : (a ^ (r - 1)) mod r = 1).
    { rewrite <- zpow_mod_base_compat by lia.
      pose proof (Z.mod_pos_bound a r ltac:(lia)).
      apply fermat_little_theorem; [exact Hr | lia]. }
    destruct (Z.gcd_bezout e (r - 1) g (eq_sym Hg_def)) as [u [v Hbez]].
    set (M := Z.abs u + Z.abs v + 1).
    assert (HM : 0 <= M /\ - u <= M /\ v <= M) by (clear; unfold M; lia).
    clearbody M.
    remember (u + M * (r - 1)) as u' eqn:Hu'_def.
    remember (M * e - v) as w' eqn:Hw'_def.
    assert (Hu' : 0 <= u').
    { rewrite Hu'_def. assert (M * 1 <= M * (r - 1)) by (apply Z.mul_le_mono_nonneg_l; clear - HM Hr2; lia). clear - HM H; lia. }
    assert (Hw' : 0 <= w').
    { rewrite Hw'_def. assert (M * 1 <= M * e) by (apply Z.mul_le_mono_nonneg_l; clear - HM He; lia). clear - HM H; lia. }
    assert (Hcomb : e * u' = g + (r - 1) * w') by (rewrite Hu'_def, Hw'_def, <- Hbez; ring).
    clear Hu'_def Hw'_def Hbez HM M u v Hg_def.
    assert (Hlhs : (a ^ (e * u')) mod r = 1) by (apply zpow_mod_1_pow; [clear - Hr2; lia | clear - He; lia | exact Hu' | exact Hae]).
    assert (Hrhs : (a ^ (g + (r - 1) * w')) mod r = (a ^ g) mod r).
    { assert (Hrw : 0 <= (r - 1) * w') by (apply Z.mul_nonneg_nonneg; [clear - Hr2; lia | exact Hw']).
      rewrite Z.pow_add_r by (clear - Hg_pos Hrw; lia).
      rewrite Z.mul_mod by (clear - Hr2; lia).
      rewrite (zpow_mod_1_pow r a (r - 1) w' ltac:(clear - Hr2; lia) ltac:(clear - Hr2; lia) Hw' Hferm).
      rewrite Z.mul_1_r, Z.mod_mod by (clear - Hr2; lia). reflexivity. }
    assert (Hag : (a ^ g) mod r = 1) by (rewrite <- Hrhs, <- Hcomb; exact Hlhs).
    destruct Hge' as [k Hk].
    assert (Hk0 : 0 <= k).
    { destruct (Z_le_gt_dec 0 k) as [Hle | Hlt]; [exact Hle | exfalso].
      assert (Hle0 : k * g <= 0) by (apply Z.mul_nonpos_nonneg; clear - Hlt Hg_pos; lia).
      clear - He'_pos Hk Hle0. lia. }
    apply Hne. rewrite Hk, Z.mul_comm.
    apply zpow_mod_1_pow; [clear - Hr2; lia | clear - Hg_pos; lia | exact Hk0 | exact Hag].
Qed.

Lemma pocklington_step_prime_div : forall n a q,
  n > 1 -> prime q -> (q | n - 1) ->
  zpow_mod a (n - 1) n = 1 ->
  Z.gcd (zpow_mod a ((n - 1) / q) n - 1) n = 1 ->
  forall r, prime r -> (r | n) -> (q | r - 1).
Proof.
  intros n a q Hn Hq Hqn Hferm Hgcd r Hr Hrn.
  assert (Hr2 : 2 <= r) by (destruct Hr; lia).
  assert (Hq2 : 2 <= q) by (destruct Hq; lia).
  assert (Hdiv_nn : 0 <= (n - 1) / q) by (apply Z.div_pos; lia).
  rewrite zpow_mod_spec in Hferm by lia.
  rewrite zpow_mod_spec in Hgcd by lia.
  assert (Hae : (a ^ (n - 1)) mod r = 1).
  { assert (Hdiv : (n | a ^ (n - 1) - 1)).
    { apply Z.mod_divide; [lia |].
      rewrite Zminus_mod, Hferm, (Z.mod_small 1 n ltac:(lia)), Z.sub_diag, Z.mod_0_l by lia. reflexivity. }
    assert (Hdivr : (r | a ^ (n - 1) - 1)) by (eapply Z.divide_trans; [exact Hrn | exact Hdiv]).
    destruct Hdivr as [k Hk].
    replace (a ^ (n - 1)) with (1 + k * r) by lia.
    rewrite Z.mod_add by lia. apply Z.mod_small; lia. }
  assert (Hne : (a ^ ((n - 1) / q)) mod r <> 1).
  { intro H1.
    assert (Hdivr : (r | a ^ ((n - 1) / q) mod n - 1)).
    { destruct Hrn as [m Hm].
      assert (Hmod_eq : (a ^ ((n - 1) / q) mod n) mod r = (a ^ ((n - 1) / q)) mod r).
      { remember (a ^ ((n - 1) / q)) as X eqn:EX.
        symmetry.
        rewrite (Z.div_mod X n ltac:(lia)) at 1.
        rewrite Hm at 1.
        replace (m * r * (X / n) + X mod n) with (X mod n + (m * (X / n)) * r) by ring.
        rewrite Z.mod_add by lia. reflexivity. }
      apply Z.mod_divide; [lia |].
      rewrite Zminus_mod, Hmod_eq, H1, (Z.mod_small 1 r ltac:(lia)), Z.sub_diag, Z.mod_0_l by lia. reflexivity. }
    assert (Hrg : (r | Z.gcd (a ^ ((n - 1) / q) mod n - 1) n)) by (apply Z.gcd_greatest; assumption).
    rewrite Hgcd in Hrg. apply Z.divide_pos_le in Hrg; lia. }
  apply (order_prime_div r q a (n - 1) Hr Hq ltac:(lia) Hqn Hae Hne).
Qed.

Lemma prime_from_factor_lb : forall n F,
  n > 1 -> F > 0 -> n < (F + 1) * (F + 1) ->
  (forall r, prime r -> (r | n) -> (F | r - 1)) ->
  prime n.
Proof.
  intros n F Hn HF Hbound Hlb.
  apply prime_alt. split; [lia |].
  intros g Hg Hgn.
  destruct Hgn as [m Hm].
  assert (Hm2 : 1 < m).
  { destruct (Z_lt_ge_dec 1 m); [exact l | exfalso].
    assert (m * g <= 1 * g) by (apply Z.mul_le_mono_nonneg_r; lia). lia. }
  destruct (exists_prime_div g ltac:(lia)) as [r1 [Hr1 Hr1g]].
  destruct (exists_prime_div m Hm2) as [r2 [Hr2 Hr2m]].
  assert (Hr1n : (r1 | n)) by (eapply Z.divide_trans; [exact Hr1g | exists m; exact Hm]).
  assert (Hr2n : (r2 | n)) by (eapply Z.divide_trans; [exact Hr2m | exists g; rewrite Z.mul_comm; exact Hm]).
  assert (H1 := Hlb r1 Hr1 Hr1n).
  assert (H2 := Hlb r2 Hr2 Hr2n).
  assert (Hr1_pos : 2 <= r1) by (destruct Hr1; lia).
  assert (Hr2_pos : 2 <= r2) by (destruct Hr2; lia).
  assert (Hr1_lb : F <= r1 - 1) by (apply Z.divide_pos_le; [lia | exact H1]).
  assert (Hr2_lb : F <= r2 - 1) by (apply Z.divide_pos_le; [lia | exact H2]).
  assert (Hr1_le : r1 <= g) by (apply Z.divide_pos_le; [lia | exact Hr1g]).
  assert (Hr2_le : r2 <= m) by (apply Z.divide_pos_le; [lia | exact Hr2m]).
  assert (Hlb1 : (F + 1) * (F + 1) <= r1 * r2) by (apply Z.mul_le_mono_nonneg; lia).
  assert (Hlb2 : r1 * r2 <= g * m) by (apply Z.mul_le_mono_nonneg; lia).
  assert (Hgm_eq : g * m = n) by (rewrite Z.mul_comm; symmetry; exact Hm).
  lia.
Qed.

Theorem pocklington_1 : forall n a q,
  n > 1 -> prime q -> (n - 1) mod q = 0 -> n < (q + 1) * (q + 1) ->
  zpow_mod a (n - 1) n = 1 ->
  Z.gcd (zpow_mod a ((n - 1) / q) n - 1) n = 1 ->
  prime n.
Proof.
  intros n a q Hn Hq Hdiv Hbound Hferm Hgcd.
  assert (Hq2 : 2 <= q) by (destruct Hq; lia).
  apply (prime_from_factor_lb n q Hn ltac:(lia) Hbound).
  intros r Hr Hrn.
  eapply pocklington_step_prime_div;
    [exact Hn | exact Hq | apply Z.mod_divide; [lia | exact Hdiv] | exact Hferm | exact Hgcd | exact Hr | exact Hrn].
Qed.

Theorem pocklington_2 : forall n a q1 q2,
  n > 1 -> prime q1 -> prime q2 -> q1 <> q2 ->
  (n - 1) mod q1 = 0 -> (n - 1) mod q2 = 0 ->
  n < (q1 * q2 + 1) * (q1 * q2 + 1) ->
  zpow_mod a (n - 1) n = 1 ->
  Z.gcd (zpow_mod a ((n - 1) / q1) n - 1) n = 1 ->
  Z.gcd (zpow_mod a ((n - 1) / q2) n - 1) n = 1 ->
  prime n.
Proof.
  intros n a q1 q2 Hn Hq1 Hq2 Hneq Hd1 Hd2 Hbound Hferm Hg1 Hg2.
  assert (Hq1_2 : 2 <= q1) by (destruct Hq1; lia).
  assert (Hq2_2 : 2 <= q2) by (destruct Hq2; lia).
  apply (prime_from_factor_lb n (q1 * q2) Hn ltac:(assert (0 < q1 * q2) by (apply Z.mul_pos_pos; lia); lia) Hbound).
  intros r Hr Hrn.
  assert (H1 : (q1 | r - 1))
    by (eapply pocklington_step_prime_div;
        [exact Hn | exact Hq1 | apply Z.mod_divide; [lia | exact Hd1] | exact Hferm | exact Hg1 | exact Hr | exact Hrn]).
  assert (H2 : (q2 | r - 1))
    by (eapply pocklington_step_prime_div;
        [exact Hn | exact Hq2 | apply Z.mod_divide; [lia | exact Hd2] | exact Hferm | exact Hg2 | exact Hr | exact Hrn]).
  assert (Hrp : Z.coprime q1 q2).
  { destruct (Z_lt_ge_dec q1 q2) as [Hlt | Hgt].
    - apply Z.Symmetric_coprime, Z.coprime_prime_small; [apply prime_alt; exact Hq2 | lia].
    - apply Z.coprime_prime_small; [apply prime_alt; exact Hq1 | lia]. }
  destruct H1 as [k1 Hk1]. rewrite Hk1 in H2.
  assert (H2' : (q2 | k1)) by (eapply Z.gauss; [rewrite Z.mul_comm in H2; exact H2 | apply Z.Symmetric_coprime; exact Hrp]).
  destruct H2' as [k2 Hk2]. exists k2. rewrite Hk1, Hk2. ring.
Qed.

(** ** 4. RFC 5639 brainpoolP256r1 Domain Constants (exact match to TR03111_RFC5639_MANIFEST.json) *)

Definition BP256_P : Z :=
  76884956397045344220809746629001649093037950200943055203735601445031516197751.

Definition BP256_N : Z :=
  76884956397045344220809746629001649092737531784414529538755519063063536359079.

Definition BP256_A : Z :=
  56698187605326110043627228396178346077120614539475214109386828188763884139993.

Definition BP256_B : Z :=
  17577232497321838841075697789794520262950426058923084567046852300633325438902.

Definition BP256_B3 : Z :=
  52731697491965516523227093369383560788851278176769253701140556901899976316706.

Definition BP256_GX : Z :=
  63243729749562333355292243550312970334778175571054726587095381623627144114786.

Definition BP256_GY : Z :=
  38218615093753523893122277964030810387585405539772602581557831887485717997975.

Definition BP256_SQRT_EXP : Z :=
  19221239099261336055202436657250412273259487550235763800933900361257879049438.

(** Concrete brainpoolP256r1 F_p and F_n operations *)
Definition FP_Add (a b : Z) : Z := fadd BP256_P a b.
Definition FP_Sub (a b : Z) : Z := fsub BP256_P a b.
Definition FP_Neg (a : Z) : Z := fneg BP256_P a.
Definition FP_Mul (a b : Z) : Z := fmul BP256_P a b.
Definition FP_Sqr (a : Z) : Z := fsqr BP256_P a.
Definition FP_Div2 (a : Z) : Z := fdiv2 BP256_P a.
Definition FP_SqrN (a : Z) (n : nat) : Z := fsqrn BP256_P a n.
Definition FP_Pow_bits (a e : Z) (nbits : nat) : Z := fpow_bits BP256_P a e nbits.
Definition FP_Inv (a : Z) : Z := fpow_bits BP256_P a (BP256_P - 2) 256.
Definition FP_ModSqrt (c : Z) : Z := fpow_bits BP256_P c BP256_SQRT_EXP 254.

Definition FN_Add (a b : Z) : Z := fadd BP256_N a b.
Definition FN_Sub (a b : Z) : Z := fsub BP256_N a b.
Definition FN_Mul (a b : Z) : Z := fmul BP256_N a b.
Definition FN_Sqr (a : Z) : Z := fsqr BP256_N a.
Definition FN_Pow_bits (a e : Z) (nbits : nat) : Z := fpow_bits BP256_N a e nbits.
Definition FN_Inv (a : Z) : Z := fpow_bits BP256_N a (BP256_N - 2) 256.

(** ** 5. Constructive Pure-Pocklington Primality Proofs for BP256_P and BP256_N *)

Ltac prove_small_prime :=
  apply (small_prime_cert _ 30); [lia | lia | vm_compute; reflexivity].

Ltac prove_pock1 q Hq :=
  apply (pocklington_1 _ 2 q);
  [apply Z.gt_lt_iff, Z.ltb_lt; vm_cast_no_check (eq_refl true)
  | exact Hq
  | vm_cast_no_check (eq_refl 0)
  | apply Z.ltb_lt; vm_cast_no_check (eq_refl true)
  | vm_cast_no_check (eq_refl 1)
  | vm_cast_no_check (eq_refl 1)].

Ltac prove_pock2 q1 Hq1 q2 Hq2 :=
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

(* Leaf primes < 700 *)
Lemma prime_37  : prime 37.  Proof. prove_small_prime. Qed.
Lemma prime_277 : prime 277. Proof. prove_small_prime. Qed.
Lemma prime_659 : prime 659. Proof. prove_small_prime. Qed.

(* BP256_P pure-Pocklington tree (13 nodes: 2 leaves, 10 pocklington_1, 1 pocklington_2) *)
Lemma prime_p_a1 : prime 1259.
Proof. prove_pock1 37 prime_37. Qed.

Lemma prime_p_a2 : prime 921589.
Proof. prove_pock1 1259 prime_p_a1. Qed.

Lemma prime_p_a3 : prime 3686357.
Proof. prove_pock1 921589 prime_p_a2. Qed.

Lemma prime_p_a4 : prime 719569513687.
Proof. prove_pock1 3686357 prime_p_a3. Qed.

Lemma prime_p_b1 : prime 1109.
Proof. prove_pock1 277 prime_277. Qed.

Lemma prime_p_b2 : prime 13309.
Proof. prove_pock1 1109 prime_p_b1. Qed.

Lemma prime_p_b3 : prime 10434257.
Proof. prove_pock1 13309 prime_p_b2. Qed.

Lemma prime_p_b4 : prime 187816627.
Proof. prove_pock1 10434257 prime_p_b3. Qed.

Lemma prime_p_2 : prime 49712609355733181957277501974736893.
Proof.
  prove_pock2 719569513687 prime_p_a4
              187816627 prime_p_b4.
Qed.

Lemma prime_p_1 : prime 3059213862715144055733503214373292934438943635608167530247.
Proof.
  prove_pock1 49712609355733181957277501974736893 prime_p_2.
Qed.

Theorem bp256_p_prime : prime BP256_P.
Proof.
  unfold BP256_P.
  prove_pock1 3059213862715144055733503214373292934438943635608167530247 prime_p_1.
Qed.

(* BP256_N pure-Pocklington chain (9 nodes: 1 leaf, 8 pocklington_1) *)
Lemma prime_n_7 : prime 1319.
Proof. prove_pock1 659 prime_659. Qed.

Lemma prime_n_6 : prime 50123.
Proof. prove_pock1 1319 prime_n_7. Qed.

Lemma prime_n_5 : prime 41802583.
Proof. prove_pock1 50123 prime_n_6. Qed.

Lemma prime_n_4 : prime 1674656872585139.
Proof. prove_pock1 41802583 prime_n_5. Qed.

Lemma prime_n_3 : prime 190455129210693390224369129.
Proof. prove_pock1 1674656872585139 prime_n_4. Qed.

Lemma prime_n_2 : prime 114430077720284863765762092766225391679591020381.
Proof. prove_pock1 190455129210693390224369129 prime_n_3. Qed.

Lemma prime_n_1 : prime 4271386466502519123378319257166758282929862876911918307708639947947974242171.
Proof.
  prove_pock1 114430077720284863765762092766225391679591020381 prime_n_2.
Qed.

Theorem bp256_n_prime : prime BP256_N.
Proof.
  unfold BP256_N.
  prove_pock1 4271386466502519123378319257166758282929862876911918307708639947947974242171 prime_n_1.
Qed.

(** ** 6. Fermat Inverse Correctness for F_{BP256_P} and F_{BP256_N} *)

Lemma fp_inv_eq_finv : forall a, FP_Inv a = finv BP256_P a.
Proof.
  intro a. unfold FP_Inv, finv.
  apply fpow_bits_eq_zpow_mod; [unfold BP256_P; lia |].
  split; [unfold BP256_P; lia |].
  change (2 ^ Z.of_nat 256) with (2 ^ 256).
  assert (Hlt : BP256_P - 2 < 2 ^ 256) by (unfold BP256_P; vm_compute; reflexivity).
  exact Hlt.
Qed.

Lemma fn_inv_eq_finv : forall a, FN_Inv a = finv BP256_N a.
Proof.
  intro a. unfold FN_Inv, finv.
  apply fpow_bits_eq_zpow_mod; [unfold BP256_N; lia |].
  split; [unfold BP256_N; lia |].
  change (2 ^ Z.of_nat 256) with (2 ^ 256).
  assert (Hlt : BP256_N - 2 < 2 ^ 256) by (unfold BP256_N; vm_compute; reflexivity).
  exact Hlt.
Qed.

Theorem fp_inv_correct : forall a,
  0 < a < BP256_P -> (a * FP_Inv a) mod BP256_P = 1.
Proof.
  intros a Ha. rewrite fp_inv_eq_finv.
  apply finv_spec; [exact bp256_p_prime | unfold BP256_P; lia | exact Ha].
Qed.

Theorem fn_inv_correct : forall a,
  0 < a < BP256_N -> (a * FN_Inv a) mod BP256_N = 1.
Proof.
  intros a Ha. rewrite fn_inv_eq_finv.
  apply finv_spec; [exact bp256_n_prime | unfold BP256_N; lia | exact Ha].
Qed.

(** ** 7. brainpoolP256r1 Curve Properties, No 2-Torsion Certificate, and ModSqrt *)

Theorem bp256_p_mod_4 : BP256_P mod 4 = 3.
Proof. vm_compute. reflexivity. Qed.

Theorem bp256_b3_eq : BP256_B3 = (3 * BP256_B) mod BP256_P.
Proof. vm_compute. reflexivity. Qed.

Theorem bp256_non_singular :
  (4 * BP256_A * BP256_A * BP256_A + 27 * BP256_B * BP256_B) mod BP256_P <> 0.
Proof. intro H. vm_compute in H. discriminate. Qed.

Theorem G_on_curve_eq :
  (BP256_GY * BP256_GY) mod BP256_P =
  (BP256_GX * BP256_GX * BP256_GX + BP256_A * BP256_GX + BP256_B) mod BP256_P.
Proof. vm_compute. reflexivity. Qed.

Theorem G_on_curve_bounds_eq :
  0 <= BP256_GX < BP256_P /\ 0 <= BP256_GY < BP256_P /\
  FP_Sqr BP256_GY = FP_Add (FP_Add (FP_Mul (FP_Sqr BP256_GX) BP256_GX) (FP_Mul BP256_A BP256_GX)) BP256_B.
Proof.
  split; [unfold BP256_GX, BP256_P; lia |
  split; [unfold BP256_GY, BP256_P; lia | vm_compute; reflexivity]].
Qed.

(** Constructive certificate that f(x) = x^3 + BP256_A*x + BP256_B has NO roots in F_{BP256_P}
    (absence of 2-torsion points, required for completeness of Renes-Costello-Batina 2016 Alg 1).
    Proof: in the quotient ring R = F_{BP256_P}[x] / (f(x)), (x^BP256_P - x) * H_NO2TOR = 1.
    Evaluating at any root r of f in F_{BP256_P} yields 0 = (r^BP256_P - r) * eval(H_NO2TOR) = 1. *)

Definition poly3 := (Z * Z * Z)%type.

Definition poly3_mul (u v : poly3) : poly3 :=
  let '(u0, u1, u2) := u in
  let '(v0, v1, v2) := v in
  let c0 := u0 * v0 in
  let c1 := u0 * v1 + u1 * v0 in
  let c2 := u0 * v2 + u1 * v1 + u2 * v0 in
  let c3 := u1 * v2 + u2 * v1 in
  let c4 := u2 * v2 in
  ((c0 - BP256_B * c3) mod BP256_P,
   (c1 - BP256_A * c3 - BP256_B * c4) mod BP256_P,
   (c2 - BP256_A * c4) mod BP256_P).

Definition poly3_sqr (u : poly3) : poly3 :=
  let '(u0, u1, u2) := u in
  let c0 := u0 * u0 in
  let c1 := 2 * u0 * u1 in
  let c2 := 2 * u0 * u2 + u1 * u1 in
  let c3 := 2 * u1 * u2 in
  let c4 := u2 * u2 in
  ((c0 - BP256_B * c3) mod BP256_P,
   (c1 - BP256_A * c3 - BP256_B * c4) mod BP256_P,
   (c2 - BP256_A * c4) mod BP256_P).

Definition poly3_mul_x (u : poly3) : poly3 :=
  let '(u0, u1, u2) := u in
  ((- BP256_B * u2) mod BP256_P, (u0 - BP256_A * u2) mod BP256_P, u1 mod BP256_P).

Fixpoint poly3_pow_x_pos (e : positive) : poly3 :=
  match e with
  | xH => (0, 1, 0)
  | xO e' =>
      let r := poly3_pow_x_pos e' in
      poly3_sqr r
  | xI e' =>
      let r := poly3_pow_x_pos e' in
      poly3_mul_x (poly3_sqr r)
  end.

Definition poly3_sub_x (u : poly3) : poly3 :=
  let '(u0, u1, u2) := u in
  (u0 mod BP256_P, (u1 - 1) mod BP256_P, u2 mod BP256_P).

Definition poly3_eval (r : Z) (u : poly3) : Z :=
  let '(u0, u1, u2) := u in
  (u0 + u1 * r + u2 * r * r) mod BP256_P.

Definition H_NO2TOR : poly3 :=
  (5347744486777530706669047377084680431416082047222058099865314757079289018413,
   36567706687211352878623830248023275230139348886519930341788893933933071887964,
   57300115342307814829368171194017451425362166738975514114819334576929185469628).

Lemma poly3_eval_mul : forall r u v,
  (r * r * r + BP256_A * r + BP256_B) mod BP256_P = 0 ->
  poly3_eval r (poly3_mul u v) = (poly3_eval r u * poly3_eval r v) mod BP256_P.
Proof.
  intros r [[u0 u1] u2] [[v0 v1] v2] Hroot.
  assert (Hp : BP256_P > 0) by (unfold BP256_P; lia).
  apply Z.mod_divide in Hroot; [| lia].
  destruct Hroot as [q Hq].
  unfold poly3_mul, poly3_eval.
  rewrite <- Z.mul_mod by lia.
  assert (Hmod : forall a b c,
    (a mod BP256_P + b mod BP256_P * r + c mod BP256_P * r * r) mod BP256_P =
    (a + b * r + c * r * r) mod BP256_P).
  { intros a b c.
    pose proof (Z.div_mod a BP256_P ltac:(lia)) as Ha.
    pose proof (Z.div_mod b BP256_P ltac:(lia)) as Hb.
    pose proof (Z.div_mod c BP256_P ltac:(lia)) as Hc.
    assert (Heq : a + b * r + c * r * r =
                  (a mod BP256_P + b mod BP256_P * r + c mod BP256_P * r * r) +
                  (a / BP256_P + b / BP256_P * r + c / BP256_P * r * r) * BP256_P)
      by (rewrite Ha at 1; rewrite Hb at 1; rewrite Hc at 1; ring).
    rewrite Heq, Z.mod_add by lia. reflexivity. }
  rewrite Hmod.
  set (c3 := u1 * v2 + u2 * v1).
  set (c4 := u2 * v2).
  assert (Hdiff :
    (u0 + u1 * r + u2 * r * r) * (v0 + v1 * r + v2 * r * r) =
    (u0 * v0 - BP256_B * c3 + (u0 * v1 + u1 * v0 - BP256_A * c3 - BP256_B * c4) * r +
     (u0 * v2 + u1 * v1 + u2 * v0 - BP256_A * c4) * r * r) +
    ((c3 + c4 * r) * q) * BP256_P).
  { assert (Hrc : r * r * r = - BP256_A * r - BP256_B + q * BP256_P) by lia.
    unfold c3, c4.
    transitivity (u0 * v0 + (u0 * v1 + u1 * v0) * r + (u0 * v2 + u1 * v1 + u2 * v0) * r * r +
                  (u1 * v2 + u2 * v1) * (r * r * r) + u2 * v2 * r * (r * r * r)); [ring |].
    rewrite Hrc. ring. }
  rewrite Hdiff, Z.mod_add by lia. reflexivity.
Qed.

Lemma poly3_sqr_eq_mul : forall u, poly3_sqr u = poly3_mul u u.
Proof.
  intros [[u0 u1] u2]. unfold poly3_sqr, poly3_mul.
  f_equal; [f_equal |]; f_equal; ring.
Qed.

Lemma poly3_mul_x_eq_mul : forall u, poly3_mul_x u = poly3_mul u (0, 1, 0).
Proof.
  intros [[u0 u1] u2]. unfold poly3_mul_x, poly3_mul.
  f_equal; [f_equal |]; f_equal; ring.
Qed.

Lemma poly3_eval_pow_x : forall r pe,
  (r * r * r + BP256_A * r + BP256_B) mod BP256_P = 0 ->
  poly3_eval r (poly3_pow_x_pos pe) = (r ^ Z.pos pe) mod BP256_P.
Proof.
  intros r pe Hroot.
  assert (Hp : BP256_P > 0) by (unfold BP256_P; lia).
  induction pe as [pe' IH | pe' IH |].
  - simpl poly3_pow_x_pos.
    rewrite poly3_mul_x_eq_mul, poly3_sqr_eq_mul.
    rewrite !poly3_eval_mul by exact Hroot.
    rewrite IH.
    change (poly3_eval r (0, 1, 0)) with ((0 + 1 * r + 0 * r * r) mod BP256_P).
    replace (0 + 1 * r + 0 * r * r) with r by ring.
    replace (Z.pos pe'~1) with (Z.pos pe' + Z.pos pe' + 1) by lia.
    rewrite !Z.pow_add_r by lia. rewrite Z.pow_1_r.
    rewrite <- (Z.mul_mod (r ^ Z.pos pe') (r ^ Z.pos pe') BP256_P) by lia.
    rewrite <- Z.mul_mod by lia. reflexivity.
  - simpl poly3_pow_x_pos.
    rewrite poly3_sqr_eq_mul, poly3_eval_mul by exact Hroot.
    rewrite IH.
    replace (Z.pos pe'~0) with (Z.pos pe' + Z.pos pe') by lia.
    rewrite Z.pow_add_r by lia.
    rewrite <- Z.mul_mod by lia. reflexivity.
  - simpl poly3_pow_x_pos. unfold poly3_eval.
    rewrite Z.pow_1_r. f_equal. ring.
Qed.

Lemma poly3_no2tor_cert :
  poly3_mul (poly3_sub_x (poly3_pow_x_pos (Z.to_pos BP256_P))) H_NO2TOR = (1, 0, 0).
Proof. vm_cast_no_check (eq_refl (1, 0, 0)). Qed.

Theorem bp256_no_2_torsion : forall x,
  (x * x * x + BP256_A * x + BP256_B) mod BP256_P <> 0.
Proof.
  intros x Hroot.
  assert (Hp : BP256_P > 1) by (unfold BP256_P; lia).
  assert (Hpos : Z.pos (Z.to_pos BP256_P) = BP256_P) by (unfold BP256_P; vm_compute; reflexivity).
  assert (Hxp : poly3_eval x (poly3_pow_x_pos (Z.to_pos BP256_P)) = x mod BP256_P).
  { rewrite poly3_eval_pow_x by exact Hroot.
    rewrite Hpos. apply fermat_pow_p; exact bp256_p_prime. }
  assert (Hsub0 : poly3_eval x (poly3_sub_x (poly3_pow_x_pos (Z.to_pos BP256_P))) = 0).
  { destruct (poly3_pow_x_pos (Z.to_pos BP256_P)) as [[u0 u1] u2] eqn:Ep.
    unfold poly3_sub_x, poly3_eval in *.
    assert (Hmod : (u0 mod BP256_P + (u1 - 1) mod BP256_P * x + u2 mod BP256_P * x * x) mod BP256_P =
                   ((u0 + u1 * x + u2 * x * x) - x) mod BP256_P).
    { pose proof (Z.div_mod u0 BP256_P ltac:(lia)) as H0.
      pose proof (Z.div_mod (u1 - 1) BP256_P ltac:(lia)) as H1.
      pose proof (Z.div_mod u2 BP256_P ltac:(lia)) as H2.
      assert (Heq : (u0 + u1 * x + u2 * x * x) - x =
                    (u0 mod BP256_P + (u1 - 1) mod BP256_P * x + u2 mod BP256_P * x * x) +
                    (u0 / BP256_P + (u1 - 1) / BP256_P * x + u2 / BP256_P * x * x) * BP256_P)
        by (transitivity (u0 + (u1 - 1) * x + u2 * x * x); [ring | rewrite H0 at 1; rewrite H1 at 1; rewrite H2 at 1; ring]).
      rewrite Heq, Z.mod_add by lia. reflexivity. }
    rewrite Hmod, Zminus_mod, Hxp, Z.sub_diag, Z.mod_0_l by lia. reflexivity. }
  assert (H1 := f_equal (poly3_eval x) poly3_no2tor_cert).
  rewrite poly3_eval_mul, Hsub0, Z.mul_0_l, Z.mod_0_l in H1 by (exact Hroot || lia).
  unfold poly3_eval in H1.
  replace (1 + 0 * x + 0 * x * x) with 1 in H1 by ring.
  rewrite Z.mod_small in H1 by lia. lia.
Qed.

(** Modular square root correctness for p = 3 mod 4 *)

Lemma fp_sqr_pow : forall c e,
  0 <= e ->
  FP_Sqr ((c ^ e) mod BP256_P) = (c ^ (2 * e)) mod BP256_P.
Proof.
  intros c e He. unfold FP_Sqr, fsqr.
  rewrite <- Z.mul_mod by (unfold BP256_P; lia).
  replace (2 * e) with (e + e) by lia.
  rewrite Z.pow_add_r by lia. reflexivity.
Qed.

Theorem fp_mod_sqrt_eq_pow : forall c,
  FP_ModSqrt c = (c ^ BP256_SQRT_EXP) mod BP256_P.
Proof.
  intro c. unfold FP_ModSqrt.
  rewrite fpow_bits_spec by (unfold BP256_P, BP256_SQRT_EXP; lia).
  change (2 ^ Z.of_nat 254) with (2 ^ 254).
  assert (Hsmall : BP256_SQRT_EXP mod 2 ^ 254 = BP256_SQRT_EXP)
    by (unfold BP256_SQRT_EXP; vm_compute; reflexivity).
  rewrite Hsmall. reflexivity.
Qed.

Theorem fp_mod_sqrt_bounds : forall c,
  0 <= FP_ModSqrt c < BP256_P.
Proof.
  intro c. rewrite fp_mod_sqrt_eq_pow.
  apply Z.mod_pos_bound. unfold BP256_P; lia.
Qed.

Theorem mp_mod_sqrt_correct : forall x,
  0 <= x < BP256_P ->
  FP_Sqr (FP_ModSqrt (FP_Sqr x)) = FP_Sqr x.
Proof.
  intros x Hx.
  assert (Hp : BP256_P > 1) by (unfold BP256_P; lia).
  assert (H4 : 4 * BP256_SQRT_EXP = BP256_P + 1) by (unfold BP256_SQRT_EXP, BP256_P; lia).
  destruct (Z.eq_dec x 0) as [Hx0 | Hxnz].
  - subst x.
    assert (Hsq0 : FP_Sqr 0 = 0) by (vm_compute; reflexivity).
    rewrite Hsq0, fp_mod_sqrt_eq_pow.
    rewrite Z.pow_0_l by (unfold BP256_SQRT_EXP; lia).
    rewrite Z.mod_0_l by lia.
    exact Hsq0.
  - rewrite fp_mod_sqrt_eq_pow.
    rewrite fp_sqr_pow by (unfold BP256_SQRT_EXP; lia).
    unfold FP_Sqr, fsqr.
    rewrite zpow_mod_base_compat by (unfold BP256_SQRT_EXP; lia).
    replace (x * x) with (x ^ 2) by (change (x ^ 2) with (x * (x * 1)); ring).
    rewrite <- Z.pow_mul_r by (unfold BP256_SQRT_EXP; lia).
    replace (2 * (2 * BP256_SQRT_EXP)) with ((BP256_P - 1) + 2) by lia.
    rewrite Z.pow_add_r by (unfold BP256_P; lia).
    rewrite Z.mul_mod by lia.
    rewrite (fermat_little_theorem BP256_P x bp256_p_prime ltac:(lia)).
    rewrite Z.mul_1_l, Z.mod_mod by lia. reflexivity.
Qed.
