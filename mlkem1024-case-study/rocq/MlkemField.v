(** * FIPS 203 ML-KEM-1024 Field Arithmetic, Reduction, and Compression Proofs
 *
 * Track B: Rocq 9.2 (Stdlib).
 * Zero admitted proofs, zero custom axioms, closed under the global context.
 *
 * Proves:
 *   1. Primality of q = 3329 (q_prime : prime 3329).
 *   2. Primitive 256th root of unity zeta = 17 mod 3329
 *      (zeta_pow_128_neg_one, zeta_order_256).
 *   3. Exact signed Montgomery reduction modulo q = 3329 with R = 2^16
 *      (mont_reduce_spec, mont_reduce_mod_q, mont_reduce_bound).
 *   4. Signed Barrett reduction over int16_t into [-1664, 1664]
 *      (barrett_reduce_mod_q, barrett_reduce_bound) and canonical freeze
 *      (freeze_canonical).
 *   5. Exact equivalence of division-free uint64_t multiply-shift Compress_d
 *      to exact FIPS 203 Compress_d for d in {1, 5, 11} (compress_ct_eq_spec).
 *   6. Rounding error bound |Decompress_d(Compress_d(x)) - x mod q| <= ceil(q / 2^(d+1))
 *      for d in {1, 5, 11} (compress_decompress_error_bound).
 *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat Znumtheory.
Import ListNotations.

Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Locked FIPS 203 ML-KEM-1024 Parameters and Arithmetic Constants        *)
(* ========================================================================= *)

Definition mlkem_q : Z := 3329.
Definition mlkem_n : nat := 256%nat.
Definition mlkem_k : nat := 4%nat.
Definition mlkem_eta1 : nat := 2%nat.
Definition mlkem_eta2 : nat := 2%nat.
Definition mlkem_du : nat := 11%nat.
Definition mlkem_dv : nat := 5%nat.
Definition mlkem_zeta : Z := 17.

Definition mlkem_ek_bytes : nat := 1568%nat.
Definition mlkem_dk_pke_bytes : nat := 1536%nat.
Definition mlkem_dk_bytes : nat := 3168%nat.
Definition mlkem_ct_bytes : nat := 1568%nat.
Definition mlkem_ss_bytes : nat := 32%nat.
Definition mlkem_seed_bytes : nat := 32%nat.

Definition mont_r : Z := 65536.
Definition mont_r_mod_q : Z := 2285.
Definition mont_r2_mod_q : Z := 1353.
Definition mont_rinv_mod_q : Z := 169.
Definition qinv_int16 : Z := -3327.
Definition qinv_uint16 : Z := 62209.

Definition barrett_v : Z := 20159.
Definition barrett_shift : Z := 26.

Definition f_invntt_std : Z := 3303.
Definition f_invntt_mont_std : Z := 512.
Definition f_invntt_mont_r2 : Z := 1441.

Definition compress_half_q : Z := 1664.
Definition compress_mul : Z := 2580335.
Definition compress_shift : Z := 33.

(* ========================================================================= *)
(* 2. Primality of q = 3329                                                  *)
(* ========================================================================= *)

Definition check_no_divisors (p : Z) (limit : nat) : bool :=
  forallb (fun d => negb (Z.eqb (p mod Z.of_nat d) 0)) (seq 2 limit).

Lemma check_no_divisors_correct : forall p limit d,
  check_no_divisors p limit = true ->
  2 <= d < 2 + Z.of_nat limit ->
  p mod d <> 0.
Proof.
  intros p limit d Hchk Hrange.
  unfold check_no_divisors in Hchk.
  rewrite forallb_forall in Hchk.
  assert (Hin : In (Z.to_nat d) (seq 2 limit)).
  { apply in_seq. lia. }
  specialize (Hchk (Z.to_nat d) Hin).
  rewrite Z2Nat.id in Hchk by lia.
  rewrite negb_true_iff in Hchk.
  rewrite Z.eqb_neq in Hchk.
  exact Hchk.
Qed.

Lemma check_3329_no_small_divisors :
  check_no_divisors 3329 57%nat = true.
Proof. vm_compute; reflexivity. Qed.

Theorem q_prime : prime 3329.
Proof.
  apply prime_alt.
  split; [lia |].
  intros n Hn Hdiv.
  destruct Hdiv as [k Hk].
  assert (Hk_pos : 1 < k).
  { nia. }
  assert (Hsmall : n <= 58 \/ k <= 58).
  { nia. }
  destruct Hsmall as [Hle | Hle].
  - assert (Hnd : 3329 mod n <> 0).
    { apply (check_no_divisors_correct 3329 57%nat n check_3329_no_small_divisors). lia. }
    apply Hnd. rewrite Hk. apply Z_mod_mult.
  - assert (Hnd : 3329 mod k <> 0).
    { apply (check_no_divisors_correct 3329 57%nat k check_3329_no_small_divisors). lia. }
    apply Hnd. rewrite Hk, Z.mul_comm. apply Z_mod_mult.
Qed.

(* ========================================================================= *)
(* 3. Primitive 256th Root of Unity: zeta = 17 mod 3329                      *)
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

Lemma pow_mod_17_128 : pow_mod_nat 17 128%nat 3329 = 3328.
Proof. vm_compute; reflexivity. Qed.

Lemma pow_mod_17_256 : pow_mod_nat 17 256%nat 3329 = 1.
Proof. vm_compute; reflexivity. Qed.

Theorem zeta_pow_128_neg_one : (17 ^ 128) mod 3329 = 3328.
Proof.
  change 128 with (Z.of_nat 128%nat).
  rewrite <- pow_mod_nat_correct by lia.
  exact pow_mod_17_128.
Qed.

Fixpoint check_powers_ne_one (n : nat) (acc : Z) : bool :=
  match n with
  | O => true
  | S n' => negb (Z.eqb acc 1) && check_powers_ne_one n' ((17 * acc) mod 3329)
  end.

Lemma check_powers_ne_one_correct : forall n acc j,
  0 <= acc < 3329 ->
  check_powers_ne_one n acc = true ->
  (j < n)%nat ->
  (acc * 17 ^ Z.of_nat j) mod 3329 <> 1.
Proof.
  induction n as [| n' IH]; intros acc j Hacc Hchk Hj.
  - lia.
  - simpl in Hchk.
    apply andb_prop in Hchk. destruct Hchk as [Hne Hrest].
    rewrite negb_true_iff, Z.eqb_neq in Hne.
    destruct j as [| j'].
    + simpl. rewrite Z.mul_1_r, Z.mod_small by lia. exact Hne.
    + rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      replace (acc * (17 * 17 ^ Z.of_nat j')) with ((17 * acc) * 17 ^ Z.of_nat j') by ring.
      rewrite <- Zmult_mod_idemp_l.
      apply IH; [apply Z.mod_pos_bound; lia | exact Hrest | lia].
Qed.

Lemma check_17_powers_ne_one :
  check_powers_ne_one 255%nat 17 = true.
Proof. vm_compute; reflexivity. Qed.

Theorem zeta_order_256 :
  (17 ^ 256) mod 3329 = 1 /\
  forall k : Z, 1 <= k < 256 -> (17 ^ k) mod 3329 <> 1.
Proof.
  split.
  - change 256 with (Z.of_nat 256%nat).
    rewrite <- pow_mod_nat_correct by lia.
    exact pow_mod_17_256.
  - intros k Hk.
    replace k with (1 + Z.of_nat (Z.to_nat (k - 1))) by lia.
    rewrite Z.pow_add_r by lia.
    rewrite Z.pow_1_r.
    apply (check_powers_ne_one_correct 255%nat 17 (Z.to_nat (k - 1))).
    + lia.
    + exact check_17_powers_ne_one.
    + lia.
Qed.

(* ========================================================================= *)
(* 4. Signed Montgomery Reduction (R = 2^16, q = 3329)                       *)
(* ========================================================================= *)

Definition mont_reduce (a : Z) : Z :=
  let u := (a * qinv_uint16) mod 65536 in
  let t := if Z.leb 32768 u then u - 65536 else u in
  (a - t * mlkem_q) / 65536.

Definition fqmul (a b : Z) : Z := mont_reduce (a * b).

Lemma mont_reduce_spec : forall a : Z,
  exists t : Z,
    -32768 <= t <= 32767 /\
    65536 * mont_reduce a = a - t * 3329.
Proof.
  intros a.
  unfold mont_reduce, qinv_uint16, mlkem_q.
  set (u := (a * 62209) mod 65536).
  assert (Hu_rng : 0 <= u < 65536) by (apply Z.mod_pos_bound; lia).
  set (t := if Z.leb 32768 u then u - 65536 else u).
  exists t.
  assert (Ht_rng : -32768 <= t <= 32767).
  { subst t. destruct (Z.leb 32768 u) eqn:Hle; [apply Z.leb_le in Hle | apply Z.leb_gt in Hle]; lia. }
  split; [exact Ht_rng |].
  assert (Ht_mod : (a - t * 3329) mod 65536 = 0).
  {
    assert (Htu : t mod 65536 = u).
    { subst t. destruct (Z.leb 32768 u) eqn:Hle.
      - apply Z.leb_le in Hle.
        replace (u - 65536) with (u + (-1) * 65536) by ring.
        rewrite Z_mod_plus_full. apply Z.mod_small. lia.
      - apply Z.leb_gt in Hle. apply Z.mod_small. lia. }
    rewrite <- Zminus_mod_idemp_r.
    rewrite <- Zmult_mod_idemp_l.
    rewrite Htu.
    subst u.
    rewrite Zmult_mod_idemp_l, Zminus_mod_idemp_r.
    replace (a - a * 62209 * 3329) with ((-3160 * a) * 65536) by ring.
    apply Z_mod_mult.
  }
  pose proof (Z_div_exact_2 (a - t * 3329) 65536 ltac:(lia) Ht_mod) as Hex.
  lia.
Qed.

Theorem mont_reduce_mod_q : forall a : Z,
  (mont_reduce a * 65536 - a) mod 3329 = 0.
Proof.
  intros a.
  destruct (mont_reduce_spec a) as [t [_ Heq]].
  replace (mont_reduce a * 65536 - a) with ((-t) * 3329) by lia.
  apply Z_mod_mult.
Qed.

Lemma mont_reduce_congr_rinv : forall a : Z,
  (mont_reduce a - a * mont_rinv_mod_q) mod 3329 = 0.
Proof.
  intros a.
  destruct (mont_reduce_spec a) as [t [_ Heq]].
  unfold mont_rinv_mod_q.
  (* 169 * 65536 = 11075584 = 3327 * 3329 + 1 *)
  replace (mont_reduce a - a * 169)
    with ((65536 * mont_reduce a - a) * 169 - (mont_reduce a * 3327) * 3329) by ring.
  rewrite Heq.
  replace ((a - t * 3329 - a) * 169 - mont_reduce a * 3327 * 3329)
    with ((-t * 169 - mont_reduce a * 3327) * 3329) by ring.
  apply Z_mod_mult.
Qed.

Theorem mont_reduce_bound : forall a : Z,
  -3329 * 32768 <= a <= 3329 * 32767 ->
  -3328 <= mont_reduce a <= 3328.
Proof.
  intros a Ha.
  destruct (mont_reduce_spec a) as [t [Ht Heq]].
  lia.
Qed.

(* ========================================================================= *)
(* 5. Signed Barrett Reduction and Canonical Freeze                          *)
(* ========================================================================= *)

Definition barrett_reduce (a : Z) : Z :=
  let t := (barrett_v * a + 33554432) / 67108864 in
  a - t * mlkem_q.

Theorem barrett_reduce_mod_q : forall a : Z,
  (barrett_reduce a - a) mod 3329 = 0.
Proof.
  intros a.
  unfold barrett_reduce, mlkem_q.
  set (t := (barrett_v * a + 33554432) / 67108864).
  replace (a - t * 3329 - a) with ((-t) * 3329) by ring.
  apply Z_mod_mult.
Qed.

Theorem barrett_reduce_bound : forall a : Z,
  -32768 <= a <= 32767 ->
  -1664 <= barrett_reduce a <= 1664.
Proof.
  intros a Ha.
  unfold barrett_reduce, barrett_v, mlkem_q.
  set (num := 20159 * a + 33554432).
  pose proof (Z_div_mod_eq_full num 67108864) as Hdm.
  pose proof (Z.mod_pos_bound num 67108864 ltac:(lia)) as Hmod.
  set (t := num / 67108864) in *.
  set (r := num mod 67108864) in *.
  lia.
Qed.

Definition freeze (a : Z) : Z :=
  let r := barrett_reduce a in
  if Z.ltb r 0 then r + mlkem_q else r.

Theorem freeze_canonical : forall a : Z,
  -32768 <= a <= 32767 ->
  0 <= freeze a < 3329 /\ (freeze a - a) mod 3329 = 0.
Proof.
  intros a Ha.
  unfold freeze, mlkem_q.
  pose proof (barrett_reduce_bound a Ha) as Hb.
  pose proof (barrett_reduce_mod_q a) as Hm.
  destruct (Z.ltb (barrett_reduce a) 0) eqn:Hlt.
  - apply Z.ltb_lt in Hlt.
    split; [lia |].
    replace (barrett_reduce a + 3329 - a) with ((barrett_reduce a - a) + 1 * 3329) by ring.
    rewrite Z_mod_plus_full. exact Hm.
  - apply Z.ltb_ge in Hlt.
    split; [lia | exact Hm].
Qed.

(* ========================================================================= *)
(* 6. Division-Free Constant-Time Compress_d and Decompress_d Error Bounds   *)
(* ========================================================================= *)

Definition compress_spec (d : nat) (x : Z) : Z :=
  ((x * (2 ^ Z.of_nat d) + compress_half_q) / mlkem_q) mod (2 ^ Z.of_nat d).

Definition compress_ct (d : nat) (x : Z) : Z :=
  (((x * (2 ^ Z.of_nat d) + compress_half_q) * compress_mul) / (2 ^ compress_shift))
    mod (2 ^ Z.of_nat d).

Definition decompress_spec (d : nat) (y : Z) : Z :=
  (mlkem_q * y + 2 ^ (Z.of_nat d - 1)) / (2 ^ Z.of_nat d).

Definition mod_q_centered (x : Z) : Z :=
  let r := x mod mlkem_q in
  if Z.ltb 1664 r then r - mlkem_q else r.

Lemma compress_div_mul_exact : forall n : Z,
  0 <= n <= 13785388 ->
  (n * compress_mul) / (2 ^ compress_shift) = n / mlkem_q.
Proof.
  intros n Hn.
  unfold compress_mul, compress_shift, mlkem_q.
  change (2 ^ 33) with 8589934592.
  pose proof (Z_div_mod_eq_full n 3329) as Hdm.
  pose proof (Z.mod_pos_bound n 3329 ltac:(lia)) as Hmod.
  set (q0 := n / 3329) in *.
  set (r0 := n mod 3329) in *.
  assert (Hrew : n * 2580335 = 8589934592 * q0 + (623 * q0 + 2580335 * r0)) by lia.
  symmetry.
  apply (Z.div_unique (n * 2580335) 8589934592 q0 (623 * q0 + 2580335 * r0)).
  - lia.
  - exact Hrew.
Qed.

Theorem compress_ct_eq_spec : forall (d : nat) (x : Z),
  (d = 1%nat \/ d = 5%nat \/ d = 11%nat) ->
  0 <= x < 3329 ->
  compress_ct d x = compress_spec d x.
Proof.
  intros d x Hd Hx.
  unfold compress_ct, compress_spec.
  f_equal.
  apply compress_div_mul_exact.
  unfold compress_half_q.
  destruct Hd as [-> | [-> | ->]]; simpl; lia.
Qed.

Lemma compress_decompress_error_aux : forall (d : nat) (x : Z),
  (d = 1%nat \/ d = 5%nat \/ d = 11%nat) ->
  0 <= x < 3329 ->
  Z.abs (mod_q_centered (decompress_spec d (compress_spec d x) - x))
    <= (mlkem_q + 2 ^ (Z.of_nat d + 1) - 1) / (2 ^ (Z.of_nat d + 1)).
Proof.
  intros d x Hd Hx.
  unfold compress_spec, decompress_spec, mod_q_centered, compress_half_q, mlkem_q.
  destruct Hd as [-> | [-> | ->]].
  - (* d = 1 *)
    change (Z.of_nat 1) with 1.
    change (2 ^ 1) with 2.
    change (2 ^ (1 - 1)) with 1.
    change ((3329 + 2 ^ (1 + 1) - 1) / 2 ^ (1 + 1)) with 833.
    set (c := (x * 2 + 1664) / 3329).
    pose proof (Z_div_mod_eq_full (x * 2 + 1664) 3329) as Hc_dm.
    pose proof (Z.mod_pos_bound (x * 2 + 1664) 3329 ltac:(lia)) as Hc_mod.
    fold c in Hc_dm.
    assert (Hc_cases : c = 0 \/ c = 1 \/ c = 2) by lia.
    destruct Hc_cases as [Hc | [Hc | Hc]]; rewrite Hc.
    + change ((3329 * (0 mod 2) + 1) / 2) with 0. simpl (0 - x).
      assert (Hdiff : (- x) mod 3329 = if Z.eqb x 0 then 0 else 3329 - x).
      { destruct (Z.eqb x 0) eqn:Hx0; [apply Z.eqb_eq in Hx0; subst; reflexivity |].
        apply Z.eqb_neq in Hx0.
        replace (- x) with ((3329 - x) + (-1) * 3329) by ring.
        rewrite Z_mod_plus_full, Z.mod_small by lia. reflexivity. }
      rewrite Hdiff.
      destruct (Z.eqb x 0) eqn:Hx0; [simpl; lia |].
      apply Z.eqb_neq in Hx0.
      destruct (Z.ltb 1664 (3329 - x)) eqn:Hgt;
        [apply Z.ltb_lt in Hgt | apply Z.ltb_ge in Hgt]; lia.
    + change ((3329 * (1 mod 2) + 1) / 2) with 1665.
      assert (Hdiff : (1665 - x) mod 3329 = if Z.leb x 1665 then 1665 - x else 4994 - x).
      { destruct (Z.leb x 1665) eqn:Hle; [apply Z.leb_le in Hle | apply Z.leb_gt in Hle].
        - rewrite Z.mod_small by lia. reflexivity.
        - replace (1665 - x) with ((4994 - x) + (-1) * 3329) by ring.
          rewrite Z_mod_plus_full, Z.mod_small by lia. reflexivity. }
      rewrite Hdiff.
      destruct (Z.leb x 1665) eqn:Hle; [apply Z.leb_le in Hle | apply Z.leb_gt in Hle];
      destruct (Z.ltb 1664 _) eqn:Hgt;
        [apply Z.ltb_lt in Hgt | apply Z.ltb_ge in Hgt |
         apply Z.ltb_lt in Hgt | apply Z.ltb_ge in Hgt]; lia.
    + change ((3329 * (2 mod 2) + 1) / 2) with 0. simpl (0 - x).
      replace (- x) with ((3329 - x) + (-1) * 3329) by ring.
      rewrite Z_mod_plus_full, Z.mod_small by lia.
      destruct (Z.ltb 1664 (3329 - x)) eqn:Hgt;
        [apply Z.ltb_lt in Hgt | apply Z.ltb_ge in Hgt]; lia.
  - (* d = 5 *)
    change (Z.of_nat 5) with 5.
    change (2 ^ 5) with 32.
    change (2 ^ (5 - 1)) with 16.
    change ((3329 + 2 ^ (5 + 1) - 1) / 2 ^ (5 + 1)) with 53.
    set (c := (x * 32 + 1664) / 3329).
    pose proof (Z_div_mod_eq_full (x * 32 + 1664) 3329) as Hc_dm.
    pose proof (Z.mod_pos_bound (x * 32 + 1664) 3329 ltac:(lia)) as Hc_mod.
    fold c in Hc_dm.
    assert (Hc_rng : 0 <= c <= 32) by lia.
    destruct (Z.eq_dec c 32) as [Hc32 | Hc_lt].
    + rewrite Hc32.
      change ((3329 * (32 mod 32) + 16) / 32) with 0. simpl (0 - x).
      replace (- x) with ((3329 - x) + (-1) * 3329) by ring.
      rewrite Z_mod_plus_full, Z.mod_small by lia.
      destruct (Z.ltb 1664 (3329 - x)) eqn:Hgt;
        [apply Z.ltb_lt in Hgt | apply Z.ltb_ge in Hgt]; lia.
    + rewrite Z.mod_small with (a := c) (b := 32) by lia.
      set (y := (3329 * c + 16) / 32).
      pose proof (Z_div_mod_eq_full (3329 * c + 16) 32) as Hy_dm.
      pose proof (Z.mod_pos_bound (3329 * c + 16) 32 ltac:(lia)) as Hy_mod.
      fold y in Hy_dm.
      assert (Hdiff_rng : -52 <= y - x <= 52) by lia.
      destruct (Z.leb 0 (y - x)) eqn:Hpos; [apply Z.leb_le in Hpos | apply Z.leb_gt in Hpos].
      * rewrite Z.mod_small by lia.
        destruct (Z.ltb 1664 (y - x)) eqn:Hgt;
          [apply Z.ltb_lt in Hgt | apply Z.ltb_ge in Hgt]; lia.
      * replace (y - x) with ((y - x + 3329) + (-1) * 3329) by ring.
        rewrite Z_mod_plus_full, Z.mod_small by lia.
        destruct (Z.ltb 1664 (y - x + 3329)) eqn:Hgt;
          [apply Z.ltb_lt in Hgt | apply Z.ltb_ge in Hgt]; lia.
  - (* d = 11 *)
    change (Z.of_nat 11) with 11.
    change (2 ^ 11) with 2048.
    change (2 ^ (11 - 1)) with 1024.
    change ((3329 + 2 ^ (11 + 1) - 1) / 2 ^ (11 + 1)) with 1.
    set (c := (x * 2048 + 1664) / 3329).
    pose proof (Z_div_mod_eq_full (x * 2048 + 1664) 3329) as Hc_dm.
    pose proof (Z.mod_pos_bound (x * 2048 + 1664) 3329 ltac:(lia)) as Hc_mod.
    fold c in Hc_dm.
    assert (Hc_rng : 0 <= c <= 2048) by lia.
    destruct (Z.eq_dec c 2048) as [Hc2048 | Hc_lt].
    + rewrite Hc2048.
      change ((3329 * (2048 mod 2048) + 1024) / 2048) with 0. simpl (0 - x).
      replace (- x) with ((3329 - x) + (-1) * 3329) by ring.
      rewrite Z_mod_plus_full, Z.mod_small by lia.
      destruct (Z.ltb 1664 (3329 - x)) eqn:Hgt;
        [apply Z.ltb_lt in Hgt | apply Z.ltb_ge in Hgt]; lia.
    + rewrite Z.mod_small with (a := c) (b := 2048) by lia.
      set (y := (3329 * c + 1024) / 2048).
      pose proof (Z_div_mod_eq_full (3329 * c + 1024) 2048) as Hy_dm.
      pose proof (Z.mod_pos_bound (3329 * c + 1024) 2048 ltac:(lia)) as Hy_mod.
      fold y in Hy_dm.
      assert (Hdiff_rng : -1 <= y - x <= 1) by lia.
      destruct (Z.leb 0 (y - x)) eqn:Hpos; [apply Z.leb_le in Hpos | apply Z.leb_gt in Hpos].
      * rewrite Z.mod_small by lia.
        destruct (Z.ltb 1664 (y - x)) eqn:Hgt;
          [apply Z.ltb_lt in Hgt | apply Z.ltb_ge in Hgt]; lia.
      * replace (y - x) with ((y - x + 3329) + (-1) * 3329) by ring.
        rewrite Z_mod_plus_full, Z.mod_small by lia.
        destruct (Z.ltb 1664 (y - x + 3329)) eqn:Hgt;
          [apply Z.ltb_lt in Hgt | apply Z.ltb_ge in Hgt]; lia.
Qed.

Theorem compress_decompress_error_bound : forall (d : nat) (x : Z),
  (d = 1%nat \/ d = 5%nat \/ d = 11%nat) ->
  0 <= x < 3329 ->
  Z.abs (mod_q_centered (decompress_spec d (compress_spec d x) - x))
    <= (mlkem_q + 2 ^ (Z.of_nat d + 1) - 1) / (2 ^ (Z.of_nat d + 1)).
Proof.
  exact compress_decompress_error_aux.
Qed.
