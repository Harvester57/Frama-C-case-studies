(** * FIPS 202 Keccak-f[1600], SHA-3, and SHAKE Formal Specification and Proofs
 *
 * Track B: Rocq 9.2 (Stdlib + compcert.lib.Integers).
 * Zero admitted proofs, zero custom axioms, closed under the global context.
 *
 * Proves:
 *   1. Bit-to-lane isomorphism over 64-bit CompCert Int64.int
 *      (lane_of_bits_inv, bits_of_lane_inv).
 *   2. Constructive bijectivity of every Keccak-f[1600] step mapping
 *      (theta, rho, pi, chi, iota, round) and the full 24-round permutation
 *      keccak_f1600 via explicit inverses:
 *        - chi^4 = id (exact 5-bit S-box order 4)
 *        - theta column-parity map M has order 192 with M^(-1) = M^191
 *          factored into 7 Frobenius-power operators M^1 .. M^32, M^128.
 *   3. Sponge pad10*1 injectivity and SHA-3 (0x06) vs SHAKE (0x1F)
 *      domain-separation disjointness.
 *   4. Output-length invariants for SHA3-256/384/512 and SHAKE128/256.
 *   5. Concrete NIST FIPS 202 KAT theorems via vm_compute; reflexivity.
 *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From compcert.lib Require Import Integers.
Import ListNotations.

Open Scope Z_scope.

(* ========================================================================= *)
(* 1. FIPS 202 Constants                                                     *)
(* ========================================================================= *)

(** 24 Keccak-f[1600] round constants (FIPS 202 Algorithm 5 / Section 3.2.5). *)
Definition keccak_rc : list Int64.int :=
  [ Int64.repr 0x0000000000000001; Int64.repr 0x0000000000008082;
    Int64.repr 0x800000000000808a; Int64.repr 0x8000000080008000;
    Int64.repr 0x000000000000808b; Int64.repr 0x0000000080000001;
    Int64.repr 0x8000000080008081; Int64.repr 0x8000000000008009;
    Int64.repr 0x000000000000008a; Int64.repr 0x0000000000000088;
    Int64.repr 0x0000000080008009; Int64.repr 0x000000008000000a;
    Int64.repr 0x000000008000808b; Int64.repr 0x800000000000008b;
    Int64.repr 0x8000000000008089; Int64.repr 0x8000000000008003;
    Int64.repr 0x8000000000008002; Int64.repr 0x8000000000000080;
    Int64.repr 0x000000000000800a; Int64.repr 0x800000008000000a;
    Int64.repr 0x8000000080008081; Int64.repr 0x8000000000008080;
    Int64.repr 0x0000000080000001; Int64.repr 0x8000000080008008 ].

(** 24 Keccak rho rotation offsets along the pi cycle t = 0..23 (FIPS 202 Algorithm 2). *)
Definition keccak_rho : list nat :=
  [ 1%nat;  3%nat;  6%nat; 10%nat; 15%nat; 21%nat;
   28%nat; 36%nat; 45%nat; 55%nat;  2%nat; 14%nat;
   27%nat; 41%nat; 56%nat;  8%nat; 25%nat; 43%nat;
   62%nat; 18%nat; 39%nat; 61%nat; 20%nat; 44%nat ].

(** 24 Keccak pi-cycle target lane indices in 1..24 (lane = x + 5*y). *)
Definition keccak_pi : list nat :=
  [ 10%nat;  7%nat; 11%nat; 17%nat; 18%nat;  3%nat;
     5%nat; 16%nat;  8%nat; 21%nat; 24%nat;  4%nat;
    15%nat; 23%nat; 19%nat; 13%nat; 12%nat;  2%nat;
    20%nat; 14%nat; 22%nat;  9%nat;  6%nat;  1%nat ].

(** FIPS 202 domain separation bytes (suffix bits + first '1' bit of pad10*1). *)
Definition sha3_domain_sep : Z := 0x06.
Definition shake_domain_sep : Z := 0x1F.
Definition keccak_pad_end_byte : Z := 0x80.

(* ========================================================================= *)
(* 2. Bit-to-Lane Isomorphism over CompCert Int64.int                        *)
(* ========================================================================= *)

Fixpoint z_of_bits (bs : list bool) : Z :=
  match bs with
  | [] => 0
  | b :: tl => 2 * z_of_bits tl + Z.b2z b
  end.

Definition lane_of_bits (bs : list bool) : Int64.int :=
  Int64.repr (z_of_bits bs).

Definition bits_of_lane (w : Int64.int) : list bool :=
  map (fun i => Int64.testbit w (Z.of_nat i)) (seq 0 64).

Lemma Z_testbit_z_of_bits : forall (bs : list bool) (n : nat),
  Z.testbit (z_of_bits bs) (Z.of_nat n) = nth n bs false.
Proof.
  induction bs as [| b tl IH]; intros n.
  - simpl. rewrite Z.testbit_0_l. destruct n; reflexivity.
  - destruct n as [| n'].
    + simpl. destruct b; simpl.
      * apply Z.testbit_odd_0.
      * rewrite Z.add_0_r. apply Z.testbit_even_0.
    + change (z_of_bits (b :: tl)) with (2 * z_of_bits tl + Z.b2z b).
      change (nth (S n') (b :: tl) false) with (nth n' tl false).
      rewrite Nat2Z.inj_succ.
      rewrite Z.testbit_succ_r by lia.
      apply IH.
Qed.

Theorem lane_of_bits_inv : forall w : Int64.int,
  lane_of_bits (bits_of_lane w) = w.
Proof.
  intros w.
  apply Int64.same_bits_eq.
  intros i Hi.
  change Int64.zwordsize with 64 in Hi.
  unfold lane_of_bits.
  rewrite Int64.testbit_repr by (change Int64.zwordsize with 64; lia).
  replace i with (Z.of_nat (Z.to_nat i)) at 1 by lia.
  rewrite Z_testbit_z_of_bits.
  unfold bits_of_lane.
  set (f := fun j : nat => Int64.testbit w (Z.of_nat j)).
  rewrite (nth_indep _ false (f 0%nat))
    by (rewrite length_map, length_seq; lia).
  rewrite map_nth.
  rewrite seq_nth by lia.
  subst f; simpl.
  rewrite Z2Nat.id by lia.
  reflexivity.
Qed.

Theorem bits_of_lane_inv : forall bs : list bool,
  length bs = 64%nat -> bits_of_lane (lane_of_bits bs) = bs.
Proof.
  intros bs Hlen.
  apply (nth_ext _ _ false false).
  - unfold bits_of_lane. rewrite length_map, length_seq. lia.
  - intros k Hk.
    unfold bits_of_lane in Hk.
    rewrite length_map, length_seq in Hk.
    unfold bits_of_lane.
    set (f := fun j : nat => Int64.testbit (lane_of_bits bs) (Z.of_nat j)).
    rewrite (nth_indep _ false (f 0%nat))
      by (rewrite length_map, length_seq; lia).
    rewrite map_nth.
    rewrite seq_nth by lia.
    subst f; simpl.
    unfold lane_of_bits.
    rewrite Int64.testbit_repr by (change Int64.zwordsize with 64; lia).
    apply Z_testbit_z_of_bits.
Qed.

(* ========================================================================= *)
(* 3. 5x5 Keccak State Representation and Bijectivity Combinators            *)
(* ========================================================================= *)

Record kvec5 : Type := mkV5 {
  v0 : Int64.int;
  v1 : Int64.int;
  v2 : Int64.int;
  v3 : Int64.int;
  v4 : Int64.int
}.

(** Row-major 5x5 state: row y holds lanes (x=0..4, y), i.e. lane index x + 5*y. *)
Record kstate : Type := mkKState {
  row0 : kvec5;
  row1 : kvec5;
  row2 : kvec5;
  row3 : kvec5;
  row4 : kvec5
}.

Definition kvec5_zero : kvec5 :=
  mkV5 Int64.zero Int64.zero Int64.zero Int64.zero Int64.zero.

Definition kstate_zero : kstate :=
  mkKState kvec5_zero kvec5_zero kvec5_zero kvec5_zero kvec5_zero.

Definition kv_xor (a b : kvec5) : kvec5 :=
  mkV5 (Int64.xor (v0 a) (v0 b))
       (Int64.xor (v1 a) (v1 b))
       (Int64.xor (v2 a) (v2 b))
       (Int64.xor (v3 a) (v3 b))
       (Int64.xor (v4 a) (v4 b)).

Definition kstate_xor (a b : kstate) : kstate :=
  mkKState (kv_xor (row0 a) (row0 b))
           (kv_xor (row1 a) (row1 b))
           (kv_xor (row2 a) (row2 b))
           (kv_xor (row3 a) (row3 b))
           (kv_xor (row4 a) (row4 b)).

Definition kv_get (v : kvec5) (x : nat) : Int64.int :=
  match (x mod 5)%nat with
  | 0%nat => v0 v
  | 1%nat => v1 v
  | 2%nat => v2 v
  | 3%nat => v3 v
  | _ => v4 v
  end.

Definition kv_col_parity (s : kstate) : kvec5 :=
  kv_xor (row0 s)
    (kv_xor (row1 s)
      (kv_xor (row2 s)
        (kv_xor (row3 s) (row4 s)))).

Definition rotl64 (w : Int64.int) (r : nat) : Int64.int :=
  Int64.rol w (Int64.repr (Z.of_nat r)).

Definition rotr64 (w : Int64.int) (r : nat) : Int64.int :=
  Int64.ror w (Int64.repr (Z.of_nat r)).

Definition injective {A B : Type} (f : A -> B) : Prop :=
  forall x y : A, f x = f y -> x = y.

Definition surjective {A B : Type} (f : A -> B) : Prop :=
  forall y : B, exists x : A, f x = y.

Definition bijective {A B : Type} (f : A -> B) : Prop :=
  injective f /\ surjective f.

Lemma bijective_of_inv : forall {A B : Type} (f : A -> B) (g : B -> A),
  (forall x, g (f x) = x) ->
  (forall y, f (g y) = y) ->
  bijective f.
Proof.
  intros A B f g Hgf Hfg.
  split.
  - intros x y Hxy. rewrite <- (Hgf x), <- (Hgf y), Hxy. reflexivity.
  - intros y. exists (g y). apply Hfg.
Qed.

Lemma bijective_id : forall {A : Type}, bijective (fun x : A => x).
Proof.
  intros A. apply (bijective_of_inv (fun x => x) (fun x => x)); intros; reflexivity.
Qed.

Lemma bijective_compose : forall {A B C : Type} (f : B -> C) (g : A -> B),
  bijective f -> bijective g -> bijective (fun x => f (g x)).
Proof.
  intros A B C f g [Hfi Hfs] [Hgi Hgs].
  split.
  - intros x y Hxy. apply Hgi, Hfi, Hxy.
  - intros z. destruct (Hfs z) as [y Hy]. destruct (Hgs y) as [x Hx].
    exists x. rewrite Hx, Hy. reflexivity.
Qed.

(* ========================================================================= *)
(* 4. Step Mappings (theta, rho, pi, chi, iota) and Constructive Inverses    *)
(* ========================================================================= *)

(* ---- 4.1 Theta (FIPS 202 Algorithm 1) ---- *)

Definition theta_D (c : kvec5) : kvec5 :=
  mkV5 (Int64.xor (v4 c) (rotl64 (v1 c) 1))
       (Int64.xor (v0 c) (rotl64 (v2 c) 1))
       (Int64.xor (v1 c) (rotl64 (v3 c) 1))
       (Int64.xor (v2 c) (rotl64 (v4 c) 1))
       (Int64.xor (v3 c) (rotl64 (v0 c) 1)).

Definition keccak_theta (s : kstate) : kstate :=
  let d := theta_D (kv_col_parity s) in
  mkKState (kv_xor (row0 s) d)
           (kv_xor (row1 s) d)
           (kv_xor (row2 s) d)
           (kv_xor (row3 s) d)
           (kv_xor (row4 s) d).

(** Generic 3-term GF(2)[X,Z]/(X^5-1, Z^64-1) linear operator on column parities:
    (theta_op a b r c)[x] = c[x] ^ c[(x+a) mod 5] ^ rotl(c[(x+b) mod 5], r). *)
Definition theta_op (a b r : nat) (c : kvec5) : kvec5 :=
  mkV5
    (Int64.xor (kv_get c 0) (Int64.xor (kv_get c (0 + a)) (rotl64 (kv_get c (0 + b)) r)))
    (Int64.xor (kv_get c 1) (Int64.xor (kv_get c (1 + a)) (rotl64 (kv_get c (1 + b)) r)))
    (Int64.xor (kv_get c 2) (Int64.xor (kv_get c (2 + a)) (rotl64 (kv_get c (2 + b)) r)))
    (Int64.xor (kv_get c 3) (Int64.xor (kv_get c (3 + a)) (rotl64 (kv_get c (3 + b)) r)))
    (Int64.xor (kv_get c 4) (Int64.xor (kv_get c (4 + a)) (rotl64 (kv_get c (4 + b)) r))).

(** Explicit inverse of M = theta_op 4 1 1:
    Since M^192 = id and 191 = 1 + 2 + 4 + 8 + 16 + 32 + 128,
    M^(-1) = M^128 o M^32 o M^16 o M^8 o M^4 o M^2 o M^1. *)
Definition theta_M_inv (c : kvec5) : kvec5 :=
  theta_op 2 3 0
    (theta_op 3 2 32
      (theta_op 4 1 16
        (theta_op 2 3 8
          (theta_op 1 4 4
            (theta_op 3 2 2
              (theta_op 4 1 1 c)))))).

Definition keccak_theta_inv (s : kstate) : kstate :=
  let c := theta_M_inv (kv_col_parity s) in
  let d := theta_D c in
  mkKState (kv_xor (row0 s) d)
           (kv_xor (row1 s) d)
           (kv_xor (row2 s) d)
           (kv_xor (row3 s) d)
           (kv_xor (row4 s) d).

Lemma kv_xor_cancel_r : forall a b : kvec5,
  kv_xor (kv_xor a b) b = a.
Proof.
  intros [a0 a1 a2 a3 a4] [b0 b1 b2 b3 b4].
  unfold kv_xor; simpl; f_equal;
    rewrite Int64.xor_assoc, Int64.xor_idem, Int64.xor_zero; reflexivity.
Qed.

Lemma xor5_shift : forall a0 a1 a2 a3 a4 d : Int64.int,
  Int64.xor (Int64.xor a0 d)
    (Int64.xor (Int64.xor a1 d)
      (Int64.xor (Int64.xor a2 d)
        (Int64.xor (Int64.xor a3 d) (Int64.xor a4 d)))) =
  Int64.xor
    (Int64.xor a0 (Int64.xor a1 (Int64.xor a2 (Int64.xor a3 a4))))
    d.
Proof.
  intros a0 a1 a2 a3 a4 d.
  apply Int64.same_bits_eq; intros i Hi.
  repeat rewrite Int64.bits_xor by assumption.
  generalize (Int64.testbit a0 i) (Int64.testbit a1 i) (Int64.testbit a2 i)
             (Int64.testbit a3 i) (Int64.testbit a4 i) (Int64.testbit d i).
  intros b0 b1 b2 b3 b4 bd.
  destruct b0, b1, b2, b3, b4, bd; reflexivity.
Qed.

Lemma kv_col_parity_xor_all : forall (s : kstate) (d : kvec5),
  kv_col_parity
    (mkKState (kv_xor (row0 s) d) (kv_xor (row1 s) d)
              (kv_xor (row2 s) d) (kv_xor (row3 s) d) (kv_xor (row4 s) d)) =
  kv_xor (kv_col_parity s) d.
Proof.
  intros [[r00 r01 r02 r03 r04] [r10 r11 r12 r13 r14]
          [r20 r21 r22 r23 r24] [r30 r31 r32 r33 r34]
          [r40 r41 r42 r43 r44]] [d0 d1 d2 d3 d4].
  unfold kv_col_parity, kv_xor; simpl; f_equal; apply xor5_shift.
Qed.

Lemma kv_xor_theta_D_eq : forall c : kvec5,
  kv_xor c (theta_D c) = theta_op 4 1 1 c.
Proof.
  intros [c0 c1 c2 c3 c4].
  unfold kv_xor, theta_D, theta_op, kv_get; simpl; reflexivity.
Qed.

Lemma kv_col_parity_theta : forall s : kstate,
  kv_col_parity (keccak_theta s) = theta_op 4 1 1 (kv_col_parity s).
Proof.
  intros s. unfold keccak_theta.
  rewrite kv_col_parity_xor_all.
  apply kv_xor_theta_D_eq.
Qed.

Lemma kv_get_mod5 : forall (c : kvec5) (x y : nat),
  (x mod 5 = y mod 5)%nat -> kv_get c x = kv_get c y.
Proof.
  intros c x y H. unfold kv_get. rewrite H. reflexivity.
Qed.

Lemma kv_get_theta_op : forall (a b r x : nat) (c : kvec5),
  kv_get (theta_op a b r c) x =
  Int64.xor (kv_get c x)
    (Int64.xor (kv_get c (x + a)) (rotl64 (kv_get c (x + b)) r)).
Proof.
  intros a b r x c.
  assert (Hxm : (x mod 5 < 5)%nat) by (apply Nat.mod_upper_bound; lia).
  unfold kv_get at 1.
  destruct (x mod 5)%nat as [| [| [| [| [| k]]]]] eqn:E; [| | | | | lia];
    (simpl; f_equal;
      [ apply kv_get_mod5; rewrite E; reflexivity
      | f_equal;
        [ apply kv_get_mod5; rewrite <- Nat.Div0.add_mod_idemp_l, E; reflexivity
        | f_equal; apply kv_get_mod5; rewrite <- Nat.Div0.add_mod_idemp_l, E; reflexivity ] ]).
Qed.

Lemma bits_rotl64 : forall (w : Int64.int) (r : nat) (i : Z),
  (r < 64)%nat ->
  0 <= i < 64 ->
  Int64.testbit (rotl64 w r) i = Int64.testbit w ((i - Z.of_nat r) mod 64).
Proof.
  intros w r i Hr Hi.
  unfold rotl64.
  rewrite Int64.bits_rol by (change Int64.zwordsize with 64; lia).
  rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia).
  reflexivity.
Qed.

Lemma mod64_sub_sub : forall i r1 r2 : Z,
  ((i - r1) mod 64 - r2) mod 64 = (i - (r1 + r2) mod 64) mod 64.
Proof.
  intros i r1 r2.
  rewrite Zminus_mod.
  rewrite Z.mod_mod by lia.
  rewrite <- Zminus_mod.
  replace (i - r1 - r2) with (i - (r1 + r2)) by lia.
  rewrite Zminus_mod with (a := i) (b := (r1 + r2) mod 64).
  rewrite Z.mod_mod by lia.
  rewrite <- Zminus_mod.
  reflexivity.
Qed.

Lemma xorb_cancel_square : forall b0 b1 b2 b3 b4 b5 : bool,
  xorb (xorb b0 (xorb b1 b2))
       (xorb (xorb b1 (xorb b3 b4)) (xorb b2 (xorb b4 b5))) =
  xorb b0 (xorb b3 b5).
Proof.
  intros b0 b1 b2 b3 b4 b5.
  destruct b0, b1, b2, b3, b4, b5; reflexivity.
Qed.

Lemma xorb_comm_9 : forall a b c d e f g h k : bool,
  xorb (xorb a (xorb b c)) (xorb (xorb d (xorb e f)) (xorb g (xorb h k))) =
  xorb (xorb a (xorb d g)) (xorb (xorb b (xorb e h)) (xorb c (xorb f k))).
Proof.
  intros a b c d e f g h k.
  destruct a, b, c, d, e, f, g, h, k; reflexivity.
Qed.

Lemma theta_op_lane_square : forall (a b r x : nat) (c : kvec5),
  (r < 64)%nat ->
  kv_get (theta_op a b r (theta_op a b r c)) x =
  kv_get (theta_op ((2 * a) mod 5) ((2 * b) mod 5) ((2 * r) mod 64) c) x.
Proof.
  intros a b r x c Hr.
  rewrite !kv_get_theta_op.
  apply Int64.same_bits_eq; intros i Hi.
  change Int64.zwordsize with 64 in Hi.
  assert (Hmod : 0 <= (i - Z.of_nat r) mod 64 < 64) by (apply Z.mod_pos_bound; lia).
  assert (H2r : ((2 * r) mod 64 < 64)%nat) by (apply Nat.mod_upper_bound; lia).
  repeat ((rewrite Int64.bits_xor by (change Int64.zwordsize with 64; lia))
       || (rewrite bits_rotl64 by lia)).
  rewrite mod64_sub_sub.
  replace (Z.of_nat r + Z.of_nat r) with (Z.of_nat (2 * r)) by lia.
  rewrite Nat2Z.inj_mod. change (Z.of_nat 64) with 64.
  replace (kv_get c (x + a + b)) with (kv_get c (x + b + a))
    by (apply kv_get_mod5; f_equal; lia).
  replace (kv_get c (x + a + a)) with (kv_get c (x + (2 * a) mod 5))
    by (apply kv_get_mod5; rewrite Nat.Div0.add_mod, Nat.Div0.mod_mod, <- Nat.Div0.add_mod; f_equal; lia).
  replace (kv_get c (x + b + b)) with (kv_get c (x + (2 * b) mod 5))
    by (apply kv_get_mod5; rewrite Nat.Div0.add_mod, Nat.Div0.mod_mod, <- Nat.Div0.add_mod; f_equal; lia).
  apply xorb_cancel_square.
Qed.

Lemma kvec5_eq_by_get : forall u v : kvec5,
  (forall x, kv_get u x = kv_get v x) -> u = v.
Proof.
  intros [u0 u1 u2 u3 u4] [v0 v1 v2 v3 v4] H.
  f_equal;
    [ exact (H 0%nat) | exact (H 1%nat) | exact (H 2%nat)
    | exact (H 3%nat) | exact (H 4%nat) ].
Qed.

Lemma theta_op_square : forall (a b r : nat) (c : kvec5),
  (r < 64)%nat ->
  theta_op a b r (theta_op a b r c) =
  theta_op ((2 * a) mod 5) ((2 * b) mod 5) ((2 * r) mod 64) c.
Proof.
  intros a b r c Hr.
  apply kvec5_eq_by_get; intros x.
  apply theta_op_lane_square; exact Hr.
Qed.

Lemma theta_op_lane_comm : forall (a1 b1 r1 a2 b2 r2 x : nat) (c : kvec5),
  (r1 < 64)%nat -> (r2 < 64)%nat ->
  kv_get (theta_op a1 b1 r1 (theta_op a2 b2 r2 c)) x =
  kv_get (theta_op a2 b2 r2 (theta_op a1 b1 r1 c)) x.
Proof.
  intros a1 b1 r1 a2 b2 r2 x c Hr1 Hr2.
  rewrite !kv_get_theta_op.
  apply Int64.same_bits_eq; intros i Hi.
  change Int64.zwordsize with 64 in Hi.
  assert (Hm1 : 0 <= (i - Z.of_nat r1) mod 64 < 64) by (apply Z.mod_pos_bound; lia).
  assert (Hm2 : 0 <= (i - Z.of_nat r2) mod 64 < 64) by (apply Z.mod_pos_bound; lia).
  repeat ((rewrite Int64.bits_xor by (change Int64.zwordsize with 64; lia))
       || (rewrite bits_rotl64 by lia)).
  rewrite !mod64_sub_sub.
  replace (Z.of_nat r1 + Z.of_nat r2) with (Z.of_nat r2 + Z.of_nat r1) by lia.
  replace (kv_get c (x + a1 + a2)) with (kv_get c (x + a2 + a1))
    by (apply kv_get_mod5; f_equal; lia).
  replace (kv_get c (x + a1 + b2)) with (kv_get c (x + b2 + a1))
    by (apply kv_get_mod5; f_equal; lia).
  replace (kv_get c (x + b1 + a2)) with (kv_get c (x + a2 + b1))
    by (apply kv_get_mod5; f_equal; lia).
  replace (kv_get c (x + b1 + b2)) with (kv_get c (x + b2 + b1))
    by (apply kv_get_mod5; f_equal; lia).
  apply xorb_comm_9.
Qed.

Lemma theta_op_comm : forall (a1 b1 r1 a2 b2 r2 : nat) (c : kvec5),
  (r1 < 64)%nat -> (r2 < 64)%nat ->
  theta_op a1 b1 r1 (theta_op a2 b2 r2 c) =
  theta_op a2 b2 r2 (theta_op a1 b1 r1 c).
Proof.
  intros a1 b1 r1 a2 b2 r2 c Hr1 Hr2.
  apply kvec5_eq_by_get; intros x.
  apply theta_op_lane_comm; assumption.
Qed.

Lemma rotl64_0 : forall w : Int64.int, rotl64 w 0%nat = w.
Proof.
  intros w. unfold rotl64. simpl. apply Int64.rol_zero.
Qed.

Lemma theta_op_64_128_id : forall c : kvec5,
  theta_op 2 3 0 (theta_op 1 4 0 c) = c.
Proof.
  intros [c0 c1 c2 c3 c4].
  unfold theta_op, kv_get; simpl.
  rewrite !rotl64_0.
  f_equal; apply Int64.same_bits_eq; intros i Hi;
    change Int64.zwordsize with 64 in Hi;
    repeat rewrite Int64.bits_xor by (change Int64.zwordsize with 64; lia);
    generalize (Int64.testbit c0 i) (Int64.testbit c1 i) (Int64.testbit c2 i)
               (Int64.testbit c3 i) (Int64.testbit c4 i);
    intros b0 b1 b2 b3 b4; destruct b0, b1, b2, b3, b4; reflexivity.
Qed.

Lemma theta_M_inv_l : forall c : kvec5,
  theta_M_inv (theta_op 4 1 1 c) = c.
Proof.
  intros c. unfold theta_M_inv.
  rewrite theta_op_square by lia; simpl.
  rewrite theta_op_square by lia; simpl.
  rewrite theta_op_square by lia; simpl.
  rewrite theta_op_square by lia; simpl.
  rewrite theta_op_square by lia; simpl.
  rewrite theta_op_square by lia; simpl.
  apply theta_op_64_128_id.
Qed.

Lemma theta_M_inv_r : forall c : kvec5,
  theta_op 4 1 1 (theta_M_inv c) = c.
Proof.
  intros c. unfold theta_M_inv.
  rewrite (theta_op_comm 4 1 1 2 3 0) by lia.
  rewrite (theta_op_comm 4 1 1 3 2 32) by lia.
  rewrite (theta_op_comm 4 1 1 4 1 16) by lia.
  rewrite (theta_op_comm 4 1 1 2 3 8) by lia.
  rewrite (theta_op_comm 4 1 1 1 4 4) by lia.
  rewrite (theta_op_comm 4 1 1 3 2 2) by lia.
  apply theta_M_inv_l.
Qed.

Lemma keccak_theta_inv_l : forall s : kstate,
  keccak_theta_inv (keccak_theta s) = s.
Proof.
  intros s.
  unfold keccak_theta_inv.
  rewrite kv_col_parity_theta, theta_M_inv_l.
  unfold keccak_theta. simpl.
  destruct s as [r0 r1 r2 r3 r4]; simpl.
  f_equal; apply kv_xor_cancel_r.
Qed.

Lemma keccak_theta_inv_r : forall s : kstate,
  keccak_theta (keccak_theta_inv s) = s.
Proof.
  intros s.
  unfold keccak_theta, keccak_theta_inv.
  rewrite kv_col_parity_xor_all.
  assert (Hpar : kv_xor (kv_col_parity s) (theta_D (theta_M_inv (kv_col_parity s))) =
                 theta_M_inv (kv_col_parity s)).
  {
    set (c := theta_M_inv (kv_col_parity s)).
    assert (Hc : kv_col_parity s = theta_op 4 1 1 c).
    { subst c. rewrite theta_M_inv_r. reflexivity. }
    rewrite Hc. rewrite <- kv_xor_theta_D_eq.
    apply kv_xor_cancel_r.
  }
  rewrite Hpar.
  destruct s as [r0 r1 r2 r3 r4]; simpl.
  f_equal; apply kv_xor_cancel_r.
Qed.

Theorem keccak_theta_bijective : bijective keccak_theta.
Proof.
  apply (bijective_of_inv keccak_theta keccak_theta_inv).
  - exact keccak_theta_inv_l.
  - exact keccak_theta_inv_r.
Qed.

(* ---- 4.2 Rho (FIPS 202 Algorithm 2) ---- *)

Definition rho_at (rho_tbl : list nat) (t : nat) : nat :=
  nth t rho_tbl 0%nat.

Definition keccak_rho_step_with (rho_tbl : list nat) (s : kstate) : kstate :=
  mkKState
    (mkV5 (v0 (row0 s))
          (rotl64 (v1 (row0 s)) (rho_at rho_tbl 0))
          (rotl64 (v2 (row0 s)) (rho_at rho_tbl 18))
          (rotl64 (v3 (row0 s)) (rho_at rho_tbl 6))
          (rotl64 (v4 (row0 s)) (rho_at rho_tbl 12)))
    (mkV5 (rotl64 (v0 (row1 s)) (rho_at rho_tbl 7))
          (rotl64 (v1 (row1 s)) (rho_at rho_tbl 23))
          (rotl64 (v2 (row1 s)) (rho_at rho_tbl 2))
          (rotl64 (v3 (row1 s)) (rho_at rho_tbl 9))
          (rotl64 (v4 (row1 s)) (rho_at rho_tbl 22)))
    (mkV5 (rotl64 (v0 (row2 s)) (rho_at rho_tbl 1))
          (rotl64 (v1 (row2 s)) (rho_at rho_tbl 3))
          (rotl64 (v2 (row2 s)) (rho_at rho_tbl 17))
          (rotl64 (v3 (row2 s)) (rho_at rho_tbl 16))
          (rotl64 (v4 (row2 s)) (rho_at rho_tbl 20)))
    (mkV5 (rotl64 (v0 (row3 s)) (rho_at rho_tbl 13))
          (rotl64 (v1 (row3 s)) (rho_at rho_tbl 8))
          (rotl64 (v2 (row3 s)) (rho_at rho_tbl 4))
          (rotl64 (v3 (row3 s)) (rho_at rho_tbl 5))
          (rotl64 (v4 (row3 s)) (rho_at rho_tbl 15)))
    (mkV5 (rotl64 (v0 (row4 s)) (rho_at rho_tbl 19))
          (rotl64 (v1 (row4 s)) (rho_at rho_tbl 10))
          (rotl64 (v2 (row4 s)) (rho_at rho_tbl 21))
          (rotl64 (v3 (row4 s)) (rho_at rho_tbl 14))
          (rotl64 (v4 (row4 s)) (rho_at rho_tbl 11))).

Definition keccak_rho_step (s : kstate) : kstate :=
  keccak_rho_step_with keccak_rho s.

Definition keccak_rho_inv_with (rho_tbl : list nat) (s : kstate) : kstate :=
  mkKState
    (mkV5 (v0 (row0 s))
          (rotr64 (v1 (row0 s)) (rho_at rho_tbl 0))
          (rotr64 (v2 (row0 s)) (rho_at rho_tbl 18))
          (rotr64 (v3 (row0 s)) (rho_at rho_tbl 6))
          (rotr64 (v4 (row0 s)) (rho_at rho_tbl 12)))
    (mkV5 (rotr64 (v0 (row1 s)) (rho_at rho_tbl 7))
          (rotr64 (v1 (row1 s)) (rho_at rho_tbl 23))
          (rotr64 (v2 (row1 s)) (rho_at rho_tbl 2))
          (rotr64 (v3 (row1 s)) (rho_at rho_tbl 9))
          (rotr64 (v4 (row1 s)) (rho_at rho_tbl 22)))
    (mkV5 (rotr64 (v0 (row2 s)) (rho_at rho_tbl 1))
          (rotr64 (v1 (row2 s)) (rho_at rho_tbl 3))
          (rotr64 (v2 (row2 s)) (rho_at rho_tbl 17))
          (rotr64 (v3 (row2 s)) (rho_at rho_tbl 16))
          (rotr64 (v4 (row2 s)) (rho_at rho_tbl 20)))
    (mkV5 (rotr64 (v0 (row3 s)) (rho_at rho_tbl 13))
          (rotr64 (v1 (row3 s)) (rho_at rho_tbl 8))
          (rotr64 (v2 (row3 s)) (rho_at rho_tbl 4))
          (rotr64 (v3 (row3 s)) (rho_at rho_tbl 5))
          (rotr64 (v4 (row3 s)) (rho_at rho_tbl 15)))
    (mkV5 (rotr64 (v0 (row4 s)) (rho_at rho_tbl 19))
          (rotr64 (v1 (row4 s)) (rho_at rho_tbl 10))
          (rotr64 (v2 (row4 s)) (rho_at rho_tbl 21))
          (rotr64 (v3 (row4 s)) (rho_at rho_tbl 14))
          (rotr64 (v4 (row4 s)) (rho_at rho_tbl 11))).

Lemma rotr64_rotl64 : forall (w : Int64.int) (r : nat),
  rotr64 (rotl64 w r) r = w.
Proof.
  intros w r.
  unfold rotr64, rotl64.
  apply Int64.same_bits_eq; intros i Hi.
  change Int64.zwordsize with 64 in Hi.
  rewrite Int64.bits_ror by (change Int64.zwordsize with 64; lia).
  assert (Hm : 0 <= (i + Int64.unsigned (Int64.repr (Z.of_nat r))) mod Int64.zwordsize < Int64.zwordsize)
    by (apply Z.mod_pos_bound; change Int64.zwordsize with 64; lia).
  rewrite Int64.bits_rol by exact Hm.
  f_equal.
  change Int64.zwordsize with 64.
  rewrite Zminus_mod, Z.mod_mod, <- Zminus_mod by lia.
  replace (i + Int64.unsigned (Int64.repr (Z.of_nat r)) -
           Int64.unsigned (Int64.repr (Z.of_nat r))) with i by lia.
  apply Z.mod_small; lia.
Qed.

Lemma rotl64_rotr64 : forall (w : Int64.int) (r : nat),
  rotl64 (rotr64 w r) r = w.
Proof.
  intros w r.
  unfold rotr64, rotl64.
  apply Int64.same_bits_eq; intros i Hi.
  change Int64.zwordsize with 64 in Hi.
  rewrite Int64.bits_rol by (change Int64.zwordsize with 64; lia).
  assert (Hm : 0 <= (i - Int64.unsigned (Int64.repr (Z.of_nat r))) mod Int64.zwordsize < Int64.zwordsize)
    by (apply Z.mod_pos_bound; change Int64.zwordsize with 64; lia).
  rewrite Int64.bits_ror by exact Hm.
  f_equal.
  change Int64.zwordsize with 64.
  rewrite Zplus_mod, Z.mod_mod, <- Zplus_mod by lia.
  replace (i - Int64.unsigned (Int64.repr (Z.of_nat r)) +
           Int64.unsigned (Int64.repr (Z.of_nat r))) with i by lia.
  apply Z.mod_small; lia.
Qed.

Theorem keccak_rho_bijective : bijective keccak_rho_step.
Proof.
  apply (bijective_of_inv keccak_rho_step (keccak_rho_inv_with keccak_rho));
    intros [[r00 r01 r02 r03 r04] [r10 r11 r12 r13 r14]
            [r20 r21 r22 r23 r24] [r30 r31 r32 r33 r34]
            [r40 r41 r42 r43 r44]];
    unfold keccak_rho_step, keccak_rho_step_with, keccak_rho_inv_with; simpl;
    repeat f_equal; (apply rotr64_rotl64 || apply rotl64_rotr64).
Qed.

(* ---- 4.3 Pi (FIPS 202 Algorithm 3: A'[x, y] = A[(x + 3y) mod 5, x]) ---- *)

Definition keccak_pi_step (s : kstate) : kstate :=
  mkKState
    (mkV5 (v0 (row0 s)) (v1 (row1 s)) (v2 (row2 s)) (v3 (row3 s)) (v4 (row4 s)))
    (mkV5 (v3 (row0 s)) (v4 (row1 s)) (v0 (row2 s)) (v1 (row3 s)) (v2 (row4 s)))
    (mkV5 (v1 (row0 s)) (v2 (row1 s)) (v3 (row2 s)) (v4 (row3 s)) (v0 (row4 s)))
    (mkV5 (v4 (row0 s)) (v0 (row1 s)) (v1 (row2 s)) (v2 (row3 s)) (v3 (row4 s)))
    (mkV5 (v2 (row0 s)) (v3 (row1 s)) (v4 (row2 s)) (v0 (row3 s)) (v1 (row4 s))).

Definition keccak_pi_inv (s : kstate) : kstate :=
  mkKState
    (mkV5 (v0 (row0 s)) (v0 (row2 s)) (v0 (row4 s)) (v0 (row1 s)) (v0 (row3 s)))
    (mkV5 (v1 (row3 s)) (v1 (row0 s)) (v1 (row2 s)) (v1 (row4 s)) (v1 (row1 s)))
    (mkV5 (v2 (row1 s)) (v2 (row3 s)) (v2 (row0 s)) (v2 (row2 s)) (v2 (row4 s)))
    (mkV5 (v3 (row4 s)) (v3 (row1 s)) (v3 (row3 s)) (v3 (row0 s)) (v3 (row2 s)))
    (mkV5 (v4 (row2 s)) (v4 (row4 s)) (v4 (row1 s)) (v4 (row3 s)) (v4 (row0 s))).

Theorem keccak_pi_bijective : bijective keccak_pi_step.
Proof.
  apply (bijective_of_inv keccak_pi_step keccak_pi_inv);
    intros [[r00 r01 r02 r03 r04] [r10 r11 r12 r13 r14]
            [r20 r21 r22 r23 r24] [r30 r31 r32 r33 r34]
            [r40 r41 r42 r43 r44]];
    reflexivity.
Qed.

(* ---- 4.4 Chi (FIPS 202 Algorithm 4; exact order 4 on GF(2)^5) ---- *)

Definition chi_row (r : kvec5) : kvec5 :=
  mkV5 (Int64.xor (v0 r) (Int64.and (Int64.not (v1 r)) (v2 r)))
       (Int64.xor (v1 r) (Int64.and (Int64.not (v2 r)) (v3 r)))
       (Int64.xor (v2 r) (Int64.and (Int64.not (v3 r)) (v4 r)))
       (Int64.xor (v3 r) (Int64.and (Int64.not (v4 r)) (v0 r)))
       (Int64.xor (v4 r) (Int64.and (Int64.not (v0 r)) (v1 r))).

Definition keccak_chi (s : kstate) : kstate :=
  mkKState (chi_row (row0 s))
           (chi_row (row1 s))
           (chi_row (row2 s))
           (chi_row (row3 s))
           (chi_row (row4 s)).

Definition keccak_chi_inv (s : kstate) : kstate :=
  keccak_chi (keccak_chi (keccak_chi s)).

Lemma chi_row_order4 : forall r : kvec5,
  chi_row (chi_row (chi_row (chi_row r))) = r.
Proof.
  intros [a0 a1 a2 a3 a4].
  unfold chi_row; simpl.
  f_equal; apply Int64.same_bits_eq; intros i Hi;
    repeat ((rewrite Int64.bits_xor by assumption)
         || (rewrite Int64.bits_and by assumption)
         || (rewrite Int64.bits_not by assumption));
    generalize (Int64.testbit a0 i) (Int64.testbit a1 i) (Int64.testbit a2 i)
               (Int64.testbit a3 i) (Int64.testbit a4 i);
    intros b0 b1 b2 b3 b4; destruct b0, b1, b2, b3, b4; reflexivity.
Qed.

Theorem keccak_chi_bijective : bijective keccak_chi.
Proof.
  apply (bijective_of_inv keccak_chi keccak_chi_inv);
    intros [r0 r1 r2 r3 r4];
    unfold keccak_chi_inv, keccak_chi; simpl;
    f_equal; apply chi_row_order4.
Qed.

(* ---- 4.5 Iota (FIPS 202 Algorithm 6) ---- *)

Definition keccak_iota_rc (rc : Int64.int) (s : kstate) : kstate :=
  let r0 := row0 s in
  mkKState (mkV5 (Int64.xor (v0 r0) rc) (v1 r0) (v2 r0) (v3 r0) (v4 r0))
           (row1 s) (row2 s) (row3 s) (row4 s).

Definition keccak_iota (round : nat) (s : kstate) : kstate :=
  keccak_iota_rc (nth round keccak_rc Int64.zero) s.

Lemma keccak_iota_rc_involutive : forall (rc : Int64.int) (s : kstate),
  keccak_iota_rc rc (keccak_iota_rc rc s) = s.
Proof.
  intros rc [[a0 a1 a2 a3 a4] r1 r2 r3 r4].
  unfold keccak_iota_rc; simpl.
  f_equal; f_equal.
  rewrite Int64.xor_assoc, Int64.xor_idem, Int64.xor_zero. reflexivity.
Qed.

Theorem keccak_iota_bijective : forall round : nat,
  bijective (keccak_iota round).
Proof.
  intros round.
  apply (bijective_of_inv (keccak_iota round) (keccak_iota round));
    intros s; apply keccak_iota_rc_involutive.
Qed.

(* ---- 4.6 Full Round and Keccak-f[1600] Permutation ---- *)

Definition keccak_round_with (rc_tbl : list Int64.int) (rho_tbl : list nat)
  (round : nat) (s : kstate) : kstate :=
  keccak_iota_rc (nth round rc_tbl Int64.zero)
    (keccak_chi
      (keccak_pi_step
        (keccak_rho_step_with rho_tbl
          (keccak_theta s)))).

Definition keccak_round (round : nat) (s : kstate) : kstate :=
  keccak_iota round
    (keccak_chi
      (keccak_pi_step
        (keccak_rho_step
          (keccak_theta s)))).

Definition keccak_f1600_with (rc_tbl : list Int64.int) (rho_tbl : list nat)
  (s : kstate) : kstate :=
  fold_left (fun st r => keccak_round_with rc_tbl rho_tbl r st) (seq 0 24) s.

Definition keccak_f1600 (s : kstate) : kstate :=
  fold_left (fun st r => keccak_round r st) (seq 0 24) s.

Theorem keccak_round_bijective : forall round : nat,
  bijective (keccak_round round).
Proof.
  intros round.
  unfold keccak_round.
  apply bijective_compose; [apply keccak_iota_bijective |].
  apply bijective_compose; [apply keccak_chi_bijective |].
  apply bijective_compose; [apply keccak_pi_bijective |].
  apply bijective_compose; [apply keccak_rho_bijective |].
  apply keccak_theta_bijective.
Qed.

Lemma bijective_fold_rounds : forall (rs : list nat),
  bijective (fun s => fold_left (fun st r => keccak_round r st) rs s).
Proof.
  induction rs as [| r rs' IH].
  - simpl. apply bijective_id.
  - simpl.
    apply (bijective_compose
             (fun s => fold_left (fun st r0 => keccak_round r0 st) rs' s)
             (keccak_round r)).
    + exact IH.
    + apply keccak_round_bijective.
Qed.

Theorem keccak_f1600_bijective : bijective keccak_f1600.
Proof.
  unfold keccak_f1600.
  apply bijective_fold_rounds.
Qed.

(* ========================================================================= *)
(* 5. Sponge Padding (pad10*1) and Domain Separation Proofs                  *)
(* ========================================================================= *)

Definition pad10star1_with (rate : nat) (ds pad_end : Z) (msg : list Z) : list Z :=
  let rem := ((length msg) mod rate)%nat in
  let pad_len := (rate - rem)%nat in
  if Nat.eqb pad_len 1%nat then
    msg ++ [Z.lor ds pad_end]
  else
    msg ++ [ds] ++ repeat 0 (pad_len - 2)%nat ++ [pad_end].

Definition pad10star1 (rate : nat) (ds : Z) (msg : list Z) : list Z :=
  pad10star1_with rate ds keccak_pad_end_byte msg.

Lemma pad10star1_length_multiple : forall (rate : nat) (ds : Z) (msg : list Z),
  (rate > 0)%nat ->
  (length (pad10star1 rate ds msg) mod rate = 0)%nat.
Proof.
  intros rate ds msg Hrate.
  unfold pad10star1, pad10star1_with.
  assert (Hrem : (length msg mod rate < rate)%nat) by (apply Nat.mod_upper_bound; lia).
  destruct (Nat.eqb (rate - length msg mod rate) 1) eqn:Heq.
  - apply Nat.eqb_eq in Heq.
    rewrite length_app; simpl.
    pose proof (Nat.div_mod (length msg) rate ltac:(lia)) as Hdm.
    replace (length msg + 1)%nat with ((length msg / rate + 1) * rate)%nat by lia.
    apply Nat.Div0.mod_mul.
  - apply Nat.eqb_neq in Heq.
    rewrite !length_app, repeat_length; simpl.
    pose proof (Nat.div_mod (length msg) rate ltac:(lia)) as Hdm.
    replace (length msg + S (rate - length msg mod rate - 2 + 1))%nat
      with ((length msg / rate + 1) * rate)%nat by lia.
    apply Nat.Div0.mod_mul.
Qed.

Lemma app_eq_last : forall {A : Type} (l1 l2 : list A) (x1 x2 : A),
  l1 ++ [x1] = l2 ++ [x2] -> l1 = l2 /\ x1 = x2.
Proof.
  intros A l1 l2 x1 x2 H.
  assert (Hrev : rev (l1 ++ [x1]) = rev (l2 ++ [x2])) by (f_equal; exact H).
  rewrite !rev_app_distr in Hrev; simpl in Hrev.
  inversion Hrev as [[Hx Hl]].
  split; [| reflexivity].
  rewrite <- (rev_involutive l1), <- (rev_involutive l2), Hl. reflexivity.
Qed.

Lemma repeat_cons_app : forall {A : Type} (x : A) (n : nat),
  repeat x n ++ [x] = x :: repeat x n.
Proof.
  intros A x n. induction n as [| n' IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma strip_repeat_zero : forall (k1 k2 : nat) (m1 m2 : list Z) (d1 d2 : Z),
  d1 <> 0 -> d2 <> 0 ->
  m1 ++ [d1] ++ repeat 0 k1 = m2 ++ [d2] ++ repeat 0 k2 ->
  m1 = m2 /\ d1 = d2 /\ k1 = k2.
Proof.
  induction k1 as [| k1' IH]; intros k2 m1 m2 d1 d2 Hd1 Hd2 H.
  - destruct k2 as [| k2'].
    + simpl in H.
      destruct (app_eq_last m1 m2 d1 d2 H) as [Hm Hd].
      repeat split; assumption.
    + simpl in H.
      replace (m2 ++ d2 :: 0 :: repeat 0 k2')
        with ((m2 ++ [d2] ++ repeat 0 k2') ++ [0]) in H.
      * destruct (app_eq_last _ _ d1 0 H) as [_ Hcontra]. contradiction.
      * rewrite <- !app_assoc. f_equal. simpl. f_equal. apply repeat_cons_app.
  - destruct k2 as [| k2'].
    + simpl in H.
      replace (m1 ++ d1 :: 0 :: repeat 0 k1')
        with ((m1 ++ [d1] ++ repeat 0 k1') ++ [0]) in H.
      * destruct (app_eq_last _ _ 0 d2 H) as [_ Hcontra].
        exfalso; apply Hd2; symmetry; exact Hcontra.
      * rewrite <- !app_assoc. f_equal. simpl. f_equal. apply repeat_cons_app.
    + simpl in H.
      replace (m1 ++ d1 :: 0 :: repeat 0 k1')
        with ((m1 ++ [d1] ++ repeat 0 k1') ++ [0]) in H.
      2:{ rewrite <- !app_assoc. f_equal. simpl. f_equal. apply repeat_cons_app. }
      replace (m2 ++ d2 :: 0 :: repeat 0 k2')
        with ((m2 ++ [d2] ++ repeat 0 k2') ++ [0]) in H.
      2:{ rewrite <- !app_assoc. f_equal. simpl. f_equal. apply repeat_cons_app. }
      destruct (app_eq_last _ _ 0 0 H) as [Hpre _].
      destruct (IH k2' m1 m2 d1 d2 Hd1 Hd2 Hpre) as [Hm [Hd Hk]].
      subst. repeat split.
Qed.

Lemma Z_lor_0x80_eq_add : forall ds : Z,
  0 <= ds < 128 -> Z.lor ds 0x80 = ds + 128.
Proof.
  intros ds Hds.
  destruct (Z.eq_dec ds 0) as [-> | Hpos]; [reflexivity |].
  assert (Hbit7 : Z.testbit ds 7 = false).
  { apply Z.bits_above_log2; [lia | apply Z.log2_lt_pow2; lia]. }
  assert (H128 : forall n, 0 <= n -> n <> 7 -> Z.testbit 128 n = false).
  { intros n Hn Hneq. change 128 with (2 ^ 7). apply Z.pow2_bits_false; lia. }
  rewrite Z.add_nocarry_lxor.
  - apply Z.bits_inj'; intros n Hn.
    rewrite Z.lor_spec, Z.lxor_spec.
    destruct (Z.eq_dec n 7) as [-> | Hneq].
    + rewrite Hbit7; reflexivity.
    + change 0x80 with 128. rewrite H128 by lia.
      rewrite orb_false_r, xorb_false_r; reflexivity.
  - apply Z.bits_inj'; intros n Hn.
    rewrite Z.land_spec, Z.testbit_0_l.
    destruct (Z.eq_dec n 7) as [-> | Hneq].
    + rewrite Hbit7; reflexivity.
    + rewrite H128 by lia. rewrite andb_false_r; reflexivity.
Qed.

Lemma pad10star1_recovers : forall (rate : nat) (ds1 ds2 : Z) (m1 m2 : list Z),
  (rate > 0)%nat ->
  0 < ds1 < 128 ->
  0 < ds2 < 128 ->
  pad10star1 rate ds1 m1 = pad10star1 rate ds2 m2 ->
  ds1 = ds2 /\ m1 = m2.
Proof.
  intros rate ds1 ds2 m1 m2 Hrate Hds1 Hds2 Heq.
  unfold pad10star1, pad10star1_with, keccak_pad_end_byte in Heq.
  destruct (Nat.eqb (rate - length m1 mod rate) 1) eqn:E1;
  destruct (Nat.eqb (rate - length m2 mod rate) 1) eqn:E2.
  - destruct (app_eq_last _ _ _ _ Heq) as [Hm Hlast].
    rewrite !Z_lor_0x80_eq_add in Hlast by lia.
    split; [lia | exact Hm].
  - rewrite !app_assoc in Heq.
    destruct (app_eq_last _ _ _ _ Heq) as [_ Hlast].
    rewrite Z_lor_0x80_eq_add in Hlast by lia. lia.
  - rewrite !app_assoc in Heq.
    destruct (app_eq_last _ _ _ _ Heq) as [_ Hlast].
    rewrite Z_lor_0x80_eq_add in Hlast by lia. lia.
  - rewrite !app_assoc in Heq.
    destruct (app_eq_last _ _ _ _ Heq) as [Hpre _].
    rewrite <- !app_assoc in Hpre.
    destruct (strip_repeat_zero _ _ m1 m2 ds1 ds2 ltac:(lia) ltac:(lia) Hpre)
      as [Hm [Hd _]].
    split; assumption.
Qed.

Theorem pad10star1_injective : forall (rate : nat) (ds : Z) (m1 m2 : list Z),
  (rate > 0)%nat ->
  0 < ds < 128 ->
  pad10star1 rate ds m1 = pad10star1 rate ds m2 ->
  m1 = m2.
Proof.
  intros rate ds m1 m2 Hrate Hds Heq.
  destruct (pad10star1_recovers rate ds ds m1 m2 Hrate Hds Hds Heq) as [_ Hm].
  exact Hm.
Qed.

Theorem sha3_shake_domain_disjoint : forall (rate : nat) (m1 m2 : list Z),
  (rate > 0)%nat ->
  pad10star1 rate sha3_domain_sep m1 <> pad10star1 rate shake_domain_sep m2.
Proof.
  intros rate m1 m2 Hrate Heq.
  destruct (pad10star1_recovers rate sha3_domain_sep shake_domain_sep m1 m2
              Hrate ltac:(unfold sha3_domain_sep; lia)
              ltac:(unfold shake_domain_sep; lia) Heq) as [Hds _].
  unfold sha3_domain_sep, shake_domain_sep in Hds. lia.
Qed.

(* ========================================================================= *)
(* 6. Byte-Lane Serialization and Sponge Construction (SHA-3 / SHAKE)        *)
(* ========================================================================= *)

Definition byte_at (bs : list Z) (idx : nat) : Z :=
  Z.land (nth idx bs 0) 0xFF.

Definition lane_of_bytes_at (bs : list Z) (base : nat) : Int64.int :=
  Int64.repr
    (Z.lor (byte_at bs base)
      (Z.lor (Z.shiftl (byte_at bs (base + 1)) 8)
        (Z.lor (Z.shiftl (byte_at bs (base + 2)) 16)
          (Z.lor (Z.shiftl (byte_at bs (base + 3)) 24)
            (Z.lor (Z.shiftl (byte_at bs (base + 4)) 32)
              (Z.lor (Z.shiftl (byte_at bs (base + 5)) 40)
                (Z.lor (Z.shiftl (byte_at bs (base + 6)) 48)
                       (Z.shiftl (byte_at bs (base + 7)) 56)))))))).

Definition kvec5_of_bytes_at (bs : list Z) (base : nat) : kvec5 :=
  mkV5 (lane_of_bytes_at bs base)
       (lane_of_bytes_at bs (base + 8))
       (lane_of_bytes_at bs (base + 16))
       (lane_of_bytes_at bs (base + 24))
       (lane_of_bytes_at bs (base + 32)).

Definition kstate_of_bytes (bs : list Z) : kstate :=
  mkKState (kvec5_of_bytes_at bs 0)
           (kvec5_of_bytes_at bs 40)
           (kvec5_of_bytes_at bs 80)
           (kvec5_of_bytes_at bs 120)
           (kvec5_of_bytes_at bs 160).

Definition bytes_of_lane_le (w : Int64.int) : list Z :=
  let u := Int64.unsigned w in
  [ Z.land u 0xFF;
    Z.land (Z.shiftr u 8) 0xFF;
    Z.land (Z.shiftr u 16) 0xFF;
    Z.land (Z.shiftr u 24) 0xFF;
    Z.land (Z.shiftr u 32) 0xFF;
    Z.land (Z.shiftr u 40) 0xFF;
    Z.land (Z.shiftr u 48) 0xFF;
    Z.land (Z.shiftr u 56) 0xFF ].

Definition bytes_of_kvec5 (v : kvec5) : list Z :=
  bytes_of_lane_le (v0 v) ++ bytes_of_lane_le (v1 v) ++
  bytes_of_lane_le (v2 v) ++ bytes_of_lane_le (v3 v) ++
  bytes_of_lane_le (v4 v).

Definition bytes_of_kstate (s : kstate) : list Z :=
  bytes_of_kvec5 (row0 s) ++ bytes_of_kvec5 (row1 s) ++
  bytes_of_kvec5 (row2 s) ++ bytes_of_kvec5 (row3 s) ++
  bytes_of_kvec5 (row4 s).

Lemma bytes_of_kstate_length : forall s : kstate,
  length (bytes_of_kstate s) = 200%nat.
Proof.
  intros [r0 r1 r2 r3 r4].
  destruct r0, r1, r2, r3, r4.
  unfold bytes_of_kstate, bytes_of_kvec5, bytes_of_lane_le.
  simpl. reflexivity.
Qed.

Fixpoint keccak_absorb_blocks (fuel : nat) (f : kstate -> kstate) (rate : nat)
  (st : kstate) (rem : list Z) : kstate :=
  match fuel with
  | O => st
  | S fuel' =>
    match rem with
    | [] => st
    | _ =>
      let blk := firstn rate rem in
      let rest := skipn rate rem in
      keccak_absorb_blocks fuel' f rate (f (kstate_xor st (kstate_of_bytes blk))) rest
    end
  end.

Fixpoint keccak_squeeze_blocks (fuel : nat) (f : kstate -> kstate) (rate : nat)
  (st : kstate) (need : nat) : list Z :=
  match fuel with
  | O => []
  | S fuel' =>
    match need with
    | O => []
    | _ =>
      let chunk := firstn (Nat.min rate need) (bytes_of_kstate st) in
      if Nat.leb need rate then
        chunk
      else
        chunk ++ keccak_squeeze_blocks fuel' f rate (f st) (need - rate)%nat
    end
  end.

Lemma keccak_squeeze_blocks_length : forall fuel f rate st need,
  (0 < rate <= 200)%nat ->
  (need <= fuel)%nat ->
  length (keccak_squeeze_blocks fuel f rate st need) = need.
Proof.
  induction fuel as [| fuel' IH]; intros f rate st need Hrate Hneed.
  - simpl. lia.
  - simpl. destruct need as [| n]; [reflexivity |].
    destruct (Nat.leb (S n) rate) eqn:Hle.
    + apply Nat.leb_le in Hle.
      rewrite length_firstn, bytes_of_kstate_length. lia.
    + apply Nat.leb_gt in Hle.
      rewrite length_app, length_firstn, bytes_of_kstate_length.
      rewrite IH by lia. lia.
Qed.

Definition keccak_sponge_with (f : kstate -> kstate) (rate : nat)
  (ds pad_end : Z) (msg : list Z) (out_len : nat) : list Z :=
  let padded := pad10star1_with rate ds pad_end msg in
  let st := keccak_absorb_blocks (length padded) f rate kstate_zero padded in
  keccak_squeeze_blocks out_len f rate st out_len.

Definition keccak_sponge (rate : nat) (ds : Z) (msg : list Z) (out_len : nat) : list Z :=
  keccak_sponge_with keccak_f1600 rate ds keccak_pad_end_byte msg out_len.

Definition sha3_256 (msg : list Z) : list Z :=
  keccak_sponge 136%nat sha3_domain_sep msg 32%nat.

Definition sha3_384 (msg : list Z) : list Z :=
  keccak_sponge 104%nat sha3_domain_sep msg 48%nat.

Definition sha3_512 (msg : list Z) : list Z :=
  keccak_sponge 72%nat sha3_domain_sep msg 64%nat.

Definition shake128 (msg : list Z) (out_len : nat) : list Z :=
  keccak_sponge 168%nat shake_domain_sep msg out_len.

Definition shake256 (msg : list Z) (out_len : nat) : list Z :=
  keccak_sponge 136%nat shake_domain_sep msg out_len.

Theorem sha3_256_len_32 : forall msg : list Z,
  length (sha3_256 msg) = 32%nat.
Proof.
  intros msg. unfold sha3_256, keccak_sponge, keccak_sponge_with.
  apply keccak_squeeze_blocks_length; lia.
Qed.

Theorem sha3_384_len_48 : forall msg : list Z,
  length (sha3_384 msg) = 48%nat.
Proof.
  intros msg. unfold sha3_384, keccak_sponge, keccak_sponge_with.
  apply keccak_squeeze_blocks_length; lia.
Qed.

Theorem sha3_512_len_64 : forall msg : list Z,
  length (sha3_512 msg) = 64%nat.
Proof.
  intros msg. unfold sha3_512, keccak_sponge, keccak_sponge_with.
  apply keccak_squeeze_blocks_length; lia.
Qed.

Theorem shake128_len : forall (msg : list Z) (out_len : nat),
  length (shake128 msg out_len) = out_len.
Proof.
  intros msg out_len. unfold shake128, keccak_sponge, keccak_sponge_with.
  apply keccak_squeeze_blocks_length; lia.
Qed.

Theorem shake256_len : forall (msg : list Z) (out_len : nat),
  length (shake256 msg out_len) = out_len.
Proof.
  intros msg out_len. unfold shake256, keccak_sponge, keccak_sponge_with.
  apply keccak_squeeze_blocks_length; lia.
Qed.

(* ========================================================================= *)
(* 7. Concrete NIST FIPS 202 KAT Theorems (matching NIST_RFC_MANIFEST.json)  *)
(* ========================================================================= *)

Theorem sha3_256_empty_kat :
  sha3_256 [] =
  [ 0xa7; 0xff; 0xc6; 0xf8; 0xbf; 0x1e; 0xd7; 0x66;
    0x51; 0xc1; 0x47; 0x56; 0xa0; 0x61; 0xd6; 0x62;
    0xf5; 0x80; 0xff; 0x4d; 0xe4; 0x3b; 0x49; 0xfa;
    0x82; 0xd8; 0x0a; 0x4b; 0x80; 0xf8; 0x43; 0x4a ].
Proof. vm_compute; reflexivity. Qed.

Theorem sha3_256_abc_kat :
  sha3_256 [0x61; 0x62; 0x63] =
  [ 0x3a; 0x98; 0x5d; 0xa7; 0x4f; 0xe2; 0x25; 0xb2;
    0x04; 0x5c; 0x17; 0x2d; 0x6b; 0xd3; 0x90; 0xbd;
    0x85; 0x5f; 0x08; 0x6e; 0x3e; 0x9d; 0x52; 0x5b;
    0x46; 0xbf; 0xe2; 0x45; 0x11; 0x43; 0x15; 0x32 ].
Proof. vm_compute; reflexivity. Qed.

Theorem sha3_384_abc_kat :
  sha3_384 [0x61; 0x62; 0x63] =
  [ 0xec; 0x01; 0x49; 0x82; 0x88; 0x51; 0x6f; 0xc9;
    0x26; 0x45; 0x9f; 0x58; 0xe2; 0xc6; 0xad; 0x8d;
    0xf9; 0xb4; 0x73; 0xcb; 0x0f; 0xc0; 0x8c; 0x25;
    0x96; 0xda; 0x7c; 0xf0; 0xe4; 0x9b; 0xe4; 0xb2;
    0x98; 0xd8; 0x8c; 0xea; 0x92; 0x7a; 0xc7; 0xf5;
    0x39; 0xf1; 0xed; 0xf2; 0x28; 0x37; 0x6d; 0x25 ].
Proof. vm_compute; reflexivity. Qed.

Theorem sha3_512_abc_kat :
  sha3_512 [0x61; 0x62; 0x63] =
  [ 0xb7; 0x51; 0x85; 0x0b; 0x1a; 0x57; 0x16; 0x8a;
    0x56; 0x93; 0xcd; 0x92; 0x4b; 0x6b; 0x09; 0x6e;
    0x08; 0xf6; 0x21; 0x82; 0x74; 0x44; 0xf7; 0x0d;
    0x88; 0x4f; 0x5d; 0x02; 0x40; 0xd2; 0x71; 0x2e;
    0x10; 0xe1; 0x16; 0xe9; 0x19; 0x2a; 0xf3; 0xc9;
    0x1a; 0x7e; 0xc5; 0x76; 0x47; 0xe3; 0x93; 0x40;
    0x57; 0x34; 0x0b; 0x4c; 0xf4; 0x08; 0xd5; 0xa5;
    0x65; 0x92; 0xf8; 0x27; 0x4e; 0xec; 0x53; 0xf0 ].
Proof. vm_compute; reflexivity. Qed.

Theorem shake128_abc_kat :
  shake128 [0x61; 0x62; 0x63] 32%nat =
  [ 0x58; 0x81; 0x09; 0x2d; 0xd8; 0x18; 0xbf; 0x5c;
    0xf8; 0xa3; 0xdd; 0xb7; 0x93; 0xfb; 0xcb; 0xa7;
    0x40; 0x97; 0xd5; 0xc5; 0x26; 0xa6; 0xd3; 0x5f;
    0x97; 0xb8; 0x33; 0x51; 0x94; 0x0f; 0x2c; 0xc8 ].
Proof. vm_compute; reflexivity. Qed.

Theorem shake256_abc_kat :
  shake256 [0x61; 0x62; 0x63] 64%nat =
  [ 0x48; 0x33; 0x66; 0x60; 0x13; 0x60; 0xa8; 0x77;
    0x1c; 0x68; 0x63; 0x08; 0x0c; 0xc4; 0x11; 0x4d;
    0x8d; 0xb4; 0x45; 0x30; 0xf8; 0xf1; 0xe1; 0xee;
    0x4f; 0x94; 0xea; 0x37; 0xe7; 0x8b; 0x57; 0x39;
    0xd5; 0xa1; 0x5b; 0xef; 0x18; 0x6a; 0x53; 0x86;
    0xc7; 0x57; 0x44; 0xc0; 0x52; 0x7e; 0x1f; 0xaa;
    0x9f; 0x87; 0x26; 0xe4; 0x62; 0xa1; 0x2a; 0x4f;
    0xeb; 0x06; 0xbd; 0x88; 0x01; 0xe7; 0x51; 0xe4 ].
Proof. vm_compute; reflexivity. Qed.
