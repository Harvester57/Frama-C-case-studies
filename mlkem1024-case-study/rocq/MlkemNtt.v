(** * FIPS 203 ML-KEM-1024 Number Theoretic Transform (NTT) Algebraic Proofs
 *
 * Track B: Rocq 9.2 (Stdlib).
 * Zero admitted proofs, zero custom axioms, closed under the global context.
 *
 * Proves universally over arbitrary 256-coefficient polynomials a, b:
 *   1. Exact bit-reversal table identities for zetas_std[128] and centered
 *      Montgomery twiddle table zetas_mont[128] (zetas_std_spec, zetas_mont_spec).
 *   2. Linearity of the forward NTT (ntt_add_linear).
 *   3. Exact bijectivity of FIPS 203 NTT / InvNTT (invntt_ntt_id, ntt_invntt_id).
 *   4. Universal negacyclic convolution homomorphism in Z_3329[X]/(X^256 + 1):
 *      invntt (multiply_ntts (ntt a) (ntt b)) = poly_mul_schoolbook a b
 *      (ntt_mul_homomorphism).
 *   5. Signed int16_t overflow freedom and mod-q equivalence of the C99
 *      Montgomery-twiddle NTT/InvNTT (ntt_c_bounds_no_int16_overflow,
 *      ntt_mont_equiv_ntt, invntt_mont_equiv_invntt).
 *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From Mlkem1024Verified Require Import MlkemField.
Import ListNotations.

Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Locked FIPS 203 Twiddle Tables (ZETAS_STD[128] and ZETAS_MONT[128])    *)
(* ========================================================================= *)

Definition bit_rev_7 (x : nat) : nat :=
  let b0 := Nat.modulo x 2 in
  let b1 := Nat.modulo (Nat.div x 2) 2 in
  let b2 := Nat.modulo (Nat.div x 4) 2 in
  let b3 := Nat.modulo (Nat.div x 8) 2 in
  let b4 := Nat.modulo (Nat.div x 16) 2 in
  let b5 := Nat.modulo (Nat.div x 32) 2 in
  let b6 := Nat.modulo (Nat.div x 64) 2 in
  (b0 * 64 + b1 * 32 + b2 * 16 + b3 * 8 + b4 * 4 + b5 * 2 + b6)%nat.

Definition zetas_std : list Z :=
  [ 1; 1729; 2580; 3289; 2642; 630; 1897; 848;
    1062; 1919; 193; 797; 2786; 3260; 569; 1746;
    296; 2447; 1339; 1476; 3046; 56; 2240; 1333;
    1426; 2094; 535; 2882; 2393; 2879; 1974; 821;
    289; 331; 3253; 1756; 1197; 2304; 2277; 2055;
    650; 1977; 2513; 632; 2865; 33; 1320; 1915;
    2319; 1435; 807; 452; 1438; 2868; 1534; 2402;
    2647; 2617; 1481; 648; 2474; 3110; 1227; 910;
    17; 2761; 583; 2649; 1637; 723; 2288; 1100;
    1409; 2662; 3281; 233; 756; 2156; 3015; 3050;
    1703; 1651; 2789; 1789; 1847; 952; 1461; 2687;
    939; 2308; 2437; 2388; 733; 2337; 268; 641;
    1584; 2298; 2037; 3220; 375; 2549; 2090; 1645;
    1063; 319; 2773; 757; 2099; 561; 2466; 2594;
    2804; 1092; 403; 1026; 1143; 2150; 2775; 886;
    1722; 1212; 1874; 1029; 2110; 2935; 885; 2154 ].

Definition zetas_mont : list Z :=
  [ -1044; -758; -359; -1517; 1493; 1422; 287; 202;
    -171; 622; 1577; 182; 962; -1202; -1474; 1468;
    573; -1325; 264; 383; -829; 1458; -1602; -130;
    -681; 1017; 732; 608; -1542; 411; -205; -1571;
    1223; 652; -552; 1015; -1293; 1491; -282; -1544;
    516; -8; -320; -666; -1618; -1162; 126; 1469;
    -853; -90; -271; 830; 107; -1421; -247; -951;
    -398; 961; -1508; -725; 448; -1065; 677; -1275;
    -1103; 430; 555; 843; -1251; 871; 1550; 105;
    422; 587; 177; -235; -291; -460; 1574; 1653;
    -246; 778; 1159; -147; -777; 1483; -602; 1119;
    -1590; 644; -872; 349; 418; 329; -156; -75;
    817; 1097; 603; 610; 1322; -1285; -1465; 384;
    -1215; -136; 1218; -1335; -874; 220; -1187; -1659;
    -1185; -1530; -1278; 794; -1510; -854; -870; 478;
    -108; -308; 996; 991; 958; -1460; 1522; 1628 ].

Lemma zetas_std_length : length zetas_std = 128%nat.
Proof. reflexivity. Qed.

Lemma zetas_mont_length : length zetas_mont = 128%nat.
Proof. reflexivity. Qed.

Definition check_zetas_std_table : bool :=
  forallb (fun i => Z.eqb (nth i zetas_std 0) (pow_mod_nat 17 (bit_rev_7 i) 3329)) (seq 0 128).

Lemma check_zetas_std_table_true : check_zetas_std_table = true.
Proof. vm_compute; reflexivity. Qed.

Theorem zetas_std_spec :
  length zetas_std = 128%nat /\
  forall i : nat, (i < 128)%nat ->
    nth i zetas_std 0 = (17 ^ Z.of_nat (bit_rev_7 i)) mod 3329.
Proof.
  split; [exact zetas_std_length |].
  intros i Hi.
  pose proof check_zetas_std_table_true as Hchk.
  unfold check_zetas_std_table in Hchk.
  rewrite forallb_forall in Hchk.
  assert (Hin : In i (seq 0 128)) by (apply in_seq; lia).
  specialize (Hchk i Hin).
  rewrite Z.eqb_eq in Hchk.
  rewrite Hchk.
  apply pow_mod_nat_correct; lia.
Qed.

Definition check_zetas_mont_table : bool :=
  forallb (fun i =>
    let zm := nth i zetas_mont 0 in
    let zs := nth i zetas_std 0 in
    Z.leb (-1664) zm && Z.leb zm 1664 && Z.eqb ((zm - zs * 65536) mod 3329) 0) (seq 0 128).

Lemma check_zetas_mont_table_true : check_zetas_mont_table = true.
Proof. vm_compute; reflexivity. Qed.

Theorem zetas_mont_spec :
  length zetas_mont = 128%nat /\
  forall i : nat, (i < 128)%nat ->
    -1664 <= nth i zetas_mont 0 <= 1664 /\
    (nth i zetas_mont 0 - nth i zetas_std 0 * 65536) mod 3329 = 0.
Proof.
  split; [exact zetas_mont_length |].
  intros i Hi.
  pose proof check_zetas_mont_table_true as Hchk.
  unfold check_zetas_mont_table in Hchk.
  rewrite forallb_forall in Hchk.
  assert (Hin : In i (seq 0 128)) by (apply in_seq; lia).
  specialize (Hchk i Hin).
  apply andb_prop in Hchk. destruct Hchk as [H1 Hmod].
  apply andb_prop in H1. destruct H1 as [Hlo Hhi].
  rewrite Z.leb_le in Hlo, Hhi.
  rewrite Z.eqb_eq in Hmod.
  lia.
Qed.

(* Tree twiddle algebraic identities verified by finite reflection over the 128-entry table *)

Definition check_zeta_mirror_prod : bool :=
  forallb (fun s =>
    let base := Nat.pow 2 s in
    forallb (fun b =>
      let i := (base + b)%nat in
      let j := (2 * base - 1 - b)%nat in
      Z.eqb ((nth i zetas_std 0 * nth j zetas_std 0) mod 3329) 3328)
      (seq 0 base))
    (seq 0 7).

Lemma check_zeta_mirror_prod_true : check_zeta_mirror_prod = true.
Proof. vm_compute; reflexivity. Qed.

Lemma zeta_mirror_prod : forall s b : nat,
  (s < 7)%nat -> (b < Nat.pow 2 s)%nat ->
  (nth (Nat.pow 2 s + b) zetas_std 0 * nth (2 * Nat.pow 2 s - 1 - b) zetas_std 0) mod 3329 = 3328.
Proof.
  intros s b Hs Hb.
  pose proof check_zeta_mirror_prod_true as Hchk.
  unfold check_zeta_mirror_prod in Hchk.
  rewrite forallb_forall in Hchk.
  specialize (Hchk s ltac:(apply in_seq; lia)).
  rewrite forallb_forall in Hchk.
  specialize (Hchk b ltac:(apply in_seq; lia)).
  rewrite Z.eqb_eq in Hchk. exact Hchk.
Qed.

Definition check_zeta_tree_squares : bool :=
  Z.eqb ((nth 1 zetas_std 0 * nth 1 zetas_std 0) mod 3329) 3328 &&
  forallb (fun i =>
    let w := nth i zetas_std 0 in
    let wl := nth (2 * i) zetas_std 0 in
    let wr := nth (2 * i + 1) zetas_std 0 in
    Z.eqb ((wl * wl) mod 3329) (w mod 3329) &&
    Z.eqb ((wr * wr) mod 3329) ((- w) mod 3329))
    (seq 1 63).

Lemma check_zeta_tree_squares_true : check_zeta_tree_squares = true.
Proof. vm_compute; reflexivity. Qed.

Lemma zeta_root_sq :
  (nth 1 zetas_std 0 * nth 1 zetas_std 0) mod 3329 = (-1) mod 3329.
Proof. vm_compute; reflexivity. Qed.

Lemma zeta_children_sq : forall i : nat,
  (1 <= i < 64)%nat ->
  (nth (2 * i) zetas_std 0 * nth (2 * i) zetas_std 0) mod 3329 = nth i zetas_std 0 mod 3329 /\
  (nth (2 * i + 1) zetas_std 0 * nth (2 * i + 1) zetas_std 0) mod 3329 = (- nth i zetas_std 0) mod 3329.
Proof.
  intros i Hi.
  pose proof check_zeta_tree_squares_true as Hchk.
  unfold check_zeta_tree_squares in Hchk.
  apply andb_prop in Hchk. destruct Hchk as [_ Hfor].
  rewrite forallb_forall in Hfor.
  specialize (Hfor i ltac:(apply in_seq; lia)).
  apply andb_prop in Hfor. destruct Hfor as [Hl Hr].
  rewrite Z.eqb_eq in Hl, Hr.
  split; assumption.
Qed.

(* ========================================================================= *)
(* 2. Polynomial Operations, NTT, InvNTT, MultiplyNTTs, and Schoolbook Mul   *)
(* ========================================================================= *)

Definition poly_mod_q (p : list Z) : list Z :=
  map (fun x => x mod 3329) p.

Definition poly_add (a b : list Z) : list Z :=
  map (fun xy => (fst xy + snd xy) mod 3329) (combine a b).

Definition poly_sub (a b : list Z) : list Z :=
  map (fun xy => (fst xy - snd xy) mod 3329) (combine a b).

Definition poly_scale (s : Z) (p : list Z) : list Z :=
  map (fun x => (s * x) mod 3329) p.

Definition split_plus (L : nat) (w : Z) (p : list Z) : list Z :=
  map (fun xy => (fst xy + w * snd xy) mod 3329) (combine (firstn L p) (skipn L p)).

Definition split_minus (L : nat) (w : Z) (p : list Z) : list Z :=
  map (fun xy => (fst xy - w * snd xy) mod 3329) (combine (firstn L p) (skipn L p)).

Definition merge_gs (w_inv : Z) (p0 p1 : list Z) : list Z :=
  map (fun xy => (fst xy + snd xy) mod 3329) (combine p0 p1) ++
  map (fun xy => (w_inv * (snd xy - fst xy)) mod 3329) (combine p0 p1).

Fixpoint ntt_rec (depth : nat) (idx : nat) (p : list Z) : list Z :=
  match depth with
  | O => poly_mod_q p
  | S d =>
    let L := Nat.pow 2 (S d) in
    let w := nth idx zetas_std 0 in
    ntt_rec d (2 * idx) (split_plus L w p) ++
    ntt_rec d (2 * idx + 1) (split_minus L w p)
  end.

Definition ntt (p : list Z) : list Z :=
  ntt_rec 7%nat 1%nat p.

Fixpoint invntt_rec (depth : nat) (idx : nat) (p : list Z) : list Z :=
  match depth with
  | O => poly_mod_q p
  | S d =>
    let L := Nat.pow 2 (S d) in
    let w := nth idx zetas_std 0 in
    let q0 := invntt_rec d (2 * idx + 1) (firstn L p) in
    let q1 := invntt_rec d (2 * idx) (skipn L p) in
    merge_gs w q0 q1
  end.

Definition invntt (p : list Z) : list Z :=
  poly_scale f_invntt_std (invntt_rec 7%nat 1%nat p).

Fixpoint multiply_ntts_loop (zs : list Z) (a b : list Z) : list Z :=
  match zs, a, b with
  | z :: zs', a0 :: a1 :: a2 :: a3 :: atl, b0 :: b1 :: b2 :: b3 :: btl =>
    (a0 * b0 + a1 * b1 * z) mod 3329 ::
    (a0 * b1 + a1 * b0) mod 3329 ::
    (a2 * b2 - a3 * b3 * z) mod 3329 ::
    (a2 * b3 + a3 * b2) mod 3329 ::
    multiply_ntts_loop zs' atl btl
  | _, _, _ => []
  end.

Definition multiply_ntts (a b : list Z) : list Z :=
  multiply_ntts_loop (skipn 64 zetas_std) a b.

Definition sum_Z (xs : list Z) : Z :=
  fold_right Z.add 0 xs.

Definition coeff_term (m : nat) (c : Z) (a b : list Z) (k i : nat) : Z :=
  if Nat.leb i k then nth i a 0 * nth (k - i) b 0
  else c * (nth i a 0 * nth (k + m - i) b 0).

Definition poly_mul_mod_coeff (m : nat) (c : Z) (a b : list Z) (k : nat) : Z :=
  (sum_Z (map (coeff_term m c a b k) (seq 0 m))) mod 3329.

Definition poly_mul_mod (m : nat) (c : Z) (a b : list Z) : list Z :=
  map (poly_mul_mod_coeff m c a b) (seq 0 m).

Definition poly_mul_schoolbook (a b : list Z) : list Z :=
  poly_mul_mod 256%nat (-1) a b.

(* ========================================================================= *)
(* 3. Basic List & Modular Arithmetic Helpers                                *)
(* ========================================================================= *)

Lemma mod_q_eq : forall a b : Z,
  (a - b) mod 3329 = 0 -> a mod 3329 = b mod 3329.
Proof.
  intros a b H.
  replace a with ((a - b) + b) by ring.
  rewrite <- Zplus_mod_idemp_l, H, Z.add_0_l.
  reflexivity.
Qed.

Lemma mod_q_iff : forall a b : Z,
  a mod 3329 = b mod 3329 <-> (a - b) mod 3329 = 0.
Proof.
  intros a b; split.
  - intros H. rewrite <- Zminus_mod_idemp_l, <- Zminus_mod_idemp_r, H.
    rewrite Z.sub_diag. reflexivity.
  - apply mod_q_eq.
Qed.

Lemma list_eq_ext : forall (a b : list Z),
  length a = length b ->
  (forall i, (i < length a)%nat -> nth i a 0 = nth i b 0) ->
  a = b.
Proof.
  induction a as [| x xs IH]; intros [| y ys] Hlen Hnth; simpl in *; try lia; [reflexivity |].
  f_equal.
  - apply (Hnth 0%nat); lia.
  - apply IH; [lia |].
    intros i Hi. apply (Hnth (S i)); lia.
Qed.

Lemma length_poly_mod_q : forall p, length (poly_mod_q p) = length p.
Proof. intros p; unfold poly_mod_q; apply length_map. Qed.

Lemma length_poly_add : forall a b, length (poly_add a b) = Nat.min (length a) (length b).
Proof. intros a b; unfold poly_add; rewrite length_map, length_combine; reflexivity. Qed.

Lemma length_poly_sub : forall a b, length (poly_sub a b) = Nat.min (length a) (length b).
Proof. intros a b; unfold poly_sub; rewrite length_map, length_combine; reflexivity. Qed.

Lemma length_poly_scale : forall s p, length (poly_scale s p) = length p.
Proof. intros s p; unfold poly_scale; apply length_map. Qed.

Lemma length_split_plus : forall L w p,
  length p = (2 * L)%nat -> length (split_plus L w p) = L.
Proof.
  intros L w p Hp.
  unfold split_plus.
  rewrite length_map, length_combine, length_firstn, length_skipn. lia.
Qed.

Lemma length_split_minus : forall L w p,
  length p = (2 * L)%nat -> length (split_minus L w p) = L.
Proof.
  intros L w p Hp.
  unfold split_minus.
  rewrite length_map, length_combine, length_firstn, length_skipn. lia.
Qed.

Lemma length_merge_gs : forall w p0 p1,
  length p0 = length p1 -> length (merge_gs w p0 p1) = (2 * length p0)%nat.
Proof.
  intros w p0 p1 Heq.
  unfold merge_gs.
  rewrite length_app, !length_map, !length_combine. lia.
Qed.

Lemma length_ntt_rec : forall d idx p,
  length p = Nat.pow 2 (S d) ->
  length (ntt_rec d idx p) = Nat.pow 2 (S d).
Proof.
  induction d as [| d' IH]; intros idx p Hp.
  - simpl. rewrite length_poly_mod_q. exact Hp.
  - cbn [ntt_rec].
    assert (Hpow : Nat.pow 2 (S (S d')) = (2 * Nat.pow 2 (S d'))%nat) by (simpl; lia).
    rewrite length_app, !IH; [lia | |].
    + apply length_split_minus. lia.
    + apply length_split_plus. lia.
Qed.

Lemma length_invntt_rec : forall d idx p,
  length p = Nat.pow 2 (S d) ->
  length (invntt_rec d idx p) = Nat.pow 2 (S d).
Proof.
  induction d as [| d' IH]; intros idx p Hp.
  - simpl. rewrite length_poly_mod_q. exact Hp.
  - cbn [invntt_rec].
    assert (Hpow : Nat.pow 2 (S (S d')) = (2 * Nat.pow 2 (S d'))%nat) by (simpl; lia).
    rewrite length_merge_gs.
    + rewrite IH; [lia | rewrite length_firstn; lia].
    + rewrite !IH; [reflexivity | rewrite length_skipn; lia | rewrite length_firstn; lia].
Qed.

Lemma nth_combine_lt : forall (A B : Type) (a : list A) (b : list B) (da : A) (db : B) i,
  (i < length a)%nat -> (i < length b)%nat ->
  nth i (combine a b) (da, db) = (nth i a da, nth i b db).
Proof.
  induction a as [| x xs IH]; intros [| y ys] da db i Ha Hb; simpl in *; try lia.
  destruct i as [| i']; [reflexivity | apply IH; lia].
Qed.

Lemma nth_map_lt : forall (A B : Type) (f : A -> B) (xs : list A) (da : A) (db : B) i,
  (i < length xs)%nat ->
  nth i (map f xs) db = f (nth i xs da).
Proof.
  intros A B f xs da db i Hi.
  rewrite (nth_indep _ db (f da)) by (rewrite length_map; exact Hi).
  apply map_nth.
Qed.

Lemma nth_poly_mod_q : forall p i,
  (i < length p)%nat -> nth i (poly_mod_q p) 0 = (nth i p 0) mod 3329.
Proof.
  intros p i Hi. unfold poly_mod_q.
  rewrite (nth_map_lt _ _ _ _ 0 0 i Hi). reflexivity.
Qed.

Lemma nth_poly_add : forall a b i,
  (i < length a)%nat -> (i < length b)%nat ->
  nth i (poly_add a b) 0 = (nth i a 0 + nth i b 0) mod 3329.
Proof.
  intros a b i Ha Hb. unfold poly_add.
  rewrite (nth_map_lt _ _ _ _ (0, 0) 0 i) by (rewrite length_combine; lia).
  rewrite nth_combine_lt by lia. reflexivity.
Qed.

Lemma nth_poly_scale : forall s p i,
  (i < length p)%nat -> nth i (poly_scale s p) 0 = (s * nth i p 0) mod 3329.
Proof.
  intros s p i Hi. unfold poly_scale.
  rewrite (nth_map_lt _ _ _ _ 0 0 i Hi). reflexivity.
Qed.

Lemma nth_split_plus : forall L w p i,
  length p = (2 * L)%nat -> (i < L)%nat ->
  nth i (split_plus L w p) 0 = (nth i p 0 + w * nth (L + i) p 0) mod 3329.
Proof.
  intros L w p i Hp Hi. unfold split_plus.
  rewrite (nth_map_lt _ _ _ _ (0, 0) 0 i) by (rewrite length_combine, length_firstn, length_skipn; lia).
  rewrite nth_combine_lt by (rewrite ?length_firstn, ?length_skipn; lia).
  simpl. rewrite nth_firstn, (proj2 (Nat.ltb_lt i L) Hi), nth_skipn. reflexivity.
Qed.

Lemma nth_split_minus : forall L w p i,
  length p = (2 * L)%nat -> (i < L)%nat ->
  nth i (split_minus L w p) 0 = (nth i p 0 - w * nth (L + i) p 0) mod 3329.
Proof.
  intros L w p i Hp Hi. unfold split_minus.
  rewrite (nth_map_lt _ _ _ _ (0, 0) 0 i) by (rewrite length_combine, length_firstn, length_skipn; lia).
  rewrite nth_combine_lt by (rewrite ?length_firstn, ?length_skipn; lia).
  simpl. rewrite nth_firstn, (proj2 (Nat.ltb_lt i L) Hi), nth_skipn. reflexivity.
Qed.

Lemma nth_merge_gs_lo : forall w p0 p1 i,
  length p0 = length p1 -> (i < length p0)%nat ->
  nth i (merge_gs w p0 p1) 0 = (nth i p0 0 + nth i p1 0) mod 3329.
Proof.
  intros w p0 p1 i Heq Hi. unfold merge_gs.
  rewrite app_nth1 by (rewrite length_map, length_combine; lia).
  rewrite (nth_map_lt _ _ _ _ (0, 0) 0 i) by (rewrite length_combine; lia).
  rewrite nth_combine_lt by lia. reflexivity.
Qed.

Lemma firstn_app_exact : forall (A : Type) (n : nat) (l1 l2 : list A),
  length l1 = n -> firstn n (l1 ++ l2) = l1.
Proof.
  intros A n l1 l2 H. rewrite firstn_app, H, Nat.sub_diag, firstn_O, app_nil_r, <- H, firstn_all. reflexivity.
Qed.

Lemma skipn_app_exact : forall (A : Type) (n : nat) (l1 l2 : list A),
  length l1 = n -> skipn n (l1 ++ l2) = l2.
Proof.
  intros A n l1 l2 H. rewrite skipn_app, H, Nat.sub_diag, skipn_O, <- H, skipn_all. reflexivity.
Qed.

Lemma nth_merge_gs_hi : forall w p0 p1 i,
  length p0 = length p1 -> (i < length p0)%nat ->
  nth (length p0 + i) (merge_gs w p0 p1) 0 = (w * (nth i p1 0 - nth i p0 0)) mod 3329.
Proof.
  intros w p0 p1 i Heq Hi. unfold merge_gs.
  rewrite app_nth2 by (rewrite length_map, length_combine; lia).
  replace (length p0 + i - length (map (fun xy : Z * Z => ((fst xy + snd xy) mod 3329)%Z) (combine p0 p1)))%nat
    with i by (rewrite length_map, length_combine; lia).
  rewrite (nth_map_lt _ _ _ _ (0, 0) 0 i) by (rewrite length_combine; lia).
  rewrite nth_combine_lt by lia. reflexivity.
Qed.

Lemma poly_mod_q_idemp : forall p, poly_mod_q (poly_mod_q p) = poly_mod_q p.
Proof.
  intros p. apply list_eq_ext; [rewrite !length_poly_mod_q; reflexivity |].
  intros i Hi. rewrite !length_poly_mod_q in Hi.
  rewrite !nth_poly_mod_q by (rewrite ?length_poly_mod_q; lia).
  apply Z.mod_mod; lia.
Qed.

Lemma poly_add_app : forall a1 a2 b1 b2,
  length a1 = length b1 ->
  poly_add (a1 ++ a2) (b1 ++ b2) = poly_add a1 b1 ++ poly_add a2 b2.
Proof.
  intros a1 a2 b1 b2 Hlen.
  unfold poly_add. rewrite <- map_app. f_equal.
  revert b1 Hlen. induction a1 as [| x xs IH]; intros [| y ys] Hlen; simpl in *; try lia.
  - reflexivity.
  - f_equal. apply IH. lia.
Qed.

Lemma poly_scale_app : forall s a b,
  poly_scale s (a ++ b) = poly_scale s a ++ poly_scale s b.
Proof. intros s a b; unfold poly_scale; apply map_app. Qed.

Lemma poly_scale_scale : forall s1 s2 p,
  poly_scale s1 (poly_scale s2 p) = poly_scale ((s1 * s2) mod 3329) p.
Proof.
  intros s1 s2 p. apply list_eq_ext; [rewrite !length_poly_scale; reflexivity |].
  intros i Hi. rewrite !length_poly_scale in Hi.
  rewrite !nth_poly_scale by (rewrite ?length_poly_scale; lia).
  rewrite Zmult_mod_idemp_r, Zmult_mod_idemp_l, Z.mul_assoc. reflexivity.
Qed.

Lemma poly_scale_1 : forall p, poly_scale 1 p = poly_mod_q p.
Proof.
  intros p. apply list_eq_ext; [rewrite length_poly_scale, length_poly_mod_q; reflexivity |].
  intros i Hi. rewrite !length_poly_scale in Hi.
  rewrite nth_poly_scale, nth_poly_mod_q by lia.
  rewrite Z.mul_1_l. reflexivity.
Qed.

Lemma poly_scale_poly_mod_q : forall s p, poly_scale s (poly_mod_q p) = poly_scale s p.
Proof.
  intros s p. apply list_eq_ext; [rewrite !length_poly_scale, length_poly_mod_q; reflexivity |].
  intros i Hi. rewrite length_poly_scale, length_poly_mod_q in Hi.
  rewrite !nth_poly_scale, nth_poly_mod_q by (rewrite ?length_poly_mod_q; lia).
  apply Zmult_mod_idemp_r.
Qed.

(* ========================================================================= *)
(* 4. Linearity and Bijectivity of FIPS 203 NTT / InvNTT                     *)
(* ========================================================================= *)

Lemma ntt_rec_add_linear : forall d idx a b,
  length a = Nat.pow 2 (S d) ->
  length b = Nat.pow 2 (S d) ->
  ntt_rec d idx (poly_add a b) = poly_add (ntt_rec d idx a) (ntt_rec d idx b).
Proof.
  induction d as [| d' IH]; intros idx a b Ha Hb.
  - simpl. apply list_eq_ext.
    + rewrite length_poly_mod_q, !length_poly_add, !length_poly_mod_q. lia.
    + intros i Hi. rewrite length_poly_mod_q, length_poly_add in Hi.
      rewrite nth_poly_mod_q, nth_poly_add by (rewrite ?length_poly_add; lia).
      rewrite nth_poly_add, !nth_poly_mod_q by (rewrite ?length_poly_mod_q; lia).
      rewrite Z.mod_mod by lia.
      rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r. reflexivity.
  - cbn [ntt_rec].
    assert (Hpow : Nat.pow 2 (S (S d')) = (2 * Nat.pow 2 (S d'))%nat) by (simpl; lia).
    set (L := Nat.pow 2 (S d')).
    set (w := nth idx zetas_std 0).
    assert (Hsp : split_plus L w (poly_add a b) = poly_add (split_plus L w a) (split_plus L w b)).
    { apply list_eq_ext.
      - rewrite length_split_plus, length_poly_add, !length_split_plus by (rewrite ?length_poly_add; lia). lia.
      - intros i Hi. rewrite length_split_plus in Hi by (rewrite length_poly_add; lia).
        rewrite nth_split_plus by (rewrite ?length_poly_add; lia).
        rewrite !nth_poly_add by (rewrite ?length_split_plus; lia).
        rewrite !nth_split_plus by lia.
        rewrite <- Zplus_mod_idemp_r, Zmult_mod_idemp_r, Zplus_mod_idemp_r, Zplus_mod_idemp_l.
        rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r.
        apply mod_q_iff.
        replace (nth i a 0 + nth i b 0 + w * (nth (L + i) a 0 + nth (L + i) b 0) -
                 (nth i a 0 + w * nth (L + i) a 0 + (nth i b 0 + w * nth (L + i) b 0))) with 0 by ring.
        reflexivity. }
    assert (Hsm : split_minus L w (poly_add a b) = poly_add (split_minus L w a) (split_minus L w b)).
    { apply list_eq_ext.
      - rewrite length_split_minus, length_poly_add, !length_split_minus by (rewrite ?length_poly_add; lia). lia.
      - intros i Hi. rewrite length_split_minus in Hi by (rewrite length_poly_add; lia).
        rewrite nth_split_minus by (rewrite ?length_poly_add; lia).
        rewrite !nth_poly_add by (rewrite ?length_split_minus; lia).
        rewrite !nth_split_minus by lia.
        rewrite <- Zminus_mod_idemp_r, Zmult_mod_idemp_r, Zminus_mod_idemp_r, Zminus_mod_idemp_l.
        rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r.
        apply mod_q_iff.
        replace (nth i a 0 + nth i b 0 - w * (nth (L + i) a 0 + nth (L + i) b 0) -
                 (nth i a 0 - w * nth (L + i) a 0 + (nth i b 0 - w * nth (L + i) b 0))) with 0 by ring.
        reflexivity. }
    rewrite Hsp, Hsm.
    rewrite !IH by (first [apply length_split_plus | apply length_split_minus]; lia).
    rewrite poly_add_app; [reflexivity |].
    rewrite !length_ntt_rec by (apply length_split_plus; lia). reflexivity.
Qed.

Theorem ntt_add_linear : forall a b : list Z,
  length a = 256%nat ->
  length b = 256%nat ->
  ntt (poly_add a b) = poly_add (ntt a) (ntt b).
Proof.
  intros a b Ha Hb. unfold ntt.
  apply ntt_rec_add_linear; exact Ha || exact Hb.
Qed.

Lemma merge_gs_scale : forall w s p0 p1,
  length p0 = length p1 ->
  merge_gs w (poly_scale s p0) (poly_scale s p1) = poly_scale s (merge_gs w p0 p1).
Proof.
  intros w s p0 p1 Hlen.
  apply list_eq_ext.
  - rewrite length_poly_scale, !length_merge_gs, !length_poly_scale by (rewrite ?length_poly_scale; lia).
    reflexivity.
  - intros i Hi. rewrite length_merge_gs, length_poly_scale in Hi by (rewrite !length_poly_scale; lia).
    rewrite nth_poly_scale by (rewrite length_merge_gs; lia).
    destruct (Nat.ltb i (length p0)) eqn:Hlt.
    + apply Nat.ltb_lt in Hlt.
      rewrite !nth_merge_gs_lo by (rewrite ?length_poly_scale; lia).
      rewrite !nth_poly_scale by lia.
      rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r, Zmult_mod_idemp_r.
      apply mod_q_iff.
      replace (s * nth i p0 0 + s * nth i p1 0 - s * (nth i p0 0 + nth i p1 0)) with 0 by ring.
      reflexivity.
    + apply Nat.ltb_ge in Hlt.
      replace i with (length p0 + (i - length p0))%nat by lia.
      rewrite <- (length_poly_scale s p0) at 1.
      rewrite nth_merge_gs_hi by (rewrite !length_poly_scale; lia).
      rewrite nth_merge_gs_hi by lia.
      rewrite !nth_poly_scale by lia.
      rewrite <- (Zmult_mod_idemp_r _ w 3329), Zminus_mod_idemp_l, Zminus_mod_idemp_r, !Zmult_mod_idemp_r.
      apply mod_q_iff.
      replace (w * (s * nth (i - length p0) p1 0 - s * nth (i - length p0) p0 0) -
               s * (w * (nth (i - length p0) p1 0 - nth (i - length p0) p0 0))) with 0 by ring.
      reflexivity.
Qed.

Lemma split_plus_scale : forall L w s p,
  length p = (2 * L)%nat ->
  split_plus L w (poly_scale s p) = poly_scale s (split_plus L w p).
Proof.
  intros L w s p Hp.
  apply list_eq_ext; [rewrite length_poly_scale, !length_split_plus by (rewrite ?length_poly_scale; lia); reflexivity |].
  intros i Hi. rewrite length_split_plus in Hi by (rewrite length_poly_scale; lia).
  rewrite nth_poly_scale by (rewrite length_split_plus; lia).
  rewrite !nth_split_plus by (rewrite ?length_poly_scale; lia).
  rewrite !nth_poly_scale by lia.
  rewrite <- Zplus_mod_idemp_r, Zmult_mod_idemp_r, Zplus_mod_idemp_r, Zplus_mod_idemp_l, Zmult_mod_idemp_r.
  apply mod_q_iff.
  replace (s * nth i p 0 + w * (s * nth (L + i) p 0) - s * (nth i p 0 + w * nth (L + i) p 0)) with 0 by ring.
  reflexivity.
Qed.

Lemma split_minus_scale : forall L w s p,
  length p = (2 * L)%nat ->
  split_minus L w (poly_scale s p) = poly_scale s (split_minus L w p).
Proof.
  intros L w s p Hp.
  apply list_eq_ext; [rewrite length_poly_scale, !length_split_minus by (rewrite ?length_poly_scale; lia); reflexivity |].
  intros i Hi. rewrite length_split_minus in Hi by (rewrite length_poly_scale; lia).
  rewrite nth_poly_scale by (rewrite length_split_minus; lia).
  rewrite !nth_split_minus by (rewrite ?length_poly_scale; lia).
  rewrite !nth_poly_scale by lia.
  rewrite <- Zminus_mod_idemp_r, Zmult_mod_idemp_r, Zminus_mod_idemp_r, Zminus_mod_idemp_l, Zmult_mod_idemp_r.
  apply mod_q_iff.
  replace (s * nth i p 0 - w * (s * nth (L + i) p 0) - s * (nth i p 0 - w * nth (L + i) p 0)) with 0 by ring.
  reflexivity.
Qed.

Lemma ntt_rec_scale : forall d idx s p,
  length p = Nat.pow 2 (S d) ->
  ntt_rec d idx (poly_scale s p) = poly_scale s (ntt_rec d idx p).
Proof.
  induction d as [| d' IH]; intros idx s p Hp.
  - simpl. apply list_eq_ext; [rewrite length_poly_mod_q, !length_poly_scale, length_poly_mod_q; reflexivity |].
    intros i Hi. rewrite length_poly_mod_q, length_poly_scale in Hi.
    rewrite nth_poly_mod_q, !nth_poly_scale, nth_poly_mod_q by (rewrite ?length_poly_scale, ?length_poly_mod_q; lia).
    rewrite Z.mod_mod, Zmult_mod_idemp_r by lia. reflexivity.
  - cbn [ntt_rec].
    assert (Hpow : Nat.pow 2 (S (S d')) = (2 * Nat.pow 2 (S d'))%nat) by (simpl; lia).
    rewrite split_plus_scale, split_minus_scale by lia.
    rewrite !IH by (first [apply length_split_plus | apply length_split_minus]; lia).
    rewrite poly_scale_app. reflexivity.
Qed.

Lemma merge_gs_split_id : forall L w w_inv p,
  length p = (2 * L)%nat ->
  (w * w_inv) mod 3329 = 3328 ->
  merge_gs w_inv (split_plus L w p) (split_minus L w p) = poly_scale 2 p.
Proof.
  intros L w w_inv p Hp Hww.
  apply list_eq_ext.
  - rewrite length_merge_gs, length_split_plus, length_poly_scale
      by (rewrite ?length_split_plus, ?length_split_minus; lia). lia.
  - intros i Hi.
    rewrite length_merge_gs, length_split_plus in Hi
      by (rewrite ?length_split_plus, ?length_split_minus; lia).
    rewrite nth_poly_scale by lia.
    destruct (Nat.ltb i L) eqn:Hlt.
    + apply Nat.ltb_lt in Hlt.
      rewrite nth_merge_gs_lo by (rewrite ?length_split_plus, ?length_split_minus; lia).
      rewrite nth_split_plus, nth_split_minus by lia.
      rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r.
      apply mod_q_iff.
      replace (nth i p 0 + w * nth (L + i) p 0 + (nth i p 0 - w * nth (L + i) p 0) - 2 * nth i p 0)
        with 0 by ring.
      reflexivity.
    + apply Nat.ltb_ge in Hlt.
      replace i with (L + (i - L))%nat by lia.
      rewrite <- (length_split_plus L w p Hp) at 1.
      rewrite nth_merge_gs_hi by (rewrite ?length_split_plus, ?length_split_minus; lia).
      rewrite nth_split_plus, nth_split_minus by lia.
      rewrite <- (Zmult_mod_idemp_r _ w_inv 3329), Zminus_mod_idemp_l, Zminus_mod_idemp_r, Zmult_mod_idemp_r.
      replace (w_inv * (nth (i - L) p 0 - w * nth (L + (i - L)) p 0 - (nth (i - L) p 0 + w * nth (L + (i - L)) p 0)))
        with ((-2) * (w * w_inv) * nth (L + (i - L)) p 0) by ring.
      rewrite <- Zmult_mod_idemp_l.
      rewrite <- (Zmult_mod_idemp_r (w * w_inv) (-2) 3329), Hww, Zmult_mod_idemp_l.
      apply mod_q_iff.
      replace ((-2) * 3328 * nth (L + (i - L)) p 0 - 2 * nth (L + (i - L)) p 0)
        with ((-2 * nth (L + (i - L)) p 0) * 3329) by ring.
      apply Z_mod_mult.
Qed.

Lemma split_merge_gs_id : forall L w w_inv p0 p1,
  length p0 = L -> length p1 = L ->
  (w * w_inv) mod 3329 = 3328 ->
  split_plus L w (merge_gs w_inv p0 p1) = poly_scale 2 p0 /\
  split_minus L w (merge_gs w_inv p0 p1) = poly_scale 2 p1.
Proof.
  intros L w w_inv p0 p1 Hp0 Hp1 Hww.
  assert (Hmlen : length (merge_gs w_inv p0 p1) = (2 * L)%nat).
  { rewrite length_merge_gs; lia. }
  split; apply list_eq_ext.
  - rewrite length_split_plus, length_poly_scale; lia.
  - intros i Hi. rewrite length_split_plus in Hi by exact Hmlen.
    rewrite nth_split_plus by lia.
    rewrite nth_poly_scale by lia.
    rewrite nth_merge_gs_lo by lia.
    rewrite <- Hp0 at 1.
    rewrite nth_merge_gs_hi by lia.
    rewrite <- Zplus_mod_idemp_r, Zmult_mod_idemp_r, Zplus_mod_idemp_r, Zplus_mod_idemp_l.
    replace (nth i p0 0 + nth i p1 0 + w * (w_inv * (nth i p1 0 - nth i p0 0)))
      with (nth i p0 0 + nth i p1 0 + (w * w_inv) * (nth i p1 0 - nth i p0 0)) by ring.
    rewrite <- Zplus_mod_idemp_r, <- Zmult_mod_idemp_l, Hww, Zplus_mod_idemp_r.
    apply mod_q_iff.
    replace (nth i p0 0 + nth i p1 0 + 3328 * (nth i p1 0 - nth i p0 0) - 2 * nth i p0 0)
      with ((nth i p1 0 - nth i p0 0) * 3329) by ring.
    apply Z_mod_mult.
  - rewrite length_split_minus, length_poly_scale; lia.
  - intros i Hi. rewrite length_split_minus in Hi by exact Hmlen.
    rewrite nth_split_minus by lia.
    rewrite nth_poly_scale by lia.
    rewrite nth_merge_gs_lo by lia.
    rewrite <- Hp0 at 1.
    rewrite nth_merge_gs_hi by lia.
    rewrite <- Zminus_mod_idemp_r, Zmult_mod_idemp_r, Zminus_mod_idemp_r, Zminus_mod_idemp_l.
    replace (nth i p0 0 + nth i p1 0 - w * (w_inv * (nth i p1 0 - nth i p0 0)))
      with (nth i p0 0 + nth i p1 0 - (w * w_inv) * (nth i p1 0 - nth i p0 0)) by ring.
    rewrite <- Zminus_mod_idemp_r, <- Zmult_mod_idemp_l, Hww, Zminus_mod_idemp_r.
    apply mod_q_iff.
    replace (nth i p0 0 + nth i p1 0 - 3328 * (nth i p1 0 - nth i p0 0) - 2 * nth i p1 0)
      with ((nth i p0 0 - nth i p1 0) * 3329) by ring.
    apply Z_mod_mult.
Qed.

Lemma invntt_ntt_rec_id : forall d s b p,
  (d + s = 7)%nat ->
  (b < Nat.pow 2 s)%nat ->
  length p = Nat.pow 2 (S d) ->
  invntt_rec d (2 * Nat.pow 2 s - 1 - b) (ntt_rec d (Nat.pow 2 s + b) p) =
    poly_scale (Z.pow 2 (Z.of_nat d)) p.
Proof.
  induction d as [| d' IH]; intros s b p Hds Hb Hp.
  - simpl. rewrite poly_mod_q_idemp, poly_scale_1. reflexivity.
  - cbn [ntt_rec]. cbn [invntt_rec].
    assert (Hpow : Nat.pow 2 (S (S d')) = (2 * Nat.pow 2 (S d'))%nat) by (simpl; lia).
    set (L := Nat.pow 2 (S d')).
    assert (Hlen_p : length p = (2 * L)%nat) by (unfold L; lia).
    assert (Hl0 : length (ntt_rec d' (2 * (Nat.pow 2 s + b)) (split_plus L (nth (Nat.pow 2 s + b) zetas_std 0) p)) = L).
    { apply length_ntt_rec. apply length_split_plus. exact Hlen_p. }
    rewrite firstn_app_exact by exact Hl0.
    rewrite skipn_app_exact by exact Hl0.
    assert (Hpow_s : Nat.pow 2 (S s) = (2 * Nat.pow 2 s)%nat) by (simpl; lia).
    replace (2 * (Nat.pow 2 s + b) + 1)%nat with (Nat.pow 2 (S s) + (2 * b + 1))%nat by lia.
    replace (2 * (Nat.pow 2 s + b))%nat with (Nat.pow 2 (S s) + 2 * b)%nat by lia.
    replace (2 * (2 * Nat.pow 2 s - 1 - b) + 1)%nat with (2 * Nat.pow 2 (S s) - 1 - (2 * b))%nat by lia.
    replace (2 * (2 * Nat.pow 2 s - 1 - b))%nat with (2 * Nat.pow 2 (S s) - 1 - (2 * b + 1))%nat by lia.
    rewrite (IH (S s) (2 * b)%nat _ ltac:(lia) ltac:(lia) ltac:(apply length_split_plus; exact Hlen_p)).
    rewrite (IH (S s) (2 * b + 1)%nat _ ltac:(lia) ltac:(lia) ltac:(apply length_split_minus; exact Hlen_p)).
    rewrite merge_gs_scale by (rewrite length_split_plus, length_split_minus by exact Hlen_p; reflexivity).
    rewrite merge_gs_split_id by (exact Hlen_p || (apply zeta_mirror_prod; lia)).
    rewrite poly_scale_scale.
    replace ((2 ^ Z.of_nat d' * 2) mod 3329) with (2 ^ Z.of_nat (S d')).
    + reflexivity.
    + rewrite Nat2Z.inj_succ, Z.pow_succ_r, Z.mul_comm by lia.
      symmetry. apply Z.mod_small.
      assert (Hd' : (d' <= 6)%nat) by lia.
      assert (Hle : 2 ^ Z.of_nat d' <= 2 ^ 6) by (apply Z.pow_le_mono_r; lia).
      assert (Hpos : 0 < 2 ^ Z.of_nat d') by (apply Z.pow_pos_nonneg; lia).
      change (2 ^ 6) with 64 in Hle. lia.
Qed.

Lemma ntt_invntt_rec_id : forall d s b p,
  (d + s = 7)%nat ->
  (b < Nat.pow 2 s)%nat ->
  length p = Nat.pow 2 (S d) ->
  ntt_rec d (Nat.pow 2 s + b) (invntt_rec d (2 * Nat.pow 2 s - 1 - b) p) =
    poly_scale (Z.pow 2 (Z.of_nat d)) p.
Proof.
  induction d as [| d' IH]; intros s b p Hds Hb Hp.
  - simpl. rewrite poly_mod_q_idemp, poly_scale_1. reflexivity.
  - cbn [invntt_rec]. cbn [ntt_rec].
    assert (Hpow : Nat.pow 2 (S (S d')) = (2 * Nat.pow 2 (S d'))%nat) by (simpl; lia).
    set (L := Nat.pow 2 (S d')).
    assert (Hlen_p : length p = (2 * L)%nat) by (unfold L; lia).
    assert (Hpow_s : Nat.pow 2 (S s) = (2 * Nat.pow 2 s)%nat) by (simpl; lia).
    assert (Hq0 : length (invntt_rec d' (2 * (2 * Nat.pow 2 s - 1 - b) + 1) (firstn L p)) = L).
    { apply length_invntt_rec. rewrite length_firstn; lia. }
    assert (Hq1 : length (invntt_rec d' (2 * (2 * Nat.pow 2 s - 1 - b)) (skipn L p)) = L).
    { apply length_invntt_rec. rewrite length_skipn; lia. }
    destruct (split_merge_gs_id L (nth (Nat.pow 2 s + b) zetas_std 0)
                (nth (2 * Nat.pow 2 s - 1 - b) zetas_std 0) _ _ Hq0 Hq1
                (zeta_mirror_prod s b ltac:(lia) Hb)) as [Hsp Hsm].
    rewrite Hsp, Hsm.
    rewrite !ntt_rec_scale by assumption.
    replace (2 * (Nat.pow 2 s + b) + 1)%nat with (Nat.pow 2 (S s) + (2 * b + 1))%nat by lia.
    replace (2 * (Nat.pow 2 s + b))%nat with (Nat.pow 2 (S s) + 2 * b)%nat by lia.
    replace (2 * (2 * Nat.pow 2 s - 1 - b) + 1)%nat with (2 * Nat.pow 2 (S s) - 1 - (2 * b))%nat by lia.
    replace (2 * (2 * Nat.pow 2 s - 1 - b))%nat with (2 * Nat.pow 2 (S s) - 1 - (2 * b + 1))%nat by lia.
    rewrite (IH (S s) (2 * b)%nat (firstn L p) ltac:(lia) ltac:(lia) ltac:(rewrite length_firstn; unfold L in *; lia)).
    rewrite (IH (S s) (2 * b + 1)%nat (skipn L p) ltac:(lia) ltac:(lia) ltac:(rewrite length_skipn; unfold L in *; lia)).
    rewrite <- poly_scale_app, <- poly_scale_app, firstn_skipn.
    rewrite poly_scale_scale.
    replace ((2 * 2 ^ Z.of_nat d') mod 3329) with (2 ^ Z.of_nat (S d')).
    + reflexivity.
    + rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      symmetry. apply Z.mod_small.
      assert (Hd' : (d' <= 6)%nat) by lia.
      assert (Hle : 2 ^ Z.of_nat d' <= 2 ^ 6) by (apply Z.pow_le_mono_r; lia).
      assert (Hpos : 0 < 2 ^ Z.of_nat d') by (apply Z.pow_pos_nonneg; lia).
      change (2 ^ 6) with 64 in Hle. lia.
Qed.

Theorem invntt_ntt_id : forall p : list Z,
  length p = 256%nat ->
  invntt (ntt p) = poly_mod_q p.
Proof.
  intros p Hp.
  unfold invntt, ntt.
  pose proof (invntt_ntt_rec_id 7%nat 0%nat 0%nat p ltac:(lia) ltac:(simpl; lia) Hp) as Hrec.
  cbn [Nat.pow Nat.mul Nat.add Nat.sub] in Hrec.
  rewrite Hrec, poly_scale_scale.
  change ((f_invntt_std * 2 ^ Z.of_nat 7) mod 3329) with 1.
  apply poly_scale_1.
Qed.

Theorem ntt_invntt_id : forall p : list Z,
  length p = 256%nat ->
  ntt (invntt p) = poly_mod_q p.
Proof.
  intros p Hp.
  unfold invntt, ntt.
  rewrite ntt_rec_scale by (apply length_invntt_rec; exact Hp).
  pose proof (ntt_invntt_rec_id 7%nat 0%nat 0%nat p ltac:(lia) ltac:(simpl; lia) Hp) as Hrec.
  cbn [Nat.pow Nat.mul Nat.add Nat.sub] in Hrec.
  rewrite Hrec, poly_scale_scale.
  change ((f_invntt_std * 2 ^ Z.of_nat 7) mod 3329) with 1.
  apply poly_scale_1.
Qed.

(* ========================================================================= *)
(* 5. Universal Negacyclic Convolution Homomorphism                          *)
(* ========================================================================= *)

Lemma sum_Z_app : forall xs ys, sum_Z (xs ++ ys) = sum_Z xs + sum_Z ys.
Proof.
  induction xs as [| x xs IH]; intros ys; simpl; [lia | rewrite IH; lia].
Qed.

Lemma sum_Z_map_add : forall (A : Type) (f g : A -> Z) (xs : list A),
  sum_Z (map (fun x => f x + g x) xs) = sum_Z (map f xs) + sum_Z (map g xs).
Proof.
  induction xs as [| x xs IH]; simpl; [lia | rewrite IH; lia].
Qed.

Lemma sum_Z_map_scale : forall (A : Type) (s : Z) (f : A -> Z) (xs : list A),
  sum_Z (map (fun x => s * f x) xs) = s * sum_Z (map f xs).
Proof.
  induction xs as [| x xs IH]; simpl; [ring | rewrite IH; ring].
Qed.

Lemma sum_Z_map_mod_eq : forall (A : Type) (f g : A -> Z) (xs : list A),
  (forall x, In x xs -> f x mod 3329 = g x mod 3329) ->
  sum_Z (map f xs) mod 3329 = sum_Z (map g xs) mod 3329.
Proof.
  induction xs as [| x xs IH]; intros Heq; simpl; [reflexivity |].
  rewrite <- Zplus_mod_idemp_l, <- Zplus_mod_idemp_r.
  rewrite Heq by (left; reflexivity).
  rewrite IH by (intros y Hy; apply Heq; right; exact Hy).
  rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r.
  reflexivity.
Qed.

Lemma seq_shift_map : forall n start,
  seq start n = map (fun j => (start + j)%nat) (seq 0 n).
Proof.
  induction n as [| n' IH]; intros start; simpl; [reflexivity |].
  f_equal; [lia |].
  rewrite IH.
  rewrite (IH 1%nat).
  rewrite map_map.
  apply map_ext; intros j; lia.
Qed.

Lemma poly_mul_mod_c_congr : forall m c1 c2 a b,
  c1 mod 3329 = c2 mod 3329 ->
  poly_mul_mod m c1 a b = poly_mul_mod m c2 a b.
Proof.
  intros m c1 c2 a b Hc.
  unfold poly_mul_mod. apply map_ext.
  intros k. unfold poly_mul_mod_coeff.
  apply sum_Z_map_mod_eq. intros i _.
  unfold coeff_term.
  destruct (Nat.leb i k); [reflexivity |].
  rewrite <- Zmult_mod_idemp_l, Hc, Zmult_mod_idemp_l. reflexivity.
Qed.

Lemma length_poly_mul_mod : forall m c a b,
  length (poly_mul_mod m c a b) = m.
Proof.
  intros m c a b. unfold poly_mul_mod. rewrite length_map, length_seq. reflexivity.
Qed.

Lemma nth_poly_mul_mod : forall m c a b k,
  (k < m)%nat ->
  nth k (poly_mul_mod m c a b) 0 = poly_mul_mod_coeff m c a b k.
Proof.
  intros m c a b k Hk. unfold poly_mul_mod.
  rewrite (nth_indep _ 0 (poly_mul_mod_coeff m c a b 0%nat)) by (rewrite length_map, length_seq; lia).
  rewrite map_nth, seq_nth by lia. reflexivity.
Qed.

Lemma split_plus_mul_hom : forall L w a b,
  length a = (2 * L)%nat ->
  length b = (2 * L)%nat ->
  split_plus L w (poly_mul_mod (2 * L) (w * w) a b) =
    poly_mul_mod L w (split_plus L w a) (split_plus L w b).
Proof.
  intros L w a b Ha Hb.
  apply list_eq_ext.
  - rewrite length_split_plus, length_poly_mul_mod by (rewrite length_poly_mul_mod; lia).
    reflexivity.
  - intros k Hk.
    rewrite length_split_plus in Hk by (rewrite length_poly_mul_mod; lia).
    rewrite nth_split_plus by (rewrite ?length_poly_mul_mod; lia).
    rewrite !nth_poly_mul_mod by lia.
    unfold poly_mul_mod_coeff.
    rewrite <- Zplus_mod_idemp_r, Zmult_mod_idemp_r, Zplus_mod_idemp_r, Zplus_mod_idemp_l.
    rewrite <- sum_Z_map_scale.
    replace (2 * L)%nat with (L + L)%nat by lia.
    rewrite seq_app, !map_app, !sum_Z_app.
    change (0 + L)%nat with L.
    rewrite (seq_shift_map L L), !map_map.
    set (lhs_term := fun j : nat =>
      (coeff_term (L + L) (w * w) a b k j +
       coeff_term (L + L) (w * w) a b k (L + j)) +
      (w * coeff_term (L + L) (w * w) a b (L + k) j +
       w * coeff_term (L + L) (w * w) a b (L + k) (L + j))).
    replace (sum_Z (map (coeff_term (L + L) (w * w) a b k) (seq 0 L)) +
             sum_Z (map (fun x => coeff_term (L + L) (w * w) a b k (L + x)) (seq 0 L)) +
             (sum_Z (map (fun x => w * coeff_term (L + L) (w * w) a b (L + k) x) (seq 0 L)) +
              sum_Z (map (fun x => w * coeff_term (L + L) (w * w) a b (L + k) (L + x)) (seq 0 L))))
      with (sum_Z (map lhs_term (seq 0 L))).
    2:{ subst lhs_term. rewrite !sum_Z_map_add. ring. }
    apply sum_Z_map_mod_eq.
    intros j Hj. apply in_seq in Hj.
    subst lhs_term. unfold coeff_term.
    assert (Hj_le_Lk : Nat.leb j (L + k) = true) by (apply Nat.leb_le; lia).
    assert (HLj_gt_k : Nat.leb (L + j) k = false) by (apply Nat.leb_gt; lia).
    rewrite Hj_le_Lk, HLj_gt_k.
    destruct (Nat.leb j k) eqn:Hjk.
    + apply Nat.leb_le in Hjk.
      assert (HLj_le_Lk : Nat.leb (L + j) (L + k) = true) by (apply Nat.leb_le; lia).
      rewrite HLj_le_Lk.
      rewrite !nth_split_plus by lia.
      rewrite Zmult_mod_idemp_l, Zmult_mod_idemp_r.
      replace (k + (L + L) - (L + j))%nat with (L + (k - j))%nat by lia.
      replace (L + k - j)%nat with (L + (k - j))%nat by lia.
      replace (L + k - (L + j))%nat with (k - j)%nat by lia.
      apply mod_q_iff.
      change 0 with (0 mod 3329). f_equal. ring.
    + apply Nat.leb_gt in Hjk.
      assert (HLj_gt_Lk : Nat.leb (L + j) (L + k) = false) by (apply Nat.leb_gt; lia).
      rewrite HLj_gt_Lk.
      rewrite !nth_split_plus by lia.
      rewrite <- (Zmult_mod_idemp_r _ w 3329).
      rewrite Zmult_mod_idemp_l.
      rewrite (Zmult_mod_idemp_r _ (nth j a 0 + w * nth (L + j) a 0) 3329).
      rewrite Zmult_mod_idemp_r.
      replace (k + (L + L) - j)%nat with (L + (k + L - j))%nat by lia.
      replace (k + (L + L) - (L + j))%nat with (k + L - j)%nat by lia.
      replace (L + k - j)%nat with (k + L - j)%nat by lia.
      replace (L + k + (L + L) - (L + j))%nat with (L + (k + L - j))%nat by lia.
      apply mod_q_iff.
      change 0 with (0 mod 3329). f_equal. ring.
Qed.

Lemma split_minus_eq_split_plus_neg : forall L w p,
  split_minus L w p = split_plus L (- w) p.
Proof.
  intros L w p. unfold split_minus, split_plus.
  apply map_ext. intros [x y]. simpl. f_equal. ring.
Qed.

Lemma split_minus_mul_hom : forall L w a b,
  length a = (2 * L)%nat ->
  length b = (2 * L)%nat ->
  split_minus L w (poly_mul_mod (2 * L) (w * w) a b) =
    poly_mul_mod L (- w) (split_minus L w a) (split_minus L w b).
Proof.
  intros L w a b Ha Hb.
  rewrite !split_minus_eq_split_plus_neg.
  replace (w * w) with ((- w) * (- w)) by ring.
  apply split_plus_mul_hom; assumption.
Qed.

Fixpoint multiply_ntts_tree (depth : nat) (idx : nat) (a b : list Z) : list Z :=
  match depth with
  | O => []
  | S O =>
    let z := nth idx zetas_std 0 in
    match a, b with
    | [a0; a1; a2; a3], [b0; b1; b2; b3] =>
      [ (a0 * b0 + a1 * b1 * z) mod 3329;
        (a0 * b1 + a1 * b0) mod 3329;
        (a2 * b2 - a3 * b3 * z) mod 3329;
        (a2 * b3 + a3 * b2) mod 3329 ]
    | _, _ => []
    end
  | S d =>
    let L := Nat.pow 2 (S d) in
    multiply_ntts_tree d (2 * idx) (firstn L a) (firstn L b) ++
    multiply_ntts_tree d (2 * idx + 1) (skipn L a) (skipn L b)
  end.

Lemma multiply_ntts_tree_SS : forall d idx a b,
  multiply_ntts_tree (S (S d)) idx a b =
  multiply_ntts_tree (S d) (2 * idx) (firstn (Nat.pow 2 (S (S d))) a) (firstn (Nat.pow 2 (S (S d))) b) ++
  multiply_ntts_tree (S d) (2 * idx + 1) (skipn (Nat.pow 2 (S (S d))) a) (skipn (Nat.pow 2 (S (S d))) b).
Proof. intros d idx a b; destruct d; reflexivity. Qed.

Lemma poly_mul_mod_2 : forall c a0 a1 b0 b1,
  poly_mul_mod 2%nat c [a0; a1] [b0; b1] =
  [ (a0 * b0 + a1 * b1 * c) mod 3329;
    (a0 * b1 + a1 * b0) mod 3329 ].
Proof.
  intros c a0 a1 b0 b1.
  unfold poly_mul_mod, poly_mul_mod_coeff, coeff_term, sum_Z. simpl.
  f_equal; [f_equal; ring | f_equal; f_equal; ring].
Qed.

Lemma ntt_rec_mul_hom : forall d idx c a b,
  (1 <= d <= 7)%nat ->
  (Nat.pow 2 (7 - d) <= idx < Nat.pow 2 (8 - d))%nat ->
  (nth idx zetas_std 0 * nth idx zetas_std 0) mod 3329 = c mod 3329 ->
  length a = Nat.pow 2 (S d) ->
  length b = Nat.pow 2 (S d) ->
  ntt_rec d idx (poly_mul_mod (Nat.pow 2 (S d)) c a b) =
    multiply_ntts_tree d idx (ntt_rec d idx a) (ntt_rec d idx b).
Proof.
  induction d as [| d' IH]; intros idx c a b Hd Hidx Hsq Ha Hb; [lia |].
  destruct d' as [| d''].
  - (* d = 1: base case length 4 -> two length-2 BaseCaseMultiplies *)
    cbn [ntt_rec].
    change (Nat.pow 2 2) with 4%nat in *.
    change (Nat.pow 2 1) with 2%nat in *.
    assert (Ha4 : length a = 4%nat) by exact Ha.
    assert (Hb4 : length b = 4%nat) by exact Hb.
    set (w := nth idx zetas_std 0).
    rewrite (poly_mul_mod_c_congr 4%nat c (w * w) a b) by (symmetry; exact Hsq).
    change 4%nat with (2 * 2)%nat.
    rewrite split_plus_mul_hom, split_minus_mul_hom by lia.
    set (ap := split_plus 2 w a).
    set (am := split_minus 2 w a).
    set (bp := split_plus 2 w b).
    set (bm := split_minus 2 w b).
    assert (Hap : length ap = 2%nat) by (apply length_split_plus; lia).
    assert (Ham : length am = 2%nat) by (apply length_split_minus; lia).
    assert (Hbp : length bp = 2%nat) by (apply length_split_plus; lia).
    assert (Hbm : length bm = 2%nat) by (apply length_split_minus; lia).
    destruct ap as [| a0 [| a1 [| ? ?]]]; simpl in Hap; try lia.
    destruct am as [| a2 [| a3 [| ? ?]]]; simpl in Ham; try lia.
    destruct bp as [| b0 [| b1 [| ? ?]]]; simpl in Hbp; try lia.
    destruct bm as [| b2 [| b3 [| ? ?]]]; simpl in Hbm; try lia.
    rewrite !poly_mul_mod_2.
    unfold poly_mod_q. simpl.
    f_equal; [| f_equal; [| f_equal; [| f_equal]]]; rewrite Z.mod_mod by lia.
    + rewrite (Zplus_mod ((a0 mod 3329) * (b0 mod 3329))),
              (Zmult_mod (a0 mod 3329) (b0 mod 3329)),
              (Zmult_mod ((a1 mod 3329) * (b1 mod 3329)) w),
              (Zmult_mod (a1 mod 3329) (b1 mod 3329)),
              !Z.mod_mod by lia.
      rewrite <- (Zmult_mod a1 b1), <- (Zmult_mod (a1 * b1) w),
              <- (Zmult_mod a0 b0), <- Zplus_mod. reflexivity.
    + rewrite (Zplus_mod ((a0 mod 3329) * (b1 mod 3329))),
              (Zmult_mod (a0 mod 3329) (b1 mod 3329)),
              (Zmult_mod (a1 mod 3329) (b0 mod 3329)),
              !Z.mod_mod by lia.
      rewrite <- (Zmult_mod a1 b0), <- (Zmult_mod a0 b1), <- Zplus_mod. reflexivity.
    + rewrite (Zminus_mod ((a2 mod 3329) * (b2 mod 3329))),
              (Zmult_mod (a2 mod 3329) (b2 mod 3329)),
              (Zmult_mod ((a3 mod 3329) * (b3 mod 3329)) w),
              (Zmult_mod (a3 mod 3329) (b3 mod 3329)),
              !Z.mod_mod by lia.
      rewrite <- (Zmult_mod a3 b3), <- (Zmult_mod (a3 * b3) w),
              <- (Zmult_mod a2 b2), <- Zminus_mod.
      f_equal; ring.
    + rewrite (Zplus_mod ((a2 mod 3329) * (b3 mod 3329))),
              (Zmult_mod (a2 mod 3329) (b3 mod 3329)),
              (Zmult_mod (a3 mod 3329) (b2 mod 3329)),
              !Z.mod_mod by lia.
      rewrite <- (Zmult_mod a3 b2), <- (Zmult_mod a2 b3), <- Zplus_mod. reflexivity.
  - (* d = S (S d'') >= 2 *)
    rewrite multiply_ntts_tree_SS. cbn [ntt_rec].
    set (d1 := S d'').
    assert (Hpow : Nat.pow 2 (S (S d1)) = (2 * Nat.pow 2 (S d1))%nat) by (simpl; lia).
    set (L := Nat.pow 2 (S d1)).
    assert (Hlen_a : length a = (2 * L)%nat) by (unfold L, d1 in *; lia).
    assert (Hlen_b : length b = (2 * L)%nat) by (unfold L, d1 in *; lia).
    set (w := nth idx zetas_std 0).
    assert (Hidx_lt64 : (1 <= idx < 64)%nat).
    { assert (Hge1 : (1 <= Nat.pow 2 (7 - S d1))%nat) by (apply Nat.pow_le_mono_r with (b := 0%nat); lia).
      assert (Hle64 : (Nat.pow 2 (8 - S d1) <= Nat.pow 2 6)%nat).
      { apply Nat.pow_le_mono_r; unfold d1 in *; lia. }
      change (Nat.pow 2 6) with 64%nat in Hle64. unfold d1 in *; lia. }
    destruct (zeta_children_sq idx Hidx_lt64) as [Hsql Hsqr].
    fold d1 L w.
    rewrite (poly_mul_mod_c_congr (Nat.pow 2 (S (S d1))) c (w * w) a b) by (symmetry; exact Hsq).
    rewrite Hpow. fold L.
    rewrite split_plus_mul_hom, split_minus_mul_hom by assumption.
    assert (Hla : length (ntt_rec d1 (2 * idx) (split_plus L w a)) = L).
    { apply length_ntt_rec. apply length_split_plus. exact Hlen_a. }
    assert (Hlb : length (ntt_rec d1 (2 * idx) (split_plus L w b)) = L).
    { apply length_ntt_rec. apply length_split_plus. exact Hlen_b. }
    rewrite (firstn_app_exact _ _ _ _ Hla), (firstn_app_exact _ _ _ _ Hlb).
    rewrite (skipn_app_exact _ _ _ _ Hla), (skipn_app_exact _ _ _ _ Hlb).
    assert (Hpow_7 : Nat.pow 2 (7 - d1) = (2 * Nat.pow 2 (7 - S d1))%nat).
    { replace (7 - d1)%nat with (S (7 - S d1))%nat by (unfold d1 in *; lia). simpl; lia. }
    assert (Hpow_8 : Nat.pow 2 (8 - d1) = (2 * Nat.pow 2 (8 - S d1))%nat).
    { replace (8 - d1)%nat with (S (8 - S d1))%nat by (unfold d1 in *; lia). simpl; lia. }
    f_equal.
    + apply IH; [unfold d1 in *; lia | unfold d1 in *; lia | exact Hsql | apply length_split_plus; exact Hlen_a | apply length_split_plus; exact Hlen_b].
    + apply IH; [unfold d1 in *; lia | unfold d1 in *; lia | exact Hsqr | apply length_split_minus; exact Hlen_a | apply length_split_minus; exact Hlen_b].
Qed.

Lemma multiply_ntts_loop_app : forall z1 z2 a1 a2 b1 b2,
  length a1 = (4 * length z1)%nat ->
  length b1 = (4 * length z1)%nat ->
  multiply_ntts_loop (z1 ++ z2) (a1 ++ a2) (b1 ++ b2) =
    multiply_ntts_loop z1 a1 b1 ++ multiply_ntts_loop z2 a2 b2.
Proof.
  induction z1 as [| z zs IH]; intros z2 a1 a2 b1 b2 Ha1 Hb1.
  - destruct a1, b1; simpl in *; try lia; reflexivity.
  - destruct a1 as [| a0 [| a1' [| a2' [| a3 atl]]]]; simpl in Ha1; try lia.
    destruct b1 as [| b0 [| b1' [| b2' [| b3 btl]]]]; simpl in Hb1; try lia.
    simpl. repeat f_equal. apply IH; lia.
Qed.

Lemma firstn_add_split : forall (A : Type) (n m : nat) (l : list A),
  firstn (n + m) l = firstn n l ++ firstn m (skipn n l).
Proof.
  induction n as [| n' IH]; intros m l; simpl; [reflexivity |].
  destruct l as [| x xs]; simpl; [rewrite firstn_nil; reflexivity | f_equal; apply IH].
Qed.

Lemma multiply_ntts_tree_eq_loop : forall d idx a b,
  (1 <= d)%nat ->
  (idx * Nat.pow 2 (d - 1) + Nat.pow 2 (d - 1) <= 128)%nat ->
  length a = Nat.pow 2 (S d) ->
  length b = Nat.pow 2 (S d) ->
  multiply_ntts_tree d idx a b =
    multiply_ntts_loop (firstn (Nat.pow 2 (d - 1)) (skipn (idx * Nat.pow 2 (d - 1)) zetas_std)) a b.
Proof.
  induction d as [| d' IH]; intros idx a b Hd Hbound Ha Hb; [lia |].
  destruct d' as [| d''].
  - simpl in Ha, Hb, Hbound |- *.
    replace (idx * 1)%nat with idx by lia.
    assert (Hsk_len : (length (skipn idx zetas_std) >= 1)%nat).
    { rewrite length_skipn, zetas_std_length. lia. }
    destruct (skipn idx zetas_std) as [| z0 ztl] eqn:Hsk; [simpl in Hsk_len; lia |].
    assert (Hz0 : z0 = nth idx zetas_std 0).
    { transitivity (nth 0 (skipn idx zetas_std) 0); [rewrite Hsk; reflexivity |].
      rewrite nth_skipn, Nat.add_0_r. reflexivity. }
    destruct a as [| a0 [| a1 [| a2 [| a3 [| ? ?]]]]]; simpl in Ha; try lia.
    destruct b as [| b0 [| b1 [| b2 [| b3 [| ? ?]]]]]; simpl in Hb; try lia.
    simpl. rewrite Hz0. reflexivity.
  - rewrite multiply_ntts_tree_SS.
    set (L := Nat.pow 2 (S (S d''))).
    assert (Hpow_a : Nat.pow 2 (S (S (S d''))) = (2 * L)%nat) by (unfold L; simpl; lia).
    assert (Hpow_z : Nat.pow 2 (S (S d'') - 1) = (2 * Nat.pow 2 (S d'' - 1))%nat).
    { replace (S (S d'') - 1)%nat with (S (S d'' - 1))%nat by lia. simpl; lia. }
    fold L.
    rewrite IH by (rewrite ?length_firstn; unfold L in *; lia).
    rewrite IH by (rewrite ?length_skipn; unfold L in *; lia).
    rewrite <- multiply_ntts_loop_app.
    + rewrite firstn_skipn, firstn_skipn.
      f_equal.
      set (k := Nat.pow 2 (S d'' - 1)).
      assert (Hpow_z' : Nat.pow 2 (S (S d'') - 1) = (k + k)%nat) by (unfold k; lia).
      rewrite Hpow_z'.
      replace (idx * (k + k))%nat with (2 * idx * k)%nat by lia.
      replace ((2 * idx + 1) * k)%nat with (k + 2 * idx * k)%nat by lia.
      rewrite <- (skipn_skipn k (2 * idx * k)%nat zetas_std).
      symmetry. apply firstn_add_split.
    + rewrite length_firstn, length_firstn, length_skipn, zetas_std_length.
      assert (HL : L = (4 * Nat.pow 2 (S d'' - 1))%nat).
      { unfold L. replace (S (S d'')) with (2 + (S d'' - 1))%nat by lia.
        rewrite Nat.pow_add_r. change (Nat.pow 2 2) with 4%nat. lia. }
      lia.
    + rewrite length_firstn, length_firstn, length_skipn, zetas_std_length.
      assert (HL : L = (4 * Nat.pow 2 (S d'' - 1))%nat).
      { unfold L. replace (S (S d'')) with (2 + (S d'' - 1))%nat by lia.
        rewrite Nat.pow_add_r. change (Nat.pow 2 2) with 4%nat. lia. }
      lia.
Qed.

Lemma ntt_poly_mul_eq_multiply_ntts : forall a b : list Z,
  length a = 256%nat ->
  length b = 256%nat ->
  ntt (poly_mul_schoolbook a b) = multiply_ntts (ntt a) (ntt b).
Proof.
  intros a b Ha Hb.
  unfold ntt, poly_mul_schoolbook, multiply_ntts.
  change 256%nat with (Nat.pow 2 8).
  rewrite (ntt_rec_mul_hom 7%nat 1%nat (-1) a b)
    by (simpl; lia || exact zeta_root_sq || exact Ha || exact Hb).
  rewrite (multiply_ntts_tree_eq_loop 7%nat 1%nat)
    by (try (apply length_ntt_rec; exact Ha || exact Hb); simpl; lia).
  f_equal.
Qed.

Theorem ntt_mul_homomorphism : forall a b : list Z,
  length a = 256%nat ->
  length b = 256%nat ->
  invntt (multiply_ntts (ntt a) (ntt b)) = poly_mul_schoolbook a b.
Proof.
  intros a b Ha Hb.
  rewrite <- ntt_poly_mul_eq_multiply_ntts by assumption.
  rewrite invntt_ntt_id by (unfold poly_mul_schoolbook; apply length_poly_mul_mod).
  unfold poly_mul_schoolbook.
  apply list_eq_ext; [rewrite length_poly_mod_q; reflexivity |].
  intros i Hi. rewrite !length_poly_mod_q in Hi.
  rewrite nth_poly_mod_q by exact Hi.
  rewrite length_poly_mul_mod in Hi.
  rewrite nth_poly_mul_mod by exact Hi.
  unfold poly_mul_mod_coeff.
  apply Z.mod_mod; lia.
Qed.

(* ========================================================================= *)
(* 6. C99 Signed int16 Montgomery NTT/InvNTT Overflow Freedom & Equivalence  *)
(* ========================================================================= *)

Definition split_mont_plus (L : nat) (w_m : Z) (p : list Z) : list Z :=
  map (fun xy => fst xy + fqmul w_m (snd xy)) (combine (firstn L p) (skipn L p)).

Definition split_mont_minus (L : nat) (w_m : Z) (p : list Z) : list Z :=
  map (fun xy => fst xy - fqmul w_m (snd xy)) (combine (firstn L p) (skipn L p)).

Fixpoint ntt_mont_rec (depth : nat) (idx : nat) (p : list Z) : list Z :=
  match depth with
  | O => p
  | S d =>
    let L := Nat.pow 2 (S d) in
    let w_m := nth idx zetas_mont 0 in
    ntt_mont_rec d (2 * idx) (split_mont_plus L w_m p) ++
    ntt_mont_rec d (2 * idx + 1) (split_mont_minus L w_m p)
  end.

Definition ntt_mont (p : list Z) : list Z :=
  map barrett_reduce (ntt_mont_rec 7%nat 1%nat p).

Definition merge_gs_mont (w_m : Z) (p0 p1 : list Z) : list Z :=
  map (fun xy => barrett_reduce (fst xy + snd xy)) (combine p0 p1) ++
  map (fun xy => fqmul w_m (snd xy - fst xy)) (combine p0 p1).

Fixpoint invntt_mont_rec (depth : nat) (idx : nat) (p : list Z) : list Z :=
  match depth with
  | O => p
  | S d =>
    let L := Nat.pow 2 (S d) in
    let w_m := nth idx zetas_mont 0 in
    let q0 := invntt_mont_rec d (2 * idx + 1) (firstn L p) in
    let q1 := invntt_mont_rec d (2 * idx) (skipn L p) in
    merge_gs_mont w_m q0 q1
  end.

Definition invntt_mont (p : list Z) : list Z :=
  map (fun x => fqmul x f_invntt_mont_std) (invntt_mont_rec 7%nat 1%nat p).

(** Safety predicate: every intermediate int16_t addition/subtraction stays in [-32768, 32767]
    and every Montgomery product stays in [-3329*32768, 3329*32767]. *)
Fixpoint ntt_mont_safe (depth : nat) (idx : nat) (p : list Z) : Prop :=
  match depth with
  | O => Forall (fun x => -32768 <= x <= 32767) p
  | S d =>
    let L := Nat.pow 2 (S d) in
    let w_m := nth idx zetas_mont 0 in
    Forall (fun xy =>
      -3329 * 32768 <= w_m * snd xy <= 3329 * 32767 /\
      -32768 <= fst xy + fqmul w_m (snd xy) <= 32767 /\
      -32768 <= fst xy - fqmul w_m (snd xy) <= 32767)
      (combine (firstn L p) (skipn L p)) /\
    ntt_mont_safe d (2 * idx) (split_mont_plus L w_m p) /\
    ntt_mont_safe d (2 * idx + 1) (split_mont_minus L w_m p)
  end.

Fixpoint invntt_mont_safe (depth : nat) (idx : nat) (p : list Z) : Prop :=
  match depth with
  | O => Forall (fun x => -3328 <= x <= 3328) p
  | S d =>
    let L := Nat.pow 2 (S d) in
    let w_m := nth idx zetas_mont 0 in
    let q0 := invntt_mont_rec d (2 * idx + 1) (firstn L p) in
    let q1 := invntt_mont_rec d (2 * idx) (skipn L p) in
    invntt_mont_safe d (2 * idx + 1) (firstn L p) /\
    invntt_mont_safe d (2 * idx) (skipn L p) /\
    Forall (fun xy =>
      -32768 <= fst xy + snd xy <= 32767 /\
      -32768 <= snd xy - fst xy <= 32767 /\
      -3329 * 32768 <= w_m * (snd xy - fst xy) <= 3329 * 32767)
      (combine q0 q1)
  end.

Lemma Forall_firstn : forall (A : Type) (P : A -> Prop) n xs,
  Forall P xs -> Forall P (firstn n xs).
Proof.
  intros A P n xs H. rewrite <- (firstn_skipn n xs) in H.
  apply Forall_app in H. exact (proj1 H).
Qed.

Lemma Forall_skipn : forall (A : Type) (P : A -> Prop) n xs,
  Forall P xs -> Forall P (skipn n xs).
Proof.
  intros A P n xs H. rewrite <- (firstn_skipn n xs) in H.
  apply Forall_app in H. exact (proj2 H).
Qed.

Lemma Forall_combine : forall (A B : Type) (P : A -> Prop) (Q : B -> Prop) xs ys,
  Forall P xs -> Forall Q ys ->
  Forall (fun xy => P (fst xy) /\ Q (snd xy)) (combine xs ys).
Proof.
  induction xs as [| x xs IH]; intros [| y ys] Hx Hy; simpl; try (apply Forall_nil).
  inversion Hx; inversion Hy; subst.
  constructor; [split; assumption | apply IH; assumption].
Qed.

Lemma ntt_mont_rec_bounds : forall d idx B p,
  ((idx + 1) * Nat.pow 2 d <= 256)%nat ->
  0 <= B ->
  B + Z.of_nat d * 3328 <= 32767 ->
  Forall (fun x => -B <= x <= B) p ->
  ntt_mont_safe d idx p /\
  Forall (fun x => -(B + Z.of_nat d * 3328) <= x <= B + Z.of_nat d * 3328) (ntt_mont_rec d idx p).
Proof.
  induction d as [| d' IH]; intros idx B p Hidx HB Hmax Hp.
  - simpl in *. split; rewrite Forall_forall in *; intros x Hx; specialize (Hp x Hx); lia.
  - cbn [ntt_mont_safe]. cbn [ntt_mont_rec].
    set (L := Nat.pow 2 (S d')).
    set (w_m := nth idx zetas_mont 0).
    assert (Hpow_d : Nat.pow 2 (S d') = (2 * Nat.pow 2 d')%nat) by (simpl; lia).
    assert (Hpos_d' : (1 <= Nat.pow 2 d')%nat) by (apply Nat.pow_le_mono_r with (b := 0%nat); lia).
    assert (Hidx_lt : (idx < 128)%nat) by nia.
    destruct (proj2 zetas_mont_spec idx Hidx_lt) as [Hw_rng _].
    fold w_m in Hw_rng.
    assert (Hcomb : Forall (fun xy => -B <= fst xy <= B /\ -B <= snd xy <= B)
                           (combine (firstn L p) (skipn L p))).
    { apply (Forall_combine Z Z (fun x => -B <= x <= B) (fun x => -B <= x <= B));
      [apply Forall_firstn | apply Forall_skipn]; exact Hp. }
    assert (Hstep_safe : Forall (fun xy =>
      -3329 * 32768 <= w_m * snd xy <= 3329 * 32767 /\
      -32768 <= fst xy + fqmul w_m (snd xy) <= 32767 /\
      -32768 <= fst xy - fqmul w_m (snd xy) <= 32767)
      (combine (firstn L p) (skipn L p))).
    { eapply Forall_impl; [| exact Hcomb].
      intros [x y] [Hx Hy]. simpl in *.
      assert (Hprod : -3329 * 32768 <= w_m * y <= 3329 * 32767) by nia.
      pose proof (mont_reduce_bound (w_m * y) Hprod) as Hmr.
      unfold fqmul. lia. }
    assert (Hp_plus : Forall (fun x => -(B + 3328) <= x <= B + 3328) (split_mont_plus L w_m p)).
    { unfold split_mont_plus. rewrite Forall_map.
      eapply Forall_impl; [| exact Hcomb].
      intros [x y] [Hx Hy]. simpl in *.
      assert (Hprod : -3329 * 32768 <= w_m * y <= 3329 * 32767) by nia.
      pose proof (mont_reduce_bound (w_m * y) Hprod) as Hmr.
      unfold fqmul. lia. }
    assert (Hp_minus : Forall (fun x => -(B + 3328) <= x <= B + 3328) (split_mont_minus L w_m p)).
    { unfold split_mont_minus. rewrite Forall_map.
      eapply Forall_impl; [| exact Hcomb].
      intros [x y] [Hx Hy]. simpl in *.
      assert (Hprod : -3329 * 32768 <= w_m * y <= 3329 * 32767) by nia.
      pose proof (mont_reduce_bound (w_m * y) Hprod) as Hmr.
      unfold fqmul. lia. }
    destruct (IH (2 * idx)%nat (B + 3328) (split_mont_plus L w_m p)
                 ltac:(nia) ltac:(lia) ltac:(lia) Hp_plus) as [Hs1 Hb1].
    destruct (IH (2 * idx + 1)%nat (B + 3328) (split_mont_minus L w_m p)
                 ltac:(nia) ltac:(lia) ltac:(lia) Hp_minus) as [Hs2 Hb2].
    split; [split; [exact Hstep_safe | split; [exact Hs1 | exact Hs2]] |].
    apply Forall_app; split; rewrite Forall_forall in *; intros x Hx;
      [specialize (Hb1 x Hx) | specialize (Hb2 x Hx)]; lia.
Qed.

Lemma invntt_mont_rec_bounds : forall d idx p,
  ((idx + 1) * Nat.pow 2 d <= 256)%nat ->
  Forall (fun x => -3328 <= x <= 3328) p ->
  invntt_mont_safe d idx p /\
  Forall (fun x => -3328 <= x <= 3328) (invntt_mont_rec d idx p).
Proof.
  induction d as [| d' IH]; intros idx p Hidx Hp.
  - simpl. split; exact Hp.
  - cbn [invntt_mont_safe]. cbn [invntt_mont_rec].
    set (L := Nat.pow 2 (S d')).
    set (w_m := nth idx zetas_mont 0).
    assert (Hpow_d : Nat.pow 2 (S d') = (2 * Nat.pow 2 d')%nat) by (simpl; lia).
    assert (Hpos_d' : (1 <= Nat.pow 2 d')%nat) by (apply Nat.pow_le_mono_r with (b := 0%nat); lia).
    assert (Hidx_lt : (idx < 128)%nat) by nia.
    destruct (proj2 zetas_mont_spec idx Hidx_lt) as [Hw_rng _].
    fold w_m in Hw_rng.
    destruct (IH (2 * idx + 1)%nat (firstn L p) ltac:(nia) (Forall_firstn _ _ L p Hp)) as [Hs0 Hb0].
    destruct (IH (2 * idx)%nat (skipn L p) ltac:(nia) (Forall_skipn _ _ L p Hp)) as [Hs1 Hb1].
    assert (Hcomb : Forall (fun xy => -3328 <= fst xy <= 3328 /\ -3328 <= snd xy <= 3328)
                           (combine (invntt_mont_rec d' (2 * idx + 1) (firstn L p))
                                    (invntt_mont_rec d' (2 * idx) (skipn L p)))).
    { apply (Forall_combine Z Z (fun x => -3328 <= x <= 3328) (fun x => -3328 <= x <= 3328));
      assumption. }
    split.
    + split; [exact Hs0 | split; [exact Hs1 |]].
      eapply Forall_impl; [| exact Hcomb].
      intros [x y] [Hx Hy]. simpl in *. nia.
    + unfold merge_gs_mont. apply Forall_app; split; rewrite Forall_map.
      * eapply Forall_impl; [| exact Hcomb]. intros [x y] [Hx Hy]; simpl in *.
        pose proof (barrett_reduce_bound (x + y) ltac:(lia)) as Hbr. lia.
      * eapply Forall_impl; [| exact Hcomb]. intros [x y] [Hx Hy]; simpl in *.
        pose proof (mont_reduce_bound (w_m * (y - x)) ltac:(nia)) as Hmr.
        unfold fqmul. lia.
Qed.

Theorem ntt_c_bounds_no_int16_overflow : forall p : list Z,
  Forall (fun x => -3328 <= x <= 3328) p ->
  ntt_mont_safe 7%nat 1%nat p /\
  Forall (fun x => -1664 <= x <= 1664) (ntt_mont p) /\
  invntt_mont_safe 7%nat 1%nat p /\
  Forall (fun x => -3328 <= x <= 3328) (invntt_mont p).
Proof.
  intros p Hp.
  destruct (ntt_mont_rec_bounds 7%nat 1%nat 3328 p ltac:(simpl; lia) ltac:(lia) ltac:(simpl; lia) Hp)
    as [Hntt_s Hntt_b].
  destruct (invntt_mont_rec_bounds 7%nat 1%nat p ltac:(simpl; lia) Hp)
    as [Hinv_s Hinv_b].
  split; [exact Hntt_s |].
  split.
  - unfold ntt_mont. rewrite Forall_map.
    eapply Forall_impl; [| exact Hntt_b].
    intros x Hx. apply barrett_reduce_bound. simpl in Hx. lia.
  - split; [exact Hinv_s |].
    unfold invntt_mont. unfold f_invntt_mont_std. rewrite Forall_map.
    eapply Forall_impl; [| exact Hinv_b].
    intros x Hx. simpl in Hx. unfold fqmul. apply mont_reduce_bound. lia.
Qed.

Lemma fqmul_zeta_mont_mod_q : forall idx x : Z,
  forall i : nat, (i < 128)%nat ->
  idx = nth i zetas_mont 0 ->
  (fqmul idx x - nth i zetas_std 0 * x) mod 3329 = 0.
Proof.
  intros zm x i Hi ->.
  destruct (proj2 zetas_mont_spec i Hi) as [_ Hmz].
  unfold fqmul.
  pose proof (mont_reduce_congr_rinv (nth i zetas_mont 0 * x)) as Hmr.
  apply mod_q_iff.
  rewrite (mod_q_eq _ _ Hmr).
  unfold mont_rinv_mod_q.
  replace (nth i zetas_mont 0 * x * 169) with ((nth i zetas_mont 0 * 169) * x) by ring.
  rewrite <- Zmult_mod_idemp_l.
  assert (Hz : (nth i zetas_mont 0 * 169) mod 3329 = nth i zetas_std 0 mod 3329).
  { apply mod_q_iff.
    replace (nth i zetas_mont 0 * 169 - nth i zetas_std 0)
      with ((nth i zetas_mont 0 - nth i zetas_std 0 * 65536) * 169 +
            (nth i zetas_std 0 * 3327) * 3329) by ring.
    rewrite Z_mod_plus_full, <- Zmult_mod_idemp_l, Hmz, Z.mul_0_l. reflexivity. }
  rewrite Hz, Zmult_mod_idemp_l. reflexivity.
Qed.

Lemma ntt_mont_rec_equiv : forall d idx p q,
  ((idx + 1) * Nat.pow 2 d <= 256)%nat ->
  length p = Nat.pow 2 (S d) ->
  poly_mod_q p = poly_mod_q q ->
  poly_mod_q (ntt_mont_rec d idx p) = ntt_rec d idx q.
Proof.
  induction d as [| d' IH]; intros idx p q Hidx Hp Heq.
  - simpl. exact Heq.
  - cbn [ntt_mont_rec]. cbn [ntt_rec].
    assert (Hpow_d : Nat.pow 2 (S d') = (2 * Nat.pow 2 d')%nat) by (simpl; lia).
    assert (Hpow_p : Nat.pow 2 (S (S d')) = (2 * Nat.pow 2 (S d'))%nat) by (simpl; lia).
    assert (Hpos_d' : (1 <= Nat.pow 2 d')%nat) by (apply Nat.pow_le_mono_r with (b := 0%nat); lia).
    assert (Hidx_lt : (idx < 128)%nat) by nia.
    set (L := Nat.pow 2 (S d')).
    assert (Hq : length q = (2 * L)%nat).
    { pose proof (f_equal (@length Z) Heq) as Hl.
      rewrite !length_poly_mod_q in Hl. lia. }
    assert (Hpq_nth : forall j, (j < 2 * L)%nat -> nth j p 0 mod 3329 = nth j q 0 mod 3329).
    { intros j Hj.
      pose proof (f_equal (fun l => nth j l 0) Heq) as Hn. cbv beta in Hn.
      rewrite !nth_poly_mod_q in Hn by (unfold L in *; lia). exact Hn. }
    unfold poly_mod_q at 1. rewrite map_app.
    fold (poly_mod_q (ntt_mont_rec d' (2 * idx) (split_mont_plus L (nth idx zetas_mont 0) p))).
    fold (poly_mod_q (ntt_mont_rec d' (2 * idx + 1) (split_mont_minus L (nth idx zetas_mont 0) p))).
    f_equal.
    + apply IH; [nia | unfold split_mont_plus; rewrite length_map, length_combine, length_firstn, length_skipn; lia |].
      apply list_eq_ext.
      * rewrite !length_poly_mod_q, length_split_plus by lia.
        unfold split_mont_plus; rewrite length_map, length_combine, length_firstn, length_skipn; lia.
      * intros j Hj.
        rewrite length_poly_mod_q in Hj.
        unfold split_mont_plus in Hj; rewrite length_map, length_combine, length_firstn, length_skipn in Hj.
        assert (HjL : (j < L)%nat) by lia.
        rewrite !nth_poly_mod_q by (try (rewrite length_split_plus; lia);
          unfold split_mont_plus; rewrite length_map, length_combine, length_firstn, length_skipn; lia).
        rewrite nth_split_plus by lia.
        unfold split_mont_plus.
        rewrite (nth_map_lt _ _ _ _ (0, 0) 0 j) by (rewrite length_combine, length_firstn, length_skipn; lia).
        rewrite nth_combine_lt by (rewrite ?length_firstn, ?length_skipn; lia).
        simpl. rewrite nth_firstn, (proj2 (Nat.ltb_lt j L) HjL), nth_skipn.
        rewrite Z.mod_mod by lia.
        rewrite <- Zplus_mod_idemp_l, <- Zplus_mod_idemp_r.
        rewrite (Hpq_nth j ltac:(lia)).
        rewrite (mod_q_eq _ _ (fqmul_zeta_mont_mod_q _ _ idx Hidx_lt eq_refl)).
        rewrite <- Zmult_mod_idemp_r, (Hpq_nth (L + j)%nat ltac:(lia)), Zmult_mod_idemp_r.
        rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r. reflexivity.
    + apply IH; [nia | unfold split_mont_minus; rewrite length_map, length_combine, length_firstn, length_skipn; lia |].
      apply list_eq_ext.
      * rewrite !length_poly_mod_q, length_split_minus by lia.
        unfold split_mont_minus; rewrite length_map, length_combine, length_firstn, length_skipn; lia.
      * intros j Hj.
        rewrite length_poly_mod_q in Hj.
        unfold split_mont_minus in Hj; rewrite length_map, length_combine, length_firstn, length_skipn in Hj.
        assert (HjL : (j < L)%nat) by lia.
        rewrite !nth_poly_mod_q by (try (rewrite length_split_minus; lia);
          unfold split_mont_minus; rewrite length_map, length_combine, length_firstn, length_skipn; lia).
        rewrite nth_split_minus by lia.
        unfold split_mont_minus.
        rewrite (nth_map_lt _ _ _ _ (0, 0) 0 j) by (rewrite length_combine, length_firstn, length_skipn; lia).
        rewrite nth_combine_lt by (rewrite ?length_firstn, ?length_skipn; lia).
        simpl. rewrite nth_firstn, (proj2 (Nat.ltb_lt j L) HjL), nth_skipn.
        rewrite Z.mod_mod by lia.
        rewrite <- Zminus_mod_idemp_l, <- Zminus_mod_idemp_r.
        rewrite (Hpq_nth j ltac:(lia)).
        rewrite (mod_q_eq _ _ (fqmul_zeta_mont_mod_q _ _ idx Hidx_lt eq_refl)).
        rewrite <- Zmult_mod_idemp_r, (Hpq_nth (L + j)%nat ltac:(lia)), Zmult_mod_idemp_r.
        rewrite Zminus_mod_idemp_l, Zminus_mod_idemp_r. reflexivity.
Qed.

Theorem ntt_mont_equiv_ntt : forall p : list Z,
  length p = 256%nat ->
  poly_mod_q (ntt_mont p) = ntt p.
Proof.
  intros p Hp.
  unfold ntt_mont, ntt.
  rewrite <- (ntt_mont_rec_equiv 7%nat 1%nat p p ltac:(simpl; lia) Hp eq_refl).
  apply list_eq_ext; [rewrite !length_poly_mod_q, length_map; reflexivity |].
  intros i Hi. rewrite length_poly_mod_q, length_map in Hi.
  rewrite !nth_poly_mod_q by (rewrite ?length_map; lia).
  rewrite (nth_indep _ 0 (barrett_reduce 0)) by (rewrite length_map; lia).
  rewrite map_nth.
  apply mod_q_eq, barrett_reduce_mod_q.
Qed.

Lemma length_invntt_mont_rec : forall d idx p,
  length p = Nat.pow 2 (S d) ->
  length (invntt_mont_rec d idx p) = Nat.pow 2 (S d).
Proof.
  induction d as [| d' IH]; intros idx p Hp.
  - exact Hp.
  - cbn [invntt_mont_rec].
    assert (Hpow : Nat.pow 2 (S (S d')) = (2 * Nat.pow 2 (S d'))%nat) by (simpl; lia).
    unfold merge_gs_mont. rewrite length_app, !length_map, !length_combine.
    rewrite !IH by (rewrite ?length_firstn, ?length_skipn; lia). lia.
Qed.

Lemma invntt_mont_rec_equiv : forall d idx p q,
  ((idx + 1) * Nat.pow 2 d <= 256)%nat ->
  length p = Nat.pow 2 (S d) ->
  poly_mod_q p = poly_mod_q q ->
  poly_mod_q (invntt_mont_rec d idx p) = invntt_rec d idx q.
Proof.
  induction d as [| d' IH]; intros idx p q Hidx Hp Heq.
  - simpl. exact Heq.
  - cbn [invntt_mont_rec]. cbn [invntt_rec].
    assert (Hpow_d : Nat.pow 2 (S d') = (2 * Nat.pow 2 d')%nat) by (simpl; lia).
    assert (Hpow_p : Nat.pow 2 (S (S d')) = (2 * Nat.pow 2 (S d'))%nat) by (simpl; lia).
    assert (Hpos_d' : (1 <= Nat.pow 2 d')%nat) by (apply Nat.pow_le_mono_r with (b := 0%nat); lia).
    assert (Hidx_lt : (idx < 128)%nat) by nia.
    set (L := Nat.pow 2 (S d')).
    assert (Hq : length q = (2 * L)%nat).
    { pose proof (f_equal (@length Z) Heq) as Hl.
      rewrite !length_poly_mod_q in Hl. lia. }
    assert (Hef : poly_mod_q (firstn L p) = poly_mod_q (firstn L q)).
    { unfold poly_mod_q in *. rewrite <- !firstn_map, Heq. reflexivity. }
    assert (Hes : poly_mod_q (skipn L p) = poly_mod_q (skipn L q)).
    { unfold poly_mod_q in *. rewrite <- !skipn_map, Heq. reflexivity. }
    pose proof (IH (2 * idx + 1)%nat (firstn L p) (firstn L q) ltac:(nia) ltac:(rewrite length_firstn; lia) Hef) as IH0.
    pose proof (IH (2 * idx)%nat (skipn L p) (skipn L q) ltac:(nia) ltac:(rewrite length_skipn; lia) Hes) as IH1.
    set (mq0 := invntt_mont_rec d' (2 * idx + 1) (firstn L p)) in *.
    set (mq1 := invntt_mont_rec d' (2 * idx) (skipn L p)) in *.
    set (sq0 := invntt_rec d' (2 * idx + 1) (firstn L q)) in *.
    set (sq1 := invntt_rec d' (2 * idx) (skipn L q)) in *.
    assert (Hlm0 : length mq0 = L) by (apply length_invntt_mont_rec; rewrite length_firstn; lia).
    assert (Hlm1 : length mq1 = L) by (apply length_invntt_mont_rec; rewrite length_skipn; lia).
    assert (Hls0 : length sq0 = L) by (apply length_invntt_rec; rewrite length_firstn; lia).
    assert (Hls1 : length sq1 = L) by (apply length_invntt_rec; rewrite length_skipn; lia).
    assert (Hnth0 : forall j, (j < L)%nat -> nth j mq0 0 mod 3329 = nth j sq0 0).
    { intros j Hj. pose proof (f_equal (fun l => nth j l 0) IH0) as Hn. cbv beta in Hn.
      rewrite nth_poly_mod_q in Hn by lia. exact Hn. }
    assert (Hnth1 : forall j, (j < L)%nat -> nth j mq1 0 mod 3329 = nth j sq1 0).
    { intros j Hj. pose proof (f_equal (fun l => nth j l 0) IH1) as Hn. cbv beta in Hn.
      rewrite nth_poly_mod_q in Hn by lia. exact Hn. }
    apply list_eq_ext.
    + rewrite length_poly_mod_q, length_merge_gs by lia.
      unfold merge_gs_mont; rewrite length_app, !length_map, !length_combine; lia.
    + intros i Hi.
      rewrite length_poly_mod_q in Hi.
      unfold merge_gs_mont in Hi; rewrite length_app, !length_map, !length_combine in Hi.
      rewrite nth_poly_mod_q by (unfold merge_gs_mont; rewrite length_app, !length_map, !length_combine; lia).
      destruct (Nat.ltb i L) eqn:Hlt.
      * apply Nat.ltb_lt in Hlt.
        rewrite nth_merge_gs_lo by lia.
        unfold merge_gs_mont.
        rewrite app_nth1 by (rewrite length_map, length_combine; lia).
        rewrite (nth_map_lt _ _ _ _ (0, 0) 0 i) by (rewrite length_combine; lia).
        rewrite nth_combine_lt by lia. simpl.
        rewrite (mod_q_eq _ _ (barrett_reduce_mod_q _)).
        rewrite <- Zplus_mod_idemp_l, <- Zplus_mod_idemp_r, Hnth0, Hnth1 by lia.
        reflexivity.
      * apply Nat.ltb_ge in Hlt.
        replace i with (L + (i - L))%nat by lia.
        rewrite <- Hls0 at 3.
        rewrite nth_merge_gs_hi by lia.
        unfold merge_gs_mont.
        rewrite app_nth2 by (rewrite length_map, length_combine; lia).
        replace (L + (i - L) - length (map (fun xy : Z * Z => barrett_reduce (fst xy + snd xy)%Z) (combine mq0 mq1)))%nat
          with (i - L)%nat by (rewrite length_map, length_combine; lia).
        rewrite (nth_map_lt _ _ _ _ (0, 0) 0 (i - L)) by (rewrite length_combine; lia).
        rewrite nth_combine_lt by lia. simpl.
        rewrite (mod_q_eq _ _ (fqmul_zeta_mont_mod_q _ _ idx Hidx_lt eq_refl)).
        rewrite <- Zmult_mod_idemp_r, <- Zminus_mod_idemp_l, <- Zminus_mod_idemp_r.
        rewrite Hnth0, Hnth1 by lia.
        rewrite Zmult_mod_idemp_r.
        reflexivity.
Qed.

Theorem invntt_mont_equiv_invntt : forall p : list Z,
  length p = 256%nat ->
  poly_mod_q (invntt_mont p) = invntt p.
Proof.
  intros p Hp.
  unfold invntt_mont, invntt.
  pose proof (invntt_mont_rec_equiv 7%nat 1%nat p p ltac:(simpl; lia) Hp eq_refl) as Hrec.
  set (m := invntt_mont_rec 7 1 p) in *.
  set (s := invntt_rec 7 1 p) in *.
  assert (Hlm : length m = 256%nat) by (apply length_invntt_mont_rec; exact Hp).
  assert (Hls : length s = 256%nat) by (apply length_invntt_rec; exact Hp).
  apply list_eq_ext; [rewrite length_poly_mod_q, length_map, length_poly_scale; lia |].
  intros i Hi.
  rewrite length_poly_mod_q, length_map in Hi.
  rewrite nth_poly_mod_q, nth_poly_scale by (rewrite ?length_map; lia).
  rewrite (nth_map_lt _ _ _ _ 0 0 i) by lia.
  unfold fqmul, f_invntt_mont_std, f_invntt_std.
  rewrite (mod_q_eq _ _ (mont_reduce_congr_rinv _)).
  unfold mont_rinv_mod_q.
  replace (nth i m 0 * 512 * 169) with ((512 * 169) * nth i m 0) by ring.
  rewrite <- Zmult_mod_idemp_l, <- Zmult_mod_idemp_r.
  change ((512 * 169) mod 3329) with 3303.
  pose proof (f_equal (fun l => nth i l 0) Hrec) as Hn. cbv beta in Hn.
  rewrite nth_poly_mod_q in Hn by lia.
  rewrite Hn. reflexivity.
Qed.


