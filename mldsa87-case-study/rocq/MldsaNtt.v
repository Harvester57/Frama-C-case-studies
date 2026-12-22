(** * FIPS 204 ML-DSA-87 Number Theoretic Transform (NTT) Algebraic Proofs
 *
 * Track B: Rocq 9.2 (Stdlib).
 * Zero admitted proofs, zero custom axioms, closed under the global context.
 *
 * Proves universally over arbitrary 256-coefficient polynomials a, b:
 *   1. Exact bit-reversal table identities for zetas_std[256] and centered
 *      Montgomery twiddle table zetas_mont[256] (zetas_std_spec, zetas_mont_spec).
 *   2. Linearity of the forward NTT (ntt_add_linear, ntt_sub_linear).
 *   3. Exact bijectivity of FIPS 204 NTT / InvNTT (invntt_ntt_id, ntt_invntt_id).
 *   4. Universal negacyclic convolution homomorphism in Z_8380417[X]/(X^256 + 1):
 *      invntt (multiply_ntts (ntt a) (ntt b)) = poly_mul_schoolbook a b
 *      (ntt_mul_homomorphism).
 *   5. Signed int32_t overflow freedom and mod-q equivalence of the C99
 *      Montgomery-twiddle NTT/InvNTT (ntt_c_bounds_no_int32_overflow,
 *      ntt_mont_equiv_ntt, invntt_mont_equiv_invntt).
 *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From Mldsa87Verified Require Import MldsaField.
Import ListNotations.

Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Locked FIPS 204 Twiddle Tables (ZETAS_STD[256] and ZETAS_MONT[256])    *)
(* ========================================================================= *)

Definition bit_rev_8 (x : nat) : nat :=
  let b0 := Nat.modulo x 2 in
  let b1 := Nat.modulo (Nat.div x 2) 2 in
  let b2 := Nat.modulo (Nat.div x 4) 2 in
  let b3 := Nat.modulo (Nat.div x 8) 2 in
  let b4 := Nat.modulo (Nat.div x 16) 2 in
  let b5 := Nat.modulo (Nat.div x 32) 2 in
  let b6 := Nat.modulo (Nat.div x 64) 2 in
  let b7 := Nat.modulo (Nat.div x 128) 2 in
  (b0 * 128 + b1 * 64 + b2 * 32 + b3 * 16 + b4 * 8 + b5 * 4 + b6 * 2 + b7)%nat.

Definition zetas_std : list Z :=
  [ 1; 4808194; 3765607; 3761513; 5178923; 5496691; 5234739; 5178987;
    7778734; 3542485; 2682288; 2129892; 3764867; 7375178; 557458; 7159240;
    5010068; 4317364; 2663378; 6705802; 4855975; 7946292; 676590; 7044481;
    5152541; 1714295; 2453983; 1460718; 7737789; 4795319; 2815639; 2283733;
    3602218; 3182878; 2740543; 4793971; 5269599; 2101410; 3704823; 1159875;
    394148; 928749; 1095468; 4874037; 2071829; 4361428; 3241972; 2156050;
    3415069; 1759347; 7562881; 4805951; 3756790; 6444618; 6663429; 4430364;
    5483103; 3192354; 556856; 3870317; 2917338; 1853806; 3345963; 1858416;
    3073009; 1277625; 5744944; 3852015; 4183372; 5157610; 5258977; 8106357;
    2508980; 2028118; 1937570; 4564692; 2811291; 5396636; 7270901; 4158088;
    1528066; 482649; 1148858; 5418153; 7814814; 169688; 2462444; 5046034;
    4213992; 4892034; 1987814; 5183169; 1736313; 235407; 5130263; 3258457;
    5801164; 1787943; 5989328; 6125690; 3482206; 4197502; 7080401; 6018354;
    7062739; 2461387; 3035980; 621164; 3901472; 7153756; 2925816; 3374250;
    1356448; 5604662; 2683270; 5601629; 4912752; 2312838; 7727142; 7921254;
    348812; 8052569; 1011223; 6026202; 4561790; 6458164; 6143691; 1744507;
    1753; 6444997; 5720892; 6924527; 2660408; 6600190; 8321269; 2772600;
    1182243; 87208; 636927; 4415111; 4423672; 6084020; 5095502; 4663471;
    8352605; 822541; 1009365; 5926272; 6400920; 1596822; 4423473; 4620952;
    6695264; 4969849; 2678278; 4611469; 4829411; 635956; 8129971; 5925040;
    4234153; 6607829; 2192938; 6653329; 2387513; 4768667; 8111961; 5199961;
    3747250; 2296099; 1239911; 4541938; 3195676; 2642980; 1254190; 8368000;
    2998219; 141835; 8291116; 2513018; 7025525; 613238; 7070156; 6161950;
    7921677; 6458423; 4040196; 4908348; 2039144; 6500539; 7561656; 6201452;
    6757063; 2105286; 6006015; 6346610; 586241; 7200804; 527981; 5637006;
    6903432; 1994046; 2491325; 6987258; 507927; 7192532; 7655613; 6545891;
    5346675; 8041997; 2647994; 3009748; 5767564; 4148469; 749577; 4357667;
    3980599; 2569011; 6764887; 1723229; 1665318; 2028038; 1163598; 5011144;
    3994671; 8368538; 7009900; 3020393; 3363542; 214880; 545376; 7609976;
    3105558; 7277073; 508145; 7826699; 860144; 3430436; 140244; 6866265;
    6195333; 3123762; 2358373; 6187330; 5365997; 6663603; 2926054; 7987710;
    8077412; 3531229; 4405932; 4606686; 1900052; 7598542; 1054478; 7648983 ].

Definition zetas_mont : list Z :=
  [ -4186625; 25847; -2608894; -518909; 237124; -777960; -876248; 466468;
    1826347; 2353451; -359251; -2091905; 3119733; -2884855; 3111497; 2680103;
    2725464; 1024112; -1079900; 3585928; -549488; -1119584; 2619752; -2108549;
    -2118186; -3859737; -1399561; -3277672; 1757237; -19422; 4010497; 280005;
    2706023; 95776; 3077325; 3530437; -1661693; -3592148; -2537516; 3915439;
    -3861115; -3043716; 3574422; -2867647; 3539968; -300467; 2348700; -539299;
    -1699267; -1643818; 3505694; -3821735; 3507263; -2140649; -1600420; 3699596;
    811944; 531354; 954230; 3881043; 3900724; -2556880; 2071892; -2797779;
    -3930395; -1528703; -3677745; -3041255; -1452451; 3475950; 2176455; -1585221;
    -1257611; 1939314; -4083598; -1000202; -3190144; -3157330; -3632928; 126922;
    3412210; -983419; 2147896; 2715295; -2967645; -3693493; -411027; -2477047;
    -671102; -1228525; -22981; -1308169; -381987; 1349076; 1852771; -1430430;
    -3343383; 264944; 508951; 3097992; 44288; -1100098; 904516; 3958618;
    -3724342; -8578; 1653064; -3249728; 2389356; -210977; 759969; -1316856;
    189548; -3553272; 3159746; -1851402; -2409325; -177440; 1315589; 1341330;
    1285669; -1584928; -812732; -1439742; -3019102; -3881060; -3628969; 3839961;
    2091667; 3407706; 2316500; 3817976; -3342478; 2244091; -2446433; -3562462;
    266997; 2434439; -1235728; 3513181; -3520352; -3759364; -1197226; -3193378;
    900702; 1859098; 909542; 819034; 495491; -1613174; -43260; -522500;
    -655327; -3122442; 2031748; 3207046; -3556995; -525098; -768622; -3595838;
    342297; 286988; -2437823; 4108315; 3437287; -3342277; 1735879; 203044;
    2842341; 2691481; -2590150; 1265009; 4055324; 1247620; 2486353; 1595974;
    -3767016; 1250494; 2635921; -3548272; -2994039; 1869119; 1903435; -1050970;
    -1333058; 1237275; -3318210; -1430225; -451100; 1312455; 3306115; -1962642;
    -1279661; 1917081; -2546312; -1374803; 1500165; 777191; 2235880; 3406031;
    -542412; -2831860; -1671176; -1846953; -2584293; -3724270; 594136; -3776993;
    -2013608; 2432395; 2454455; -164721; 1957272; 3369112; 185531; -1207385;
    -3183426; 162844; 1616392; 3014001; 810149; 1652634; -3694233; -1799107;
    -3038916; 3523897; 3866901; 269760; 2213111; -975884; 1717735; 472078;
    -426683; 1723600; -1803090; 1910376; -1667432; -1104333; -260646; -3833893;
    -2939036; -2235985; -420899; -2286327; 183443; -976891; 1612842; -3545687;
    -554416; 3919660; -48306; -1362209; 3937738; 1400424; -846154; 1976782 ].

Lemma zetas_std_length : length zetas_std = 256%nat.
Proof. reflexivity. Qed.

Lemma zetas_mont_length : length zetas_mont = 256%nat.
Proof. reflexivity. Qed.

Definition check_zetas_std_table : bool :=
  forallb (fun i => Z.eqb (nth i zetas_std 0) (pow_mod_nat 1753 (bit_rev_8 i) 8380417)) (seq 0 256).

Lemma check_zetas_std_table_true : check_zetas_std_table = true.
Proof. vm_compute; reflexivity. Qed.

Theorem zetas_std_spec :
  length zetas_std = mldsa_n /\
  forall i : nat, (i < mldsa_n)%nat ->
    nth i zetas_std 0 = (mldsa_zeta ^ Z.of_nat (bit_rev_8 i)) mod mldsa_q.
Proof.
  unfold mldsa_n, mldsa_zeta, mldsa_q.
  split; [exact zetas_std_length |].
  intros i Hi.
  pose proof check_zetas_std_table_true as Hchk.
  unfold check_zetas_std_table in Hchk.
  rewrite forallb_forall in Hchk.
  assert (Hin : In i (seq 0 256)) by (apply in_seq; lia).
  specialize (Hchk i Hin).
  rewrite Z.eqb_eq in Hchk.
  rewrite Hchk.
  apply pow_mod_nat_correct; lia.
Qed.

Definition check_zetas_mont_table : bool :=
  forallb (fun i =>
    let zm := nth i zetas_mont 0 in
    let zs := nth i zetas_std 0 in
    Z.leb (-4190208) zm && Z.leb zm 4190208 && Z.eqb ((zm - zs * 4294967296) mod 8380417) 0) (seq 0 256).

Lemma check_zetas_mont_table_true : check_zetas_mont_table = true.
Proof. vm_compute; reflexivity. Qed.

Theorem zetas_mont_spec :
  length zetas_mont = mldsa_n /\
  forall i : nat, (i < mldsa_n)%nat ->
    -mldsa_half_q <= nth i zetas_mont 0 <= mldsa_half_q /\
    (nth i zetas_mont 0 - nth i zetas_std 0 * mont_r) mod mldsa_q = 0.
Proof.
  unfold mldsa_n, mldsa_half_q, mont_r, mldsa_q.
  split; [exact zetas_mont_length |].
  intros i Hi.
  pose proof check_zetas_mont_table_true as Hchk.
  unfold check_zetas_mont_table in Hchk.
  rewrite forallb_forall in Hchk.
  assert (Hin : In i (seq 0 256)) by (apply in_seq; lia).
  specialize (Hchk i Hin).
  apply andb_prop in Hchk. destruct Hchk as [H1 Hmod].
  apply andb_prop in H1. destruct H1 as [Hlo Hhi].
  rewrite Z.leb_le in Hlo, Hhi.
  rewrite Z.eqb_eq in Hmod.
  lia.
Qed.

(* Tree twiddle algebraic identities verified by finite reflection over the 256-entry table *)

Definition check_zeta_mirror_prod : bool :=
  forallb (fun s =>
    let base := Nat.pow 2 s in
    forallb (fun b =>
      let i := (base + b)%nat in
      let j := (2 * base - 1 - b)%nat in
      Z.eqb ((nth i zetas_std 0 * nth j zetas_std 0) mod 8380417) 8380416)
      (seq 0 base))
    (seq 0 8).

Lemma check_zeta_mirror_prod_true : check_zeta_mirror_prod = true.
Proof. vm_compute; reflexivity. Qed.

Lemma zeta_mirror_prod : forall s b : nat,
  (s < 8)%nat -> (b < Nat.pow 2 s)%nat ->
  (nth (Nat.pow 2 s + b) zetas_std 0 * nth (2 * Nat.pow 2 s - 1 - b) zetas_std 0) mod 8380417 = 8380416.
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
  Z.eqb ((nth 1 zetas_std 0 * nth 1 zetas_std 0) mod 8380417) 8380416 &&
  forallb (fun i =>
    let w := nth i zetas_std 0 in
    let wl := nth (2 * i) zetas_std 0 in
    let wr := nth (2 * i + 1) zetas_std 0 in
    Z.eqb ((wl * wl) mod 8380417) (w mod 8380417) &&
    Z.eqb ((wr * wr) mod 8380417) ((- w) mod 8380417))
    (seq 1 127).

Lemma check_zeta_tree_squares_true : check_zeta_tree_squares = true.
Proof. vm_compute; reflexivity. Qed.

Lemma zeta_root_sq :
  (nth 1 zetas_std 0 * nth 1 zetas_std 0) mod 8380417 = (-1) mod 8380417.
Proof. vm_compute; reflexivity. Qed.

Lemma zeta_children_sq : forall i : nat,
  (1 <= i < 128)%nat ->
  (nth (2 * i) zetas_std 0 * nth (2 * i) zetas_std 0) mod 8380417 = nth i zetas_std 0 mod 8380417 /\
  (nth (2 * i + 1) zetas_std 0 * nth (2 * i + 1) zetas_std 0) mod 8380417 = (- nth i zetas_std 0) mod 8380417.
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
(* 2. Polynomial Operations, NTT, InvNTT, MultiplyNTT, and Schoolbook Mul    *)
(* ========================================================================= *)

Definition poly_mod_q (p : list Z) : list Z :=
  map (fun x => x mod 8380417) p.

Definition poly_add (a b : list Z) : list Z :=
  map (fun xy => (fst xy + snd xy) mod 8380417) (combine a b).

Definition poly_sub (a b : list Z) : list Z :=
  map (fun xy => (fst xy - snd xy) mod 8380417) (combine a b).

Definition poly_scale (s : Z) (p : list Z) : list Z :=
  map (fun x => (s * x) mod 8380417) p.

Definition multiply_ntts (a b : list Z) : list Z :=
  map (fun xy => (fst xy * snd xy) mod 8380417) (combine a b).

Definition split_plus (L : nat) (w : Z) (p : list Z) : list Z :=
  map (fun xy => (fst xy + w * snd xy) mod 8380417) (combine (firstn L p) (skipn L p)).

Definition split_minus (L : nat) (w : Z) (p : list Z) : list Z :=
  map (fun xy => (fst xy - w * snd xy) mod 8380417) (combine (firstn L p) (skipn L p)).

Definition merge_gs (w_inv : Z) (p0 p1 : list Z) : list Z :=
  map (fun xy => (fst xy + snd xy) mod 8380417) (combine p0 p1) ++
  map (fun xy => (w_inv * (snd xy - fst xy)) mod 8380417) (combine p0 p1).

Fixpoint ntt_rec (depth : nat) (idx : nat) (p : list Z) : list Z :=
  match depth with
  | O => poly_mod_q p
  | S d =>
    let L := Nat.pow 2 d in
    let w := nth idx zetas_std 0 in
    ntt_rec d (2 * idx) (split_plus L w p) ++
    ntt_rec d (2 * idx + 1) (split_minus L w p)
  end.

Definition ntt (p : list Z) : list Z :=
  ntt_rec 8%nat 1%nat p.

Fixpoint invntt_rec (depth : nat) (idx : nat) (p : list Z) : list Z :=
  match depth with
  | O => poly_mod_q p
  | S d =>
    let L := Nat.pow 2 d in
    let w := nth idx zetas_std 0 in
    let q0 := invntt_rec d (2 * idx + 1) (firstn L p) in
    let q1 := invntt_rec d (2 * idx) (skipn L p) in
    merge_gs w q0 q1
  end.

Definition invntt (p : list Z) : list Z :=
  poly_scale f_invntt_std (invntt_rec 8%nat 1%nat p).

Definition sum_Z (xs : list Z) : Z :=
  fold_right Z.add 0 xs.

Definition coeff_term (m : nat) (c : Z) (a b : list Z) (k i : nat) : Z :=
  if Nat.leb i k then nth i a 0 * nth (k - i) b 0
  else c * (nth i a 0 * nth (k + m - i) b 0).

Definition poly_mul_mod_coeff (m : nat) (c : Z) (a b : list Z) (k : nat) : Z :=
  (sum_Z (map (coeff_term m c a b k) (seq 0 m))) mod 8380417.

Definition poly_mul_mod (m : nat) (c : Z) (a b : list Z) : list Z :=
  map (poly_mul_mod_coeff m c a b) (seq 0 m).

Definition poly_mul_schoolbook (a b : list Z) : list Z :=
  poly_mul_mod 256%nat (-1) a b.

(* ========================================================================= *)
(* 3. Basic List & Modular Arithmetic Helpers                                *)
(* ========================================================================= *)

Lemma mod_q_eq : forall a b : Z,
  (a - b) mod 8380417 = 0 -> a mod 8380417 = b mod 8380417.
Proof.
  intros a b H.
  replace a with ((a - b) + b) by ring.
  rewrite <- Zplus_mod_idemp_l, H, Z.add_0_l.
  reflexivity.
Qed.

Lemma mod_q_iff : forall a b : Z,
  a mod 8380417 = b mod 8380417 <-> (a - b) mod 8380417 = 0.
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

Lemma length_multiply_ntts : forall a b, length (multiply_ntts a b) = Nat.min (length a) (length b).
Proof. intros a b; unfold multiply_ntts; rewrite length_map, length_combine; reflexivity. Qed.

Lemma length_split_plus : forall L w p,
  length p = (2 * L)%nat -> length (split_plus L w p) = L.
Proof.
  intros L w p Hp. unfold split_plus.
  rewrite length_map, length_combine, length_firstn, length_skipn. lia.
Qed.

Lemma length_split_minus : forall L w p,
  length p = (2 * L)%nat -> length (split_minus L w p) = L.
Proof.
  intros L w p Hp. unfold split_minus.
  rewrite length_map, length_combine, length_firstn, length_skipn. lia.
Qed.

Lemma length_merge_gs : forall w p0 p1,
  length p0 = length p1 -> length (merge_gs w p0 p1) = (2 * length p0)%nat.
Proof.
  intros w p0 p1 Heq. unfold merge_gs.
  rewrite length_app, !length_map, !length_combine. lia.
Qed.

Lemma length_ntt_rec : forall d idx p,
  length p = Nat.pow 2 d ->
  length (ntt_rec d idx p) = Nat.pow 2 d.
Proof.
  induction d as [| d' IH]; intros idx p Hp.
  - simpl. rewrite length_poly_mod_q. exact Hp.
  - cbn [ntt_rec].
    assert (Hpow : Nat.pow 2 (S d') = (2 * Nat.pow 2 d')%nat) by (simpl; lia).
    rewrite length_app, !IH; [lia | apply length_split_minus; lia | apply length_split_plus; lia].
Qed.

Lemma length_ntt : forall p, length p = 256%nat -> length (ntt p) = 256%nat.
Proof. intros p Hp. unfold ntt. apply (length_ntt_rec 8%nat 1%nat p Hp). Qed.

Lemma length_invntt_rec : forall d idx p,
  length p = Nat.pow 2 d ->
  length (invntt_rec d idx p) = Nat.pow 2 d.
Proof.
  induction d as [| d' IH]; intros idx p Hp.
  - simpl. rewrite length_poly_mod_q. exact Hp.
  - cbn [invntt_rec].
    assert (Hpow : Nat.pow 2 (S d') = (2 * Nat.pow 2 d')%nat) by (simpl; lia).
    rewrite length_merge_gs.
    + rewrite IH; [lia | rewrite length_firstn; lia].
    + rewrite !IH; [reflexivity | rewrite length_skipn; lia | rewrite length_firstn; lia].
Qed.

Lemma length_invntt : forall p, length p = 256%nat -> length (invntt p) = 256%nat.
Proof. intros p Hp. unfold invntt. rewrite length_poly_scale. apply (length_invntt_rec 8%nat 1%nat p Hp). Qed.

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
  (i < length p)%nat -> nth i (poly_mod_q p) 0 = (nth i p 0) mod 8380417.
Proof.
  intros p i Hi. unfold poly_mod_q.
  rewrite (nth_map_lt _ _ _ _ 0 0 i Hi). reflexivity.
Qed.

Lemma nth_poly_add : forall a b i,
  (i < length a)%nat -> (i < length b)%nat ->
  nth i (poly_add a b) 0 = (nth i a 0 + nth i b 0) mod 8380417.
Proof.
  intros a b i Ha Hb. unfold poly_add.
  rewrite (nth_map_lt _ _ _ _ (0, 0) 0 i) by (rewrite length_combine; lia).
  rewrite nth_combine_lt by lia. reflexivity.
Qed.

Lemma nth_poly_sub : forall a b i,
  (i < length a)%nat -> (i < length b)%nat ->
  nth i (poly_sub a b) 0 = (nth i a 0 - nth i b 0) mod 8380417.
Proof.
  intros a b i Ha Hb. unfold poly_sub.
  rewrite (nth_map_lt _ _ _ _ (0, 0) 0 i) by (rewrite length_combine; lia).
  rewrite nth_combine_lt by lia. reflexivity.
Qed.

Lemma nth_poly_scale : forall s p i,
  (i < length p)%nat -> nth i (poly_scale s p) 0 = (s * nth i p 0) mod 8380417.
Proof.
  intros s p i Hi. unfold poly_scale.
  rewrite (nth_map_lt _ _ _ _ 0 0 i Hi). reflexivity.
Qed.

Lemma nth_multiply_ntts : forall a b i,
  (i < length a)%nat -> (i < length b)%nat ->
  nth i (multiply_ntts a b) 0 = (nth i a 0 * nth i b 0) mod 8380417.
Proof.
  intros a b i Ha Hb. unfold multiply_ntts.
  rewrite (nth_map_lt _ _ _ _ (0, 0) 0 i) by (rewrite length_combine; lia).
  rewrite nth_combine_lt by lia. reflexivity.
Qed.

Lemma nth_split_plus : forall L w p i,
  length p = (2 * L)%nat -> (i < L)%nat ->
  nth i (split_plus L w p) 0 = (nth i p 0 + w * nth (L + i) p 0) mod 8380417.
Proof.
  intros L w p i Hp Hi. unfold split_plus.
  rewrite (nth_map_lt _ _ _ _ (0, 0) 0 i) by (rewrite length_combine, length_firstn, length_skipn; lia).
  rewrite nth_combine_lt by (rewrite ?length_firstn, ?length_skipn; lia).
  simpl. rewrite nth_firstn, (proj2 (Nat.ltb_lt i L) Hi), nth_skipn. reflexivity.
Qed.

Lemma nth_split_minus : forall L w p i,
  length p = (2 * L)%nat -> (i < L)%nat ->
  nth i (split_minus L w p) 0 = (nth i p 0 - w * nth (L + i) p 0) mod 8380417.
Proof.
  intros L w p i Hp Hi. unfold split_minus.
  rewrite (nth_map_lt _ _ _ _ (0, 0) 0 i) by (rewrite length_combine, length_firstn, length_skipn; lia).
  rewrite nth_combine_lt by (rewrite ?length_firstn, ?length_skipn; lia).
  simpl. rewrite nth_firstn, (proj2 (Nat.ltb_lt i L) Hi), nth_skipn. reflexivity.
Qed.

Lemma nth_merge_gs_lo : forall w p0 p1 i,
  length p0 = length p1 -> (i < length p0)%nat ->
  nth i (merge_gs w p0 p1) 0 = (nth i p0 0 + nth i p1 0) mod 8380417.
Proof.
  intros w p0 p1 i Heq Hi. unfold merge_gs.
  rewrite app_nth1 by (rewrite length_map, length_combine; lia).
  rewrite (nth_map_lt _ _ _ _ (0, 0) 0 i) by (rewrite length_combine; lia).
  rewrite nth_combine_lt by lia. reflexivity.
Qed.

Lemma nth_merge_gs_hi : forall w p0 p1 i,
  length p0 = length p1 -> (i < length p0)%nat ->
  nth (length p0 + i) (merge_gs w p0 p1) 0 = (w * (nth i p1 0 - nth i p0 0)) mod 8380417.
Proof.
  intros w p0 p1 i Heq Hi. unfold merge_gs.
  rewrite app_nth2 by (rewrite length_map, length_combine; lia).
  replace (length p0 + i - length (map (fun xy : Z * Z => ((fst xy + snd xy) mod 8380417)%Z) (combine p0 p1)))%nat
    with i by (rewrite length_map, length_combine; lia).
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
  intros a1 a2 b1 b2 Hlen. unfold poly_add. rewrite <- map_app. f_equal.
  revert b1 Hlen. induction a1 as [| x xs IH]; intros [| y ys] Hlen; simpl in *; try lia; [reflexivity |].
  f_equal. apply IH. lia.
Qed.

Lemma poly_sub_app : forall a1 a2 b1 b2,
  length a1 = length b1 ->
  poly_sub (a1 ++ a2) (b1 ++ b2) = poly_sub a1 b1 ++ poly_sub a2 b2.
Proof.
  intros a1 a2 b1 b2 Hlen. unfold poly_sub. rewrite <- map_app. f_equal.
  revert b1 Hlen. induction a1 as [| x xs IH]; intros [| y ys] Hlen; simpl in *; try lia; [reflexivity |].
  f_equal. apply IH. lia.
Qed.

Lemma multiply_ntts_app : forall a1 a2 b1 b2,
  length a1 = length b1 ->
  multiply_ntts (a1 ++ a2) (b1 ++ b2) = multiply_ntts a1 b1 ++ multiply_ntts a2 b2.
Proof.
  intros a1 a2 b1 b2 Hlen. unfold multiply_ntts. rewrite <- map_app. f_equal.
  revert b1 Hlen. induction a1 as [| x xs IH]; intros [| y ys] Hlen; simpl in *; try lia; [reflexivity |].
  f_equal. apply IH. lia.
Qed.

Lemma poly_scale_app : forall s a b,
  poly_scale s (a ++ b) = poly_scale s a ++ poly_scale s b.
Proof. intros s a b; unfold poly_scale; apply map_app. Qed.

Lemma poly_scale_scale : forall s1 s2 p,
  poly_scale s1 (poly_scale s2 p) = poly_scale ((s1 * s2) mod 8380417) p.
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

(* ========================================================================= *)
(* 4. Linearity and Bijectivity of FIPS 204 NTT / InvNTT                     *)
(* ========================================================================= *)

Lemma ntt_rec_add_linear : forall d idx a b,
  length a = Nat.pow 2 d ->
  length b = Nat.pow 2 d ->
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
    assert (Hpow : Nat.pow 2 (S d') = (2 * Nat.pow 2 d')%nat) by (simpl; lia).
    set (L := Nat.pow 2 d').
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

Lemma ntt_rec_sub_linear : forall d idx a b,
  length a = Nat.pow 2 d ->
  length b = Nat.pow 2 d ->
  ntt_rec d idx (poly_sub a b) = poly_sub (ntt_rec d idx a) (ntt_rec d idx b).
Proof.
  induction d as [| d' IH]; intros idx a b Ha Hb.
  - simpl. apply list_eq_ext.
    + rewrite length_poly_mod_q, !length_poly_sub, !length_poly_mod_q. lia.
    + intros i Hi. rewrite length_poly_mod_q, length_poly_sub in Hi.
      rewrite nth_poly_mod_q, nth_poly_sub by (rewrite ?length_poly_sub; lia).
      rewrite nth_poly_sub, !nth_poly_mod_q by (rewrite ?length_poly_mod_q; lia).
      rewrite Z.mod_mod by lia.
      rewrite Zminus_mod_idemp_l, Zminus_mod_idemp_r. reflexivity.
  - cbn [ntt_rec].
    assert (Hpow : Nat.pow 2 (S d') = (2 * Nat.pow 2 d')%nat) by (simpl; lia).
    set (L := Nat.pow 2 d').
    set (w := nth idx zetas_std 0).
    assert (Hsp : split_plus L w (poly_sub a b) = poly_sub (split_plus L w a) (split_plus L w b)).
    { apply list_eq_ext.
      - rewrite length_split_plus, length_poly_sub, !length_split_plus by (rewrite ?length_poly_sub; lia). lia.
      - intros i Hi. rewrite length_split_plus in Hi by (rewrite length_poly_sub; lia).
        rewrite nth_split_plus by (rewrite ?length_poly_sub; lia).
        rewrite !nth_poly_sub by (rewrite ?length_split_plus; lia).
        rewrite !nth_split_plus by lia.
        rewrite <- Zplus_mod_idemp_r, Zmult_mod_idemp_r, Zplus_mod_idemp_r, Zplus_mod_idemp_l.
        rewrite Zminus_mod_idemp_l, Zminus_mod_idemp_r.
        apply mod_q_iff.
        replace (nth i a 0 - nth i b 0 + w * (nth (L + i) a 0 - nth (L + i) b 0) -
                 (nth i a 0 + w * nth (L + i) a 0 - (nth i b 0 + w * nth (L + i) b 0))) with 0 by ring.
        reflexivity. }
    assert (Hsm : split_minus L w (poly_sub a b) = poly_sub (split_minus L w a) (split_minus L w b)).
    { apply list_eq_ext.
      - rewrite length_split_minus, length_poly_sub, !length_split_minus by (rewrite ?length_poly_sub; lia). lia.
      - intros i Hi. rewrite length_split_minus in Hi by (rewrite length_poly_sub; lia).
        rewrite nth_split_minus by (rewrite ?length_poly_sub; lia).
        rewrite !nth_poly_sub by (rewrite ?length_split_minus; lia).
        rewrite !nth_split_minus by lia.
        rewrite <- Zminus_mod_idemp_r, Zmult_mod_idemp_r, Zminus_mod_idemp_r, Zminus_mod_idemp_l.
        rewrite Zminus_mod_idemp_l, Zminus_mod_idemp_r.
        apply mod_q_iff.
        replace (nth i a 0 - nth i b 0 - w * (nth (L + i) a 0 - nth (L + i) b 0) -
                 (nth i a 0 - w * nth (L + i) a 0 - (nth i b 0 - w * nth (L + i) b 0))) with 0 by ring.
        reflexivity. }
    rewrite Hsp, Hsm.
    rewrite !IH by (first [apply length_split_plus | apply length_split_minus]; lia).
    rewrite poly_sub_app; [reflexivity |].
    rewrite !length_ntt_rec by (apply length_split_plus; lia). reflexivity.
Qed.

Lemma ntt_sub_linear : forall a b : list Z,
  length a = 256%nat ->
  length b = 256%nat ->
  ntt (poly_sub a b) = poly_sub (ntt a) (ntt b).
Proof.
  intros a b Ha Hb. unfold ntt.
  apply ntt_rec_sub_linear; exact Ha || exact Hb.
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
      rewrite <- (Zmult_mod_idemp_r _ w 8380417), Zminus_mod_idemp_l, Zminus_mod_idemp_r, !Zmult_mod_idemp_r.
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
  length p = Nat.pow 2 d ->
  ntt_rec d idx (poly_scale s p) = poly_scale s (ntt_rec d idx p).
Proof.
  induction d as [| d' IH]; intros idx s p Hp.
  - simpl. apply list_eq_ext; [rewrite length_poly_mod_q, !length_poly_scale, length_poly_mod_q; reflexivity |].
    intros i Hi. rewrite length_poly_mod_q, length_poly_scale in Hi.
    rewrite nth_poly_mod_q, !nth_poly_scale, nth_poly_mod_q by (rewrite ?length_poly_scale, ?length_poly_mod_q; lia).
    rewrite Z.mod_mod, Zmult_mod_idemp_r by lia. reflexivity.
  - cbn [ntt_rec].
    assert (Hpow : Nat.pow 2 (S d') = (2 * Nat.pow 2 d')%nat) by (simpl; lia).
    rewrite split_plus_scale, split_minus_scale by lia.
    rewrite !IH by (first [apply length_split_plus | apply length_split_minus]; lia).
    rewrite poly_scale_app. reflexivity.
Qed.

Lemma merge_gs_split_id : forall L w w_inv p,
  length p = (2 * L)%nat ->
  (w * w_inv) mod 8380417 = 8380416 ->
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
      rewrite <- (Zmult_mod_idemp_r _ w_inv 8380417), Zminus_mod_idemp_l, Zminus_mod_idemp_r, Zmult_mod_idemp_r.
      replace (w_inv * (nth (i - L) p 0 - w * nth (L + (i - L)) p 0 - (nth (i - L) p 0 + w * nth (L + (i - L)) p 0)))
        with ((-2) * (w * w_inv) * nth (L + (i - L)) p 0) by ring.
      rewrite <- Zmult_mod_idemp_l.
      rewrite <- (Zmult_mod_idemp_r (w * w_inv) (-2) 8380417), Hww, Zmult_mod_idemp_l.
      apply mod_q_iff.
      replace ((-2) * 8380416 * nth (L + (i - L)) p 0 - 2 * nth (L + (i - L)) p 0)
        with ((-2 * nth (L + (i - L)) p 0) * 8380417) by ring.
      apply Z_mod_mult.
Qed.

Lemma split_merge_gs_id : forall L w w_inv p0 p1,
  length p0 = L -> length p1 = L ->
  (w * w_inv) mod 8380417 = 8380416 ->
  split_plus L w (merge_gs w_inv p0 p1) = poly_scale 2 p0 /\
  split_minus L w (merge_gs w_inv p0 p1) = poly_scale 2 p1.
Proof.
  intros L w w_inv p0 p1 Hp0 Hp1 Hww.
  assert (Hmlen : length (merge_gs w_inv p0 p1) = (2 * L)%nat) by (rewrite length_merge_gs; lia).
  split; apply list_eq_ext.
  - rewrite length_split_plus, length_poly_scale; lia.
  - intros i Hi. rewrite length_split_plus in Hi by exact Hmlen.
    rewrite nth_split_plus, nth_poly_scale, nth_merge_gs_lo by lia.
    rewrite <- Hp0 at 1. rewrite nth_merge_gs_hi by lia.
    rewrite <- Zplus_mod_idemp_r, Zmult_mod_idemp_r, Zplus_mod_idemp_r, Zplus_mod_idemp_l.
    replace (nth i p0 0 + nth i p1 0 + w * (w_inv * (nth i p1 0 - nth i p0 0)))
      with (nth i p0 0 + nth i p1 0 + (w * w_inv) * (nth i p1 0 - nth i p0 0)) by ring.
    rewrite <- Zplus_mod_idemp_r, <- Zmult_mod_idemp_l, Hww, Zplus_mod_idemp_r.
    apply mod_q_iff.
    replace (nth i p0 0 + nth i p1 0 + 8380416 * (nth i p1 0 - nth i p0 0) - 2 * nth i p0 0)
      with ((nth i p1 0 - nth i p0 0) * 8380417) by ring.
    apply Z_mod_mult.
  - rewrite length_split_minus, length_poly_scale; lia.
  - intros i Hi. rewrite length_split_minus in Hi by exact Hmlen.
    rewrite nth_split_minus, nth_poly_scale, nth_merge_gs_lo by lia.
    rewrite <- Hp0 at 1. rewrite nth_merge_gs_hi by lia.
    rewrite <- Zminus_mod_idemp_r, Zmult_mod_idemp_r, Zminus_mod_idemp_r, Zminus_mod_idemp_l.
    replace (nth i p0 0 + nth i p1 0 - w * (w_inv * (nth i p1 0 - nth i p0 0)))
      with (nth i p0 0 + nth i p1 0 - (w * w_inv) * (nth i p1 0 - nth i p0 0)) by ring.
    rewrite <- Zminus_mod_idemp_r, <- Zmult_mod_idemp_l, Hww, Zminus_mod_idemp_r.
    apply mod_q_iff.
    replace (nth i p0 0 + nth i p1 0 - 8380416 * (nth i p1 0 - nth i p0 0) - 2 * nth i p1 0)
      with ((nth i p0 0 - nth i p1 0) * 8380417) by ring.
    apply Z_mod_mult.
Qed.

Lemma invntt_ntt_rec_id : forall d s b p,
  (d + s = 8)%nat ->
  (b < Nat.pow 2 s)%nat ->
  length p = Nat.pow 2 d ->
  invntt_rec d (2 * Nat.pow 2 s - 1 - b) (ntt_rec d (Nat.pow 2 s + b) p) =
    poly_scale (Z.pow 2 (Z.of_nat d)) p.
Proof.
  induction d as [| d' IH]; intros s b p Hds Hb Hp.
  - simpl. rewrite poly_mod_q_idemp, poly_scale_1. reflexivity.
  - cbn [ntt_rec]. cbn [invntt_rec].
    assert (Hpow : Nat.pow 2 (S d') = (2 * Nat.pow 2 d')%nat) by (simpl; lia).
    set (L := Nat.pow 2 d').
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
    replace ((2 ^ Z.of_nat d' * 2) mod 8380417) with (2 ^ Z.of_nat (S d')).
    + reflexivity.
    + rewrite Nat2Z.inj_succ, Z.pow_succ_r, Z.mul_comm by lia.
      symmetry. apply Z.mod_small.
      assert (Hd' : (d' <= 7)%nat) by lia.
      assert (Hle : 2 ^ Z.of_nat d' <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia).
      assert (Hpos : 0 < 2 ^ Z.of_nat d') by (apply Z.pow_pos_nonneg; lia).
      change (2 ^ 7) with 128 in Hle. lia.
Qed.

Lemma ntt_invntt_rec_id : forall d s b p,
  (d + s = 8)%nat ->
  (b < Nat.pow 2 s)%nat ->
  length p = Nat.pow 2 d ->
  ntt_rec d (Nat.pow 2 s + b) (invntt_rec d (2 * Nat.pow 2 s - 1 - b) p) =
    poly_scale (Z.pow 2 (Z.of_nat d)) p.
Proof.
  induction d as [| d' IH]; intros s b p Hds Hb Hp.
  - simpl. rewrite poly_mod_q_idemp, poly_scale_1. reflexivity.
  - cbn [invntt_rec]. cbn [ntt_rec].
    assert (Hpow : Nat.pow 2 (S d') = (2 * Nat.pow 2 d')%nat) by (simpl; lia).
    set (L := Nat.pow 2 d').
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
    replace ((2 * 2 ^ Z.of_nat d') mod 8380417) with (2 ^ Z.of_nat (S d')).
    + reflexivity.
    + rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      symmetry. apply Z.mod_small.
      assert (Hd' : (d' <= 7)%nat) by lia.
      assert (Hle : 2 ^ Z.of_nat d' <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia).
      assert (Hpos : 0 < 2 ^ Z.of_nat d') by (apply Z.pow_pos_nonneg; lia).
      change (2 ^ 7) with 128 in Hle. lia.
Qed.

Theorem invntt_ntt_id : forall p : list Z,
  length p = 256%nat ->
  invntt (ntt p) = poly_mod_q p.
Proof.
  intros p Hp.
  unfold invntt, ntt.
  pose proof (invntt_ntt_rec_id 8%nat 0%nat 0%nat p ltac:(lia) ltac:(simpl; lia) Hp) as Hrec.
  cbn [Nat.pow Nat.mul Nat.add Nat.sub] in Hrec.
  rewrite Hrec, poly_scale_scale.
  change ((f_invntt_std * 2 ^ Z.of_nat 8) mod 8380417) with 1.
  apply poly_scale_1.
Qed.

Theorem ntt_invntt_id : forall p : list Z,
  length p = 256%nat ->
  ntt (invntt p) = poly_mod_q p.
Proof.
  intros p Hp.
  unfold invntt, ntt.
  rewrite ntt_rec_scale by (apply length_invntt_rec; exact Hp).
  pose proof (ntt_invntt_rec_id 8%nat 0%nat 0%nat p ltac:(lia) ltac:(simpl; lia) Hp) as Hrec.
  cbn [Nat.pow Nat.mul Nat.add Nat.sub] in Hrec.
  rewrite Hrec, poly_scale_scale.
  change ((f_invntt_std * 2 ^ Z.of_nat 8) mod 8380417) with 1.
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
  (forall x, In x xs -> f x mod 8380417 = g x mod 8380417) ->
  sum_Z (map f xs) mod 8380417 = sum_Z (map g xs) mod 8380417.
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
  rewrite IH, (IH 1%nat), map_map.
  apply map_ext; intros j; lia.
Qed.

Lemma poly_mul_mod_c_congr : forall m c1 c2 a b,
  c1 mod 8380417 = c2 mod 8380417 ->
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
      change 0 with (0 mod 8380417). f_equal. ring.
    + apply Nat.leb_gt in Hjk.
      assert (HLj_gt_Lk : Nat.leb (L + j) (L + k) = false) by (apply Nat.leb_gt; lia).
      rewrite HLj_gt_Lk.
      rewrite !nth_split_plus by lia.
      rewrite <- (Zmult_mod_idemp_r _ w 8380417).
      rewrite Zmult_mod_idemp_l.
      rewrite (Zmult_mod_idemp_r _ (nth j a 0 + w * nth (L + j) a 0) 8380417).
      rewrite Zmult_mod_idemp_r.
      replace (k + (L + L) - j)%nat with (L + (k + L - j))%nat by lia.
      replace (k + (L + L) - (L + j))%nat with (k + L - j)%nat by lia.
      replace (L + k - j)%nat with (k + L - j)%nat by lia.
      replace (L + k + (L + L) - (L + j))%nat with (L + (k + L - j))%nat by lia.
      apply mod_q_iff.
      change 0 with (0 mod 8380417). f_equal. ring.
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

Lemma poly_mul_mod_1 : forall c a0 b0,
  poly_mul_mod 1%nat c [a0] [b0] = [ (a0 * b0) mod 8380417 ].
Proof.
  intros c a0 b0.
  unfold poly_mul_mod, poly_mul_mod_coeff, coeff_term, sum_Z. simpl.
  rewrite Z.add_0_r. reflexivity.
Qed.

Lemma ntt_rec_mul_hom : forall d idx c a b,
  (d <= 8)%nat ->
  ((d >= 1)%nat -> (Nat.pow 2 (8 - d) <= idx < Nat.pow 2 (9 - d))%nat /\
                   (nth idx zetas_std 0 * nth idx zetas_std 0) mod 8380417 = c mod 8380417) ->
  length a = Nat.pow 2 d ->
  length b = Nat.pow 2 d ->
  ntt_rec d idx (poly_mul_mod (Nat.pow 2 d) c a b) =
    multiply_ntts (ntt_rec d idx a) (ntt_rec d idx b).
Proof.
  induction d as [| d' IH]; intros idx c a b Hd Hidx Ha Hb.
  - (* d = 0: length 1 pointwise product *)
    cbn [Nat.pow ntt_rec] in Ha, Hb |- *.
    destruct a as [| a0 [| ? ?]]; simpl in Ha; try lia.
    destruct b as [| b0 [| ? ?]]; simpl in Hb; try lia.
    rewrite poly_mul_mod_1.
    unfold poly_mod_q, multiply_ntts. simpl.
    rewrite Z.mod_mod, Zmult_mod_idemp_l, Zmult_mod_idemp_r by lia.
    reflexivity.
  - (* d = S d' >= 1 *)
    destruct (Hidx ltac:(lia)) as [Hidx_rng Hsq].
    cbn [ntt_rec].
    assert (Hpow : Nat.pow 2 (S d') = (2 * Nat.pow 2 d')%nat) by (simpl; lia).
    set (L := Nat.pow 2 d').
    set (w := nth idx zetas_std 0).
    assert (Hlen_a : length a = (2 * L)%nat) by (unfold L; lia).
    assert (Hlen_b : length b = (2 * L)%nat) by (unfold L; lia).
    rewrite (poly_mul_mod_c_congr (Nat.pow 2 (S d')) c (w * w) a b) by (symmetry; exact Hsq).
    rewrite Hpow. fold L.
    rewrite split_plus_mul_hom, split_minus_mul_hom by assumption.
    assert (Hla : length (ntt_rec d' (2 * idx) (split_plus L w a)) = L).
    { apply length_ntt_rec, length_split_plus; exact Hlen_a. }
    assert (Hlb : length (ntt_rec d' (2 * idx) (split_plus L w b)) = L).
    { apply length_ntt_rec, length_split_plus; exact Hlen_b. }
    rewrite multiply_ntts_app by lia.
    f_equal.
    + apply IH; [lia | | apply length_split_plus; exact Hlen_a | apply length_split_plus; exact Hlen_b].
      intros Hd'1.
      assert (Hidx_lt128 : (1 <= idx < 128)%nat).
      { assert (Hge1 : (1 <= Nat.pow 2 (8 - S d'))%nat) by (apply Nat.pow_le_mono_r with (b := 0%nat); lia).
        assert (Hle128 : (Nat.pow 2 (9 - S d') <= Nat.pow 2 7)%nat) by (apply Nat.pow_le_mono_r; lia).
        change (Nat.pow 2 7) with 128%nat in Hle128. lia. }
      assert (Hpow_8 : Nat.pow 2 (8 - d') = (2 * Nat.pow 2 (8 - S d'))%nat).
      { replace (8 - d')%nat with (S (8 - S d'))%nat by lia. simpl; lia. }
      assert (Hpow_9 : Nat.pow 2 (9 - d') = (2 * Nat.pow 2 (9 - S d'))%nat).
      { replace (9 - d')%nat with (S (9 - S d'))%nat by lia. simpl; lia. }
      destruct (zeta_children_sq idx Hidx_lt128) as [Hsql _].
      split; [lia | exact Hsql].
    + apply IH; [lia | | apply length_split_minus; exact Hlen_a | apply length_split_minus; exact Hlen_b].
      intros Hd'1.
      assert (Hidx_lt128 : (1 <= idx < 128)%nat).
      { assert (Hge1 : (1 <= Nat.pow 2 (8 - S d'))%nat) by (apply Nat.pow_le_mono_r with (b := 0%nat); lia).
        assert (Hle128 : (Nat.pow 2 (9 - S d') <= Nat.pow 2 7)%nat) by (apply Nat.pow_le_mono_r; lia).
        change (Nat.pow 2 7) with 128%nat in Hle128. lia. }
      assert (Hpow_8 : Nat.pow 2 (8 - d') = (2 * Nat.pow 2 (8 - S d'))%nat).
      { replace (8 - d')%nat with (S (8 - S d'))%nat by lia. simpl; lia. }
      assert (Hpow_9 : Nat.pow 2 (9 - d') = (2 * Nat.pow 2 (9 - S d'))%nat).
      { replace (9 - d')%nat with (S (9 - S d'))%nat by lia. simpl; lia. }
      destruct (zeta_children_sq idx Hidx_lt128) as [_ Hsqr].
      split; [lia | exact Hsqr].
Qed.

Lemma ntt_poly_mul_eq_multiply_ntts : forall a b : list Z,
  length a = 256%nat ->
  length b = 256%nat ->
  ntt (poly_mul_schoolbook a b) = multiply_ntts (ntt a) (ntt b).
Proof.
  intros a b Ha Hb.
  unfold ntt, poly_mul_schoolbook.
  change 256%nat with (Nat.pow 2 8).
  apply (ntt_rec_mul_hom 8%nat 1%nat (-1) a b); try lia; try assumption.
  intros _. split; [simpl; lia | exact zeta_root_sq].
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
(* 6. C99 Signed int32 Montgomery NTT/InvNTT Overflow Freedom & Equivalence  *)
(* ========================================================================= *)

Definition split_mont_plus (L : nat) (w_m : Z) (p : list Z) : list Z :=
  map (fun xy => reduce32 (fst xy + fqmul w_m (snd xy))) (combine (firstn L p) (skipn L p)).

Definition split_mont_minus (L : nat) (w_m : Z) (p : list Z) : list Z :=
  map (fun xy => reduce32 (fst xy - fqmul w_m (snd xy))) (combine (firstn L p) (skipn L p)).

Fixpoint ntt_mont_rec (depth : nat) (idx : nat) (p : list Z) : list Z :=
  match depth with
  | O => p
  | S d =>
    let L := Nat.pow 2 d in
    let w_m := nth idx zetas_mont 0 in
    ntt_mont_rec d (2 * idx) (split_mont_plus L w_m p) ++
    ntt_mont_rec d (2 * idx + 1) (split_mont_minus L w_m p)
  end.

Definition ntt_mont (p : list Z) : list Z :=
  ntt_mont_rec 8%nat 1%nat p.

Definition multiply_ntts_mont (a b : list Z) : list Z :=
  map (fun xy => fqmul (fqmul (fst xy) (snd xy)) mont_r2_mod_q) (combine a b).

Definition merge_gs_mont (w_m : Z) (p0 p1 : list Z) : list Z :=
  map (fun xy => reduce32 (fst xy + snd xy)) (combine p0 p1) ++
  map (fun xy => fqmul w_m (snd xy - fst xy)) (combine p0 p1).

Fixpoint invntt_mont_rec (depth : nat) (idx : nat) (p : list Z) : list Z :=
  match depth with
  | O => p
  | S d =>
    let L := Nat.pow 2 d in
    let w_m := nth idx zetas_mont 0 in
    let q0 := invntt_mont_rec d (2 * idx + 1) (firstn L p) in
    let q1 := invntt_mont_rec d (2 * idx) (skipn L p) in
    merge_gs_mont w_m q0 q1
  end.

Definition invntt_mont (p : list Z) : list Z :=
  map (fun x => fqmul x f_invntt_mont) (invntt_mont_rec 8%nat 1%nat p).

(** Safety predicate: every intermediate int32_t addition/subtraction stays in [-2^31, 2^31 - 1]
    and every Montgomery product stays in [-q * 2^31, q * (2^31 - 1)]. *)
Fixpoint ntt_mont_safe (depth : nat) (idx : nat) (p : list Z) : Prop :=
  match depth with
  | O => Forall (fun x => -2147483648 <= x <= 2147483647) p
  | S d =>
    let L := Nat.pow 2 d in
    let w_m := nth idx zetas_mont 0 in
    Forall (fun xy =>
      -8380417 * 2147483648 <= w_m * snd xy <= 8380417 * 2147483647 /\
      -2147483648 <= fst xy + fqmul w_m (snd xy) <= 2147483647 /\
      -2147483648 <= fst xy - fqmul w_m (snd xy) <= 2147483647)
      (combine (firstn L p) (skipn L p)) /\
    ntt_mont_safe d (2 * idx) (split_mont_plus L w_m p) /\
    ntt_mont_safe d (2 * idx + 1) (split_mont_minus L w_m p)
  end.

Fixpoint invntt_mont_safe (depth : nat) (idx : nat) (p : list Z) : Prop :=
  match depth with
  | O => Forall (fun x => -8380416 <= x <= 8380416) p
  | S d =>
    let L := Nat.pow 2 d in
    let w_m := nth idx zetas_mont 0 in
    let q0 := invntt_mont_rec d (2 * idx + 1) (firstn L p) in
    let q1 := invntt_mont_rec d (2 * idx) (skipn L p) in
    invntt_mont_safe d (2 * idx + 1) (firstn L p) /\
    invntt_mont_safe d (2 * idx) (skipn L p) /\
    Forall (fun xy =>
      -2147483648 <= fst xy + snd xy <= 2147483647 /\
      -2147483648 <= snd xy - fst xy <= 2147483647 /\
      -8380417 * 2147483648 <= w_m * (snd xy - fst xy) <= 8380417 * 2147483647)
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

Lemma ntt_mont_rec_bounds : forall d idx p,
  ((idx + 1) * Nat.pow 2 d <= 512)%nat ->
  Forall (fun x => -8380416 <= x <= 8380416) p ->
  ntt_mont_safe d idx p /\
  Forall (fun x => -8380416 <= x <= 8380416) (ntt_mont_rec d idx p) /\
  ((1 <= d)%nat -> Forall (fun x => -6291200 <= x <= 6291199) (ntt_mont_rec d idx p)).
Proof.
  induction d as [| d' IH]; intros idx p Hidx Hp.
  - simpl in *. repeat split; [eapply Forall_impl; [| exact Hp]; intros x Hx; cbv beta in Hx; lia | exact Hp | intros; lia].
  - cbn [ntt_mont_safe]. cbn [ntt_mont_rec].
    set (L := Nat.pow 2 d').
    set (w_m := nth idx zetas_mont 0).
    assert (Hpow_d : Nat.pow 2 (S d') = (2 * Nat.pow 2 d')%nat) by (simpl; lia).
    assert (Hpos_d' : (1 <= Nat.pow 2 d')%nat) by (apply Nat.pow_le_mono_r with (b := 0%nat); lia).
    assert (Hidx_lt : (idx < 256)%nat) by nia.
    destruct (proj2 zetas_mont_spec idx Hidx_lt) as [Hw_rng _].
    unfold mldsa_half_q in Hw_rng.
    fold w_m in Hw_rng.
    assert (Hcomb : Forall (fun xy => -8380416 <= fst xy <= 8380416 /\ -8380416 <= snd xy <= 8380416)
                           (combine (firstn L p) (skipn L p))).
    { apply (Forall_combine Z Z (fun x => -8380416 <= x <= 8380416) (fun x => -8380416 <= x <= 8380416));
      [apply Forall_firstn | apply Forall_skipn]; exact Hp. }
    assert (Hstep_safe : Forall (fun xy =>
      -8380417 * 2147483648 <= w_m * snd xy <= 8380417 * 2147483647 /\
      -2147483648 <= fst xy + fqmul w_m (snd xy) <= 2147483647 /\
      -2147483648 <= fst xy - fqmul w_m (snd xy) <= 2147483647)
      (combine (firstn L p) (skipn L p))).
    { eapply Forall_impl; [| exact Hcomb].
      intros [x y] [Hx Hy]. simpl in *.
      assert (Hprod : -mldsa_q * (mont_r / 2) <= w_m * y <= mldsa_q * (mont_r / 2 - 1))
        by (unfold mldsa_q, mont_r; change (4294967296 / 2) with 2147483648; nia).
      pose proof (mont_reduce_bound (w_m * y) Hprod) as Hmr.
      unfold mldsa_q, fqmul in *. nia. }
    assert (Hp_plus_r : Forall (fun x => -6291200 <= x <= 6291199) (split_mont_plus L w_m p)).
    { unfold split_mont_plus. rewrite Forall_map.
      eapply Forall_impl; [| exact Hcomb].
      intros [x y] [Hx Hy]. simpl in *.
      assert (Hprod : -mldsa_q * (mont_r / 2) <= w_m * y <= mldsa_q * (mont_r / 2 - 1))
        by (unfold mldsa_q, mont_r; change (4294967296 / 2) with 2147483648; nia).
      pose proof (mont_reduce_bound (w_m * y) Hprod) as Hmr.
      unfold mldsa_q, fqmul in *.
      apply reduce32_bound. lia. }
    assert (Hp_minus_r : Forall (fun x => -6291200 <= x <= 6291199) (split_mont_minus L w_m p)).
    { unfold split_mont_minus. rewrite Forall_map.
      eapply Forall_impl; [| exact Hcomb].
      intros [x y] [Hx Hy]. simpl in *.
      assert (Hprod : -mldsa_q * (mont_r / 2) <= w_m * y <= mldsa_q * (mont_r / 2 - 1))
        by (unfold mldsa_q, mont_r; change (4294967296 / 2) with 2147483648; nia).
      pose proof (mont_reduce_bound (w_m * y) Hprod) as Hmr.
      unfold mldsa_q, fqmul in *.
      apply reduce32_bound. lia. }
    assert (Hp_plus : Forall (fun x => -8380416 <= x <= 8380416) (split_mont_plus L w_m p))
      by (eapply Forall_impl; [| exact Hp_plus_r]; intros x Hx; cbv beta in Hx; lia).
    assert (Hp_minus : Forall (fun x => -8380416 <= x <= 8380416) (split_mont_minus L w_m p))
      by (eapply Forall_impl; [| exact Hp_minus_r]; intros x Hx; cbv beta in Hx; lia).
    destruct (IH (2 * idx)%nat (split_mont_plus L w_m p) ltac:(nia) Hp_plus) as [Hs1 [Hb1 Hr1]].
    destruct (IH (2 * idx + 1)%nat (split_mont_minus L w_m p) ltac:(nia) Hp_minus) as [Hs2 [Hb2 Hr2]].
    split; [split; [exact Hstep_safe | split; [exact Hs1 | exact Hs2]] |].
    split; [apply Forall_app; split; assumption |].
    intros _. destruct d' as [| d''].
    + simpl. apply Forall_app; split; assumption.
    + apply Forall_app; split; [apply Hr1; lia | apply Hr2; lia].
Qed.

Lemma invntt_mont_rec_bounds : forall d idx p,
  ((idx + 1) * Nat.pow 2 d <= 512)%nat ->
  Forall (fun x => -8380416 <= x <= 8380416) p ->
  invntt_mont_safe d idx p /\
  Forall (fun x => -8380416 <= x <= 8380416) (invntt_mont_rec d idx p).
Proof.
  induction d as [| d' IH]; intros idx p Hidx Hp.
  - simpl. split; exact Hp.
  - cbn [invntt_mont_safe]. cbn [invntt_mont_rec].
    set (L := Nat.pow 2 d').
    set (w_m := nth idx zetas_mont 0).
    assert (Hpow_d : Nat.pow 2 (S d') = (2 * Nat.pow 2 d')%nat) by (simpl; lia).
    assert (Hpos_d' : (1 <= Nat.pow 2 d')%nat) by (apply Nat.pow_le_mono_r with (b := 0%nat); lia).
    assert (Hidx_lt : (idx < 256)%nat) by nia.
    destruct (proj2 zetas_mont_spec idx Hidx_lt) as [Hw_rng _].
    unfold mldsa_half_q in Hw_rng.
    fold w_m in Hw_rng.
    destruct (IH (2 * idx + 1)%nat (firstn L p) ltac:(nia) (Forall_firstn _ _ L p Hp)) as [Hs0 Hb0].
    destruct (IH (2 * idx)%nat (skipn L p) ltac:(nia) (Forall_skipn _ _ L p Hp)) as [Hs1 Hb1].
    assert (Hcomb : Forall (fun xy => -8380416 <= fst xy <= 8380416 /\ -8380416 <= snd xy <= 8380416)
                           (combine (invntt_mont_rec d' (2 * idx + 1) (firstn L p))
                                    (invntt_mont_rec d' (2 * idx) (skipn L p)))).
    { apply (Forall_combine Z Z (fun x => -8380416 <= x <= 8380416) (fun x => -8380416 <= x <= 8380416));
      assumption. }
    split.
    + split; [exact Hs0 | split; [exact Hs1 |]].
      eapply Forall_impl; [| exact Hcomb].
      intros [x y] [Hx Hy]. simpl in *. nia.
    + unfold merge_gs_mont. apply Forall_app; split; rewrite Forall_map.
      * eapply Forall_impl; [| exact Hcomb]. intros [x y] [Hx Hy]; simpl in *.
        pose proof (reduce32_bound (x + y) ltac:(lia)) as Hbr. lia.
      * eapply Forall_impl; [| exact Hcomb]. intros [x y] [Hx Hy]; simpl in *.
        pose proof (mont_reduce_bound (w_m * (y - x)) ltac:(unfold mldsa_q, mont_r; change (4294967296 / 2) with 2147483648; nia)) as Hmr.
        unfold mldsa_q, fqmul in *. lia.
Qed.

Theorem ntt_c_bounds_no_int32_overflow : forall p : list Z,
  Forall (fun x => -(mldsa_q - 1) <= x <= mldsa_q - 1) p ->
  ntt_mont_safe 8%nat 1%nat p /\
  Forall (fun x => -6291200 <= x <= 6291199) (ntt_mont p) /\
  invntt_mont_safe 8%nat 1%nat p /\
  Forall (fun x => -(mldsa_q - 1) <= x <= mldsa_q - 1) (invntt_mont p).
Proof.
  intros p Hp.
  unfold mldsa_q in *.
  destruct (ntt_mont_rec_bounds 8%nat 1%nat p ltac:(simpl; lia) Hp)
    as [Hntt_s [_ Hntt_r]].
  destruct (invntt_mont_rec_bounds 8%nat 1%nat p ltac:(simpl; lia) Hp)
    as [Hinv_s Hinv_b].
  split; [exact Hntt_s |].
  split; [unfold ntt_mont; apply Hntt_r; lia |].
  split; [exact Hinv_s |].
  unfold invntt_mont, f_invntt_mont. rewrite Forall_map.
  eapply Forall_impl; [| exact Hinv_b].
  intros x Hx. simpl in Hx. unfold fqmul.
  pose proof (mont_reduce_bound (x * 16382) ltac:(unfold mldsa_q, mont_r; change (4294967296 / 2) with 2147483648; lia)) as Hmr.
  unfold mldsa_q in Hmr. lia.
Qed.

Lemma fqmul_zeta_mont_mod_q : forall idx x : Z,
  forall i : nat, (i < 256)%nat ->
  idx = nth i zetas_mont 0 ->
  (fqmul idx x - nth i zetas_std 0 * x) mod 8380417 = 0.
Proof.
  intros zm x i Hi ->.
  destruct (proj2 zetas_mont_spec i Hi) as [_ Hmz].
  unfold mont_r, mldsa_q in Hmz.
  unfold fqmul.
  pose proof (mont_reduce_congr_rinv (nth i zetas_mont 0 * x)) as Hmr.
  unfold mldsa_q in Hmr.
  apply mod_q_iff.
  rewrite (mod_q_eq _ _ Hmr).
  unfold mont_rinv_mod_q.
  replace (nth i zetas_mont 0 * x * 8265825) with ((nth i zetas_mont 0 * 8265825) * x) by ring.
  rewrite <- Zmult_mod_idemp_l.
  assert (Hz : (nth i zetas_mont 0 * 8265825) mod 8380417 = nth i zetas_std 0 mod 8380417).
  { apply mod_q_iff.
    replace (nth i zetas_mont 0 * 8265825 - nth i zetas_std 0)
      with ((nth i zetas_mont 0 - nth i zetas_std 0 * 4294967296) * 8265825 +
            (nth i zetas_std 0 * 4236238847) * 8380417) by ring.
    rewrite Z_mod_plus_full, <- Zmult_mod_idemp_l, Hmz, Z.mul_0_l. reflexivity. }
  rewrite Hz, Zmult_mod_idemp_l. reflexivity.
Qed.

Lemma ntt_mont_rec_equiv : forall d idx p q,
  ((idx + 1) * Nat.pow 2 d <= 512)%nat ->
  length p = Nat.pow 2 d ->
  poly_mod_q p = poly_mod_q q ->
  poly_mod_q (ntt_mont_rec d idx p) = ntt_rec d idx q.
Proof.
  induction d as [| d' IH]; intros idx p q Hidx Hp Heq.
  - simpl. exact Heq.
  - cbn [ntt_mont_rec]. cbn [ntt_rec].
    assert (Hpow_d : Nat.pow 2 (S d') = (2 * Nat.pow 2 d')%nat) by (simpl; lia).
    assert (Hpos_d' : (1 <= Nat.pow 2 d')%nat) by (apply Nat.pow_le_mono_r with (b := 0%nat); lia).
    assert (Hidx_lt : (idx < 256)%nat) by nia.
    set (L := Nat.pow 2 d').
    assert (Hq : length q = (2 * L)%nat).
    { pose proof (f_equal (@length Z) Heq) as Hl.
      rewrite !length_poly_mod_q in Hl. lia. }
    assert (Hpq_nth : forall j, (j < 2 * L)%nat -> nth j p 0 mod 8380417 = nth j q 0 mod 8380417).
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
        rewrite (mod_q_eq _ _ (reduce32_mod_q _)).
        rewrite <- Zplus_mod_idemp_l, <- Zplus_mod_idemp_r.
        rewrite (Hpq_nth j ltac:(lia)).
        rewrite (mod_q_eq _ _ (fqmul_zeta_mont_mod_q _ _ idx Hidx_lt eq_refl)).
        rewrite <- Zmult_mod_idemp_r, (Hpq_nth (L + j)%nat ltac:(lia)), Zmult_mod_idemp_r.
        rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r, Zmod_mod. reflexivity.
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
        rewrite (mod_q_eq _ _ (reduce32_mod_q _)).
        rewrite <- Zminus_mod_idemp_l, <- Zminus_mod_idemp_r.
        rewrite (Hpq_nth j ltac:(lia)).
        rewrite (mod_q_eq _ _ (fqmul_zeta_mont_mod_q _ _ idx Hidx_lt eq_refl)).
        rewrite <- Zmult_mod_idemp_r, (Hpq_nth (L + j)%nat ltac:(lia)), Zmult_mod_idemp_r.
        rewrite Zminus_mod_idemp_l, Zminus_mod_idemp_r, Zmod_mod. reflexivity.
Qed.

Theorem ntt_mont_equiv_ntt : forall p : list Z,
  length p = mldsa_n ->
  poly_mod_q (ntt_mont p) = ntt p.
Proof.
  intros p Hp.
  unfold ntt_mont, ntt, mldsa_n in *.
  apply (ntt_mont_rec_equiv 8%nat 1%nat p p ltac:(simpl; lia) Hp eq_refl).
Qed.

Theorem multiply_ntts_mont_equiv : forall a b : list Z,
  length a = mldsa_n ->
  length b = mldsa_n ->
  Forall (fun x => -(mldsa_q - 1) <= x <= mldsa_q - 1) a ->
  Forall (fun x => -(mldsa_q - 1) <= x <= mldsa_q - 1) b ->
  poly_mod_q (multiply_ntts_mont a b) = multiply_ntts a b /\
  Forall (fun x => -(mldsa_q - 1) <= x <= mldsa_q - 1) (multiply_ntts_mont a b).
Proof.
  intros a b Ha Hb Hfa Hfb.
  unfold mldsa_n, mldsa_q in *.
  split.
  - apply list_eq_ext.
    + unfold multiply_ntts_mont, multiply_ntts.
      rewrite length_poly_mod_q, !length_map, !length_combine. lia.
    + intros i Hi.
      unfold multiply_ntts_mont in Hi.
      rewrite length_poly_mod_q, length_map, length_combine in Hi.
      assert (Hi256 : (i < 256)%nat) by lia.
      rewrite nth_poly_mod_q, nth_multiply_ntts
        by (unfold multiply_ntts_mont; rewrite ?length_map, ?length_combine; lia).
      unfold multiply_ntts_mont.
      rewrite (nth_map_lt _ _ _ _ (0, 0) 0 i) by (rewrite length_combine; lia).
      rewrite nth_combine_lt by lia. simpl.
      unfold fqmul, mont_r2_mod_q.
      pose proof (mont_reduce_congr_rinv (mont_reduce (nth i a 0 * nth i b 0) * 2365951)) as H1.
      pose proof (mont_reduce_congr_rinv (nth i a 0 * nth i b 0)) as H2.
      unfold mldsa_q, mont_rinv_mod_q in H1, H2.
      rewrite (mod_q_eq _ _ H1).
      replace (mont_reduce (nth i a 0 * nth i b 0) * 2365951 * 8265825)
        with (mont_reduce (nth i a 0 * nth i b 0) * (2365951 * 8265825)) by ring.
      rewrite <- Zmult_mod_idemp_l, (mod_q_eq _ _ H2), Zmult_mod_idemp_l.
      replace (nth i a 0 * nth i b 0 * 8265825 * (2365951 * 8265825))
        with ((nth i a 0 * nth i b 0) * (8265825 * 2365951 * 8265825)) by ring.
      rewrite <- Zmult_mod_idemp_r.
      change ((8265825 * 2365951 * 8265825) mod 8380417) with 1.
      rewrite Z.mul_1_r. reflexivity.
  - unfold multiply_ntts_mont. rewrite Forall_map.
    eapply Forall_impl; [| apply (Forall_combine Z Z _ _ a b Hfa Hfb)].
    intros [x y] [Hx Hy]. simpl in *.
    unfold fqmul, mont_r2_mod_q.
    pose proof (mont_reduce_bound (x * y) ltac:(unfold mldsa_q, mont_r; change (4294967296 / 2) with 2147483648; nia)) as Hm1.
    unfold mldsa_q in Hm1.
    pose proof (mont_reduce_bound (mont_reduce (x * y) * 2365951) ltac:(unfold mldsa_q, mont_r; change (4294967296 / 2) with 2147483648; nia)) as Hm2.
    unfold mldsa_q in Hm2. lia.
Qed.

Lemma length_invntt_mont_rec : forall d idx p,
  length p = Nat.pow 2 d ->
  length (invntt_mont_rec d idx p) = Nat.pow 2 d.
Proof.
  induction d as [| d' IH]; intros idx p Hp.
  - exact Hp.
  - cbn [invntt_mont_rec].
    assert (Hpow : Nat.pow 2 (S d') = (2 * Nat.pow 2 d')%nat) by (simpl; lia).
    unfold merge_gs_mont. rewrite length_app, !length_map, !length_combine.
    rewrite !IH by (rewrite ?length_firstn, ?length_skipn; lia). lia.
Qed.

Lemma invntt_mont_rec_equiv : forall d idx p q,
  ((idx + 1) * Nat.pow 2 d <= 512)%nat ->
  length p = Nat.pow 2 d ->
  poly_mod_q p = poly_mod_q q ->
  poly_mod_q (invntt_mont_rec d idx p) = invntt_rec d idx q.
Proof.
  induction d as [| d' IH]; intros idx p q Hidx Hp Heq.
  - simpl. exact Heq.
  - cbn [invntt_mont_rec]. cbn [invntt_rec].
    assert (Hpow_d : Nat.pow 2 (S d') = (2 * Nat.pow 2 d')%nat) by (simpl; lia).
    assert (Hpos_d' : (1 <= Nat.pow 2 d')%nat) by (apply Nat.pow_le_mono_r with (b := 0%nat); lia).
    assert (Hidx_lt : (idx < 256)%nat) by nia.
    set (L := Nat.pow 2 d').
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
    assert (Hnth0 : forall j, (j < L)%nat -> nth j mq0 0 mod 8380417 = nth j sq0 0).
    { intros j Hj. pose proof (f_equal (fun l => nth j l 0) IH0) as Hn. cbv beta in Hn.
      rewrite nth_poly_mod_q in Hn by lia. exact Hn. }
    assert (Hnth1 : forall j, (j < L)%nat -> nth j mq1 0 mod 8380417 = nth j sq1 0).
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
        rewrite (mod_q_eq _ _ (reduce32_mod_q _)).
        rewrite <- Zplus_mod_idemp_l, <- Zplus_mod_idemp_r, Hnth0, Hnth1 by lia.
        reflexivity.
      * apply Nat.ltb_ge in Hlt.
        replace i with (L + (i - L))%nat by lia.
        rewrite <- Hls0 at 3.
        rewrite nth_merge_gs_hi by lia.
        unfold merge_gs_mont.
        rewrite app_nth2 by (rewrite length_map, length_combine; lia).
        replace (L + (i - L) - length (map (fun xy : Z * Z => reduce32 (fst xy + snd xy)%Z) (combine mq0 mq1)))%nat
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
  pose proof (invntt_mont_rec_equiv 8%nat 1%nat p p ltac:(simpl; lia) Hp eq_refl) as Hrec.
  set (m := invntt_mont_rec 8 1 p) in *.
  set (s := invntt_rec 8 1 p) in *.
  assert (Hlm : length m = 256%nat) by (apply length_invntt_mont_rec; exact Hp).
  assert (Hls : length s = 256%nat) by (apply length_invntt_rec; exact Hp).
  apply list_eq_ext; [rewrite length_poly_mod_q, length_map, length_poly_scale; lia |].
  intros i Hi.
  rewrite length_poly_mod_q, length_map in Hi.
  rewrite nth_poly_mod_q, nth_poly_scale by (rewrite ?length_map; lia).
  rewrite (nth_map_lt _ _ _ _ 0 0 i) by lia.
  unfold fqmul, f_invntt_mont, f_invntt_std.
  pose proof (mont_reduce_congr_rinv (nth i m 0 * 16382)) as Hmr.
  unfold mldsa_q in Hmr.
  rewrite (mod_q_eq _ _ Hmr).
  unfold mont_rinv_mod_q.
  replace (nth i m 0 * 16382 * 8265825) with ((16382 * 8265825) * nth i m 0) by ring.
  rewrite <- Zmult_mod_idemp_l, <- Zmult_mod_idemp_r.
  change ((16382 * 8265825) mod 8380417) with 8347681.
  pose proof (f_equal (fun l => nth i l 0) Hrec) as Hn. cbv beta in Hn.
  rewrite nth_poly_mod_q in Hn by lia.
  rewrite Hn. reflexivity.
Qed.
