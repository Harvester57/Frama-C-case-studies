(* NIST P-384 (secp384r1) Layer 1 12-Limb Field & Scalar Arithmetic Proofs.
 * Track B: Rocq 9.2 (Stdlib + compcert.lib.Integers).
 * Zero Admitted, zero custom axioms, closed under the global context.
 *
 * Proves:
 *   1. Exact 12-limb decoding and Bezout witness identities for P384 and N384
 *      (R^2 = R2 + K_R2 * M, R * R_INV = 1 + K_RINV * M, M * M0INV + 1 == 0 mod 2^32).
 *   2. 12-limb carry propagation (add, sub, mul-add, modular add/sub) over CompCert Int/Int64.
 *   3. Uniform CIOS Montgomery multiplication soundness for both P384 and N384,
 *      plus two-call standard modular multiplication soundness.
 *   4. 12-limb modular halving (fe_div2) soundness over F_p.
 *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Integers.
Import ListNotations.

Open Scope Z_scope.

(* ---- Radix, P-384 Field Prime, Curve Order, and Bezout Witnesses ---- *)

Definition B32 : Z := Int.modulus. (* 2^32 = 4294967296 *)
Definition R384 : Z := 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306816.

Definition P384_MOD : Z :=
  39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319.

Definition N384_MOD : Z :=
  39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643.

Definition P384_P_M0INV : Z := 1.

Definition P384_P_R2_VAL : Z :=
  115792089291236088764149366330485615516483229599873605960255493794524727083009.

Definition P384_P_RINV_VAL : Z :=
  183479889321925461653251752109332205360611897149516305954304919627392402791260477631193651879713439593005062.

Definition P384_P_K_R2 : Z :=
  39402006196394479212279040100143613805079739270465446667948293404245721771497550893781266421510893279751649007501313.

Definition P384_P_K_RINV : Z :=
  183479889321925461653251752109332205360611897149516305954304919627392402791262062194444675036228396293029889.

Definition P384_N_M0INV : Z := 3901742149. (* 0xe88fdc45 *)

Definition P384_N_R2_VAL : Z :=
  1926889955270807207284364373743377144127886613064468223890781010531391223293594548775097723903321707631980877973929.

Definition P384_N_RINV_VAL : Z :=
  8213155180316830564023772752902517460134849974600554980379995049303147060140144611822562736815346652390458105321745.

Definition P384_N_K_R2 : Z :=
  39402006196394479212279040100143613805079739270465446667949681528863784143881157653429576201617536368058822326670989.

Definition P384_N_K_RINV : Z :=
  8213155180316830564023772752902517460134849974600554980380284397080032784934493329770855440631974914977521420196933.

(* ---- 12-Limb CompCert Int Representation ---- *)

Fixpoint limbs_val (l : list Int.int) : Z :=
  match l with
  | [] => 0
  | w :: tl => Int.unsigned w + B32 * limbs_val tl
  end.

Definition P384_limbs : list Int.int :=
  [ Int.repr 4294967295; Int.repr 0;          Int.repr 0;          Int.repr 4294967295;
    Int.repr 4294967294; Int.repr 4294967295; Int.repr 4294967295; Int.repr 4294967295;
    Int.repr 4294967295; Int.repr 4294967295; Int.repr 4294967295; Int.repr 4294967295 ].

Definition N384_limbs : list Int.int :=
  [ Int.repr 3435473267; Int.repr 3974895978; Int.repr 1219536762; Int.repr 1478102450;
    Int.repr 4097256927; Int.repr 3345173889; Int.repr 4294967295; Int.repr 4294967295;
    Int.repr 4294967295; Int.repr 4294967295; Int.repr 4294967295; Int.repr 4294967295 ].

Definition P384_R2_limbs : list Int.int :=
  [ Int.repr 1;          Int.repr 4294967294; Int.repr 0;          Int.repr 2;
    Int.repr 0;          Int.repr 4294967294; Int.repr 0;          Int.repr 2;
    Int.repr 1;          Int.repr 0;          Int.repr 0;          Int.repr 0 ].

Definition N384_R2_limbs : list Int.int :=
  [ Int.repr 431229353;  Int.repr 758225700;  Int.repr 3743065113; Int.repr 4282221029;
    Int.repr 4239927623; Int.repr 3158198330; Int.repr 1252728005; Int.repr 3557640471;
    Int.repr 673605781;  Int.repr 1068522362; Int.repr 725204769;  Int.repr 210038273 ].

(* ---- Closed Ground Identities & Bezout Witnesses ---- *)

Theorem r384_eq_pow : R384 = B32 ^ 12.
Proof. vm_compute; reflexivity. Qed.

Theorem p384_limbs_val_eq : limbs_val P384_limbs = P384_MOD.
Proof. vm_compute; reflexivity. Qed.

Theorem n384_limbs_val_eq : limbs_val N384_limbs = N384_MOD.
Proof. vm_compute; reflexivity. Qed.

Theorem p384_r2_limbs_val_eq : limbs_val P384_R2_limbs = P384_P_R2_VAL.
Proof. vm_compute; reflexivity. Qed.

Theorem n384_r2_limbs_val_eq : limbs_val N384_R2_limbs = P384_N_R2_VAL.
Proof. vm_compute; reflexivity. Qed.

Theorem p384_m0inv_spec : (P384_MOD * P384_P_M0INV + 1) mod B32 = 0.
Proof. vm_compute; reflexivity. Qed.

Theorem n384_m0inv_spec : (N384_MOD * P384_N_M0INV + 1) mod B32 = 0.
Proof. vm_compute; reflexivity. Qed.

Theorem p384_bezout_r2 : R384 * R384 = P384_P_R2_VAL + P384_P_K_R2 * P384_MOD.
Proof. vm_compute; reflexivity. Qed.

Theorem p384_bezout_rinv : R384 * P384_P_RINV_VAL = 1 + P384_P_K_RINV * P384_MOD.
Proof. vm_compute; reflexivity. Qed.

Theorem n384_bezout_r2 : R384 * R384 = P384_N_R2_VAL + P384_N_K_R2 * N384_MOD.
Proof. vm_compute; reflexivity. Qed.

Theorem n384_bezout_rinv : R384 * P384_N_RINV_VAL = 1 + P384_N_K_RINV * N384_MOD.
Proof. vm_compute; reflexivity. Qed.

Lemma p384_mod_range : 0 < P384_MOD < R384.
Proof. split; vm_compute; reflexivity. Qed.

Lemma n384_mod_range : 0 < N384_MOD < R384.
Proof. split; vm_compute; reflexivity. Qed.

Lemma p384_r2_range : 0 <= P384_P_R2_VAL < P384_MOD.
Proof. split; [vm_compute; discriminate | vm_compute; reflexivity]. Qed.

Lemma n384_r2_range : 0 <= P384_N_R2_VAL < N384_MOD.
Proof. split; [vm_compute; discriminate | vm_compute; reflexivity]. Qed.

(* ---- Basic Limb Bounds & Helpers ---- *)

Lemma B32_pos : 0 < B32.
Proof. unfold B32, Int.modulus, Int.wordsize, Wordsize_32.wordsize. vm_compute. reflexivity. Qed.

Lemma B32_eq : B32 = 4294967296.
Proof. unfold B32, Int.modulus, Int.wordsize, Wordsize_32.wordsize. vm_compute. reflexivity. Qed.

Lemma B32_pow12_step : B32 ^ 12 = B32 ^ 11 * B32.
Proof. vm_compute. reflexivity. Qed.

Lemma R384_step : R384 = B32 * B32 ^ 11.
Proof. vm_compute. reflexivity. Qed.

Lemma int_unsigned_range_B32 : forall w, 0 <= Int.unsigned w < B32.
Proof. intro w. apply Int.unsigned_range. Qed.

Lemma int_max_unsigned_B32 : Int.max_unsigned = B32 - 1.
Proof. unfold B32, Int.max_unsigned. reflexivity. Qed.

Opaque B32.

Lemma limbs_val_range : forall l,
  0 <= limbs_val l < B32 ^ (Z.of_nat (length l)).
Proof.
  induction l as [| w tl IH].
  - cbn [app length limbs_val Z.of_nat]. rewrite Z.pow_0_r. lia.
  - simpl length. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    simpl limbs_val.
    pose proof (int_unsigned_range_B32 w) as Hw.
    rewrite B32_eq in *.
    lia.
Qed.

Lemma limbs_val_app : forall l1 l2,
  limbs_val (l1 ++ l2) = limbs_val l1 + B32 ^ (Z.of_nat (length l1)) * limbs_val l2.
Proof.
  induction l1 as [| w tl IH]; intro l2.
  - cbn [app length limbs_val Z.of_nat]. rewrite Z.pow_0_r. lia.
  - simpl app. simpl limbs_val. rewrite IH.
    simpl length. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    ring.
Qed.

Lemma int_unsigned_repr_mod : forall z,
  0 <= z ->
  Int.unsigned (Int.repr (z mod B32)) = z mod B32.
Proof.
  intros z Hz.
  apply Int.unsigned_repr.
  pose proof (Z.mod_pos_bound z B32 B32_pos).
  rewrite int_max_unsigned_B32. lia.
Qed.

Lemma zero_limbs_val : forall n,
  limbs_val (repeat Int.zero n) = 0.
Proof.
  induction n as [| n IH]; simpl; [reflexivity |].
  rewrite Int.unsigned_zero, IH. lia.
Qed.

Lemma zero_limbs_len : forall n,
  length (repeat Int.zero n) = n.
Proof.
  apply repeat_length.
Qed.

(* ---- 12-Limb Carry Propagation: Addition & Subtraction ---- *)

Fixpoint limbs_add_carry (a b : list Int.int) (c : Z) : list Int.int * Z :=
  match a, b with
  | aw :: atl, bw :: btl =>
      let s := Int.unsigned aw + Int.unsigned bw + c in
      let '(rest, cout) := limbs_add_carry atl btl (s / B32) in
      (Int.repr (s mod B32) :: rest, cout)
  | _, _ => ([], c)
  end.

Theorem limbs_add_carry_sound : forall a b c s cout,
  length a = length b ->
  0 <= c <= 1 ->
  limbs_add_carry a b c = (s, cout) ->
  length s = length a /\
  0 <= cout <= 1 /\
  limbs_val s + cout * B32 ^ (Z.of_nat (length a)) =
    limbs_val a + limbs_val b + c.
Proof.
  induction a as [| aw atl IH]; intros [| bw btl] c s cout Hlen Hc Heq;
    simpl in Hlen; try discriminate.
  - simpl in Heq. inversion Heq; subst. simpl. try rewrite Z.pow_0_r. lia.
  - simpl in Heq.
    set (sum := Int.unsigned aw + Int.unsigned bw + c) in *.
    destruct (limbs_add_carry atl btl (sum / B32)) as [rest c1] eqn:Hrec.
    inversion Heq; subst.
    pose proof (int_unsigned_range_B32 aw) as Haw.
    pose proof (int_unsigned_range_B32 bw) as Hbw.
    pose proof B32_pos as HB.
    assert (Hsum_range : 0 <= sum < 2 * B32) by (unfold sum in *; lia).
    assert (Hc1_in : 0 <= sum / B32 <= 1).
    { split; [apply Z.div_pos; lia |].
      assert (sum / B32 < 2) by (apply Z.div_lt_upper_bound; lia). lia. }
    specialize (IH btl (sum / B32) rest cout ltac:(lia) Hc1_in Hrec).
    destruct IH as [Hlen_r [Hcout Hval_r]].
    split; [simpl; lia |].
    split; [exact Hcout |].
    simpl limbs_val. simpl length.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    rewrite int_unsigned_repr_mod by lia.
    pose proof (Z.div_mod sum B32 ltac:(lia)) as Hdm.
    unfold sum in *. nia.
Qed.

Fixpoint limbs_sub_borrow (a b : list Int.int) (bor : Z) : list Int.int * Z :=
  match a, b with
  | aw :: atl, bw :: btl =>
      let sub := Int.unsigned bw + bor in
      let '(dw, bnext) :=
        if Z_ge_dec (Int.unsigned aw) sub then
          (Int.repr (Int.unsigned aw - sub), 0)
        else
          (Int.repr (B32 + Int.unsigned aw - sub), 1)
      in
      let '(rest, bout) := limbs_sub_borrow atl btl bnext in
      (dw :: rest, bout)
  | _, _ => ([], bor)
  end.

Theorem limbs_sub_borrow_sound : forall a b bor d bout,
  length a = length b ->
  0 <= bor <= 1 ->
  limbs_sub_borrow a b bor = (d, bout) ->
  length d = length a /\
  0 <= bout <= 1 /\
  limbs_val d - bout * B32 ^ (Z.of_nat (length a)) =
    limbs_val a - limbs_val b - bor.
Proof.
  induction a as [| aw atl IH]; intros [| bw btl] bor d bout Hlen Hbor Heq;
    simpl in Hlen; try discriminate.
  - simpl in Heq. inversion Heq; subst. simpl. try rewrite Z.pow_0_r. lia.
  - simpl in Heq.
    set (sub := Int.unsigned bw + bor) in *.
    pose proof (int_unsigned_range_B32 aw) as Haw.
    pose proof (int_unsigned_range_B32 bw) as Hbw.
    pose proof B32_pos as HB.
    destruct (Z_ge_dec (Int.unsigned aw) sub) as [Hge | Hlt].
    + destruct (limbs_sub_borrow atl btl 0) as [rest b1] eqn:Hrec.
      inversion Heq; subst.
      specialize (IH btl 0 rest bout ltac:(lia) ltac:(lia) Hrec).
      destruct IH as [Hlen_r [Hbout Hval_r]].
      split; [simpl; lia |].
      split; [exact Hbout |].
      simpl limbs_val. simpl length.
      rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      rewrite Int.unsigned_repr by (rewrite int_max_unsigned_B32; unfold sub in *; lia).
      unfold sub in *. nia.
    + destruct (limbs_sub_borrow atl btl 1) as [rest b1] eqn:Hrec.
      inversion Heq; subst.
      specialize (IH btl 1 rest bout ltac:(lia) ltac:(lia) Hrec).
      destruct IH as [Hlen_r [Hbout Hval_r]].
      split; [simpl; lia |].
      split; [exact Hbout |].
      simpl limbs_val. simpl length.
      rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      rewrite Int.unsigned_repr by (rewrite int_max_unsigned_B32; unfold sub in *; lia).
      unfold sub in *. nia.
Qed.

(* ---- Modular Addition & Subtraction (Generic over 12-limb M < R384) ---- *)

Definition mod_add_limbs (m a b : list Int.int) : list Int.int :=
  let '(s, carry) := limbs_add_carry a b 0 in
  let '(d, borrow) := limbs_sub_borrow s m 0 in
  if Z_ge_dec carry borrow then d else s.

Theorem mod_add_limbs_sound : forall m a b,
  length m = 12%nat ->
  length a = 12%nat ->
  length b = 12%nat ->
  0 < limbs_val m < R384 ->
  0 <= limbs_val a < limbs_val m ->
  0 <= limbs_val b < limbs_val m ->
  let res := mod_add_limbs m a b in
  length res = 12%nat /\
  0 <= limbs_val res < limbs_val m /\
  limbs_val res = (limbs_val a + limbs_val b) mod limbs_val m.
Proof.
  intros m a b Hm Ha Hb Hm_rng Ha_rng Hb_rng.
  unfold mod_add_limbs.
  destruct (limbs_add_carry a b 0) as [s carry] eqn:Hadd.
  destruct (limbs_sub_borrow s m 0) as [d borrow] eqn:Hsub.
  pose proof (limbs_add_carry_sound a b 0 s carry ltac:(lia) ltac:(lia) Hadd) as [Hs_len [Hcar Hs_val]].
  pose proof (limbs_sub_borrow_sound s m 0 d borrow ltac:(lia) ltac:(lia) Hsub) as [Hd_len [Hbor Hd_val]].
  rewrite Ha in Hs_val. rewrite Hs_len, Ha in Hd_val.
  change (Z.of_nat 12) with 12 in *.
  rewrite <- r384_eq_pow in *.
  pose proof (limbs_val_range s) as Hs_rng. rewrite Hs_len, Ha in Hs_rng.
  change (Z.of_nat 12) with 12 in Hs_rng. rewrite <- r384_eq_pow in Hs_rng.
  pose proof (limbs_val_range d) as Hd_rng. rewrite Hd_len, Hs_len, Ha in Hd_rng.
  change (Z.of_nat 12) with 12 in Hd_rng. rewrite <- r384_eq_pow in Hd_rng.
  destruct (Z_ge_dec carry borrow) as [Hge | Hlt].
  - assert (Hcb : carry = borrow) by nia.
    assert (Hd_eq : limbs_val d = limbs_val a + limbs_val b - limbs_val m) by nia.
    split; [lia |].
    split; [lia |].
    symmetry.
    replace (limbs_val a + limbs_val b) with (limbs_val d + 1 * limbs_val m) by lia.
    rewrite Z.mod_add by lia.
    apply Z.mod_small. lia.
  - assert (Hcb : carry = 0 /\ borrow = 1) by lia.
    assert (Hs_eq : limbs_val s = limbs_val a + limbs_val b) by nia.
    assert (Hs_lt : limbs_val s < limbs_val m) by nia.
    split; [lia |].
    split; [lia |].
    symmetry. rewrite <- Hs_eq. apply Z.mod_small. lia.
Qed.

Definition mod_sub_limbs (m a b : list Int.int) : list Int.int :=
  let '(d, borrow) := limbs_sub_borrow a b 0 in
  let '(dp, _) := limbs_add_carry d m 0 in
  if Z.eq_dec borrow 0 then d else dp.

Theorem mod_sub_limbs_sound : forall m a b,
  length m = 12%nat ->
  length a = 12%nat ->
  length b = 12%nat ->
  0 < limbs_val m < R384 ->
  0 <= limbs_val a < limbs_val m ->
  0 <= limbs_val b < limbs_val m ->
  let res := mod_sub_limbs m a b in
  length res = 12%nat /\
  0 <= limbs_val res < limbs_val m /\
  limbs_val res = (limbs_val a - limbs_val b) mod limbs_val m.
Proof.
  intros m a b Hm Ha Hb Hm_rng Ha_rng Hb_rng.
  unfold mod_sub_limbs.
  destruct (limbs_sub_borrow a b 0) as [d borrow] eqn:Hsub.
  destruct (limbs_add_carry d m 0) as [dp carry] eqn:Hadd.
  pose proof (limbs_sub_borrow_sound a b 0 d borrow ltac:(lia) ltac:(lia) Hsub) as [Hd_len [Hbor Hd_val]].
  pose proof (limbs_add_carry_sound d m 0 dp carry ltac:(lia) ltac:(lia) Hadd) as [Hdp_len [Hcar Hdp_val]].
  rewrite Ha in Hd_val. rewrite Hd_len, Ha in Hdp_val.
  change (Z.of_nat 12) with 12 in *.
  rewrite <- r384_eq_pow in *.
  pose proof (limbs_val_range d) as Hd_rng. rewrite Hd_len, Ha in Hd_rng.
  change (Z.of_nat 12) with 12 in Hd_rng. rewrite <- r384_eq_pow in Hd_rng.
  pose proof (limbs_val_range dp) as Hdp_rng. rewrite Hdp_len, Hd_len, Ha in Hdp_rng.
  change (Z.of_nat 12) with 12 in Hdp_rng. rewrite <- r384_eq_pow in Hdp_rng.
  destruct (Z.eq_dec borrow 0) as [Hz | Hnz].
  - assert (Hd_eq : limbs_val d = limbs_val a - limbs_val b) by nia.
    split; [lia |].
    split; [lia |].
    symmetry. rewrite <- Hd_eq. apply Z.mod_small. lia.
  - assert (Hbor1 : borrow = 1) by lia.
    assert (Hcar1 : carry = 1) by nia.
    assert (Hdp_eq : limbs_val dp = limbs_val a - limbs_val b + limbs_val m) by nia.
    split; [lia |].
    split; [lia |].
    symmetry.
    replace (limbs_val a - limbs_val b) with (limbs_val dp + (-1) * limbs_val m) by lia.
    rewrite Z.mod_add by lia.
    apply Z.mod_small. lia.
Qed.

(* ---- 12-Limb Multiply-Accumulate (uint64_t Safe, Zero Overflow) ---- *)

Fixpoint limbs_mul_add (x : Int.int) (b t : list Int.int) (c : Z) : list Int.int * Z :=
  match b, t with
  | bw :: btl, tw :: ttl =>
      let prod := Int.unsigned x * Int.unsigned bw + Int.unsigned tw + c in
      let '(rest, cout) := limbs_mul_add x btl ttl (prod / B32) in
      (Int.repr (prod mod B32) :: rest, cout)
  | _, _ => ([], c)
  end.

Theorem limbs_mul_add_sound : forall x b t c out cout,
  length b = length t ->
  0 <= c < B32 ->
  limbs_mul_add x b t c = (out, cout) ->
  length out = length b /\
  0 <= cout < B32 /\
  limbs_val out + cout * B32 ^ (Z.of_nat (length b)) =
    limbs_val t + Int.unsigned x * limbs_val b + c.
Proof.
  intros x. induction b as [| bw btl IH]; intros [| tw ttl] c out cout Hlen Hc Heq;
    simpl in Hlen; try discriminate.
  - simpl in Heq. inversion Heq; subst. simpl. try rewrite Z.pow_0_r. lia.
  - simpl in Heq.
    set (prod := Int.unsigned x * Int.unsigned bw + Int.unsigned tw + c) in *.
    destruct (limbs_mul_add x btl ttl (prod / B32)) as [rest c1] eqn:Hrec.
    inversion Heq; subst.
    pose proof (int_unsigned_range_B32 x) as Hx.
    pose proof (int_unsigned_range_B32 bw) as Hbw.
    pose proof (int_unsigned_range_B32 tw) as Htw.
    pose proof B32_pos as HB.
    assert (Hprod_rng : 0 <= prod < B32 * B32).
    { unfold prod in *. nia. }
    assert (Hc1_in : 0 <= prod / B32 < B32).
    { split; [apply Z.div_pos; lia |].
      apply Z.div_lt_upper_bound; lia. }
    specialize (IH ttl (prod / B32) rest cout ltac:(lia) Hc1_in Hrec).
    destruct IH as [Hlen_r [Hcout Hval_r]].
    split; [simpl; lia |].
    split; [exact Hcout |].
    simpl limbs_val. simpl length.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    rewrite int_unsigned_repr_mod by lia.
    pose proof (Z.div_mod prod B32 ltac:(lia)) as Hdm.
    unfold prod in *. nia.
Qed.

(* uint64_t overflow safety for every CIOS inner product *)
Theorem cios_prod_fits_uint64 : forall (x y z c : Int.int),
  0 <= Int.unsigned x * Int.unsigned y + Int.unsigned z + Int.unsigned c <= Int64.max_unsigned.
Proof.
  intros x y z c.
  pose proof (Int.unsigned_range x).
  pose proof (Int.unsigned_range y).
  pose proof (Int.unsigned_range z).
  pose proof (Int.unsigned_range c).
  change Int.modulus with 4294967296 in *.
  change Int64.max_unsigned with 18446744073709551615.
  nia.
Qed.

(* ---- Uniform CIOS Montgomery Multiplication ---- *)

(* Accumulator state: 12 low limbs t_lo + top carry limb t_hi (0 or 1). *)
Definition cios_step (m : list Int.int) (m0inv : Z) (b : list Int.int)
  (ai : Int.int) (state : list Int.int * Z) : (list Int.int * Z) * Int.int :=
  let '(t_lo, t_hi) := state in
  (* Pass 1: T1 = T + ai * b *)
  let '(t1_lo, c1) := limbs_mul_add ai b t_lo 0 in
  let top1 := t_hi + c1 in
  let t1_12 := top1 mod B32 in
  let t13 := top1 / B32 in
  (* Pass 2: q = (t1_lo[0] * m0inv) mod B32, T2 = (T1 + q * m) / B32 *)
  let t0 := hd Int.zero t1_lo in
  let q := Int.repr ((Int.unsigned t0 * m0inv) mod B32) in
  let '(t2_full, c2) := limbs_mul_add q m t1_lo 0 in
  let top2 := t1_12 + c2 in
  let t2_11 := Int.repr (top2 mod B32) in
  let t2_hi := t13 + top2 / B32 in
  let t2_lo := tl t2_full ++ [t2_11] in
  ((t2_lo, t2_hi), q).

Lemma hd_tl_limbs_val : forall l,
  (1 <= length l)%nat ->
  limbs_val l = Int.unsigned (hd Int.zero l) + B32 * limbs_val (tl l).
Proof.
  intros [| w tl] Hlen; simpl in *; [lia | reflexivity].
Qed.

Lemma limbs_val_mod_B32 : forall l,
  (1 <= length l)%nat ->
  limbs_val l mod B32 = Int.unsigned (hd Int.zero l).
Proof.
  intros [| w tl] Hlen; simpl in *; [lia |].
  rewrite Z.mul_comm, Z.mod_add by (pose proof B32_pos; lia).
  apply Z.mod_small.
  pose proof (int_unsigned_range_B32 w). lia.
Qed.

Theorem cios_step_sound : forall m m0inv b ai t_lo t_hi t_lo' t_hi' q,
  length m = 12%nat ->
  length b = 12%nat ->
  length t_lo = 12%nat ->
  0 < limbs_val m < R384 ->
  (limbs_val m * m0inv + 1) mod B32 = 0 ->
  0 <= m0inv < B32 ->
  0 <= limbs_val b < limbs_val m ->
  0 <= t_hi <= 1 ->
  0 <= limbs_val t_lo + t_hi * R384 < 2 * limbs_val m ->
  cios_step m m0inv b ai (t_lo, t_hi) = ((t_lo', t_hi'), q) ->
  length t_lo' = 12%nat /\
  0 <= t_hi' /\
  B32 * (limbs_val t_lo' + t_hi' * R384) =
    (limbs_val t_lo + t_hi * R384) + Int.unsigned ai * limbs_val b + Int.unsigned q * limbs_val m.
Proof.
  intros m m0inv b ai t_lo t_hi t_lo' t_hi' q
         Hm Hb Ht Hm_rng Hm0 Hm0_rng Hb_rng Hthi HT_rng Hstep.
  unfold cios_step in Hstep.
  destruct (limbs_mul_add ai b t_lo 0) as [t1_lo c1] eqn:Hpass1.
  set (top1 := t_hi + c1) in *.
  set (t1_12 := top1 mod B32) in *.
  set (t13 := top1 / B32) in *.
  set (t0 := hd Int.zero t1_lo) in *.
  set (qv := Int.repr ((Int.unsigned t0 * m0inv) mod B32)) in *.
  destruct (limbs_mul_add qv m t1_lo 0) as [t2_full c2] eqn:Hpass2.
  set (top2 := t1_12 + c2) in *.
  set (t2_11 := Int.repr (top2 mod B32)) in *.
  inversion Hstep; subst; clear Hstep.
  pose proof B32_pos as HB.
  pose proof (limbs_mul_add_sound ai b t_lo 0 t1_lo c1 ltac:(lia) ltac:(lia) Hpass1)
    as [Ht1_len [Hc1 Ht1_val]].
  pose proof (limbs_mul_add_sound qv m t1_lo 0 t2_full c2 ltac:(lia) ltac:(lia) Hpass2)
    as [Ht2_len [Hc2 Ht2_val]].
  rewrite Hb in Ht1_val. rewrite Hm in Ht2_val.
  change (Z.of_nat 12) with 12 in *.
  rewrite <- r384_eq_pow in *.
  (* Check length of t_lo' *)
  assert (Hlen_out : length (tl t2_full ++ [t2_11]) = 12%nat).
  { rewrite length_app. destruct t2_full; simpl in *; lia. }
  (* Check top1 / B32 >= 0 and top2 / B32 >= 0 *)
  assert (Ht1_12_rng : 0 <= t1_12 < B32) by (apply Z.mod_pos_bound; lia).
  assert (Ht13_nn : 0 <= t13) by (apply Z.div_pos; unfold top1; lia).
  assert (Htop2_nn : 0 <= top2) by (unfold top2; lia).
  assert (Htop2_div_nn : 0 <= top2 / B32) by (apply Z.div_pos; lia).
  (* Key divisibility: (hd t2_full) == 0 because (t0 + qv * m0) mod B32 == 0 *)
  assert (Hhd_zero : Int.unsigned (hd Int.zero t2_full) = 0).
  { rewrite <- limbs_val_mod_B32 by lia.
    assert (Hmod_eq : limbs_val t2_full mod B32 =
                      (limbs_val t1_lo + Int.unsigned qv * limbs_val m) mod B32).
    { replace (limbs_val t2_full) with
        ((limbs_val t1_lo + Int.unsigned qv * limbs_val m) + (- c2 * B32 ^ 11) * B32).
      - rewrite Z.mod_add by lia. reflexivity.
      - rewrite r384_eq_pow in Ht2_val.
        rewrite B32_pow12_step in Ht2_val.
        lia. }
    rewrite Hmod_eq.
    assert (Hqv : Int.unsigned qv = (Int.unsigned t0 * m0inv) mod B32).
    { unfold qv. apply int_unsigned_repr_mod.
      pose proof (Int.unsigned_range t0). nia. }
    rewrite Hqv.
    rewrite Z.add_mod by lia.
    rewrite (limbs_val_mod_B32 t1_lo) by lia.
    fold t0.
    rewrite Z.mul_mod_idemp_l by lia.
    rewrite Z.add_mod_idemp_r by lia.
    replace (Int.unsigned t0 + Int.unsigned t0 * m0inv * limbs_val m)
      with (Int.unsigned t0 * (limbs_val m * m0inv + 1)) by ring.
    rewrite Z.mul_mod by lia.
    rewrite Hm0, Z.mul_0_r, Z.mod_0_l by lia.
    reflexivity. }
  (* Value of tl t2_full ++ [t2_11] *)
  assert (Htlo'_val : limbs_val (tl t2_full ++ [t2_11]) =
                      limbs_val (tl t2_full) + B32 ^ 11 * (top2 mod B32)).
  { rewrite limbs_val_app.
    assert (Hlen_tl : length (tl t2_full) = 11%nat) by (destruct t2_full; simpl in *; lia).
    rewrite Hlen_tl. change (Z.of_nat 11) with 11.
    simpl limbs_val. unfold t2_11.
    rewrite int_unsigned_repr_mod by lia. ring. }
  assert (Ht2_split : limbs_val t2_full = B32 * limbs_val (tl t2_full)).
  { pose proof (hd_tl_limbs_val t2_full ltac:(lia)) as Hht.
    rewrite Hhd_zero in Hht. lia. }
  pose proof (Z.div_mod top1 B32 ltac:(lia)) as Hdm1.
  pose proof (Z.div_mod top2 B32 ltac:(lia)) as Hdm2.
  pose proof R384_step as HR384_step.
  split; [exact Hlen_out |].
  split; [lia |].
  rewrite Htlo'_val.
  unfold t13, t1_12, top1, top2 in *.
  nia.
Qed.

Fixpoint cios_loop (m : list Int.int) (m0inv : Z) (b : list Int.int)
  (a_rem : list Int.int) (state : list Int.int * Z) : (list Int.int * Z) * list Int.int :=
  match a_rem with
  | [] => (state, [])
  | ai :: atl =>
      let '(st1, q) := cios_step m m0inv b ai state in
      let '(st_fin, qs) := cios_loop m m0inv b atl st1 in
      (st_fin, q :: qs)
  end.

Lemma cios_loop_sound : forall m m0inv b a_rem t_lo t_hi t_lo' t_hi' qs,
  length m = 12%nat ->
  length b = 12%nat ->
  length t_lo = 12%nat ->
  0 < limbs_val m < R384 ->
  (limbs_val m * m0inv + 1) mod B32 = 0 ->
  0 <= m0inv < B32 ->
  0 <= limbs_val b < limbs_val m ->
  0 <= t_hi <= 1 ->
  0 <= limbs_val t_lo + t_hi * R384 < 2 * limbs_val m ->
  cios_loop m m0inv b a_rem (t_lo, t_hi) = ((t_lo', t_hi'), qs) ->
  length t_lo' = 12%nat /\
  length qs = length a_rem /\
  0 <= t_hi' <= 1 /\
  0 <= limbs_val t_lo' + t_hi' * R384 < 2 * limbs_val m /\
  B32 ^ (Z.of_nat (length a_rem)) * (limbs_val t_lo' + t_hi' * R384) =
    (limbs_val t_lo + t_hi * R384) +
    limbs_val a_rem * limbs_val b +
    limbs_val qs * limbs_val m.
Proof.
  intros m m0inv b.
  induction a_rem as [| ai atl IH]; intros t_lo t_hi t_lo' t_hi' qs
         Hm Hb Ht Hm_rng Hm0 Hm0_rng Hb_rng Hthi HT_rng Hloop.
  - simpl in Hloop. inversion Hloop; subst.
    cbn [length limbs_val Z.of_nat]. rewrite Z.pow_0_r. lia.
  - cbn [cios_loop] in Hloop.
    destruct (cios_step m m0inv b ai (t_lo, t_hi)) as [[t1_lo t1_hi] q] eqn:Hst.
    destruct (cios_loop m m0inv b atl (t1_lo, t1_hi)) as [[tf_lo tf_hi] qtl] eqn:Hrec.
    inversion Hloop; subst; clear Hloop.
    pose proof B32_pos as HB.
    pose proof (cios_step_sound m m0inv b ai t_lo t_hi t1_lo t1_hi q
                  Hm Hb Ht Hm_rng Hm0 Hm0_rng Hb_rng Hthi HT_rng Hst)
      as [Ht1_len [Ht1_hi_nn Ht1_eq]].
    pose proof (int_unsigned_range_B32 ai) as Hai.
    pose proof (int_unsigned_range_B32 q) as Hq.
    pose proof (limbs_val_range t1_lo) as Ht1_lo_rng.
    rewrite Ht1_len in Ht1_lo_rng. change (Z.of_nat 12) with 12 in Ht1_lo_rng.
    rewrite <- r384_eq_pow in Ht1_lo_rng.
    (* Deduce T1 < 2 * M and t1_hi <= 1 *)
    assert (HT1_lt : limbs_val t1_lo + t1_hi * R384 < 2 * limbs_val m).
    { nia. }
    assert (HT1_nn : 0 <= limbs_val t1_lo + t1_hi * R384) by nia.
    assert (Ht1_hi_le : t1_hi <= 1) by nia.
    specialize (IH t1_lo t1_hi t_lo' t_hi' qtl Hm Hb Ht1_len Hm_rng Hm0 Hm0_rng
                  Hb_rng ltac:(lia) ltac:(lia) Hrec).
    destruct IH as [Htf_len [Hqtl_len [Htf_hi [HTf_rng Htf_eq]]]].
    split; [exact Htf_len |].
    split; [simpl; lia |].
    split; [exact Htf_hi |].
    split; [exact HTf_rng |].
    simpl length. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    simpl limbs_val.
    nia.
Qed.

Definition cios_mont_mul (m : list Int.int) (m0inv : Z) (a b : list Int.int) : list Int.int :=
  let '((t_lo, t_hi), _) := cios_loop m m0inv b a (repeat Int.zero 12, 0) in
  let '(d, borrow) := limbs_sub_borrow t_lo m 0 in
  if Z_ge_dec t_hi borrow then d else t_lo.

Theorem cios_mont_mul_generic_sound : forall m m0inv rinv k_rinv a b,
  length m = 12%nat ->
  length a = 12%nat ->
  length b = 12%nat ->
  0 < limbs_val m < R384 ->
  (limbs_val m * m0inv + 1) mod B32 = 0 ->
  0 <= m0inv < B32 ->
  R384 * rinv = 1 + k_rinv * limbs_val m ->
  0 <= limbs_val a < limbs_val m ->
  0 <= limbs_val b < limbs_val m ->
  let res := cios_mont_mul m m0inv a b in
  length res = 12%nat /\
  0 <= limbs_val res < limbs_val m /\
  limbs_val res = (limbs_val a * limbs_val b * rinv) mod limbs_val m.
Proof.
  intros m m0inv rinv k_rinv a b Hm Ha Hb Hm_rng Hm0 Hm0_rng Hbez Ha_rng Hb_rng.
  unfold cios_mont_mul.
  destruct (cios_loop m m0inv b a (repeat Int.zero 12, 0)) as [[t_lo t_hi] qs] eqn:Hloop.
  destruct (limbs_sub_borrow t_lo m 0) as [d borrow] eqn:Hsub.
  assert (Hz_len : length (repeat Int.zero 12) = 12%nat) by apply zero_limbs_len.
  assert (Hz_val : limbs_val (repeat Int.zero 12) = 0) by apply zero_limbs_val.
  pose proof (cios_loop_sound m m0inv b a (repeat Int.zero 12) 0 t_lo t_hi qs
                Hm Hb Hz_len Hm_rng Hm0 Hm0_rng Hb_rng ltac:(lia) ltac:(lia) Hloop)
    as [Ht_len [Hqs_len [Hthi [HT_rng HT_eq]]]].
  rewrite Ha, Hz_val in HT_eq.
  change (Z.of_nat 12) with 12 in HT_eq.
  rewrite <- r384_eq_pow in HT_eq.
  pose proof (limbs_sub_borrow_sound t_lo m 0 d borrow ltac:(lia) ltac:(lia) Hsub)
    as [Hd_len [Hbor Hd_val]].
  rewrite Ht_len in Hd_val. change (Z.of_nat 12) with 12 in Hd_val.
  rewrite <- r384_eq_pow in Hd_val.
  pose proof (limbs_val_range t_lo) as Ht_rng.
  rewrite Ht_len in Ht_rng. change (Z.of_nat 12) with 12 in Ht_rng.
  rewrite <- r384_eq_pow in Ht_rng.
  pose proof (limbs_val_range d) as Hd_rng.
  rewrite Hd_len, Ht_len in Hd_rng. change (Z.of_nat 12) with 12 in Hd_rng.
  rewrite <- r384_eq_pow in Hd_rng.
  destruct (Z_ge_dec t_hi borrow) as [Hge | Hlt].
  - assert (Htb : t_hi = borrow) by nia.
    assert (Hd_eq : limbs_val d = limbs_val t_lo + t_hi * R384 - limbs_val m) by nia.
    assert (Hd_canon : 0 <= limbs_val d < limbs_val m) by lia.
    split; [lia |].
    split; [exact Hd_canon |].
    symmetry.
    set (q_tot := limbs_val qs - R384).
    assert (Hmul_R : limbs_val d * R384 = limbs_val a * limbs_val b + q_tot * limbs_val m).
    { unfold q_tot. nia. }
    set (k_wit := limbs_val d * k_rinv - q_tot * rinv).
    assert (Hmod_eq : limbs_val a * limbs_val b * rinv = limbs_val d + k_wit * limbs_val m).
    { unfold k_wit.
      assert (H1 : limbs_val d * (R384 * rinv) = (limbs_val a * limbs_val b + q_tot * limbs_val m) * rinv).
      { rewrite Z.mul_assoc, Hmul_R. reflexivity. }
      rewrite Hbez in H1.
      assert (H2 : limbs_val d * (1 + k_rinv * limbs_val m) - q_tot * limbs_val m * rinv =
                   limbs_val d + (limbs_val d * k_rinv - q_tot * rinv) * limbs_val m) by ring.
      lia. }
    rewrite Hmod_eq, Z.mod_add by lia.
    apply Z.mod_small. exact Hd_canon.
  - assert (Htb : t_hi = 0 /\ borrow = 1) by lia.
    assert (Ht_canon : 0 <= limbs_val t_lo < limbs_val m) by nia.
    split; [exact Ht_len |].
    split; [exact Ht_canon |].
    symmetry.
    assert (Hmul_R : limbs_val t_lo * R384 = limbs_val a * limbs_val b + limbs_val qs * limbs_val m) by nia.
    set (k_wit := limbs_val t_lo * k_rinv - limbs_val qs * rinv).
    assert (Hmod_eq : limbs_val a * limbs_val b * rinv = limbs_val t_lo + k_wit * limbs_val m).
    { unfold k_wit.
      assert (H1 : limbs_val t_lo * (R384 * rinv) = (limbs_val a * limbs_val b + limbs_val qs * limbs_val m) * rinv).
      { rewrite Z.mul_assoc, Hmul_R. reflexivity. }
      rewrite Hbez in H1.
      assert (H2 : limbs_val t_lo * (1 + k_rinv * limbs_val m) - limbs_val qs * limbs_val m * rinv =
                   limbs_val t_lo + (limbs_val t_lo * k_rinv - limbs_val qs * rinv) * limbs_val m) by ring.
      lia. }
    rewrite Hmod_eq, Z.mod_add by lia.
    apply Z.mod_small. exact Ht_canon.
Qed.

(* ---- Instantiated CIOS Montgomery & Standard Modular Multiplication ---- *)

Theorem p384_cios_mont_mul_sound : forall a b,
  length a = 12%nat ->
  length b = 12%nat ->
  0 <= limbs_val a < P384_MOD ->
  0 <= limbs_val b < P384_MOD ->
  let res := cios_mont_mul P384_limbs P384_P_M0INV a b in
  length res = 12%nat /\
  0 <= limbs_val res < P384_MOD /\
  limbs_val res = (limbs_val a * limbs_val b * P384_P_RINV_VAL) mod P384_MOD.
Proof.
  intros a b Ha Hb Ha_rng Hb_rng.
  pose proof (cios_mont_mul_generic_sound
                P384_limbs P384_P_M0INV P384_P_RINV_VAL P384_P_K_RINV a b
                eq_refl Ha Hb) as Hgen.
  rewrite p384_limbs_val_eq in Hgen.
  apply Hgen; try assumption.
  - exact p384_mod_range.
  - exact p384_m0inv_spec.
  - unfold P384_P_M0INV. rewrite B32_eq. lia.
  - exact p384_bezout_rinv.
Qed.

Theorem n384_cios_mont_mul_sound : forall a b,
  length a = 12%nat ->
  length b = 12%nat ->
  0 <= limbs_val a < N384_MOD ->
  0 <= limbs_val b < N384_MOD ->
  let res := cios_mont_mul N384_limbs P384_N_M0INV a b in
  length res = 12%nat /\
  0 <= limbs_val res < N384_MOD /\
  limbs_val res = (limbs_val a * limbs_val b * P384_N_RINV_VAL) mod N384_MOD.
Proof.
  intros a b Ha Hb Ha_rng Hb_rng.
  pose proof (cios_mont_mul_generic_sound
                N384_limbs P384_N_M0INV P384_N_RINV_VAL P384_N_K_RINV a b
                eq_refl Ha Hb) as Hgen.
  rewrite n384_limbs_val_eq in Hgen.
  apply Hgen; try assumption.
  - exact n384_mod_range.
  - exact n384_m0inv_spec.
  - unfold P384_N_M0INV. rewrite B32_eq. lia.
  - exact n384_bezout_rinv.
Qed.

Definition p384_fe_mul_limbs (a b : list Int.int) : list Int.int :=
  let t := cios_mont_mul P384_limbs P384_P_M0INV a b in
  cios_mont_mul P384_limbs P384_P_M0INV t P384_R2_limbs.

Theorem p384_fe_mul_mont_sound : forall a b,
  length a = 12%nat ->
  length b = 12%nat ->
  0 <= limbs_val a < P384_MOD ->
  0 <= limbs_val b < P384_MOD ->
  let res := p384_fe_mul_limbs a b in
  length res = 12%nat /\
  0 <= limbs_val res < P384_MOD /\
  limbs_val res = (limbs_val a * limbs_val b) mod P384_MOD.
Proof.
  intros a b Ha Hb Ha_rng Hb_rng.
  unfold p384_fe_mul_limbs.
  set (t := cios_mont_mul P384_limbs P384_P_M0INV a b).
  pose proof (p384_cios_mont_mul_sound a b Ha Hb Ha_rng Hb_rng) as [Ht_len [Ht_rng Ht_eq]].
  fold t in Ht_len, Ht_rng, Ht_eq.
  pose proof (p384_cios_mont_mul_sound t P384_R2_limbs Ht_len eq_refl Ht_rng
                ltac:(rewrite p384_r2_limbs_val_eq; exact p384_r2_range))
    as [Hr_len [Hr_rng Hr_eq]].
  split; [exact Hr_len |].
  split; [exact Hr_rng |].
  rewrite Hr_eq, p384_r2_limbs_val_eq, Ht_eq.
  pose proof p384_mod_range as [Hmp _].
  rewrite <- Z.mul_assoc, Z.mul_mod_idemp_l by lia.
  assert (Hr2_mod : (P384_P_R2_VAL * P384_P_RINV_VAL * P384_P_RINV_VAL) mod P384_MOD = 1)
    by (vm_compute; reflexivity).
  replace (limbs_val a * limbs_val b * P384_P_RINV_VAL * (P384_P_R2_VAL * P384_P_RINV_VAL))
    with ((limbs_val a * limbs_val b) * (P384_P_R2_VAL * P384_P_RINV_VAL * P384_P_RINV_VAL)) by ring.
  rewrite Z.mul_mod, Hr2_mod, Z.mul_1_r, Z.mod_mod by lia.
  reflexivity.
Qed.

Definition n384_sc_mul_limbs (a b : list Int.int) : list Int.int :=
  let t := cios_mont_mul N384_limbs P384_N_M0INV a b in
  cios_mont_mul N384_limbs P384_N_M0INV t N384_R2_limbs.

Theorem n384_sc_mul_mont_sound : forall a b,
  length a = 12%nat ->
  length b = 12%nat ->
  0 <= limbs_val a < N384_MOD ->
  0 <= limbs_val b < N384_MOD ->
  let res := n384_sc_mul_limbs a b in
  length res = 12%nat /\
  0 <= limbs_val res < N384_MOD /\
  limbs_val res = (limbs_val a * limbs_val b) mod N384_MOD.
Proof.
  intros a b Ha Hb Ha_rng Hb_rng.
  unfold n384_sc_mul_limbs.
  set (t := cios_mont_mul N384_limbs P384_N_M0INV a b).
  pose proof (n384_cios_mont_mul_sound a b Ha Hb Ha_rng Hb_rng) as [Ht_len [Ht_rng Ht_eq]].
  fold t in Ht_len, Ht_rng, Ht_eq.
  pose proof (n384_cios_mont_mul_sound t N384_R2_limbs Ht_len eq_refl Ht_rng
                ltac:(rewrite n384_r2_limbs_val_eq; exact n384_r2_range))
    as [Hr_len [Hr_rng Hr_eq]].
  split; [exact Hr_len |].
  split; [exact Hr_rng |].
  rewrite Hr_eq, n384_r2_limbs_val_eq, Ht_eq.
  pose proof n384_mod_range as [Hmn _].
  rewrite <- Z.mul_assoc, Z.mul_mod_idemp_l by lia.
  assert (Hr2_mod : (P384_N_R2_VAL * P384_N_RINV_VAL * P384_N_RINV_VAL) mod N384_MOD = 1)
    by (vm_compute; reflexivity).
  replace (limbs_val a * limbs_val b * P384_N_RINV_VAL * (P384_N_R2_VAL * P384_N_RINV_VAL))
    with ((limbs_val a * limbs_val b) * (P384_N_R2_VAL * P384_N_RINV_VAL * P384_N_RINV_VAL)) by ring.
  rewrite Z.mul_mod, Hr2_mod, Z.mul_1_r, Z.mod_mod by lia.
  reflexivity.
Qed.

(* ---- 12-Limb Modular Halving (fe_div2) Soundness ---- *)

Fixpoint limbs_shr1 (l : list Int.int) (top_bit : Z) : list Int.int :=
  match l with
  | [] => []
  | [w] => [Int.repr (Int.unsigned w / 2 + top_bit * 2147483648)]
  | w :: ((w_next :: _) as tl) =>
      Int.repr (Int.unsigned w / 2 + (Int.unsigned w_next mod 2) * 2147483648)
        :: limbs_shr1 tl top_bit
  end.

Lemma limbs_shr1_sound : forall l top_bit,
  (1 <= length l)%nat ->
  0 <= top_bit <= 1 ->
  length (limbs_shr1 l top_bit) = length l /\
  2 * limbs_val (limbs_shr1 l top_bit) + Int.unsigned (hd Int.zero l) mod 2 =
    limbs_val l + top_bit * B32 ^ (Z.of_nat (length l)).
Proof.
  induction l as [| w tl IH]; intros top_bit Hlen Htop.
  - simpl in Hlen. lia.
  - destruct tl as [| w2 tl2].
    + cbn [limbs_shr1 length limbs_val hd Z.of_nat]. rewrite Z.pow_1_r.
      pose proof (Int.unsigned_range w) as Hw.
      pose proof B32_eq as HB.
      assert (Hdm : Int.unsigned w = 2 * (Int.unsigned w / 2) + Int.unsigned w mod 2)
        by (apply Z.div_mod; lia).
      assert (Hfit : 0 <= Int.unsigned w / 2 + top_bit * 2147483648 <= Int.max_unsigned).
      { rewrite int_max_unsigned_B32, B32_eq.
        change Int.modulus with 4294967296 in Hw.
        assert (Int.unsigned w / 2 < 2147483648) by (apply Z.div_lt_upper_bound; lia).
        assert (0 <= Int.unsigned w / 2) by (apply Z.div_pos; lia).
        lia. }
      rewrite Int.unsigned_repr by exact Hfit.
      split; [reflexivity |].
      rewrite HB. lia.
    + specialize (IH top_bit ltac:(simpl; lia) Htop).
      destruct IH as [Hlen_tl Hval_tl].
      change (limbs_shr1 (w :: w2 :: tl2) top_bit)
        with (Int.repr (Int.unsigned w / 2 + (Int.unsigned w2 mod 2) * 2147483648)
              :: limbs_shr1 (w2 :: tl2) top_bit).
      simpl length in *.
      pose proof (Int.unsigned_range w) as Hw.
      pose proof (Int.unsigned_range w2) as Hw2.
      pose proof B32_eq as HB.
      assert (Hw2_mod : 0 <= Int.unsigned w2 mod 2 <= 1) by (pose proof (Z.mod_pos_bound (Int.unsigned w2) 2 ltac:(lia)); lia).
      assert (Hfit : 0 <= Int.unsigned w / 2 + (Int.unsigned w2 mod 2) * 2147483648 <= Int.max_unsigned).
      { rewrite int_max_unsigned_B32, B32_eq.
        change Int.modulus with 4294967296 in Hw.
        assert (Int.unsigned w / 2 < 2147483648) by (apply Z.div_lt_upper_bound; lia).
        assert (0 <= Int.unsigned w / 2) by (apply Z.div_pos; lia).
        lia. }
      split; [lia |].
      change (limbs_val (Int.repr (Int.unsigned w / 2 + (Int.unsigned w2 mod 2) * 2147483648)
                          :: limbs_shr1 (w2 :: tl2) top_bit))
        with (Int.unsigned (Int.repr (Int.unsigned w / 2 + (Int.unsigned w2 mod 2) * 2147483648))
              + B32 * limbs_val (limbs_shr1 (w2 :: tl2) top_bit)).
      change (limbs_val (w :: w2 :: tl2)) with (Int.unsigned w + B32 * limbs_val (w2 :: tl2)).
      change (hd Int.zero (w :: w2 :: tl2)) with w.
      rewrite Int.unsigned_repr by exact Hfit.
      rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      simpl hd in Hval_tl.
      assert (Hdm : Int.unsigned w = 2 * (Int.unsigned w / 2) + Int.unsigned w mod 2)
        by (apply Z.div_mod; lia).
      rewrite HB in *. nia.
Qed.

Definition fe_div2_limbs (a : list Int.int) : list Int.int :=
  let odd := Int.unsigned (hd Int.zero a) mod 2 in
  if Z.eq_dec odd 0 then
    limbs_shr1 a 0
  else
    let '(sum_fe, carry) := limbs_add_carry a P384_limbs 0 in
    limbs_shr1 sum_fe carry.

Lemma limbs_val_parity : forall l,
  (1 <= length l)%nat ->
  limbs_val l mod 2 = Int.unsigned (hd Int.zero l) mod 2.
Proof.
  intros [| w tl] Hlen; [simpl in Hlen; lia |].
  simpl.
  replace (B32 * limbs_val tl) with ((2147483648 * limbs_val tl) * 2)
    by (rewrite B32_eq; ring).
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Theorem fe_div2_limbs_sound : forall a,
  length a = 12%nat ->
  0 <= limbs_val a < P384_MOD ->
  let res := fe_div2_limbs a in
  length res = 12%nat /\
  0 <= limbs_val res < P384_MOD /\
  limbs_val res =
    (if Z.eq_dec (limbs_val a mod 2) 0
     then limbs_val a / 2
     else (limbs_val a + P384_MOD) / 2) /\
  (2 * limbs_val res) mod P384_MOD = limbs_val a.
Proof.
  intros a Ha Ha_rng.
  unfold fe_div2_limbs.
  rewrite <- limbs_val_parity by lia.
  pose proof p384_mod_range as Hp_rng.
  destruct (Z.eq_dec (limbs_val a mod 2) 0) as [Heven | Hodd].
  - pose proof (limbs_shr1_sound a 0 ltac:(lia) ltac:(lia)) as [Hlen Hval].
    rewrite <- limbs_val_parity, Heven in Hval by lia.
    assert (H2r : 2 * limbs_val (limbs_shr1 a 0) = limbs_val a) by lia.
    split; [lia |].
    split; [lia |].
    split.
    + symmetry. rewrite <- H2r, Z.mul_comm, Z.div_mul by lia. reflexivity.
    + rewrite H2r. apply Z.mod_small. exact Ha_rng.
  - destruct (limbs_add_carry a P384_limbs 0) as [sum_fe carry] eqn:Hadd.
    pose proof (limbs_add_carry_sound a P384_limbs 0 sum_fe carry ltac:(rewrite Ha; reflexivity) ltac:(lia) Hadd)
      as [Hs_len [Hcar Hs_val]].
    rewrite Ha, p384_limbs_val_eq in Hs_val.
    change (Z.of_nat 12) with 12 in Hs_val.
    rewrite <- r384_eq_pow in Hs_val.
    pose proof (limbs_shr1_sound sum_fe carry ltac:(lia) Hcar) as [Hr_len Hr_val].
    rewrite Hs_len, Ha in Hr_val.
    change (Z.of_nat 12) with 12 in Hr_val.
    rewrite <- r384_eq_pow in Hr_val.
    assert (Hp_odd : P384_MOD mod 2 = 1) by (vm_compute; reflexivity).
    assert (Ha_odd : limbs_val a mod 2 = 1).
    { pose proof (Z.mod_pos_bound (limbs_val a) 2 ltac:(lia)). lia. }
    assert (HR_even : R384 mod 2 = 0) by (vm_compute; reflexivity).
    assert (Hs_even : limbs_val sum_fe mod 2 = 0).
    { assert (Hs_eq : limbs_val sum_fe = limbs_val a + P384_MOD - carry * R384) by lia.
      rewrite Hs_eq.
      rewrite Zminus_mod, Zplus_mod, Ha_odd, Hp_odd, Z.mul_mod, HR_even, Z.mul_0_r by lia.
      vm_compute. reflexivity. }
    rewrite <- limbs_val_parity, Hs_even in Hr_val by lia.
    assert (H2r : 2 * limbs_val (limbs_shr1 sum_fe carry) = limbs_val a + P384_MOD) by lia.
    split; [lia |].
    split; [lia |].
    split.
    + symmetry. rewrite <- H2r, Z.mul_comm, Z.div_mul by lia. reflexivity.
    + rewrite H2r.
      replace (limbs_val a + P384_MOD) with (limbs_val a + 1 * P384_MOD) by ring.
      rewrite Z.mod_add by lia.
      apply Z.mod_small. exact Ha_rng.
Qed.
