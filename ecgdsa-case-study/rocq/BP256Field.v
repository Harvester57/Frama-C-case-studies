(* RFC 5639 brainpoolP256r1 / BSI TR-03111 Layer 1 8-Limb Field & Scalar Arithmetic Proofs.
 * Track B: Rocq 9.2 (Stdlib + compcert.lib.Integers).
 * Zero Admitted, zero custom axioms, closed under the global context.
 *
 * Proves:
 *   1. Exact 8-limb decoding and Bezout witness identities for BP256_MOD and N256_MOD
 *      (R^2 = R2 + K_R2 * M, R * R_INV = 1 + K_RINV * M, M * M0INV + 1 == 0 mod 2^32).
 *   2. 8-limb carry propagation (add, sub, mul-add, modular add/sub) over CompCert Int/Int64.
 *   3. Uniform 8x32-bit CIOS Montgomery multiplication soundness for both BP256_MOD and N256_MOD,
 *      plus two-call standard modular multiplication soundness.
 *   4. 8-limb modular halving (fe_div2) soundness over F_{BP256_MOD}.
 *   5. 32-byte big-endian octet-string conversion (OS2I / I2OS) bounds and round-trip soundness.
 *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Integers.
Import ListNotations.

Open Scope Z_scope.

(* ---- Radix, brainpoolP256r1 Field Prime, Curve Order, and Bezout Witnesses ---- *)

Definition B32 : Z := Int.modulus. (* 2^32 = 4294967296 *)
Definition R256 : Z :=
  115792089237316195423570985008687907853269984665640564039457584007913129639936.

Definition BP256_MOD : Z :=
  76884956397045344220809746629001649093037950200943055203735601445031516197751.

Definition N256_MOD : Z :=
  76884956397045344220809746629001649092737531784414529538755519063063536359079.

Definition BP256_P_M0INV : Z := 3472722361. (* 0xcefd89b9 *)

Definition BP256_P_R2_VAL : Z :=
  32156023942637025802416326150350294763201129674314193653954843699886174919532.

Definition BP256_P_RINV_VAL : Z :=
  65852420663605644901734997783807806055610561339092913539307758511636918676198.

Definition BP256_P_K_R2 : Z :=
  174387923961388282544796128030122301613519952162626652983249816104974707383564.

Definition BP256_P_K_RINV : Z :=
  99176610448940081234239962604620387296694782240891269323188401864646672091577.

Definition BP256_N_M0INV : Z := 3417575145. (* 0xcbb40ee9 *)

Definition BP256_N_R2_VAL : Z :=
  5042483004822901614874789568308983701303521148850175729145246489354481892518.

Definition BP256_N_RINV_VAL : Z :=
  17004526499804206167500431855266972408567603548881396709074877131595284923458.

Definition BP256_N_K_R2 : Z :=
  174387923961388282544796128030122301614201351313165684913003662805000631944982.

Definition BP256_N_K_RINV : Z :=
  25609556695792105329568841352745858137386889067322486274313983953959195512553.

(* ---- 8-Limb CompCert Int Representation (Little-Endian) ---- *)

Fixpoint limbs_val (l : list Int.int) : Z :=
  match l with
  | [] => 0
  | w :: tl => Int.unsigned w + B32 * limbs_val tl
  end.

Definition BP256_limbs : list Int.int :=
  [ Int.repr 527324023;  Int.repr 538134557;  Int.repr 3576045608; Int.repr 1849423395;
    Int.repr 2642644338; Int.repr 1046874768; Int.repr 2716772796; Int.repr 2851821531 ].

Definition N256_limbs : list Int.int :=
  [ Int.repr 2538100391; Int.repr 2417888898; Int.repr 3043075831; Int.repr 2352577187;
    Int.repr 2642644337; Int.repr 1046874768; Int.repr 2716772796; Int.repr 2851821531 ].

Definition BP256_R2_limbs : list Int.int :=
  [ Int.repr 2789628780; Int.repr 2365513595; Int.repr 1632456525; Int.repr 1557023782;
    Int.repr 1796917255; Int.repr 2716654285; Int.repr 3851780008; Int.repr 1192733217 ].

Definition N256_R2_limbs : list Int.int :=
  [ Int.repr 856882342;  Int.repr 3789084894; Int.repr 288679072;  Int.repr 4082964330;
    Int.repr 1820417200; Int.repr 2608801255; Int.repr 3273877346; Int.repr 187036089 ].

(* ---- Closed Ground Identities & Bezout Witnesses ---- *)

Theorem r256_eq_pow : R256 = B32 ^ 8.
Proof. vm_compute; reflexivity. Qed.

Theorem bp256_limbs_val_eq : limbs_val BP256_limbs = BP256_MOD.
Proof. vm_compute; reflexivity. Qed.

Theorem n256_limbs_val_eq : limbs_val N256_limbs = N256_MOD.
Proof. vm_compute; reflexivity. Qed.

Theorem bp256_r2_limbs_val_eq : limbs_val BP256_R2_limbs = BP256_P_R2_VAL.
Proof. vm_compute; reflexivity. Qed.

Theorem n256_r2_limbs_val_eq : limbs_val N256_R2_limbs = BP256_N_R2_VAL.
Proof. vm_compute; reflexivity. Qed.

Theorem bp256_m0inv_spec : (BP256_MOD * BP256_P_M0INV + 1) mod B32 = 0.
Proof. vm_compute; reflexivity. Qed.

Theorem n256_m0inv_spec : (N256_MOD * BP256_N_M0INV + 1) mod B32 = 0.
Proof. vm_compute; reflexivity. Qed.

Theorem bp256_bezout_r2 : R256 * R256 = BP256_P_R2_VAL + BP256_P_K_R2 * BP256_MOD.
Proof. vm_compute; reflexivity. Qed.

Theorem bp256_bezout_rinv : R256 * BP256_P_RINV_VAL = 1 + BP256_P_K_RINV * BP256_MOD.
Proof. vm_compute; reflexivity. Qed.

Theorem n256_bezout_r2 : R256 * R256 = BP256_N_R2_VAL + BP256_N_K_R2 * N256_MOD.
Proof. vm_compute; reflexivity. Qed.

Theorem n256_bezout_rinv : R256 * BP256_N_RINV_VAL = 1 + BP256_N_K_RINV * N256_MOD.
Proof. vm_compute; reflexivity. Qed.

Lemma bp256_mod_range : 0 < BP256_MOD < R256.
Proof. split; vm_compute; reflexivity. Qed.

Lemma n256_mod_range : 0 < N256_MOD < R256.
Proof. split; vm_compute; reflexivity. Qed.

Lemma bp256_r2_range : 0 <= BP256_P_R2_VAL < BP256_MOD.
Proof. split; [vm_compute; discriminate | vm_compute; reflexivity]. Qed.

Lemma n256_r2_range : 0 <= BP256_N_R2_VAL < N256_MOD.
Proof. split; [vm_compute; discriminate | vm_compute; reflexivity]. Qed.

(* ---- Basic Limb Bounds & Helpers ---- *)

Lemma B32_pos : 0 < B32.
Proof. unfold B32, Int.modulus, Int.wordsize, Wordsize_32.wordsize. vm_compute. reflexivity. Qed.

Lemma B32_eq : B32 = 4294967296.
Proof. unfold B32, Int.modulus, Int.wordsize, Wordsize_32.wordsize. vm_compute. reflexivity. Qed.

Lemma B32_pow8_step : B32 ^ 8 = B32 ^ 7 * B32.
Proof. vm_compute. reflexivity. Qed.

Lemma R256_step : R256 = B32 * B32 ^ 7.
Proof. vm_compute. reflexivity. Qed.

Lemma R256_eq_256_pow32 : R256 = 256 ^ 32.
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

(* ---- 8-Limb Carry Propagation: Addition & Subtraction ---- *)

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

(* ---- Modular Addition & Subtraction (Generic over 8-limb M < R256) ---- *)

Definition mod_add_limbs (m a b : list Int.int) : list Int.int :=
  let '(s, carry) := limbs_add_carry a b 0 in
  let '(d, borrow) := limbs_sub_borrow s m 0 in
  if Z_ge_dec carry borrow then d else s.

Theorem mod_add_limbs_sound : forall m a b,
  length m = 8%nat ->
  length a = 8%nat ->
  length b = 8%nat ->
  0 < limbs_val m < R256 ->
  0 <= limbs_val a < limbs_val m ->
  0 <= limbs_val b < limbs_val m ->
  let res := mod_add_limbs m a b in
  length res = 8%nat /\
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
  change (Z.of_nat 8) with 8 in *.
  rewrite <- r256_eq_pow in *.
  pose proof (limbs_val_range s) as Hs_rng. rewrite Hs_len, Ha in Hs_rng.
  change (Z.of_nat 8) with 8 in Hs_rng. rewrite <- r256_eq_pow in Hs_rng.
  pose proof (limbs_val_range d) as Hd_rng. rewrite Hd_len, Hs_len, Ha in Hd_rng.
  change (Z.of_nat 8) with 8 in Hd_rng. rewrite <- r256_eq_pow in Hd_rng.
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
  length m = 8%nat ->
  length a = 8%nat ->
  length b = 8%nat ->
  0 < limbs_val m < R256 ->
  0 <= limbs_val a < limbs_val m ->
  0 <= limbs_val b < limbs_val m ->
  let res := mod_sub_limbs m a b in
  length res = 8%nat /\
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
  change (Z.of_nat 8) with 8 in *.
  rewrite <- r256_eq_pow in *.
  pose proof (limbs_val_range d) as Hd_rng. rewrite Hd_len, Ha in Hd_rng.
  change (Z.of_nat 8) with 8 in Hd_rng. rewrite <- r256_eq_pow in Hd_rng.
  pose proof (limbs_val_range dp) as Hdp_rng. rewrite Hdp_len, Hd_len, Ha in Hdp_rng.
  change (Z.of_nat 8) with 8 in Hdp_rng. rewrite <- r256_eq_pow in Hdp_rng.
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

(* ---- 8-Limb Multiply-Accumulate (uint64_t Safe, Zero Overflow) ---- *)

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

(* ---- Uniform 8x32-bit CIOS Montgomery Multiplication ---- *)

(* Accumulator state: 8 low limbs t_lo + top carry limb t_hi (0 or 1). *)
Definition cios_step (m : list Int.int) (m0inv : Z) (b : list Int.int)
  (ai : Int.int) (state : list Int.int * Z) : (list Int.int * Z) * Int.int :=
  let '(t_lo, t_hi) := state in
  (* Pass 1: T1 = T + ai * b *)
  let '(t1_lo, c1) := limbs_mul_add ai b t_lo 0 in
  let top1 := t_hi + c1 in
  let t1_8 := top1 mod B32 in
  let t9 := top1 / B32 in
  (* Pass 2: q = (t1_lo[0] * m0inv) mod B32, T2 = (T1 + q * m) / B32 *)
  let t0 := hd Int.zero t1_lo in
  let q := Int.repr ((Int.unsigned t0 * m0inv) mod B32) in
  let '(t2_full, c2) := limbs_mul_add q m t1_lo 0 in
  let top2 := t1_8 + c2 in
  let t2_7 := Int.repr (top2 mod B32) in
  let t2_hi := t9 + top2 / B32 in
  let t2_lo := tl t2_full ++ [t2_7] in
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
  length m = 8%nat ->
  length b = 8%nat ->
  length t_lo = 8%nat ->
  0 < limbs_val m < R256 ->
  (limbs_val m * m0inv + 1) mod B32 = 0 ->
  0 <= m0inv < B32 ->
  0 <= limbs_val b < limbs_val m ->
  0 <= t_hi <= 1 ->
  0 <= limbs_val t_lo + t_hi * R256 < 2 * limbs_val m ->
  cios_step m m0inv b ai (t_lo, t_hi) = ((t_lo', t_hi'), q) ->
  length t_lo' = 8%nat /\
  0 <= t_hi' /\
  B32 * (limbs_val t_lo' + t_hi' * R256) =
    (limbs_val t_lo + t_hi * R256) + Int.unsigned ai * limbs_val b + Int.unsigned q * limbs_val m.
Proof.
  intros m m0inv b ai t_lo t_hi t_lo' t_hi' q
         Hm Hb Ht Hm_rng Hm0 Hm0_rng Hb_rng Hthi HT_rng Hstep.
  unfold cios_step in Hstep.
  destruct (limbs_mul_add ai b t_lo 0) as [t1_lo c1] eqn:Hpass1.
  set (top1 := t_hi + c1) in *.
  set (t1_8 := top1 mod B32) in *.
  set (t9 := top1 / B32) in *.
  set (t0 := hd Int.zero t1_lo) in *.
  set (qv := Int.repr ((Int.unsigned t0 * m0inv) mod B32)) in *.
  destruct (limbs_mul_add qv m t1_lo 0) as [t2_full c2] eqn:Hpass2.
  set (top2 := t1_8 + c2) in *.
  set (t2_7 := Int.repr (top2 mod B32)) in *.
  inversion Hstep; subst; clear Hstep.
  pose proof B32_pos as HB.
  pose proof (limbs_mul_add_sound ai b t_lo 0 t1_lo c1 ltac:(lia) ltac:(lia) Hpass1)
    as [Ht1_len [Hc1 Ht1_val]].
  pose proof (limbs_mul_add_sound qv m t1_lo 0 t2_full c2 ltac:(lia) ltac:(lia) Hpass2)
    as [Ht2_len [Hc2 Ht2_val]].
  rewrite Hb in Ht1_val. rewrite Hm in Ht2_val.
  change (Z.of_nat 8) with 8 in *.
  rewrite <- r256_eq_pow in *.
  assert (Hlen_out : length (tl t2_full ++ [t2_7]) = 8%nat).
  { rewrite length_app. destruct t2_full; simpl in *; lia. }
  assert (Ht1_8_rng : 0 <= t1_8 < B32) by (apply Z.mod_pos_bound; lia).
  assert (Ht9_nn : 0 <= t9) by (apply Z.div_pos; unfold top1; lia).
  assert (Htop2_nn : 0 <= top2) by (unfold top2; lia).
  assert (Htop2_div_nn : 0 <= top2 / B32) by (apply Z.div_pos; lia).
  assert (Hhd_zero : Int.unsigned (hd Int.zero t2_full) = 0).
  { rewrite <- limbs_val_mod_B32 by lia.
    assert (Hmod_eq : limbs_val t2_full mod B32 =
                      (limbs_val t1_lo + Int.unsigned qv * limbs_val m) mod B32).
    { replace (limbs_val t2_full) with
        ((limbs_val t1_lo + Int.unsigned qv * limbs_val m) + (- c2 * B32 ^ 7) * B32).
      - rewrite Z.mod_add by lia. reflexivity.
      - rewrite r256_eq_pow in Ht2_val.
        rewrite B32_pow8_step in Ht2_val.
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
  assert (Htlo'_val : limbs_val (tl t2_full ++ [t2_7]) =
                      limbs_val (tl t2_full) + B32 ^ 7 * (top2 mod B32)).
  { rewrite limbs_val_app.
    assert (Hlen_tl : length (tl t2_full) = 7%nat) by (destruct t2_full; simpl in *; lia).
    rewrite Hlen_tl. change (Z.of_nat 7) with 7.
    simpl limbs_val. unfold t2_7.
    rewrite int_unsigned_repr_mod by lia. ring. }
  assert (Ht2_split : limbs_val t2_full = B32 * limbs_val (tl t2_full)).
  { pose proof (hd_tl_limbs_val t2_full ltac:(lia)) as Hht.
    rewrite Hhd_zero in Hht. lia. }
  pose proof (Z.div_mod top1 B32 ltac:(lia)) as Hdm1.
  pose proof (Z.div_mod top2 B32 ltac:(lia)) as Hdm2.
  pose proof R256_step as HR256_step.
  split; [exact Hlen_out |].
  split; [lia |].
  rewrite Htlo'_val.
  unfold t9, t1_8, top1, top2 in *.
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
  length m = 8%nat ->
  length b = 8%nat ->
  length t_lo = 8%nat ->
  0 < limbs_val m < R256 ->
  (limbs_val m * m0inv + 1) mod B32 = 0 ->
  0 <= m0inv < B32 ->
  0 <= limbs_val b < limbs_val m ->
  0 <= t_hi <= 1 ->
  0 <= limbs_val t_lo + t_hi * R256 < 2 * limbs_val m ->
  cios_loop m m0inv b a_rem (t_lo, t_hi) = ((t_lo', t_hi'), qs) ->
  length t_lo' = 8%nat /\
  length qs = length a_rem /\
  0 <= t_hi' <= 1 /\
  0 <= limbs_val t_lo' + t_hi' * R256 < 2 * limbs_val m /\
  B32 ^ (Z.of_nat (length a_rem)) * (limbs_val t_lo' + t_hi' * R256) =
    (limbs_val t_lo + t_hi * R256) +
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
    rewrite Ht1_len in Ht1_lo_rng. change (Z.of_nat 8) with 8 in Ht1_lo_rng.
    rewrite <- r256_eq_pow in Ht1_lo_rng.
    assert (HT1_lt : limbs_val t1_lo + t1_hi * R256 < 2 * limbs_val m) by nia.
    assert (HT1_nn : 0 <= limbs_val t1_lo + t1_hi * R256) by nia.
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
  let '((t_lo, t_hi), _) := cios_loop m m0inv b a (repeat Int.zero 8, 0) in
  let '(d, borrow) := limbs_sub_borrow t_lo m 0 in
  if Z_ge_dec t_hi borrow then d else t_lo.

Theorem cios_mont_mul_generic_sound : forall m m0inv rinv k_rinv a b,
  length m = 8%nat ->
  length a = 8%nat ->
  length b = 8%nat ->
  0 < limbs_val m < R256 ->
  (limbs_val m * m0inv + 1) mod B32 = 0 ->
  0 <= m0inv < B32 ->
  R256 * rinv = 1 + k_rinv * limbs_val m ->
  0 <= limbs_val a < limbs_val m ->
  0 <= limbs_val b < limbs_val m ->
  let res := cios_mont_mul m m0inv a b in
  length res = 8%nat /\
  0 <= limbs_val res < limbs_val m /\
  limbs_val res = (limbs_val a * limbs_val b * rinv) mod limbs_val m.
Proof.
  intros m m0inv rinv k_rinv a b Hm Ha Hb Hm_rng Hm0 Hm0_rng Hbez Ha_rng Hb_rng.
  unfold cios_mont_mul.
  destruct (cios_loop m m0inv b a (repeat Int.zero 8, 0)) as [[t_lo t_hi] qs] eqn:Hloop.
  destruct (limbs_sub_borrow t_lo m 0) as [d borrow] eqn:Hsub.
  assert (Hz_len : length (repeat Int.zero 8) = 8%nat) by apply zero_limbs_len.
  assert (Hz_val : limbs_val (repeat Int.zero 8) = 0) by apply zero_limbs_val.
  pose proof (cios_loop_sound m m0inv b a (repeat Int.zero 8) 0 t_lo t_hi qs
                Hm Hb Hz_len Hm_rng Hm0 Hm0_rng Hb_rng ltac:(lia) ltac:(lia) Hloop)
    as [Ht_len [Hqs_len [Hthi [HT_rng HT_eq]]]].
  rewrite Ha, Hz_val in HT_eq.
  change (Z.of_nat 8) with 8 in HT_eq.
  rewrite <- r256_eq_pow in HT_eq.
  pose proof (limbs_sub_borrow_sound t_lo m 0 d borrow ltac:(lia) ltac:(lia) Hsub)
    as [Hd_len [Hbor Hd_val]].
  rewrite Ht_len in Hd_val. change (Z.of_nat 8) with 8 in Hd_val.
  rewrite <- r256_eq_pow in Hd_val.
  pose proof (limbs_val_range t_lo) as Ht_rng.
  rewrite Ht_len in Ht_rng. change (Z.of_nat 8) with 8 in Ht_rng.
  rewrite <- r256_eq_pow in Ht_rng.
  pose proof (limbs_val_range d) as Hd_rng.
  rewrite Hd_len, Ht_len in Hd_rng. change (Z.of_nat 8) with 8 in Hd_rng.
  rewrite <- r256_eq_pow in Hd_rng.
  destruct (Z_ge_dec t_hi borrow) as [Hge | Hlt].
  - assert (Htb : t_hi = borrow) by nia.
    assert (Hd_eq : limbs_val d = limbs_val t_lo + t_hi * R256 - limbs_val m) by nia.
    assert (Hd_canon : 0 <= limbs_val d < limbs_val m) by lia.
    split; [lia |].
    split; [exact Hd_canon |].
    symmetry.
    set (q_tot := limbs_val qs - R256).
    assert (Hmul_R : limbs_val d * R256 = limbs_val a * limbs_val b + q_tot * limbs_val m).
    { unfold q_tot. nia. }
    set (k_wit := limbs_val d * k_rinv - q_tot * rinv).
    assert (Hmod_eq : limbs_val a * limbs_val b * rinv = limbs_val d + k_wit * limbs_val m).
    { unfold k_wit.
      assert (H1 : limbs_val d * (R256 * rinv) = (limbs_val a * limbs_val b + q_tot * limbs_val m) * rinv).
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
    assert (Hmul_R : limbs_val t_lo * R256 = limbs_val a * limbs_val b + limbs_val qs * limbs_val m) by nia.
    set (k_wit := limbs_val t_lo * k_rinv - limbs_val qs * rinv).
    assert (Hmod_eq : limbs_val a * limbs_val b * rinv = limbs_val t_lo + k_wit * limbs_val m).
    { unfold k_wit.
      assert (H1 : limbs_val t_lo * (R256 * rinv) = (limbs_val a * limbs_val b + limbs_val qs * limbs_val m) * rinv).
      { rewrite Z.mul_assoc, Hmul_R. reflexivity. }
      rewrite Hbez in H1.
      assert (H2 : limbs_val t_lo * (1 + k_rinv * limbs_val m) - limbs_val qs * limbs_val m * rinv =
                   limbs_val t_lo + (limbs_val t_lo * k_rinv - limbs_val qs * rinv) * limbs_val m) by ring.
      lia. }
    rewrite Hmod_eq, Z.mod_add by lia.
    apply Z.mod_small. exact Ht_canon.
Qed.

(* ---- Instantiated CIOS Montgomery & Standard Modular Multiplication ---- *)

Theorem bp256_cios_mont_mul_sound : forall a b,
  length a = 8%nat ->
  length b = 8%nat ->
  0 <= limbs_val a < BP256_MOD ->
  0 <= limbs_val b < BP256_MOD ->
  let res := cios_mont_mul BP256_limbs BP256_P_M0INV a b in
  length res = 8%nat /\
  0 <= limbs_val res < BP256_MOD /\
  limbs_val res = (limbs_val a * limbs_val b * BP256_P_RINV_VAL) mod BP256_MOD.
Proof.
  intros a b Ha Hb Ha_rng Hb_rng.
  pose proof (cios_mont_mul_generic_sound
                BP256_limbs BP256_P_M0INV BP256_P_RINV_VAL BP256_P_K_RINV a b
                eq_refl Ha Hb) as Hgen.
  rewrite bp256_limbs_val_eq in Hgen.
  apply Hgen; try assumption.
  - exact bp256_mod_range.
  - exact bp256_m0inv_spec.
  - unfold BP256_P_M0INV. rewrite B32_eq. lia.
  - exact bp256_bezout_rinv.
Qed.

Theorem n256_cios_mont_mul_sound : forall a b,
  length a = 8%nat ->
  length b = 8%nat ->
  0 <= limbs_val a < N256_MOD ->
  0 <= limbs_val b < N256_MOD ->
  let res := cios_mont_mul N256_limbs BP256_N_M0INV a b in
  length res = 8%nat /\
  0 <= limbs_val res < N256_MOD /\
  limbs_val res = (limbs_val a * limbs_val b * BP256_N_RINV_VAL) mod N256_MOD.
Proof.
  intros a b Ha Hb Ha_rng Hb_rng.
  pose proof (cios_mont_mul_generic_sound
                N256_limbs BP256_N_M0INV BP256_N_RINV_VAL BP256_N_K_RINV a b
                eq_refl Ha Hb) as Hgen.
  rewrite n256_limbs_val_eq in Hgen.
  apply Hgen; try assumption.
  - exact n256_mod_range.
  - exact n256_m0inv_spec.
  - unfold BP256_N_M0INV. rewrite B32_eq. lia.
  - exact n256_bezout_rinv.
Qed.

Definition bp256_fe_mul_limbs (a b : list Int.int) : list Int.int :=
  let t := cios_mont_mul BP256_limbs BP256_P_M0INV a b in
  cios_mont_mul BP256_limbs BP256_P_M0INV t BP256_R2_limbs.

Theorem bp256_mont_mul_correct : forall a b,
  length a = 8%nat ->
  length b = 8%nat ->
  0 <= limbs_val a < BP256_MOD ->
  0 <= limbs_val b < BP256_MOD ->
  let res := bp256_fe_mul_limbs a b in
  length res = 8%nat /\
  0 <= limbs_val res < BP256_MOD /\
  limbs_val res = (limbs_val a * limbs_val b) mod BP256_MOD.
Proof.
  intros a b Ha Hb Ha_rng Hb_rng.
  unfold bp256_fe_mul_limbs.
  set (t := cios_mont_mul BP256_limbs BP256_P_M0INV a b).
  pose proof (bp256_cios_mont_mul_sound a b Ha Hb Ha_rng Hb_rng) as [Ht_len [Ht_rng Ht_eq]].
  fold t in Ht_len, Ht_rng, Ht_eq.
  pose proof (bp256_cios_mont_mul_sound t BP256_R2_limbs Ht_len eq_refl Ht_rng
                ltac:(rewrite bp256_r2_limbs_val_eq; exact bp256_r2_range))
    as [Hr_len [Hr_rng Hr_eq]].
  split; [exact Hr_len |].
  split; [exact Hr_rng |].
  rewrite Hr_eq, bp256_r2_limbs_val_eq, Ht_eq.
  pose proof bp256_mod_range as [Hmp _].
  rewrite <- Z.mul_assoc, Z.mul_mod_idemp_l by lia.
  assert (Hr2_mod : (BP256_P_R2_VAL * BP256_P_RINV_VAL * BP256_P_RINV_VAL) mod BP256_MOD = 1)
    by (vm_compute; reflexivity).
  replace (limbs_val a * limbs_val b * BP256_P_RINV_VAL * (BP256_P_R2_VAL * BP256_P_RINV_VAL))
    with ((limbs_val a * limbs_val b) * (BP256_P_R2_VAL * BP256_P_RINV_VAL * BP256_P_RINV_VAL)) by ring.
  rewrite Z.mul_mod, Hr2_mod, Z.mul_1_r, Z.mod_mod by lia.
  reflexivity.
Qed.

Definition n256_sc_mul_limbs (a b : list Int.int) : list Int.int :=
  let t := cios_mont_mul N256_limbs BP256_N_M0INV a b in
  cios_mont_mul N256_limbs BP256_N_M0INV t N256_R2_limbs.

Theorem n256_mont_mul_correct : forall a b,
  length a = 8%nat ->
  length b = 8%nat ->
  0 <= limbs_val a < N256_MOD ->
  0 <= limbs_val b < N256_MOD ->
  let res := n256_sc_mul_limbs a b in
  length res = 8%nat /\
  0 <= limbs_val res < N256_MOD /\
  limbs_val res = (limbs_val a * limbs_val b) mod N256_MOD.
Proof.
  intros a b Ha Hb Ha_rng Hb_rng.
  unfold n256_sc_mul_limbs.
  set (t := cios_mont_mul N256_limbs BP256_N_M0INV a b).
  pose proof (n256_cios_mont_mul_sound a b Ha Hb Ha_rng Hb_rng) as [Ht_len [Ht_rng Ht_eq]].
  fold t in Ht_len, Ht_rng, Ht_eq.
  pose proof (n256_cios_mont_mul_sound t N256_R2_limbs Ht_len eq_refl Ht_rng
                ltac:(rewrite n256_r2_limbs_val_eq; exact n256_r2_range))
    as [Hr_len [Hr_rng Hr_eq]].
  split; [exact Hr_len |].
  split; [exact Hr_rng |].
  rewrite Hr_eq, n256_r2_limbs_val_eq, Ht_eq.
  pose proof n256_mod_range as [Hmn _].
  rewrite <- Z.mul_assoc, Z.mul_mod_idemp_l by lia.
  assert (Hr2_mod : (BP256_N_R2_VAL * BP256_N_RINV_VAL * BP256_N_RINV_VAL) mod N256_MOD = 1)
    by (vm_compute; reflexivity).
  replace (limbs_val a * limbs_val b * BP256_N_RINV_VAL * (BP256_N_R2_VAL * BP256_N_RINV_VAL))
    with ((limbs_val a * limbs_val b) * (BP256_N_R2_VAL * BP256_N_RINV_VAL * BP256_N_RINV_VAL)) by ring.
  rewrite Z.mul_mod, Hr2_mod, Z.mul_1_r, Z.mod_mod by lia.
  reflexivity.
Qed.

(* ---- 8-Limb Modular Halving (fe_div2) Soundness ---- *)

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
      assert (Hw2_mod : 0 <= Int.unsigned w2 mod 2 <= 1)
        by (pose proof (Z.mod_pos_bound (Int.unsigned w2) 2 ltac:(lia)); lia).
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
    let '(sum_fe, carry) := limbs_add_carry a BP256_limbs 0 in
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
  length a = 8%nat ->
  0 <= limbs_val a < BP256_MOD ->
  let res := fe_div2_limbs a in
  length res = 8%nat /\
  0 <= limbs_val res < BP256_MOD /\
  limbs_val res =
    (if Z.eq_dec (limbs_val a mod 2) 0
     then limbs_val a / 2
     else (limbs_val a + BP256_MOD) / 2) /\
  (2 * limbs_val res) mod BP256_MOD = limbs_val a.
Proof.
  intros a Ha Ha_rng.
  unfold fe_div2_limbs.
  rewrite <- limbs_val_parity by lia.
  pose proof bp256_mod_range as Hp_rng.
  destruct (Z.eq_dec (limbs_val a mod 2) 0) as [Heven | Hodd].
  - pose proof (limbs_shr1_sound a 0 ltac:(lia) ltac:(lia)) as [Hlen Hval].
    rewrite <- limbs_val_parity, Heven in Hval by lia.
    assert (H2r : 2 * limbs_val (limbs_shr1 a 0) = limbs_val a) by lia.
    split; [lia |].
    split; [lia |].
    split.
    + symmetry. rewrite <- H2r, Z.mul_comm, Z.div_mul by lia. reflexivity.
    + rewrite H2r. apply Z.mod_small. exact Ha_rng.
  - destruct (limbs_add_carry a BP256_limbs 0) as [sum_fe carry] eqn:Hadd.
    pose proof (limbs_add_carry_sound a BP256_limbs 0 sum_fe carry ltac:(rewrite Ha; reflexivity) ltac:(lia) Hadd)
      as [Hs_len [Hcar Hs_val]].
    rewrite Ha, bp256_limbs_val_eq in Hs_val.
    change (Z.of_nat 8) with 8 in Hs_val.
    rewrite <- r256_eq_pow in Hs_val.
    pose proof (limbs_shr1_sound sum_fe carry ltac:(lia) Hcar) as [Hr_len Hr_val].
    rewrite Hs_len, Ha in Hr_val.
    change (Z.of_nat 8) with 8 in Hr_val.
    rewrite <- r256_eq_pow in Hr_val.
    assert (Hp_odd : BP256_MOD mod 2 = 1) by (vm_compute; reflexivity).
    assert (Ha_odd : limbs_val a mod 2 = 1).
    { pose proof (Z.mod_pos_bound (limbs_val a) 2 ltac:(lia)). lia. }
    assert (HR_even : R256 mod 2 = 0) by (vm_compute; reflexivity).
    assert (Hs_even : limbs_val sum_fe mod 2 = 0).
    { assert (Hs_eq : limbs_val sum_fe = limbs_val a + BP256_MOD - carry * R256) by lia.
      rewrite Hs_eq.
      rewrite Zminus_mod, Zplus_mod, Ha_odd, Hp_odd, Z.mul_mod, HR_even, Z.mul_0_r by lia.
      vm_compute. reflexivity. }
    rewrite <- limbs_val_parity, Hs_even in Hr_val by lia.
    assert (H2r : 2 * limbs_val (limbs_shr1 sum_fe carry) = limbs_val a + BP256_MOD) by lia.
    split; [lia |].
    split; [lia |].
    split.
    + symmetry. rewrite <- H2r, Z.mul_comm, Z.div_mul by lia. reflexivity.
    + rewrite H2r.
      replace (limbs_val a + BP256_MOD) with (limbs_val a + 1 * BP256_MOD) by ring.
      rewrite Z.mod_add by lia.
      apply Z.mod_small. exact Ha_rng.
Qed.

(* ---- 32-Byte Big-Endian Octet-String Conversions (BSI TR-03111 OS2I / I2OS) ---- *)

Definition valid_bytes (bs : list Z) : Prop :=
  Forall (fun b => 0 <= b < 256) bs.

Fixpoint os2i_acc (acc : Z) (bs : list Z) : Z :=
  match bs with
  | [] => acc
  | b :: tl => os2i_acc (acc * 256 + b) tl
  end.

Definition OS2I (bs : list Z) : Z := os2i_acc 0 bs.

Fixpoint i2os_le (k : nat) (x : Z) : list Z :=
  match k with
  | O => []
  | S k' => (x mod 256) :: i2os_le k' (x / 256)
  end.

Definition I2OS_len (k : nat) (x : Z) : list Z := rev (i2os_le k x).

Definition I2OS (x : Z) : list Z := I2OS_len 32 x.

Lemma os2i_acc_app : forall bs1 bs2 acc,
  os2i_acc acc (bs1 ++ bs2) = os2i_acc (os2i_acc acc bs1) bs2.
Proof.
  induction bs1 as [| b tl IH]; intros bs2 acc; simpl; [reflexivity | apply IH].
Qed.

Lemma os2i_acc_shift : forall bs acc,
  os2i_acc acc bs = acc * 256 ^ Z.of_nat (length bs) + os2i_acc 0 bs.
Proof.
  induction bs as [| b tl IH]; intro acc.
  - cbn [os2i_acc length Z.of_nat]. rewrite Z.pow_0_r. ring.
  - simpl os2i_acc.
    rewrite (IH (acc * 256 + b)), (IH b).
    simpl length. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    ring.
Qed.

Lemma OS2I_app : forall bs1 bs2,
  OS2I (bs1 ++ bs2) = OS2I bs1 * 256 ^ Z.of_nat (length bs2) + OS2I bs2.
Proof.
  intros bs1 bs2. unfold OS2I.
  rewrite os2i_acc_app, os2i_acc_shift. reflexivity.
Qed.

Lemma OS2I_cons : forall b bs,
  OS2I (b :: bs) = b * 256 ^ Z.of_nat (length bs) + OS2I bs.
Proof.
  intros b bs. unfold OS2I. simpl os2i_acc.
  rewrite os2i_acc_shift. ring.
Qed.

Lemma OS2I_snoc : forall bs b,
  OS2I (bs ++ [b]) = OS2I bs * 256 + b.
Proof.
  intros bs b. rewrite OS2I_app.
  cbn [length Z.of_nat OS2I os2i_acc].
  rewrite Z.pow_1_r. ring.
Qed.

Lemma os2i_bounds_len : forall bs,
  valid_bytes bs ->
  0 <= OS2I bs < 256 ^ Z.of_nat (length bs).
Proof.
  induction bs as [| b tl IH]; intro Hv.
  - cbn [OS2I os2i_acc length Z.of_nat]. rewrite Z.pow_0_r. lia.
  - inversion Hv as [| ? ? Hb Htl]; subst.
    specialize (IH Htl).
    rewrite OS2I_cons.
    simpl length. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    assert (Hp : 0 < 256 ^ Z.of_nat (length tl)) by (apply Z.pow_pos_nonneg; lia).
    nia.
Qed.

Theorem os2i_bounds : forall bs,
  length bs = 32%nat ->
  valid_bytes bs ->
  0 <= OS2I bs < R256.
Proof.
  intros bs Hlen Hv.
  pose proof (os2i_bounds_len bs Hv) as Hb.
  rewrite Hlen in Hb. change (Z.of_nat 32) with 32 in Hb.
  rewrite R256_eq_256_pow32. exact Hb.
Qed.

Lemma i2os_len_props : forall k x,
  0 <= x ->
  length (I2OS_len k x) = k /\
  valid_bytes (I2OS_len k x) /\
  OS2I (I2OS_len k x) = x mod (256 ^ Z.of_nat k).
Proof.
  induction k as [| k' IH]; intros x Hx.
  - cbn [I2OS_len i2os_le rev length OS2I os2i_acc Z.of_nat].
    rewrite Z.pow_0_r, Z.mod_1_r.
    split; [reflexivity | split; [constructor | reflexivity]].
  - assert (Hdiv_nn : 0 <= x / 256) by (apply Z.div_pos; lia).
    destruct (IH (x / 256) Hdiv_nn) as [Hlen [Hval Hos]].
    unfold I2OS_len in *. simpl i2os_le. simpl rev.
    assert (Hmod_b : 0 <= x mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    split.
    + rewrite length_app. simpl. lia.
    + split.
      * unfold valid_bytes in *. apply Forall_app. split; [exact Hval | repeat constructor; lia].
      * rewrite OS2I_snoc, Hos.
        rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
        assert (Hpk : 0 < 256 ^ Z.of_nat k') by (apply Z.pow_pos_nonneg; lia).
        pose proof (Z.div_mod x 256 ltac:(lia)) as Hdm1.
        pose proof (Z.div_mod (x / 256) (256 ^ Z.of_nat k') ltac:(lia)) as Hdm2.
        pose proof (Z.mod_pos_bound (x / 256) (256 ^ Z.of_nat k') ltac:(lia)) as Hmb2.
        assert (Hx_eq : x = (((x / 256) mod 256 ^ Z.of_nat k') * 256 + x mod 256) +
                            ((x / 256) / 256 ^ Z.of_nat k') * (256 * 256 ^ Z.of_nat k')) by nia.
        symmetry.
        rewrite Hx_eq at 1.
        rewrite Z.mod_add by nia.
        apply Z.mod_small. nia.
Qed.

Theorem os2i_i2os_roundtrip : forall x,
  0 <= x < R256 ->
  length (I2OS x) = 32%nat /\
  valid_bytes (I2OS x) /\
  OS2I (I2OS x) = x.
Proof.
  intros x Hx.
  unfold I2OS.
  destruct (i2os_len_props 32 x ltac:(lia)) as [Hlen [Hval Hos]].
  split; [exact Hlen |].
  split; [exact Hval |].
  rewrite Hos. change (Z.of_nat 32) with 32.
  rewrite <- R256_eq_256_pow32.
  apply Z.mod_small. exact Hx.
Qed.

Lemma i2os_os2i_len_roundtrip : forall bs,
  valid_bytes bs ->
  I2OS_len (length bs) (OS2I bs) = bs.
Proof.
  induction bs as [| b tl IH] using rev_ind; intro Hv.
  - reflexivity.
  - unfold valid_bytes in Hv. apply Forall_app in Hv.
    destruct Hv as [Htl Hb_all].
    inversion Hb_all as [| ? ? Hb _]; subst.
    rewrite length_app, OS2I_snoc.
    replace (length tl + length [b])%nat with (S (length tl)) by (simpl; lia).
    unfold I2OS_len in *. simpl i2os_le. simpl rev.
    assert (Hmod : (OS2I tl * 256 + b) mod 256 = b).
    { rewrite Z.add_comm, Z.mod_add by lia. apply Z.mod_small. exact Hb. }
    assert (Hdiv : (OS2I tl * 256 + b) / 256 = OS2I tl).
    { rewrite Z.add_comm, Z.div_add by lia.
      rewrite Z.div_small by exact Hb. lia. }
    rewrite Hmod, Hdiv.
    rewrite (IH Htl). reflexivity.
Qed.

Theorem i2os_os2i_roundtrip : forall bs,
  length bs = 32%nat ->
  valid_bytes bs ->
  I2OS (OS2I bs) = bs.
Proof.
  intros bs Hlen Hv.
  unfold I2OS. rewrite <- Hlen.
  apply i2os_os2i_len_roundtrip. exact Hv.
Qed.
