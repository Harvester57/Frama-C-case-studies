(* RFC 5639 brainpoolP384r1 / BSI TR-03111 Layer 1 12-Limb Field & Scalar Arithmetic Proofs.
 * Track B: Rocq 9.2 (Stdlib + compcert.lib.Integers).
 * Zero Admitted, zero custom axioms, closed under the global context.
 *
 * Proves:
 *   1. Exact 12-limb decoding and Bezout witness identities for BP384_MOD and N384_MOD
 *      (R^2 = R2 + K_R2 * M, R * R_INV = 1 + K_RINV * M, M * M0INV + 1 == 0 mod 2^32).
 *   2. 12-limb modular addition and subtraction over CompCert Int/Int64.
 *   3. Uniform 12x32-bit CIOS Montgomery multiplication soundness for both BP384_MOD and N384_MOD,
 *      plus two-call standard modular multiplication soundness.
 *   4. 12-limb modular halving (fe384_div2_limbs) soundness over F_{BP384_MOD}.
 *   5. 48-byte big-endian octet-string conversion (OS2I / I2OS_384) bounds and round-trip soundness.
 *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Integers.
From BP256Verified Require Import BP256Field.
Import ListNotations.

Open Scope Z_scope.

(* ---- Radix, brainpoolP384r1 Field Prime, Curve Order, and Bezout Witnesses ---- *)

Definition R384 : Z :=
  39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306816.

Definition BP384_MOD : Z :=
  21659270770119316173069236842332604979796116387017648600081618503821089934025961822236561982844534088440708417973331.

Definition N384_MOD : Z :=
  21659270770119316173069236842332604979796116387017648600075645274821611501358515537962695117368903252229601718723941.

Definition BP384_P_M0INV : Z := 3936274469. (* 0xea9ec825 *)

Definition BP384_P_R2_VAL : Z :=
  8426440471245252633769813172389484433593266400767424894588335915141804636542574616064446312964430783135855739816926.

Definition BP384_P_RINV_VAL : Z :=
  13863646018646209333740892011039825732170258578848704784842119099035683993228015464974137323991566552638561297681390.

Definition BP384_P_K_R2 : Z :=
  71679148793990373731590786781896100257488405667764085377632650348952964405541657849751335463234859159261926358411030.

Definition BP384_P_K_RINV : Z :=
  25220399713776161924014693785453247331399057856173556582263767240224753146379659388829900702524733970655301341202469.

Definition BP384_N_M0INV : Z := 1555413907. (* 0x5cb5bb93 *)

Definition BP384_N_R2_VAL : Z :=
  1986801507845286886203566920717649485092811053575553065844690747095357827509222646301575274579209779744251795938446.

Definition BP384_N_RINV_VAL : Z :=
  8180747216125201899248449645362794072309746807122277740672793307030568556289218293196694011376468042074383794125853.

Definition BP384_N_K_R2 : Z :=
  71679148793990373731590786781896100257488405667764085377652418141450617095734575511168294756305611528032712533680010.

Definition BP384_N_K_RINV : Z :=
  14882211683026408858121699497283207946135817995053800148294431094188026308984045564297373481422154952516908501810067.

(* ---- 12-Limb CompCert Int Representation (Little-Endian) ---- *)

Definition BP384_limbs : list Int.int :=
  [ Int.repr 822602835;  Int.repr 2269577235; Int.repr 2417826417; Int.repr 2899552041;
    Int.repr 2142703907; Int.repr 313645593;  Int.repr 3981727412; Int.repr 355430665;
    Int.repr 1357267423; Int.repr 257781630;  Int.repr 2738384168; Int.repr 2360942210 ].

Definition N384_limbs : list Int.int :=
  [ Int.repr 3909379429; Int.repr 998781442;  Int.repr 1803535120; Int.repr 3476731567;
    Int.repr 2885952935; Int.repr 521563756;  Int.repr 3981727411; Int.repr 355430665;
    Int.repr 1357267423; Int.repr 257781630;  Int.repr 2738384168; Int.repr 2360942210 ].

Definition BP384_R2_limbs : list Int.int :=
  [ Int.repr 1085688798; Int.repr 142405631;  Int.repr 1031788901; Int.repr 1397916468;
    Int.repr 3381921945; Int.repr 2385050012; Int.repr 2568541615; Int.repr 1645478289;
    Int.repr 2776499500; Int.repr 3586584379; Int.repr 395180098;  Int.repr 918513795 ].

Definition N384_R2_limbs : list Int.int :=
  [ Int.repr 3732348046; Int.repr 2890847138; Int.repr 791374702;  Int.repr 925257248;
    Int.repr 2550294666; Int.repr 714243643;  Int.repr 1389840639; Int.repr 1464497355;
    Int.repr 1695965147; Int.repr 2408082889; Int.repr 1632540610; Int.repr 216568858 ].

(* ---- Closed Ground Identities & Bezout Witnesses ---- *)

Theorem r384_eq_pow : R384 = B32 ^ 12.
Proof. vm_compute; reflexivity. Qed.

Theorem bp384_limbs_val_eq : limbs_val BP384_limbs = BP384_MOD.
Proof. vm_compute; reflexivity. Qed.

Theorem n384_limbs_val_eq : limbs_val N384_limbs = N384_MOD.
Proof. vm_compute; reflexivity. Qed.

Theorem bp384_r2_limbs_val_eq : limbs_val BP384_R2_limbs = BP384_P_R2_VAL.
Proof. vm_compute; reflexivity. Qed.

Theorem n384_r2_limbs_val_eq : limbs_val N384_R2_limbs = BP384_N_R2_VAL.
Proof. vm_compute; reflexivity. Qed.

Theorem bp384_m0inv_spec : (BP384_MOD * BP384_P_M0INV + 1) mod B32 = 0.
Proof. vm_compute; reflexivity. Qed.

Theorem n384_m0inv_spec : (N384_MOD * BP384_N_M0INV + 1) mod B32 = 0.
Proof. vm_compute; reflexivity. Qed.

Theorem bp384_bezout_r2 : R384 * R384 = BP384_P_R2_VAL + BP384_P_K_R2 * BP384_MOD.
Proof. vm_compute; reflexivity. Qed.

Theorem bp384_bezout_rinv : R384 * BP384_P_RINV_VAL = 1 + BP384_P_K_RINV * BP384_MOD.
Proof. vm_compute; reflexivity. Qed.

Theorem n384_bezout_r2 : R384 * R384 = BP384_N_R2_VAL + BP384_N_K_R2 * N384_MOD.
Proof. vm_compute; reflexivity. Qed.

Theorem n384_bezout_rinv : R384 * BP384_N_RINV_VAL = 1 + BP384_N_K_RINV * N384_MOD.
Proof. vm_compute; reflexivity. Qed.

Lemma bp384_mod_range : 0 < BP384_MOD < R384.
Proof. split; vm_compute; reflexivity. Qed.

Lemma n384_mod_range : 0 < N384_MOD < R384.
Proof. split; vm_compute; reflexivity. Qed.

Lemma bp384_r2_range : 0 <= BP384_P_R2_VAL < BP384_MOD.
Proof. split; [vm_compute; discriminate | vm_compute; reflexivity]. Qed.

Lemma n384_r2_range : 0 <= BP384_N_R2_VAL < N384_MOD.
Proof. split; [vm_compute; discriminate | vm_compute; reflexivity]. Qed.

Lemma B32_pow12_step : B32 ^ 12 = B32 ^ 11 * B32.
Proof. vm_compute. reflexivity. Qed.

Lemma R384_step : R384 = B32 * B32 ^ 11.
Proof. vm_compute. reflexivity. Qed.

Lemma R384_eq_256_pow48 : R384 = 256 ^ 48.
Proof. vm_compute. reflexivity. Qed.

Opaque B32.

(* ---- Modular Addition & Subtraction (Generic over 12-limb M < R384) ---- *)

Definition mod_add_limbs_384 (m a b : list Int.int) : list Int.int :=
  let '(s, carry) := limbs_add_carry a b 0 in
  let '(d, borrow) := limbs_sub_borrow s m 0 in
  if Z_ge_dec carry borrow then d else s.

Theorem mod_add_limbs_384_sound : forall m a b,
  length m = 12%nat ->
  length a = 12%nat ->
  length b = 12%nat ->
  0 < limbs_val m < R384 ->
  0 <= limbs_val a < limbs_val m ->
  0 <= limbs_val b < limbs_val m ->
  let res := mod_add_limbs_384 m a b in
  length res = 12%nat /\
  0 <= limbs_val res < limbs_val m /\
  limbs_val res = (limbs_val a + limbs_val b) mod limbs_val m.
Proof.
  intros m a b Hm Ha Hb Hm_rng Ha_rng Hb_rng.
  unfold mod_add_limbs_384.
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

Definition mod_sub_limbs_384 (m a b : list Int.int) : list Int.int :=
  let '(d, borrow) := limbs_sub_borrow a b 0 in
  let '(dp, _) := limbs_add_carry d m 0 in
  if Z.eq_dec borrow 0 then d else dp.

Theorem mod_sub_limbs_384_sound : forall m a b,
  length m = 12%nat ->
  length a = 12%nat ->
  length b = 12%nat ->
  0 < limbs_val m < R384 ->
  0 <= limbs_val a < limbs_val m ->
  0 <= limbs_val b < limbs_val m ->
  let res := mod_sub_limbs_384 m a b in
  length res = 12%nat /\
  0 <= limbs_val res < limbs_val m /\
  limbs_val res = (limbs_val a - limbs_val b) mod limbs_val m.
Proof.
  intros m a b Hm Ha Hb Hm_rng Ha_rng Hb_rng.
  unfold mod_sub_limbs_384.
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

(* ---- Uniform 12x32-bit CIOS Montgomery Multiplication ---- *)

Theorem cios_step_384_sound : forall m m0inv b ai t_lo t_hi t_lo' t_hi' q,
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
  assert (Hlen_out : length (tl t2_full ++ [t2_11]) = 12%nat).
  { rewrite length_app. destruct t2_full; simpl in *; lia. }
  assert (Ht1_12_rng : 0 <= t1_12 < B32) by (apply Z.mod_pos_bound; lia).
  assert (Ht13_nn : 0 <= t13) by (apply Z.div_pos; unfold top1; lia).
  assert (Htop2_nn : 0 <= top2) by (unfold top2; lia).
  assert (Htop2_div_nn : 0 <= top2 / B32) by (apply Z.div_pos; lia).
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

Lemma cios_loop_384_sound : forall m m0inv b a_rem t_lo t_hi t_lo' t_hi' qs,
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
    pose proof (cios_step_384_sound m m0inv b ai t_lo t_hi t1_lo t1_hi q
                  Hm Hb Ht Hm_rng Hm0 Hm0_rng Hb_rng Hthi HT_rng Hst)
      as [Ht1_len [Ht1_hi_nn Ht1_eq]].
    pose proof (int_unsigned_range_B32 ai) as Hai.
    pose proof (int_unsigned_range_B32 q) as Hq.
    pose proof (limbs_val_range t1_lo) as Ht1_lo_rng.
    rewrite Ht1_len in Ht1_lo_rng. change (Z.of_nat 12) with 12 in Ht1_lo_rng.
    rewrite <- r384_eq_pow in Ht1_lo_rng.
    assert (HT1_lt : limbs_val t1_lo + t1_hi * R384 < 2 * limbs_val m) by nia.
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
    replace (B32 * B32 ^ Z.of_nat (length atl) * (limbs_val t_lo' + t_hi' * R384))
      with (B32 * (B32 ^ Z.of_nat (length atl) * (limbs_val t_lo' + t_hi' * R384))) by ring.
    rewrite Htf_eq.
    replace (B32 * ((limbs_val t1_lo + t1_hi * R384) + limbs_val atl * limbs_val b + limbs_val qtl * limbs_val m))
      with (B32 * (limbs_val t1_lo + t1_hi * R384) + B32 * limbs_val atl * limbs_val b + B32 * limbs_val qtl * limbs_val m) by ring.
    rewrite Ht1_eq. ring.
Qed.

Definition cios_mont_mul_384 (m : list Int.int) (m0inv : Z) (a b : list Int.int) : list Int.int :=
  let '((t_lo, t_hi), _) := cios_loop m m0inv b a (repeat Int.zero 12, 0) in
  let '(d, borrow) := limbs_sub_borrow t_lo m 0 in
  if Z_ge_dec t_hi borrow then d else t_lo.

Theorem cios_mont_mul_384_generic_sound : forall m m0inv rinv k_rinv a b,
  length m = 12%nat ->
  length a = 12%nat ->
  length b = 12%nat ->
  0 < limbs_val m < R384 ->
  (limbs_val m * m0inv + 1) mod B32 = 0 ->
  0 <= m0inv < B32 ->
  R384 * rinv = 1 + k_rinv * limbs_val m ->
  0 <= limbs_val a < limbs_val m ->
  0 <= limbs_val b < limbs_val m ->
  let res := cios_mont_mul_384 m m0inv a b in
  length res = 12%nat /\
  0 <= limbs_val res < limbs_val m /\
  limbs_val res = (limbs_val a * limbs_val b * rinv) mod limbs_val m.
Proof.
  intros m m0inv rinv k_rinv a b Hm Ha Hb Hm_rng Hm0 Hm0_rng Hbez Ha_rng Hb_rng.
  unfold cios_mont_mul_384.
  destruct (cios_loop m m0inv b a (repeat Int.zero 12, 0)) as [[t_lo t_hi] qs] eqn:Hloop.
  destruct (limbs_sub_borrow t_lo m 0) as [d borrow] eqn:Hsub.
  assert (Hz_len : length (repeat Int.zero 12) = 12%nat) by apply zero_limbs_len.
  assert (Hz_val : limbs_val (repeat Int.zero 12) = 0) by apply zero_limbs_val.
  pose proof (cios_loop_384_sound m m0inv b a (repeat Int.zero 12) 0 t_lo t_hi qs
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

(* ---- Instantiated 12-Limb CIOS Montgomery & Standard Modular Multiplication ---- *)

Theorem bp384_cios_mont_mul_sound : forall a b,
  length a = 12%nat ->
  length b = 12%nat ->
  0 <= limbs_val a < BP384_MOD ->
  0 <= limbs_val b < BP384_MOD ->
  let res := cios_mont_mul_384 BP384_limbs BP384_P_M0INV a b in
  length res = 12%nat /\
  0 <= limbs_val res < BP384_MOD /\
  limbs_val res = (limbs_val a * limbs_val b * BP384_P_RINV_VAL) mod BP384_MOD.
Proof.
  intros a b Ha Hb Ha_rng Hb_rng.
  pose proof (cios_mont_mul_384_generic_sound
                BP384_limbs BP384_P_M0INV BP384_P_RINV_VAL BP384_P_K_RINV a b
                eq_refl Ha Hb) as Hgen.
  rewrite bp384_limbs_val_eq in Hgen.
  apply Hgen; try assumption.
  - exact bp384_mod_range.
  - exact bp384_m0inv_spec.
  - unfold BP384_P_M0INV. rewrite B32_eq. lia.
  - exact bp384_bezout_rinv.
Qed.

Theorem n384_cios_mont_mul_sound : forall a b,
  length a = 12%nat ->
  length b = 12%nat ->
  0 <= limbs_val a < N384_MOD ->
  0 <= limbs_val b < N384_MOD ->
  let res := cios_mont_mul_384 N384_limbs BP384_N_M0INV a b in
  length res = 12%nat /\
  0 <= limbs_val res < N384_MOD /\
  limbs_val res = (limbs_val a * limbs_val b * BP384_N_RINV_VAL) mod N384_MOD.
Proof.
  intros a b Ha Hb Ha_rng Hb_rng.
  pose proof (cios_mont_mul_384_generic_sound
                N384_limbs BP384_N_M0INV BP384_N_RINV_VAL BP384_N_K_RINV a b
                eq_refl Ha Hb) as Hgen.
  rewrite n384_limbs_val_eq in Hgen.
  apply Hgen; try assumption.
  - exact n384_mod_range.
  - exact n384_m0inv_spec.
  - unfold BP384_N_M0INV. rewrite B32_eq. lia.
  - exact n384_bezout_rinv.
Qed.

Definition bp384_fe_mul_limbs (a b : list Int.int) : list Int.int :=
  let t := cios_mont_mul_384 BP384_limbs BP384_P_M0INV a b in
  cios_mont_mul_384 BP384_limbs BP384_P_M0INV t BP384_R2_limbs.

Theorem bp384_mont_mul_correct : forall a b,
  length a = 12%nat ->
  length b = 12%nat ->
  0 <= limbs_val a < BP384_MOD ->
  0 <= limbs_val b < BP384_MOD ->
  let res := bp384_fe_mul_limbs a b in
  length res = 12%nat /\
  0 <= limbs_val res < BP384_MOD /\
  limbs_val res = (limbs_val a * limbs_val b) mod BP384_MOD.
Proof.
  intros a b Ha Hb Ha_rng Hb_rng.
  unfold bp384_fe_mul_limbs.
  set (t := cios_mont_mul_384 BP384_limbs BP384_P_M0INV a b).
  pose proof (bp384_cios_mont_mul_sound a b Ha Hb Ha_rng Hb_rng) as [Ht_len [Ht_rng Ht_eq]].
  fold t in Ht_len, Ht_rng, Ht_eq.
  pose proof (bp384_cios_mont_mul_sound t BP384_R2_limbs Ht_len eq_refl Ht_rng
                ltac:(rewrite bp384_r2_limbs_val_eq; exact bp384_r2_range))
    as [Hr_len [Hr_rng Hr_eq]].
  split; [exact Hr_len |].
  split; [exact Hr_rng |].
  rewrite Hr_eq, bp384_r2_limbs_val_eq, Ht_eq.
  pose proof bp384_mod_range as [Hmp _].
  rewrite <- Z.mul_assoc, Z.mul_mod_idemp_l by lia.
  assert (Hr2_mod : (BP384_P_R2_VAL * BP384_P_RINV_VAL * BP384_P_RINV_VAL) mod BP384_MOD = 1)
    by (vm_compute; reflexivity).
  replace (limbs_val a * limbs_val b * BP384_P_RINV_VAL * (BP384_P_R2_VAL * BP384_P_RINV_VAL))
    with ((limbs_val a * limbs_val b) * (BP384_P_R2_VAL * BP384_P_RINV_VAL * BP384_P_RINV_VAL)) by ring.
  rewrite Z.mul_mod, Hr2_mod, Z.mul_1_r, Z.mod_mod by lia.
  reflexivity.
Qed.

Definition n384_sc_mul_limbs (a b : list Int.int) : list Int.int :=
  let t := cios_mont_mul_384 N384_limbs BP384_N_M0INV a b in
  cios_mont_mul_384 N384_limbs BP384_N_M0INV t N384_R2_limbs.

Theorem n384_mont_mul_correct : forall a b,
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
  set (t := cios_mont_mul_384 N384_limbs BP384_N_M0INV a b).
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
  assert (Hr2_mod : (BP384_N_R2_VAL * BP384_N_RINV_VAL * BP384_N_RINV_VAL) mod N384_MOD = 1)
    by (vm_compute; reflexivity).
  replace (limbs_val a * limbs_val b * BP384_N_RINV_VAL * (BP384_N_R2_VAL * BP384_N_RINV_VAL))
    with ((limbs_val a * limbs_val b) * (BP384_N_R2_VAL * BP384_N_RINV_VAL * BP384_N_RINV_VAL)) by ring.
  rewrite Z.mul_mod, Hr2_mod, Z.mul_1_r, Z.mod_mod by lia.
  reflexivity.
Qed.

(* ---- 12-Limb Modular Halving (fe384_div2) Soundness ---- *)

Definition fe384_div2_limbs (a : list Int.int) : list Int.int :=
  let odd := Int.unsigned (hd Int.zero a) mod 2 in
  if Z.eq_dec odd 0 then
    limbs_shr1 a 0
  else
    let '(sum_fe, carry) := limbs_add_carry a BP384_limbs 0 in
    limbs_shr1 sum_fe carry.

Theorem fe384_div2_limbs_sound : forall a,
  length a = 12%nat ->
  0 <= limbs_val a < BP384_MOD ->
  let res := fe384_div2_limbs a in
  length res = 12%nat /\
  0 <= limbs_val res < BP384_MOD /\
  limbs_val res =
    (if Z.eq_dec (limbs_val a mod 2) 0
     then limbs_val a / 2
     else (limbs_val a + BP384_MOD) / 2) /\
  (2 * limbs_val res) mod BP384_MOD = limbs_val a.
Proof.
  intros a Ha Ha_rng.
  unfold fe384_div2_limbs.
  rewrite <- limbs_val_parity by lia.
  pose proof bp384_mod_range as Hp_rng.
  destruct (Z.eq_dec (limbs_val a mod 2) 0) as [Heven | Hodd].
  - pose proof (limbs_shr1_sound a 0 ltac:(lia) ltac:(lia)) as [Hlen Hval].
    rewrite <- limbs_val_parity, Heven in Hval by lia.
    assert (H2r : 2 * limbs_val (limbs_shr1 a 0) = limbs_val a) by lia.
    split; [lia |].
    split; [lia |].
    split.
    + symmetry. rewrite <- H2r, Z.mul_comm, Z.div_mul by lia. reflexivity.
    + rewrite H2r. apply Z.mod_small. exact Ha_rng.
  - destruct (limbs_add_carry a BP384_limbs 0) as [sum_fe carry] eqn:Hadd.
    pose proof (limbs_add_carry_sound a BP384_limbs 0 sum_fe carry ltac:(rewrite Ha; reflexivity) ltac:(lia) Hadd)
      as [Hs_len [Hcar Hs_val]].
    rewrite Ha, bp384_limbs_val_eq in Hs_val.
    change (Z.of_nat 12) with 12 in Hs_val.
    rewrite <- r384_eq_pow in Hs_val.
    pose proof (limbs_shr1_sound sum_fe carry ltac:(lia) Hcar) as [Hr_len Hr_val].
    rewrite Hs_len, Ha in Hr_val.
    change (Z.of_nat 12) with 12 in Hr_val.
    rewrite <- r384_eq_pow in Hr_val.
    assert (Hp_odd : BP384_MOD mod 2 = 1) by (vm_compute; reflexivity).
    assert (Ha_odd : limbs_val a mod 2 = 1).
    { pose proof (Z.mod_pos_bound (limbs_val a) 2 ltac:(lia)). lia. }
    assert (HR_even : R384 mod 2 = 0) by (vm_compute; reflexivity).
    assert (Hs_even : limbs_val sum_fe mod 2 = 0).
    { assert (Hs_eq : limbs_val sum_fe = limbs_val a + BP384_MOD - carry * R384) by lia.
      rewrite Hs_eq.
      rewrite Zminus_mod, Zplus_mod, Ha_odd, Hp_odd, Z.mul_mod, HR_even, Z.mul_0_r by lia.
      vm_compute. reflexivity. }
    rewrite <- limbs_val_parity, Hs_even in Hr_val by lia.
    assert (H2r : 2 * limbs_val (limbs_shr1 sum_fe carry) = limbs_val a + BP384_MOD) by lia.
    split; [lia |].
    split; [lia |].
    split.
    + symmetry. rewrite <- H2r, Z.mul_comm, Z.div_mul by lia. reflexivity.
    + rewrite H2r.
      replace (limbs_val a + BP384_MOD) with (limbs_val a + 1 * BP384_MOD) by ring.
      rewrite Z.mod_add by lia.
      apply Z.mod_small. exact Ha_rng.
Qed.

(* ---- 48-Byte Big-Endian Octet-String Conversions (BSI TR-03111 OS2I / I2OS_384) ---- *)

Definition I2OS_384 (x : Z) : list Z := I2OS_len 48 x.

Theorem os2i_384_bounds : forall bs,
  length bs = 48%nat ->
  valid_bytes bs ->
  0 <= OS2I bs < R384.
Proof.
  intros bs Hlen Hv.
  pose proof (os2i_bounds_len bs Hv) as Hb.
  rewrite Hlen in Hb. change (Z.of_nat 48) with 48 in Hb.
  rewrite R384_eq_256_pow48. exact Hb.
Qed.

Theorem os2i_i2os_384_roundtrip : forall x,
  0 <= x < R384 ->
  length (I2OS_384 x) = 48%nat /\
  valid_bytes (I2OS_384 x) /\
  OS2I (I2OS_384 x) = x.
Proof.
  intros x Hx.
  unfold I2OS_384.
  destruct (i2os_len_props 48 x ltac:(lia)) as [Hlen [Hval Hos]].
  split; [exact Hlen |].
  split; [exact Hval |].
  rewrite Hos. change (Z.of_nat 48) with 48.
  rewrite <- R384_eq_256_pow48.
  apply Z.mod_small. exact Hx.
Qed.

Theorem i2os_os2i_384_roundtrip : forall bs,
  length bs = 48%nat ->
  valid_bytes bs ->
  I2OS_384 (OS2I bs) = bs.
Proof.
  intros bs Hlen Hv.
  unfold I2OS_384. rewrite <- Hlen.
  apply i2os_os2i_len_roundtrip. exact Hv.
Qed.
