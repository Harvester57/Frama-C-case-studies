(** * CCSDS 131.0-B-5 / 132.0-B-3 / 133.0-B-2 Frame, CRC-16-CCITT, PRNG, and CADU Specification
 *
 * Formalizes and proves:
 *   - CRC-16-CCITT (0x1021, init 0xFFFF): check value "123456789" -> 0x29B1 and
 *     universal single-bit error detection over arbitrary message lengths
 *   - CCSDS 131.0-B-5 Section 10 PRNG (x^8+x^7+x^5+x^3+1, init 0xFF):
 *     Table 10-1 first 8 bytes FF 48 0E C0 9A 0D 70 BC, exact period 255,
 *     and universal involutive derandomization
 *   - CCSDS 133.0-B-2 Space Packet primary header pack/unpack round-trip
 *   - CCSDS 132.0-B-3 TM Transfer Frame (223 bytes with FECF) pack/unpack round-trip
 *   - CCSDS 131.0-B-5 CADU TX/RX end-to-end 16-error burst recovery KAT
 *)

From Stdlib Require Import ZArith Bool List Lia.
From CcsdsRs255Verified Require Import CcsdsGf256 CcsdsRsPoly CcsdsRsDecode.
Import ListNotations.
Open Scope Z_scope.

(** * Bit-Width Helpers *)

Definition valid_u16 (x : Z) : Prop := 0 <= x < 65536.

Lemma ubound_testbit_hi : forall x k n : Z,
  0 <= k -> 0 <= x < 2 ^ k -> k <= n -> Z.testbit x n = false.
Proof.
  intros x k n Hk [Hlo Hhi] Hn.
  destruct (Z.eq_dec x 0) as [-> | Hnz]; [apply Z.bits_0 |].
  apply Z.bits_above_log2; [exact Hlo |].
  assert (Hlog : Z.log2 x < k) by (apply Z.log2_lt_pow2; lia).
  lia.
Qed.

Lemma valid_u16_testbit_hi : forall x n : Z,
  valid_u16 x -> 16 <= n -> Z.testbit x n = false.
Proof.
  intros x n Hx Hn.
  apply (ubound_testbit_hi x 16 n ltac:(lia)); [exact Hx | exact Hn].
Qed.

Lemma bounded_u16_from_bits : forall x : Z,
  0 <= x -> (forall n, 16 <= n -> Z.testbit x n = false) -> valid_u16 x.
Proof.
  intros x Hlo Hhi.
  unfold valid_u16; split; [exact Hlo |].
  destruct (Z.eq_dec x 0) as [-> | Hnz]; [lia |].
  assert (Hpos : 0 < x) by lia.
  assert (Hlt : Z.log2 x < 16).
  { destruct (Z_lt_ge_dec (Z.log2 x) 16) as [H | H]; [exact H |].
    pose proof (Z.bit_log2 x Hpos) as Hb.
    rewrite (Hhi (Z.log2 x) ltac:(lia)) in Hb. discriminate. }
  apply Z.log2_lt_pow2 in Hlt; [| exact Hpos].
  change (2 ^ 16) with 65536 in Hlt. exact Hlt.
Qed.

Lemma z_land_mask_spec : forall x k n : Z,
  0 <= k ->
  Z.testbit (Z.land x (Z.ones k)) n = if Z.ltb n k then Z.testbit x n else false.
Proof.
  intros x k n Hk.
  rewrite Z.land_spec.
  destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn].
  - rewrite Z.testbit_neg_r; [| exact Hneg].
    destruct (Z.ltb n k); [rewrite Z.testbit_neg_r; [reflexivity | exact Hneg] | reflexivity].
  - destruct (Z.ltb_spec n k) as [Hlt | Hge].
    + rewrite Z.ones_spec_low; [rewrite andb_true_r; reflexivity | lia].
    + rewrite Z.ones_spec_high; [rewrite andb_false_r; reflexivity | lia].
Qed.

Lemma z_land_ones_nonneg : forall x k : Z,
  0 <= k -> 0 <= Z.land x (Z.ones k).
Proof.
  intros x k Hk. apply Z.land_nonneg. right.
  rewrite Z.ones_equiv. pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Hk). lia.
Qed.

Lemma z_land_ones_bound : forall x k : Z,
  0 <= k -> 0 <= Z.land x (Z.ones k) < 2 ^ k.
Proof.
  intros x k Hk. split; [apply z_land_ones_nonneg; exact Hk |].
  destruct (Z.eq_dec (Z.land x (Z.ones k)) 0) as [Hz | Hnz].
  - rewrite Hz. apply Z.pow_pos_nonneg; lia.
  - assert (Hpos : 0 < Z.land x (Z.ones k)) by (pose proof (z_land_ones_nonneg x k Hk); lia).
    apply Z.log2_lt_pow2; [exact Hpos |].
    destruct (Z_lt_ge_dec (Z.log2 (Z.land x (Z.ones k))) k) as [H | H]; [exact H |].
    pose proof (Z.bit_log2 _ Hpos) as Hb.
    rewrite z_land_mask_spec in Hb; [| exact Hk].
    destruct (Z.ltb_spec (Z.log2 (Z.land x (Z.ones k))) k); [lia | discriminate].
Qed.

(** * CRC-16-CCITT (Polynomial 0x1021, Init 0xFFFF) *)

Definition crc16_poly : Z := 0x1021.
Definition crc16_init : Z := 0xffff.

Definition crc16_bit_step (crc : Z) : Z :=
  if Z.eqb (Z.land crc 0x8000) 0
  then Z.land (Z.shiftl crc 1) 0xffff
  else Z.lxor (Z.land (Z.shiftl crc 1) 0xffff) 0x1021.

Definition crc16_byte_step (crc b : Z) : Z :=
  let c0 := Z.lxor crc (Z.shiftl (Z.land b 255) 8) in
  let c1 := crc16_bit_step c0 in
  let c2 := crc16_bit_step c1 in
  let c3 := crc16_bit_step c2 in
  let c4 := crc16_bit_step c3 in
  let c5 := crc16_bit_step c4 in
  let c6 := crc16_bit_step c5 in
  let c7 := crc16_bit_step c6 in
  crc16_bit_step c7.

Definition crc16_ccitt (data : list Z) : Z :=
  fold_left crc16_byte_step data crc16_init.

Arguments crc16_bit_step : simpl never.
Arguments crc16_byte_step : simpl never.

Theorem crc16_check_value_29b1 :
  crc16_ccitt [0x31; 0x32; 0x33; 0x34; 0x35; 0x36; 0x37; 0x38; 0x39] = 0x29b1.
Proof. vm_compute. reflexivity. Qed.

Lemma z_land_0x8000_eq_0 : forall x : Z,
  0 <= x -> Z.eqb (Z.land x 0x8000) 0 = negb (Z.testbit x 15).
Proof.
  intros x Hx.
  assert (Hval : Z.land x 0x8000 = if Z.testbit x 15 then 0x8000 else 0).
  { apply Z.bits_inj. intro n. rewrite Z.land_spec.
    destruct (Z.eq_dec n 15) as [-> | Hneq].
    - destruct (Z.testbit x 15); reflexivity.
    - assert (H0 : Z.testbit 0x8000 n = false).
      { destruct (Z_lt_ge_dec n 0) as [Hn | Hnn]; [apply Z.testbit_neg_r; exact Hn |].
        destruct (Z_lt_ge_dec n 16) as [Hlt | Hge].
        - assert (Hcases : n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7 \/
                           n = 8 \/ n = 9 \/ n = 10 \/ n = 11 \/ n = 12 \/ n = 13 \/ n = 14) by lia.
          repeat (destruct Hcases as [-> | Hcases]; [reflexivity |]).
          subst; reflexivity.
        - apply (ubound_testbit_hi 0x8000 16 n ltac:(lia)); [lia | lia]. }
      rewrite H0, andb_false_r.
      destruct (Z.testbit x 15); [symmetry; exact H0 | rewrite Z.bits_0; reflexivity]. }
  rewrite Hval. destruct (Z.testbit x 15); reflexivity.
Qed.

Lemma crc16_bit_step_alt : forall c : Z,
  0 <= c ->
  crc16_bit_step c =
  Z.lxor (Z.land (Z.shiftl c 1) 0xffff) (if Z.testbit c 15 then 0x1021 else 0).
Proof.
  intros c Hc. unfold crc16_bit_step.
  rewrite (z_land_0x8000_eq_0 c Hc).
  destruct (Z.testbit c 15); simpl; [reflexivity | symmetry; apply Z.lxor_0_r].
Qed.

Lemma crc16_bit_step_bound : forall c : Z,
  valid_u16 c -> valid_u16 (crc16_bit_step c).
Proof.
  intros c Hc.
  rewrite (crc16_bit_step_alt c ltac:(unfold valid_u16 in Hc; lia)).
  change 0xffff with (Z.ones 16).
  apply bounded_u16_from_bits.
  - apply Z.lxor_nonneg; split; intros _; [destruct (Z.testbit c 15); lia | apply z_land_ones_nonneg; lia].
  - intros n Hn. rewrite Z.lxor_spec, z_land_mask_spec; [| lia].
    destruct (Z.ltb_spec n 16); [lia |]. rewrite xorb_false_l.
    destruct (Z.testbit c 15); [apply (ubound_testbit_hi 0x1021 16 n ltac:(lia)); lia | apply Z.bits_0].
Qed.

Lemma crc16_bit_step_linear : forall a b : Z,
  valid_u16 a -> valid_u16 b ->
  crc16_bit_step (Z.lxor a b) = Z.lxor (crc16_bit_step a) (crc16_bit_step b).
Proof.
  intros a b Ha Hb.
  assert (Hab : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; unfold valid_u16 in *; lia).
  rewrite (crc16_bit_step_alt (Z.lxor a b) Hab),
          (crc16_bit_step_alt a ltac:(unfold valid_u16 in *; lia)),
          (crc16_bit_step_alt b ltac:(unfold valid_u16 in *; lia)).
  rewrite Z.lxor_spec.
  apply Z.bits_inj. intro n.
  rewrite !Z.lxor_spec, !Z.land_spec.
  destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn].
  - rewrite !Z.testbit_neg_r; try lia. reflexivity.
  - rewrite !Z.shiftl_spec; try lia.
    rewrite Z.lxor_spec.
    destruct (Z.testbit a 15), (Z.testbit b 15); simpl xorb;
      destruct (Z.testbit 0xffff n), (Z.testbit a (n - 1)), (Z.testbit b (n - 1)), (Z.testbit 0x1021 n);
      rewrite ?Z.bits_0; reflexivity.
Qed.

Lemma crc16_bit_step_inj0 : forall a : Z,
  valid_u16 a -> crc16_bit_step a = 0 -> a = 0.
Proof.
  intros a Ha H0.
  rewrite (crc16_bit_step_alt a ltac:(unfold valid_u16 in *; lia)) in H0.
  destruct (Z.testbit a 15) eqn:Hb15.
  - pose proof (f_equal (fun z => Z.testbit z 0) H0) as Hbit0.
    cbv beta in Hbit0.
    rewrite Z.lxor_spec, Z.land_spec, Z.shiftl_spec in Hbit0; [| lia].
    rewrite Z.testbit_neg_r in Hbit0; [| lia].
    vm_compute in Hbit0. discriminate.
  - rewrite Z.lxor_0_r in H0.
    apply Z.bits_inj. intro n. rewrite Z.bits_0.
    destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn]; [apply Z.testbit_neg_r; exact Hneg |].
    destruct (Z_lt_ge_dec n 15) as [Hlt | Hge].
    + pose proof (f_equal (fun z => Z.testbit z (n + 1)) H0) as Hn1.
      cbv beta in Hn1.
      change 0xffff with (Z.ones 16) in Hn1.
      rewrite z_land_mask_spec in Hn1; [| lia].
      destruct (Z.ltb_spec (n + 1) 16); [| lia].
      rewrite Z.shiftl_spec in Hn1; [| lia].
      replace (n + 1 - 1) with n in Hn1 by lia.
      rewrite Z.bits_0 in Hn1. exact Hn1.
    + destruct (Z.eq_dec n 15) as [-> | Hgt]; [exact Hb15 |].
      apply (valid_u16_testbit_hi a n Ha ltac:(lia)).
Qed.

Lemma crc16_byte_step_bound : forall c b : Z,
  valid_u16 c -> valid_byte b -> valid_u16 (crc16_byte_step c b).
Proof.
  intros c b Hc Hb. unfold crc16_byte_step.
  assert (Hc0 : valid_u16 (Z.lxor c (Z.shiftl (Z.land b 255) 8))).
  { rewrite (gf_land_255_id b Hb).
    apply bounded_u16_from_bits.
    - apply Z.lxor_nonneg; split; intros _; [apply Z.shiftl_nonneg; unfold valid_byte in *; lia | unfold valid_u16 in *; lia].
    - intros n Hn. rewrite Z.lxor_spec, (valid_u16_testbit_hi c n Hc Hn), Z.shiftl_spec; [| lia].
      rewrite (valid_byte_testbit_hi b (n - 8) Hb ltac:(lia)). reflexivity. }
  repeat apply crc16_bit_step_bound. exact Hc0.
Qed.

Lemma crc16_byte_step_linear : forall c1 c2 b1 b2 : Z,
  valid_u16 c1 -> valid_u16 c2 -> valid_byte b1 -> valid_byte b2 ->
  crc16_byte_step (Z.lxor c1 c2) (Z.lxor b1 b2) =
  Z.lxor (crc16_byte_step c1 b1) (crc16_byte_step c2 b2).
Proof.
  intros c1 c2 b1 b2 Hc1 Hc2 Hb1 Hb2.
  unfold crc16_byte_step.
  assert (Hsh_xor : Z.lxor (Z.lxor c1 c2) (Z.shiftl (Z.land (Z.lxor b1 b2) 255) 8) =
                    Z.lxor (Z.lxor c1 (Z.shiftl (Z.land b1 255) 8))
                           (Z.lxor c2 (Z.shiftl (Z.land b2 255) 8))).
  { rewrite (gf_land_255_id (Z.lxor b1 b2) (gf_add_bound b1 b2 Hb1 Hb2)),
            (gf_land_255_id b1 Hb1), (gf_land_255_id b2 Hb2).
    apply Z.bits_inj. intro n. rewrite !Z.lxor_spec.
    destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn].
    - rewrite !Z.testbit_neg_r; try lia. reflexivity.
    - rewrite !Z.shiftl_spec; try lia. rewrite Z.lxor_spec.
      destruct (Z.testbit c1 n), (Z.testbit c2 n), (Z.testbit b1 (n - 8)), (Z.testbit b2 (n - 8)); reflexivity. }
  rewrite Hsh_xor.
  assert (Hsh_u16 : forall c b, valid_u16 c -> valid_byte b -> valid_u16 (Z.lxor c (Z.shiftl (Z.land b 255) 8))).
  { intros c b Hc Hb. rewrite (gf_land_255_id b Hb).
    apply bounded_u16_from_bits.
    - apply Z.lxor_nonneg; split; intros _; [apply Z.shiftl_nonneg; unfold valid_byte in *; lia | unfold valid_u16 in *; lia].
    - intros n Hn. rewrite Z.lxor_spec, (valid_u16_testbit_hi c n Hc Hn), Z.shiftl_spec; [| lia].
      rewrite (valid_byte_testbit_hi b (n - 8) Hb ltac:(lia)). reflexivity. }
  pose proof (Hsh_u16 c1 b1 Hc1 Hb1) as U1.
  pose proof (Hsh_u16 c2 b2 Hc2 Hb2) as U2.
  repeat (rewrite crc16_bit_step_linear; [| repeat apply crc16_bit_step_bound; exact U1 | repeat apply crc16_bit_step_bound; exact U2]).
  reflexivity.
Qed.

Lemma crc16_byte_step_inj0 : forall c : Z,
  valid_u16 c -> crc16_byte_step c 0 = 0 -> c = 0.
Proof.
  intros c Hc H. unfold crc16_byte_step in H.
  replace (Z.shiftl (Z.land 0 255) 8) with 0 in H by reflexivity.
  rewrite Z.lxor_0_r in H.
  do 8 (apply crc16_bit_step_inj0 in H; [| repeat apply crc16_bit_step_bound; exact Hc]).
  exact H.
Qed.

Lemma crc16_fold_bound : forall bs : list Z, forall c : Z,
  valid_u16 c -> Forall valid_byte bs -> valid_u16 (fold_left crc16_byte_step bs c).
Proof.
  induction bs as [| b rest IH]; intros c Hc Hbs; simpl; [exact Hc |].
  inversion Hbs; subst. apply IH; [apply crc16_byte_step_bound; assumption | assumption].
Qed.

Lemma crc16_fold_inj : forall bs : list Z, forall c1 c2 : Z,
  valid_u16 c1 -> valid_u16 c2 -> Forall valid_byte bs ->
  fold_left crc16_byte_step bs c1 = fold_left crc16_byte_step bs c2 ->
  c1 = c2.
Proof.
  induction bs as [| b rest IH]; intros c1 c2 Hc1 Hc2 Hbs Heq; simpl in *; [exact Heq |].
  inversion Hbs as [| ? ? Hb Hrest]; subst.
  apply IH in Heq;
    [| apply crc16_byte_step_bound; assumption
     | apply crc16_byte_step_bound; assumption
     | exact Hrest].
  pose proof (crc16_byte_step_linear c1 c2 b b Hc1 Hc2 Hb Hb) as Hlin.
  rewrite Z.lxor_nilpotent in Hlin.
  rewrite Heq, Z.lxor_nilpotent in Hlin.
  apply crc16_byte_step_inj0 in Hlin.
  - apply gf_add_eq_0; exact Hlin.
  - apply bounded_u16_from_bits.
    + apply Z.lxor_nonneg; unfold valid_u16 in *; lia.
    + intros n Hn. rewrite Z.lxor_spec, (valid_u16_testbit_hi c1 n Hc1 Hn), (valid_u16_testbit_hi c2 n Hc2 Hn); reflexivity.
Qed.

Definition flip_bit (msg : list Z) (pos bit : nat) : list Z :=
  xor_at msg pos (Z.shiftl 1 (Z.of_nat bit)).

(** Headline Universal Theorem: CRC-16-CCITT detects every single-bit error in any message. *)
Theorem crc16_detects_single_bit_error : forall msg : list Z, forall pos bit : nat,
  Forall valid_byte msg -> (pos < length msg)%nat -> (bit < 8)%nat ->
  crc16_ccitt (flip_bit msg pos bit) <> crc16_ccitt msg.
Proof.
  intros msg pos bit Hmsg Hpos Hbit Heq.
  unfold crc16_ccitt, flip_bit in Heq.
  set (mask := Z.shiftl 1 (Z.of_nat bit)).
  assert (Hmask_v : valid_byte mask).
  { unfold mask, valid_byte. rewrite Z.shiftl_mul_pow2; [| lia].
    assert (Hpow : 1 <= 2 ^ Z.of_nat bit < 256).
    { split; [pose proof (Z.pow_pos_nonneg 2 (Z.of_nat bit) ltac:(lia) ltac:(lia)); lia |].
      change 256 with (2 ^ 8). apply Z.pow_lt_mono_r; lia. }
    lia. }
  assert (Hmask_nz : mask <> 0).
  { unfold mask. rewrite Z.shiftl_mul_pow2; [| lia].
    pose proof (Z.pow_pos_nonneg 2 (Z.of_nat bit) ltac:(lia) ltac:(lia)). lia. }
  assert (Hsplit : exists pre b suf,
    msg = pre ++ [b] ++ suf /\
    xor_at msg pos mask = pre ++ [Z.lxor b mask] ++ suf /\
    Forall valid_byte pre /\ valid_byte b /\ Forall valid_byte suf).
  { clear Heq. revert pos Hpos. induction msg as [| x rest IH]; intros pos Hpos; simpl in Hpos; [lia |].
    inversion Hmsg as [| ? ? Hx Hrest]; subst.
    destruct pos as [| k].
    - exists [], x, rest. split; [reflexivity | split; [reflexivity | split; [constructor | split; [exact Hx | exact Hrest]]]].
    - destruct (IH Hrest k ltac:(lia)) as [pre [b [suf [H1 [H2 [Hp [Hb Hs]]]]]]].
      exists (x :: pre), b, suf. split; [| split; [| split; [| split]]]; simpl.
      + rewrite H1; reflexivity.
      + rewrite H2; reflexivity.
      + constructor; assumption.
      + exact Hb.
      + exact Hs. }
  destruct Hsplit as [pre [b [suf [Hm1 [Hm2 [Hpre [Hb Hsuf]]]]]]].
  fold mask in Heq. rewrite Hm2, Hm1, !fold_left_app in Heq. cbn [fold_left app] in Heq.
  set (c := fold_left crc16_byte_step pre crc16_init) in *.
  assert (Hc : valid_u16 c).
  { apply crc16_fold_bound; [unfold crc16_init, valid_u16; lia | exact Hpre]. }
  apply crc16_fold_inj in Heq;
    [| apply crc16_byte_step_bound; [exact Hc | apply gf_add_bound; assumption]
     | apply crc16_byte_step_bound; assumption
     | exact Hsuf].
  pose proof (crc16_byte_step_linear c c (Z.lxor b mask) b Hc Hc (gf_add_bound b mask Hb Hmask_v) Hb) as Hlin.
  rewrite Z.lxor_nilpotent in Hlin.
  replace (Z.lxor (Z.lxor b mask) b) with mask in Hlin.
  2:{ rewrite Z.lxor_comm, <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity. }
  rewrite Heq, Z.lxor_nilpotent in Hlin.
  unfold crc16_byte_step in Hlin.
  rewrite Z.lxor_0_l, (gf_land_255_id mask Hmask_v) in Hlin.
  assert (Hsh_u16 : valid_u16 (Z.shiftl mask 8)).
  { apply bounded_u16_from_bits.
    - apply Z.shiftl_nonneg; unfold valid_byte in *; lia.
    - intros n Hn. rewrite Z.shiftl_spec; [| lia].
      apply (valid_byte_testbit_hi mask (n - 8) Hmask_v ltac:(lia)). }
  do 8 (apply crc16_bit_step_inj0 in Hlin; [| repeat apply crc16_bit_step_bound; exact Hsh_u16]).
  apply Hmask_nz.
  rewrite Z.shiftl_mul_pow2 in Hlin; [| lia].
  change (2 ^ 8) with 256 in Hlin. lia.
Qed.

(** * CCSDS 131.0-B-5 Section 10 Pseudo-Randomizer (x^8 + x^7 + x^5 + x^3 + 1, init 0xFF) *)

Definition prng_init : Z := 0xff.

Definition prng_out_bit (st : Z) : Z := Z.land st 1.

Definition prng_next_state (st : Z) : Z :=
  let fb := Z.land (Z.lxor (Z.lxor st (Z.shiftr st 3))
                           (Z.lxor (Z.shiftr st 5) (Z.shiftr st 7))) 1 in
  Z.lor (Z.shiftr st 1) (Z.shiftl fb 7).

Arguments prng_out_bit : simpl never.
Arguments prng_next_state : simpl never.

Fixpoint prng_state_after (st : Z) (n : nat) {struct n} : Z :=
  match n with
  | O => st
  | S k => prng_state_after (prng_next_state st) k
  end.

Definition prng_byte_val (st : Z) : Z :=
  let s1 := prng_next_state st in
  let s2 := prng_next_state s1 in
  let s3 := prng_next_state s2 in
  let s4 := prng_next_state s3 in
  let s5 := prng_next_state s4 in
  let s6 := prng_next_state s5 in
  let s7 := prng_next_state s6 in
  Z.lor (Z.shiftl (prng_out_bit st) 7)
  (Z.lor (Z.shiftl (prng_out_bit s1) 6)
  (Z.lor (Z.shiftl (prng_out_bit s2) 5)
  (Z.lor (Z.shiftl (prng_out_bit s3) 4)
  (Z.lor (Z.shiftl (prng_out_bit s4) 3)
  (Z.lor (Z.shiftl (prng_out_bit s5) 2)
  (Z.lor (Z.shiftl (prng_out_bit s6) 1) (prng_out_bit s7))))))).

Arguments prng_byte_val : simpl never.

Fixpoint prng_bytes_from (st : Z) (n : nat) {struct n} : list Z :=
  match n with
  | O => []
  | S k => prng_byte_val st :: prng_bytes_from (prng_state_after st 8) k
  end.

Definition ccsds_prng_bytes (n : nat) : list Z :=
  prng_bytes_from prng_init n.

Definition ccsds_randomize (data : list Z) : list Z :=
  map2 Z.lxor data (ccsds_prng_bytes (length data)).

Theorem prng_table_10_1_first8 :
  ccsds_prng_bytes 8 = [0xff; 0x48; 0x0e; 0xc0; 0x9a; 0x0d; 0x70; 0xbc].
Proof. vm_compute. reflexivity. Qed.

Lemma prng_bytes_from_length : forall n : nat, forall st : Z,
  length (prng_bytes_from st n) = n.
Proof.
  induction n as [| k IH]; intro st; cbn [prng_bytes_from length]; [reflexivity | f_equal; apply IH].
Qed.

Lemma prng_state_after_add : forall a b : nat, forall st : Z,
  prng_state_after st (a + b) = prng_state_after (prng_state_after st a) b.
Proof.
  induction a as [| a' IH]; intros b st; cbn [Nat.add prng_state_after]; [reflexivity | apply IH].
Qed.

Lemma prng_bytes_from_app : forall m n : nat, forall st : Z,
  prng_bytes_from st (m + n) =
  prng_bytes_from st m ++ prng_bytes_from (prng_state_after st (8 * m)) n.
Proof.
  induction m as [| k IH]; intros n st; [reflexivity |].
  cbn [Nat.add prng_bytes_from app]. f_equal.
  rewrite (IH n (prng_state_after st 8)).
  f_equal. f_equal.
  replace (8 * S k)%nat with (8 + 8 * k)%nat by lia.
  rewrite prng_state_after_add. reflexivity.
Qed.

Theorem prng_period_255 :
  prng_state_after prng_init 255 = prng_init /\
  (forall k : nat, (1 <= k < 255)%nat -> prng_state_after prng_init k <> prng_init) /\
  (forall n : nat, skipn 255 (ccsds_prng_bytes (255 + n)) = ccsds_prng_bytes n).
Proof.
  split; [vm_compute; reflexivity |].
  split.
  - assert (H : forallb (fun k => negb (Z.eqb (prng_state_after prng_init k) prng_init)) (seq 1 254) = true)
      by (vm_compute; reflexivity).
    intros k Hk.
    rewrite forallb_forall in H.
    specialize (H k ltac:(apply in_seq; lia)).
    rewrite negb_true_iff, Z.eqb_neq in H. exact H.
  - intro n. unfold ccsds_prng_bytes.
    rewrite prng_bytes_from_app.
    assert (H8 : prng_state_after prng_init (8 * 255) = prng_init) by (vm_compute; reflexivity).
    rewrite H8.
    rewrite skipn_app.
    rewrite prng_bytes_from_length.
    rewrite skipn_all2; [| rewrite prng_bytes_from_length; lia].
    rewrite Nat.sub_diag. reflexivity.
Qed.

Theorem derandomize_involutive : forall data : list Z,
  ccsds_randomize (ccsds_randomize data) = data.
Proof.
  intro data. unfold ccsds_randomize, ccsds_prng_bytes.
  rewrite map2_length, prng_bytes_from_length, Nat.min_id.
  assert (Hlen : length data = length (prng_bytes_from prng_init (length data)))
    by (rewrite prng_bytes_from_length; reflexivity).
  change Z.lxor with gf_add.
  apply map2_gf_add_cancel; exact Hlen.
Qed.

(** * CCSDS 133.0-B-2 Space Packet Primary Header *)

Record spp_hdr : Type := mkSppHdr {
  spp_version      : Z;
  spp_type         : Z;
  spp_sec_hdr_flag : Z;
  spp_apid         : Z;
  spp_seq_flags    : Z;
  spp_seq_count    : Z;
  spp_data_len     : Z
}.

Definition valid_spp_hdr (h : spp_hdr) : Prop :=
  spp_version h = 0 /\
  0 <= spp_type h < 2 /\
  0 <= spp_sec_hdr_flag h < 2 /\
  0 <= spp_apid h < 2048 /\
  0 <= spp_seq_flags h < 4 /\
  0 <= spp_seq_count h < 16384 /\
  0 <= spp_data_len h < 65536.

Definition spp_pack_hdr (h : spp_hdr) : list Z :=
  let w0 := Z.lor (Z.shiftl (Z.land (spp_version h) 0x07) 13)
            (Z.lor (Z.shiftl (Z.land (spp_type h) 0x01) 12)
            (Z.lor (Z.shiftl (Z.land (spp_sec_hdr_flag h) 0x01) 11)
                   (Z.land (spp_apid h) 0x07ff))) in
  let w1 := Z.lor (Z.shiftl (Z.land (spp_seq_flags h) 0x03) 14)
                  (Z.land (spp_seq_count h) 0x3fff) in
  let w2 := Z.land (spp_data_len h) 0xffff in
  [Z.land (Z.shiftr w0 8) 0xff; Z.land w0 0xff;
   Z.land (Z.shiftr w1 8) 0xff; Z.land w1 0xff;
   Z.land (Z.shiftr w2 8) 0xff; Z.land w2 0xff].

Definition spp_unpack_hdr (bs : list Z) : option spp_hdr :=
  match bs with
  | [b0; b1; b2; b3; b4; b5] =>
      let w0 := Z.lor (Z.shiftl (Z.land b0 0xff) 8) (Z.land b1 0xff) in
      let w1 := Z.lor (Z.shiftl (Z.land b2 0xff) 8) (Z.land b3 0xff) in
      let w2 := Z.lor (Z.shiftl (Z.land b4 0xff) 8) (Z.land b5 0xff) in
      Some (mkSppHdr
        (Z.land (Z.shiftr w0 13) 0x07)
        (Z.land (Z.shiftr w0 12) 0x01)
        (Z.land (Z.shiftr w0 11) 0x01)
        (Z.land w0 0x07ff)
        (Z.land (Z.shiftr w1 14) 0x03)
        (Z.land w1 0x3fff)
        w2)
  | _ => None
  end.

Definition spp_parse_v0 (bs : list Z) : option spp_hdr :=
  match spp_unpack_hdr bs with
  | Some h => if Z.eqb (spp_version h) 0 then Some h else None
  | None => None
  end.

Lemma u16_recombine : forall w : Z,
  valid_u16 w ->
  Z.lor (Z.shiftl (Z.land (Z.land (Z.shiftr w 8) 0xff) 0xff) 8) (Z.land (Z.land w 0xff) 0xff) = w.
Proof.
  intros w Hw. apply Z.bits_inj. intro n.
  destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn]; [rewrite !Z.testbit_neg_r; try lia; reflexivity |].
  change 0xff with (Z.ones 8).
  rewrite Z.lor_spec, !z_land_mask_spec; try lia.
  destruct (Z_lt_ge_dec n 8) as [Hlt8 | Hge8].
  - rewrite Z.shiftl_spec_low; [| lia]. simpl.
    destruct (Z.ltb_spec n 8); [reflexivity | lia].
  - destruct (Z.ltb_spec n 8); [lia |]. rewrite orb_false_r.
    rewrite Z.shiftl_spec; [| lia].
    rewrite !z_land_mask_spec; try lia.
    destruct (Z.ltb_spec (n - 8) 8) as [Hlt16 | Hge16].
    + rewrite Z.shiftr_spec; [| lia]. replace (n - 8 + 8) with n by lia. reflexivity.
    + symmetry. apply (valid_u16_testbit_hi w n Hw ltac:(lia)).
Qed.

Lemma z_land_ones_id : forall x k : Z,
  0 <= k -> 0 <= x < 2 ^ k -> Z.land x (Z.ones k) = x.
Proof.
  intros x k Hk Hx. apply Z.bits_inj. intro n.
  rewrite z_land_mask_spec; [| exact Hk].
  destruct (Z.ltb_spec n k); [reflexivity |].
  symmetry. apply (ubound_testbit_hi x k n Hk Hx ltac:(lia)).
Qed.

Lemma z_land_mask_id : forall x m k : Z,
  0 <= k -> m = Z.ones k -> 0 <= x < 2 ^ k -> Z.land x m = x.
Proof. intros x m k Hk -> Hx. apply z_land_ones_id; assumption. Qed.

Lemma z_land_mask_testbit : forall x m k n : Z,
  0 <= k -> m = Z.ones k ->
  Z.testbit (Z.land x m) n = if Z.ltb n k then Z.testbit x n else false.
Proof. intros x m k n Hk ->. apply z_land_mask_spec; exact Hk. Qed.

Lemma spp_w0_valid : forall v t s a : Z,
  0 <= v < 8 -> 0 <= t < 2 -> 0 <= s < 2 -> 0 <= a < 2048 ->
  valid_u16 (Z.lor (Z.shiftl (Z.land v 0x07) 13)
            (Z.lor (Z.shiftl (Z.land t 0x01) 12)
            (Z.lor (Z.shiftl (Z.land s 0x01) 11)
                   (Z.land a 0x07ff)))).
Proof.
  intros v t s a Hv Ht Hs Ha.
  change 0x07 with (Z.ones 3). change 0x01 with (Z.ones 1). change 0x07ff with (Z.ones 11).
  rewrite (z_land_ones_id v 3 ltac:(lia) Hv),
          (z_land_ones_id t 1 ltac:(lia) Ht),
          (z_land_ones_id s 1 ltac:(lia) Hs),
          (z_land_ones_id a 11 ltac:(lia) Ha).
  apply bounded_u16_from_bits.
  - repeat (apply Z.lor_nonneg; split); try apply Z.shiftl_nonneg; lia.
  - intros n Hn.
    rewrite !Z.lor_spec, !Z.shiftl_spec; try lia.
    rewrite (ubound_testbit_hi v 3 (n - 13) ltac:(lia) Hv ltac:(lia)),
            (ubound_testbit_hi t 1 (n - 12) ltac:(lia) Ht ltac:(lia)),
            (ubound_testbit_hi s 1 (n - 11) ltac:(lia) Hs ltac:(lia)),
            (ubound_testbit_hi a 11 n ltac:(lia) Ha ltac:(lia)).
    reflexivity.
Qed.

Lemma spp_w1_valid : forall sf sc : Z,
  0 <= sf < 4 -> 0 <= sc < 16384 ->
  valid_u16 (Z.lor (Z.shiftl (Z.land sf 0x03) 14) (Z.land sc 0x3fff)).
Proof.
  intros sf sc Hsf Hsc.
  change 0x03 with (Z.ones 2). change 0x3fff with (Z.ones 14).
  rewrite (z_land_ones_id sf 2 ltac:(lia) Hsf), (z_land_ones_id sc 14 ltac:(lia) Hsc).
  apply bounded_u16_from_bits.
  - apply Z.lor_nonneg; split; [apply Z.shiftl_nonneg; lia | lia].
  - intros n Hn. rewrite Z.lor_spec, Z.shiftl_spec; [| lia].
    rewrite (ubound_testbit_hi sf 2 (n - 14) ltac:(lia) Hsf ltac:(lia)),
            (ubound_testbit_hi sc 14 n ltac:(lia) Hsc ltac:(lia)).
    reflexivity.
Qed.

Arguments Z.land : simpl never.
Arguments Z.lor : simpl never.
Arguments Z.shiftl : simpl never.
Arguments Z.shiftr : simpl never.

(** Headline Universal Theorem: Space Packet Primary Header pack/unpack round-trip. *)
Theorem spp_hdr_roundtrip : forall h : spp_hdr,
  valid_spp_hdr h -> spp_unpack_hdr (spp_pack_hdr h) = Some h.
Proof.
  intros [v t s a sf sc dl] [Hv0 [Ht [Hs [Ha [Hsf [Hsc Hdl]]]]]]; simpl in *.
  assert (Hv : 0 <= v < 8) by lia.
  unfold spp_pack_hdr, spp_unpack_hdr; simpl.
  pose proof (spp_w0_valid v t s a Hv Ht Hs Ha) as Hw0.
  pose proof (spp_w1_valid sf sc Hsf Hsc) as Hw1.
  rewrite (u16_recombine _ Hw0), (u16_recombine _ Hw1).
  rewrite (z_land_mask_id dl 0xffff 16 ltac:(lia) eq_refl Hdl).
  rewrite (u16_recombine dl Hdl).
  rewrite (z_land_mask_id v 0x07 3 ltac:(lia) eq_refl Hv),
          (z_land_mask_id t 0x01 1 ltac:(lia) eq_refl Ht),
          (z_land_mask_id s 0x01 1 ltac:(lia) eq_refl Hs),
          (z_land_mask_id a 0x07ff 11 ltac:(lia) eq_refl Ha),
          (z_land_mask_id sf 0x03 2 ltac:(lia) eq_refl Hsf),
          (z_land_mask_id sc 0x3fff 14 ltac:(lia) eq_refl Hsc).
  f_equal. f_equal.
  - apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn]; [rewrite !Z.testbit_neg_r; try lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 0x07 3 n ltac:(lia) eq_refl). destruct (Z.ltb_spec n 3) as [Hlt | Hge].
    + rewrite Z.shiftr_spec, !Z.lor_spec, !Z.shiftl_spec; try lia.
      replace (n + 13 - 13) with n by lia.
      rewrite (ubound_testbit_hi t 1 (n + 13 - 12) ltac:(lia) Ht ltac:(lia)),
              (ubound_testbit_hi s 1 (n + 13 - 11) ltac:(lia) Hs ltac:(lia)),
              (ubound_testbit_hi a 11 (n + 13) ltac:(lia) Ha ltac:(lia)), !orb_false_r.
      reflexivity.
    + symmetry. apply (ubound_testbit_hi v 3 n ltac:(lia) Hv ltac:(lia)).
  - apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn]; [rewrite !Z.testbit_neg_r; try lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 0x01 1 n ltac:(lia) eq_refl). destruct (Z.ltb_spec n 1) as [Hlt | Hge].
    + rewrite Z.shiftr_spec, !Z.lor_spec, !Z.shiftl_spec; try lia.
      replace (n + 12 - 12) with n by lia.
      rewrite (Z.testbit_neg_r v (n + 12 - 13) ltac:(lia)),
              (ubound_testbit_hi s 1 (n + 12 - 11) ltac:(lia) Hs ltac:(lia)),
              (ubound_testbit_hi a 11 (n + 12) ltac:(lia) Ha ltac:(lia)), orb_false_l, !orb_false_r.
      reflexivity.
    + symmetry. apply (ubound_testbit_hi t 1 n ltac:(lia) Ht ltac:(lia)).
  - apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn]; [rewrite !Z.testbit_neg_r; try lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 0x01 1 n ltac:(lia) eq_refl). destruct (Z.ltb_spec n 1) as [Hlt | Hge].
    + rewrite Z.shiftr_spec, !Z.lor_spec, !Z.shiftl_spec; try lia.
      replace (n + 11 - 11) with n by lia.
      rewrite (Z.testbit_neg_r v (n + 11 - 13) ltac:(lia)),
              (Z.testbit_neg_r t (n + 11 - 12) ltac:(lia)),
              (ubound_testbit_hi a 11 (n + 11) ltac:(lia) Ha ltac:(lia)), !orb_false_l, orb_false_r.
      reflexivity.
    + symmetry. apply (ubound_testbit_hi s 1 n ltac:(lia) Hs ltac:(lia)).
  - apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn]; [rewrite !Z.testbit_neg_r; try lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 0x07ff 11 n ltac:(lia) eq_refl). destruct (Z.ltb_spec n 11) as [Hlt | Hge].
    + rewrite !Z.lor_spec, !Z.shiftl_spec; try lia.
      rewrite (Z.testbit_neg_r v (n - 13) ltac:(lia)),
              (Z.testbit_neg_r t (n - 12) ltac:(lia)),
              (Z.testbit_neg_r s (n - 11) ltac:(lia)), !orb_false_l.
      reflexivity.
    + symmetry. apply (ubound_testbit_hi a 11 n ltac:(lia) Ha ltac:(lia)).
  - apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn]; [rewrite !Z.testbit_neg_r; try lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 0x03 2 n ltac:(lia) eq_refl). destruct (Z.ltb_spec n 2) as [Hlt | Hge].
    + rewrite Z.shiftr_spec, Z.lor_spec, Z.shiftl_spec; try lia.
      replace (n + 14 - 14) with n by lia.
      rewrite (ubound_testbit_hi sc 14 (n + 14) ltac:(lia) Hsc ltac:(lia)), orb_false_r.
      reflexivity.
    + symmetry. apply (ubound_testbit_hi sf 2 n ltac:(lia) Hsf ltac:(lia)).
  - apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn]; [rewrite !Z.testbit_neg_r; try lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 0x3fff 14 n ltac:(lia) eq_refl). destruct (Z.ltb_spec n 14) as [Hlt | Hge].
    + rewrite Z.lor_spec, Z.shiftl_spec; try lia.
      rewrite (Z.testbit_neg_r sf (n - 14) ltac:(lia)), orb_false_l.
      reflexivity.
    + symmetry. apply (ubound_testbit_hi sc 14 n ltac:(lia) Hsc ltac:(lia)).
Qed.

(** * CCSDS 132.0-B-3 TM Transfer Frame (6-byte Header + 215-byte Data + 2-byte FECF) *)

Record tm_hdr : Type := mkTmHdr {
  tm_tf_version     : Z;
  tm_scid           : Z;
  tm_vcid           : Z;
  tm_ocf_flag       : Z;
  tm_mc_frame_cnt   : Z;
  tm_vc_frame_cnt   : Z;
  tm_sec_hdr_flag   : Z;
  tm_sync_flag      : Z;
  tm_pkt_order_flag : Z;
  tm_seg_len_id     : Z;
  tm_fhp            : Z
}.

Definition valid_tm_hdr (h : tm_hdr) : Prop :=
  tm_tf_version h = 0 /\
  0 <= tm_scid h < 1024 /\
  0 <= tm_vcid h < 8 /\
  0 <= tm_ocf_flag h < 2 /\
  0 <= tm_mc_frame_cnt h < 256 /\
  0 <= tm_vc_frame_cnt h < 256 /\
  0 <= tm_sec_hdr_flag h < 2 /\
  0 <= tm_sync_flag h < 2 /\
  0 <= tm_pkt_order_flag h < 2 /\
  0 <= tm_seg_len_id h < 4 /\
  0 <= tm_fhp h < 2048.

Definition tm_pack_hdr (h : tm_hdr) : list Z :=
  let w0 := Z.lor (Z.shiftl (Z.land (tm_tf_version h) 0x03) 14)
            (Z.lor (Z.shiftl (Z.land (tm_scid h) 0x03ff) 4)
            (Z.lor (Z.shiftl (Z.land (tm_vcid h) 0x07) 1)
                   (Z.land (tm_ocf_flag h) 0x01))) in
  let w2 := Z.lor (Z.shiftl (Z.land (tm_sec_hdr_flag h) 0x01) 15)
            (Z.lor (Z.shiftl (Z.land (tm_sync_flag h) 0x01) 14)
            (Z.lor (Z.shiftl (Z.land (tm_pkt_order_flag h) 0x01) 13)
            (Z.lor (Z.shiftl (Z.land (tm_seg_len_id h) 0x03) 11)
                   (Z.land (tm_fhp h) 0x07ff)))) in
  [Z.land (Z.shiftr w0 8) 0xff; Z.land w0 0xff;
   Z.land (tm_mc_frame_cnt h) 0xff; Z.land (tm_vc_frame_cnt h) 0xff;
   Z.land (Z.shiftr w2 8) 0xff; Z.land w2 0xff].

Definition tm_unpack_hdr (bs : list Z) : option tm_hdr :=
  match bs with
  | [b0; b1; b2; b3; b4; b5] =>
      let w0 := Z.lor (Z.shiftl (Z.land b0 0xff) 8) (Z.land b1 0xff) in
      let w2 := Z.lor (Z.shiftl (Z.land b4 0xff) 8) (Z.land b5 0xff) in
      Some (mkTmHdr
        (Z.land (Z.shiftr w0 14) 0x03)
        (Z.land (Z.shiftr w0 4) 0x03ff)
        (Z.land (Z.shiftr w0 1) 0x07)
        (Z.land w0 0x01)
        (Z.land b2 0xff)
        (Z.land b3 0xff)
        (Z.land (Z.shiftr w2 15) 0x01)
        (Z.land (Z.shiftr w2 14) 0x01)
        (Z.land (Z.shiftr w2 13) 0x01)
        (Z.land (Z.shiftr w2 11) 0x03)
        (Z.land w2 0x07ff))
  | _ => None
  end.

Definition tm_pack_frame (h : tm_hdr) (data : list Z) : list Z :=
  let body := tm_pack_hdr h ++ data in
  let fecf := crc16_ccitt body in
  body ++ [Z.land (Z.shiftr fecf 8) 0xff; Z.land fecf 0xff].

Definition tm_unpack_frame_len (expected_len : nat) (frame : list Z) : option (tm_hdr * list Z * Z) :=
  if negb (Nat.leb 8 expected_len) || negb (Nat.eqb (length frame) expected_len) then None
  else
    let body_len := (expected_len - 2)%nat in
    let body := firstn body_len frame in
    let expected_fecf := crc16_ccitt body in
    let got_fecf := Z.lor (Z.shiftl (Z.land (nth body_len frame 0) 0xff) 8)
                          (Z.land (nth (S body_len) frame 0) 0xff) in
    if negb (Z.eqb expected_fecf got_fecf) then None
    else
      match tm_unpack_hdr (firstn 6 body) with
      | None => None
      | Some h =>
          if negb (Z.eqb (tm_tf_version h) 0) then None
          else Some (h, skipn 6 body, got_fecf)
      end.

Definition tm_unpack_frame (frame_223 : list Z) : option (tm_hdr * list Z * Z) :=
  tm_unpack_frame_len 223 frame_223.

Lemma tm_w0_valid : forall tf sc vc ocf : Z,
  0 <= tf < 4 -> 0 <= sc < 1024 -> 0 <= vc < 8 -> 0 <= ocf < 2 ->
  valid_u16 (Z.lor (Z.shiftl (Z.land tf 0x03) 14)
            (Z.lor (Z.shiftl (Z.land sc 0x03ff) 4)
            (Z.lor (Z.shiftl (Z.land vc 0x07) 1)
                   (Z.land ocf 0x01)))).
Proof.
  intros tf sc vc ocf Htf Hsc Hvc Hocf.
  rewrite (z_land_mask_id tf 0x03 2 ltac:(lia) eq_refl Htf),
          (z_land_mask_id sc 0x03ff 10 ltac:(lia) eq_refl Hsc),
          (z_land_mask_id vc 0x07 3 ltac:(lia) eq_refl Hvc),
          (z_land_mask_id ocf 0x01 1 ltac:(lia) eq_refl Hocf).
  apply bounded_u16_from_bits.
  - repeat (apply Z.lor_nonneg; split); try apply Z.shiftl_nonneg; lia.
  - intros n Hn. rewrite !Z.lor_spec, !Z.shiftl_spec; try lia.
    rewrite (ubound_testbit_hi tf 2 (n - 14) ltac:(lia) Htf ltac:(lia)),
            (ubound_testbit_hi sc 10 (n - 4) ltac:(lia) Hsc ltac:(lia)),
            (ubound_testbit_hi vc 3 (n - 1) ltac:(lia) Hvc ltac:(lia)),
            (ubound_testbit_hi ocf 1 n ltac:(lia) Hocf ltac:(lia)).
    reflexivity.
Qed.

Lemma tm_w2_valid : forall sh sy po sl fhp : Z,
  0 <= sh < 2 -> 0 <= sy < 2 -> 0 <= po < 2 -> 0 <= sl < 4 -> 0 <= fhp < 2048 ->
  valid_u16 (Z.lor (Z.shiftl (Z.land sh 0x01) 15)
            (Z.lor (Z.shiftl (Z.land sy 0x01) 14)
            (Z.lor (Z.shiftl (Z.land po 0x01) 13)
            (Z.lor (Z.shiftl (Z.land sl 0x03) 11)
                   (Z.land fhp 0x07ff))))).
Proof.
  intros sh sy po sl fhp Hsh Hsy Hpo Hsl Hfhp.
  rewrite (z_land_mask_id sh 0x01 1 ltac:(lia) eq_refl Hsh),
          (z_land_mask_id sy 0x01 1 ltac:(lia) eq_refl Hsy),
          (z_land_mask_id po 0x01 1 ltac:(lia) eq_refl Hpo),
          (z_land_mask_id sl 0x03 2 ltac:(lia) eq_refl Hsl),
          (z_land_mask_id fhp 0x07ff 11 ltac:(lia) eq_refl Hfhp).
  apply bounded_u16_from_bits.
  - repeat (apply Z.lor_nonneg; split); try apply Z.shiftl_nonneg; lia.
  - intros n Hn. rewrite !Z.lor_spec, !Z.shiftl_spec; try lia.
    rewrite (ubound_testbit_hi sh 1 (n - 15) ltac:(lia) Hsh ltac:(lia)),
            (ubound_testbit_hi sy 1 (n - 14) ltac:(lia) Hsy ltac:(lia)),
            (ubound_testbit_hi po 1 (n - 13) ltac:(lia) Hpo ltac:(lia)),
            (ubound_testbit_hi sl 2 (n - 11) ltac:(lia) Hsl ltac:(lia)),
            (ubound_testbit_hi fhp 11 n ltac:(lia) Hfhp ltac:(lia)).
    reflexivity.
Qed.

Lemma tm_hdr_roundtrip : forall h : tm_hdr,
  valid_tm_hdr h -> tm_unpack_hdr (tm_pack_hdr h) = Some h.
Proof.
  intros [tf sc vc ocf mc vfc sh sy po sl fhp]
         [Htf0 [Hsc [Hvc [Hocf [Hmc [Hvfc [Hsh [Hsy [Hpo [Hsl Hfhp]]]]]]]]]]; simpl in *.
  assert (Htf : 0 <= tf < 4) by lia.
  unfold tm_pack_hdr, tm_unpack_hdr; simpl.
  pose proof (tm_w0_valid tf sc vc ocf Htf Hsc Hvc Hocf) as Hw0.
  pose proof (tm_w2_valid sh sy po sl fhp Hsh Hsy Hpo Hsl Hfhp) as Hw2.
  rewrite (u16_recombine _ Hw0), (u16_recombine _ Hw2).
  rewrite !(z_land_mask_id mc 0xff 8 ltac:(lia) eq_refl Hmc),
          !(z_land_mask_id vfc 0xff 8 ltac:(lia) eq_refl Hvfc).
  rewrite (z_land_mask_id tf 0x03 2 ltac:(lia) eq_refl Htf),
          (z_land_mask_id sc 0x03ff 10 ltac:(lia) eq_refl Hsc),
          (z_land_mask_id vc 0x07 3 ltac:(lia) eq_refl Hvc),
          (z_land_mask_id ocf 0x01 1 ltac:(lia) eq_refl Hocf),
          (z_land_mask_id sh 0x01 1 ltac:(lia) eq_refl Hsh),
          (z_land_mask_id sy 0x01 1 ltac:(lia) eq_refl Hsy),
          (z_land_mask_id po 0x01 1 ltac:(lia) eq_refl Hpo),
          (z_land_mask_id sl 0x03 2 ltac:(lia) eq_refl Hsl),
          (z_land_mask_id fhp 0x07ff 11 ltac:(lia) eq_refl Hfhp).
  f_equal. f_equal.
  - (* tf *)
    apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn]; [rewrite !Z.testbit_neg_r; try lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 0x03 2 n ltac:(lia) eq_refl). destruct (Z.ltb_spec n 2) as [Hlt | Hge].
    + rewrite Z.shiftr_spec, !Z.lor_spec, !Z.shiftl_spec; try lia.
      replace (n + 14 - 14) with n by lia.
      rewrite (ubound_testbit_hi sc 10 (n + 14 - 4) ltac:(lia) Hsc ltac:(lia)),
              (ubound_testbit_hi vc 3 (n + 14 - 1) ltac:(lia) Hvc ltac:(lia)),
              (ubound_testbit_hi ocf 1 (n + 14) ltac:(lia) Hocf ltac:(lia)), !orb_false_r.
      reflexivity.
    + symmetry. apply (ubound_testbit_hi tf 2 n ltac:(lia) Htf ltac:(lia)).
  - (* sc *)
    apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn]; [rewrite !Z.testbit_neg_r; try lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 0x03ff 10 n ltac:(lia) eq_refl). destruct (Z.ltb_spec n 10) as [Hlt | Hge].
    + rewrite Z.shiftr_spec, !Z.lor_spec, !Z.shiftl_spec; try lia.
      replace (n + 4 - 4) with n by lia.
      rewrite (Z.testbit_neg_r tf (n + 4 - 14) ltac:(lia)),
              (ubound_testbit_hi vc 3 (n + 4 - 1) ltac:(lia) Hvc ltac:(lia)),
              (ubound_testbit_hi ocf 1 (n + 4) ltac:(lia) Hocf ltac:(lia)), orb_false_l, !orb_false_r.
      reflexivity.
    + symmetry. apply (ubound_testbit_hi sc 10 n ltac:(lia) Hsc ltac:(lia)).
  - (* vc *)
    apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn]; [rewrite !Z.testbit_neg_r; try lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 0x07 3 n ltac:(lia) eq_refl). destruct (Z.ltb_spec n 3) as [Hlt | Hge].
    + rewrite Z.shiftr_spec, !Z.lor_spec, !Z.shiftl_spec; try lia.
      replace (n + 1 - 1) with n by lia.
      rewrite (Z.testbit_neg_r tf (n + 1 - 14) ltac:(lia)),
              (Z.testbit_neg_r sc (n + 1 - 4) ltac:(lia)),
              (ubound_testbit_hi ocf 1 (n + 1) ltac:(lia) Hocf ltac:(lia)), !orb_false_l, orb_false_r.
      reflexivity.
    + symmetry. apply (ubound_testbit_hi vc 3 n ltac:(lia) Hvc ltac:(lia)).
  - (* ocf *)
    apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn]; [rewrite !Z.testbit_neg_r; try lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 0x01 1 n ltac:(lia) eq_refl). destruct (Z.ltb_spec n 1) as [Hlt | Hge].
    + rewrite !Z.lor_spec, !Z.shiftl_spec; try lia.
      rewrite (Z.testbit_neg_r tf (n - 14) ltac:(lia)),
              (Z.testbit_neg_r sc (n - 4) ltac:(lia)),
              (Z.testbit_neg_r vc (n - 1) ltac:(lia)), !orb_false_l.
      reflexivity.
    + symmetry. apply (ubound_testbit_hi ocf 1 n ltac:(lia) Hocf ltac:(lia)).
  - (* sh *)
    apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn]; [rewrite !Z.testbit_neg_r; try lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 0x01 1 n ltac:(lia) eq_refl). destruct (Z.ltb_spec n 1) as [Hlt | Hge].
    + rewrite Z.shiftr_spec, !Z.lor_spec, !Z.shiftl_spec; try lia.
      replace (n + 15 - 15) with n by lia.
      rewrite (ubound_testbit_hi sy 1 (n + 15 - 14) ltac:(lia) Hsy ltac:(lia)),
              (ubound_testbit_hi po 1 (n + 15 - 13) ltac:(lia) Hpo ltac:(lia)),
              (ubound_testbit_hi sl 2 (n + 15 - 11) ltac:(lia) Hsl ltac:(lia)),
              (ubound_testbit_hi fhp 11 (n + 15) ltac:(lia) Hfhp ltac:(lia)), !orb_false_r.
      reflexivity.
    + symmetry. apply (ubound_testbit_hi sh 1 n ltac:(lia) Hsh ltac:(lia)).
  - (* sy *)
    apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn]; [rewrite !Z.testbit_neg_r; try lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 0x01 1 n ltac:(lia) eq_refl). destruct (Z.ltb_spec n 1) as [Hlt | Hge].
    + rewrite Z.shiftr_spec, !Z.lor_spec, !Z.shiftl_spec; try lia.
      replace (n + 14 - 14) with n by lia.
      rewrite (Z.testbit_neg_r sh (n + 14 - 15) ltac:(lia)),
              (ubound_testbit_hi po 1 (n + 14 - 13) ltac:(lia) Hpo ltac:(lia)),
              (ubound_testbit_hi sl 2 (n + 14 - 11) ltac:(lia) Hsl ltac:(lia)),
              (ubound_testbit_hi fhp 11 (n + 14) ltac:(lia) Hfhp ltac:(lia)), orb_false_l, !orb_false_r.
      reflexivity.
    + symmetry. apply (ubound_testbit_hi sy 1 n ltac:(lia) Hsy ltac:(lia)).
  - (* po *)
    apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn]; [rewrite !Z.testbit_neg_r; try lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 0x01 1 n ltac:(lia) eq_refl). destruct (Z.ltb_spec n 1) as [Hlt | Hge].
    + rewrite Z.shiftr_spec, !Z.lor_spec, !Z.shiftl_spec; try lia.
      replace (n + 13 - 13) with n by lia.
      rewrite (Z.testbit_neg_r sh (n + 13 - 15) ltac:(lia)),
              (Z.testbit_neg_r sy (n + 13 - 14) ltac:(lia)),
              (ubound_testbit_hi sl 2 (n + 13 - 11) ltac:(lia) Hsl ltac:(lia)),
              (ubound_testbit_hi fhp 11 (n + 13) ltac:(lia) Hfhp ltac:(lia)), !orb_false_l, !orb_false_r.
      reflexivity.
    + symmetry. apply (ubound_testbit_hi po 1 n ltac:(lia) Hpo ltac:(lia)).
  - (* sl *)
    apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn]; [rewrite !Z.testbit_neg_r; try lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 0x03 2 n ltac:(lia) eq_refl). destruct (Z.ltb_spec n 2) as [Hlt | Hge].
    + rewrite Z.shiftr_spec, !Z.lor_spec, !Z.shiftl_spec; try lia.
      replace (n + 11 - 11) with n by lia.
      rewrite (Z.testbit_neg_r sh (n + 11 - 15) ltac:(lia)),
              (Z.testbit_neg_r sy (n + 11 - 14) ltac:(lia)),
              (Z.testbit_neg_r po (n + 11 - 13) ltac:(lia)),
              (ubound_testbit_hi fhp 11 (n + 11) ltac:(lia) Hfhp ltac:(lia)), !orb_false_l, orb_false_r.
      reflexivity.
    + symmetry. apply (ubound_testbit_hi sl 2 n ltac:(lia) Hsl ltac:(lia)).
  - (* fhp *)
    apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn]; [rewrite !Z.testbit_neg_r; try lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 0x07ff 11 n ltac:(lia) eq_refl). destruct (Z.ltb_spec n 11) as [Hlt | Hge].
    + rewrite !Z.lor_spec, !Z.shiftl_spec; try lia.
      rewrite (Z.testbit_neg_r sh (n - 15) ltac:(lia)),
              (Z.testbit_neg_r sy (n - 14) ltac:(lia)),
              (Z.testbit_neg_r po (n - 13) ltac:(lia)),
              (Z.testbit_neg_r sl (n - 11) ltac:(lia)), !orb_false_l.
      reflexivity.
    + symmetry. apply (ubound_testbit_hi fhp 11 n ltac:(lia) Hfhp ltac:(lia)).
Qed.

Lemma tm_pack_hdr_valid : forall h : tm_hdr,
  Forall valid_byte (tm_pack_hdr h).
Proof.
  intro h. unfold tm_pack_hdr.
  repeat constructor; apply (z_land_ones_bound _ 8 ltac:(lia)).
Qed.

(** Headline Universal Theorem: TM Transfer Frame pack/unpack round-trip over all valid headers and 215-byte payloads. *)
Theorem tm_frame_roundtrip : forall h : tm_hdr, forall data : list Z,
  valid_tm_hdr h -> length data = 215%nat -> Forall valid_byte data ->
  exists fecf : Z, tm_unpack_frame (tm_pack_frame h data) = Some (h, data, fecf).
Proof.
  intros h data Hh Hlen Hdata.
  set (body := tm_pack_hdr h ++ data).
  set (fecf := crc16_ccitt body).
  exists fecf.
  assert (Hhdr_len : length (tm_pack_hdr h) = 6%nat) by reflexivity.
  assert (Hbody_len : length body = 221%nat) by (unfold body; rewrite length_app, Hhdr_len, Hlen; reflexivity).
  assert (Hbody_v : Forall valid_byte body).
  { unfold body. apply Forall_app_iff; split; [apply tm_pack_hdr_valid | exact Hdata]. }
  assert (Hfecf_u16 : valid_u16 fecf).
  { unfold fecf, crc16_ccitt. apply crc16_fold_bound; [unfold crc16_init, valid_u16; lia | exact Hbody_v]. }
  set (tail2 := [Z.land (Z.shiftr fecf 8) 0xff; Z.land fecf 0xff]).
  assert (Hlen223 : length (body ++ tail2) = 223%nat).
  { rewrite length_app, Hbody_len. reflexivity. }
  assert (Hf221 : firstn 221 (body ++ tail2) = body).
  { rewrite firstn_app, Hbody_len, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2; [reflexivity | lia]. }
  assert (Hnth221 : nth 221 (body ++ tail2) 0 = Z.land (Z.shiftr fecf 8) 0xff).
  { rewrite app_nth2, Hbody_len; [reflexivity | lia]. }
  assert (Hnth222 : nth 222 (body ++ tail2) 0 = Z.land fecf 0xff).
  { rewrite app_nth2, Hbody_len; [reflexivity | lia]. }
  assert (Hf6 : firstn 6 body = tm_pack_hdr h).
  { unfold body. rewrite firstn_app, Hhdr_len, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2; [reflexivity | lia]. }
  assert (Hs6 : skipn 6 body = data).
  { unfold body. rewrite skipn_app, Hhdr_len, Nat.sub_diag, skipn_all2; [reflexivity | lia]. }
  unfold tm_pack_frame, tm_unpack_frame, tm_unpack_frame_len.
  cbn [Nat.leb Nat.sub negb orb].
  fold body. fold fecf. fold tail2.
  rewrite Hlen223, Hf221, Hnth221, Hnth222.
  cbn [Nat.eqb negb].
  fold fecf.
  rewrite (u16_recombine fecf Hfecf_u16), Z.eqb_refl, Hf6, Hs6, (tm_hdr_roundtrip h Hh).
  destruct Hh as [Hver _]. rewrite Hver. reflexivity.
Qed.

(** * CCSDS 131.0-B-5 End-to-End CADU TX/RX Pipeline *)

Definition cadu_asm : list Z := [0x1a; 0xcf; 0xfc; 0x1d].

Definition list_Z_eqb (xs ys : list Z) : bool :=
  Nat.eqb (length xs) (length ys) &&
  forallb (fun '(x, y) => Z.eqb x y) (combine xs ys).

Definition cadu_tx (frame : list Z) (interleave : nat) (dual_basis randomize : bool) : list Z :=
  let cb := rs_interleave_encode frame interleave dual_basis in
  let payload := if randomize then ccsds_randomize cb else cb in
  cadu_asm ++ payload.

Definition cadu_rx (cadu : list Z) (interleave : nat) (dual_basis randomize : bool)
  : option (nat * list Z) :=
  if negb (Nat.leb 1 interleave && Nat.leb interleave 5) then None
  else if negb (Nat.eqb (length cadu) (4 + 255 * interleave)) then None
  else if negb (list_Z_eqb (firstn 4 cadu) cadu_asm) then None
  else
    let body := skipn 4 cadu in
    let cb := if randomize then ccsds_randomize body else body in
    match rs_deinterleave_decode cb interleave dual_basis with
    | None => None
    | Some (nerr, frame) =>
        match tm_unpack_frame_len (223 * interleave) frame with
        | Some _ => Some (nerr, frame)
        | None => None
        end
    end.

(** Manifest E2E Vector: e2e_02_i1_dual_rand_16err_burst. *)
Definition kat_e2e_spp_hdr : spp_hdr :=
  mkSppHdr 0 1 0 2046 3 16383 208.

Definition kat_e2e_spp_hdr_exp : list Z :=
  [0x17; 0xfe; 0xff; 0xff; 0x00; 0xd0].

Definition kat_e2e_tm_hdr : tm_hdr :=
  mkTmHdr 0 342 0 0 10 100 0 0 0 3 0.

Definition kat_e2e_tm_data : list Z :=
  [
   0x17; 0xfe; 0xff; 0xff; 0x00; 0xd0; 0xff; 0x0d; 0xc9; 0x97; 0xd9; 0xcf; 0x50; 0xb5; 0xf4; 0x7b;
   0xe0; 0xf7; 0xc6; 0xee; 0x9f; 0x81; 0xc1; 0xe2; 0x26; 0xaa; 0x90; 0x1b; 0xdf; 0x3e; 0xdd; 0x41;
   0x78; 0x4d; 0x42; 0x6d; 0x2b; 0xef; 0x0d; 0x4e; 0xff; 0x3e; 0xaf; 0xc3; 0xff; 0xf5; 0x61; 0x6e;
   0x65; 0x9c; 0xb3; 0x64; 0xbe; 0xeb; 0xa8; 0x46; 0x1a; 0x03; 0xc5; 0x43; 0x51; 0xab; 0xec; 0x7a;
   0xc9; 0xdf; 0xcd; 0xa0; 0x04; 0x0f; 0x63; 0x5d; 0x10; 0xc0; 0x98; 0x83; 0xf9; 0x8e; 0x53; 0x96;
   0x7b; 0x0d; 0x95; 0xa0; 0x8d; 0xca; 0x63; 0x86; 0x56; 0x8d; 0x1c; 0x5a; 0xac; 0x6e; 0x54; 0x5b;
   0xfb; 0x47; 0x2f; 0x01; 0x11; 0x63; 0x0a; 0x38; 0x03; 0x09; 0xae; 0xfd; 0x76; 0x43; 0x64; 0x5d;
   0x49; 0x78; 0x4c; 0x59; 0x98; 0x15; 0xa5; 0x63; 0xef; 0xf1; 0x0b; 0x21; 0xa6; 0xb3; 0x6e; 0x6e;
   0x11; 0x07; 0x91; 0x89; 0x17; 0x17; 0xd6; 0x8b; 0x27; 0xa8; 0x10; 0xd9; 0x83; 0xb3; 0xfe; 0x57;
   0x7b; 0x6d; 0x86; 0x25; 0xb5; 0x26; 0xc1; 0x73; 0xdf; 0xbd; 0xf4; 0xd3; 0x0d; 0x93; 0x01; 0x56;
   0x88; 0x15; 0x7f; 0x13; 0x22; 0x54; 0xa4; 0xb1; 0x9f; 0x36; 0x14; 0xcd; 0x85; 0x8f; 0xfa; 0xb2;
   0x72; 0x58; 0x6f; 0x65; 0x4b; 0x0c; 0xfd; 0xb4; 0x10; 0xb8; 0x0f; 0x18; 0x05; 0xc0; 0x3c; 0x85;
   0xc0; 0x5c; 0x9b; 0xb6; 0x88; 0x1a; 0x9d; 0x76; 0x37; 0xd8; 0x23; 0xd8; 0x4e; 0xf9; 0xba; 0x34;
   0x2c; 0x57; 0xd3; 0xd1; 0xf8; 0x9b; 0x44
  ].

Definition kat_e2e_tm_frame_exp : list Z :=
  [
   0x15; 0x60; 0x0a; 0x64; 0x18; 0x00; 0x17; 0xfe; 0xff; 0xff; 0x00; 0xd0; 0xff; 0x0d; 0xc9; 0x97;
   0xd9; 0xcf; 0x50; 0xb5; 0xf4; 0x7b; 0xe0; 0xf7; 0xc6; 0xee; 0x9f; 0x81; 0xc1; 0xe2; 0x26; 0xaa;
   0x90; 0x1b; 0xdf; 0x3e; 0xdd; 0x41; 0x78; 0x4d; 0x42; 0x6d; 0x2b; 0xef; 0x0d; 0x4e; 0xff; 0x3e;
   0xaf; 0xc3; 0xff; 0xf5; 0x61; 0x6e; 0x65; 0x9c; 0xb3; 0x64; 0xbe; 0xeb; 0xa8; 0x46; 0x1a; 0x03;
   0xc5; 0x43; 0x51; 0xab; 0xec; 0x7a; 0xc9; 0xdf; 0xcd; 0xa0; 0x04; 0x0f; 0x63; 0x5d; 0x10; 0xc0;
   0x98; 0x83; 0xf9; 0x8e; 0x53; 0x96; 0x7b; 0x0d; 0x95; 0xa0; 0x8d; 0xca; 0x63; 0x86; 0x56; 0x8d;
   0x1c; 0x5a; 0xac; 0x6e; 0x54; 0x5b; 0xfb; 0x47; 0x2f; 0x01; 0x11; 0x63; 0x0a; 0x38; 0x03; 0x09;
   0xae; 0xfd; 0x76; 0x43; 0x64; 0x5d; 0x49; 0x78; 0x4c; 0x59; 0x98; 0x15; 0xa5; 0x63; 0xef; 0xf1;
   0x0b; 0x21; 0xa6; 0xb3; 0x6e; 0x6e; 0x11; 0x07; 0x91; 0x89; 0x17; 0x17; 0xd6; 0x8b; 0x27; 0xa8;
   0x10; 0xd9; 0x83; 0xb3; 0xfe; 0x57; 0x7b; 0x6d; 0x86; 0x25; 0xb5; 0x26; 0xc1; 0x73; 0xdf; 0xbd;
   0xf4; 0xd3; 0x0d; 0x93; 0x01; 0x56; 0x88; 0x15; 0x7f; 0x13; 0x22; 0x54; 0xa4; 0xb1; 0x9f; 0x36;
   0x14; 0xcd; 0x85; 0x8f; 0xfa; 0xb2; 0x72; 0x58; 0x6f; 0x65; 0x4b; 0x0c; 0xfd; 0xb4; 0x10; 0xb8;
   0x0f; 0x18; 0x05; 0xc0; 0x3c; 0x85; 0xc0; 0x5c; 0x9b; 0xb6; 0x88; 0x1a; 0x9d; 0x76; 0x37; 0xd8;
   0x23; 0xd8; 0x4e; 0xf9; 0xba; 0x34; 0x2c; 0x57; 0xd3; 0xd1; 0xf8; 0x9b; 0x44; 0xf5; 0x2c
  ].

Definition kat_e2e_cadu_exp : list Z :=
  [
   0x1a; 0xcf; 0xfc; 0x1d; 0xea; 0x28; 0x04; 0xa4; 0x82; 0x0d; 0x67; 0x42; 0x71; 0xd3; 0x93; 0x7d;
   0x58; 0xba; 0x8f; 0x59; 0x83; 0x58; 0x2d; 0x79; 0xc6; 0xd9; 0x5f; 0xc9; 0xcc; 0xfe; 0x6e; 0x09;
   0x55; 0x2f; 0xcc; 0x1b; 0x6e; 0x8b; 0xc2; 0xbf; 0xe9; 0x5b; 0x99; 0x34; 0x5e; 0x34; 0x0c; 0xb4;
   0x42; 0x20; 0x72; 0xa2; 0x1a; 0xed; 0x04; 0x6d; 0x04; 0x2b; 0x1b; 0xe0; 0xa7; 0x45; 0x5d; 0xfa;
   0x81; 0xdd; 0xcf; 0x60; 0x38; 0x63; 0x6a; 0xa9; 0x84; 0x4f; 0x0b; 0x2d; 0xf5; 0x12; 0x4a; 0xb9;
   0xfd; 0x80; 0x0b; 0xf9; 0xf2; 0xde; 0x0e; 0xbe; 0x99; 0x1c; 0x87; 0xf5; 0xbd; 0xe3; 0x4b; 0xe8;
   0x30; 0xb1; 0xfc; 0x4a; 0xe6; 0x1a; 0xda; 0x6a; 0x84; 0x30; 0x7e; 0xa3; 0x5e; 0x65; 0x8c; 0x0e;
   0x37; 0x82; 0x35; 0x7b; 0x7a; 0x46; 0x98; 0x22; 0xf1; 0x48; 0xb0; 0x88; 0x1c; 0xde; 0x14; 0x51;
   0x03; 0x0c; 0xba; 0x7e; 0xff; 0xa1; 0x4a; 0xba; 0xce; 0xb9; 0x1a; 0xcf; 0x73; 0x40; 0x2d; 0xcd;
   0xad; 0xff; 0x4b; 0x4d; 0xb9; 0xae; 0x5f; 0x70; 0xd4; 0x7c; 0x88; 0x8d; 0x27; 0x2a; 0xad; 0xaf;
   0x8d; 0xad; 0x74; 0xa2; 0x1d; 0xd2; 0xd5; 0x80; 0x40; 0xf8; 0x9f; 0x84; 0xba; 0x81; 0x57; 0xe0;
   0x52; 0x59; 0x46; 0xfd; 0x46; 0x22; 0x3c; 0x09; 0xae; 0xe5; 0x95; 0x99; 0x2d; 0x7b; 0x7a; 0x1e;
   0x64; 0x09; 0x46; 0x87; 0xdd; 0x1b; 0xb5; 0xe6; 0xbf; 0xd9; 0xef; 0x7f; 0x10; 0x92; 0x63; 0x73;
   0x70; 0xa7; 0x84; 0x4e; 0x86; 0x07; 0x3d; 0xf5; 0x12; 0x9b; 0xe3; 0xd5; 0x57; 0xed; 0x9a; 0xbe;
   0x77; 0x8f; 0x80; 0x8d; 0x1e; 0x3e; 0x61; 0x4b; 0xc5; 0x1b; 0xe7; 0x83; 0xf3; 0xe2; 0x62; 0xdd;
   0x13; 0x82; 0x47; 0xd3; 0x86; 0xb8; 0x52; 0xd3; 0x33; 0xca; 0xd1; 0x48; 0x86; 0xaa; 0x3a; 0x5b;
   0xd0; 0xa1; 0xa9
  ].

Definition kat_e2e_cadu_rx : list Z :=
  [
   0x1a; 0xcf; 0xfc; 0x1d; 0xea; 0x28; 0x04; 0xa4; 0x82; 0x0d; 0x67; 0x42; 0x71; 0xd3; 0x93; 0x7d;
   0x58; 0xba; 0x8f; 0x59; 0x83; 0x58; 0x2d; 0x79; 0xc6; 0xd9; 0x5f; 0xc9; 0xcc; 0xfe; 0x6e; 0x09;
   0x55; 0x2f; 0xcc; 0x1b; 0x6e; 0x8b; 0xc2; 0xbf; 0xe9; 0x5b; 0x99; 0x34; 0x5e; 0x34; 0x0c; 0xb4;
   0x42; 0x20; 0x72; 0xa2; 0x1a; 0xed; 0x04; 0x6d; 0x04; 0x2b; 0x1b; 0xe0; 0xa7; 0x45; 0x5d; 0xfa;
   0x81; 0xdd; 0xcf; 0x60; 0x42; 0x1c; 0xc4; 0xef; 0xaa; 0x94; 0x73; 0xb5; 0x9b; 0xb0; 0x8d; 0xb7;
   0x36; 0x4e; 0x5d; 0x31; 0xf2; 0xde; 0x0e; 0xbe; 0x99; 0x1c; 0x87; 0xf5; 0xbd; 0xe3; 0x4b; 0xe8;
   0x30; 0xb1; 0xfc; 0x4a; 0xe6; 0x1a; 0xda; 0x6a; 0x84; 0x30; 0x7e; 0xa3; 0x5e; 0x65; 0x8c; 0x0e;
   0x37; 0x82; 0x35; 0x7b; 0x7a; 0x46; 0x98; 0x22; 0xf1; 0x48; 0xb0; 0x88; 0x1c; 0xde; 0x14; 0x51;
   0x03; 0x0c; 0xba; 0x7e; 0xff; 0xa1; 0x4a; 0xba; 0xce; 0xb9; 0x1a; 0xcf; 0x73; 0x40; 0x2d; 0xcd;
   0xad; 0xff; 0x4b; 0x4d; 0xb9; 0xae; 0x5f; 0x70; 0xd4; 0x7c; 0x88; 0x8d; 0x27; 0x2a; 0xad; 0xaf;
   0x8d; 0xad; 0x74; 0xa2; 0x1d; 0xd2; 0xd5; 0x80; 0x40; 0xf8; 0x9f; 0x84; 0xba; 0x81; 0x57; 0xe0;
   0x52; 0x59; 0x46; 0xfd; 0x46; 0x22; 0x3c; 0x09; 0xae; 0xe5; 0x95; 0x99; 0x2d; 0x7b; 0x7a; 0x1e;
   0x64; 0x09; 0x46; 0x87; 0xdd; 0x1b; 0xb5; 0xe6; 0xbf; 0xd9; 0xef; 0x7f; 0x10; 0x92; 0x63; 0x73;
   0x70; 0xa7; 0x84; 0x4e; 0x86; 0x07; 0x3d; 0xf5; 0x12; 0x9b; 0xe3; 0xd5; 0x57; 0xed; 0x9a; 0xbe;
   0x77; 0x8f; 0x80; 0x8d; 0x1e; 0x3e; 0x61; 0x4b; 0xc5; 0x1b; 0xe7; 0x83; 0xf3; 0xe2; 0x62; 0xdd;
   0x13; 0x82; 0x47; 0xd3; 0x86; 0xb8; 0x52; 0xd3; 0x33; 0xca; 0xd1; 0x48; 0x86; 0xaa; 0x3a; 0x5b;
   0xd0; 0xa1; 0xa9
  ].

(** Headline E2E Theorem: SPP -> TM Frame -> CADU TX (dual-basis + PRNG + ASM) -> 16-byte burst -> CADU RX recovery. *)
Theorem cadu_e2e_16_error_recovery :
  spp_pack_hdr kat_e2e_spp_hdr = kat_e2e_spp_hdr_exp /\
  tm_pack_frame kat_e2e_tm_hdr kat_e2e_tm_data = kat_e2e_tm_frame_exp /\
  cadu_tx kat_e2e_tm_frame_exp 1 true true = kat_e2e_cadu_exp /\
  cadu_rx kat_e2e_cadu_rx 1 true true = Some (16%nat, kat_e2e_tm_frame_exp).
Proof.
  repeat split; vm_compute; reflexivity.
Qed.
