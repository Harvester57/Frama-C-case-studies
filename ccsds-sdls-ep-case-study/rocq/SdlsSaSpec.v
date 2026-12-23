(** * CCSDS 355.0-B-2 / 355.1-B-1 Security Association, Key Ring, and Anti-Replay Specification
 *
 * Pure functional Rocq 9.2 (Track B) specification and universal proofs for:
 *   - Locked protocol constants synchronized with c/sdls_ep_types.h and
 *     scripts/check_spec_sync.py
 *   - GVCID, SA, Key Ring, Log Entry, and SDLS-EP Context records and strengthened
 *     invariants (ctx_valid, unique_active_gvcid, sa_key_bindings_valid,
 *     sa_iv_prefixes_valid, valid_u32_z verify_ctr)
 *   - Wrap-safe 32-bit Anti-Replay Sequence Number (ARSN) RX window arithmetic:
 *     replay rejection, stale rejection, forward acceptance, and exact 32-bit
 *     wraparound (0xFFFFFFFE -> 0xFFFFFFFF -> 0x00000000)
 *   - SA lifecycle FSM transitions (Create, Rekey, Start, Stop, Expire, Delete,
 *     SetARSN, SetARSNW) preserving strengthened ctx_valid, rejecting duplicate
 *     active GVCIDs, SA_UNKEYED starts, reserved/duplicate IV prefixes, direction
 *     mismatches, and non-monotonic / operational SetARSN
 *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

(** * Locked Protocol Constants (Synced with c/sdls_ep_types.h) *)

(* Bounded table capacities & limits *)
Definition SDLS_MAX_SAS : Z := 16%Z.
Definition SDLS_MAX_KEYS : Z := 32%Z.
Definition SDLS_MASTER_KEY_COUNT : Z := 4%Z.
Definition SDLS_MAX_LOG_ENTRIES : Z := 16%Z.
Definition SDLS_OTAR_MAX_KEYS : Z := 4%Z.
Definition SDLS_KEYV_MAX_KEYS : Z := 4%Z.
Definition SDLS_ARSNW_MAX : Z := 255%Z.

(* Frame & cryptographic field sizes (bytes) *)
Definition SDLS_TC_HDR_BYTES : Z := 5%Z.
Definition SDLS_TC_MAX_FRAME_BYTES : Z := 1024%Z.
Definition SDLS_TM_HDR_BYTES : Z := 6%Z.
Definition SDLS_TM_FRAME_BYTES : Z := 223%Z.
Definition SDLS_TM_FECF_BYTES : Z := 2%Z.
Definition SDLS_TM_SEC_HDR_MAX_BYTES : Z := 64%Z.
Definition SDLS_SPI_BYTES : Z := 2%Z.
Definition SDLS_GCM_IV_BYTES : Z := 12%Z.
Definition SDLS_IV_PREFIX_BYTES : Z := 8%Z.
Definition SDLS_GCM_TAG_BYTES : Z := 16%Z.
Definition SDLS_ARSN_BYTES : Z := 4%Z.
Definition SDLS_SEC_HDR_BYTES : Z := 6%Z.
Definition SDLS_TC_AAD_BYTES : Z := 11%Z.
Definition SDLS_EP_HDR_BYTES : Z := 4%Z.
Definition SDLS_EP_MAX_PDU_BYTES : Z := 256%Z.
Definition SDLS_OTAR_KEY_BLOCK_BYTES : Z := 34%Z.
Definition SDLS_KEYV_CHALLENGE_BYTES : Z := 16%Z.
Definition SDLS_KEYV_REPLY_BLK_BYTES : Z := 46%Z.

(* Domain-separated KeyVerification 8-byte IV prefix (forbidden for SAs) *)
Definition SDLS_KEYV_IV_PREFIX_B0 : Z := 0xFF%Z.
Definition SDLS_KEYV_IV_PREFIX_B1 : Z := 0xFE%Z.
Definition SDLS_KEYV_IV_PREFIX_B2 : Z := 0x00%Z.
Definition SDLS_KEYV_IV_PREFIX_B3 : Z := 0x00%Z.
Definition SDLS_KEYV_IV_PREFIX_B4 : Z := 0x00%Z.
Definition SDLS_KEYV_IV_PREFIX_B5 : Z := 0x00%Z.
Definition SDLS_KEYV_IV_PREFIX_B6 : Z := 0x00%Z.
Definition SDLS_KEYV_IV_PREFIX_B7 : Z := 0x00%Z.

Definition SDLS_KEYV_IV_PREFIX : list Z :=
  [SDLS_KEYV_IV_PREFIX_B0; SDLS_KEYV_IV_PREFIX_B1;
   SDLS_KEYV_IV_PREFIX_B2; SDLS_KEYV_IV_PREFIX_B3;
   SDLS_KEYV_IV_PREFIX_B4; SDLS_KEYV_IV_PREFIX_B5;
   SDLS_KEYV_IV_PREFIX_B6; SDLS_KEYV_IV_PREFIX_B7].

(* Channel directions *)
Definition SDLS_DIR_TC : Z := 0%Z.
Definition SDLS_DIR_TM : Z := 2%Z.

(* SA service types *)
Definition SDLS_SVC_CLEAR : Z := 0%Z.
Definition SDLS_SVC_AUTH : Z := 1%Z.
Definition SDLS_SVC_ENC : Z := 2%Z.
Definition SDLS_SVC_AEAD : Z := 3%Z.

(* SA lifecycle states *)
Definition SA_NONE : Z := 0%Z.
Definition SA_UNKEYED : Z := 1%Z.
Definition SA_KEYED : Z := 2%Z.
Definition SA_OPERATIONAL : Z := 3%Z.
Definition SA_EXPIRED : Z := 4%Z.

(* Key lifecycle states *)
Definition KEY_PREACTIVE : Z := 0%Z.
Definition KEY_ACTIVE : Z := 1%Z.
Definition KEY_DEACTIVATED : Z := 2%Z.
Definition KEY_DESTROYED : Z := 3%Z.
Definition KEY_CORRUPTED : Z := 4%Z.
Definition KEY_EMPTY : Z := 5%Z.

(* Key types *)
Definition KEY_TYPE_MASTER : Z := 0%Z.
Definition KEY_TYPE_SESSION : Z := 1%Z.

(* EP-PDU header flags *)
Definition SDLS_PDU_TYPE_CMD : Z := 0%Z.
Definition SDLS_PDU_TYPE_REPLY : Z := 1%Z.
Definition SDLS_PDU_USER_CCSDS : Z := 0%Z.
Definition SDLS_PDU_USER_CUSTOM : Z := 1%Z.

(* Service groups (CCSDS 355.1-B-1 Table 3-1) *)
Definition SG_KEY_MGMT : Z := 0%Z.
Definition SG_SA_MGMT : Z := 1%Z.
Definition SG_SEC_MON_CTRL : Z := 3%Z.

(* Key Management PIDs *)
Definition PID_OTAR : Z := 1%Z.
Definition PID_KEY_ACTIVATION : Z := 2%Z.
Definition PID_KEY_DEACTIVATION : Z := 3%Z.
Definition PID_KEY_VERIFICATION : Z := 4%Z.
Definition PID_KEY_DESTRUCTION : Z := 6%Z.
Definition PID_KEY_INVENTORY : Z := 7%Z.

(* SA Management PIDs *)
Definition PID_READ_ARSN : Z := 0%Z.
Definition PID_CREATE_SA : Z := 1%Z.
Definition PID_DELETE_SA : Z := 4%Z.
Definition PID_SET_ARSNW : Z := 5%Z.
Definition PID_REKEY_SA : Z := 6%Z.
Definition PID_EXPIRE_SA : Z := 9%Z.
Definition PID_SET_ARSN : Z := 10%Z.
Definition PID_START_SA : Z := 11%Z.
Definition PID_STOP_SA : Z := 14%Z.
Definition PID_SA_STATUS : Z := 15%Z.

(* Security Monitoring & Control PIDs *)
Definition PID_PING : Z := 1%Z.
Definition PID_LOG_STATUS : Z := 2%Z.
Definition PID_DUMP_LOG : Z := 3%Z.
Definition PID_ERASE_LOG : Z := 4%Z.
Definition PID_SELF_TEST : Z := 5%Z.
Definition PID_ALARM_FLAG : Z := 7%Z.

(* Monitoring & Control self-test & event IDs *)
Definition SDLS_ST_OK : Z := 0%Z.
Definition SDLS_ST_NOK : Z := 255%Z.

Definition SDLS_EID_FECF_ERR : Z := 0%Z.
Definition SDLS_EID_MKID_INVALID : Z := 1%Z.
Definition SDLS_EID_MKID_STATE_ERR : Z := 2%Z.
Definition SDLS_EID_KEY_TRANSITION_ERR : Z := 3%Z.
Definition SDLS_EID_SPI_INVALID : Z := 4%Z.
Definition SDLS_EID_REPLAY_ERR : Z := 6%Z.
Definition SDLS_EID_OTAR_MK_ERR : Z := 7%Z.
Definition SDLS_EID_AUTH_ERR : Z := 8%Z.
Definition SDLS_EID_SA_STATE_ERR : Z := 9%Z.

(* Return / error codes *)
Definition SDLS_OK : Z := 0%Z.
Definition SDLS_ERR_INVALID_ARG : Z := (-1)%Z.
Definition SDLS_ERR_FRAME_TOO_SHORT : Z := (-2)%Z.
Definition SDLS_ERR_FRAME_TOO_LONG : Z := (-3)%Z.
Definition SDLS_ERR_FRAME_LEN_MISMATCH : Z := (-4)%Z.
Definition SDLS_ERR_UNDERFLOW : Z := (-5)%Z.
Definition SDLS_ERR_INVALID_HEADER : Z := (-6)%Z.
Definition SDLS_ERR_CTRL_CMD_FRAME : Z := (-7)%Z.
Definition SDLS_ERR_BAD_FECF : Z := (-8)%Z.
Definition SDLS_ERR_BAD_SEC_HDR : Z := (-9)%Z.
Definition SDLS_ERR_SA_NOT_FOUND : Z := (-10)%Z.
Definition SDLS_ERR_SA_STATE : Z := (-11)%Z.
Definition SDLS_ERR_SA_GVCID_MISMATCH : Z := (-12)%Z.
Definition SDLS_ERR_DUPLICATE_GVCID : Z := (-13)%Z.
Definition SDLS_ERR_KEY_NOT_FOUND : Z := (-14)%Z.
Definition SDLS_ERR_KEY_STATE : Z := (-15)%Z.
Definition SDLS_ERR_KEY_TYPE : Z := (-16)%Z.
Definition SDLS_ERR_AUTH_FAILED : Z := (-17)%Z.
Definition SDLS_ERR_REPLAY : Z := (-18)%Z.
Definition SDLS_ERR_BAD_EP_PDU : Z := (-19)%Z.
Definition SDLS_ERR_CONTROL_SA_LOCKED : Z := (-20)%Z.
Definition SDLS_ERR_RS_DECODE : Z := (-21)%Z.
Definition SDLS_ERR_ARSN_EXHAUSTED : Z := (-22)%Z.
Definition SDLS_ERR_KEYV_EXHAUSTED : Z := (-23)%Z.
Definition SDLS_ERR_DUPLICATE_IV : Z := (-24)%Z.

(** * Integer Widths, Big-Endian Codecs, and List Update Utilities *)

Definition u32_mod : Z := 4294967296%Z.
Definition SDLS_UINT32_MAX : Z := 4294967295%Z.
Definition valid_byte_z (b : Z) : Prop := 0 <= b < 256.
Definition valid_u16_z (x : Z) : Prop := 0 <= x < 65536.
Definition valid_u32_z (x : Z) : Prop := 0 <= x < u32_mod.

Definition u32_wrap (x : Z) : Z := x mod u32_mod.

Definition u16_to_be (x : Z) : list Z :=
  [Z.land (Z.shiftr x 8) 255; Z.land x 255].

Definition u32_to_be (x : Z) : list Z :=
  [ Z.land (Z.shiftr x 24) 255;
    Z.land (Z.shiftr x 16) 255;
    Z.land (Z.shiftr x 8)  255;
    Z.land x               255 ].

Definition be_to_u16 (b0 b1 : Z) : Z :=
  Z.lor (Z.shiftl (Z.land b0 255) 8) (Z.land b1 255).

Definition be_to_u32 (b0 b1 b2 b3 : Z) : Z :=
  Z.lor (Z.shiftl (Z.land b0 255) 24)
  (Z.lor (Z.shiftl (Z.land b1 255) 16)
  (Z.lor (Z.shiftl (Z.land b2 255) 8)
         (Z.land b3 255))).

Fixpoint list_z_eqb (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => (x =? y) && list_z_eqb xs ys
  | _, _ => false
  end.

Lemma list_z_eqb_eq : forall a b, list_z_eqb a b = true <-> a = b.
Proof.
  induction a as [| x xs IH]; intros [| y ys]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - rewrite andb_true_iff, Z.eqb_eq, IH in H. destruct H as [-> ->]. reflexivity.
  - inversion H; subst. rewrite andb_true_iff, Z.eqb_eq, IH. split; reflexivity.
Qed.

Lemma list_z_eqb_false_neq : forall a b, list_z_eqb a b = false <-> a <> b.
Proof.
  intros a b. split.
  - intros Hf Heq. subst.
    assert (Ht : list_z_eqb b b = true) by (apply list_z_eqb_eq; reflexivity).
    rewrite Ht in Hf; discriminate.
  - intro Hne. destruct (list_z_eqb a b) eqn:E; [apply list_z_eqb_eq in E; contradiction | reflexivity].
Qed.

Lemma sdls_ubound_testbit_hi : forall x k n : Z,
  0 <= k -> 0 <= x < 2 ^ k -> k <= n -> Z.testbit x n = false.
Proof.
  intros x k n Hk [Hlo Hhi] Hn.
  destruct (Z.eq_dec x 0) as [-> | Hnz]; [apply Z.bits_0 |].
  apply Z.bits_above_log2; [exact Hlo |].
  assert (Hlog : Z.log2 x < k) by (apply Z.log2_lt_pow2; lia).
  lia.
Qed.

Lemma sdls_land_255_spec : forall x n : Z,
  Z.testbit (Z.land x 255) n = if Z.ltb n 8 then Z.testbit x n else false.
Proof.
  intros x n.
  change 255 with (Z.ones 8).
  rewrite Z.land_spec.
  destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn].
  - rewrite Z.testbit_neg_r by lia.
    destruct (Z.ltb_spec n 8); [rewrite Z.testbit_neg_r by lia; reflexivity | lia].
  - destruct (Z.ltb_spec n 8) as [Hlt | Hge].
    + rewrite Z.ones_spec_low by lia. apply andb_true_r.
    + rewrite Z.ones_spec_high by lia. apply andb_false_r.
Qed.

Lemma sdls_land_255_bound : forall x : Z, valid_byte_z (Z.land x 255).
Proof.
  intro x. unfold valid_byte_z.
  change 255 with (Z.ones 8).
  rewrite Z.land_ones by lia.
  apply Z.mod_pos_bound. lia.
Qed.

Lemma u16_to_be_valid : forall x : Z, Forall valid_byte_z (u16_to_be x).
Proof.
  intro x. unfold u16_to_be. repeat constructor; apply sdls_land_255_bound.
Qed.

Lemma u32_to_be_valid : forall x : Z, Forall valid_byte_z (u32_to_be x).
Proof.
  intro x. unfold u32_to_be. repeat constructor; apply sdls_land_255_bound.
Qed.

Lemma be_to_u16_bound : forall b0 b1 : Z, valid_u16_z (be_to_u16 b0 b1).
Proof.
  intros b0 b1. unfold valid_u16_z, be_to_u16.
  pose proof (sdls_land_255_bound b0) as [H0l H0h].
  pose proof (sdls_land_255_bound b1) as [H1l H1h].
  unfold valid_byte_z in *.
  split.
  - apply Z.lor_nonneg; split; [apply Z.shiftl_nonneg; lia | lia].
  - assert (Hbit : forall n, 16 <= n ->
      Z.testbit (Z.lor (Z.shiftl (Z.land b0 255) 8) (Z.land b1 255)) n = false).
    { intros n Hn. rewrite Z.lor_spec, Z.shiftl_spec by lia.
      rewrite (sdls_ubound_testbit_hi (Z.land b0 255) 8 (n - 8) ltac:(lia) ltac:(change (2^8) with 256; lia) ltac:(lia)).
      rewrite (sdls_ubound_testbit_hi (Z.land b1 255) 8 n ltac:(lia) ltac:(change (2^8) with 256; lia) ltac:(lia)).
      reflexivity. }
    set (v := Z.lor (Z.shiftl (Z.land b0 255) 8) (Z.land b1 255)) in *.
    destruct (Z.eq_dec v 0) as [-> | Hnz]; [lia |].
    assert (Hnn : 0 <= v) by (unfold v; apply Z.lor_nonneg; split; [apply Z.shiftl_nonneg; lia | lia]).
    assert (Hpos : 0 < v) by lia.
    change 65536 with (2 ^ 16).
    apply Z.log2_lt_pow2; [exact Hpos |].
    destruct (Z_lt_ge_dec (Z.log2 v) 16) as [Hlt | Hge]; [exact Hlt |].
    pose proof (Z.bit_log2 v Hpos) as Hbl.
    rewrite (Hbit (Z.log2 v) ltac:(lia)) in Hbl. discriminate.
Qed.

Lemma be_to_u32_bound : forall b0 b1 b2 b3 : Z, valid_u32_z (be_to_u32 b0 b1 b2 b3).
Proof.
  intros b0 b1 b2 b3. unfold valid_u32_z, u32_mod, be_to_u32.
  pose proof (sdls_land_255_bound b0) as H0.
  pose proof (sdls_land_255_bound b1) as H1.
  pose proof (sdls_land_255_bound b2) as H2.
  pose proof (sdls_land_255_bound b3) as H3.
  unfold valid_byte_z in *.
  set (v := Z.lor (Z.shiftl (Z.land b0 255) 24)
            (Z.lor (Z.shiftl (Z.land b1 255) 16)
            (Z.lor (Z.shiftl (Z.land b2 255) 8)
                   (Z.land b3 255)))).
  assert (Hnn : 0 <= v).
  { unfold v. repeat (apply Z.lor_nonneg; split); try apply Z.shiftl_nonneg; lia. }
  split; [exact Hnn |].
  destruct (Z.eq_dec v 0) as [-> | Hnz]; [lia |].
  assert (Hpos : 0 < v) by lia.
  change 4294967296 with (2 ^ 32).
  apply Z.log2_lt_pow2; [exact Hpos |].
  destruct (Z_lt_ge_dec (Z.log2 v) 32) as [Hlt | Hge]; [exact Hlt |].
  pose proof (Z.bit_log2 v Hpos) as Hbl.
  assert (Hbit : forall k, 32 <= k -> Z.testbit v k = false).
  { intros k Hk. unfold v. rewrite !Z.lor_spec, !Z.shiftl_spec by lia.
    rewrite (sdls_ubound_testbit_hi (Z.land b0 255) 8 (k - 24) ltac:(lia) ltac:(change (2^8) with 256; lia) ltac:(lia)).
    rewrite (sdls_ubound_testbit_hi (Z.land b1 255) 8 (k - 16) ltac:(lia) ltac:(change (2^8) with 256; lia) ltac:(lia)).
    rewrite (sdls_ubound_testbit_hi (Z.land b2 255) 8 (k - 8) ltac:(lia) ltac:(change (2^8) with 256; lia) ltac:(lia)).
    rewrite (sdls_ubound_testbit_hi (Z.land b3 255) 8 k ltac:(lia) ltac:(change (2^8) with 256; lia) ltac:(lia)).
    reflexivity. }
  rewrite (Hbit (Z.log2 v) ltac:(lia)) in Hbl. discriminate.
Qed.

Lemma be_to_u16_roundtrip : forall x : Z,
  valid_u16_z x ->
  be_to_u16 (Z.land (Z.shiftr x 8) 255) (Z.land x 255) = x.
Proof.
  intros x Hx. unfold be_to_u16. apply Z.bits_inj. intro n.
  destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn]; [rewrite !Z.testbit_neg_r by lia; reflexivity |].
  rewrite Z.lor_spec, !sdls_land_255_spec.
  destruct (Z_lt_ge_dec n 8) as [Hlt8 | Hge8].
  - rewrite Z.shiftl_spec_low by lia.
    destruct (Z.ltb_spec n 8); [reflexivity | lia].
  - destruct (Z.ltb_spec n 8); [lia |]. rewrite orb_false_r.
    rewrite Z.shiftl_spec by lia.
    rewrite !sdls_land_255_spec.
    destruct (Z.ltb_spec (n - 8) 8) as [Hlt16 | Hge16].
    + rewrite Z.shiftr_spec by lia. replace (n - 8 + 8) with n by lia. reflexivity.
    + symmetry. apply (sdls_ubound_testbit_hi x 16 n ltac:(lia)); [change (2^16) with 65536; exact Hx | lia].
Qed.

Lemma be_to_u32_roundtrip : forall x : Z,
  valid_u32_z x ->
  be_to_u32 (Z.land (Z.shiftr x 24) 255)
            (Z.land (Z.shiftr x 16) 255)
            (Z.land (Z.shiftr x 8) 255)
            (Z.land x 255) = x.
Proof.
  intros x Hx. unfold be_to_u32. apply Z.bits_inj. intro n.
  destruct (Z_lt_ge_dec n 0) as [Hneg | Hnn]; [rewrite !Z.testbit_neg_r by lia; reflexivity |].
  rewrite !Z.lor_spec, !Z.shiftl_spec by lia.
  rewrite !sdls_land_255_spec.
  destruct (Z.ltb_spec n 8) as [H8 | Hge8].
  - rewrite !Z.testbit_neg_r by lia.
    destruct (Z.ltb_spec (n - 24) 8); try lia.
    destruct (Z.ltb_spec (n - 16) 8); try lia.
    destruct (Z.ltb_spec (n - 8) 8); try lia.
    reflexivity.
  - destruct (Z.ltb_spec (n - 8) 8) as [H16 | Hge16].
    + rewrite !Z.testbit_neg_r by lia.
      destruct (Z.ltb_spec (n - 24) 8); try lia.
      destruct (Z.ltb_spec (n - 16) 8); try lia.
      rewrite Z.shiftr_spec by lia. replace (n - 8 + 8) with n by lia.
      rewrite !orb_false_l, orb_false_r. reflexivity.
    + destruct (Z.ltb_spec (n - 16) 8) as [H24 | Hge24].
      * rewrite Z.testbit_neg_r by lia.
        destruct (Z.ltb_spec (n - 24) 8); try lia.
        rewrite Z.shiftr_spec by lia. replace (n - 16 + 16) with n by lia.
        rewrite orb_false_l, !orb_false_r. reflexivity.
      * destruct (Z.ltb_spec (n - 24) 8) as [H32 | Hge32].
        -- rewrite Z.shiftr_spec by lia. replace (n - 24 + 24) with n by lia.
           rewrite !orb_false_r. reflexivity.
        -- rewrite !orb_false_r. symmetry.
           apply (sdls_ubound_testbit_hi x 32 n ltac:(lia));
             [change (2^32) with 4294967296; exact Hx | lia].
Qed.

Fixpoint list_set {A : Type} (idx : nat) (v : A) (l : list A) : list A :=
  match l, idx with
  | [], _ => []
  | _ :: xs, O => v :: xs
  | x :: xs, S k => x :: list_set k v xs
  end.

Lemma list_set_length : forall (A : Type) (idx : nat) (v : A) (l : list A),
  length (list_set idx v l) = length l.
Proof.
  intros A idx v l. revert idx.
  induction l as [| x xs IH]; intros [| k]; simpl; try reflexivity; f_equal; apply IH.
Qed.

Lemma nth_error_list_set_eq : forall (A : Type) (idx : nat) (v : A) (l : list A),
  (idx < length l)%nat -> nth_error (list_set idx v l) idx = Some v.
Proof.
  intros A idx v l. revert idx.
  induction l as [| x xs IH]; intros [| k] H; simpl in *; try lia; try reflexivity.
  apply IH. lia.
Qed.

Lemma nth_error_list_set_neq : forall (A : Type) (i j : nat) (v : A) (l : list A),
  i <> j -> nth_error (list_set i v l) j = nth_error l j.
Proof.
  intros A i j v l. revert i j.
  induction l as [| x xs IH]; intros [| i] [| j] Hneq; simpl; try reflexivity; try lia.
  apply IH. lia.
Qed.

Lemma nth_error_in_bounds : forall (A : Type) (i : nat) (l : list A) (x : A),
  nth_error l i = Some x -> (i < length l)%nat.
Proof.
  intros A i l x H. apply nth_error_Some. rewrite H. discriminate.
Qed.

Lemma Forall_repeat : forall (A : Type) (P : A -> Prop) (x : A) (n : nat),
  P x -> Forall P (repeat x n).
Proof.
  intros A P x n Hx. induction n as [| n' IH]; simpl; constructor; assumption.
Qed.

Lemma nth_error_In : forall (A : Type) (l : list A) (i : nat) (x : A),
  nth_error l i = Some x -> In x l.
Proof.
  intros A l i x H. revert i H.
  induction l as [| a xs IH]; intros [| k] H; simpl in *; try discriminate.
  - inversion H; subst. left; reflexivity.
  - right. apply (IH k H).
Qed.

(** * Protocol Records: GVCID, SA, Key Ring, Log, and SDLS-EP Context *)

Record sdls_gvcid : Type := mkGvcid {
  gvcid_dir  : Z;
  gvcid_tfvn : Z;
  gvcid_scid : Z;
  gvcid_vcid : Z
}.

Definition gvcid_eqb (g1 g2 : sdls_gvcid) : bool :=
  (gvcid_dir g1 =? gvcid_dir g2) &&
  (gvcid_tfvn g1 =? gvcid_tfvn g2) &&
  (gvcid_scid g1 =? gvcid_scid g2) &&
  (gvcid_vcid g1 =? gvcid_vcid g2).

Lemma gvcid_eqb_eq : forall g1 g2, gvcid_eqb g1 g2 = true <-> g1 = g2.
Proof.
  intros [d1 t1 s1 v1] [d2 t2 s2 v2]. unfold gvcid_eqb; simpl.
  rewrite !andb_true_iff, !Z.eqb_eq. split.
  - intros [[[-> ->] ->] ->]. reflexivity.
  - intro H. inversion H; subst. repeat split; reflexivity.
Qed.

Definition valid_gvcid (g : sdls_gvcid) : Prop :=
  ((gvcid_dir g = SDLS_DIR_TC /\ 0 <= gvcid_vcid g < 64) \/
   (gvcid_dir g = SDLS_DIR_TM /\ 0 <= gvcid_vcid g < 8)) /\
  gvcid_tfvn g = 0 /\
  0 <= gvcid_scid g < 1024.

Record sdls_sa : Type := mkSa {
  sa_spi       : Z;
  sa_state     : Z;
  sa_svc       : Z;
  sa_lpid      : Z;
  sa_ekid      : Z;
  sa_gvcid     : sdls_gvcid;
  sa_iv_prefix : list Z;
  sa_arsn      : Z;
  sa_arsnw     : Z
}.

Record sdls_key_entry : Type := mkKeyEntry {
  ke_kid   : Z;
  ke_state : Z;
  ke_type  : Z;
  ke_bytes : list Z
}.

Record sdls_log_entry : Type := mkLogEntry {
  le_event_id   : Z;
  le_spi_or_kid : Z;
  le_error_code : Z
}.

Record sdls_ctx : Type := mkSdlsCtx {
  ctx_sas          : list sdls_sa;
  ctx_keys         : list sdls_key_entry;
  ctx_log          : list sdls_log_entry;
  ctx_total_events : Z;
  ctx_alarm_flag   : Z;
  ctx_self_test_ok : Z;
  ctx_verify_ctr   : Z
}.

Definition init_sa (spi : nat) : sdls_sa :=
  mkSa (Z.of_nat spi) SA_NONE SDLS_SVC_CLEAR 0 0
       (mkGvcid SDLS_DIR_TC 0 0 0) (repeat 0 8) 0 0.

Definition init_key (kid : nat) : sdls_key_entry :=
  mkKeyEntry (Z.of_nat kid) KEY_EMPTY
             (if (kid <? 4)%nat then KEY_TYPE_MASTER else KEY_TYPE_SESSION)
             (repeat 0 32).

Definition init_ctx : sdls_ctx :=
  mkSdlsCtx
    (map init_sa (seq 0 16))
    (map init_key (seq 0 32))
    []
    0
    0
    SDLS_ST_OK
    0.

Definition get_sa (ctx : sdls_ctx) (spi : Z) : option sdls_sa :=
  if (0 <=? spi) && (spi <? SDLS_MAX_SAS)
  then nth_error (ctx_sas ctx) (Z.to_nat spi)
  else None.

Definition set_sa (ctx : sdls_ctx) (spi : Z) (sa : sdls_sa) : sdls_ctx :=
  mkSdlsCtx
    (list_set (Z.to_nat spi) sa (ctx_sas ctx))
    (ctx_keys ctx)
    (ctx_log ctx)
    (ctx_total_events ctx)
    (ctx_alarm_flag ctx)
    (ctx_self_test_ok ctx)
    (ctx_verify_ctr ctx).

Definition get_key (ctx : sdls_ctx) (kid : Z) : option sdls_key_entry :=
  if (0 <=? kid) && (kid <? SDLS_MAX_KEYS)
  then nth_error (ctx_keys ctx) (Z.to_nat kid)
  else None.

Definition set_key (ctx : sdls_ctx) (kid : Z) (ke : sdls_key_entry) : sdls_ctx :=
  mkSdlsCtx
    (ctx_sas ctx)
    (list_set (Z.to_nat kid) ke (ctx_keys ctx))
    (ctx_log ctx)
    (ctx_total_events ctx)
    (ctx_alarm_flag ctx)
    (ctx_self_test_ok ctx)
    (ctx_verify_ctr ctx).

Definition set_verify_ctr (ctx : sdls_ctx) (ctr : Z) : sdls_ctx :=
  mkSdlsCtx
    (ctx_sas ctx)
    (ctx_keys ctx)
    (ctx_log ctx)
    (ctx_total_events ctx)
    (ctx_alarm_flag ctx)
    (ctx_self_test_ok ctx)
    ctr.

Definition ctx_log_event (ctx : sdls_ctx) (eid id err : Z) (raise_alarm : bool) : sdls_ctx :=
  let new_total := Z.land (ctx_total_events ctx + 1) 0xFFFF in
  let new_log :=
    if (length (ctx_log ctx) <? 16)%nat
    then ctx_log ctx ++ [mkLogEntry eid (Z.land id 0xFFFF) err]
    else ctx_log ctx in
  let new_alarm := if raise_alarm then 1 else ctx_alarm_flag ctx in
  mkSdlsCtx (ctx_sas ctx) (ctx_keys ctx) new_log new_total new_alarm
            (ctx_self_test_ok ctx) (ctx_verify_ctr ctx).

(** * Strengthened Context Validity, Key-Binding, and IV-Prefix Uniqueness Invariants *)

Definition sa_uses_key (sa : sdls_sa) : Prop :=
  (sa_state sa = SA_KEYED \/ sa_state sa = SA_OPERATIONAL) /\
  sa_svc sa <> SDLS_SVC_CLEAR.

Definition sa_uses_key_bool (sa : sdls_sa) : bool :=
  ((sa_state sa =? SA_KEYED) || (sa_state sa =? SA_OPERATIONAL)) &&
  negb (sa_svc sa =? SDLS_SVC_CLEAR).

Lemma sa_uses_key_bool_spec : forall sa,
  sa_uses_key_bool sa = true <-> sa_uses_key sa.
Proof.
  intro sa. unfold sa_uses_key_bool, sa_uses_key.
  rewrite andb_true_iff, orb_true_iff, negb_true_iff, !Z.eqb_eq, Z.eqb_neq.
  tauto.
Qed.

Definition key_in_use (ctx : sdls_ctx) (kid : Z) : bool :=
  existsb (fun sa => sa_uses_key_bool sa && (sa_ekid sa =? kid)) (ctx_sas ctx).

Lemma key_in_use_spec : forall ctx kid,
  key_in_use ctx kid = true <->
  exists sa, In sa (ctx_sas ctx) /\ sa_uses_key sa /\ sa_ekid sa = kid.
Proof.
  intros ctx kid. unfold key_in_use.
  rewrite existsb_exists. split.
  - intros [sa [Hin Hb]].
    rewrite andb_true_iff, sa_uses_key_bool_spec, Z.eqb_eq in Hb.
    exists sa; intuition.
  - intros [sa [Hin [Hu Heq]]].
    exists sa; split; [exact Hin |].
    rewrite andb_true_iff, sa_uses_key_bool_spec, Z.eqb_eq. split; assumption.
Qed.

Definition is_reserved_keyv_iv_prefix (iv : list Z) : bool :=
  list_z_eqb iv SDLS_KEYV_IV_PREFIX.

Definition has_duplicate_iv_prefix (sas : list sdls_sa) (spi ekid : Z) (iv : list Z) : bool :=
  existsb (fun sa =>
    negb (sa_spi sa =? spi) &&
    sa_uses_key_bool sa &&
    (sa_ekid sa =? ekid) &&
    list_z_eqb (sa_iv_prefix sa) iv) sas.

Definition valid_sa_entry (idx : nat) (sa : sdls_sa) : Prop :=
  sa_spi sa = Z.of_nat idx /\
  0 <= sa_state sa <= SA_EXPIRED /\
  0 <= sa_svc sa <= SDLS_SVC_AEAD /\
  0 <= sa_lpid sa < 256 /\
  0 <= sa_ekid sa < SDLS_MAX_KEYS /\
  valid_gvcid (sa_gvcid sa) /\
  length (sa_iv_prefix sa) = 8%nat /\
  Forall valid_byte_z (sa_iv_prefix sa) /\
  valid_u32_z (sa_arsn sa) /\
  0 <= sa_arsnw sa <= SDLS_ARSNW_MAX.

Definition valid_key_entry (idx : nat) (ke : sdls_key_entry) : Prop :=
  ke_kid ke = Z.of_nat idx /\
  0 <= ke_state ke <= KEY_EMPTY /\
  ke_type ke = (if (idx <? 4)%nat then KEY_TYPE_MASTER else KEY_TYPE_SESSION) /\
  length (ke_bytes ke) = 32%nat /\
  Forall valid_byte_z (ke_bytes ke).

Definition unique_active_gvcid (sas : list sdls_sa) : Prop :=
  forall i j sa1 sa2,
    i <> j ->
    nth_error sas i = Some sa1 ->
    nth_error sas j = Some sa2 ->
    sa_state sa1 = SA_OPERATIONAL ->
    sa_state sa2 = SA_OPERATIONAL ->
    sa_gvcid sa1 <> sa_gvcid sa2.

Definition sa_key_bindings_valid (sas : list sdls_sa) (keys : list sdls_key_entry) : Prop :=
  forall i sa,
    nth_error sas i = Some sa ->
    sa_svc sa <> SDLS_SVC_CLEAR ->
    (sa_state sa = SA_OPERATIONAL ->
       exists ke, nth_error keys (Z.to_nat (sa_ekid sa)) = Some ke /\
                  ke_type ke = KEY_TYPE_SESSION /\
                  ke_state ke = KEY_ACTIVE) /\
    (sa_state sa = SA_KEYED ->
       exists ke, nth_error keys (Z.to_nat (sa_ekid sa)) = Some ke /\
                  ke_type ke = KEY_TYPE_SESSION /\
                  (ke_state ke = KEY_PREACTIVE \/ ke_state ke = KEY_ACTIVE)).

Definition sa_iv_prefixes_valid (sas : list sdls_sa) : Prop :=
  (forall i sa,
     nth_error sas i = Some sa ->
     sa_uses_key sa ->
     sa_iv_prefix sa <> SDLS_KEYV_IV_PREFIX) /\
  (forall i j sa1 sa2,
     i <> j ->
     nth_error sas i = Some sa1 ->
     nth_error sas j = Some sa2 ->
     sa_uses_key sa1 ->
     sa_uses_key sa2 ->
     sa_ekid sa1 = sa_ekid sa2 ->
     sa_iv_prefix sa1 <> sa_iv_prefix sa2).

Definition ctx_valid (ctx : sdls_ctx) : Prop :=
  length (ctx_sas ctx) = 16%nat /\
  length (ctx_keys ctx) = 32%nat /\
  (forall i sa, nth_error (ctx_sas ctx) i = Some sa -> valid_sa_entry i sa) /\
  (forall i ke, nth_error (ctx_keys ctx) i = Some ke -> valid_key_entry i ke) /\
  unique_active_gvcid (ctx_sas ctx) /\
  sa_key_bindings_valid (ctx_sas ctx) (ctx_keys ctx) /\
  sa_iv_prefixes_valid (ctx_sas ctx) /\
  (length (ctx_log ctx) <= 16)%nat /\
  0 <= ctx_total_events ctx < 65536 /\
  0 <= ctx_alarm_flag ctx <= 1 /\
  (ctx_self_test_ok ctx = SDLS_ST_OK \/ ctx_self_test_ok ctx = SDLS_ST_NOK) /\
  valid_u32_z (ctx_verify_ctr ctx).

Lemma nth_error_seq_local : forall len start i : nat,
  (i < len)%nat -> nth_error (seq start len) i = Some (start + i)%nat.
Proof.
  induction len as [| l IH]; intros start [| k] Hi; simpl in *; try lia; [f_equal; lia |].
  rewrite IH by lia. f_equal; lia.
Qed.

Lemma nth_error_map_seq : forall (A : Type) (f : nat -> A) (n i : nat),
  (i < n)%nat -> nth_error (map f (seq 0 n)) i = Some (f i).
Proof.
  intros A f n i Hi.
  rewrite nth_error_map, nth_error_seq_local by exact Hi.
  simpl. reflexivity.
Qed.

Theorem init_ctx_valid : ctx_valid init_ctx.
Proof.
  unfold ctx_valid, init_ctx.
  cbv beta iota delta [ctx_sas ctx_keys ctx_log ctx_total_events ctx_alarm_flag ctx_self_test_ok ctx_verify_ctr].
  split; [rewrite length_map, length_seq; reflexivity |].
  split; [rewrite length_map, length_seq; reflexivity |].
  split.
  - intros i sa Hnth.
    assert (Hi : (i < 16)%nat).
    { apply nth_error_in_bounds in Hnth. rewrite length_map, length_seq in Hnth. exact Hnth. }
    rewrite nth_error_map_seq in Hnth by exact Hi.
    inversion Hnth; subst; clear Hnth.
    unfold valid_sa_entry, init_sa, valid_gvcid, valid_u32_z; simpl.
    unfold SA_NONE, SA_EXPIRED, SDLS_SVC_CLEAR, SDLS_SVC_AEAD, SDLS_MAX_KEYS,
           SDLS_DIR_TC, SDLS_ARSNW_MAX, u32_mod.
    split; [reflexivity | split; [lia | split; [lia | split; [lia | split; [lia |]]]]].
    split; [split; [left; split; lia | split; lia] |].
    split; [reflexivity | split; [repeat constructor; unfold valid_byte_z; lia | split; lia]].
  - split.
    + intros i ke Hnth.
      assert (Hi : (i < 32)%nat).
      { apply nth_error_in_bounds in Hnth. rewrite length_map, length_seq in Hnth. exact Hnth. }
      rewrite nth_error_map_seq in Hnth by exact Hi.
      inversion Hnth; subst; clear Hnth.
      unfold valid_key_entry, init_key; simpl.
      unfold KEY_EMPTY.
      split; [reflexivity | split; [lia | split; [reflexivity | split; [reflexivity |]]]].
      repeat constructor; unfold valid_byte_z; lia.
    + split.
      * unfold unique_active_gvcid. intros i j sa1 sa2 Hneq H1 H2 Hs1 _.
        assert (Hi : (i < 16)%nat).
        { apply nth_error_in_bounds in H1. rewrite length_map, length_seq in H1. exact H1. }
        rewrite nth_error_map_seq in H1 by exact Hi.
        inversion H1; subst. unfold init_sa, SA_NONE, SA_OPERATIONAL in *; simpl in Hs1; lia.
      * split.
        -- unfold sa_key_bindings_valid. intros i sa Hnth Hnc.
           assert (Hi : (i < 16)%nat).
           { apply nth_error_in_bounds in Hnth. rewrite length_map, length_seq in Hnth. exact Hnth. }
           rewrite nth_error_map_seq in Hnth by exact Hi.
           inversion Hnth; subst. exfalso. apply Hnc. reflexivity.
        -- split.
           ++ unfold sa_iv_prefixes_valid. split.
              ** intros i sa Hnth [_ Hnc].
                 assert (Hi : (i < 16)%nat).
                 { apply nth_error_in_bounds in Hnth. rewrite length_map, length_seq in Hnth. exact Hnth. }
                 rewrite nth_error_map_seq in Hnth by exact Hi.
                 inversion Hnth; subst. exfalso. apply Hnc. reflexivity.
              ** intros i j sa1 sa2 _ H1 _ [_ Hnc] _ _.
                 assert (Hi : (i < 16)%nat).
                 { apply nth_error_in_bounds in H1. rewrite length_map, length_seq in H1. exact H1. }
                 rewrite nth_error_map_seq in H1 by exact Hi.
                 inversion H1; subst. exfalso. apply Hnc. reflexivity.
           ++ split; [simpl; lia | split; [lia | split; [lia | split; [left; reflexivity | unfold valid_u32_z, u32_mod; lia]]]].
Qed.

Lemma ctx_log_event_preserves_valid : forall ctx eid id err alarm,
  ctx_valid ctx -> ctx_valid (ctx_log_event ctx eid id err alarm).
Proof.
  intros ctx eid id err alarm
    [Hls [Hlk [Hsa [Hke [Huniq [Hkb [Hiv [Hll [Htot [Hal [Hst Hvc]]]]]]]]]]].
  unfold ctx_valid, ctx_log_event.
  cbn [ctx_sas ctx_keys ctx_log ctx_total_events ctx_alarm_flag ctx_self_test_ok ctx_verify_ctr].
  split; [exact Hls | split; [exact Hlk | split; [exact Hsa | split; [exact Hke |
  split; [exact Huniq | split; [exact Hkb | split; [exact Hiv |]]]]]]].
  split.
  - destruct (length (ctx_log ctx) <? 16)%nat eqn:Hlt.
    + apply Nat.ltb_lt in Hlt. rewrite length_app; simpl; lia.
    + exact Hll.
  - split.
    + change 0xFFFF with (Z.ones 16). rewrite Z.land_ones by lia.
      pose proof (Z.mod_pos_bound (ctx_total_events ctx + 1) (2 ^ 16) ltac:(lia)).
      change (2 ^ 16) with 65536 in *. lia.
    + split; [destruct alarm; lia | split; [exact Hst | exact Hvc]].
Qed.

Lemma set_verify_ctr_preserves_valid : forall ctx ctr,
  ctx_valid ctx -> valid_u32_z ctr -> ctx_valid (set_verify_ctr ctx ctr).
Proof.
  intros ctx ctr [Hls [Hlk [Hsa [Hke [Huniq [Hkb [Hiv [Hll [Htot [Hal [Hst _]]]]]]]]]]] Hctr.
  unfold ctx_valid, set_verify_ctr.
  cbn [ctx_sas ctx_keys ctx_log ctx_total_events ctx_alarm_flag ctx_self_test_ok ctx_verify_ctr].
  split; [exact Hls | split; [exact Hlk | split; [exact Hsa | split; [exact Hke |
  split; [exact Huniq | split; [exact Hkb | split; [exact Hiv | split; [exact Hll |
  split; [exact Htot | split; [exact Hal | split; [exact Hst | exact Hctr]]]]]]]]]]].
Qed.

(** * Wrap-Safe 32-bit Anti-Replay Window (CCSDS 355.0-B-2, RX Side) *)

Definition arsn_delta (rx last : Z) : Z :=
  (rx - last) mod u32_mod.

Definition arsn_in_window (rx last arsnw : Z) : bool :=
  if arsnw =? 0 then true
  else
    let d := arsn_delta rx last in
    (1 <=? d) && (d <=? arsnw).

Lemma arsn_delta_range : forall rx last : Z,
  0 <= arsn_delta rx last < u32_mod.
Proof.
  intros rx last. unfold arsn_delta. apply Z.mod_pos_bound. unfold u32_mod; lia.
Qed.

(** Headline Theorem: Exact replay (rx = last) is always rejected when arsnw > 0. *)
Theorem arsn_replay_rejected : forall last arsnw : Z,
  0 < arsnw -> arsn_in_window last last arsnw = false.
Proof.
  intros last arsnw Hw. unfold arsn_in_window, arsn_delta.
  destruct (Z.eqb_spec arsnw 0); [lia |].
  replace (last - last) with 0 by lia.
  rewrite Z.mod_0_l by (unfold u32_mod; lia).
  reflexivity.
Qed.

(** Headline Theorem: Any forward step in [1 .. arsnw] (mod 2^32) is accepted. *)
Theorem arsn_forward_accepted : forall last step arsnw : Z,
  0 < arsnw <= SDLS_ARSNW_MAX ->
  1 <= step <= arsnw ->
  arsn_in_window ((last + step) mod u32_mod) last arsnw = true.
Proof.
  intros last step arsnw Hw Hstep. unfold arsn_in_window, arsn_delta, SDLS_ARSNW_MAX, u32_mod in *.
  destruct (Z.eqb_spec arsnw 0); [lia |].
  assert (Hmod : ((last + step) mod 4294967296 - last) mod 4294967296 = step).
  { rewrite Zminus_mod_idemp_l.
    replace (last + step - last) with step by lia.
    apply Z.mod_small. lia. }
  rewrite Hmod.
  rewrite andb_true_iff, !Z.leb_le. lia.
Qed.

(** Headline Theorem: Any stale/replayed ARSN behind `last` by [1 .. 2^32 - 1 - arsnw] is rejected. *)
Theorem arsn_stale_rejected : forall last back arsnw : Z,
  0 < arsnw <= SDLS_ARSNW_MAX ->
  1 <= back <= u32_mod - 1 - arsnw ->
  arsn_in_window ((last - back) mod u32_mod) last arsnw = false.
Proof.
  intros last back arsnw Hw Hback. unfold arsn_in_window, arsn_delta, SDLS_ARSNW_MAX, u32_mod in *.
  destruct (Z.eqb_spec arsnw 0); [lia |].
  assert (Hmod : ((last - back) mod 4294967296 - last) mod 4294967296 = 4294967296 - back).
  { rewrite Zminus_mod_idemp_l.
    replace (last - back - last) with (- back) by lia.
    replace (- back) with ((4294967296 - back) + (-1) * 4294967296) by lia.
    rewrite Z.mod_add by lia.
    apply Z.mod_small. lia. }
  rewrite Hmod.
  destruct (Z.leb_spec 1 (4294967296 - back)); [| reflexivity].
  destruct (Z.leb_spec (4294967296 - back) arsnw); [lia | reflexivity].
Qed.

(** Headline Theorem: 32-bit ARSN RX wraparound 0xFFFFFFFE -> 0xFFFFFFFF -> 0x00000000
 *  accepts forward steps and rejects exact replay (0x00000000) and stale (0xFFFFFFFF). *)
Theorem arsn_wraparound_sequence : forall arsnw : Z,
  1 <= arsnw <= SDLS_ARSNW_MAX ->
  arsn_in_window 0xFFFFFFFE 0xFFFFFFFD arsnw = true /\
  arsn_in_window 0xFFFFFFFF 0xFFFFFFFE arsnw = true /\
  arsn_in_window 0x00000000 0xFFFFFFFF arsnw = true /\
  arsn_in_window 0x00000000 0x00000000 arsnw = false /\
  arsn_in_window 0xFFFFFFFF 0x00000000 arsnw = false.
Proof.
  intros arsnw Hw. unfold arsn_in_window, arsn_delta, SDLS_ARSNW_MAX, u32_mod in *.
  destruct (Z.eqb_spec arsnw 0); [lia |].
  split; [| split; [| split; [| split]]].
  - replace ((0xFFFFFFFE - 0xFFFFFFFD) mod 4294967296) with 1 by reflexivity.
    rewrite andb_true_iff, !Z.leb_le; lia.
  - replace ((0xFFFFFFFF - 0xFFFFFFFE) mod 4294967296) with 1 by reflexivity.
    rewrite andb_true_iff, !Z.leb_le; lia.
  - replace ((0x00000000 - 0xFFFFFFFF) mod 4294967296) with 1 by reflexivity.
    rewrite andb_true_iff, !Z.leb_le; lia.
  - replace ((0x00000000 - 0x00000000) mod 4294967296) with 0 by reflexivity.
    reflexivity.
  - replace ((0xFFFFFFFF - 0x00000000) mod 4294967296) with 4294967295 by reflexivity.
    destruct (Z.leb_spec 1 4294967295); [| reflexivity].
    destruct (Z.leb_spec 4294967295 arsnw); [lia | reflexivity].
Qed.

(** * SA Lifecycle Transitions *)

Definition has_duplicate_active_gvcid (sas : list sdls_sa) (spi : Z) (g : sdls_gvcid) : bool :=
  existsb (fun sa =>
    negb (sa_spi sa =? spi) &&
    (sa_state sa =? SA_OPERATIONAL) &&
    gvcid_eqb (sa_gvcid sa) g) sas.

Definition valid_gvcid_bool (g : sdls_gvcid) : bool :=
  (((gvcid_dir g =? SDLS_DIR_TC) && (0 <=? gvcid_vcid g) && (gvcid_vcid g <? 64)) ||
   ((gvcid_dir g =? SDLS_DIR_TM) && (0 <=? gvcid_vcid g) && (gvcid_vcid g <? 8))) &&
  (gvcid_tfvn g =? 0) &&
  (0 <=? gvcid_scid g) && (gvcid_scid g <? 1024).

Lemma valid_gvcid_bool_spec : forall g,
  valid_gvcid_bool g = true <-> valid_gvcid g.
Proof.
  intro g. unfold valid_gvcid_bool, valid_gvcid.
  rewrite !andb_true_iff, orb_true_iff, !andb_true_iff, !Z.eqb_eq, !Z.leb_le, !Z.ltb_lt.
  intuition lia.
Qed.

Definition sa_create (ctx : sdls_ctx) (spi control_spi svc lpid : Z)
  (g : sdls_gvcid) (arsnw : Z) : Z * sdls_ctx :=
  match get_sa ctx spi with
  | None => (SDLS_ERR_SA_NOT_FOUND, ctx_log_event ctx SDLS_EID_SPI_INVALID spi SDLS_ERR_SA_NOT_FOUND false)
  | Some sa =>
      if spi =? control_spi then (SDLS_ERR_CONTROL_SA_LOCKED, ctx)
      else if negb (sa_state sa =? SA_NONE) then (SDLS_ERR_SA_STATE, ctx)
      else if (svc <? 0) || (SDLS_SVC_AEAD <? svc) || negb (valid_gvcid_bool g) ||
              (arsnw <? 0) || (SDLS_ARSNW_MAX <? arsnw) then (SDLS_ERR_INVALID_ARG, ctx)
      else
        let sa' := mkSa spi SA_UNKEYED svc (Z.land lpid 255) 0 g (repeat 0 8) 0 arsnw in
        (SDLS_OK, set_sa ctx spi sa')
  end.

Definition sa_rekey (ctx : sdls_ctx) (spi control_spi lpid ekid : Z)
  (iv_prefix : list Z) (init_arsn : Z) : Z * sdls_ctx :=
  match get_sa ctx spi with
  | None => (SDLS_ERR_SA_NOT_FOUND, ctx_log_event ctx SDLS_EID_SPI_INVALID spi SDLS_ERR_SA_NOT_FOUND false)
  | Some sa =>
      if spi =? control_spi then (SDLS_ERR_CONTROL_SA_LOCKED, ctx)
      else if negb (sa_state sa =? SA_UNKEYED) then (SDLS_ERR_SA_STATE, ctx)
      else if negb (Nat.eqb (length iv_prefix) 8) then (SDLS_ERR_BAD_EP_PDU, ctx)
      else if sa_svc sa =? SDLS_SVC_CLEAR then
        let sa' := mkSa (sa_spi sa) SA_KEYED (sa_svc sa) (Z.land lpid 255)
                        0 (sa_gvcid sa) (repeat 0 8)
                        (u32_wrap init_arsn) (sa_arsnw sa) in
        (SDLS_OK, set_sa ctx spi sa')
      else
        match get_key ctx ekid with
        | None => (SDLS_ERR_KEY_NOT_FOUND, ctx)
        | Some ke =>
            if negb (ke_type ke =? KEY_TYPE_SESSION) then (SDLS_ERR_KEY_TYPE, ctx)
            else if negb ((ke_state ke =? KEY_PREACTIVE) || (ke_state ke =? KEY_ACTIVE))
                 then (SDLS_ERR_KEY_STATE, ctx)
            else
              let iv_norm := map (fun b => Z.land b 255) iv_prefix in
              if is_reserved_keyv_iv_prefix iv_norm then (SDLS_ERR_DUPLICATE_IV, ctx)
              else if has_duplicate_iv_prefix (ctx_sas ctx) spi ekid iv_norm
                   then (SDLS_ERR_DUPLICATE_IV, ctx)
              else
                let sa' := mkSa (sa_spi sa) SA_KEYED (sa_svc sa) (Z.land lpid 255)
                                ekid (sa_gvcid sa) iv_norm
                                (u32_wrap init_arsn) (sa_arsnw sa) in
                (SDLS_OK, set_sa ctx spi sa')
        end
  end.

Definition sa_start (ctx : sdls_ctx) (spi control_spi lpid : Z) (g : sdls_gvcid) : Z * sdls_ctx :=
  match get_sa ctx spi with
  | None => (SDLS_ERR_SA_NOT_FOUND, ctx_log_event ctx SDLS_EID_SPI_INVALID spi SDLS_ERR_SA_NOT_FOUND false)
  | Some sa =>
      if spi =? control_spi then (SDLS_ERR_CONTROL_SA_LOCKED, ctx)
      else if negb (sa_state sa =? SA_KEYED) then
        (SDLS_ERR_SA_STATE, ctx_log_event ctx SDLS_EID_SA_STATE_ERR spi SDLS_ERR_SA_STATE false)
      else if negb (valid_gvcid_bool g) then
        (SDLS_ERR_INVALID_ARG, ctx)
      else if negb (gvcid_dir g =? gvcid_dir (sa_gvcid sa)) then
        (SDLS_ERR_SA_GVCID_MISMATCH, ctx)
      else
        let key_rc :=
          if sa_svc sa =? SDLS_SVC_CLEAR then SDLS_OK
          else match get_key ctx (sa_ekid sa) with
               | None => SDLS_ERR_KEY_NOT_FOUND
               | Some ke =>
                   if negb (ke_type ke =? KEY_TYPE_SESSION) then SDLS_ERR_KEY_TYPE
                   else if negb (ke_state ke =? KEY_ACTIVE) then SDLS_ERR_KEY_STATE
                   else SDLS_OK
               end in
        if negb (key_rc =? SDLS_OK) then (key_rc, ctx)
        else if has_duplicate_active_gvcid (ctx_sas ctx) spi g then
          (SDLS_ERR_DUPLICATE_GVCID,
           ctx_log_event ctx SDLS_EID_SA_STATE_ERR spi SDLS_ERR_DUPLICATE_GVCID false)
        else
          let sa' := mkSa (sa_spi sa) SA_OPERATIONAL (sa_svc sa) (Z.land lpid 255)
                          (sa_ekid sa) g (sa_iv_prefix sa) (sa_arsn sa) (sa_arsnw sa) in
          (SDLS_OK, set_sa ctx spi sa')
  end.

Definition sa_stop (ctx : sdls_ctx) (spi control_spi lpid : Z) : Z * sdls_ctx :=
  match get_sa ctx spi with
  | None => (SDLS_ERR_SA_NOT_FOUND, ctx_log_event ctx SDLS_EID_SPI_INVALID spi SDLS_ERR_SA_NOT_FOUND false)
  | Some sa =>
      if spi =? control_spi then (SDLS_ERR_CONTROL_SA_LOCKED, ctx)
      else if negb (sa_state sa =? SA_OPERATIONAL) then (SDLS_ERR_SA_STATE, ctx)
      else
        let sa' := mkSa (sa_spi sa) SA_KEYED (sa_svc sa) (Z.land lpid 255)
                        (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa) (sa_arsn sa) (sa_arsnw sa) in
        (SDLS_OK, set_sa ctx spi sa')
  end.

Definition sa_expire (ctx : sdls_ctx) (spi control_spi lpid : Z) : Z * sdls_ctx :=
  match get_sa ctx spi with
  | None => (SDLS_ERR_SA_NOT_FOUND, ctx_log_event ctx SDLS_EID_SPI_INVALID spi SDLS_ERR_SA_NOT_FOUND false)
  | Some sa =>
      if spi =? control_spi then (SDLS_ERR_CONTROL_SA_LOCKED, ctx)
      else if negb (sa_state sa =? SA_KEYED) then (SDLS_ERR_SA_STATE, ctx)
      else
        let sa' := mkSa (sa_spi sa) SA_EXPIRED (sa_svc sa) (Z.land lpid 255)
                        0 (sa_gvcid sa) (repeat 0 8) (sa_arsn sa) (sa_arsnw sa) in
        (SDLS_OK, set_sa ctx spi sa')
  end.

Definition sa_delete (ctx : sdls_ctx) (spi control_spi lpid : Z) : Z * sdls_ctx :=
  match get_sa ctx spi with
  | None => (SDLS_ERR_SA_NOT_FOUND, ctx_log_event ctx SDLS_EID_SPI_INVALID spi SDLS_ERR_SA_NOT_FOUND false)
  | Some sa =>
      if spi =? control_spi then (SDLS_ERR_CONTROL_SA_LOCKED, ctx)
      else if negb ((sa_state sa =? SA_UNKEYED) || (sa_state sa =? SA_EXPIRED))
           then (SDLS_ERR_SA_STATE, ctx)
      else
        let sa' := mkSa (sa_spi sa) SA_NONE SDLS_SVC_CLEAR (Z.land lpid 255)
                        0 (mkGvcid SDLS_DIR_TC 0 0 0) (repeat 0 8) 0 0 in
        (SDLS_OK, set_sa ctx spi sa')
  end.

Definition sa_set_arsn (ctx : sdls_ctx) (spi control_spi lpid new_arsn : Z) : Z * sdls_ctx :=
  match get_sa ctx spi with
  | None => (SDLS_ERR_SA_NOT_FOUND, ctx_log_event ctx SDLS_EID_SPI_INVALID spi SDLS_ERR_SA_NOT_FOUND false)
  | Some sa =>
      if spi =? control_spi then (SDLS_ERR_CONTROL_SA_LOCKED, ctx)
      else if negb (sa_state sa =? SA_KEYED) then (SDLS_ERR_SA_STATE, ctx)
      else
        let na := u32_wrap new_arsn in
        if na <=? sa_arsn sa then (SDLS_ERR_INVALID_ARG, ctx)
        else
          let sa' := mkSa (sa_spi sa) (sa_state sa) (sa_svc sa) (Z.land lpid 255)
                          (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                          na (sa_arsnw sa) in
          (SDLS_OK, set_sa ctx spi sa')
  end.

Definition sa_set_arsnw (ctx : sdls_ctx) (spi control_spi lpid new_w : Z) : Z * sdls_ctx :=
  match get_sa ctx spi with
  | None => (SDLS_ERR_SA_NOT_FOUND, ctx_log_event ctx SDLS_EID_SPI_INVALID spi SDLS_ERR_SA_NOT_FOUND false)
  | Some sa =>
      if spi =? control_spi then (SDLS_ERR_CONTROL_SA_LOCKED, ctx)
      else if sa_state sa =? SA_NONE then (SDLS_ERR_SA_STATE, ctx)
      else if (new_w <? 0) || (SDLS_ARSNW_MAX <? new_w) then (SDLS_ERR_INVALID_ARG, ctx)
      else
        let sa' := mkSa (sa_spi sa) (sa_state sa) (sa_svc sa) (Z.land lpid 255)
                        (sa_ekid sa) (sa_gvcid sa) (sa_iv_prefix sa)
                        (sa_arsn sa) new_w in
        (SDLS_OK, set_sa ctx spi sa')
  end.

(** * Helper Lemmas for Invariant Preservation *)

Lemma get_sa_some_bounds : forall ctx spi sa,
  get_sa ctx spi = Some sa ->
  0 <= spi < SDLS_MAX_SAS /\ nth_error (ctx_sas ctx) (Z.to_nat spi) = Some sa.
Proof.
  intros ctx spi sa H. unfold get_sa in H.
  destruct ((0 <=? spi) && (spi <? SDLS_MAX_SAS)) eqn:Hb; [| discriminate].
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Hb. split; assumption.
Qed.

Lemma get_key_some_bounds : forall ctx kid ke,
  get_key ctx kid = Some ke ->
  0 <= kid < SDLS_MAX_KEYS /\ nth_error (ctx_keys ctx) (Z.to_nat kid) = Some ke.
Proof.
  intros ctx kid ke H. unfold get_key in H.
  destruct ((0 <=? kid) && (kid <? SDLS_MAX_KEYS)) eqn:Hb; [| discriminate].
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Hb. split; assumption.
Qed.

Lemma set_sa_preserves_ctx_valid : forall ctx spi sa',
  ctx_valid ctx ->
  0 <= spi < SDLS_MAX_SAS ->
  valid_sa_entry (Z.to_nat spi) sa' ->
  unique_active_gvcid (list_set (Z.to_nat spi) sa' (ctx_sas ctx)) ->
  sa_key_bindings_valid (list_set (Z.to_nat spi) sa' (ctx_sas ctx)) (ctx_keys ctx) ->
  sa_iv_prefixes_valid (list_set (Z.to_nat spi) sa' (ctx_sas ctx)) ->
  ctx_valid (set_sa ctx spi sa').
Proof.
  intros ctx spi sa'
    [Hls [Hlk [Hsa [Hke [Huniq [Hkb [Hiv [Hll [Htot [Hal [Hst Hvc]]]]]]]]]]]
    Hspi Hvalid' Huniq' Hkb' Hiv'.
  unfold ctx_valid, set_sa.
  cbn [ctx_sas ctx_keys ctx_log ctx_total_events ctx_alarm_flag ctx_self_test_ok ctx_verify_ctr].
  split; [rewrite list_set_length; exact Hls |].
  split; [exact Hlk |].
  split.
  - intros i sa Hnth.
    destruct (Nat.eq_dec i (Z.to_nat spi)) as [-> | Hneq].
    + rewrite nth_error_list_set_eq in Hnth by (rewrite Hls; unfold SDLS_MAX_SAS in *; lia).
      inversion Hnth; subst. exact Hvalid'.
    + rewrite nth_error_list_set_neq in Hnth by lia.
      apply Hsa; exact Hnth.
  - split; [exact Hke | split; [exact Huniq' | split; [exact Hkb' | split; [exact Hiv' |
    split; [exact Hll | split; [exact Htot | split; [exact Hal | split; [exact Hst | exact Hvc]]]]]]]].
Qed.

Lemma unique_active_gvcid_set_non_op : forall sas idx sa',
  unique_active_gvcid sas ->
  sa_state sa' <> SA_OPERATIONAL ->
  unique_active_gvcid (list_set idx sa' sas).
Proof.
  intros sas idx sa' Huniq Hnotop i j s1 s2 Hneq H1 H2 Hop1 Hop2.
  destruct (Nat.eq_dec i idx) as [-> | Hi].
  - assert (Hlen : (idx < length sas)%nat).
    { apply nth_error_in_bounds in H1. rewrite list_set_length in H1. exact H1. }
    rewrite nth_error_list_set_eq in H1 by exact Hlen. inversion H1; subst. contradiction.
  - destruct (Nat.eq_dec j idx) as [-> | Hj].
    + assert (Hlen : (idx < length sas)%nat).
      { apply nth_error_in_bounds in H2. rewrite list_set_length in H2. exact H2. }
      rewrite nth_error_list_set_eq in H2 by exact Hlen. inversion H2; subst. contradiction.
    + rewrite nth_error_list_set_neq in H1 by lia.
      rewrite nth_error_list_set_neq in H2 by lia.
      apply (Huniq i j s1 s2 Hneq H1 H2 Hop1 Hop2).
Qed.

Lemma unique_active_gvcid_set_same_gvcid : forall sas idx sa0 sa',
  unique_active_gvcid sas ->
  nth_error sas idx = Some sa0 ->
  sa_state sa0 = sa_state sa' ->
  sa_gvcid sa0 = sa_gvcid sa' ->
  unique_active_gvcid (list_set idx sa' sas).
Proof.
  intros sas idx sa0 sa' Huniq H0 Hst Hg i j s1 s2 Hneq H1 H2 Hop1 Hop2.
  assert (Hlen : (idx < length sas)%nat) by (apply nth_error_in_bounds in H0; exact H0).
  destruct (Nat.eq_dec i idx) as [-> | Hi].
  - rewrite nth_error_list_set_eq in H1 by exact Hlen. inversion H1; subst.
    rewrite nth_error_list_set_neq in H2 by lia.
    rewrite <- Hg. apply (Huniq idx j sa0 s2 Hneq H0 H2 ltac:(lia) Hop2).
  - destruct (Nat.eq_dec j idx) as [-> | Hj].
    + rewrite nth_error_list_set_eq in H2 by exact Hlen. inversion H2; subst.
      rewrite nth_error_list_set_neq in H1 by lia.
      rewrite <- Hg. apply (Huniq i idx s1 sa0 Hneq H1 H0 Hop1 ltac:(lia)).
    + rewrite nth_error_list_set_neq in H1 by lia.
      rewrite nth_error_list_set_neq in H2 by lia.
      apply (Huniq i j s1 s2 Hneq H1 H2 Hop1 Hop2).
Qed.

Lemma sa_key_bindings_valid_set_unused : forall sas keys idx sa',
  sa_key_bindings_valid sas keys ->
  ~ sa_uses_key sa' ->
  sa_key_bindings_valid (list_set idx sa' sas) keys.
Proof.
  intros sas keys idx sa' Hkb Hnu i sa Hnth Hnc.
  destruct (Nat.eq_dec i idx) as [-> | Hneq].
  - assert (Hlen : (idx < length sas)%nat).
    { apply nth_error_in_bounds in Hnth. rewrite list_set_length in Hnth. exact Hnth. }
    rewrite nth_error_list_set_eq in Hnth by exact Hlen. inversion Hnth; subst.
    split; intro Hst; exfalso; apply Hnu; unfold sa_uses_key; split; [right; exact Hst | exact Hnc | left; exact Hst | exact Hnc].
  - rewrite nth_error_list_set_neq in Hnth by lia.
    apply (Hkb i sa Hnth Hnc).
Qed.

Lemma sa_iv_prefixes_valid_set_unused : forall sas idx sa',
  sa_iv_prefixes_valid sas ->
  ~ sa_uses_key sa' ->
  sa_iv_prefixes_valid (list_set idx sa' sas).
Proof.
  intros sas idx sa' [Hnr Huni] Hnu. split.
  - intros i sa Hnth Hu.
    destruct (Nat.eq_dec i idx) as [-> | Hneq].
    + assert (Hlen : (idx < length sas)%nat).
      { apply nth_error_in_bounds in Hnth. rewrite list_set_length in Hnth. exact Hnth. }
      rewrite nth_error_list_set_eq in Hnth by exact Hlen. inversion Hnth; subst. contradiction.
    + rewrite nth_error_list_set_neq in Hnth by lia.
      apply (Hnr i sa Hnth Hu).
  - intros i j s1 s2 Hneq H1 H2 Hu1 Hu2 Hek.
    destruct (Nat.eq_dec i idx) as [-> | Hi].
    + assert (Hlen : (idx < length sas)%nat).
      { apply nth_error_in_bounds in H1. rewrite list_set_length in H1. exact H1. }
      rewrite nth_error_list_set_eq in H1 by exact Hlen. inversion H1; subst. contradiction.
    + destruct (Nat.eq_dec j idx) as [-> | Hj].
      * assert (Hlen : (idx < length sas)%nat).
        { apply nth_error_in_bounds in H2. rewrite list_set_length in H2. exact H2. }
        rewrite nth_error_list_set_eq in H2 by exact Hlen. inversion H2; subst. contradiction.
      * rewrite nth_error_list_set_neq in H1 by lia.
        rewrite nth_error_list_set_neq in H2 by lia.
        apply (Huni i j s1 s2 Hneq H1 H2 Hu1 Hu2 Hek).
Qed.

Lemma sa_iv_prefixes_valid_set_same_key_iv : forall sas idx sa0 sa',
  sa_iv_prefixes_valid sas ->
  nth_error sas idx = Some sa0 ->
  (sa_uses_key sa' -> sa_uses_key sa0) ->
  sa_ekid sa' = sa_ekid sa0 ->
  sa_iv_prefix sa' = sa_iv_prefix sa0 ->
  sa_iv_prefixes_valid (list_set idx sa' sas).
Proof.
  intros sas idx sa0 sa' [Hnr Huni] H0 Himp Hek Hiv.
  assert (Hlen : (idx < length sas)%nat) by (apply nth_error_in_bounds in H0; exact H0).
  split.
  - intros i sa Hnth Hu.
    destruct (Nat.eq_dec i idx) as [-> | Hneq].
    + rewrite nth_error_list_set_eq in Hnth by exact Hlen. inversion Hnth; subst.
      rewrite Hiv. apply (Hnr idx sa0 H0 (Himp Hu)).
    + rewrite nth_error_list_set_neq in Hnth by lia.
      apply (Hnr i sa Hnth Hu).
  - intros i j s1 s2 Hneq H1 H2 Hu1 Hu2 Hek12.
    destruct (Nat.eq_dec i idx) as [-> | Hi].
    + rewrite nth_error_list_set_eq in H1 by exact Hlen. inversion H1; subst.
      rewrite nth_error_list_set_neq in H2 by lia.
      rewrite Hiv. apply (Huni idx j sa0 s2 Hneq H0 H2 (Himp Hu1) Hu2).
      rewrite <- Hek; exact Hek12.
    + destruct (Nat.eq_dec j idx) as [-> | Hj].
      * rewrite nth_error_list_set_eq in H2 by exact Hlen. inversion H2; subst.
        rewrite nth_error_list_set_neq in H1 by lia.
        rewrite Hiv. apply (Huni i idx s1 sa0 Hneq H1 H0 Hu1 (Himp Hu2)).
        rewrite <- Hek; exact Hek12.
      * rewrite nth_error_list_set_neq in H1 by lia.
        rewrite nth_error_list_set_neq in H2 by lia.
        apply (Huni i j s1 s2 Hneq H1 H2 Hu1 Hu2 Hek12).
Qed.

Lemma sa_key_bindings_valid_set_same : forall sas keys idx sa0 sa',
  sa_key_bindings_valid sas keys ->
  nth_error sas idx = Some sa0 ->
  sa_state sa' = sa_state sa0 ->
  sa_svc sa' = sa_svc sa0 ->
  sa_ekid sa' = sa_ekid sa0 ->
  sa_key_bindings_valid (list_set idx sa' sas) keys.
Proof.
  intros sas keys idx sa0 sa' Hkb H0 Hst Hsv Hek i sa Hnth Hnc.
  assert (Hlen : (idx < length sas)%nat) by (apply nth_error_in_bounds in H0; exact H0).
  destruct (Nat.eq_dec i idx) as [-> | Hneq].
  - rewrite nth_error_list_set_eq in Hnth by exact Hlen. inversion Hnth; subst.
    rewrite Hst, Hek. apply (Hkb idx sa0 H0). rewrite <- Hsv; exact Hnc.
  - rewrite nth_error_list_set_neq in Hnth by lia.
    apply (Hkb i sa Hnth Hnc).
Qed.

(** * Headline Theorems for SA Lifecycle & Security Guards *)

(** Headline Theorem: sa_start preserves unique_active_gvcid upon success. *)
Theorem sa_start_preserves_unique_active_gvcid : forall ctx spi cspi lpid g ctx',
  ctx_valid ctx ->
  sa_start ctx spi cspi lpid g = (SDLS_OK, ctx') ->
  unique_active_gvcid (ctx_sas ctx').
Proof.
  intros ctx spi cspi lpid g ctx' Hval Hstart.
  destruct Hval as [Hls [Hlk [Hsa [Hke [Huniq [Hkb [Hiv [Hll [Htot [Hal [Hst Hvc]]]]]]]]]]].
  unfold sa_start in Hstart.
  destruct (get_sa ctx spi) as [sa |] eqn:Hget; [| inversion Hstart].
  apply get_sa_some_bounds in Hget as [Hspi Hnth].
  destruct (spi =? cspi); [inversion Hstart |].
  destruct (negb (sa_state sa =? SA_KEYED)) eqn:Hkeyed; [inversion Hstart |].
  destruct (negb (valid_gvcid_bool g)) eqn:Hgv; [inversion Hstart |].
  destruct (negb (gvcid_dir g =? gvcid_dir (sa_gvcid sa))) eqn:Hdir; [inversion Hstart |].
  cbv zeta in Hstart.
  match type of Hstart with
  | (if negb (?krc =? SDLS_OK) then _ else _) = _ =>
      destruct (negb (krc =? SDLS_OK)) eqn:Hkrc; [inversion Hstart; subst; apply negb_true_iff, Z.eqb_neq in Hkrc; contradiction |]
  end.
  destruct (has_duplicate_active_gvcid (ctx_sas ctx) spi g) eqn:Hdup; [inversion Hstart |].
  inversion Hstart; subst; clear Hstart.
  unfold set_sa; simpl.
  assert (Hnodup : forall other,
    In other (ctx_sas ctx) ->
    sa_spi other <> spi ->
    sa_state other = SA_OPERATIONAL ->
    sa_gvcid other <> g).
  { intros other Hin Hne_spi Hop Heq_g.
    unfold has_duplicate_active_gvcid in Hdup.
    assert (Htrue : existsb (fun s =>
      negb (sa_spi s =? spi) && (sa_state s =? SA_OPERATIONAL) && gvcid_eqb (sa_gvcid s) g)
      (ctx_sas ctx) = true).
    { apply existsb_exists. exists other. split; [exact Hin |].
      rewrite !andb_true_iff, negb_true_iff, Z.eqb_neq, Z.eqb_eq, gvcid_eqb_eq.
      split; [split; assumption | assumption]. }
    rewrite Htrue in Hdup. discriminate. }
  intros i j s1 s2 Hneq H1 H2 Hop1 Hop2.
  assert (Hlen : (Z.to_nat spi < length (ctx_sas ctx))%nat)
    by (rewrite Hls; unfold SDLS_MAX_SAS in *; lia).
  destruct (Nat.eq_dec i (Z.to_nat spi)) as [-> | Hi].
  - rewrite nth_error_list_set_eq in H1 by exact Hlen. inversion H1; subst. simpl.
    rewrite nth_error_list_set_neq in H2 by lia.
    pose proof (Hsa j s2 H2) as [Hj_spi _].
    intro Heq. symmetry in Heq.
    apply (Hnodup s2 (nth_error_In _ _ _ _ H2) ltac:(lia) Hop2 Heq).
  - destruct (Nat.eq_dec j (Z.to_nat spi)) as [-> | Hj].
    + rewrite nth_error_list_set_eq in H2 by exact Hlen. inversion H2; subst. simpl.
      rewrite nth_error_list_set_neq in H1 by lia.
      pose proof (Hsa i s1 H1) as [Hi_spi _].
      apply (Hnodup s1 (nth_error_In _ _ _ _ H1) ltac:(lia) Hop1).
    + rewrite nth_error_list_set_neq in H1 by lia.
      rewrite nth_error_list_set_neq in H2 by lia.
      apply (Huniq i j s1 s2 Hneq H1 H2 Hop1 Hop2).
Qed.

(** Headline Theorem: sa_start rejects duplicate active GVCID and leaves ctx_sas unchanged. *)
Theorem sa_start_rejects_duplicate_gvcid : forall ctx spi cspi other_idx other lpid g rc ctx',
  ctx_valid ctx ->
  nth_error (ctx_sas ctx) other_idx = Some other ->
  sa_spi other <> spi ->
  sa_state other = SA_OPERATIONAL ->
  sa_gvcid other = g ->
  sa_start ctx spi cspi lpid g = (rc, ctx') ->
  rc <> SDLS_OK /\ ctx_sas ctx' = ctx_sas ctx.
Proof.
  intros ctx spi cspi other_idx other lpid g rc ctx' Hval Hother Hne_spi Hop Hg Hstart.
  unfold sa_start in Hstart.
  destruct (get_sa ctx spi) as [sa |] eqn:Hget.
  - destruct (spi =? cspi); [inversion Hstart; subst; split; [unfold SDLS_ERR_CONTROL_SA_LOCKED, SDLS_OK; lia | reflexivity] |].
    destruct (negb (sa_state sa =? SA_KEYED)); [inversion Hstart; subst; split; [unfold SDLS_ERR_SA_STATE, SDLS_OK; lia | reflexivity] |].
    destruct (negb (valid_gvcid_bool g)); [inversion Hstart; subst; split; [unfold SDLS_ERR_INVALID_ARG, SDLS_OK; lia | reflexivity] |].
    destruct (negb (gvcid_dir g =? gvcid_dir (sa_gvcid sa))); [inversion Hstart; subst; split; [unfold SDLS_ERR_SA_GVCID_MISMATCH, SDLS_OK; lia | reflexivity] |].
    cbv zeta in Hstart.
    match type of Hstart with
    | (if negb (?krc =? SDLS_OK) then _ else _) = _ =>
        destruct (negb (krc =? SDLS_OK)) eqn:Hkrc;
          [apply negb_true_iff, Z.eqb_neq in Hkrc; inversion Hstart; subst; split; [exact Hkrc | reflexivity] |]
    end.
    assert (Hdup : has_duplicate_active_gvcid (ctx_sas ctx) spi g = true).
    { unfold has_duplicate_active_gvcid. apply existsb_exists.
      exists other. split; [apply (nth_error_In _ _ _ _ Hother) |].
      rewrite !andb_true_iff, negb_true_iff, Z.eqb_neq, Z.eqb_eq, gvcid_eqb_eq.
      split; [split; assumption | assumption]. }
    rewrite Hdup in Hstart. inversion Hstart; subst.
    split; [unfold SDLS_ERR_DUPLICATE_GVCID, SDLS_OK; lia | reflexivity].
  - inversion Hstart; subst. split; [unfold SDLS_ERR_SA_NOT_FOUND, SDLS_OK; lia | reflexivity].
Qed.

(** Headline Theorem: sa_start rejects SA_UNKEYED and leaves ctx_sas unchanged. *)
Theorem sa_start_rejects_unkeyed : forall ctx spi cspi sa lpid g rc ctx',
  get_sa ctx spi = Some sa ->
  sa_state sa = SA_UNKEYED ->
  sa_start ctx spi cspi lpid g = (rc, ctx') ->
  rc <> SDLS_OK /\ ctx_sas ctx' = ctx_sas ctx.
Proof.
  intros ctx spi cspi sa lpid g rc ctx' Hget Hunkeyed Hstart.
  unfold sa_start in Hstart. rewrite Hget, Hunkeyed in Hstart.
  destruct (spi =? cspi); [inversion Hstart; subst; split; [unfold SDLS_ERR_CONTROL_SA_LOCKED, SDLS_OK; lia | reflexivity] |].
  cbn [Z.eqb negb] in Hstart. inversion Hstart; subst.
  split; [unfold SDLS_ERR_SA_STATE, SDLS_OK; lia | reflexivity].
Qed.

(** Headline Theorem: Every SA lifecycle operation preserves strengthened ctx_valid. *)
Theorem sa_start_preserves_ctx_valid : forall ctx spi cspi lpid g rc ctx',
  ctx_valid ctx ->
  sa_start ctx spi cspi lpid g = (rc, ctx') ->
  ctx_valid ctx'.
Proof.
  intros ctx spi cspi lpid g rc ctx' Hval Hstart.
  destruct (Z.eq_dec rc SDLS_OK) as [-> | Hne].
  - pose proof (sa_start_preserves_unique_active_gvcid ctx spi cspi lpid g ctx' Hval Hstart) as Huniq'.
    unfold sa_start in Hstart.
    destruct (get_sa ctx spi) as [sa |] eqn:Hget; [| inversion Hstart].
    apply get_sa_some_bounds in Hget as [Hspi Hnth].
    destruct (spi =? cspi); [inversion Hstart |].
    destruct (negb (sa_state sa =? SA_KEYED)) eqn:Hkeyed; [inversion Hstart |].
    destruct (negb (valid_gvcid_bool g)) eqn:Hgv; [inversion Hstart |].
    destruct (negb (gvcid_dir g =? gvcid_dir (sa_gvcid sa))) eqn:Hdir; [inversion Hstart |].
    cbv zeta in Hstart.
    set (key_rc := if sa_svc sa =? SDLS_SVC_CLEAR then SDLS_OK
                   else match get_key ctx (sa_ekid sa) with
                        | None => SDLS_ERR_KEY_NOT_FOUND
                        | Some ke =>
                            if negb (ke_type ke =? KEY_TYPE_SESSION) then SDLS_ERR_KEY_TYPE
                            else if negb (ke_state ke =? KEY_ACTIVE) then SDLS_ERR_KEY_STATE
                            else SDLS_OK
                        end) in *.
    destruct (negb (key_rc =? SDLS_OK)) eqn:Hkrc;
      [apply negb_true_iff, Z.eqb_neq in Hkrc; inversion Hstart; subst; contradiction |].
    destruct (has_duplicate_active_gvcid (ctx_sas ctx) spi g); [inversion Hstart |].
    inversion Hstart; subst; clear Hstart.
    apply negb_false_iff, Z.eqb_eq in Hkeyed.
    apply negb_false_iff, valid_gvcid_bool_spec in Hgv.
    apply negb_false_iff, Z.eqb_eq in Hkrc.
    pose proof Hval as Hval_copy.
    destruct Hval as [Hls [Hlk [Hsa [Hke [Huniq [Hkb [Hiv [Hll [Htot [Hal [Hst Hvc]]]]]]]]]]].
    pose proof (Hsa (Z.to_nat spi) sa Hnth) as [Hsp [Hst0 [Hsv [Hlp [Hek [Hg0 [Hivl [Hivv [Harsn Harsnw]]]]]]]]].
    apply set_sa_preserves_ctx_valid; [exact Hval_copy | exact Hspi | | exact Huniq' | |].
    + unfold valid_sa_entry; simpl.
      pose proof (sdls_land_255_bound lpid) as Hlpb; unfold valid_byte_z in Hlpb.
      unfold SA_OPERATIONAL, SA_EXPIRED in *.
      split; [exact Hsp | split; [lia | split; [exact Hsv | split; [lia | split; [exact Hek | split; [exact Hgv | split; [exact Hivl | split; [exact Hivv | split; [exact Harsn | exact Harsnw]]]]]]]]].
    + intros i s Hnth' Hnc.
      destruct (Nat.eq_dec i (Z.to_nat spi)) as [-> | Hneq].
      * rewrite nth_error_list_set_eq in Hnth' by (rewrite Hls; unfold SDLS_MAX_SAS in *; lia).
        inversion Hnth'; subst; simpl in *.
        split.
        -- intros _. unfold key_rc in Hkrc.
           destruct (sa_svc sa =? SDLS_SVC_CLEAR) eqn:Hcl;
             [apply Z.eqb_eq in Hcl; contradiction |].
           destruct (get_key ctx (sa_ekid sa)) as [ke |] eqn:Hgk;
             [| unfold SDLS_ERR_KEY_NOT_FOUND, SDLS_OK in Hkrc; lia].
           destruct (negb (ke_type ke =? KEY_TYPE_SESSION)) eqn:Hkt;
             [unfold SDLS_ERR_KEY_TYPE, SDLS_OK in Hkrc; lia |].
           destruct (negb (ke_state ke =? KEY_ACTIVE)) eqn:Hks;
             [unfold SDLS_ERR_KEY_STATE, SDLS_OK in Hkrc; lia |].
           apply get_key_some_bounds in Hgk as [_ Hnth_ke].
           apply negb_false_iff, Z.eqb_eq in Hkt.
           apply negb_false_iff, Z.eqb_eq in Hks.
           exists ke; repeat split; assumption.
        -- intro Hbad. unfold SA_OPERATIONAL, SA_KEYED in Hbad; lia.
      * rewrite nth_error_list_set_neq in Hnth' by lia.
        apply (Hkb i s Hnth' Hnc).
    + apply (sa_iv_prefixes_valid_set_same_key_iv _ _ sa); [exact Hiv | exact Hnth | | reflexivity | reflexivity].
      intros [_ Hnc]; unfold sa_uses_key; split; [left; exact Hkeyed | exact Hnc].
  - unfold sa_start in Hstart.
    destruct (get_sa ctx spi) as [sa |]; [| inversion Hstart; subst; apply ctx_log_event_preserves_valid; exact Hval].
    destruct (spi =? cspi); [inversion Hstart; subst; exact Hval |].
    destruct (negb (sa_state sa =? SA_KEYED)); [inversion Hstart; subst; apply ctx_log_event_preserves_valid; exact Hval |].
    destruct (negb (valid_gvcid_bool g)); [inversion Hstart; subst; exact Hval |].
    destruct (negb (gvcid_dir g =? gvcid_dir (sa_gvcid sa))); [inversion Hstart; subst; exact Hval |].
    cbv zeta in Hstart.
    match type of Hstart with
    | (if negb (?krc =? SDLS_OK) then _ else _) = _ =>
        destruct (negb (krc =? SDLS_OK)); [inversion Hstart; subst; exact Hval |]
    end.
    destruct (has_duplicate_active_gvcid (ctx_sas ctx) spi g);
      [inversion Hstart; subst; apply ctx_log_event_preserves_valid; exact Hval |].
    inversion Hstart; subst; contradiction.
Qed.

Theorem sa_create_preserves_ctx_valid : forall ctx spi cspi svc lpid g arsnw rc ctx',
  ctx_valid ctx ->
  sa_create ctx spi cspi svc lpid g arsnw = (rc, ctx') ->
  ctx_valid ctx'.
Proof.
  intros ctx spi cspi svc lpid g arsnw rc ctx' Hval Hcr.
  unfold sa_create in Hcr.
  destruct (get_sa ctx spi) as [sa |] eqn:Hget;
    [| inversion Hcr; subst; apply ctx_log_event_preserves_valid; exact Hval].
  apply get_sa_some_bounds in Hget as [Hspi Hnth].
  destruct (spi =? cspi); [inversion Hcr; subst; exact Hval |].
  destruct (negb (sa_state sa =? SA_NONE)); [inversion Hcr; subst; exact Hval |].
  destruct ((svc <? 0) || (SDLS_SVC_AEAD <? svc) || negb (valid_gvcid_bool g) ||
            (arsnw <? 0) || (SDLS_ARSNW_MAX <? arsnw)) eqn:Hbad;
    [inversion Hcr; subst; exact Hval |].
  inversion Hcr; subst; clear Hcr.
  repeat rewrite orb_false_iff in Hbad.
  destruct Hbad as [[[[Hsv0 Hsv1] Hgv] Hw0] Hw1].
  apply Z.ltb_ge in Hsv0. apply Z.ltb_ge in Hsv1.
  apply negb_false_iff, valid_gvcid_bool_spec in Hgv.
  apply Z.ltb_ge in Hw0. apply Z.ltb_ge in Hw1.
  pose proof Hval as Hval_copy.
  destruct Hval as [Hls [Hlk [Hsa [Hke [Huniq [Hkb [Hiv _]]]]]]].
  assert (Hnu : ~ sa_uses_key (mkSa spi SA_UNKEYED svc (Z.land lpid 255) 0 g (repeat 0 8) 0 arsnw)).
  { intros [[Hs | Hs] _]; unfold SA_UNKEYED, SA_KEYED, SA_OPERATIONAL in Hs; simpl in Hs; lia. }
  apply set_sa_preserves_ctx_valid; [exact Hval_copy | exact Hspi | | | |].
  - unfold valid_sa_entry; simpl.
    pose proof (sdls_land_255_bound lpid) as Hlpb; unfold valid_byte_z in Hlpb.
    unfold SA_UNKEYED, SA_EXPIRED, SDLS_MAX_KEYS, valid_u32_z, u32_mod in *.
    split; [lia | split; [lia | split; [lia | split; [lia | split; [lia | split; [exact Hgv | split; [reflexivity | split; [repeat constructor; unfold valid_byte_z; lia | split; [lia | lia]]]]]]]]].
  - apply unique_active_gvcid_set_non_op; [exact Huniq | unfold SA_UNKEYED, SA_OPERATIONAL; simpl; lia].
  - apply sa_key_bindings_valid_set_unused; assumption.
  - apply sa_iv_prefixes_valid_set_unused; assumption.
Qed.

Theorem sa_rekey_preserves_ctx_valid : forall ctx spi cspi lpid ekid iv init_arsn rc ctx',
  ctx_valid ctx ->
  sa_rekey ctx spi cspi lpid ekid iv init_arsn = (rc, ctx') ->
  ctx_valid ctx'.
Proof.
  intros ctx spi cspi lpid ekid iv init_arsn rc ctx' Hval Hrk.
  unfold sa_rekey in Hrk.
  destruct (get_sa ctx spi) as [sa |] eqn:Hget;
    [| inversion Hrk; subst; apply ctx_log_event_preserves_valid; exact Hval].
  apply get_sa_some_bounds in Hget as [Hspi Hnth].
  destruct (spi =? cspi); [inversion Hrk; subst; exact Hval |].
  destruct (negb (sa_state sa =? SA_UNKEYED)); [inversion Hrk; subst; exact Hval |].
  destruct (negb (Nat.eqb (length iv) 8)) eqn:Hivl; [inversion Hrk; subst; exact Hval |].
  apply negb_false_iff, Nat.eqb_eq in Hivl.
  pose proof Hval as Hval_copy.
  destruct Hval as [Hls [Hlk [Hsa [Hke [Huniq [Hkb [Hiv [Hll [Htot [Hal [Hst Hvc]]]]]]]]]]].
  pose proof (Hsa (Z.to_nat spi) sa Hnth) as [Hsp [Hst0 [Hsv [Hlp [Hek [Hg0 [_ [_ [_ Harsnw]]]]]]]]].
  destruct (sa_svc sa =? SDLS_SVC_CLEAR) eqn:Hcl.
  - inversion Hrk; subst; clear Hrk.
    apply Z.eqb_eq in Hcl.
    assert (Hnu : ~ sa_uses_key (mkSa (sa_spi sa) SA_KEYED (sa_svc sa) (Z.land lpid 255) 0 (sa_gvcid sa) (repeat 0 8) (u32_wrap init_arsn) (sa_arsnw sa))).
    { intros [_ Hnc]; simpl in Hnc; contradiction. }
    apply set_sa_preserves_ctx_valid; [exact Hval_copy | exact Hspi | | | |].
    + unfold valid_sa_entry; simpl.
      pose proof (sdls_land_255_bound lpid) as Hlpb; unfold valid_byte_z in Hlpb.
      unfold SA_KEYED, SA_EXPIRED, SDLS_MAX_KEYS, valid_u32_z, u32_wrap, u32_mod in *.
      pose proof (Z.mod_pos_bound init_arsn 4294967296 ltac:(lia)) as Hmod.
      split; [exact Hsp | split; [lia | split; [exact Hsv | split; [lia | split; [lia | split; [exact Hg0 | split; [reflexivity | split; [repeat constructor; unfold valid_byte_z; lia | split; [exact Hmod | exact Harsnw]]]]]]]]].
    + apply unique_active_gvcid_set_non_op; [exact Huniq | unfold SA_KEYED, SA_OPERATIONAL; simpl; lia].
    + apply sa_key_bindings_valid_set_unused; assumption.
    + apply sa_iv_prefixes_valid_set_unused; assumption.
  - destruct (get_key ctx ekid) as [ke |] eqn:Hgk; [| inversion Hrk; subst; exact Hval_copy].
    destruct (negb (ke_type ke =? KEY_TYPE_SESSION)) eqn:Hkt; [inversion Hrk; subst; exact Hval_copy |].
    destruct (negb ((ke_state ke =? KEY_PREACTIVE) || (ke_state ke =? KEY_ACTIVE))) eqn:Hks;
      [inversion Hrk; subst; exact Hval_copy |].
    cbv zeta in Hrk.
    set (iv_norm := map (fun b => Z.land b 255) iv) in *.
    destruct (is_reserved_keyv_iv_prefix iv_norm) eqn:Hres; [inversion Hrk; subst; exact Hval_copy |].
    destruct (has_duplicate_iv_prefix (ctx_sas ctx) spi ekid iv_norm) eqn:Hdup;
      [inversion Hrk; subst; exact Hval_copy |].
    inversion Hrk; subst; clear Hrk.
    apply get_key_some_bounds in Hgk as [Hek_b Hnth_ke].
    apply negb_false_iff, Z.eqb_eq in Hkt.
    apply negb_false_iff, orb_true_iff in Hks.
    assert (Hks' : ke_state ke = KEY_PREACTIVE \/ ke_state ke = KEY_ACTIVE).
    { destruct Hks as [Hks | Hks]; apply Z.eqb_eq in Hks; [left | right]; exact Hks. }
    unfold is_reserved_keyv_iv_prefix in Hres.
    apply list_z_eqb_false_neq in Hres.
    assert (Hnodup_iv : forall other,
      In other (ctx_sas ctx) ->
      sa_spi other <> spi ->
      sa_uses_key other ->
      sa_ekid other = ekid ->
      sa_iv_prefix other <> iv_norm).
    { intros other Hin Hne_spi Hu Heq_ek Heq_iv.
      unfold has_duplicate_iv_prefix in Hdup.
      assert (Htrue : existsb (fun s =>
        negb (sa_spi s =? spi) && sa_uses_key_bool s && (sa_ekid s =? ekid) && list_z_eqb (sa_iv_prefix s) iv_norm)
        (ctx_sas ctx) = true).
      { apply existsb_exists. exists other. split; [exact Hin |].
        rewrite !andb_true_iff, negb_true_iff, Z.eqb_neq, sa_uses_key_bool_spec, Z.eqb_eq, list_z_eqb_eq.
        split; [split; [split; assumption | assumption] | assumption]. }
      rewrite Htrue in Hdup; discriminate. }
    apply set_sa_preserves_ctx_valid; [exact Hval_copy | exact Hspi | | | |].
    + unfold valid_sa_entry; simpl.
      pose proof (sdls_land_255_bound lpid) as Hlpb; unfold valid_byte_z in Hlpb.
      unfold SA_KEYED, SA_EXPIRED, valid_u32_z, u32_wrap, u32_mod in *.
      pose proof (Z.mod_pos_bound init_arsn 4294967296 ltac:(lia)) as Hmod.
      split; [exact Hsp | split; [lia | split; [exact Hsv | split; [lia | split; [exact Hek_b | split; [exact Hg0 | split; [unfold iv_norm; rewrite length_map; exact Hivl | split; [unfold iv_norm; apply Forall_map; apply Forall_forall; intros b _; apply sdls_land_255_bound | split; [exact Hmod | exact Harsnw]]]]]]]]].
    + apply unique_active_gvcid_set_non_op; [exact Huniq | unfold SA_KEYED, SA_OPERATIONAL; simpl; lia].
    + intros i s Hnth' Hnc.
      destruct (Nat.eq_dec i (Z.to_nat spi)) as [-> | Hneq].
      * rewrite nth_error_list_set_eq in Hnth' by (rewrite Hls; unfold SDLS_MAX_SAS in *; lia).
        inversion Hnth'; subst; simpl in *.
        split; [intro Hbad; unfold SA_KEYED, SA_OPERATIONAL in Hbad; lia |].
        intros _. exists ke; repeat split; assumption.
      * rewrite nth_error_list_set_neq in Hnth' by lia.
        apply (Hkb i s Hnth' Hnc).
    + destruct Hiv as [Hnr Huni]. split.
      * intros i s Hnth' Hu.
        destruct (Nat.eq_dec i (Z.to_nat spi)) as [-> | Hneq].
        -- rewrite nth_error_list_set_eq in Hnth' by (rewrite Hls; unfold SDLS_MAX_SAS in *; lia).
           inversion Hnth'; subst; simpl. exact Hres.
        -- rewrite nth_error_list_set_neq in Hnth' by lia.
           apply (Hnr i s Hnth' Hu).
      * intros i j s1 s2 Hneq H1 H2 Hu1 Hu2 Hek12.
        assert (Hlen : (Z.to_nat spi < length (ctx_sas ctx))%nat) by (rewrite Hls; unfold SDLS_MAX_SAS in *; lia).
        destruct (Nat.eq_dec i (Z.to_nat spi)) as [-> | Hi].
        -- rewrite nth_error_list_set_eq in H1 by exact Hlen. inversion H1; subst; simpl in *.
           rewrite nth_error_list_set_neq in H2 by lia.
           pose proof (Hsa j s2 H2) as [Hj_spi _].
           intro Heq; symmetry in Heq.
           apply (Hnodup_iv s2 (nth_error_In _ _ _ _ H2) ltac:(lia) Hu2 ltac:(lia) Heq).
        -- destruct (Nat.eq_dec j (Z.to_nat spi)) as [-> | Hj].
           ++ rewrite nth_error_list_set_eq in H2 by exact Hlen. inversion H2; subst; simpl in *.
              rewrite nth_error_list_set_neq in H1 by lia.
              pose proof (Hsa i s1 H1) as [Hi_spi _].
              apply (Hnodup_iv s1 (nth_error_In _ _ _ _ H1) ltac:(lia) Hu1 Hek12).
           ++ rewrite nth_error_list_set_neq in H1 by lia.
              rewrite nth_error_list_set_neq in H2 by lia.
              apply (Huni i j s1 s2 Hneq H1 H2 Hu1 Hu2 Hek12).
Qed.

Theorem sa_stop_preserves_ctx_valid : forall ctx spi cspi lpid rc ctx',
  ctx_valid ctx ->
  sa_stop ctx spi cspi lpid = (rc, ctx') ->
  ctx_valid ctx'.
Proof.
  intros ctx spi cspi lpid rc ctx' Hval Hsp.
  unfold sa_stop in Hsp.
  destruct (get_sa ctx spi) as [sa |] eqn:Hget;
    [| inversion Hsp; subst; apply ctx_log_event_preserves_valid; exact Hval].
  apply get_sa_some_bounds in Hget as [Hspi Hnth].
  destruct (spi =? cspi); [inversion Hsp; subst; exact Hval |].
  destruct (negb (sa_state sa =? SA_OPERATIONAL)) eqn:Hop; [inversion Hsp; subst; exact Hval |].
  inversion Hsp; subst; clear Hsp.
  apply negb_false_iff, Z.eqb_eq in Hop.
  pose proof Hval as Hval_copy.
  destruct Hval as [Hls [Hlk [Hsa [Hke [Huniq [Hkb [Hiv [Hll [Htot [Hal [Hst Hvc]]]]]]]]]]].
  pose proof (Hsa (Z.to_nat spi) sa Hnth) as [Hsp0 [Hst0 [Hsv [Hlp [Hek [Hg0 [Hivl [Hivv [Harsn Harsnw]]]]]]]]].
  apply set_sa_preserves_ctx_valid; [exact Hval_copy | exact Hspi | | | |].
  - unfold valid_sa_entry; simpl.
    pose proof (sdls_land_255_bound lpid) as Hlpb; unfold valid_byte_z in Hlpb.
    unfold SA_KEYED, SA_EXPIRED in *.
    split; [exact Hsp0 | split; [lia | split; [exact Hsv | split; [lia | split; [exact Hek | split; [exact Hg0 | split; [exact Hivl | split; [exact Hivv | split; [exact Harsn | exact Harsnw]]]]]]]]].
  - apply unique_active_gvcid_set_non_op; [exact Huniq | unfold SA_KEYED, SA_OPERATIONAL; simpl; lia].
  - intros i s Hnth' Hnc.
    destruct (Nat.eq_dec i (Z.to_nat spi)) as [-> | Hneq].
    + rewrite nth_error_list_set_eq in Hnth' by (rewrite Hls; unfold SDLS_MAX_SAS in *; lia).
      inversion Hnth'; subst; simpl in *.
      split; [intro Hbad; unfold SA_KEYED, SA_OPERATIONAL in Hbad; lia |].
      intros _.
      destruct (Hkb (Z.to_nat spi) sa Hnth Hnc) as [Hkb_op _].
      destruct (Hkb_op Hop) as [ke [Hke_n [Hkt Hks]]].
      exists ke; repeat split; [exact Hke_n | exact Hkt | right; exact Hks].
    + rewrite nth_error_list_set_neq in Hnth' by lia.
      apply (Hkb i s Hnth' Hnc).
  - apply (sa_iv_prefixes_valid_set_same_key_iv _ _ sa); [exact Hiv | exact Hnth | | reflexivity | reflexivity].
    intros [_ Hnc]; unfold sa_uses_key; split; [right; exact Hop | exact Hnc].
Qed.

Theorem sa_expire_preserves_ctx_valid : forall ctx spi cspi lpid rc ctx',
  ctx_valid ctx ->
  sa_expire ctx spi cspi lpid = (rc, ctx') ->
  ctx_valid ctx'.
Proof.
  intros ctx spi cspi lpid rc ctx' Hval Hex.
  unfold sa_expire in Hex.
  destruct (get_sa ctx spi) as [sa |] eqn:Hget;
    [| inversion Hex; subst; apply ctx_log_event_preserves_valid; exact Hval].
  apply get_sa_some_bounds in Hget as [Hspi Hnth].
  destruct (spi =? cspi); [inversion Hex; subst; exact Hval |].
  destruct (negb (sa_state sa =? SA_KEYED)); [inversion Hex; subst; exact Hval |].
  inversion Hex; subst; clear Hex.
  pose proof Hval as Hval_copy.
  destruct Hval as [Hls [Hlk [Hsa [Hke [Huniq [Hkb [Hiv [Hll [Htot [Hal [Hst Hvc]]]]]]]]]]].
  pose proof (Hsa (Z.to_nat spi) sa Hnth) as [Hsp0 [Hst0 [Hsv [Hlp [Hek [Hg0 [_ [_ [Harsn Harsnw]]]]]]]]].
  assert (Hnu : ~ sa_uses_key (mkSa (sa_spi sa) SA_EXPIRED (sa_svc sa) (Z.land lpid 255) 0 (sa_gvcid sa) (repeat 0 8) (sa_arsn sa) (sa_arsnw sa))).
  { intros [[Hs | Hs] _]; unfold SA_EXPIRED, SA_KEYED, SA_OPERATIONAL in Hs; simpl in Hs; lia. }
  apply set_sa_preserves_ctx_valid; [exact Hval_copy | exact Hspi | | | |].
  - unfold valid_sa_entry; simpl.
    pose proof (sdls_land_255_bound lpid) as Hlpb; unfold valid_byte_z in Hlpb.
    unfold SA_EXPIRED, SDLS_MAX_KEYS in *.
    split; [exact Hsp0 | split; [lia | split; [exact Hsv | split; [lia | split; [lia | split; [exact Hg0 | split; [reflexivity | split; [repeat constructor; unfold valid_byte_z; lia | split; [exact Harsn | exact Harsnw]]]]]]]]].
  - apply unique_active_gvcid_set_non_op; [exact Huniq | unfold SA_EXPIRED, SA_OPERATIONAL; simpl; lia].
  - apply sa_key_bindings_valid_set_unused; assumption.
  - apply sa_iv_prefixes_valid_set_unused; assumption.
Qed.

Theorem sa_delete_preserves_ctx_valid : forall ctx spi cspi lpid rc ctx',
  ctx_valid ctx ->
  sa_delete ctx spi cspi lpid = (rc, ctx') ->
  ctx_valid ctx'.
Proof.
  intros ctx spi cspi lpid rc ctx' Hval Hdel.
  unfold sa_delete in Hdel.
  destruct (get_sa ctx spi) as [sa |] eqn:Hget;
    [| inversion Hdel; subst; apply ctx_log_event_preserves_valid; exact Hval].
  apply get_sa_some_bounds in Hget as [Hspi Hnth].
  destruct (spi =? cspi); [inversion Hdel; subst; exact Hval |].
  destruct (negb ((sa_state sa =? SA_UNKEYED) || (sa_state sa =? SA_EXPIRED)));
    [inversion Hdel; subst; exact Hval |].
  inversion Hdel; subst; clear Hdel.
  pose proof Hval as Hval_copy.
  destruct Hval as [Hls [Hlk [Hsa [Hke [Huniq [Hkb [Hiv [Hll [Htot [Hal [Hst Hvc]]]]]]]]]]].
  pose proof (Hsa (Z.to_nat spi) sa Hnth) as [Hsp0 _].
  assert (Hnu : ~ sa_uses_key (mkSa (sa_spi sa) SA_NONE SDLS_SVC_CLEAR (Z.land lpid 255) 0 (mkGvcid SDLS_DIR_TC 0 0 0) (repeat 0 8) 0 0)).
  { intros [[Hs | Hs] _]; unfold SA_NONE, SA_KEYED, SA_OPERATIONAL in Hs; simpl in Hs; lia. }
  apply set_sa_preserves_ctx_valid; [exact Hval_copy | exact Hspi | | | |].
  - unfold valid_sa_entry, valid_gvcid; simpl.
    pose proof (sdls_land_255_bound lpid) as Hlpb; unfold valid_byte_z in Hlpb.
    unfold SA_NONE, SA_EXPIRED, SDLS_SVC_CLEAR, SDLS_SVC_AEAD, SDLS_MAX_KEYS,
           SDLS_DIR_TC, SDLS_ARSNW_MAX, valid_u32_z, u32_mod in *.
    split; [exact Hsp0 | split; [lia | split; [lia | split; [lia | split; [lia | split; [split; [left; split; lia | split; lia] | split; [reflexivity | split; [repeat constructor; unfold valid_byte_z; lia | split; [lia | lia]]]]]]]]].
  - apply unique_active_gvcid_set_non_op; [exact Huniq | unfold SA_NONE, SA_OPERATIONAL; simpl; lia].
  - apply sa_key_bindings_valid_set_unused; assumption.
  - apply sa_iv_prefixes_valid_set_unused; assumption.
Qed.

Theorem sa_set_arsn_preserves_ctx_valid : forall ctx spi cspi lpid new_arsn rc ctx',
  ctx_valid ctx ->
  sa_set_arsn ctx spi cspi lpid new_arsn = (rc, ctx') ->
  ctx_valid ctx'.
Proof.
  intros ctx spi cspi lpid new_arsn rc ctx' Hval Hset.
  unfold sa_set_arsn in Hset.
  destruct (get_sa ctx spi) as [sa |] eqn:Hget;
    [| inversion Hset; subst; apply ctx_log_event_preserves_valid; exact Hval].
  apply get_sa_some_bounds in Hget as [Hspi Hnth].
  destruct (spi =? cspi); [inversion Hset; subst; exact Hval |].
  destruct (negb (sa_state sa =? SA_KEYED)); [inversion Hset; subst; exact Hval |].
  cbv zeta in Hset.
  destruct (u32_wrap new_arsn <=? sa_arsn sa); [inversion Hset; subst; exact Hval |].
  inversion Hset; subst; clear Hset.
  pose proof Hval as Hval_copy.
  destruct Hval as [Hls [Hlk [Hsa [Hke [Huniq [Hkb [Hiv [Hll [Htot [Hal [Hst Hvc]]]]]]]]]]].
  pose proof (Hsa (Z.to_nat spi) sa Hnth) as [Hsp0 [Hst0 [Hsv [Hlp [Hek [Hg0 [Hivl [Hivv [Harsn Harsnw]]]]]]]]].
  apply set_sa_preserves_ctx_valid; [exact Hval_copy | exact Hspi | | | |].
  - unfold valid_sa_entry; simpl.
    pose proof (sdls_land_255_bound lpid) as Hlpb; unfold valid_byte_z in Hlpb.
    unfold valid_u32_z, u32_wrap, u32_mod in *.
    pose proof (Z.mod_pos_bound new_arsn 4294967296 ltac:(lia)) as Hmod.
    split; [exact Hsp0 | split; [exact Hst0 | split; [exact Hsv | split; [lia | split; [exact Hek | split; [exact Hg0 | split; [exact Hivl | split; [exact Hivv | split; [exact Hmod | exact Harsnw]]]]]]]]].
  - apply (unique_active_gvcid_set_same_gvcid _ _ sa); [exact Huniq | exact Hnth | reflexivity | reflexivity].
  - apply (sa_key_bindings_valid_set_same _ _ _ sa); [exact Hkb | exact Hnth | reflexivity | reflexivity | reflexivity].
  - apply (sa_iv_prefixes_valid_set_same_key_iv _ _ sa); [exact Hiv | exact Hnth | intro H; exact H | reflexivity | reflexivity].
Qed.

Theorem sa_set_arsnw_preserves_ctx_valid : forall ctx spi cspi lpid new_w rc ctx',
  ctx_valid ctx ->
  sa_set_arsnw ctx spi cspi lpid new_w = (rc, ctx') ->
  ctx_valid ctx'.
Proof.
  intros ctx spi cspi lpid new_w rc ctx' Hval Hset.
  unfold sa_set_arsnw in Hset.
  destruct (get_sa ctx spi) as [sa |] eqn:Hget;
    [| inversion Hset; subst; apply ctx_log_event_preserves_valid; exact Hval].
  apply get_sa_some_bounds in Hget as [Hspi Hnth].
  destruct (spi =? cspi); [inversion Hset; subst; exact Hval |].
  destruct (sa_state sa =? SA_NONE); [inversion Hset; subst; exact Hval |].
  destruct ((new_w <? 0) || (SDLS_ARSNW_MAX <? new_w)) eqn:Hbad;
    [inversion Hset; subst; exact Hval |].
  inversion Hset; subst; clear Hset.
  rewrite orb_false_iff, !Z.ltb_ge in Hbad.
  pose proof Hval as Hval_copy.
  destruct Hval as [Hls [Hlk [Hsa [Hke [Huniq [Hkb [Hiv [Hll [Htot [Hal [Hst Hvc]]]]]]]]]]].
  pose proof (Hsa (Z.to_nat spi) sa Hnth) as [Hsp0 [Hst0 [Hsv [Hlp [Hek [Hg0 [Hivl [Hivv [Harsn Harsnw]]]]]]]]].
  apply set_sa_preserves_ctx_valid; [exact Hval_copy | exact Hspi | | | |].
  - unfold valid_sa_entry; simpl.
    pose proof (sdls_land_255_bound lpid) as Hlpb; unfold valid_byte_z in Hlpb.
    split; [exact Hsp0 | split; [exact Hst0 | split; [exact Hsv | split; [lia | split; [exact Hek | split; [exact Hg0 | split; [exact Hivl | split; [exact Hivv | split; [exact Harsn | lia]]]]]]]]].
  - apply (unique_active_gvcid_set_same_gvcid _ _ sa); [exact Huniq | exact Hnth | reflexivity | reflexivity].
  - apply (sa_key_bindings_valid_set_same _ _ _ sa); [exact Hkb | exact Hnth | reflexivity | reflexivity | reflexivity].
  - apply (sa_iv_prefixes_valid_set_same_key_iv _ _ sa); [exact Hiv | exact Hnth | intro H; exact H | reflexivity | reflexivity].
Qed.

(** Headline Theorem (F-02): sa_rekey rejects the reserved KeyV IV prefix for any non-CLEAR SA. *)
Theorem sa_rekey_rejects_reserved_keyv_iv : forall ctx spi cspi lpid ekid iv init_arsn sa rc ctx',
  get_sa ctx spi = Some sa ->
  sa_svc sa <> SDLS_SVC_CLEAR ->
  map (fun b => Z.land b 255) iv = SDLS_KEYV_IV_PREFIX ->
  sa_rekey ctx spi cspi lpid ekid iv init_arsn = (rc, ctx') ->
  rc <> SDLS_OK /\ ctx_sas ctx' = ctx_sas ctx.
Proof.
  intros ctx spi cspi lpid ekid iv init_arsn sa rc ctx' Hget Hnc Hiv Hrk.
  unfold sa_rekey in Hrk. rewrite Hget in Hrk.
  destruct (spi =? cspi); [inversion Hrk; subst; split; [unfold SDLS_ERR_CONTROL_SA_LOCKED, SDLS_OK; lia | reflexivity] |].
  destruct (negb (sa_state sa =? SA_UNKEYED)); [inversion Hrk; subst; split; [unfold SDLS_ERR_SA_STATE, SDLS_OK; lia | reflexivity] |].
  destruct (negb (Nat.eqb (length iv) 8)); [inversion Hrk; subst; split; [unfold SDLS_ERR_BAD_EP_PDU, SDLS_OK; lia | reflexivity] |].
  destruct (sa_svc sa =? SDLS_SVC_CLEAR) eqn:Hcl; [apply Z.eqb_eq in Hcl; contradiction |].
  destruct (get_key ctx ekid) as [ke |]; [| inversion Hrk; subst; split; [unfold SDLS_ERR_KEY_NOT_FOUND, SDLS_OK; lia | reflexivity]].
  destruct (negb (ke_type ke =? KEY_TYPE_SESSION)); [inversion Hrk; subst; split; [unfold SDLS_ERR_KEY_TYPE, SDLS_OK; lia | reflexivity] |].
  destruct (negb ((ke_state ke =? KEY_PREACTIVE) || (ke_state ke =? KEY_ACTIVE)));
    [inversion Hrk; subst; split; [unfold SDLS_ERR_KEY_STATE, SDLS_OK; lia | reflexivity] |].
  cbv zeta in Hrk. rewrite Hiv in Hrk.
  cbv [is_reserved_keyv_iv_prefix list_z_eqb SDLS_KEYV_IV_PREFIX
       SDLS_KEYV_IV_PREFIX_B0 SDLS_KEYV_IV_PREFIX_B1 SDLS_KEYV_IV_PREFIX_B2
       SDLS_KEYV_IV_PREFIX_B3 SDLS_KEYV_IV_PREFIX_B4 SDLS_KEYV_IV_PREFIX_B5
       SDLS_KEYV_IV_PREFIX_B6 SDLS_KEYV_IV_PREFIX_B7 Z.eqb andb] in Hrk.
  inversion Hrk; subst. split; [unfold SDLS_ERR_DUPLICATE_IV, SDLS_OK; lia | reflexivity].
Qed.

(** Headline Theorem (F-02): sa_rekey rejects duplicate (ekid, iv_prefix) across active/keyed non-CLEAR SAs. *)
Theorem sa_rekey_rejects_duplicate_iv : forall ctx spi cspi lpid ekid iv init_arsn sa other_idx other rc ctx',
  get_sa ctx spi = Some sa ->
  sa_svc sa <> SDLS_SVC_CLEAR ->
  nth_error (ctx_sas ctx) other_idx = Some other ->
  sa_spi other <> spi ->
  sa_uses_key other ->
  sa_ekid other = ekid ->
  sa_iv_prefix other = map (fun b => Z.land b 255) iv ->
  sa_rekey ctx spi cspi lpid ekid iv init_arsn = (rc, ctx') ->
  rc <> SDLS_OK /\ ctx_sas ctx' = ctx_sas ctx.
Proof.
  intros ctx spi cspi lpid ekid iv init_arsn sa other_idx other rc ctx' Hget Hnc Hother Hne_spi Hu Hek Hiv Hrk.
  unfold sa_rekey in Hrk. rewrite Hget in Hrk.
  destruct (spi =? cspi); [inversion Hrk; subst; split; [unfold SDLS_ERR_CONTROL_SA_LOCKED, SDLS_OK; lia | reflexivity] |].
  destruct (negb (sa_state sa =? SA_UNKEYED)); [inversion Hrk; subst; split; [unfold SDLS_ERR_SA_STATE, SDLS_OK; lia | reflexivity] |].
  destruct (negb (Nat.eqb (length iv) 8)); [inversion Hrk; subst; split; [unfold SDLS_ERR_BAD_EP_PDU, SDLS_OK; lia | reflexivity] |].
  destruct (sa_svc sa =? SDLS_SVC_CLEAR) eqn:Hcl; [apply Z.eqb_eq in Hcl; contradiction |].
  destruct (get_key ctx ekid) as [ke |]; [| inversion Hrk; subst; split; [unfold SDLS_ERR_KEY_NOT_FOUND, SDLS_OK; lia | reflexivity]].
  destruct (negb (ke_type ke =? KEY_TYPE_SESSION)); [inversion Hrk; subst; split; [unfold SDLS_ERR_KEY_TYPE, SDLS_OK; lia | reflexivity] |].
  destruct (negb ((ke_state ke =? KEY_PREACTIVE) || (ke_state ke =? KEY_ACTIVE)));
    [inversion Hrk; subst; split; [unfold SDLS_ERR_KEY_STATE, SDLS_OK; lia | reflexivity] |].
  cbv zeta in Hrk.
  destruct (is_reserved_keyv_iv_prefix _); [inversion Hrk; subst; split; [unfold SDLS_ERR_DUPLICATE_IV, SDLS_OK; lia | reflexivity] |].
  assert (Hdup : has_duplicate_iv_prefix (ctx_sas ctx) spi ekid (map (fun b => Z.land b 255) iv) = true).
  { unfold has_duplicate_iv_prefix. apply existsb_exists.
    exists other. split; [apply (nth_error_In _ _ _ _ Hother) |].
    rewrite !andb_true_iff, negb_true_iff, Z.eqb_neq, sa_uses_key_bool_spec, Z.eqb_eq, list_z_eqb_eq.
    split; [split; [split; assumption | assumption] | assumption]. }
  rewrite Hdup in Hrk. inversion Hrk; subst.
  split; [unfold SDLS_ERR_DUPLICATE_IV, SDLS_OK; lia | reflexivity].
Qed.

(** Headline Theorem (F-02): sa_set_arsn rejects SA_OPERATIONAL or non-monotonic ARSN without mutating ctx_sas. *)
Theorem sa_set_arsn_rejects_operational_or_nonmonotonic : forall ctx spi cspi lpid new_arsn sa rc ctx',
  get_sa ctx spi = Some sa ->
  (sa_state sa <> SA_KEYED \/ u32_wrap new_arsn <= sa_arsn sa) ->
  sa_set_arsn ctx spi cspi lpid new_arsn = (rc, ctx') ->
  rc <> SDLS_OK /\ ctx_sas ctx' = ctx_sas ctx.
Proof.
  intros ctx spi cspi lpid new_arsn sa rc ctx' Hget Hbad Hset.
  unfold sa_set_arsn in Hset. rewrite Hget in Hset.
  destruct (spi =? cspi); [inversion Hset; subst; split; [unfold SDLS_ERR_CONTROL_SA_LOCKED, SDLS_OK; lia | reflexivity] |].
  destruct (negb (sa_state sa =? SA_KEYED)) eqn:Hst;
    [inversion Hset; subst; split; [unfold SDLS_ERR_SA_STATE, SDLS_OK; lia | reflexivity] |].
  apply negb_false_iff, Z.eqb_eq in Hst.
  destruct Hbad as [Hne | Hle]; [contradiction |].
  cbv zeta in Hset.
  replace (u32_wrap new_arsn <=? sa_arsn sa) with true in Hset by (symmetry; apply Z.leb_le; exact Hle).
  inversion Hset; subst. split; [unfold SDLS_ERR_INVALID_ARG, SDLS_OK; lia | reflexivity].
Qed.
