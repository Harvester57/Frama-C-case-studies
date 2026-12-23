(** * CCSDS 355.1-B-1 Extended Procedures (SDLS-EP) Specification and Universal Proofs
 *
 * Pure functional Rocq 9.2 specification and universal proofs for:
 *   - EP-PDU 4-byte header pack/unpack bijectivity (ep_hdr_roundtrip)
 *   - SG_KEY_MGMT:
 *       * OTAR: master-key + active enforcement, atomic KEY_PREACTIVE commit,
 *         F-03 rejection of active or in-use session keys, and F-09 fail-closed
 *         key-ring preservation across all error codes (rc <> SDLS_OK)
 *       * Key Activation / Deactivation / Destruction: F-13 duplicate-kid
 *         rejection, F-03/F-04 in-use guards across SA_KEYED & SA_OPERATIONAL
 *         non-CLEAR SAs, proved directly on ep_dispatch
 *       * Key Verification: F-01 KEY_PREACTIVE-only enforcement, monotonic
 *         ctx_verify_ctr with fail-closed exhaustion at UINT32_MAX, and
 *         domain-separated IV prefix (fffe000000000000 || BE32(ctr))
 *       * Key Inventory
 *   - SG_SA_MGMT: Create, Rekey, Start (with control_spi & direction check),
 *     Stop, Expire, Delete, SetARSN, SetARSNW, ReadARSN, SAStatus
 *   - SG_SEC_MON_CTRL: Ping, LogStatus, DumpLog, EraseLog, SelfTest, AlarmFlag
 *   - Universal strengthened context invariant preservation (dispatch_preserves_ctx_valid)
 *)

From Stdlib Require Import ZArith Bool List Lia.
From Aes256GcmVerified Require Import Aes256Spec Aes256GcmSpec.
From CcsdsRs255Verified Require Import CcsdsFrameSpec.
From CcsdsSdlsEpVerified Require Import SdlsSaSpec SdlsFrameSpec.
Import ListNotations.
Open Scope Z_scope.

(** * CCSDS 355.1-B-1 Extended Procedures PDU Header (4 Bytes) *)

Record sdls_ep_hdr : Type := mkEpHdr {
  ep_pdu_type     : Z;
  ep_user_flag    : Z;
  ep_sg           : Z;
  ep_pid          : Z;
  ep_reserved     : Z;
  ep_pdu_len_bits : Z
}.

Definition valid_ep_hdr (h : sdls_ep_hdr) : Prop :=
  0 <= ep_pdu_type h < 2 /\
  0 <= ep_user_flag h < 2 /\
  0 <= ep_sg h < 4 /\
  0 <= ep_pid h < 16 /\
  0 <= ep_reserved h < 256 /\
  0 <= ep_pdu_len_bits h < 65536.

Definition ep_tag_byte (h : sdls_ep_hdr) : Z :=
  Z.lor (Z.shiftl (Z.land (ep_pdu_type h) 1) 7)
  (Z.lor (Z.shiftl (Z.land (ep_user_flag h) 1) 6)
  (Z.lor (Z.shiftl (Z.land (ep_sg h) 3) 4)
         (Z.land (ep_pid h) 15))).

Definition ep_pack_hdr (h : sdls_ep_hdr) : list Z :=
  [ep_tag_byte h; Z.land (ep_reserved h) 255] ++ u16_to_be (ep_pdu_len_bits h).

Definition ep_pack_reply_hdr (sg pid : Z) (data_len_bytes : nat) : list Z :=
  ep_pack_hdr (mkEpHdr SDLS_PDU_TYPE_REPLY SDLS_PDU_USER_CCSDS sg pid 0
                       (Z.land (Z.of_nat data_len_bytes * 8) 0xFFFF)).

Definition ep_unpack_hdr (bs : list Z) : option sdls_ep_hdr :=
  match bs with
  | [b0; b1; b2; b3] =>
      let tag := Z.land b0 255 in
      Some (mkEpHdr
        (Z.land (Z.shiftr tag 7) 1)
        (Z.land (Z.shiftr tag 6) 1)
        (Z.land (Z.shiftr tag 4) 3)
        (Z.land tag 15)
        (Z.land b1 255)
        (be_to_u16 b2 b3))
  | _ => None
  end.

Lemma ep_tag_byte_valid : forall h : sdls_ep_hdr,
  valid_byte_z (ep_tag_byte h).
Proof.
  intro h. unfold ep_tag_byte, valid_byte_z.
  assert (Hmask : forall x k, 0 <= k -> 0 <= Z.land x (Z.ones k) < 2 ^ k).
  { intros x k Hk. rewrite Z.land_ones by exact Hk. apply Z.mod_pos_bound.
    apply Z.pow_pos_nonneg; lia. }
  pose proof (Hmask (ep_pdu_type h) 1 ltac:(lia)) as Hpt.
  pose proof (Hmask (ep_user_flag h) 1 ltac:(lia)) as Huf.
  pose proof (Hmask (ep_sg h) 2 ltac:(lia)) as Hsg.
  pose proof (Hmask (ep_pid h) 4 ltac:(lia)) as Hpid.
  change (Z.ones 1) with 1 in *. change (Z.ones 2) with 3 in *. change (Z.ones 4) with 15 in *.
  change (2 ^ 1) with 2 in *. change (2 ^ 2) with 4 in *. change (2 ^ 4) with 16 in *.
  set (v := Z.lor (Z.shiftl (Z.land (ep_pdu_type h) 1) 7)
            (Z.lor (Z.shiftl (Z.land (ep_user_flag h) 1) 6)
            (Z.lor (Z.shiftl (Z.land (ep_sg h) 3) 4)
                   (Z.land (ep_pid h) 15)))).
  assert (Hnn : 0 <= v) by (unfold v; repeat (apply Z.lor_nonneg; split); try apply Z.shiftl_nonneg; lia).
  split; [exact Hnn |].
  destruct (Z.eq_dec v 0) as [-> | Hnz]; [lia |].
  assert (Hpos : 0 < v) by lia.
  change 256 with (2 ^ 8). apply Z.log2_lt_pow2; [exact Hpos |].
  destruct (Z_lt_ge_dec (Z.log2 v) 8) as [Hlt | Hge]; [exact Hlt |].
  pose proof (Z.bit_log2 v Hpos) as Hbl.
  assert (Hbit : forall k, 8 <= k -> Z.testbit v k = false).
  { intros k Hk. unfold v. rewrite !Z.lor_spec, !Z.shiftl_spec by lia.
    rewrite (sdls_ubound_testbit_hi (Z.land (ep_pdu_type h) 1) 1 (k - 7) ltac:(lia) Hpt ltac:(lia)),
            (sdls_ubound_testbit_hi (Z.land (ep_user_flag h) 1) 1 (k - 6) ltac:(lia) Huf ltac:(lia)),
            (sdls_ubound_testbit_hi (Z.land (ep_sg h) 3) 2 (k - 4) ltac:(lia) Hsg ltac:(lia)),
            (sdls_ubound_testbit_hi (Z.land (ep_pid h) 15) 4 k ltac:(lia) Hpid ltac:(lia)).
    reflexivity. }
  rewrite (Hbit (Z.log2 v) ltac:(lia)) in Hbl. discriminate.
Qed.

(** Headline Universal Theorem: CCSDS 355.1-B-1 EP-PDU 4-byte Header round-trip. *)
Theorem ep_hdr_roundtrip : forall h : sdls_ep_hdr,
  valid_ep_hdr h -> ep_unpack_hdr (ep_pack_hdr h) = Some h.
Proof.
  intros [pt uf sg pid rsvd bits] [Hpt [Huf [Hsg [Hpid [Hrsvd Hbits]]]]]; simpl in *.
  pose proof (ep_tag_byte_valid (mkEpHdr pt uf sg pid rsvd bits)) as Htb.
  unfold ep_tag_byte in Htb; simpl in Htb.
  unfold ep_pack_hdr, ep_unpack_hdr, ep_tag_byte, u16_to_be; simpl in *.
  assert (Hland8 : forall x, valid_byte_z x -> Z.land x 255 = x).
  { intros x Hx. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
    apply Z.mod_small. unfold valid_byte_z in Hx; change (2^8) with 256; lia. }
  rewrite (Hland8 _ Htb), (Hland8 _ (sdls_land_255_bound rsvd)), (Hland8 rsvd Hrsvd).
  rewrite (be_to_u16_roundtrip bits Hbits).
  rewrite (z_land_mask_id pt 1 1 ltac:(lia) eq_refl Hpt),
          (z_land_mask_id uf 1 1 ltac:(lia) eq_refl Huf),
          (z_land_mask_id sg 3 2 ltac:(lia) eq_refl Hsg),
          (z_land_mask_id pid 15 4 ltac:(lia) eq_refl Hpid).
  f_equal; f_equal.
  - apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hn | Hnn]; [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 1 1 n ltac:(lia) eq_refl).
    destruct (Z.ltb_spec n 1).
    + rewrite Z.shiftr_spec, !Z.lor_spec, !Z.shiftl_spec by lia.
      replace (n + 7 - 7) with n by lia.
      rewrite (sdls_ubound_testbit_hi uf 1 (n + 7 - 6) ltac:(lia) Huf ltac:(lia)),
              (sdls_ubound_testbit_hi sg 2 (n + 7 - 4) ltac:(lia) Hsg ltac:(lia)),
              (sdls_ubound_testbit_hi pid 4 (n + 7) ltac:(lia) Hpid ltac:(lia)), !orb_false_r.
      reflexivity.
    + symmetry. apply (sdls_ubound_testbit_hi pt 1 n ltac:(lia) Hpt ltac:(lia)).
  - apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hn | Hnn]; [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 1 1 n ltac:(lia) eq_refl).
    destruct (Z.ltb_spec n 1).
    + rewrite Z.shiftr_spec, !Z.lor_spec, !Z.shiftl_spec by lia.
      replace (n + 6 - 6) with n by lia.
      rewrite (Z.testbit_neg_r pt (n + 6 - 7) ltac:(lia)),
              (sdls_ubound_testbit_hi sg 2 (n + 6 - 4) ltac:(lia) Hsg ltac:(lia)),
              (sdls_ubound_testbit_hi pid 4 (n + 6) ltac:(lia) Hpid ltac:(lia)),
              orb_false_l, !orb_false_r.
      reflexivity.
    + symmetry. apply (sdls_ubound_testbit_hi uf 1 n ltac:(lia) Huf ltac:(lia)).
  - apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hn | Hnn]; [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 3 2 n ltac:(lia) eq_refl).
    destruct (Z.ltb_spec n 2).
    + rewrite Z.shiftr_spec, !Z.lor_spec, !Z.shiftl_spec by lia.
      replace (n + 4 - 4) with n by lia.
      rewrite (Z.testbit_neg_r pt (n + 4 - 7) ltac:(lia)),
              (Z.testbit_neg_r uf (n + 4 - 6) ltac:(lia)),
              (sdls_ubound_testbit_hi pid 4 (n + 4) ltac:(lia) Hpid ltac:(lia)),
              !orb_false_l, orb_false_r.
      reflexivity.
    + symmetry. apply (sdls_ubound_testbit_hi sg 2 n ltac:(lia) Hsg ltac:(lia)).
  - apply Z.bits_inj. intro n.
    destruct (Z_lt_ge_dec n 0) as [Hn | Hnn]; [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite (z_land_mask_testbit _ 15 4 n ltac:(lia) eq_refl).
    destruct (Z.ltb_spec n 4).
    + rewrite !Z.lor_spec, !Z.shiftl_spec by lia.
      rewrite (Z.testbit_neg_r pt (n - 7) ltac:(lia)),
              (Z.testbit_neg_r uf (n - 6) ltac:(lia)),
              (Z.testbit_neg_r sg (n - 4) ltac:(lia)), !orb_false_l.
      reflexivity.
    + symmetry. apply (sdls_ubound_testbit_hi pid 4 n ltac:(lia) Hpid ltac:(lia)).
Qed.

(** * SG_KEY_MGMT: OTAR, Activation, Deactivation, Destruction, Verification, Inventory *)

Fixpoint parse_otar_blocks (ctx : sdls_ctx) (k_cnt : nat) (pt : list Z) (seen : list Z)
  : (Z * Z * Z) + list (Z * list Z) :=
  match k_cnt with
  | O => inr []
  | S k' =>
      let ekid := be_to_u16 (nth 0 pt 0) (nth 1 pt 0) in
      let kval := firstn 32 (skipn 2 pt) in
      let rest := skipn 34 pt in
      match get_key ctx ekid with
      | None => inl (SDLS_ERR_KEY_NOT_FOUND, SDLS_EID_OTAR_MK_ERR, ekid)
      | Some ke =>
          if existsb (Z.eqb ekid) seen then
            inl (SDLS_ERR_KEY_NOT_FOUND, SDLS_EID_OTAR_MK_ERR, ekid)
          else if negb (ke_type ke =? KEY_TYPE_SESSION) then
            inl (SDLS_ERR_KEY_TYPE, SDLS_EID_OTAR_MK_ERR, ekid)
          else if (ke_state ke =? KEY_ACTIVE) || key_in_use ctx ekid then
            inl (SDLS_ERR_KEY_STATE, SDLS_EID_KEY_TRANSITION_ERR, ekid)
          else
            match parse_otar_blocks ctx k' rest (ekid :: seen) with
            | inl err => inl err
            | inr pairs => inr ((ekid, kval) :: pairs)
            end
      end
  end.

Fixpoint apply_otar_blocks (ctx : sdls_ctx) (blocks : list (Z * list Z)) : sdls_ctx :=
  match blocks with
  | [] => ctx
  | (ekid, kval) :: rest =>
      let ctx1 :=
        match get_key ctx ekid with
        | Some ke =>
            set_key ctx ekid
              (mkKeyEntry (ke_kid ke) KEY_PREACTIVE (ke_type ke) (map (fun b => Z.land b 255) kval))
        | None => ctx
        end in
      apply_otar_blocks ctx1 rest
  end.

Definition ep_otar (ctx : sdls_ctx) (data : list Z) : Z * sdls_ctx * list Z :=
  if (length data <? 64)%nat then (SDLS_ERR_BAD_EP_PDU, ctx, [])
  else
    let ct_len := (length data - 30)%nat in
    if negb (Nat.eqb (ct_len mod 34) 0) then (SDLS_ERR_BAD_EP_PDU, ctx, [])
    else
      let k_cnt := (ct_len / 34)%nat in
      if (k_cnt <? 1)%nat || (4 <? k_cnt)%nat then (SDLS_ERR_BAD_EP_PDU, ctx, [])
      else
        let mkid := be_to_u16 (nth 0 data 0) (nth 1 data 0) in
        let iv := firstn 12 (skipn 2 data) in
        let ct := firstn ct_len (skipn 14 data) in
        let tag := skipn (14 + ct_len) data in
        match get_key ctx mkid with
        | None =>
            (SDLS_ERR_KEY_NOT_FOUND,
             ctx_log_event ctx SDLS_EID_MKID_INVALID mkid SDLS_ERR_KEY_NOT_FOUND true, [])
        | Some mk =>
            if negb (ke_type mk =? KEY_TYPE_MASTER) then
              (SDLS_ERR_KEY_TYPE,
               ctx_log_event ctx SDLS_EID_MKID_INVALID mkid SDLS_ERR_KEY_TYPE true, [])
            else if negb (ke_state mk =? KEY_ACTIVE) then
              (SDLS_ERR_KEY_STATE,
               ctx_log_event ctx SDLS_EID_MKID_STATE_ERR mkid SDLS_ERR_KEY_STATE true, [])
            else
              match gcm_open (bytes_to_aes256_key (ke_bytes mk)) iv [] ct tag with
              | None =>
                  (SDLS_ERR_AUTH_FAILED,
                   ctx_log_event ctx SDLS_EID_AUTH_ERR mkid SDLS_ERR_AUTH_FAILED true, [])
              | Some pt =>
                  match parse_otar_blocks ctx k_cnt pt [] with
                  | inl (rc, eid, bad_ekid) =>
                      (rc, ctx_log_event ctx eid bad_ekid rc true, [])
                  | inr blocks =>
                      (SDLS_OK, apply_otar_blocks ctx blocks, [])
                  end
              end
        end.

Fixpoint parse_u16_list (k : nat) (data : list Z) : list Z :=
  match k with
  | O => []
  | S k' => be_to_u16 (nth 0 data 0) (nth 1 data 0) :: parse_u16_list k' (skipn 2 data)
  end.

Fixpoint validate_key_state_op (ctx : sdls_ctx) (pid : Z) (kids seen : list Z)
  : option (Z * sdls_ctx) :=
  match kids with
  | [] => None
  | kid :: rest =>
      match get_key ctx kid with
      | None => Some (SDLS_ERR_KEY_NOT_FOUND, ctx)
      | Some ke =>
          if existsb (Z.eqb kid) seen then
            Some (SDLS_ERR_INVALID_ARG, ctx)
          else if negb (ke_type ke =? KEY_TYPE_SESSION) then
            Some (SDLS_ERR_KEY_TYPE, ctx_log_event ctx SDLS_EID_MKID_STATE_ERR kid SDLS_ERR_KEY_TYPE true)
          else if (pid =? PID_KEY_ACTIVATION) && negb (ke_state ke =? KEY_PREACTIVE) then
            Some (SDLS_ERR_KEY_STATE, ctx_log_event ctx SDLS_EID_KEY_TRANSITION_ERR kid SDLS_ERR_KEY_STATE false)
          else if (pid =? PID_KEY_DEACTIVATION) &&
                  (negb (ke_state ke =? KEY_ACTIVE) || key_in_use ctx kid) then
            Some (SDLS_ERR_KEY_STATE, ctx_log_event ctx SDLS_EID_KEY_TRANSITION_ERR kid SDLS_ERR_KEY_STATE false)
          else if (pid =? PID_KEY_DESTRUCTION) &&
                  (negb ((ke_state ke =? KEY_PREACTIVE) || (ke_state ke =? KEY_DEACTIVATED)) || key_in_use ctx kid) then
            Some (SDLS_ERR_KEY_STATE, ctx_log_event ctx SDLS_EID_KEY_TRANSITION_ERR kid SDLS_ERR_KEY_STATE false)
          else validate_key_state_op ctx pid rest (kid :: seen)
      end
  end.

Fixpoint apply_key_state_op (ctx : sdls_ctx) (pid : Z) (kids : list Z) : sdls_ctx :=
  match kids with
  | [] => ctx
  | kid :: rest =>
      let ctx1 :=
        match get_key ctx kid with
        | None => ctx
        | Some ke =>
            let ke' :=
              if pid =? PID_KEY_ACTIVATION then
                mkKeyEntry (ke_kid ke) KEY_ACTIVE (ke_type ke) (ke_bytes ke)
              else if pid =? PID_KEY_DEACTIVATION then
                mkKeyEntry (ke_kid ke) KEY_DEACTIVATED (ke_type ke) (ke_bytes ke)
              else
                mkKeyEntry (ke_kid ke) KEY_DESTROYED (ke_type ke) (repeat 0 32) in
            set_key ctx kid ke'
        end in
      apply_key_state_op ctx1 pid rest
  end.

Fixpoint validate_key_verify_blocks (ctx : sdls_ctx) (k_cnt : nat) (data : list Z)
  : option Z :=
  match k_cnt with
  | O => None
  | S k' =>
      let kid := be_to_u16 (nth 0 data 0) (nth 1 data 0) in
      match get_key ctx kid with
      | None => Some SDLS_ERR_KEY_NOT_FOUND
      | Some ke =>
          if negb (ke_state ke =? KEY_PREACTIVE) then Some SDLS_ERR_KEY_STATE
          else validate_key_verify_blocks ctx k' (skipn 18 data)
      end
  end.

Fixpoint ep_key_verify_seal_loop (ctx : sdls_ctx) (k_cnt : nat) (data : list Z)
  : sdls_ctx * list Z :=
  match k_cnt with
  | O => (ctx, [])
  | S k' =>
      let kid := be_to_u16 (nth 0 data 0) (nth 1 data 0) in
      let chal := firstn 16 (skipn 2 data) in
      let ctr := ctx_verify_ctr ctx + 1 in
      let ctx1 := set_verify_ctr ctx ctr in
      let iv := SDLS_KEYV_IV_PREFIX ++ u32_to_be ctr in
      let kbs := match get_key ctx kid with
                 | Some ke => ke_bytes ke
                 | None => repeat 0 32
                 end in
      let '(ct, tag) := gcm_seal (bytes_to_aes256_key kbs) iv [] chal in
      let '(ctx_fin, tail_bs) := ep_key_verify_seal_loop ctx1 k' (skipn 18 data) in
      (ctx_fin, u16_to_be kid ++ iv ++ ct ++ tag ++ tail_bs)
  end.

Fixpoint ep_key_inventory_body (ctx : sdls_ctx) (k_first cnt : nat) : list Z :=
  match cnt with
  | O => []
  | S c' =>
      let st :=
        match get_key ctx (Z.of_nat k_first) with
        | Some ke => ke_state ke
        | None => KEY_EMPTY
        end in
      u16_to_be (Z.of_nat k_first) ++ [st] ++ ep_key_inventory_body ctx (S k_first) c'
  end.

Definition ep_key_mgmt (ctx : sdls_ctx) (pid : Z) (data : list Z) : Z * sdls_ctx * list Z :=
  if pid =? PID_OTAR then ep_otar ctx data
  else if (pid =? PID_KEY_ACTIVATION) || (pid =? PID_KEY_DEACTIVATION) || (pid =? PID_KEY_DESTRUCTION) then
    if Nat.eqb (length data) 0 || negb (Nat.eqb (length data mod 2) 0) then
      (SDLS_ERR_BAD_EP_PDU, ctx, [])
    else
      let k_cnt := (length data / 2)%nat in
      if (k_cnt <? 1)%nat || (4 <? k_cnt)%nat then (SDLS_ERR_BAD_EP_PDU, ctx, [])
      else
        let kids := parse_u16_list k_cnt data in
        match validate_key_state_op ctx pid kids [] with
        | Some (rc, ctx') => (rc, ctx', [])
        | None => (SDLS_OK, apply_key_state_op ctx pid kids, [])
        end
  else if pid =? PID_KEY_VERIFICATION then
    if Nat.eqb (length data) 0 || negb (Nat.eqb (length data mod 18) 0) then
      (SDLS_ERR_BAD_EP_PDU, ctx, [])
    else
      let k_cnt := (length data / 18)%nat in
      if (k_cnt <? 1)%nat || (4 <? k_cnt)%nat then (SDLS_ERR_BAD_EP_PDU, ctx, [])
      else
        match validate_key_verify_blocks ctx k_cnt data with
        | Some rc => (rc, ctx, [])
        | None =>
            if SDLS_UINT32_MAX - ctx_verify_ctr ctx <? Z.of_nat k_cnt then
              (SDLS_ERR_KEYV_EXHAUSTED, ctx, [])
            else
              let '(ctx', body) := ep_key_verify_seal_loop ctx k_cnt data in
              (SDLS_OK, ctx', ep_pack_reply_hdr SG_KEY_MGMT PID_KEY_VERIFICATION (length body) ++ body)
        end
  else if pid =? PID_KEY_INVENTORY then
    if negb (Nat.eqb (length data) 4) then (SDLS_ERR_BAD_EP_PDU, ctx, [])
    else
      let k_first := be_to_u16 (nth 0 data 0) (nth 1 data 0) in
      let k_last := be_to_u16 (nth 2 data 0) (nth 3 data 0) in
      if (k_last <? k_first) || (SDLS_MAX_KEYS <=? k_last) then (SDLS_ERR_KEY_NOT_FOUND, ctx, [])
      else
        let cnt := Z.to_nat (k_last - k_first + 1) in
        let body := u16_to_be (Z.of_nat cnt) ++ ep_key_inventory_body ctx (Z.to_nat k_first) cnt in
        (SDLS_OK, ctx, ep_pack_reply_hdr SG_KEY_MGMT PID_KEY_INVENTORY (length body) ++ body)
  else (SDLS_ERR_BAD_EP_PDU, ctx, []).

(** * SG_SA_MGMT: Full SA Lifecycle & Query Procedures *)

Definition ep_sa_mgmt (ctx : sdls_ctx) (pid tag_byte : Z) (data : list Z) (control_spi : Z)
  : Z * sdls_ctx * list Z :=
  if (length data <? 2)%nat then (SDLS_ERR_BAD_EP_PDU, ctx, [])
  else
    let spi := be_to_u16 (nth 0 data 0) (nth 1 data 0) in
    match get_sa ctx spi with
    | None =>
        (SDLS_ERR_SA_NOT_FOUND,
         ctx_log_event ctx SDLS_EID_SPI_INVALID spi SDLS_ERR_SA_NOT_FOUND false, [])
    | Some sa =>
        if pid =? PID_CREATE_SA then
          if negb (Nat.eqb (length data) 11) then (SDLS_ERR_BAD_EP_PDU, ctx, [])
          else
            let svc := nth 2 data 0 in
            let dir := nth 3 data 0 in
            let tfvn := nth 4 data 0 in
            let scid := be_to_u16 (nth 5 data 0) (nth 6 data 0) in
            let vcid := nth 7 data 0 in
            let arsnw := be_to_u16 (nth 8 data 0) (nth 9 data 0) in
            let rsvd := nth 10 data 0 in
            if negb (rsvd =? 0) then (SDLS_ERR_INVALID_ARG, ctx, [])
            else
              let '(rc, ctx') := sa_create ctx spi control_spi svc tag_byte (mkGvcid dir tfvn scid vcid) arsnw in
              (rc, ctx', [])
        else if pid =? PID_REKEY_SA then
          if negb (Nat.eqb (length data) 16) then (SDLS_ERR_BAD_EP_PDU, ctx, [])
          else
            let ekid := be_to_u16 (nth 2 data 0) (nth 3 data 0) in
            let iv_prefix := firstn 8 (skipn 4 data) in
            let init_arsn := be_to_u32 (nth 12 data 0) (nth 13 data 0) (nth 14 data 0) (nth 15 data 0) in
            let '(rc, ctx') := sa_rekey ctx spi control_spi tag_byte ekid iv_prefix init_arsn in
            (rc, ctx', [])
        else if pid =? PID_START_SA then
          if negb (Nat.eqb (length data) 6) then (SDLS_ERR_BAD_EP_PDU, ctx, [])
          else
            let dir := nth 2 data 0 in
            let tfvn := nth 3 data 0 in
            let packed := be_to_u16 (nth 4 data 0) (nth 5 data 0) in
            let scid := Z.land (Z.shiftr packed 6) 0x3FF in
            let vcid := Z.land packed 0x3F in
            let '(rc, ctx') := sa_start ctx spi control_spi tag_byte (mkGvcid dir tfvn scid vcid) in
            (rc, ctx', [])
        else if pid =? PID_STOP_SA then
          if negb (Nat.eqb (length data) 2) then (SDLS_ERR_BAD_EP_PDU, ctx, [])
          else
            let '(rc, ctx') := sa_stop ctx spi control_spi tag_byte in
            (rc, ctx', [])
        else if pid =? PID_EXPIRE_SA then
          if negb (Nat.eqb (length data) 2) then (SDLS_ERR_BAD_EP_PDU, ctx, [])
          else
            let '(rc, ctx') := sa_expire ctx spi control_spi tag_byte in
            (rc, ctx', [])
        else if pid =? PID_DELETE_SA then
          if negb (Nat.eqb (length data) 2) then (SDLS_ERR_BAD_EP_PDU, ctx, [])
          else
            let '(rc, ctx') := sa_delete ctx spi control_spi tag_byte in
            (rc, ctx', [])
        else if pid =? PID_SET_ARSN then
          if negb (Nat.eqb (length data) 6) then (SDLS_ERR_BAD_EP_PDU, ctx, [])
          else
            let new_arsn := be_to_u32 (nth 2 data 0) (nth 3 data 0) (nth 4 data 0) (nth 5 data 0) in
            let '(rc, ctx') := sa_set_arsn ctx spi control_spi tag_byte new_arsn in
            (rc, ctx', [])
        else if pid =? PID_SET_ARSNW then
          if negb (Nat.eqb (length data) 4) then (SDLS_ERR_BAD_EP_PDU, ctx, [])
          else
            let new_w := be_to_u16 (nth 2 data 0) (nth 3 data 0) in
            let '(rc, ctx') := sa_set_arsnw ctx spi control_spi tag_byte new_w in
            (rc, ctx', [])
        else if pid =? PID_READ_ARSN then
          if negb (Nat.eqb (length data) 2) then (SDLS_ERR_BAD_EP_PDU, ctx, [])
          else if sa_state sa =? SA_NONE then (SDLS_ERR_SA_STATE, ctx, [])
          else
            let body := u16_to_be spi ++ u32_to_be (sa_arsn sa) in
            (SDLS_OK, ctx, ep_pack_reply_hdr SG_SA_MGMT PID_READ_ARSN (length body) ++ body)
        else if pid =? PID_SA_STATUS then
          if negb (Nat.eqb (length data) 2) then (SDLS_ERR_BAD_EP_PDU, ctx, [])
          else
            let body := u16_to_be spi ++ [sa_state sa; sa_lpid sa] in
            (SDLS_OK, ctx, ep_pack_reply_hdr SG_SA_MGMT PID_SA_STATUS (length body) ++ body)
        else (SDLS_ERR_BAD_EP_PDU, ctx, [])
    end.

(** * SG_SEC_MON_CTRL: Security Monitoring & Control Procedures *)

Definition self_test_expected_tag : list Z :=
  [0x53; 0x0f; 0x8a; 0xfb; 0xc7; 0x45; 0x36; 0xb9;
   0xa9; 0x63; 0xb4; 0xf1; 0xc4; 0xcb; 0x73; 0x8b].

Definition encode_log_entries (entries : list sdls_log_entry) : list Z :=
  flat_map (fun e =>
    [Z.land (le_event_id e) 255] ++
    u16_to_be (le_spi_or_kid e) ++
    u32_to_be (u32_wrap (le_error_code e))) entries.

Definition ep_mc (ctx : sdls_ctx) (pid : Z) (data : list Z) : Z * sdls_ctx * list Z :=
  if negb (Nat.eqb (length data) 0) then (SDLS_ERR_BAD_EP_PDU, ctx, [])
  else if pid =? PID_PING then
    (SDLS_OK, ctx, ep_pack_reply_hdr SG_SEC_MON_CTRL PID_PING 0)
  else if pid =? PID_LOG_STATUS then
    let rem := Z.of_nat (16 - length (ctx_log ctx)) in
    let body := u16_to_be (ctx_total_events ctx) ++ u16_to_be rem in
    (SDLS_OK, ctx, ep_pack_reply_hdr SG_SEC_MON_CTRL PID_LOG_STATUS (length body) ++ body)
  else if pid =? PID_DUMP_LOG then
    let body := encode_log_entries (ctx_log ctx) in
    (SDLS_OK, ctx, ep_pack_reply_hdr SG_SEC_MON_CTRL PID_DUMP_LOG (length body) ++ body)
  else if pid =? PID_ERASE_LOG then
    let ctx' := mkSdlsCtx (ctx_sas ctx) (ctx_keys ctx) [] 0 (ctx_alarm_flag ctx)
                          (ctx_self_test_ok ctx) (ctx_verify_ctr ctx) in
    let body := u16_to_be 0 ++ u16_to_be SDLS_MAX_LOG_ENTRIES in
    (SDLS_OK, ctx', ep_pack_reply_hdr SG_SEC_MON_CTRL PID_ERASE_LOG (length body) ++ body)
  else if pid =? PID_SELF_TEST then
    let '(_, tag) := gcm_seal (bytes_to_aes256_key (repeat 0 32)) (repeat 0 12) [] [] in
    let st := if bytes_eqb tag self_test_expected_tag then SDLS_ST_OK else SDLS_ST_NOK in
    let ctx' := mkSdlsCtx (ctx_sas ctx) (ctx_keys ctx) (ctx_log ctx)
                          (ctx_total_events ctx) (ctx_alarm_flag ctx) st (ctx_verify_ctr ctx) in
    (SDLS_OK, ctx', ep_pack_reply_hdr SG_SEC_MON_CTRL PID_SELF_TEST 1 ++ [st])
  else if pid =? PID_ALARM_FLAG then
    let ctx' := mkSdlsCtx (ctx_sas ctx) (ctx_keys ctx) (ctx_log ctx)
                          (ctx_total_events ctx) 0 (ctx_self_test_ok ctx) (ctx_verify_ctr ctx) in
    (SDLS_OK, ctx', [])
  else (SDLS_ERR_BAD_EP_PDU, ctx, []).

(** * Top-Level Extended Procedures Dispatcher *)

Definition ep_dispatch (ctx : sdls_ctx) (pdu : list Z) (control_spi : Z)
  : Z * sdls_ctx * list Z :=
  if (length pdu <? 4)%nat || (256 <? length pdu)%nat then (SDLS_ERR_BAD_EP_PDU, ctx, [])
  else
    match ep_unpack_hdr (firstn 4 pdu) with
    | None => (SDLS_ERR_BAD_EP_PDU, ctx, [])
    | Some hdr =>
        if negb ((ep_pdu_type hdr =? SDLS_PDU_TYPE_CMD) &&
                 (ep_user_flag hdr =? SDLS_PDU_USER_CCSDS) &&
                 (ep_reserved hdr =? 0)) then
          (SDLS_ERR_BAD_EP_PDU, ctx, [])
        else if negb (Z.land (ep_pdu_len_bits hdr) 7 =? 0) then
          (SDLS_ERR_BAD_EP_PDU, ctx, [])
        else
          let data_len := Z.to_nat (ep_pdu_len_bits hdr / 8) in
          if negb (Nat.eqb (4 + data_len) (length pdu)) then
            (SDLS_ERR_BAD_EP_PDU, ctx, [])
          else
            let data := skipn 4 pdu in
            let tag_byte := ep_tag_byte hdr in
            if ep_sg hdr =? SG_KEY_MGMT then ep_key_mgmt ctx (ep_pid hdr) data
            else if ep_sg hdr =? SG_SA_MGMT then ep_sa_mgmt ctx (ep_pid hdr) tag_byte data control_spi
            else if ep_sg hdr =? SG_SEC_MON_CTRL then ep_mc ctx (ep_pid hdr) data
            else (SDLS_ERR_BAD_EP_PDU, ctx, [])
    end.

(** * Headline Universal Theorems for SDLS-EP *)

(** Headline Theorem: OTAR succeeds ONLY when mkid refers to an ACTIVE MASTER key. *)
Theorem otar_requires_master_active_key : forall ctx data ctx' reply,
  ep_otar ctx data = (SDLS_OK, ctx', reply) ->
  let mkid := be_to_u16 (nth 0 data 0) (nth 1 data 0) in
  exists mk, get_key ctx mkid = Some mk /\
             ke_type mk = KEY_TYPE_MASTER /\
             ke_state mk = KEY_ACTIVE.
Proof.
  intros ctx data ctx' reply H.
  unfold ep_otar in H.
  destruct (length data <? 64)%nat; [contra_rc H |].
  destruct (negb (Nat.eqb ((length data - 30) mod 34) 0)); [contra_rc H |].
  destruct (((length data - 30) / 34 <? 1)%nat || (4 <? (length data - 30) / 34)%nat); [contra_rc H |].
  destruct (get_key ctx (be_to_u16 (nth 0 data 0) (nth 1 data 0))) as [mk |] eqn:Hmk; [| contra_rc H].
  destruct (negb (ke_type mk =? KEY_TYPE_MASTER)) eqn:Htype; [contra_rc H |].
  destruct (negb (ke_state mk =? KEY_ACTIVE)) eqn:Hstate; [contra_rc H |].
  apply negb_false_iff, Z.eqb_eq in Htype.
  apply negb_false_iff, Z.eqb_eq in Hstate.
  exists mk. repeat split; assumption.
Qed.

Lemma parse_otar_blocks_err_neq_ok : forall ctx k pt seen rc eid bad,
  parse_otar_blocks ctx k pt seen = inl (rc, eid, bad) -> rc <> SDLS_OK.
Proof.
  intros ctx k. induction k as [| k' IH]; intros pt seen rc eid bad Hp; simpl in Hp; [discriminate |].
  destruct (get_key ctx _) as [ke |];
    [| inversion Hp; unfold SDLS_ERR_KEY_NOT_FOUND, SDLS_OK; lia].
  destruct (existsb _ seen);
    [inversion Hp; unfold SDLS_ERR_KEY_NOT_FOUND, SDLS_OK; lia |].
  destruct (negb (ke_type ke =? KEY_TYPE_SESSION));
    [inversion Hp; unfold SDLS_ERR_KEY_TYPE, SDLS_OK; lia |].
  destruct ((ke_state ke =? KEY_ACTIVE) || key_in_use ctx _);
    [inversion Hp; unfold SDLS_ERR_KEY_STATE, SDLS_OK; lia |].
  destruct (parse_otar_blocks ctx k' _ _) as [[[r0 e0] b0] |] eqn:Hr;
    [inversion Hp; subst; exact (IH _ _ _ _ _ Hr) | discriminate].
Qed.

Lemma parse_otar_blocks_props : forall ctx k pt seen blocks,
  length pt = (k * 34)%nat ->
  parse_otar_blocks ctx k pt seen = inr blocks ->
  (forall ekid kval, In (ekid, kval) blocks ->
    ~ In ekid seen /\
    (exists ke, get_key ctx ekid = Some ke /\
                ke_type ke = KEY_TYPE_SESSION /\
                ke_state ke <> KEY_ACTIVE /\
                key_in_use ctx ekid = false) /\
    length kval = 32%nat) /\
  NoDup (map fst blocks).
Proof.
  intros ctx k. induction k as [| k' IH]; intros pt seen blocks Hlen Hp.
  - simpl in Hp. inversion Hp; subst. split; [intros ? ? Hin; inversion Hin | constructor].
  - cbn [parse_otar_blocks] in Hp. cbv zeta in Hp.
    set (ekid := be_to_u16 (nth 0 pt 0) (nth 1 pt 0)) in *.
    set (kval := firstn 32 (skipn 2 pt)) in *.
    set (rest := skipn 34 pt) in *.
    destruct (get_key ctx ekid) as [ke |] eqn:Hke; [| discriminate].
    destruct (existsb (Z.eqb ekid) seen) eqn:Hseen; [discriminate |].
    destruct (negb (ke_type ke =? KEY_TYPE_SESSION)) eqn:Htype; [discriminate |].
    destruct ((ke_state ke =? KEY_ACTIVE) || key_in_use ctx ekid) eqn:Hact; [discriminate |].
    destruct (parse_otar_blocks ctx k' rest (ekid :: seen)) as [err | pairs] eqn:Hrec; [discriminate |].
    inversion Hp; subst; clear Hp.
    apply negb_false_iff, Z.eqb_eq in Htype.
    rewrite orb_false_iff, Z.eqb_neq in Hact. destruct Hact as [Hnotact Hnotuse].
    assert (Hrest_len : length rest = (k' * 34)%nat) by (unfold rest; rewrite length_skipn, Hlen; lia).
    destruct (IH rest (ekid :: seen) pairs Hrest_len Hrec) as [Hpairs Hnodup].
    assert (Hkval_len : length kval = 32%nat) by (unfold kval; rewrite length_firstn, length_skipn, Hlen; lia).
    assert (Hnotin_seen : ~ In ekid seen).
    { intro Hin. assert (Htr : existsb (Z.eqb ekid) seen = true).
      { apply existsb_exists. exists ekid; split; [exact Hin | apply Z.eqb_refl]. }
      rewrite Htr in Hseen; discriminate. }
    split.
    + intros ek kv [Heq | Hin].
      * inversion Heq; subst. split; [exact Hnotin_seen | split; [exists ke; repeat split; assumption | exact Hkval_len]].
      * destruct (Hpairs ek kv Hin) as [Hns [Hex Hkl]].
        split; [intro H'; apply Hns; right; exact H' | split; [exact Hex | exact Hkl]].
    + simpl. constructor; [| exact Hnodup].
      intro Hin_map. apply in_map_iff in Hin_map as [[ek kv] [Hfst Hin_p]].
      simpl in Hfst; subst.
      destruct (Hpairs ekid kv Hin_p) as [Hns _]. apply Hns; left; reflexivity.
Qed.

Lemma get_key_set_key_eq : forall ctx kid ke,
  ctx_valid ctx ->
  0 <= kid < SDLS_MAX_KEYS ->
  get_key (set_key ctx kid ke) kid = Some ke.
Proof.
  intros ctx kid ke [_ [Hlk _]] Hkid.
  unfold get_key, set_key; simpl.
  replace ((0 <=? kid) && (kid <? SDLS_MAX_KEYS)) with true
    by (symmetry; rewrite andb_true_iff, Z.leb_le, Z.ltb_lt; exact Hkid).
  apply nth_error_list_set_eq. rewrite Hlk. unfold SDLS_MAX_KEYS in *; lia.
Qed.

Lemma get_key_set_key_neq : forall ctx kid1 kid2 ke,
  0 <= kid1 < SDLS_MAX_KEYS ->
  0 <= kid2 < SDLS_MAX_KEYS ->
  kid1 <> kid2 ->
  get_key (set_key ctx kid1 ke) kid2 = get_key ctx kid2.
Proof.
  intros ctx kid1 kid2 ke H1 H2 Hne.
  unfold get_key, set_key; simpl.
  replace ((0 <=? kid2) && (kid2 <? SDLS_MAX_KEYS)) with true
    by (symmetry; rewrite andb_true_iff, Z.leb_le, Z.ltb_lt; exact H2).
  apply nth_error_list_set_neq. lia.
Qed.

Lemma set_key_preserves_ctx_valid_unused : forall ctx kid ke',
  ctx_valid ctx ->
  0 <= kid < SDLS_MAX_KEYS ->
  valid_key_entry (Z.to_nat kid) ke' ->
  key_in_use ctx kid = false ->
  ctx_valid (set_key ctx kid ke').
Proof.
  intros ctx kid ke'
    [Hls [Hlk [Hsa [Hke [Huniq [Hkb [Hiv [Hll [Htot [Hal [Hst Hvc]]]]]]]]]]]
    Hkid Hvalid' Hnu.
  unfold ctx_valid, set_key.
  cbn [ctx_sas ctx_keys ctx_log ctx_total_events ctx_alarm_flag ctx_self_test_ok ctx_verify_ctr].
  split; [exact Hls | split; [rewrite list_set_length; exact Hlk | split; [exact Hsa |]]].
  split.
  - intros i ke Hnth.
    destruct (Nat.eq_dec i (Z.to_nat kid)) as [-> | Hneq].
    + rewrite nth_error_list_set_eq in Hnth by (rewrite Hlk; unfold SDLS_MAX_KEYS in *; lia).
      inversion Hnth; subst. exact Hvalid'.
    + rewrite nth_error_list_set_neq in Hnth by lia.
      apply Hke; exact Hnth.
  - split; [exact Huniq |].
    split.
    + intros i s Hnth Hnc.
      pose proof (Hsa i s Hnth) as [_ [_ [_ [_ [Hek_b _]]]]].
      assert (Hnot_kid : sa_uses_key s -> sa_ekid s <> kid).
      { intros Hu Heq.
        assert (Htr : key_in_use ctx kid = true)
          by (apply key_in_use_spec; exists s; split; [apply (nth_error_In _ _ _ _ Hnth) | split; [exact Hu | exact Heq]]).
        rewrite Htr in Hnu; discriminate. }
      destruct (Hkb i s Hnth Hnc) as [Hop Hky].
      split; intro Hst_s.
      * assert (Hneq : Z.to_nat (sa_ekid s) <> Z.to_nat kid).
        { assert (Hne : sa_ekid s <> kid) by (apply Hnot_kid; unfold sa_uses_key; split; [right; exact Hst_s | exact Hnc]). lia. }
        destruct (Hop Hst_s) as [ke0 [Hn0 Hr0]].
        exists ke0; rewrite nth_error_list_set_neq by lia; split; [exact Hn0 | exact Hr0].
      * assert (Hneq : Z.to_nat (sa_ekid s) <> Z.to_nat kid).
        { assert (Hne : sa_ekid s <> kid) by (apply Hnot_kid; unfold sa_uses_key; split; [left; exact Hst_s | exact Hnc]). lia. }
        destruct (Hky Hst_s) as [ke0 [Hn0 Hr0]].
        exists ke0; rewrite nth_error_list_set_neq by lia; split; [exact Hn0 | exact Hr0].
    + split; [exact Hiv | split; [exact Hll | split; [exact Htot | split; [exact Hal | split; [exact Hst | exact Hvc]]]]].
Qed.

Lemma set_key_preserves_ctx_valid_activate : forall ctx kid ke',
  ctx_valid ctx ->
  0 <= kid < SDLS_MAX_KEYS ->
  valid_key_entry (Z.to_nat kid) ke' ->
  ke_type ke' = KEY_TYPE_SESSION ->
  ke_state ke' = KEY_ACTIVE ->
  ctx_valid (set_key ctx kid ke').
Proof.
  intros ctx kid ke'
    [Hls [Hlk [Hsa [Hke [Huniq [Hkb [Hiv [Hll [Htot [Hal [Hst Hvc]]]]]]]]]]]
    Hkid Hvalid' Hkt Hks.
  unfold ctx_valid, set_key.
  cbn [ctx_sas ctx_keys ctx_log ctx_total_events ctx_alarm_flag ctx_self_test_ok ctx_verify_ctr].
  split; [exact Hls | split; [rewrite list_set_length; exact Hlk | split; [exact Hsa |]]].
  split.
  - intros i ke Hnth.
    destruct (Nat.eq_dec i (Z.to_nat kid)) as [-> | Hneq].
    + rewrite nth_error_list_set_eq in Hnth by (rewrite Hlk; unfold SDLS_MAX_KEYS in *; lia).
      inversion Hnth; subst. exact Hvalid'.
    + rewrite nth_error_list_set_neq in Hnth by lia.
      apply Hke; exact Hnth.
  - split; [exact Huniq |].
    split.
    + intros i s Hnth Hnc.
      destruct (Nat.eq_dec (Z.to_nat (sa_ekid s)) (Z.to_nat kid)) as [Heq | Hneq].
      * split; intros _; exists ke'; rewrite Heq, nth_error_list_set_eq by (rewrite Hlk; unfold SDLS_MAX_KEYS in *; lia).
        -- split; [reflexivity | split; [exact Hkt | exact Hks]].
        -- split; [reflexivity | split; [exact Hkt | right; exact Hks]].
      * destruct (Hkb i s Hnth Hnc) as [Hop Hky].
        split; intro Hst_s.
        -- destruct (Hop Hst_s) as [ke0 [Hn0 Hr0]].
           exists ke0; rewrite nth_error_list_set_neq by lia; split; [exact Hn0 | exact Hr0].
        -- destruct (Hky Hst_s) as [ke0 [Hn0 Hr0]].
           exists ke0; rewrite nth_error_list_set_neq by lia; split; [exact Hn0 | exact Hr0].
    + split; [exact Hiv | split; [exact Hll | split; [exact Htot | split; [exact Hal | split; [exact Hst | exact Hvc]]]]].
Qed.

Lemma apply_otar_blocks_preserves_valid : forall blocks ctx,
  ctx_valid ctx ->
  (forall ek kv, In (ek, kv) blocks -> length kv = 32%nat /\ key_in_use ctx ek = false) ->
  ctx_valid (apply_otar_blocks ctx blocks).
Proof.
  induction blocks as [| [ek kv] rest IH]; intros ctx Hval Hprops; simpl; [exact Hval |].
  destruct (Hprops ek kv ltac:(left; reflexivity)) as [Hlen0 Hnu0].
  assert (Hval1 : ctx_valid (match get_key ctx ek with
                             | Some ke => set_key ctx ek (mkKeyEntry (ke_kid ke) KEY_PREACTIVE (ke_type ke) (map (fun b => Z.land b 255) kv))
                             | None => ctx
                             end)).
  { destruct (get_key ctx ek) as [ke |] eqn:Hget; [| exact Hval].
    apply get_key_some_bounds in Hget as [Hek Hnth].
    pose proof Hval as Hval_copy.
    destruct Hval as [_ [_ [_ [Hke _]]]].
    pose proof (Hke (Z.to_nat ek) ke Hnth) as [Hkid [_ [Hkt _]]].
    apply set_key_preserves_ctx_valid_unused; [exact Hval_copy | exact Hek | | exact Hnu0].
    unfold valid_key_entry; simpl; unfold KEY_PREACTIVE, KEY_EMPTY.
    split; [exact Hkid | split; [lia | split; [exact Hkt | split; [rewrite length_map; exact Hlen0 | apply Forall_map; apply Forall_forall; intros b _; apply sdls_land_255_bound]]]]. }
  apply IH; [exact Hval1 |].
  intros ek' kv' Hin.
  destruct (Hprops ek' kv' ltac:(right; exact Hin)) as [Hlen' Hnu'].
  split; [exact Hlen' |].
  destruct (get_key ctx ek); [unfold key_in_use, set_key; simpl; exact Hnu' | exact Hnu'].
Qed.

Lemma apply_otar_blocks_get_key_notin : forall blocks ctx ek,
  ctx_valid ctx ->
  0 <= ek < SDLS_MAX_KEYS ->
  ~ In ek (map fst blocks) ->
  (forall ek0 kv0, In (ek0, kv0) blocks -> length kv0 = 32%nat /\ key_in_use ctx ek0 = false) ->
  get_key (apply_otar_blocks ctx blocks) ek = get_key ctx ek.
Proof.
  induction blocks as [| [ek0 kv0] rest IH]; intros ctx ek Hval Hek Hnotin Hprops; simpl in *; [reflexivity |].
  assert (Hne : ek0 <> ek) by (intro Heq; apply Hnotin; left; exact Heq).
  assert (Hni : ~ In ek (map fst rest)) by (intro Hin; apply Hnotin; right; exact Hin).
  destruct (Hprops ek0 kv0 ltac:(left; reflexivity)) as [Hlen0 Hnu0].
  assert (Hval1 : ctx_valid (match get_key ctx ek0 with
                             | Some ke => set_key ctx ek0 (mkKeyEntry (ke_kid ke) KEY_PREACTIVE (ke_type ke) (map (fun b => Z.land b 255) kv0))
                             | None => ctx
                             end)).
  { destruct (get_key ctx ek0) as [ke |] eqn:Hget; [| exact Hval].
    apply get_key_some_bounds in Hget as [Hek0 Hnth0].
    pose proof Hval as Hval_copy.
    destruct Hval as [_ [_ [_ [Hke _]]]].
    pose proof (Hke (Z.to_nat ek0) ke Hnth0) as [Hkid [_ [Hkt _]]].
    apply set_key_preserves_ctx_valid_unused; [exact Hval_copy | exact Hek0 | | exact Hnu0].
    unfold valid_key_entry; simpl; unfold KEY_PREACTIVE, KEY_EMPTY.
    split; [exact Hkid | split; [lia | split; [exact Hkt | split; [rewrite length_map; exact Hlen0 | apply Forall_map; apply Forall_forall; intros b _; apply sdls_land_255_bound]]]]. }
  rewrite (IH _ ek Hval1 Hek Hni).
  - destruct (get_key ctx ek0) as [ke |] eqn:Hget; [| reflexivity].
    apply get_key_some_bounds in Hget as [Hek0 _].
    apply get_key_set_key_neq; assumption.
  - intros ek1 kv1 Hin. destruct (Hprops ek1 kv1 ltac:(right; exact Hin)) as [Hl1 Hn1].
    split; [exact Hl1 | destruct (get_key ctx ek0); [unfold key_in_use, set_key; simpl; exact Hn1 | exact Hn1]].
Qed.

Lemma apply_otar_blocks_installs_preactive : forall blocks ctx ek kv,
  ctx_valid ctx ->
  NoDup (map fst blocks) ->
  (forall ek0 kv0, In (ek0, kv0) blocks ->
    (exists ke, get_key ctx ek0 = Some ke) /\ length kv0 = 32%nat /\ key_in_use ctx ek0 = false) ->
  In (ek, kv) blocks ->
  exists ke', get_key (apply_otar_blocks ctx blocks) ek = Some ke' /\
              ke_state ke' = KEY_PREACTIVE /\
              ke_bytes ke' = map (fun b => Z.land b 255) kv.
Proof.
  induction blocks as [| [ek0 kv0] rest IH]; intros ctx ek kv Hval Hnd Hprops Hin; simpl in *; [contradiction |].
  inversion Hnd as [| ? ? Hnotin Hnd_rest]; subst.
  destruct (Hprops ek0 kv0 ltac:(left; reflexivity)) as [[ke0 Hget0] [Hlen0 Hnu0]].
  rewrite Hget0.
  apply get_key_some_bounds in Hget0 as [Hek0 Hnth0].
  assert (Hval1 : ctx_valid (set_key ctx ek0 (mkKeyEntry (ke_kid ke0) KEY_PREACTIVE (ke_type ke0) (map (fun b => Z.land b 255) kv0)))).
  { pose proof Hval as Hval_copy.
    destruct Hval as [_ [_ [_ [Hke _]]]].
    pose proof (Hke (Z.to_nat ek0) ke0 Hnth0) as [Hkid [_ [Hkt _]]].
    apply set_key_preserves_ctx_valid_unused; [exact Hval_copy | exact Hek0 | | exact Hnu0].
    unfold valid_key_entry; simpl; unfold KEY_PREACTIVE, KEY_EMPTY.
    split; [exact Hkid | split; [lia | split; [exact Hkt | split; [rewrite length_map; exact Hlen0 | apply Forall_map; apply Forall_forall; intros b _; apply sdls_land_255_bound]]]]. }
  destruct Hin as [Heq | Hin_rest].
  - inversion Heq; subst.
    rewrite (apply_otar_blocks_get_key_notin rest _ ek Hval1 Hek0 Hnotin).
    + rewrite (get_key_set_key_eq ctx ek _ Hval Hek0).
      eexists; split; [reflexivity | split; reflexivity].
    + intros a b H. destruct (Hprops a b ltac:(right; exact H)) as [_ [Hla Hna]].
      split; [exact Hla | unfold key_in_use, set_key; simpl; exact Hna].
  - apply (IH _ ek kv Hval1 Hnd_rest); [| exact Hin_rest].
    intros a b Hab.
    destruct (Hprops a b ltac:(right; exact Hab)) as [[kea Hgeta] [Hlena Hna]].
    pose proof (get_key_some_bounds _ _ _ Hgeta) as [Ha _].
    split; [| split; [exact Hlena | unfold key_in_use, set_key; simpl; exact Hna]].
    destruct (Z.eq_dec ek0 a) as [<- | Hne].
    + rewrite (get_key_set_key_eq ctx ek0 _ Hval Hek0). eexists; reflexivity.
    + rewrite (get_key_set_key_neq ctx ek0 a _ Hek0 Ha Hne). exists kea; exact Hgeta.
Qed.

(** Headline Theorem: Successful OTAR installs every decrypted session key into KEY_PREACTIVE. *)
Theorem otar_installs_preactive : forall ctx data ctx' reply,
  ctx_valid ctx ->
  ep_otar ctx data = (SDLS_OK, ctx', reply) ->
  let mkid := be_to_u16 (nth 0 data 0) (nth 1 data 0) in
  let ct_len := (length data - 30)%nat in
  let k_cnt := (ct_len / 34)%nat in
  let iv := firstn 12 (skipn 2 data) in
  let ct := firstn ct_len (skipn 14 data) in
  let tag := skipn (14 + ct_len) data in
  exists mk pt blocks,
    get_key ctx mkid = Some mk /\
    gcm_open (bytes_to_aes256_key (ke_bytes mk)) iv [] ct tag = Some pt /\
    parse_otar_blocks ctx k_cnt pt [] = inr blocks /\
    forall ek kv, In (ek, kv) blocks ->
      exists ke', get_key ctx' ek = Some ke' /\
                  ke_state ke' = KEY_PREACTIVE /\
                  ke_bytes ke' = map (fun b => Z.land b 255) kv.
Proof.
  intros ctx data ctx' reply Hval Hotar.
  unfold ep_otar in Hotar. cbv zeta in Hotar.
  destruct (length data <? 64)%nat eqn:Hlen64; [contra_rc Hotar |].
  set (ct_len := (length data - 30)%nat) in *.
  destruct (negb (Nat.eqb (ct_len mod 34) 0)) eqn:Hmod; [contra_rc Hotar |].
  set (k_cnt := (ct_len / 34)%nat) in *.
  destruct ((k_cnt <? 1)%nat || (4 <? k_cnt)%nat) eqn:Hkrange; [contra_rc Hotar |].
  set (mkid := be_to_u16 (nth 0 data 0) (nth 1 data 0)) in *.
  set (iv := firstn 12 (skipn 2 data)) in *.
  set (ct := firstn ct_len (skipn 14 data)) in *.
  set (tag := skipn (14 + ct_len) data) in *.
  destruct (get_key ctx mkid) as [mk |] eqn:Hmk; [| contra_rc Hotar].
  destruct (negb (ke_type mk =? KEY_TYPE_MASTER)); [contra_rc Hotar |].
  destruct (negb (ke_state mk =? KEY_ACTIVE)); [contra_rc Hotar |].
  destruct (gcm_open (bytes_to_aes256_key (ke_bytes mk)) iv [] ct tag) as [pt |] eqn:Hopen; [| contra_rc Hotar].
  destruct (parse_otar_blocks ctx k_cnt pt []) as [[[rc eid] bad] | blocks] eqn:Hparse.
  - exfalso. pose proof (parse_otar_blocks_err_neq_ok _ _ _ _ _ _ _ Hparse) as Hne.
    inversion Hotar; subst. contradiction.
  - inversion Hotar; subst; clear Hotar.
    exists mk, pt, blocks. repeat split; try assumption.
    assert (Hpt_len : length pt = (k_cnt * 34)%nat).
    { unfold gcm_open in Hopen.
      destruct (Nat.eqb (length iv) 0 || negb (Nat.eqb (length tag) 16)); [discriminate |].
      destruct (bytes_eqb _ tag); [| discriminate].
      inversion Hopen; subst. rewrite gctr_with_rk_length.
      unfold ct. rewrite length_firstn, length_skipn.
      apply Nat.ltb_ge in Hlen64. apply negb_false_iff, Nat.eqb_eq in Hmod.
      pose proof (Nat.div_mod ct_len 34 ltac:(lia)) as Hdm.
      unfold k_cnt. lia. }
    destruct (parse_otar_blocks_props ctx k_cnt pt [] blocks Hpt_len Hparse) as [Hbp Hnd].
    intros ek kv Hin.
    apply (apply_otar_blocks_installs_preactive blocks ctx ek kv Hval Hnd); [| exact Hin].
    intros ek0 kv0 H0. destruct (Hbp ek0 kv0 H0) as [_ [[ke0 [Hg0 [_ [_ Hnu0]]]] Hl0]].
    split; [exists ke0; exact Hg0 | split; [exact Hl0 | exact Hnu0]].
Qed.

(** Headline Theorem (F-09 strengthened): ANY OTAR failure (rc <> SDLS_OK) leaves
 *  ctx_keys untouched, emits empty reply, and raises alarm_flag = 1 on auth failure. *)
Theorem otar_forged_tag_preserves_keyring : forall ctx data rc ctx' reply,
  rc <> SDLS_OK ->
  ep_otar ctx data = (rc, ctx', reply) ->
  reply = [] /\ ctx_keys ctx' = ctx_keys ctx /\
  (rc = SDLS_ERR_AUTH_FAILED -> ctx_alarm_flag ctx' = 1).
Proof.
  intros ctx data rc ctx' reply Hne H.
  unfold ep_otar in H.
  destruct (length data <? 64)%nat;
    [inversion H; subst; repeat split; try reflexivity; intro Heq; unfold SDLS_ERR_BAD_EP_PDU, SDLS_ERR_AUTH_FAILED in Heq; lia |].
  destruct (negb (Nat.eqb ((length data - 30) mod 34) 0));
    [inversion H; subst; repeat split; try reflexivity; intro Heq; unfold SDLS_ERR_BAD_EP_PDU, SDLS_ERR_AUTH_FAILED in Heq; lia |].
  destruct (((length data - 30) / 34 <? 1)%nat || (4 <? (length data - 30) / 34)%nat);
    [inversion H; subst; repeat split; try reflexivity; intro Heq; unfold SDLS_ERR_BAD_EP_PDU, SDLS_ERR_AUTH_FAILED in Heq; lia |].
  destruct (get_key ctx (be_to_u16 (nth 0 data 0) (nth 1 data 0))) as [mk |];
    [| inversion H; subst; repeat split; reflexivity].
  destruct (negb (ke_type mk =? KEY_TYPE_MASTER));
    [inversion H; subst; repeat split; reflexivity |].
  destruct (negb (ke_state mk =? KEY_ACTIVE));
    [inversion H; subst; repeat split; reflexivity |].
  destruct (gcm_open (bytes_to_aes256_key (ke_bytes mk))
                     (firstn 12 (skipn 2 data)) []
                     (firstn (length data - 30) (skipn 14 data))
                     (skipn (14 + (length data - 30)) data)) as [pt |].
  - destruct (parse_otar_blocks ctx ((length data - 30) / 34) pt []) as [[[erc eid] bad] | blocks];
      [inversion H; subst; repeat split; reflexivity | inversion H; subst; contradiction].
  - inversion H; subst. repeat split; reflexivity.
Qed.

(** Headline Theorem (F-03): OTAR cannot overwrite any KEY_ACTIVE or in-use session key. *)
Theorem otar_blocks_active_or_in_use_key : forall ctx data ctx' reply ekid ke,
  ctx_valid ctx ->
  ep_otar ctx data = (SDLS_OK, ctx', reply) ->
  get_key ctx ekid = Some ke ->
  (ke_state ke = KEY_ACTIVE \/ key_in_use ctx ekid = true) ->
  get_key ctx' ekid = Some ke.
Proof.
  intros ctx data ctx' reply ekid ke Hval Hotar Hgk Hguard.
  pose proof (get_key_some_bounds _ _ _ Hgk) as [Hek_b _].
  unfold ep_otar in Hotar. cbv zeta in Hotar.
  destruct (length data <? 64)%nat eqn:H64; [contra_rc Hotar |].
  set (ct_len := (length data - 30)%nat) in *.
  destruct (negb (Nat.eqb (ct_len mod 34) 0)) eqn:Hmod; [contra_rc Hotar |].
  set (k_cnt := (ct_len / 34)%nat) in *.
  destruct ((k_cnt <? 1)%nat || (4 <? k_cnt)%nat); [contra_rc Hotar |].
  set (mkid := be_to_u16 (nth 0 data 0) (nth 1 data 0)) in *.
  set (iv := firstn 12 (skipn 2 data)) in *.
  set (ct := firstn ct_len (skipn 14 data)) in *.
  set (tag := skipn (14 + ct_len) data) in *.
  destruct (get_key ctx mkid) as [mk |]; [| contra_rc Hotar].
  destruct (negb (ke_type mk =? KEY_TYPE_MASTER)); [contra_rc Hotar |].
  destruct (negb (ke_state mk =? KEY_ACTIVE)); [contra_rc Hotar |].
  destruct (gcm_open (bytes_to_aes256_key (ke_bytes mk)) iv [] ct tag) as [pt |] eqn:Hopen; [| contra_rc Hotar].
  destruct (parse_otar_blocks ctx k_cnt pt []) as [[[rc eid] bad] | blocks] eqn:Hp.
  - exfalso. pose proof (parse_otar_blocks_err_neq_ok _ _ _ _ _ _ _ Hp). inversion Hotar; subst; contradiction.
  - inversion Hotar; subst; clear Hotar.
    assert (Hpt_len : length pt = (k_cnt * 34)%nat).
    { unfold gcm_open in Hopen.
      destruct (Nat.eqb (length iv) 0 || negb (Nat.eqb (length tag) 16)); [discriminate |].
      destruct (bytes_eqb _ tag); [| discriminate].
      inversion Hopen; subst. rewrite gctr_with_rk_length.
      unfold ct. rewrite length_firstn, length_skipn.
      apply Nat.ltb_ge in H64. apply negb_false_iff, Nat.eqb_eq in Hmod.
      pose proof (Nat.div_mod ct_len 34 ltac:(lia)). unfold k_cnt, ct_len in *; lia. }
    destruct (parse_otar_blocks_props ctx k_cnt pt [] blocks Hpt_len Hp) as [Hbp _].
    assert (Hnin : ~ In ekid (map fst blocks)).
    { intro Hin. apply in_map_iff in Hin as [[ek kv] [Hfst Hin_b]].
      simpl in Hfst; subst.
      destruct (Hbp ekid kv Hin_b) as [_ [[ke0 [Hg0 [_ [Hna Hnu]]]] _]].
      rewrite Hgk in Hg0. inversion Hg0; subst.
      destruct Hguard as [Ha | Hu]; [contradiction | rewrite Hu in Hnu; discriminate]. }
    rewrite (apply_otar_blocks_get_key_notin blocks ctx ekid Hval Hek_b Hnin).
    + exact Hgk.
    + intros ek0 kv0 H0. destruct (Hbp ek0 kv0 H0) as [_ [[ke0 [_ [_ [_ Hnu0]]]] Hl0]]. split; assumption.
Qed.

(** * Helper Lemmas for Key State Operations (Activation / Deactivation / Destruction) *)

Lemma validate_key_state_op_some_props : forall kids seen pid ctx rc ctx',
  validate_key_state_op ctx pid kids seen = Some (rc, ctx') ->
  rc <> SDLS_OK /\ ctx_keys ctx' = ctx_keys ctx /\ (ctx_valid ctx -> ctx_valid ctx').
Proof.
  induction kids as [| kid rest IH]; intros seen pid ctx rc ctx' Hv; simpl in Hv; [discriminate |].
  destruct (get_key ctx kid) as [ke |];
    [| inversion Hv; subst; split; [unfold SDLS_ERR_KEY_NOT_FOUND, SDLS_OK; lia | split; [reflexivity | intro H; exact H]]].
  destruct (existsb (Z.eqb kid) seen);
    [inversion Hv; subst; split; [unfold SDLS_ERR_INVALID_ARG, SDLS_OK; lia | split; [reflexivity | intro H; exact H]] |].
  destruct (negb (ke_type ke =? KEY_TYPE_SESSION));
    [inversion Hv; subst; split; [unfold SDLS_ERR_KEY_TYPE, SDLS_OK; lia | split; [reflexivity | apply ctx_log_event_preserves_valid]] |].
  destruct ((pid =? PID_KEY_ACTIVATION) && negb (ke_state ke =? KEY_PREACTIVE));
    [inversion Hv; subst; split; [unfold SDLS_ERR_KEY_STATE, SDLS_OK; lia | split; [reflexivity | apply ctx_log_event_preserves_valid]] |].
  destruct ((pid =? PID_KEY_DEACTIVATION) && (negb (ke_state ke =? KEY_ACTIVE) || key_in_use ctx kid));
    [inversion Hv; subst; split; [unfold SDLS_ERR_KEY_STATE, SDLS_OK; lia | split; [reflexivity | apply ctx_log_event_preserves_valid]] |].
  destruct ((pid =? PID_KEY_DESTRUCTION) && (negb ((ke_state ke =? KEY_PREACTIVE) || (ke_state ke =? KEY_DEACTIVATED)) || key_in_use ctx kid));
    [inversion Hv; subst; split; [unfold SDLS_ERR_KEY_STATE, SDLS_OK; lia | split; [reflexivity | apply ctx_log_event_preserves_valid]] |].
  exact (IH (kid :: seen) pid ctx rc ctx' Hv).
Qed.

Lemma validate_key_state_op_none_props : forall kids seen pid ctx,
  validate_key_state_op ctx pid kids seen = None ->
  forall kid, In kid kids ->
    exists ke, get_key ctx kid = Some ke /\
               ke_type ke = KEY_TYPE_SESSION /\
               (pid = PID_KEY_DEACTIVATION -> key_in_use ctx kid = false) /\
               (pid = PID_KEY_DESTRUCTION -> key_in_use ctx kid = false).
Proof.
  induction kids as [| k0 rest IH]; intros seen pid ctx Hv kid Hin; simpl in *; [contradiction |].
  destruct (get_key ctx k0) as [ke |] eqn:Hgk; [| discriminate].
  destruct (existsb (Z.eqb k0) seen); [discriminate |].
  destruct (negb (ke_type ke =? KEY_TYPE_SESSION)) eqn:Hkt; [discriminate |].
  destruct ((pid =? PID_KEY_ACTIVATION) && negb (ke_state ke =? KEY_PREACTIVE)) eqn:Ha; [discriminate |].
  destruct ((pid =? PID_KEY_DEACTIVATION) && (negb (ke_state ke =? KEY_ACTIVE) || key_in_use ctx k0)) eqn:Hd; [discriminate |].
  destruct ((pid =? PID_KEY_DESTRUCTION) && (negb ((ke_state ke =? KEY_PREACTIVE) || (ke_state ke =? KEY_DEACTIVATED)) || key_in_use ctx k0)) eqn:Hx; [discriminate |].
  destruct Hin as [<- | Hin_r].
  - apply negb_false_iff, Z.eqb_eq in Hkt.
    exists ke; repeat split; try assumption.
    + intro Hpid. subst pid. rewrite Z.eqb_refl in Hd. cbn [andb] in Hd.
      rewrite orb_false_iff in Hd; exact (proj2 Hd).
    + intro Hpid. subst pid. rewrite Z.eqb_refl in Hx. cbn [andb] in Hx.
      rewrite orb_false_iff in Hx; exact (proj2 Hx).
  - exact (IH (k0 :: seen) pid ctx Hv kid Hin_r).
Qed.

Lemma validate_key_state_op_rejects_in_use : forall kids seen pid ctx kid,
  (pid = PID_KEY_DEACTIVATION \/ pid = PID_KEY_DESTRUCTION) ->
  In kid kids ->
  key_in_use ctx kid = true ->
  exists rc ctx', validate_key_state_op ctx pid kids seen = Some (rc, ctx') /\
                  rc <> SDLS_OK /\ ctx_keys ctx' = ctx_keys ctx.
Proof.
  intros kids seen pid ctx kid Hpid Hin Hinuse.
  destruct (validate_key_state_op ctx pid kids seen) as [[rc ctx'] |] eqn:Hv.
  - exists rc, ctx'. destruct (validate_key_state_op_some_props _ _ _ _ _ _ Hv) as [Hne [Hks _]].
    repeat split; assumption.
  - exfalso.
    destruct (validate_key_state_op_none_props _ _ _ _ Hv kid Hin) as [ke [_ [_ [Hde Hds]]]].
    destruct Hpid as [Hpid | Hpid]; [specialize (Hde Hpid); rewrite Hde in Hinuse | specialize (Hds Hpid); rewrite Hds in Hinuse]; discriminate.
Qed.

Lemma apply_key_state_op_preserves_valid : forall kids pid ctx,
  ctx_valid ctx ->
  (pid = PID_KEY_ACTIVATION \/ pid = PID_KEY_DEACTIVATION \/ pid = PID_KEY_DESTRUCTION) ->
  (forall kid, In kid kids ->
     (pid = PID_KEY_ACTIVATION -> exists ke, get_key ctx kid = Some ke /\ ke_type ke = KEY_TYPE_SESSION) /\
     (pid = PID_KEY_DEACTIVATION -> key_in_use ctx kid = false) /\
     (pid = PID_KEY_DESTRUCTION -> key_in_use ctx kid = false)) ->
  ctx_valid (apply_key_state_op ctx pid kids).
Proof.
  induction kids as [| kid rest IH]; intros pid ctx Hval Hpid Hprops; simpl; [exact Hval |].
  destruct (Hprops kid ltac:(left; reflexivity)) as [Hact [Hde Hds]].
  assert (Hval1 : ctx_valid (match get_key ctx kid with
                             | None => ctx
                             | Some ke =>
                                 set_key ctx kid
                                   (if pid =? PID_KEY_ACTIVATION then mkKeyEntry (ke_kid ke) KEY_ACTIVE (ke_type ke) (ke_bytes ke)
                                    else if pid =? PID_KEY_DEACTIVATION then mkKeyEntry (ke_kid ke) KEY_DEACTIVATED (ke_type ke) (ke_bytes ke)
                                    else mkKeyEntry (ke_kid ke) KEY_DESTROYED (ke_type ke) (repeat 0 32))
                             end)).
  { destruct (get_key ctx kid) as [ke |] eqn:Hget; [| exact Hval].
    apply get_key_some_bounds in Hget as [Hkid Hnth].
    pose proof Hval as Hval_copy.
    destruct Hval as [_ [_ [_ [Hke _]]]].
    pose proof (Hke (Z.to_nat kid) ke Hnth) as [Hkid_eq [_ [Hkt [Hbl Hbv]]]].
    destruct Hpid as [-> | [-> | ->]].
    - cbn [Z.eqb Pos.eqb].
      destruct (Hact eq_refl) as [ke0 [Hg0 Hkt0]].
      inversion Hg0; subst.
      apply set_key_preserves_ctx_valid_activate; [exact Hval_copy | exact Hkid | | exact Hkt0 | reflexivity].
      unfold valid_key_entry, KEY_ACTIVE, KEY_EMPTY; simpl.
      split; [exact Hkid_eq | split; [lia | split; [exact Hkt | split; [exact Hbl | exact Hbv]]]].
    - cbn [Z.eqb Pos.eqb].
      apply set_key_preserves_ctx_valid_unused; [exact Hval_copy | exact Hkid | | exact (Hde eq_refl)].
      unfold valid_key_entry, KEY_DEACTIVATED, KEY_EMPTY; simpl.
      split; [exact Hkid_eq | split; [lia | split; [exact Hkt | split; [exact Hbl | exact Hbv]]]].
    - cbn [Z.eqb Pos.eqb].
      apply set_key_preserves_ctx_valid_unused; [exact Hval_copy | exact Hkid | | exact (Hds eq_refl)].
      unfold valid_key_entry, KEY_DESTROYED, KEY_EMPTY; simpl.
      split; [exact Hkid_eq | split; [lia | split; [exact Hkt | split; [reflexivity | repeat constructor; unfold valid_byte_z; lia]]]]. }
  apply IH; [exact Hval1 | exact Hpid |].
  intros kid' Hin'.
  destruct (Hprops kid' ltac:(right; exact Hin')) as [Ha' [Hde' Hds']].
  split; [| split].
  - intro Hp. destruct (Ha' Hp) as [ke' [Hg' Hkt']].
    destruct (get_key ctx kid) as [ke0 |] eqn:Hg0; [| exists ke'; split; assumption].
    apply get_key_some_bounds in Hg0 as [Hkid0 Hnth0].
    pose proof (get_key_some_bounds _ _ _ Hg') as [Hkid' Hnth'].
    destruct (Z.eq_dec kid kid') as [<- | Hne].
    + rewrite (get_key_set_key_eq ctx kid _ Hval Hkid0).
      eexists; split; [reflexivity |].
      rewrite Hnth0 in Hnth'; inversion Hnth'; subst.
      cbn [Z.eqb Pos.eqb]; simpl; exact Hkt'.
    + rewrite (get_key_set_key_neq ctx kid kid' _ Hkid0 Hkid' Hne). exists ke'; split; assumption.
  - intro Hp. destruct (get_key ctx kid); [unfold key_in_use, set_key; simpl; exact (Hde' Hp) | exact (Hde' Hp)].
  - intro Hp. destruct (get_key ctx kid); [unfold key_in_use, set_key; simpl; exact (Hds' Hp) | exact (Hds' Hp)].
Qed.

(** Headline Theorem (F-09): Deactivating any key bound to an SA_KEYED or SA_OPERATIONAL
 *  non-CLEAR SA is rejected directly by ep_dispatch and leaves ctx_keys untouched. *)
Theorem key_deactivate_blocks_in_use : forall ctx pdu control_spi hdr spi sa kid rc ctx' reply,
  nth_error (ctx_sas ctx) spi = Some sa ->
  sa_uses_key sa ->
  sa_ekid sa = kid ->
  ep_unpack_hdr (firstn 4 pdu) = Some hdr ->
  ep_sg hdr = SG_KEY_MGMT ->
  ep_pid hdr = PID_KEY_DEACTIVATION ->
  In kid (parse_u16_list (length (skipn 4 pdu) / 2) (skipn 4 pdu)) ->
  ep_dispatch ctx pdu control_spi = (rc, ctx', reply) ->
  rc <> SDLS_OK /\ reply = [] /\ ctx_keys ctx' = ctx_keys ctx.
Proof.
  intros ctx pdu control_spi hdr spi sa kid rc ctx' reply Hsa Hu Hek Hhdr Hsg Hpid Hin Hdisp.
  assert (Hinuse : key_in_use ctx kid = true).
  { apply key_in_use_spec. exists sa; split; [apply (nth_error_In _ _ _ _ Hsa) | split; [exact Hu | exact Hek]]. }
  unfold ep_dispatch in Hdisp.
  destruct ((length pdu <? 4)%nat || (256 <? length pdu)%nat);
    [inversion Hdisp; subst; repeat split; try reflexivity; unfold SDLS_ERR_BAD_EP_PDU, SDLS_OK; lia |].
  rewrite Hhdr in Hdisp.
  destruct (negb ((ep_pdu_type hdr =? SDLS_PDU_TYPE_CMD) &&
                  (ep_user_flag hdr =? SDLS_PDU_USER_CCSDS) &&
                  (ep_reserved hdr =? 0)));
    [inversion Hdisp; subst; repeat split; try reflexivity; unfold SDLS_ERR_BAD_EP_PDU, SDLS_OK; lia |].
  destruct (negb (Z.land (ep_pdu_len_bits hdr) 7 =? 0));
    [inversion Hdisp; subst; repeat split; try reflexivity; unfold SDLS_ERR_BAD_EP_PDU, SDLS_OK; lia |].
  destruct (negb (Nat.eqb (4 + Z.to_nat (ep_pdu_len_bits hdr / 8)) (length pdu)));
    [inversion Hdisp; subst; repeat split; try reflexivity; unfold SDLS_ERR_BAD_EP_PDU, SDLS_OK; lia |].
  rewrite Hsg, Hpid in Hdisp.
  cbn [Z.eqb Pos.eqb] in Hdisp. unfold ep_key_mgmt in Hdisp. cbn [Z.eqb Pos.eqb orb] in Hdisp.
  destruct (Nat.eqb (length (skipn 4 pdu)) 0 || negb (Nat.eqb (length (skipn 4 pdu) mod 2) 0));
    [inversion Hdisp; subst; repeat split; try reflexivity; unfold SDLS_ERR_BAD_EP_PDU, SDLS_OK; lia |].
  destruct ((length (skipn 4 pdu) / 2 <? 1)%nat || (4 <? length (skipn 4 pdu) / 2)%nat);
    [inversion Hdisp; subst; repeat split; try reflexivity; unfold SDLS_ERR_BAD_EP_PDU, SDLS_OK; lia |].
  destruct (validate_key_state_op_rejects_in_use _ [] PID_KEY_DEACTIVATION ctx kid ltac:(left; reflexivity) Hin Hinuse)
    as [vrc [vctx [Hv [Hvne Hvks]]]].
  rewrite Hv in Hdisp. inversion Hdisp; subst.
  repeat split; assumption || reflexivity.
Qed.

(** Headline Theorem (F-09): Destroying any key bound to an SA_KEYED or SA_OPERATIONAL
 *  non-CLEAR SA is rejected directly by ep_dispatch and leaves ctx_keys untouched. *)
Theorem key_destroy_blocks_in_use : forall ctx pdu control_spi hdr spi sa kid rc ctx' reply,
  nth_error (ctx_sas ctx) spi = Some sa ->
  sa_uses_key sa ->
  sa_ekid sa = kid ->
  ep_unpack_hdr (firstn 4 pdu) = Some hdr ->
  ep_sg hdr = SG_KEY_MGMT ->
  ep_pid hdr = PID_KEY_DESTRUCTION ->
  In kid (parse_u16_list (length (skipn 4 pdu) / 2) (skipn 4 pdu)) ->
  ep_dispatch ctx pdu control_spi = (rc, ctx', reply) ->
  rc <> SDLS_OK /\ reply = [] /\ ctx_keys ctx' = ctx_keys ctx.
Proof.
  intros ctx pdu control_spi hdr spi sa kid rc ctx' reply Hsa Hu Hek Hhdr Hsg Hpid Hin Hdisp.
  assert (Hinuse : key_in_use ctx kid = true).
  { apply key_in_use_spec. exists sa; split; [apply (nth_error_In _ _ _ _ Hsa) | split; [exact Hu | exact Hek]]. }
  unfold ep_dispatch in Hdisp.
  destruct ((length pdu <? 4)%nat || (256 <? length pdu)%nat);
    [inversion Hdisp; subst; repeat split; try reflexivity; unfold SDLS_ERR_BAD_EP_PDU, SDLS_OK; lia |].
  rewrite Hhdr in Hdisp.
  destruct (negb ((ep_pdu_type hdr =? SDLS_PDU_TYPE_CMD) &&
                  (ep_user_flag hdr =? SDLS_PDU_USER_CCSDS) &&
                  (ep_reserved hdr =? 0)));
    [inversion Hdisp; subst; repeat split; try reflexivity; unfold SDLS_ERR_BAD_EP_PDU, SDLS_OK; lia |].
  destruct (negb (Z.land (ep_pdu_len_bits hdr) 7 =? 0));
    [inversion Hdisp; subst; repeat split; try reflexivity; unfold SDLS_ERR_BAD_EP_PDU, SDLS_OK; lia |].
  destruct (negb (Nat.eqb (4 + Z.to_nat (ep_pdu_len_bits hdr / 8)) (length pdu)));
    [inversion Hdisp; subst; repeat split; try reflexivity; unfold SDLS_ERR_BAD_EP_PDU, SDLS_OK; lia |].
  rewrite Hsg, Hpid in Hdisp.
  cbn [Z.eqb Pos.eqb] in Hdisp. unfold ep_key_mgmt in Hdisp. cbn [Z.eqb Pos.eqb orb] in Hdisp.
  destruct (Nat.eqb (length (skipn 4 pdu)) 0 || negb (Nat.eqb (length (skipn 4 pdu) mod 2) 0));
    [inversion Hdisp; subst; repeat split; try reflexivity; unfold SDLS_ERR_BAD_EP_PDU, SDLS_OK; lia |].
  destruct ((length (skipn 4 pdu) / 2 <? 1)%nat || (4 <? length (skipn 4 pdu) / 2)%nat);
    [inversion Hdisp; subst; repeat split; try reflexivity; unfold SDLS_ERR_BAD_EP_PDU, SDLS_OK; lia |].
  destruct (validate_key_state_op_rejects_in_use _ [] PID_KEY_DESTRUCTION ctx kid ltac:(right; reflexivity) Hin Hinuse)
    as [vrc [vctx [Hv [Hvne Hvks]]]].
  rewrite Hv in Hdisp. inversion Hdisp; subst.
  repeat split; assumption || reflexivity.
Qed.

(** * Helper Lemmas & Theorem for F-01 Key Verification Monotonicity *)

Lemma ep_key_verify_seal_loop_props : forall k ctx data ctx' body,
  ctx_valid ctx ->
  ctx_verify_ctr ctx + Z.of_nat k <= SDLS_UINT32_MAX ->
  ep_key_verify_seal_loop ctx k data = (ctx', body) ->
  ctx_valid ctx' /\
  ctx_verify_ctr ctx' = ctx_verify_ctr ctx + Z.of_nat k /\
  ctx_sas ctx' = ctx_sas ctx /\
  ctx_keys ctx' = ctx_keys ctx.
Proof.
  induction k as [| k' IH]; intros ctx data ctx' body Hval Hbd Hloop; cbn [ep_key_verify_seal_loop] in Hloop.
  - inversion Hloop; subst. split; [exact Hval | split; [lia | split; reflexivity]].
  - cbv zeta in Hloop.
    destruct (gcm_seal _ _ _ _) as [ct tag].
    destruct (ep_key_verify_seal_loop (set_verify_ctr ctx (ctx_verify_ctr ctx + 1)) k' (skipn 18 data))
      as [ctx_fin tail_bs] eqn:Hrec.
    inversion Hloop; subst; clear Hloop.
    assert (Hval1 : ctx_valid (set_verify_ctr ctx (ctx_verify_ctr ctx + 1))).
    { apply set_verify_ctr_preserves_valid; [exact Hval |].
      destruct Hval as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hvc]]]]]]]]]]].
      unfold valid_u32_z, SDLS_UINT32_MAX, u32_mod in *; lia. }
    assert (Hbd1 : ctx_verify_ctr (set_verify_ctr ctx (ctx_verify_ctr ctx + 1)) + Z.of_nat k' <= SDLS_UINT32_MAX).
    { unfold set_verify_ctr; simpl; lia. }
    destruct (IH _ _ _ _ Hval1 Hbd1 Hrec) as [Hv' [Hc' [Hsa' Hke']]].
    unfold set_verify_ctr in *; simpl in *.
    split; [exact Hv' | split; [lia | split; [exact Hsa' | exact Hke']]].
Qed.

(** Headline Theorem (F-01): KeyVerification strictly increments verify_ctr on SDLS_OK,
 *  restricts to KEY_PREACTIVE keys, and fails closed without mutating verify_ctr on exhaustion. *)
Theorem key_verify_monotonic_and_fail_closed : forall ctx data rc ctx' reply,
  ctx_valid ctx ->
  ep_key_mgmt ctx PID_KEY_VERIFICATION data = (rc, ctx', reply) ->
  (rc = SDLS_OK ->
     let k_cnt := (length data / 18)%nat in
     (1 <= k_cnt <= 4)%nat /\
     ctx_verify_ctr ctx' = ctx_verify_ctr ctx + Z.of_nat k_cnt /\
     ctx_verify_ctr ctx < ctx_verify_ctr ctx' <= SDLS_UINT32_MAX /\
     validate_key_verify_blocks ctx k_cnt data = None) /\
  (rc <> SDLS_OK -> ctx' = ctx /\ reply = []).
Proof.
  intros ctx data rc ctx' reply Hval Hkm.
  unfold ep_key_mgmt in Hkm. cbn [Z.eqb Pos.eqb orb] in Hkm.
  destruct (Nat.eqb (length data) 0 || negb (Nat.eqb (length data mod 18) 0));
    [inversion Hkm; subst; split; [intro H; unfold SDLS_ERR_BAD_EP_PDU, SDLS_OK in H; lia | intro; split; reflexivity] |].
  cbv zeta in Hkm.
  set (k_cnt := (length data / 18)%nat) in *.
  destruct ((k_cnt <? 1)%nat || (4 <? k_cnt)%nat) eqn:Hkr;
    [inversion Hkm; subst; split; [intro H; unfold SDLS_ERR_BAD_EP_PDU, SDLS_OK in H; lia | intro; split; reflexivity] |].
  destruct (validate_key_verify_blocks ctx k_cnt data) as [vrc |] eqn:Hv.
  - assert (Hvne : vrc <> SDLS_OK).
    { assert (Haux : forall n d r, validate_key_verify_blocks ctx n d = Some r -> r <> SDLS_OK).
      { induction n as [| k0 IH]; intros d r H; simpl in H; [discriminate |].
        destruct (get_key ctx _); [| inversion H; unfold SDLS_ERR_KEY_NOT_FOUND, SDLS_OK; lia].
        destruct (negb (ke_state _ =? KEY_PREACTIVE)); [inversion H; unfold SDLS_ERR_KEY_STATE, SDLS_OK; lia |].
        exact (IH _ _ H). }
      exact (Haux k_cnt data vrc Hv). }
    inversion Hkm; subst. split; [intro; contradiction | intro; split; reflexivity].
  - destruct (SDLS_UINT32_MAX - ctx_verify_ctr ctx <? Z.of_nat k_cnt) eqn:Hexh;
      [inversion Hkm; subst; split; [intro H; unfold SDLS_ERR_KEYV_EXHAUSTED, SDLS_OK in H; lia | intro; split; reflexivity] |].
    destruct (ep_key_verify_seal_loop ctx k_cnt data) as [ctx_fin body] eqn:Hloop.
    inversion Hkm; subst; clear Hkm.
    rewrite orb_false_iff, !Nat.ltb_ge in Hkr.
    apply Z.ltb_ge in Hexh.
    destruct (ep_key_verify_seal_loop_props k_cnt ctx data ctx' body Hval ltac:(lia) Hloop)
      as [_ [Hctr _]].
    split; [intros _; repeat split; try lia; exact Hv | intro Hne; exfalso; apply Hne; reflexivity].
Qed.

(** * Universal Strengthened Context Invariant Preservation *)

Lemma ep_otar_preserves_ctx_valid : forall ctx data rc ctx' reply,
  ctx_valid ctx ->
  ep_otar ctx data = (rc, ctx', reply) ->
  ctx_valid ctx'.
Proof.
  intros ctx data rc ctx' reply Hval Hdisp.
  unfold ep_otar in Hdisp. cbv zeta in Hdisp.
  destruct (length data <? 64)%nat eqn:H64; [inversion Hdisp; subst; exact Hval |].
  set (ct_len := (length data - 30)%nat) in *.
  destruct (negb (Nat.eqb (ct_len mod 34) 0)) eqn:Hm; [inversion Hdisp; subst; exact Hval |].
  set (k_cnt := (ct_len / 34)%nat) in *.
  destruct ((k_cnt <? 1)%nat || (4 <? k_cnt)%nat); [inversion Hdisp; subst; exact Hval |].
  set (mkid := be_to_u16 (nth 0 data 0) (nth 1 data 0)) in *.
  set (iv := firstn 12 (skipn 2 data)) in *.
  set (ct := firstn ct_len (skipn 14 data)) in *.
  set (tag := skipn (14 + ct_len) data) in *.
  destruct (get_key ctx mkid) as [mk |]; [| inversion Hdisp; subst; apply ctx_log_event_preserves_valid; exact Hval].
  destruct (negb (ke_type mk =? KEY_TYPE_MASTER)); [inversion Hdisp; subst; apply ctx_log_event_preserves_valid; exact Hval |].
  destruct (negb (ke_state mk =? KEY_ACTIVE)); [inversion Hdisp; subst; apply ctx_log_event_preserves_valid; exact Hval |].
  destruct (gcm_open (bytes_to_aes256_key (ke_bytes mk)) iv [] ct tag) as [pt |] eqn:Hopen;
    [| inversion Hdisp; subst; apply ctx_log_event_preserves_valid; exact Hval].
  destruct (parse_otar_blocks ctx k_cnt pt []) as [[[erc eid] bad] | blocks] eqn:Hp;
    [inversion Hdisp; subst; apply ctx_log_event_preserves_valid; exact Hval |].
  inversion Hdisp; subst.
  assert (Hpt_len : length pt = (k_cnt * 34)%nat).
  { unfold gcm_open in Hopen.
    destruct (Nat.eqb (length iv) 0 || negb (Nat.eqb (length tag) 16)); [discriminate |].
    destruct (bytes_eqb _ tag); [| discriminate].
    inversion Hopen; subst. rewrite gctr_with_rk_length.
    unfold ct. rewrite length_firstn, length_skipn.
    apply Nat.ltb_ge in H64. apply negb_false_iff, Nat.eqb_eq in Hm.
    pose proof (Nat.div_mod ct_len 34 ltac:(lia)). unfold k_cnt, ct_len in *. lia. }
  destruct (parse_otar_blocks_props ctx k_cnt pt [] blocks Hpt_len Hp) as [Hbp _].
  apply apply_otar_blocks_preserves_valid; [exact Hval |].
  intros ek kv Hin. destruct (Hbp ek kv Hin) as [_ [[ke0 [_ [_ [_ Hnu]]]] Hkl]]. split; assumption.
Qed.

(** Headline Theorem: Every ep_dispatch call preserves strengthened ctx_valid
 *  (unique_active_gvcid, sa_key_bindings_valid, sa_iv_prefixes_valid, valid_u32_z verify_ctr). *)
Theorem dispatch_preserves_ctx_valid : forall ctx pdu control_spi rc ctx' reply,
  ctx_valid ctx ->
  ep_dispatch ctx pdu control_spi = (rc, ctx', reply) ->
  ctx_valid ctx'.
Proof.
  intros ctx pdu control_spi rc ctx' reply Hval Hdisp.
  unfold ep_dispatch in Hdisp.
  destruct ((length pdu <? 4)%nat || (256 <? length pdu)%nat); [inversion Hdisp; subst; exact Hval |].
  destruct (ep_unpack_hdr (firstn 4 pdu)) as [hdr |]; [| inversion Hdisp; subst; exact Hval].
  destruct (negb ((ep_pdu_type hdr =? SDLS_PDU_TYPE_CMD) &&
                  (ep_user_flag hdr =? SDLS_PDU_USER_CCSDS) &&
                  (ep_reserved hdr =? 0))); [inversion Hdisp; subst; exact Hval |].
  destruct (negb (Z.land (ep_pdu_len_bits hdr) 7 =? 0)); [inversion Hdisp; subst; exact Hval |].
  destruct (negb (Nat.eqb (4 + Z.to_nat (ep_pdu_len_bits hdr / 8)) (length pdu))); [inversion Hdisp; subst; exact Hval |].
  destruct (ep_sg hdr =? SG_KEY_MGMT).
  - unfold ep_key_mgmt in Hdisp.
    destruct (ep_pid hdr =? PID_OTAR).
    + exact (ep_otar_preserves_ctx_valid _ _ _ _ _ Hval Hdisp).
    + destruct ((ep_pid hdr =? PID_KEY_ACTIVATION) || (ep_pid hdr =? PID_KEY_DEACTIVATION) || (ep_pid hdr =? PID_KEY_DESTRUCTION)) eqn:Hksop.
      * destruct (Nat.eqb _ 0 || negb (Nat.eqb _ 0)); [inversion Hdisp; subst; exact Hval |].
        destruct ((_ <? 1)%nat || (4 <? _)%nat); [inversion Hdisp; subst; exact Hval |].
        destruct (validate_key_state_op ctx (ep_pid hdr) _ []) as [[vrc vctx] |] eqn:Hv.
        -- inversion Hdisp; subst. exact (proj2 (proj2 (validate_key_state_op_some_props _ _ _ _ _ _ Hv)) Hval).
        -- inversion Hdisp; subst.
           rewrite !orb_true_iff, !Z.eqb_eq in Hksop.
           assert (Hpid : ep_pid hdr = PID_KEY_ACTIVATION \/ ep_pid hdr = PID_KEY_DEACTIVATION \/ ep_pid hdr = PID_KEY_DESTRUCTION) by tauto.
           apply apply_key_state_op_preserves_valid; [exact Hval | exact Hpid |].
           intros kid Hin.
           destruct (validate_key_state_op_none_props _ _ _ _ Hv kid Hin) as [ke [Hgk [Hkt [Hde Hds]]]].
           split; [intro; exists ke; split; assumption | split; [exact Hde | exact Hds]].
      * destruct (ep_pid hdr =? PID_KEY_VERIFICATION).
        -- destruct (Nat.eqb _ 0 || negb (Nat.eqb _ 0)); [inversion Hdisp; subst; exact Hval |].
           destruct ((_ <? 1)%nat || (4 <? _)%nat); [inversion Hdisp; subst; exact Hval |].
           destruct (validate_key_verify_blocks ctx _ _); [inversion Hdisp; subst; exact Hval |].
           destruct (SDLS_UINT32_MAX - ctx_verify_ctr ctx <? Z.of_nat _) eqn:Hexh;
             [inversion Hdisp; subst; exact Hval |].
           apply Z.ltb_ge in Hexh.
           destruct (ep_key_verify_seal_loop ctx _ _) as [ctx_fin body] eqn:Hloop.
           inversion Hdisp; subst.
           exact (proj1 (ep_key_verify_seal_loop_props (length (skipn 4 pdu) / 18)%nat ctx (skipn 4 pdu) ctx' body Hval ltac:(lia) Hloop)).
        -- destruct (ep_pid hdr =? PID_KEY_INVENTORY).
           ++ destruct (negb (Nat.eqb _ 4)); [inversion Hdisp; subst; exact Hval |].
              destruct ((_ <? _) || (_ <=? _)); inversion Hdisp; subst; exact Hval.
           ++ inversion Hdisp; subst; exact Hval.
  - destruct (ep_sg hdr =? SG_SA_MGMT).
    + unfold ep_sa_mgmt in Hdisp.
      destruct (length (skipn 4 pdu) <? 2)%nat; [inversion Hdisp; subst; exact Hval |].
      destruct (get_sa ctx _) as [sa |]; [| inversion Hdisp; subst; apply ctx_log_event_preserves_valid; exact Hval].
      destruct (ep_pid hdr =? PID_CREATE_SA).
      { destruct (negb (Nat.eqb _ 11)); [inversion Hdisp; subst; exact Hval |].
        destruct (negb (_ =? 0)); [inversion Hdisp; subst; exact Hval |].
        destruct (sa_create _ _ _ _ _ _ _) as [rc1 ctx1] eqn:Hop.
        inversion Hdisp; subst. exact (sa_create_preserves_ctx_valid _ _ _ _ _ _ _ _ _ Hval Hop). }
      destruct (ep_pid hdr =? PID_REKEY_SA).
      { destruct (negb (Nat.eqb _ 16)); [inversion Hdisp; subst; exact Hval |].
        destruct (sa_rekey _ _ _ _ _ _ _) as [rc1 ctx1] eqn:Hop.
        inversion Hdisp; subst. exact (sa_rekey_preserves_ctx_valid _ _ _ _ _ _ _ _ _ Hval Hop). }
      destruct (ep_pid hdr =? PID_START_SA).
      { destruct (negb (Nat.eqb _ 6)); [inversion Hdisp; subst; exact Hval |].
        destruct (sa_start _ _ _ _ _) as [rc1 ctx1] eqn:Hop.
        inversion Hdisp; subst. exact (sa_start_preserves_ctx_valid _ _ _ _ _ _ _ Hval Hop). }
      destruct (ep_pid hdr =? PID_STOP_SA).
      { destruct (negb (Nat.eqb _ 2)); [inversion Hdisp; subst; exact Hval |].
        destruct (sa_stop _ _ _ _) as [rc1 ctx1] eqn:Hop.
        inversion Hdisp; subst. exact (sa_stop_preserves_ctx_valid _ _ _ _ _ _ Hval Hop). }
      destruct (ep_pid hdr =? PID_EXPIRE_SA).
      { destruct (negb (Nat.eqb _ 2)); [inversion Hdisp; subst; exact Hval |].
        destruct (sa_expire _ _ _ _) as [rc1 ctx1] eqn:Hop.
        inversion Hdisp; subst. exact (sa_expire_preserves_ctx_valid _ _ _ _ _ _ Hval Hop). }
      destruct (ep_pid hdr =? PID_DELETE_SA).
      { destruct (negb (Nat.eqb _ 2)); [inversion Hdisp; subst; exact Hval |].
        destruct (sa_delete _ _ _ _) as [rc1 ctx1] eqn:Hop.
        inversion Hdisp; subst. exact (sa_delete_preserves_ctx_valid _ _ _ _ _ _ Hval Hop). }
      destruct (ep_pid hdr =? PID_SET_ARSN).
      { destruct (negb (Nat.eqb _ 6)); [inversion Hdisp; subst; exact Hval |].
        destruct (sa_set_arsn _ _ _ _ _) as [rc1 ctx1] eqn:Hop.
        inversion Hdisp; subst. exact (sa_set_arsn_preserves_ctx_valid _ _ _ _ _ _ _ Hval Hop). }
      destruct (ep_pid hdr =? PID_SET_ARSNW).
      { destruct (negb (Nat.eqb _ 4)); [inversion Hdisp; subst; exact Hval |].
        destruct (sa_set_arsnw _ _ _ _ _) as [rc1 ctx1] eqn:Hop.
        inversion Hdisp; subst. exact (sa_set_arsnw_preserves_ctx_valid _ _ _ _ _ _ _ Hval Hop). }
      destruct (ep_pid hdr =? PID_READ_ARSN).
      { destruct (negb (Nat.eqb _ 2)); [inversion Hdisp; subst; exact Hval |].
        destruct (sa_state sa =? SA_NONE); inversion Hdisp; subst; exact Hval. }
      destruct (ep_pid hdr =? PID_SA_STATUS).
      { destruct (negb (Nat.eqb _ 2)); inversion Hdisp; subst; exact Hval. }
      inversion Hdisp; subst; exact Hval.
    + destruct (ep_sg hdr =? SG_SEC_MON_CTRL).
      * unfold ep_mc in Hdisp.
        destruct (negb (Nat.eqb _ 0)); [inversion Hdisp; subst; exact Hval |].
        destruct (ep_pid hdr =? PID_PING); [inversion Hdisp; subst; exact Hval |].
        destruct (ep_pid hdr =? PID_LOG_STATUS); [inversion Hdisp; subst; exact Hval |].
        destruct (ep_pid hdr =? PID_DUMP_LOG); [inversion Hdisp; subst; exact Hval |].
        destruct (ep_pid hdr =? PID_ERASE_LOG).
        { inversion Hdisp; subst.
          destruct Hval as [Hls [Hlk [Hsa [Hke [Huniq [Hkb [Hiv [_ [_ [Hal [Hst Hvc]]]]]]]]]]].
          unfold ctx_valid; cbn [ctx_sas ctx_keys ctx_log ctx_total_events ctx_alarm_flag ctx_self_test_ok ctx_verify_ctr].
          split; [exact Hls | split; [exact Hlk | split; [exact Hsa | split; [exact Hke |
          split; [exact Huniq | split; [exact Hkb | split; [exact Hiv | split; [simpl; lia |
          split; [lia | split; [exact Hal | split; [exact Hst | exact Hvc]]]]]]]]]]]. }
        destruct (ep_pid hdr =? PID_SELF_TEST).
        { destruct (gcm_seal _ _ _ _) as [_ tag].
          inversion Hdisp; subst.
          destruct Hval as [Hls [Hlk [Hsa [Hke [Huniq [Hkb [Hiv [Hll [Htot [Hal [_ Hvc]]]]]]]]]]].
          unfold ctx_valid; cbn [ctx_sas ctx_keys ctx_log ctx_total_events ctx_alarm_flag ctx_self_test_ok ctx_verify_ctr].
          split; [exact Hls | split; [exact Hlk | split; [exact Hsa | split; [exact Hke |
          split; [exact Huniq | split; [exact Hkb | split; [exact Hiv | split; [exact Hll |
          split; [exact Htot | split; [exact Hal | split; [destruct (bytes_eqb tag self_test_expected_tag); [left | right]; reflexivity | exact Hvc]]]]]]]]]]]. }
        destruct (ep_pid hdr =? PID_ALARM_FLAG).
        { inversion Hdisp; subst.
          destruct Hval as [Hls [Hlk [Hsa [Hke [Huniq [Hkb [Hiv [Hll [Htot [_ [Hst Hvc]]]]]]]]]]].
          unfold ctx_valid; cbn [ctx_sas ctx_keys ctx_log ctx_total_events ctx_alarm_flag ctx_self_test_ok ctx_verify_ctr].
          split; [exact Hls | split; [exact Hlk | split; [exact Hsa | split; [exact Hke |
          split; [exact Huniq | split; [exact Hkb | split; [exact Hiv | split; [exact Hll |
          split; [exact Htot | split; [lia | split; [exact Hst | exact Hvc]]]]]]]]]]]. }
        inversion Hdisp; subst; exact Hval.
      * inversion Hdisp; subst; exact Hval.
Qed.
