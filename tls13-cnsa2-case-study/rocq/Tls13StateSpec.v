(** * Strict Monotonic TLS 1.3 CNSA 2.0 Connection State Machine & Invariant Proofs
 *
 * Track B: Rocq 9.2 (Stdlib + Sha3KdfVerified + SecP384r1Mlkem1024Verified
 *                    + Aes256GcmVerified + Mldsa87Verified + Tls13WireSpec).
 * Zero admitted proofs, zero custom axioms, closed under the global context.
 *
 * Formalizes and proves:
 *   1. All 17 Role and FSM State constants (completing 94/94 4-way constant sync).
 *   2. Connection state record tls13_conn mirroring tls13_conn_t (including
 *      c_pending_key_update_tx) and AEAD record protection wrappers over
 *      Aes256GcmVerified.Aes256GcmSpec.
 *   3. Strengthened conn_valid invariant encoding role/state validity, client
 *      require_client_auth = 0, buffer lengths, key_updates_tx/rx <= 16,
 *      pending_key_update_tx validity, active/scrubbed key exclusivity, and
 *      mandatory authentication + master_secret/sf_transcript_hash/handshake-key
 *      scrubbing guarantees in CONNECTED/CLOSED/ERROR.
 *   4. All protocol step transitions aligned with C99: conn_init, conn_pin_peer_pk,
 *      conn_abort, conn_close, client_start, client_recv_sh, client_recv_hs_record,
 *      client_finish, server_recv_ch, server_recv_client_record, key_update_tx,
 *      key_update_rx, app_send, send_key_update, send_close_notify, app_recv.
 *   5. Inductive multi-step transition relation proto_step and reachability
 *      relations reachable / reachable_trace from conn_init.
 *   6. Universal security and invariant-preservation theorems:
 *        - init_conn_valid
 *        - client_cannot_reach_connected_without_cv
 *        - client_cannot_reach_connected_without_finished
 *        - mtls_server_requires_client_cv
 *        - app_data_rejected_before_connected
 *        - abort_zeroizes_all_secrets
 *        - close_zeroizes_all_secrets
 *        - connected_scrubs_handshake_secrets
 *        - key_update_advances_secret_resets_seq
 *        - conn_valid_preserved_all_steps
 *        - reachable_connected_authenticated_and_valid
 *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From Sha3KdfVerified Require Sha384Spec HmacHkdfSpec.
From SecP384r1Mlkem1024Verified Require P384EcdhSpec HybridKemSpec Tls13HkdfSpec.
From Aes256GcmVerified Require Aes256Spec Aes256GcmSpec.
From Mldsa87Verified Require MldsaSpec.
From Tls13Cnsa2Verified Require Import Tls13WireSpec.
Import ListNotations.

Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Locked Endpoint Role & FSM State Constants (4-Way Synced)              *)
(* ========================================================================= *)

Definition TLS13_ROLE_CLIENT : Z := 0.
Definition TLS13_ROLE_SERVER : Z := 1.

Definition TLS13_ST_INIT : Z := 0.
Definition TLS13_ST_C_WAIT_SH : Z := 1.
Definition TLS13_ST_C_WAIT_EE : Z := 2.
Definition TLS13_ST_C_WAIT_CR_OR_CERT : Z := 3.
Definition TLS13_ST_C_WAIT_CERT : Z := 4.
Definition TLS13_ST_C_WAIT_CV : Z := 5.
Definition TLS13_ST_C_WAIT_FIN : Z := 6.
Definition TLS13_ST_C_READY_FINISH : Z := 7.

Definition TLS13_ST_S_WAIT_CH : Z := 10.
Definition TLS13_ST_S_WAIT_CLIENT_CERT : Z := 11.
Definition TLS13_ST_S_WAIT_CLIENT_CV : Z := 12.
Definition TLS13_ST_S_WAIT_CLIENT_FIN : Z := 13.

Definition TLS13_ST_CONNECTED : Z := 20.
Definition TLS13_ST_CLOSED : Z := 21.
Definition TLS13_ST_ERROR : Z := 22.

(* ========================================================================= *)
(* 2. AEAD Context & Connection State Record (Mirroring tls13_conn_t)        *)
(* ========================================================================= *)

Definition bytes_to_aes256_key (bs : list Z) : Aes256Spec.aes256_key :=
  match bs with
  | [b0;  b1;  b2;  b3;  b4;  b5;  b6;  b7;
     b8;  b9;  b10; b11; b12; b13; b14; b15;
     b16; b17; b18; b19; b20; b21; b22; b23;
     b24; b25; b26; b27; b28; b29; b30; b31] =>
      Aes256Spec.key256_of_bytes
        b0  b1  b2  b3  b4  b5  b6  b7
        b8  b9  b10 b11 b12 b13 b14 b15
        b16 b17 b18 b19 b20 b21 b22 b23
        b24 b25 b26 b27 b28 b29 b30 b31
  | _ =>
      Aes256Spec.key256_of_bytes
        0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
        0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  end.

Record tls13_aead_ctx : Type := mkAeadCtx {
  aead_key : list Z;
  aead_iv  : list Z;
  aead_seq : Z
}.

Definition aead_ctx_zero : tls13_aead_ctx :=
  mkAeadCtx (repeat 0 32%nat) (repeat 0 12%nat) 0.

Definition aead_ctx_is_zero (ctx : tls13_aead_ctx) : Prop :=
  aead_key ctx = repeat 0 32%nat /\
  aead_iv ctx = repeat 0 12%nat /\
  aead_seq ctx = 0.

Definition aead_ctx_valid (ctx : tls13_aead_ctx) : Prop :=
  length (aead_key ctx) = 32%nat /\
  length (aead_iv ctx) = 12%nat /\
  0 <= aead_seq ctx <= Aes256GcmSpec.tls13_max_seq.

Lemma aead_ctx_zero_valid : aead_ctx_valid aead_ctx_zero.
Proof.
  unfold aead_ctx_valid, aead_ctx_zero, Aes256GcmSpec.tls13_max_seq.
  simpl. repeat split; lia.
Qed.

Lemma aead_ctx_zero_is_zero : aead_ctx_is_zero aead_ctx_zero.
Proof.
  unfold aead_ctx_is_zero, aead_ctx_zero. repeat split; reflexivity.
Qed.

Definition aead_protect (ctx : tls13_aead_ctx) (content : list Z) (ctype : Z)
  : option (list Z * list Z * tls13_aead_ctx) :=
  match Aes256GcmSpec.tls13_record_protect
          (bytes_to_aes256_key (aead_key ctx)) (aead_iv ctx) (aead_seq ctx)
          content ctype 0%nat with
  | None => None
  | Some (aad, _nonce, enc, next_seq) =>
      Some (aad, enc, mkAeadCtx (aead_key ctx) (aead_iv ctx) next_seq)
  end.

Definition aead_unprotect (ctx : tls13_aead_ctx) (aad enc : list Z)
  : option (list Z * Z * tls13_aead_ctx) :=
  match Aes256GcmSpec.tls13_record_unprotect
          (bytes_to_aes256_key (aead_key ctx)) (aead_iv ctx) (aead_seq ctx)
          aad enc with
  | None => None
  | Some (content, ctype, _pad, next_seq) =>
      Some (content, ctype, mkAeadCtx (aead_key ctx) (aead_iv ctx) next_seq)
  end.

Lemma aead_protect_preserves_valid : forall ctx content ctype aad enc ctx',
  aead_ctx_valid ctx ->
  aead_protect ctx content ctype = Some (aad, enc, ctx') ->
  aead_ctx_valid ctx' /\ aead_seq ctx' = aead_seq ctx + 1.
Proof.
  intros ctx content ctype aad enc ctx' [Hk [Hiv Hseq]] Hp.
  unfold aead_protect, Aes256GcmSpec.tls13_record_protect in Hp.
  destruct (negb (Nat.eqb (length (aead_iv ctx)) 12) ||
            (aead_seq ctx <? 0) ||
            (Aes256GcmSpec.tls13_max_seq <=? aead_seq ctx) ||
            (ctype <=? 0) || (255 <? ctype)) eqn:Hbad; [discriminate |].
  rewrite !orb_false_iff in Hbad.
  destruct Hbad as [[[[_ _] Hmax] _] _].
  apply Z.leb_gt in Hmax.
  destruct (Aes256GcmSpec.tls13_max_gcm_encrypted_record_bytes <?
            (length (content ++ [ctype] ++ repeat 0%Z 0) + 16))%nat; [discriminate |].
  destruct (Aes256GcmSpec.gcm_seal _ _ _ _) as [ct tag].
  injection Hp as <- <- <-.
  unfold aead_ctx_valid; simpl.
  repeat split; try assumption; lia.
Qed.

Lemma aead_unprotect_preserves_valid : forall ctx aad enc content ctype ctx',
  aead_ctx_valid ctx ->
  aead_unprotect ctx aad enc = Some (content, ctype, ctx') ->
  aead_ctx_valid ctx' /\ aead_seq ctx' = aead_seq ctx + 1.
Proof.
  intros ctx aad enc content ctype ctx' [Hk [Hiv Hseq]] Hu.
  unfold aead_unprotect, Aes256GcmSpec.tls13_record_unprotect in Hu.
  destruct (negb (Nat.eqb (length (aead_iv ctx)) 12) ||
            (aead_seq ctx <? 0) ||
            (Aes256GcmSpec.tls13_max_seq <=? aead_seq ctx) ||
            negb (Nat.eqb (length aad) 5) ||
            (length enc <? 17)%nat ||
            (Aes256GcmSpec.tls13_max_gcm_encrypted_record_bytes <? length enc)%nat) eqn:Hbad;
    [discriminate |].
  rewrite !orb_false_iff in Hbad.
  destruct Hbad as [[[[[_ _] Hmax] _] _] _].
  apply Z.leb_gt in Hmax.
  destruct (negb (Aes256GcmSpec.bytes_eqb aad (Aes256GcmSpec.tls13_aad (length enc)))); [discriminate |].
  destruct (Aes256GcmSpec.gcm_open _ _ _ _ _) as [inner |]; [| discriminate].
  destruct (Aes256GcmSpec.tls13_strip_padding inner) as [[[ct0 cty] pad] |]; [| discriminate].
  injection Hu as <- <- <-.
  unfold aead_ctx_valid; simpl.
  repeat split; try assumption; lia.
Qed.

Lemma tls13_max_gcm_enc_bytes_z :
  Z.of_nat Aes256GcmSpec.tls13_max_gcm_encrypted_record_bytes = 16401.
Proof. vm_compute; reflexivity. Qed.

Lemma aead_protect_enc_len : forall ctx content ctype aad enc ctx',
  aead_protect ctx content ctype = Some (aad, enc, ctx') ->
  length enc = (length content + 17)%nat.
Proof.
  intros ctx content ctype aad enc ctx' Hp.
  unfold aead_protect, Aes256GcmSpec.tls13_record_protect in Hp.
  destruct (negb (Nat.eqb (length (aead_iv ctx)) 12) ||
            (aead_seq ctx <? 0) ||
            (Aes256GcmSpec.tls13_max_seq <=? aead_seq ctx) ||
            (ctype <=? 0) || (255 <? ctype)); [discriminate |].
  destruct (Aes256GcmSpec.tls13_max_gcm_encrypted_record_bytes <?
            (length (content ++ [ctype] ++ repeat 0%Z 0) + 16))%nat; [discriminate |].
  unfold Aes256GcmSpec.gcm_seal in Hp.
  injection Hp as <- <- <-.
  rewrite length_app.
  rewrite Aes256GcmSpec.gctr_with_rk_length, Aes256GcmSpec.gcm_compute_tag_with_rk_length.
  rewrite !length_app. cbn [length repeat]. lia.
Qed.

Lemma aead_protect_total : forall ctx content ctype,
  aead_ctx_valid ctx ->
  aead_seq ctx < Aes256GcmSpec.tls13_max_seq ->
  1 <= ctype <= 255 ->
  Z.of_nat (length content) <= 16384 ->
  exists aad enc ctx',
    aead_protect ctx content ctype = Some (aad, enc, ctx') /\
    aead_ctx_valid ctx' /\
    aead_seq ctx' = aead_seq ctx + 1 /\
    length enc = (length content + 17)%nat.
Proof.
  intros ctx content ctype [Hk [Hiv Hseq]] Hlt Hct Hlen.
  unfold aead_protect, Aes256GcmSpec.tls13_record_protect.
  rewrite Hiv. cbn [Nat.eqb negb orb].
  rewrite (proj2 (Z.ltb_ge _ _) (proj1 Hseq)).
  rewrite (proj2 (Z.leb_gt _ _) Hlt).
  rewrite (proj2 (Z.leb_gt ctype 0) ltac:(lia)).
  rewrite (proj2 (Z.ltb_ge 255 ctype) ltac:(lia)).
  cbn [orb].
  assert (Henc_le : (Aes256GcmSpec.tls13_max_gcm_encrypted_record_bytes <?
                     (length (content ++ [ctype] ++ repeat 0%Z 0) + 16))%nat = false).
  { apply Nat.ltb_ge.
    rewrite !length_app. cbn [length repeat].
    pose proof tls13_max_gcm_enc_bytes_z as Hmaxz.
    lia. }
  rewrite Henc_le.
  unfold Aes256GcmSpec.gcm_seal.
  eexists _, _, _. repeat split; try reflexivity; try assumption; simpl; try lia.
  rewrite length_app, Aes256GcmSpec.gctr_with_rk_length,
          Aes256GcmSpec.gcm_compute_tag_with_rk_length, !length_app.
  cbn [length repeat]. lia.
Qed.

Lemma aead_unprotect_protect_roundtrip : forall ctx content ctype aad enc ctx',
  aead_protect ctx content ctype = Some (aad, enc, ctx') ->
  aead_unprotect ctx aad enc = Some (content, ctype, ctx').
Proof.
  intros ctx content ctype aad enc ctx' Hp.
  unfold aead_protect in Hp.
  destruct (Aes256GcmSpec.tls13_record_protect
              (bytes_to_aes256_key (aead_key ctx)) (aead_iv ctx) (aead_seq ctx)
              content ctype 0%nat) as [[[[aad0 nonce0] enc0] next_seq] |] eqn:Hrp;
    [| discriminate].
  injection Hp as <- <- <-.
  unfold aead_unprotect.
  rewrite (Aes256GcmSpec.tls13_unprotect_protect_id _ _ _ _ _ _ _ _ _ _ Hrp).
  reflexivity.
Qed.

Record tls13_conn : Type := mkTls13Conn {
  c_role                      : Z;
  c_state                     : Z;
  c_require_client_auth       : Z;
  c_cert_requested            : Z;
  c_peer_cert_received        : Z;
  c_peer_cv_verified          : Z;
  c_peer_fin_verified         : Z;
  c_hs_keys_active            : Z;
  c_app_keys_active           : Z;
  c_ephem_active              : Z;
  c_key_updates_tx            : Z;
  c_key_updates_rx            : Z;
  c_last_alert                : Z;
  c_peer_pk_pinned            : Z;
  c_pending_key_update_tx     : Z;
  c_transcript                : list Z;
  c_client_random             : list Z;
  c_server_random             : list Z;
  c_expected_peer_pk          : list Z;
  c_peer_pk                   : list Z;
  c_ephem_ec_sk               : list Z;
  c_ephem_mlkem_dk            : list Z;
  c_handshake_secret          : list Z;
  c_client_hs_traffic_secret  : list Z;
  c_server_hs_traffic_secret  : list Z;
  c_hs_tx_aead                : tls13_aead_ctx;
  c_hs_rx_aead                : tls13_aead_ctx;
  c_master_secret             : list Z;
  c_client_app_traffic_secret : list Z;
  c_server_app_traffic_secret : list Z;
  c_app_tx_aead               : tls13_aead_ctx;
  c_app_rx_aead               : tls13_aead_ctx;
  c_sf_transcript_hash        : list Z
}.

(* ========================================================================= *)
(* 3. Secret Scrubbing Predicates & Strengthened conn_valid Invariant        *)
(* ========================================================================= *)

Definition is_flag (x : Z) : Prop := x = 0 \/ x = 1.

Definition valid_client_state (st : Z) : Prop :=
  st = TLS13_ST_INIT \/
  st = TLS13_ST_C_WAIT_SH \/
  st = TLS13_ST_C_WAIT_EE \/
  st = TLS13_ST_C_WAIT_CR_OR_CERT \/
  st = TLS13_ST_C_WAIT_CERT \/
  st = TLS13_ST_C_WAIT_CV \/
  st = TLS13_ST_C_WAIT_FIN \/
  st = TLS13_ST_C_READY_FINISH \/
  st = TLS13_ST_CONNECTED \/
  st = TLS13_ST_CLOSED \/
  st = TLS13_ST_ERROR.

Definition valid_server_state (st : Z) : Prop :=
  st = TLS13_ST_S_WAIT_CH \/
  st = TLS13_ST_S_WAIT_CLIENT_CERT \/
  st = TLS13_ST_S_WAIT_CLIENT_CV \/
  st = TLS13_ST_S_WAIT_CLIENT_FIN \/
  st = TLS13_ST_CONNECTED \/
  st = TLS13_ST_CLOSED \/
  st = TLS13_ST_ERROR.

Definition ephem_scrubbed (c : tls13_conn) : Prop :=
  c_ephem_active c = 0 /\
  c_ephem_ec_sk c = repeat 0 48%nat /\
  c_ephem_mlkem_dk c = repeat 0 3168%nat.

Definition hs_keys_scrubbed (c : tls13_conn) : Prop :=
  c_hs_keys_active c = 0 /\
  c_handshake_secret c = repeat 0 48%nat /\
  c_client_hs_traffic_secret c = repeat 0 48%nat /\
  c_server_hs_traffic_secret c = repeat 0 48%nat /\
  aead_ctx_is_zero (c_hs_tx_aead c) /\
  aead_ctx_is_zero (c_hs_rx_aead c).

Definition app_keys_scrubbed (c : tls13_conn) : Prop :=
  c_app_keys_active c = 0 /\
  c_master_secret c = repeat 0 48%nat /\
  c_client_app_traffic_secret c = repeat 0 48%nat /\
  c_server_app_traffic_secret c = repeat 0 48%nat /\
  aead_ctx_is_zero (c_app_tx_aead c) /\
  aead_ctx_is_zero (c_app_rx_aead c) /\
  c_sf_transcript_hash c = repeat 0 48%nat.

Definition conn_lengths_valid (c : tls13_conn) : Prop :=
  length (c_client_random c) = 32%nat /\
  length (c_server_random c) = 32%nat /\
  length (c_expected_peer_pk c) = 2592%nat /\
  length (c_peer_pk c) = 2592%nat /\
  length (c_ephem_ec_sk c) = 48%nat /\
  length (c_ephem_mlkem_dk c) = 3168%nat /\
  length (c_handshake_secret c) = 48%nat /\
  length (c_client_hs_traffic_secret c) = 48%nat /\
  length (c_server_hs_traffic_secret c) = 48%nat /\
  aead_ctx_valid (c_hs_tx_aead c) /\
  aead_ctx_valid (c_hs_rx_aead c) /\
  length (c_master_secret c) = 48%nat /\
  length (c_client_app_traffic_secret c) = 48%nat /\
  length (c_server_app_traffic_secret c) = 48%nat /\
  aead_ctx_valid (c_app_tx_aead c) /\
  aead_ctx_valid (c_app_rx_aead c) /\
  length (c_sf_transcript_hash c) = 48%nat.

Definition conn_valid (c : tls13_conn) : Prop :=
  (c_role c = TLS13_ROLE_CLIENT \/ c_role c = TLS13_ROLE_SERVER) /\
  (c_role c = TLS13_ROLE_CLIENT -> valid_client_state (c_state c)) /\
  (c_role c = TLS13_ROLE_SERVER -> valid_server_state (c_state c)) /\
  (c_role c = TLS13_ROLE_CLIENT -> c_require_client_auth c = 0) /\
  is_flag (c_require_client_auth c) /\
  is_flag (c_cert_requested c) /\
  is_flag (c_peer_cert_received c) /\
  is_flag (c_peer_cv_verified c) /\
  is_flag (c_peer_fin_verified c) /\
  is_flag (c_hs_keys_active c) /\
  is_flag (c_app_keys_active c) /\
  is_flag (c_ephem_active c) /\
  is_flag (c_peer_pk_pinned c) /\
  is_flag (c_pending_key_update_tx c) /\
  (c_state c <> TLS13_ST_CONNECTED -> c_pending_key_update_tx c = 0) /\
  0 <= c_key_updates_tx c <= TLS13_MAX_KEY_UPDATES /\
  0 <= c_key_updates_rx c <= TLS13_MAX_KEY_UPDATES /\
  conn_lengths_valid c /\
  (c_ephem_active c = 0 -> ephem_scrubbed c) /\
  (c_hs_keys_active c = 0 -> hs_keys_scrubbed c) /\
  (c_app_keys_active c = 0 -> app_keys_scrubbed c) /\
  (c_role c = TLS13_ROLE_SERVER -> ephem_scrubbed c) /\
  (c_state c = TLS13_ST_INIT -> ephem_scrubbed c /\ hs_keys_scrubbed c /\ app_keys_scrubbed c) /\
  ((c_state c = TLS13_ST_C_WAIT_EE \/ c_state c = TLS13_ST_C_WAIT_CR_OR_CERT \/
    c_state c = TLS13_ST_C_WAIT_CERT) ->
   ephem_scrubbed c) /\
  (c_state c = TLS13_ST_C_WAIT_CV -> c_peer_cert_received c = 1 /\ ephem_scrubbed c) /\
  (c_state c = TLS13_ST_C_WAIT_FIN ->
   c_peer_cert_received c = 1 /\ c_peer_cv_verified c = 1 /\ ephem_scrubbed c) /\
  (c_state c = TLS13_ST_C_READY_FINISH ->
   c_peer_cert_received c = 1 /\ c_peer_cv_verified c = 1 /\ c_peer_fin_verified c = 1 /\
   c_app_keys_active c = 1 /\ ephem_scrubbed c) /\
  (c_state c = TLS13_ST_S_WAIT_CLIENT_CERT ->
   c_app_keys_active c = 1 /\ ephem_scrubbed c) /\
  (c_state c = TLS13_ST_S_WAIT_CLIENT_CV ->
   c_peer_cert_received c = 1 /\ c_app_keys_active c = 1 /\ ephem_scrubbed c) /\
  (c_state c = TLS13_ST_S_WAIT_CLIENT_FIN ->
   (c_require_client_auth c = 1 -> c_peer_cert_received c = 1 /\ c_peer_cv_verified c = 1) /\
   c_app_keys_active c = 1 /\ ephem_scrubbed c) /\
  (c_state c = TLS13_ST_CONNECTED ->
   c_peer_fin_verified c = 1 /\
   c_app_keys_active c = 1 /\
   hs_keys_scrubbed c /\
   ephem_scrubbed c /\
   c_master_secret c = repeat 0 48%nat /\
   c_sf_transcript_hash c = repeat 0 48%nat /\
   (c_role c = TLS13_ROLE_CLIENT -> c_peer_cert_received c = 1 /\ c_peer_cv_verified c = 1) /\
   (c_role c = TLS13_ROLE_SERVER -> c_require_client_auth c = 1 ->
    c_peer_cert_received c = 1 /\ c_peer_cv_verified c = 1)) /\
  (c_state c = TLS13_ST_CLOSED -> ephem_scrubbed c /\ hs_keys_scrubbed c /\ app_keys_scrubbed c) /\
  (c_state c = TLS13_ST_ERROR -> ephem_scrubbed c /\ hs_keys_scrubbed c /\ app_keys_scrubbed c).

(* ========================================================================= *)
(* 4. Zeroization & Lifecycle Helpers                                        *)
(* ========================================================================= *)

Definition conn_init_raw (role require_client_auth : Z) : tls13_conn :=
  let r := if Z.eqb role TLS13_ROLE_SERVER then TLS13_ROLE_SERVER else TLS13_ROLE_CLIENT in
  let st := if Z.eqb r TLS13_ROLE_CLIENT then TLS13_ST_INIT else TLS13_ST_S_WAIT_CH in
  let rca := if Z.eqb r TLS13_ROLE_SERVER && negb (Z.eqb require_client_auth 0) then 1 else 0 in
  mkTls13Conn
    r st rca 0 0 0 0 0 0 0 0 0 0 0 0
    []
    (repeat 0 32%nat) (repeat 0 32%nat)
    (repeat 0 2592%nat) (repeat 0 2592%nat)
    (repeat 0 48%nat) (repeat 0 3168%nat)
    (repeat 0 48%nat) (repeat 0 48%nat) (repeat 0 48%nat)
    aead_ctx_zero aead_ctx_zero
    (repeat 0 48%nat) (repeat 0 48%nat) (repeat 0 48%nat)
    aead_ctx_zero aead_ctx_zero
    (repeat 0 48%nat).

Definition conn_init (role require_client_auth : Z) : Z * tls13_conn :=
  if Z.eqb role TLS13_ROLE_CLIENT || Z.eqb role TLS13_ROLE_SERVER then
    (TLS13_OK, conn_init_raw role require_client_auth)
  else
    (TLS13_ERR_INVALID_ARG, conn_init_raw TLS13_ROLE_CLIENT 0).

Definition conn_pin_peer_pk (c : tls13_conn) (pk : list Z) : Z * tls13_conn :=
  if negb (Nat.eqb (length pk) 2592%nat) then (TLS13_ERR_INVALID_ARG, c)
  else if negb ((Z.eqb (c_role c) TLS13_ROLE_CLIENT && Z.eqb (c_state c) TLS13_ST_INIT) ||
                (Z.eqb (c_role c) TLS13_ROLE_SERVER && Z.eqb (c_state c) TLS13_ST_S_WAIT_CH)) then
    (TLS13_ERR_STATE, c)
  else
    (TLS13_OK,
     mkTls13Conn
       (c_role c) (c_state c) (c_require_client_auth c) (c_cert_requested c)
       (c_peer_cert_received c) (c_peer_cv_verified c) (c_peer_fin_verified c)
       (c_hs_keys_active c) (c_app_keys_active c) (c_ephem_active c)
       (c_key_updates_tx c) (c_key_updates_rx c) (c_last_alert c) 1
       (c_pending_key_update_tx c)
       (c_transcript c) (c_client_random c) (c_server_random c)
       pk (c_peer_pk c)
       (c_ephem_ec_sk c) (c_ephem_mlkem_dk c)
       (c_handshake_secret c) (c_client_hs_traffic_secret c) (c_server_hs_traffic_secret c)
       (c_hs_tx_aead c) (c_hs_rx_aead c)
       (c_master_secret c) (c_client_app_traffic_secret c) (c_server_app_traffic_secret c)
       (c_app_tx_aead c) (c_app_rx_aead c) (c_sf_transcript_hash c)).

Definition conn_abort (c : tls13_conn) (alert : Z) : tls13_conn :=
  mkTls13Conn
    (c_role c) TLS13_ST_ERROR (c_require_client_auth c) (c_cert_requested c)
    (c_peer_cert_received c) (c_peer_cv_verified c) (c_peer_fin_verified c)
    0 0 0
    (c_key_updates_tx c) (c_key_updates_rx c) alert (c_peer_pk_pinned c) 0
    (c_transcript c) (c_client_random c) (c_server_random c)
    (c_expected_peer_pk c) (c_peer_pk c)
    (repeat 0 48%nat) (repeat 0 3168%nat)
    (repeat 0 48%nat) (repeat 0 48%nat) (repeat 0 48%nat)
    aead_ctx_zero aead_ctx_zero
    (repeat 0 48%nat) (repeat 0 48%nat) (repeat 0 48%nat)
    aead_ctx_zero aead_ctx_zero
    (repeat 0 48%nat).

Definition conn_close (c : tls13_conn) : tls13_conn :=
  mkTls13Conn
    (c_role c) TLS13_ST_CLOSED (c_require_client_auth c) (c_cert_requested c)
    (c_peer_cert_received c) (c_peer_cv_verified c) (c_peer_fin_verified c)
    0 0 0
    (c_key_updates_tx c) (c_key_updates_rx c) (c_last_alert c) (c_peer_pk_pinned c) 0
    (c_transcript c) (c_client_random c) (c_server_random c)
    (c_expected_peer_pk c) (c_peer_pk c)
    (repeat 0 48%nat) (repeat 0 3168%nat)
    (repeat 0 48%nat) (repeat 0 48%nat) (repeat 0 48%nat)
    aead_ctx_zero aead_ctx_zero
    (repeat 0 48%nat) (repeat 0 48%nat) (repeat 0 48%nat)
    aead_ctx_zero aead_ctx_zero
    (repeat 0 48%nat).

Definition conn_with_hs_rx (c : tls13_conn) (rx : tls13_aead_ctx) : tls13_conn :=
  mkTls13Conn
    (c_role c) (c_state c) (c_require_client_auth c) (c_cert_requested c)
    (c_peer_cert_received c) (c_peer_cv_verified c) (c_peer_fin_verified c)
    (c_hs_keys_active c) (c_app_keys_active c) (c_ephem_active c)
    (c_key_updates_tx c) (c_key_updates_rx c) (c_last_alert c) (c_peer_pk_pinned c)
    (c_pending_key_update_tx c)
    (c_transcript c) (c_client_random c) (c_server_random c)
    (c_expected_peer_pk c) (c_peer_pk c)
    (c_ephem_ec_sk c) (c_ephem_mlkem_dk c)
    (c_handshake_secret c) (c_client_hs_traffic_secret c) (c_server_hs_traffic_secret c)
    (c_hs_tx_aead c) rx
    (c_master_secret c) (c_client_app_traffic_secret c) (c_server_app_traffic_secret c)
    (c_app_tx_aead c) (c_app_rx_aead c) (c_sf_transcript_hash c).

Definition conn_with_app_rx (c : tls13_conn) (rx : tls13_aead_ctx) : tls13_conn :=
  mkTls13Conn
    (c_role c) (c_state c) (c_require_client_auth c) (c_cert_requested c)
    (c_peer_cert_received c) (c_peer_cv_verified c) (c_peer_fin_verified c)
    (c_hs_keys_active c) (c_app_keys_active c) (c_ephem_active c)
    (c_key_updates_tx c) (c_key_updates_rx c) (c_last_alert c) (c_peer_pk_pinned c)
    (c_pending_key_update_tx c)
    (c_transcript c) (c_client_random c) (c_server_random c)
    (c_expected_peer_pk c) (c_peer_pk c)
    (c_ephem_ec_sk c) (c_ephem_mlkem_dk c)
    (c_handshake_secret c) (c_client_hs_traffic_secret c) (c_server_hs_traffic_secret c)
    (c_hs_tx_aead c) (c_hs_rx_aead c)
    (c_master_secret c) (c_client_app_traffic_secret c) (c_server_app_traffic_secret c)
    (c_app_tx_aead c) rx (c_sf_transcript_hash c).

Definition conn_with_alert (c : tls13_conn) (alert : Z) : tls13_conn :=
  mkTls13Conn
    (c_role c) (c_state c) (c_require_client_auth c) (c_cert_requested c)
    (c_peer_cert_received c) (c_peer_cv_verified c) (c_peer_fin_verified c)
    (c_hs_keys_active c) (c_app_keys_active c) (c_ephem_active c)
    (c_key_updates_tx c) (c_key_updates_rx c) alert (c_peer_pk_pinned c)
    (c_pending_key_update_tx c)
    (c_transcript c) (c_client_random c) (c_server_random c)
    (c_expected_peer_pk c) (c_peer_pk c)
    (c_ephem_ec_sk c) (c_ephem_mlkem_dk c)
    (c_handshake_secret c) (c_client_hs_traffic_secret c) (c_server_hs_traffic_secret c)
    (c_hs_tx_aead c) (c_hs_rx_aead c)
    (c_master_secret c) (c_client_app_traffic_secret c) (c_server_app_traffic_secret c)
    (c_app_tx_aead c) (c_app_rx_aead c) (c_sf_transcript_hash c).

Definition conn_with_pending_ku (c : tls13_conn) (p : Z) : tls13_conn :=
  mkTls13Conn
    (c_role c) (c_state c) (c_require_client_auth c) (c_cert_requested c)
    (c_peer_cert_received c) (c_peer_cv_verified c) (c_peer_fin_verified c)
    (c_hs_keys_active c) (c_app_keys_active c) (c_ephem_active c)
    (c_key_updates_tx c) (c_key_updates_rx c) (c_last_alert c) (c_peer_pk_pinned c)
    p
    (c_transcript c) (c_client_random c) (c_server_random c)
    (c_expected_peer_pk c) (c_peer_pk c)
    (c_ephem_ec_sk c) (c_ephem_mlkem_dk c)
    (c_handshake_secret c) (c_client_hs_traffic_secret c) (c_server_hs_traffic_secret c)
    (c_hs_tx_aead c) (c_hs_rx_aead c)
    (c_master_secret c) (c_client_app_traffic_secret c) (c_server_app_traffic_secret c)
    (c_app_tx_aead c) (c_app_rx_aead c) (c_sf_transcript_hash c).

(* ========================================================================= *)
(* 5. Handshake, Application Data, KeyUpdate, and Shutdown Step Functions    *)
(* ========================================================================= *)

Definition client_start
  (c : tls13_conn) (client_random ec_sk mlkem_d mlkem_z : list Z)
  : Z * tls13_conn * list Z :=
  if negb (Z.eqb (c_role c) TLS13_ROLE_CLIENT && Z.eqb (c_state c) TLS13_ST_INIT) then
    (TLS13_ERR_STATE, c, [])
  else if negb (Nat.eqb (length client_random) 32%nat && Nat.eqb (length ec_sk) 48%nat) then
    (TLS13_ERR_INVALID_ARG, c, [])
  else
    match HybridKemSpec.hybrid_client_keygen ec_sk mlkem_d mlkem_z with
    | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [])
    | Some (client_share, mlkem_dk) =>
        let ch := encode_client_hello client_random client_share in
        let c' :=
          mkTls13Conn
            (c_role c) TLS13_ST_C_WAIT_SH (c_require_client_auth c) (c_cert_requested c)
            (c_peer_cert_received c) (c_peer_cv_verified c) (c_peer_fin_verified c)
            (c_hs_keys_active c) (c_app_keys_active c) 1
            (c_key_updates_tx c) (c_key_updates_rx c) (c_last_alert c) (c_peer_pk_pinned c) 0
            (c_transcript c ++ ch) client_random (c_server_random c)
            (c_expected_peer_pk c) (c_peer_pk c)
            ec_sk mlkem_dk
            (c_handshake_secret c) (c_client_hs_traffic_secret c) (c_server_hs_traffic_secret c)
            (c_hs_tx_aead c) (c_hs_rx_aead c)
            (c_master_secret c) (c_client_app_traffic_secret c) (c_server_app_traffic_secret c)
            (c_app_tx_aead c) (c_app_rx_aead c) (c_sf_transcript_hash c)
        in (TLS13_OK, c', ch)
    end.

Definition client_recv_sh (c : tls13_conn) (sh_msg : list Z) : Z * tls13_conn :=
  if negb (Z.eqb (c_role c) TLS13_ROLE_CLIENT && Z.eqb (c_state c) TLS13_ST_C_WAIT_SH) then
    (TLS13_ERR_STATE, c)
  else
    let '(rc_sh, sr, server_share) := decode_server_hello sh_msg in
    if negb (Z.eqb rc_sh TLS13_OK) then
      let alert := if Z.eqb rc_sh TLS13_ERR_UNSUPPORTED_VERSION
                   then TLS13_ALERT_PROTOCOL_VERSION
                   else TLS13_ALERT_ILLEGAL_PARAMETER in
      (rc_sh, conn_abort c alert)
    else
      match HybridKemSpec.hybrid_client_decaps (c_ephem_ec_sk c) (c_ephem_mlkem_dk c) server_share with
      | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER)
      | Some hybrid_ss =>
          let tr' := c_transcript c ++ sh_msg in
          let ch_sh_hash := Sha384Spec.sha384_hash tr' in
          match Tls13HkdfSpec.tls13_derive_handshake_keys [] hybrid_ss ch_sh_hash with
          | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER)
          | Some hk =>
              let c_tk := Tls13HkdfSpec.hk_client_hs_keys hk in
              let s_tk := Tls13HkdfSpec.hk_server_hs_keys hk in
              let c' :=
                mkTls13Conn
                  (c_role c) TLS13_ST_C_WAIT_EE (c_require_client_auth c) (c_cert_requested c)
                  (c_peer_cert_received c) (c_peer_cv_verified c) (c_peer_fin_verified c)
                  1 (c_app_keys_active c) 0
                  (c_key_updates_tx c) (c_key_updates_rx c) (c_last_alert c) (c_peer_pk_pinned c) 0
                  tr' (c_client_random c) sr
                  (c_expected_peer_pk c) (c_peer_pk c)
                  (repeat 0 48%nat) (repeat 0 3168%nat)
                  (Tls13HkdfSpec.hk_handshake_secret hk)
                  (Tls13HkdfSpec.hk_client_hs_traffic_secret hk)
                  (Tls13HkdfSpec.hk_server_hs_traffic_secret hk)
                  (mkAeadCtx (Tls13HkdfSpec.tk_key c_tk) (Tls13HkdfSpec.tk_iv c_tk) 0)
                  (mkAeadCtx (Tls13HkdfSpec.tk_key s_tk) (Tls13HkdfSpec.tk_iv s_tk) 0)
                  (c_master_secret c) (c_client_app_traffic_secret c) (c_server_app_traffic_secret c)
                  (c_app_tx_aead c) (c_app_rx_aead c) (c_sf_transcript_hash c)
              in (TLS13_OK, c')
          end
      end.

Definition is_client_hs_recv_state (st : Z) : bool :=
  Z.eqb st TLS13_ST_C_WAIT_EE ||
  Z.eqb st TLS13_ST_C_WAIT_CR_OR_CERT ||
  Z.eqb st TLS13_ST_C_WAIT_CERT ||
  Z.eqb st TLS13_ST_C_WAIT_CV ||
  Z.eqb st TLS13_ST_C_WAIT_FIN.

Definition client_recv_hs_record (c : tls13_conn) (aad enc : list Z) : Z * tls13_conn :=
  if negb (Z.eqb (c_role c) TLS13_ROLE_CLIENT &&
           Z.eqb (c_hs_keys_active c) 1 &&
           is_client_hs_recv_state (c_state c)) then
    (TLS13_ERR_STATE, c)
  else if (length enc <? 17)%nat then
    (TLS13_ERR_BAD_RECORD_MAC, conn_abort c TLS13_ALERT_BAD_RECORD_MAC)
  else if (4656 <? length enc)%nat then
    (TLS13_ERR_DECODE, conn_abort c TLS13_ALERT_RECORD_OVERFLOW)
  else
    match aead_unprotect (c_hs_rx_aead c) aad enc with
    | None => (TLS13_ERR_BAD_RECORD_MAC, conn_abort c TLS13_ALERT_BAD_RECORD_MAC)
    | Some (msg, ctype, hs_rx') =>
        let c1 := conn_with_hs_rx c hs_rx' in
        if Z.eqb ctype TLS13_CT_ALERT then
          let '(rc_a, _lvl, desc) := decode_alert msg in
          if Z.eqb rc_a TLS13_OK then
            (TLS13_ERR_ALERT_RECEIVED, conn_abort c1 desc)
          else
            (TLS13_ERR_DECODE, conn_abort c1 TLS13_ALERT_DECODE_ERROR)
        else if negb (Z.eqb ctype TLS13_CT_HANDSHAKE && Nat.leb 4%nat (length msg)) then
          (TLS13_ERR_UNEXPECTED_MSG, conn_abort c1 TLS13_ALERT_UNEXPECTED_MESSAGE)
        else
          let msg_type := nth 0 msg 0 in
          if Z.eqb (c_state c) TLS13_ST_C_WAIT_EE then
            if negb (Z.eqb msg_type TLS13_HS_ENCRYPTED_EXTENSIONS) then
              (TLS13_ERR_UNEXPECTED_MSG, conn_abort c1 TLS13_ALERT_UNEXPECTED_MESSAGE)
            else if negb (Z.eqb (decode_encrypted_extensions msg) TLS13_OK) then
              (TLS13_ERR_DECODE, conn_abort c1 TLS13_ALERT_DECODE_ERROR)
            else
              (TLS13_OK,
               mkTls13Conn
                 (c_role c1) TLS13_ST_C_WAIT_CR_OR_CERT (c_require_client_auth c1) (c_cert_requested c1)
                 (c_peer_cert_received c1) (c_peer_cv_verified c1) (c_peer_fin_verified c1)
                 (c_hs_keys_active c1) (c_app_keys_active c1) (c_ephem_active c1)
                 (c_key_updates_tx c1) (c_key_updates_rx c1) (c_last_alert c1) (c_peer_pk_pinned c1) 0
                 (c_transcript c1 ++ msg) (c_client_random c1) (c_server_random c1)
                 (c_expected_peer_pk c1) (c_peer_pk c1)
                 (c_ephem_ec_sk c1) (c_ephem_mlkem_dk c1)
                 (c_handshake_secret c1) (c_client_hs_traffic_secret c1) (c_server_hs_traffic_secret c1)
                 (c_hs_tx_aead c1) (c_hs_rx_aead c1)
                 (c_master_secret c1) (c_client_app_traffic_secret c1) (c_server_app_traffic_secret c1)
                 (c_app_tx_aead c1) (c_app_rx_aead c1) (c_sf_transcript_hash c1))
          else if Z.eqb (c_state c) TLS13_ST_C_WAIT_CR_OR_CERT &&
                  Z.eqb msg_type TLS13_HS_CERTIFICATE_REQUEST then
            let rc_cr := decode_certificate_request msg in
            if negb (Z.eqb rc_cr TLS13_OK) then
              (rc_cr, conn_abort c1 TLS13_ALERT_DECODE_ERROR)
            else
              (TLS13_OK,
               mkTls13Conn
                 (c_role c1) TLS13_ST_C_WAIT_CERT (c_require_client_auth c1) 1
                 (c_peer_cert_received c1) (c_peer_cv_verified c1) (c_peer_fin_verified c1)
                 (c_hs_keys_active c1) (c_app_keys_active c1) (c_ephem_active c1)
                 (c_key_updates_tx c1) (c_key_updates_rx c1) (c_last_alert c1) (c_peer_pk_pinned c1) 0
                 (c_transcript c1 ++ msg) (c_client_random c1) (c_server_random c1)
                 (c_expected_peer_pk c1) (c_peer_pk c1)
                 (c_ephem_ec_sk c1) (c_ephem_mlkem_dk c1)
                 (c_handshake_secret c1) (c_client_hs_traffic_secret c1) (c_server_hs_traffic_secret c1)
                 (c_hs_tx_aead c1) (c_hs_rx_aead c1)
                 (c_master_secret c1) (c_client_app_traffic_secret c1) (c_server_app_traffic_secret c1)
                 (c_app_tx_aead c1) (c_app_rx_aead c1) (c_sf_transcript_hash c1))
          else if Z.eqb (c_state c) TLS13_ST_C_WAIT_CR_OR_CERT ||
                  Z.eqb (c_state c) TLS13_ST_C_WAIT_CERT then
            if negb (Z.eqb msg_type TLS13_HS_CERTIFICATE) then
              (TLS13_ERR_UNEXPECTED_MSG, conn_abort c1 TLS13_ALERT_UNEXPECTED_MESSAGE)
            else
              let '(rc_cert, pk) := decode_certificate msg in
              if negb (Z.eqb rc_cert TLS13_OK) then
                (rc_cert, conn_abort c1 TLS13_ALERT_DECODE_ERROR)
              else if Z.eqb (c_peer_pk_pinned c1) 0 ||
                      negb (list_z_eqb pk (c_expected_peer_pk c1)) then
                (TLS13_ERR_PEER_PK_MISMATCH, conn_abort c1 TLS13_ALERT_DECRYPT_ERROR)
              else
                (TLS13_OK,
                 mkTls13Conn
                   (c_role c1) TLS13_ST_C_WAIT_CV (c_require_client_auth c1) (c_cert_requested c1)
                   1 (c_peer_cv_verified c1) (c_peer_fin_verified c1)
                   (c_hs_keys_active c1) (c_app_keys_active c1) (c_ephem_active c1)
                   (c_key_updates_tx c1) (c_key_updates_rx c1) (c_last_alert c1) (c_peer_pk_pinned c1) 0
                   (c_transcript c1 ++ msg) (c_client_random c1) (c_server_random c1)
                   (c_expected_peer_pk c1) pk
                   (c_ephem_ec_sk c1) (c_ephem_mlkem_dk c1)
                   (c_handshake_secret c1) (c_client_hs_traffic_secret c1) (c_server_hs_traffic_secret c1)
                   (c_hs_tx_aead c1) (c_hs_rx_aead c1)
                   (c_master_secret c1) (c_client_app_traffic_secret c1) (c_server_app_traffic_secret c1)
                   (c_app_tx_aead c1) (c_app_rx_aead c1) (c_sf_transcript_hash c1))
          else if Z.eqb (c_state c) TLS13_ST_C_WAIT_CV then
            if negb (Z.eqb msg_type TLS13_HS_CERTIFICATE_VERIFY) then
              (TLS13_ERR_UNEXPECTED_MSG, conn_abort c1 TLS13_ALERT_UNEXPECTED_MESSAGE)
            else
              let '(rc_cv, sig) := decode_certificate_verify msg in
              if negb (Z.eqb rc_cv TLS13_OK) then
                (rc_cv, conn_abort c1 TLS13_ALERT_DECODE_ERROR)
              else
                let cv_in := build_cv_input true (Sha384Spec.sha384_hash (c_transcript c1)) in
                if negb (MldsaSpec.verify_pure (c_peer_pk c1) cv_in [] sig) then
                  (TLS13_ERR_BAD_SIGNATURE, conn_abort c1 TLS13_ALERT_DECRYPT_ERROR)
                else
                  (TLS13_OK,
                   mkTls13Conn
                     (c_role c1) TLS13_ST_C_WAIT_FIN (c_require_client_auth c1) (c_cert_requested c1)
                     (c_peer_cert_received c1) 1 (c_peer_fin_verified c1)
                     (c_hs_keys_active c1) (c_app_keys_active c1) (c_ephem_active c1)
                     (c_key_updates_tx c1) (c_key_updates_rx c1) (c_last_alert c1) (c_peer_pk_pinned c1) 0
                     (c_transcript c1 ++ msg) (c_client_random c1) (c_server_random c1)
                     (c_expected_peer_pk c1) (c_peer_pk c1)
                     (c_ephem_ec_sk c1) (c_ephem_mlkem_dk c1)
                     (c_handshake_secret c1) (c_client_hs_traffic_secret c1) (c_server_hs_traffic_secret c1)
                     (c_hs_tx_aead c1) (c_hs_rx_aead c1)
                     (c_master_secret c1) (c_client_app_traffic_secret c1) (c_server_app_traffic_secret c1)
                     (c_app_tx_aead c1) (c_app_rx_aead c1) (c_sf_transcript_hash c1))
          else
            if negb (Z.eqb msg_type TLS13_HS_FINISHED) then
              (TLS13_ERR_UNEXPECTED_MSG, conn_abort c1 TLS13_ALERT_UNEXPECTED_MESSAGE)
            else
              let '(rc_fin, verify_data) := decode_finished msg in
              if negb (Z.eqb rc_fin TLS13_OK) then
                (rc_fin, conn_abort c1 TLS13_ALERT_DECODE_ERROR)
              else
                match compute_finished (c_server_hs_traffic_secret c1)
                                       (Sha384Spec.sha384_hash (c_transcript c1)) with
                | None => (TLS13_ERR_CRYPTO, conn_abort c1 TLS13_ALERT_DECRYPT_ERROR)
                | Some expected =>
                    if negb (list_z_eqb verify_data expected) then
                      (TLS13_ERR_BAD_FINISHED, conn_abort c1 TLS13_ALERT_DECRYPT_ERROR)
                    else
                      let tr' := c_transcript c1 ++ msg in
                      let sf_hash := Sha384Spec.sha384_hash tr' in
                      match Tls13HkdfSpec.tls13_derive_app_keys (c_handshake_secret c1) sf_hash with
                      | None => (TLS13_ERR_CRYPTO, conn_abort c1 TLS13_ALERT_DECRYPT_ERROR)
                      | Some ak =>
                          let c_tk := Tls13HkdfSpec.ak_client_app_keys ak in
                          let s_tk := Tls13HkdfSpec.ak_server_app_keys ak in
                          (TLS13_OK,
                           mkTls13Conn
                             (c_role c1) TLS13_ST_C_READY_FINISH
                             (c_require_client_auth c1) (c_cert_requested c1)
                             (c_peer_cert_received c1) (c_peer_cv_verified c1) 1
                             (c_hs_keys_active c1) 1 (c_ephem_active c1)
                             (c_key_updates_tx c1) (c_key_updates_rx c1) (c_last_alert c1) (c_peer_pk_pinned c1) 0
                             tr' (c_client_random c1) (c_server_random c1)
                             (c_expected_peer_pk c1) (c_peer_pk c1)
                             (c_ephem_ec_sk c1) (c_ephem_mlkem_dk c1)
                             (c_handshake_secret c1) (c_client_hs_traffic_secret c1) (c_server_hs_traffic_secret c1)
                             (c_hs_tx_aead c1) (c_hs_rx_aead c1)
                             (Tls13HkdfSpec.ak_master_secret ak)
                             (Tls13HkdfSpec.ak_client_app_traffic_secret_0 ak)
                             (Tls13HkdfSpec.ak_server_app_traffic_secret_0 ak)
                             (mkAeadCtx (Tls13HkdfSpec.tk_key c_tk) (Tls13HkdfSpec.tk_iv c_tk) 0)
                             (mkAeadCtx (Tls13HkdfSpec.tk_key s_tk) (Tls13HkdfSpec.tk_iv s_tk) 0)
                             sf_hash)
                      end
                end
    end.

Definition client_finish
  (c : tls13_conn) (opt_client_id : option (list Z * list Z * list Z))
  : Z * tls13_conn * list (list Z * list Z) :=
  if negb (Z.eqb (c_role c) TLS13_ROLE_CLIENT &&
           Z.eqb (c_state c) TLS13_ST_C_READY_FINISH &&
           Z.eqb (c_hs_keys_active c) 1 &&
           Z.eqb (c_app_keys_active c) 1 &&
           Z.eqb (c_ephem_active c) 0 &&
           Z.eqb (c_peer_cert_received c) 1 &&
           Z.eqb (c_peer_cv_verified c) 1 &&
           Z.eqb (c_peer_fin_verified c) 1) then
    (TLS13_ERR_STATE, c, [])
  else
    let finish_with :=
      fun (tr_pre : list Z) (tx_aead : tls13_aead_ctx) (prefix_recs : list (list Z * list Z)) =>
        match compute_finished (c_client_hs_traffic_secret c) (Sha384Spec.sha384_hash tr_pre) with
        | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [])
        | Some vd =>
            let cf_msg := encode_finished vd in
            match aead_protect tx_aead cf_msg TLS13_CT_HANDSHAKE with
            | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [])
            | Some (cf_aad, cf_enc, _tx') =>
                let c_done :=
                  mkTls13Conn
                    (c_role c) TLS13_ST_CONNECTED
                    (c_require_client_auth c) (c_cert_requested c)
                    (c_peer_cert_received c) (c_peer_cv_verified c) (c_peer_fin_verified c)
                    0 (c_app_keys_active c) 0
                    (c_key_updates_tx c) (c_key_updates_rx c) (c_last_alert c) (c_peer_pk_pinned c) 0
                    (tr_pre ++ cf_msg) (c_client_random c) (c_server_random c)
                    (c_expected_peer_pk c) (c_peer_pk c)
                    (repeat 0 48%nat) (repeat 0 3168%nat)
                    (repeat 0 48%nat) (repeat 0 48%nat) (repeat 0 48%nat)
                    aead_ctx_zero aead_ctx_zero
                    (repeat 0 48%nat) (c_client_app_traffic_secret c) (c_server_app_traffic_secret c)
                    (c_app_tx_aead c) (c_app_rx_aead c) (repeat 0 48%nat)
                in (TLS13_OK, c_done, prefix_recs ++ [(cf_aad, cf_enc)])
            end
        end
    in
    if Z.eqb (c_cert_requested c) 0 then
      finish_with (c_transcript c) (c_hs_tx_aead c) []
    else
      match opt_client_id with
      | None => (TLS13_ERR_INVALID_ARG, c, [])
      | Some (cli_pk, cli_sk, cli_rnd) =>
          if negb (Nat.eqb (length cli_pk) 2592%nat) then (TLS13_ERR_INVALID_ARG, c, [])
          else
            let cert_msg := encode_certificate cli_pk in
            let tr1 := c_transcript c ++ cert_msg in
            match aead_protect (c_hs_tx_aead c) cert_msg TLS13_CT_HANDSHAKE with
            | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [])
            | Some (cert_aad, cert_enc, tx1) =>
                let cv_in := build_cv_input false (Sha384Spec.sha384_hash tr1) in
                match MldsaSpec.sign_pure cli_sk cv_in [] cli_rnd with
                | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [])
                | Some sig =>
                    let cv_msg := encode_certificate_verify sig in
                    let tr2 := tr1 ++ cv_msg in
                    match aead_protect tx1 cv_msg TLS13_CT_HANDSHAKE with
                    | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [])
                    | Some (cv_aad, cv_enc, tx2) =>
                        finish_with tr2 tx2 [(cert_aad, cert_enc); (cv_aad, cv_enc)]
                    end
                end
            end
      end.

Definition server_recv_ch
  (c : tls13_conn)
  (ch_msg server_random server_ec_sk mlkem_m server_pk server_sk server_sig_rnd : list Z)
  : Z * tls13_conn * list Z * list (list Z * list Z) :=
  if negb (Z.eqb (c_role c) TLS13_ROLE_SERVER &&
           Z.eqb (c_state c) TLS13_ST_S_WAIT_CH &&
           Z.eqb (c_ephem_active c) 0) then
    (TLS13_ERR_STATE, c, [], [])
  else if negb (Nat.eqb (length server_pk) 2592%nat) then
    (TLS13_ERR_INVALID_ARG, c, [], [])
  else
    let rc_rand := check_server_random server_random in
    if negb (Z.eqb rc_rand TLS13_OK) then
      (rc_rand, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [], [])
    else
      let '(rc_ch, client_random, client_share) := decode_client_hello ch_msg in
      if negb (Z.eqb rc_ch TLS13_OK) then
        let alert := if Z.eqb rc_ch TLS13_ERR_UNSUPPORTED_VERSION
                     then TLS13_ALERT_PROTOCOL_VERSION
                     else TLS13_ALERT_ILLEGAL_PARAMETER in
        (rc_ch, conn_abort c alert, [], [])
      else
        match HybridKemSpec.hybrid_server_encaps server_ec_sk mlkem_m client_share with
        | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [], [])
        | Some (server_share, hybrid_ss) =>
            let sh_msg := encode_server_hello server_random server_share in
            let tr_sh := c_transcript c ++ ch_msg ++ sh_msg in
            let ch_sh_hash := Sha384Spec.sha384_hash tr_sh in
            match Tls13HkdfSpec.tls13_derive_handshake_keys [] hybrid_ss ch_sh_hash with
            | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [], [])
            | Some hk =>
                let s_htk := Tls13HkdfSpec.hk_server_hs_keys hk in
                let c_htk := Tls13HkdfSpec.hk_client_hs_keys hk in
                let tx0 := mkAeadCtx (Tls13HkdfSpec.tk_key s_htk) (Tls13HkdfSpec.tk_iv s_htk) 0 in
                let rx0 := mkAeadCtx (Tls13HkdfSpec.tk_key c_htk) (Tls13HkdfSpec.tk_iv c_htk) 0 in
                let ee_msg := encode_encrypted_extensions in
                let tr_ee := tr_sh ++ ee_msg in
                match aead_protect tx0 ee_msg TLS13_CT_HANDSHAKE with
                | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [], [])
                | Some (ee_aad, ee_enc, tx1) =>
                    let opt_cr : option (list Z * tls13_aead_ctx * list (list Z * list Z) * Z) :=
                      if Z.eqb (c_require_client_auth c) 0 then
                        Some (tr_ee, tx1, [(ee_aad, ee_enc)], 0)
                      else
                        let cr_msg := encode_certificate_request in
                        match aead_protect tx1 cr_msg TLS13_CT_HANDSHAKE with
                        | None => None
                        | Some (cr_aad, cr_enc, tx2) =>
                            Some (tr_ee ++ cr_msg, tx2, [(ee_aad, ee_enc); (cr_aad, cr_enc)], 1)
                        end
                    in
                    match opt_cr with
                    | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [], [])
                    | Some (tr_pre_cert, tx_pre_cert, recs_pre_cert, cert_req_flag) =>
                        let cert_msg := encode_certificate server_pk in
                        let tr_cert := tr_pre_cert ++ cert_msg in
                        match aead_protect tx_pre_cert cert_msg TLS13_CT_HANDSHAKE with
                        | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [], [])
                        | Some (cert_aad, cert_enc, tx_cert) =>
                            let cv_in := build_cv_input true (Sha384Spec.sha384_hash tr_cert) in
                            match MldsaSpec.sign_pure server_sk cv_in [] server_sig_rnd with
                            | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [], [])
                            | Some sig =>
                                let cv_msg := encode_certificate_verify sig in
                                let tr_cv := tr_cert ++ cv_msg in
                                match aead_protect tx_cert cv_msg TLS13_CT_HANDSHAKE with
                                | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [], [])
                                | Some (cv_aad, cv_enc, tx_cv) =>
                                    match compute_finished (Tls13HkdfSpec.hk_server_hs_traffic_secret hk)
                                                           (Sha384Spec.sha384_hash tr_cv) with
                                    | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [], [])
                                    | Some s_vd =>
                                        let sf_msg := encode_finished s_vd in
                                        let tr_sf := tr_cv ++ sf_msg in
                                        match aead_protect tx_cv sf_msg TLS13_CT_HANDSHAKE with
                                        | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [], [])
                                        | Some (sf_aad, sf_enc, tx_sf) =>
                                            let sf_hash := Sha384Spec.sha384_hash tr_sf in
                                            match Tls13HkdfSpec.tls13_derive_app_keys
                                                    (Tls13HkdfSpec.hk_handshake_secret hk) sf_hash with
                                            | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [], [])
                                            | Some ak =>
                                                let s_atk := Tls13HkdfSpec.ak_server_app_keys ak in
                                                let c_atk := Tls13HkdfSpec.ak_client_app_keys ak in
                                                let next_st :=
                                                  if Z.eqb (c_require_client_auth c) 0
                                                  then TLS13_ST_S_WAIT_CLIENT_FIN
                                                  else TLS13_ST_S_WAIT_CLIENT_CERT in
                                                let c' :=
                                                  mkTls13Conn
                                                    (c_role c) next_st (c_require_client_auth c) cert_req_flag
                                                    (c_peer_cert_received c) (c_peer_cv_verified c) (c_peer_fin_verified c)
                                                    1 1 0
                                                    (c_key_updates_tx c) (c_key_updates_rx c) (c_last_alert c) (c_peer_pk_pinned c) 0
                                                    tr_sf client_random server_random
                                                    (c_expected_peer_pk c) (c_peer_pk c)
                                                    (repeat 0 48%nat) (repeat 0 3168%nat)
                                                    (Tls13HkdfSpec.hk_handshake_secret hk)
                                                    (Tls13HkdfSpec.hk_client_hs_traffic_secret hk)
                                                    (Tls13HkdfSpec.hk_server_hs_traffic_secret hk)
                                                    tx_sf rx0
                                                    (Tls13HkdfSpec.ak_master_secret ak)
                                                    (Tls13HkdfSpec.ak_client_app_traffic_secret_0 ak)
                                                    (Tls13HkdfSpec.ak_server_app_traffic_secret_0 ak)
                                                    (mkAeadCtx (Tls13HkdfSpec.tk_key s_atk) (Tls13HkdfSpec.tk_iv s_atk) 0)
                                                    (mkAeadCtx (Tls13HkdfSpec.tk_key c_atk) (Tls13HkdfSpec.tk_iv c_atk) 0)
                                                    sf_hash
                                                in
                                                (TLS13_OK, c', sh_msg,
                                                 recs_pre_cert ++
                                                 [(cert_aad, cert_enc); (cv_aad, cv_enc); (sf_aad, sf_enc)])
                                            end
                                        end
                                    end
                                end
                            end
                        end
                    end
                end
            end
        end.

Definition is_server_hs_recv_state (st : Z) : bool :=
  Z.eqb st TLS13_ST_S_WAIT_CLIENT_CERT ||
  Z.eqb st TLS13_ST_S_WAIT_CLIENT_CV ||
  Z.eqb st TLS13_ST_S_WAIT_CLIENT_FIN.

Definition server_recv_client_record (c : tls13_conn) (aad enc : list Z) : Z * tls13_conn :=
  if negb (Z.eqb (c_role c) TLS13_ROLE_SERVER &&
           Z.eqb (c_hs_keys_active c) 1 &&
           Z.eqb (c_app_keys_active c) 1 &&
           Z.eqb (c_ephem_active c) 0 &&
           is_server_hs_recv_state (c_state c) &&
           (negb (Z.eqb (c_state c) TLS13_ST_S_WAIT_CLIENT_FIN && Z.eqb (c_require_client_auth c) 1) ||
            (Z.eqb (c_peer_cert_received c) 1 && Z.eqb (c_peer_cv_verified c) 1))) then
    (TLS13_ERR_STATE, c)
  else if (length enc <? 17)%nat then
    (TLS13_ERR_BAD_RECORD_MAC, conn_abort c TLS13_ALERT_BAD_RECORD_MAC)
  else if (4656 <? length enc)%nat then
    (TLS13_ERR_DECODE, conn_abort c TLS13_ALERT_RECORD_OVERFLOW)
  else
    match aead_unprotect (c_hs_rx_aead c) aad enc with
    | None => (TLS13_ERR_BAD_RECORD_MAC, conn_abort c TLS13_ALERT_BAD_RECORD_MAC)
    | Some (msg, ctype, hs_rx') =>
        let c1 := conn_with_hs_rx c hs_rx' in
        if Z.eqb ctype TLS13_CT_ALERT then
          let '(rc_a, _lvl, desc) := decode_alert msg in
          if Z.eqb rc_a TLS13_OK then
            (TLS13_ERR_ALERT_RECEIVED, conn_abort c1 desc)
          else
            (TLS13_ERR_DECODE, conn_abort c1 TLS13_ALERT_DECODE_ERROR)
        else if negb (Z.eqb ctype TLS13_CT_HANDSHAKE && Nat.leb 4%nat (length msg)) then
          (TLS13_ERR_UNEXPECTED_MSG, conn_abort c1 TLS13_ALERT_UNEXPECTED_MESSAGE)
        else
          let msg_type := nth 0 msg 0 in
          if Z.eqb (c_state c) TLS13_ST_S_WAIT_CLIENT_CERT then
            if negb (Z.eqb msg_type TLS13_HS_CERTIFICATE) then
              (TLS13_ERR_UNEXPECTED_MSG, conn_abort c1 TLS13_ALERT_UNEXPECTED_MESSAGE)
            else
              let '(rc_cert, pk) := decode_certificate msg in
              if negb (Z.eqb rc_cert TLS13_OK) then
                (rc_cert, conn_abort c1 TLS13_ALERT_DECODE_ERROR)
              else if Z.eqb (c_peer_pk_pinned c1) 0 ||
                      negb (list_z_eqb pk (c_expected_peer_pk c1)) then
                (TLS13_ERR_PEER_PK_MISMATCH, conn_abort c1 TLS13_ALERT_DECRYPT_ERROR)
              else
                (TLS13_OK,
                 mkTls13Conn
                   (c_role c1) TLS13_ST_S_WAIT_CLIENT_CV (c_require_client_auth c1) (c_cert_requested c1)
                   1 (c_peer_cv_verified c1) (c_peer_fin_verified c1)
                   (c_hs_keys_active c1) (c_app_keys_active c1) (c_ephem_active c1)
                   (c_key_updates_tx c1) (c_key_updates_rx c1) (c_last_alert c1) (c_peer_pk_pinned c1) 0
                   (c_transcript c1 ++ msg) (c_client_random c1) (c_server_random c1)
                   (c_expected_peer_pk c1) pk
                   (c_ephem_ec_sk c1) (c_ephem_mlkem_dk c1)
                   (c_handshake_secret c1) (c_client_hs_traffic_secret c1) (c_server_hs_traffic_secret c1)
                   (c_hs_tx_aead c1) (c_hs_rx_aead c1)
                   (c_master_secret c1) (c_client_app_traffic_secret c1) (c_server_app_traffic_secret c1)
                   (c_app_tx_aead c1) (c_app_rx_aead c1) (c_sf_transcript_hash c1))
          else if Z.eqb (c_state c) TLS13_ST_S_WAIT_CLIENT_CV then
            if negb (Z.eqb msg_type TLS13_HS_CERTIFICATE_VERIFY) then
              (TLS13_ERR_UNEXPECTED_MSG, conn_abort c1 TLS13_ALERT_UNEXPECTED_MESSAGE)
            else
              let '(rc_cv, sig) := decode_certificate_verify msg in
              if negb (Z.eqb rc_cv TLS13_OK) then
                (rc_cv, conn_abort c1 TLS13_ALERT_DECODE_ERROR)
              else
                let cv_in := build_cv_input false (Sha384Spec.sha384_hash (c_transcript c1)) in
                if negb (MldsaSpec.verify_pure (c_peer_pk c1) cv_in [] sig) then
                  (TLS13_ERR_BAD_SIGNATURE, conn_abort c1 TLS13_ALERT_DECRYPT_ERROR)
                else
                  (TLS13_OK,
                   mkTls13Conn
                     (c_role c1) TLS13_ST_S_WAIT_CLIENT_FIN (c_require_client_auth c1) (c_cert_requested c1)
                     (c_peer_cert_received c1) 1 (c_peer_fin_verified c1)
                     (c_hs_keys_active c1) (c_app_keys_active c1) (c_ephem_active c1)
                     (c_key_updates_tx c1) (c_key_updates_rx c1) (c_last_alert c1) (c_peer_pk_pinned c1) 0
                     (c_transcript c1 ++ msg) (c_client_random c1) (c_server_random c1)
                     (c_expected_peer_pk c1) (c_peer_pk c1)
                     (c_ephem_ec_sk c1) (c_ephem_mlkem_dk c1)
                     (c_handshake_secret c1) (c_client_hs_traffic_secret c1) (c_server_hs_traffic_secret c1)
                     (c_hs_tx_aead c1) (c_hs_rx_aead c1)
                     (c_master_secret c1) (c_client_app_traffic_secret c1) (c_server_app_traffic_secret c1)
                     (c_app_tx_aead c1) (c_app_rx_aead c1) (c_sf_transcript_hash c1))
          else
            if negb (Z.eqb msg_type TLS13_HS_FINISHED) then
              (TLS13_ERR_UNEXPECTED_MSG, conn_abort c1 TLS13_ALERT_UNEXPECTED_MESSAGE)
            else
              let '(rc_fin, verify_data) := decode_finished msg in
              if negb (Z.eqb rc_fin TLS13_OK) then
                (rc_fin, conn_abort c1 TLS13_ALERT_DECODE_ERROR)
              else
                match compute_finished (c_client_hs_traffic_secret c1)
                                       (Sha384Spec.sha384_hash (c_transcript c1)) with
                | None => (TLS13_ERR_CRYPTO, conn_abort c1 TLS13_ALERT_DECRYPT_ERROR)
                | Some expected =>
                    if negb (list_z_eqb verify_data expected) then
                      (TLS13_ERR_BAD_FINISHED, conn_abort c1 TLS13_ALERT_DECRYPT_ERROR)
                    else
                      (TLS13_OK,
                       mkTls13Conn
                         (c_role c1) TLS13_ST_CONNECTED
                         (c_require_client_auth c1) (c_cert_requested c1)
                         (c_peer_cert_received c1) (c_peer_cv_verified c1) 1
                         0 (c_app_keys_active c1) 0
                         (c_key_updates_tx c1) (c_key_updates_rx c1) (c_last_alert c1) (c_peer_pk_pinned c1) 0
                         (c_transcript c1 ++ msg) (c_client_random c1) (c_server_random c1)
                         (c_expected_peer_pk c1) (c_peer_pk c1)
                         (repeat 0 48%nat) (repeat 0 3168%nat)
                         (repeat 0 48%nat) (repeat 0 48%nat) (repeat 0 48%nat)
                         aead_ctx_zero aead_ctx_zero
                         (repeat 0 48%nat) (c_client_app_traffic_secret c1) (c_server_app_traffic_secret c1)
                         (c_app_tx_aead c1) (c_app_rx_aead c1) (repeat 0 48%nat))
                end
    end.

Definition key_update_tx (c : tls13_conn) : Z * tls13_conn :=
  if negb (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1) then
    (TLS13_ERR_STATE, c)
  else if TLS13_MAX_KEY_UPDATES <=? c_key_updates_tx c then
    (TLS13_ERR_KEY_UPDATE_LIMIT, c)
  else
    let cur_sec := if Z.eqb (c_role c) TLS13_ROLE_CLIENT
                   then c_client_app_traffic_secret c
                   else c_server_app_traffic_secret c in
    match derive_next_traffic_secret cur_sec with
    | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER)
    | Some next_sec =>
        match Tls13HkdfSpec.tls13_derive_traffic_keys next_sec with
        | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER)
        | Some tk =>
            let new_c_app := if Z.eqb (c_role c) TLS13_ROLE_CLIENT
                             then next_sec else c_client_app_traffic_secret c in
            let new_s_app := if Z.eqb (c_role c) TLS13_ROLE_CLIENT
                             then c_server_app_traffic_secret c else next_sec in
            (TLS13_OK,
             mkTls13Conn
               (c_role c) (c_state c) (c_require_client_auth c) (c_cert_requested c)
               (c_peer_cert_received c) (c_peer_cv_verified c) (c_peer_fin_verified c)
               (c_hs_keys_active c) (c_app_keys_active c) (c_ephem_active c)
               (c_key_updates_tx c + 1) (c_key_updates_rx c) (c_last_alert c) (c_peer_pk_pinned c)
               (c_pending_key_update_tx c)
               (c_transcript c) (c_client_random c) (c_server_random c)
               (c_expected_peer_pk c) (c_peer_pk c)
               (c_ephem_ec_sk c) (c_ephem_mlkem_dk c)
               (c_handshake_secret c) (c_client_hs_traffic_secret c) (c_server_hs_traffic_secret c)
               (c_hs_tx_aead c) (c_hs_rx_aead c)
               (c_master_secret c) new_c_app new_s_app
               (mkAeadCtx (Tls13HkdfSpec.tk_key tk) (Tls13HkdfSpec.tk_iv tk) 0)
               (c_app_rx_aead c) (c_sf_transcript_hash c))
        end
    end.

Definition key_update_rx (c : tls13_conn) : Z * tls13_conn :=
  if negb (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1) then
    (TLS13_ERR_STATE, c)
  else if TLS13_MAX_KEY_UPDATES <=? c_key_updates_rx c then
    (TLS13_ERR_KEY_UPDATE_LIMIT, c)
  else
    let cur_sec := if Z.eqb (c_role c) TLS13_ROLE_CLIENT
                   then c_server_app_traffic_secret c
                   else c_client_app_traffic_secret c in
    match derive_next_traffic_secret cur_sec with
    | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER)
    | Some next_sec =>
        match Tls13HkdfSpec.tls13_derive_traffic_keys next_sec with
        | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER)
        | Some tk =>
            let new_c_app := if Z.eqb (c_role c) TLS13_ROLE_CLIENT
                             then c_client_app_traffic_secret c else next_sec in
            let new_s_app := if Z.eqb (c_role c) TLS13_ROLE_CLIENT
                             then next_sec else c_server_app_traffic_secret c in
            (TLS13_OK,
             mkTls13Conn
               (c_role c) (c_state c) (c_require_client_auth c) (c_cert_requested c)
               (c_peer_cert_received c) (c_peer_cv_verified c) (c_peer_fin_verified c)
               (c_hs_keys_active c) (c_app_keys_active c) (c_ephem_active c)
               (c_key_updates_tx c) (c_key_updates_rx c + 1) (c_last_alert c) (c_peer_pk_pinned c)
               (c_pending_key_update_tx c)
               (c_transcript c) (c_client_random c) (c_server_random c)
               (c_expected_peer_pk c) (c_peer_pk c)
               (c_ephem_ec_sk c) (c_ephem_mlkem_dk c)
               (c_handshake_secret c) (c_client_hs_traffic_secret c) (c_server_hs_traffic_secret c)
               (c_hs_tx_aead c) (c_hs_rx_aead c)
               (c_master_secret c) new_c_app new_s_app
               (c_app_tx_aead c)
               (mkAeadCtx (Tls13HkdfSpec.tk_key tk) (Tls13HkdfSpec.tk_iv tk) 0)
               (c_sf_transcript_hash c))
        end
    end.

Definition app_send (c : tls13_conn) (payload : list Z)
  : Z * tls13_conn * list Z * list Z :=
  if negb (Z.eqb (c_state c) TLS13_ST_CONNECTED &&
           Z.eqb (c_app_keys_active c) 1 &&
           Z.eqb (c_pending_key_update_tx c) 0) then
    (TLS13_ERR_STATE, c, [], [])
  else if (4096 <? length payload)%nat then
    (TLS13_ERR_INVALID_ARG, c, [], [])
  else if TLS13_MAX_APP_SEQ <=? aead_seq (c_app_tx_aead c) then
    (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [], [])
  else
    match aead_protect (c_app_tx_aead c) payload TLS13_CT_APPLICATION_DATA with
    | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [], [])
    | Some (aad, enc, tx') =>
        let c' :=
          mkTls13Conn
            (c_role c) (c_state c) (c_require_client_auth c) (c_cert_requested c)
            (c_peer_cert_received c) (c_peer_cv_verified c) (c_peer_fin_verified c)
            (c_hs_keys_active c) (c_app_keys_active c) (c_ephem_active c)
            (c_key_updates_tx c) (c_key_updates_rx c) (c_last_alert c) (c_peer_pk_pinned c)
            (c_pending_key_update_tx c)
            (c_transcript c) (c_client_random c) (c_server_random c)
            (c_expected_peer_pk c) (c_peer_pk c)
            (c_ephem_ec_sk c) (c_ephem_mlkem_dk c)
            (c_handshake_secret c) (c_client_hs_traffic_secret c) (c_server_hs_traffic_secret c)
            (c_hs_tx_aead c) (c_hs_rx_aead c)
            (c_master_secret c) (c_client_app_traffic_secret c) (c_server_app_traffic_secret c)
            tx' (c_app_rx_aead c) (c_sf_transcript_hash c)
        in (TLS13_OK, c', aad, enc)
    end.

Definition send_key_update (c : tls13_conn) (request_update : Z)
  : Z * tls13_conn * list Z * list Z :=
  if negb (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1) then
    (TLS13_ERR_STATE, c, [], [])
  else if negb (Z.eqb (c_pending_key_update_tx c) 0) &&
          negb (Z.eqb request_update TLS13_KEY_UPDATE_NOT_REQUESTED) then
    (TLS13_ERR_INVALID_ARG, c, [], [])
  else
    let '(rc_enc, ku_msg) := encode_key_update request_update in
    if negb (Z.eqb rc_enc TLS13_OK) then (rc_enc, c, [], [])
    else if TLS13_MAX_KEY_UPDATES <=? c_key_updates_tx c then
      (TLS13_ERR_KEY_UPDATE_LIMIT, c, [], [])
    else if TLS13_MAX_APP_SEQ <=? aead_seq (c_app_tx_aead c) then
      (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [], [])
    else
      match aead_protect (c_app_tx_aead c) ku_msg TLS13_CT_HANDSHAKE with
      | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [], [])
      | Some (aad, enc, _tx_mid) =>
          let '(rc_r, c') := key_update_tx c in
          if negb (Z.eqb rc_r TLS13_OK) then
            (TLS13_ERR_CRYPTO, conn_abort c' TLS13_ALERT_ILLEGAL_PARAMETER, [], [])
          else
            (TLS13_OK, conn_with_pending_ku c' 0, aad, enc)
      end.

Definition send_close_notify (c : tls13_conn)
  : Z * tls13_conn * list Z * list Z :=
  if negb (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1) then
    (TLS13_ERR_STATE, c, [], [])
  else if TLS13_MAX_APP_SEQ <=? aead_seq (c_app_tx_aead c) then
    (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [], [])
  else
    let alert_msg := encode_alert TLS13_ALERT_WARNING TLS13_ALERT_CLOSE_NOTIFY in
    match aead_protect (c_app_tx_aead c) alert_msg TLS13_CT_ALERT with
    | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [], [])
    | Some (aad, enc, _tx') =>
        (TLS13_OK, conn_close c, aad, enc)
    end.

Definition app_recv (c : tls13_conn) (aad enc : list Z)
  : Z * tls13_conn * Z * list Z * Z :=
  if negb (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1) then
    (TLS13_ERR_STATE, c, 0, [], 0)
  else if (length enc <? 17)%nat then
    (TLS13_ERR_BAD_RECORD_MAC, conn_abort c TLS13_ALERT_BAD_RECORD_MAC, 0, [], 0)
  else if (4113 <? length enc)%nat then
    (TLS13_ERR_DECODE, conn_abort c TLS13_ALERT_RECORD_OVERFLOW, 0, [], 0)
  else if TLS13_MAX_APP_SEQ <=? aead_seq (c_app_rx_aead c) then
    (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, 0, [], 0)
  else
    match aead_unprotect (c_app_rx_aead c) aad enc with
    | None => (TLS13_ERR_BAD_RECORD_MAC, conn_abort c TLS13_ALERT_BAD_RECORD_MAC, 0, [], 0)
    | Some (content, ctype, rx') =>
        let c1 := conn_with_app_rx c rx' in
        if Z.eqb ctype TLS13_CT_APPLICATION_DATA then
          if (4096 <? length content)%nat then
            (TLS13_ERR_DECODE, conn_abort c1 TLS13_ALERT_DECODE_ERROR, ctype, [], 0)
          else (TLS13_OK, c1, ctype, content, 0)
        else if Z.eqb ctype TLS13_CT_HANDSHAKE then
          let '(rc_ku, req) := decode_key_update content in
          if negb (Z.eqb rc_ku TLS13_OK) then
            (TLS13_ERR_DECODE, conn_abort c1 TLS13_ALERT_ILLEGAL_PARAMETER, ctype, [], 0)
          else
            let '(rc_r, c2) := key_update_rx c1 in
            if negb (Z.eqb rc_r TLS13_OK) then
              (TLS13_ERR_KEY_UPDATE_LIMIT, conn_abort c1 TLS13_ALERT_ILLEGAL_PARAMETER, ctype, [], 0)
            else
              let c3 := if Z.eqb req TLS13_KEY_UPDATE_REQUESTED
                        then conn_with_pending_ku c2 1
                        else c2 in
              (TLS13_OK, c3, ctype, [], req)
        else if Z.eqb ctype TLS13_CT_ALERT then
          let '(rc_a, lvl, desc) := decode_alert content in
          if negb (Z.eqb rc_a TLS13_OK) then
            (TLS13_ERR_DECODE, conn_abort c1 TLS13_ALERT_DECODE_ERROR, ctype, [], 0)
          else if Z.eqb lvl TLS13_ALERT_WARNING && Z.eqb desc TLS13_ALERT_CLOSE_NOTIFY then
            (TLS13_OK, conn_close (conn_with_alert c1 desc), ctype, content, 0)
          else
            (TLS13_ERR_ALERT_RECEIVED, conn_abort c1 desc, ctype, content, 0)
        else
          (TLS13_ERR_UNEXPECTED_MSG, conn_abort c1 TLS13_ALERT_UNEXPECTED_MESSAGE, ctype, [], 0)
    end.

(* ========================================================================= *)
(* 6. Helper Lemmas for Length & Invariant Preservation                      *)
(* ========================================================================= *)

Lemma decode_client_hello_lens : forall msg cr cs,
  decode_client_hello msg = (TLS13_OK, cr, cs) ->
  length cr = 32%nat /\ length cs = 1665%nat.
Proof.
  intros msg cr cs H.
  unfold decode_client_hello in H.
  destruct (negb (Nat.eqb (length msg) 1745%nat)) eqn:Hlen; [discriminate |].
  apply negb_false_iff, Nat.eqb_eq in Hlen.
  repeat (cbv zeta in H;
          match type of H with
          | (if ?b then _ else _) = _ =>
              destruct b; [discriminate |]
          end).
  assert (Hcr : firstn 32 (skipn 2 (skipn 4 msg)) = cr)
    by (exact (f_equal (fun t => snd (fst t)) H)).
  assert (Hcs : skipn 42 (skipn 34 (skipn 4 msg)) = cs)
    by (exact (f_equal snd H)).
  subst cr cs.
  split; [rewrite length_firstn, !length_skipn, Hlen; lia | rewrite !length_skipn, Hlen; lia].
Qed.

Lemma decode_server_hello_lens : forall msg sr ss,
  decode_server_hello msg = (TLS13_OK, sr, ss) ->
  length sr = 32%nat /\ length ss = 1665%nat.
Proof.
  intros msg sr ss H.
  unfold decode_server_hello in H.
  destruct (negb (Nat.eqb (length msg) 1723%nat)) eqn:Hlen; [discriminate |].
  apply negb_false_iff, Nat.eqb_eq in Hlen.
  repeat (cbv zeta in H;
          match type of H with
          | (if ?b then _ else _) = _ =>
              let E := fresh "E" in
              destruct b eqn:E;
                [try discriminate;
                 pose proof (f_equal (fun t => fst (fst t)) H) as Hrc;
                 cbn [fst] in Hrc; rewrite Hrc in E; discriminate
                |]
          end).
  assert (Hsr : firstn 32 (skipn 2 (skipn 4 msg)) = sr)
    by (exact (f_equal (fun t => snd (fst t)) H)).
  assert (Hss : skipn 20 (skipn 34 (skipn 4 msg)) = ss)
    by (exact (f_equal snd H)).
  subst sr ss.
  split; [rewrite length_firstn, !length_skipn, Hlen; lia | rewrite !length_skipn, Hlen; lia].
Qed.

Lemma decode_certificate_len : forall msg pk,
  decode_certificate msg = (TLS13_OK, pk) ->
  length pk = 2592%nat.
Proof.
  intros msg pk H.
  unfold decode_certificate in H.
  destruct (negb (Nat.eqb (length msg) 2605%nat)) eqn:Hlen; [discriminate |].
  apply negb_false_iff, Nat.eqb_eq in Hlen.
  repeat (cbv zeta in H;
          match type of H with
          | (if ?b then _ else _) = _ =>
              destruct b; [discriminate |]
          end).
  assert (Hpk : firstn 2592 (skipn 7 (skipn 4 msg)) = pk)
    by (exact (f_equal snd H)).
  subst pk.
  rewrite length_firstn, !length_skipn, Hlen. lia.
Qed.

Lemma tls13_derive_handshake_keys_lens : forall psk ss th hk,
  Tls13HkdfSpec.tls13_derive_handshake_keys psk ss th = Some hk ->
  length (Tls13HkdfSpec.hk_handshake_secret hk) = 48%nat /\
  length (Tls13HkdfSpec.hk_client_hs_traffic_secret hk) = 48%nat /\
  length (Tls13HkdfSpec.hk_server_hs_traffic_secret hk) = 48%nat /\
  length (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.hk_client_hs_keys hk)) = 32%nat /\
  length (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.hk_client_hs_keys hk)) = 12%nat /\
  length (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.hk_server_hs_keys hk)) = 32%nat /\
  length (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.hk_server_hs_keys hk)) = 12%nat.
Proof.
  intros psk ss th hk H.
  unfold Tls13HkdfSpec.tls13_derive_handshake_keys in H.
  destruct (Tls13HkdfSpec.tls13_derive_secret _ _ _) as [de |]; [| discriminate].
  destruct (Tls13HkdfSpec.tls13_derive_secret _ Tls13HkdfSpec.tls13_label_c_hs_traffic th) as [chs |] eqn:E1; [| discriminate].
  destruct (Tls13HkdfSpec.tls13_derive_secret _ Tls13HkdfSpec.tls13_label_s_hs_traffic th) as [shs |] eqn:E2; [| discriminate].
  destruct (Tls13HkdfSpec.tls13_derive_traffic_keys chs) as [ctk |] eqn:E3; [| discriminate].
  destruct (Tls13HkdfSpec.tls13_derive_traffic_keys shs) as [stk |] eqn:E4; [| discriminate].
  injection H as <-. simpl.
  pose proof (Tls13HkdfSpec.tls13_derive_secret_len_48 _ _ _ _ E1) as L1.
  pose proof (Tls13HkdfSpec.tls13_derive_secret_len_48 _ _ _ _ E2) as L2.
  pose proof (Tls13HkdfSpec.tls13_traffic_keys_len_32_12 _ _ E3) as [L3 L4].
  pose proof (Tls13HkdfSpec.tls13_traffic_keys_len_32_12 _ _ E4) as [L5 L6].
  repeat split; try assumption; apply HmacHkdfSpec.hkdf_extract_len_48.
Qed.

Lemma tls13_derive_app_keys_lens : forall hs sf ak,
  Tls13HkdfSpec.tls13_derive_app_keys hs sf = Some ak ->
  length (Tls13HkdfSpec.ak_master_secret ak) = 48%nat /\
  length (Tls13HkdfSpec.ak_client_app_traffic_secret_0 ak) = 48%nat /\
  length (Tls13HkdfSpec.ak_server_app_traffic_secret_0 ak) = 48%nat /\
  length (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_client_app_keys ak)) = 32%nat /\
  length (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_client_app_keys ak)) = 12%nat /\
  length (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_server_app_keys ak)) = 32%nat /\
  length (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_server_app_keys ak)) = 12%nat.
Proof.
  intros hs sf ak H.
  unfold Tls13HkdfSpec.tls13_derive_app_keys in H.
  destruct (Tls13HkdfSpec.tls13_derive_secret hs _ _) as [dhs |]; [| discriminate].
  destruct (Tls13HkdfSpec.tls13_derive_secret _ Tls13HkdfSpec.tls13_label_c_ap_traffic sf) as [cap |] eqn:E1; [| discriminate].
  destruct (Tls13HkdfSpec.tls13_derive_secret _ Tls13HkdfSpec.tls13_label_s_ap_traffic sf) as [sap |] eqn:E2; [| discriminate].
  destruct (Tls13HkdfSpec.tls13_derive_traffic_keys cap) as [ctk |] eqn:E3; [| discriminate].
  destruct (Tls13HkdfSpec.tls13_derive_traffic_keys sap) as [stk |] eqn:E4; [| discriminate].
  injection H as <-. simpl.
  pose proof (Tls13HkdfSpec.tls13_derive_secret_len_48 _ _ _ _ E1) as L1.
  pose proof (Tls13HkdfSpec.tls13_derive_secret_len_48 _ _ _ _ E2) as L2.
  pose proof (Tls13HkdfSpec.tls13_traffic_keys_len_32_12 _ _ E3) as [L3 L4].
  pose proof (Tls13HkdfSpec.tls13_traffic_keys_len_32_12 _ _ E4) as [L5 L6].
  repeat split; try assumption; apply HmacHkdfSpec.hkdf_extract_len_48.
Qed.

Local Arguments repeat {A} x n : simpl never.

Lemma aead_ctx_mk_valid : forall k iv,
  length k = 32%nat ->
  length iv = 12%nat ->
  aead_ctx_valid (mkAeadCtx k iv 0).
Proof.
  intros k iv Hk Hiv.
  unfold aead_ctx_valid, Aes256GcmSpec.tls13_max_seq; simpl.
  repeat split; try assumption; lia.
Qed.

Ltac close_disj :=
  solve [ reflexivity | left; reflexivity | right; close_disj ].

Ltac contra_state :=
  match goal with
  | H1 : c_role _ = _, H2 : c_role _ = _ |- _ => rewrite H1 in H2; discriminate
  | H1 : c_state _ = _, H2 : c_state _ = _ |- _ => rewrite H1 in H2; discriminate
  | H1 : c_require_client_auth _ = _, H2 : c_require_client_auth _ = _ |- _ => rewrite H1 in H2; discriminate
  | H1 : c_hs_keys_active _ = _, H2 : c_hs_keys_active _ = _ |- _ => rewrite H1 in H2; discriminate
  | H1 : c_app_keys_active _ = _, H2 : c_app_keys_active _ = _ |- _ => rewrite H1 in H2; discriminate
  | H1 : c_ephem_active _ = _, H2 : c_ephem_active _ = _ |- _ => rewrite H1 in H2; discriminate
  | H : ?x <> ?x |- _ => exfalso; apply H; reflexivity
  end.

Ltac close_conn_valid :=
  repeat (try assumption;
          match goal with
          | |- _ /\ _ => split
          | |- _ \/ _ -> _ =>
              let H := fresh in intro H;
              repeat match type of H with
                     | _ \/ _ => destruct H as [H | H]; [try (discriminate H); try (exfalso; contra_state) |]
                     end;
              try (discriminate H); try (exfalso; contra_state)
          | |- ?a <> ?b -> _ =>
              let H := fresh in intro H;
              try (exfalso; apply H; reflexivity);
              try (exfalso; contra_state)
          | |- ?a = ?b -> _ =>
              let H := fresh in intro H;
              try (discriminate H);
              try (exfalso; contra_state)
          | |- _ -> _ => intro
          end);
  try assumption;
  try reflexivity;
  try (apply repeat_length);
  try (apply Sha384Spec.sha384_output_len_48);
  try (apply aead_ctx_zero_valid);
  try (apply aead_ctx_zero_is_zero);
  try (apply aead_ctx_mk_valid; assumption);
  try close_disj;
  try (match goal with
       | H : ?A /\ _ |- ?A => exact (proj1 H)
       | H : _ /\ ?B |- ?B => exact (proj2 H)
       | H : _ -> ?G |- ?G => apply H; assumption
       | H : _ -> _ -> ?G |- ?G => apply H; assumption
       end);
  try (destruct (Z.eqb _ TLS13_ROLE_CLIENT); assumption);
  try contra_state.

Lemma conn_abort_valid : forall c alert,
  conn_valid c -> conn_valid (conn_abort c alert).
Proof.
  intros c alert Hv.
  destruct Hv as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
    [Hpku_ne [Hkutx [Hkurx [Hlens _]]]]]]]]]]]]]]]]]].
  destruct Hlens as [Hl1 [Hl2 [Hl3 [Hl4 [Hl5 [Hl6 [Hl7 [Hl8 [Hl9 [Hl10 [Hl11 [Hl12
    [Hl13 [Hl14 [Hl15 [Hl16 Hl17]]]]]]]]]]]]]]]].
  unfold conn_valid, conn_abort, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
         app_keys_scrubbed, valid_client_state, valid_server_state, is_flag; simpl.
  close_conn_valid.
Qed.

Lemma conn_close_valid : forall c,
  conn_valid c -> conn_valid (conn_close c).
Proof.
  intros c Hv.
  destruct Hv as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
    [Hpku_ne [Hkutx [Hkurx [Hlens _]]]]]]]]]]]]]]]]]].
  destruct Hlens as [Hl1 [Hl2 [Hl3 [Hl4 [Hl5 [Hl6 [Hl7 [Hl8 [Hl9 [Hl10 [Hl11 [Hl12
    [Hl13 [Hl14 [Hl15 [Hl16 Hl17]]]]]]]]]]]]]]]].
  unfold conn_valid, conn_close, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
         app_keys_scrubbed, valid_client_state, valid_server_state, is_flag; simpl.
  close_conn_valid.
Qed.

Lemma conn_pin_peer_pk_valid : forall c pk rc c',
  conn_valid c ->
  conn_pin_peer_pk c pk = (rc, c') ->
  conn_valid c'.
Proof.
  intros c pk rc c' Hv H.
  unfold conn_pin_peer_pk in H.
  destruct (Nat.eqb (length pk) 2592%nat) eqn:Hpk;
    [| cbn [negb] in H; injection H as <- <-; exact Hv].
  apply Nat.eqb_eq in Hpk. cbn [negb] in H.
  destruct ((Z.eqb (c_role c) TLS13_ROLE_CLIENT && Z.eqb (c_state c) TLS13_ST_INIT) ||
            (Z.eqb (c_role c) TLS13_ROLE_SERVER && Z.eqb (c_state c) TLS13_ST_S_WAIT_CH));
    [| cbn [negb] in H; injection H as <- <-; exact Hv].
  cbn [negb] in H. injection H as <- <-.
  destruct Hv as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
    [Hpku_ne [Hkutx [Hkurx [Hlens [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 [H14 H15]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  destruct Hlens as [Hl1 [Hl2 [Hl3 [Hl4 [Hl5 [Hl6 [Hl7 [Hl8 [Hl9 [Hl10 [Hl11 [Hl12
    [Hl13 [Hl14 [Hl15 [Hl16 Hl17]]]]]]]]]]]]]]]].
  unfold conn_valid, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
         app_keys_scrubbed, is_flag in *; simpl.
  close_conn_valid.
Qed.

Lemma conn_with_hs_rx_valid : forall c rx,
  conn_valid c ->
  aead_ctx_valid rx ->
  c_hs_keys_active c = 1 ->
  conn_valid (conn_with_hs_rx c rx).
Proof.
  intros c rx Hv Hrx Hact.
  destruct Hv as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
    [Hpku_ne [Hkutx [Hkurx [Hlens [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 [H14 H15]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  destruct Hlens as [Hl1 [Hl2 [Hl3 [Hl4 [Hl5 [Hl6 [Hl7 [Hl8 [Hl9 [Hl10 [Hl11 [Hl12
    [Hl13 [Hl14 [Hl15 [Hl16 Hl17]]]]]]]]]]]]]]]].
  unfold conn_valid, conn_with_hs_rx, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
         app_keys_scrubbed in *; simpl.
  repeat (try assumption; match goal with | |- _ /\ _ => split end);
    try (intro Hz; rewrite Hact in Hz; discriminate);
    try (intro Hst; destruct (H5 Hst) as [_ [[Hz _] _]]; rewrite Hact in Hz; discriminate);
    try (intro Hst; destruct (H13 Hst) as [_ [_ [[Hz _] _]]]; rewrite Hact in Hz; discriminate);
    try (intro Hst; destruct (H14 Hst) as [_ [[Hz _] _]]; rewrite Hact in Hz; discriminate);
    try (intro Hst; destruct (H15 Hst) as [_ [[Hz _] _]]; rewrite Hact in Hz; discriminate).
Qed.

Lemma conn_with_app_rx_valid : forall c rx,
  conn_valid c ->
  aead_ctx_valid rx ->
  c_app_keys_active c = 1 ->
  conn_valid (conn_with_app_rx c rx).
Proof.
  intros c rx Hv Hrx Hact.
  destruct Hv as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
    [Hpku_ne [Hkutx [Hkurx [Hlens [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 [H14 H15]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  destruct Hlens as [Hl1 [Hl2 [Hl3 [Hl4 [Hl5 [Hl6 [Hl7 [Hl8 [Hl9 [Hl10 [Hl11 [Hl12
    [Hl13 [Hl14 [Hl15 [Hl16 Hl17]]]]]]]]]]]]]]]].
  unfold conn_valid, conn_with_app_rx, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
         app_keys_scrubbed in *; simpl.
  repeat (try assumption; match goal with | |- _ /\ _ => split end);
    try (intro Hz; rewrite Hact in Hz; discriminate);
    try (intro Hst; destruct (H5 Hst) as [_ [_ [Hz _]]]; rewrite Hact in Hz; discriminate);
    try (intro Hst; destruct (H14 Hst) as [_ [_ [Hz _]]]; rewrite Hact in Hz; discriminate);
    try (intro Hst; destruct (H15 Hst) as [_ [_ [Hz _]]]; rewrite Hact in Hz; discriminate).
Qed.

Lemma conn_with_alert_valid : forall c alert,
  conn_valid c -> conn_valid (conn_with_alert c alert).
Proof.
  intros c alert Hv.
  destruct Hv as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
    [Hpku_ne [Hkutx [Hkurx [Hlens [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 [H14 H15]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  destruct Hlens as [Hl1 [Hl2 [Hl3 [Hl4 [Hl5 [Hl6 [Hl7 [Hl8 [Hl9 [Hl10 [Hl11 [Hl12
    [Hl13 [Hl14 [Hl15 [Hl16 Hl17]]]]]]]]]]]]]]]].
  unfold conn_valid, conn_with_alert, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
         app_keys_scrubbed in *; simpl.
  repeat (try assumption; match goal with | |- _ /\ _ => split end).
Qed.

Lemma conn_with_pending_ku_valid : forall c p,
  conn_valid c ->
  is_flag p ->
  (c_state c <> TLS13_ST_CONNECTED -> p = 0) ->
  conn_valid (conn_with_pending_ku c p).
Proof.
  intros c p Hv Hp Hpne.
  destruct Hv as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
    [Hpku_ne [Hkutx [Hkurx [Hlens [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 [H14 H15]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  destruct Hlens as [Hl1 [Hl2 [Hl3 [Hl4 [Hl5 [Hl6 [Hl7 [Hl8 [Hl9 [Hl10 [Hl11 [Hl12
    [Hl13 [Hl14 [Hl15 [Hl16 Hl17]]]]]]]]]]]]]]]].
  unfold conn_valid, conn_with_pending_ku, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
         app_keys_scrubbed in *; simpl.
  repeat (try assumption; match goal with | |- _ /\ _ => split end).
Qed.

Lemma client_start_valid : forall c cr ec_sk d z rc c' ch,
  conn_valid c ->
  client_start c cr ec_sk d z = (rc, c', ch) ->
  conn_valid c'.
Proof.
  intros c cr ec_sk d z rc c' ch Hv H.
  unfold client_start in H.
  destruct (Z.eqb (c_role c) TLS13_ROLE_CLIENT && Z.eqb (c_state c) TLS13_ST_INIT) eqn:Hst;
    [| cbn [negb] in H; injection H as <- <- <-; exact Hv].
  cbn [negb] in H.
  rewrite andb_true_iff, !Z.eqb_eq in Hst. destruct Hst as [Hrc Hsc].
  destruct (Nat.eqb (length cr) 32%nat && Nat.eqb (length ec_sk) 48%nat) eqn:Harg;
    [| cbn [negb] in H; injection H as <- <- <-; exact Hv].
  cbn [negb] in H.
  rewrite andb_true_iff, !Nat.eqb_eq in Harg. destruct Harg as [Hcr_l Hec_l].
  destruct (HybridKemSpec.hybrid_client_keygen ec_sk d z) as [[share dk] |] eqn:Hkg.
  - pose proof (HybridKemSpec.hybrid_client_share_len_1665 _ _ _ _ _ Hkg) as [_ Hdk_l].
    injection H as <- <- <-.
    destruct Hv as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
      [Hpku_ne [Hkutx [Hkurx [Hlens [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 [H14 H15]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
    destruct Hlens as [Hl1 [Hl2 [Hl3 [Hl4 [Hl5 [Hl6 [Hl7 [Hl8 [Hl9 [Hl10 [Hl11 [Hl12
      [Hl13 [Hl14 [Hl15 [Hl16 Hl17]]]]]]]]]]]]]]]].
    unfold conn_valid, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
           app_keys_scrubbed, valid_client_state, is_flag in *; simpl.
    close_conn_valid.
  - injection H as <- <- <-. apply conn_abort_valid; exact Hv.
Qed.

Lemma client_recv_sh_valid : forall c sh rc c',
  conn_valid c ->
  client_recv_sh c sh = (rc, c') ->
  conn_valid c'.
Proof.
  intros c sh rc c' Hv H.
  unfold client_recv_sh in H.
  destruct (Z.eqb (c_role c) TLS13_ROLE_CLIENT && Z.eqb (c_state c) TLS13_ST_C_WAIT_SH) eqn:Hst;
    [| cbn [negb] in H; injection H as <- <-; exact Hv].
  cbn [negb] in H. rewrite andb_true_iff, !Z.eqb_eq in Hst. destruct Hst as [Hrc Hsc].
  destruct (decode_server_hello sh) as [[rc_sh sr] server_share] eqn:Hdec.
  destruct (Z.eqb rc_sh TLS13_OK) eqn:Hrc_ok;
    [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv].
  apply Z.eqb_eq in Hrc_ok. subst rc_sh. cbn [negb] in H.
  destruct (decode_server_hello_lens _ _ _ Hdec) as [Hsr_l _].
  destruct (HybridKemSpec.hybrid_client_decaps (c_ephem_ec_sk c) (c_ephem_mlkem_dk c) server_share)
    as [ss |]; [| injection H as <- <-; apply conn_abort_valid; exact Hv].
  destruct (Tls13HkdfSpec.tls13_derive_handshake_keys [] ss _) as [hk |] eqn:Hhk;
    [| injection H as <- <-; apply conn_abort_valid; exact Hv].
  destruct (tls13_derive_handshake_keys_lens _ _ _ _ Hhk) as [Lhs [Lchs [Lshs [Lck [Lciv [Lsk Lsiv]]]]]].
  injection H as <- <-.
  destruct Hv as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
    [Hpku_ne [Hkutx [Hkurx [Hlens [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 [H14 H15]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  destruct Hlens as [Hl1 [Hl2 [Hl3 [Hl4 [Hl5 [Hl6 [Hl7 [Hl8 [Hl9 [Hl10 [Hl11 [Hl12
    [Hl13 [Hl14 [Hl15 [Hl16 Hl17]]]]]]]]]]]]]]]].
  unfold conn_valid, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
         app_keys_scrubbed, valid_client_state, is_flag in *; simpl.
  close_conn_valid.
Qed.

Lemma client_recv_hs_record_valid : forall c aad enc rc c',
  conn_valid c ->
  client_recv_hs_record c aad enc = (rc, c') ->
  conn_valid c'.
Proof.
  intros c aad enc rc c' Hv H.
  unfold client_recv_hs_record in H.
  destruct (Z.eqb (c_role c) TLS13_ROLE_CLIENT &&
            Z.eqb (c_hs_keys_active c) 1 &&
            is_client_hs_recv_state (c_state c)) eqn:Hpre;
    [| cbn [negb] in H; injection H as <- <-; exact Hv].
  cbn [negb] in H.
  rewrite !andb_true_iff, !Z.eqb_eq in Hpre.
  destruct Hpre as [[Hrc Hhsa_eq] Hrecv_st].
  destruct (length enc <? 17)%nat;
    [injection H as <- <-; apply conn_abort_valid; exact Hv |].
  destruct (4656 <? length enc)%nat;
    [injection H as <- <-; apply conn_abort_valid; exact Hv |].
  destruct (aead_unprotect (c_hs_rx_aead c) aad enc) as [[[msg ctype] hs_rx'] |] eqn:Hunp;
    [| injection H as <- <-; apply conn_abort_valid; exact Hv].
  assert (Hv_rx : aead_ctx_valid (c_hs_rx_aead c))
    by (destruct Hv as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hlens _]]]]]]]]]]]]]]]]]];
        destruct Hlens as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hrx _]]]]]]]]]]]; exact Hrx).
  destruct (aead_unprotect_preserves_valid _ _ _ _ _ _ Hv_rx Hunp) as [Hrx'_v _].
  assert (Hv1 : conn_valid (conn_with_hs_rx c hs_rx'))
    by (apply conn_with_hs_rx_valid; assumption).
  set (c1 := conn_with_hs_rx c hs_rx') in *.
  destruct (Z.eqb ctype TLS13_CT_ALERT).
  { destruct (decode_alert msg) as [[rc_a lvl] desc].
    destruct (Z.eqb rc_a TLS13_OK); injection H as <- <-; apply conn_abort_valid; exact Hv1. }
  destruct (Z.eqb ctype TLS13_CT_HANDSHAKE && Nat.leb 4%nat (length msg));
    [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
  cbn [negb] in H.
  destruct (Z.eqb (c_state c) TLS13_ST_C_WAIT_EE) eqn:See.
  - apply Z.eqb_eq in See.
    destruct (Z.eqb (nth 0 msg 0) TLS13_HS_ENCRYPTED_EXTENSIONS);
      [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
    cbn [negb] in H.
    destruct (Z.eqb (decode_encrypted_extensions msg) TLS13_OK);
      [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
    cbn [negb] in H. injection H as <- <-.
    destruct Hv1 as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
      [Hpku_ne [Hkutx [Hkurx [Hlens [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 [H14 H15]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
    assert (Heph_sc : ephem_scrubbed c1) by (apply H6; simpl; left; exact See).
    unfold conn_valid, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
           app_keys_scrubbed, valid_client_state, is_flag in *; simpl.
    close_conn_valid.
  - destruct (Z.eqb (c_state c) TLS13_ST_C_WAIT_CR_OR_CERT &&
              Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE_REQUEST) eqn:Scr.
    + rewrite andb_true_iff, !Z.eqb_eq in Scr. destruct Scr as [Sst _].
      destruct (Z.eqb (decode_certificate_request msg) TLS13_OK);
        [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
      cbn [negb] in H. injection H as <- <-.
      destruct Hv1 as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
        [Hpku_ne [Hkutx [Hkurx [Hlens [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 [H14 H15]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
      assert (Heph_sc : ephem_scrubbed c1) by (apply H6; simpl; right; left; exact Sst).
      unfold conn_valid, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
             app_keys_scrubbed, valid_client_state, is_flag in *; simpl.
      close_conn_valid.
    + destruct (Z.eqb (c_state c) TLS13_ST_C_WAIT_CR_OR_CERT ||
                Z.eqb (c_state c) TLS13_ST_C_WAIT_CERT) eqn:Scert.
      * rewrite orb_true_iff, !Z.eqb_eq in Scert.
        destruct (Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE);
          [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
        cbn [negb] in H.
        destruct (decode_certificate msg) as [rc_cert pk] eqn:Hdc.
        destruct (Z.eqb rc_cert TLS13_OK) eqn:Hrcc;
          [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
        apply Z.eqb_eq in Hrcc. subst rc_cert. cbn [negb] in H.
        pose proof (decode_certificate_len _ _ Hdc) as Hpk_l.
        destruct (Z.eqb (c_peer_pk_pinned c1) 0 || negb (list_z_eqb pk (c_expected_peer_pk c1)));
          [injection H as <- <-; apply conn_abort_valid; exact Hv1 |].
        injection H as <- <-.
        destruct Hv1 as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
          [Hpku_ne [Hkutx [Hkurx [Hlens [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 [H14 H15]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
        assert (Heph_sc : ephem_scrubbed c1)
          by (apply H6; simpl; destruct Scert as [Hs | Hs]; [right; left; exact Hs | right; right; exact Hs]).
        destruct Hlens as [Hl1 [Hl2 [Hl3 [Hl4 [Hl5 [Hl6 [Hl7 [Hl8 [Hl9 [Hl10 [Hl11 [Hl12
          [Hl13 [Hl14 [Hl15 [Hl16 Hl17]]]]]]]]]]]]]]]].
        unfold conn_valid, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
               app_keys_scrubbed, valid_client_state, is_flag in *; simpl.
        close_conn_valid.
      * destruct (Z.eqb (c_state c) TLS13_ST_C_WAIT_CV) eqn:Scv.
        -- apply Z.eqb_eq in Scv.
           destruct (Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE_VERIFY);
             [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
           cbn [negb] in H.
           destruct (decode_certificate_verify msg) as [rc_cv sig].
           destruct (Z.eqb rc_cv TLS13_OK);
             [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
           cbn [negb] in H.
           destruct (MldsaSpec.verify_pure (c_peer_pk c1) _ [] sig);
             [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
           cbn [negb] in H. injection H as <- <-.
           destruct Hv1 as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
             [Hpku_ne [Hkutx [Hkurx [Hlens [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 [H14 H15]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
           destruct (H7 Scv) as [Hpcr1 Heph_sc].
           unfold conn_valid, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
                  app_keys_scrubbed, valid_client_state, is_flag in *; simpl.
           close_conn_valid.
        -- unfold is_client_hs_recv_state in Hrecv_st.
           rewrite See, Scv in Hrecv_st.
           apply orb_false_iff in Scert as [Sc1 Sc2].
           rewrite Sc1, Sc2 in Hrecv_st. cbn [orb] in Hrecv_st.
           apply Z.eqb_eq in Hrecv_st.
           destruct (Z.eqb (nth 0 msg 0) TLS13_HS_FINISHED);
             [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
           cbn [negb] in H.
           destruct (decode_finished msg) as [rc_fin vd].
           destruct (Z.eqb rc_fin TLS13_OK);
             [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
           cbn [negb] in H.
           destruct (compute_finished _ _) as [exp |];
             [| injection H as <- <-; apply conn_abort_valid; exact Hv1].
           destruct (list_z_eqb vd exp);
             [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
           cbn [negb] in H.
           destruct (Tls13HkdfSpec.tls13_derive_app_keys _ _) as [ak |] eqn:Hak;
             [| injection H as <- <-; apply conn_abort_valid; exact Hv1].
           destruct (tls13_derive_app_keys_lens _ _ _ Hak) as [Lms [Lcap [Lsap [Lck [Lciv [Lsk Lsiv]]]]]].
           injection H as <- <-.
           destruct Hv1 as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
             [Hpku_ne [Hkutx [Hkurx [Hlens [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 [H14 H15]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
           destruct (H8 Hrecv_st) as [Hpcr1 [Hcv1 Heph_sc]].
           destruct Hlens as [Hl1 [Hl2 [Hl3 [Hl4 [Hl5 [Hl6 [Hl7 [Hl8 [Hl9 [Hl10 [Hl11 [Hl12
             [Hl13 [Hl14 [Hl15 [Hl16 Hl17]]]]]]]]]]]]]]]].
           unfold conn_valid, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
                  app_keys_scrubbed, valid_client_state, is_flag in *; simpl.
           close_conn_valid.
Qed.

Lemma client_finish_valid : forall c opt_id rc c' recs,
  conn_valid c ->
  client_finish c opt_id = (rc, c', recs) ->
  conn_valid c'.
Proof.
  intros c opt_id rc c' recs Hv H.
  unfold client_finish in H.
  destruct (Z.eqb (c_role c) TLS13_ROLE_CLIENT &&
            Z.eqb (c_state c) TLS13_ST_C_READY_FINISH &&
            Z.eqb (c_hs_keys_active c) 1 &&
            Z.eqb (c_app_keys_active c) 1 &&
            Z.eqb (c_ephem_active c) 0 &&
            Z.eqb (c_peer_cert_received c) 1 &&
            Z.eqb (c_peer_cv_verified c) 1 &&
            Z.eqb (c_peer_fin_verified c) 1) eqn:Hpre;
    [| cbn [negb] in H; injection H as <- <- <-; exact Hv].
  cbn [negb] in H.
  rewrite !andb_true_iff, !Z.eqb_eq in Hpre.
  destruct Hpre as [[[[[[[Hrc Hsc] _] Hapa1] _] Hpcr1] Hcv1] Hpf1].
  assert (Hfin_ok : forall tr_pre tx_aead pfx,
            (match compute_finished (c_client_hs_traffic_secret c) (Sha384Spec.sha384_hash tr_pre) with
             | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [])
             | Some vd =>
                 let cf_msg := encode_finished vd in
                 match aead_protect tx_aead cf_msg TLS13_CT_HANDSHAKE with
                 | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [])
                 | Some (cf_aad, cf_enc, _tx') =>
                     let c_done :=
                       mkTls13Conn
                         (c_role c) TLS13_ST_CONNECTED
                         (c_require_client_auth c) (c_cert_requested c)
                         (c_peer_cert_received c) (c_peer_cv_verified c) (c_peer_fin_verified c)
                         0 (c_app_keys_active c) 0
                         (c_key_updates_tx c) (c_key_updates_rx c) (c_last_alert c) (c_peer_pk_pinned c) 0
                         (tr_pre ++ cf_msg) (c_client_random c) (c_server_random c)
                         (c_expected_peer_pk c) (c_peer_pk c)
                         (repeat 0 48%nat) (repeat 0 3168%nat)
                         (repeat 0 48%nat) (repeat 0 48%nat) (repeat 0 48%nat)
                         aead_ctx_zero aead_ctx_zero
                         (repeat 0 48%nat) (c_client_app_traffic_secret c) (c_server_app_traffic_secret c)
                         (c_app_tx_aead c) (c_app_rx_aead c) (repeat 0 48%nat)
                     in (TLS13_OK, c_done, pfx ++ [(cf_aad, cf_enc)])
                 end
             end) = (rc, c', recs) -> conn_valid c').
  { clear H. intros tr_pre tx_aead pfx Hf.
    destruct (compute_finished (c_client_hs_traffic_secret c) (Sha384Spec.sha384_hash tr_pre)) as [vd |];
      [| injection Hf as <- <- <-; apply conn_abort_valid; exact Hv].
    cbv zeta in Hf.
    destruct (aead_protect tx_aead (encode_finished vd) TLS13_CT_HANDSHAKE) as [[[aad enc] tx'] |];
      [| injection Hf as <- <- <-; apply conn_abort_valid; exact Hv].
    injection Hf as <- <- <-.
    destruct Hv as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
      [Hpku_ne [Hkutx [Hkurx [Hlens [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 [H14 H15]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
    destruct Hlens as [Hl1 [Hl2 [Hl3 [Hl4 [Hl5 [Hl6 [Hl7 [Hl8 [Hl9 [Hl10 [Hl11 [Hl12
      [Hl13 [Hl14 [Hl15 [Hl16 Hl17]]]]]]]]]]]]]]]].
    unfold conn_valid, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
           app_keys_scrubbed, valid_client_state, is_flag in *; simpl.
    close_conn_valid. }
  destruct (Z.eqb (c_cert_requested c) 0); [eapply Hfin_ok; exact H |].
  destruct opt_id as [[[pk sk] rnd] |]; [| injection H as <- <- <-; exact Hv].
  destruct (Nat.eqb (length pk) 2592%nat); [| cbn [negb] in H; injection H as <- <- <-; exact Hv].
  cbn [negb] in H.
  destruct (aead_protect (c_hs_tx_aead c) _ _) as [[[a1 e1] tx1] |];
    [| injection H as <- <- <-; apply conn_abort_valid; exact Hv].
  destruct (MldsaSpec.sign_pure sk _ [] rnd) as [sig |];
    [| injection H as <- <- <-; apply conn_abort_valid; exact Hv].
  destruct (aead_protect tx1 _ _) as [[[a2 e2] tx2] |];
    [| injection H as <- <- <-; apply conn_abort_valid; exact Hv].
  eapply Hfin_ok; exact H.
Qed.

Lemma server_recv_ch_valid : forall c ch sr sec mm spk ssk srnd rc c' sh recs,
  conn_valid c ->
  server_recv_ch c ch sr sec mm spk ssk srnd = (rc, c', sh, recs) ->
  conn_valid c'.
Proof.
  intros c ch sr sec mm spk ssk srnd rc c' sh recs Hv H.
  unfold server_recv_ch in H.
  destruct (Z.eqb (c_role c) TLS13_ROLE_SERVER &&
            Z.eqb (c_state c) TLS13_ST_S_WAIT_CH &&
            Z.eqb (c_ephem_active c) 0) eqn:Hpre;
    [| cbn [negb] in H; injection H as <- <- <- <-; exact Hv].
  cbn [negb] in H. rewrite !andb_true_iff, !Z.eqb_eq in Hpre. destruct Hpre as [[Hrc Hsc] _].
  destruct (Nat.eqb (length spk) 2592%nat); [| cbn [negb] in H; injection H as <- <- <- <-; exact Hv].
  cbn [negb] in H.
  destruct (Z.eqb (check_server_random sr) TLS13_OK) eqn:Hsr_ok;
    [| cbn [negb] in H; injection H as <- <- <- <-; apply conn_abort_valid; exact Hv].
  cbn [negb] in H. apply Z.eqb_eq in Hsr_ok.
  assert (Hsr_l : length sr = 32%nat).
  { unfold check_server_random in Hsr_ok.
    destruct (Nat.eqb (length sr) 32%nat) eqn:E; [apply Nat.eqb_eq in E; exact E | discriminate]. }
  destruct (decode_client_hello ch) as [[rc_ch cr] cshare] eqn:Hdc.
  destruct (Z.eqb rc_ch TLS13_OK) eqn:Hrc_ch;
    [| cbn [negb] in H; injection H as <- <- <- <-; apply conn_abort_valid; exact Hv].
  apply Z.eqb_eq in Hrc_ch. subst rc_ch. cbn [negb] in H.
  destruct (decode_client_hello_lens _ _ _ Hdc) as [Hcr_l _].
  destruct (HybridKemSpec.hybrid_server_encaps sec mm cshare) as [[sshare ss] |];
    [| injection H as <- <- <- <-; apply conn_abort_valid; exact Hv].
  destruct (Tls13HkdfSpec.tls13_derive_handshake_keys [] ss _) as [hk |] eqn:Hhk;
    [| injection H as <- <- <- <-; apply conn_abort_valid; exact Hv].
  destruct (tls13_derive_handshake_keys_lens _ _ _ _ Hhk) as [Lhs [Lchs [Lshs [Lck [Lciv [Lsk Lsiv]]]]]].
  assert (Htx0_v : aead_ctx_valid
                     (mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.hk_server_hs_keys hk))
                                (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.hk_server_hs_keys hk)) 0))
    by (unfold aead_ctx_valid, Aes256GcmSpec.tls13_max_seq; simpl; repeat split; try assumption; lia).
  assert (Hrx0_v : aead_ctx_valid
                     (mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.hk_client_hs_keys hk))
                                (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.hk_client_hs_keys hk)) 0))
    by (unfold aead_ctx_valid, Aes256GcmSpec.tls13_max_seq; simpl; repeat split; try assumption; lia).
  destruct (aead_protect _ encode_encrypted_extensions TLS13_CT_HANDSHAKE) as [[[a1 e1] tx1] |] eqn:Hp1;
    [| injection H as <- <- <- <-; apply conn_abort_valid; exact Hv].
  destruct (aead_protect_preserves_valid _ _ _ _ _ _ Htx0_v Hp1) as [Htx1_v _].
  set (opt_cr := if Z.eqb (c_require_client_auth c) 0 then
                   Some ((c_transcript c ++ ch ++ encode_server_hello sr sshare) ++ encode_encrypted_extensions, tx1, [(a1, e1)], 0)
                 else
                   match aead_protect tx1 encode_certificate_request TLS13_CT_HANDSHAKE with
                   | Some (cr_aad, cr_enc, tx2) =>
                       Some (((c_transcript c ++ ch ++ encode_server_hello sr sshare) ++ encode_encrypted_extensions) ++ encode_certificate_request,
                             tx2, [(a1, e1); (cr_aad, cr_enc)], 1)
                   | None => None
                   end) in H.
  assert (Hcr_inv : forall tr_p tx_p recs_p crf,
            opt_cr = Some (tr_p, tx_p, recs_p, crf) ->
            aead_ctx_valid tx_p /\ is_flag crf).
  { intros tr_p tx_p recs_p crf Hopt. unfold opt_cr in Hopt.
    destruct (Z.eqb (c_require_client_auth c) 0).
    - injection Hopt as _ <- _ <-. split; [exact Htx1_v | left; reflexivity].
    - destruct (aead_protect tx1 encode_certificate_request TLS13_CT_HANDSHAKE) as [[[ac ec] tx2] |] eqn:Hpc;
        [| discriminate].
      injection Hopt as _ <- _ <-.
      destruct (aead_protect_preserves_valid _ _ _ _ _ _ Htx1_v Hpc) as [Htx2_v _].
      split; [exact Htx2_v | right; reflexivity]. }
  destruct opt_cr as [[[[tr_p tx_p] recs_p] crf] |] eqn:Hopt;
    [| injection H as <- <- <- <-; apply conn_abort_valid; exact Hv].
  destruct (Hcr_inv _ _ _ _ eq_refl) as [Htxp_v Hcrf_flag].
  destruct (aead_protect tx_p (encode_certificate spk) TLS13_CT_HANDSHAKE) as [[[ac2 ec2] tx_cert] |] eqn:Hp2;
    [| injection H as <- <- <- <-; apply conn_abort_valid; exact Hv].
  destruct (aead_protect_preserves_valid _ _ _ _ _ _ Htxp_v Hp2) as [Htxc_v _].
  destruct (MldsaSpec.sign_pure ssk _ [] srnd) as [sig |];
    [| injection H as <- <- <- <-; apply conn_abort_valid; exact Hv].
  destruct (aead_protect tx_cert (encode_certificate_verify sig) TLS13_CT_HANDSHAKE) as [[[ac3 ec3] tx_cv] |] eqn:Hp3;
    [| injection H as <- <- <- <-; apply conn_abort_valid; exact Hv].
  destruct (aead_protect_preserves_valid _ _ _ _ _ _ Htxc_v Hp3) as [Htxcv_v _].
  destruct (compute_finished _ _) as [svd |];
    [| injection H as <- <- <- <-; apply conn_abort_valid; exact Hv].
  destruct (aead_protect tx_cv (encode_finished svd) TLS13_CT_HANDSHAKE) as [[[ac4 ec4] tx_sf] |] eqn:Hp4;
    [| injection H as <- <- <- <-; apply conn_abort_valid; exact Hv].
  destruct (aead_protect_preserves_valid _ _ _ _ _ _ Htxcv_v Hp4) as [Htxsf_v _].
  destruct (Tls13HkdfSpec.tls13_derive_app_keys _ _) as [ak |] eqn:Hak;
    [| injection H as <- <- <- <-; apply conn_abort_valid; exact Hv].
  destruct (tls13_derive_app_keys_lens _ _ _ Hak) as [Lms [Lcap [Lsap [Lack [Laciv [Lask Lasiv]]]]]].
  injection H as <- <- <- <-.
  destruct Hv as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
    [Hpku_ne [Hkutx [Hkurx [Hlens [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 [H14 H15]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  destruct (H4 Hrc) as [Heph0 [Heph_ec Heph_dk]].
  destruct Hlens as [Hl1 [Hl2 [Hl3 [Hl4 [Hl5 [Hl6 [Hl7 [Hl8 [Hl9 [Hl10 [Hl11 [Hl12
    [Hl13 [Hl14 [Hl15 [Hl16 Hl17]]]]]]]]]]]]]]]].
  clear Hdc Hhk Hp1 Hopt Hcr_inv Hp2 Hp3 Hp4 Hak Hsr_ok opt_cr.
  destruct (Z.eqb (c_require_client_auth c) 0) eqn:Hrca0.
  - apply Z.eqb_eq in Hrca0.
    unfold conn_valid, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
           app_keys_scrubbed, valid_server_state, is_flag in *; simpl.
    close_conn_valid.
  - unfold conn_valid, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
           app_keys_scrubbed, valid_server_state, is_flag in *; simpl.
    close_conn_valid.
Qed.

Lemma server_recv_client_record_valid : forall c aad enc rc c',
  conn_valid c ->
  server_recv_client_record c aad enc = (rc, c') ->
  conn_valid c'.
Proof.
  intros c aad enc rc c' Hv H.
  unfold server_recv_client_record in H.
  destruct (Z.eqb (c_role c) TLS13_ROLE_SERVER &&
            Z.eqb (c_hs_keys_active c) 1 &&
            Z.eqb (c_app_keys_active c) 1 &&
            Z.eqb (c_ephem_active c) 0 &&
            is_server_hs_recv_state (c_state c) &&
            (negb (Z.eqb (c_state c) TLS13_ST_S_WAIT_CLIENT_FIN && Z.eqb (c_require_client_auth c) 1) ||
             (Z.eqb (c_peer_cert_received c) 1 && Z.eqb (c_peer_cv_verified c) 1))) eqn:Hpre;
    [| cbn [negb] in H; injection H as <- <-; exact Hv].
  cbn [negb] in H.
  rewrite !andb_true_iff in Hpre.
  destruct Hpre as [[[[[Hrc Hhsa_eq] Hapa_eq] Heph_eq] Hrecv_st] Hfin_guard].
  apply Z.eqb_eq in Hrc. apply Z.eqb_eq in Hhsa_eq. apply Z.eqb_eq in Hapa_eq. apply Z.eqb_eq in Heph_eq.
  destruct (length enc <? 17)%nat;
    [injection H as <- <-; apply conn_abort_valid; exact Hv |].
  destruct (4656 <? length enc)%nat;
    [injection H as <- <-; apply conn_abort_valid; exact Hv |].
  destruct (aead_unprotect (c_hs_rx_aead c) aad enc) as [[[msg ctype] hs_rx'] |] eqn:Hunp;
    [| injection H as <- <-; apply conn_abort_valid; exact Hv].
  assert (Hv_rx : aead_ctx_valid (c_hs_rx_aead c))
    by (destruct Hv as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hlens _]]]]]]]]]]]]]]]]]];
        destruct Hlens as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hrx _]]]]]]]]]]]; exact Hrx).
  destruct (aead_unprotect_preserves_valid _ _ _ _ _ _ Hv_rx Hunp) as [Hrx'_v _].
  assert (Hv1 : conn_valid (conn_with_hs_rx c hs_rx'))
    by (apply conn_with_hs_rx_valid; assumption).
  set (c1 := conn_with_hs_rx c hs_rx') in *.
  destruct (Z.eqb ctype TLS13_CT_ALERT).
  { destruct (decode_alert msg) as [[rc_a lvl] desc].
    destruct (Z.eqb rc_a TLS13_OK); injection H as <- <-; apply conn_abort_valid; exact Hv1. }
  destruct (Z.eqb ctype TLS13_CT_HANDSHAKE && Nat.leb 4%nat (length msg));
    [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
  cbn [negb] in H.
  destruct (Z.eqb (c_state c) TLS13_ST_S_WAIT_CLIENT_CERT) eqn:Scert.
  - apply Z.eqb_eq in Scert.
    destruct (Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE);
      [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
    cbn [negb] in H.
    destruct (decode_certificate msg) as [rc_cert pk] eqn:Hdc.
    destruct (Z.eqb rc_cert TLS13_OK) eqn:Hrcc;
      [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
    apply Z.eqb_eq in Hrcc. subst rc_cert. cbn [negb] in H.
    pose proof (decode_certificate_len _ _ Hdc) as Hpk_l.
    destruct (Z.eqb (c_peer_pk_pinned c1) 0 || negb (list_z_eqb pk (c_expected_peer_pk c1)));
      [injection H as <- <-; apply conn_abort_valid; exact Hv1 |].
    injection H as <- <-.
    destruct Hv1 as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
      [Hpku_ne [Hkutx [Hkurx [Hlens [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 [H14 H15]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
    destruct (H10 Scert) as [Hapa1 [Heph0 [Heph_ec Heph_dk]]].
    destruct Hlens as [Hl1 [Hl2 [Hl3 [Hl4 [Hl5 [Hl6 [Hl7 [Hl8 [Hl9 [Hl10 [Hl11 [Hl12
      [Hl13 [Hl14 [Hl15 [Hl16 Hl17]]]]]]]]]]]]]]]].
    clear Hunp Hdc Hfin_guard.
    unfold conn_valid, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
           app_keys_scrubbed, valid_server_state, is_flag in *; simpl.
    close_conn_valid.
  - destruct (Z.eqb (c_state c) TLS13_ST_S_WAIT_CLIENT_CV) eqn:Scv.
    + apply Z.eqb_eq in Scv.
      destruct (Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE_VERIFY);
        [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
      cbn [negb] in H.
      destruct (decode_certificate_verify msg) as [rc_cv sig].
      destruct (Z.eqb rc_cv TLS13_OK);
        [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
      cbn [negb] in H.
      destruct (MldsaSpec.verify_pure (c_peer_pk c1) _ [] sig);
        [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
      cbn [negb] in H. injection H as <- <-.
      destruct Hv1 as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
        [Hpku_ne [Hkutx [Hkurx [Hlens [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 [H14 H15]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
      destruct (H11 Scv) as [Hpcr1 [Hapa1 [Heph0 [Heph_ec Heph_dk]]]].
      clear Hunp Hfin_guard.
      unfold conn_valid, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
             app_keys_scrubbed, valid_server_state, is_flag in *; simpl.
      close_conn_valid.
    + unfold is_server_hs_recv_state in Hrecv_st.
      rewrite Scert, Scv in Hrecv_st. cbn [orb] in Hrecv_st.
      apply Z.eqb_eq in Hrecv_st.
      destruct (Z.eqb (nth 0 msg 0) TLS13_HS_FINISHED);
        [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
      cbn [negb] in H.
      destruct (decode_finished msg) as [rc_fin vd].
      destruct (Z.eqb rc_fin TLS13_OK);
        [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
      cbn [negb] in H.
      destruct (compute_finished _ _) as [exp |];
        [| injection H as <- <-; apply conn_abort_valid; exact Hv1].
      destruct (list_z_eqb vd exp);
        [| cbn [negb] in H; injection H as <- <-; apply conn_abort_valid; exact Hv1].
      cbn [negb] in H. injection H as <- <-.
      destruct Hv1 as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
        [Hpku_ne [Hkutx [Hkurx [Hlens [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 [H14 H15]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
      destruct (H12 Hrecv_st) as [Hcv_req [Hapa1 [Heph0 [Heph_ec Heph_dk]]]].
      destruct Hlens as [Hl1 [Hl2 [Hl3 [Hl4 [Hl5 [Hl6 [Hl7 [Hl8 [Hl9 [Hl10 [Hl11 [Hl12
        [Hl13 [Hl14 [Hl15 [Hl16 Hl17]]]]]]]]]]]]]]]].
      clear Hunp Hfin_guard.
      unfold conn_valid, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
             app_keys_scrubbed, valid_server_state, is_flag in *; simpl.
      close_conn_valid.
Qed.

Lemma key_update_tx_valid : forall c rc c',
  conn_valid c ->
  key_update_tx c = (rc, c') ->
  conn_valid c'.
Proof.
  intros c rc c' Hv H.
  unfold key_update_tx in H.
  destruct (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1) eqn:Hpre;
    [| cbn [negb] in H; injection H as <- <-; exact Hv].
  cbn [negb] in H. rewrite andb_true_iff, !Z.eqb_eq in Hpre. destruct Hpre as [Hsc Hapa].
  destruct (TLS13_MAX_KEY_UPDATES <=? c_key_updates_tx c) eqn:Hcap;
    [injection H as <- <-; exact Hv |].
  apply Z.leb_gt in Hcap.
  destruct (derive_next_traffic_secret _) as [nsec |] eqn:Hns;
    [| injection H as <- <-; apply conn_abort_valid; exact Hv].
  assert (Hnlen : length nsec = 48%nat)
    by (unfold derive_next_traffic_secret in Hns;
        apply (Tls13HkdfSpec.tls13_hkdf_expand_label_len _ _ _ _ _ Hns)).
  destruct (Tls13HkdfSpec.tls13_derive_traffic_keys nsec) as [tk |] eqn:Htk;
    [| injection H as <- <-; apply conn_abort_valid; exact Hv].
  destruct (Tls13HkdfSpec.tls13_traffic_keys_len_32_12 _ _ Htk) as [Ltk_k Ltk_iv].
  injection H as <- <-.
  destruct Hv as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
    [Hpku_ne [Hkutx [Hkurx [Hlens [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 [H14 H15]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  destruct (H13 Hsc) as [Hpf1 [_ [[Hhs0 [Hhs1 [Hhs2 [Hhs3 [Hhs4 Hhs5]]]]]
    [[Heph0 [Heph_ec Heph_dk]] [Hms0 [Hsfh0 [Hcv_cli Hcv_srv]]]]]]].
  assert (Hku_new : 0 <= c_key_updates_tx c + 1 <= TLS13_MAX_KEY_UPDATES)
    by (clear - Hkutx Hcap; unfold TLS13_MAX_KEY_UPDATES in *; lia).
  destruct Hlens as [Hl1 [Hl2 [Hl3 [Hl4 [Hl5 [Hl6 [Hl7 [Hl8 [Hl9 [Hl10 [Hl11 [Hl12
    [Hl13 [Hl14 [Hl15 [Hl16 Hl17]]]]]]]]]]]]]]]].
  clear Hns Htk.
  unfold conn_valid, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
         app_keys_scrubbed in *; simpl.
  close_conn_valid.
Qed.

Lemma key_update_rx_valid : forall c rc c',
  conn_valid c ->
  key_update_rx c = (rc, c') ->
  conn_valid c'.
Proof.
  intros c rc c' Hv H.
  unfold key_update_rx in H.
  destruct (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1) eqn:Hpre;
    [| cbn [negb] in H; injection H as <- <-; exact Hv].
  cbn [negb] in H. rewrite andb_true_iff, !Z.eqb_eq in Hpre. destruct Hpre as [Hsc Hapa].
  destruct (TLS13_MAX_KEY_UPDATES <=? c_key_updates_rx c) eqn:Hcap;
    [injection H as <- <-; exact Hv |].
  apply Z.leb_gt in Hcap.
  destruct (derive_next_traffic_secret _) as [nsec |] eqn:Hns;
    [| injection H as <- <-; apply conn_abort_valid; exact Hv].
  assert (Hnlen : length nsec = 48%nat)
    by (unfold derive_next_traffic_secret in Hns;
        apply (Tls13HkdfSpec.tls13_hkdf_expand_label_len _ _ _ _ _ Hns)).
  destruct (Tls13HkdfSpec.tls13_derive_traffic_keys nsec) as [tk |] eqn:Htk;
    [| injection H as <- <-; apply conn_abort_valid; exact Hv].
  destruct (Tls13HkdfSpec.tls13_traffic_keys_len_32_12 _ _ Htk) as [Ltk_k Ltk_iv].
  injection H as <- <-.
  destruct Hv as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
    [Hpku_ne [Hkutx [Hkurx [Hlens [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 [H14 H15]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  destruct (H13 Hsc) as [Hpf1 [_ [[Hhs0 [Hhs1 [Hhs2 [Hhs3 [Hhs4 Hhs5]]]]]
    [[Heph0 [Heph_ec Heph_dk]] [Hms0 [Hsfh0 [Hcv_cli Hcv_srv]]]]]]].
  assert (Hku_new : 0 <= c_key_updates_rx c + 1 <= TLS13_MAX_KEY_UPDATES)
    by (clear - Hkurx Hcap; unfold TLS13_MAX_KEY_UPDATES in *; lia).
  destruct Hlens as [Hl1 [Hl2 [Hl3 [Hl4 [Hl5 [Hl6 [Hl7 [Hl8 [Hl9 [Hl10 [Hl11 [Hl12
    [Hl13 [Hl14 [Hl15 [Hl16 Hl17]]]]]]]]]]]]]]]].
  clear Hns Htk.
  unfold conn_valid, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
         app_keys_scrubbed in *; simpl.
  close_conn_valid.
Qed.

Lemma app_send_valid : forall c payload rc c' aad enc,
  conn_valid c ->
  app_send c payload = (rc, c', aad, enc) ->
  conn_valid c'.
Proof.
  intros c payload rc c' aad enc Hv H.
  unfold app_send in H.
  destruct (Z.eqb (c_state c) TLS13_ST_CONNECTED &&
            Z.eqb (c_app_keys_active c) 1 &&
            Z.eqb (c_pending_key_update_tx c) 0) eqn:Hpre;
    [| cbn [negb] in H; injection H as <- <- <- <-; exact Hv].
  cbn [negb] in H. rewrite !andb_true_iff, !Z.eqb_eq in Hpre. destruct Hpre as [[Hsc Hapa] Hpku0].
  destruct (4096 <? length payload)%nat; [injection H as <- <- <- <-; exact Hv |].
  destruct (TLS13_MAX_APP_SEQ <=? aead_seq (c_app_tx_aead c));
    [injection H as <- <- <- <-; apply conn_abort_valid; exact Hv |].
  destruct (aead_protect (c_app_tx_aead c) payload TLS13_CT_APPLICATION_DATA) as [[[a e] tx'] |] eqn:Hp;
    [| injection H as <- <- <- <-; apply conn_abort_valid; exact Hv].
  assert (Hv_tx : aead_ctx_valid (c_app_tx_aead c))
    by (destruct Hv as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hlens _]]]]]]]]]]]]]]]]]];
        destruct Hlens as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Htx _]]]]]]]]]]]]]]]; exact Htx).
  destruct (aead_protect_preserves_valid _ _ _ _ _ _ Hv_tx Hp) as [Htx'_v _].
  injection H as <- <- <- <-.
  destruct Hv as [Hrole [Hcs [Hss [Hclirca [Hrca [Hcr [Hpcr [Hpcv [Hpfin [Hhsa [Happa [Heph [Hpin [Hpku
    [Hpku_ne [Hkutx [Hkurx [Hlens [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 [H11 [H12 [H13 [H14 H15]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  destruct (H13 Hsc) as [Hpf1 [_ [[Hhs0 [Hhs1 [Hhs2 [Hhs3 [Hhs4 Hhs5]]]]]
    [[Heph0 [Heph_ec Heph_dk]] [Hms0 [Hsfh0 [Hcv_cli Hcv_srv]]]]]]].
  destruct Hlens as [Hl1 [Hl2 [Hl3 [Hl4 [Hl5 [Hl6 [Hl7 [Hl8 [Hl9 [Hl10 [Hl11 [Hl12
    [Hl13 [Hl14 [Hl15 [Hl16 Hl17]]]]]]]]]]]]]]]].
  clear Hp.
  unfold conn_valid, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
         app_keys_scrubbed in *; simpl.
  close_conn_valid.
Qed.

Lemma send_key_update_valid : forall c req rc c' aad enc,
  conn_valid c ->
  send_key_update c req = (rc, c', aad, enc) ->
  conn_valid c'.
Proof.
  intros c req rc c' aad enc Hv H.
  unfold send_key_update in H.
  destruct (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1);
    [| cbn [negb] in H; injection H as <- <- <- <-; exact Hv].
  cbn [negb] in H.
  destruct (negb (Z.eqb (c_pending_key_update_tx c) 0) &&
            negb (Z.eqb req TLS13_KEY_UPDATE_NOT_REQUESTED));
    [injection H as <- <- <- <-; exact Hv |].
  destruct (encode_key_update req) as [rc_e ku_msg].
  destruct (Z.eqb rc_e TLS13_OK); [| cbn [negb] in H; injection H as <- <- <- <-; exact Hv].
  cbn [negb] in H.
  destruct (TLS13_MAX_KEY_UPDATES <=? c_key_updates_tx c);
    [injection H as <- <- <- <-; exact Hv |].
  destruct (TLS13_MAX_APP_SEQ <=? aead_seq (c_app_tx_aead c));
    [injection H as <- <- <- <-; apply conn_abort_valid; exact Hv |].
  destruct (aead_protect (c_app_tx_aead c) ku_msg TLS13_CT_HANDSHAKE) as [[[a e] tx_m] |];
    [| injection H as <- <- <- <-; apply conn_abort_valid; exact Hv].
  destruct (key_update_tx c) as [rc_r c2] eqn:Hku.
  assert (Hv2 : conn_valid c2) by (eapply key_update_tx_valid; eassumption).
  destruct (Z.eqb rc_r TLS13_OK); cbn [negb] in H; injection H as <- <- <- <-.
  - apply conn_with_pending_ku_valid; [exact Hv2 | left; reflexivity | intro; reflexivity].
  - apply conn_abort_valid; exact Hv2.
Qed.

Lemma send_close_notify_valid : forall c rc c' aad enc,
  conn_valid c ->
  send_close_notify c = (rc, c', aad, enc) ->
  conn_valid c'.
Proof.
  intros c rc c' aad enc Hv H.
  unfold send_close_notify in H.
  destruct (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1);
    [| cbn [negb] in H; injection H as <- <- <- <-; exact Hv].
  cbn [negb] in H.
  destruct (TLS13_MAX_APP_SEQ <=? aead_seq (c_app_tx_aead c));
    [injection H as <- <- <- <-; apply conn_abort_valid; exact Hv |].
  destruct (aead_protect (c_app_tx_aead c) _ TLS13_CT_ALERT) as [[[a e] tx'] |];
    injection H as <- <- <- <-; [apply conn_close_valid | apply conn_abort_valid]; exact Hv.
Qed.

Lemma app_recv_valid : forall c aad enc rc c' ct pl req,
  conn_valid c ->
  app_recv c aad enc = (rc, c', ct, pl, req) ->
  conn_valid c'.
Proof.
  intros c aad enc rc c' ct pl req Hv H.
  unfold app_recv in H.
  destruct (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1) eqn:Hpre;
    [| cbn [negb] in H; injection H as <- <- <- <- <-; exact Hv].
  cbn [negb] in H. rewrite andb_true_iff, !Z.eqb_eq in Hpre. destruct Hpre as [Hsc Hapa].
  destruct (length enc <? 17)%nat;
    [injection H as <- <- <- <- <-; apply conn_abort_valid; exact Hv |].
  destruct (4113 <? length enc)%nat;
    [injection H as <- <- <- <- <-; apply conn_abort_valid; exact Hv |].
  destruct (TLS13_MAX_APP_SEQ <=? aead_seq (c_app_rx_aead c));
    [injection H as <- <- <- <- <-; apply conn_abort_valid; exact Hv |].
  destruct (aead_unprotect (c_app_rx_aead c) aad enc) as [[[content ctype] rx'] |] eqn:Hunp;
    [| injection H as <- <- <- <- <-; apply conn_abort_valid; exact Hv].
  assert (Hv_rx : aead_ctx_valid (c_app_rx_aead c))
    by (destruct Hv as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hlens _]]]]]]]]]]]]]]]]]];
        destruct Hlens as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hrx _]]]]]]]]]]]]]]]]; exact Hrx).
  destruct (aead_unprotect_preserves_valid _ _ _ _ _ _ Hv_rx Hunp) as [Hrx'_v _].
  assert (Hv1 : conn_valid (conn_with_app_rx c rx'))
    by (apply conn_with_app_rx_valid; assumption).
  set (c1 := conn_with_app_rx c rx') in *.
  destruct (Z.eqb ctype TLS13_CT_APPLICATION_DATA).
  - destruct (4096 <? length content)%nat; injection H as <- <- <- <- <-;
      [apply conn_abort_valid; exact Hv1 | exact Hv1].
  - destruct (Z.eqb ctype TLS13_CT_HANDSHAKE).
    + destruct (decode_key_update content) as [rc_ku req0].
      destruct (Z.eqb rc_ku TLS13_OK);
        [| cbn [negb] in H; injection H as <- <- <- <- <-; apply conn_abort_valid; exact Hv1].
      cbn [negb] in H.
      destruct (key_update_rx c1) as [rc_r c2] eqn:Hku.
      destruct (Z.eqb rc_r TLS13_OK) eqn:Hrcr; cbn [negb] in H.
      * apply Z.eqb_eq in Hrcr; subst rc_r.
        assert (Hv2 : conn_valid c2) by (eapply key_update_rx_valid; eassumption).
        assert (Hst2 : c_state c2 = TLS13_ST_CONNECTED).
        { unfold key_update_rx in Hku.
          unfold c1, conn_with_app_rx in Hku;
            cbn [c_state c_app_keys_active c_key_updates_rx c_role
                 c_server_app_traffic_secret c_client_app_traffic_secret] in Hku.
          rewrite Hsc, Hapa in Hku; cbn [Z.eqb andb negb] in Hku.
          destruct (TLS13_MAX_KEY_UPDATES <=? c_key_updates_rx c); [discriminate |].
          destruct (derive_next_traffic_secret _); [| discriminate].
          destruct (Tls13HkdfSpec.tls13_derive_traffic_keys _); [| discriminate].
          injection Hku as <-; reflexivity. }
        injection H as <- <- <- <- <-.
        destruct (Z.eqb req0 TLS13_KEY_UPDATE_REQUESTED).
        -- apply conn_with_pending_ku_valid; [exact Hv2 | right; reflexivity | intro Hne; exfalso; apply Hne; exact Hst2].
        -- exact Hv2.
      * injection H as <- <- <- <- <-. apply conn_abort_valid; exact Hv1.
    + destruct (Z.eqb ctype TLS13_CT_ALERT).
      * destruct (decode_alert content) as [[rc_a lvl] desc].
        destruct (Z.eqb rc_a TLS13_OK);
          [| cbn [negb] in H; injection H as <- <- <- <- <-; apply conn_abort_valid; exact Hv1].
        cbn [negb] in H.
        destruct (Z.eqb lvl TLS13_ALERT_WARNING && Z.eqb desc TLS13_ALERT_CLOSE_NOTIFY);
          injection H as <- <- <- <- <-;
          [apply conn_close_valid, conn_with_alert_valid; exact Hv1
          | apply conn_abort_valid; exact Hv1].
      * injection H as <- <- <- <- <-. apply conn_abort_valid; exact Hv1.
Qed.

(* ========================================================================= *)
(* 7. Universal State-Machine Security & Invariant Theorems                  *)
(* ========================================================================= *)

Theorem init_conn_valid : forall role rca rc c,
  conn_init role rca = (rc, c) ->
  conn_valid c /\
  ((role = TLS13_ROLE_CLIENT \/ role = TLS13_ROLE_SERVER) <-> rc = TLS13_OK) /\
  ((role <> TLS13_ROLE_CLIENT /\ role <> TLS13_ROLE_SERVER) <-> rc = TLS13_ERR_INVALID_ARG).
Proof.
  intros role rca rc c Hinit.
  assert (Hku0 : 0 <= 0 <= TLS13_MAX_KEY_UPDATES) by (unfold TLS13_MAX_KEY_UPDATES; lia).
  unfold conn_init in Hinit.
  destruct (Z.eqb role TLS13_ROLE_CLIENT) eqn:Ecli.
  - apply Z.eqb_eq in Ecli; subst role. cbn [orb] in Hinit.
    injection Hinit as <- <-.
    split.
    + unfold conn_init_raw, conn_valid, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
             app_keys_scrubbed, valid_client_state, valid_server_state, is_flag; simpl.
      close_conn_valid.
    + split; split; intros; try (left; reflexivity); try reflexivity;
        try discriminate;
        match goal with | H : _ /\ _ |- _ => destruct H as [H1 _]; exfalso; apply H1; reflexivity end.
  - destruct (Z.eqb role TLS13_ROLE_SERVER) eqn:Esrv; cbn [orb] in Hinit.
    + apply Z.eqb_eq in Esrv; subst role.
      injection Hinit as <- <-.
      split.
      * unfold conn_init_raw, conn_valid, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
               app_keys_scrubbed, valid_client_state, valid_server_state, is_flag; simpl.
        destruct (negb (Z.eqb rca 0)); simpl; close_conn_valid.
      * split; split; intros; try (right; reflexivity); try reflexivity;
          try discriminate;
          match goal with | H : _ /\ _ |- _ => destruct H as [_ H2]; exfalso; apply H2; reflexivity end.
    + apply Z.eqb_neq in Ecli. apply Z.eqb_neq in Esrv.
      injection Hinit as <- <-.
      split.
      * unfold conn_init_raw, conn_valid, conn_lengths_valid, ephem_scrubbed, hs_keys_scrubbed,
               app_keys_scrubbed, valid_client_state, valid_server_state, is_flag; simpl.
        close_conn_valid.
      * split; split; intros; try (split; assumption); try reflexivity;
          try discriminate;
          match goal with | H : _ \/ _ |- _ => destruct H as [H | H]; contradiction end.
Qed.

Theorem client_cannot_reach_connected_without_cv : forall c aad enc rc c',
  c_role c = TLS13_ROLE_CLIENT ->
  (c_state c = TLS13_ST_C_WAIT_EE \/
   c_state c = TLS13_ST_C_WAIT_CR_OR_CERT \/
   c_state c = TLS13_ST_C_WAIT_CERT \/
   c_state c = TLS13_ST_C_WAIT_CV) ->
  client_recv_hs_record c aad enc = (rc, c') ->
  c_state c' <> TLS13_ST_CONNECTED /\
  c_state c' <> TLS13_ST_C_READY_FINISH /\
  (c_state c' = TLS13_ST_C_WAIT_FIN ->
   c_state c = TLS13_ST_C_WAIT_CV /\ c_peer_cv_verified c' = 1).
Proof.
  intros c aad enc rc c' Hrole Hst H.
  unfold client_recv_hs_record in H.
  destruct (Z.eqb (c_role c) TLS13_ROLE_CLIENT &&
            Z.eqb (c_hs_keys_active c) 1 &&
            is_client_hs_recv_state (c_state c));
    [| cbn [negb] in H; injection H as <- <-;
       destruct Hst as [-> | [-> | [-> | ->]]]; repeat split; discriminate].
  cbn [negb] in H.
  destruct (length enc <? 17)%nat;
    [injection H as <- <-; unfold conn_abort; simpl; repeat split; discriminate |].
  destruct (4656 <? length enc)%nat;
    [injection H as <- <-; unfold conn_abort; simpl; repeat split; discriminate |].
  destruct (aead_unprotect (c_hs_rx_aead c) aad enc) as [[[msg ctype] hs_rx'] |];
    [| injection H as <- <-; unfold conn_abort; simpl; repeat split; discriminate].
  destruct (Z.eqb ctype TLS13_CT_ALERT).
  { destruct (decode_alert msg) as [[rc_a lvl] desc].
    destruct (Z.eqb rc_a TLS13_OK); injection H as <- <-; unfold conn_abort; simpl; repeat split; discriminate. }
  destruct (Z.eqb ctype TLS13_CT_HANDSHAKE && Nat.leb 4%nat (length msg));
    [| cbn [negb] in H; injection H as <- <-; unfold conn_abort; simpl; repeat split; discriminate].
  cbn [negb] in H.
  destruct Hst as [Hs | [Hs | [Hs | Hs]]]; rewrite Hs in H; cbn [Z.eqb andb orb] in H.
  - destruct (Z.eqb (nth 0 msg 0) TLS13_HS_ENCRYPTED_EXTENSIONS);
      [| cbn [negb] in H; injection H as <- <-; unfold conn_abort; simpl; repeat split; discriminate].
    cbn [negb] in H.
    destruct (Z.eqb (decode_encrypted_extensions msg) TLS13_OK);
      cbn [negb] in H; injection H as <- <-; unfold conn_abort; simpl; repeat split; discriminate.
  - destruct (Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE_REQUEST).
    + destruct (Z.eqb (decode_certificate_request msg) TLS13_OK);
        cbn [negb] in H; injection H as <- <-; unfold conn_abort; simpl; repeat split; discriminate.
    + destruct (Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE);
        [| cbn [negb] in H; injection H as <- <-; unfold conn_abort; simpl; repeat split; discriminate].
      cbn [negb] in H.
      destruct (decode_certificate msg) as [rc_c pk].
      destruct (Z.eqb rc_c TLS13_OK);
        [| cbn [negb] in H; injection H as <- <-; unfold conn_abort; simpl; repeat split; discriminate].
      cbn [negb] in H.
      destruct (Z.eqb (c_peer_pk_pinned (conn_with_hs_rx c hs_rx')) 0 ||
                negb (list_z_eqb pk (c_expected_peer_pk (conn_with_hs_rx c hs_rx'))));
        injection H as <- <-; unfold conn_abort; simpl; repeat split; discriminate.
  - destruct (Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE);
      [| cbn [negb] in H; injection H as <- <-; unfold conn_abort; simpl; repeat split; discriminate].
    cbn [negb] in H.
    destruct (decode_certificate msg) as [rc_c pk].
    destruct (Z.eqb rc_c TLS13_OK);
      [| cbn [negb] in H; injection H as <- <-; unfold conn_abort; simpl; repeat split; discriminate].
    cbn [negb] in H.
    destruct (Z.eqb (c_peer_pk_pinned (conn_with_hs_rx c hs_rx')) 0 ||
              negb (list_z_eqb pk (c_expected_peer_pk (conn_with_hs_rx c hs_rx'))));
      injection H as <- <-; unfold conn_abort; simpl; repeat split; discriminate.
  - destruct (Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE_VERIFY);
      [| cbn [negb] in H; injection H as <- <-; unfold conn_abort; simpl; repeat split; discriminate].
    cbn [negb] in H.
    destruct (decode_certificate_verify msg) as [rc_cv sig].
    destruct (Z.eqb rc_cv TLS13_OK);
      [| cbn [negb] in H; injection H as <- <-; unfold conn_abort; simpl; repeat split; discriminate].
    cbn [negb] in H.
    destruct (MldsaSpec.verify_pure (c_peer_pk (conn_with_hs_rx c hs_rx')) _ [] sig).
    + cbn [negb] in H. injection H as <- <-. simpl.
      split; [intro Hx; discriminate Hx | split; [intro Hx; discriminate Hx | intros _; split; [exact Hs | reflexivity]]].
    + cbn [negb] in H. injection H as <- <-. unfold conn_abort; simpl.
      split; [intro Hx; discriminate Hx | split; [intro Hx; discriminate Hx | intro Hx; discriminate Hx]].
Qed.

Theorem client_cannot_reach_connected_without_finished : forall c opt_id rc c' recs,
  conn_valid c ->
  c_role c = TLS13_ROLE_CLIENT ->
  c_peer_fin_verified c = 0 ->
  client_finish c opt_id = (rc, c', recs) ->
  rc = TLS13_ERR_STATE /\ c_state c' <> TLS13_ST_CONNECTED.
Proof.
  intros c opt_id rc c' recs Hv Hrole Hnofin H.
  assert (Hnot_conn : c_state c <> TLS13_ST_CONNECTED).
  { intro Hst.
    destruct Hv as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hco _]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
    destruct (Hco Hst) as [Hpf _]. rewrite Hnofin in Hpf. discriminate. }
  unfold client_finish in H.
  rewrite Hnofin in H.
  change (Z.eqb 0 1) with false in H.
  rewrite !andb_false_r in H. cbn [negb] in H.
  injection H as <- <- <-.
  split; [reflexivity | exact Hnot_conn].
Qed.

Theorem mtls_server_requires_client_cv : forall c aad enc rc c',
  c_role c = TLS13_ROLE_SERVER ->
  (c_state c = TLS13_ST_S_WAIT_CLIENT_CERT \/ c_state c = TLS13_ST_S_WAIT_CLIENT_CV) ->
  server_recv_client_record c aad enc = (rc, c') ->
  c_state c' <> TLS13_ST_CONNECTED /\
  (c_state c' = TLS13_ST_S_WAIT_CLIENT_FIN ->
   c_state c = TLS13_ST_S_WAIT_CLIENT_CV /\ c_peer_cv_verified c' = 1).
Proof.
  intros c aad enc rc c' Hrole Hst H.
  unfold server_recv_client_record in H.
  destruct (Z.eqb (c_role c) TLS13_ROLE_SERVER &&
            Z.eqb (c_hs_keys_active c) 1 &&
            Z.eqb (c_app_keys_active c) 1 &&
            Z.eqb (c_ephem_active c) 0 &&
            is_server_hs_recv_state (c_state c) &&
            (negb (Z.eqb (c_state c) TLS13_ST_S_WAIT_CLIENT_FIN && Z.eqb (c_require_client_auth c) 1) ||
             (Z.eqb (c_peer_cert_received c) 1 && Z.eqb (c_peer_cv_verified c) 1)));
    [| cbn [negb] in H; injection H as <- <-; destruct Hst as [-> | ->]; split; discriminate].
  cbn [negb] in H.
  destruct (length enc <? 17)%nat;
    [injection H as <- <-; unfold conn_abort; simpl; split; discriminate |].
  destruct (4656 <? length enc)%nat;
    [injection H as <- <-; unfold conn_abort; simpl; split; discriminate |].
  destruct (aead_unprotect (c_hs_rx_aead c) aad enc) as [[[msg ctype] hs_rx'] |];
    [| injection H as <- <-; unfold conn_abort; simpl; split; discriminate].
  destruct (Z.eqb ctype TLS13_CT_ALERT).
  { destruct (decode_alert msg) as [[rc_a lvl] desc].
    destruct (Z.eqb rc_a TLS13_OK); injection H as <- <-; unfold conn_abort; simpl; split; discriminate. }
  destruct (Z.eqb ctype TLS13_CT_HANDSHAKE && Nat.leb 4%nat (length msg));
    [| cbn [negb] in H; injection H as <- <-; unfold conn_abort; simpl; split; discriminate].
  cbn [negb] in H.
  destruct Hst as [Hs | Hs]; rewrite Hs in H; cbn [Z.eqb] in H.
  - destruct (Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE);
      [| cbn [negb] in H; injection H as <- <-; unfold conn_abort; simpl; split; discriminate].
    cbn [negb] in H.
    destruct (decode_certificate msg) as [rc_c pk].
    destruct (Z.eqb rc_c TLS13_OK);
      [| cbn [negb] in H; injection H as <- <-; unfold conn_abort; simpl; split; discriminate].
    cbn [negb] in H.
    destruct (Z.eqb (c_peer_pk_pinned (conn_with_hs_rx c hs_rx')) 0 ||
              negb (list_z_eqb pk (c_expected_peer_pk (conn_with_hs_rx c hs_rx'))));
      injection H as <- <-; unfold conn_abort; simpl; split; discriminate.
  - destruct (Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE_VERIFY);
      [| cbn [negb] in H; injection H as <- <-; unfold conn_abort; simpl; split; discriminate].
    cbn [negb] in H.
    destruct (decode_certificate_verify msg) as [rc_cv sig].
    destruct (Z.eqb rc_cv TLS13_OK);
      [| cbn [negb] in H; injection H as <- <-; unfold conn_abort; simpl; split; discriminate].
    cbn [negb] in H.
    destruct (MldsaSpec.verify_pure (c_peer_pk (conn_with_hs_rx c hs_rx')) _ [] sig).
    + cbn [negb] in H. injection H as <- <-. simpl.
      split; [intro Hx; discriminate Hx | intros _; split; [exact Hs | reflexivity]].
    + cbn [negb] in H. injection H as <- <-. unfold conn_abort; simpl.
      split; intro Hx; discriminate Hx.
Qed.

Theorem app_data_rejected_before_connected : forall c payload aad enc,
  c_state c <> TLS13_ST_CONNECTED ->
  fst (fst (fst (app_send c payload))) = TLS13_ERR_STATE /\
  fst (fst (fst (fst (app_recv c aad enc)))) = TLS13_ERR_STATE.
Proof.
  intros c payload aad enc Hne.
  assert (Hf : Z.eqb (c_state c) TLS13_ST_CONNECTED = false)
    by (apply Z.eqb_neq; exact Hne).
  split; [unfold app_send | unfold app_recv]; rewrite Hf; reflexivity.
Qed.

Theorem abort_zeroizes_all_secrets : forall c alert,
  let c' := conn_abort c alert in
  c_state c' = TLS13_ST_ERROR /\
  c_last_alert c' = alert /\
  c_pending_key_update_tx c' = 0 /\
  ephem_scrubbed c' /\
  hs_keys_scrubbed c' /\
  app_keys_scrubbed c'.
Proof.
  intros c alert.
  unfold conn_abort, ephem_scrubbed, hs_keys_scrubbed, app_keys_scrubbed, aead_ctx_is_zero, aead_ctx_zero.
  simpl. repeat split; reflexivity.
Qed.

Theorem close_zeroizes_all_secrets : forall c,
  let c' := conn_close c in
  c_state c' = TLS13_ST_CLOSED /\
  c_last_alert c' = c_last_alert c /\
  c_pending_key_update_tx c' = 0 /\
  ephem_scrubbed c' /\
  hs_keys_scrubbed c' /\
  app_keys_scrubbed c'.
Proof.
  intros c.
  unfold conn_close, ephem_scrubbed, hs_keys_scrubbed, app_keys_scrubbed, aead_ctx_is_zero, aead_ctx_zero.
  simpl. repeat split; reflexivity.
Qed.

Theorem connected_scrubs_handshake_secrets :
  (forall c opt_id c' recs,
     client_finish c opt_id = (TLS13_OK, c', recs) ->
     c_state c' = TLS13_ST_CONNECTED /\
     ephem_scrubbed c' /\
     hs_keys_scrubbed c' /\
     c_master_secret c' = repeat 0 48%nat /\
     c_sf_transcript_hash c' = repeat 0 48%nat) /\
  (forall c aad enc c',
     c_state c = TLS13_ST_S_WAIT_CLIENT_FIN ->
     server_recv_client_record c aad enc = (TLS13_OK, c') ->
     c_state c' = TLS13_ST_CONNECTED /\
     ephem_scrubbed c' /\
     hs_keys_scrubbed c' /\
     c_master_secret c' = repeat 0 48%nat /\
     c_sf_transcript_hash c' = repeat 0 48%nat).
Proof.
  split.
  - intros c opt_id c' recs H.
    unfold client_finish in H.
    destruct (Z.eqb (c_role c) TLS13_ROLE_CLIENT &&
              Z.eqb (c_state c) TLS13_ST_C_READY_FINISH &&
              Z.eqb (c_hs_keys_active c) 1 &&
              Z.eqb (c_app_keys_active c) 1 &&
              Z.eqb (c_ephem_active c) 0 &&
              Z.eqb (c_peer_cert_received c) 1 &&
              Z.eqb (c_peer_cv_verified c) 1 &&
              Z.eqb (c_peer_fin_verified c) 1); [| discriminate].
    cbn [negb] in H.
    assert (Hfw : forall tr tx pfx,
              (match compute_finished (c_client_hs_traffic_secret c) (Sha384Spec.sha384_hash tr) with
               | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [])
               | Some vd =>
                   let cf_msg := encode_finished vd in
                   match aead_protect tx cf_msg TLS13_CT_HANDSHAKE with
                   | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [])
                   | Some (cf_aad, cf_enc, _tx') =>
                       let c_done :=
                         mkTls13Conn
                           (c_role c) TLS13_ST_CONNECTED
                           (c_require_client_auth c) (c_cert_requested c)
                           (c_peer_cert_received c) (c_peer_cv_verified c) (c_peer_fin_verified c)
                           0 (c_app_keys_active c) 0
                           (c_key_updates_tx c) (c_key_updates_rx c) (c_last_alert c) (c_peer_pk_pinned c) 0
                           (tr ++ cf_msg) (c_client_random c) (c_server_random c)
                           (c_expected_peer_pk c) (c_peer_pk c)
                           (repeat 0 48%nat) (repeat 0 3168%nat)
                           (repeat 0 48%nat) (repeat 0 48%nat) (repeat 0 48%nat)
                           aead_ctx_zero aead_ctx_zero
                           (repeat 0 48%nat) (c_client_app_traffic_secret c) (c_server_app_traffic_secret c)
                           (c_app_tx_aead c) (c_app_rx_aead c) (repeat 0 48%nat)
                       in (TLS13_OK, c_done, pfx ++ [(cf_aad, cf_enc)])
                   end
               end) = (TLS13_OK, c', recs) ->
              c_state c' = TLS13_ST_CONNECTED /\
              ephem_scrubbed c' /\
              hs_keys_scrubbed c' /\
              c_master_secret c' = repeat 0 48%nat /\
              c_sf_transcript_hash c' = repeat 0 48%nat).
    { clear H. intros tr tx pfx Hf.
      destruct (compute_finished (c_client_hs_traffic_secret c) (Sha384Spec.sha384_hash tr)) as [vd |]; [| discriminate].
      cbv zeta in Hf.
      destruct (aead_protect tx (encode_finished vd) TLS13_CT_HANDSHAKE) as [[[a e] tx'] |]; [| discriminate].
      injection Hf as <- _.
      unfold ephem_scrubbed, hs_keys_scrubbed, aead_ctx_is_zero, aead_ctx_zero; simpl.
      repeat split; reflexivity. }
    destruct (Z.eqb (c_cert_requested c) 0); [eapply Hfw; exact H |].
    destruct opt_id as [[[pk sk] rnd] |]; [| discriminate].
    destruct (Nat.eqb (length pk) 2592%nat); [| discriminate].
    cbn [negb] in H.
    destruct (aead_protect (c_hs_tx_aead c) _ _) as [[[a1 e1] tx1] |]; [| discriminate].
    destruct (MldsaSpec.sign_pure sk _ [] rnd); [| discriminate].
    destruct (aead_protect tx1 _ _) as [[[a2 e2] tx2] |]; [| discriminate].
    eapply Hfw; exact H.
  - intros c aad enc c' Hst H.
    unfold server_recv_client_record in H.
    rewrite Hst in H.
    destruct (Z.eqb (c_role c) TLS13_ROLE_SERVER &&
              Z.eqb (c_hs_keys_active c) 1 &&
              Z.eqb (c_app_keys_active c) 1 &&
              Z.eqb (c_ephem_active c) 0 &&
              is_server_hs_recv_state TLS13_ST_S_WAIT_CLIENT_FIN &&
              (negb (Z.eqb TLS13_ST_S_WAIT_CLIENT_FIN TLS13_ST_S_WAIT_CLIENT_FIN && Z.eqb (c_require_client_auth c) 1) ||
               (Z.eqb (c_peer_cert_received c) 1 && Z.eqb (c_peer_cv_verified c) 1))); [| discriminate].
    cbn [negb Z.eqb] in H.
    destruct (length enc <? 17)%nat; [discriminate |].
    destruct (4656 <? length enc)%nat; [discriminate |].
    destruct (aead_unprotect (c_hs_rx_aead c) aad enc) as [[[msg ctype] hs_rx'] |]; [| discriminate].
    destruct (Z.eqb ctype TLS13_CT_ALERT).
    { destruct (decode_alert msg) as [[rc_a lvl] desc]. destruct (Z.eqb rc_a TLS13_OK); discriminate. }
    destruct (Z.eqb ctype TLS13_CT_HANDSHAKE && Nat.leb 4%nat (length msg)); [| discriminate].
    cbn [negb] in H.
    destruct (Z.eqb (nth 0 msg 0) TLS13_HS_FINISHED); [| discriminate].
    cbn [negb] in H.
    destruct (decode_finished msg) as [rc_f vd].
    destruct (Z.eqb rc_f TLS13_OK) eqn:Hrcf;
      [| cbn [negb] in H; injection H as Hrc_eq _; apply Z.eqb_neq in Hrcf; contradiction].
    cbn [negb] in H.
    destruct (compute_finished _ _) as [exp |]; [| discriminate].
    destruct (list_z_eqb vd exp); [| discriminate].
    cbn [negb] in H. injection H as <-.
    unfold ephem_scrubbed, hs_keys_scrubbed, aead_ctx_is_zero, aead_ctx_zero; simpl.
    repeat split; reflexivity.
Qed.

Theorem key_update_advances_secret_resets_seq :
  (forall c,
     c_state c = TLS13_ST_CONNECTED ->
     c_app_keys_active c = 1 ->
     c_key_updates_tx c < TLS13_MAX_KEY_UPDATES ->
     let cur_sec := if Z.eqb (c_role c) TLS13_ROLE_CLIENT
                    then c_client_app_traffic_secret c
                    else c_server_app_traffic_secret c in
     exists c' next_sec tk,
       key_update_tx c = (TLS13_OK, c') /\
       derive_next_traffic_secret cur_sec = Some next_sec /\
       Tls13HkdfSpec.tls13_derive_traffic_keys next_sec = Some tk /\
       aead_seq (c_app_tx_aead c') = 0 /\
       aead_key (c_app_tx_aead c') = Tls13HkdfSpec.tk_key tk /\
       aead_iv (c_app_tx_aead c') = Tls13HkdfSpec.tk_iv tk /\
       c_key_updates_tx c' = c_key_updates_tx c + 1) /\
  (forall c,
     c_state c = TLS13_ST_CONNECTED ->
     c_app_keys_active c = 1 ->
     TLS13_MAX_KEY_UPDATES <= c_key_updates_tx c ->
     key_update_tx c = (TLS13_ERR_KEY_UPDATE_LIMIT, c)) /\
  (forall c,
     c_state c = TLS13_ST_CONNECTED ->
     c_app_keys_active c = 1 ->
     c_key_updates_rx c < TLS13_MAX_KEY_UPDATES ->
     let cur_sec := if Z.eqb (c_role c) TLS13_ROLE_CLIENT
                    then c_server_app_traffic_secret c
                    else c_client_app_traffic_secret c in
     exists c' next_sec tk,
       key_update_rx c = (TLS13_OK, c') /\
       derive_next_traffic_secret cur_sec = Some next_sec /\
       Tls13HkdfSpec.tls13_derive_traffic_keys next_sec = Some tk /\
       aead_seq (c_app_rx_aead c') = 0 /\
       aead_key (c_app_rx_aead c') = Tls13HkdfSpec.tk_key tk /\
       aead_iv (c_app_rx_aead c') = Tls13HkdfSpec.tk_iv tk /\
       c_key_updates_rx c' = c_key_updates_rx c + 1) /\
  (forall c,
     c_state c = TLS13_ST_CONNECTED ->
     c_app_keys_active c = 1 ->
     TLS13_MAX_KEY_UPDATES <= c_key_updates_rx c ->
     key_update_rx c = (TLS13_ERR_KEY_UPDATE_LIMIT, c)).
Proof.
  repeat split.
  - intros c Hst Hact Hlt cur_sec.
    unfold key_update_tx.
    rewrite Hst, Hact. cbn [Z.eqb andb negb].
    rewrite (proj2 (Z.leb_gt _ _) Hlt).
    fold cur_sec.
    destruct (derive_next_traffic_secret_total cur_sec) as [nsec [Hns _]].
    rewrite Hns.
    destruct (Tls13HkdfSpec.tls13_derive_traffic_keys_total nsec) as [tk [Htk _]].
    rewrite Htk.
    eexists _, nsec, tk. repeat split; try assumption; reflexivity.
  - intros c Hst Hact Hge.
    unfold key_update_tx.
    rewrite Hst, Hact. cbn [Z.eqb andb negb].
    rewrite (proj2 (Z.leb_le _ _) Hge). reflexivity.
  - intros c Hst Hact Hlt cur_sec.
    unfold key_update_rx.
    rewrite Hst, Hact. cbn [Z.eqb andb negb].
    rewrite (proj2 (Z.leb_gt _ _) Hlt).
    fold cur_sec.
    destruct (derive_next_traffic_secret_total cur_sec) as [nsec [Hns _]].
    rewrite Hns.
    destruct (Tls13HkdfSpec.tls13_derive_traffic_keys_total nsec) as [tk [Htk _]].
    rewrite Htk.
    eexists _, nsec, tk. repeat split; try assumption; reflexivity.
  - intros c Hst Hact Hge.
    unfold key_update_rx.
    rewrite Hst, Hact. cbn [Z.eqb andb negb].
    rewrite (proj2 (Z.leb_le _ _) Hge). reflexivity.
Qed.

Theorem conn_valid_preserved_all_steps :
  (forall role rca rc c, conn_init role rca = (rc, c) -> conn_valid c) /\
  (forall c pk rc c', conn_valid c -> conn_pin_peer_pk c pk = (rc, c') -> conn_valid c') /\
  (forall c alert, conn_valid c -> conn_valid (conn_abort c alert)) /\
  (forall c, conn_valid c -> conn_valid (conn_close c)) /\
  (forall c cr ec d z rc c' ch, conn_valid c -> client_start c cr ec d z = (rc, c', ch) -> conn_valid c') /\
  (forall c sh rc c', conn_valid c -> client_recv_sh c sh = (rc, c') -> conn_valid c') /\
  (forall c aad enc rc c', conn_valid c -> client_recv_hs_record c aad enc = (rc, c') -> conn_valid c') /\
  (forall c opt rc c' recs, conn_valid c -> client_finish c opt = (rc, c', recs) -> conn_valid c') /\
  (forall c ch sr sec mm spk ssk srnd rc c' sh recs,
     conn_valid c -> server_recv_ch c ch sr sec mm spk ssk srnd = (rc, c', sh, recs) -> conn_valid c') /\
  (forall c aad enc rc c', conn_valid c -> server_recv_client_record c aad enc = (rc, c') -> conn_valid c') /\
  (forall c rc c', conn_valid c -> key_update_tx c = (rc, c') -> conn_valid c') /\
  (forall c rc c', conn_valid c -> key_update_rx c = (rc, c') -> conn_valid c') /\
  (forall c pl rc c' aad enc, conn_valid c -> app_send c pl = (rc, c', aad, enc) -> conn_valid c') /\
  (forall c req rc c' aad enc, conn_valid c -> send_key_update c req = (rc, c', aad, enc) -> conn_valid c') /\
  (forall c rc c' aad enc, conn_valid c -> send_close_notify c = (rc, c', aad, enc) -> conn_valid c') /\
  (forall c aad enc rc c' ct pl req, conn_valid c -> app_recv c aad enc = (rc, c', ct, pl, req) -> conn_valid c').
Proof.
  repeat match goal with | |- _ /\ _ => split end.
  - intros role rca rc c Hinit. exact (proj1 (init_conn_valid role rca rc c Hinit)).
  - exact conn_pin_peer_pk_valid.
  - exact conn_abort_valid.
  - exact conn_close_valid.
  - exact client_start_valid.
  - exact client_recv_sh_valid.
  - exact client_recv_hs_record_valid.
  - exact client_finish_valid.
  - exact server_recv_ch_valid.
  - exact server_recv_client_record_valid.
  - exact key_update_tx_valid.
  - exact key_update_rx_valid.
  - exact app_send_valid.
  - exact send_key_update_valid.
  - exact send_close_notify_valid.
  - exact app_recv_valid.
Qed.

(* ========================================================================= *)
(* 8. Inductive Multi-Step Transition Relation & Reachability Proofs         *)
(* ========================================================================= *)

Inductive proto_step : tls13_conn -> tls13_conn -> Prop :=
| step_pin_pk : forall c pk rc c',
    conn_pin_peer_pk c pk = (rc, c') -> proto_step c c'
| step_abort : forall c alert,
    proto_step c (conn_abort c alert)
| step_close : forall c,
    proto_step c (conn_close c)
| step_client_start : forall c cr ec d z rc c' ch,
    client_start c cr ec d z = (rc, c', ch) -> proto_step c c'
| step_client_recv_sh : forall c sh rc c',
    client_recv_sh c sh = (rc, c') -> proto_step c c'
| step_client_recv_hs : forall c aad enc rc c',
    client_recv_hs_record c aad enc = (rc, c') -> proto_step c c'
| step_client_finish : forall c opt rc c' recs,
    client_finish c opt = (rc, c', recs) -> proto_step c c'
| step_server_recv_ch : forall c ch sr sec mm spk ssk srnd rc c' sh recs,
    server_recv_ch c ch sr sec mm spk ssk srnd = (rc, c', sh, recs) -> proto_step c c'
| step_server_recv_cli : forall c aad enc rc c',
    server_recv_client_record c aad enc = (rc, c') -> proto_step c c'
| step_key_update_tx : forall c rc c',
    key_update_tx c = (rc, c') -> proto_step c c'
| step_key_update_rx : forall c rc c',
    key_update_rx c = (rc, c') -> proto_step c c'
| step_app_send : forall c pl rc c' aad enc,
    app_send c pl = (rc, c', aad, enc) -> proto_step c c'
| step_send_ku : forall c req rc c' aad enc,
    send_key_update c req = (rc, c', aad, enc) -> proto_step c c'
| step_send_cn : forall c rc c' aad enc,
    send_close_notify c = (rc, c', aad, enc) -> proto_step c c'
| step_app_recv : forall c aad enc rc c' ct pl req,
    app_recv c aad enc = (rc, c', ct, pl, req) -> proto_step c c'.

Inductive reachable : tls13_conn -> Prop :=
| reach_init : forall role rca c,
    conn_init role rca = (TLS13_OK, c) -> reachable c
| reach_step : forall c c',
    reachable c -> proto_step c c' -> reachable c'.

Inductive reachable_trace : list (tls13_conn * tls13_conn) -> tls13_conn -> Prop :=
| rtrace_init : forall role rca c,
    conn_init role rca = (TLS13_OK, c) -> reachable_trace [] c
| rtrace_step : forall tr c c',
    reachable_trace tr c -> proto_step c c' -> reachable_trace ((c, c') :: tr) c'.

Definition verified_cv_transition (c c' : tls13_conn) : Prop :=
  exists aad enc sig,
    ((c_state c = TLS13_ST_C_WAIT_CV /\
      client_recv_hs_record c aad enc = (TLS13_OK, c') /\
      MldsaSpec.verify_pure (c_peer_pk c)
        (build_cv_input true (Sha384Spec.sha384_hash (c_transcript c))) [] sig = true) \/
     (c_state c = TLS13_ST_S_WAIT_CLIENT_CV /\
      server_recv_client_record c aad enc = (TLS13_OK, c') /\
      MldsaSpec.verify_pure (c_peer_pk c)
        (build_cv_input false (Sha384Spec.sha384_hash (c_transcript c))) [] sig = true)) /\
    c_peer_cv_verified c' = 1.

Definition verified_fin_transition (c c' : tls13_conn) : Prop :=
  exists aad enc expected,
    ((c_state c = TLS13_ST_C_WAIT_FIN /\
      client_recv_hs_record c aad enc = (TLS13_OK, c') /\
      compute_finished (c_server_hs_traffic_secret c)
        (Sha384Spec.sha384_hash (c_transcript c)) = Some expected) \/
     (c_state c = TLS13_ST_S_WAIT_CLIENT_FIN /\
      server_recv_client_record c aad enc = (TLS13_OK, c') /\
      compute_finished (c_client_hs_traffic_secret c)
        (Sha384Spec.sha384_hash (c_transcript c)) = Some expected)) /\
    c_peer_fin_verified c' = 1.

Lemma reachable_iff_trace : forall c,
  reachable c <-> exists tr, reachable_trace tr c.
Proof.
  intro c. split.
  - intro Hr. induction Hr as [role rca c0 Hinit | c0 c1 _ [tr Htr] Hstep].
    + exists []. eapply rtrace_init; exact Hinit.
    + exists ((c0, c1) :: tr). eapply rtrace_step; eassumption.
  - intros [tr Htr]. induction Htr as [role rca c0 Hinit | tr0 c0 c1 _ IH Hstep].
    + eapply reach_init; exact Hinit.
    + eapply reach_step; eassumption.
Qed.

Lemma proto_step_preserves_valid : forall c c',
  conn_valid c -> proto_step c c' -> conn_valid c'.
Proof.
  intros c c' Hv Hstep.
  destruct Hstep;
    first [ eapply conn_pin_peer_pk_valid; eassumption
          | apply conn_abort_valid; exact Hv
          | apply conn_close_valid; exact Hv
          | eapply client_start_valid; eassumption
          | eapply client_recv_sh_valid; eassumption
          | eapply client_recv_hs_record_valid; eassumption
          | eapply client_finish_valid; eassumption
          | eapply server_recv_ch_valid; eassumption
          | eapply server_recv_client_record_valid; eassumption
          | eapply key_update_tx_valid; eassumption
          | eapply key_update_rx_valid; eassumption
          | eapply app_send_valid; eassumption
          | eapply send_key_update_valid; eassumption
          | eapply send_close_notify_valid; eassumption
          | eapply app_recv_valid; eassumption ].
Qed.

Lemma proto_step_cv_or_preserves : forall c c',
  proto_step c c' ->
  c_peer_cv_verified c' = c_peer_cv_verified c \/ verified_cv_transition c c'.
Proof.
  intros c c' Hstep.
  destruct Hstep; try (left; reflexivity).
  - unfold conn_pin_peer_pk in H.
    destruct (Nat.eqb (length pk) 2592%nat);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    destruct ((Z.eqb (c_role c) TLS13_ROLE_CLIENT && Z.eqb (c_state c) TLS13_ST_INIT) ||
              (Z.eqb (c_role c) TLS13_ROLE_SERVER && Z.eqb (c_state c) TLS13_ST_S_WAIT_CH));
      cbn [negb] in H; injection H as <- <-; left; reflexivity.
  - unfold client_start in H.
    destruct (Z.eqb (c_role c) TLS13_ROLE_CLIENT && Z.eqb (c_state c) TLS13_ST_INIT);
      [| cbn [negb] in H; injection H as <- <- <-; left; reflexivity].
    destruct (Nat.eqb (length cr) 32%nat && Nat.eqb (length ec) 48%nat);
      [| cbn [negb] in H; injection H as <- <- <-; left; reflexivity].
    destruct (HybridKemSpec.hybrid_client_keygen ec d z) as [[sh dk] |];
      cbn [negb] in H; injection H as <- <- <-; left; reflexivity.
  - unfold client_recv_sh in H.
    destruct (Z.eqb (c_role c) TLS13_ROLE_CLIENT && Z.eqb (c_state c) TLS13_ST_C_WAIT_SH);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    destruct (decode_server_hello sh) as [[rc_s sr] ss].
    destruct (Z.eqb rc_s TLS13_OK);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    destruct (HybridKemSpec.hybrid_client_decaps _ _ ss) as [ss0 |];
      [| injection H as <- <-; left; reflexivity].
    destruct (Tls13HkdfSpec.tls13_derive_handshake_keys [] ss0 _) as [hk |];
      injection H as <- <-; left; reflexivity.
  - pose proof H as Horig.
    unfold client_recv_hs_record in H.
    destruct (Z.eqb (c_role c) TLS13_ROLE_CLIENT &&
              Z.eqb (c_hs_keys_active c) 1 &&
              is_client_hs_recv_state (c_state c));
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    cbn [negb] in H.
    destruct (length enc <? 17)%nat; [injection H as <- <-; left; reflexivity |].
    destruct (4656 <? length enc)%nat; [injection H as <- <-; left; reflexivity |].
    destruct (aead_unprotect (c_hs_rx_aead c) aad enc) as [[[msg ctype] hs_rx'] |];
      [| injection H as <- <-; left; reflexivity].
    destruct (Z.eqb ctype TLS13_CT_ALERT).
    { destruct (decode_alert msg) as [[rc_a lvl] desc].
      destruct (Z.eqb rc_a TLS13_OK); injection H as <- <-; left; reflexivity. }
    destruct (Z.eqb ctype TLS13_CT_HANDSHAKE && Nat.leb 4%nat (length msg));
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    cbn [negb] in H.
    destruct (Z.eqb (c_state c) TLS13_ST_C_WAIT_EE).
    { destruct (Z.eqb (nth 0 msg 0) TLS13_HS_ENCRYPTED_EXTENSIONS);
        [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
      destruct (Z.eqb (decode_encrypted_extensions msg) TLS13_OK);
        cbn [negb] in H; injection H as <- <-; left; reflexivity. }
    destruct (Z.eqb (c_state c) TLS13_ST_C_WAIT_CR_OR_CERT &&
              Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE_REQUEST).
    { destruct (Z.eqb (decode_certificate_request msg) TLS13_OK);
        cbn [negb] in H; injection H as <- <-; left; reflexivity. }
    destruct (Z.eqb (c_state c) TLS13_ST_C_WAIT_CR_OR_CERT ||
              Z.eqb (c_state c) TLS13_ST_C_WAIT_CERT).
    { destruct (Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE);
        [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
      destruct (decode_certificate msg) as [rc_c pk].
      destruct (Z.eqb rc_c TLS13_OK);
        [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
      destruct (Z.eqb (c_peer_pk_pinned (conn_with_hs_rx c hs_rx')) 0 ||
                negb (list_z_eqb pk (c_expected_peer_pk (conn_with_hs_rx c hs_rx'))));
        injection H as <- <-; left; reflexivity. }
    destruct (Z.eqb (c_state c) TLS13_ST_C_WAIT_CV) eqn:Scv.
    { apply Z.eqb_eq in Scv.
      destruct (Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE_VERIFY);
        [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
      destruct (decode_certificate_verify msg) as [rc_cv sig].
      destruct (Z.eqb rc_cv TLS13_OK);
        [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
      cbn [negb] in H.
      destruct (MldsaSpec.verify_pure (c_peer_pk (conn_with_hs_rx c hs_rx'))
                  (build_cv_input true (Sha384Spec.sha384_hash (c_transcript (conn_with_hs_rx c hs_rx'))))
                  [] sig) eqn:Hver.
      - cbn [negb] in H. injection H as <- <-.
        cbn [conn_with_hs_rx c_peer_pk c_transcript] in Hver.
        right. unfold verified_cv_transition.
        exists aad, enc, sig. split; [left; repeat split; assumption | reflexivity].
      - cbn [negb] in H. injection H as <- <-. left; reflexivity. }
    destruct (Z.eqb (nth 0 msg 0) TLS13_HS_FINISHED);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    destruct (decode_finished msg) as [rc_f vd].
    destruct (Z.eqb rc_f TLS13_OK);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    destruct (compute_finished _ _) as [exp |];
      [| injection H as <- <-; left; reflexivity].
    destruct (list_z_eqb vd exp);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    destruct (Tls13HkdfSpec.tls13_derive_app_keys _ _);
      injection H as <- <-; left; reflexivity.
  - unfold client_finish in H.
    destruct (Z.eqb (c_role c) TLS13_ROLE_CLIENT &&
              Z.eqb (c_state c) TLS13_ST_C_READY_FINISH &&
              Z.eqb (c_hs_keys_active c) 1 &&
              Z.eqb (c_app_keys_active c) 1 &&
              Z.eqb (c_ephem_active c) 0 &&
              Z.eqb (c_peer_cert_received c) 1 &&
              Z.eqb (c_peer_cv_verified c) 1 &&
              Z.eqb (c_peer_fin_verified c) 1);
      [| cbn [negb] in H; injection H as <- <- <-; left; reflexivity].
    cbn [negb] in H.
    assert (Hfw : forall tr tx pfx,
              (match compute_finished (c_client_hs_traffic_secret c) (Sha384Spec.sha384_hash tr) with
               | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [])
               | Some vd =>
                   match aead_protect tx (encode_finished vd) TLS13_CT_HANDSHAKE with
                   | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [])
                   | Some (cf_aad, cf_enc, _) =>
                       (TLS13_OK,
                        mkTls13Conn
                          (c_role c) TLS13_ST_CONNECTED
                          (c_require_client_auth c) (c_cert_requested c)
                          (c_peer_cert_received c) (c_peer_cv_verified c) (c_peer_fin_verified c)
                          0 (c_app_keys_active c) 0
                          (c_key_updates_tx c) (c_key_updates_rx c) (c_last_alert c) (c_peer_pk_pinned c) 0
                          (tr ++ encode_finished vd) (c_client_random c) (c_server_random c)
                          (c_expected_peer_pk c) (c_peer_pk c)
                          (repeat 0 48%nat) (repeat 0 3168%nat)
                          (repeat 0 48%nat) (repeat 0 48%nat) (repeat 0 48%nat)
                          aead_ctx_zero aead_ctx_zero
                          (repeat 0 48%nat) (c_client_app_traffic_secret c) (c_server_app_traffic_secret c)
                          (c_app_tx_aead c) (c_app_rx_aead c) (repeat 0 48%nat),
                        pfx ++ [(cf_aad, cf_enc)])
                   end
               end) = (rc, c', recs) -> c_peer_cv_verified c' = c_peer_cv_verified c).
    { clear H. intros tr tx pfx Hf.
      destruct (compute_finished _ _) as [vd |]; [| injection Hf as <- <- <-; reflexivity].
      destruct (aead_protect tx _ _) as [[[a e] tx'] |]; injection Hf as <- <- <-; reflexivity. }
    left. destruct (Z.eqb (c_cert_requested c) 0); [eapply Hfw; exact H |].
    destruct opt as [[[pk sk] rnd] |]; [| injection H as <- <- <-; reflexivity].
    destruct (Nat.eqb (length pk) 2592%nat); [| cbn [negb] in H; injection H as <- <- <-; reflexivity].
    cbn [negb] in H.
    destruct (aead_protect (c_hs_tx_aead c) _ _) as [[[a1 e1] tx1] |]; [| injection H as <- <- <-; reflexivity].
    destruct (MldsaSpec.sign_pure sk _ [] rnd); [| injection H as <- <- <-; reflexivity].
    destruct (aead_protect tx1 _ _) as [[[a2 e2] tx2] |]; [| injection H as <- <- <-; reflexivity].
    eapply Hfw; exact H.
  - unfold server_recv_ch in H.
    destruct (Z.eqb (c_role c) TLS13_ROLE_SERVER && Z.eqb (c_state c) TLS13_ST_S_WAIT_CH && Z.eqb (c_ephem_active c) 0);
      [| cbn [negb] in H; injection H as <- <- <- <-; left; reflexivity].
    destruct (Nat.eqb (length spk) 2592%nat); [| cbn [negb] in H; injection H as <- <- <- <-; left; reflexivity].
    destruct (Z.eqb (check_server_random sr) TLS13_OK); [| cbn [negb] in H; injection H as <- <- <- <-; left; reflexivity].
    destruct (decode_client_hello ch) as [[rc_ch cr] cs].
    destruct (Z.eqb rc_ch TLS13_OK); [| cbn [negb] in H; injection H as <- <- <- <-; left; reflexivity].
    destruct (HybridKemSpec.hybrid_server_encaps sec mm cs) as [[ss hss] |]; [| injection H as <- <- <- <-; left; reflexivity].
    destruct (Tls13HkdfSpec.tls13_derive_handshake_keys [] hss _) as [hk |]; [| injection H as <- <- <- <-; left; reflexivity].
    destruct (aead_protect _ encode_encrypted_extensions _) as [[[a1 e1] tx1] |]; [| injection H as <- <- <- <-; left; reflexivity].
    set (opt_cr := if Z.eqb (c_require_client_auth c) 0 then _ else _) in H.
    destruct opt_cr as [[[[trp txp] rp] crf] |]; [| injection H as <- <- <- <-; left; reflexivity].
    destruct (aead_protect txp _ _) as [[[a2 e2] tx2] |]; [| injection H as <- <- <- <-; left; reflexivity].
    destruct (MldsaSpec.sign_pure ssk _ [] srnd); [| injection H as <- <- <- <-; left; reflexivity].
    destruct (aead_protect tx2 _ _) as [[[a3 e3] tx3] |]; [| injection H as <- <- <- <-; left; reflexivity].
    destruct (compute_finished _ _); [| injection H as <- <- <- <-; left; reflexivity].
    destruct (aead_protect tx3 _ _) as [[[a4 e4] tx4] |]; [| injection H as <- <- <- <-; left; reflexivity].
    destruct (Tls13HkdfSpec.tls13_derive_app_keys _ _); injection H as <- <- <- <-; left; reflexivity.
  - pose proof H as Horig.
    unfold server_recv_client_record in H.
    destruct (Z.eqb (c_role c) TLS13_ROLE_SERVER &&
              Z.eqb (c_hs_keys_active c) 1 &&
              Z.eqb (c_app_keys_active c) 1 &&
              Z.eqb (c_ephem_active c) 0 &&
              is_server_hs_recv_state (c_state c) &&
              (negb (Z.eqb (c_state c) TLS13_ST_S_WAIT_CLIENT_FIN && Z.eqb (c_require_client_auth c) 1) ||
               (Z.eqb (c_peer_cert_received c) 1 && Z.eqb (c_peer_cv_verified c) 1)));
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    cbn [negb] in H.
    destruct (length enc <? 17)%nat; [injection H as <- <-; left; reflexivity |].
    destruct (4656 <? length enc)%nat; [injection H as <- <-; left; reflexivity |].
    destruct (aead_unprotect (c_hs_rx_aead c) aad enc) as [[[msg ctype] hs_rx'] |];
      [| injection H as <- <-; left; reflexivity].
    destruct (Z.eqb ctype TLS13_CT_ALERT).
    { destruct (decode_alert msg) as [[rc_a lvl] desc].
      destruct (Z.eqb rc_a TLS13_OK); injection H as <- <-; left; reflexivity. }
    destruct (Z.eqb ctype TLS13_CT_HANDSHAKE && Nat.leb 4%nat (length msg));
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    cbn [negb] in H.
    destruct (Z.eqb (c_state c) TLS13_ST_S_WAIT_CLIENT_CERT).
    { destruct (Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE);
        [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
      destruct (decode_certificate msg) as [rc_c pk].
      destruct (Z.eqb rc_c TLS13_OK);
        [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
      destruct (Z.eqb (c_peer_pk_pinned (conn_with_hs_rx c hs_rx')) 0 ||
                negb (list_z_eqb pk (c_expected_peer_pk (conn_with_hs_rx c hs_rx'))));
        injection H as <- <-; left; reflexivity. }
    destruct (Z.eqb (c_state c) TLS13_ST_S_WAIT_CLIENT_CV) eqn:Scv.
    { apply Z.eqb_eq in Scv.
      destruct (Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE_VERIFY);
        [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
      destruct (decode_certificate_verify msg) as [rc_cv sig].
      destruct (Z.eqb rc_cv TLS13_OK);
        [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
      cbn [negb] in H.
      destruct (MldsaSpec.verify_pure (c_peer_pk (conn_with_hs_rx c hs_rx'))
                  (build_cv_input false (Sha384Spec.sha384_hash (c_transcript (conn_with_hs_rx c hs_rx'))))
                  [] sig) eqn:Hver.
      - cbn [negb] in H. injection H as <- <-.
        cbn [conn_with_hs_rx c_peer_pk c_transcript] in Hver.
        right. unfold verified_cv_transition.
        exists aad, enc, sig. split; [right; repeat split; assumption | reflexivity].
      - cbn [negb] in H. injection H as <- <-. left; reflexivity. }
    destruct (Z.eqb (nth 0 msg 0) TLS13_HS_FINISHED);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    destruct (decode_finished msg) as [rc_f vd].
    destruct (Z.eqb rc_f TLS13_OK);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    destruct (compute_finished _ _) as [exp |];
      [| injection H as <- <-; left; reflexivity].
    destruct (list_z_eqb vd exp);
      injection H as <- <-; left; reflexivity.
  - unfold key_update_tx in H.
    destruct (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    destruct (TLS13_MAX_KEY_UPDATES <=? c_key_updates_tx c);
      [injection H as <- <-; left; reflexivity |].
    destruct (derive_next_traffic_secret _); [| injection H as <- <-; left; reflexivity].
    destruct (Tls13HkdfSpec.tls13_derive_traffic_keys _); injection H as <- <-; left; reflexivity.
  - unfold key_update_rx in H.
    destruct (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    destruct (TLS13_MAX_KEY_UPDATES <=? c_key_updates_rx c);
      [injection H as <- <-; left; reflexivity |].
    destruct (derive_next_traffic_secret _); [| injection H as <- <-; left; reflexivity].
    destruct (Tls13HkdfSpec.tls13_derive_traffic_keys _); injection H as <- <-; left; reflexivity.
  - unfold app_send in H.
    destruct (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1 && Z.eqb (c_pending_key_update_tx c) 0);
      [| cbn [negb] in H; injection H as <- <- <- <-; left; reflexivity].
    destruct (4096 <? length pl)%nat; [injection H as <- <- <- <-; left; reflexivity |].
    destruct (TLS13_MAX_APP_SEQ <=? aead_seq (c_app_tx_aead c)); [injection H as <- <- <- <-; left; reflexivity |].
    destruct (aead_protect _ _ _) as [[[a e] tx'] |]; injection H as <- <- <- <-; left; reflexivity.
  - unfold send_key_update in H.
    destruct (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1);
      [| cbn [negb] in H; injection H as <- <- <- <-; left; reflexivity].
    destruct (negb (Z.eqb (c_pending_key_update_tx c) 0) && negb (Z.eqb req TLS13_KEY_UPDATE_NOT_REQUESTED));
      [injection H as <- <- <- <-; left; reflexivity |].
    destruct (encode_key_update req) as [rc_e ku].
    destruct (Z.eqb rc_e TLS13_OK); [| cbn [negb] in H; injection H as <- <- <- <-; left; reflexivity].
    destruct (TLS13_MAX_KEY_UPDATES <=? c_key_updates_tx c); [injection H as <- <- <- <-; left; reflexivity |].
    destruct (TLS13_MAX_APP_SEQ <=? aead_seq (c_app_tx_aead c)); [injection H as <- <- <- <-; left; reflexivity |].
    destruct (aead_protect _ _ _) as [[[a e] tx'] |]; [| injection H as <- <- <- <-; left; reflexivity].
    destruct (key_update_tx c) as [rc_r c2] eqn:Hku.
    assert (Hcv2 : c_peer_cv_verified c2 = c_peer_cv_verified c).
    { unfold key_update_tx in Hku.
      destruct (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1);
        [| cbn [negb] in Hku; injection Hku as <- <-; reflexivity].
      destruct (TLS13_MAX_KEY_UPDATES <=? c_key_updates_tx c); [injection Hku as <- <-; reflexivity |].
      destruct (derive_next_traffic_secret _); [| injection Hku as <- <-; reflexivity].
      destruct (Tls13HkdfSpec.tls13_derive_traffic_keys _); injection Hku as <- <-; reflexivity. }
    destruct (Z.eqb rc_r TLS13_OK); cbn [negb] in H; injection H as <- <- <- <-; left; exact Hcv2.
  - unfold send_close_notify in H.
    destruct (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1);
      [| cbn [negb] in H; injection H as <- <- <- <-; left; reflexivity].
    destruct (TLS13_MAX_APP_SEQ <=? aead_seq (c_app_tx_aead c)); [injection H as <- <- <- <-; left; reflexivity |].
    destruct (aead_protect _ _ _) as [[[a e] tx'] |]; injection H as <- <- <- <-; left; reflexivity.
  - unfold app_recv in H.
    destruct (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1);
      [| cbn [negb] in H; injection H as <- <- <- <- <-; left; reflexivity].
    destruct (length enc <? 17)%nat; [injection H as <- <- <- <- <-; left; reflexivity |].
    destruct (4113 <? length enc)%nat; [injection H as <- <- <- <- <-; left; reflexivity |].
    destruct (TLS13_MAX_APP_SEQ <=? aead_seq (c_app_rx_aead c)); [injection H as <- <- <- <- <-; left; reflexivity |].
    destruct (aead_unprotect _ _ _) as [[[cnt cty] rx'] |]; [| injection H as <- <- <- <- <-; left; reflexivity].
    destruct (Z.eqb cty TLS13_CT_APPLICATION_DATA).
    { destruct (4096 <? length cnt)%nat; injection H as <- <- <- <- <-; left; reflexivity. }
    destruct (Z.eqb cty TLS13_CT_HANDSHAKE).
    { destruct (decode_key_update cnt) as [rc_k req0].
      destruct (Z.eqb rc_k TLS13_OK); [| cbn [negb] in H; injection H as <- <- <- <- <-; left; reflexivity].
      destruct (key_update_rx (conn_with_app_rx c rx')) as [rc_r c2] eqn:Hku.
      assert (Hcv2 : c_peer_cv_verified c2 = c_peer_cv_verified c).
      { unfold key_update_rx in Hku.
        destruct (Z.eqb (c_state (conn_with_app_rx c rx')) TLS13_ST_CONNECTED &&
                  Z.eqb (c_app_keys_active (conn_with_app_rx c rx')) 1);
          [| cbn [negb] in Hku; injection Hku as <- <-; reflexivity].
        destruct (TLS13_MAX_KEY_UPDATES <=? c_key_updates_rx (conn_with_app_rx c rx'));
          [injection Hku as <- <-; reflexivity |].
        destruct (derive_next_traffic_secret _); [| injection Hku as <- <-; reflexivity].
        destruct (Tls13HkdfSpec.tls13_derive_traffic_keys _); injection Hku as <- <-; reflexivity. }
      destruct (Z.eqb rc_r TLS13_OK); cbn [negb] in H;
        [destruct (Z.eqb req0 TLS13_KEY_UPDATE_REQUESTED); injection H as <- <- <- <- <-; left; exact Hcv2
        | injection H as <- <- <- <- <-; left; reflexivity]. }
    destruct (Z.eqb cty TLS13_CT_ALERT).
    { destruct (decode_alert cnt) as [[rc_a lvl] desc].
      destruct (Z.eqb rc_a TLS13_OK); [| cbn [negb] in H; injection H as <- <- <- <- <-; left; reflexivity].
      destruct (Z.eqb lvl TLS13_ALERT_WARNING && Z.eqb desc TLS13_ALERT_CLOSE_NOTIFY);
        injection H as <- <- <- <- <-; left; reflexivity. }
    injection H as <- <- <- <- <-; left; reflexivity.
Qed.

Lemma proto_step_fin_or_preserves : forall c c',
  proto_step c c' ->
  c_peer_fin_verified c' = c_peer_fin_verified c \/ verified_fin_transition c c'.
Proof.
  intros c c' Hstep.
  destruct Hstep; try (left; reflexivity).
  - unfold conn_pin_peer_pk in H.
    destruct (Nat.eqb (length pk) 2592%nat);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    destruct ((Z.eqb (c_role c) TLS13_ROLE_CLIENT && Z.eqb (c_state c) TLS13_ST_INIT) ||
              (Z.eqb (c_role c) TLS13_ROLE_SERVER && Z.eqb (c_state c) TLS13_ST_S_WAIT_CH));
      cbn [negb] in H; injection H as <- <-; left; reflexivity.
  - unfold client_start in H.
    destruct (Z.eqb (c_role c) TLS13_ROLE_CLIENT && Z.eqb (c_state c) TLS13_ST_INIT);
      [| cbn [negb] in H; injection H as <- <- <-; left; reflexivity].
    destruct (Nat.eqb (length cr) 32%nat && Nat.eqb (length ec) 48%nat);
      [| cbn [negb] in H; injection H as <- <- <-; left; reflexivity].
    destruct (HybridKemSpec.hybrid_client_keygen ec d z) as [[sh dk] |];
      cbn [negb] in H; injection H as <- <- <-; left; reflexivity.
  - unfold client_recv_sh in H.
    destruct (Z.eqb (c_role c) TLS13_ROLE_CLIENT && Z.eqb (c_state c) TLS13_ST_C_WAIT_SH);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    destruct (decode_server_hello sh) as [[rc_s sr] ss].
    destruct (Z.eqb rc_s TLS13_OK);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    destruct (HybridKemSpec.hybrid_client_decaps _ _ ss) as [ss0 |];
      [| injection H as <- <-; left; reflexivity].
    destruct (Tls13HkdfSpec.tls13_derive_handshake_keys [] ss0 _) as [hk |];
      injection H as <- <-; left; reflexivity.
  - pose proof H as Horig.
    unfold client_recv_hs_record in H.
    destruct (Z.eqb (c_role c) TLS13_ROLE_CLIENT &&
              Z.eqb (c_hs_keys_active c) 1 &&
              is_client_hs_recv_state (c_state c)) eqn:Hpre;
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    cbn [negb] in H.
    rewrite !andb_true_iff in Hpre. destruct Hpre as [[_ _] Hrecv_st].
    destruct (length enc <? 17)%nat; [injection H as <- <-; left; reflexivity |].
    destruct (4656 <? length enc)%nat; [injection H as <- <-; left; reflexivity |].
    destruct (aead_unprotect (c_hs_rx_aead c) aad enc) as [[[msg ctype] hs_rx'] |];
      [| injection H as <- <-; left; reflexivity].
    destruct (Z.eqb ctype TLS13_CT_ALERT).
    { destruct (decode_alert msg) as [[rc_a lvl] desc].
      destruct (Z.eqb rc_a TLS13_OK); injection H as <- <-; left; reflexivity. }
    destruct (Z.eqb ctype TLS13_CT_HANDSHAKE && Nat.leb 4%nat (length msg));
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    cbn [negb] in H.
    destruct (Z.eqb (c_state c) TLS13_ST_C_WAIT_EE) eqn:See.
    { destruct (Z.eqb (nth 0 msg 0) TLS13_HS_ENCRYPTED_EXTENSIONS);
        [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
      destruct (Z.eqb (decode_encrypted_extensions msg) TLS13_OK);
        cbn [negb] in H; injection H as <- <-; left; reflexivity. }
    destruct (Z.eqb (c_state c) TLS13_ST_C_WAIT_CR_OR_CERT &&
              Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE_REQUEST).
    { destruct (Z.eqb (decode_certificate_request msg) TLS13_OK);
        cbn [negb] in H; injection H as <- <-; left; reflexivity. }
    destruct (Z.eqb (c_state c) TLS13_ST_C_WAIT_CR_OR_CERT ||
              Z.eqb (c_state c) TLS13_ST_C_WAIT_CERT) eqn:Scert.
    { destruct (Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE);
        [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
      destruct (decode_certificate msg) as [rc_c pk].
      destruct (Z.eqb rc_c TLS13_OK);
        [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
      destruct (Z.eqb (c_peer_pk_pinned (conn_with_hs_rx c hs_rx')) 0 ||
                negb (list_z_eqb pk (c_expected_peer_pk (conn_with_hs_rx c hs_rx'))));
        injection H as <- <-; left; reflexivity. }
    destruct (Z.eqb (c_state c) TLS13_ST_C_WAIT_CV) eqn:Scv.
    { destruct (Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE_VERIFY);
        [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
      destruct (decode_certificate_verify msg) as [rc_cv sig].
      destruct (Z.eqb rc_cv TLS13_OK);
        [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
      destruct (MldsaSpec.verify_pure _ _ [] sig);
        cbn [negb] in H; injection H as <- <-; left; reflexivity. }
    unfold is_client_hs_recv_state in Hrecv_st.
    rewrite See, Scv in Hrecv_st.
    apply orb_false_iff in Scert as [Sc1 Sc2].
    rewrite Sc1, Sc2 in Hrecv_st. cbn [orb] in Hrecv_st.
    apply Z.eqb_eq in Hrecv_st.
    destruct (Z.eqb (nth 0 msg 0) TLS13_HS_FINISHED);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    destruct (decode_finished msg) as [rc_f vd].
    destruct (Z.eqb rc_f TLS13_OK);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    cbn [negb] in H.
    destruct (compute_finished (c_server_hs_traffic_secret (conn_with_hs_rx c hs_rx'))
                (Sha384Spec.sha384_hash (c_transcript (conn_with_hs_rx c hs_rx')))) as [exp |] eqn:Hcf;
      [| injection H as <- <-; left; reflexivity].
    destruct (list_z_eqb vd exp);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    cbn [negb] in H.
    destruct (Tls13HkdfSpec.tls13_derive_app_keys _ _) as [ak |];
      [| injection H as <- <-; left; reflexivity].
    injection H as <- <-.
    cbn [conn_with_hs_rx c_server_hs_traffic_secret c_transcript] in Hcf.
    right. unfold verified_fin_transition.
    exists aad, enc, exp. split; [left; repeat split; assumption | reflexivity].
  - unfold client_finish in H.
    destruct (Z.eqb (c_role c) TLS13_ROLE_CLIENT &&
              Z.eqb (c_state c) TLS13_ST_C_READY_FINISH &&
              Z.eqb (c_hs_keys_active c) 1 &&
              Z.eqb (c_app_keys_active c) 1 &&
              Z.eqb (c_ephem_active c) 0 &&
              Z.eqb (c_peer_cert_received c) 1 &&
              Z.eqb (c_peer_cv_verified c) 1 &&
              Z.eqb (c_peer_fin_verified c) 1);
      [| cbn [negb] in H; injection H as <- <- <-; left; reflexivity].
    cbn [negb] in H.
    assert (Hfw : forall tr tx pfx,
              (match compute_finished (c_client_hs_traffic_secret c) (Sha384Spec.sha384_hash tr) with
               | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [])
               | Some vd =>
                   match aead_protect tx (encode_finished vd) TLS13_CT_HANDSHAKE with
                   | None => (TLS13_ERR_CRYPTO, conn_abort c TLS13_ALERT_ILLEGAL_PARAMETER, [])
                   | Some (cf_aad, cf_enc, _) =>
                       (TLS13_OK,
                        mkTls13Conn
                          (c_role c) TLS13_ST_CONNECTED
                          (c_require_client_auth c) (c_cert_requested c)
                          (c_peer_cert_received c) (c_peer_cv_verified c) (c_peer_fin_verified c)
                          0 (c_app_keys_active c) 0
                          (c_key_updates_tx c) (c_key_updates_rx c) (c_last_alert c) (c_peer_pk_pinned c) 0
                          (tr ++ encode_finished vd) (c_client_random c) (c_server_random c)
                          (c_expected_peer_pk c) (c_peer_pk c)
                          (repeat 0 48%nat) (repeat 0 3168%nat)
                          (repeat 0 48%nat) (repeat 0 48%nat) (repeat 0 48%nat)
                          aead_ctx_zero aead_ctx_zero
                          (repeat 0 48%nat) (c_client_app_traffic_secret c) (c_server_app_traffic_secret c)
                          (c_app_tx_aead c) (c_app_rx_aead c) (repeat 0 48%nat),
                        pfx ++ [(cf_aad, cf_enc)])
                   end
               end) = (rc, c', recs) -> c_peer_fin_verified c' = c_peer_fin_verified c).
    { clear H. intros tr tx pfx Hf.
      destruct (compute_finished _ _) as [vd |]; [| injection Hf as <- <- <-; reflexivity].
      destruct (aead_protect tx _ _) as [[[a e] tx'] |]; injection Hf as <- <- <-; reflexivity. }
    left. destruct (Z.eqb (c_cert_requested c) 0); [eapply Hfw; exact H |].
    destruct opt as [[[pk sk] rnd] |]; [| injection H as <- <- <-; reflexivity].
    destruct (Nat.eqb (length pk) 2592%nat); [| cbn [negb] in H; injection H as <- <- <-; reflexivity].
    cbn [negb] in H.
    destruct (aead_protect (c_hs_tx_aead c) _ _) as [[[a1 e1] tx1] |]; [| injection H as <- <- <-; reflexivity].
    destruct (MldsaSpec.sign_pure sk _ [] rnd); [| injection H as <- <- <-; reflexivity].
    destruct (aead_protect tx1 _ _) as [[[a2 e2] tx2] |]; [| injection H as <- <- <-; reflexivity].
    eapply Hfw; exact H.
  - unfold server_recv_ch in H.
    destruct (Z.eqb (c_role c) TLS13_ROLE_SERVER && Z.eqb (c_state c) TLS13_ST_S_WAIT_CH && Z.eqb (c_ephem_active c) 0);
      [| cbn [negb] in H; injection H as <- <- <- <-; left; reflexivity].
    destruct (Nat.eqb (length spk) 2592%nat); [| cbn [negb] in H; injection H as <- <- <- <-; left; reflexivity].
    destruct (Z.eqb (check_server_random sr) TLS13_OK); [| cbn [negb] in H; injection H as <- <- <- <-; left; reflexivity].
    destruct (decode_client_hello ch) as [[rc_ch cr] cs].
    destruct (Z.eqb rc_ch TLS13_OK); [| cbn [negb] in H; injection H as <- <- <- <-; left; reflexivity].
    destruct (HybridKemSpec.hybrid_server_encaps sec mm cs) as [[ss hss] |]; [| injection H as <- <- <- <-; left; reflexivity].
    destruct (Tls13HkdfSpec.tls13_derive_handshake_keys [] hss _) as [hk |]; [| injection H as <- <- <- <-; left; reflexivity].
    destruct (aead_protect _ encode_encrypted_extensions _) as [[[a1 e1] tx1] |]; [| injection H as <- <- <- <-; left; reflexivity].
    set (opt_cr := if Z.eqb (c_require_client_auth c) 0 then _ else _) in H.
    destruct opt_cr as [[[[trp txp] rp] crf] |]; [| injection H as <- <- <- <-; left; reflexivity].
    destruct (aead_protect txp _ _) as [[[a2 e2] tx2] |]; [| injection H as <- <- <- <-; left; reflexivity].
    destruct (MldsaSpec.sign_pure ssk _ [] srnd); [| injection H as <- <- <- <-; left; reflexivity].
    destruct (aead_protect tx2 _ _) as [[[a3 e3] tx3] |]; [| injection H as <- <- <- <-; left; reflexivity].
    destruct (compute_finished _ _); [| injection H as <- <- <- <-; left; reflexivity].
    destruct (aead_protect tx3 _ _) as [[[a4 e4] tx4] |]; [| injection H as <- <- <- <-; left; reflexivity].
    destruct (Tls13HkdfSpec.tls13_derive_app_keys _ _); injection H as <- <- <- <-; left; reflexivity.
  - pose proof H as Horig.
    unfold server_recv_client_record in H.
    destruct (Z.eqb (c_role c) TLS13_ROLE_SERVER &&
              Z.eqb (c_hs_keys_active c) 1 &&
              Z.eqb (c_app_keys_active c) 1 &&
              Z.eqb (c_ephem_active c) 0 &&
              is_server_hs_recv_state (c_state c) &&
              (negb (Z.eqb (c_state c) TLS13_ST_S_WAIT_CLIENT_FIN && Z.eqb (c_require_client_auth c) 1) ||
               (Z.eqb (c_peer_cert_received c) 1 && Z.eqb (c_peer_cv_verified c) 1))) eqn:Hpre;
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    cbn [negb] in H.
    rewrite !andb_true_iff in Hpre. destruct Hpre as [[[[[_ _] _] _] Hrecv_st] _].
    destruct (length enc <? 17)%nat; [injection H as <- <-; left; reflexivity |].
    destruct (4656 <? length enc)%nat; [injection H as <- <-; left; reflexivity |].
    destruct (aead_unprotect (c_hs_rx_aead c) aad enc) as [[[msg ctype] hs_rx'] |];
      [| injection H as <- <-; left; reflexivity].
    destruct (Z.eqb ctype TLS13_CT_ALERT).
    { destruct (decode_alert msg) as [[rc_a lvl] desc].
      destruct (Z.eqb rc_a TLS13_OK); injection H as <- <-; left; reflexivity. }
    destruct (Z.eqb ctype TLS13_CT_HANDSHAKE && Nat.leb 4%nat (length msg));
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    cbn [negb] in H.
    destruct (Z.eqb (c_state c) TLS13_ST_S_WAIT_CLIENT_CERT) eqn:Scert.
    { destruct (Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE);
        [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
      destruct (decode_certificate msg) as [rc_c pk].
      destruct (Z.eqb rc_c TLS13_OK);
        [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
      destruct (Z.eqb (c_peer_pk_pinned (conn_with_hs_rx c hs_rx')) 0 ||
                negb (list_z_eqb pk (c_expected_peer_pk (conn_with_hs_rx c hs_rx'))));
        injection H as <- <-; left; reflexivity. }
    destruct (Z.eqb (c_state c) TLS13_ST_S_WAIT_CLIENT_CV) eqn:Scv.
    { destruct (Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE_VERIFY);
        [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
      destruct (decode_certificate_verify msg) as [rc_cv sig].
      destruct (Z.eqb rc_cv TLS13_OK);
        [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
      destruct (MldsaSpec.verify_pure _ _ [] sig);
        cbn [negb] in H; injection H as <- <-; left; reflexivity. }
    unfold is_server_hs_recv_state in Hrecv_st.
    rewrite Scert, Scv in Hrecv_st. cbn [orb] in Hrecv_st.
    apply Z.eqb_eq in Hrecv_st.
    destruct (Z.eqb (nth 0 msg 0) TLS13_HS_FINISHED);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    destruct (decode_finished msg) as [rc_f vd].
    destruct (Z.eqb rc_f TLS13_OK);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    cbn [negb] in H.
    destruct (compute_finished (c_client_hs_traffic_secret (conn_with_hs_rx c hs_rx'))
                (Sha384Spec.sha384_hash (c_transcript (conn_with_hs_rx c hs_rx')))) as [exp |] eqn:Hcf;
      [| injection H as <- <-; left; reflexivity].
    destruct (list_z_eqb vd exp);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    cbn [negb] in H. injection H as <- <-.
    cbn [conn_with_hs_rx c_client_hs_traffic_secret c_transcript] in Hcf.
    right. unfold verified_fin_transition.
    exists aad, enc, exp. split; [right; repeat split; assumption | reflexivity].
  - unfold key_update_tx in H.
    destruct (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    destruct (TLS13_MAX_KEY_UPDATES <=? c_key_updates_tx c);
      [injection H as <- <-; left; reflexivity |].
    destruct (derive_next_traffic_secret _); [| injection H as <- <-; left; reflexivity].
    destruct (Tls13HkdfSpec.tls13_derive_traffic_keys _); injection H as <- <-; left; reflexivity.
  - unfold key_update_rx in H.
    destruct (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1);
      [| cbn [negb] in H; injection H as <- <-; left; reflexivity].
    destruct (TLS13_MAX_KEY_UPDATES <=? c_key_updates_rx c);
      [injection H as <- <-; left; reflexivity |].
    destruct (derive_next_traffic_secret _); [| injection H as <- <-; left; reflexivity].
    destruct (Tls13HkdfSpec.tls13_derive_traffic_keys _); injection H as <- <-; left; reflexivity.
  - unfold app_send in H.
    destruct (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1 && Z.eqb (c_pending_key_update_tx c) 0);
      [| cbn [negb] in H; injection H as <- <- <- <-; left; reflexivity].
    destruct (4096 <? length pl)%nat; [injection H as <- <- <- <-; left; reflexivity |].
    destruct (TLS13_MAX_APP_SEQ <=? aead_seq (c_app_tx_aead c)); [injection H as <- <- <- <-; left; reflexivity |].
    destruct (aead_protect _ _ _) as [[[a e] tx'] |]; injection H as <- <- <- <-; left; reflexivity.
  - unfold send_key_update in H.
    destruct (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1);
      [| cbn [negb] in H; injection H as <- <- <- <-; left; reflexivity].
    destruct (negb (Z.eqb (c_pending_key_update_tx c) 0) && negb (Z.eqb req TLS13_KEY_UPDATE_NOT_REQUESTED));
      [injection H as <- <- <- <-; left; reflexivity |].
    destruct (encode_key_update req) as [rc_e ku].
    destruct (Z.eqb rc_e TLS13_OK); [| cbn [negb] in H; injection H as <- <- <- <-; left; reflexivity].
    destruct (TLS13_MAX_KEY_UPDATES <=? c_key_updates_tx c); [injection H as <- <- <- <-; left; reflexivity |].
    destruct (TLS13_MAX_APP_SEQ <=? aead_seq (c_app_tx_aead c)); [injection H as <- <- <- <-; left; reflexivity |].
    destruct (aead_protect _ _ _) as [[[a e] tx'] |]; [| injection H as <- <- <- <-; left; reflexivity].
    destruct (key_update_tx c) as [rc_r c2] eqn:Hku.
    assert (Hfin2 : c_peer_fin_verified c2 = c_peer_fin_verified c).
    { unfold key_update_tx in Hku.
      destruct (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1);
        [| cbn [negb] in Hku; injection Hku as <- <-; reflexivity].
      destruct (TLS13_MAX_KEY_UPDATES <=? c_key_updates_tx c); [injection Hku as <- <-; reflexivity |].
      destruct (derive_next_traffic_secret _); [| injection Hku as <- <-; reflexivity].
      destruct (Tls13HkdfSpec.tls13_derive_traffic_keys _); injection Hku as <- <-; reflexivity. }
    destruct (Z.eqb rc_r TLS13_OK); cbn [negb] in H; injection H as <- <- <- <-; left; exact Hfin2.
  - unfold send_close_notify in H.
    destruct (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1);
      [| cbn [negb] in H; injection H as <- <- <- <-; left; reflexivity].
    destruct (TLS13_MAX_APP_SEQ <=? aead_seq (c_app_tx_aead c)); [injection H as <- <- <- <-; left; reflexivity |].
    destruct (aead_protect _ _ _) as [[[a e] tx'] |]; injection H as <- <- <- <-; left; reflexivity.
  - unfold app_recv in H.
    destruct (Z.eqb (c_state c) TLS13_ST_CONNECTED && Z.eqb (c_app_keys_active c) 1);
      [| cbn [negb] in H; injection H as <- <- <- <- <-; left; reflexivity].
    destruct (length enc <? 17)%nat; [injection H as <- <- <- <- <-; left; reflexivity |].
    destruct (4113 <? length enc)%nat; [injection H as <- <- <- <- <-; left; reflexivity |].
    destruct (TLS13_MAX_APP_SEQ <=? aead_seq (c_app_rx_aead c)); [injection H as <- <- <- <- <-; left; reflexivity |].
    destruct (aead_unprotect _ _ _) as [[[cnt cty] rx'] |]; [| injection H as <- <- <- <- <-; left; reflexivity].
    destruct (Z.eqb cty TLS13_CT_APPLICATION_DATA).
    { destruct (4096 <? length cnt)%nat; injection H as <- <- <- <- <-; left; reflexivity. }
    destruct (Z.eqb cty TLS13_CT_HANDSHAKE).
    { destruct (decode_key_update cnt) as [rc_k req0].
      destruct (Z.eqb rc_k TLS13_OK); [| cbn [negb] in H; injection H as <- <- <- <- <-; left; reflexivity].
      destruct (key_update_rx (conn_with_app_rx c rx')) as [rc_r c2] eqn:Hku.
      assert (Hfin2 : c_peer_fin_verified c2 = c_peer_fin_verified c).
      { unfold key_update_rx in Hku.
        destruct (Z.eqb (c_state (conn_with_app_rx c rx')) TLS13_ST_CONNECTED &&
                  Z.eqb (c_app_keys_active (conn_with_app_rx c rx')) 1);
          [| cbn [negb] in Hku; injection Hku as <- <-; reflexivity].
        destruct (TLS13_MAX_KEY_UPDATES <=? c_key_updates_rx (conn_with_app_rx c rx'));
          [injection Hku as <- <-; reflexivity |].
        destruct (derive_next_traffic_secret _); [| injection Hku as <- <-; reflexivity].
        destruct (Tls13HkdfSpec.tls13_derive_traffic_keys _); injection Hku as <- <-; reflexivity. }
      destruct (Z.eqb rc_r TLS13_OK); cbn [negb] in H;
        [destruct (Z.eqb req0 TLS13_KEY_UPDATE_REQUESTED); injection H as <- <- <- <- <-; left; exact Hfin2
        | injection H as <- <- <- <- <-; left; reflexivity]. }
    destruct (Z.eqb cty TLS13_CT_ALERT).
    { destruct (decode_alert cnt) as [[rc_a lvl] desc].
      destruct (Z.eqb rc_a TLS13_OK); [| cbn [negb] in H; injection H as <- <- <- <- <-; left; reflexivity].
      destruct (Z.eqb lvl TLS13_ALERT_WARNING && Z.eqb desc TLS13_ALERT_CLOSE_NOTIFY);
        injection H as <- <- <- <- <-; left; reflexivity. }
    injection H as <- <- <- <- <-; left; reflexivity.
Qed.

Lemma reachable_trace_invariant : forall tr c,
  reachable_trace tr c ->
  conn_valid c /\
  (c_peer_cv_verified c = 1 -> exists c1 c2, In (c1, c2) tr /\ verified_cv_transition c1 c2) /\
  (c_peer_fin_verified c = 1 -> exists c1 c2, In (c1, c2) tr /\ verified_fin_transition c1 c2).
Proof.
  intros tr c Htr.
  induction Htr as [role rca c0 Hinit | tr0 c0 c1 _ [Hv0 [IHcv IHfin]] Hstep].
  - split; [exact (proj1 (init_conn_valid role rca TLS13_OK c0 Hinit)) |].
    unfold conn_init in Hinit.
    destruct (Z.eqb role TLS13_ROLE_CLIENT || Z.eqb role TLS13_ROLE_SERVER); [| discriminate].
    injection Hinit as <-. unfold conn_init_raw; simpl.
    split; discriminate.
  - split; [eapply proto_step_preserves_valid; eassumption |].
    split.
    + intro Hcv1.
      destruct (proto_step_cv_or_preserves c0 c1 Hstep) as [Heq | Htrans].
      * rewrite Heq in Hcv1.
        destruct (IHcv Hcv1) as [a [b [Hin Hvcv]]].
        exists a, b. split; [right; exact Hin | exact Hvcv].
      * exists c0, c1. split; [left; reflexivity | exact Htrans].
    + intro Hfin1.
      destruct (proto_step_fin_or_preserves c0 c1 Hstep) as [Heq | Htrans].
      * rewrite Heq in Hfin1.
        destruct (IHfin Hfin1) as [a [b [Hin Hvfin]]].
        exists a, b. split; [right; exact Hin | exact Hvfin].
      * exists c0, c1. split; [left; reflexivity | exact Htrans].
Qed.

Theorem reachable_connected_authenticated_and_valid : forall c,
  reachable c ->
  conn_valid c /\
  (c_state c = TLS13_ST_CONNECTED ->
   ephem_scrubbed c /\
   hs_keys_scrubbed c /\
   c_master_secret c = repeat 0 48%nat /\
   c_sf_transcript_hash c = repeat 0 48%nat /\
   exists tr,
     reachable_trace tr c /\
     (exists c1 c2, In (c1, c2) tr /\ verified_fin_transition c1 c2) /\
     ((c_role c = TLS13_ROLE_CLIENT \/ c_require_client_auth c = 1) ->
      exists c1 c2, In (c1, c2) tr /\ verified_cv_transition c1 c2)).
Proof.
  intros c Hreach.
  apply reachable_iff_trace in Hreach as [tr Htr].
  destruct (reachable_trace_invariant tr c Htr) as [Hv [Hcv Hfin]].
  split; [exact Hv |].
  intro Hst.
  pose proof Hv as Hv0.
  destruct Hv0 as [Hrole [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hconn _]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  destruct (Hconn Hst) as [Hpf1 [_ [Hhs [Heph [Hms [Hsfh [Hcli Hsrv]]]]]]].
  split; [exact Heph | split; [exact Hhs | split; [exact Hms | split; [exact Hsfh |]]]].
  exists tr. split; [exact Htr | split].
  - apply Hfin; exact Hpf1.
  - intros [Hr_cli | Hrca1].
    + apply Hcv. exact (proj2 (Hcli Hr_cli)).
    + destruct Hrole as [Hr_cli | Hr_srv].
      * apply Hcv. exact (proj2 (Hcli Hr_cli)).
      * apply Hcv. exact (proj2 (Hsrv Hr_srv Hrca1)).
Qed.
