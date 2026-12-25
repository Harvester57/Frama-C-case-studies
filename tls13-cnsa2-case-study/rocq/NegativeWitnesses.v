(** * Concrete Negative-Witness Refutation Theorems for Tls13Cnsa2Verified
 *
 * Track B: Rocq 9.2 (zero Admitted, zero custom axioms, closed under global context).
 *
 * 15 concrete single-defect refutation witnesses proved via vm_compute; reflexivity,
 * directly matching RFC8446_CNSA2_MANIFEST.json downgrade_and_validation,
 * finished_and_key_update, and state_machine_attacks vectors:
 *   1.  negative_witness_downgrade_tls12 (DOWNGRD\x01 sentinel)
 *   2.  negative_witness_downgrade_tls11 (DOWNGRD\x00 sentinel)
 *   3.  negative_witness_hrr_magic_random (SHA-256("HelloRetryRequest") random)
 *   4.  negative_witness_wrong_cipher_suite (0x1301 in CH and SH)
 *   5.  negative_witness_wrong_named_group (0x001D in CH and SH)
 *   6.  negative_witness_wrong_sig_alg (0x0804 in CH, CR, and CV)
 *   7.  negative_witness_wrong_tls_version (0x0303 in CH and SH supported_versions)
 *   8.  negative_witness_key_update_bad_flag (request_update = 2 and 255)
 *   9.  negative_witness_key_update_17th_cap (17th KeyUpdate TX rejected + RX fail-closed abort)
 *   10. negative_witness_client_skip_cv (Finished arriving in C_WAIT_CV)
 *   11. negative_witness_mtls_skip_client_cv (Client Finished arriving in S_WAIT_CLIENT_CV)
 *   12. negative_witness_app_before_connected_and_forged_tag (pre-CONNECTED I/O + 1-bit GCM forgery)
 *   13. negative_witness_bad_signature (TLS13_ERR_BAD_SIGNATURE on client and mTLS server CV)
 *   14. negative_witness_bad_finished (TLS13_ERR_BAD_FINISHED on client and server Finished)
 *   15. negative_witness_peer_pk_mismatch (TLS13_ERR_PEER_PK_MISMATCH on unpinned and mismatched RPK)
 *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From Tls13Cnsa2Verified Require Import Tls13WireSpec Tls13StateSpec Tls13HandshakeSpec.
Import ListNotations.

Open Scope Z_scope.

(* Helper: patch 2 big-endian bytes at offset `off` in a byte list *)
Definition patch_u16_at (bs : list Z) (off : nat) (val : Z) : list Z :=
  firstn off bs ++ u16_be val ++ skipn (off + 2) bs.

Definition patch_xor_at (bs : list Z) (off : nat) (mask : Z) : list Z :=
  firstn off bs ++ [ Z.lxor (nth off bs 0) mask ] ++ skipn (S off) bs.

Definition nw_dummy_share : list Z := 0x04 :: repeat 0 1664%nat.
Definition nw_valid_rand : list Z := map Z.of_nat (seq 0 32).
Definition nw_base_ch : list Z := encode_client_hello nw_valid_rand nw_dummy_share.
Definition nw_base_sh : list Z := encode_server_hello nw_valid_rand nw_dummy_share.

(* 1. TLS 1.2 downgrade sentinel ("DOWNGRD\x01") *)
Theorem negative_witness_downgrade_tls12 :
  let sr := repeat 0xaa 24%nat ++ tls13_downgrade_tls12 in
  fst (fst (decode_server_hello (encode_server_hello sr nw_dummy_share))) = TLS13_ERR_DOWNGRADE.
Proof. vm_compute. reflexivity. Qed.

(* 2. TLS 1.1 or below downgrade sentinel ("DOWNGRD\x00") *)
Theorem negative_witness_downgrade_tls11 :
  let sr := repeat 0xbb 24%nat ++ tls13_downgrade_tls11 in
  fst (fst (decode_server_hello (encode_server_hello sr nw_dummy_share))) = TLS13_ERR_DOWNGRADE.
Proof. vm_compute. reflexivity. Qed.

(* 3. HelloRetryRequest magic ServerHello.random *)
Theorem negative_witness_hrr_magic_random :
  fst (fst (decode_server_hello (encode_server_hello tls13_hrr_random nw_dummy_share))) =
    TLS13_ERR_HRR_REJECTED.
Proof. vm_compute. reflexivity. Qed.

(* 4. Non-CNSA-2.0 cipher suite (0x1301 TLS_AES_128_GCM_SHA256) in CH and SH *)
Theorem negative_witness_wrong_cipher_suite :
  fst (fst (decode_client_hello (patch_u16_at nw_base_ch 41%nat 0x1301))) = TLS13_ERR_UNSUPPORTED_CIPHER /\
  fst (fst (decode_server_hello (patch_u16_at nw_base_sh 39%nat 0x1301))) = TLS13_ERR_UNSUPPORTED_CIPHER.
Proof. vm_compute. split; reflexivity. Qed.

(* 5. Non-CNSA-2.0 named group (0x001D x25519) in CH supported_groups, CH key_share, and SH key_share *)
Theorem negative_witness_wrong_named_group :
  fst (fst (decode_client_hello (patch_u16_at nw_base_ch 60%nat 0x001D))) = TLS13_ERR_UNSUPPORTED_GROUP /\
  fst (fst (decode_client_hello (patch_u16_at nw_base_ch 76%nat 0x001D))) = TLS13_ERR_UNSUPPORTED_GROUP /\
  fst (fst (decode_server_hello (patch_u16_at nw_base_sh 54%nat 0x001D))) = TLS13_ERR_UNSUPPORTED_GROUP.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* 6. Non-CNSA-2.0 signature algorithm (0x0804 rsa_pss_rsae_sha256) in CH, CR, and CV *)
Theorem negative_witness_wrong_sig_alg :
  let base_cv := encode_certificate_verify (repeat 0 4627%nat) in
  fst (fst (decode_client_hello (patch_u16_at nw_base_ch 68%nat 0x0804))) = TLS13_ERR_UNSUPPORTED_SIGALG /\
  decode_certificate_request (patch_u16_at encode_certificate_request 13%nat 0x0804) =
    TLS13_ERR_UNSUPPORTED_SIGALG /\
  fst (decode_certificate_verify (patch_u16_at base_cv 4%nat 0x0804)) = TLS13_ERR_UNSUPPORTED_SIGALG.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* 7. Non-TLS-1.3 supported_versions (0x0303 TLS 1.2) in CH and SH *)
Theorem negative_witness_wrong_tls_version :
  fst (fst (decode_client_hello (patch_u16_at nw_base_ch 52%nat 0x0303))) = TLS13_ERR_UNSUPPORTED_VERSION /\
  fst (fst (decode_server_hello (patch_u16_at nw_base_sh 48%nat 0x0303))) = TLS13_ERR_UNSUPPORTED_VERSION.
Proof. vm_compute. split; reflexivity. Qed.

(* 8. Invalid KeyUpdate request_update flags (2 and 255) *)
Theorem negative_witness_key_update_bad_flag :
  fst (encode_key_update 2) = TLS13_ERR_INVALID_ARG /\
  fst (encode_key_update 255) = TLS13_ERR_INVALID_ARG /\
  fst (decode_key_update (hs_hdr TLS13_HS_KEY_UPDATE 1 ++ [ 2 ])) = TLS13_ERR_DECODE /\
  fst (decode_key_update (hs_hdr TLS13_HS_KEY_UPDATE 1 ++ [ 255 ])) = TLS13_ERR_DECODE.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* 9. 17th KeyUpdate rejected after TLS13_MAX_KEY_UPDATES (16) exhausted, RX aborts fail-closed *)
Definition nw_conn_at_ku_cap : tls13_conn :=
  let c0 := kat_make_connected TLS13_ROLE_CLIENT in
  mkTls13Conn
    (c_role c0) (c_state c0) (c_require_client_auth c0) (c_cert_requested c0)
    (c_peer_cert_received c0) (c_peer_cv_verified c0) (c_peer_fin_verified c0)
    (c_hs_keys_active c0) (c_app_keys_active c0) (c_ephem_active c0)
    TLS13_MAX_KEY_UPDATES TLS13_MAX_KEY_UPDATES (c_last_alert c0) (c_peer_pk_pinned c0) 0
    (c_transcript c0) (c_client_random c0) (c_server_random c0)
    (c_expected_peer_pk c0) (c_peer_pk c0)
    (c_ephem_ec_sk c0) (c_ephem_mlkem_dk c0)
    (c_handshake_secret c0) (c_client_hs_traffic_secret c0) (c_server_hs_traffic_secret c0)
    (c_hs_tx_aead c0) (c_hs_rx_aead c0)
    (c_master_secret c0) (c_client_app_traffic_secret c0) (c_server_app_traffic_secret c0)
    (c_app_tx_aead c0) (c_app_rx_aead c0) (c_sf_transcript_hash c0).

Theorem negative_witness_key_update_17th_cap :
  let '(rc_tx, c_tx, _, _) := send_key_update nw_conn_at_ku_cap TLS13_KEY_UPDATE_NOT_REQUESTED in
  let '(rc_rx, c_rx) := key_update_rx nw_conn_at_ku_cap in
  let ku_msg := snd (encode_key_update TLS13_KEY_UPDATE_NOT_REQUESTED) in
  match aead_protect (c_app_rx_aead nw_conn_at_ku_cap) ku_msg TLS13_CT_HANDSHAKE with
  | Some (aad_ku, enc_ku, _) =>
      let '(rc_recv, c_err, _, _, _) := app_recv nw_conn_at_ku_cap aad_ku enc_ku in
      rc_tx = TLS13_ERR_KEY_UPDATE_LIMIT /\
      c_key_updates_tx c_tx = TLS13_MAX_KEY_UPDATES /\
      rc_rx = TLS13_ERR_KEY_UPDATE_LIMIT /\
      c_key_updates_rx c_rx = TLS13_MAX_KEY_UPDATES /\
      rc_recv = TLS13_ERR_KEY_UPDATE_LIMIT /\
      c_state c_err = TLS13_ST_ERROR /\
      c_app_keys_active c_err = 0
  | None => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* 10. Client in C_WAIT_CV rejects early Finished skipping CertificateVerify *)
Definition nw_client_wait_cv : tls13_conn :=
  let hs_aead := mkAeadCtx kat_sa01_server_app_key kat_sa01_server_app_iv 0 in
  mkTls13Conn
    TLS13_ROLE_CLIENT TLS13_ST_C_WAIT_CV 0 0 1 0 0 1 0 0 0 0 0 1 0
    [] (repeat 0 32%nat) (repeat 0 32%nat)
    (repeat 0 2592%nat) (repeat 0 2592%nat)
    (repeat 0 48%nat) (repeat 0 3168%nat)
    (repeat 0 48%nat) (repeat 0 48%nat) (repeat 0 48%nat)
    aead_ctx_zero hs_aead
    (repeat 0 48%nat) (repeat 0 48%nat) (repeat 0 48%nat)
    aead_ctx_zero aead_ctx_zero (repeat 0 48%nat).

Theorem negative_witness_client_skip_cv :
  let rogue_fin := encode_finished (repeat 0xaa 48%nat) in
  match aead_protect (c_hs_rx_aead nw_client_wait_cv) rogue_fin TLS13_CT_HANDSHAKE with
  | Some (aad, enc, _) =>
      let '(rc, c') := client_recv_hs_record nw_client_wait_cv aad enc in
      rc = TLS13_ERR_UNEXPECTED_MSG /\
      c_state c' = TLS13_ST_ERROR /\
      c_hs_keys_active c' = 0 /\
      c_app_keys_active c' = 0
  | None => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* 11. mTLS Server in S_WAIT_CLIENT_CV rejects early client Finished skipping client CV *)
Definition nw_mtls_server_wait_cv : tls13_conn :=
  let hs_aead := mkAeadCtx kat_sa01_client_app_key kat_sa01_client_app_iv 0 in
  mkTls13Conn
    TLS13_ROLE_SERVER TLS13_ST_S_WAIT_CLIENT_CV 1 1 1 0 0 1 1 0 0 0 0 1 0
    [] (repeat 0 32%nat) (repeat 0 32%nat)
    (repeat 0 2592%nat) (repeat 0 2592%nat)
    (repeat 0 48%nat) (repeat 0 3168%nat)
    (repeat 0 48%nat) (repeat 0 48%nat) (repeat 0 48%nat)
    aead_ctx_zero hs_aead
    kat_sa01_master_secret kat_sa01_client_app_secret kat_sa01_server_app_secret
    aead_ctx_zero aead_ctx_zero kat_sa01_sf_hash.

Theorem negative_witness_mtls_skip_client_cv :
  let rogue_fin := encode_finished (repeat 0xbb 48%nat) in
  match aead_protect (c_hs_rx_aead nw_mtls_server_wait_cv) rogue_fin TLS13_CT_HANDSHAKE with
  | Some (aad, enc, _) =>
      let '(rc, s') := server_recv_client_record nw_mtls_server_wait_cv aad enc in
      rc = TLS13_ERR_UNEXPECTED_MSG /\
      c_state s' = TLS13_ST_ERROR /\
      c_hs_keys_active s' = 0 /\
      c_app_keys_active s' = 0
  | None => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* 12. Pre-CONNECTED app_send/app_recv rejected + 1-bit forged AES-GCM record tag rejected *)
Theorem negative_witness_app_before_connected_and_forged_tag :
  let c_init := snd (conn_init TLS13_ROLE_CLIENT 0) in
  let c_conn := kat_make_connected TLS13_ROLE_CLIENT in
  let s_conn := kat_make_connected TLS13_ROLE_SERVER in
  let '(rc_pre_tx, _, _, _) := app_send c_init [ 0x41 ] in
  let '(rc_pre_rx, _, _, _, _) := app_recv c_init kat_sa02_c2s_aad0 kat_sa02_c2s_enc0 in
  let '(_, _, aad, enc) := app_send c_conn kat_sa02_c2s_pt0 in
  let forged_enc := patch_xor_at enc (length enc - 1)%nat 0x01 in
  let '(rc_forge, s_err, _, _, _) := app_recv s_conn aad forged_enc in
  rc_pre_tx = TLS13_ERR_STATE /\
  rc_pre_rx = TLS13_ERR_STATE /\
  rc_forge = TLS13_ERR_BAD_RECORD_MAC /\
  c_state s_err = TLS13_ST_ERROR /\
  c_last_alert s_err = TLS13_ALERT_BAD_RECORD_MAC /\
  c_app_keys_active s_err = 0.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* 13. Tampered CertificateVerify signature rejected with TLS13_ERR_BAD_SIGNATURE *)
Theorem negative_witness_bad_signature :
  let bad_cv := encode_certificate_verify (repeat 0x55 4627%nat) in
  match aead_protect (c_hs_rx_aead nw_client_wait_cv) bad_cv TLS13_CT_HANDSHAKE,
        aead_protect (c_hs_rx_aead nw_mtls_server_wait_cv) bad_cv TLS13_CT_HANDSHAKE with
  | Some (c_aad, c_enc, _), Some (s_aad, s_enc, _) =>
      let '(rc_c, c_err) := client_recv_hs_record nw_client_wait_cv c_aad c_enc in
      let '(rc_s, s_err) := server_recv_client_record nw_mtls_server_wait_cv s_aad s_enc in
      rc_c = TLS13_ERR_BAD_SIGNATURE /\
      c_state c_err = TLS13_ST_ERROR /\
      c_last_alert c_err = TLS13_ALERT_DECRYPT_ERROR /\
      c_hs_keys_active c_err = 0 /\
      rc_s = TLS13_ERR_BAD_SIGNATURE /\
      c_state s_err = TLS13_ST_ERROR /\
      c_last_alert s_err = TLS13_ALERT_DECRYPT_ERROR /\
      c_hs_keys_active s_err = 0 /\
      c_app_keys_active s_err = 0
  | _, _ => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* 14. Tampered Finished MAC rejected with TLS13_ERR_BAD_FINISHED *)
Definition nw_client_wait_fin : tls13_conn :=
  let hs_aead := mkAeadCtx kat_sa01_server_app_key kat_sa01_server_app_iv 0 in
  mkTls13Conn
    TLS13_ROLE_CLIENT TLS13_ST_C_WAIT_FIN 0 0 1 1 0 1 0 0 0 0 0 1 0
    [] (repeat 0 32%nat) (repeat 0 32%nat)
    (repeat 0 2592%nat) (repeat 0 2592%nat)
    (repeat 0 48%nat) (repeat 0 3168%nat)
    kat_sa01_master_secret kat_sa01_client_app_secret kat_sa01_server_app_secret
    aead_ctx_zero hs_aead
    (repeat 0 48%nat) (repeat 0 48%nat) (repeat 0 48%nat)
    aead_ctx_zero aead_ctx_zero (repeat 0 48%nat).

Definition nw_server_wait_fin : tls13_conn :=
  let hs_aead := mkAeadCtx kat_sa01_client_app_key kat_sa01_client_app_iv 0 in
  mkTls13Conn
    TLS13_ROLE_SERVER TLS13_ST_S_WAIT_CLIENT_FIN 1 1 1 1 0 1 1 0 0 0 0 1 0
    [] (repeat 0 32%nat) (repeat 0 32%nat)
    (repeat 0 2592%nat) (repeat 0 2592%nat)
    (repeat 0 48%nat) (repeat 0 3168%nat)
    kat_sa01_master_secret kat_sa01_client_app_secret kat_sa01_server_app_secret
    aead_ctx_zero hs_aead
    kat_sa01_master_secret kat_sa01_client_app_secret kat_sa01_server_app_secret
    aead_ctx_zero aead_ctx_zero kat_sa01_sf_hash.

Theorem negative_witness_bad_finished :
  let bad_fin := encode_finished (repeat 0x33 48%nat) in
  match aead_protect (c_hs_rx_aead nw_client_wait_fin) bad_fin TLS13_CT_HANDSHAKE,
        aead_protect (c_hs_rx_aead nw_server_wait_fin) bad_fin TLS13_CT_HANDSHAKE with
  | Some (c_aad, c_enc, _), Some (s_aad, s_enc, _) =>
      let '(rc_c, c_err) := client_recv_hs_record nw_client_wait_fin c_aad c_enc in
      let '(rc_s, s_err) := server_recv_client_record nw_server_wait_fin s_aad s_enc in
      rc_c = TLS13_ERR_BAD_FINISHED /\
      c_state c_err = TLS13_ST_ERROR /\
      c_last_alert c_err = TLS13_ALERT_DECRYPT_ERROR /\
      c_hs_keys_active c_err = 0 /\
      rc_s = TLS13_ERR_BAD_FINISHED /\
      c_state s_err = TLS13_ST_ERROR /\
      c_last_alert s_err = TLS13_ALERT_DECRYPT_ERROR /\
      c_hs_keys_active s_err = 0 /\
      c_app_keys_active s_err = 0
  | _, _ => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* 15. Unpinned or mismatched peer raw public key rejected with TLS13_ERR_PEER_PK_MISMATCH *)
Definition nw_client_wait_cert (pinned : Z) (expected_pk : list Z) : tls13_conn :=
  let hs_aead := mkAeadCtx kat_sa01_server_app_key kat_sa01_server_app_iv 0 in
  mkTls13Conn
    TLS13_ROLE_CLIENT TLS13_ST_C_WAIT_CR_OR_CERT 0 0 0 0 0 1 0 0 0 0 0 pinned 0
    [] (repeat 0 32%nat) (repeat 0 32%nat)
    expected_pk (repeat 0 2592%nat)
    (repeat 0 48%nat) (repeat 0 3168%nat)
    (repeat 0 48%nat) (repeat 0 48%nat) (repeat 0 48%nat)
    aead_ctx_zero hs_aead
    (repeat 0 48%nat) (repeat 0 48%nat) (repeat 0 48%nat)
    aead_ctx_zero aead_ctx_zero (repeat 0 48%nat).

Definition nw_server_wait_cert (pinned : Z) (expected_pk : list Z) : tls13_conn :=
  let hs_aead := mkAeadCtx kat_sa01_client_app_key kat_sa01_client_app_iv 0 in
  mkTls13Conn
    TLS13_ROLE_SERVER TLS13_ST_S_WAIT_CLIENT_CERT 1 1 0 0 0 1 1 0 0 0 0 pinned 0
    [] (repeat 0 32%nat) (repeat 0 32%nat)
    expected_pk (repeat 0 2592%nat)
    (repeat 0 48%nat) (repeat 0 3168%nat)
    (repeat 0 48%nat) (repeat 0 48%nat) (repeat 0 48%nat)
    aead_ctx_zero hs_aead
    kat_sa01_master_secret kat_sa01_client_app_secret kat_sa01_server_app_secret
    aead_ctx_zero aead_ctx_zero kat_sa01_sf_hash.

Theorem negative_witness_peer_pk_mismatch :
  let pk_a := repeat 0x11 2592%nat in
  let pk_b := repeat 0x22 2592%nat in
  let cert_a := encode_certificate pk_a in
  let c_unpin := nw_client_wait_cert 0 pk_a in
  let c_pin_b := nw_client_wait_cert 1 pk_b in
  let s_unpin := nw_server_wait_cert 0 pk_a in
  let s_pin_b := nw_server_wait_cert 1 pk_b in
  match aead_protect (c_hs_rx_aead c_unpin) cert_a TLS13_CT_HANDSHAKE,
        aead_protect (c_hs_rx_aead s_unpin) cert_a TLS13_CT_HANDSHAKE with
  | Some (c_aad, c_enc, _), Some (s_aad, s_enc, _) =>
      let '(rc_cu, cu_err) := client_recv_hs_record c_unpin c_aad c_enc in
      let '(rc_cm, cm_err) := client_recv_hs_record c_pin_b c_aad c_enc in
      let '(rc_su, su_err) := server_recv_client_record s_unpin s_aad s_enc in
      let '(rc_sm, sm_err) := server_recv_client_record s_pin_b s_aad s_enc in
      rc_cu = TLS13_ERR_PEER_PK_MISMATCH /\ c_state cu_err = TLS13_ST_ERROR /\
      rc_cm = TLS13_ERR_PEER_PK_MISMATCH /\ c_state cm_err = TLS13_ST_ERROR /\
      rc_su = TLS13_ERR_PEER_PK_MISMATCH /\ c_state su_err = TLS13_ST_ERROR /\
      rc_sm = TLS13_ERR_PEER_PK_MISMATCH /\ c_state sm_err = TLS13_ST_ERROR
  | _, _ => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.
