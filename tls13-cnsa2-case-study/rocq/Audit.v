(** * Exhaustive Print Assumptions Audit for Tls13Cnsa2Verified
 *
 * Every Theorem, Lemma, Corollary, Proposition, and Fact declaration across
 * all 4 specification/witness modules (113/113) must report
 * "Closed under the global context" (zero Admitted, zero custom axioms,
 * zero classical/extensionality axioms).
 *)

From Tls13Cnsa2Verified Require Import
  Tls13WireSpec Tls13StateSpec Tls13HandshakeSpec NegativeWitnesses.

(* Tls13WireSpec: 15 Lemmas + 17 universal Theorems *)
Print Assumptions list_z_eqb_eq.
Print Assumptions list_z_eqb_refl.
Print Assumptions list_z_eqb_false_iff.
Print Assumptions firstn_app_exact_z.
Print Assumptions skipn_app_exact_z.
Print Assumptions read_u16_be_u16_be.
Print Assumptions derive_finished_key_total.
Print Assumptions compute_finished_total.
Print Assumptions derive_next_traffic_secret_total.
Print Assumptions length_encode_client_hello.
Print Assumptions length_encode_server_hello.
Print Assumptions length_encode_certificate.
Print Assumptions length_encode_certificate_verify.
Print Assumptions length_encode_finished.
Print Assumptions downgrade_tail_ne_hrr.
Print Assumptions client_hello_roundtrip.
Print Assumptions server_hello_roundtrip.
Print Assumptions server_hello_rejects_downgrade_tls12.
Print Assumptions server_hello_rejects_downgrade_tls11.
Print Assumptions server_hello_rejects_hrr.
Print Assumptions encrypted_extensions_roundtrip.
Print Assumptions certificate_request_roundtrip.
Print Assumptions certificate_roundtrip.
Print Assumptions certificate_verify_roundtrip.
Print Assumptions finished_roundtrip.
Print Assumptions key_update_roundtrip.
Print Assumptions key_update_rejects_invalid_flag.
Print Assumptions alert_roundtrip.
Print Assumptions alert_rejects_invalid_level.
Print Assumptions cv_input_len_146.
Print Assumptions cv_input_server_client_disjoint.
Print Assumptions certificate_verify_rejects_wrong_sig_alg.

(* Tls13StateSpec: 38 Lemmas + 11 universal Theorems *)
Print Assumptions aead_ctx_zero_valid.
Print Assumptions aead_ctx_zero_is_zero.
Print Assumptions aead_protect_preserves_valid.
Print Assumptions aead_unprotect_preserves_valid.
Print Assumptions tls13_max_gcm_enc_bytes_z.
Print Assumptions aead_protect_enc_len.
Print Assumptions aead_protect_total.
Print Assumptions aead_unprotect_protect_roundtrip.
Print Assumptions decode_client_hello_lens.
Print Assumptions decode_server_hello_lens.
Print Assumptions decode_certificate_len.
Print Assumptions tls13_derive_handshake_keys_lens.
Print Assumptions tls13_derive_app_keys_lens.
Print Assumptions aead_ctx_mk_valid.
Print Assumptions conn_abort_valid.
Print Assumptions conn_close_valid.
Print Assumptions conn_pin_peer_pk_valid.
Print Assumptions conn_with_hs_rx_valid.
Print Assumptions conn_with_app_rx_valid.
Print Assumptions conn_with_alert_valid.
Print Assumptions conn_with_pending_ku_valid.
Print Assumptions client_start_valid.
Print Assumptions client_recv_sh_valid.
Print Assumptions client_recv_hs_record_valid.
Print Assumptions client_finish_valid.
Print Assumptions server_recv_ch_valid.
Print Assumptions server_recv_client_record_valid.
Print Assumptions key_update_tx_valid.
Print Assumptions key_update_rx_valid.
Print Assumptions app_send_valid.
Print Assumptions send_key_update_valid.
Print Assumptions send_close_notify_valid.
Print Assumptions app_recv_valid.
Print Assumptions init_conn_valid.
Print Assumptions client_cannot_reach_connected_without_cv.
Print Assumptions client_cannot_reach_connected_without_finished.
Print Assumptions mtls_server_requires_client_cv.
Print Assumptions app_data_rejected_before_connected.
Print Assumptions abort_zeroizes_all_secrets.
Print Assumptions close_zeroizes_all_secrets.
Print Assumptions connected_scrubs_handshake_secrets.
Print Assumptions key_update_advances_secret_resets_seq.
Print Assumptions conn_valid_preserved_all_steps.
Print Assumptions reachable_iff_trace.
Print Assumptions proto_step_preserves_valid.
Print Assumptions proto_step_cv_or_preserves.
Print Assumptions proto_step_fin_or_preserves.
Print Assumptions reachable_trace_invariant.
Print Assumptions reachable_connected_authenticated_and_valid.

(* Tls13HandshakeSpec: 3 Lemmas + 6 universal Theorems + 8 ground vm_compute KATs *)
Print Assumptions mldsa87_keygen_internal_lens.
Print Assumptions mldsa87_verify_pure_lens.
Print Assumptions aead_ctx_from_tk_valid.
Print Assumptions honest_handshake_transcript_and_key_agreement.
Print Assumptions honest_mtls_handshake_transcript_and_key_agreement.
Print Assumptions app_recv_send_roundtrip.
Print Assumptions app_recv_rejects_forged_record.
Print Assumptions key_update_peer_agreement.
Print Assumptions close_notify_peer_shutdown.
Print Assumptions kat_wc_03_small_wire_codecs.
Print Assumptions kat_wc_06_cv_inputs.
Print Assumptions kat_fku_01_acvp_tg6_tc126_finished.
Print Assumptions kat_fku_02_acvp_tg7_tc151_finished.
Print Assumptions kat_fku_03_traffic_upd_3step.
Print Assumptions kat_sa_02_bidirectional_app_data.
Print Assumptions kat_sa_03_key_update_gen1_exchange.
Print Assumptions kat_sa_04_close_notify_shutdown.

(* NegativeWitnesses: 15 concrete single-defect refutation witnesses *)
Print Assumptions negative_witness_downgrade_tls12.
Print Assumptions negative_witness_downgrade_tls11.
Print Assumptions negative_witness_hrr_magic_random.
Print Assumptions negative_witness_wrong_cipher_suite.
Print Assumptions negative_witness_wrong_named_group.
Print Assumptions negative_witness_wrong_sig_alg.
Print Assumptions negative_witness_wrong_tls_version.
Print Assumptions negative_witness_key_update_bad_flag.
Print Assumptions negative_witness_key_update_17th_cap.
Print Assumptions negative_witness_client_skip_cv.
Print Assumptions negative_witness_mtls_skip_client_cv.
Print Assumptions negative_witness_app_before_connected_and_forged_tag.
Print Assumptions negative_witness_bad_signature.
Print Assumptions negative_witness_bad_finished.
Print Assumptions negative_witness_peer_pk_mismatch.
