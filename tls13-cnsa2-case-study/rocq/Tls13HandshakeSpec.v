(** * End-to-End TLS 1.3 CNSA 2.0 Composed Handshake, Record, KeyUpdate & KAT Proofs
 *
 * Track B: Rocq 9.2 (Stdlib + P384Verified + Sha3KdfVerified + Mlkem1024Verified
 *                    + SecP384r1Mlkem1024Verified + Aes256GcmVerified + Mldsa87Verified).
 * Zero admitted proofs, zero custom axioms, closed under the global context.
 *
 * Composes all 6 verified read-only sibling case studies end-to-end and proves:
 *   1. Universal End-to-End Protocol Theorems (6):
 *        - honest_handshake_transcript_and_key_agreement (pointwise CV signing + pinned RPK)
 *        - honest_mtls_handshake_transcript_and_key_agreement (mutual pinned RPK auth)
 *        - app_recv_send_roundtrip
 *        - app_recv_rejects_forged_record (any forged 16B tag or forged AAD on honest sealed record)
 *        - key_update_peer_agreement
 *        - close_notify_peer_shutdown
 *   2. Fast Ground vm_compute KAT Theorems (8) matching RFC8446_CNSA2_MANIFEST.json:
 *        - kat_wc_03_small_wire_codecs
 *        - kat_wc_06_cv_inputs
 *        - kat_fku_01_acvp_tg6_tc126_finished
 *        - kat_fku_02_acvp_tg7_tc151_finished
 *        - kat_fku_03_traffic_upd_3step
 *        - kat_sa_02_bidirectional_app_data
 *        - kat_sa_03_key_update_gen1_exchange
 *        - kat_sa_04_close_notify_shutdown
 *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From Sha3KdfVerified Require KeccakSpec Sha384Spec HmacHkdfSpec.
From Mlkem1024Verified Require MlkemSpec.
From SecP384r1Mlkem1024Verified Require P384EcdhSpec HybridKemSpec Tls13HkdfSpec.
From Aes256GcmVerified Require Gf128Ghash Aes256Spec Aes256GcmSpec.
From Mldsa87Verified Require MldsaField MldsaNtt MldsaCodec MldsaSpec.
From Tls13Cnsa2Verified Require Import Tls13WireSpec Tls13StateSpec.
Import ListNotations.

Open Scope Z_scope.

Local Arguments repeat {A} x n : simpl never.

Ltac simpl_conn :=
  cbn [c_role c_state c_require_client_auth c_cert_requested c_peer_cert_received
       c_peer_cv_verified c_peer_fin_verified c_hs_keys_active c_app_keys_active
       c_ephem_active c_key_updates_tx c_key_updates_rx c_last_alert c_peer_pk_pinned
       c_pending_key_update_tx
       c_transcript c_client_random c_server_random c_expected_peer_pk c_peer_pk
       c_ephem_ec_sk c_ephem_mlkem_dk c_handshake_secret c_client_hs_traffic_secret
       c_server_hs_traffic_secret c_hs_tx_aead c_hs_rx_aead c_master_secret
       c_client_app_traffic_secret c_server_app_traffic_secret c_app_tx_aead c_app_rx_aead
       c_sf_transcript_hash].

(* ========================================================================= *)
(* 1. Helper Lemmas Composing Mldsa87Verified Lengths & Soundness            *)
(* ========================================================================= *)

Lemma mldsa87_keygen_internal_lens : forall xi pk sk,
  MldsaSpec.keygen_internal xi = Some (pk, sk) ->
  length pk = 2592%nat /\ length sk = 4896%nat.
Proof.
  intros xi pk sk Hkg.
  unfold MldsaSpec.keygen_internal, MldsaSpec.keygen_internal_with_kl in Hkg.
  set (expanded := KeccakSpec.shake256 (xi ++ [Z.of_nat MldsaField.mldsa_k; Z.of_nat MldsaField.mldsa_l]) 128%nat) in *.
  destruct (MldsaSpec.shake256_props
              (xi ++ [Z.of_nat MldsaField.mldsa_k; Z.of_nat MldsaField.mldsa_l]) 128%nat) as [Hexp_len _].
  fold expanded in Hexp_len.
  set (rho := firstn 32 expanded) in *.
  set (rho_p := firstn 64 (skipn 32 expanded)) in *.
  set (k_key := firstn 32 (skipn 96 expanded)) in *.
  assert (Hrho_len : length rho = 32%nat) by (unfold rho; rewrite length_firstn; lia).
  assert (Hk_len : length k_key = 32%nat) by (unfold k_key; rewrite length_firstn, length_skipn; lia).
  clearbody expanded rho rho_p k_key.
  destruct (MldsaSpec.expand_a rho) as [a_hat |] eqn:Hexp_a in Hkg; [| discriminate].
  destruct (MldsaSpec.expand_s rho_p) as [[s1 s2] |] eqn:Hexp_s in Hkg; [| discriminate].
  set (s1_hat := map MldsaNtt.ntt s1) in *.
  set (t := map (fun i => MldsaNtt.poly_add (MldsaNtt.invntt (MldsaSpec.vec_ntt_dot (nth i a_hat []) s1_hat))
                                           (nth i s2 MldsaSpec.poly_zero)) (seq 0 MldsaField.mldsa_k)) in *.
  set (t1 := map (map (fun c0 => fst (MldsaField.power2round_spec c0))) t) in *.
  set (t0 := map (map (fun c0 => snd (MldsaField.power2round_spec c0))) t) in *.
  cbv zeta in Hkg.
  injection Hkg as Hpk_eq Hsk_eq.
  destruct (MldsaSpec.expand_s_props rho_p s1 s2 Hexp_s) as [Hs1_len [_ [Hs2_len _]]].
  assert (Ht_len : length t = MldsaField.mldsa_k) by (unfold t; rewrite length_map, length_seq; reflexivity).
  assert (Ht1_len : length t1 = MldsaField.mldsa_k) by (unfold t1; rewrite length_map; exact Ht_len).
  assert (Ht0_len : length t0 = MldsaField.mldsa_k) by (unfold t0; rewrite length_map; exact Ht_len).
  assert (Hpt1 : Forall (fun b => length b = 320%nat) (map MldsaCodec.pack_t1 t1)).
  { rewrite Forall_map, Forall_forall. intros p _.
    unfold MldsaCodec.pack_t1. rewrite MldsaCodec.length_blocks_encode. reflexivity. }
  assert (Hpt0 : Forall (fun b => length b = 416%nat) (map MldsaCodec.pack_t0 t0)).
  { rewrite Forall_map, Forall_forall. intros p _.
    unfold MldsaCodec.pack_t0. rewrite MldsaCodec.length_blocks_encode. reflexivity. }
  assert (Hps1 : Forall (fun b => length b = 96%nat) (map MldsaCodec.pack_eta2 s1)).
  { rewrite Forall_map, Forall_forall. intros p _.
    unfold MldsaCodec.pack_eta2. rewrite MldsaCodec.length_blocks_encode. reflexivity. }
  assert (Hps2 : Forall (fun b => length b = 96%nat) (map MldsaCodec.pack_eta2 s2)).
  { rewrite Forall_map, Forall_forall. intros p _.
    unfold MldsaCodec.pack_eta2. rewrite MldsaCodec.length_blocks_encode. reflexivity. }
  split.
  - rewrite <- Hpk_eq. unfold MldsaSpec.pk_encode.
    rewrite length_app, Hrho_len, (MldsaSpec.length_concat_const 320%nat _ Hpt1).
    rewrite length_map, Ht1_len. unfold MldsaField.mldsa_k. reflexivity.
  - rewrite <- Hsk_eq. unfold MldsaSpec.sk_encode.
    rewrite !length_app, Hrho_len, Hk_len, KeccakSpec.shake256_len.
    rewrite (MldsaSpec.length_concat_const 96%nat _ Hps1),
            (MldsaSpec.length_concat_const 96%nat _ Hps2),
            (MldsaSpec.length_concat_const 416%nat _ Hpt0).
    rewrite !length_map, Hs1_len, Hs2_len, Ht0_len.
    unfold MldsaField.mldsa_k, MldsaField.mldsa_l. reflexivity.
Qed.

Lemma mldsa87_verify_pure_lens : forall pk msg ctx sig,
  MldsaSpec.verify_pure pk msg ctx sig = true ->
  length pk = 2592%nat /\ length sig = 4627%nat.
Proof.
  intros pk msg ctx sig H.
  unfold MldsaSpec.verify_pure in H.
  destruct (Nat.eqb (length pk) MldsaField.mldsa_pk_bytes) eqn:Hpk; [| discriminate].
  apply Nat.eqb_eq in Hpk.
  destruct (MldsaSpec.compute_mu_pure (KeccakSpec.shake256 pk 64%nat) msg ctx) as [mu |];
    [| discriminate].
  unfold MldsaSpec.verify_internal_mu, MldsaSpec.sig_decode in H.
  destruct (Nat.eqb (length pk) MldsaField.mldsa_pk_bytes && Nat.eqb (length mu) 64%nat);
    [| discriminate].
  destruct (Nat.eqb (length sig) MldsaField.mldsa_sig_bytes) eqn:Hsig; [| discriminate].
  apply Nat.eqb_eq in Hsig.
  split; assumption.
Qed.

Lemma aead_ctx_from_tk_valid : forall ts tk,
  Tls13HkdfSpec.tls13_derive_traffic_keys ts = Some tk ->
  aead_ctx_valid (mkAeadCtx (Tls13HkdfSpec.tk_key tk) (Tls13HkdfSpec.tk_iv tk) 0).
Proof.
  intros ts tk Htk.
  destruct (Tls13HkdfSpec.tls13_traffic_keys_len_32_12 ts tk Htk) as [Lk Liv].
  unfold aead_ctx_valid, Aes256GcmSpec.tls13_max_seq; simpl.
  repeat split; try assumption; lia.
Qed.

(* ========================================================================= *)
(* 2. Pointwise CV Input Helpers & Universal End-to-End Protocol Theorems    *)
(* ========================================================================= *)

Definition honest_sa_srv_cv_in
  (client_random server_random ec_sk_c ec_sk_s d z m srv_pk : list Z) : list Z :=
  match HybridKemSpec.hybrid_client_keygen ec_sk_c d z with
  | Some (cshare, _) =>
      let ch := encode_client_hello client_random cshare in
      match HybridKemSpec.hybrid_server_encaps ec_sk_s m cshare with
      | Some (sshare, _) =>
          let sh := encode_server_hello server_random sshare in
          let tr_cert := ((ch ++ sh) ++ encode_encrypted_extensions) ++ encode_certificate srv_pk in
          build_cv_input true (Sha384Spec.sha384_hash tr_cert)
      | None => []
      end
  | None => []
  end.

Definition honest_mtls_srv_cv_in
  (client_random server_random ec_sk_c ec_sk_s d z m srv_pk : list Z) : list Z :=
  match HybridKemSpec.hybrid_client_keygen ec_sk_c d z with
  | Some (cshare, _) =>
      let ch := encode_client_hello client_random cshare in
      match HybridKemSpec.hybrid_server_encaps ec_sk_s m cshare with
      | Some (sshare, _) =>
          let sh := encode_server_hello server_random sshare in
          let tr_cert :=
            (((ch ++ sh) ++ encode_encrypted_extensions) ++ encode_certificate_request) ++
            encode_certificate srv_pk in
          build_cv_input true (Sha384Spec.sha384_hash tr_cert)
      | None => []
      end
  | None => []
  end.

Definition honest_mtls_cli_cv_in
  (client_random server_random ec_sk_c ec_sk_s d z m srv_pk srv_sig cli_pk : list Z) : list Z :=
  match HybridKemSpec.hybrid_client_keygen ec_sk_c d z with
  | Some (cshare, _) =>
      let ch := encode_client_hello client_random cshare in
      match HybridKemSpec.hybrid_server_encaps ec_sk_s m cshare with
      | Some (sshare, ss) =>
          let sh := encode_server_hello server_random sshare in
          let tr_sh := ch ++ sh in
          match Tls13HkdfSpec.tls13_derive_handshake_keys [] ss (Sha384Spec.sha384_hash tr_sh) with
          | Some hk =>
              let tr_cv :=
                ((((tr_sh ++ encode_encrypted_extensions) ++ encode_certificate_request) ++
                  encode_certificate srv_pk) ++ encode_certificate_verify srv_sig) in
              match compute_finished (Tls13HkdfSpec.hk_server_hs_traffic_secret hk)
                                     (Sha384Spec.sha384_hash tr_cv) with
              | Some s_vd =>
                  let tr_ccert := (tr_cv ++ encode_finished s_vd) ++ encode_certificate cli_pk in
                  build_cv_input false (Sha384Spec.sha384_hash tr_ccert)
              | None => []
              end
          | None => []
          end
      | None => []
      end
  | None => []
  end.

Theorem honest_handshake_transcript_and_key_agreement :
  forall client_random server_random ec_sk_c ec_sk_s d z m xi_s srv_pk srv_sk srv_rnd,
    length client_random = 32%nat ->
    check_server_random server_random = TLS13_OK ->
    P384EcdhSpec.is_valid_scalar_bytes ec_sk_c = true ->
    P384EcdhSpec.is_valid_scalar_bytes ec_sk_s = true ->
    length d = 32%nat ->
    length z = 32%nat ->
    length m = 32%nat ->
    length srv_rnd = 32%nat ->
    (let '(ek, dk) := MlkemSpec.mlkem1024_keygen_internal d z in
     let dk_pke := firstn 1536 dk in
     let '(_, ct) := MlkemSpec.mlkem1024_encaps_internal ek m in
     MlkemSpec.kpke_decrypt dk_pke ct = m) ->
    MldsaSpec.keygen_internal xi_s = Some (srv_pk, srv_sk) ->
    (exists srv_sig,
       MldsaSpec.sign_pure srv_sk
         (honest_sa_srv_cv_in client_random server_random ec_sk_c ec_sk_s d z m srv_pk)
         [] srv_rnd = Some srv_sig) ->
    exists ch sh ee_rec cert_rec cv_rec sf_rec cf_rec c_fin s_fin,
      exists c_init c0 s0 c1 s1 c2 c3 c4 c5 c6,
        conn_init TLS13_ROLE_CLIENT 0 = (TLS13_OK, c_init) /\
        conn_pin_peer_pk c_init srv_pk = (TLS13_OK, c0) /\
        conn_init TLS13_ROLE_SERVER 0 = (TLS13_OK, s0) /\
        client_start c0 client_random ec_sk_c d z = (TLS13_OK, c1, ch) /\
        server_recv_ch s0 ch server_random ec_sk_s m srv_pk srv_sk srv_rnd =
          (TLS13_OK, s1, sh, [ee_rec; cert_rec; cv_rec; sf_rec]) /\
        client_recv_sh c1 sh = (TLS13_OK, c2) /\
        client_recv_hs_record c2 (fst ee_rec) (snd ee_rec) = (TLS13_OK, c3) /\
        client_recv_hs_record c3 (fst cert_rec) (snd cert_rec) = (TLS13_OK, c4) /\
        client_recv_hs_record c4 (fst cv_rec) (snd cv_rec) = (TLS13_OK, c5) /\
        client_recv_hs_record c5 (fst sf_rec) (snd sf_rec) = (TLS13_OK, c6) /\
        client_finish c6 None = (TLS13_OK, c_fin, [cf_rec]) /\
        server_recv_client_record s1 (fst cf_rec) (snd cf_rec) = (TLS13_OK, s_fin) /\
        conn_valid c_fin /\
        conn_valid s_fin /\
        c_state c_fin = TLS13_ST_CONNECTED /\
        c_state s_fin = TLS13_ST_CONNECTED /\
        c_transcript c_fin = c_transcript s_fin /\
        c_client_app_traffic_secret c_fin = c_client_app_traffic_secret s_fin /\
        c_server_app_traffic_secret c_fin = c_server_app_traffic_secret s_fin /\
        c_app_tx_aead c_fin = c_app_rx_aead s_fin /\
        c_app_rx_aead c_fin = c_app_tx_aead s_fin /\
        c_master_secret c_fin = repeat 0 48%nat /\
        c_master_secret s_fin = repeat 0 48%nat /\
        c_sf_transcript_hash c_fin = repeat 0 48%nat /\
        c_sf_transcript_hash s_fin = repeat 0 48%nat /\
        hs_keys_scrubbed c_fin /\
        hs_keys_scrubbed s_fin /\
        ephem_scrubbed c_fin /\
        ephem_scrubbed s_fin.
Proof.
  intros cr sr ec_c ec_s d z m xi_s srv_pk srv_sk srv_rnd
         Hcr Hsr Hec_c Hec_s Hd Hz Hm Hrnd Hmlkem Hkg [srv_sig Hsrv_sig0].
  assert (Hec_c_len : length ec_c = 48%nat).
  { unfold P384EcdhSpec.is_valid_scalar_bytes in Hec_c.
    apply andb_true_iff in Hec_c. destruct Hec_c as [E _].
    apply Nat.eqb_eq in E. exact E. }
  assert (Hsr_len : length sr = 32%nat).
  { unfold check_server_random in Hsr.
    destruct (Nat.eqb (length sr) 32%nat) eqn:E;
      [apply Nat.eqb_eq in E; exact E | discriminate]. }
  destruct (HybridKemSpec.hybrid_client_server_agree ec_c ec_s d z m Hec_c Hec_s Hd Hz Hm Hmlkem)
    as [cshare [dk [sshare [ss [Hhyb_kg [Hhyb_enc [Hhyb_dec [Hcs_l [Hss_l _]]]]]]]]].
  destruct (mldsa87_keygen_internal_lens xi_s srv_pk srv_sk Hkg) as [Hpk_l _].

  (* Step 0: init & pin *)
  set (c_init := conn_init_raw TLS13_ROLE_CLIENT 0).
  set (s0 := conn_init_raw TLS13_ROLE_SERVER 0).
  assert (Hcinit : conn_init TLS13_ROLE_CLIENT 0 = (TLS13_OK, c_init)) by reflexivity.
  assert (Hsinit : conn_init TLS13_ROLE_SERVER 0 = (TLS13_OK, s0)) by reflexivity.
  assert (Hpin_step : exists c0,
            conn_pin_peer_pk c_init srv_pk = (TLS13_OK, c0) /\
            c_role c0 = TLS13_ROLE_CLIENT /\ c_state c0 = TLS13_ST_INIT /\
            c_transcript c0 = [] /\ c_require_client_auth c0 = 0 /\
            c_cert_requested c0 = 0 /\ c_peer_pk_pinned c0 = 1 /\
            c_expected_peer_pk c0 = srv_pk /\
            c_key_updates_tx c0 = 0 /\ c_key_updates_rx c0 = 0).
  { unfold conn_pin_peer_pk, c_init, conn_init_raw; simpl_conn.
    rewrite Hpk_l. cbn [Nat.eqb Z.eqb andb orb negb].
    eexists. repeat split; reflexivity. }
  destruct Hpin_step as [c0 [Hc0_pin_step [Hc0_r [Hc0_s [Hc0_t [Hc0_rca [Hc0_cr [Hc0_pin [Hc0_epk [Hc0_kt Hc0_kr]]]]]]]]]].
  assert (Hs0_f : c_role s0 = TLS13_ROLE_SERVER /\ c_state s0 = TLS13_ST_S_WAIT_CH /\
                  c_ephem_active s0 = 0 /\ c_transcript s0 = [] /\ c_require_client_auth s0 = 0)
    by (unfold s0, conn_init_raw; repeat split; reflexivity).
  destruct Hs0_f as [Hs0_r [Hs0_s [Hs0_eph [Hs0_t Hs0_rca]]]].

  (* Step 1: client_start *)
  set (ch := encode_client_hello cr cshare).
  assert (Hstep1 : exists c1,
            client_start c0 cr ec_c d z = (TLS13_OK, c1, ch) /\
            c_role c1 = TLS13_ROLE_CLIENT /\
            c_state c1 = TLS13_ST_C_WAIT_SH /\
            c_transcript c1 = ch /\
            c_ephem_ec_sk c1 = ec_c /\
            c_ephem_mlkem_dk c1 = dk /\
            c_peer_pk_pinned c1 = 1 /\
            c_expected_peer_pk c1 = srv_pk /\
            c_cert_requested c1 = 0 /\
            c_require_client_auth c1 = 0 /\
            c_key_updates_tx c1 = 0 /\
            c_key_updates_rx c1 = 0).
  { unfold client_start.
    rewrite Hc0_r, Hc0_s, Hc0_t, Hc0_rca, Hc0_cr, Hc0_pin, Hc0_epk, Hc0_kt, Hc0_kr.
    rewrite Hcr, Hec_c_len. cbn [Z.eqb Nat.eqb andb negb app].
    rewrite Hhyb_kg. fold ch.
    eexists. repeat split; reflexivity. }
  destruct Hstep1 as [c1 [Hcs1 [Hc1_role [Hc1_st [Hc1_tr [Hc1_ec [Hc1_dk [Hc1_pin [Hc1_epk [Hc1_cr [Hc1_rca [Hc1_kt Hc1_kr]]]]]]]]]]]].

  (* Derive shared handshake keys on ch ++ sh *)
  set (sh := encode_server_hello sr sshare).
  set (tr_sh := ch ++ sh).
  set (ch_sh_hash := Sha384Spec.sha384_hash tr_sh).
  destruct (Tls13HkdfSpec.tls13_derive_handshake_keys_total [] ss ch_sh_hash
              (Sha384Spec.sha384_output_len_48 tr_sh))
    as [hk [Hhk [_ [_ [_ [_ [_ [Hck_l [Hciv_l [Hsk_l Hsiv_l]]]]]]]]]].

  set (tx0 := mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.hk_server_hs_keys hk))
                        (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.hk_server_hs_keys hk)) 0).
  set (rx0 := mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.hk_client_hs_keys hk))
                        (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.hk_client_hs_keys hk)) 0).
  assert (Htx0_v : aead_ctx_valid tx0)
    by (unfold aead_ctx_valid, tx0, Aes256GcmSpec.tls13_max_seq; simpl; repeat split; try assumption; lia).
  assert (Hrx0_v : aead_ctx_valid rx0)
    by (unfold aead_ctx_valid, rx0, Aes256GcmSpec.tls13_max_seq; simpl; repeat split; try assumption; lia).

  (* Protect Server Flight 2: EE, Cert, CV, SF *)
  set (ee_msg := encode_encrypted_extensions).
  destruct (aead_protect_total tx0 ee_msg TLS13_CT_HANDSHAKE Htx0_v
              ltac:(unfold tx0, Aes256GcmSpec.tls13_max_seq; simpl; lia)
              ltac:(unfold TLS13_CT_HANDSHAKE; lia)
              ltac:(unfold ee_msg, encode_encrypted_extensions; simpl; lia))
    as [ee_aad [ee_enc [tx1 [Hp_ee [Htx1_v [Htx1_s Hee_el]]]]]].

  set (cert_msg := encode_certificate srv_pk).
  destruct (aead_protect_total tx1 cert_msg TLS13_CT_HANDSHAKE Htx1_v
              ltac:(rewrite Htx1_s; unfold tx0, Aes256GcmSpec.tls13_max_seq; simpl; lia)
              ltac:(unfold TLS13_CT_HANDSHAKE; lia)
              ltac:(unfold cert_msg; rewrite length_encode_certificate by exact Hpk_l; lia))
    as [cert_aad [cert_enc [tx2 [Hp_cert [Htx2_v [Htx2_s Hcert_el]]]]]].

  set (tr_cert := (tr_sh ++ ee_msg) ++ cert_msg).
  set (cv_in := build_cv_input true (Sha384Spec.sha384_hash tr_cert)).
  assert (Hcv_in_eq : honest_sa_srv_cv_in cr sr ec_c ec_s d z m srv_pk = cv_in).
  { unfold honest_sa_srv_cv_in. rewrite Hhyb_kg. fold ch. rewrite Hhyb_enc. fold sh tr_sh ee_msg cert_msg tr_cert cv_in. reflexivity. }
  rewrite Hcv_in_eq in Hsrv_sig0.
  pose proof (MldsaSpec.mldsa87_keygen_sign_pure_verify_pure_sound
                xi_s srv_pk srv_sk cv_in [] srv_rnd srv_sig Hrnd Hkg Hsrv_sig0) as Hsrv_ver.
  destruct (mldsa87_verify_pure_lens _ _ _ _ Hsrv_ver) as [_ Hsig_l].

  set (cv_msg := encode_certificate_verify srv_sig).
  destruct (aead_protect_total tx2 cv_msg TLS13_CT_HANDSHAKE Htx2_v
              ltac:(rewrite Htx2_s, Htx1_s; unfold tx0, Aes256GcmSpec.tls13_max_seq; simpl; lia)
              ltac:(unfold TLS13_CT_HANDSHAKE; lia)
              ltac:(unfold cv_msg; rewrite length_encode_certificate_verify by exact Hsig_l; lia))
    as [cv_aad [cv_enc [tx3 [Hp_cv [Htx3_v [Htx3_s Hcv_el]]]]]].

  set (tr_cv := tr_cert ++ cv_msg).
  destruct (compute_finished_total (Tls13HkdfSpec.hk_server_hs_traffic_secret hk)
              (Sha384Spec.sha384_hash tr_cv) (Sha384Spec.sha384_output_len_48 tr_cv))
    as [s_vd [Hs_vd Hs_vd_l]].

  set (sf_msg := encode_finished s_vd).
  destruct (aead_protect_total tx3 sf_msg TLS13_CT_HANDSHAKE Htx3_v
              ltac:(rewrite Htx3_s, Htx2_s, Htx1_s; unfold tx0, Aes256GcmSpec.tls13_max_seq; simpl; lia)
              ltac:(unfold TLS13_CT_HANDSHAKE; lia)
              ltac:(unfold sf_msg; rewrite length_encode_finished by exact Hs_vd_l; lia))
    as [sf_aad [sf_enc [tx4 [Hp_sf [Htx4_v [Htx4_s Hsf_el]]]]]].

  set (tr_sf := tr_cv ++ sf_msg).
  set (sf_hash := Sha384Spec.sha384_hash tr_sf).
  destruct (Tls13HkdfSpec.tls13_derive_app_keys_total (Tls13HkdfSpec.hk_handshake_secret hk)
              sf_hash (Sha384Spec.sha384_output_len_48 tr_sf))
    as [ak [Hak _]].

  (* Step 2: server_recv_ch *)
  assert (Hstep2 : exists s1,
            server_recv_ch s0 ch sr ec_s m srv_pk srv_sk srv_rnd =
              (TLS13_OK, s1, sh,
               [(ee_aad, ee_enc); (cert_aad, cert_enc); (cv_aad, cv_enc); (sf_aad, sf_enc)]) /\
            c_role s1 = TLS13_ROLE_SERVER /\
            c_state s1 = TLS13_ST_S_WAIT_CLIENT_FIN /\
            c_require_client_auth s1 = 0 /\
            c_hs_keys_active s1 = 1 /\
            c_app_keys_active s1 = 1 /\
            c_ephem_active s1 = 0 /\
            c_hs_rx_aead s1 = rx0 /\
            c_client_hs_traffic_secret s1 = Tls13HkdfSpec.hk_client_hs_traffic_secret hk /\
            c_transcript s1 = tr_sf /\
            c_client_app_traffic_secret s1 = Tls13HkdfSpec.ak_client_app_traffic_secret_0 ak /\
            c_server_app_traffic_secret s1 = Tls13HkdfSpec.ak_server_app_traffic_secret_0 ak /\
            c_app_tx_aead s1 = mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_server_app_keys ak))
                                         (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_server_app_keys ak)) 0 /\
            c_app_rx_aead s1 = mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_client_app_keys ak))
                                         (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_client_app_keys ak)) 0).
  { unfold server_recv_ch.
    rewrite Hs0_r, Hs0_s, Hs0_eph, Hs0_t, Hs0_rca, Hpk_l, Hsr.
    cbn [Z.eqb Nat.eqb andb negb app].
    unfold ch. rewrite (client_hello_roundtrip cr cshare Hcr Hcs_l).
    cbn [Z.eqb negb].
    rewrite Hhyb_enc. fold ch sh tr_sh ch_sh_hash.
    rewrite Hhk. fold tx0 rx0 ee_msg.
    rewrite Hp_ee. cbv zeta iota. fold cert_msg tr_cert cv_in.
    rewrite Hp_cert. rewrite Hsrv_sig0. fold cv_msg tr_cv.
    rewrite Hp_cv. rewrite Hs_vd. fold sf_msg tr_sf sf_hash.
    rewrite Hp_sf, Hak.
    eexists. repeat split; reflexivity. }
  destruct Hstep2 as [s1 [Hs2 [Hs1_role [Hs1_st [Hs1_rca [Hs1_hsa [Hs1_apa [Hs1_eph [Hs1_rx [Hs1_chs
    [Hs1_tr [Hs1_cap [Hs1_sap [Hs1_atx Hs1_arx]]]]]]]]]]]]]].

  (* Step 3: client_recv_sh *)
  assert (Hstep3 : exists c2,
            client_recv_sh c1 sh = (TLS13_OK, c2) /\
            c_role c2 = TLS13_ROLE_CLIENT /\
            c_state c2 = TLS13_ST_C_WAIT_EE /\
            c_hs_keys_active c2 = 1 /\
            c_ephem_active c2 = 0 /\
            c_hs_tx_aead c2 = rx0 /\
            c_hs_rx_aead c2 = tx0 /\
            c_handshake_secret c2 = Tls13HkdfSpec.hk_handshake_secret hk /\
            c_client_hs_traffic_secret c2 = Tls13HkdfSpec.hk_client_hs_traffic_secret hk /\
            c_server_hs_traffic_secret c2 = Tls13HkdfSpec.hk_server_hs_traffic_secret hk /\
            c_transcript c2 = tr_sh /\
            c_peer_pk_pinned c2 = 1 /\
            c_expected_peer_pk c2 = srv_pk /\
            c_cert_requested c2 = 0).
  { unfold client_recv_sh.
    rewrite Hc1_role, Hc1_st, Hc1_ec, Hc1_dk, Hc1_tr, Hc1_pin, Hc1_epk, Hc1_cr.
    cbn [Z.eqb andb negb].
    unfold sh. rewrite (server_hello_roundtrip sr sshare Hsr_len Hss_l Hsr).
    cbn [Z.eqb negb].
    rewrite Hhyb_dec. fold sh tr_sh ch_sh_hash.
    rewrite Hhk. fold tx0 rx0.
    eexists. repeat split; reflexivity. }
  destruct Hstep3 as [c2 [Hc2_step [Hc2_role [Hc2_st [Hc2_hsa [Hc2_eph [Hc2_tx [Hc2_rx
    [Hc2_hs [Hc2_chs [Hc2_shs [Hc2_tr [Hc2_pin [Hc2_epk Hc2_cr]]]]]]]]]]]]]].

  (* Step 4: client_recv_hs_record (EE) *)
  assert (Hstep4 : exists c3,
            client_recv_hs_record c2 ee_aad ee_enc = (TLS13_OK, c3) /\
            c_role c3 = TLS13_ROLE_CLIENT /\
            c_state c3 = TLS13_ST_C_WAIT_CR_OR_CERT /\
            c_hs_keys_active c3 = 1 /\
            c_ephem_active c3 = 0 /\
            c_hs_tx_aead c3 = rx0 /\
            c_hs_rx_aead c3 = tx1 /\
            c_handshake_secret c3 = Tls13HkdfSpec.hk_handshake_secret hk /\
            c_client_hs_traffic_secret c3 = Tls13HkdfSpec.hk_client_hs_traffic_secret hk /\
            c_server_hs_traffic_secret c3 = Tls13HkdfSpec.hk_server_hs_traffic_secret hk /\
            c_transcript c3 = tr_sh ++ ee_msg /\
            c_peer_pk_pinned c3 = 1 /\
            c_expected_peer_pk c3 = srv_pk /\
            c_cert_requested c3 = 0).
  { unfold client_recv_hs_record.
    rewrite Hc2_role, Hc2_st, Hc2_hsa, Hc2_rx, Hee_el.
    unfold ee_msg, encode_encrypted_extensions; simpl (length _).
    cbn [Nat.ltb Z.eqb andb negb is_client_hs_recv_state].
    fold ee_msg.
    rewrite (aead_unprotect_protect_roundtrip _ _ _ _ _ _ Hp_ee).
    unfold ee_msg, encode_encrypted_extensions, decode_encrypted_extensions; simpl.
    rewrite Hc2_role, Hc2_hsa, Hc2_eph, Hc2_tx, Hc2_hs, Hc2_chs, Hc2_shs, Hc2_tr, Hc2_pin, Hc2_epk, Hc2_cr.
    fold ee_msg. eexists. repeat split; reflexivity. }
  destruct Hstep4 as [c3 [Hc3_step [Hc3_role [Hc3_st [Hc3_hsa [Hc3_eph [Hc3_tx [Hc3_rx
    [Hc3_hs [Hc3_chs [Hc3_shs [Hc3_tr [Hc3_pin [Hc3_epk Hc3_cr]]]]]]]]]]]]]].

  (* Step 5: client_recv_hs_record (Cert) *)
  assert (Hstep5 : exists c4,
            client_recv_hs_record c3 cert_aad cert_enc = (TLS13_OK, c4) /\
            c_role c4 = TLS13_ROLE_CLIENT /\
            c_state c4 = TLS13_ST_C_WAIT_CV /\
            c_hs_keys_active c4 = 1 /\
            c_ephem_active c4 = 0 /\
            c_peer_cert_received c4 = 1 /\
            c_hs_tx_aead c4 = rx0 /\
            c_hs_rx_aead c4 = tx2 /\
            c_handshake_secret c4 = Tls13HkdfSpec.hk_handshake_secret hk /\
            c_client_hs_traffic_secret c4 = Tls13HkdfSpec.hk_client_hs_traffic_secret hk /\
            c_server_hs_traffic_secret c4 = Tls13HkdfSpec.hk_server_hs_traffic_secret hk /\
            c_transcript c4 = tr_cert /\
            c_peer_pk c4 = srv_pk /\
            c_cert_requested c4 = 0).
  { unfold client_recv_hs_record.
    rewrite Hc3_role, Hc3_st, Hc3_hsa, Hc3_rx, Hcert_el.
    assert (Hcl : length cert_msg = 2605%nat) by (unfold cert_msg; apply length_encode_certificate; exact Hpk_l).
    rewrite Hcl. cbn [Nat.ltb Z.eqb andb negb is_client_hs_recv_state].
    rewrite (aead_unprotect_protect_roundtrip _ _ _ _ _ _ Hp_cert).
    rewrite Hcl. cbn [Nat.leb Z.eqb andb negb].
    assert (Hc0 : nth 0 cert_msg 0 = TLS13_HS_CERTIFICATE) by reflexivity.
    rewrite Hc0. cbn [Z.eqb andb orb negb].
    unfold cert_msg. rewrite (certificate_roundtrip srv_pk Hpk_l).
    cbn [Z.eqb negb]. unfold conn_with_hs_rx; simpl_conn.
    rewrite Hc3_role, Hc3_hsa, Hc3_eph, Hc3_tx, Hc3_hs, Hc3_chs, Hc3_shs, Hc3_tr, Hc3_pin, Hc3_epk, Hc3_cr.
    rewrite list_z_eqb_refl. cbn [Z.eqb negb orb]. fold cert_msg tr_cert.
    eexists. repeat split; reflexivity. }
  destruct Hstep5 as [c4 [Hc4_step [Hc4_role [Hc4_st [Hc4_hsa [Hc4_eph [Hc4_pcr [Hc4_tx [Hc4_rx
    [Hc4_hs [Hc4_chs [Hc4_shs [Hc4_tr [Hc4_pk Hc4_cr]]]]]]]]]]]]]].

  (* Step 6: client_recv_hs_record (CV) *)
  assert (Hstep6 : exists c5,
            client_recv_hs_record c4 cv_aad cv_enc = (TLS13_OK, c5) /\
            c_role c5 = TLS13_ROLE_CLIENT /\
            c_state c5 = TLS13_ST_C_WAIT_FIN /\
            c_hs_keys_active c5 = 1 /\
            c_ephem_active c5 = 0 /\
            c_peer_cert_received c5 = 1 /\
            c_peer_cv_verified c5 = 1 /\
            c_hs_tx_aead c5 = rx0 /\
            c_hs_rx_aead c5 = tx3 /\
            c_handshake_secret c5 = Tls13HkdfSpec.hk_handshake_secret hk /\
            c_client_hs_traffic_secret c5 = Tls13HkdfSpec.hk_client_hs_traffic_secret hk /\
            c_server_hs_traffic_secret c5 = Tls13HkdfSpec.hk_server_hs_traffic_secret hk /\
            c_transcript c5 = tr_cv /\
            c_cert_requested c5 = 0).
  { unfold client_recv_hs_record.
    rewrite Hc4_role, Hc4_st, Hc4_hsa, Hc4_rx, Hcv_el.
    assert (Hvl : length cv_msg = 4635%nat) by (unfold cv_msg; apply length_encode_certificate_verify; exact Hsig_l).
    rewrite Hvl. cbn [Nat.ltb Z.eqb andb negb is_client_hs_recv_state].
    rewrite (aead_unprotect_protect_roundtrip _ _ _ _ _ _ Hp_cv).
    rewrite Hvl. cbn [Nat.leb Z.eqb andb negb].
    assert (Hv0 : nth 0 cv_msg 0 = TLS13_HS_CERTIFICATE_VERIFY) by reflexivity.
    rewrite Hv0. cbn [Z.eqb andb orb negb].
    unfold cv_msg. rewrite (certificate_verify_roundtrip srv_sig Hsig_l).
    cbn [Z.eqb negb]. unfold conn_with_hs_rx; simpl_conn.
    rewrite Hc4_pk, Hc4_tr. fold cv_in.
    rewrite Hsrv_ver. cbn [negb].
    rewrite Hc4_role, Hc4_hsa, Hc4_eph, Hc4_pcr, Hc4_tx, Hc4_hs, Hc4_chs, Hc4_shs, Hc4_cr.
    fold cv_msg tr_cv.
    eexists. repeat split; reflexivity. }
  destruct Hstep6 as [c5 [Hc5_step [Hc5_role [Hc5_st [Hc5_hsa [Hc5_eph [Hc5_pcr [Hc5_pcv [Hc5_tx [Hc5_rx
    [Hc5_hs [Hc5_chs [Hc5_shs [Hc5_tr Hc5_cr]]]]]]]]]]]]]].

  (* Step 7: client_recv_hs_record (SF) *)
  assert (Hstep7 : exists c6,
            client_recv_hs_record c5 sf_aad sf_enc = (TLS13_OK, c6) /\
            c_role c6 = TLS13_ROLE_CLIENT /\
            c_state c6 = TLS13_ST_C_READY_FINISH /\
            c_hs_keys_active c6 = 1 /\
            c_app_keys_active c6 = 1 /\
            c_ephem_active c6 = 0 /\
            c_peer_cert_received c6 = 1 /\
            c_peer_cv_verified c6 = 1 /\
            c_peer_fin_verified c6 = 1 /\
            c_hs_tx_aead c6 = rx0 /\
            c_client_hs_traffic_secret c6 = Tls13HkdfSpec.hk_client_hs_traffic_secret hk /\
            c_transcript c6 = tr_sf /\
            c_client_app_traffic_secret c6 = Tls13HkdfSpec.ak_client_app_traffic_secret_0 ak /\
            c_server_app_traffic_secret c6 = Tls13HkdfSpec.ak_server_app_traffic_secret_0 ak /\
            c_app_tx_aead c6 = mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_client_app_keys ak))
                                         (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_client_app_keys ak)) 0 /\
            c_app_rx_aead c6 = mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_server_app_keys ak))
                                         (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_server_app_keys ak)) 0 /\
            c_cert_requested c6 = 0).
  { unfold client_recv_hs_record.
    rewrite Hc5_role, Hc5_st, Hc5_hsa, Hc5_rx, Hsf_el.
    assert (Hfl : length sf_msg = 52%nat) by (unfold sf_msg; apply length_encode_finished; exact Hs_vd_l).
    rewrite Hfl. cbn [Nat.ltb Z.eqb andb negb is_client_hs_recv_state].
    rewrite (aead_unprotect_protect_roundtrip _ _ _ _ _ _ Hp_sf).
    rewrite Hfl. cbn [Nat.leb Z.eqb andb negb].
    assert (Hf0 : nth 0 sf_msg 0 = TLS13_HS_FINISHED) by reflexivity.
    rewrite Hf0. cbn [Z.eqb andb orb negb].
    unfold sf_msg. rewrite (finished_roundtrip s_vd Hs_vd_l).
    cbn [Z.eqb negb]. unfold conn_with_hs_rx; simpl_conn.
    rewrite Hc5_shs, Hc5_tr, Hs_vd, list_z_eqb_refl. cbn [negb].
    fold sf_msg tr_sf sf_hash.
    rewrite Hc5_hs, Hak.
    rewrite Hc5_role, Hc5_hsa, Hc5_eph, Hc5_pcr, Hc5_pcv, Hc5_tx, Hc5_chs, Hc5_cr.
    eexists. repeat split; reflexivity. }
  destruct Hstep7 as [c6 [Hc6_step [Hc6_role [Hc6_st [Hc6_hsa [Hc6_apa [Hc6_eph [Hc6_pcr [Hc6_pcv [Hc6_pfin
    [Hc6_tx [Hc6_chs [Hc6_tr [Hc6_cap [Hc6_sap [Hc6_atx [Hc6_arx Hc6_cr]]]]]]]]]]]]]]]]].

  (* Step 8: client_finish *)
  destruct (compute_finished_total (Tls13HkdfSpec.hk_client_hs_traffic_secret hk)
              (Sha384Spec.sha384_hash tr_sf) (Sha384Spec.sha384_output_len_48 tr_sf))
    as [c_vd [Hc_vd Hc_vd_l]].
  set (cf_msg := encode_finished c_vd).
  destruct (aead_protect_total rx0 cf_msg TLS13_CT_HANDSHAKE Hrx0_v
              ltac:(unfold rx0, Aes256GcmSpec.tls13_max_seq; simpl; lia)
              ltac:(unfold TLS13_CT_HANDSHAKE; lia)
              ltac:(unfold cf_msg; rewrite length_encode_finished by exact Hc_vd_l; lia))
    as [cf_aad [cf_enc [rx1 [Hp_cf [_ [_ Hcf_el]]]]]].

  assert (Hstep8 : exists c_fin,
            client_finish c6 None = (TLS13_OK, c_fin, [(cf_aad, cf_enc)]) /\
            c_state c_fin = TLS13_ST_CONNECTED /\
            c_transcript c_fin = tr_sf ++ cf_msg /\
            c_client_app_traffic_secret c_fin = Tls13HkdfSpec.ak_client_app_traffic_secret_0 ak /\
            c_server_app_traffic_secret c_fin = Tls13HkdfSpec.ak_server_app_traffic_secret_0 ak /\
            c_app_tx_aead c_fin = mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_client_app_keys ak))
                                            (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_client_app_keys ak)) 0 /\
            c_app_rx_aead c_fin = mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_server_app_keys ak))
                                            (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_server_app_keys ak)) 0).
  { unfold client_finish.
    rewrite Hc6_role, Hc6_st, Hc6_hsa, Hc6_apa, Hc6_eph, Hc6_pcr, Hc6_pcv, Hc6_pfin, Hc6_cr, Hc6_tr, Hc6_chs, Hc6_tx.
    cbn [Z.eqb andb negb].
    rewrite Hc_vd. fold cf_msg.
    rewrite Hp_cf.
    rewrite Hc6_cap, Hc6_sap, Hc6_atx, Hc6_arx.
    eexists. repeat split; reflexivity. }
  destruct Hstep8 as [c_fin [Hcf_step [Hcf_st [Hcf_tr [Hcf_cap [Hcf_sap [Hcf_atx Hcf_arx]]]]]]].

  (* Step 9: server_recv_client_record (CF) *)
  assert (Hstep9 : exists s_fin,
            server_recv_client_record s1 cf_aad cf_enc = (TLS13_OK, s_fin) /\
            c_state s_fin = TLS13_ST_CONNECTED /\
            c_transcript s_fin = tr_sf ++ cf_msg /\
            c_client_app_traffic_secret s_fin = Tls13HkdfSpec.ak_client_app_traffic_secret_0 ak /\
            c_server_app_traffic_secret s_fin = Tls13HkdfSpec.ak_server_app_traffic_secret_0 ak /\
            c_app_tx_aead s_fin = mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_server_app_keys ak))
                                            (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_server_app_keys ak)) 0 /\
            c_app_rx_aead s_fin = mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_client_app_keys ak))
                                            (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_client_app_keys ak)) 0).
  { unfold server_recv_client_record.
    rewrite Hs1_role, Hs1_st, Hs1_rca, Hs1_hsa, Hs1_apa, Hs1_eph, Hs1_rx, Hcf_el.
    assert (Hcfl : length cf_msg = 52%nat) by (unfold cf_msg; apply length_encode_finished; exact Hc_vd_l).
    rewrite Hcfl. cbn [Nat.ltb Z.eqb andb orb negb is_server_hs_recv_state].
    rewrite (aead_unprotect_protect_roundtrip _ _ _ _ _ _ Hp_cf).
    rewrite Hcfl. cbn [Nat.leb Z.eqb andb negb].
    assert (Hcf0 : nth 0 cf_msg 0 = TLS13_HS_FINISHED) by reflexivity.
    rewrite Hcf0. cbn [Z.eqb andb orb negb].
    unfold cf_msg. rewrite (finished_roundtrip c_vd Hc_vd_l).
    cbn [Z.eqb negb]. unfold conn_with_hs_rx; simpl_conn.
    rewrite Hs1_chs, Hs1_tr, Hc_vd, list_z_eqb_refl. cbn [negb].
    rewrite Hs1_cap, Hs1_sap, Hs1_atx, Hs1_arx.
    fold cf_msg.
    eexists. repeat split; reflexivity. }
  destruct Hstep9 as [s_fin [Hsf_step [Hsf_st [Hsf_tr [Hsf_cap [Hsf_sap [Hsf_atx Hsf_arx]]]]]]].

  (* Derive conn_valid and key-scrubbing guarantees on c_fin and s_fin *)
  assert (Hcinit_v : conn_valid c_init) by (exact (proj1 (init_conn_valid _ _ _ _ Hcinit))).
  assert (Hc0_v : conn_valid c0) by (eapply conn_pin_peer_pk_valid; [exact Hcinit_v | exact Hc0_pin_step]).
  assert (Hs0_v : conn_valid s0) by (exact (proj1 (init_conn_valid _ _ _ _ Hsinit))).
  assert (Hc1_v : conn_valid c1) by (eapply client_start_valid; [exact Hc0_v | exact Hcs1]).
  assert (Hs1_v : conn_valid s1) by (eapply server_recv_ch_valid; [exact Hs0_v | exact Hs2]).
  assert (Hc2_v : conn_valid c2) by (eapply client_recv_sh_valid; [exact Hc1_v | exact Hc2_step]).
  assert (Hc3_v : conn_valid c3) by (eapply client_recv_hs_record_valid; [exact Hc2_v | exact Hc3_step]).
  assert (Hc4_v : conn_valid c4) by (eapply client_recv_hs_record_valid; [exact Hc3_v | exact Hc4_step]).
  assert (Hc5_v : conn_valid c5) by (eapply client_recv_hs_record_valid; [exact Hc4_v | exact Hc5_step]).
  assert (Hc6_v : conn_valid c6) by (eapply client_recv_hs_record_valid; [exact Hc5_v | exact Hc6_step]).
  assert (Hcf_v : conn_valid c_fin) by (eapply client_finish_valid; [exact Hc6_v | exact Hcf_step]).
  assert (Hsf_v : conn_valid s_fin) by (eapply server_recv_client_record_valid; [exact Hs1_v | exact Hsf_step]).
  destruct (proj1 connected_scrubs_handshake_secrets _ _ _ _ Hcf_step) as [_ [Hcf_eph [Hcf_hs [Hcf_ms Hcf_sfh]]]].
  destruct (proj2 connected_scrubs_handshake_secrets _ _ _ _ Hs1_st Hsf_step) as [_ [Hsf_eph [Hsf_hs [Hsf_ms Hsf_sfh]]]].

  exists ch, sh, (ee_aad, ee_enc), (cert_aad, cert_enc), (cv_aad, cv_enc),
         (sf_aad, sf_enc), (cf_aad, cf_enc), c_fin, s_fin.
  exists c_init, c0, s0, c1, s1, c2, c3, c4, c5, c6.
  cbn [fst snd].
  repeat (try assumption; match goal with | |- _ /\ _ => split end); try congruence.
Qed.

Theorem honest_mtls_handshake_transcript_and_key_agreement :
  forall client_random server_random ec_sk_c ec_sk_s d z m
         xi_s srv_pk srv_sk srv_rnd xi_c cli_pk cli_sk cli_rnd,
    length client_random = 32%nat ->
    check_server_random server_random = TLS13_OK ->
    P384EcdhSpec.is_valid_scalar_bytes ec_sk_c = true ->
    P384EcdhSpec.is_valid_scalar_bytes ec_sk_s = true ->
    length d = 32%nat ->
    length z = 32%nat ->
    length m = 32%nat ->
    length srv_rnd = 32%nat ->
    length cli_rnd = 32%nat ->
    (let '(ek, dk) := MlkemSpec.mlkem1024_keygen_internal d z in
     let dk_pke := firstn 1536 dk in
     let '(_, ct) := MlkemSpec.mlkem1024_encaps_internal ek m in
     MlkemSpec.kpke_decrypt dk_pke ct = m) ->
    MldsaSpec.keygen_internal xi_s = Some (srv_pk, srv_sk) ->
    MldsaSpec.keygen_internal xi_c = Some (cli_pk, cli_sk) ->
    (exists srv_sig cli_sig,
       MldsaSpec.sign_pure srv_sk
         (honest_mtls_srv_cv_in client_random server_random ec_sk_c ec_sk_s d z m srv_pk)
         [] srv_rnd = Some srv_sig /\
       MldsaSpec.sign_pure cli_sk
         (honest_mtls_cli_cv_in client_random server_random ec_sk_c ec_sk_s d z m srv_pk srv_sig cli_pk)
         [] cli_rnd = Some cli_sig) ->
    exists ch sh ee_rec cr_rec scert_rec scv_rec sf_rec ccert_rec ccv_rec cf_rec c_fin s_fin,
      exists c_init c0 s_init s0 c1 s1 c2 c3 c4 c5 c6 c7 s2 s3,
        conn_init TLS13_ROLE_CLIENT 0 = (TLS13_OK, c_init) /\
        conn_pin_peer_pk c_init srv_pk = (TLS13_OK, c0) /\
        conn_init TLS13_ROLE_SERVER 1 = (TLS13_OK, s_init) /\
        conn_pin_peer_pk s_init cli_pk = (TLS13_OK, s0) /\
        client_start c0 client_random ec_sk_c d z = (TLS13_OK, c1, ch) /\
        server_recv_ch s0 ch server_random ec_sk_s m srv_pk srv_sk srv_rnd =
          (TLS13_OK, s1, sh, [ee_rec; cr_rec; scert_rec; scv_rec; sf_rec]) /\
        client_recv_sh c1 sh = (TLS13_OK, c2) /\
        client_recv_hs_record c2 (fst ee_rec) (snd ee_rec) = (TLS13_OK, c3) /\
        client_recv_hs_record c3 (fst cr_rec) (snd cr_rec) = (TLS13_OK, c4) /\
        client_recv_hs_record c4 (fst scert_rec) (snd scert_rec) = (TLS13_OK, c5) /\
        client_recv_hs_record c5 (fst scv_rec) (snd scv_rec) = (TLS13_OK, c6) /\
        client_recv_hs_record c6 (fst sf_rec) (snd sf_rec) = (TLS13_OK, c7) /\
        client_finish c7 (Some (cli_pk, cli_sk, cli_rnd)) =
          (TLS13_OK, c_fin, [ccert_rec; ccv_rec; cf_rec]) /\
        server_recv_client_record s1 (fst ccert_rec) (snd ccert_rec) = (TLS13_OK, s2) /\
        server_recv_client_record s2 (fst ccv_rec) (snd ccv_rec) = (TLS13_OK, s3) /\
        server_recv_client_record s3 (fst cf_rec) (snd cf_rec) = (TLS13_OK, s_fin) /\
        conn_valid c_fin /\
        conn_valid s_fin /\
        c_state c_fin = TLS13_ST_CONNECTED /\
        c_state s_fin = TLS13_ST_CONNECTED /\
        c_peer_pk c_fin = srv_pk /\
        c_peer_pk s_fin = cli_pk /\
        c_transcript c_fin = c_transcript s_fin /\
        c_client_app_traffic_secret c_fin = c_client_app_traffic_secret s_fin /\
        c_server_app_traffic_secret c_fin = c_server_app_traffic_secret s_fin /\
        c_app_tx_aead c_fin = c_app_rx_aead s_fin /\
        c_app_rx_aead c_fin = c_app_tx_aead s_fin /\
        c_master_secret c_fin = repeat 0 48%nat /\
        c_master_secret s_fin = repeat 0 48%nat /\
        c_sf_transcript_hash c_fin = repeat 0 48%nat /\
        c_sf_transcript_hash s_fin = repeat 0 48%nat /\
        hs_keys_scrubbed c_fin /\
        hs_keys_scrubbed s_fin /\
        ephem_scrubbed c_fin /\
        ephem_scrubbed s_fin.
Proof.
  intros cr sr ec_c ec_s d z m xi_s srv_pk srv_sk srv_rnd xi_c cli_pk cli_sk cli_rnd
         Hcr Hsr Hec_c Hec_s Hd Hz Hm Hsrv_rnd Hcli_rnd Hmlkem Hkg_s Hkg_c [srv_sig [cli_sig [Hsrv_sig0 Hcli_sig0]]].
  assert (Hec_c_len : length ec_c = 48%nat).
  { unfold P384EcdhSpec.is_valid_scalar_bytes in Hec_c.
    apply andb_true_iff in Hec_c. destruct Hec_c as [E _]. apply Nat.eqb_eq in E. exact E. }
  assert (Hsr_len : length sr = 32%nat).
  { unfold check_server_random in Hsr.
    destruct (Nat.eqb (length sr) 32%nat) eqn:E; [apply Nat.eqb_eq in E; exact E | discriminate]. }
  destruct (HybridKemSpec.hybrid_client_server_agree ec_c ec_s d z m Hec_c Hec_s Hd Hz Hm Hmlkem)
    as [cshare [dk [sshare [ss [Hhyb_kg [Hhyb_enc [Hhyb_dec [Hcs_l [Hss_l _]]]]]]]]].
  destruct (mldsa87_keygen_internal_lens xi_s srv_pk srv_sk Hkg_s) as [Hspk_l _].
  destruct (mldsa87_keygen_internal_lens xi_c cli_pk cli_sk Hkg_c) as [Hcpk_l _].

  (* Step 0: init & pin both peers *)
  set (c_init := conn_init_raw TLS13_ROLE_CLIENT 0).
  set (s_init := conn_init_raw TLS13_ROLE_SERVER 1).
  assert (Hcinit : conn_init TLS13_ROLE_CLIENT 0 = (TLS13_OK, c_init)) by reflexivity.
  assert (Hsinit : conn_init TLS13_ROLE_SERVER 1 = (TLS13_OK, s_init)) by reflexivity.
  assert (Hcpin : exists c0,
            conn_pin_peer_pk c_init srv_pk = (TLS13_OK, c0) /\
            c_role c0 = TLS13_ROLE_CLIENT /\ c_state c0 = TLS13_ST_INIT /\
            c_transcript c0 = [] /\ c_require_client_auth c0 = 0 /\
            c_cert_requested c0 = 0 /\ c_peer_pk_pinned c0 = 1 /\
            c_expected_peer_pk c0 = srv_pk /\
            c_key_updates_tx c0 = 0 /\ c_key_updates_rx c0 = 0).
  { unfold conn_pin_peer_pk, c_init, conn_init_raw; simpl_conn.
    rewrite Hspk_l. cbn [Nat.eqb Z.eqb andb orb negb]. eexists. repeat split; reflexivity. }
  destruct Hcpin as [c0 [Hc0_pin_step [Hc0_r [Hc0_s [Hc0_t [Hc0_rca [Hc0_cr [Hc0_pin [Hc0_epk [Hc0_kt Hc0_kr]]]]]]]]]].
  assert (Hspin : exists s0,
            conn_pin_peer_pk s_init cli_pk = (TLS13_OK, s0) /\
            c_role s0 = TLS13_ROLE_SERVER /\ c_state s0 = TLS13_ST_S_WAIT_CH /\
            c_ephem_active s0 = 0 /\ c_transcript s0 = [] /\ c_require_client_auth s0 = 1 /\
            c_peer_pk_pinned s0 = 1 /\ c_expected_peer_pk s0 = cli_pk).
  { unfold conn_pin_peer_pk, s_init, conn_init_raw; simpl_conn.
    rewrite Hcpk_l. cbn [Nat.eqb Z.eqb andb orb negb]. eexists. repeat split; reflexivity. }
  destruct Hspin as [s0 [Hs0_pin_step [Hs0_r [Hs0_s [Hs0_eph [Hs0_t [Hs0_rca [Hs0_pin Hs0_epk]]]]]]]].

  (* Step 1: client_start *)
  set (ch := encode_client_hello cr cshare).
  assert (Hstep1 : exists c1,
            client_start c0 cr ec_c d z = (TLS13_OK, c1, ch) /\
            c_role c1 = TLS13_ROLE_CLIENT /\ c_state c1 = TLS13_ST_C_WAIT_SH /\
            c_transcript c1 = ch /\ c_ephem_ec_sk c1 = ec_c /\ c_ephem_mlkem_dk c1 = dk /\
            c_peer_pk_pinned c1 = 1 /\ c_expected_peer_pk c1 = srv_pk /\
            c_cert_requested c1 = 0).
  { unfold client_start.
    rewrite Hc0_r, Hc0_s, Hc0_t, Hc0_rca, Hc0_cr, Hc0_pin, Hc0_epk, Hc0_kt, Hc0_kr.
    rewrite Hcr, Hec_c_len. cbn [Z.eqb Nat.eqb andb negb app].
    rewrite Hhyb_kg. fold ch. eexists. repeat split; reflexivity. }
  destruct Hstep1 as [c1 [Hcs1 [Hc1_role [Hc1_st [Hc1_tr [Hc1_ec [Hc1_dk [Hc1_pin [Hc1_epk Hc1_cr]]]]]]]]].

  (* Shared HS keys *)
  set (sh := encode_server_hello sr sshare).
  set (tr_sh := ch ++ sh).
  set (ch_sh_hash := Sha384Spec.sha384_hash tr_sh).
  destruct (Tls13HkdfSpec.tls13_derive_handshake_keys_total [] ss ch_sh_hash
              (Sha384Spec.sha384_output_len_48 tr_sh))
    as [hk [Hhk [_ [_ [_ [_ [_ [Hck_l [Hciv_l [Hsk_l Hsiv_l]]]]]]]]]].

  set (tx0 := mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.hk_server_hs_keys hk))
                        (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.hk_server_hs_keys hk)) 0).
  set (rx0 := mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.hk_client_hs_keys hk))
                        (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.hk_client_hs_keys hk)) 0).
  assert (Htx0_v : aead_ctx_valid tx0)
    by (unfold aead_ctx_valid, tx0, Aes256GcmSpec.tls13_max_seq; simpl; repeat split; try assumption; lia).
  assert (Hrx0_v : aead_ctx_valid rx0)
    by (unfold aead_ctx_valid, rx0, Aes256GcmSpec.tls13_max_seq; simpl; repeat split; try assumption; lia).

  (* Server Flight 2: EE, CR, Cert, CV, SF *)
  set (ee_msg := encode_encrypted_extensions).
  destruct (aead_protect_total tx0 ee_msg TLS13_CT_HANDSHAKE Htx0_v
              ltac:(unfold tx0, Aes256GcmSpec.tls13_max_seq; simpl; lia)
              ltac:(unfold TLS13_CT_HANDSHAKE; lia)
              ltac:(unfold ee_msg, encode_encrypted_extensions; simpl; lia))
    as [ee_aad [ee_enc [tx1 [Hp_ee [Htx1_v [Htx1_s Hee_el]]]]]].

  set (cr_msg := encode_certificate_request).
  destruct (aead_protect_total tx1 cr_msg TLS13_CT_HANDSHAKE Htx1_v
              ltac:(rewrite Htx1_s; unfold tx0, Aes256GcmSpec.tls13_max_seq; simpl; lia)
              ltac:(unfold TLS13_CT_HANDSHAKE; lia)
              ltac:(unfold cr_msg, encode_certificate_request; simpl; lia))
    as [cr_aad [cr_enc [tx2 [Hp_cr [Htx2_v [Htx2_s Hcr_el]]]]]].

  set (scert_msg := encode_certificate srv_pk).
  destruct (aead_protect_total tx2 scert_msg TLS13_CT_HANDSHAKE Htx2_v
              ltac:(rewrite Htx2_s, Htx1_s; unfold tx0, Aes256GcmSpec.tls13_max_seq; simpl; lia)
              ltac:(unfold TLS13_CT_HANDSHAKE; lia)
              ltac:(unfold scert_msg; rewrite length_encode_certificate by exact Hspk_l; lia))
    as [scert_aad [scert_enc [tx3 [Hp_scert [Htx3_v [Htx3_s Hscert_el]]]]]].

  set (tr_scert := ((tr_sh ++ ee_msg) ++ cr_msg) ++ scert_msg).
  set (srv_cv_in := build_cv_input true (Sha384Spec.sha384_hash tr_scert)).
  assert (Hs_cvin_eq : honest_mtls_srv_cv_in cr sr ec_c ec_s d z m srv_pk = srv_cv_in).
  { unfold honest_mtls_srv_cv_in. rewrite Hhyb_kg. fold ch. rewrite Hhyb_enc.
    fold sh tr_sh ee_msg cr_msg scert_msg tr_scert srv_cv_in. reflexivity. }
  rewrite Hs_cvin_eq in Hsrv_sig0.
  pose proof (MldsaSpec.mldsa87_keygen_sign_pure_verify_pure_sound
                xi_s srv_pk srv_sk srv_cv_in [] srv_rnd srv_sig Hsrv_rnd Hkg_s Hsrv_sig0) as Hsrv_ver.
  destruct (mldsa87_verify_pure_lens _ _ _ _ Hsrv_ver) as [_ Hssig_l].

  set (scv_msg := encode_certificate_verify srv_sig).
  destruct (aead_protect_total tx3 scv_msg TLS13_CT_HANDSHAKE Htx3_v
              ltac:(rewrite Htx3_s, Htx2_s, Htx1_s; unfold tx0, Aes256GcmSpec.tls13_max_seq; simpl; lia)
              ltac:(unfold TLS13_CT_HANDSHAKE; lia)
              ltac:(unfold scv_msg; rewrite length_encode_certificate_verify by exact Hssig_l; lia))
    as [scv_aad [scv_enc [tx4 [Hp_scv [Htx4_v [Htx4_s Hscv_el]]]]]].

  set (tr_scv := tr_scert ++ scv_msg).
  destruct (compute_finished_total (Tls13HkdfSpec.hk_server_hs_traffic_secret hk)
              (Sha384Spec.sha384_hash tr_scv) (Sha384Spec.sha384_output_len_48 tr_scv))
    as [s_vd [Hs_vd Hs_vd_l]].

  set (sf_msg := encode_finished s_vd).
  destruct (aead_protect_total tx4 sf_msg TLS13_CT_HANDSHAKE Htx4_v
              ltac:(rewrite Htx4_s, Htx3_s, Htx2_s, Htx1_s; unfold tx0, Aes256GcmSpec.tls13_max_seq; simpl; lia)
              ltac:(unfold TLS13_CT_HANDSHAKE; lia)
              ltac:(unfold sf_msg; rewrite length_encode_finished by exact Hs_vd_l; lia))
    as [sf_aad [sf_enc [tx5 [Hp_sf [Htx5_v [Htx5_s Hsf_el]]]]]].

  set (tr_sf := tr_scv ++ sf_msg).
  set (sf_hash := Sha384Spec.sha384_hash tr_sf).
  destruct (Tls13HkdfSpec.tls13_derive_app_keys_total (Tls13HkdfSpec.hk_handshake_secret hk)
              sf_hash (Sha384Spec.sha384_output_len_48 tr_sf))
    as [ak [Hak _]].

  (* Step 2: server_recv_ch (mTLS) *)
  assert (Hstep2 : exists s1,
            server_recv_ch s0 ch sr ec_s m srv_pk srv_sk srv_rnd =
              (TLS13_OK, s1, sh,
               [(ee_aad, ee_enc); (cr_aad, cr_enc); (scert_aad, scert_enc); (scv_aad, scv_enc); (sf_aad, sf_enc)]) /\
            c_role s1 = TLS13_ROLE_SERVER /\ c_state s1 = TLS13_ST_S_WAIT_CLIENT_CERT /\
            c_require_client_auth s1 = 1 /\ c_hs_keys_active s1 = 1 /\ c_app_keys_active s1 = 1 /\
            c_ephem_active s1 = 0 /\ c_peer_pk_pinned s1 = 1 /\ c_expected_peer_pk s1 = cli_pk /\
            c_hs_rx_aead s1 = rx0 /\
            c_client_hs_traffic_secret s1 = Tls13HkdfSpec.hk_client_hs_traffic_secret hk /\
            c_transcript s1 = tr_sf /\
            c_client_app_traffic_secret s1 = Tls13HkdfSpec.ak_client_app_traffic_secret_0 ak /\
            c_server_app_traffic_secret s1 = Tls13HkdfSpec.ak_server_app_traffic_secret_0 ak /\
            c_app_tx_aead s1 = mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_server_app_keys ak))
                                         (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_server_app_keys ak)) 0 /\
            c_app_rx_aead s1 = mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_client_app_keys ak))
                                         (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_client_app_keys ak)) 0).
  { unfold server_recv_ch.
    rewrite Hs0_r, Hs0_s, Hs0_eph, Hs0_t, Hs0_rca, Hs0_pin, Hs0_epk, Hspk_l, Hsr.
    cbn [Z.eqb Nat.eqb andb negb app].
    unfold ch. rewrite (client_hello_roundtrip cr cshare Hcr Hcs_l).
    cbn [Z.eqb negb].
    rewrite Hhyb_enc. fold ch sh tr_sh ch_sh_hash.
    rewrite Hhk. fold tx0 rx0 ee_msg.
    rewrite Hp_ee. fold cr_msg. rewrite Hp_cr. cbv zeta iota.
    fold scert_msg tr_scert srv_cv_in.
    rewrite Hp_scert, Hsrv_sig0. fold scv_msg tr_scv.
    rewrite Hp_scv, Hs_vd. fold sf_msg tr_sf sf_hash.
    rewrite Hp_sf, Hak.
    eexists. repeat split; reflexivity. }
  destruct Hstep2 as [s1 [Hs2_step [Hs1_role [Hs1_st [Hs1_rca [Hs1_hsa [Hs1_apa [Hs1_eph [Hs1_pin [Hs1_epk
    [Hs1_rx [Hs1_chs [Hs1_tr [Hs1_cap [Hs1_sap [Hs1_atx Hs1_arx]]]]]]]]]]]]]]]].

  (* Step 3: client_recv_sh *)
  assert (Hstep3 : exists c2,
            client_recv_sh c1 sh = (TLS13_OK, c2) /\
            c_role c2 = TLS13_ROLE_CLIENT /\ c_state c2 = TLS13_ST_C_WAIT_EE /\
            c_hs_keys_active c2 = 1 /\ c_ephem_active c2 = 0 /\
            c_hs_tx_aead c2 = rx0 /\ c_hs_rx_aead c2 = tx0 /\
            c_handshake_secret c2 = Tls13HkdfSpec.hk_handshake_secret hk /\
            c_client_hs_traffic_secret c2 = Tls13HkdfSpec.hk_client_hs_traffic_secret hk /\
            c_server_hs_traffic_secret c2 = Tls13HkdfSpec.hk_server_hs_traffic_secret hk /\
            c_transcript c2 = tr_sh /\ c_peer_pk_pinned c2 = 1 /\ c_expected_peer_pk c2 = srv_pk).
  { unfold client_recv_sh.
    rewrite Hc1_role, Hc1_st, Hc1_ec, Hc1_dk, Hc1_tr, Hc1_pin, Hc1_epk.
    cbn [Z.eqb andb negb].
    unfold sh. rewrite (server_hello_roundtrip sr sshare Hsr_len Hss_l Hsr).
    cbn [Z.eqb negb]. rewrite Hhyb_dec. fold sh tr_sh ch_sh_hash.
    rewrite Hhk. fold tx0 rx0. eexists. repeat split; reflexivity. }
  destruct Hstep3 as [c2 [Hc2_step [Hc2_role [Hc2_st [Hc2_hsa [Hc2_eph [Hc2_tx [Hc2_rx
    [Hc2_hs [Hc2_chs [Hc2_shs [Hc2_tr [Hc2_pin Hc2_epk]]]]]]]]]]]]].

  (* Step 4: client_recv_hs_record (EE) *)
  assert (Hstep4 : exists c3,
            client_recv_hs_record c2 ee_aad ee_enc = (TLS13_OK, c3) /\
            c_role c3 = TLS13_ROLE_CLIENT /\ c_state c3 = TLS13_ST_C_WAIT_CR_OR_CERT /\
            c_hs_keys_active c3 = 1 /\ c_ephem_active c3 = 0 /\
            c_hs_tx_aead c3 = rx0 /\ c_hs_rx_aead c3 = tx1 /\
            c_handshake_secret c3 = Tls13HkdfSpec.hk_handshake_secret hk /\
            c_client_hs_traffic_secret c3 = Tls13HkdfSpec.hk_client_hs_traffic_secret hk /\
            c_server_hs_traffic_secret c3 = Tls13HkdfSpec.hk_server_hs_traffic_secret hk /\
            c_transcript c3 = tr_sh ++ ee_msg /\ c_peer_pk_pinned c3 = 1 /\ c_expected_peer_pk c3 = srv_pk).
  { unfold client_recv_hs_record.
    rewrite Hc2_role, Hc2_st, Hc2_hsa, Hc2_rx, Hee_el.
    unfold ee_msg, encode_encrypted_extensions; simpl (length _).
    cbn [Nat.ltb Z.eqb andb negb is_client_hs_recv_state]. fold ee_msg.
    rewrite (aead_unprotect_protect_roundtrip _ _ _ _ _ _ Hp_ee).
    unfold ee_msg, encode_encrypted_extensions, decode_encrypted_extensions; simpl.
    rewrite Hc2_role, Hc2_hsa, Hc2_eph, Hc2_tx, Hc2_hs, Hc2_chs, Hc2_shs, Hc2_tr, Hc2_pin, Hc2_epk.
    fold ee_msg. eexists. repeat split; reflexivity. }
  destruct Hstep4 as [c3 [Hc3_step [Hc3_role [Hc3_st [Hc3_hsa [Hc3_eph [Hc3_tx [Hc3_rx
    [Hc3_hs [Hc3_chs [Hc3_shs [Hc3_tr [Hc3_pin Hc3_epk]]]]]]]]]]]]].

  (* Step 5: client_recv_hs_record (CR) *)
  assert (Hstep5 : exists c4,
            client_recv_hs_record c3 cr_aad cr_enc = (TLS13_OK, c4) /\
            c_role c4 = TLS13_ROLE_CLIENT /\ c_state c4 = TLS13_ST_C_WAIT_CERT /\
            c_cert_requested c4 = 1 /\ c_hs_keys_active c4 = 1 /\ c_ephem_active c4 = 0 /\
            c_hs_tx_aead c4 = rx0 /\ c_hs_rx_aead c4 = tx2 /\
            c_handshake_secret c4 = Tls13HkdfSpec.hk_handshake_secret hk /\
            c_client_hs_traffic_secret c4 = Tls13HkdfSpec.hk_client_hs_traffic_secret hk /\
            c_server_hs_traffic_secret c4 = Tls13HkdfSpec.hk_server_hs_traffic_secret hk /\
            c_transcript c4 = (tr_sh ++ ee_msg) ++ cr_msg /\
            c_peer_pk_pinned c4 = 1 /\ c_expected_peer_pk c4 = srv_pk).
  { unfold client_recv_hs_record.
    rewrite Hc3_role, Hc3_st, Hc3_hsa, Hc3_rx, Hcr_el.
    unfold cr_msg, encode_certificate_request; simpl (length _).
    cbn [Nat.ltb Z.eqb andb negb is_client_hs_recv_state]. fold cr_msg.
    rewrite (aead_unprotect_protect_roundtrip _ _ _ _ _ _ Hp_cr).
    unfold cr_msg, encode_certificate_request, decode_certificate_request; simpl.
    rewrite Hc3_role, Hc3_hsa, Hc3_eph, Hc3_tx, Hc3_hs, Hc3_chs, Hc3_shs, Hc3_tr, Hc3_pin, Hc3_epk.
    fold cr_msg. eexists. repeat split; reflexivity. }
  destruct Hstep5 as [c4 [Hc4_step [Hc4_role [Hc4_st [Hc4_cr [Hc4_hsa [Hc4_eph [Hc4_tx [Hc4_rx
    [Hc4_hs [Hc4_chs [Hc4_shs [Hc4_tr [Hc4_pin Hc4_epk]]]]]]]]]]]]]].

  (* Step 6: client_recv_hs_record (Server Cert) *)
  assert (Hstep6 : exists c5,
            client_recv_hs_record c4 scert_aad scert_enc = (TLS13_OK, c5) /\
            c_role c5 = TLS13_ROLE_CLIENT /\ c_state c5 = TLS13_ST_C_WAIT_CV /\
            c_cert_requested c5 = 1 /\ c_peer_cert_received c5 = 1 /\
            c_hs_keys_active c5 = 1 /\ c_ephem_active c5 = 0 /\
            c_hs_tx_aead c5 = rx0 /\ c_hs_rx_aead c5 = tx3 /\
            c_handshake_secret c5 = Tls13HkdfSpec.hk_handshake_secret hk /\
            c_client_hs_traffic_secret c5 = Tls13HkdfSpec.hk_client_hs_traffic_secret hk /\
            c_server_hs_traffic_secret c5 = Tls13HkdfSpec.hk_server_hs_traffic_secret hk /\
            c_transcript c5 = tr_scert /\ c_peer_pk c5 = srv_pk).
  { unfold client_recv_hs_record.
    rewrite Hc4_role, Hc4_st, Hc4_hsa, Hc4_rx, Hscert_el.
    assert (Hcl : length scert_msg = 2605%nat) by (unfold scert_msg; apply length_encode_certificate; exact Hspk_l).
    rewrite Hcl. cbn [Nat.ltb Z.eqb andb negb is_client_hs_recv_state].
    rewrite (aead_unprotect_protect_roundtrip _ _ _ _ _ _ Hp_scert).
    rewrite Hcl. cbn [Nat.leb Z.eqb andb negb].
    assert (Hc0 : nth 0 scert_msg 0 = TLS13_HS_CERTIFICATE) by reflexivity.
    rewrite Hc0. cbn [Z.eqb andb orb negb].
    unfold scert_msg. rewrite (certificate_roundtrip srv_pk Hspk_l).
    cbn [Z.eqb negb]. unfold conn_with_hs_rx; simpl_conn.
    rewrite Hc4_role, Hc4_cr, Hc4_hsa, Hc4_eph, Hc4_tx, Hc4_hs, Hc4_chs, Hc4_shs, Hc4_tr, Hc4_pin, Hc4_epk.
    rewrite list_z_eqb_refl. cbn [Z.eqb negb orb]. fold scert_msg tr_scert.
    eexists. repeat split; reflexivity. }
  destruct Hstep6 as [c5 [Hc5_step [Hc5_role [Hc5_st [Hc5_cr [Hc5_pcr [Hc5_hsa [Hc5_eph [Hc5_tx [Hc5_rx
    [Hc5_hs [Hc5_chs [Hc5_shs [Hc5_tr Hc5_pk]]]]]]]]]]]]]].

  (* Step 7: client_recv_hs_record (Server CV) *)
  assert (Hstep7 : exists c6,
            client_recv_hs_record c5 scv_aad scv_enc = (TLS13_OK, c6) /\
            c_role c6 = TLS13_ROLE_CLIENT /\ c_state c6 = TLS13_ST_C_WAIT_FIN /\
            c_cert_requested c6 = 1 /\ c_peer_cert_received c6 = 1 /\ c_peer_cv_verified c6 = 1 /\
            c_hs_keys_active c6 = 1 /\ c_ephem_active c6 = 0 /\
            c_hs_tx_aead c6 = rx0 /\ c_hs_rx_aead c6 = tx4 /\
            c_handshake_secret c6 = Tls13HkdfSpec.hk_handshake_secret hk /\
            c_client_hs_traffic_secret c6 = Tls13HkdfSpec.hk_client_hs_traffic_secret hk /\
            c_server_hs_traffic_secret c6 = Tls13HkdfSpec.hk_server_hs_traffic_secret hk /\
            c_transcript c6 = tr_scv /\ c_peer_pk c6 = srv_pk).
  { unfold client_recv_hs_record.
    rewrite Hc5_role, Hc5_st, Hc5_hsa, Hc5_rx, Hscv_el.
    assert (Hvl : length scv_msg = 4635%nat) by (unfold scv_msg; apply length_encode_certificate_verify; exact Hssig_l).
    rewrite Hvl. cbn [Nat.ltb Z.eqb andb negb is_client_hs_recv_state].
    rewrite (aead_unprotect_protect_roundtrip _ _ _ _ _ _ Hp_scv).
    rewrite Hvl. cbn [Nat.leb Z.eqb andb negb].
    assert (Hv0 : nth 0 scv_msg 0 = TLS13_HS_CERTIFICATE_VERIFY) by reflexivity.
    rewrite Hv0. cbn [Z.eqb andb orb negb].
    unfold scv_msg. rewrite (certificate_verify_roundtrip srv_sig Hssig_l).
    cbn [Z.eqb negb]. unfold conn_with_hs_rx; simpl_conn.
    rewrite Hc5_pk, Hc5_tr. fold srv_cv_in. rewrite Hsrv_ver. cbn [negb].
    rewrite Hc5_role, Hc5_cr, Hc5_pcr, Hc5_hsa, Hc5_eph, Hc5_tx, Hc5_hs, Hc5_chs, Hc5_shs.
    fold scv_msg tr_scv. eexists. repeat split; reflexivity. }
  destruct Hstep7 as [c6 [Hc6_step [Hc6_role [Hc6_st [Hc6_cr [Hc6_pcr [Hc6_pcv [Hc6_hsa [Hc6_eph [Hc6_tx [Hc6_rx
    [Hc6_hs [Hc6_chs [Hc6_shs [Hc6_tr Hc6_pk]]]]]]]]]]]]]]].

  (* Step 8: client_recv_hs_record (Server Finished) *)
  assert (Hstep8 : exists c7,
            client_recv_hs_record c6 sf_aad sf_enc = (TLS13_OK, c7) /\
            c_role c7 = TLS13_ROLE_CLIENT /\ c_state c7 = TLS13_ST_C_READY_FINISH /\
            c_cert_requested c7 = 1 /\ c_peer_cert_received c7 = 1 /\ c_peer_cv_verified c7 = 1 /\
            c_peer_fin_verified c7 = 1 /\ c_hs_keys_active c7 = 1 /\ c_app_keys_active c7 = 1 /\
            c_ephem_active c7 = 0 /\ c_hs_tx_aead c7 = rx0 /\
            c_client_hs_traffic_secret c7 = Tls13HkdfSpec.hk_client_hs_traffic_secret hk /\
            c_transcript c7 = tr_sf /\ c_peer_pk c7 = srv_pk /\
            c_client_app_traffic_secret c7 = Tls13HkdfSpec.ak_client_app_traffic_secret_0 ak /\
            c_server_app_traffic_secret c7 = Tls13HkdfSpec.ak_server_app_traffic_secret_0 ak /\
            c_app_tx_aead c7 = mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_client_app_keys ak))
                                         (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_client_app_keys ak)) 0 /\
            c_app_rx_aead c7 = mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_server_app_keys ak))
                                         (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_server_app_keys ak)) 0).
  { unfold client_recv_hs_record.
    rewrite Hc6_role, Hc6_st, Hc6_hsa, Hc6_rx, Hsf_el.
    assert (Hfl : length sf_msg = 52%nat) by (unfold sf_msg; apply length_encode_finished; exact Hs_vd_l).
    rewrite Hfl. cbn [Nat.ltb Z.eqb andb negb is_client_hs_recv_state].
    rewrite (aead_unprotect_protect_roundtrip _ _ _ _ _ _ Hp_sf).
    rewrite Hfl. cbn [Nat.leb Z.eqb andb negb].
    assert (Hf0 : nth 0 sf_msg 0 = TLS13_HS_FINISHED) by reflexivity.
    rewrite Hf0. cbn [Z.eqb andb orb negb].
    unfold sf_msg. rewrite (finished_roundtrip s_vd Hs_vd_l).
    cbn [Z.eqb negb]. unfold conn_with_hs_rx; simpl_conn.
    rewrite Hc6_shs, Hc6_tr, Hs_vd, list_z_eqb_refl. cbn [negb].
    fold sf_msg tr_sf sf_hash. rewrite Hc6_hs, Hak.
    rewrite Hc6_role, Hc6_cr, Hc6_pcr, Hc6_pcv, Hc6_hsa, Hc6_eph, Hc6_tx, Hc6_chs, Hc6_pk.
    eexists. repeat split; reflexivity. }
  destruct Hstep8 as [c7 [Hc7_step [Hc7_role [Hc7_st [Hc7_cr [Hc7_pcr [Hc7_pcv [Hc7_pfin [Hc7_hsa [Hc7_apa
    [Hc7_eph [Hc7_tx [Hc7_chs [Hc7_tr [Hc7_pk [Hc7_cap [Hc7_sap [Hc7_atx Hc7_arx]]]]]]]]]]]]]]]]]].

  (* Step 9: client_finish (mTLS: Client Cert + Client CV + Client Finished) *)
  set (ccert_msg := encode_certificate cli_pk).
  destruct (aead_protect_total rx0 ccert_msg TLS13_CT_HANDSHAKE Hrx0_v
              ltac:(unfold rx0, Aes256GcmSpec.tls13_max_seq; simpl; lia)
              ltac:(unfold TLS13_CT_HANDSHAKE; lia)
              ltac:(unfold ccert_msg; rewrite length_encode_certificate by exact Hcpk_l; lia))
    as [ccert_aad [ccert_enc [rx1 [Hp_ccert [Hrx1_v [Hrx1_s Hccert_el]]]]]].

  set (tr_ccert := tr_sf ++ ccert_msg).
  set (cli_cv_in := build_cv_input false (Sha384Spec.sha384_hash tr_ccert)).
  assert (Hc_cvin_eq : honest_mtls_cli_cv_in cr sr ec_c ec_s d z m srv_pk srv_sig cli_pk = cli_cv_in).
  { unfold honest_mtls_cli_cv_in. rewrite Hhyb_kg. fold ch. rewrite Hhyb_enc.
    fold sh tr_sh ch_sh_hash. rewrite Hhk.
    fold ee_msg cr_msg scert_msg tr_scert scv_msg tr_scv. rewrite Hs_vd.
    fold sf_msg tr_sf ccert_msg tr_ccert cli_cv_in. reflexivity. }
  rewrite Hc_cvin_eq in Hcli_sig0.
  pose proof (MldsaSpec.mldsa87_keygen_sign_pure_verify_pure_sound
                xi_c cli_pk cli_sk cli_cv_in [] cli_rnd cli_sig Hcli_rnd Hkg_c Hcli_sig0) as Hcli_ver.
  destruct (mldsa87_verify_pure_lens _ _ _ _ Hcli_ver) as [_ Hcsig_l].

  set (ccv_msg := encode_certificate_verify cli_sig).
  destruct (aead_protect_total rx1 ccv_msg TLS13_CT_HANDSHAKE Hrx1_v
              ltac:(rewrite Hrx1_s; unfold rx0, Aes256GcmSpec.tls13_max_seq; simpl; lia)
              ltac:(unfold TLS13_CT_HANDSHAKE; lia)
              ltac:(unfold ccv_msg; rewrite length_encode_certificate_verify by exact Hcsig_l; lia))
    as [ccv_aad [ccv_enc [rx2 [Hp_ccv [Hrx2_v [Hrx2_s Hccv_el]]]]]].

  set (tr_ccv := tr_ccert ++ ccv_msg).
  destruct (compute_finished_total (Tls13HkdfSpec.hk_client_hs_traffic_secret hk)
              (Sha384Spec.sha384_hash tr_ccv) (Sha384Spec.sha384_output_len_48 tr_ccv))
    as [c_vd [Hc_vd Hc_vd_l]].
  set (cf_msg := encode_finished c_vd).
  destruct (aead_protect_total rx2 cf_msg TLS13_CT_HANDSHAKE Hrx2_v
              ltac:(rewrite Hrx2_s, Hrx1_s; unfold rx0, Aes256GcmSpec.tls13_max_seq; simpl; lia)
              ltac:(unfold TLS13_CT_HANDSHAKE; lia)
              ltac:(unfold cf_msg; rewrite length_encode_finished by exact Hc_vd_l; lia))
    as [cf_aad [cf_enc [rx3 [Hp_cf [_ [_ Hcf_el]]]]]].

  assert (Hstep9 : exists c_fin,
            client_finish c7 (Some (cli_pk, cli_sk, cli_rnd)) =
              (TLS13_OK, c_fin, [(ccert_aad, ccert_enc); (ccv_aad, ccv_enc); (cf_aad, cf_enc)]) /\
            c_state c_fin = TLS13_ST_CONNECTED /\
            c_peer_pk c_fin = srv_pk /\
            c_transcript c_fin = tr_ccv ++ cf_msg /\
            c_client_app_traffic_secret c_fin = Tls13HkdfSpec.ak_client_app_traffic_secret_0 ak /\
            c_server_app_traffic_secret c_fin = Tls13HkdfSpec.ak_server_app_traffic_secret_0 ak /\
            c_app_tx_aead c_fin = mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_client_app_keys ak))
                                            (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_client_app_keys ak)) 0 /\
            c_app_rx_aead c_fin = mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_server_app_keys ak))
                                            (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_server_app_keys ak)) 0).
  { unfold client_finish.
    rewrite Hc7_role, Hc7_st, Hc7_hsa, Hc7_apa, Hc7_eph, Hc7_pcr, Hc7_pcv, Hc7_pfin, Hc7_cr, Hcpk_l.
    cbn [Z.eqb Nat.eqb andb negb].
    rewrite Hc7_tr, Hc7_tx. fold ccert_msg tr_ccert.
    rewrite Hp_ccert. fold cli_cv_in. rewrite Hcli_sig0.
    fold ccv_msg tr_ccv. rewrite Hp_ccv.
    rewrite Hc7_chs, Hc_vd. fold cf_msg. rewrite Hp_cf.
    rewrite Hc7_pk, Hc7_cap, Hc7_sap, Hc7_atx, Hc7_arx.
    eexists. repeat split; reflexivity. }
  destruct Hstep9 as [c_fin [Hcf_step [Hcf_st [Hcf_pk [Hcf_tr [Hcf_cap [Hcf_sap [Hcf_atx Hcf_arx]]]]]]]].

  (* Step 10: server_recv_client_record (Client Cert) *)
  assert (Hstep10 : exists s2,
            server_recv_client_record s1 ccert_aad ccert_enc = (TLS13_OK, s2) /\
            c_role s2 = TLS13_ROLE_SERVER /\ c_state s2 = TLS13_ST_S_WAIT_CLIENT_CV /\
            c_require_client_auth s2 = 1 /\ c_peer_cert_received s2 = 1 /\
            c_hs_keys_active s2 = 1 /\ c_app_keys_active s2 = 1 /\ c_ephem_active s2 = 0 /\
            c_hs_rx_aead s2 = rx1 /\ c_peer_pk s2 = cli_pk /\
            c_client_hs_traffic_secret s2 = Tls13HkdfSpec.hk_client_hs_traffic_secret hk /\
            c_transcript s2 = tr_ccert /\
            c_client_app_traffic_secret s2 = Tls13HkdfSpec.ak_client_app_traffic_secret_0 ak /\
            c_server_app_traffic_secret s2 = Tls13HkdfSpec.ak_server_app_traffic_secret_0 ak /\
            c_app_tx_aead s2 = mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_server_app_keys ak))
                                         (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_server_app_keys ak)) 0 /\
            c_app_rx_aead s2 = mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_client_app_keys ak))
                                         (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_client_app_keys ak)) 0).
  { unfold server_recv_client_record.
    rewrite Hs1_role, Hs1_st, Hs1_rca, Hs1_hsa, Hs1_apa, Hs1_eph, Hs1_rx, Hccert_el.
    assert (Hcl : length ccert_msg = 2605%nat) by (unfold ccert_msg; apply length_encode_certificate; exact Hcpk_l).
    rewrite Hcl. cbn [Nat.ltb Z.eqb andb orb negb is_server_hs_recv_state].
    rewrite (aead_unprotect_protect_roundtrip _ _ _ _ _ _ Hp_ccert).
    rewrite Hcl. cbn [Nat.leb Z.eqb andb negb].
    assert (Hc0 : nth 0 ccert_msg 0 = TLS13_HS_CERTIFICATE) by reflexivity.
    rewrite Hc0. cbn [Z.eqb andb orb negb].
    unfold ccert_msg. rewrite (certificate_roundtrip cli_pk Hcpk_l).
    cbn [Z.eqb negb]. unfold conn_with_hs_rx; simpl_conn.
    rewrite Hs1_role, Hs1_rca, Hs1_hsa, Hs1_apa, Hs1_eph, Hs1_pin, Hs1_epk, Hs1_chs, Hs1_tr, Hs1_cap, Hs1_sap, Hs1_atx, Hs1_arx.
    rewrite list_z_eqb_refl. cbn [Z.eqb negb orb]. fold ccert_msg tr_ccert.
    eexists. repeat split; reflexivity. }
  destruct Hstep10 as [s2 [Hs2_c_step [Hs2_role [Hs2_st [Hs2_rca [Hs2_pcr [Hs2_hsa [Hs2_apa [Hs2_eph
    [Hs2_rx [Hs2_pk [Hs2_chs [Hs2_tr [Hs2_cap [Hs2_sap [Hs2_atx Hs2_arx]]]]]]]]]]]]]]]].

  (* Step 11: server_recv_client_record (Client CV) *)
  assert (Hstep11 : exists s3,
            server_recv_client_record s2 ccv_aad ccv_enc = (TLS13_OK, s3) /\
            c_role s3 = TLS13_ROLE_SERVER /\ c_state s3 = TLS13_ST_S_WAIT_CLIENT_FIN /\
            c_require_client_auth s3 = 1 /\ c_peer_cert_received s3 = 1 /\ c_peer_cv_verified s3 = 1 /\
            c_hs_keys_active s3 = 1 /\ c_app_keys_active s3 = 1 /\ c_ephem_active s3 = 0 /\
            c_hs_rx_aead s3 = rx2 /\ c_peer_pk s3 = cli_pk /\
            c_client_hs_traffic_secret s3 = Tls13HkdfSpec.hk_client_hs_traffic_secret hk /\
            c_transcript s3 = tr_ccv /\
            c_client_app_traffic_secret s3 = Tls13HkdfSpec.ak_client_app_traffic_secret_0 ak /\
            c_server_app_traffic_secret s3 = Tls13HkdfSpec.ak_server_app_traffic_secret_0 ak /\
            c_app_tx_aead s3 = mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_server_app_keys ak))
                                         (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_server_app_keys ak)) 0 /\
            c_app_rx_aead s3 = mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_client_app_keys ak))
                                         (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_client_app_keys ak)) 0).
  { unfold server_recv_client_record.
    rewrite Hs2_role, Hs2_st, Hs2_rca, Hs2_hsa, Hs2_apa, Hs2_eph, Hs2_rx, Hccv_el.
    assert (Hvl : length ccv_msg = 4635%nat) by (unfold ccv_msg; apply length_encode_certificate_verify; exact Hcsig_l).
    rewrite Hvl. cbn [Nat.ltb Z.eqb andb orb negb is_server_hs_recv_state].
    rewrite (aead_unprotect_protect_roundtrip _ _ _ _ _ _ Hp_ccv).
    rewrite Hvl. cbn [Nat.leb Z.eqb andb negb].
    assert (Hv0 : nth 0 ccv_msg 0 = TLS13_HS_CERTIFICATE_VERIFY) by reflexivity.
    rewrite Hv0. cbn [Z.eqb andb orb negb].
    unfold ccv_msg. rewrite (certificate_verify_roundtrip cli_sig Hcsig_l).
    cbn [Z.eqb negb]. unfold conn_with_hs_rx; simpl_conn.
    rewrite Hs2_pk, Hs2_tr. fold cli_cv_in. rewrite Hcli_ver. cbn [negb].
    rewrite Hs2_role, Hs2_rca, Hs2_pcr, Hs2_hsa, Hs2_apa, Hs2_eph, Hs2_chs, Hs2_cap, Hs2_sap, Hs2_atx, Hs2_arx.
    fold ccv_msg tr_ccv. eexists. repeat split; reflexivity. }
  destruct Hstep11 as [s3 [Hs3_step [Hs3_role [Hs3_st [Hs3_rca [Hs3_pcr [Hs3_pcv [Hs3_hsa [Hs3_apa [Hs3_eph
    [Hs3_rx [Hs3_pk [Hs3_chs [Hs3_tr [Hs3_cap [Hs3_sap [Hs3_atx Hs3_arx]]]]]]]]]]]]]]]]].

  (* Step 12: server_recv_client_record (Client Finished) *)
  assert (Hstep12 : exists s_fin,
            server_recv_client_record s3 cf_aad cf_enc = (TLS13_OK, s_fin) /\
            c_state s_fin = TLS13_ST_CONNECTED /\
            c_peer_pk s_fin = cli_pk /\
            c_transcript s_fin = tr_ccv ++ cf_msg /\
            c_client_app_traffic_secret s_fin = Tls13HkdfSpec.ak_client_app_traffic_secret_0 ak /\
            c_server_app_traffic_secret s_fin = Tls13HkdfSpec.ak_server_app_traffic_secret_0 ak /\
            c_app_tx_aead s_fin = mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_server_app_keys ak))
                                            (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_server_app_keys ak)) 0 /\
            c_app_rx_aead s_fin = mkAeadCtx (Tls13HkdfSpec.tk_key (Tls13HkdfSpec.ak_client_app_keys ak))
                                            (Tls13HkdfSpec.tk_iv (Tls13HkdfSpec.ak_client_app_keys ak)) 0).
  { unfold server_recv_client_record.
    rewrite Hs3_role, Hs3_st, Hs3_rca, Hs3_pcr, Hs3_pcv, Hs3_hsa, Hs3_apa, Hs3_eph, Hs3_rx, Hcf_el.
    assert (Hcfl : length cf_msg = 52%nat) by (unfold cf_msg; apply length_encode_finished; exact Hc_vd_l).
    rewrite Hcfl. cbn [Nat.ltb Z.eqb andb orb negb is_server_hs_recv_state].
    rewrite (aead_unprotect_protect_roundtrip _ _ _ _ _ _ Hp_cf).
    rewrite Hcfl. cbn [Nat.leb Z.eqb andb negb].
    assert (Hcf0 : nth 0 cf_msg 0 = TLS13_HS_FINISHED) by reflexivity.
    rewrite Hcf0. cbn [Z.eqb andb orb negb].
    unfold cf_msg. rewrite (finished_roundtrip c_vd Hc_vd_l).
    cbn [Z.eqb negb]. unfold conn_with_hs_rx; simpl_conn.
    rewrite Hs3_chs, Hs3_tr, Hc_vd, list_z_eqb_refl. cbn [negb].
    rewrite Hs3_pk, Hs3_cap, Hs3_sap, Hs3_atx, Hs3_arx.
    fold cf_msg. eexists. repeat split; reflexivity. }
  destruct Hstep12 as [s_fin [Hsf_step [Hsf_st [Hsf_pk [Hsf_tr [Hsf_cap [Hsf_sap [Hsf_atx Hsf_arx]]]]]]]].

  (* Derive conn_valid and scrubbing guarantees *)
  assert (Hcinit_v : conn_valid c_init) by (exact (proj1 (init_conn_valid _ _ _ _ Hcinit))).
  assert (Hc0_v : conn_valid c0) by (eapply conn_pin_peer_pk_valid; [exact Hcinit_v | exact Hc0_pin_step]).
  assert (Hsinit_v : conn_valid s_init) by (exact (proj1 (init_conn_valid _ _ _ _ Hsinit))).
  assert (Hs0_v : conn_valid s0) by (eapply conn_pin_peer_pk_valid; [exact Hsinit_v | exact Hs0_pin_step]).
  assert (Hc1_v : conn_valid c1) by (eapply client_start_valid; [exact Hc0_v | exact Hcs1]).
  assert (Hs1_v : conn_valid s1) by (eapply server_recv_ch_valid; [exact Hs0_v | exact Hs2_step]).
  assert (Hc2_v : conn_valid c2) by (eapply client_recv_sh_valid; [exact Hc1_v | exact Hc2_step]).
  assert (Hc3_v : conn_valid c3) by (eapply client_recv_hs_record_valid; [exact Hc2_v | exact Hc3_step]).
  assert (Hc4_v : conn_valid c4) by (eapply client_recv_hs_record_valid; [exact Hc3_v | exact Hc4_step]).
  assert (Hc5_v : conn_valid c5) by (eapply client_recv_hs_record_valid; [exact Hc4_v | exact Hc5_step]).
  assert (Hc6_v : conn_valid c6) by (eapply client_recv_hs_record_valid; [exact Hc5_v | exact Hc6_step]).
  assert (Hc7_v : conn_valid c7) by (eapply client_recv_hs_record_valid; [exact Hc6_v | exact Hc7_step]).
  assert (Hcf_v : conn_valid c_fin) by (eapply client_finish_valid; [exact Hc7_v | exact Hcf_step]).
  assert (Hs2_v : conn_valid s2) by (eapply server_recv_client_record_valid; [exact Hs1_v | exact Hs2_c_step]).
  assert (Hs3_v : conn_valid s3) by (eapply server_recv_client_record_valid; [exact Hs2_v | exact Hs3_step]).
  assert (Hsf_v : conn_valid s_fin) by (eapply server_recv_client_record_valid; [exact Hs3_v | exact Hsf_step]).
  destruct (proj1 connected_scrubs_handshake_secrets _ _ _ _ Hcf_step) as [_ [Hcf_eph [Hcf_hs [Hcf_ms Hcf_sfh]]]].
  destruct (proj2 connected_scrubs_handshake_secrets _ _ _ _ Hs3_st Hsf_step) as [_ [Hsf_eph [Hsf_hs [Hsf_ms Hsf_sfh]]]].

  exists ch, sh, (ee_aad, ee_enc), (cr_aad, cr_enc), (scert_aad, scert_enc),
         (scv_aad, scv_enc), (sf_aad, sf_enc), (ccert_aad, ccert_enc),
         (ccv_aad, ccv_enc), (cf_aad, cf_enc), c_fin, s_fin.
  exists c_init, c0, s_init, s0, c1, s1, c2, c3, c4, c5, c6, c7, s2, s3.
  cbn [fst snd].
  repeat (try assumption; match goal with | |- _ /\ _ => split end); try congruence.
Qed.

Theorem app_recv_send_roundtrip : forall sender receiver payload sender' aad enc,
  c_state sender = TLS13_ST_CONNECTED ->
  c_state receiver = TLS13_ST_CONNECTED ->
  c_app_keys_active sender = 1 ->
  c_app_keys_active receiver = 1 ->
  c_pending_key_update_tx sender = 0 ->
  c_app_tx_aead sender = c_app_rx_aead receiver ->
  app_send sender payload = (TLS13_OK, sender', aad, enc) ->
  exists receiver',
    app_recv receiver aad enc = (TLS13_OK, receiver', TLS13_CT_APPLICATION_DATA, payload, 0) /\
    c_app_tx_aead sender' = c_app_rx_aead receiver'.
Proof.
  intros sender receiver payload sender' aad enc Hss Hsr Has Har Hpku Haead Hsend.
  unfold app_send in Hsend.
  rewrite Hss, Has, Hpku in Hsend. cbn [Z.eqb andb negb] in Hsend.
  destruct (4096 <? length payload)%nat eqn:Hpl; [discriminate |].
  destruct (TLS13_MAX_APP_SEQ <=? aead_seq (c_app_tx_aead sender)) eqn:Hseq; [discriminate |].
  destruct (aead_protect (c_app_tx_aead sender) payload TLS13_CT_APPLICATION_DATA)
    as [[[a0 e0] tx'] |] eqn:Hp; [| discriminate].
  injection Hsend as <- -> ->.
  pose proof (aead_protect_enc_len _ _ _ _ _ _ Hp) as Hel.
  apply Nat.ltb_ge in Hpl.
  unfold app_recv.
  rewrite Hsr, Har. cbn [Z.eqb andb negb].
  rewrite <- Haead, Hseq.
  assert (Hge17 : (length enc <? 17)%nat = false) by (apply Nat.ltb_ge; lia).
  assert (Hle4113 : (4113 <? length enc)%nat = false) by (apply Nat.ltb_ge; lia).
  rewrite Hge17, Hle4113.
  rewrite (aead_unprotect_protect_roundtrip _ _ _ _ _ _ Hp).
  cbn [Z.eqb].
  rewrite (proj2 (Nat.ltb_ge _ _) Hpl).
  eexists. split; reflexivity.
Qed.

Theorem app_recv_rejects_forged_record : forall sender receiver payload sender' aad enc,
  c_state sender = TLS13_ST_CONNECTED ->
  c_state receiver = TLS13_ST_CONNECTED ->
  c_app_keys_active sender = 1 ->
  c_app_keys_active receiver = 1 ->
  c_pending_key_update_tx sender = 0 ->
  c_app_tx_aead sender = c_app_rx_aead receiver ->
  app_send sender payload = (TLS13_OK, sender', aad, enc) ->
  let ct := firstn (length enc - 16) enc in
  let tag := skipn (length enc - 16) enc in
  (forall tag',
     length tag' = 16%nat ->
     tag' <> tag ->
     let '(rc, c', _, _, _) := app_recv receiver aad (ct ++ tag') in
     rc = TLS13_ERR_BAD_RECORD_MAC /\
     c_state c' = TLS13_ST_ERROR /\
     c_last_alert c' = TLS13_ALERT_BAD_RECORD_MAC /\
     ephem_scrubbed c' /\
     hs_keys_scrubbed c' /\
     app_keys_scrubbed c') /\
  (forall aad',
     aad' <> aad ->
     let '(rc, c', _, _, _) := app_recv receiver aad' enc in
     rc = TLS13_ERR_BAD_RECORD_MAC /\
     c_state c' = TLS13_ST_ERROR /\
     c_last_alert c' = TLS13_ALERT_BAD_RECORD_MAC /\
     ephem_scrubbed c' /\
     hs_keys_scrubbed c' /\
     app_keys_scrubbed c').
Proof.
  intros sender receiver payload sender' aad enc Hss Hsr Has Har Hpku Haead Hsend ct tag.
  unfold app_send in Hsend.
  rewrite Hss, Has, Hpku in Hsend. cbn [Z.eqb andb negb] in Hsend.
  destruct (4096 <? length payload)%nat eqn:Hpl; [discriminate |].
  apply Nat.ltb_ge in Hpl.
  destruct (TLS13_MAX_APP_SEQ <=? aead_seq (c_app_tx_aead sender)) eqn:Hseq; [discriminate |].
  destruct (aead_protect (c_app_tx_aead sender) payload TLS13_CT_APPLICATION_DATA)
    as [[[a0 e0] tx'] |] eqn:Hp; [| discriminate].
  injection Hsend as <- -> ->.
  unfold aead_protect, Aes256GcmSpec.tls13_record_protect in Hp.
  destruct (negb (Nat.eqb (length (aead_iv (c_app_tx_aead sender))) 12) ||
            (aead_seq (c_app_tx_aead sender) <? 0) ||
            (Aes256GcmSpec.tls13_max_seq <=? aead_seq (c_app_tx_aead sender)) ||
            (TLS13_CT_APPLICATION_DATA <=? 0) || (255 <? TLS13_CT_APPLICATION_DATA)) eqn:Hbad;
    [discriminate |].
  destruct (Aes256GcmSpec.tls13_max_gcm_encrypted_record_bytes <?
            (length (payload ++ [TLS13_CT_APPLICATION_DATA] ++ repeat 0%Z 0) + 16))%nat;
    [discriminate |].
  set (key := bytes_to_aes256_key (aead_key (c_app_tx_aead sender))) in *.
  set (iv := aead_iv (c_app_tx_aead sender)) in *.
  set (seq_n := aead_seq (c_app_tx_aead sender)) in *.
  set (inner := payload ++ [TLS13_CT_APPLICATION_DATA] ++ repeat 0%Z 0) in *.
  set (nonce := Aes256GcmSpec.tls13_nonce iv seq_n) in *.
  set (rks := Aes256Spec.aes256_expand_key key) in *.
  set (Hval := Aes256GcmSpec.aes256_encrypt_u128 rks 0) in *.
  set (j0 := Aes256GcmSpec.derive_j0 Hval nonce) in *.
  set (ct0 := Aes256GcmSpec.gctr_with_rk rks (Gf128Ghash.inc32_u128 j0) inner) in *.
  set (tag0 := Aes256GcmSpec.gcm_compute_tag_with_rk rks Hval j0
                 (Aes256GcmSpec.tls13_aad (length inner + 16)) ct0) in *.
  unfold Aes256GcmSpec.gcm_seal in Hp.
  fold key iv seq_n inner nonce rks Hval j0 ct0 tag0 in Hp.
  injection Hp as Haad_eq Henc_eq _.
  assert (Hinner_len : length inner = (length payload + 1)%nat)
    by (unfold inner; rewrite !length_app, repeat_length; cbn [length]; lia).
  assert (Hct0_len : length ct0 = length inner)
    by (unfold ct0; apply Aes256GcmSpec.gctr_with_rk_length).
  assert (Htag0_len : length tag0 = 16%nat)
    by (unfold tag0; apply Aes256GcmSpec.gcm_compute_tag_with_rk_length).
  assert (Henc_len : length enc = (length inner + 16)%nat)
    by (rewrite <- Henc_eq, length_app, Hct0_len, Htag0_len; reflexivity).
  assert (Hct_eq : ct = ct0).
  { unfold ct. rewrite Henc_len, <- Henc_eq.
    replace (length inner + 16 - 16)%nat with (length ct0) by lia.
    apply firstn_app_exact_z; reflexivity. }
  assert (Htag_eq : tag = tag0).
  { unfold tag. rewrite Henc_len, <- Henc_eq.
    replace (length inner + 16 - 16)%nat with (length ct0) by lia.
    apply skipn_app_exact_z; reflexivity. }
  pose proof (abort_zeroizes_all_secrets receiver TLS13_ALERT_BAD_RECORD_MAC) as Hab.
  cbv zeta in Hab. destruct Hab as [Hab1 [Hab2 [_ [Hab3 [Hab4 Hab5]]]]].
  split.
  - intros tag' Htag'_l Hne.
    rewrite Hct_eq. rewrite Htag_eq in Hne.
    assert (Henc'_len : length (ct0 ++ tag') = (length inner + 16)%nat)
      by (rewrite length_app, Hct0_len, Htag'_l; reflexivity).
    assert (Hunp_none : aead_unprotect (c_app_rx_aead receiver) aad (ct0 ++ tag') = None).
    { unfold aead_unprotect, Aes256GcmSpec.tls13_record_unprotect.
      rewrite <- Haead. fold key iv seq_n.
      destruct (negb (Nat.eqb (length iv) 12) || (seq_n <? 0) ||
                (Aes256GcmSpec.tls13_max_seq <=? seq_n) ||
                negb (Nat.eqb (length aad) 5) ||
                (length (ct0 ++ tag') <? 17)%nat ||
                (Aes256GcmSpec.tls13_max_gcm_encrypted_record_bytes <? length (ct0 ++ tag'))%nat);
        [reflexivity |].
      destruct (negb (Aes256GcmSpec.bytes_eqb aad (Aes256GcmSpec.tls13_aad (length (ct0 ++ tag')))));
        [reflexivity |].
      rewrite Henc'_len.
      replace (length inner + 16 - 16)%nat with (length ct0) by lia.
      rewrite firstn_app_exact_z by reflexivity.
      rewrite skipn_app_exact_z by reflexivity.
      fold nonce.
      rewrite (Aes256GcmSpec.gcm_open_rejects_forged_tag key nonce aad ct0 tag').
      - reflexivity.
      - fold rks Hval j0. rewrite <- Haad_eq. fold tag0. exact Hne. }
    unfold app_recv.
    rewrite Hsr, Har. cbn [Z.eqb andb negb].
    assert (Hge17 : (length (ct0 ++ tag') <? 17)%nat = false) by (apply Nat.ltb_ge; lia).
    assert (Hle4113 : (4113 <? length (ct0 ++ tag'))%nat = false) by (apply Nat.ltb_ge; lia).
    rewrite Hge17, Hle4113.
    rewrite <- Haead. fold seq_n. rewrite Hseq, Haead, Hunp_none.
    split; [reflexivity | split; [exact Hab1 | split; [exact Hab2 | split; [exact Hab3 | split; [exact Hab4 | exact Hab5]]]]].
  - intros aad' Hne.
    assert (Hunp_none : aead_unprotect (c_app_rx_aead receiver) aad' enc = None).
    { unfold aead_unprotect, Aes256GcmSpec.tls13_record_unprotect.
      rewrite <- Haead. fold key iv seq_n.
      destruct (negb (Nat.eqb (length iv) 12) || (seq_n <? 0) ||
                (Aes256GcmSpec.tls13_max_seq <=? seq_n) ||
                negb (Nat.eqb (length aad') 5) ||
                (length enc <? 17)%nat ||
                (Aes256GcmSpec.tls13_max_gcm_encrypted_record_bytes <? length enc)%nat);
        [reflexivity |].
      rewrite Henc_len, Haad_eq.
      destruct (Aes256GcmSpec.bytes_eqb aad' aad) eqn:Eeq.
      - apply Aes256GcmSpec.bytes_eqb_eq in Eeq. contradiction.
      - reflexivity. }
    unfold app_recv.
    rewrite Hsr, Har. cbn [Z.eqb andb negb].
    assert (Hge17 : (length enc <? 17)%nat = false) by (apply Nat.ltb_ge; lia).
    assert (Hle4113 : (4113 <? length enc)%nat = false) by (apply Nat.ltb_ge; lia).
    rewrite Hge17, Hle4113.
    rewrite <- Haead. fold seq_n. rewrite Hseq, Haead, Hunp_none.
    split; [reflexivity | split; [exact Hab1 | split; [exact Hab2 | split; [exact Hab3 | split; [exact Hab4 | exact Hab5]]]]].
Qed.

Theorem key_update_peer_agreement : forall sender receiver req sender' aad enc,
  c_state sender = TLS13_ST_CONNECTED ->
  c_state receiver = TLS13_ST_CONNECTED ->
  c_app_keys_active sender = 1 ->
  c_app_keys_active receiver = 1 ->
  ((c_role sender = TLS13_ROLE_CLIENT /\ c_role receiver = TLS13_ROLE_SERVER /\
    c_client_app_traffic_secret sender = c_client_app_traffic_secret receiver) \/
   (c_role sender = TLS13_ROLE_SERVER /\ c_role receiver = TLS13_ROLE_CLIENT /\
    c_server_app_traffic_secret sender = c_server_app_traffic_secret receiver)) ->
  c_app_tx_aead sender = c_app_rx_aead receiver ->
  c_key_updates_rx receiver < TLS13_MAX_KEY_UPDATES ->
  send_key_update sender req = (TLS13_OK, sender', aad, enc) ->
  exists receiver',
    app_recv receiver aad enc = (TLS13_OK, receiver', TLS13_CT_HANDSHAKE, [], req) /\
    c_app_tx_aead sender' = c_app_rx_aead receiver' /\
    aead_seq (c_app_tx_aead sender') = 0 /\
    aead_seq (c_app_rx_aead receiver') = 0 /\
    c_key_updates_tx sender' = c_key_updates_tx sender + 1 /\
    c_key_updates_rx receiver' = c_key_updates_rx receiver + 1 /\
    c_pending_key_update_tx sender' = 0 /\
    (req = TLS13_KEY_UPDATE_REQUESTED -> c_pending_key_update_tx receiver' = 1) /\
    (c_role sender = TLS13_ROLE_CLIENT ->
     c_client_app_traffic_secret sender' = c_client_app_traffic_secret receiver') /\
    (c_role sender = TLS13_ROLE_SERVER ->
     c_server_app_traffic_secret sender' = c_server_app_traffic_secret receiver').
Proof.
  intros sender receiver req sender' aad enc Hss Hsr Has Har Hroles Haead Hrxcap Hku.
  unfold send_key_update in Hku.
  rewrite Hss, Has in Hku. cbn [Z.eqb andb negb] in Hku.
  destruct (negb (Z.eqb (c_pending_key_update_tx sender) 0) &&
            negb (Z.eqb req TLS13_KEY_UPDATE_NOT_REQUESTED)); [discriminate |].
  destruct (encode_key_update req) as [rc_e ku_msg] eqn:Henc.
  destruct (Z.eqb rc_e TLS13_OK) eqn:Hrce;
    [| cbn [negb] in Hku; injection Hku as Hrc_eq _ _ _; apply Z.eqb_neq in Hrce; contradiction].
  apply Z.eqb_eq in Hrce; subst rc_e. cbn [negb] in Hku.
  assert (Hreq_ok : req = TLS13_KEY_UPDATE_NOT_REQUESTED \/ req = TLS13_KEY_UPDATE_REQUESTED).
  { unfold encode_key_update in Henc.
    destruct (Z.eqb req TLS13_KEY_UPDATE_NOT_REQUESTED) eqn:E0;
      [left; apply Z.eqb_eq; exact E0 |].
    destruct (Z.eqb req TLS13_KEY_UPDATE_REQUESTED) eqn:E1;
      [right; apply Z.eqb_eq; exact E1 | discriminate]. }
  assert (Hku_msg_len : length ku_msg = 5%nat).
  { destruct Hreq_ok as [-> | ->]; unfold encode_key_update in Henc; injection Henc as <-; reflexivity. }
  assert (Hdec_ku : decode_key_update ku_msg = (TLS13_OK, req)).
  { destruct (key_update_roundtrip req Hreq_ok) as [m0 [He0 Hd0]].
    rewrite He0 in Henc. injection Henc as <-. exact Hd0. }
  destruct (TLS13_MAX_KEY_UPDATES <=? c_key_updates_tx sender) eqn:Htxcap; [discriminate |].
  apply Z.leb_gt in Htxcap.
  destruct (TLS13_MAX_APP_SEQ <=? aead_seq (c_app_tx_aead sender)) eqn:Hseq; [discriminate |].
  destruct (aead_protect (c_app_tx_aead sender) ku_msg TLS13_CT_HANDSHAKE)
    as [[[a0 e0] tx_m] |] eqn:Hp; [| discriminate].
  pose proof (aead_protect_enc_len _ _ _ _ _ _ Hp) as Hel.
  destruct (proj1 key_update_advances_secret_resets_seq sender Hss Has Htxcap)
    as [s_next [nsec [tk [Hkutx [Hns [Htk _]]]]]].
  rewrite Hkutx in Hku. cbn [Z.eqb negb] in Hku.
  injection Hku as <- <- <-.
  unfold app_recv.
  rewrite Hsr, Har. cbn [Z.eqb andb negb].
  rewrite Hel, Hku_msg_len. cbn [Nat.ltb].
  rewrite <- Haead, Hseq.
  rewrite (aead_unprotect_protect_roundtrip _ _ _ _ _ _ Hp).
  cbn [Z.eqb]. rewrite Hdec_ku. cbn [Z.eqb negb].
  unfold key_update_tx in Hkutx.
  rewrite Hss, Has in Hkutx. cbn [Z.eqb andb negb] in Hkutx.
  rewrite (proj2 (Z.leb_gt _ _) Htxcap) in Hkutx.
  unfold key_update_rx, conn_with_app_rx; simpl_conn.
  rewrite Hsr, Har. cbn [Z.eqb andb negb].
  rewrite (proj2 (Z.leb_gt _ _) Hrxcap).
  destruct Hroles as [[Hrs [Hrr Hsec]] | [Hrs [Hrr Hsec]]].
  - rewrite Hrs in Hkutx, Hns |- *. rewrite Hrr.
    change (Z.eqb TLS13_ROLE_CLIENT TLS13_ROLE_CLIENT) with true in Hkutx, Hns |- *.
    change (Z.eqb TLS13_ROLE_SERVER TLS13_ROLE_CLIENT) with false.
    cbv iota in Hkutx, Hns |- *.
    rewrite Hns, Htk in Hkutx. injection Hkutx as <-.
    rewrite <- Hsec, Hns, Htk. cbv iota. cbn [Z.eqb negb].
    destruct (Z.eqb req TLS13_KEY_UPDATE_REQUESTED) eqn:Hreq1;
      unfold conn_with_pending_ku; eexists; simpl_conn;
      repeat (match goal with | |- _ /\ _ => split | |- _ -> _ => intro end);
      try reflexivity; try discriminate;
      try (match goal with | H : req = TLS13_KEY_UPDATE_REQUESTED |- _ => rewrite H in Hreq1; discriminate end).
  - rewrite Hrs in Hkutx, Hns |- *. rewrite Hrr.
    change (Z.eqb TLS13_ROLE_SERVER TLS13_ROLE_CLIENT) with false in Hkutx, Hns |- *.
    change (Z.eqb TLS13_ROLE_CLIENT TLS13_ROLE_CLIENT) with true.
    cbv iota in Hkutx, Hns |- *.
    rewrite Hns, Htk in Hkutx. injection Hkutx as <-.
    rewrite <- Hsec, Hns, Htk. cbv iota. cbn [Z.eqb negb].
    destruct (Z.eqb req TLS13_KEY_UPDATE_REQUESTED) eqn:Hreq1;
      unfold conn_with_pending_ku; eexists; simpl_conn;
      repeat (match goal with | |- _ /\ _ => split | |- _ -> _ => intro end);
      try reflexivity; try discriminate;
      try (match goal with | H : req = TLS13_KEY_UPDATE_REQUESTED |- _ => rewrite H in Hreq1; discriminate end).
Qed.

Theorem close_notify_peer_shutdown : forall sender receiver sender' aad enc,
  c_state sender = TLS13_ST_CONNECTED ->
  c_state receiver = TLS13_ST_CONNECTED ->
  c_app_keys_active sender = 1 ->
  c_app_keys_active receiver = 1 ->
  c_app_tx_aead sender = c_app_rx_aead receiver ->
  send_close_notify sender = (TLS13_OK, sender', aad, enc) ->
  exists receiver',
    app_recv receiver aad enc =
      (TLS13_OK, receiver', TLS13_CT_ALERT,
       encode_alert TLS13_ALERT_WARNING TLS13_ALERT_CLOSE_NOTIFY, 0) /\
    c_state sender' = TLS13_ST_CLOSED /\
    c_state receiver' = TLS13_ST_CLOSED /\
    c_last_alert receiver' = TLS13_ALERT_CLOSE_NOTIFY /\
    app_keys_scrubbed sender' /\
    app_keys_scrubbed receiver'.
Proof.
  intros sender receiver sender' aad enc Hss Hsr Has Har Haead Hcn.
  unfold send_close_notify in Hcn.
  rewrite Hss, Has in Hcn. cbn [Z.eqb andb negb] in Hcn.
  destruct (TLS13_MAX_APP_SEQ <=? aead_seq (c_app_tx_aead sender)) eqn:Hseq; [discriminate |].
  destruct (aead_protect (c_app_tx_aead sender)
              (encode_alert TLS13_ALERT_WARNING TLS13_ALERT_CLOSE_NOTIFY) TLS13_CT_ALERT)
    as [[[a0 e0] tx'] |] eqn:Hp; [| discriminate].
  pose proof (aead_protect_enc_len _ _ _ _ _ _ Hp) as Hel.
  injection Hcn as <- <- <-.
  unfold app_recv.
  rewrite Hsr, Har. cbn [Z.eqb andb negb].
  rewrite Hel. unfold encode_alert; simpl (length _). cbn [Nat.ltb].
  rewrite <- Haead, Hseq.
  rewrite (aead_unprotect_protect_roundtrip _ _ _ _ _ _ Hp).
  cbn [Z.eqb decode_alert encode_alert length Nat.eqb negb nth andb orb].
  eexists.
  pose proof (close_zeroizes_all_secrets sender) as Hcs0.
  cbv zeta in Hcs0. destruct Hcs0 as [H1 [_ [_ [_ [_ H4]]]]].
  pose proof (close_zeroizes_all_secrets (conn_with_alert (conn_with_app_rx receiver tx') TLS13_ALERT_CLOSE_NOTIFY)) as Hcr0.
  cbv zeta in Hcr0. destruct Hcr0 as [H5 [H5a [_ [_ [_ H8]]]]].
  simpl in H5a.
  split; [reflexivity | split; [exact H1 | split; [exact H5 | split; [exact H5a | split; [exact H4 | exact H8]]]]].
Qed.

(* ========================================================================= *)
(* 3. Ground vm_compute KAT Theorems (Matching RFC8446_CNSA2_MANIFEST.json)  *)
(* ========================================================================= *)

(* 3.1 wc_03_ee_cr_finished_ku_codecs *)
Definition kat_wc03_vd : list Z :=
  [ 0x1e; 0x36; 0xc1; 0xa8; 0xe6; 0x13; 0xdd; 0x23; 0xec; 0x3a; 0xfd; 0xcc; 0x0d; 0x60; 0x4d; 0x8b;
    0xaf; 0xbb; 0xf8; 0xaf; 0xd8; 0x59; 0xc2; 0xc0; 0x68; 0xa3; 0x12; 0x48; 0x0b; 0x6d; 0x7e; 0x50;
    0x9a; 0x9b; 0x11; 0xa4; 0x77; 0x01; 0x28; 0x96; 0x38; 0xa5; 0xe7; 0xf8; 0xe6; 0x61; 0x6b; 0xfc ].

Theorem kat_wc_03_small_wire_codecs :
  encode_encrypted_extensions = [ 0x08; 0x00; 0x00; 0x02; 0x00; 0x00 ] /\
  encode_certificate_request =
    [ 0x0d; 0x00; 0x00; 0x0b; 0x00; 0x00; 0x08; 0x00; 0x0d; 0x00; 0x04; 0x00; 0x02; 0x09; 0x06 ] /\
  encode_finished kat_wc03_vd = [ 0x14; 0x00; 0x00; 0x30 ] ++ kat_wc03_vd /\
  encode_key_update TLS13_KEY_UPDATE_NOT_REQUESTED = (TLS13_OK, [ 0x18; 0x00; 0x00; 0x01; 0x00 ]) /\
  encode_key_update TLS13_KEY_UPDATE_REQUESTED = (TLS13_OK, [ 0x18; 0x00; 0x00; 0x01; 0x01 ]) /\
  encode_alert TLS13_ALERT_WARNING TLS13_ALERT_CLOSE_NOTIFY = [ 0x01; 0x00 ] /\
  decode_encrypted_extensions encode_encrypted_extensions = TLS13_OK /\
  decode_certificate_request encode_certificate_request = TLS13_OK /\
  decode_finished (encode_finished kat_wc03_vd) = (TLS13_OK, kat_wc03_vd) /\
  decode_key_update [ 0x18; 0x00; 0x00; 0x01; 0x00 ] = (TLS13_OK, 0) /\
  decode_key_update [ 0x18; 0x00; 0x00; 0x01; 0x01 ] = (TLS13_OK, 1) /\
  decode_alert [ 0x01; 0x00 ] = (TLS13_OK, TLS13_ALERT_WARNING, TLS13_ALERT_CLOSE_NOTIFY).
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* 3.2 wc_06_cv_input_server_vs_client *)
Definition kat_wc06_th : list Z :=
  [ 0xab; 0x1c; 0x7a; 0x29; 0x03; 0x0e; 0x60; 0x86; 0xa4; 0xc8; 0x1f; 0xf8; 0xfd; 0x86; 0xf1; 0xc1;
    0x14; 0x9d; 0x48; 0xd1; 0x71; 0x3e; 0xf2; 0x75; 0xf0; 0x02; 0x65; 0xa4; 0x3d; 0x52; 0x49; 0xb4;
    0xba; 0xe3; 0x24; 0x17; 0xe8; 0xd4; 0xf9; 0xc5; 0xdb; 0x9b; 0x1d; 0xd1; 0xae; 0xfe; 0xb8; 0xeb ].

Theorem kat_wc_06_cv_inputs :
  build_cv_input true kat_wc06_th =
    repeat 0x20 64%nat ++ tls13_cv_server_context ++ [0x00] ++ kat_wc06_th /\
  build_cv_input false kat_wc06_th =
    repeat 0x20 64%nat ++ tls13_cv_client_context ++ [0x00] ++ kat_wc06_th /\
  length (build_cv_input true kat_wc06_th) = 146%nat /\
  length (build_cv_input false kat_wc06_th) = 146%nat /\
  list_z_eqb (build_cv_input true kat_wc06_th) (build_cv_input false kat_wc06_th) = false.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* 3.3 fku_01_acvp_sha384_kdf_tg6_tc126 (Finished keys + verify_data) *)
Definition kat_fku01_srv_fk : list Z :=
  [ 0x02; 0x45; 0xce; 0x41; 0x2e; 0x05; 0x35; 0x69; 0x88; 0x10; 0x40; 0x54; 0x65; 0x01; 0x1b; 0x44;
    0xd7; 0xcd; 0xfd; 0x87; 0x8c; 0xc2; 0x85; 0x50; 0x2b; 0xf6; 0x49; 0x81; 0x18; 0xdb; 0x41; 0xb0;
    0x37; 0x9a; 0x6c; 0x57; 0x12; 0x5f; 0x6d; 0x7c; 0xc5; 0x99; 0x43; 0x78; 0x8c; 0x31; 0x92; 0xfe ].

Definition kat_fku01_srv_vd : list Z :=
  [ 0x6b; 0xff; 0x7b; 0x9a; 0x5a; 0xab; 0xd4; 0x77; 0xc6; 0xb1; 0xc3; 0x5a; 0x90; 0x25; 0x2b; 0x15;
    0x77; 0xb9; 0x15; 0x68; 0x87; 0xc7; 0xa3; 0x67; 0xe4; 0xee; 0x8a; 0x65; 0xc5; 0xa7; 0x7f; 0xfa;
    0x95; 0xb2; 0x8a; 0xb2; 0x7f; 0xa0; 0xe0; 0xba; 0x25; 0x5c; 0x5e; 0xdb; 0x1b; 0xef; 0x51; 0x73 ].

Definition kat_fku01_cli_fk : list Z :=
  [ 0x83; 0xef; 0xcd; 0xbc; 0x65; 0x3a; 0x9f; 0x6d; 0x05; 0x58; 0x39; 0xdf; 0xc8; 0xdc; 0xad; 0xff;
    0x1a; 0x81; 0xc8; 0x6f; 0x5a; 0x99; 0x56; 0x74; 0xa7; 0xe9; 0xcd; 0xd3; 0x49; 0x70; 0xdc; 0x1e;
    0x44; 0x58; 0xc7; 0x0d; 0xea; 0x20; 0x2c; 0xf2; 0x8c; 0xff; 0x9d; 0x27; 0x37; 0xc6; 0xf1; 0x61 ].

Definition kat_fku01_cli_vd : list Z :=
  [ 0x26; 0x6b; 0x07; 0x20; 0xd4; 0x63; 0xab; 0xb7; 0x49; 0x71; 0xd9; 0x57; 0x96; 0xd1; 0xa2; 0x12;
    0x5e; 0x36; 0xc4; 0x30; 0x48; 0xe5; 0x2b; 0xc5; 0xba; 0x0b; 0x23; 0x83; 0x90; 0x51; 0x07; 0xab;
    0xc4; 0x59; 0x27; 0x4a; 0x08; 0xf8; 0xbb; 0xe8; 0x69; 0xfd; 0xf0; 0xf7; 0xf8; 0x33; 0xb3; 0xb6 ].

Theorem kat_fku_01_acvp_tg6_tc126_finished :
  derive_finished_key Tls13HkdfSpec.acvp_tls13_sha384_tg6_tc126_s_hs = Some kat_fku01_srv_fk /\
  compute_finished Tls13HkdfSpec.acvp_tls13_sha384_tg6_tc126_s_hs
                   Tls13HkdfSpec.acvp_tls13_sha384_tg6_tc126_ch_sh_hash = Some kat_fku01_srv_vd /\
  derive_finished_key Tls13HkdfSpec.acvp_tls13_sha384_tg6_tc126_c_hs = Some kat_fku01_cli_fk /\
  compute_finished Tls13HkdfSpec.acvp_tls13_sha384_tg6_tc126_c_hs
                   Tls13HkdfSpec.acvp_tls13_sha384_tg6_tc126_sf_hash = Some kat_fku01_cli_vd.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* 3.4 fku_02_acvp_sha384_kdf_tg7_tc151 (Finished keys + verify_data) *)
Definition kat_fku02_srv_fk : list Z :=
  [ 0x3b; 0xff; 0x09; 0xfe; 0x90; 0xb2; 0x11; 0x8e; 0x82; 0x0e; 0xae; 0xa5; 0xde; 0x18; 0xea; 0x84;
    0xcd; 0x07; 0x69; 0x35; 0x82; 0xdd; 0xbb; 0xa9; 0x98; 0x11; 0xdb; 0xe5; 0x3e; 0xd3; 0x78; 0xe8;
    0x3b; 0xf4; 0xfb; 0x6f; 0x96; 0x45; 0xf6; 0x03; 0x94; 0xdc; 0x4d; 0x7d; 0x7b; 0x01; 0x21; 0xaf ].

Definition kat_fku02_srv_vd : list Z :=
  [ 0x24; 0x8e; 0x17; 0xfb; 0xe3; 0x26; 0x14; 0x7f; 0xc5; 0x72; 0xe8; 0x90; 0xe6; 0xd8; 0x2f; 0x02;
    0xe4; 0x05; 0x62; 0x70; 0x37; 0x28; 0x72; 0x81; 0xbd; 0x47; 0x86; 0x20; 0xeb; 0x16; 0xe3; 0x00;
    0x81; 0xe7; 0x20; 0x8c; 0x9d; 0x55; 0xc8; 0x6b; 0xcd; 0x2e; 0x57; 0x9e; 0x6d; 0x79; 0x18; 0x79 ].

Definition kat_fku02_cli_fk : list Z :=
  [ 0x95; 0x16; 0x0e; 0xd5; 0x11; 0x0a; 0xe0; 0xff; 0xbe; 0x04; 0xaf; 0x6d; 0x29; 0x23; 0xc5; 0xb3;
    0xe8; 0xea; 0x75; 0xe6; 0xca; 0x9c; 0xbd; 0x99; 0x53; 0x16; 0x1e; 0xab; 0xbe; 0x06; 0x74; 0x9d;
    0xc2; 0xe2; 0x17; 0x9a; 0x25; 0xac; 0xe8; 0x79; 0x4e; 0xdb; 0xc8; 0xac; 0xed; 0xbd; 0xa7; 0xee ].

Definition kat_fku02_cli_vd : list Z :=
  [ 0x54; 0xba; 0x36; 0x9c; 0x5d; 0x5b; 0x20; 0x53; 0x9e; 0x7b; 0x9c; 0xcf; 0xca; 0x69; 0xa1; 0x8d;
    0x1b; 0xb7; 0x86; 0xfb; 0x2b; 0x0a; 0xb7; 0xd2; 0x9e; 0x72; 0x01; 0x36; 0x15; 0x98; 0xb2; 0x86;
    0xcf; 0x52; 0xfa; 0xdc; 0x33; 0x02; 0xf3; 0x29; 0x18; 0xb4; 0xaf; 0x51; 0x3f; 0xfa; 0x70; 0xe6 ].

Theorem kat_fku_02_acvp_tg7_tc151_finished :
  derive_finished_key Tls13HkdfSpec.acvp_tls13_sha384_tg7_tc151_s_hs = Some kat_fku02_srv_fk /\
  compute_finished Tls13HkdfSpec.acvp_tls13_sha384_tg7_tc151_s_hs
                   Tls13HkdfSpec.acvp_tls13_sha384_tg7_tc151_ch_sh_hash = Some kat_fku02_srv_vd /\
  derive_finished_key Tls13HkdfSpec.acvp_tls13_sha384_tg7_tc151_c_hs = Some kat_fku02_cli_fk /\
  compute_finished Tls13HkdfSpec.acvp_tls13_sha384_tg7_tc151_c_hs
                   Tls13HkdfSpec.acvp_tls13_sha384_tg7_tc151_sf_hash = Some kat_fku02_cli_vd.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* 3.5 fku_03_traffic_upd_ratchet_3step *)
Definition kat_fku03_s1 : list Z :=
  [ 0x1b; 0x26; 0xd6; 0x61; 0xc4; 0x65; 0x13; 0x25; 0x41; 0xbc; 0x31; 0xbd; 0x06; 0x3c; 0xd1; 0xaa;
    0xf6; 0x66; 0x8f; 0x00; 0xe4; 0xa9; 0x36; 0xcc; 0x8a; 0x98; 0x40; 0xa4; 0x9a; 0xa9; 0xb0; 0xcc;
    0xd9; 0xbd; 0x05; 0xec; 0x9a; 0x36; 0x70; 0x78; 0x1e; 0xab; 0x31; 0x02; 0x15; 0x45; 0x64; 0xa9 ].

Definition kat_fku03_k1 : list Z :=
  [ 0xc8; 0xe5; 0x60; 0xa7; 0x63; 0x25; 0x4f; 0xae; 0x6e; 0x95; 0x59; 0xe0; 0x68; 0xbd; 0x10; 0xbc;
    0x8b; 0xbb; 0x07; 0xae; 0xb3; 0xe4; 0x2c; 0x10; 0x2d; 0x6c; 0x79; 0x1e; 0x56; 0xb5; 0x30; 0x59 ].

Definition kat_fku03_iv1 : list Z :=
  [ 0xd2; 0x20; 0x86; 0x07; 0x65; 0x6f; 0x37; 0xdc; 0xba; 0xa0; 0x4a; 0xf8 ].

Definition kat_fku03_s2 : list Z :=
  [ 0xd7; 0xb6; 0xd9; 0x0c; 0x02; 0x75; 0x30; 0x52; 0x0b; 0xd4; 0xc7; 0x21; 0xd6; 0x70; 0xfb; 0xe4;
    0x7d; 0xfb; 0xf6; 0x08; 0x1f; 0xa2; 0x11; 0x66; 0xba; 0xb0; 0xeb; 0x47; 0x53; 0xb4; 0x63; 0xe6;
    0x75; 0x5c; 0xbb; 0x76; 0xc9; 0x5d; 0x23; 0xce; 0xb3; 0x6e; 0x7a; 0x4b; 0xde; 0xd7; 0x71; 0x6c ].

Definition kat_fku03_k2 : list Z :=
  [ 0xcd; 0x43; 0x05; 0x95; 0xec; 0x68; 0x95; 0xf8; 0x75; 0x98; 0x5b; 0x83; 0xf9; 0x38; 0xad; 0x91;
    0x75; 0x25; 0x25; 0xa1; 0xaa; 0x79; 0x2d; 0x3d; 0x5c; 0x55; 0xa0; 0xcc; 0xee; 0x74; 0xab; 0xe6 ].

Definition kat_fku03_iv2 : list Z :=
  [ 0x4c; 0x5d; 0xaa; 0x3d; 0x68; 0x23; 0x0d; 0x60; 0x76; 0xf6; 0x2c; 0xf7 ].

Definition kat_fku03_s3 : list Z :=
  [ 0x9c; 0x26; 0xdb; 0x96; 0xb2; 0x91; 0x6c; 0x24; 0xe9; 0xcc; 0x07; 0x71; 0xaa; 0xf9; 0x5c; 0x70;
    0x26; 0x41; 0x0b; 0xf3; 0x95; 0x16; 0xa1; 0x21; 0x4a; 0x98; 0x1c; 0x5b; 0x83; 0x87; 0xf8; 0x6d;
    0x7c; 0xb7; 0x02; 0x38; 0x57; 0x23; 0x7b; 0x53; 0xdb; 0x9f; 0xfd; 0xbb; 0xd1; 0xe6; 0x4b; 0xff ].

Definition kat_fku03_k3 : list Z :=
  [ 0x48; 0x66; 0x78; 0xc2; 0x45; 0xa7; 0xb6; 0x43; 0xaa; 0x6a; 0x97; 0xe0; 0x3a; 0x29; 0x59; 0xec;
    0xc8; 0x07; 0x29; 0xef; 0xc7; 0x9c; 0xd9; 0xad; 0xd8; 0x32; 0xdf; 0xb6; 0x64; 0xa9; 0xe5; 0x1c ].

Definition kat_fku03_iv3 : list Z :=
  [ 0xfa; 0x49; 0x62; 0x03; 0xbf; 0x30; 0x1d; 0x3c; 0x57; 0x5f; 0xb6; 0xbe ].

Theorem kat_fku_03_traffic_upd_3step :
  derive_next_traffic_secret Tls13HkdfSpec.kat_tls13_client_app_traffic_secret_0 = Some kat_fku03_s1 /\
  Tls13HkdfSpec.tls13_derive_traffic_keys kat_fku03_s1 =
    Some (Tls13HkdfSpec.mkTls13TrafficKeys kat_fku03_k1 kat_fku03_iv1) /\
  derive_next_traffic_secret kat_fku03_s1 = Some kat_fku03_s2 /\
  Tls13HkdfSpec.tls13_derive_traffic_keys kat_fku03_s2 =
    Some (Tls13HkdfSpec.mkTls13TrafficKeys kat_fku03_k2 kat_fku03_iv2) /\
  derive_next_traffic_secret kat_fku03_s2 = Some kat_fku03_s3 /\
  Tls13HkdfSpec.tls13_derive_traffic_keys kat_fku03_s3 =
    Some (Tls13HkdfSpec.mkTls13TrafficKeys kat_fku03_k3 kat_fku03_iv3).
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* 3.6 Shared Connected Pair Builder from sa_01 master_secret & sf_transcript_hash *)
Definition kat_sa01_sf_hash : list Z :=
  [ 0x0e; 0x26; 0xe0; 0x7e; 0x68; 0x8b; 0x86; 0xba; 0x57; 0x47; 0xdc; 0xa0; 0xf5; 0x20; 0x68; 0x83;
    0xdd; 0x45; 0x55; 0xf0; 0x01; 0xb4; 0x5b; 0xb1; 0xfe; 0xb7; 0xeb; 0x34; 0x28; 0x93; 0xcb; 0x5b;
    0x1e; 0xa7; 0xf9; 0x61; 0xbd; 0x83; 0x5c; 0x7f; 0xb4; 0x1d; 0x36; 0x7a; 0xde; 0xda; 0x96; 0x83 ].

Definition kat_sa01_master_secret : list Z := Tls13HkdfSpec.kat_tls13_master_secret.

Definition kat_sa01_client_app_secret : list Z :=
  match Tls13HkdfSpec.tls13_derive_secret kat_sa01_master_secret
          Tls13HkdfSpec.tls13_label_c_ap_traffic kat_sa01_sf_hash with
  | Some s => s | None => repeat 0 48%nat
  end.

Definition kat_sa01_server_app_secret : list Z :=
  match Tls13HkdfSpec.tls13_derive_secret kat_sa01_master_secret
          Tls13HkdfSpec.tls13_label_s_ap_traffic kat_sa01_sf_hash with
  | Some s => s | None => repeat 0 48%nat
  end.

Definition kat_sa01_client_app_key : list Z :=
  [ 0xa1; 0xa1; 0x9c; 0xda; 0xe1; 0x59; 0xc5; 0xbb; 0x2a; 0x74; 0xbb; 0x02; 0xbf; 0xd1; 0xe8; 0x9c;
    0x42; 0xd9; 0x07; 0x57; 0x4c; 0x80; 0xf9; 0x89; 0xa9; 0x4a; 0x86; 0x63; 0xa5; 0x01; 0x1a; 0x8e ].

Definition kat_sa01_client_app_iv : list Z :=
  [ 0xcd; 0x5c; 0x1b; 0xfb; 0xc4; 0xe2; 0x50; 0x54; 0x1c; 0x7f; 0xf3; 0x86 ].

Definition kat_sa01_server_app_key : list Z :=
  [ 0xd7; 0xe5; 0xd8; 0xa3; 0xc8; 0x3b; 0xa5; 0x9d; 0xa7; 0xbe; 0xac; 0xac; 0x19; 0x0b; 0x94; 0xaf;
    0xf7; 0x41; 0x94; 0xd9; 0x27; 0x40; 0x72; 0x18; 0xc0; 0xa4; 0xc2; 0x85; 0xe2; 0x20; 0x24; 0xd7 ].

Definition kat_sa01_server_app_iv : list Z :=
  [ 0xe7; 0x6b; 0x15; 0xdb; 0x8e; 0x88; 0xbc; 0x44; 0xc6; 0xca; 0x39; 0x3e ].

Definition kat_make_connected (role : Z) : tls13_conn :=
  let c_aead := mkAeadCtx kat_sa01_client_app_key kat_sa01_client_app_iv 0 in
  let s_aead := mkAeadCtx kat_sa01_server_app_key kat_sa01_server_app_iv 0 in
  let tx := if Z.eqb role TLS13_ROLE_CLIENT then c_aead else s_aead in
  let rx := if Z.eqb role TLS13_ROLE_CLIENT then s_aead else c_aead in
  mkTls13Conn
    role TLS13_ST_CONNECTED 0 0 1 1 1 0 1 0 0 0 0 0 0
    [] (repeat 0 32%nat) (repeat 0 32%nat)
    (repeat 0 2592%nat) (repeat 0 2592%nat)
    (repeat 0 48%nat) (repeat 0 3168%nat)
    (repeat 0 48%nat) (repeat 0 48%nat) (repeat 0 48%nat)
    aead_ctx_zero aead_ctx_zero
    (repeat 0 48%nat) kat_sa01_client_app_secret kat_sa01_server_app_secret
    tx rx (repeat 0 48%nat).

(* 3.7 sa_02_bidirectional_app_data *)
Definition kat_sa02_c2s_pt0 : list Z :=
  [ 0x43; 0x4e; 0x53; 0x41; 0x32; 0x2d; 0x54; 0x4c; 0x53; 0x31; 0x33; 0x2d;
    0x43; 0x4c; 0x49; 0x45; 0x4e; 0x54; 0x2d; 0x41; 0x50; 0x50; 0x2d; 0x30 ].

Definition kat_sa02_c2s_aad0 : list Z := [ 0x17; 0x03; 0x03; 0x00; 0x29 ].

Definition kat_sa02_c2s_enc0 : list Z :=
  [ 0x88; 0xfa; 0x9f; 0x8a; 0xa4; 0x6c; 0x8d; 0x71; 0x36; 0xcf; 0x2b; 0xa3; 0xa8; 0x8e; 0x07; 0x85;
    0x56; 0x27; 0x4e; 0x4c; 0xae; 0x61; 0xe5; 0x35; 0x63; 0x61; 0xe1; 0xda; 0x0f; 0xec; 0xce; 0x7f;
    0x76; 0x68; 0x4e; 0xf2; 0x32; 0x4e; 0xfb; 0x9b; 0x45 ].

Definition kat_sa02_s2c_pt0 : list Z :=
  [ 0x43; 0x4e; 0x53; 0x41; 0x32; 0x2d; 0x54; 0x4c; 0x53; 0x31; 0x33; 0x2d;
    0x53; 0x45; 0x52; 0x56; 0x45; 0x52; 0x2d; 0x41; 0x50; 0x50; 0x2d; 0x30 ].

Definition kat_sa02_s2c_enc0 : list Z :=
  [ 0x9e; 0xac; 0x76; 0xad; 0x6d; 0x1a; 0xf1; 0x73; 0xc7; 0x45; 0x82; 0xab; 0xfa; 0x97; 0x0d; 0x9f;
    0xee; 0x49; 0xa2; 0x63; 0xfb; 0x47; 0x1d; 0xfb; 0x49; 0x7a; 0xf3; 0x98; 0x71; 0x3d; 0xf1; 0x87;
    0x01; 0xeb; 0x1a; 0x2b; 0xfa; 0x85; 0x3c; 0x5c; 0x64 ].

Theorem kat_sa_02_bidirectional_app_data :
  let c0 := kat_make_connected TLS13_ROLE_CLIENT in
  let s0 := kat_make_connected TLS13_ROLE_SERVER in
  let '(rc_tx1, c1, aad1, enc1) := app_send c0 kat_sa02_c2s_pt0 in
  let '(rc_rx1, s1, ct1, pt1, _) := app_recv s0 aad1 enc1 in
  let '(rc_tx2, s2, aad2, enc2) := app_send s1 kat_sa02_s2c_pt0 in
  let '(rc_rx2, c2, ct2, pt2, _) := app_recv c1 aad2 enc2 in
  rc_tx1 = TLS13_OK /\ aad1 = kat_sa02_c2s_aad0 /\ enc1 = kat_sa02_c2s_enc0 /\
  rc_rx1 = TLS13_OK /\ ct1 = TLS13_CT_APPLICATION_DATA /\ pt1 = kat_sa02_c2s_pt0 /\
  aead_seq (c_app_tx_aead c1) = 1 /\ aead_seq (c_app_rx_aead s1) = 1 /\
  rc_tx2 = TLS13_OK /\ aad2 = kat_sa02_c2s_aad0 /\ enc2 = kat_sa02_s2c_enc0 /\
  rc_rx2 = TLS13_OK /\ ct2 = TLS13_CT_APPLICATION_DATA /\ pt2 = kat_sa02_s2c_pt0 /\
  aead_seq (c_app_tx_aead s2) = 1 /\ aead_seq (c_app_rx_aead c2) = 1.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(* 3.8 sa_03_key_update_and_post_update_app_data *)
Definition kat_sa03_pre_pt : list Z :=
  [ 0x50; 0x52; 0x45; 0x2d; 0x4b; 0x45; 0x59; 0x2d; 0x55; 0x50;
    0x44; 0x41; 0x54; 0x45; 0x2d; 0x52; 0x45; 0x43; 0x4f; 0x52; 0x44 ].

Definition kat_sa03_ku_aad : list Z := [ 0x17; 0x03; 0x03; 0x00; 0x16 ].

Definition kat_sa03_c2s_ku_enc : list Z :=
  [ 0x80; 0xd5; 0x8e; 0xa6; 0xaf; 0x3a; 0x7f; 0x78; 0x8a; 0x08; 0x17;
    0x46; 0x76; 0x05; 0xbf; 0xf7; 0x64; 0x1f; 0x21; 0x00; 0x35; 0x96 ].

Definition kat_sa03_s2c_ku_enc : list Z :=
  [ 0xc5; 0xe2; 0x25; 0xed; 0x5f; 0x21; 0xdb; 0xe9; 0x7f; 0xf4; 0x63;
    0x76; 0x32; 0x49; 0x4f; 0x06; 0x8e; 0xa7; 0xc7; 0x8b; 0xaa; 0xea ].

Definition kat_sa03_post_c2s_pt : list Z :=
  [ 0x50; 0x4f; 0x53; 0x54; 0x2d; 0x4b; 0x45; 0x59; 0x2d; 0x55; 0x50; 0x44; 0x41;
    0x54; 0x45; 0x2d; 0x43; 0x4c; 0x49; 0x45; 0x4e; 0x54; 0x2d; 0x47; 0x45; 0x4e; 0x31 ].

Definition kat_sa03_post_c2s_enc : list Z :=
  [ 0x2f; 0xc5; 0x67; 0xba; 0x28; 0x40; 0xd1; 0x76; 0x09; 0xa8; 0x25; 0x6e; 0x29; 0x42; 0x90; 0x42;
    0x6b; 0x28; 0x93; 0xe9; 0xd5; 0x37; 0x5f; 0x7f; 0xf3; 0x32; 0x99; 0x91; 0xd7; 0x24; 0x1f; 0x9d;
    0x62; 0xfe; 0xcc; 0x4a; 0xca; 0xe5; 0xc5; 0x0b; 0x54; 0x76; 0x3b; 0xfe ].

Theorem kat_sa_03_key_update_gen1_exchange :
  let c0 := kat_make_connected TLS13_ROLE_CLIENT in
  let s0 := kat_make_connected TLS13_ROLE_SERVER in
  let '(_, c1, aad0, enc0) := app_send c0 kat_sa03_pre_pt in
  let '(_, s1, _, _, _) := app_recv s0 aad0 enc0 in
  let '(rc_ku1, c2, aad_ku1, enc_ku1) := send_key_update c1 TLS13_KEY_UPDATE_REQUESTED in
  let '(rc_rx1, s2, ct1, _, req1) := app_recv s1 aad_ku1 enc_ku1 in
  let '(rc_blocked, _, _, _) := app_send s2 kat_sa03_pre_pt in
  let '(rc_ku2, s3, aad_ku2, enc_ku2) := send_key_update s2 TLS13_KEY_UPDATE_NOT_REQUESTED in
  let '(rc_rx2, c3, ct2, _, req2) := app_recv c2 aad_ku2 enc_ku2 in
  let '(rc_pc, c4, aad_pc, enc_pc) := app_send c3 kat_sa03_post_c2s_pt in
  let '(rc_pr, s4, ct_pr, pt_pr, _) := app_recv s3 aad_pc enc_pc in
  rc_ku1 = TLS13_OK /\ aad_ku1 = kat_sa03_ku_aad /\ enc_ku1 = kat_sa03_c2s_ku_enc /\
  rc_rx1 = TLS13_OK /\ ct1 = TLS13_CT_HANDSHAKE /\ req1 = TLS13_KEY_UPDATE_REQUESTED /\
  c_pending_key_update_tx s2 = 1 /\ rc_blocked = TLS13_ERR_STATE /\
  aead_seq (c_app_tx_aead c2) = 0 /\ aead_seq (c_app_rx_aead s2) = 0 /\
  rc_ku2 = TLS13_OK /\ c_pending_key_update_tx s3 = 0 /\
  aad_ku2 = kat_sa03_ku_aad /\ enc_ku2 = kat_sa03_s2c_ku_enc /\
  rc_rx2 = TLS13_OK /\ ct2 = TLS13_CT_HANDSHAKE /\ req2 = TLS13_KEY_UPDATE_NOT_REQUESTED /\
  rc_pc = TLS13_OK /\ enc_pc = kat_sa03_post_c2s_enc /\
  rc_pr = TLS13_OK /\ ct_pr = TLS13_CT_APPLICATION_DATA /\ pt_pr = kat_sa03_post_c2s_pt /\
  c_key_updates_tx c4 = 1 /\ c_key_updates_rx s4 = 1.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(* 3.9 sa_04_close_notify_clean_shutdown *)
Definition kat_sa04_cn_aad : list Z := [ 0x17; 0x03; 0x03; 0x00; 0x13 ].

Definition kat_sa04_cn_enc : list Z :=
  [ 0xca; 0xb4; 0xd9; 0x77; 0x48; 0x14; 0xac; 0x50; 0xa7; 0xd1;
    0xad; 0xb7; 0x8b; 0x63; 0xb8; 0xe4; 0x2f; 0x77; 0x2a ].

Theorem kat_sa_04_close_notify_shutdown :
  let c0 := kat_make_connected TLS13_ROLE_CLIENT in
  let s0 := kat_make_connected TLS13_ROLE_SERVER in
  let '(rc_cn, c1, aad_cn, enc_cn) := send_close_notify c0 in
  let '(rc_rx, s1, ct_rx, pl_rx, _) := app_recv s0 aad_cn enc_cn in
  let '(rc_after_c, _, _, _) := app_send c1 [ 0x41 ] in
  let '(rc_after_s, _, _, _) := app_send s1 [ 0x41 ] in
  rc_cn = TLS13_OK /\ aad_cn = kat_sa04_cn_aad /\ enc_cn = kat_sa04_cn_enc /\
  c_state c1 = TLS13_ST_CLOSED /\ c_app_keys_active c1 = 0 /\
  rc_rx = TLS13_OK /\ ct_rx = TLS13_CT_ALERT /\ pl_rx = [ 0x01; 0x00 ] /\
  c_state s1 = TLS13_ST_CLOSED /\ c_app_keys_active s1 = 0 /\
  c_last_alert s1 = TLS13_ALERT_CLOSE_NOTIFY /\
  rc_after_c = TLS13_ERR_STATE /\ rc_after_s = TLS13_ERR_STATE.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.
