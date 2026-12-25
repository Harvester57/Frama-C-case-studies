(** * RFC 8446 + RFC 10024 + draft-ietf-tls-mldsa Canonical Wire Codecs (Custom Raw-Key Profile)
 *
 * Track B: Rocq 9.2 (Stdlib + Sha3KdfVerified + SecP384r1Mlkem1024Verified + Mldsa87Verified).
 * Zero admitted proofs, zero custom axioms, closed under the global context.
 *
 * Profile note: Certificate messages carry raw 2592-byte ML-DSA-87 public keys directly
 * in CertificateEntry.cert_data without an X.509/DER SPKI wrapper or RFC 7250
 * server_certificate_type / client_certificate_type extensions (a custom raw-key
 * profile inspired by RFC 7250, not RFC 7250 wire-compliant).
 *
 * Formalizes and proves:
 *   1. All locked protocol, algorithm, alert, handshake, extension, wire-size,
 *      and error-code constants (4-way synced with C99, ACSL, and Python).
 *   2. Canonical encode/decode codecs for all 9 strict CNSA 2.0 1-RTT messages:
 *      ClientHello (1745B), ServerHello (1723B), EncryptedExtensions (6B),
 *      CertificateRequest (15B), Certificate raw-key (2605B), CertificateVerify (4635B),
 *      Finished (52B), KeyUpdate (5B), and Alert (2B).
 *   3. RFC 8446 Section 4.1.3 downgrade sentinel & HRR magic random rejection,
 *      Section 4.4.3 CertificateVerify 146B signing input construction & server/client
 *      domain separation, Section 4.4.4 Finished MAC, and Section 7.2 "traffic upd"
 *      KeyUpdate secret ratchet.
 *   4. Universal round-trip and strict fail-closed rejection theorems.
 *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From Sha3KdfVerified Require Sha384Spec HmacHkdfSpec.
From SecP384r1Mlkem1024Verified Require Tls13HkdfSpec.
From Mldsa87Verified Require MldsaCodec.
Import ListNotations.

Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Locked Protocol, Wire-Size, and Error Constants (4-Way Synced)         *)
(* ========================================================================= *)

(* Versions & CNSA 2.0 Code Points *)
Definition TLS13_LEGACY_VERSION : Z := 0x0303.
Definition TLS13_VERSION : Z := 0x0304.
Definition TLS13_CNSA2_CIPHER_SUITE : Z := 0x1302.
Definition TLS13_CNSA2_GROUP_ID : Z := 0x11ED.
Definition TLS13_SIG_ALG_MLDSA87 : Z := 0x0906.

(* Record Content Types (RFC 8446 Section 5.1) *)
Definition TLS13_CT_ALERT : Z := 0x15.
Definition TLS13_CT_HANDSHAKE : Z := 0x16.
Definition TLS13_CT_APPLICATION_DATA : Z := 0x17.

(* Alert Levels & Descriptions (RFC 8446 Section 6) *)
Definition TLS13_ALERT_WARNING : Z := 1.
Definition TLS13_ALERT_FATAL : Z := 2.
Definition TLS13_ALERT_CLOSE_NOTIFY : Z := 0.
Definition TLS13_ALERT_UNEXPECTED_MESSAGE : Z := 10.
Definition TLS13_ALERT_BAD_RECORD_MAC : Z := 20.
Definition TLS13_ALERT_RECORD_OVERFLOW : Z := 22.
Definition TLS13_ALERT_ILLEGAL_PARAMETER : Z := 47.
Definition TLS13_ALERT_DECODE_ERROR : Z := 50.
Definition TLS13_ALERT_DECRYPT_ERROR : Z := 51.
Definition TLS13_ALERT_PROTOCOL_VERSION : Z := 70.

(* Handshake Message Types (RFC 8446 Section 4) *)
Definition TLS13_HS_CLIENT_HELLO : Z := 1.
Definition TLS13_HS_SERVER_HELLO : Z := 2.
Definition TLS13_HS_ENCRYPTED_EXTENSIONS : Z := 8.
Definition TLS13_HS_CERTIFICATE : Z := 11.
Definition TLS13_HS_CERTIFICATE_REQUEST : Z := 13.
Definition TLS13_HS_CERTIFICATE_VERIFY : Z := 15.
Definition TLS13_HS_FINISHED : Z := 20.
Definition TLS13_HS_KEY_UPDATE : Z := 24.

(* Extension Types (RFC 8446 Section 4.2) *)
Definition TLS13_EXT_SUPPORTED_GROUPS : Z := 0x000A.
Definition TLS13_EXT_SIGNATURE_ALGORITHMS : Z := 0x000D.
Definition TLS13_EXT_SUPPORTED_VERSIONS : Z := 0x002B.
Definition TLS13_EXT_KEY_SHARE : Z := 0x0033.

(* Fixed Canonical Wire Sizes *)
Definition TLS13_HS_HDR_LEN : Z := 4.
Definition TLS13_RANDOM_LEN : Z := 32.
Definition TLS13_DOWNGRADE_SENTINEL_LEN : Z := 8.
Definition TLS13_CV_PAD_LEN : Z := 64.
Definition TLS13_CV_CONTEXT_LEN : Z := 33.
Definition TLS13_CV_INPUT_LEN : Z := 146.
Definition TLS13_FINISHED_LEN : Z := 48.
Definition TLS13_FINISHED_MSG_LEN : Z := 52.
Definition TLS13_CH_BODY_LEN : Z := 1741.
Definition TLS13_CH_MSG_LEN : Z := 1745.
Definition TLS13_SH_BODY_LEN : Z := 1719.
Definition TLS13_SH_MSG_LEN : Z := 1723.
Definition TLS13_EE_BODY_LEN : Z := 2.
Definition TLS13_EE_MSG_LEN : Z := 6.
Definition TLS13_CR_BODY_LEN : Z := 11.
Definition TLS13_CR_MSG_LEN : Z := 15.
Definition TLS13_CERT_BODY_LEN : Z := 2601.
Definition TLS13_CERT_MSG_LEN : Z := 2605.
Definition TLS13_CV_BODY_LEN : Z := 4631.
Definition TLS13_CV_MSG_LEN : Z := 4635.
Definition TLS13_KEY_UPDATE_BODY_LEN : Z := 1.
Definition TLS13_KEY_UPDATE_MSG_LEN : Z := 5.
Definition TLS13_KEY_UPDATE_NOT_REQUESTED : Z := 0.
Definition TLS13_KEY_UPDATE_REQUESTED : Z := 1.
Definition TLS13_MAX_KEY_UPDATES : Z := 16.
Definition TLS13_ALERT_LEN : Z := 2.
Definition TLS13_MAX_HS_RECORD_LEN : Z := 4656.
Definition TLS13_MAX_APP_PAYLOAD_LEN : Z := 4096.
Definition TLS13_MAX_APP_SEQ : Z := 16777216.

(* Return / Error Codes *)
Definition TLS13_OK : Z := 0.
Definition TLS13_ERR_INVALID_ARG : Z := (-1).
Definition TLS13_ERR_STATE : Z := (-2).
Definition TLS13_ERR_DECODE : Z := (-3).
Definition TLS13_ERR_UNSUPPORTED_VERSION : Z := (-4).
Definition TLS13_ERR_UNSUPPORTED_CIPHER : Z := (-5).
Definition TLS13_ERR_UNSUPPORTED_GROUP : Z := (-6).
Definition TLS13_ERR_UNSUPPORTED_SIGALG : Z := (-7).
Definition TLS13_ERR_DOWNGRADE : Z := (-8).
Definition TLS13_ERR_HRR_REJECTED : Z := (-9).
Definition TLS13_ERR_CRYPTO : Z := (-10).
Definition TLS13_ERR_BAD_SIGNATURE : Z := (-11).
Definition TLS13_ERR_BAD_FINISHED : Z := (-12).
Definition TLS13_ERR_BAD_RECORD_MAC : Z := (-13).
Definition TLS13_ERR_KEY_UPDATE_LIMIT : Z := (-14).
Definition TLS13_ERR_PEER_PK_MISMATCH : Z := (-15).
Definition TLS13_ERR_ALERT_RECEIVED : Z := (-16).
Definition TLS13_ERR_UNEXPECTED_MSG : Z := (-17).

(* ========================================================================= *)
(* 2. RFC 8446 Sentinels, HRR Magic, CV Contexts, and HKDF Labels            *)
(* ========================================================================= *)

(** "DOWNGRD\x01" (RFC 8446 Section 4.1.3 TLS 1.2 downgrade sentinel) *)
Definition tls13_downgrade_tls12 : list Z :=
  [ 0x44; 0x4F; 0x57; 0x4E; 0x47; 0x52; 0x44; 0x01 ].

(** "DOWNGRD\x00" (RFC 8446 Section 4.1.3 TLS 1.1 or below downgrade sentinel) *)
Definition tls13_downgrade_tls11 : list Z :=
  [ 0x44; 0x4F; 0x57; 0x4E; 0x47; 0x52; 0x44; 0x00 ].

(** SHA-256("HelloRetryRequest") magic 32-byte ServerHello.random *)
Definition tls13_hrr_random : list Z :=
  [ 0xCF; 0x21; 0xAD; 0x74; 0xE5; 0x9A; 0x61; 0x11;
    0xBE; 0x1D; 0x8C; 0x02; 0x1E; 0x65; 0xB8; 0x91;
    0xC2; 0xA2; 0x11; 0x16; 0x7A; 0xBB; 0x8C; 0x5E;
    0x07; 0x9E; 0x09; 0xE2; 0xC8; 0xA8; 0x33; 0x9C ].

(** "TLS 1.3, server CertificateVerify" (33 ASCII bytes) *)
Definition tls13_cv_server_context : list Z :=
  [ 0x54; 0x4C; 0x53; 0x20; 0x31; 0x2E; 0x33; 0x2C;
    0x20; 0x73; 0x65; 0x72; 0x76; 0x65; 0x72; 0x20;
    0x43; 0x65; 0x72; 0x74; 0x69; 0x66; 0x69; 0x63;
    0x61; 0x74; 0x65; 0x56; 0x65; 0x72; 0x69; 0x66;
    0x79 ].

(** "TLS 1.3, client CertificateVerify" (33 ASCII bytes) *)
Definition tls13_cv_client_context : list Z :=
  [ 0x54; 0x4C; 0x53; 0x20; 0x31; 0x2E; 0x33; 0x2C;
    0x20; 0x63; 0x6C; 0x69; 0x65; 0x6E; 0x74; 0x20;
    0x43; 0x65; 0x72; 0x74; 0x69; 0x66; 0x69; 0x63;
    0x61; 0x74; 0x65; 0x56; 0x65; 0x72; 0x69; 0x66;
    0x79 ].

(** ASCII "finished" *)
Definition tls13_label_finished : list Z :=
  [ 0x66; 0x69; 0x6E; 0x69; 0x73; 0x68; 0x65; 0x64 ].

(** ASCII "traffic upd" *)
Definition tls13_label_traffic_upd : list Z :=
  [ 0x74; 0x72; 0x61; 0x66; 0x66; 0x69; 0x63; 0x20; 0x75; 0x70; 0x64 ].

(* ========================================================================= *)
(* 3. Byte Helpers & Big-Endian Framing Utilities                            *)
(* ========================================================================= *)

Definition valid_byte_z (b : Z) : Prop := 0 <= b < 256.

Definition valid_bytes (bs : list Z) : Prop := Forall valid_byte_z bs.

Definition u16_be (x : Z) : list Z :=
  [ Z.land (Z.shiftr x 8) 0xFF; Z.land x 0xFF ].

Definition u24_be (x : Z) : list Z :=
  [ Z.land (Z.shiftr x 16) 0xFF; Z.land (Z.shiftr x 8) 0xFF; Z.land x 0xFF ].

Definition read_u16_be (bs : list Z) (off : nat) : Z :=
  Z.lor (Z.shiftl (Z.land (nth off bs 0) 0xFF) 8)
        (Z.land (nth (S off) bs 0) 0xFF).

Definition read_u24_be (bs : list Z) (off : nat) : Z :=
  Z.lor (Z.shiftl (Z.land (nth off bs 0) 0xFF) 16)
        (Z.lor (Z.shiftl (Z.land (nth (S off) bs 0) 0xFF) 8)
               (Z.land (nth (S (S off)) bs 0) 0xFF)).

Fixpoint list_z_eqb (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => Z.eqb x y && list_z_eqb xs ys
  | _, _ => false
  end.

Lemma list_z_eqb_eq : forall a b, list_z_eqb a b = true <-> a = b.
Proof.
  induction a as [| x xs IH]; intros [| y ys]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - rewrite andb_true_iff, Z.eqb_eq, IH in H. destruct H as [-> ->]. reflexivity.
  - injection H as <- <-. rewrite andb_true_iff, Z.eqb_eq, IH. split; reflexivity.
Qed.

Lemma list_z_eqb_refl : forall a, list_z_eqb a a = true.
Proof. intro a. apply list_z_eqb_eq. reflexivity. Qed.

Lemma list_z_eqb_false_iff : forall a b, list_z_eqb a b = false <-> a <> b.
Proof.
  intros a b. split.
  - intros Hf Heq. subst. rewrite list_z_eqb_refl in Hf. discriminate.
  - intros Hne. destruct (list_z_eqb a b) eqn:E; [| reflexivity].
    apply list_z_eqb_eq in E. contradiction.
Qed.

Lemma firstn_app_exact_z : forall (n : nat) (l1 l2 : list Z),
  length l1 = n -> firstn n (l1 ++ l2) = l1.
Proof.
  intros n l1 l2 Hlen. subst n.
  rewrite firstn_app, Nat.sub_diag, firstn_all. apply app_nil_r.
Qed.

Lemma skipn_app_exact_z : forall (n : nat) (l1 l2 : list Z),
  length l1 = n -> skipn n (l1 ++ l2) = l2.
Proof.
  intros n l1 l2 Hlen. subst n.
  rewrite skipn_app, Nat.sub_diag, skipn_all. reflexivity.
Qed.

Lemma read_u16_be_u16_be : forall x rest,
  0 <= x < 65536 ->
  read_u16_be (u16_be x ++ rest) 0%nat = x.
Proof.
  intros x rest Hx.
  unfold read_u16_be, u16_be. cbn [app nth].
  apply Z.bits_inj'. intros k Hk.
  change 0xFF with (Z.ones 8).
  rewrite Z.lor_spec, Z.shiftl_spec by lia.
  destruct (Z_lt_ge_dec k 8) as [Hk8 | Hkge8].
  - rewrite Z.testbit_neg_r by lia.
    rewrite !Z.land_spec, !Z.ones_spec_low by lia.
    rewrite !andb_true_r. reflexivity.
  - rewrite !Z.land_spec, (Z.ones_spec_high 8 k) by lia.
    rewrite !andb_false_r, orb_false_r.
    destruct (Z_lt_ge_dec k 16) as [Hk16 | Hkge16].
    + rewrite !Z.ones_spec_low by lia.
      rewrite !andb_true_r.
      rewrite Z.shiftr_spec by lia.
      f_equal; lia.
    + rewrite (Z.ones_spec_high 8 (k - 8)) by lia.
      rewrite !andb_false_r.
      symmetry.
      rewrite <- (Z.mod_small x (2 ^ 16)) by (change (2 ^ 16) with 65536; lia).
      apply Z.mod_pow2_bits_high; lia.
Qed.

Definition hs_hdr (msg_type body_len : Z) : list Z :=
  msg_type :: u24_be body_len.

(* ========================================================================= *)
(* 4. Canonical Wire Codecs (9 Strict CNSA 2.0 Custom Raw-Key Messages)      *)
(* ========================================================================= *)

(* 4.1 ClientHello (1745B) *)
Definition ch_hdr_prefix : list Z :=
  hs_hdr TLS13_HS_CLIENT_HELLO TLS13_CH_BODY_LEN ++ u16_be TLS13_LEGACY_VERSION.

Definition ch_mid_exts : list Z :=
  [ 0x00 ]
  ++ u16_be 2 ++ u16_be TLS13_CNSA2_CIPHER_SUITE
  ++ [ 0x01; 0x00 ]
  ++ u16_be 1698
  ++ u16_be TLS13_EXT_SUPPORTED_VERSIONS ++ u16_be 3 ++ [ 2 ] ++ u16_be TLS13_VERSION
  ++ u16_be TLS13_EXT_SUPPORTED_GROUPS ++ u16_be 4 ++ u16_be 2 ++ u16_be TLS13_CNSA2_GROUP_ID
  ++ u16_be TLS13_EXT_SIGNATURE_ALGORITHMS ++ u16_be 4 ++ u16_be 2 ++ u16_be TLS13_SIG_ALG_MLDSA87
  ++ u16_be TLS13_EXT_KEY_SHARE ++ u16_be 1671 ++ u16_be 1669
  ++ u16_be TLS13_CNSA2_GROUP_ID ++ u16_be 1665.

Definition encode_client_hello (client_random client_share : list Z) : list Z :=
  ch_hdr_prefix ++ client_random ++ ch_mid_exts ++ client_share.

Definition decode_client_hello (msg : list Z) : Z * list Z * list Z :=
  if negb (Nat.eqb (length msg) 1745%nat) then (TLS13_ERR_DECODE, [], [])
  else if negb (Z.eqb (nth 0 msg 0) TLS13_HS_CLIENT_HELLO &&
                Z.eqb (read_u24_be msg 1) TLS13_CH_BODY_LEN) then (TLS13_ERR_DECODE, [], [])
  else
    let b := skipn 4 msg in
    if negb (Z.eqb (read_u16_be b 0) TLS13_LEGACY_VERSION) then (TLS13_ERR_UNSUPPORTED_VERSION, [], [])
    else
      let cr := firstn 32 (skipn 2 b) in
      let ext := skipn 34 b in
      if negb (Z.eqb (nth 0 ext 0) 0 && Z.eqb (read_u16_be ext 1) 2) then (TLS13_ERR_DECODE, [], [])
      else if negb (Z.eqb (read_u16_be ext 3) TLS13_CNSA2_CIPHER_SUITE) then (TLS13_ERR_UNSUPPORTED_CIPHER, [], [])
      else if negb (Z.eqb (nth 5 ext 0) 1 && Z.eqb (nth 6 ext 0) 0 &&
                    Z.eqb (read_u16_be ext 7) 1698) then (TLS13_ERR_DECODE, [], [])
      (* Ext 1: supported_versions (ext[9..15]) *)
      else if negb (Z.eqb (read_u16_be ext 9) TLS13_EXT_SUPPORTED_VERSIONS &&
                    Z.eqb (read_u16_be ext 11) 3 &&
                    Z.eqb (nth 13 ext 0) 2) then (TLS13_ERR_DECODE, [], [])
      else if negb (Z.eqb (read_u16_be ext 14) TLS13_VERSION) then (TLS13_ERR_UNSUPPORTED_VERSION, [], [])
      (* Ext 2: supported_groups (ext[16..23]) *)
      else if negb (Z.eqb (read_u16_be ext 16) TLS13_EXT_SUPPORTED_GROUPS &&
                    Z.eqb (read_u16_be ext 18) 4 &&
                    Z.eqb (read_u16_be ext 20) 2) then (TLS13_ERR_DECODE, [], [])
      else if negb (Z.eqb (read_u16_be ext 22) TLS13_CNSA2_GROUP_ID) then (TLS13_ERR_UNSUPPORTED_GROUP, [], [])
      (* Ext 3: signature_algorithms (ext[24..31]) *)
      else if negb (Z.eqb (read_u16_be ext 24) TLS13_EXT_SIGNATURE_ALGORITHMS &&
                    Z.eqb (read_u16_be ext 26) 4 &&
                    Z.eqb (read_u16_be ext 28) 2) then (TLS13_ERR_DECODE, [], [])
      else if negb (Z.eqb (read_u16_be ext 30) TLS13_SIG_ALG_MLDSA87) then (TLS13_ERR_UNSUPPORTED_SIGALG, [], [])
      (* Ext 4: key_share (ext[32..41] + client_share[1665]) *)
      else if negb (Z.eqb (read_u16_be ext 32) TLS13_EXT_KEY_SHARE &&
                    Z.eqb (read_u16_be ext 34) 1671 &&
                    Z.eqb (read_u16_be ext 36) 1669) then (TLS13_ERR_DECODE, [], [])
      else if negb (Z.eqb (read_u16_be ext 38) TLS13_CNSA2_GROUP_ID) then (TLS13_ERR_UNSUPPORTED_GROUP, [], [])
      else if negb (Z.eqb (read_u16_be ext 40) 1665) then (TLS13_ERR_DECODE, [], [])
      else (TLS13_OK, cr, skipn 42 ext).

(* 4.2 ServerHello (1723B) and check_server_random *)
Definition check_server_random (sr : list Z) : Z :=
  if negb (Nat.eqb (length sr) 32%nat) then TLS13_ERR_DECODE
  else if list_z_eqb sr tls13_hrr_random then TLS13_ERR_HRR_REJECTED
  else
    let tail := skipn 24 sr in
    if list_z_eqb tail tls13_downgrade_tls12 || list_z_eqb tail tls13_downgrade_tls11
    then TLS13_ERR_DOWNGRADE
    else TLS13_OK.

Definition sh_hdr_prefix : list Z :=
  hs_hdr TLS13_HS_SERVER_HELLO TLS13_SH_BODY_LEN ++ u16_be TLS13_LEGACY_VERSION.

Definition sh_mid_exts : list Z :=
  [ 0x00 ]
  ++ u16_be TLS13_CNSA2_CIPHER_SUITE
  ++ [ 0x00 ]
  ++ u16_be 1679
  ++ u16_be TLS13_EXT_SUPPORTED_VERSIONS ++ u16_be 2 ++ u16_be TLS13_VERSION
  ++ u16_be TLS13_EXT_KEY_SHARE ++ u16_be 1669 ++ u16_be TLS13_CNSA2_GROUP_ID ++ u16_be 1665.

Definition encode_server_hello (server_random server_share : list Z) : list Z :=
  sh_hdr_prefix ++ server_random ++ sh_mid_exts ++ server_share.

Definition decode_server_hello (msg : list Z) : Z * list Z * list Z :=
  if negb (Nat.eqb (length msg) 1723%nat) then (TLS13_ERR_DECODE, [], [])
  else if negb (Z.eqb (nth 0 msg 0) TLS13_HS_SERVER_HELLO &&
                Z.eqb (read_u24_be msg 1) TLS13_SH_BODY_LEN) then (TLS13_ERR_DECODE, [], [])
  else
    let b := skipn 4 msg in
    if negb (Z.eqb (read_u16_be b 0) TLS13_LEGACY_VERSION) then (TLS13_ERR_UNSUPPORTED_VERSION, [], [])
    else
      let sr := firstn 32 (skipn 2 b) in
      let rc_rand := check_server_random sr in
      if negb (Z.eqb rc_rand TLS13_OK) then (rc_rand, [], [])
      else
        let ext := skipn 34 b in
        if negb (Z.eqb (nth 0 ext 0) 0) then (TLS13_ERR_DECODE, [], [])
        else if negb (Z.eqb (read_u16_be ext 1) TLS13_CNSA2_CIPHER_SUITE) then (TLS13_ERR_UNSUPPORTED_CIPHER, [], [])
        else if negb (Z.eqb (nth 3 ext 0) 0 && Z.eqb (read_u16_be ext 4) 1679) then (TLS13_ERR_DECODE, [], [])
        (* Ext 1: supported_versions (ext[6..11]) *)
        else if negb (Z.eqb (read_u16_be ext 6) TLS13_EXT_SUPPORTED_VERSIONS &&
                      Z.eqb (read_u16_be ext 8) 2) then (TLS13_ERR_DECODE, [], [])
        else if negb (Z.eqb (read_u16_be ext 10) TLS13_VERSION) then (TLS13_ERR_UNSUPPORTED_VERSION, [], [])
        (* Ext 2: key_share (ext[12..19] + server_share[1665]) *)
        else if negb (Z.eqb (read_u16_be ext 12) TLS13_EXT_KEY_SHARE &&
                      Z.eqb (read_u16_be ext 14) 1669) then (TLS13_ERR_DECODE, [], [])
        else if negb (Z.eqb (read_u16_be ext 16) TLS13_CNSA2_GROUP_ID) then (TLS13_ERR_UNSUPPORTED_GROUP, [], [])
        else if negb (Z.eqb (read_u16_be ext 18) 1665) then (TLS13_ERR_DECODE, [], [])
        else (TLS13_OK, sr, skipn 20 ext).

(* 4.3 EncryptedExtensions (6B) *)
Definition encode_encrypted_extensions : list Z :=
  hs_hdr TLS13_HS_ENCRYPTED_EXTENSIONS TLS13_EE_BODY_LEN ++ [ 0x00; 0x00 ].

Definition decode_encrypted_extensions (msg : list Z) : Z :=
  if list_z_eqb msg encode_encrypted_extensions then TLS13_OK else TLS13_ERR_DECODE.

(* 4.4 CertificateRequest (15B) *)
Definition encode_certificate_request : list Z :=
  hs_hdr TLS13_HS_CERTIFICATE_REQUEST TLS13_CR_BODY_LEN
  ++ [ 0x00 ]
  ++ u16_be 8
  ++ u16_be TLS13_EXT_SIGNATURE_ALGORITHMS
  ++ u16_be 4
  ++ u16_be 2
  ++ u16_be TLS13_SIG_ALG_MLDSA87.

Definition decode_certificate_request (msg : list Z) : Z :=
  if negb (Nat.eqb (length msg) 15%nat) then TLS13_ERR_DECODE
  else if negb (list_z_eqb (firstn 13 msg) (firstn 13 encode_certificate_request)) then TLS13_ERR_DECODE
  else if negb (list_z_eqb (skipn 13 msg) (u16_be TLS13_SIG_ALG_MLDSA87)) then TLS13_ERR_UNSUPPORTED_SIGALG
  else TLS13_OK.

(* 4.5 Certificate (Custom Raw-Key Profile inspired by RFC 7250, 2605B) *)
Definition cert_hdr_prefix : list Z :=
  hs_hdr TLS13_HS_CERTIFICATE TLS13_CERT_BODY_LEN
  ++ [ 0x00 ]
  ++ u24_be 2597
  ++ u24_be 2592.

Definition encode_certificate (pk : list Z) : list Z :=
  cert_hdr_prefix ++ pk ++ [ 0x00; 0x00 ].

Definition decode_certificate (msg : list Z) : Z * list Z :=
  if negb (Nat.eqb (length msg) 2605%nat) then (TLS13_ERR_DECODE, [])
  else if negb (Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE &&
                Z.eqb (read_u24_be msg 1) TLS13_CERT_BODY_LEN) then (TLS13_ERR_DECODE, [])
  else
    let b := skipn 4 msg in
    if negb (Z.eqb (nth 0 b 0) 0 &&
             Z.eqb (read_u24_be b 1) 2597 &&
             Z.eqb (read_u24_be b 4) 2592) then (TLS13_ERR_DECODE, [])
    else
      let after_hdr := skipn 7 b in
      let pk := firstn 2592 after_hdr in
      let ext_tail := skipn 2592 after_hdr in
      if negb (list_z_eqb ext_tail [ 0x00; 0x00 ]) then (TLS13_ERR_DECODE, [])
      else (TLS13_OK, pk).

(* 4.6 CertificateVerify Signing Input (146B) & Codec (4635B) *)
Definition build_cv_input (is_server : bool) (transcript_hash : list Z) : list Z :=
  let ctx := if is_server then tls13_cv_server_context else tls13_cv_client_context in
  repeat 0x20 64%nat ++ ctx ++ [ 0x00 ] ++ transcript_hash.

Definition cv_hdr_prefix : list Z :=
  hs_hdr TLS13_HS_CERTIFICATE_VERIFY TLS13_CV_BODY_LEN
  ++ u16_be TLS13_SIG_ALG_MLDSA87
  ++ u16_be 4627.

Definition encode_certificate_verify (sig : list Z) : list Z :=
  cv_hdr_prefix ++ sig.

Definition decode_certificate_verify (msg : list Z) : Z * list Z :=
  if negb (Nat.eqb (length msg) 4635%nat) then (TLS13_ERR_DECODE, [])
  else if negb (Z.eqb (nth 0 msg 0) TLS13_HS_CERTIFICATE_VERIFY &&
                Z.eqb (read_u24_be msg 1) TLS13_CV_BODY_LEN) then (TLS13_ERR_DECODE, [])
  else
    let b := skipn 4 msg in
    if negb (Z.eqb (read_u16_be b 0) TLS13_SIG_ALG_MLDSA87) then (TLS13_ERR_UNSUPPORTED_SIGALG, [])
    else if negb (Z.eqb (read_u16_be b 2) 4627) then (TLS13_ERR_DECODE, [])
    else (TLS13_OK, skipn 4 b).

(* 4.7 Finished (52B) & RFC 8446 Section 4.4.4 / 7.2 KDF Helpers *)
Definition derive_finished_key (base_key : list Z) : option (list Z) :=
  Tls13HkdfSpec.tls13_hkdf_expand_label base_key tls13_label_finished [] 48%nat.

Definition compute_finished (base_key transcript_hash : list Z) : option (list Z) :=
  if negb (Nat.eqb (length transcript_hash) 48%nat) then None
  else
    match derive_finished_key base_key with
    | None => None
    | Some fin_key => Some (HmacHkdfSpec.hmac_sha384 fin_key transcript_hash)
    end.

Definition derive_next_traffic_secret (traffic_secret : list Z) : option (list Z) :=
  Tls13HkdfSpec.tls13_hkdf_expand_label traffic_secret tls13_label_traffic_upd [] 48%nat.

Definition encode_finished (verify_data : list Z) : list Z :=
  hs_hdr TLS13_HS_FINISHED TLS13_FINISHED_LEN ++ verify_data.

Definition decode_finished (msg : list Z) : Z * list Z :=
  if negb (Nat.eqb (length msg) 52%nat) then (TLS13_ERR_DECODE, [])
  else if negb (Z.eqb (nth 0 msg 0) TLS13_HS_FINISHED &&
                Z.eqb (read_u24_be msg 1) TLS13_FINISHED_LEN) then (TLS13_ERR_DECODE, [])
  else (TLS13_OK, skipn 4 msg).

(* 4.8 KeyUpdate (5B) *)
Definition encode_key_update (request_update : Z) : Z * list Z :=
  if Z.eqb request_update TLS13_KEY_UPDATE_NOT_REQUESTED ||
     Z.eqb request_update TLS13_KEY_UPDATE_REQUESTED
  then (TLS13_OK, hs_hdr TLS13_HS_KEY_UPDATE TLS13_KEY_UPDATE_BODY_LEN ++ [ request_update ])
  else (TLS13_ERR_INVALID_ARG, []).

Definition decode_key_update (msg : list Z) : Z * Z :=
  if negb (Nat.eqb (length msg) 5%nat) then (TLS13_ERR_DECODE, 0)
  else if negb (Z.eqb (nth 0 msg 0) TLS13_HS_KEY_UPDATE &&
                Z.eqb (read_u24_be msg 1) TLS13_KEY_UPDATE_BODY_LEN) then (TLS13_ERR_DECODE, 0)
  else
    let req := nth 4 msg 0 in
    if Z.eqb req TLS13_KEY_UPDATE_NOT_REQUESTED || Z.eqb req TLS13_KEY_UPDATE_REQUESTED
    then (TLS13_OK, req)
    else (TLS13_ERR_DECODE, 0).

(* 4.9 Alert (2B) *)
Definition encode_alert (level description : Z) : list Z :=
  [ Z.land level 0xFF; Z.land description 0xFF ].

Definition decode_alert (buf : list Z) : Z * Z * Z :=
  if negb (Nat.eqb (length buf) 2%nat) then (TLS13_ERR_DECODE, 0, 0)
  else
    let lvl := nth 0 buf 0 in
    if Z.eqb lvl TLS13_ALERT_WARNING || Z.eqb lvl TLS13_ALERT_FATAL
    then (TLS13_OK, lvl, nth 1 buf 0)
    else (TLS13_ERR_DECODE, 0, 0).

(* ========================================================================= *)
(* 5. Helper Lemmas on KDF Output Lengths and Framing                        *)
(* ========================================================================= *)

Lemma derive_finished_key_total : forall base_key,
  exists fk, derive_finished_key base_key = Some fk /\ length fk = 48%nat.
Proof.
  intro base_key. unfold derive_finished_key.
  apply Tls13HkdfSpec.tls13_hkdf_expand_label_total;
    [unfold HmacHkdfSpec.hkdf_max_okm_len, HmacHkdfSpec.hkdf_max_blocks, HmacHkdfSpec.hkdf_hash_len; lia
    | unfold tls13_label_finished, Tls13HkdfSpec.tls13_max_label_len; simpl; lia
    | unfold Tls13HkdfSpec.tls13_max_context_len; simpl; lia].
Qed.

Lemma compute_finished_total : forall base_key th,
  length th = 48%nat ->
  exists vd, compute_finished base_key th = Some vd /\ length vd = 48%nat.
Proof.
  intros base_key th Hth. unfold compute_finished.
  rewrite Hth. cbn [Nat.eqb negb].
  destruct (derive_finished_key_total base_key) as [fk [Hfk _]].
  rewrite Hfk.
  eexists. split; [reflexivity | apply HmacHkdfSpec.hmac_output_len_48].
Qed.

Lemma derive_next_traffic_secret_total : forall secret,
  exists next_s, derive_next_traffic_secret secret = Some next_s /\ length next_s = 48%nat.
Proof.
  intro secret. unfold derive_next_traffic_secret.
  apply Tls13HkdfSpec.tls13_hkdf_expand_label_total;
    [unfold HmacHkdfSpec.hkdf_max_okm_len, HmacHkdfSpec.hkdf_max_blocks, HmacHkdfSpec.hkdf_hash_len; lia
    | unfold tls13_label_traffic_upd, Tls13HkdfSpec.tls13_max_label_len; simpl; lia
    | unfold Tls13HkdfSpec.tls13_max_context_len; simpl; lia].
Qed.

Lemma length_encode_client_hello : forall cr cs,
  length cr = 32%nat -> length cs = 1665%nat ->
  length (encode_client_hello cr cs) = 1745%nat.
Proof.
  intros cr cs Hcr Hcs.
  unfold encode_client_hello. rewrite !length_app, Hcr, Hcs. reflexivity.
Qed.

Lemma length_encode_server_hello : forall sr ss,
  length sr = 32%nat -> length ss = 1665%nat ->
  length (encode_server_hello sr ss) = 1723%nat.
Proof.
  intros sr ss Hsr Hss.
  unfold encode_server_hello. rewrite !length_app, Hsr, Hss. reflexivity.
Qed.

Lemma length_encode_certificate : forall pk,
  length pk = 2592%nat -> length (encode_certificate pk) = 2605%nat.
Proof.
  intros pk Hpk. unfold encode_certificate. rewrite !length_app, Hpk. reflexivity.
Qed.

Lemma length_encode_certificate_verify : forall sig,
  length sig = 4627%nat -> length (encode_certificate_verify sig) = 4635%nat.
Proof.
  intros sig Hsig. unfold encode_certificate_verify. rewrite !length_app, Hsig. reflexivity.
Qed.

Lemma length_encode_finished : forall vd,
  length vd = 48%nat -> length (encode_finished vd) = 52%nat.
Proof.
  intros vd Hvd. unfold encode_finished. rewrite !length_app, Hvd. reflexivity.
Qed.

(* ========================================================================= *)
(* 6. Universal Wire Codec Round-Trip and Fail-Closed Security Theorems      *)
(* ========================================================================= *)

Theorem client_hello_roundtrip : forall cr cs,
  length cr = 32%nat ->
  length cs = 1665%nat ->
  decode_client_hello (encode_client_hello cr cs) = (TLS13_OK, cr, cs).
Proof.
  intros cr cs Hcr Hcs.
  unfold decode_client_hello.
  rewrite (length_encode_client_hello cr cs Hcr Hcs).
  cbn [Nat.eqb negb].
  unfold encode_client_hello.
  replace (ch_hdr_prefix ++ cr ++ ch_mid_exts ++ cs)
    with (hs_hdr TLS13_HS_CLIENT_HELLO TLS13_CH_BODY_LEN ++
          (u16_be TLS13_LEGACY_VERSION ++ cr) ++ (ch_mid_exts ++ cs))
    by (unfold ch_hdr_prefix; rewrite <- !app_assoc; reflexivity).
  assert (Hhdr : Z.eqb (nth 0 (hs_hdr TLS13_HS_CLIENT_HELLO TLS13_CH_BODY_LEN ++
                               (u16_be TLS13_LEGACY_VERSION ++ cr) ++ (ch_mid_exts ++ cs)) 0)
                       TLS13_HS_CLIENT_HELLO &&
                 Z.eqb (read_u24_be (hs_hdr TLS13_HS_CLIENT_HELLO TLS13_CH_BODY_LEN ++
                                     (u16_be TLS13_LEGACY_VERSION ++ cr) ++ (ch_mid_exts ++ cs)) 1)
                       TLS13_CH_BODY_LEN = true) by reflexivity.
  rewrite Hhdr; cbn [negb].
  rewrite skipn_app_exact_z by reflexivity.
  assert (Hlv : Z.eqb (read_u16_be ((u16_be TLS13_LEGACY_VERSION ++ cr) ++ (ch_mid_exts ++ cs)) 0)
                      TLS13_LEGACY_VERSION = true) by reflexivity.
  rewrite Hlv; cbn [negb].
  assert (Hskip2 : skipn 2 ((u16_be TLS13_LEGACY_VERSION ++ cr) ++ (ch_mid_exts ++ cs)) =
                   cr ++ (ch_mid_exts ++ cs)).
  { rewrite <- app_assoc. apply skipn_app_exact_z. reflexivity. }
  rewrite Hskip2.
  rewrite firstn_app_exact_z by exact Hcr.
  rewrite skipn_app_exact_z by (rewrite length_app, Hcr; reflexivity).
  rewrite skipn_app_exact_z by reflexivity.
  reflexivity.
Qed.

Theorem server_hello_roundtrip : forall sr ss,
  length sr = 32%nat ->
  length ss = 1665%nat ->
  check_server_random sr = TLS13_OK ->
  decode_server_hello (encode_server_hello sr ss) = (TLS13_OK, sr, ss).
Proof.
  intros sr ss Hsr Hss Hchk.
  unfold decode_server_hello.
  rewrite (length_encode_server_hello sr ss Hsr Hss).
  cbn [Nat.eqb negb].
  unfold encode_server_hello.
  replace (sh_hdr_prefix ++ sr ++ sh_mid_exts ++ ss)
    with (hs_hdr TLS13_HS_SERVER_HELLO TLS13_SH_BODY_LEN ++
          (u16_be TLS13_LEGACY_VERSION ++ sr) ++ (sh_mid_exts ++ ss))
    by (unfold sh_hdr_prefix; rewrite <- !app_assoc; reflexivity).
  assert (Hhdr : Z.eqb (nth 0 (hs_hdr TLS13_HS_SERVER_HELLO TLS13_SH_BODY_LEN ++
                               (u16_be TLS13_LEGACY_VERSION ++ sr) ++ (sh_mid_exts ++ ss)) 0)
                       TLS13_HS_SERVER_HELLO &&
                 Z.eqb (read_u24_be (hs_hdr TLS13_HS_SERVER_HELLO TLS13_SH_BODY_LEN ++
                                     (u16_be TLS13_LEGACY_VERSION ++ sr) ++ (sh_mid_exts ++ ss)) 1)
                       TLS13_SH_BODY_LEN = true) by reflexivity.
  rewrite Hhdr; cbn [negb].
  rewrite skipn_app_exact_z by reflexivity.
  assert (Hlv : Z.eqb (read_u16_be ((u16_be TLS13_LEGACY_VERSION ++ sr) ++ (sh_mid_exts ++ ss)) 0)
                      TLS13_LEGACY_VERSION = true) by reflexivity.
  rewrite Hlv; cbn [negb].
  assert (Hskip2 : skipn 2 ((u16_be TLS13_LEGACY_VERSION ++ sr) ++ (sh_mid_exts ++ ss)) =
                   sr ++ (sh_mid_exts ++ ss)).
  { rewrite <- app_assoc. apply skipn_app_exact_z. reflexivity. }
  rewrite Hskip2.
  rewrite firstn_app_exact_z by exact Hsr.
  rewrite Hchk. cbn [Z.eqb negb].
  rewrite skipn_app_exact_z by (rewrite length_app, Hsr; reflexivity).
  rewrite skipn_app_exact_z by reflexivity.
  reflexivity.
Qed.

Lemma downgrade_tail_ne_hrr : forall prefix24 tail8,
  length prefix24 = 24%nat ->
  nth 0 tail8 0 = 0x44 ->
  list_z_eqb (prefix24 ++ tail8) tls13_hrr_random = false.
Proof.
  intros prefix24 tail8 Hlen H0.
  apply list_z_eqb_false_iff. intro Heq.
  apply (f_equal (skipn 24)) in Heq.
  rewrite skipn_app_exact_z in Heq by exact Hlen.
  apply (f_equal (fun l => nth 0 l 0)) in Heq.
  rewrite H0 in Heq.
  vm_compute in Heq. discriminate.
Qed.

Theorem server_hello_rejects_downgrade_tls12 : forall prefix24 ss,
  length prefix24 = 24%nat ->
  length ss = 1665%nat ->
  fst (fst (decode_server_hello (encode_server_hello (prefix24 ++ tls13_downgrade_tls12) ss))) =
    TLS13_ERR_DOWNGRADE.
Proof.
  intros prefix24 ss Hp24 Hss.
  assert (Hsr_len : length (prefix24 ++ tls13_downgrade_tls12) = 32%nat)
    by (rewrite length_app, Hp24; reflexivity).
  unfold decode_server_hello.
  rewrite (length_encode_server_hello _ ss Hsr_len Hss).
  cbn [Nat.eqb negb].
  unfold encode_server_hello.
  replace (sh_hdr_prefix ++ (prefix24 ++ tls13_downgrade_tls12) ++ sh_mid_exts ++ ss)
    with (hs_hdr TLS13_HS_SERVER_HELLO TLS13_SH_BODY_LEN ++
          (u16_be TLS13_LEGACY_VERSION ++ (prefix24 ++ tls13_downgrade_tls12)) ++
          (sh_mid_exts ++ ss))
    by (unfold sh_hdr_prefix; rewrite <- !app_assoc; reflexivity).
  cbn [nth read_u24_be hs_hdr u24_be Z.eqb andb negb].
  rewrite skipn_app_exact_z by reflexivity.
  assert (Hlv : Z.eqb (read_u16_be ((u16_be TLS13_LEGACY_VERSION ++ (prefix24 ++ tls13_downgrade_tls12)) ++
                                    (sh_mid_exts ++ ss)) 0)
                      TLS13_LEGACY_VERSION = true) by reflexivity.
  rewrite Hlv; cbn [negb].
  assert (Hskip2 : skipn 2 ((u16_be TLS13_LEGACY_VERSION ++ (prefix24 ++ tls13_downgrade_tls12)) ++
                            (sh_mid_exts ++ ss)) =
                   (prefix24 ++ tls13_downgrade_tls12) ++ (sh_mid_exts ++ ss)).
  { rewrite <- app_assoc. apply skipn_app_exact_z. reflexivity. }
  rewrite Hskip2, firstn_app_exact_z by exact Hsr_len.
  unfold check_server_random.
  rewrite Hsr_len. cbn [Nat.eqb negb].
  rewrite (downgrade_tail_ne_hrr prefix24 tls13_downgrade_tls12 Hp24 ltac:(reflexivity)).
  rewrite skipn_app_exact_z by exact Hp24.
  rewrite list_z_eqb_refl. reflexivity.
Qed.

Theorem server_hello_rejects_downgrade_tls11 : forall prefix24 ss,
  length prefix24 = 24%nat ->
  length ss = 1665%nat ->
  fst (fst (decode_server_hello (encode_server_hello (prefix24 ++ tls13_downgrade_tls11) ss))) =
    TLS13_ERR_DOWNGRADE.
Proof.
  intros prefix24 ss Hp24 Hss.
  assert (Hsr_len : length (prefix24 ++ tls13_downgrade_tls11) = 32%nat)
    by (rewrite length_app, Hp24; reflexivity).
  unfold decode_server_hello.
  rewrite (length_encode_server_hello _ ss Hsr_len Hss).
  cbn [Nat.eqb negb].
  unfold encode_server_hello.
  replace (sh_hdr_prefix ++ (prefix24 ++ tls13_downgrade_tls11) ++ sh_mid_exts ++ ss)
    with (hs_hdr TLS13_HS_SERVER_HELLO TLS13_SH_BODY_LEN ++
          (u16_be TLS13_LEGACY_VERSION ++ (prefix24 ++ tls13_downgrade_tls11)) ++
          (sh_mid_exts ++ ss))
    by (unfold sh_hdr_prefix; rewrite <- !app_assoc; reflexivity).
  cbn [nth read_u24_be hs_hdr u24_be Z.eqb andb negb].
  rewrite skipn_app_exact_z by reflexivity.
  assert (Hlv : Z.eqb (read_u16_be ((u16_be TLS13_LEGACY_VERSION ++ (prefix24 ++ tls13_downgrade_tls11)) ++
                                    (sh_mid_exts ++ ss)) 0)
                      TLS13_LEGACY_VERSION = true) by reflexivity.
  rewrite Hlv; cbn [negb].
  assert (Hskip2 : skipn 2 ((u16_be TLS13_LEGACY_VERSION ++ (prefix24 ++ tls13_downgrade_tls11)) ++
                            (sh_mid_exts ++ ss)) =
                   (prefix24 ++ tls13_downgrade_tls11) ++ (sh_mid_exts ++ ss)).
  { rewrite <- app_assoc. apply skipn_app_exact_z. reflexivity. }
  rewrite Hskip2, firstn_app_exact_z by exact Hsr_len.
  unfold check_server_random.
  rewrite Hsr_len. cbn [Nat.eqb negb].
  rewrite (downgrade_tail_ne_hrr prefix24 tls13_downgrade_tls11 Hp24 ltac:(reflexivity)).
  rewrite skipn_app_exact_z by exact Hp24.
  rewrite list_z_eqb_refl, orb_true_r. reflexivity.
Qed.

Theorem server_hello_rejects_hrr : forall ss,
  length ss = 1665%nat ->
  fst (fst (decode_server_hello (encode_server_hello tls13_hrr_random ss))) =
    TLS13_ERR_HRR_REJECTED.
Proof.
  intros ss Hss.
  assert (Hsr_len : length tls13_hrr_random = 32%nat) by reflexivity.
  unfold decode_server_hello.
  rewrite (length_encode_server_hello tls13_hrr_random ss Hsr_len Hss).
  cbn [Nat.eqb negb].
  unfold encode_server_hello.
  replace (sh_hdr_prefix ++ tls13_hrr_random ++ sh_mid_exts ++ ss)
    with (hs_hdr TLS13_HS_SERVER_HELLO TLS13_SH_BODY_LEN ++
          (u16_be TLS13_LEGACY_VERSION ++ tls13_hrr_random) ++
          (sh_mid_exts ++ ss))
    by (unfold sh_hdr_prefix; rewrite <- !app_assoc; reflexivity).
  cbn [nth read_u24_be hs_hdr u24_be Z.eqb andb negb].
  rewrite skipn_app_exact_z by reflexivity.
  assert (Hlv : Z.eqb (read_u16_be ((u16_be TLS13_LEGACY_VERSION ++ tls13_hrr_random) ++
                                    (sh_mid_exts ++ ss)) 0)
                      TLS13_LEGACY_VERSION = true) by reflexivity.
  rewrite Hlv; cbn [negb].
  assert (Hskip2 : skipn 2 ((u16_be TLS13_LEGACY_VERSION ++ tls13_hrr_random) ++
                            (sh_mid_exts ++ ss)) =
                   tls13_hrr_random ++ (sh_mid_exts ++ ss)).
  { rewrite <- app_assoc. apply skipn_app_exact_z. reflexivity. }
  rewrite Hskip2, firstn_app_exact_z by exact Hsr_len.
  reflexivity.
Qed.

Theorem encrypted_extensions_roundtrip : forall msg,
  decode_encrypted_extensions msg = TLS13_OK <-> msg = encode_encrypted_extensions.
Proof.
  intro msg. unfold decode_encrypted_extensions.
  destruct (list_z_eqb msg encode_encrypted_extensions) eqn:E.
  - apply list_z_eqb_eq in E. split; [intros _; exact E | intros _; reflexivity].
  - split; [discriminate | intro Heq; subst; rewrite list_z_eqb_refl in E; discriminate].
Qed.

Theorem certificate_request_roundtrip : forall msg,
  decode_certificate_request msg = TLS13_OK <-> msg = encode_certificate_request.
Proof.
  intro msg. split.
  - intro H. unfold decode_certificate_request in H.
    destruct (Nat.eqb (length msg) 15%nat) eqn:Hlen; [| discriminate].
    cbn [negb] in H.
    destruct (list_z_eqb (firstn 13 msg) (firstn 13 encode_certificate_request)) eqn:Hpfx;
      [| discriminate].
    cbn [negb] in H.
    destruct (list_z_eqb (skipn 13 msg) (u16_be TLS13_SIG_ALG_MLDSA87)) eqn:Hsfx;
      [| discriminate].
    apply list_z_eqb_eq in Hpfx. apply list_z_eqb_eq in Hsfx.
    rewrite <- (firstn_skipn 13 msg), Hpfx, Hsfx. reflexivity.
  - intros ->. reflexivity.
Qed.

Theorem certificate_roundtrip : forall pk,
  length pk = 2592%nat ->
  decode_certificate (encode_certificate pk) = (TLS13_OK, pk).
Proof.
  intros pk Hpk.
  unfold decode_certificate.
  rewrite (length_encode_certificate pk Hpk).
  cbn [Nat.eqb negb].
  unfold encode_certificate.
  replace (cert_hdr_prefix ++ pk ++ [0x00; 0x00])
    with (hs_hdr TLS13_HS_CERTIFICATE TLS13_CERT_BODY_LEN ++
          (([0x00] ++ u24_be 2597 ++ u24_be 2592) ++ (pk ++ [0x00; 0x00])))
    by (unfold cert_hdr_prefix; rewrite <- !app_assoc; reflexivity).
  assert (Hhdr : Z.eqb (nth 0 (hs_hdr TLS13_HS_CERTIFICATE TLS13_CERT_BODY_LEN ++
                               (([0x00] ++ u24_be 2597 ++ u24_be 2592) ++ (pk ++ [0x00; 0x00]))) 0)
                       TLS13_HS_CERTIFICATE &&
                 Z.eqb (read_u24_be (hs_hdr TLS13_HS_CERTIFICATE TLS13_CERT_BODY_LEN ++
                                     (([0x00] ++ u24_be 2597 ++ u24_be 2592) ++ (pk ++ [0x00; 0x00]))) 1)
                       TLS13_CERT_BODY_LEN = true) by reflexivity.
  rewrite Hhdr; cbn [negb].
  rewrite skipn_app_exact_z by reflexivity.
  assert (Hbody_hdr : Z.eqb (nth 0 (([0x00] ++ u24_be 2597 ++ u24_be 2592) ++ (pk ++ [0x00; 0x00])) 0) 0 &&
                      Z.eqb (read_u24_be (([0x00] ++ u24_be 2597 ++ u24_be 2592) ++ (pk ++ [0x00; 0x00])) 1) 2597 &&
                      Z.eqb (read_u24_be (([0x00] ++ u24_be 2597 ++ u24_be 2592) ++ (pk ++ [0x00; 0x00])) 4) 2592 = true)
    by reflexivity.
  rewrite Hbody_hdr; cbn [negb].
  rewrite skipn_app_exact_z by reflexivity.
  rewrite firstn_app_exact_z by exact Hpk.
  rewrite skipn_app_exact_z by exact Hpk.
  reflexivity.
Qed.

Theorem certificate_verify_roundtrip : forall sig,
  length sig = 4627%nat ->
  decode_certificate_verify (encode_certificate_verify sig) = (TLS13_OK, sig).
Proof.
  intros sig Hsig.
  unfold decode_certificate_verify.
  rewrite (length_encode_certificate_verify sig Hsig).
  cbn [Nat.eqb negb].
  unfold encode_certificate_verify.
  replace (cv_hdr_prefix ++ sig)
    with (hs_hdr TLS13_HS_CERTIFICATE_VERIFY TLS13_CV_BODY_LEN ++
          ((u16_be TLS13_SIG_ALG_MLDSA87 ++ u16_be 4627) ++ sig))
    by (unfold cv_hdr_prefix; rewrite <- !app_assoc; reflexivity).
  assert (Hhdr : Z.eqb (nth 0 (hs_hdr TLS13_HS_CERTIFICATE_VERIFY TLS13_CV_BODY_LEN ++
                               ((u16_be TLS13_SIG_ALG_MLDSA87 ++ u16_be 4627) ++ sig)) 0)
                       TLS13_HS_CERTIFICATE_VERIFY &&
                 Z.eqb (read_u24_be (hs_hdr TLS13_HS_CERTIFICATE_VERIFY TLS13_CV_BODY_LEN ++
                                     ((u16_be TLS13_SIG_ALG_MLDSA87 ++ u16_be 4627) ++ sig)) 1)
                       TLS13_CV_BODY_LEN = true) by reflexivity.
  rewrite Hhdr; cbn [negb].
  rewrite skipn_app_exact_z by reflexivity.
  assert (Halg : Z.eqb (read_u16_be ((u16_be TLS13_SIG_ALG_MLDSA87 ++ u16_be 4627) ++ sig) 0)
                       TLS13_SIG_ALG_MLDSA87 = true) by reflexivity.
  rewrite Halg; cbn [negb].
  assert (Hsl : Z.eqb (read_u16_be ((u16_be TLS13_SIG_ALG_MLDSA87 ++ u16_be 4627) ++ sig) 2) 4627 = true)
    by reflexivity.
  rewrite Hsl; cbn [negb].
  rewrite skipn_app_exact_z by reflexivity.
  reflexivity.
Qed.

Theorem finished_roundtrip : forall vd,
  length vd = 48%nat ->
  decode_finished (encode_finished vd) = (TLS13_OK, vd).
Proof.
  intros vd Hvd.
  unfold decode_finished.
  rewrite (length_encode_finished vd Hvd).
  cbn [Nat.eqb negb].
  unfold encode_finished.
  assert (Hhdr : Z.eqb (nth 0 (hs_hdr TLS13_HS_FINISHED TLS13_FINISHED_LEN ++ vd) 0) TLS13_HS_FINISHED &&
                 Z.eqb (read_u24_be (hs_hdr TLS13_HS_FINISHED TLS13_FINISHED_LEN ++ vd) 1) TLS13_FINISHED_LEN = true)
    by reflexivity.
  rewrite Hhdr; cbn [negb].
  rewrite skipn_app_exact_z by reflexivity.
  reflexivity.
Qed.

Theorem key_update_roundtrip : forall flag,
  (flag = TLS13_KEY_UPDATE_NOT_REQUESTED \/ flag = TLS13_KEY_UPDATE_REQUESTED) ->
  exists msg,
    encode_key_update flag = (TLS13_OK, msg) /\
    decode_key_update msg = (TLS13_OK, flag).
Proof.
  intros flag [-> | ->]; eexists; split; reflexivity.
Qed.

Theorem key_update_rejects_invalid_flag : forall flag,
  (flag < 0 \/ flag >= 2) ->
  fst (encode_key_update flag) = TLS13_ERR_INVALID_ARG /\
  fst (decode_key_update (hs_hdr TLS13_HS_KEY_UPDATE TLS13_KEY_UPDATE_BODY_LEN ++ [ flag ])) =
    TLS13_ERR_DECODE.
Proof.
  intros flag Hbad.
  assert (H0 : Z.eqb flag TLS13_KEY_UPDATE_NOT_REQUESTED = false)
    by (apply Z.eqb_neq; unfold TLS13_KEY_UPDATE_NOT_REQUESTED; lia).
  assert (H1 : Z.eqb flag TLS13_KEY_UPDATE_REQUESTED = false)
    by (apply Z.eqb_neq; unfold TLS13_KEY_UPDATE_REQUESTED; lia).
  split.
  - unfold encode_key_update. rewrite H0, H1. reflexivity.
  - unfold decode_key_update.
    change (length (hs_hdr TLS13_HS_KEY_UPDATE TLS13_KEY_UPDATE_BODY_LEN ++ [flag])) with 5%nat.
    assert (Hhdr : Z.eqb (nth 0 (hs_hdr TLS13_HS_KEY_UPDATE TLS13_KEY_UPDATE_BODY_LEN ++ [flag]) 0)
                         TLS13_HS_KEY_UPDATE &&
                   Z.eqb (read_u24_be (hs_hdr TLS13_HS_KEY_UPDATE TLS13_KEY_UPDATE_BODY_LEN ++ [flag]) 1)
                         TLS13_KEY_UPDATE_BODY_LEN = true) by reflexivity.
    cbn [Nat.eqb negb]. rewrite Hhdr; cbn [negb].
    change (nth 4 (hs_hdr TLS13_HS_KEY_UPDATE TLS13_KEY_UPDATE_BODY_LEN ++ [flag]) 0) with flag.
    rewrite H0, H1. reflexivity.
Qed.

Theorem alert_roundtrip : forall lvl desc,
  (lvl = TLS13_ALERT_WARNING \/ lvl = TLS13_ALERT_FATAL) ->
  valid_byte_z desc ->
  decode_alert (encode_alert lvl desc) = (TLS13_OK, lvl, desc).
Proof.
  intros lvl desc [-> | ->] Hdesc;
  unfold decode_alert, encode_alert, valid_byte_z, TLS13_ALERT_WARNING, TLS13_ALERT_FATAL in *;
  cbn [length Nat.eqb negb nth Z.land Z.eqb orb];
  change 0xFF with (Z.ones 8);
  rewrite Z.land_ones by lia;
  change (2 ^ 8) with 256;
  rewrite Z.mod_small by lia;
  reflexivity.
Qed.

Theorem alert_rejects_invalid_level : forall lvl desc,
  valid_byte_z lvl ->
  lvl <> TLS13_ALERT_WARNING ->
  lvl <> TLS13_ALERT_FATAL ->
  fst (fst (decode_alert (encode_alert lvl desc))) = TLS13_ERR_DECODE.
Proof.
  intros lvl desc Hlvl Hw Hf.
  unfold decode_alert, encode_alert, valid_byte_z in *.
  cbn [length Nat.eqb negb nth].
  change 0xFF with (Z.ones 8).
  rewrite Z.land_ones by lia.
  change (2 ^ 8) with 256.
  rewrite Z.mod_small by lia.
  rewrite (proj2 (Z.eqb_neq lvl TLS13_ALERT_WARNING) Hw).
  rewrite (proj2 (Z.eqb_neq lvl TLS13_ALERT_FATAL) Hf).
  reflexivity.
Qed.

Theorem cv_input_len_146 : forall is_server th,
  length th = 48%nat ->
  length (build_cv_input is_server th) = 146%nat.
Proof.
  intros is_server th Hth.
  unfold build_cv_input.
  destruct is_server; rewrite !length_app, repeat_length, Hth; reflexivity.
Qed.

Theorem cv_input_server_client_disjoint : forall th1 th2,
  build_cv_input true th1 <> build_cv_input false th2.
Proof.
  intros th1 th2 Heq.
  apply (f_equal (fun l => nth 73 l 0)) in Heq.
  unfold build_cv_input in Heq.
  cbn in Heq.
  discriminate.
Qed.

Theorem certificate_verify_rejects_wrong_sig_alg : forall alg sig,
  0 <= alg < 65536 ->
  alg <> TLS13_SIG_ALG_MLDSA87 ->
  length sig = 4627%nat ->
  fst (decode_certificate_verify
         (hs_hdr TLS13_HS_CERTIFICATE_VERIFY TLS13_CV_BODY_LEN ++
          u16_be alg ++ u16_be 4627 ++ sig)) =
    TLS13_ERR_UNSUPPORTED_SIGALG.
Proof.
  intros alg sig Hrng Hne Hsig.
  unfold decode_certificate_verify.
  assert (Hlen : length (hs_hdr TLS13_HS_CERTIFICATE_VERIFY TLS13_CV_BODY_LEN ++
                         u16_be alg ++ u16_be 4627 ++ sig) = 4635%nat).
  { rewrite !length_app, Hsig. reflexivity. }
  rewrite Hlen. cbn [Nat.eqb negb].
  assert (Hhdr : Z.eqb (nth 0 (hs_hdr TLS13_HS_CERTIFICATE_VERIFY TLS13_CV_BODY_LEN ++
                               u16_be alg ++ u16_be 4627 ++ sig) 0) TLS13_HS_CERTIFICATE_VERIFY &&
                 Z.eqb (read_u24_be (hs_hdr TLS13_HS_CERTIFICATE_VERIFY TLS13_CV_BODY_LEN ++
                                     u16_be alg ++ u16_be 4627 ++ sig) 1) TLS13_CV_BODY_LEN = true)
    by reflexivity.
  rewrite Hhdr; cbn [negb].
  rewrite skipn_app_exact_z by reflexivity.
  rewrite read_u16_be_u16_be by exact Hrng.
  rewrite (proj2 (Z.eqb_neq alg TLS13_SIG_ALG_MLDSA87) Hne).
  reflexivity.
Qed.
