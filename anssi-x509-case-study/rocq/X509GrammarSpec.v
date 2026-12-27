(** * RFC 5280 X.509v3 Certificate & X.509v2 CRL Grammar Specification
 *
 * Purely constructive Rocq 9.2 specification of the strict DER X.509v3
 * certificate parser, X.509v2 CRL parser, and 3-way relaxed streaming
 * wrappers from ANSSI-FR/x509-parser (c/x509-cert-parser.c,
 * c/x509-crl-parser.c, c/x509-parser.c).
 *
 * Modeled profile scope vs ANSSI C:
 *   - Models the strict RFC 5280 X.509v3 certificate (version = 2) and
 *     X.509v2 CRL (version = 1) profile for ECDSA over NIST P-384/SHA-384
 *     and NIST P-256/SHA-256 plus RFC 8410 Ed25519/SHA-512, core extensions
 *     (BasicConstraints, KeyUsage, SKI, EKU, AKI, CRLNumber), strict DER
 *     encoding, ordered validity timestamps (notBefore < notAfter and
 *     thisUpdate < nextUpdate), byte-exact inner/outer signatureAlgorithm
 *     matching, zero trailing bytes in strict mode, and 3-way RelaxedResult
 *     status (0 / +1 / <0 with eaten) in relaxed streaming mode.
 *   - By design, this specification excludes ANSSI C's broader 59-algorithm
 *     signature/curve table (RSA PKCS#1 v1.5 / PSS, additional curves/hashes),
 *     auxiliary extension parsers, and the 20 compile-time TEMPORARY_LAXIST_*
 *     interoperability relaxations in c/x509-config.h.
 *
 * Includes:
 *   - 7 helper Lemmas + 17 universal Theorems covering 3-way relaxed status
 *     and eaten bounds, trailing-byte rejection, non-v3/non-v2 enforcement,
 *     validity ordering (notBefore < notAfter, thisUpdate < nextUpdate),
 *     inner/outer sigAlg mismatch rejection, and slice-in-bounds safety for
 *     both certificates and CRLs.
 *   - 8 ground vm_compute KAT theorems anchored directly to the exact DER
 *     bytes and expected offsets in reference/ANSSI_X509_MANIFEST.json.
 *
 * Zero Admitted, zero custom axioms, 100% Closed under the global context.
 *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From AnssiX509Verified Require Import DerCodecSpec.
Import ListNotations.

Open Scope Z_scope.

(** ** Locked Algorithm IDs & DER OIDs (synchronized with c/x509-common.h) *)

Definition HASH_ALG_SHA256 : Z := 11.
Definition HASH_ALG_SHA384 : Z := 12.
Definition HASH_ALG_SHA512 : Z := 13.

Definition SIG_ALG_ED25519 : Z := 4.
Definition SIG_ALG_ECDSA : Z := 12.

Definition SPKI_ALG_ECPUBKEY : Z := 1.
Definition SPKI_ALG_ED25519 : Z := 2.

Definition CURVE_SECP256R1 : Z := 12.
Definition CURVE_SECP384R1 : Z := 13.

Definition oid_sha384 : list Z := [6; 9; 96; 134; 72; 1; 101; 3; 4; 2; 2].
Definition oid_secp384r1 : list Z := [6; 5; 43; 129; 4; 0; 34].
Definition oid_secp256r1 : list Z := [6; 8; 42; 134; 72; 206; 61; 3; 1; 7].
Definition oid_ecdsa_sha384 : list Z := [6; 8; 42; 134; 72; 206; 61; 4; 3; 3].
Definition oid_ecdsa_sha256 : list Z := [6; 8; 42; 134; 72; 206; 61; 4; 3; 2].
Definition oid_ed25519 : list Z := [6; 3; 43; 101; 112].
Definition oid_ec_pubkey : list Z := [6; 7; 42; 134; 72; 206; 61; 2; 1].

Definition oid_ext_ski : list Z := [6; 3; 85; 29; 14].
Definition oid_ext_key_usage : list Z := [6; 3; 85; 29; 15].
Definition oid_ext_basic_constraints : list Z := [6; 3; 85; 29; 19].
Definition oid_ext_crl_number : list Z := [6; 3; 85; 29; 20].
Definition oid_ext_aki : list Z := [6; 3; 85; 29; 35].
Definition oid_ext_eku : list Z := [6; 3; 85; 29; 37].

Definition list_z_eqb (a b : list Z) : bool := negb (bufs_differ a b).

(** ** Helper Slice Arithmetic Lemmas *)

Lemma length_slice :
  forall (buf : list Z) (pos end_pos : nat),
    (pos <= end_pos <= length buf)%nat ->
    length (firstn (end_pos - pos) (skipn pos buf)) = (end_pos - pos)%nat.
Proof.
  intros buf pos end_pos H.
  rewrite length_firstn, length_skipn. lia.
Qed.

Lemma length_firstn_skipn_exact :
  forall (buf : list Z) (pos n : nat),
    (pos + n <= length buf)%nat ->
    length (firstn n (skipn pos buf)) = n.
Proof.
  intros buf pos n H.
  rewrite length_firstn, length_skipn. lia.
Qed.

(** ** RFC 5280 UTCTime / GeneralizedTime Parser *)

Definition ascii_digit (b : Z) : option Z :=
  if (48 <=? b) && (b <=? 57) then Some (b - 48) else None.

Definition parse_2digits (b0 b1 : Z) : option Z :=
  match ascii_digit b0, ascii_digit b1 with
  | Some d0, Some d1 => Some (10 * d0 + d1)
  | _, _ => None
  end.

Definition parse_4digits (b0 b1 b2 b3 : Z) : option Z :=
  match parse_2digits b0 b1, parse_2digits b2 b3 with
  | Some hi, Some lo => Some (100 * hi + lo)
  | _, _ => None
  end.

Definition parse_time (buf : list Z) : option (nat * Z) :=
  match buf with
  | t :: l :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: rest =>
      if (t =? ASN1_TYPE_UTCTIME) && (l =? 13) then
        match rest with
        | z :: _ =>
            if z =? 90 then
              match parse_2digits d0 d1, parse_2digits d2 d3, parse_2digits d4 d5,
                    parse_2digits d6 d7, parse_2digits d8 d9, parse_2digits d10 d11 with
              | Some yy, Some mo, Some d, Some h, Some mi, Some s =>
                  let yr := if 50 <=? yy then 1900 + yy else 2000 + yy in
                  if (1 <=? mo) && (mo <=? 12) && (1 <=? d) && (d <=? 31) &&
                     (h <=? 23) && (mi <=? 59) && (s <=? 59) then
                    Some (15%nat, time_components_to_comparable_u64 yr mo d h mi s)
                  else None
              | _, _, _, _, _, _ => None
              end
            else None
        | [] => None
        end
      else if (t =? ASN1_TYPE_GENERALIZEDTIME) && (l =? 15) then
        match rest with
        | d12 :: d13 :: z :: _ =>
            if z =? 90 then
              match parse_4digits d0 d1 d2 d3, parse_2digits d4 d5, parse_2digits d6 d7,
                    parse_2digits d8 d9, parse_2digits d10 d11, parse_2digits d12 d13 with
              | Some yr, Some mo, Some d, Some h, Some mi, Some s =>
                  if (1 <=? mo) && (mo <=? 12) && (1 <=? d) && (d <=? 31) &&
                     (h <=? 23) && (mi <=? 59) && (s <=? 59) then
                    Some (17%nat, time_components_to_comparable_u64 yr mo d h mi s)
                  else None
              | _, _, _, _, _, _ => None
              end
            else None
        | _ => None
        end
      else None
  | _ => None
  end.

Lemma parse_time_bounds :
  forall buf eaten ts,
    parse_time buf = Some (eaten, ts) ->
    (eaten <= length buf)%nat.
Proof.
  intros buf eaten ts H.
  destruct buf as [| t [| l [| d0 [| d1 [| d2 [| d3 [| d4 [| d5 [| d6 [| d7 [| d8 [| d9 [| d10 [| d11 rest]]]]]]]]]]]]]];
    simpl in H; try discriminate.
  destruct ((t =? ASN1_TYPE_UTCTIME) && (l =? 13)).
  - destruct rest as [| z r1]; [discriminate |].
    destruct (z =? 90); [| discriminate].
    destruct (parse_2digits d0 d1); [| discriminate].
    destruct (parse_2digits d2 d3); [| discriminate].
    destruct (parse_2digits d4 d5); [| discriminate].
    destruct (parse_2digits d6 d7); [| discriminate].
    destruct (parse_2digits d8 d9); [| discriminate].
    destruct (parse_2digits d10 d11); [| discriminate].
    match goal with
    | H' : (if ?c then _ else _) = _ |- _ => destruct c; [| discriminate]
    end.
    inversion H; subst. simpl; lia.
  - destruct ((t =? ASN1_TYPE_GENERALIZEDTIME) && (l =? 15)); [| discriminate].
    destruct rest as [| d12 [| d13 [| z r3]]]; try discriminate.
    destruct (z =? 90); [| discriminate].
    destruct (parse_4digits d0 d1 d2 d3); [| discriminate].
    destruct (parse_2digits d4 d5); [| discriminate].
    destruct (parse_2digits d6 d7); [| discriminate].
    destruct (parse_2digits d8 d9); [| discriminate].
    destruct (parse_2digits d10 d11); [| discriminate].
    destruct (parse_2digits d12 d13); [| discriminate].
    match goal with
    | H' : (if ?c then _ else _) = _ |- _ => destruct c; [| discriminate]
    end.
    inversion H; subst. simpl; lia.
Qed.

(** ** AlgorithmIdentifier & Signature Value Parsers *)

Definition parse_sig_alg_id (buf : list Z) : option (nat * Z * Z) :=
  match parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE with
  | Some (h, d) =>
      let total := (h + d)%nat in
      let body := firstn d (skipn h buf) in
      match parse_id_len body CLASS_UNIVERSAL ASN1_TYPE_OID with
      | Some (oh, od) =>
          let oid_tlv := firstn (oh + od) body in
          let rest := skipn (oh + od) body in
          if negb (Nat.eqb (length rest) 0) then None
          else if list_z_eqb oid_tlv oid_ecdsa_sha384 then
            Some (total, SIG_ALG_ECDSA, HASH_ALG_SHA384)
          else if list_z_eqb oid_tlv oid_ecdsa_sha256 then
            Some (total, SIG_ALG_ECDSA, HASH_ALG_SHA256)
          else if list_z_eqb oid_tlv oid_ed25519 then
            Some (total, SIG_ALG_ED25519, HASH_ALG_SHA512)
          else None
      | None => None
      end
  | None => None
  end.

Lemma parse_sig_alg_id_bounds :
  forall buf total sa ha,
    parse_sig_alg_id buf = Some (total, sa, ha) ->
    (0 < total <= length buf)%nat.
Proof.
  intros buf total sa ha H. unfold parse_sig_alg_id in H.
  destruct (parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[h d] |] eqn:Hid; [| discriminate].
  apply der_id_len_bounds in Hid as [Hh [Hle _]].
  destruct (parse_id_len (firstn d (skipn h buf)) CLASS_UNIVERSAL ASN1_TYPE_OID) as [[oh od] |]; [| discriminate].
  destruct (Nat.eqb (length (skipn (oh + od) (firstn d (skipn h buf)))) 0); simpl in H; [| discriminate].
  repeat match goal with
  | H' : (if ?c then _ else _) = _ |- _ => destruct c
  end; try discriminate; inversion H; subst; lia.
Qed.

Definition parse_ecdsa_sig_value (raw : list Z) (off rem_len : nat)
  : option (nat * nat * nat * nat * nat) :=
  let buf := firstn rem_len (skipn off raw) in
  match parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_BIT_STRING with
  | Some (bh, bd) =>
      if Nat.ltb bd 2 then None
      else
        match skipn bh buf with
        | pad :: _ =>
            if negb (pad =? 0) then None
            else
              let sig_total := (bh + bd)%nat in
              let inner_off := (off + bh + 1)%nat in
              let inner_len := (bd - 1)%nat in
              let inner := firstn inner_len (skipn inner_off raw) in
              match parse_id_len inner CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE with
              | Some (sh, sd) =>
                  if negb (Nat.eqb (sh + sd) inner_len) then None
                  else
                    let pos := (inner_off + sh)%nat in
                    let end_p := (inner_off + sh + sd)%nat in
                    match parse_integer (firstn (end_p - pos) (skipn pos raw))
                                        CLASS_UNIVERSAL ASN1_TYPE_INTEGER true with
                    | Some (rh, rd) =>
                        let r_raw_off := (pos + rh)%nat in
                        let pos2 := (pos + rh + rd)%nat in
                        match parse_integer (firstn (end_p - pos2) (skipn pos2 raw))
                                            CLASS_UNIVERSAL ASN1_TYPE_INTEGER true with
                        | Some (s_h, s_d) =>
                            if Nat.eqb (pos2 + s_h + s_d) end_p then
                              Some (sig_total, r_raw_off, rd, (pos2 + s_h)%nat, s_d)
                            else None
                        | None => None
                        end
                    | None => None
                    end
              | None => None
              end
        | [] => None
        end
  | None => None
  end.

Definition parse_ed25519_sig_value (raw : list Z) (off rem_len : nat)
  : option (nat * nat * nat * nat * nat) :=
  let buf := firstn rem_len (skipn off raw) in
  match parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_BIT_STRING with
  | Some (bh, bd) =>
      if negb (Nat.eqb bd 65) then None
      else
        match skipn bh buf with
        | pad :: _ =>
            if negb (pad =? 0) then None
            else
              let sig_total := (bh + bd)%nat in
              let r_off := (off + bh + 1)%nat in
              Some (sig_total, r_off, 32%nat, (r_off + 32)%nat, 32%nat)
        | [] => None
        end
  | None => None
  end.

(** ** X.509v3 Certificate Parser & Records *)

Record CertExtFlags : Type := mkCertExtFlags {
  ef_bc_critical : bool;
  ef_ca_true : bool;
  ef_pathlen_set : bool;
  ef_has_key_usage : bool;
  ef_key_cert_sign : bool;
  ef_crl_sign : bool;
  ef_has_ski : bool;
  ef_has_eku : bool;
  ef_has_aki : bool
}.

Definition init_cert_ext_flags : CertExtFlags :=
  mkCertExtFlags false false false false false false false false false.

Definition parse_basic_constraints_ext (eval_bytes : list Z) (critical : bool) (st : CertExtFlags)
  : option CertExtFlags :=
  match parse_id_len eval_bytes CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE with
  | Some (bch, bcd) =>
      if negb (Nat.eqb (bch + bcd) (length eval_bytes)) then None
      else
        let bc_rem0 := firstn bcd (skipn bch eval_bytes) in
        match
          match bc_rem0 with
          | b0 :: _ =>
              if b0 =? ASN1_TYPE_BOOLEAN then
                match parse_boolean bc_rem0 with
                | Some be =>
                    let ca := match skipn 2 bc_rem0 with
                              | v :: _ => v =? 255
                              | [] => false
                              end in
                    Some (ca, skipn be bc_rem0)
                | None => None
                end
              else Some (ef_ca_true st, bc_rem0)
          | [] => Some (ef_ca_true st, [])
          end
        with
        | Some (ca_val, bc_rem1) =>
            match bc_rem1 with
            | [] =>
                Some (mkCertExtFlags critical ca_val (ef_pathlen_set st)
                        (ef_has_key_usage st) (ef_key_cert_sign st) (ef_crl_sign st)
                        (ef_has_ski st) (ef_has_eku st) (ef_has_aki st))
            | _ =>
                match parse_integer bc_rem1 CLASS_UNIVERSAL ASN1_TYPE_INTEGER true with
                | Some (plh, pld) =>
                    if Nat.eqb (plh + pld) (length bc_rem1) then
                      Some (mkCertExtFlags critical ca_val true
                              (ef_has_key_usage st) (ef_key_cert_sign st) (ef_crl_sign st)
                              (ef_has_ski st) (ef_has_eku st) (ef_has_aki st))
                    else None
                | None => None
                end
            end
        | None => None
        end
  | None => None
  end.

Definition parse_key_usage_ext (eval_bytes : list Z) (st : CertExtFlags)
  : option CertExtFlags :=
  match parse_id_len eval_bytes CLASS_UNIVERSAL ASN1_TYPE_BIT_STRING with
  | Some (kuh, kud) =>
      if negb (Nat.eqb (kuh + kud) (length eval_bytes)) || Nat.ltb kud 2 then None
      else
        match skipn (kuh + 1) eval_bytes with
        | ku_byte :: _ =>
            let kcs := negb ((Z.land ku_byte 4) =? 0) in
            let cs := negb ((Z.land ku_byte 2) =? 0) in
            Some (mkCertExtFlags (ef_bc_critical st) (ef_ca_true st) (ef_pathlen_set st)
                    true kcs cs (ef_has_ski st) (ef_has_eku st) (ef_has_aki st))
        | [] => None
        end
  | None => None
  end.

Fixpoint parse_cert_extensions_loop (fuel : nat) (cert : list Z) (epos tbs_end : nat)
  (st : CertExtFlags) : option CertExtFlags :=
  match fuel with
  | O => if Nat.eqb epos tbs_end then Some st else None
  | S fuel' =>
      if Nat.eqb epos tbs_end then Some st
      else if Nat.ltb tbs_end epos then None
      else
        let slice := firstn (tbs_end - epos) (skipn epos cert) in
        match parse_id_len slice CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE with
        | Some (eh, ed) =>
            let ebody := firstn ed (skipn eh slice) in
            match parse_id_len ebody CLASS_UNIVERSAL ASN1_TYPE_OID with
            | Some (eoh, eod) =>
                let eoid := firstn (eoh + eod) ebody in
                let erest0 := skipn (eoh + eod) ebody in
                match
                  match erest0 with
                  | b0 :: _ =>
                      if b0 =? ASN1_TYPE_BOOLEAN then
                        match parse_boolean erest0 with
                        | Some be =>
                            let crit := match skipn 2 erest0 with
                                        | v :: _ => v =? 255
                                        | [] => false
                                        end in
                            Some (crit, skipn be erest0)
                        | None => None
                        end
                      else Some (false, erest0)
                  | [] => Some (false, [])
                  end
                with
                | Some (crit, erest1) =>
                    match parse_id_len erest1 CLASS_UNIVERSAL ASN1_TYPE_OCTET_STRING with
                    | Some (ovh, ovd) =>
                        if negb (Nat.eqb (ovh + ovd) (length erest1)) then None
                        else
                          let eval_bytes := firstn ovd (skipn ovh erest1) in
                          let next_st :=
                            if list_z_eqb eoid oid_ext_basic_constraints then
                              parse_basic_constraints_ext eval_bytes crit st
                            else if list_z_eqb eoid oid_ext_key_usage then
                              parse_key_usage_ext eval_bytes st
                            else if list_z_eqb eoid oid_ext_ski then
                              Some (mkCertExtFlags (ef_bc_critical st) (ef_ca_true st) (ef_pathlen_set st)
                                      (ef_has_key_usage st) (ef_key_cert_sign st) (ef_crl_sign st)
                                      true (ef_has_eku st) (ef_has_aki st))
                            else if list_z_eqb eoid oid_ext_eku then
                              Some (mkCertExtFlags (ef_bc_critical st) (ef_ca_true st) (ef_pathlen_set st)
                                      (ef_has_key_usage st) (ef_key_cert_sign st) (ef_crl_sign st)
                                      (ef_has_ski st) true (ef_has_aki st))
                            else if list_z_eqb eoid oid_ext_aki then
                              Some (mkCertExtFlags (ef_bc_critical st) (ef_ca_true st) (ef_pathlen_set st)
                                      (ef_has_key_usage st) (ef_key_cert_sign st) (ef_crl_sign st)
                                      (ef_has_ski st) (ef_has_eku st) true)
                            else Some st in
                          match next_st with
                          | Some st' => parse_cert_extensions_loop fuel' cert (epos + eh + ed)%nat tbs_end st'
                          | None => None
                          end
                    | None => None
                    end
                | None => None
                end
            | None => None
            end
        | None => None
        end
  end.

Definition parse_cert_version (tbs_body : list Z) : option (Z * nat) :=
  match parse_id_len tbs_body CLASS_CONTEXT_SPECIFIC 0 with
  | Some (vh, vd) =>
      match parse_integer (firstn vd (skipn vh tbs_body)) CLASS_UNIVERSAL ASN1_TYPE_INTEGER false with
      | Some (ih, idlen) =>
          if Nat.eqb (ih + idlen) vd && Nat.eqb idlen 1 then
            match skipn (vh + ih) tbs_body with
            | ver :: _ => Some (ver, (vh + vd)%nat)
            | [] => None
            end
          else None
      | None => None
      end
  | None => None
  end.

Lemma parse_cert_version_bounds :
  forall tbs_body ver v_eaten,
    parse_cert_version tbs_body = Some (ver, v_eaten) ->
    (v_eaten <= length tbs_body)%nat.
Proof.
  intros tbs_body ver v_eaten H. unfold parse_cert_version in H.
  destruct (parse_id_len tbs_body CLASS_CONTEXT_SPECIFIC 0) as [[vh vd] |] eqn:Hid; [| discriminate].
  apply der_id_len_bounds in Hid as [_ [Hle _]].
  destruct (parse_integer (firstn vd (skipn vh tbs_body)) CLASS_UNIVERSAL ASN1_TYPE_INTEGER false) as [[ih idlen] |];
    [| discriminate].
  destruct (Nat.eqb (ih + idlen) vd && Nat.eqb idlen 1); [| discriminate].
  destruct (skipn (vh + ih) tbs_body); [discriminate |].
  inversion H; subst. lia.
Qed.

Record CertCtx : Type := mkCertCtx {
  c_tbs_start : nat;
  c_tbs_len : nat;
  c_version : Z;
  c_serial_start : nat;
  c_serial_len : nat;
  c_tbs_sig_alg_start : nat;
  c_tbs_sig_alg_len : nat;
  c_issuer_start : nat;
  c_issuer_len : nat;
  c_not_before : Z;
  c_not_after : Z;
  c_subject_start : nat;
  c_subject_len : nat;
  c_subject_issuer_identical : bool;
  c_spki_start : nat;
  c_spki_len : nat;
  c_spki_pub_key_start : nat;
  c_spki_pub_key_len : nat;
  c_spki_alg : Z;
  c_ec_curve : Z;
  c_ec_order_bit_len : Z;
  c_ec_compression : Z;
  c_ecc_raw_x_off : nat;
  c_ecc_raw_x_len : nat;
  c_ecc_raw_y_off : nat;
  c_ecc_raw_y_len : nat;
  c_ed25519_raw_pub_off : nat;
  c_ed25519_raw_pub_len : nat;
  c_sig_alg_start : nat;
  c_sig_alg_len : nat;
  c_sig_alg : Z;
  c_hash_alg : Z;
  c_sig_start : nat;
  c_sig_len : nat;
  c_sig_r_off : nat;
  c_sig_r_len : nat;
  c_sig_s_off : nat;
  c_sig_s_len : nat;
  c_bc_critical : bool;
  c_ca_true : bool;
  c_pathlen_set : bool;
  c_has_key_usage : bool;
  c_key_cert_sign : bool;
  c_crl_sign : bool;
  c_has_ski : bool;
  c_has_eku : bool;
  c_has_aki : bool
}.

Record SpkiParsed : Type := mkSpkiParsed {
  sp_alg : Z;
  sp_curve : Z;
  sp_order_bit_len : Z;
  sp_compression : Z;
  sp_x_off : nat;
  sp_x_len : nat;
  sp_y_off : nat;
  sp_y_len : nat;
  sp_ed_off : nat;
  sp_ed_len : nat
}.

Definition parse_spki_body (cert : list Z) (sp_pos sp_end : nat)
  : option (nat * nat * SpkiParsed) :=
  match parse_id_len (firstn (sp_end - sp_pos) (skipn sp_pos cert)) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE with
  | Some (alg_h, alg_d) =>
      let alg_body := firstn alg_d (skipn (sp_pos + alg_h) cert) in
      match parse_id_len alg_body CLASS_UNIVERSAL ASN1_TYPE_OID with
      | Some (oh, od) =>
          let spki_oid := firstn (oh + od) alg_body in
          let spki_param := skipn (oh + od) alg_body in
          let pk_off := (sp_pos + alg_h + alg_d)%nat in
          let pk_len := (sp_end - pk_off)%nat in
          let pk_slice := firstn pk_len (skipn pk_off cert) in
          match parse_id_len pk_slice CLASS_UNIVERSAL ASN1_TYPE_BIT_STRING with
          | Some (pkh, pkd) =>
              if negb (Nat.eqb (pk_off + pkh + pkd) sp_end) || Nat.ltb pkd 2 then None
              else
                match skipn pkh pk_slice with
                | pad :: _ =>
                    if negb (pad =? 0) then None
                    else
                      let pk_raw_off := (pk_off + pkh + 1)%nat in
                      let pk_raw_len := (pkd - 1)%nat in
                      if list_z_eqb spki_oid oid_ec_pubkey then
                        match
                          if list_z_eqb spki_param oid_secp384r1 then
                            Some (48%nat, CURVE_SECP384R1, 384)
                          else if list_z_eqb spki_param oid_secp256r1 then
                            Some (32%nat, CURVE_SECP256R1, 256)
                          else None
                        with
                        | Some (coord_len, curve_id, order_bits) =>
                            if negb (Nat.eqb pk_raw_len (1 + 2 * coord_len)%nat) then None
                            else
                              match skipn pk_raw_off cert with
                              | comp :: _ =>
                                  if negb (comp =? 4) then None
                                  else
                                    Some (pk_off, pk_len,
                                          mkSpkiParsed SPKI_ALG_ECPUBKEY curve_id order_bits 4
                                            (pk_raw_off + 1)%nat coord_len
                                            (pk_raw_off + 1 + coord_len)%nat coord_len 0%nat 0%nat)
                              | [] => None
                              end
                        | None => None
                        end
                      else if list_z_eqb spki_oid oid_ed25519 then
                        if negb (Nat.eqb (length spki_param) 0) || negb (Nat.eqb pk_raw_len 32) then None
                        else
                          Some (pk_off, pk_len,
                                mkSpkiParsed SPKI_ALG_ED25519 0 0 0 0%nat 0%nat 0%nat 0%nat pk_raw_off 32%nat)
                      else None
                | [] => None
                end
          | None => None
          end
      | None => None
      end
  | None => None
  end.

Lemma parse_spki_body_bounds :
  forall cert sp_pos sp_end pk_off pk_len sp,
    (sp_pos <= sp_end <= length cert)%nat ->
    parse_spki_body cert sp_pos sp_end = Some (pk_off, pk_len, sp) ->
    (pk_off + pk_len <= sp_end)%nat.
Proof.
  intros cert sp_pos sp_end pk_off pk_len sp Hse H.
  unfold parse_spki_body in H.
  destruct (parse_id_len (firstn (sp_end - sp_pos) (skipn sp_pos cert)) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE)
    as [[alg_h alg_d] |] eqn:Halg; [| discriminate].
  apply der_id_len_bounds in Halg as [_ [Halg_le _]].
  rewrite length_slice in Halg_le by lia.
  destruct (parse_id_len (firstn alg_d (skipn (sp_pos + alg_h) cert)) CLASS_UNIVERSAL ASN1_TYPE_OID)
    as [[oh od] |]; [| discriminate].
  destruct (parse_id_len (firstn (sp_end - (sp_pos + alg_h + alg_d)) (skipn (sp_pos + alg_h + alg_d) cert))
                         CLASS_UNIVERSAL ASN1_TYPE_BIT_STRING) as [[pkh pkd] |]; [| discriminate].
  destruct (negb (Nat.eqb (sp_pos + alg_h + alg_d + pkh + pkd) sp_end) || Nat.ltb pkd 2); [discriminate |].
  destruct (skipn pkh (firstn (sp_end - (sp_pos + alg_h + alg_d)) (skipn (sp_pos + alg_h + alg_d) cert)))
    as [| pad _]; [discriminate |].
  destruct (negb (pad =? 0)); [discriminate |].
  destruct (list_z_eqb (firstn (oh + od) (firstn alg_d (skipn (sp_pos + alg_h) cert))) oid_ec_pubkey).
  - match goal with
    | H' : match ?m with Some _ => _ | None => None end = _ |- _ =>
        destruct m as [[[cl cid] ob] |]; [| discriminate]
    end.
    destruct (negb (Nat.eqb (pkd - 1) (1 + 2 * cl))); [discriminate |].
    destruct (skipn (sp_pos + alg_h + alg_d + pkh + 1) cert) as [| comp _]; [discriminate |].
    destruct (negb (comp =? 4)); [discriminate |].
    inversion H; subst. lia.
  - destruct (list_z_eqb (firstn (oh + od) (firstn alg_d (skipn (sp_pos + alg_h) cert))) oid_ed25519);
      [| discriminate].
    destruct (negb (Nat.eqb (length (skipn (oh + od) (firstn alg_d (skipn (sp_pos + alg_h) cert)))) 0)
              || negb (Nat.eqb (pkd - 1) 32)); [discriminate |].
    inversion H; subst. lia.
Qed.

Definition parse_x509_cert (cert : list Z) : option CertCtx :=
  let total_len := length cert in
  if Nat.eqb total_len 0 then None
  else
    match parse_id_len cert CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE with
    | Some (seq_h, seq_d) =>
        if negb (Nat.eqb (seq_h + seq_d) total_len) then None
        else
          match parse_id_len (skipn seq_h cert) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE with
          | Some (tbs_h, tbs_d) =>
              let tbs_start := seq_h in
              let tbs_len := (tbs_h + tbs_d)%nat in
              let tbs_pos0 := (seq_h + tbs_h)%nat in
              let tbs_end := (seq_h + tbs_h + tbs_d)%nat in
              match parse_cert_version (firstn tbs_d (skipn tbs_pos0 cert)) with
              | Some (ver, v_eaten) =>
                  if negb (ver =? 2) then None
                  else
                    let pos1 := (tbs_pos0 + v_eaten)%nat in
                    match parse_integer (firstn (tbs_end - pos1) (skipn pos1 cert))
                                        CLASS_UNIVERSAL ASN1_TYPE_INTEGER false with
                    | Some (sh, sd) =>
                        let serial_start := (pos1 + sh)%nat in
                        let serial_len := sd in
                        let pos2 := (pos1 + sh + sd)%nat in
                        match parse_sig_alg_id (firstn (tbs_end - pos2) (skipn pos2 cert)) with
                        | Some (sa_len, sig_alg, hash_alg) =>
                            let tbs_sa_start := pos2 in
                            let tbs_sa_len := sa_len in
                            let pos3 := (pos2 + sa_len)%nat in
                            match parse_id_len (firstn (tbs_end - pos3) (skipn pos3 cert))
                                               CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE with
                            | Some (iss_h, iss_d) =>
                                if Nat.eqb iss_d 0 then None
                                else
                                  let issuer_start := pos3 in
                                  let issuer_len := (iss_h + iss_d)%nat in
                                  let pos4 := (pos3 + iss_h + iss_d)%nat in
                                  match parse_id_len (firstn (tbs_end - pos4) (skipn pos4 cert))
                                                     CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE with
                                  | Some (val_h, val_d) =>
                                      let vpos0 := (pos4 + val_h)%nat in
                                      let vend := (pos4 + val_h + val_d)%nat in
                                      match parse_time (firstn (vend - vpos0) (skipn vpos0 cert)) with
                                      | Some (nb_eaten, nb_u64) =>
                                          let vpos1 := (vpos0 + nb_eaten)%nat in
                                          match parse_time (firstn (vend - vpos1) (skipn vpos1 cert)) with
                                          | Some (na_eaten, na_u64) =>
                                              if negb (Nat.eqb (vpos1 + na_eaten) vend) || (na_u64 <=? nb_u64) then None
                                              else
                                                let pos5 := vend in
                                                match parse_id_len (firstn (tbs_end - pos5) (skipn pos5 cert))
                                                                   CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE with
                                                | Some (sub_h, sub_d) =>
                                                    let subject_start := pos5 in
                                                    let subject_len := (sub_h + sub_d)%nat in
                                                    let iss_slice := firstn issuer_len (skipn issuer_start cert) in
                                                    let sub_slice := firstn subject_len (skipn subject_start cert) in
                                                    let sub_iss_id := list_z_eqb iss_slice sub_slice in
                                                    let pos6 := (pos5 + sub_h + sub_d)%nat in
                                                    match parse_id_len (firstn (tbs_end - pos6) (skipn pos6 cert))
                                                                       CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE with
                                                    | Some (sp_h, sp_d) =>
                                                        let spki_start := pos6 in
                                                        let spki_len := (sp_h + sp_d)%nat in
                                                        let sp_pos := (pos6 + sp_h)%nat in
                                                        let sp_end := (pos6 + sp_h + sp_d)%nat in
                                                        match parse_spki_body cert sp_pos sp_end with
                                                        | Some (pk_off, pk_len, sp) =>
                                                            let pos7 := sp_end in
                                                            match
                                                              if Nat.ltb pos7 tbs_end then
                                                                match parse_id_len (firstn (tbs_end - pos7) (skipn pos7 cert))
                                                                                   CLASS_CONTEXT_SPECIFIC 3 with
                                                                | Some (exh, exd) =>
                                                                    if negb (Nat.eqb (pos7 + exh + exd) tbs_end) then None
                                                                    else
                                                                      let ext_seq_off := (pos7 + exh)%nat in
                                                                      match parse_id_len (firstn (tbs_end - ext_seq_off) (skipn ext_seq_off cert))
                                                                                         CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE with
                                                                      | Some (esh, esd) =>
                                                                          if negb (Nat.eqb (ext_seq_off + esh + esd) tbs_end) || Nat.eqb esd 0 then None
                                                                          else
                                                                            let epos0 := (ext_seq_off + esh)%nat in
                                                                            parse_cert_extensions_loop (tbs_end - epos0)%nat cert epos0 tbs_end init_cert_ext_flags
                                                                      | None => None
                                                                      end
                                                                | None => None
                                                                end
                                                              else Some init_cert_ext_flags
                                                            with
                                                            | Some ef =>
                                                                let off_sa := tbs_end in
                                                                if negb (Nat.leb (off_sa + tbs_sa_len) total_len) then None
                                                                else
                                                                  let inner_sa := firstn tbs_sa_len (skipn tbs_sa_start cert) in
                                                                  let outer_sa := firstn tbs_sa_len (skipn off_sa cert) in
                                                                  if bufs_differ inner_sa outer_sa then None
                                                                  else
                                                                    let off_sig := (off_sa + tbs_sa_len)%nat in
                                                                    let rem_len := (total_len - off_sig)%nat in
                                                                    match
                                                                      if sig_alg =? SIG_ALG_ECDSA then
                                                                        parse_ecdsa_sig_value cert off_sig rem_len
                                                                      else if sig_alg =? SIG_ALG_ED25519 then
                                                                        parse_ed25519_sig_value cert off_sig rem_len
                                                                      else None
                                                                    with
                                                                    | Some (sig_eaten, r_off, r_len, s_off, s_len) =>
                                                                        if negb (Nat.eqb sig_eaten rem_len) then None
                                                                        else
                                                                          Some (mkCertCtx
                                                                            tbs_start tbs_len ver
                                                                            serial_start serial_len
                                                                            tbs_sa_start tbs_sa_len
                                                                            issuer_start issuer_len
                                                                            nb_u64 na_u64
                                                                            subject_start subject_len sub_iss_id
                                                                            spki_start spki_len
                                                                            pk_off pk_len
                                                                            (sp_alg sp) (sp_curve sp) (sp_order_bit_len sp) (sp_compression sp)
                                                                            (sp_x_off sp) (sp_x_len sp) (sp_y_off sp) (sp_y_len sp)
                                                                            (sp_ed_off sp) (sp_ed_len sp)
                                                                            off_sa tbs_sa_len sig_alg hash_alg
                                                                            off_sig sig_eaten r_off r_len s_off s_len
                                                                            (ef_bc_critical ef) (ef_ca_true ef) (ef_pathlen_set ef)
                                                                            (ef_has_key_usage ef) (ef_key_cert_sign ef) (ef_crl_sign ef)
                                                                            (ef_has_ski ef) (ef_has_eku ef) (ef_has_aki ef))
                                                                    | None => None
                                                                    end
                                                            | None => None
                                                            end
                                                        | None => None
                                                        end
                                                    | None => None
                                                    end
                                                | None => None
                                                end
                                          | None => None
                                          end
                                      | None => None
                                      end
                                  | None => None
                                  end
                            | None => None
                            end
                        | None => None
                        end
                    | None => None
                    end
              | None => None
              end
          | None => None
          end
    | None => None
    end.

(** ** 3-Way Relaxed Streaming Wrapper Result (synchronized with c/x509-parser.h)
 *
 * Matches ANSSI x509-parser.h return contract:
 *   - RelaxedOk ctx eaten            <-> return 0, eaten = hdr + clen, ctx populated
 *   - RelaxedNotSeq                  <-> return +1, buffer does not start with SEQUENCE
 *   - RelaxedInvalidAfterSeq eaten   <-> return <0, outer SEQUENCE valid (eaten set),
 *                                        inner cert/CRL parsing failed
 *)

Inductive RelaxedResult (A : Type) : Type :=
| RelaxedOk (ctx : A) (eaten : nat)
| RelaxedNotSeq
| RelaxedInvalidAfterSeq (eaten : nat).

Arguments RelaxedOk {A} _ _.
Arguments RelaxedNotSeq {A}.
Arguments RelaxedInvalidAfterSeq {A} _.

Definition parse_x509_cert_relaxed_status (buf : list Z) : RelaxedResult CertCtx :=
  match parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE with
  | Some (hdr, clen) =>
      let eaten := (hdr + clen)%nat in
      match parse_x509_cert (firstn eaten buf) with
      | Some ctx => RelaxedOk ctx eaten
      | None => RelaxedInvalidAfterSeq eaten
      end
  | None => RelaxedNotSeq
  end.

Definition parse_x509_cert_relaxed (buf : list Z) : option (CertCtx * nat) :=
  match parse_x509_cert_relaxed_status buf with
  | RelaxedOk ctx eaten => Some (ctx, eaten)
  | RelaxedNotSeq => None
  | RelaxedInvalidAfterSeq _ => None
  end.

(** ** X.509v2 CRL Parser & Records *)

Record CrlExtFlags : Type := mkCrlExtFlags {
  rf_has_aki : bool;
  rf_has_crlnumber : bool;
  rf_crlnumber_start : nat;
  rf_crlnumber_len : nat
}.

Definition init_crl_ext_flags : CrlExtFlags :=
  mkCrlExtFlags false false 0%nat 0%nat.

Fixpoint parse_crl_extensions_loop (fuel : nat) (crl : list Z) (epos tbs_end : nat)
  (st : CrlExtFlags) : option CrlExtFlags :=
  match fuel with
  | O => if Nat.eqb epos tbs_end then Some st else None
  | S fuel' =>
      if Nat.eqb epos tbs_end then Some st
      else if Nat.ltb tbs_end epos then None
      else
        let slice := firstn (tbs_end - epos) (skipn epos crl) in
        match parse_id_len slice CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE with
        | Some (xh, xd) =>
            let ebody_off := (epos + xh)%nat in
            let ebody := firstn xd (skipn ebody_off crl) in
            match parse_id_len ebody CLASS_UNIVERSAL ASN1_TYPE_OID with
            | Some (oh, od) =>
                let eoid := firstn (oh + od) ebody in
                let rel0 := (oh + od)%nat in
                let erest0 := skipn rel0 ebody in
                match
                  match erest0 with
                  | b0 :: _ =>
                      if b0 =? ASN1_TYPE_BOOLEAN then
                        match parse_boolean erest0 with
                        | Some be => Some (rel0 + be)%nat
                        | None => None
                        end
                      else Some rel0
                  | [] => Some rel0
                  end
                with
                | Some rel1 =>
                    match parse_id_len (skipn rel1 ebody) CLASS_UNIVERSAL ASN1_TYPE_OCTET_STRING with
                    | Some (ovh, ovd) =>
                        if negb (Nat.eqb (rel1 + ovh + ovd) (length ebody)) then None
                        else
                          let val_off := (ebody_off + rel1 + ovh)%nat in
                          let next_st :=
                            if list_z_eqb eoid oid_ext_aki then
                              Some (mkCrlExtFlags true (rf_has_crlnumber st) (rf_crlnumber_start st) (rf_crlnumber_len st))
                            else if list_z_eqb eoid oid_ext_crl_number then
                              match parse_integer (firstn ovd (skipn val_off crl)) CLASS_UNIVERSAL ASN1_TYPE_INTEGER true with
                              | Some (cnh, cnd) =>
                                  if Nat.eqb (cnh + cnd) ovd then
                                    Some (mkCrlExtFlags (rf_has_aki st) true (val_off + cnh)%nat cnd)
                                  else None
                              | None => None
                              end
                            else Some st in
                          match next_st with
                          | Some st' => parse_crl_extensions_loop fuel' crl (epos + xh + xd)%nat tbs_end st'
                          | None => None
                          end
                    | None => None
                    end
                | None => None
                end
            | None => None
            end
        | None => None
        end
  end.

Record CrlCtx : Type := mkCrlCtx {
  r_tbs_start : nat;
  r_tbs_len : nat;
  r_version : Z;
  r_tbs_sig_alg_start : nat;
  r_tbs_sig_alg_len : nat;
  r_issuer_start : nat;
  r_issuer_len : nat;
  r_this_update : Z;
  r_next_update : Z;
  r_has_revoked_certs : bool;
  r_has_aki : bool;
  r_has_crlnumber : bool;
  r_crlnumber_start : nat;
  r_crlnumber_len : nat;
  r_sig_alg_start : nat;
  r_sig_alg_len : nat;
  r_sig_alg : Z;
  r_hash_alg : Z;
  r_sig_start : nat;
  r_sig_len : nat;
  r_ecdsa_r_off : nat;
  r_ecdsa_r_len : nat;
  r_ecdsa_s_off : nat;
  r_ecdsa_s_len : nat
}.

Definition parse_x509_crl (crl : list Z) : option CrlCtx :=
  let total_len := length crl in
  if Nat.eqb total_len 0 then None
  else
    match parse_id_len crl CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE with
    | Some (seq_h, seq_d) =>
        if negb (Nat.eqb (seq_h + seq_d) total_len) then None
        else
          match parse_id_len (skipn seq_h crl) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE with
          | Some (tbs_h, tbs_d) =>
              let tbs_start := seq_h in
              let tbs_len := (tbs_h + tbs_d)%nat in
              let pos0 := (seq_h + tbs_h)%nat in
              let tbs_end := (seq_h + tbs_h + tbs_d)%nat in
              match parse_integer (firstn (tbs_end - pos0) (skipn pos0 crl))
                                  CLASS_UNIVERSAL ASN1_TYPE_INTEGER false with
              | Some (vh, vd) =>
                  if negb (Nat.eqb vd 1) then None
                  else
                    match skipn (pos0 + vh) crl with
                    | ver :: _ =>
                        if negb (ver =? 1) then None
                        else
                          let pos1 := (pos0 + vh + vd)%nat in
                          match parse_sig_alg_id (firstn (tbs_end - pos1) (skipn pos1 crl)) with
                          | Some (sa_len, sig_alg, hash_alg) =>
                              let tbs_sa_start := pos1 in
                              let tbs_sa_len := sa_len in
                              let pos2 := (pos1 + sa_len)%nat in
                              match parse_id_len (firstn (tbs_end - pos2) (skipn pos2 crl))
                                                 CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE with
                              | Some (ih, idlen) =>
                                  if Nat.eqb idlen 0 then None
                                  else
                                    let issuer_start := pos2 in
                                    let issuer_len := (ih + idlen)%nat in
                                    let pos3 := (pos2 + ih + idlen)%nat in
                                    match parse_time (firstn (tbs_end - pos3) (skipn pos3 crl)) with
                                    | Some (tu_eaten, tu_u64) =>
                                        let pos4 := (pos3 + tu_eaten)%nat in
                                        match parse_time (firstn (tbs_end - pos4) (skipn pos4 crl)) with
                                        | Some (nu_eaten, nu_u64) =>
                                            if nu_u64 <=? tu_u64 then None
                                            else
                                              let pos5 := (pos4 + nu_eaten)%nat in
                                              match
                                                if Nat.ltb pos5 tbs_end then
                                                  match skipn pos5 crl with
                                                  | b :: _ =>
                                                      if b =? 48 then
                                                        match parse_id_len (firstn (tbs_end - pos5) (skipn pos5 crl))
                                                                           CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE with
                                                        | Some (rh, rd) =>
                                                            if Nat.eqb rd 0 then None
                                                            else Some (true, (pos5 + rh + rd)%nat)
                                                        | None => None
                                                        end
                                                      else Some (false, pos5)
                                                  | [] => Some (false, pos5)
                                                  end
                                                else Some (false, pos5)
                                              with
                                              | Some (has_rev, pos6) =>
                                                  match
                                                    if Nat.ltb pos6 tbs_end then
                                                      match parse_id_len (firstn (tbs_end - pos6) (skipn pos6 crl))
                                                                         CLASS_CONTEXT_SPECIFIC 0 with
                                                      | Some (eh, ed) =>
                                                          if negb (Nat.eqb (pos6 + eh + ed) tbs_end) then None
                                                          else
                                                            let es_off := (pos6 + eh)%nat in
                                                            match parse_id_len (firstn (tbs_end - es_off) (skipn es_off crl))
                                                                               CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE with
                                                            | Some (esh, esd) =>
                                                                if negb (Nat.eqb (es_off + esh + esd) tbs_end) || Nat.eqb esd 0 then None
                                                                else
                                                                  let epos0 := (es_off + esh)%nat in
                                                                  parse_crl_extensions_loop (tbs_end - epos0)%nat crl epos0 tbs_end init_crl_ext_flags
                                                            | None => None
                                                            end
                                                      | None => None
                                                      end
                                                    else Some init_crl_ext_flags
                                                  with
                                                  | Some rf =>
                                                      let off_sa := tbs_end in
                                                      if negb (Nat.leb (off_sa + tbs_sa_len) total_len) then None
                                                      else
                                                        let inner_sa := firstn tbs_sa_len (skipn tbs_sa_start crl) in
                                                        let outer_sa := firstn tbs_sa_len (skipn off_sa crl) in
                                                        if bufs_differ inner_sa outer_sa then None
                                                        else
                                                          let off_sig := (off_sa + tbs_sa_len)%nat in
                                                          let rem_len := (total_len - off_sig)%nat in
                                                          if negb (sig_alg =? SIG_ALG_ECDSA) then None
                                                          else
                                                            match parse_ecdsa_sig_value crl off_sig rem_len with
                                                            | Some (sig_eaten, r_off, r_len, s_off, s_len) =>
                                                                if negb (Nat.eqb sig_eaten rem_len) then None
                                                                else
                                                                  Some (mkCrlCtx
                                                                    tbs_start tbs_len ver
                                                                    tbs_sa_start tbs_sa_len
                                                                    issuer_start issuer_len
                                                                    tu_u64 nu_u64
                                                                    has_rev (rf_has_aki rf)
                                                                    (rf_has_crlnumber rf) (rf_crlnumber_start rf) (rf_crlnumber_len rf)
                                                                    off_sa tbs_sa_len sig_alg hash_alg
                                                                    off_sig sig_eaten r_off r_len s_off s_len)
                                                            | None => None
                                                            end
                                                  | None => None
                                                  end
                                              | None => None
                                              end
                                        | None => None
                                        end
                                    | None => None
                                    end
                              | None => None
                              end
                          | None => None
                          end
                    | [] => None
                    end
              | None => None
              end
          | None => None
          end
    | None => None
    end.

Definition parse_x509_crl_relaxed_status (buf : list Z) : RelaxedResult CrlCtx :=
  match parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE with
  | Some (hdr, clen) =>
      let eaten := (hdr + clen)%nat in
      match parse_x509_crl (firstn eaten buf) with
      | Some ctx => RelaxedOk ctx eaten
      | None => RelaxedInvalidAfterSeq eaten
      end
  | None => RelaxedNotSeq
  end.

Definition parse_x509_crl_relaxed (buf : list Z) : option (CrlCtx * nat) :=
  match parse_x509_crl_relaxed_status buf with
  | RelaxedOk ctx eaten => Some (ctx, eaten)
  | RelaxedNotSeq => None
  | RelaxedInvalidAfterSeq _ => None
  end.

(** ** Universal X.509v3 Certificate & X.509v2 CRL Grammar Theorems *)

Theorem cert_relaxed_eaten_bounds :
  forall (buf : list Z) (ctx : CertCtx) (eaten : nat),
    parse_x509_cert_relaxed buf = Some (ctx, eaten) ->
    (0 < eaten <= length buf)%nat.
Proof.
  intros buf ctx eaten H. unfold parse_x509_cert_relaxed, parse_x509_cert_relaxed_status in H.
  destruct (parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[hdr clen] |] eqn:Hid;
    [| discriminate].
  destruct (parse_x509_cert (firstn (hdr + clen) buf)); [| discriminate].
  inversion H; subst.
  apply der_id_len_bounds in Hid as [Hh [Hle _]]. lia.
Qed.

Theorem cert_relaxed_status_spec :
  forall (buf : list Z),
    (parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE = None ->
     parse_x509_cert_relaxed_status buf = RelaxedNotSeq) /\
    (forall hdr clen,
       parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE = Some (hdr, clen) ->
       parse_x509_cert (firstn (hdr + clen) buf) = None ->
       parse_x509_cert_relaxed_status buf = RelaxedInvalidAfterSeq (hdr + clen)%nat /\
       (0 < hdr + clen <= length buf)%nat) /\
    (forall ctx eaten,
       parse_x509_cert_relaxed_status buf = RelaxedOk ctx eaten ->
       (0 < eaten <= length buf)%nat) /\
    (forall eaten,
       parse_x509_cert_relaxed_status buf = RelaxedInvalidAfterSeq eaten ->
       (0 < eaten <= length buf)%nat).
Proof.
  intro buf. split; [| split; [| split]].
  - intro Hnone. unfold parse_x509_cert_relaxed_status. rewrite Hnone. reflexivity.
  - intros hdr clen Hid Hbad. unfold parse_x509_cert_relaxed_status.
    rewrite Hid, Hbad. split; [reflexivity |].
    apply der_id_len_bounds in Hid as [Hh [Hle _]]. lia.
  - intros ctx eaten H. unfold parse_x509_cert_relaxed_status in H.
    destruct (parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[hdr clen] |] eqn:Hid;
      [| discriminate].
    destruct (parse_x509_cert (firstn (hdr + clen) buf)); [| discriminate].
    inversion H; subst. apply der_id_len_bounds in Hid as [Hh [Hle _]]. lia.
  - intros eaten H. unfold parse_x509_cert_relaxed_status in H.
    destruct (parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[hdr clen] |] eqn:Hid;
      [| discriminate].
    destruct (parse_x509_cert (firstn (hdr + clen) buf)); [discriminate |].
    inversion H; subst. apply der_id_len_bounds in Hid as [Hh [Hle _]]. lia.
Qed.

Theorem cert_rejects_trailing_bytes :
  forall (buf : list Z) (seq_h seq_d : nat),
    parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE = Some (seq_h, seq_d) ->
    (seq_h + seq_d < length buf)%nat ->
    parse_x509_cert buf = None.
Proof.
  intros buf seq_h seq_d Hid Hlt. unfold parse_x509_cert.
  destruct (Nat.eqb (length buf) 0); [reflexivity |].
  rewrite Hid.
  replace (Nat.eqb (seq_h + seq_d) (length buf)) with false by (symmetry; apply Nat.eqb_neq; lia).
  reflexivity.
Qed.

Theorem cert_appended_trailing_bytes_rejected :
  forall (cert extra : list Z) (ctx : CertCtx),
    parse_x509_cert cert = Some ctx ->
    extra <> [] ->
    parse_x509_cert (cert ++ extra) = None.
Proof.
  intros cert extra ctx H Hne.
  unfold parse_x509_cert in H.
  destruct (Nat.eqb (length cert) 0); [discriminate |].
  destruct (parse_id_len cert CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[seq_h seq_d] |] eqn:Hid;
    [| discriminate].
  destruct (Nat.eqb (seq_h + seq_d) (length cert)) eqn:Heq; simpl in H; [| discriminate].
  apply Nat.eqb_eq in Heq.
  eapply cert_rejects_trailing_bytes.
  - apply (parse_id_len_app cert extra CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE seq_h seq_d Hid).
  - rewrite length_app. destruct extra; [contradiction | simpl; lia].
Qed.

Theorem cert_rejects_non_v3 :
  forall (buf : list Z) (seq_h seq_d tbs_h tbs_d : nat) (ver : Z) (v_eaten : nat),
    parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE = Some (seq_h, seq_d) ->
    parse_id_len (skipn seq_h buf) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE = Some (tbs_h, tbs_d) ->
    parse_cert_version (firstn tbs_d (skipn (seq_h + tbs_h) buf)) = Some (ver, v_eaten) ->
    ver <> 2 ->
    parse_x509_cert buf = None.
Proof.
  intros buf seq_h seq_d tbs_h tbs_d ver v_eaten Hseq Htbs Hver Hneq.
  unfold parse_x509_cert.
  destruct (Nat.eqb (length buf) 0); [reflexivity |].
  rewrite Hseq.
  destruct (negb (Nat.eqb (seq_h + seq_d) (length buf))); [reflexivity |].
  rewrite Htbs, Hver.
  replace (ver =? 2) with false by (symmetry; apply Z.eqb_neq; exact Hneq).
  reflexivity.
Qed.

Theorem cert_valid_implies_v3 :
  forall (buf : list Z) (ctx : CertCtx),
    parse_x509_cert buf = Some ctx ->
    c_version ctx = 2.
Proof.
  intros buf ctx H. unfold parse_x509_cert in H. cbv zeta in H.
  destruct (Nat.eqb (length buf) 0); [discriminate |].
  destruct (parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[seq_h seq_d] |]; [| discriminate].
  destruct (negb (Nat.eqb (seq_h + seq_d) (length buf))); [discriminate |].
  destruct (parse_id_len (skipn seq_h buf) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[tbs_h tbs_d] |]; [| discriminate].
  destruct (parse_cert_version (firstn tbs_d (skipn (seq_h + tbs_h) buf))) as [[ver v_eaten] |]; [| discriminate].
  destruct (ver =? 2) eqn:Hv; simpl negb in H; cbv iota in H; [| discriminate].
  apply Z.eqb_eq in Hv; subst ver.
  destruct (parse_integer _ _ _ _) as [[sh sd] |]; [| discriminate].
  destruct (parse_sig_alg_id _) as [[[sa_len sig_alg] hash_alg] |]; [| discriminate].
  destruct (parse_id_len (firstn _ (skipn _ buf)) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[iss_h iss_d] |]; [| discriminate].
  destruct (Nat.eqb iss_d 0); [discriminate |].
  destruct (parse_id_len (firstn _ (skipn _ buf)) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[val_h val_d] |]; [| discriminate].
  destruct (parse_time _) as [[nb_eaten nb_u64] |]; [| discriminate].
  destruct (parse_time _) as [[na_eaten na_u64] |]; [| discriminate].
  destruct (negb (Nat.eqb _ _) || (na_u64 <=? nb_u64)); [discriminate |].
  destruct (parse_id_len (firstn _ (skipn _ buf)) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[sub_h sub_d] |]; [| discriminate].
  destruct (parse_id_len (firstn _ (skipn _ buf)) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[sp_h sp_d] |]; [| discriminate].
  destruct (parse_spki_body _ _ _) as [[[pk_off pk_len] sp] |]; [| discriminate].
  match goal with
  | H' : match ?m with Some _ => _ | None => None end = Some _ |- _ =>
      destruct m as [ef |]; [| discriminate]
  end.
  destruct (negb (Nat.leb _ _)); [discriminate |].
  destruct (bufs_differ _ _); [discriminate |].
  match goal with
  | H' : match ?m with Some _ => _ | None => None end = Some _ |- _ =>
      destruct m as [[[[[sig_eaten r_off] r_len] s_off] s_len] |]; [| discriminate]
  end.
  destruct (negb (Nat.eqb _ _)); [discriminate |].
  inversion H; reflexivity.
Qed.

Theorem cert_valid_implies_validity_ordered :
  forall (buf : list Z) (ctx : CertCtx),
    parse_x509_cert buf = Some ctx ->
    c_not_before ctx < c_not_after ctx.
Proof.
  intros buf ctx H. unfold parse_x509_cert in H. cbv zeta in H.
  destruct (Nat.eqb (length buf) 0); [discriminate |].
  destruct (parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[seq_h seq_d] |]; [| discriminate].
  destruct (negb (Nat.eqb (seq_h + seq_d) (length buf))); [discriminate |].
  destruct (parse_id_len (skipn seq_h buf) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[tbs_h tbs_d] |]; [| discriminate].
  destruct (parse_cert_version (firstn tbs_d (skipn (seq_h + tbs_h) buf))) as [[ver v_eaten] |]; [| discriminate].
  destruct (negb (ver =? 2)); [discriminate |].
  destruct (parse_integer _ _ _ _) as [[sh sd] |]; [| discriminate].
  destruct (parse_sig_alg_id _) as [[[sa_len sig_alg] hash_alg] |]; [| discriminate].
  destruct (parse_id_len (firstn _ (skipn _ buf)) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[iss_h iss_d] |]; [| discriminate].
  destruct (Nat.eqb iss_d 0); [discriminate |].
  destruct (parse_id_len (firstn _ (skipn _ buf)) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[val_h val_d] |]; [| discriminate].
  destruct (parse_time _) as [[nb_eaten nb_u64] |]; [| discriminate].
  destruct (parse_time _) as [[na_eaten na_u64] |]; [| discriminate].
  destruct (negb (Nat.eqb _ _) || (na_u64 <=? nb_u64)) eqn:Hord; [discriminate |].
  apply Bool.orb_false_iff in Hord as [_ Hord].
  apply Z.leb_gt in Hord.
  destruct (parse_id_len (firstn _ (skipn _ buf)) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[sub_h sub_d] |]; [| discriminate].
  destruct (parse_id_len (firstn _ (skipn _ buf)) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[sp_h sp_d] |]; [| discriminate].
  destruct (parse_spki_body _ _ _) as [[[pk_off pk_len] sp] |]; [| discriminate].
  match goal with
  | H' : match ?m with Some _ => _ | None => None end = Some _ |- _ =>
      destruct m as [ef |]; [| discriminate]
  end.
  destruct (negb (Nat.leb _ _)); [discriminate |].
  destruct (bufs_differ _ _); [discriminate |].
  match goal with
  | H' : match ?m with Some _ => _ | None => None end = Some _ |- _ =>
      destruct m as [[[[[sig_eaten r_off] r_len] s_off] s_len] |]; [| discriminate]
  end.
  destruct (negb (Nat.eqb _ _)); [discriminate |].
  inversion H; subst; simpl. exact Hord.
Qed.

Lemma parse_integer_bounds :
  forall buf cls ty nn hdr dlen,
    parse_integer buf cls ty nn = Some (hdr, dlen) ->
    (hdr + dlen <= length buf)%nat.
Proof.
  intros buf cls ty nn hdr dlen H. unfold parse_integer in H.
  destruct (parse_id_len buf cls ty) as [[h d] |] eqn:Hid; [| discriminate].
  apply der_id_len_bounds in Hid as [_ [Hle _]].
  destruct (Nat.eqb d 0); [discriminate |].
  destruct (check_minimal_int_bytes (firstn d (skipn h buf))); simpl in H; [| discriminate].
  destruct nn.
  - destruct (firstn d (skipn h buf)) as [| b0 _]; [discriminate |].
    destruct (128 <=? b0); [discriminate |].
    inversion H; subst; exact Hle.
  - inversion H; subst; exact Hle.
Qed.

Theorem cert_rejects_sig_alg_mismatch :
  forall (buf : list Z) (ctx : CertCtx),
    parse_x509_cert buf = Some ctx ->
    c_tbs_sig_alg_len ctx = c_sig_alg_len ctx /\
    firstn (c_tbs_sig_alg_len ctx) (skipn (c_tbs_sig_alg_start ctx) buf) =
    firstn (c_sig_alg_len ctx) (skipn (c_sig_alg_start ctx) buf).
Proof.
  intros buf ctx H. unfold parse_x509_cert in H. cbv zeta in H.
  destruct (Nat.eqb (length buf) 0); [discriminate |].
  destruct (parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[seq_h seq_d] |] eqn:Hseq; [| discriminate].
  destruct (Nat.eqb (seq_h + seq_d) (length buf)) eqn:Htot; simpl negb in H; cbv iota in H; [| discriminate].
  apply Nat.eqb_eq in Htot.
  destruct (parse_id_len (skipn seq_h buf) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[tbs_h tbs_d] |] eqn:Htbs; [| discriminate].
  apply der_id_len_bounds in Htbs as [_ [Htbs_le _]]. rewrite length_skipn in Htbs_le.
  destruct (parse_cert_version (firstn tbs_d (skipn (seq_h + tbs_h) buf))) as [[ver v_eaten] |] eqn:Hver; [| discriminate].
  apply parse_cert_version_bounds in Hver. rewrite length_firstn, length_skipn in Hver.
  destruct (ver =? 2); simpl negb in H; cbv iota in H; [| discriminate].
  destruct (parse_integer (firstn (seq_h + tbs_h + tbs_d - (seq_h + tbs_h + v_eaten))
                                  (skipn (seq_h + tbs_h + v_eaten) buf))
                          CLASS_UNIVERSAL ASN1_TYPE_INTEGER false) as [[sh sd] |] eqn:Hser; [| discriminate].
  apply parse_integer_bounds in Hser. rewrite length_slice in Hser by lia.
  destruct (parse_sig_alg_id (firstn (seq_h + tbs_h + tbs_d - (seq_h + tbs_h + v_eaten + sh + sd))
                                     (skipn (seq_h + tbs_h + v_eaten + sh + sd) buf)))
    as [[[sa_len sig_alg] hash_alg] |] eqn:Hsa; [| discriminate].
  apply parse_sig_alg_id_bounds in Hsa. rewrite length_slice in Hsa by lia.
  destruct (parse_id_len (firstn _ (skipn _ buf)) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[iss_h iss_d] |]; [| discriminate].
  destruct (Nat.eqb iss_d 0); [discriminate |].
  destruct (parse_id_len (firstn _ (skipn _ buf)) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[val_h val_d] |]; [| discriminate].
  destruct (parse_time (firstn _ (skipn _ buf))) as [[nb_eaten nb_u64] |]; [| discriminate].
  destruct (parse_time (firstn _ (skipn _ buf))) as [[na_eaten na_u64] |]; [| discriminate].
  destruct (negb (Nat.eqb _ _) || (na_u64 <=? nb_u64)); [discriminate |].
  destruct (parse_id_len (firstn _ (skipn _ buf)) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[sub_h sub_d] |]; [| discriminate].
  destruct (parse_id_len (firstn _ (skipn _ buf)) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[sp_h sp_d] |]; [| discriminate].
  destruct (parse_spki_body buf _ _) as [[[pk_off pk_len] sp] |]; [| discriminate].
  match goal with
  | H' : match ?m with Some _ => _ | None => None end = Some _ |- _ =>
      destruct m as [ef |]; [| discriminate]
  end.
  destruct (Nat.leb (seq_h + tbs_h + tbs_d + sa_len) (length buf)) eqn:Hsa_out; simpl negb in H; cbv iota in H; [| discriminate].
  apply Nat.leb_le in Hsa_out.
  destruct (bufs_differ (firstn sa_len (skipn (seq_h + tbs_h + v_eaten + sh + sd) buf))
                        (firstn sa_len (skipn (seq_h + tbs_h + tbs_d) buf))) eqn:Hdiff; [discriminate |].
  match goal with
  | H' : match ?m with Some _ => _ | None => None end = Some _ |- _ =>
      destruct m as [[[[[sig_eaten r_off] r_len] s_off] s_len] |]; [| discriminate]
  end.
  destruct (negb (Nat.eqb sig_eaten _)); [discriminate |].
  inversion H; subst; simpl.
  split; [reflexivity |].
  apply bufs_differ_iff_neq.
  - rewrite !length_firstn_skipn_exact by lia. reflexivity.
  - exact Hdiff.
Qed.

Theorem cert_slices_in_bounds :
  forall (buf : list Z) (ctx : CertCtx),
    parse_x509_cert buf = Some ctx ->
    (c_tbs_start ctx + c_tbs_len ctx <= length buf)%nat /\
    (c_serial_start ctx + c_serial_len ctx <= length buf)%nat /\
    (c_tbs_sig_alg_start ctx + c_tbs_sig_alg_len ctx <= length buf)%nat /\
    (c_issuer_start ctx + c_issuer_len ctx <= length buf)%nat /\
    (c_subject_start ctx + c_subject_len ctx <= length buf)%nat /\
    (c_spki_start ctx + c_spki_len ctx <= length buf)%nat /\
    (c_spki_pub_key_start ctx + c_spki_pub_key_len ctx <= length buf)%nat /\
    (c_sig_alg_start ctx + c_sig_alg_len ctx <= length buf)%nat /\
    (c_sig_start ctx + c_sig_len ctx <= length buf)%nat.
Proof.
  intros buf ctx H. unfold parse_x509_cert in H. cbv zeta in H.
  destruct (Nat.eqb (length buf) 0); [discriminate |].
  destruct (parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[seq_h seq_d] |] eqn:Hseq; [| discriminate].
  destruct (Nat.eqb (seq_h + seq_d) (length buf)) eqn:Htot; simpl negb in H; cbv iota in H; [| discriminate].
  apply Nat.eqb_eq in Htot.
  destruct (parse_id_len (skipn seq_h buf) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[tbs_h tbs_d] |] eqn:Htbs; [| discriminate].
  apply der_id_len_bounds in Htbs as [_ [Htbs_le _]]. rewrite length_skipn in Htbs_le.
  destruct (parse_cert_version (firstn tbs_d (skipn (seq_h + tbs_h) buf))) as [[ver v_eaten] |] eqn:Hver; [| discriminate].
  apply parse_cert_version_bounds in Hver. rewrite length_firstn, length_skipn in Hver.
  destruct (ver =? 2); simpl negb in H; cbv iota in H; [| discriminate].
  destruct (parse_integer (firstn (seq_h + tbs_h + tbs_d - (seq_h + tbs_h + v_eaten))
                                  (skipn (seq_h + tbs_h + v_eaten) buf))
                          CLASS_UNIVERSAL ASN1_TYPE_INTEGER false) as [[sh sd] |] eqn:Hser; [| discriminate].
  apply parse_integer_bounds in Hser. rewrite length_slice in Hser by lia.
  destruct (parse_sig_alg_id (firstn (seq_h + tbs_h + tbs_d - (seq_h + tbs_h + v_eaten + sh + sd))
                                     (skipn (seq_h + tbs_h + v_eaten + sh + sd) buf)))
    as [[[sa_len sig_alg] hash_alg] |] eqn:Hsa; [| discriminate].
  apply parse_sig_alg_id_bounds in Hsa. rewrite length_slice in Hsa by lia.
  destruct (parse_id_len (firstn (seq_h + tbs_h + tbs_d - (seq_h + tbs_h + v_eaten + sh + sd + sa_len))
                                 (skipn (seq_h + tbs_h + v_eaten + sh + sd + sa_len) buf))
                         CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[iss_h iss_d] |] eqn:Hiss; [| discriminate].
  apply der_id_len_bounds in Hiss as [_ [Hiss_le _]]. rewrite length_slice in Hiss_le by lia.
  destruct (Nat.eqb iss_d 0); [discriminate |].
  destruct (parse_id_len (firstn (seq_h + tbs_h + tbs_d - (seq_h + tbs_h + v_eaten + sh + sd + sa_len + iss_h + iss_d))
                                 (skipn (seq_h + tbs_h + v_eaten + sh + sd + sa_len + iss_h + iss_d) buf))
                         CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[val_h val_d] |] eqn:Hval; [| discriminate].
  apply der_id_len_bounds in Hval as [_ [Hval_le _]]. rewrite length_slice in Hval_le by lia.
  destruct (parse_time (firstn _ (skipn _ buf))) as [[nb_eaten nb_u64] |]; [| discriminate].
  destruct (parse_time (firstn _ (skipn _ buf))) as [[na_eaten na_u64] |]; [| discriminate].
  destruct (negb (Nat.eqb _ _) || (na_u64 <=? nb_u64)); [discriminate |].
  destruct (parse_id_len (firstn (seq_h + tbs_h + tbs_d - (seq_h + tbs_h + v_eaten + sh + sd + sa_len + iss_h + iss_d + val_h + val_d))
                                 (skipn (seq_h + tbs_h + v_eaten + sh + sd + sa_len + iss_h + iss_d + val_h + val_d) buf))
                         CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[sub_h sub_d] |] eqn:Hsub; [| discriminate].
  apply der_id_len_bounds in Hsub as [_ [Hsub_le _]]. rewrite length_slice in Hsub_le by lia.
  destruct (parse_id_len (firstn (seq_h + tbs_h + tbs_d - (seq_h + tbs_h + v_eaten + sh + sd + sa_len + iss_h + iss_d + val_h + val_d + sub_h + sub_d))
                                 (skipn (seq_h + tbs_h + v_eaten + sh + sd + sa_len + iss_h + iss_d + val_h + val_d + sub_h + sub_d) buf))
                         CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[sp_h sp_d] |] eqn:Hsp; [| discriminate].
  apply der_id_len_bounds in Hsp as [_ [Hsp_le _]]. rewrite length_slice in Hsp_le by lia.
  destruct (parse_spki_body buf
              (seq_h + tbs_h + v_eaten + sh + sd + sa_len + iss_h + iss_d + val_h + val_d + sub_h + sub_d + sp_h)
              (seq_h + tbs_h + v_eaten + sh + sd + sa_len + iss_h + iss_d + val_h + val_d + sub_h + sub_d + sp_h + sp_d))
    as [[[pk_off pk_len] sp] |] eqn:Hspki; [| discriminate].
  apply parse_spki_body_bounds in Hspki; [| lia].
  match goal with
  | H' : match ?m with Some _ => _ | None => None end = Some _ |- _ =>
      destruct m as [ef |]; [| discriminate]
  end.
  destruct (Nat.leb (seq_h + tbs_h + tbs_d + sa_len) (length buf)) eqn:Hsa_out; simpl negb in H; cbv iota in H; [| discriminate].
  apply Nat.leb_le in Hsa_out.
  destruct (bufs_differ _ _); [discriminate |].
  match goal with
  | H' : match ?m with Some _ => _ | None => None end = Some _ |- _ =>
      destruct m as [[[[[sig_eaten r_off] r_len] s_off] s_len] |]; [| discriminate]
  end.
  destruct (Nat.eqb sig_eaten (length buf - (seq_h + tbs_h + tbs_d + sa_len))) eqn:Hsig_eq;
    simpl negb in H; cbv iota in H; [| discriminate].
  apply Nat.eqb_eq in Hsig_eq.
  inversion H; subst; simpl.
  repeat split; lia.
Qed.

Theorem crl_relaxed_eaten_bounds :
  forall (buf : list Z) (ctx : CrlCtx) (eaten : nat),
    parse_x509_crl_relaxed buf = Some (ctx, eaten) ->
    (0 < eaten <= length buf)%nat.
Proof.
  intros buf ctx eaten H. unfold parse_x509_crl_relaxed, parse_x509_crl_relaxed_status in H.
  destruct (parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[hdr clen] |] eqn:Hid;
    [| discriminate].
  destruct (parse_x509_crl (firstn (hdr + clen) buf)); [| discriminate].
  inversion H; subst.
  apply der_id_len_bounds in Hid as [Hh [Hle _]]. lia.
Qed.

Theorem crl_relaxed_status_spec :
  forall (buf : list Z),
    (parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE = None ->
     parse_x509_crl_relaxed_status buf = RelaxedNotSeq) /\
    (forall hdr clen,
       parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE = Some (hdr, clen) ->
       parse_x509_crl (firstn (hdr + clen) buf) = None ->
       parse_x509_crl_relaxed_status buf = RelaxedInvalidAfterSeq (hdr + clen)%nat /\
       (0 < hdr + clen <= length buf)%nat) /\
    (forall ctx eaten,
       parse_x509_crl_relaxed_status buf = RelaxedOk ctx eaten ->
       (0 < eaten <= length buf)%nat) /\
    (forall eaten,
       parse_x509_crl_relaxed_status buf = RelaxedInvalidAfterSeq eaten ->
       (0 < eaten <= length buf)%nat).
Proof.
  intro buf. split; [| split; [| split]].
  - intro Hnone. unfold parse_x509_crl_relaxed_status. rewrite Hnone. reflexivity.
  - intros hdr clen Hid Hbad. unfold parse_x509_crl_relaxed_status.
    rewrite Hid, Hbad. split; [reflexivity |].
    apply der_id_len_bounds in Hid as [Hh [Hle _]]. lia.
  - intros ctx eaten H. unfold parse_x509_crl_relaxed_status in H.
    destruct (parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[hdr clen] |] eqn:Hid;
      [| discriminate].
    destruct (parse_x509_crl (firstn (hdr + clen) buf)); [| discriminate].
    inversion H; subst. apply der_id_len_bounds in Hid as [Hh [Hle _]]. lia.
  - intros eaten H. unfold parse_x509_crl_relaxed_status in H.
    destruct (parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[hdr clen] |] eqn:Hid;
      [| discriminate].
    destruct (parse_x509_crl (firstn (hdr + clen) buf)); [discriminate |].
    inversion H; subst. apply der_id_len_bounds in Hid as [Hh [Hle _]]. lia.
Qed.

Theorem crl_valid_implies_v2 :
  forall (buf : list Z) (ctx : CrlCtx),
    parse_x509_crl buf = Some ctx ->
    r_version ctx = 1.
Proof.
  intros buf ctx H. unfold parse_x509_crl in H. cbv zeta in H.
  destruct (Nat.eqb (length buf) 0); [discriminate |].
  destruct (parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[seq_h seq_d] |]; [| discriminate].
  destruct (negb (Nat.eqb (seq_h + seq_d) (length buf))); [discriminate |].
  destruct (parse_id_len (skipn seq_h buf) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[tbs_h tbs_d] |]; [| discriminate].
  destruct (parse_integer _ _ _ _) as [[vh vd] |]; [| discriminate].
  destruct (negb (Nat.eqb vd 1)); [discriminate |].
  destruct (skipn _ buf) as [| ver _]; [discriminate |].
  destruct (ver =? 1) eqn:Hv; simpl negb in H; cbv iota in H; [| discriminate].
  apply Z.eqb_eq in Hv; subst ver.
  destruct (parse_sig_alg_id _) as [[[sa_len sig_alg] hash_alg] |]; [| discriminate].
  destruct (parse_id_len (firstn _ (skipn _ buf)) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[ih idlen] |]; [| discriminate].
  destruct (Nat.eqb idlen 0); [discriminate |].
  destruct (parse_time _) as [[tu_eaten tu_u64] |]; [| discriminate].
  destruct (parse_time _) as [[nu_eaten nu_u64] |]; [| discriminate].
  destruct (nu_u64 <=? tu_u64); [discriminate |].
  match goal with
  | H' : match ?m with Some _ => _ | None => None end = Some _ |- _ =>
      destruct m as [[has_rev pos6] |]; [| discriminate]
  end.
  match goal with
  | H' : match ?m with Some _ => _ | None => None end = Some _ |- _ =>
      destruct m as [rf |]; [| discriminate]
  end.
  destruct (negb (Nat.leb _ _)); [discriminate |].
  destruct (bufs_differ _ _); [discriminate |].
  destruct (negb (sig_alg =? SIG_ALG_ECDSA)); [discriminate |].
  destruct (parse_ecdsa_sig_value _ _ _) as [[[[[sig_eaten r_off] r_len] s_off] s_len] |]; [| discriminate].
  destruct (negb (Nat.eqb _ _)); [discriminate |].
  inversion H; reflexivity.
Qed.

Theorem crl_valid_implies_validity_ordered :
  forall (buf : list Z) (ctx : CrlCtx),
    parse_x509_crl buf = Some ctx ->
    r_this_update ctx < r_next_update ctx.
Proof.
  intros buf ctx H. unfold parse_x509_crl in H. cbv zeta in H.
  destruct (Nat.eqb (length buf) 0); [discriminate |].
  destruct (parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[seq_h seq_d] |]; [| discriminate].
  destruct (negb (Nat.eqb (seq_h + seq_d) (length buf))); [discriminate |].
  destruct (parse_id_len (skipn seq_h buf) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[tbs_h tbs_d] |]; [| discriminate].
  destruct (parse_integer _ _ _ _) as [[vh vd] |]; [| discriminate].
  destruct (negb (Nat.eqb vd 1)); [discriminate |].
  destruct (skipn _ buf) as [| ver _]; [discriminate |].
  destruct (negb (ver =? 1)); [discriminate |].
  destruct (parse_sig_alg_id _) as [[[sa_len sig_alg] hash_alg] |]; [| discriminate].
  destruct (parse_id_len (firstn _ (skipn _ buf)) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[ih idlen] |]; [| discriminate].
  destruct (Nat.eqb idlen 0); [discriminate |].
  destruct (parse_time _) as [[tu_eaten tu_u64] |]; [| discriminate].
  destruct (parse_time _) as [[nu_eaten nu_u64] |]; [| discriminate].
  destruct (nu_u64 <=? tu_u64) eqn:Hord; [discriminate |].
  apply Z.leb_gt in Hord.
  match goal with
  | H' : match ?m with Some _ => _ | None => None end = Some _ |- _ =>
      destruct m as [[has_rev pos6] |]; [| discriminate]
  end.
  match goal with
  | H' : match ?m with Some _ => _ | None => None end = Some _ |- _ =>
      destruct m as [rf |]; [| discriminate]
  end.
  destruct (negb (Nat.leb _ _)); [discriminate |].
  destruct (bufs_differ _ _); [discriminate |].
  destruct (negb (sig_alg =? SIG_ALG_ECDSA)); [discriminate |].
  destruct (parse_ecdsa_sig_value _ _ _) as [[[[[sig_eaten r_off] r_len] s_off] s_len] |]; [| discriminate].
  destruct (negb (Nat.eqb _ _)); [discriminate |].
  inversion H; subst; simpl. exact Hord.
Qed.

Theorem crl_rejects_trailing_bytes :
  forall (buf : list Z) (seq_h seq_d : nat),
    parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE = Some (seq_h, seq_d) ->
    (seq_h + seq_d < length buf)%nat ->
    parse_x509_crl buf = None.
Proof.
  intros buf seq_h seq_d Hid Hlt. unfold parse_x509_crl.
  destruct (Nat.eqb (length buf) 0); [reflexivity |].
  rewrite Hid.
  replace (Nat.eqb (seq_h + seq_d) (length buf)) with false by (symmetry; apply Nat.eqb_neq; lia).
  reflexivity.
Qed.

Theorem crl_appended_trailing_bytes_rejected :
  forall (crl extra : list Z) (ctx : CrlCtx),
    parse_x509_crl crl = Some ctx ->
    extra <> [] ->
    parse_x509_crl (crl ++ extra) = None.
Proof.
  intros crl extra ctx H Hne.
  unfold parse_x509_crl in H.
  destruct (Nat.eqb (length crl) 0); [discriminate |].
  destruct (parse_id_len crl CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[seq_h seq_d] |] eqn:Hid;
    [| discriminate].
  destruct (Nat.eqb (seq_h + seq_d) (length crl)) eqn:Heq; simpl in H; [| discriminate].
  apply Nat.eqb_eq in Heq.
  eapply crl_rejects_trailing_bytes.
  - apply (parse_id_len_app crl extra CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE seq_h seq_d Hid).
  - rewrite length_app. destruct extra; [contradiction | simpl; lia].
Qed.

Theorem crl_rejects_sig_alg_mismatch :
  forall (buf : list Z) (ctx : CrlCtx),
    parse_x509_crl buf = Some ctx ->
    r_tbs_sig_alg_len ctx = r_sig_alg_len ctx /\
    firstn (r_tbs_sig_alg_len ctx) (skipn (r_tbs_sig_alg_start ctx) buf) =
    firstn (r_sig_alg_len ctx) (skipn (r_sig_alg_start ctx) buf).
Proof.
  intros buf ctx H. unfold parse_x509_crl in H. cbv zeta in H.
  destruct (Nat.eqb (length buf) 0); [discriminate |].
  destruct (parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[seq_h seq_d] |] eqn:Hseq; [| discriminate].
  destruct (Nat.eqb (seq_h + seq_d) (length buf)) eqn:Htot; simpl negb in H; cbv iota in H; [| discriminate].
  apply Nat.eqb_eq in Htot.
  destruct (parse_id_len (skipn seq_h buf) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[tbs_h tbs_d] |] eqn:Htbs; [| discriminate].
  apply der_id_len_bounds in Htbs as [_ [Htbs_le _]]. rewrite length_skipn in Htbs_le.
  destruct (parse_integer (firstn (seq_h + tbs_h + tbs_d - (seq_h + tbs_h))
                                  (skipn (seq_h + tbs_h) buf))
                          CLASS_UNIVERSAL ASN1_TYPE_INTEGER false) as [[vh vd] |] eqn:Hver; [| discriminate].
  apply parse_integer_bounds in Hver. rewrite length_slice in Hver by lia.
  destruct (negb (Nat.eqb vd 1)); [discriminate |].
  destruct (skipn (seq_h + tbs_h + vh) buf) as [| ver _]; [discriminate |].
  destruct (negb (ver =? 1)); [discriminate |].
  destruct (parse_sig_alg_id (firstn (seq_h + tbs_h + tbs_d - (seq_h + tbs_h + vh + vd))
                                     (skipn (seq_h + tbs_h + vh + vd) buf)))
    as [[[sa_len sig_alg] hash_alg] |] eqn:Hsa; [| discriminate].
  apply parse_sig_alg_id_bounds in Hsa. rewrite length_slice in Hsa by lia.
  destruct (parse_id_len (firstn _ (skipn _ buf)) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[ih idlen] |]; [| discriminate].
  destruct (Nat.eqb idlen 0); [discriminate |].
  destruct (parse_time (firstn _ (skipn _ buf))) as [[tu_eaten tu_u64] |]; [| discriminate].
  destruct (parse_time (firstn _ (skipn _ buf))) as [[nu_eaten nu_u64] |]; [| discriminate].
  destruct (nu_u64 <=? tu_u64); [discriminate |].
  match goal with
  | H' : match ?m with Some _ => _ | None => None end = Some _ |- _ =>
      destruct m as [[has_rev pos6] |]; [| discriminate]
  end.
  match goal with
  | H' : match ?m with Some _ => _ | None => None end = Some _ |- _ =>
      destruct m as [rf |]; [| discriminate]
  end.
  destruct (Nat.leb (seq_h + tbs_h + tbs_d + sa_len) (length buf)) eqn:Hsa_out; simpl negb in H; cbv iota in H; [| discriminate].
  apply Nat.leb_le in Hsa_out.
  destruct (bufs_differ (firstn sa_len (skipn (seq_h + tbs_h + vh + vd) buf))
                        (firstn sa_len (skipn (seq_h + tbs_h + tbs_d) buf))) eqn:Hdiff; [discriminate |].
  destruct (negb (sig_alg =? SIG_ALG_ECDSA)); [discriminate |].
  destruct (parse_ecdsa_sig_value buf _ _) as [[[[[sig_eaten r_off] r_len] s_off] s_len] |]; [| discriminate].
  destruct (negb (Nat.eqb sig_eaten _)); [discriminate |].
  inversion H; subst; simpl.
  split; [reflexivity |].
  apply bufs_differ_iff_neq.
  - rewrite !length_firstn_skipn_exact by lia. reflexivity.
  - exact Hdiff.
Qed.

Theorem crl_slices_in_bounds :
  forall (buf : list Z) (ctx : CrlCtx),
    parse_x509_crl buf = Some ctx ->
    (r_tbs_start ctx + r_tbs_len ctx <= length buf)%nat /\
    (r_tbs_sig_alg_start ctx + r_tbs_sig_alg_len ctx <= length buf)%nat /\
    (r_issuer_start ctx + r_issuer_len ctx <= length buf)%nat /\
    (r_sig_alg_start ctx + r_sig_alg_len ctx <= length buf)%nat /\
    (r_sig_start ctx + r_sig_len ctx <= length buf)%nat.
Proof.
  intros buf ctx H. unfold parse_x509_crl in H. cbv zeta in H.
  destruct (Nat.eqb (length buf) 0); [discriminate |].
  destruct (parse_id_len buf CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[seq_h seq_d] |] eqn:Hseq; [| discriminate].
  destruct (Nat.eqb (seq_h + seq_d) (length buf)) eqn:Htot; simpl negb in H; cbv iota in H; [| discriminate].
  apply Nat.eqb_eq in Htot.
  destruct (parse_id_len (skipn seq_h buf) CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[tbs_h tbs_d] |] eqn:Htbs; [| discriminate].
  apply der_id_len_bounds in Htbs as [_ [Htbs_le _]]. rewrite length_skipn in Htbs_le.
  destruct (parse_integer (firstn (seq_h + tbs_h + tbs_d - (seq_h + tbs_h))
                                  (skipn (seq_h + tbs_h) buf))
                          CLASS_UNIVERSAL ASN1_TYPE_INTEGER false) as [[vh vd] |] eqn:Hver; [| discriminate].
  apply parse_integer_bounds in Hver. rewrite length_slice in Hver by lia.
  destruct (negb (Nat.eqb vd 1)); [discriminate |].
  destruct (skipn (seq_h + tbs_h + vh) buf) as [| ver _]; [discriminate |].
  destruct (negb (ver =? 1)); [discriminate |].
  destruct (parse_sig_alg_id (firstn (seq_h + tbs_h + tbs_d - (seq_h + tbs_h + vh + vd))
                                     (skipn (seq_h + tbs_h + vh + vd) buf)))
    as [[[sa_len sig_alg] hash_alg] |] eqn:Hsa; [| discriminate].
  apply parse_sig_alg_id_bounds in Hsa. rewrite length_slice in Hsa by lia.
  destruct (parse_id_len (firstn (seq_h + tbs_h + tbs_d - (seq_h + tbs_h + vh + vd + sa_len))
                                 (skipn (seq_h + tbs_h + vh + vd + sa_len) buf))
                         CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE) as [[ih idlen] |] eqn:Hiss; [| discriminate].
  apply der_id_len_bounds in Hiss as [_ [Hiss_le _]]. rewrite length_slice in Hiss_le by lia.
  destruct (Nat.eqb idlen 0); [discriminate |].
  destruct (parse_time (firstn _ (skipn _ buf))) as [[tu_eaten tu_u64] |]; [| discriminate].
  destruct (parse_time (firstn _ (skipn _ buf))) as [[nu_eaten nu_u64] |]; [| discriminate].
  destruct (nu_u64 <=? tu_u64); [discriminate |].
  match goal with
  | H' : match ?m with Some _ => _ | None => None end = Some _ |- _ =>
      destruct m as [[has_rev pos6] |]; [| discriminate]
  end.
  match goal with
  | H' : match ?m with Some _ => _ | None => None end = Some _ |- _ =>
      destruct m as [rf |]; [| discriminate]
  end.
  destruct (Nat.leb (seq_h + tbs_h + tbs_d + sa_len) (length buf)) eqn:Hsa_out; simpl negb in H; cbv iota in H; [| discriminate].
  apply Nat.leb_le in Hsa_out.
  destruct (bufs_differ _ _); [discriminate |].
  destruct (negb (sig_alg =? SIG_ALG_ECDSA)); [discriminate |].
  destruct (parse_ecdsa_sig_value buf _ _) as [[[[[sig_eaten r_off] r_len] s_off] s_len] |]; [| discriminate].
  destruct (Nat.eqb sig_eaten (length buf - (seq_h + tbs_h + tbs_d + sa_len))) eqn:Hsig_eq;
    simpl negb in H; cbv iota in H; [| discriminate].
  apply Nat.eqb_eq in Hsig_eq.
  inversion H; subst; simpl.
  repeat split; lia.
Qed.

(** ** Manifest DER Vectors (verbatim from reference/ANSSI_X509_MANIFEST.json) *)

Definition vec_cert_valid_ecdsa_p384_sha384_ca : list Z := [
  48; 130; 2; 3; 48; 130; 1; 136; 160; 3; 2; 1; 2; 2; 8; 1;
  2; 3; 4; 5; 6; 7; 8; 48; 10; 6; 8; 42; 134; 72; 206; 61;
  4; 3; 3; 48; 69; 49; 11; 48; 9; 6; 3; 85; 4; 6; 19; 2;
  70; 82; 49; 25; 48; 23; 6; 3; 85; 4; 10; 19; 16; 65; 78; 83;
  83; 73; 32; 67; 97; 115; 101; 32; 83; 116; 117; 100; 121; 49; 27; 48;
  25; 6; 3; 85; 4; 3; 19; 18; 67; 78; 83; 65; 50; 32; 80; 51;
  56; 52; 32; 82; 111; 111; 116; 32; 67; 65; 48; 30; 23; 13; 50; 53;
  48; 49; 48; 49; 48; 48; 48; 48; 48; 48; 90; 23; 13; 51; 53; 48;
  49; 48; 49; 48; 48; 48; 48; 48; 48; 90; 48; 69; 49; 11; 48; 9;
  6; 3; 85; 4; 6; 19; 2; 70; 82; 49; 25; 48; 23; 6; 3; 85;
  4; 10; 19; 16; 65; 78; 83; 83; 73; 32; 67; 97; 115; 101; 32; 83;
  116; 117; 100; 121; 49; 27; 48; 25; 6; 3; 85; 4; 3; 19; 18; 67;
  78; 83; 65; 50; 32; 80; 51; 56; 52; 32; 82; 111; 111; 116; 32; 67;
  65; 48; 118; 48; 16; 6; 7; 42; 134; 72; 206; 61; 2; 1; 6; 5;
  43; 129; 4; 0; 34; 3; 98; 0; 4; 151; 113; 47; 206; 95; 63; 131;
  7; 71; 16; 132; 64; 6; 244; 78; 7; 203; 0; 185; 133; 134; 34; 147;
  117; 6; 138; 38; 167; 117; 171; 223; 119; 94; 217; 202; 149; 239; 69; 210;
  162; 53; 155; 221; 94; 29; 135; 87; 182; 153; 245; 191; 12; 251; 93; 36;
  65; 162; 251; 75; 146; 54; 234; 31; 221; 236; 210; 200; 177; 123; 13; 226;
  94; 24; 100; 45; 113; 170; 224; 150; 207; 157; 159; 230; 84; 53; 236; 73;
  240; 37; 91; 77; 217; 173; 227; 88; 184; 163; 69; 48; 67; 48; 18; 6;
  3; 85; 29; 19; 1; 1; 255; 4; 8; 48; 6; 1; 1; 255; 2; 1;
  1; 48; 14; 6; 3; 85; 29; 15; 1; 1; 255; 4; 4; 3; 2; 1;
  6; 48; 29; 6; 3; 85; 29; 14; 4; 22; 4; 20; 110; 62; 118; 5;
  180; 178; 243; 233; 236; 64; 213; 209; 209; 101; 84; 152; 14; 140; 108; 45;
  48; 10; 6; 8; 42; 134; 72; 206; 61; 4; 3; 3; 3; 105; 0; 48;
  102; 2; 49; 0; 245; 15; 200; 106; 94; 197; 155; 227; 28; 103; 93; 238;
  98; 72; 155; 245; 208; 215; 197; 78; 102; 50; 77; 249; 177; 7; 181; 48;
  36; 79; 26; 189; 213; 131; 155; 26; 187; 72; 220; 21; 195; 200; 57; 153;
  227; 173; 217; 85; 2; 49; 0; 231; 215; 95; 9; 107; 219; 27; 21; 52;
  238; 238; 155; 183; 146; 118; 168; 147; 25; 6; 241; 5; 135; 50; 1; 201;
  146; 23; 188; 138; 75; 229; 122; 140; 172; 78; 39; 8; 203; 88; 1; 118;
  0; 210; 93; 197; 205; 117; 215
].

Definition vec_cert_valid_ecdsa_p384_sha384_leaf : list Z := [
  48; 130; 2; 51; 48; 130; 1; 186; 160; 3; 2; 1; 2; 2; 8; 17;
  34; 51; 68; 85; 102; 119; 136; 48; 10; 6; 8; 42; 134; 72; 206; 61;
  4; 3; 3; 48; 69; 49; 11; 48; 9; 6; 3; 85; 4; 6; 19; 2;
  70; 82; 49; 25; 48; 23; 6; 3; 85; 4; 10; 19; 16; 65; 78; 83;
  83; 73; 32; 67; 97; 115; 101; 32; 83; 116; 117; 100; 121; 49; 27; 48;
  25; 6; 3; 85; 4; 3; 19; 18; 67; 78; 83; 65; 50; 32; 80; 51;
  56; 52; 32; 82; 111; 111; 116; 32; 67; 65; 48; 30; 23; 13; 50; 53;
  48; 54; 48; 49; 48; 48; 48; 48; 48; 48; 90; 23; 13; 50; 56; 48;
  54; 48; 49; 48; 48; 48; 48; 48; 48; 90; 48; 71; 49; 11; 48; 9;
  6; 3; 85; 4; 6; 19; 2; 70; 82; 49; 25; 48; 23; 6; 3; 85;
  4; 10; 19; 16; 65; 78; 83; 83; 73; 32; 67; 97; 115; 101; 32; 83;
  116; 117; 100; 121; 49; 29; 48; 27; 6; 3; 85; 4; 3; 19; 20; 99;
  110; 115; 97; 50; 45; 115; 101; 114; 118; 101; 114; 46; 101; 120; 97; 109;
  112; 108; 101; 48; 118; 48; 16; 6; 7; 42; 134; 72; 206; 61; 2; 1;
  6; 5; 43; 129; 4; 0; 34; 3; 98; 0; 4; 20; 117; 121; 176; 21;
  170; 117; 179; 24; 171; 168; 156; 226; 120; 13; 193; 39; 237; 9; 248; 76;
  67; 137; 217; 60; 1; 195; 129; 112; 214; 144; 172; 55; 89; 235; 129; 13;
  193; 235; 78; 182; 186; 185; 116; 164; 92; 152; 69; 186; 193; 142; 231; 186;
  91; 210; 180; 88; 211; 125; 20; 250; 13; 194; 181; 16; 5; 189; 232; 211;
  202; 63; 238; 191; 127; 247; 126; 69; 122; 200; 84; 229; 89; 71; 122; 127;
  246; 153; 80; 143; 46; 26; 75; 71; 217; 29; 91; 163; 117; 48; 115; 48;
  12; 6; 3; 85; 29; 19; 1; 1; 255; 4; 2; 48; 0; 48; 14; 6;
  3; 85; 29; 15; 1; 1; 255; 4; 4; 3; 2; 7; 128; 48; 19; 6;
  3; 85; 29; 37; 4; 12; 48; 10; 6; 8; 43; 6; 1; 5; 5; 7;
  3; 1; 48; 29; 6; 3; 85; 29; 14; 4; 22; 4; 20; 68; 182; 126;
  93; 19; 134; 125; 7; 225; 200; 45; 113; 214; 223; 249; 181; 63; 202; 184;
  4; 48; 31; 6; 3; 85; 29; 35; 4; 24; 48; 22; 128; 20; 110; 62;
  118; 5; 180; 178; 243; 233; 236; 64; 213; 209; 209; 101; 84; 152; 14; 140;
  108; 45; 48; 10; 6; 8; 42; 134; 72; 206; 61; 4; 3; 3; 3; 103;
  0; 48; 100; 2; 48; 13; 222; 3; 225; 187; 83; 162; 62; 66; 118; 104;
  130; 254; 49; 14; 190; 104; 247; 61; 35; 37; 2; 125; 130; 21; 54; 145;
  61; 121; 182; 150; 82; 11; 102; 18; 191; 99; 57; 62; 22; 93; 156; 55;
  29; 113; 203; 22; 48; 2; 48; 60; 38; 251; 82; 149; 243; 25; 145; 17;
  56; 227; 10; 34; 80; 17; 9; 230; 218; 157; 30; 144; 135; 95; 35; 121;
  156; 230; 247; 171; 246; 176; 179; 96; 16; 99; 24; 74; 10; 43; 112; 162;
  17; 10; 158; 82; 241; 217; 6
].

Definition vec_cert_valid_ecdsa_p256_sha256 : list Z := [
  48; 130; 1; 65; 48; 129; 232; 160; 3; 2; 1; 2; 2; 4; 42; 43;
  44; 45; 48; 10; 6; 8; 42; 134; 72; 206; 61; 4; 3; 2; 48; 41;
  49; 11; 48; 9; 6; 3; 85; 4; 6; 19; 2; 70; 82; 49; 26; 48;
  24; 6; 3; 85; 4; 3; 19; 17; 112; 50; 53; 54; 45; 108; 101; 97;
  102; 46; 101; 120; 97; 109; 112; 108; 101; 48; 30; 23; 13; 50; 53; 48;
  49; 48; 49; 48; 48; 48; 48; 48; 48; 90; 23; 13; 50; 55; 48; 49;
  48; 49; 48; 48; 48; 48; 48; 48; 90; 48; 41; 49; 11; 48; 9; 6;
  3; 85; 4; 6; 19; 2; 70; 82; 49; 26; 48; 24; 6; 3; 85; 4;
  3; 19; 17; 112; 50; 53; 54; 45; 108; 101; 97; 102; 46; 101; 120; 97;
  109; 112; 108; 101; 48; 89; 48; 19; 6; 7; 42; 134; 72; 206; 61; 2;
  1; 6; 8; 42; 134; 72; 206; 61; 3; 1; 7; 3; 66; 0; 4; 209;
  125; 48; 19; 145; 216; 22; 107; 40; 126; 122; 0; 59; 62; 221; 124; 175;
  70; 120; 138; 89; 218; 116; 45; 100; 246; 61; 82; 22; 62; 103; 82; 123;
  113; 99; 172; 26; 50; 235; 59; 181; 35; 178; 13; 53; 164; 46; 185; 23;
  46; 6; 178; 92; 49; 56; 32; 120; 182; 241; 246; 2; 143; 211; 55; 48;
  10; 6; 8; 42; 134; 72; 206; 61; 4; 3; 2; 3; 72; 0; 48; 69;
  2; 32; 93; 208; 155; 29; 235; 138; 142; 225; 162; 40; 202; 193; 115; 176;
  243; 211; 109; 120; 51; 215; 235; 167; 137; 154; 226; 129; 120; 137; 149; 107;
  56; 176; 2; 33; 0; 211; 138; 8; 170; 69; 56; 36; 114; 253; 73; 203;
  16; 96; 158; 59; 96; 52; 11; 46; 175; 170; 19; 187; 170; 199; 48; 83;
  217; 206; 52; 239; 161
].

Definition vec_cert_valid_ed25519 : list Z := [
  48; 130; 1; 7; 48; 129; 186; 160; 3; 2; 1; 2; 2; 4; 49; 50;
  51; 52; 48; 5; 6; 3; 43; 101; 112; 48; 44; 49; 11; 48; 9; 6;
  3; 85; 4; 6; 19; 2; 70; 82; 49; 29; 48; 27; 6; 3; 85; 4;
  3; 19; 20; 101; 100; 50; 53; 53; 49; 57; 45; 108; 101; 97; 102; 46;
  101; 120; 97; 109; 112; 108; 101; 48; 30; 23; 13; 50; 53; 48; 49; 48;
  49; 48; 48; 48; 48; 48; 48; 90; 23; 13; 50; 55; 48; 49; 48; 49;
  48; 48; 48; 48; 48; 48; 90; 48; 44; 49; 11; 48; 9; 6; 3; 85;
  4; 6; 19; 2; 70; 82; 49; 29; 48; 27; 6; 3; 85; 4; 3; 19;
  20; 101; 100; 50; 53; 53; 49; 57; 45; 108; 101; 97; 102; 46; 101; 120;
  97; 109; 112; 108; 101; 48; 42; 48; 5; 6; 3; 43; 101; 112; 3; 33;
  0; 191; 181; 112; 242; 56; 223; 85; 201; 121; 86; 247; 8; 126; 132; 239;
  195; 163; 106; 45; 201; 227; 2; 140; 241; 216; 223; 9; 79; 53; 171; 9;
  69; 48; 5; 6; 3; 43; 101; 112; 3; 65; 0; 96; 43; 21; 214; 155;
  143; 112; 97; 62; 138; 25; 8; 37; 253; 126; 96; 116; 134; 88; 126; 189;
  155; 112; 97; 202; 209; 81; 236; 187; 60; 109; 33; 39; 32; 137; 98; 28;
  63; 114; 52; 205; 173; 197; 49; 74; 164; 222; 174; 248; 32; 8; 219; 72;
  162; 39; 204; 32; 12; 54; 96; 229; 73; 158; 117
].

Definition vec_crl_valid_v2_p384_with_revoked : list Z := [
  48; 130; 1; 59; 48; 129; 194; 2; 1; 1; 48; 10; 6; 8; 42; 134;
  72; 206; 61; 4; 3; 3; 48; 69; 49; 11; 48; 9; 6; 3; 85; 4;
  6; 19; 2; 70; 82; 49; 25; 48; 23; 6; 3; 85; 4; 10; 19; 16;
  65; 78; 83; 83; 73; 32; 67; 97; 115; 101; 32; 83; 116; 117; 100; 121;
  49; 27; 48; 25; 6; 3; 85; 4; 3; 19; 18; 67; 78; 83; 65; 50;
  32; 80; 51; 56; 52; 32; 82; 111; 111; 116; 32; 67; 65; 23; 13; 50;
  54; 48; 50; 48; 49; 48; 48; 48; 48; 48; 48; 90; 23; 13; 50; 54;
  48; 51; 48; 49; 48; 48; 48; 48; 48; 48; 90; 48; 27; 48; 25; 2;
  8; 17; 34; 51; 68; 85; 102; 119; 136; 23; 13; 50; 54; 48; 49; 49;
  53; 49; 50; 48; 48; 48; 48; 90; 160; 47; 48; 45; 48; 31; 6; 3;
  85; 29; 35; 4; 24; 48; 22; 128; 20; 110; 62; 118; 5; 180; 178; 243;
  233; 236; 64; 213; 209; 209; 101; 84; 152; 14; 140; 108; 45; 48; 10; 6;
  3; 85; 29; 20; 4; 3; 2; 1; 42; 48; 10; 6; 8; 42; 134; 72;
  206; 61; 4; 3; 3; 3; 104; 0; 48; 101; 2; 49; 0; 190; 73; 174;
  189; 162; 190; 12; 174; 149; 95; 201; 42; 114; 247; 8; 228; 111; 115; 204;
  165; 15; 122; 143; 242; 144; 63; 240; 195; 161; 166; 19; 235; 251; 10; 231;
  148; 173; 5; 173; 164; 223; 38; 230; 54; 14; 212; 254; 129; 2; 48; 83;
  243; 25; 250; 100; 208; 55; 65; 19; 169; 67; 166; 185; 130; 218; 138; 241;
  31; 18; 66; 251; 209; 5; 143; 60; 176; 101; 25; 123; 78; 77; 196; 234;
  26; 253; 72; 13; 68; 141; 227; 216; 254; 76; 144; 87; 93; 88; 224
].

Definition vec_crl_valid_v2_p384_no_revoked : list Z := [
  48; 130; 1; 30; 48; 129; 165; 2; 1; 1; 48; 10; 6; 8; 42; 134;
  72; 206; 61; 4; 3; 3; 48; 69; 49; 11; 48; 9; 6; 3; 85; 4;
  6; 19; 2; 70; 82; 49; 25; 48; 23; 6; 3; 85; 4; 10; 19; 16;
  65; 78; 83; 83; 73; 32; 67; 97; 115; 101; 32; 83; 116; 117; 100; 121;
  49; 27; 48; 25; 6; 3; 85; 4; 3; 19; 18; 67; 78; 83; 65; 50;
  32; 80; 51; 56; 52; 32; 82; 111; 111; 116; 32; 67; 65; 23; 13; 50;
  54; 48; 50; 48; 49; 48; 48; 48; 48; 48; 48; 90; 23; 13; 50; 54;
  48; 51; 48; 49; 48; 48; 48; 48; 48; 48; 90; 160; 47; 48; 45; 48;
  31; 6; 3; 85; 29; 35; 4; 24; 48; 22; 128; 20; 110; 62; 118; 5;
  180; 178; 243; 233; 236; 64; 213; 209; 209; 101; 84; 152; 14; 140; 108; 45;
  48; 10; 6; 3; 85; 29; 20; 4; 3; 2; 1; 42; 48; 10; 6; 8;
  42; 134; 72; 206; 61; 4; 3; 3; 3; 104; 0; 48; 101; 2; 48; 35;
  136; 248; 140; 47; 172; 45; 16; 93; 180; 196; 176; 117; 37; 154; 9; 172;
  252; 65; 91; 83; 18; 46; 92; 215; 116; 53; 32; 55; 217; 125; 62; 181;
  238; 119; 112; 40; 26; 233; 99; 15; 125; 51; 112; 109; 152; 170; 50; 2;
  49; 0; 174; 183; 213; 39; 145; 105; 166; 124; 106; 199; 180; 57; 17; 234;
  67; 134; 121; 91; 180; 158; 20; 89; 234; 178; 173; 107; 48; 219; 162; 239;
  28; 100; 87; 189; 210; 30; 156; 155; 54; 30; 229; 80; 109; 99; 197; 140;
  253; 35
].

Definition vec_relaxed_cert_with_trailing_bytes : list Z :=
  vec_cert_valid_ecdsa_p384_sha384_ca ++ [222; 173; 190; 239].

Definition vec_relaxed_crl_with_trailing_bytes : list Z :=
  vec_crl_valid_v2_p384_with_revoked ++ [202; 254; 186; 190].

(** ** Ground vm_compute KAT Theorems (anchored to ANSSI_X509_MANIFEST.json) *)

Theorem kat_der_primitives :
  get_length [0] = Some (0, 1%nat) /\
  get_length [5; 1; 2; 3; 4; 5] = Some (5, 1%nat) /\
  get_length (127 :: repeat 170 127) = Some (127, 1%nat) /\
  get_length (129 :: 128 :: repeat 187 128) = Some (128, 2%nat) /\
  get_length (130 :: 1 :: 0 :: repeat 204 256) = Some (256, 3%nat) /\
  parse_id_len [48; 3; 1; 1; 255] CLASS_UNIVERSAL ASN1_TYPE_SEQUENCE = Some (2%nat, 3%nat) /\
  parse_id_len [160; 3; 2; 1; 2] CLASS_CONTEXT_SPECIFIC 0 = Some (2%nat, 3%nat) /\
  parse_integer [2; 1; 0] CLASS_UNIVERSAL ASN1_TYPE_INTEGER false = Some (2%nat, 1%nat) /\
  parse_integer [2; 1; 127] CLASS_UNIVERSAL ASN1_TYPE_INTEGER false = Some (2%nat, 1%nat) /\
  parse_integer [2; 2; 0; 128] CLASS_UNIVERSAL ASN1_TYPE_INTEGER true = Some (2%nat, 2%nat) /\
  parse_integer [2; 1; 128] CLASS_UNIVERSAL ASN1_TYPE_INTEGER false = Some (2%nat, 1%nat) /\
  parse_integer [2; 1; 128] CLASS_UNIVERSAL ASN1_TYPE_INTEGER true = None /\
  parse_boolean [1; 1; 0] = Some 3%nat /\
  parse_boolean [1; 1; 255] = Some 3%nat /\
  parse_null [5; 0] = Some 2%nat /\
  bufs_differ_n [1; 2; 3; 4] [1; 2; 3; 4] 4%nat = false /\
  bufs_differ_n [1; 2; 3; 4] [1; 2; 3; 9] 4%nat = true /\
  time_components_to_comparable_u64 2025 1 1 0 0 0 = 2226515357990912 /\
  time_components_to_comparable_u64 2025 1 1 0 0 1 = 2226515357990913 /\
  time_components_to_comparable_u64 2025 12 31 23 59 59 = 2226563107470139 /\
  time_components_to_comparable_u64 2030 6 15 12 30 45 = 2232034626641453.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Theorem kat_cert_p384_root_ca :
  parse_x509_cert vec_cert_valid_ecdsa_p384_sha384_ca =
  Some (mkCertCtx
    4%nat 396%nat 2
    15%nat 8%nat
    23%nat 12%nat
    35%nat 71%nat
    2226515357990912 2237510474268672
    138%nat 71%nat true
    209%nat 120%nat
    229%nat 100%nat
    SPKI_ALG_ECPUBKEY CURVE_SECP384R1 384 4
    233%nat 48%nat 281%nat 48%nat
    0%nat 0%nat
    400%nat 12%nat SIG_ALG_ECDSA HASH_ALG_SHA384
    412%nat 107%nat 419%nat 49%nat 470%nat 49%nat
    true true true true true true true false false).
Proof.
  vm_compute. reflexivity.
Qed.

Theorem kat_cert_p384_leaf :
  parse_x509_cert vec_cert_valid_ecdsa_p384_sha384_leaf =
  Some (mkCertCtx
    4%nat 446%nat 2
    15%nat 8%nat
    23%nat 12%nat
    35%nat 71%nat
    2226536832827392 2229835367710720
    138%nat 73%nat false
    211%nat 120%nat
    231%nat 100%nat
    SPKI_ALG_ECPUBKEY CURVE_SECP384R1 384 4
    235%nat 48%nat 283%nat 48%nat
    0%nat 0%nat
    450%nat 12%nat SIG_ALG_ECDSA HASH_ALG_SHA384
    462%nat 105%nat 469%nat 48%nat 519%nat 48%nat
    true false false true false false true true true).
Proof.
  vm_compute. reflexivity.
Qed.

Theorem kat_cert_p256_sha256 :
  parse_x509_cert vec_cert_valid_ecdsa_p256_sha256 =
  Some (mkCertCtx
    4%nat 235%nat 2
    14%nat 4%nat
    18%nat 12%nat
    30%nat 43%nat
    2226515357990912 2228714381246464
    105%nat 43%nat true
    148%nat 91%nat
    171%nat 68%nat
    SPKI_ALG_ECPUBKEY CURVE_SECP256R1 256 4
    175%nat 32%nat 207%nat 32%nat
    0%nat 0%nat
    239%nat 12%nat SIG_ALG_ECDSA HASH_ALG_SHA256
    251%nat 74%nat 258%nat 32%nat 292%nat 33%nat
    false false false false false false false false false).
Proof.
  vm_compute. reflexivity.
Qed.

Theorem kat_cert_ed25519 :
  parse_x509_cert vec_cert_valid_ed25519 =
  Some (mkCertCtx
    4%nat 189%nat 2
    14%nat 4%nat
    18%nat 7%nat
    25%nat 46%nat
    2226515357990912 2228714381246464
    103%nat 46%nat true
    149%nat 44%nat
    158%nat 35%nat
    SPKI_ALG_ED25519 0 0 0
    0%nat 0%nat 0%nat 0%nat
    161%nat 32%nat
    193%nat 7%nat SIG_ALG_ED25519 HASH_ALG_SHA512
    200%nat 67%nat 203%nat 32%nat 235%nat 32%nat
    false false false false false false false false false).
Proof.
  vm_compute. reflexivity.
Qed.

Theorem kat_crl_p384_with_revoked :
  parse_x509_crl vec_crl_valid_v2_p384_with_revoked =
  Some (mkCrlCtx
    4%nat 197%nat 1
    10%nat 12%nat
    22%nat 71%nat
    2227619164585984 2227623459553280
    true true true 200%nat 1%nat
    201%nat 12%nat SIG_ALG_ECDSA HASH_ALG_SHA384
    213%nat 106%nat 220%nat 49%nat 271%nat 48%nat).
Proof.
  vm_compute. reflexivity.
Qed.

Theorem kat_crl_p384_no_revoked :
  parse_x509_crl vec_crl_valid_v2_p384_no_revoked =
  Some (mkCrlCtx
    4%nat 168%nat 1
    10%nat 12%nat
    22%nat 71%nat
    2227619164585984 2227623459553280
    false true true 171%nat 1%nat
    172%nat 12%nat SIG_ALG_ECDSA HASH_ALG_SHA384
    184%nat 106%nat 191%nat 48%nat 241%nat 49%nat).
Proof.
  vm_compute. reflexivity.
Qed.

Theorem kat_relaxed_stream_cert_and_crl :
  match parse_x509_cert_relaxed vec_relaxed_cert_with_trailing_bytes with
  | Some (_, 519%nat) => true
  | _ => false
  end = true /\
  match parse_x509_crl_relaxed vec_relaxed_crl_with_trailing_bytes with
  | Some (_, 319%nat) => true
  | _ => false
  end = true /\
  match parse_x509_cert_relaxed_status vec_relaxed_cert_with_trailing_bytes with
  | RelaxedOk _ 519%nat => true
  | _ => false
  end = true /\
  match parse_x509_crl_relaxed_status vec_relaxed_crl_with_trailing_bytes with
  | RelaxedOk _ 319%nat => true
  | _ => false
  end = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.
