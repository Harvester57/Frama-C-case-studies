(** * RFC 8446 Section 7.1 / 7.3 TLS 1.3 HKDF-SHA-384 Key Schedule & Hybrid Composition
 *
 * Track B: Rocq 9.2 (Stdlib + Sha3KdfVerified + Mlkem1024Verified + P384Verified).
 * Zero admitted proofs, zero custom axioms, closed under the global context.
 *
 * Composes Sha3KdfVerified ({Sha384Spec, HmacHkdfSpec}) and HybridKemSpec
 * (qualified imports to avoid valid_byte/ct_memeq/secure_zero shadowing)
 * and proves:
 *   1. Exact empty SHA-384 digest KAT (tls13_empty_sha384_hash_kat).
 *   2. Exact HkdfLabel wire-length formula and 520-byte upper bound
 *      (tls13_hkdf_label_len).
 *   3. Unconditional HkdfLabel injectivity / domain separation
 *      (tls13_hkdf_label_injective).
 *   4. Exact output lengths for HKDF-Expand-Label (tls13_hkdf_expand_label_len),
 *      Derive-Secret (tls13_derive_secret_len_48), and AES-256-GCM traffic keys
 *      (tls13_traffic_keys_len_32_12).
 *   5. Universal end-to-end client-server key schedule agreement composed over
 *      RFC 10024 SecP384r1MLKEM1024 (tls13_handshake_keys_client_server_agree).
 *   6. Concrete RFC 8446 TLS_AES_256_GCM_SHA384 key schedule KAT from the
 *      80-byte SecP384r1MLKEM1024 hybrid shared secret
 *      (tls13_secp384r1_mlkem1024_schedule_kat) and official NIST ACVP
 *      TLS-v1.3-KDF-RFC8446 SHA2-384 KATs (tls13_acvp_rfc8446_sha384_kat).
 *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From Sha3KdfVerified Require Sha384Spec HmacHkdfSpec.
From Mlkem1024Verified Require MlkemSpec.
From SecP384r1Mlkem1024Verified Require Import P384EcdhSpec HybridKemSpec.
Import ListNotations.

Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Locked RFC 8446 TLS_AES_256_GCM_SHA384 Constants (4-way synced)        *)
(* ========================================================================= *)

Definition tls13_cipher_suite_id : Z := 0x1302.

Definition tls13_sha384_hash_len : nat := 48%nat.
Definition tls13_aes256_gcm_key_len : nat := 32%nat.
Definition tls13_aes256_gcm_iv_len : nat := 12%nat.
Definition tls13_label_prefix_len : nat := 6%nat.
Definition tls13_max_label_len : nat := 249%nat.
Definition tls13_max_context_len : nat := 255%nat.
Definition tls13_hkdf_label_max_bytes : nat := 520%nat.

(** ASCII "tls13 " *)
Definition tls13_label_prefix : list Z :=
  [ 0x74; 0x6c; 0x73; 0x31; 0x33; 0x20 ].

(** SHA-384("") *)
Definition tls13_empty_sha384_hash : list Z :=
  [ 0x38; 0xb0; 0x60; 0xa7; 0x51; 0xac; 0x96; 0x38;
    0x4c; 0xd9; 0x32; 0x7e; 0xb1; 0xb1; 0xe3; 0x6a;
    0x21; 0xfd; 0xb7; 0x11; 0x14; 0xbe; 0x07; 0x43;
    0x4c; 0x0c; 0xc7; 0xbf; 0x63; 0xf6; 0xe1; 0xda;
    0x27; 0x4e; 0xde; 0xbf; 0xe7; 0x6f; 0x65; 0xfb;
    0xd5; 0x1a; 0xd2; 0xf1; 0x48; 0x98; 0xb9; 0x5b ].

(** ASCII "derived" *)
Definition tls13_label_derived : list Z :=
  [ 0x64; 0x65; 0x72; 0x69; 0x76; 0x65; 0x64 ].

(** ASCII "c hs traffic" *)
Definition tls13_label_c_hs_traffic : list Z :=
  [ 0x63; 0x20; 0x68; 0x73; 0x20; 0x74; 0x72; 0x61; 0x66; 0x66; 0x69; 0x63 ].

(** ASCII "s hs traffic" *)
Definition tls13_label_s_hs_traffic : list Z :=
  [ 0x73; 0x20; 0x68; 0x73; 0x20; 0x74; 0x72; 0x61; 0x66; 0x66; 0x69; 0x63 ].

(** ASCII "c ap traffic" *)
Definition tls13_label_c_ap_traffic : list Z :=
  [ 0x63; 0x20; 0x61; 0x70; 0x20; 0x74; 0x72; 0x61; 0x66; 0x66; 0x69; 0x63 ].

(** ASCII "s ap traffic" *)
Definition tls13_label_s_ap_traffic : list Z :=
  [ 0x73; 0x20; 0x61; 0x70; 0x20; 0x74; 0x72; 0x61; 0x66; 0x66; 0x69; 0x63 ].

(** ASCII "key" *)
Definition tls13_label_key : list Z :=
  [ 0x6b; 0x65; 0x79 ].

(** ASCII "iv" *)
Definition tls13_label_iv : list Z :=
  [ 0x69; 0x76 ].

(* ========================================================================= *)
(* 2. RFC 8446 HkdfLabel, HKDF-Expand-Label, Derive-Secret & Key Schedule    *)
(* ========================================================================= *)

Definition encode_be16 (L : nat) : list Z :=
  [ Z.of_nat (L / 256); Z.of_nat (L mod 256) ].

Definition tls13_hkdf_label (out_len : nat) (label ctx : list Z) : option (list Z) :=
  if andb (andb (Nat.leb out_len HmacHkdfSpec.hkdf_max_okm_len)
                (Nat.leb (length label) tls13_max_label_len))
          (Nat.leb (length ctx) tls13_max_context_len) then
    let full_label := tls13_label_prefix ++ label in
    Some (encode_be16 out_len
          ++ [Z.of_nat (length full_label)] ++ full_label
          ++ [Z.of_nat (length ctx)] ++ ctx)
  else None.

Definition tls13_hkdf_expand_label
  (secret label ctx : list Z) (out_len : nat) : option (list Z) :=
  match tls13_hkdf_label out_len label ctx with
  | None => None
  | Some info => HmacHkdfSpec.hkdf_expand secret info out_len
  end.

Definition tls13_derive_secret
  (secret label transcript_hash : list Z) : option (list Z) :=
  if Nat.eqb (length transcript_hash) tls13_sha384_hash_len then
    tls13_hkdf_expand_label secret label transcript_hash tls13_sha384_hash_len
  else None.

Record tls13_traffic_keys : Type := mkTls13TrafficKeys {
  tk_key : list Z;
  tk_iv  : list Z
}.

Definition tls13_derive_traffic_keys (traffic_secret : list Z) : option tls13_traffic_keys :=
  match tls13_hkdf_expand_label traffic_secret tls13_label_key [] tls13_aes256_gcm_key_len,
        tls13_hkdf_expand_label traffic_secret tls13_label_iv [] tls13_aes256_gcm_iv_len with
  | Some k, Some iv => Some (mkTls13TrafficKeys k iv)
  | _, _ => None
  end.

Record tls13_handshake_keys : Type := mkTls13HandshakeKeys {
  hk_early_secret : list Z;
  hk_derived_early : list Z;
  hk_handshake_secret : list Z;
  hk_client_hs_traffic_secret : list Z;
  hk_server_hs_traffic_secret : list Z;
  hk_client_hs_keys : tls13_traffic_keys;
  hk_server_hs_keys : tls13_traffic_keys
}.

Record tls13_app_keys : Type := mkTls13AppKeys {
  ak_derived_hs : list Z;
  ak_master_secret : list Z;
  ak_client_app_traffic_secret_0 : list Z;
  ak_server_app_traffic_secret_0 : list Z;
  ak_client_app_keys : tls13_traffic_keys;
  ak_server_app_keys : tls13_traffic_keys
}.

Definition tls13_zero_hash : list Z :=
  repeat 0 tls13_sha384_hash_len.

Definition tls13_derive_handshake_keys
  (psk shared_secret ch_sh_hash : list Z) : option tls13_handshake_keys :=
  let psk_ikm := match psk with [] => tls13_zero_hash | _ => psk end in
  let early_secret := HmacHkdfSpec.hkdf_extract tls13_zero_hash psk_ikm in
  match tls13_derive_secret early_secret tls13_label_derived tls13_empty_sha384_hash with
  | None => None
  | Some derived_early =>
      let hs_secret := HmacHkdfSpec.hkdf_extract derived_early shared_secret in
      match tls13_derive_secret hs_secret tls13_label_c_hs_traffic ch_sh_hash,
            tls13_derive_secret hs_secret tls13_label_s_hs_traffic ch_sh_hash with
      | Some c_hs, Some s_hs =>
          match tls13_derive_traffic_keys c_hs, tls13_derive_traffic_keys s_hs with
          | Some c_tk, Some s_tk =>
              Some (mkTls13HandshakeKeys
                      early_secret derived_early hs_secret c_hs s_hs c_tk s_tk)
          | _, _ => None
          end
      | _, _ => None
      end
  end.

Definition tls13_derive_app_keys
  (handshake_secret sf_hash : list Z) : option tls13_app_keys :=
  match tls13_derive_secret handshake_secret tls13_label_derived tls13_empty_sha384_hash with
  | None => None
  | Some derived_hs =>
      let master_secret := HmacHkdfSpec.hkdf_extract derived_hs tls13_zero_hash in
      match tls13_derive_secret master_secret tls13_label_c_ap_traffic sf_hash,
            tls13_derive_secret master_secret tls13_label_s_ap_traffic sf_hash with
      | Some c_ap, Some s_ap =>
          match tls13_derive_traffic_keys c_ap, tls13_derive_traffic_keys s_ap with
          | Some c_tk, Some s_tk =>
              Some (mkTls13AppKeys derived_hs master_secret c_ap s_ap c_tk s_tk)
          | _, _ => None
          end
      | _, _ => None
      end
  end.

Definition secp384r1_mlkem1024_tls13_server_derive
  (ec_sk_s mlkem_m client_share psk ch_sh_hash sf_hash : list Z)
  : option (list Z * tls13_handshake_keys * tls13_app_keys) :=
  match hybrid_server_encaps ec_sk_s mlkem_m client_share with
  | None => None
  | Some (server_share, hybrid_ss) =>
      match tls13_derive_handshake_keys psk hybrid_ss ch_sh_hash with
      | None => None
      | Some hs_keys =>
          match tls13_derive_app_keys (hk_handshake_secret hs_keys) sf_hash with
          | None => None
          | Some app_keys => Some (server_share, hs_keys, app_keys)
          end
      end
  end.

Definition secp384r1_mlkem1024_tls13_client_derive
  (ec_sk_c mlkem_dk server_share psk ch_sh_hash sf_hash : list Z)
  : option (tls13_handshake_keys * tls13_app_keys) :=
  match hybrid_client_decaps ec_sk_c mlkem_dk server_share with
  | None => None
  | Some hybrid_ss =>
      match tls13_derive_handshake_keys psk hybrid_ss ch_sh_hash with
      | None => None
      | Some hs_keys =>
          match tls13_derive_app_keys (hk_handshake_secret hs_keys) sf_hash with
          | None => None
          | Some app_keys => Some (hs_keys, app_keys)
          end
      end
  end.

(* ========================================================================= *)
(* 3. Headline Structural, Domain-Separation, and Agreement Theorems         *)
(* ========================================================================= *)

Theorem tls13_empty_sha384_hash_kat :
  Sha384Spec.sha384_hash [] = tls13_empty_sha384_hash.
Proof.
  exact Sha384Spec.sha384_empty_kat.
Qed.

Theorem tls13_hkdf_label_len : forall out_len label ctx buf,
  tls13_hkdf_label out_len label ctx = Some buf ->
  length buf = (10 + length label + length ctx)%nat /\
  (length buf <= tls13_hkdf_label_max_bytes)%nat.
Proof.
  intros out_len label ctx buf H.
  unfold tls13_hkdf_label in H.
  destruct (andb (andb (Nat.leb out_len HmacHkdfSpec.hkdf_max_okm_len)
                       (Nat.leb (length label) tls13_max_label_len))
                 (Nat.leb (length ctx) tls13_max_context_len)) eqn:Hok; [| discriminate].
  rewrite !andb_true_iff, !Nat.leb_le in Hok.
  destruct Hok as [[_ Hl] Hc].
  apply Some_inj in H; subst buf.
  cbv zeta.
  rewrite !length_app.
  unfold encode_be16, tls13_label_prefix.
  cbn [length].
  unfold tls13_max_label_len, tls13_max_context_len, tls13_hkdf_label_max_bytes in *.
  lia.
Qed.

Lemma app_eq_of_length_eq : forall {A : Type} (a b c d : list A),
  length a = length c ->
  a ++ b = c ++ d ->
  a = c /\ b = d.
Proof.
  induction a as [| x xs IH]; intros b [| y ys] d Hlen Heq; simpl in *; try lia.
  - split; [reflexivity | exact Heq].
  - injection Heq as <- Htl.
    destruct (IH b ys d ltac:(lia) Htl) as [-> ->].
    split; reflexivity.
Qed.

Lemma cons_inj_3 : forall {A : Type} (a1 b1 c1 a2 b2 c2 : A) (l1 l2 : list A),
  a1 :: b1 :: c1 :: l1 = a2 :: b2 :: c2 :: l2 ->
  a1 = a2 /\ b1 = b2 /\ c1 = c2 /\ l1 = l2.
Proof.
  intros A a1 b1 c1 a2 b2 c2 l1 l2 H.
  assert (Ha : a1 = a2) by (apply (f_equal (fun l => hd a1 l)) in H; exact H).
  assert (H1 : b1 :: c1 :: l1 = b2 :: c2 :: l2) by (apply (f_equal (@tl A)) in H; exact H).
  assert (Hb : b1 = b2) by (apply (f_equal (fun l => hd b1 l)) in H1; exact H1).
  assert (H2 : c1 :: l1 = c2 :: l2) by (apply (f_equal (@tl A)) in H1; exact H1).
  assert (Hc : c1 = c2) by (apply (f_equal (fun l => hd c1 l)) in H2; exact H2).
  assert (Hl : l1 = l2) by (apply (f_equal (@tl A)) in H2; exact H2).
  repeat split; assumption.
Qed.

Theorem tls13_hkdf_label_injective : forall L1 L2 l1 l2 c1 c2 buf,
  tls13_hkdf_label L1 l1 c1 = Some buf ->
  tls13_hkdf_label L2 l2 c2 = Some buf ->
  L1 = L2 /\ l1 = l2 /\ c1 = c2.
Proof.
  intros L1 L2 l1 l2 c1 c2 buf H1 H2.
  unfold tls13_hkdf_label in H1, H2.
  destruct (andb (andb (Nat.leb L1 HmacHkdfSpec.hkdf_max_okm_len)
                       (Nat.leb (length l1) tls13_max_label_len))
                 (Nat.leb (length c1) tls13_max_context_len)) eqn:Hok1; [| discriminate].
  destruct (andb (andb (Nat.leb L2 HmacHkdfSpec.hkdf_max_okm_len)
                       (Nat.leb (length l2) tls13_max_label_len))
                 (Nat.leb (length c2) tls13_max_context_len)) eqn:Hok2; [| discriminate].
  apply Some_inj in H1; subst buf.
  apply Some_inj in H2.
  unfold encode_be16 in H2.
  rewrite !length_app in H2.
  change (length tls13_label_prefix) with 6%nat in H2.
  change ([Z.of_nat (L2 / 256); Z.of_nat (L2 mod 256)] ++
          [Z.of_nat (6 + length l2)] ++ (tls13_label_prefix ++ l2) ++
          [Z.of_nat (length c2)] ++ c2)
    with (Z.of_nat (L2 / 256) :: Z.of_nat (L2 mod 256) :: Z.of_nat (6 + length l2) ::
          (tls13_label_prefix ++ l2) ++ (Z.of_nat (length c2) :: c2)) in H2.
  change ([Z.of_nat (L1 / 256); Z.of_nat (L1 mod 256)] ++
          [Z.of_nat (6 + length l1)] ++ (tls13_label_prefix ++ l1) ++
          [Z.of_nat (length c1)] ++ c1)
    with (Z.of_nat (L1 / 256) :: Z.of_nat (L1 mod 256) :: Z.of_nat (6 + length l1) ::
          (tls13_label_prefix ++ l1) ++ (Z.of_nat (length c1) :: c1)) in H2.
  destruct (cons_inj_3 _ _ _ _ _ _ _ _ H2) as [Hhi [Hlo [Hllen Hrest]]].
  apply Nat2Z.inj in Hhi.
  apply Nat2Z.inj in Hlo.
  apply Nat2Z.inj in Hllen.
  assert (HL : L1 = L2).
  { pose proof (Nat.div_mod L1 256 ltac:(lia)) as Hd1.
    pose proof (Nat.div_mod L2 256 ltac:(lia)) as Hd2.
    lia. }
  assert (Hll : length l2 = length l1) by lia.
  rewrite <- !app_assoc in Hrest.
  apply app_inv_head in Hrest.
  destruct (app_eq_of_length_eq l2 (Z.of_nat (length c2) :: c2)
                                l1 (Z.of_nat (length c1) :: c1) Hll Hrest)
    as [Hl Hc_cons].
  assert (Hc : c2 = c1) by (apply (f_equal (@tl Z)) in Hc_cons; exact Hc_cons).
  split; [exact HL | split; [symmetry; exact Hl | symmetry; exact Hc]].
Qed.

Theorem tls13_hkdf_expand_label_len : forall secret label ctx out_len okm,
  tls13_hkdf_expand_label secret label ctx out_len = Some okm ->
  length okm = out_len.
Proof.
  intros secret label ctx out_len okm H.
  unfold tls13_hkdf_expand_label in H.
  destruct (tls13_hkdf_label out_len label ctx) as [info |] eqn:Hlbl; [| discriminate].
  unfold tls13_hkdf_label in Hlbl.
  destruct (andb (andb (Nat.leb out_len HmacHkdfSpec.hkdf_max_okm_len)
                       (Nat.leb (length label) tls13_max_label_len))
                 (Nat.leb (length ctx) tls13_max_context_len)) eqn:Hok; [| discriminate].
  rewrite !andb_true_iff, !Nat.leb_le in Hok.
  destruct Hok as [[HL _] _].
  destruct (HmacHkdfSpec.hkdf_expand_len_exact secret info out_len HL) as [okm' [Hexp Hlen]].
  rewrite Hexp in H. injection H as <-. exact Hlen.
Qed.

Theorem tls13_derive_secret_len_48 : forall secret label th out,
  tls13_derive_secret secret label th = Some out ->
  length out = 48%nat.
Proof.
  intros secret label th out H.
  unfold tls13_derive_secret in H.
  destruct (Nat.eqb (length th) tls13_sha384_hash_len); [| discriminate].
  apply (tls13_hkdf_expand_label_len secret label th tls13_sha384_hash_len out H).
Qed.

Theorem tls13_traffic_keys_len_32_12 : forall ts tk,
  tls13_derive_traffic_keys ts = Some tk ->
  length (tk_key tk) = 32%nat /\ length (tk_iv tk) = 12%nat.
Proof.
  intros ts tk H.
  unfold tls13_derive_traffic_keys in H.
  destruct (tls13_hkdf_expand_label ts tls13_label_key [] tls13_aes256_gcm_key_len) as [k |] eqn:Hk;
    [| discriminate].
  destruct (tls13_hkdf_expand_label ts tls13_label_iv [] tls13_aes256_gcm_iv_len) as [iv |] eqn:Hiv;
    [| discriminate].
  injection H as <-. simpl.
  split.
  - apply (tls13_hkdf_expand_label_len _ _ _ _ _ Hk).
  - apply (tls13_hkdf_expand_label_len _ _ _ _ _ Hiv).
Qed.

Lemma tls13_hkdf_expand_label_total : forall secret label ctx out_len,
  (out_len <= HmacHkdfSpec.hkdf_max_okm_len)%nat ->
  (length label <= tls13_max_label_len)%nat ->
  (length ctx <= tls13_max_context_len)%nat ->
  exists okm, tls13_hkdf_expand_label secret label ctx out_len = Some okm /\ length okm = out_len.
Proof.
  intros secret label ctx out_len HL Hl Hc.
  unfold tls13_hkdf_expand_label, tls13_hkdf_label.
  assert (Hok : andb (andb (Nat.leb out_len HmacHkdfSpec.hkdf_max_okm_len)
                           (Nat.leb (length label) tls13_max_label_len))
                     (Nat.leb (length ctx) tls13_max_context_len) = true).
  { rewrite !andb_true_iff, !Nat.leb_le. repeat split; assumption. }
  rewrite Hok.
  apply HmacHkdfSpec.hkdf_expand_len_exact; exact HL.
Qed.

Lemma tls13_derive_secret_total : forall secret label th,
  (length label <= tls13_max_label_len)%nat ->
  length th = 48%nat ->
  exists out, tls13_derive_secret secret label th = Some out /\ length out = 48%nat.
Proof.
  intros secret label th Hl Hth.
  unfold tls13_derive_secret.
  rewrite Hth. cbn [tls13_sha384_hash_len Nat.eqb].
  apply tls13_hkdf_expand_label_total;
    [unfold HmacHkdfSpec.hkdf_max_okm_len, HmacHkdfSpec.hkdf_max_blocks, HmacHkdfSpec.hkdf_hash_len; lia
    | exact Hl
    | unfold tls13_max_context_len; lia].
Qed.

Lemma tls13_derive_traffic_keys_total : forall ts,
  exists tk, tls13_derive_traffic_keys ts = Some tk /\
             length (tk_key tk) = 32%nat /\ length (tk_iv tk) = 12%nat.
Proof.
  intro ts. unfold tls13_derive_traffic_keys.
  destruct (tls13_hkdf_expand_label_total ts tls13_label_key [] tls13_aes256_gcm_key_len)
    as [k [Hk Hkl]].
  { unfold tls13_aes256_gcm_key_len, HmacHkdfSpec.hkdf_max_okm_len,
           HmacHkdfSpec.hkdf_max_blocks, HmacHkdfSpec.hkdf_hash_len; lia. }
  { unfold tls13_label_key, tls13_max_label_len; simpl; lia. }
  { unfold tls13_max_context_len; simpl; lia. }
  destruct (tls13_hkdf_expand_label_total ts tls13_label_iv [] tls13_aes256_gcm_iv_len)
    as [iv [Hiv Hivl]].
  { unfold tls13_aes256_gcm_iv_len, HmacHkdfSpec.hkdf_max_okm_len,
           HmacHkdfSpec.hkdf_max_blocks, HmacHkdfSpec.hkdf_hash_len; lia. }
  { unfold tls13_label_iv, tls13_max_label_len; simpl; lia. }
  { unfold tls13_max_context_len; simpl; lia. }
  rewrite Hk, Hiv.
  exists (mkTls13TrafficKeys k iv). repeat split; assumption.
Qed.

Lemma tls13_derive_handshake_keys_total : forall psk ss ch_sh_hash,
  length ch_sh_hash = 48%nat ->
  exists hs_keys,
    tls13_derive_handshake_keys psk ss ch_sh_hash = Some hs_keys /\
    length (hk_early_secret hs_keys) = 48%nat /\
    length (hk_derived_early hs_keys) = 48%nat /\
    length (hk_handshake_secret hs_keys) = 48%nat /\
    length (hk_client_hs_traffic_secret hs_keys) = 48%nat /\
    length (hk_server_hs_traffic_secret hs_keys) = 48%nat /\
    length (tk_key (hk_client_hs_keys hs_keys)) = 32%nat /\
    length (tk_iv (hk_client_hs_keys hs_keys)) = 12%nat /\
    length (tk_key (hk_server_hs_keys hs_keys)) = 32%nat /\
    length (tk_iv (hk_server_hs_keys hs_keys)) = 12%nat.
Proof.
  intros psk ss ch_sh_hash Hch.
  unfold tls13_derive_handshake_keys.
  set (psk_ikm := match psk with [] => tls13_zero_hash | _ => psk end).
  set (early := HmacHkdfSpec.hkdf_extract tls13_zero_hash psk_ikm).
  destruct (tls13_derive_secret_total early tls13_label_derived tls13_empty_sha384_hash)
    as [d_early [Hde Hdel]].
  { unfold tls13_label_derived, tls13_max_label_len; simpl; lia. }
  { reflexivity. }
  rewrite Hde.
  set (hs := HmacHkdfSpec.hkdf_extract d_early ss).
  destruct (tls13_derive_secret_total hs tls13_label_c_hs_traffic ch_sh_hash)
    as [c_hs [Hchs Hchsl]].
  { unfold tls13_label_c_hs_traffic, tls13_max_label_len; simpl; lia. }
  { exact Hch. }
  destruct (tls13_derive_secret_total hs tls13_label_s_hs_traffic ch_sh_hash)
    as [s_hs [Hshs Hshsl]].
  { unfold tls13_label_s_hs_traffic, tls13_max_label_len; simpl; lia. }
  { exact Hch. }
  rewrite Hchs, Hshs.
  destruct (tls13_derive_traffic_keys_total c_hs) as [c_tk [Hctk [Hck Hciv]]].
  destruct (tls13_derive_traffic_keys_total s_hs) as [s_tk [Hstk [Hsk Hsiv]]].
  rewrite Hctk, Hstk.
  eexists. repeat split; simpl; try assumption; apply HmacHkdfSpec.hkdf_extract_len_48.
Qed.

Lemma tls13_derive_app_keys_total : forall hs_secret sf_hash,
  length sf_hash = 48%nat ->
  exists app_keys,
    tls13_derive_app_keys hs_secret sf_hash = Some app_keys /\
    length (ak_derived_hs app_keys) = 48%nat /\
    length (ak_master_secret app_keys) = 48%nat /\
    length (ak_client_app_traffic_secret_0 app_keys) = 48%nat /\
    length (ak_server_app_traffic_secret_0 app_keys) = 48%nat /\
    length (tk_key (ak_client_app_keys app_keys)) = 32%nat /\
    length (tk_iv (ak_client_app_keys app_keys)) = 12%nat /\
    length (tk_key (ak_server_app_keys app_keys)) = 32%nat /\
    length (tk_iv (ak_server_app_keys app_keys)) = 12%nat.
Proof.
  intros hs_secret sf_hash Hsf.
  unfold tls13_derive_app_keys.
  destruct (tls13_derive_secret_total hs_secret tls13_label_derived tls13_empty_sha384_hash)
    as [d_hs [Hdhs Hdhsl]].
  { unfold tls13_label_derived, tls13_max_label_len; simpl; lia. }
  { reflexivity. }
  rewrite Hdhs.
  set (ms := HmacHkdfSpec.hkdf_extract d_hs tls13_zero_hash).
  destruct (tls13_derive_secret_total ms tls13_label_c_ap_traffic sf_hash)
    as [c_ap [Hcap Hcapl]].
  { unfold tls13_label_c_ap_traffic, tls13_max_label_len; simpl; lia. }
  { exact Hsf. }
  destruct (tls13_derive_secret_total ms tls13_label_s_ap_traffic sf_hash)
    as [s_ap [Hsap Hsapl]].
  { unfold tls13_label_s_ap_traffic, tls13_max_label_len; simpl; lia. }
  { exact Hsf. }
  rewrite Hcap, Hsap.
  destruct (tls13_derive_traffic_keys_total c_ap) as [c_tk [Hctk [Hck Hciv]]].
  destruct (tls13_derive_traffic_keys_total s_ap) as [s_tk [Hstk [Hsk Hsiv]]].
  rewrite Hctk, Hstk.
  eexists. repeat split; simpl; try assumption; apply HmacHkdfSpec.hkdf_extract_len_48.
Qed.

Theorem tls13_handshake_keys_client_server_agree :
  forall ec_sk_c ec_sk_s d z m psk ch_sh_hash sf_hash,
  is_valid_scalar_bytes ec_sk_c = true ->
  is_valid_scalar_bytes ec_sk_s = true ->
  length d = 32%nat ->
  length z = 32%nat ->
  length m = 32%nat ->
  length ch_sh_hash = 48%nat ->
  length sf_hash = 48%nat ->
  (let '(ek, dk) := MlkemSpec.mlkem1024_keygen_internal d z in
   let dk_pke := firstn 1536 dk in
   let '(_, ct) := MlkemSpec.mlkem1024_encaps_internal ek m in
   MlkemSpec.kpke_decrypt dk_pke ct = m) ->
  exists client_share dk server_share hs_keys app_keys,
    hybrid_client_keygen ec_sk_c d z = Some (client_share, dk) /\
    secp384r1_mlkem1024_tls13_server_derive ec_sk_s m client_share psk ch_sh_hash sf_hash =
      Some (server_share, hs_keys, app_keys) /\
    secp384r1_mlkem1024_tls13_client_derive ec_sk_c dk server_share psk ch_sh_hash sf_hash =
      Some (hs_keys, app_keys) /\
    length (hk_handshake_secret hs_keys) = 48%nat /\
    length (hk_client_hs_traffic_secret hs_keys) = 48%nat /\
    length (hk_server_hs_traffic_secret hs_keys) = 48%nat /\
    length (tk_key (hk_client_hs_keys hs_keys)) = 32%nat /\
    length (tk_iv (hk_client_hs_keys hs_keys)) = 12%nat /\
    length (ak_master_secret app_keys) = 48%nat /\
    length (tk_key (ak_client_app_keys app_keys)) = 32%nat /\
    length (tk_iv (ak_client_app_keys app_keys)) = 12%nat.
Proof.
  intros ec_sk_c ec_sk_s d z m psk ch_sh_hash sf_hash Hc Hs Hd Hz Hm Hch Hsf Hdec.
  destruct (hybrid_client_server_agree ec_sk_c ec_sk_s d z m Hc Hs Hd Hz Hm Hdec)
    as [client_share [dk [server_share [ss [Hkg [Henc [Hdecs _]]]]]]].
  destruct (tls13_derive_handshake_keys_total psk ss ch_sh_hash Hch)
    as [hs_keys [Hhs [_ [_ [Hhs_l [Hchs_l [Hshs_l [Hck_l [Hciv_l _]]]]]]]]].
  destruct (tls13_derive_app_keys_total (hk_handshake_secret hs_keys) sf_hash Hsf)
    as [app_keys [Happ [_ [Hms_l [_ [_ [Hcak_l [Hcaiv_l _]]]]]]]].
  exists client_share, dk, server_share, hs_keys, app_keys.
  unfold secp384r1_mlkem1024_tls13_server_derive, secp384r1_mlkem1024_tls13_client_derive.
  rewrite Henc, Hdecs, Hhs, Happ.
  repeat split; assumption.
Qed.

(* ========================================================================= *)
(* 4. Concrete RFC 8446 SHA-384 Key Schedule KATs (PROVENANCE_MANIFEST.json) *)
(* ========================================================================= *)

Definition kat_tls13_ch_sh_hash : list Z :=
  [ 0x1e; 0x36; 0xc1; 0xa8; 0xe6; 0x13; 0xdd; 0x23; 0xec; 0x3a; 0xfd; 0xcc; 0x0d; 0x60; 0x4d; 0x8b;
    0xaf; 0xbb; 0xf8; 0xaf; 0xd8; 0x59; 0xc2; 0xc0; 0x68; 0xa3; 0x12; 0x48; 0x0b; 0x6d; 0x7e; 0x50;
    0x9a; 0x9b; 0x11; 0xa4; 0x77; 0x01; 0x28; 0x96; 0x38; 0xa5; 0xe7; 0xf8; 0xe6; 0x61; 0x6b; 0xfc ].

Definition kat_tls13_sf_hash : list Z :=
  [ 0xd4; 0xc4; 0x26; 0xc4; 0x21; 0x63; 0x9b; 0x77; 0xc6; 0x46; 0x44; 0xa2; 0x20; 0x5c; 0xad; 0xce;
    0x84; 0xc6; 0xdc; 0x45; 0x32; 0xae; 0xb2; 0x77; 0xc9; 0xab; 0x13; 0x71; 0x54; 0x99; 0xb5; 0x71;
    0x57; 0x78; 0xb9; 0xb0; 0x6c; 0xb3; 0x9c; 0xf4; 0xd0; 0xed; 0x85; 0x7f; 0x8b; 0x65; 0x95; 0x33 ].

Definition kat_tls13_early_secret : list Z :=
  [ 0x7e; 0xe8; 0x20; 0x6f; 0x55; 0x70; 0x02; 0x3e; 0x6d; 0xc7; 0x51; 0x9e; 0xb1; 0x07; 0x3b; 0xc4;
    0xe7; 0x91; 0xad; 0x37; 0xb5; 0xc3; 0x82; 0xaa; 0x10; 0xba; 0x18; 0xe2; 0x35; 0x7e; 0x71; 0x69;
    0x71; 0xf9; 0x36; 0x2f; 0x2c; 0x2f; 0xe2; 0xa7; 0x6b; 0xfd; 0x78; 0xdf; 0xec; 0x4e; 0xa9; 0xb5 ].

Definition kat_tls13_derived_early : list Z :=
  [ 0x15; 0x91; 0xda; 0xc5; 0xcb; 0xbf; 0x03; 0x30; 0xa4; 0xa8; 0x4d; 0xe9; 0xc7; 0x53; 0x33; 0x0e;
    0x92; 0xd0; 0x1f; 0x0a; 0x88; 0x21; 0x4b; 0x44; 0x64; 0x97; 0x2f; 0xd6; 0x68; 0x04; 0x9e; 0x93;
    0xe5; 0x2f; 0x2b; 0x16; 0xfa; 0xd9; 0x22; 0xfd; 0xc0; 0x58; 0x44; 0x78; 0x42; 0x8f; 0x28; 0x2b ].

Definition kat_tls13_handshake_secret : list Z :=
  [ 0x38; 0x24; 0xee; 0x85; 0x35; 0x06; 0x82; 0x72; 0xb9; 0x00; 0xca; 0x33; 0x3e; 0x10; 0x99; 0x75;
    0x3c; 0x41; 0x39; 0xbd; 0x11; 0x79; 0x7f; 0xbe; 0x55; 0xd1; 0x23; 0x35; 0xe5; 0x26; 0xfe; 0xad;
    0x5b; 0x86; 0xd4; 0x3a; 0xbc; 0x53; 0x14; 0x16; 0x6f; 0xd3; 0x3f; 0x11; 0xe7; 0x04; 0x32; 0x30 ].

Definition kat_tls13_client_hs_traffic_secret : list Z :=
  [ 0x46; 0xf5; 0x18; 0x2d; 0x3e; 0x3d; 0x07; 0xf4; 0xdb; 0x18; 0x49; 0x5f; 0x88; 0xb7; 0x41; 0x8d;
    0x03; 0x0a; 0x37; 0x0f; 0xa1; 0xc2; 0x23; 0xcf; 0xc9; 0xd4; 0xd7; 0xd3; 0x3a; 0x78; 0x93; 0x06;
    0xb2; 0x9c; 0xf5; 0x0a; 0x1b; 0x08; 0xf2; 0xa2; 0xd8; 0xee; 0x58; 0xd4; 0x7f; 0x56; 0xb0; 0x80 ].

Definition kat_tls13_server_hs_traffic_secret : list Z :=
  [ 0x42; 0x36; 0x39; 0xda; 0x17; 0xff; 0x1f; 0xc2; 0xfb; 0xe9; 0x75; 0xb0; 0xa9; 0x4f; 0x9f; 0x39;
    0x1e; 0x24; 0x42; 0xca; 0x1c; 0x2d; 0x74; 0x9d; 0xd2; 0x22; 0x39; 0x75; 0xd4; 0xc8; 0x14; 0xdf;
    0x3d; 0x6d; 0x8d; 0x04; 0xdd; 0x90; 0x3e; 0xaf; 0x67; 0x83; 0x81; 0x11; 0xbf; 0x3d; 0xa3; 0xe5 ].

Definition kat_tls13_client_hs_key : list Z :=
  [ 0x01; 0x0c; 0x91; 0x91; 0xfc; 0x71; 0x1c; 0xc0; 0xd8; 0xc3; 0x18; 0x58; 0xad; 0x8c; 0x6f; 0x9b;
    0x64; 0x2a; 0x81; 0x14; 0x2d; 0x40; 0xf3; 0xb8; 0xcd; 0x9c; 0x27; 0xc5; 0xee; 0xb0; 0xc5; 0xf9 ].

Definition kat_tls13_client_hs_iv : list Z :=
  [ 0xf2; 0x11; 0x96; 0xb2; 0x12; 0x1b; 0xfd; 0xbd; 0x80; 0x5f; 0x37; 0x26 ].

Definition kat_tls13_server_hs_key : list Z :=
  [ 0x74; 0xbc; 0x69; 0x65; 0xa5; 0x73; 0x74; 0x3c; 0x67; 0x36; 0xc9; 0xe5; 0xee; 0xd8; 0x24; 0xb5;
    0x68; 0x9f; 0x41; 0x4f; 0x0f; 0x0d; 0xf9; 0x4c; 0x91; 0x9b; 0xab; 0x66; 0xc8; 0xcd; 0x95; 0xe0 ].

Definition kat_tls13_server_hs_iv : list Z :=
  [ 0x85; 0x62; 0xbe; 0x7c; 0xc9; 0xa1; 0xe4; 0x60; 0x8b; 0x93; 0x65; 0xf3 ].

Definition kat_tls13_derived_hs : list Z :=
  [ 0xda; 0xcf; 0xdf; 0xc5; 0xbe; 0xef; 0x66; 0xee; 0xc1; 0xc9; 0xb8; 0xca; 0xd8; 0x00; 0x0c; 0xd0;
    0xdc; 0xe9; 0xcf; 0xee; 0xb4; 0x24; 0xa1; 0x23; 0x7e; 0xf7; 0xc7; 0xd7; 0x30; 0x5b; 0xc7; 0x4a;
    0x2c; 0xf9; 0xec; 0x57; 0xe7; 0x62; 0x25; 0xdd; 0x90; 0x24; 0xe7; 0x34; 0xf1; 0x42; 0xa6; 0xb4 ].

Definition kat_tls13_master_secret : list Z :=
  [ 0x32; 0x13; 0xab; 0xe8; 0x44; 0x17; 0x13; 0x51; 0xb6; 0x91; 0x0e; 0xc2; 0x0f; 0x4d; 0xe5; 0xe8;
    0x92; 0xeb; 0x7c; 0xa8; 0x73; 0x71; 0x2e; 0x2c; 0xc4; 0x8e; 0xcc; 0x74; 0x4c; 0x6e; 0x2b; 0x57;
    0xc7; 0x8d; 0xd0; 0xa4; 0xd8; 0x24; 0x5a; 0x06; 0xc1; 0xfd; 0xd3; 0x2c; 0x65; 0x91; 0x10; 0x06 ].

Definition kat_tls13_client_app_traffic_secret_0 : list Z :=
  [ 0x79; 0x80; 0x77; 0xf5; 0x9c; 0xe9; 0x98; 0x5b; 0x88; 0xf1; 0x49; 0x55; 0xb9; 0xe8; 0x49; 0xbe;
    0x84; 0xc5; 0x31; 0x44; 0x3c; 0xaa; 0x0f; 0xbb; 0x8f; 0x9e; 0x43; 0x76; 0x0f; 0xe8; 0x92; 0x39;
    0x66; 0xa4; 0x2c; 0xf4; 0x80; 0x8e; 0x29; 0x2b; 0xde; 0xfc; 0x84; 0xe5; 0xf9; 0x02; 0x1a; 0x92 ].

Definition kat_tls13_server_app_traffic_secret_0 : list Z :=
  [ 0x1b; 0x61; 0x7f; 0xb5; 0x73; 0xf7; 0x7f; 0xf0; 0x04; 0x22; 0xe9; 0x0a; 0x50; 0x1b; 0x65; 0xab;
    0xab; 0x43; 0x27; 0x86; 0x4f; 0x2b; 0xc0; 0x42; 0xc5; 0xcd; 0xb8; 0xbe; 0x89; 0xcf; 0x4d; 0x6a;
    0x5e; 0xaf; 0x96; 0x21; 0xb3; 0x34; 0x3c; 0x57; 0xf9; 0xeb; 0xb1; 0x92; 0x4c; 0xf9; 0x0a; 0xa7 ].

Definition kat_tls13_client_app_key : list Z :=
  [ 0x7d; 0x0e; 0x78; 0xaf; 0x4c; 0x22; 0x7d; 0x3f; 0xb2; 0xf0; 0xe1; 0xf3; 0x68; 0x67; 0x3e; 0x40;
    0xa6; 0x68; 0x93; 0x7c; 0xb5; 0xc3; 0x12; 0x8e; 0x23; 0x76; 0x00; 0x4d; 0x08; 0x2b; 0xd8; 0x5d ].

Definition kat_tls13_client_app_iv : list Z :=
  [ 0x81; 0xcd; 0x8f; 0x52; 0xc9; 0x7e; 0x29; 0xf8; 0x4d; 0x46; 0x90; 0xde ].

Definition kat_tls13_server_app_key : list Z :=
  [ 0xee; 0xed; 0x9c; 0x10; 0x23; 0x12; 0x93; 0xe4; 0x1e; 0xba; 0x09; 0xeb; 0x2f; 0x52; 0xf7; 0x4f;
    0x97; 0x8b; 0xc0; 0xa7; 0xa0; 0x04; 0x3d; 0xfb; 0xf0; 0x22; 0x2c; 0x54; 0xab; 0x02; 0x28; 0x9f ].

Definition kat_tls13_server_app_iv : list Z :=
  [ 0x98; 0x7e; 0xac; 0x94; 0x0e; 0xd5; 0xec; 0xe1; 0xf0; 0xf4; 0xfa; 0x6c ].

Definition kat_tls13_tampered_handshake_secret : list Z :=
  [ 0x2c; 0x89; 0x8a; 0x1e; 0x3e; 0x6d; 0xb9; 0xf4; 0x61; 0x3e; 0x14; 0x63; 0x5b; 0xe1; 0x28; 0x63;
    0xe2; 0xa5; 0x92; 0xd3; 0xb4; 0xb8; 0x5e; 0x38; 0x99; 0xec; 0x7a; 0x0c; 0xc1; 0x6e; 0xcb; 0x25;
    0xa0; 0xf1; 0x53; 0x5f; 0xe5; 0x9f; 0x9a; 0x46; 0x62; 0x0e; 0x05; 0x9d; 0xdf; 0x3b; 0x4c; 0xf4 ].

Definition kat_tls13_expected_hs_keys : tls13_handshake_keys :=
  mkTls13HandshakeKeys
    kat_tls13_early_secret
    kat_tls13_derived_early
    kat_tls13_handshake_secret
    kat_tls13_client_hs_traffic_secret
    kat_tls13_server_hs_traffic_secret
    (mkTls13TrafficKeys kat_tls13_client_hs_key kat_tls13_client_hs_iv)
    (mkTls13TrafficKeys kat_tls13_server_hs_key kat_tls13_server_hs_iv).

Definition kat_tls13_expected_app_keys : tls13_app_keys :=
  mkTls13AppKeys
    kat_tls13_derived_hs
    kat_tls13_master_secret
    kat_tls13_client_app_traffic_secret_0
    kat_tls13_server_app_traffic_secret_0
    (mkTls13TrafficKeys kat_tls13_client_app_key kat_tls13_client_app_iv)
    (mkTls13TrafficKeys kat_tls13_server_app_key kat_tls13_server_app_iv).

Theorem tls13_secp384r1_mlkem1024_schedule_kat :
  tls13_derive_handshake_keys [] kat_hybrid_ss kat_tls13_ch_sh_hash =
    Some kat_tls13_expected_hs_keys /\
  tls13_derive_app_keys kat_tls13_handshake_secret kat_tls13_sf_hash =
    Some kat_tls13_expected_app_keys /\
  HmacHkdfSpec.hkdf_extract kat_tls13_derived_early kat_hybrid_ss_tampered =
    kat_tls13_tampered_handshake_secret /\
  kat_tls13_tampered_handshake_secret <> kat_tls13_handshake_secret.
Proof.
  split; [vm_cast_no_check (eq_refl (Some kat_tls13_expected_hs_keys)) |].
  split; [vm_cast_no_check (eq_refl (Some kat_tls13_expected_app_keys)) |].
  split; [vm_cast_no_check (eq_refl kat_tls13_tampered_handshake_secret) | discriminate].
Qed.

(* Official NIST ACVP TLS-v1.3-KDF-RFC8446 SHA2-384 vectors (tg6/tc126 PSK-DHE & tg7/tc151 DHE) *)

Definition acvp_tls13_sha384_tg6_tc126_psk : list Z :=
  [ 0xb1; 0xb4; 0xa5; 0x9d; 0x44; 0x15; 0x1e; 0x67; 0xba; 0x0b; 0xb9; 0xdb; 0x08; 0x28; 0x1c; 0x5a;
    0x02; 0xad; 0x54; 0xec; 0x80; 0x4c; 0x98; 0xa4; 0x4e; 0x2b; 0x49; 0xb2; 0x98; 0xb0; 0x7f; 0x50 ].

Definition acvp_tls13_sha384_tg6_tc126_dhe : list Z :=
  [ 0xfe; 0xb1; 0xe6; 0x33; 0x93; 0x30; 0xf5; 0x74; 0x96; 0x52; 0x41; 0x04; 0x48; 0xe3; 0xf1; 0x59;
    0x8f; 0x69; 0xb3; 0x9a; 0x46; 0x4e; 0x8f; 0xda; 0x86; 0x80; 0xe3; 0xd5; 0xd0; 0xbd; 0x2d; 0x60 ].

Definition acvp_tls13_sha384_tg6_tc126_ch_sh_hash : list Z :=
  [ 0xaf; 0x45; 0x6b; 0xa7; 0x2f; 0xf6; 0xd2; 0x0c; 0xd0; 0x99; 0x96; 0x71; 0x98; 0xa1; 0x52; 0xed;
    0xc3; 0x03; 0xe4; 0xe7; 0x24; 0xfd; 0xf4; 0x03; 0xbd; 0x7b; 0x9b; 0x2e; 0x5d; 0xe4; 0xa9; 0xab;
    0xb6; 0x2d; 0x41; 0x05; 0x4b; 0x65; 0x0c; 0xe9; 0x80; 0xae; 0x4b; 0xc4; 0xd6; 0x9c; 0xe0; 0xb2 ].

Definition acvp_tls13_sha384_tg6_tc126_sf_hash : list Z :=
  [ 0x03; 0x52; 0x0c; 0x2a; 0x9b; 0xd2; 0x69; 0x95; 0x8e; 0x62; 0xcc; 0xbc; 0x15; 0x5e; 0xd6; 0x3d;
    0xdb; 0x3c; 0x4c; 0xfd; 0x58; 0x8b; 0x12; 0x13; 0x11; 0xba; 0x18; 0x3a; 0x7d; 0x77; 0xfd; 0x47;
    0x79; 0xf8; 0x8b; 0x2f; 0xd5; 0xd0; 0x04; 0x34; 0x4d; 0x9e; 0x49; 0x79; 0xc5; 0x54; 0x18; 0x8e ].

Definition acvp_tls13_sha384_tg6_tc126_c_hs : list Z :=
  [ 0x22; 0x55; 0x1b; 0x24; 0xd7; 0x3a; 0x9d; 0xa6; 0x3e; 0x55; 0x4b; 0x4a; 0x2d; 0x29; 0x4f; 0x43;
    0x5f; 0x79; 0xa0; 0xc3; 0x4a; 0x07; 0xb9; 0x23; 0x38; 0x8b; 0x0b; 0x83; 0xcf; 0x09; 0x31; 0x8d;
    0x6e; 0xe7; 0xe5; 0x8a; 0x20; 0xa2; 0xb4; 0x99; 0x62; 0xf7; 0x7a; 0xd5; 0x87; 0x1a; 0x5b; 0xc0 ].

Definition acvp_tls13_sha384_tg6_tc126_s_hs : list Z :=
  [ 0x27; 0x41; 0x84; 0x52; 0xc8; 0xab; 0x5a; 0xb5; 0x2f; 0x13; 0x2e; 0x0a; 0x9f; 0xc6; 0x3b; 0xda;
    0xba; 0x50; 0xeb; 0x8f; 0x48; 0x18; 0x27; 0x10; 0x2e; 0x45; 0xec; 0xb0; 0xa5; 0x17; 0xfc; 0x83;
    0xc7; 0x58; 0xa1; 0xe5; 0x89; 0x04; 0xe3; 0x56; 0xbc; 0xdc; 0xb0; 0xc1; 0xfc; 0xc4; 0x6c; 0xd0 ].

Definition acvp_tls13_sha384_tg6_tc126_c_ap : list Z :=
  [ 0x2f; 0x48; 0x6b; 0x56; 0x4a; 0xab; 0x67; 0xc6; 0x7b; 0xb7; 0x04; 0xc6; 0xce; 0x09; 0x42; 0x84;
    0x46; 0x5f; 0xde; 0x38; 0xed; 0xe6; 0x45; 0xca; 0xf9; 0x82; 0xe3; 0x7d; 0xef; 0x3e; 0x5d; 0x14;
    0xbc; 0x9c; 0xa9; 0x5a; 0x0f; 0x18; 0xde; 0x93; 0x71; 0xc7; 0xe5; 0x3f; 0x35; 0x8f; 0xc7; 0x48 ].

Definition acvp_tls13_sha384_tg6_tc126_s_ap : list Z :=
  [ 0x40; 0x54; 0x73; 0x8e; 0x27; 0x02; 0x39; 0x39; 0x4e; 0x92; 0x55; 0x16; 0xa3; 0x0d; 0x46; 0x48;
    0xbe; 0xb6; 0x0b; 0x42; 0xbd; 0x1b; 0xe9; 0xe3; 0x52; 0x69; 0x19; 0x24; 0x25; 0xca; 0x6a; 0x62;
    0x4b; 0xfd; 0x4d; 0x50; 0x98; 0xc6; 0x84; 0x48; 0x6c; 0x96; 0xa2; 0x2e; 0xea; 0x68; 0x35; 0x76 ].

Definition acvp_tls13_sha384_tg7_tc151_dhe : list Z :=
  [ 0x90; 0x72; 0x6f; 0x73; 0xf0; 0x9f; 0x6e; 0x81; 0x9a; 0x38; 0x5f; 0xf1; 0x37; 0x20; 0x56; 0xeb;
    0x25; 0xf1; 0x18; 0x23; 0x99; 0x81; 0x4d; 0xb3; 0x02; 0xc0; 0x31; 0x8b; 0x5a; 0x03; 0xfe; 0xd8 ].

Definition acvp_tls13_sha384_tg7_tc151_ch_sh_hash : list Z :=
  [ 0xff; 0x4e; 0x8b; 0x24; 0x67; 0x58; 0xd0; 0x67; 0x87; 0x35; 0xeb; 0xbd; 0xef; 0x41; 0x9e; 0x4b;
    0xd5; 0x40; 0x7a; 0xc4; 0x7d; 0x7b; 0x6f; 0x72; 0x08; 0x4b; 0xab; 0x58; 0x2d; 0x34; 0xb9; 0x33;
    0x63; 0xd5; 0x82; 0xd1; 0xe5; 0x2b; 0xa9; 0x0f; 0xce; 0xd1; 0x18; 0xa9; 0x96; 0x09; 0x95; 0x7f ].

Definition acvp_tls13_sha384_tg7_tc151_sf_hash : list Z :=
  [ 0x53; 0xfe; 0x3e; 0xa3; 0x9b; 0xa0; 0x21; 0xfd; 0xb5; 0xce; 0xb4; 0xf7; 0x9f; 0x90; 0xd2; 0x12;
    0x59; 0x35; 0x12; 0xd2; 0x2a; 0x5b; 0x40; 0x76; 0xd0; 0xa2; 0x2f; 0xb2; 0x53; 0xec; 0x32; 0xdc;
    0xf9; 0x76; 0x7f; 0x27; 0x68; 0xb8; 0xfe; 0x99; 0x14; 0xd7; 0x8d; 0x25; 0xe7; 0x34; 0xe9; 0x29 ].

Definition acvp_tls13_sha384_tg7_tc151_c_hs : list Z :=
  [ 0x99; 0x4d; 0x4b; 0x6c; 0x4c; 0xbf; 0xe6; 0x5b; 0xbe; 0xd7; 0x65; 0xdd; 0xd3; 0x78; 0x29; 0xae;
    0xa7; 0x35; 0x9c; 0xc9; 0xa4; 0x4a; 0xef; 0x4b; 0xd9; 0x84; 0xb9; 0xc0; 0xf7; 0xc5; 0x16; 0xb1;
    0xb9; 0xa1; 0x7b; 0x78; 0x57; 0x0a; 0x44; 0xaf; 0xb2; 0xc1; 0xe7; 0x04; 0x47; 0x96; 0x19; 0x51 ].

Definition acvp_tls13_sha384_tg7_tc151_s_hs : list Z :=
  [ 0xac; 0x56; 0x66; 0x92; 0x32; 0x78; 0x04; 0xc5; 0xfb; 0xaa; 0xf4; 0xac; 0x88; 0x0f; 0x90; 0x0b;
    0xd6; 0xb2; 0x3c; 0x9f; 0xa1; 0xf6; 0x1b; 0x07; 0x3a; 0x50; 0x40; 0x1a; 0x55; 0x74; 0xf8; 0x00;
    0x35; 0xb7; 0x21; 0xa8; 0x9c; 0x0c; 0xec; 0xaf; 0x4a; 0x11; 0x78; 0x95; 0xa8; 0xbe; 0x94; 0xf6 ].

Definition acvp_tls13_sha384_tg7_tc151_c_ap : list Z :=
  [ 0x2f; 0x74; 0x72; 0x44; 0xc0; 0x9d; 0x8b; 0x30; 0x56; 0xdf; 0x95; 0x55; 0x95; 0xe4; 0xda; 0x25;
    0x1e; 0xc9; 0x22; 0x07; 0xa1; 0x09; 0xee; 0xef; 0xd0; 0xcc; 0xf1; 0x11; 0xd0; 0xf1; 0xac; 0x54;
    0x0e; 0x2b; 0xd0; 0x3a; 0xb3; 0xfb; 0x28; 0xd8; 0xee; 0x24; 0xbd; 0x33; 0xfc; 0x6c; 0x60; 0xc2 ].

Definition acvp_tls13_sha384_tg7_tc151_s_ap : list Z :=
  [ 0x15; 0x62; 0xae; 0xd5; 0x39; 0x88; 0x06; 0x7c; 0x22; 0x6c; 0x65; 0xeb; 0x86; 0xf0; 0xd9; 0xc5;
    0xfa; 0x7b; 0xa7; 0x4c; 0x17; 0x61; 0x4e; 0xfa; 0xbc; 0x3b; 0xcc; 0xca; 0x29; 0x11; 0xa6; 0xa6;
    0x37; 0x8c; 0x37; 0x8c; 0x4b; 0x5a; 0x40; 0x58; 0xb3; 0xc4; 0x40; 0xdc; 0xde; 0xca; 0x1a; 0xa2 ].

Theorem tls13_acvp_rfc8446_sha384_kat :
  (match tls13_derive_handshake_keys
           acvp_tls13_sha384_tg6_tc126_psk
           acvp_tls13_sha384_tg6_tc126_dhe
           acvp_tls13_sha384_tg6_tc126_ch_sh_hash with
   | Some hk =>
       hk_client_hs_traffic_secret hk = acvp_tls13_sha384_tg6_tc126_c_hs /\
       hk_server_hs_traffic_secret hk = acvp_tls13_sha384_tg6_tc126_s_hs /\
       match tls13_derive_app_keys (hk_handshake_secret hk) acvp_tls13_sha384_tg6_tc126_sf_hash with
       | Some ak =>
           ak_client_app_traffic_secret_0 ak = acvp_tls13_sha384_tg6_tc126_c_ap /\
           ak_server_app_traffic_secret_0 ak = acvp_tls13_sha384_tg6_tc126_s_ap
       | None => False
       end
   | None => False
   end) /\
  (match tls13_derive_handshake_keys
           []
           acvp_tls13_sha384_tg7_tc151_dhe
           acvp_tls13_sha384_tg7_tc151_ch_sh_hash with
   | Some hk =>
       hk_client_hs_traffic_secret hk = acvp_tls13_sha384_tg7_tc151_c_hs /\
       hk_server_hs_traffic_secret hk = acvp_tls13_sha384_tg7_tc151_s_hs /\
       match tls13_derive_app_keys (hk_handshake_secret hk) acvp_tls13_sha384_tg7_tc151_sf_hash with
       | Some ak =>
           ak_client_app_traffic_secret_0 ak = acvp_tls13_sha384_tg7_tc151_c_ap /\
           ak_server_app_traffic_secret_0 ak = acvp_tls13_sha384_tg7_tc151_s_ap
       | None => False
       end
   | None => False
   end).
Proof.
  split; vm_compute; repeat split; reflexivity.
Qed.
