(** * RFC 10024 SecP384r1MLKEM1024 Hybrid Key Exchange Specification and Proofs
 *
 * Track B: Rocq 9.2 (Stdlib + P384Verified + Mlkem1024Verified).
 * Zero admitted proofs, zero custom axioms, closed under the global context.
 *
 * Composes P384EcdhSpec and Mlkem1024Verified.MlkemSpec (qualified import)
 * according to RFC 10024 (IANA NamedGroup 0x11ED) and NIST SP 800-56Cr2:
 *   - client_share = p384_pk[97] || mlkem1024_ek[1568] (1665 bytes)
 *   - server_share = p384_pk[97] || mlkem1024_ct[1568] (1665 bytes)
 *   - shared_secret = ss_ecdh[48] || ss_mlkem[32] (80 bytes)
 *
 * Proves:
 *   1. Exact wire-format share lengths (hybrid_client_share_len_1665,
 *      hybrid_server_share_len_1665) and 80-byte secret length (hybrid_ss_len_80).
 *   2. SP 800-56Cr2 / RFC 10024 combiner byte ordering (hybrid_ss_sp800_56cr2_order).
 *   3. Universal end-to-end client-server agreement (hybrid_client_server_agree).
 *   4. FIPS 203 Fujisaki-Okamoto implicit rejection preservation under ML-KEM
 *      ciphertext tampering (hybrid_mlkem_tamper_implicit_reject).
 *   5. Fail-closed rejection of invalid P-384 peer points
 *      (hybrid_rejects_invalid_peer_point) and invalid ML-KEM encapsulation keys
 *      (hybrid_rejects_invalid_ek).
 *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From P384Verified Require EcJacobian.
From Mlkem1024Verified Require MlkemCodec MlkemNtt MlkemSpec.
From SecP384r1Mlkem1024Verified Require Import P384EcdhSpec.
Import ListNotations.

Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Locked RFC 10024 SecP384r1MLKEM1024 Constants (4-way synced)           *)
(* ========================================================================= *)

Definition secp384r1_mlkem1024_group_id : Z := 0x11ed.

Definition mlkem1024_ek_bytes : nat := 1568%nat.
Definition mlkem1024_dk_bytes : nat := 3168%nat.
Definition mlkem1024_ct_bytes : nat := 1568%nat.
Definition mlkem1024_ss_bytes : nat := 32%nat.

Definition hybrid_client_share_bytes : nat :=
  (p384_uncompressed_bytes + mlkem1024_ek_bytes)%nat.

Definition hybrid_server_share_bytes : nat :=
  (p384_uncompressed_bytes + mlkem1024_ct_bytes)%nat.

Definition hybrid_ss_bytes : nat :=
  (p384_ecdh_ss_bytes + mlkem1024_ss_bytes)%nat.

(* ========================================================================= *)
(* 2. RFC 10024 Hybrid KEM Operations                                        *)
(* ========================================================================= *)

Definition hybrid_client_keygen
  (ec_sk mlkem_d mlkem_z : list Z) : option (list Z * list Z) :=
  if negb (andb (Nat.eqb (length mlkem_d) 32%nat) (Nat.eqb (length mlkem_z) 32%nat)) then None
  else
    match p384_ecdh_pubkey ec_sk with
    | None => None
    | Some ec_pk =>
        let '(ek, dk) := MlkemSpec.mlkem1024_keygen_internal mlkem_d mlkem_z in
        Some (ec_pk ++ ek, dk)
    end.

Definition hybrid_server_encaps
  (ec_sk mlkem_m client_share : list Z) : option (list Z * list Z) :=
  if negb (andb (Nat.eqb (length mlkem_m) 32%nat)
                (Nat.eqb (length client_share) hybrid_client_share_bytes)) then None
  else
    let client_ec_pk := firstn p384_uncompressed_bytes client_share in
    let client_ek := skipn p384_uncompressed_bytes client_share in
    if negb (MlkemSpec.check_ek client_ek) then None
    else
      match p384_ecdh_pubkey ec_sk, p384_ecdh_shared_secret ec_sk client_ec_pk with
      | Some server_ec_pk, Some ss_ecdh =>
          let '(ss_mlkem, ct) := MlkemSpec.mlkem1024_encaps_internal client_ek mlkem_m in
          Some (server_ec_pk ++ ct, ss_ecdh ++ ss_mlkem)
      | _, _ => None
      end.

Definition hybrid_client_decaps
  (ec_sk mlkem_dk server_share : list Z) : option (list Z) :=
  if negb (Nat.eqb (length server_share) hybrid_server_share_bytes) then None
  else
    let server_ec_pk := firstn p384_uncompressed_bytes server_share in
    let ct := skipn p384_uncompressed_bytes server_share in
    if negb (MlkemSpec.check_dk mlkem_dk) then None
    else
      match p384_ecdh_shared_secret ec_sk server_ec_pk with
      | None => None
      | Some ss_ecdh =>
          let ss_mlkem := MlkemSpec.mlkem1024_decaps_internal mlkem_dk ct in
          Some (ss_ecdh ++ ss_mlkem)
      end.

(* ========================================================================= *)
(* 3. Structural Helpers on ML-KEM-1024 Keygen / Encaps / Decaps             *)
(* ========================================================================= *)

Lemma blocks_decode_encode_12_lt_3329 : forall nblocks cs,
  Forall (fun c => 0 <= c < 3329) cs ->
  Forall (fun c => 0 <= c < 3329)
    (MlkemCodec.blocks_decode 2%nat 3%nat 4096 nblocks
       (MlkemCodec.blocks_encode 2%nat 3%nat 4096 nblocks cs)).
Proof.
  induction nblocks as [| n' IH]; intros cs Hcs;
    cbn [MlkemCodec.blocks_decode MlkemCodec.blocks_encode]; [constructor |].
  set (hd := firstn 2 cs).
  set (tl := skipn 2 cs).
  assert (Hu_len : length (MlkemCodec.unpack_radices 256 3%nat (MlkemCodec.pack_radices 4096 hd)) = 3%nat)
    by apply MlkemCodec.length_unpack_radices.
  rewrite firstn_app_exact by exact Hu_len.
  rewrite skipn_app_exact by exact Hu_len.
  apply Forall_app; split.
  - assert (Hhd_fa : Forall (fun c => 0 <= c < 3329) hd)
      by (apply MlkemCodec.Forall_firstn_c; exact Hcs).
    assert (Hhd_len : (length hd <= 2)%nat)
      by (unfold hd; rewrite length_firstn; lia).
    destruct hd as [| c0 [| c1 [| c2 rest]]]; simpl in Hhd_len; try lia.
    + replace (MlkemCodec.unpack_radices 4096 2%nat
                 (MlkemCodec.pack_radices 256
                    (MlkemCodec.unpack_radices 256 3%nat (MlkemCodec.pack_radices 4096 []))))
        with [0; 0] by (vm_compute; reflexivity).
      constructor; [lia | constructor; [lia | constructor]].
    + inversion Hhd_fa as [| ? ? Hc0 _]; subst.
      assert (Hp : MlkemCodec.pack_radices 4096 [c0] = c0) by (simpl; lia).
      rewrite Hp.
      assert (H256_3 : 256 ^ Z.of_nat 3 = 16777216) by (vm_compute; reflexivity).
      rewrite MlkemCodec.pack_unpack_id by (try lia; rewrite H256_3; lia).
      cbn [MlkemCodec.unpack_radices].
      rewrite Z.mod_small by lia.
      rewrite Z.div_small by lia.
      change (0 mod 4096) with 0.
      constructor; [lia | constructor; [lia | constructor]].
    + inversion Hhd_fa as [| ? ? Hc0 Htl0]; subst.
      inversion Htl0 as [| ? ? Hc1 _]; subst.
      assert (Hp : MlkemCodec.pack_radices 4096 [c0; c1] = c0 + 4096 * c1)
        by (cbn [MlkemCodec.pack_radices]; lia).
      rewrite Hp.
      assert (H256_3 : 256 ^ Z.of_nat 3 = 16777216) by (vm_compute; reflexivity).
      rewrite MlkemCodec.pack_unpack_id by (try lia; rewrite H256_3; lia).
      cbn [MlkemCodec.unpack_radices].
      assert (Hm0 : (c0 + 4096 * c1) mod 4096 = c0).
      { rewrite Z.mul_comm, Z_mod_plus_full. apply Z.mod_small; lia. }
      assert (Hd0 : (c0 + 4096 * c1) / 4096 = c1).
      { rewrite Z.mul_comm, Z_div_plus_full by lia. rewrite Z.div_small by lia. lia. }
      rewrite Hm0, Hd0, Z.mod_small by lia.
      constructor; [lia | constructor; [lia | constructor]].
  - apply IH. apply MlkemCodec.Forall_skipn_c; exact Hcs.
Qed.

Lemma byte_decode_12_strict_of_encode : forall cs,
  Forall (fun c => 0 <= c < 3329) cs ->
  MlkemSpec.option_is_some (MlkemCodec.byte_decode_12_strict (MlkemCodec.byte_encode_12 cs)) = true.
Proof.
  intros cs Hcs.
  unfold MlkemCodec.byte_decode_12_strict, MlkemCodec.byte_decode_12_raw, MlkemCodec.byte_encode_12.
  rewrite MlkemCodec.length_blocks_encode.
  change (Nat.eqb (128 * 3)%nat 384%nat) with true.
  cbn [andb].
  assert (Hfb : forallb (fun c => Z.ltb c 3329)
                  (MlkemCodec.blocks_decode 2%nat 3%nat 4096 128%nat
                     (MlkemCodec.blocks_encode 2%nat 3%nat 4096 128%nat cs)) = true).
  { rewrite forallb_forall. intros c Hin.
    pose proof (blocks_decode_encode_12_lt_3329 128%nat cs Hcs) as Hfa.
    rewrite Forall_forall in Hfa. specialize (Hfa c Hin).
    apply Z.ltb_lt. lia. }
  rewrite Hfb. reflexivity.
Qed.

Lemma poly_add_mod_3329 : forall a b,
  Forall (fun c => 0 <= c < 3329) (MlkemNtt.poly_add a b).
Proof.
  intros a b. unfold MlkemNtt.poly_add.
  rewrite Forall_forall. intros c Hin.
  apply in_map_iff in Hin. destruct Hin as [xy [<- _]].
  apply Z.mod_pos_bound; lia.
Qed.

Lemma check_ek_of_polys : forall t0 t1 t2 t3 rho,
  length rho = 32%nat ->
  Forall (fun c => 0 <= c < 3329) t0 ->
  Forall (fun c => 0 <= c < 3329) t1 ->
  Forall (fun c => 0 <= c < 3329) t2 ->
  Forall (fun c => 0 <= c < 3329) t3 ->
  let ek := MlkemCodec.byte_encode_12 t0 ++
            MlkemCodec.byte_encode_12 t1 ++
            MlkemCodec.byte_encode_12 t2 ++
            MlkemCodec.byte_encode_12 t3 ++ rho in
  length ek = 1568%nat /\ MlkemSpec.check_ek ek = true.
Proof.
  intros t0 t1 t2 t3 rho Hrho Ht0 Ht1 Ht2 Ht3 ek.
  assert (He0 : length (MlkemCodec.byte_encode_12 t0) = 384%nat)
    by (unfold MlkemCodec.byte_encode_12; apply MlkemCodec.length_blocks_encode).
  assert (He1 : length (MlkemCodec.byte_encode_12 t1) = 384%nat)
    by (unfold MlkemCodec.byte_encode_12; apply MlkemCodec.length_blocks_encode).
  assert (He2 : length (MlkemCodec.byte_encode_12 t2) = 384%nat)
    by (unfold MlkemCodec.byte_encode_12; apply MlkemCodec.length_blocks_encode).
  assert (He3 : length (MlkemCodec.byte_encode_12 t3) = 384%nat)
    by (unfold MlkemCodec.byte_encode_12; apply MlkemCodec.length_blocks_encode).
  assert (Hlen_ek : length ek = 1568%nat)
    by (unfold ek; rewrite !length_app, He0, He1, He2, He3, Hrho; reflexivity).
  split; [exact Hlen_ek |].
  unfold MlkemSpec.check_ek.
  rewrite Hlen_ek. cbn [Nat.eqb andb].
  unfold ek.
  rewrite firstn_app_exact by exact He0.
  rewrite skipn_app_exact by exact He0.
  rewrite firstn_app_exact by exact He1.
  rewrite (skipn_app 768 (MlkemCodec.byte_encode_12 t0)), He0, skipn_all2 by lia.
  change (768 - 384)%nat with 384%nat.
  rewrite app_nil_l, skipn_app_exact by exact He1.
  rewrite firstn_app_exact by exact He2.
  rewrite (skipn_app 1152 (MlkemCodec.byte_encode_12 t0)), He0, skipn_all2 by lia.
  change (1152 - 384)%nat with 768%nat.
  rewrite app_nil_l, (skipn_app 768 (MlkemCodec.byte_encode_12 t1)), He1, skipn_all2 by lia.
  change (768 - 384)%nat with 384%nat.
  rewrite app_nil_l, skipn_app_exact by exact He2.
  rewrite firstn_app_exact by exact He3.
  rewrite !byte_decode_12_strict_of_encode by assumption.
  reflexivity.
Qed.

Lemma kpke_keygen_props : forall d,
  let '(ek_pke, dk_pke) := MlkemSpec.kpke_keygen d in
  length ek_pke = 1568%nat /\
  length dk_pke = 1536%nat /\
  MlkemSpec.check_ek ek_pke = true.
Proof.
  intro d.
  unfold MlkemSpec.kpke_keygen, MlkemSpec.kpke_keygen_with_domain.
  destruct (MlkemSpec.hash_g (d ++ [4])) as [rho sigma] eqn:Hg.
  pose proof (MlkemSpec.hash_g_props (d ++ [4])) as Hgp.
  rewrite Hg in Hgp. cbn [fst snd] in Hgp.
  destruct Hgp as [Hrho_len _].
  intros.
  set (a_row := fun i : Z =>
    [ MlkemSpec.xof_sample_ntt rho 0 i; MlkemSpec.xof_sample_ntt rho 1 i;
      MlkemSpec.xof_sample_ntt rho 2 i; MlkemSpec.xof_sample_ntt rho 3 i ]).
  set (s_hat :=
    [ MlkemNtt.ntt (MlkemCodec.sample_poly_cbd2 (MlkemSpec.prf_eta2 sigma 0));
      MlkemNtt.ntt (MlkemCodec.sample_poly_cbd2 (MlkemSpec.prf_eta2 sigma 1));
      MlkemNtt.ntt (MlkemCodec.sample_poly_cbd2 (MlkemSpec.prf_eta2 sigma 2));
      MlkemNtt.ntt (MlkemCodec.sample_poly_cbd2 (MlkemSpec.prf_eta2 sigma 3)) ]).
  set (e_hat :=
    [ MlkemNtt.ntt (MlkemCodec.sample_poly_cbd2 (MlkemSpec.prf_eta2 sigma 4));
      MlkemNtt.ntt (MlkemCodec.sample_poly_cbd2 (MlkemSpec.prf_eta2 sigma 5));
      MlkemNtt.ntt (MlkemCodec.sample_poly_cbd2 (MlkemSpec.prf_eta2 sigma 6));
      MlkemNtt.ntt (MlkemCodec.sample_poly_cbd2 (MlkemSpec.prf_eta2 sigma 7)) ]).
  set (t0 := MlkemNtt.poly_add (MlkemSpec.vec_ntt_dot (a_row 0) s_hat) (nth 0 e_hat MlkemSpec.poly_zero)).
  set (t1 := MlkemNtt.poly_add (MlkemSpec.vec_ntt_dot (a_row 1) s_hat) (nth 1 e_hat MlkemSpec.poly_zero)).
  set (t2 := MlkemNtt.poly_add (MlkemSpec.vec_ntt_dot (a_row 2) s_hat) (nth 2 e_hat MlkemSpec.poly_zero)).
  set (t3 := MlkemNtt.poly_add (MlkemSpec.vec_ntt_dot (a_row 3) s_hat) (nth 3 e_hat MlkemSpec.poly_zero)).
  set (t_hat := [t0; t1; t2; t3]).
  assert (Hek : length (MlkemCodec.byte_encode_12 t0 ++
                        MlkemCodec.byte_encode_12 t1 ++
                        MlkemCodec.byte_encode_12 t2 ++
                        MlkemCodec.byte_encode_12 t3 ++ rho) = 1568%nat /\
                MlkemSpec.check_ek (MlkemCodec.byte_encode_12 t0 ++
                                    MlkemCodec.byte_encode_12 t1 ++
                                    MlkemCodec.byte_encode_12 t2 ++
                                    MlkemCodec.byte_encode_12 t3 ++ rho) = true).
  { apply check_ek_of_polys; [exact Hrho_len | apply poly_add_mod_3329 | apply poly_add_mod_3329 | apply poly_add_mod_3329 | apply poly_add_mod_3329]. }
  destruct Hek as [Hek_len Hchk_ek].
  split; [exact Hek_len |].
  split; [| exact Hchk_ek].
  rewrite !length_app.
  unfold MlkemCodec.byte_encode_12.
  rewrite !MlkemCodec.length_blocks_encode. reflexivity.
Qed.

Lemma mlkem1024_keygen_internal_props : forall d z,
  length z = 32%nat ->
  let '(ek, dk) := MlkemSpec.mlkem1024_keygen_internal d z in
  let '(ek_pke, dk_pke) := MlkemSpec.kpke_keygen d in
  ek = ek_pke /\
  length ek = 1568%nat /\
  length dk = 3168%nat /\
  firstn 1536 dk = dk_pke /\
  firstn 1568 (skipn 1536 dk) = ek /\
  firstn 32 (skipn 3104 dk) = MlkemSpec.hash_h ek /\
  firstn 32 (skipn 3136 dk) = z /\
  MlkemSpec.check_ek ek = true /\
  MlkemSpec.check_dk dk = true.
Proof.
  intros d z Hz.
  unfold MlkemSpec.mlkem1024_keygen_internal.
  pose proof (kpke_keygen_props d) as Hkp.
  destruct (MlkemSpec.kpke_keygen d) as [ek_pke dk_pke].
  destruct Hkp as [Hek_len [Hdk_len Hchk_ek]].
  destruct (MlkemSpec.hash_h_props ek_pke) as [Hh_len _].
  set (dk := dk_pke ++ ek_pke ++ MlkemSpec.hash_h ek_pke ++ z).
  assert (Hlen_dk : length dk = 3168%nat)
    by (unfold dk; rewrite !length_app, Hdk_len, Hek_len, Hh_len, Hz; reflexivity).
  assert (H1 : firstn 1536 dk = dk_pke)
    by (unfold dk; apply firstn_app_exact; exact Hdk_len).
  assert (H2 : firstn 1568 (skipn 1536 dk) = ek_pke).
  { unfold dk. rewrite skipn_app_exact by exact Hdk_len.
    apply firstn_app_exact; exact Hek_len. }
  assert (H3 : firstn 32 (skipn 3104 dk) = MlkemSpec.hash_h ek_pke).
  { unfold dk.
    rewrite (skipn_app 3104 dk_pke), Hdk_len, skipn_all2 by lia.
    change (3104 - 1536)%nat with 1568%nat.
    rewrite app_nil_l, skipn_app_exact by exact Hek_len.
    apply firstn_app_exact; exact Hh_len. }
  assert (H4 : firstn 32 (skipn 3136 dk) = z).
  { unfold dk.
    rewrite (skipn_app 3136 dk_pke), Hdk_len, skipn_all2 by lia.
    change (3136 - 1536)%nat with 1600%nat.
    rewrite app_nil_l, (skipn_app 1600 ek_pke), Hek_len, skipn_all2 by lia.
    change (1600 - 1568)%nat with 32%nat.
    rewrite app_nil_l, skipn_app_exact by exact Hh_len.
    rewrite <- Hz, firstn_all. reflexivity. }
  repeat split; try assumption; try reflexivity.
  unfold MlkemSpec.check_dk.
  rewrite Hlen_dk, H2, H3. cbn [Nat.eqb andb].
  apply MlkemSpec.list_Z_eqb_eq. reflexivity.
Qed.

Lemma mlkem1024_encaps_internal_props : forall ek m,
  let '(ss, ct) := MlkemSpec.mlkem1024_encaps_internal ek m in
  length ss = 32%nat /\
  length ct = 1568%nat /\
  Forall (fun b => 0 <= b < 256) ct.
Proof.
  intros ek m. unfold MlkemSpec.mlkem1024_encaps_internal.
  pose proof (MlkemSpec.hash_g_props (m ++ MlkemSpec.hash_h ek)) as Hgp.
  destruct (MlkemSpec.hash_g (m ++ MlkemSpec.hash_h ek)) as [k_s r].
  cbn [fst snd] in Hgp. destruct Hgp as [Hk_len _].
  destruct (MlkemSpec.kpke_encrypt_props ek m r) as [Hct_len Hct_fa].
  repeat split; assumption.
Qed.

Lemma mlkem1024_decaps_internal_len : forall dk c,
  length (MlkemSpec.mlkem1024_decaps_internal dk c) = 32%nat.
Proof.
  intros dk c. unfold MlkemSpec.mlkem1024_decaps_internal.
  destruct (MlkemSpec.hash_g (MlkemSpec.kpke_decrypt (firstn 1536 dk) c ++ firstn 32 (skipn 3104 dk)))
    as [k_prime r_prime] eqn:Hg.
  pose proof (MlkemSpec.hash_g_props (MlkemSpec.kpke_decrypt (firstn 1536 dk) c ++ firstn 32 (skipn 3104 dk))) as Hgp.
  rewrite Hg in Hgp. cbn [fst snd] in Hgp. destruct Hgp as [Hk_len _].
  destruct (MlkemSpec.hash_j_props (firstn 32 (skipn 3136 dk) ++ c)) as [Hj_len _].
  unfold MlkemSpec.ct_cmov.
  rewrite length_map, length_combine, Hk_len, Hj_len. reflexivity.
Qed.

Lemma p384_ecdh_shared_secret_len : forall sk peer_pk ss,
  p384_ecdh_shared_secret sk peer_pk = Some ss ->
  length ss = 48%nat.
Proof.
  intros sk peer_pk ss H.
  unfold p384_ecdh_shared_secret, p384_ecdh_shared_secret_ct in H.
  destruct (is_valid_scalar_bytes sk); [| discriminate].
  destruct (p384_uncompressed_decode peer_pk); [| discriminate].
  destruct (EcJacobian.proj_to_aff _ _); [discriminate |].
  apply Some_inj in H; subst ss. apply bytes48_be_encode_len.
Qed.

Lemma p384_ecdh_pubkey_len : forall sk pk,
  p384_ecdh_pubkey sk = Some pk ->
  length pk = 97%nat.
Proof.
  intros sk pk H.
  unfold p384_ecdh_pubkey, p384_ecdh_pubkey_ct in H.
  destruct (is_valid_scalar_bytes sk); [| discriminate].
  destruct (p384_uncompressed_encode_props _ pk H) as [Hlen _].
  exact Hlen.
Qed.

(* ========================================================================= *)
(* 4. Headline Structural, Security, and Agreement Theorems                  *)
(* ========================================================================= *)

Theorem hybrid_client_share_len_1665 : forall ec_sk d z client_share dk,
  hybrid_client_keygen ec_sk d z = Some (client_share, dk) ->
  length client_share = 1665%nat /\ length dk = 3168%nat.
Proof.
  intros ec_sk d z client_share dk H.
  unfold hybrid_client_keygen in H.
  destruct (andb (Nat.eqb (length d) 32%nat) (Nat.eqb (length z) 32%nat)) eqn:Hdz; [| discriminate].
  rewrite andb_true_iff, !Nat.eqb_eq in Hdz. destruct Hdz as [_ Hz].
  cbn [negb] in H.
  destruct (p384_ecdh_pubkey ec_sk) as [ec_pk |] eqn:Hpk; [| discriminate].
  pose proof (p384_ecdh_pubkey_len ec_sk ec_pk Hpk) as Hpk_len.
  pose proof (mlkem1024_keygen_internal_props d z Hz) as Hmk.
  destruct (MlkemSpec.mlkem1024_keygen_internal d z) as [ek dk0].
  destruct (MlkemSpec.kpke_keygen d) as [ek_pke dk_pke].
  destruct Hmk as [_ [Hek_len [Hdk_len _]]].
  injection H as <- <-.
  rewrite length_app, Hpk_len, Hek_len. split; [reflexivity | exact Hdk_len].
Qed.

Theorem hybrid_server_share_len_1665 : forall ec_sk m client_share server_share ss,
  hybrid_server_encaps ec_sk m client_share = Some (server_share, ss) ->
  length server_share = 1665%nat.
Proof.
  intros ec_sk m client_share server_share ss H.
  unfold hybrid_server_encaps in H.
  destruct (andb (Nat.eqb (length m) 32%nat)
                 (Nat.eqb (length client_share) hybrid_client_share_bytes)); [| discriminate].
  cbn [negb] in H.
  destruct (MlkemSpec.check_ek (skipn p384_uncompressed_bytes client_share)); [| discriminate].
  cbn [negb] in H.
  destruct (p384_ecdh_pubkey ec_sk) as [spk |] eqn:Hpk; [| discriminate].
  destruct (p384_ecdh_shared_secret ec_sk _) as [ss_e |]; [| discriminate].
  pose proof (p384_ecdh_pubkey_len ec_sk spk Hpk) as Hpk_len.
  pose proof (mlkem1024_encaps_internal_props (skipn p384_uncompressed_bytes client_share) m) as Henc.
  destruct (MlkemSpec.mlkem1024_encaps_internal (skipn p384_uncompressed_bytes client_share) m) as [ss_m ct].
  destruct Henc as [_ [Hct_len _]].
  injection H as <- _.
  rewrite length_app, Hpk_len, Hct_len. reflexivity.
Qed.

Theorem hybrid_ss_len_80 :
  (forall ec_sk m client_share server_share ss,
     hybrid_server_encaps ec_sk m client_share = Some (server_share, ss) ->
     length ss = 80%nat) /\
  (forall ec_sk dk server_share ss,
     hybrid_client_decaps ec_sk dk server_share = Some ss ->
     length ss = 80%nat).
Proof.
  split.
  - intros ec_sk m client_share server_share ss H.
    unfold hybrid_server_encaps in H.
    destruct (andb (Nat.eqb (length m) 32%nat)
                   (Nat.eqb (length client_share) hybrid_client_share_bytes)); [| discriminate].
    cbn [negb] in H.
    destruct (MlkemSpec.check_ek (skipn p384_uncompressed_bytes client_share)); [| discriminate].
    cbn [negb] in H.
    destruct (p384_ecdh_pubkey ec_sk); [| discriminate].
    destruct (p384_ecdh_shared_secret ec_sk _) as [ss_e |] eqn:Hss; [| discriminate].
    pose proof (p384_ecdh_shared_secret_len _ _ _ Hss) as He_len.
    pose proof (mlkem1024_encaps_internal_props (skipn p384_uncompressed_bytes client_share) m) as Henc.
    destruct (MlkemSpec.mlkem1024_encaps_internal (skipn p384_uncompressed_bytes client_share) m) as [ss_m ct].
    destruct Henc as [Hm_len _].
    injection H as _ <-.
    rewrite length_app, He_len, Hm_len. reflexivity.
  - intros ec_sk dk server_share ss H.
    unfold hybrid_client_decaps in H.
    destruct (Nat.eqb (length server_share) hybrid_server_share_bytes); [| discriminate].
    cbn [negb] in H.
    destruct (MlkemSpec.check_dk dk); [| discriminate].
    cbn [negb] in H.
    destruct (p384_ecdh_shared_secret ec_sk _) as [ss_e |] eqn:Hss; [| discriminate].
    pose proof (p384_ecdh_shared_secret_len _ _ _ Hss) as He_len.
    injection H as <-.
    rewrite length_app, He_len, mlkem1024_decaps_internal_len. reflexivity.
Qed.

Theorem hybrid_ss_sp800_56cr2_order : forall ec_sk m client_share server_share ss,
  hybrid_server_encaps ec_sk m client_share = Some (server_share, ss) ->
  let client_ec_pk := firstn p384_uncompressed_bytes client_share in
  let client_ek := skipn p384_uncompressed_bytes client_share in
  p384_ecdh_shared_secret ec_sk client_ec_pk = Some (firstn 48 ss) /\
  fst (MlkemSpec.mlkem1024_encaps_internal client_ek m) = skipn 48 ss.
Proof.
  intros ec_sk m client_share server_share ss H.
  unfold hybrid_server_encaps in H.
  destruct (andb (Nat.eqb (length m) 32%nat)
                 (Nat.eqb (length client_share) hybrid_client_share_bytes)); [| discriminate].
  cbn [negb] in H.
  destruct (MlkemSpec.check_ek (skipn p384_uncompressed_bytes client_share)); [| discriminate].
  cbn [negb] in H.
  destruct (p384_ecdh_pubkey ec_sk); [| discriminate].
  destruct (p384_ecdh_shared_secret ec_sk (firstn p384_uncompressed_bytes client_share))
    as [ss_e |] eqn:Hss; [| discriminate].
  pose proof (p384_ecdh_shared_secret_len _ _ _ Hss) as He_len.
  destruct (MlkemSpec.mlkem1024_encaps_internal (skipn p384_uncompressed_bytes client_share) m)
    as [ss_m ct] eqn:Henc.
  injection H as _ <-.
  cbv zeta. rewrite Hss, Henc. cbn [fst].
  rewrite firstn_app_exact by exact He_len.
  rewrite skipn_app_exact by exact He_len.
  split; reflexivity.
Qed.

Theorem hybrid_client_server_agree : forall ec_sk_c ec_sk_s d z m,
  is_valid_scalar_bytes ec_sk_c = true ->
  is_valid_scalar_bytes ec_sk_s = true ->
  length d = 32%nat ->
  length z = 32%nat ->
  length m = 32%nat ->
  (let '(ek, dk) := MlkemSpec.mlkem1024_keygen_internal d z in
   let dk_pke := firstn 1536 dk in
   let '(_, ct) := MlkemSpec.mlkem1024_encaps_internal ek m in
   MlkemSpec.kpke_decrypt dk_pke ct = m) ->
  exists client_share dk server_share ss,
    hybrid_client_keygen ec_sk_c d z = Some (client_share, dk) /\
    hybrid_server_encaps ec_sk_s m client_share = Some (server_share, ss) /\
    hybrid_client_decaps ec_sk_c dk server_share = Some ss /\
    length client_share = 1665%nat /\
    length server_share = 1665%nat /\
    length ss = 80%nat.
Proof.
  intros ec_sk_c ec_sk_s d z m Hc Hs Hd Hz Hm Hdec_ok.
  destruct (p384_ecdh_commutativity ec_sk_c ec_sk_s Hc Hs)
    as [pk_c [pk_s [ss_ecdh [Hpkc [Hpks [Hssc [Hsss [Hlenc [Hlens Hlenss]]]]]]]]].
  pose proof (mlkem1024_keygen_internal_props d z Hz) as Hmk.
  destruct (MlkemSpec.mlkem1024_keygen_internal d z) as [ek dk] eqn:Hkg.
  destruct (MlkemSpec.kpke_keygen d) as [ek_pke dk_pke].
  destruct Hmk as [Hek_eq [Hek_len [Hdk_len [Hdk1 [Hdk2 [Hdk3 [_ [Hchk_ek Hchk_dk]]]]]]]].
  pose proof (mlkem1024_encaps_internal_props ek m) as Hme.
  destruct (MlkemSpec.mlkem1024_encaps_internal ek m) as [ss_mlkem ct] eqn:Henc.
  destruct Hme as [Hssm_len [Hct_len Hct_fa]].
  exists (pk_c ++ ek), dk, (pk_s ++ ct), (ss_ecdh ++ ss_mlkem).
  assert (Hcs_len : length (pk_c ++ ek) = 1665%nat)
    by (rewrite length_app, Hlenc, Hek_len; reflexivity).
  assert (Hss_sh_len : length (pk_s ++ ct) = 1665%nat)
    by (rewrite length_app, Hlens, Hct_len; reflexivity).
  assert (Hss_len : length (ss_ecdh ++ ss_mlkem) = 80%nat)
    by (rewrite length_app, Hlenss, Hssm_len; reflexivity).
  repeat split; try assumption.
  - unfold hybrid_client_keygen.
    rewrite Hd, Hz. cbn [Nat.eqb andb negb].
    rewrite Hpkc, Hkg. reflexivity.
  - unfold hybrid_server_encaps.
    rewrite Hm, Hcs_len.
    change (negb (andb (Nat.eqb 32%nat 32%nat) (Nat.eqb 1665%nat hybrid_client_share_bytes))) with false.
    rewrite firstn_app_exact by exact Hlenc.
    rewrite skipn_app_exact by exact Hlenc.
    rewrite Hchk_ek. cbn [negb].
    rewrite Hpks, Hsss, Henc. reflexivity.
  - unfold hybrid_client_decaps.
    rewrite Hss_sh_len.
    change (negb (Nat.eqb 1665%nat hybrid_server_share_bytes)) with false.
    rewrite firstn_app_exact by exact Hlens.
    rewrite skipn_app_exact by exact Hlens.
    rewrite Hchk_dk. cbn [negb].
    rewrite Hssc.
    f_equal. f_equal.
    (* Apply FIPS 203 FO valid-ciphertext decapsulation theorem from Mlkem1024Verified *)
    unfold MlkemSpec.mlkem1024_encaps_internal in Henc.
    destruct (MlkemSpec.hash_g (m ++ MlkemSpec.hash_h ek)) as [k_s r_s] eqn:Hg.
    injection Henc as Hks_eq Hct_eq.
    pose proof (MlkemSpec.mlkem1024_decaps_valid_ct dk ct Hchk_dk Hct_len Hct_fa) as Hval.
    cbv zeta in Hval.
    rewrite Hdk2, Hdk3, Hdec_ok, Hg in Hval.
    rewrite Hks_eq in Hval. apply Hval. exact Hct_eq.
Qed.

Theorem hybrid_mlkem_tamper_implicit_reject : forall ec_sk_c dk server_pk ct_tampered ss_ecdh,
  length server_pk = 97%nat ->
  length ct_tampered = 1568%nat ->
  Forall (fun b => 0 <= b < 256) ct_tampered ->
  MlkemSpec.check_dk dk = true ->
  p384_ecdh_shared_secret ec_sk_c server_pk = Some ss_ecdh ->
  (let dk_pke := firstn 1536 dk in
   let ek_pke := firstn 1568 (skipn 1536 dk) in
   let h := firstn 32 (skipn 3104 dk) in
   let m' := MlkemSpec.kpke_decrypt dk_pke ct_tampered in
   let '(_, r') := MlkemSpec.hash_g (m' ++ h) in
   MlkemSpec.kpke_encrypt ek_pke m' r' <> ct_tampered) ->
  hybrid_client_decaps ec_sk_c dk (server_pk ++ ct_tampered) =
    Some (ss_ecdh ++ MlkemSpec.hash_j (firstn 32 (skipn 3136 dk) ++ ct_tampered)).
Proof.
  intros ec_sk_c dk server_pk ct_tampered ss_ecdh Hpk_len Hct_len Hct_fa Hchk Hss Hne.
  unfold hybrid_client_decaps.
  assert (Hsh_len : length (server_pk ++ ct_tampered) = 1665%nat)
    by (rewrite length_app, Hpk_len, Hct_len; reflexivity).
  rewrite Hsh_len.
  change (negb (Nat.eqb 1665%nat hybrid_server_share_bytes)) with false.
  rewrite firstn_app_exact by exact Hpk_len.
  rewrite skipn_app_exact by exact Hpk_len.
  rewrite Hchk. cbn [negb].
  rewrite Hss.
  f_equal. f_equal.
  apply MlkemSpec.mlkem1024_decaps_implicit_reject; try assumption.
Qed.

Theorem hybrid_rejects_invalid_peer_point :
  (forall ec_sk m client_share,
     p384_uncompressed_decode (firstn p384_uncompressed_bytes client_share) = None ->
     hybrid_server_encaps ec_sk m client_share = None) /\
  (forall ec_sk dk server_share,
     p384_uncompressed_decode (firstn p384_uncompressed_bytes server_share) = None ->
     hybrid_client_decaps ec_sk dk server_share = None).
Proof.
  split.
  - intros ec_sk m client_share Hbad.
    unfold hybrid_server_encaps.
    destruct (andb (Nat.eqb (length m) 32%nat)
                   (Nat.eqb (length client_share) hybrid_client_share_bytes)); [| reflexivity].
    cbn [negb].
    destruct (MlkemSpec.check_ek (skipn p384_uncompressed_bytes client_share)); [| reflexivity].
    cbn [negb].
    assert (Hss_none : p384_ecdh_shared_secret ec_sk (firstn p384_uncompressed_bytes client_share) = None).
    { unfold p384_ecdh_shared_secret, p384_ecdh_shared_secret_ct.
      destruct (is_valid_scalar_bytes ec_sk); [cbn [negb]; rewrite Hbad; reflexivity | reflexivity]. }
    rewrite Hss_none.
    destruct (p384_ecdh_pubkey ec_sk); reflexivity.
  - intros ec_sk dk server_share Hbad.
    unfold hybrid_client_decaps.
    destruct (Nat.eqb (length server_share) hybrid_server_share_bytes); [| reflexivity].
    cbn [negb].
    destruct (MlkemSpec.check_dk dk); [| reflexivity].
    cbn [negb].
    assert (Hss_none : p384_ecdh_shared_secret ec_sk (firstn p384_uncompressed_bytes server_share) = None).
    { unfold p384_ecdh_shared_secret, p384_ecdh_shared_secret_ct.
      destruct (is_valid_scalar_bytes ec_sk); [cbn [negb]; rewrite Hbad; reflexivity | reflexivity]. }
    rewrite Hss_none. reflexivity.
Qed.

Theorem hybrid_rejects_invalid_ek : forall ec_sk m client_share,
  MlkemSpec.check_ek (skipn p384_uncompressed_bytes client_share) = false ->
  hybrid_server_encaps ec_sk m client_share = None.
Proof.
  intros ec_sk m client_share Hbad.
  unfold hybrid_server_encaps.
  destruct (andb (Nat.eqb (length m) 32%nat)
                 (Nat.eqb (length client_share) hybrid_client_share_bytes)); [| reflexivity].
  cbn [negb]. rewrite Hbad. reflexivity.
Qed.

(* ========================================================================= *)
(* 5. Concrete RFC 10024 SecP384r1MLKEM1024 End-to-End KAT                   *)
(*    (PROVENANCE_MANIFEST.json golden_vectors.hybrid_rfc10024_vec0)         *)
(* ========================================================================= *)

Definition kat_mlkem_m : list Z :=
  [ 0x07; 0x72; 0xaf; 0xc4; 0x8a; 0x26; 0xf9; 0xf9; 0x50; 0x9e; 0xb2; 0xa0; 0x11; 0x6e; 0x27; 0x2c;
    0x9c; 0x1d; 0x32; 0x22; 0x5e; 0x10; 0x66; 0x6c; 0x25; 0x9d; 0x0f; 0xe3; 0xe3; 0xb1; 0x89; 0xd4 ].

Definition kat_ss_mlkem : list Z :=
  [ 0x42; 0xbb; 0x9b; 0xa0; 0x7a; 0x77; 0x32; 0xa6; 0x4a; 0x4a; 0xb8; 0xdc; 0x79; 0x1d; 0x5f; 0x3f;
    0x43; 0xa7; 0xbb; 0x4f; 0x3e; 0xdd; 0xe3; 0x24; 0x59; 0xdf; 0x83; 0x4b; 0x98; 0x0e; 0x9c; 0xca ].

Definition kat_ss_mlkem_reject : list Z :=
  [ 0x65; 0xe7; 0xf9; 0x18; 0x36; 0x53; 0x3c; 0x56; 0xc9; 0x57; 0xc3; 0x64; 0xd6; 0x40; 0x58; 0xc8;
    0xcd; 0xd6; 0x82; 0xe2; 0xbb; 0x7a; 0xb6; 0x2d; 0x28; 0xf6; 0xa6; 0xe3; 0x4f; 0xf6; 0xe1; 0xe6 ].

Definition kat_hybrid_mlkem_ct : list Z :=
  [
    0xaa; 0x0a; 0x3d; 0x15; 0x9c; 0x2c; 0xa4; 0xe3; 0x34; 0x67; 0x96; 0x87; 0x7e; 0x86; 0xff; 0x2f; 0xa5; 0x9e; 0x81; 0x1b;
    0x6e; 0xcf; 0x8c; 0x3a; 0x26; 0x09; 0x78; 0xb3; 0xe9; 0x33; 0xaf; 0x0f; 0x3f; 0xf2; 0x98; 0xe5; 0xcd; 0x41; 0x73; 0x77;
    0x24; 0xe5; 0xd2; 0x8a; 0x40; 0xae; 0x8a; 0x42; 0x1a; 0xce; 0x25; 0x1c; 0x9f; 0x41; 0xfc; 0x85; 0xce; 0x15; 0xd6; 0xbe;
    0xf0; 0x50; 0xee; 0xac; 0xf4; 0x18; 0x5b; 0x2e; 0x20; 0xf1; 0xad; 0x13; 0x0f; 0x2a; 0xff; 0xcd; 0x01; 0xe1; 0xc2; 0x69;
    0x41; 0x01; 0x66; 0x1b; 0xa5; 0x6f; 0x3c; 0xd7; 0x88; 0xab; 0xdb; 0xcf; 0x45; 0xc7; 0x66; 0x01; 0x12; 0x82; 0xa9; 0x46;
    0xf4; 0x18; 0xe8; 0x5d; 0xd9; 0xe2; 0x79; 0xa7; 0x85; 0x98; 0x4e; 0xff; 0xcf; 0x8c; 0x31; 0x44; 0x52; 0x25; 0x2a; 0xe0;
    0x52; 0xca; 0x0d; 0x88; 0xe1; 0xfc; 0x8e; 0x66; 0x03; 0x3a; 0x97; 0x00; 0x9b; 0xe5; 0x75; 0x31; 0xdc; 0x0f; 0x47; 0x78;
    0x9a; 0x82; 0xc9; 0x96; 0x85; 0x55; 0xe8; 0x61; 0xac; 0x85; 0x49; 0xfc; 0x3b; 0x0a; 0x4c; 0x89; 0xaf; 0x00; 0x79; 0x1d;
    0xfd; 0xfd; 0xcf; 0xa5; 0x2f; 0x88; 0xe9; 0x41; 0xd0; 0x43; 0x22; 0x0b; 0xc6; 0xff; 0x37; 0x0d; 0x6d; 0xaa; 0xf0; 0xb2;
    0x9b; 0xf2; 0xf6; 0x3a; 0xd8; 0x4c; 0x3e; 0x75; 0xca; 0xec; 0x03; 0x8c; 0xfc; 0x78; 0xa7; 0xb4; 0x0e; 0x79; 0xe6; 0x74;
    0xc0; 0x29; 0x75; 0xd9; 0xee; 0x78; 0x81; 0x78; 0x55; 0xa5; 0x43; 0xcf; 0xd3; 0x23; 0xbd; 0xa9; 0x4d; 0x36; 0x84; 0x19;
    0xd5; 0x5a; 0xc0; 0x7d; 0xb1; 0x64; 0xbb; 0xa6; 0x88; 0x6a; 0x15; 0x53; 0xa7; 0x4d; 0xe2; 0x3c; 0xd5; 0x03; 0x6f; 0xe0;
    0xde; 0xe3; 0xc7; 0xd8; 0x68; 0x1e; 0x8b; 0x3b; 0x8a; 0xcc; 0x32; 0xd8; 0xe6; 0xd9; 0xd3; 0x78; 0x41; 0x54; 0x07; 0xd5;
    0xb9; 0xb9; 0xe3; 0xf6; 0xb5; 0x2e; 0xf9; 0xa9; 0x2e; 0xc3; 0x21; 0x32; 0x2d; 0x01; 0xb1; 0xfd; 0x88; 0xb1; 0x84; 0xbc;
    0x56; 0x87; 0x78; 0x82; 0x36; 0x1a; 0x3e; 0xef; 0x1a; 0xd4; 0x18; 0xcd; 0xb5; 0xa5; 0x4b; 0x94; 0x37; 0x99; 0x55; 0xdb;
    0xb0; 0x43; 0x89; 0x7d; 0xc9; 0x34; 0x26; 0x5d; 0x24; 0xbf; 0xfa; 0x90; 0x6a; 0x05; 0x53; 0xc0; 0xb6; 0xda; 0xac; 0x7d;
    0x05; 0x7a; 0xf7; 0x06; 0x2c; 0x7a; 0x24; 0xac; 0xc9; 0x0b; 0x17; 0x07; 0x9f; 0xf5; 0x89; 0xc2; 0x12; 0xef; 0x34; 0x4e;
    0x0f; 0x0d; 0xdb; 0x0f; 0xb9; 0x3f; 0x47; 0x35; 0x67; 0x8b; 0x0e; 0x4c; 0xcc; 0xf4; 0xa9; 0x19; 0xed; 0x9a; 0x11; 0xd0;
    0x8e; 0xe4; 0x11; 0x69; 0xde; 0x5a; 0x96; 0xe3; 0xce; 0x9a; 0x3f; 0xf9; 0x5f; 0x3c; 0x67; 0xd7; 0xdb; 0xb9; 0x49; 0x0d;
    0x3f; 0x26; 0x00; 0xda; 0x99; 0x36; 0x8d; 0xd3; 0x8d; 0x12; 0x10; 0x65; 0xd1; 0xc4; 0x53; 0x0e; 0x05; 0x05; 0xb1; 0x87;
    0xa7; 0x79; 0x6b; 0xbb; 0x7a; 0x94; 0x37; 0x96; 0x55; 0x03; 0x64; 0x8d; 0x40; 0x77; 0x32; 0xf3; 0xe6; 0x59; 0x76; 0x12;
    0xa5; 0xe0; 0x12; 0x45; 0x0a; 0xd2; 0x1b; 0x67; 0x94; 0xef; 0x77; 0x82; 0x02; 0xb0; 0xc2; 0xf0; 0x3e; 0x8d; 0xb6; 0xe1;
    0x10; 0x7d; 0xd4; 0x8b; 0x30; 0x0a; 0x70; 0xf8; 0x9c; 0x15; 0x3d; 0x68; 0x62; 0x4f; 0xac; 0xbd; 0x24; 0x73; 0xb7; 0xb3;
    0x08; 0x76; 0x8a; 0xf5; 0x69; 0x98; 0x95; 0x16; 0x6a; 0x77; 0x6e; 0xb2; 0xa0; 0xce; 0x2d; 0xd0; 0x5c; 0xa5; 0x39; 0xa6;
    0xb8; 0xe6; 0x3f; 0xe5; 0x6a; 0xa2; 0x70; 0x26; 0x47; 0x15; 0x09; 0x78; 0xb3; 0xfa; 0xd8; 0xf5; 0xe1; 0x0d; 0x3f; 0x0c;
    0xae; 0x17; 0xd4; 0x05; 0x98; 0xaa; 0x90; 0x01; 0x54; 0x30; 0xf4; 0x86; 0x5f; 0x3a; 0x5b; 0x54; 0x57; 0xe9; 0xce; 0x85;
    0x40; 0x56; 0xf8; 0xc2; 0xf7; 0xc6; 0x63; 0xa5; 0xd0; 0x66; 0x20; 0x84; 0x82; 0xe1; 0xbe; 0xbe; 0xc8; 0x3e; 0xf1; 0x33;
    0x30; 0x37; 0xad; 0xc2; 0xd4; 0x24; 0xee; 0xdb; 0x9e; 0x6d; 0xdf; 0x58; 0xbb; 0xe3; 0xa2; 0xec; 0x2d; 0xc1; 0xbf; 0xdc;
    0x92; 0xab; 0xed; 0x14; 0x83; 0xf7; 0xd4; 0x93; 0x9c; 0x54; 0xe8; 0xeb; 0x8c; 0x81; 0xdc; 0xbe; 0x0d; 0xdc; 0xa5; 0x3b;
    0xa7; 0x79; 0xd6; 0x65; 0x38; 0x8e; 0x90; 0xa1; 0x9a; 0xf1; 0xc5; 0x81; 0x61; 0xce; 0x93; 0x63; 0xd5; 0x3e; 0x8f; 0x13;
    0x50; 0x46; 0xf3; 0x32; 0xa5; 0x44; 0xb1; 0x82; 0xf4; 0xaf; 0x11; 0x3e; 0xaf; 0x2e; 0x35; 0xf6; 0xca; 0xe1; 0xbb; 0x4f;
    0x8b; 0x93; 0xe3; 0xa8; 0x9a; 0xbe; 0x80; 0xca; 0xd6; 0x4b; 0x5e; 0xa4; 0xc6; 0xa0; 0x8b; 0xf9; 0xfc; 0xe6; 0x73; 0xf5;
    0xa6; 0xc9; 0xa0; 0x66; 0x55; 0xff; 0x65; 0x00; 0x7d; 0xc3; 0xec; 0xa4; 0x70; 0xfa; 0x77; 0xb2; 0x9c; 0x53; 0xeb; 0x33;
    0x51; 0xe4; 0xec; 0xa8; 0x04; 0x36; 0x37; 0x4a; 0x98; 0x48; 0x35; 0xd5; 0xfa; 0xc3; 0x88; 0x55; 0x83; 0x48; 0xd6; 0xd2;
    0x68; 0x8f; 0x77; 0x65; 0x33; 0x39; 0x54; 0x75; 0x0e; 0x7e; 0x82; 0x45; 0xd3; 0x43; 0x5a; 0xd3; 0x84; 0x25; 0xd4; 0xcc;
    0xd9; 0xc7; 0x99; 0xe1; 0x93; 0x44; 0x35; 0x9a; 0xd3; 0x97; 0xda; 0x52; 0xa0; 0xb1; 0xab; 0x67; 0x80; 0x53; 0x42; 0x92;
    0x02; 0x1e; 0x6a; 0x48; 0x91; 0xe1; 0xf0; 0xf4; 0x87; 0xce; 0x23; 0x0d; 0xc6; 0xb8; 0xeb; 0xd2; 0xc8; 0x0e; 0x4f; 0x1e;
    0x3a; 0x4a; 0x45; 0x03; 0xfc; 0x49; 0x75; 0xc8; 0x91; 0xc7; 0xda; 0x18; 0x47; 0x3b; 0xd3; 0x95; 0x33; 0xb6; 0x67; 0xc5;
    0x34; 0xc2; 0x87; 0xfd; 0xea; 0x7d; 0x96; 0x37; 0x5f; 0xe8; 0xa2; 0xe4; 0xc7; 0x92; 0x83; 0x0c; 0xc7; 0x4a; 0xec; 0xe0;
    0xbd; 0xd5; 0x20; 0xc7; 0xc2; 0x6b; 0x5d; 0xa5; 0x33; 0x73; 0x5c; 0x8a; 0x05; 0x25; 0xf1; 0x7d; 0x9a; 0xe3; 0xc3; 0xf9;
    0x3d; 0xfc; 0x14; 0x75; 0xcf; 0xf7; 0x70; 0x0f; 0xff; 0x11; 0xcb; 0xee; 0xb9; 0x6c; 0x2d; 0x5f; 0xee; 0x49; 0x02; 0x1c;
    0x9f; 0xd6; 0xb9; 0x57; 0x06; 0xed; 0x08; 0xc6; 0xfc; 0x6c; 0x79; 0x22; 0xef; 0xb7; 0x80; 0xc9; 0x71; 0x26; 0x2d; 0x7b;
    0x35; 0x12; 0x5a; 0x47; 0x34; 0xf2; 0x19; 0x62; 0x3e; 0x3b; 0x16; 0x1b; 0x62; 0x9e; 0x68; 0x53; 0x58; 0xf0; 0xdb; 0x98;
    0xb1; 0x70; 0x86; 0x7d; 0x2b; 0xe0; 0x61; 0x78; 0xe4; 0x45; 0x70; 0xf3; 0xf9; 0xfb; 0xfc; 0x34; 0xce; 0x0e; 0x35; 0xa2;
    0xdb; 0x17; 0x8a; 0x6e; 0x12; 0x33; 0x2c; 0xe8; 0x27; 0xa4; 0x6a; 0x44; 0x49; 0x20; 0xb9; 0x1b; 0x40; 0x92; 0x65; 0x5f;
    0x41; 0x10; 0x7c; 0xcd; 0xee; 0xa5; 0xd8; 0x63; 0xf9; 0x85; 0x2c; 0x8c; 0xfe; 0x96; 0xc6; 0xad; 0x78; 0x64; 0x74; 0x6d;
    0x39; 0xf0; 0x1e; 0x2d; 0xf7; 0xc1; 0xd6; 0x3c; 0x25; 0xf1; 0xa1; 0xc8; 0x4d; 0x8a; 0x69; 0x12; 0xdb; 0x0e; 0x41; 0xd8;
    0xd0; 0x05; 0xeb; 0xdf; 0x02; 0xc9; 0x59; 0x61; 0xd2; 0xed; 0xa2; 0xba; 0x89; 0x59; 0xda; 0x59; 0x10; 0x37; 0xf7; 0xb1;
    0xe3; 0x64; 0x4f; 0xe0; 0x06; 0xa4; 0x34; 0x0c; 0x91; 0x70; 0xd5; 0xd6; 0x91; 0x2a; 0x8c; 0x54; 0x4b; 0xfe; 0x0c; 0x8c;
    0xee; 0xe3; 0xd1; 0x77; 0xa1; 0xc1; 0xf8; 0x27; 0xee; 0x0c; 0x6d; 0x1a; 0xae; 0x1f; 0xe2; 0xdc; 0x3c; 0xae; 0x12; 0xff;
    0x68; 0x21; 0x58; 0x24; 0xb1; 0xb3; 0x1e; 0x0c; 0xeb; 0x2d; 0x6d; 0x38; 0xd7; 0x8a; 0x76; 0xb0; 0xcf; 0x4c; 0x98; 0xb7;
    0xb3; 0x61; 0x82; 0x72; 0x61; 0xb7; 0x79; 0x3b; 0x08; 0x39; 0xa9; 0xd6; 0xc6; 0xbd; 0x06; 0x30; 0x9c; 0x8e; 0x67; 0x65;
    0x47; 0xf9; 0x3f; 0xe5; 0x0c; 0xc3; 0x32; 0x68; 0xba; 0x69; 0x25; 0x97; 0x07; 0x2c; 0x59; 0x73; 0x53; 0x9b; 0xd5; 0x68;
    0xa3; 0xb4; 0x93; 0x1b; 0xba; 0x5f; 0x05; 0x9d; 0x20; 0xf8; 0x99; 0xb6; 0x79; 0xb4; 0x84; 0xb6; 0x4e; 0x9a; 0xc6; 0x7b;
    0xcb; 0xd5; 0xc7; 0x0e; 0xe6; 0xa5; 0x0d; 0xf6; 0x48; 0x3c; 0x39; 0x35; 0x90; 0x45; 0xee; 0x07; 0x99; 0xd4; 0x39; 0x34;
    0x3e; 0x85; 0x1f; 0x20; 0x06; 0xaa; 0x69; 0xc8; 0x5c; 0xb4; 0x35; 0x8a; 0xeb; 0x19; 0x91; 0xf9; 0x69; 0x09; 0xeb; 0x03;
    0x78; 0x01; 0xb3; 0x5e; 0x73; 0x2a; 0x99; 0x7f; 0x52; 0x12; 0x30; 0x19; 0x5f; 0xf8; 0xda; 0xcf; 0xa5; 0xcf; 0x87; 0x44;
    0xde; 0x14; 0xf2; 0x43; 0x92; 0x22; 0x6e; 0x47; 0xe3; 0x3d; 0xd8; 0xde; 0x68; 0xe8; 0x49; 0xac; 0xe5; 0xf6; 0xcb; 0x20;
    0xc4; 0xd3; 0x5f; 0x67; 0x6e; 0x75; 0x9a; 0x72; 0x0e; 0x1a; 0x71; 0x78; 0x9c; 0xd8; 0x49; 0x15; 0x8b; 0xbf; 0xa8; 0x85;
    0x75; 0x9c; 0x29; 0x56; 0xbc; 0x84; 0x52; 0xe5; 0x2a; 0xb8; 0xe6; 0x61; 0x8d; 0x20; 0x3c; 0x6e; 0x2d; 0x4e; 0x7e; 0x83;
    0x76; 0x7d; 0x52; 0x60; 0xa8; 0x8d; 0xcb; 0x33; 0x86; 0xfe; 0xf0; 0xfa; 0x4c; 0x30; 0x47; 0xaa; 0x35; 0xa5; 0x68; 0x0c;
    0xa9; 0xa4; 0x36; 0x74; 0x2f; 0x2a; 0xb6; 0x93; 0xd0; 0x26; 0xb4; 0x51; 0x04; 0xa3; 0x84; 0x10; 0x53; 0xab; 0x1a; 0x5d;
    0x44; 0x9b; 0xc8; 0xf0; 0x0e; 0x05; 0xce; 0x08; 0x44; 0xf9; 0x49; 0xec; 0xc5; 0x9c; 0xa0; 0x59; 0x72; 0xab; 0xae; 0x2b;
    0xc7; 0xce; 0xce; 0x6e; 0xbe; 0xd1; 0x17; 0x2c; 0x6a; 0x01; 0x39; 0x63; 0x6e; 0xe0; 0x28; 0x90; 0xa6; 0x2f; 0x2a; 0x25;
    0xba; 0x70; 0xa2; 0x44; 0x78; 0x41; 0x05; 0xe0; 0xf2; 0xe7; 0xab; 0xfe; 0x42; 0xd5; 0xc0; 0x2e; 0x79; 0x2b; 0x5c; 0xac;
    0xe0; 0x52; 0xc7; 0xb0; 0xb2; 0xeb; 0xda; 0xe0; 0x88; 0xec; 0xfe; 0xa8; 0x52; 0x53; 0xf8; 0x45; 0xc7; 0xf9; 0x9d; 0x30;
    0xbf; 0x20; 0x24; 0x5b; 0x28; 0x23; 0xa3; 0x7d; 0xb6; 0x08; 0xcf; 0x7b; 0x2f; 0x20; 0x07; 0x88; 0x2f; 0x2d; 0xf3; 0x83;
    0xe7; 0x33; 0x55; 0xea; 0x1b; 0x66; 0x51; 0xb8; 0x52; 0xd9; 0xc9; 0x20; 0xad; 0x59; 0x3b; 0xfd; 0xe6; 0x7c; 0x9c; 0x57;
    0x59; 0xb4; 0xa7; 0x6a; 0xf1; 0xa5; 0x00; 0xae; 0x36; 0x65; 0x5b; 0x31; 0x03; 0xd0; 0xff; 0xc5; 0xa0; 0x76; 0xf5; 0xfe;
    0xfe; 0x26; 0xde; 0xb7; 0x08; 0x27; 0x1b; 0x11; 0xae; 0xa2; 0x08; 0x0a; 0xfa; 0xdd; 0x70; 0xc9; 0xd5; 0x1c; 0x24; 0xa9;
    0xfe; 0x6c; 0x61; 0x28; 0x56; 0xcb; 0xe2; 0xfd; 0x6a; 0x35; 0xc4; 0x6d; 0x05; 0x2d; 0xee; 0x51; 0xf9; 0x8b; 0xd8; 0x02;
    0xf9; 0xcb; 0x7a; 0x57; 0xbb; 0xec; 0xa6; 0x7c; 0x7b; 0xa3; 0xe1; 0x63; 0x9f; 0x28; 0xc3; 0x22; 0xf3; 0x1d; 0x93; 0xa7;
    0x3c; 0xdc; 0xef; 0x42; 0xbe; 0x20; 0x87; 0xb7; 0xf3; 0xca; 0x3b; 0x9a; 0x88; 0x1c; 0x29; 0x0a; 0xcf; 0xc2; 0x03; 0xc1;
    0xd6; 0x52; 0xe2; 0x22; 0x6e; 0xac; 0xdd; 0x0c; 0x75; 0x59; 0xf1; 0x6f; 0x11; 0x15; 0x2a; 0x89; 0x44; 0x21; 0x62; 0x98;
    0x78; 0xbd; 0x38; 0xbc; 0x8b; 0x0e; 0x43; 0xf4; 0x09; 0xe1; 0xca; 0x9c; 0x01; 0x94; 0xa9; 0x62; 0x31; 0x18; 0xdb; 0x42;
    0xe8; 0x27; 0x9b; 0x97; 0x6c; 0x84; 0xd9; 0xd4; 0x8c; 0x54; 0x98; 0xbf; 0xd1; 0x9b; 0x90; 0x53; 0xbb; 0xa9; 0x08; 0xee;
    0x94; 0xa1; 0x1e; 0x85; 0x76; 0xd3; 0xc0; 0x9e; 0x05; 0x33; 0x78; 0xf3; 0x2d; 0xcc; 0x23; 0x25; 0x4d; 0x04; 0x48; 0xbd;
    0x75; 0x94; 0xfe; 0x5a; 0xb3; 0x24; 0xda; 0x4a; 0x0e; 0xdf; 0x56; 0x0e; 0xba; 0xbd; 0x0e; 0x2d; 0x09; 0x97; 0x44; 0x22;
    0x8e; 0x85; 0x97; 0xc5; 0xb9; 0x3b; 0x16; 0x7c ].

Definition kat_hybrid_client_share : list Z :=
  kat_client_ec_pk ++ MlkemSpec.acvp_keygen_tc51_ek.

Definition kat_hybrid_server_share : list Z :=
  kat_server_ec_pk ++ kat_hybrid_mlkem_ct.

Definition kat_hybrid_mlkem_ct_tampered : list Z :=
  match kat_hybrid_mlkem_ct with
  | b0 :: rest => Z.lxor b0 1 :: rest
  | [] => []
  end.

Definition kat_hybrid_server_share_tampered : list Z :=
  kat_server_ec_pk ++ kat_hybrid_mlkem_ct_tampered.

Definition kat_hybrid_ss : list Z :=
  kat_ss_ecdh ++ kat_ss_mlkem.

Definition kat_hybrid_ss_tampered : list Z :=
  kat_ss_ecdh ++ kat_ss_mlkem_reject.

Lemma kat_mlkem_enc_ok :
  MlkemSpec.mlkem1024_encaps_internal MlkemSpec.acvp_keygen_tc51_ek kat_mlkem_m =
  (kat_ss_mlkem, kat_hybrid_mlkem_ct).
Proof. vm_compute; reflexivity. Qed.

Lemma kat_mlkem_dec_ok :
  MlkemSpec.mlkem1024_decaps_internal MlkemSpec.acvp_keygen_tc51_dk kat_hybrid_mlkem_ct =
  kat_ss_mlkem.
Proof. vm_compute; reflexivity. Qed.

Lemma kat_mlkem_dec_tampered_ok :
  MlkemSpec.mlkem1024_decaps_internal MlkemSpec.acvp_keygen_tc51_dk kat_hybrid_mlkem_ct_tampered =
  kat_ss_mlkem_reject.
Proof. vm_compute; reflexivity. Qed.

Lemma kat_mlkem_check_ek_ok :
  MlkemSpec.check_ek MlkemSpec.acvp_keygen_tc51_ek = true.
Proof. vm_compute; reflexivity. Qed.

Lemma kat_mlkem_check_dk_ok :
  MlkemSpec.check_dk MlkemSpec.acvp_keygen_tc51_dk = true.
Proof. vm_compute; reflexivity. Qed.

Lemma kat_mlkem_ek_len_ok :
  length MlkemSpec.acvp_keygen_tc51_ek = 1568%nat.
Proof. vm_compute; reflexivity. Qed.

Lemma kat_mlkem_ct_len_ok :
  length kat_hybrid_mlkem_ct = 1568%nat.
Proof. vm_compute; reflexivity. Qed.

Lemma kat_mlkem_ct_tampered_len_ok :
  length kat_hybrid_mlkem_ct_tampered = 1568%nat.
Proof. vm_compute; reflexivity. Qed.

Lemma hybrid_client_keygen_ok : forall ec_sk d z ec_pk ek dk,
  length d = 32%nat ->
  length z = 32%nat ->
  p384_ecdh_pubkey ec_sk = Some ec_pk ->
  MlkemSpec.mlkem1024_keygen_internal d z = (ek, dk) ->
  hybrid_client_keygen ec_sk d z = Some (ec_pk ++ ek, dk).
Proof.
  intros ec_sk d z ec_pk ek dk Hd Hz Hpk Hkg.
  unfold hybrid_client_keygen.
  rewrite Hd, Hz. cbn [Nat.eqb andb negb].
  rewrite Hpk, Hkg. reflexivity.
Qed.

Lemma hybrid_server_encaps_ok : forall ec_sk m cpk ek spk ss_e ss_m ct,
  length m = 32%nat ->
  length cpk = 97%nat ->
  length ek = 1568%nat ->
  MlkemSpec.check_ek ek = true ->
  p384_ecdh_pubkey ec_sk = Some spk ->
  p384_ecdh_shared_secret ec_sk cpk = Some ss_e ->
  MlkemSpec.mlkem1024_encaps_internal ek m = (ss_m, ct) ->
  hybrid_server_encaps ec_sk m (cpk ++ ek) = Some (spk ++ ct, ss_e ++ ss_m).
Proof.
  intros ec_sk m cpk ek spk ss_e ss_m ct Hm Hcpk Hek Hchk Hpk Hss Henc.
  unfold hybrid_server_encaps.
  assert (Hlen : length (cpk ++ ek) = 1665%nat) by (rewrite length_app, Hcpk, Hek; reflexivity).
  rewrite Hm, Hlen.
  change (negb (andb (Nat.eqb 32%nat 32%nat) (Nat.eqb 1665%nat hybrid_client_share_bytes))) with false.
  rewrite firstn_app_exact by exact Hcpk.
  rewrite skipn_app_exact by exact Hcpk.
  rewrite Hchk. cbn [negb].
  rewrite Hpk, Hss, Henc. reflexivity.
Qed.

Lemma hybrid_client_decaps_ok : forall ec_sk dk spk ct ss_e ss_m,
  length spk = 97%nat ->
  length ct = 1568%nat ->
  MlkemSpec.check_dk dk = true ->
  p384_ecdh_shared_secret ec_sk spk = Some ss_e ->
  MlkemSpec.mlkem1024_decaps_internal dk ct = ss_m ->
  hybrid_client_decaps ec_sk dk (spk ++ ct) = Some (ss_e ++ ss_m).
Proof.
  intros ec_sk dk spk ct ss_e ss_m Hsp Hct Hchk Hss Hm.
  unfold hybrid_client_decaps.
  assert (Hlen : length (spk ++ ct) = 1665%nat) by (rewrite length_app, Hsp, Hct; reflexivity).
  rewrite Hlen.
  change (negb (Nat.eqb 1665%nat hybrid_server_share_bytes)) with false.
  rewrite firstn_app_exact by exact Hsp.
  rewrite skipn_app_exact by exact Hsp.
  rewrite Hchk. cbn [negb].
  rewrite Hss, Hm. reflexivity.
Qed.

Theorem hybrid_secp384r1_mlkem1024_kat :
  hybrid_client_keygen kat_client_ec_sk MlkemSpec.acvp_keygen_tc51_d MlkemSpec.acvp_keygen_tc51_z =
    Some (kat_hybrid_client_share, MlkemSpec.acvp_keygen_tc51_dk) /\
  hybrid_server_encaps kat_server_ec_sk kat_mlkem_m kat_hybrid_client_share =
    Some (kat_hybrid_server_share, kat_hybrid_ss) /\
  hybrid_client_decaps kat_client_ec_sk MlkemSpec.acvp_keygen_tc51_dk kat_hybrid_server_share =
    Some kat_hybrid_ss /\
  hybrid_client_decaps kat_client_ec_sk MlkemSpec.acvp_keygen_tc51_dk kat_hybrid_server_share_tampered =
    Some kat_hybrid_ss_tampered /\
  length kat_hybrid_client_share = 1665%nat /\
  length kat_hybrid_server_share = 1665%nat /\
  length kat_hybrid_ss = 80%nat.
Proof.
  destruct p384_ecdh_acvp_kat as [Hpkc [Hpks [Hssc Hsss]]].
  assert (Hpkc_len : length kat_client_ec_pk = 97%nat) by reflexivity.
  assert (Hpks_len : length kat_server_ec_pk = 97%nat) by reflexivity.
  assert (Hcs_len : length kat_hybrid_client_share = 1665%nat)
    by (unfold kat_hybrid_client_share; rewrite length_app, Hpkc_len, kat_mlkem_ek_len_ok; reflexivity).
  assert (Hss_sh_len : length kat_hybrid_server_share = 1665%nat)
    by (unfold kat_hybrid_server_share; rewrite length_app, Hpks_len, kat_mlkem_ct_len_ok; reflexivity).
  split.
  - apply hybrid_client_keygen_ok;
      [reflexivity | reflexivity | exact Hpkc | exact MlkemSpec.mlkem1024_acvp_keygen_kat].
  - split.
    + apply hybrid_server_encaps_ok;
        [reflexivity | exact Hpkc_len | exact kat_mlkem_ek_len_ok | exact kat_mlkem_check_ek_ok
        | exact Hpks | exact Hsss | exact kat_mlkem_enc_ok].
    + split.
      * apply hybrid_client_decaps_ok;
          [exact Hpks_len | exact kat_mlkem_ct_len_ok | exact kat_mlkem_check_dk_ok
          | exact Hssc | exact kat_mlkem_dec_ok].
      * split.
        -- apply hybrid_client_decaps_ok;
             [exact Hpks_len | exact kat_mlkem_ct_tampered_len_ok | exact kat_mlkem_check_dk_ok
             | exact Hssc | exact kat_mlkem_dec_tampered_ok].
        -- split; [exact Hcs_len | split; [exact Hss_sh_len | reflexivity]].
Qed.
