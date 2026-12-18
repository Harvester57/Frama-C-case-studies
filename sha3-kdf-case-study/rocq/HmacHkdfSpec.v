(** * FIPS 198-1 HMAC-SHA-384, RFC 5869 HKDF-SHA-384, ct_memeq, and secure_zero
 *
 * Track B (Rocq 9.2, zero axioms, zero Admitted, zero classical logic).
 *
 * Formalizes and proves:
 *   1. FIPS 198-1 / RFC 2104 HMAC-SHA-384 over Sha384Spec.sha384_hash:
 *        - hmac_key_norm_len_128
 *        - hmac_ipad_neq_opad
 *        - hmac_output_len_48
 *   2. Constant-time branchless byte comparison and zeroization:
 *        - ct_memeq_binary
 *        - ct_memeq_correct
 *        - secure_zero_len
 *        - secure_zero_all_zero
 *   3. RFC 5869 HKDF-SHA-384 (Extract + fail-closed Expand with L <= 12240):
 *        - hkdf_extract_len_48
 *        - hkdf_expand_len_exact
 *        - hkdf_expand_rejects_overflow
 *   4. Concrete RFC 4231 HMAC-SHA-384 & RFC 5869 HKDF-SHA-384 KAT theorems
 *      matching reference/NIST_RFC_MANIFEST.json (proved via vm_compute).
 *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From Sha3KdfVerified Require Import Sha384Spec.
Import ListNotations.

Open Scope Z_scope.

(** ** Constants (4-way synced with C99, ACSL, and reference) *)

Definition hmac_block_len : nat := 128%nat.
Definition hmac_digest_len : nat := 48%nat.

Definition hmac_ipad : Z := 0x36.
Definition hmac_opad : Z := 0x5c.

Definition hkdf_hash_len : nat := 48%nat.
Definition hkdf_max_blocks : nat := 255%nat.
Definition hkdf_max_okm_len_z : Z := 12240.
Definition hkdf_max_okm_len : nat := (hkdf_max_blocks * hkdf_hash_len)%nat.

Lemma hkdf_max_okm_len_val : Z.of_nat hkdf_max_okm_len = hkdf_max_okm_len_z.
Proof. reflexivity. Qed.

(** ** Byte Validity & Bitwise Helper Lemmas *)

Definition valid_byte (b : Z) : Prop := 0 <= b < 256.

Lemma z_testbit_high : forall x n k,
  0 <= n ->
  0 <= x < 2 ^ n ->
  n <= k ->
  Z.testbit x k = false.
Proof.
  intros x n k Hn Hx Hk.
  rewrite <- (Z.mod_small x (2 ^ n) Hx).
  apply Z.mod_pow2_bits_high; lia.
Qed.

Lemma z_lt_pow2_of_bits : forall x n,
  0 <= n ->
  0 <= x ->
  (forall k, n <= k -> Z.testbit x k = false) ->
  x < 2 ^ n.
Proof.
  intros x n Hn Hx Hbits.
  assert (Hmod : x = x mod 2 ^ n).
  {
    apply Z.bits_inj. intro k.
    destruct (Z_lt_dec k 0) as [Hkneg | Hknneg].
    - rewrite !Z.testbit_neg_r by lia. reflexivity.
    - destruct (Z_lt_dec k n) as [Hklt | Hkge].
      + rewrite Z.mod_pow2_bits_low by lia. reflexivity.
      + rewrite Z.mod_pow2_bits_high by lia.
        apply Hbits. lia.
  }
  rewrite Hmod.
  apply Z.mod_pos_bound.
  apply Z.pow_pos_nonneg; lia.
Qed.

Lemma valid_byte_lxor : forall x y,
  valid_byte x -> valid_byte y -> valid_byte (Z.lxor x y).
Proof.
  intros x y Hx Hy. unfold valid_byte in *.
  split.
  - apply Z.lxor_nonneg; lia.
  - change 256 with (2 ^ 8) in *.
    apply z_lt_pow2_of_bits; [lia | apply Z.lxor_nonneg; lia |].
    intros k Hk.
    rewrite Z.lxor_spec.
    rewrite (z_testbit_high x 8 k ltac:(lia) Hx Hk).
    rewrite (z_testbit_high y 8 k ltac:(lia) Hy Hk).
    reflexivity.
Qed.

Lemma valid_byte_lor : forall x y,
  valid_byte x -> valid_byte y -> valid_byte (Z.lor x y).
Proof.
  intros x y Hx Hy. unfold valid_byte in *.
  split.
  - apply Z.lor_nonneg; lia.
  - change 256 with (2 ^ 8) in *.
    apply z_lt_pow2_of_bits; [lia | apply Z.lor_nonneg; lia |].
    intros k Hk.
    rewrite Z.lor_spec.
    rewrite (z_testbit_high x 8 k ltac:(lia) Hx Hk).
    rewrite (z_testbit_high y 8 k ltac:(lia) Hy Hk).
    reflexivity.
Qed.

(** ** FIPS 198-1 / RFC 2104 HMAC-SHA-384 *)

Definition hmac_key_norm (key : list Z) : list Z :=
  let k' := if (hmac_block_len <? length key)%nat then sha384_hash key else key in
  k' ++ repeat 0 (hmac_block_len - length k').

Definition hmac_xor_pad (pad : Z) (k : list Z) : list Z :=
  map (fun b => Z.lxor b pad) k.

Definition hmac_sha384 (key msg : list Z) : list Z :=
  let k0 := hmac_key_norm key in
  let ipad_key := hmac_xor_pad hmac_ipad k0 in
  let opad_key := hmac_xor_pad hmac_opad k0 in
  sha384_hash (opad_key ++ sha384_hash (ipad_key ++ msg)).

Theorem hmac_key_norm_len_128 : forall key,
  length (hmac_key_norm key) = 128%nat.
Proof.
  intro key. unfold hmac_key_norm, hmac_block_len.
  destruct (128 <? length key)%nat eqn:Hcmp.
  - rewrite length_app, repeat_length, sha384_output_len_48.
    reflexivity.
  - apply Nat.ltb_ge in Hcmp.
    rewrite length_app, repeat_length.
    lia.
Qed.

Theorem hmac_ipad_neq_opad :
  hmac_ipad <> hmac_opad.
Proof.
  unfold hmac_ipad, hmac_opad. discriminate.
Qed.

Theorem hmac_output_len_48 : forall key msg,
  length (hmac_sha384 key msg) = 48%nat.
Proof.
  intros key msg. unfold hmac_sha384.
  apply sha384_output_len_48.
Qed.

(** ** Constant-Time Branchless Byte Comparison & Secure Zeroization *)

Definition ct_is_zero_byte (d : Z) : Z :=
  Z.lxor (Z.shiftr (Z.lor d ((2 ^ 32 - d) mod 2 ^ 32)) 31) 1.

Lemma ct_is_zero_byte_spec : forall d,
  valid_byte d ->
  ct_is_zero_byte d = (if Z.eqb d 0 then 1 else 0).
Proof.
  intros d Hd. unfold valid_byte in Hd.
  destruct (Z.eq_dec d 0) as [-> | Hnz].
  - vm_compute. reflexivity.
  - destruct (Z.eqb_spec d 0) as [Hcontra | _]; [contradiction |].
    unfold ct_is_zero_byte.
    assert (Hsub_range : 0 <= 2 ^ 32 - d < 2 ^ 32) by (change (2 ^ 32) with 4294967296; lia).
    rewrite (Z.mod_small (2 ^ 32 - d) (2 ^ 32) Hsub_range).
    assert (Hshift : Z.shiftr (Z.lor d (2 ^ 32 - d)) 31 = 1).
    {
      apply Z.bits_inj. intro k.
      destruct (Z_lt_dec k 0) as [Hkneg | Hknneg].
      - rewrite !Z.testbit_neg_r by lia. reflexivity.
      - destruct (Z.eq_dec k 0) as [-> | Hkpos].
        + rewrite Z.shiftr_spec by lia.
          replace (0 + 31) with 31 by lia.
          rewrite Z.lor_spec.
          assert (Hbit31 : Z.testbit (2 ^ 32 - d) 31 = true).
          {
            apply Z.b2z_inj.
            rewrite Z.testbit_spec' by lia.
            assert (Hdiv : (2 ^ 32 - d) / 2 ^ 31 = 1).
            {
              symmetry.
              apply (Z.div_unique (2 ^ 32 - d) (2 ^ 31) 1 (2 ^ 31 - d)).
              - change (2 ^ 31) with 2147483648. lia.
              - change (2 ^ 32) with 4294967296.
                change (2 ^ 31) with 2147483648. lia.
            }
            rewrite Hdiv. reflexivity.
          }
          rewrite Hbit31, orb_true_r. reflexivity.
        + rewrite Z.shiftr_spec by lia.
          rewrite Z.lor_spec.
          assert (Hd32 : 0 <= d < 2 ^ 32) by (change (2 ^ 32) with 4294967296; lia).
          rewrite (z_testbit_high d 32 (k + 31) ltac:(lia) Hd32 ltac:(lia)).
          rewrite (z_testbit_high (2 ^ 32 - d) 32 (k + 31) ltac:(lia) Hsub_range ltac:(lia)).
          change (orb false false) with false.
          symmetry.
          apply (z_testbit_high 1 1 k ltac:(lia) ltac:(change (2 ^ 1) with 2; lia) ltac:(lia)).
    }
    rewrite Hshift. reflexivity.
Qed.

Fixpoint ct_xor_or_acc (a b : list Z) (acc : Z) : Z :=
  match a, b with
  | x :: xs, y :: ys => ct_xor_or_acc xs ys (Z.lor acc (Z.lxor x y))
  | _, _ => acc
  end.

Lemma ct_xor_or_acc_valid : forall a b acc,
  Forall valid_byte a ->
  Forall valid_byte b ->
  valid_byte acc ->
  valid_byte (ct_xor_or_acc a b acc).
Proof.
  induction a as [| x xs IH]; intros [| y ys] acc Ha Hb Hacc; simpl; try assumption.
  inversion Ha as [| ? ? Hx Hxs]; subst.
  inversion Hb as [| ? ? Hy Hys]; subst.
  apply IH; [assumption | assumption |].
  apply valid_byte_lor; [assumption | apply valid_byte_lxor; assumption].
Qed.

Lemma ct_xor_or_acc_zero_iff : forall a b acc,
  length a = length b ->
  Forall valid_byte a ->
  Forall valid_byte b ->
  valid_byte acc ->
  (ct_xor_or_acc a b acc = 0 <-> acc = 0 /\ a = b).
Proof.
  induction a as [| x xs IH]; intros [| y ys] acc Hlen Ha Hb Hacc; simpl in *;
    try discriminate.
  - tauto.
  - inversion Ha as [| ? ? Hx Hxs]; subst.
    inversion Hb as [| ? ? Hy Hys]; subst.
    assert (Hlen' : length xs = length ys) by lia.
    assert (Hacc' : valid_byte (Z.lor acc (Z.lxor x y)))
      by (apply valid_byte_lor; [assumption | apply valid_byte_lxor; assumption]).
    rewrite (IH ys (Z.lor acc (Z.lxor x y)) Hlen' Hxs Hys Hacc').
    rewrite Z.lor_eq_0_iff, Z.lxor_eq_0_iff.
    split.
    + intros [[Hacc0 Hxy] Hxsys]. subst. tauto.
    + intros [Hacc0 Hcons]. injection Hcons as Hxy Hxsys. subst. tauto.
Qed.

Definition ct_memeq (a b : list Z) : Z :=
  if (length a =? length b)%nat then
    ct_is_zero_byte (ct_xor_or_acc a b 0)
  else 0.

Theorem ct_memeq_binary : forall a b,
  Forall valid_byte a ->
  Forall valid_byte b ->
  ct_memeq a b = 0 \/ ct_memeq a b = 1.
Proof.
  intros a b Ha Hb. unfold ct_memeq.
  destruct (length a =? length b)%nat.
  - rewrite ct_is_zero_byte_spec.
    + destruct (Z.eqb (ct_xor_or_acc a b 0) 0); [right | left]; reflexivity.
    + apply ct_xor_or_acc_valid; [assumption | assumption | unfold valid_byte; lia].
  - left. reflexivity.
Qed.

Theorem ct_memeq_correct : forall a b,
  length a = length b ->
  Forall valid_byte a ->
  Forall valid_byte b ->
  (ct_memeq a b = 1 <-> a = b).
Proof.
  intros a b Hlen Ha Hb. unfold ct_memeq.
  rewrite (proj2 (Nat.eqb_eq (length a) (length b)) Hlen).
  assert (Hacc0 : valid_byte 0) by (unfold valid_byte; lia).
  rewrite ct_is_zero_byte_spec by (apply ct_xor_or_acc_valid; assumption).
  destruct (Z.eqb_spec (ct_xor_or_acc a b 0) 0) as [Hz | Hnz].
  - split; [intros _ | intros _; reflexivity].
    apply (proj1 (ct_xor_or_acc_zero_iff a b 0 Hlen Ha Hb Hacc0) Hz).
  - split; [discriminate |].
    intro Heq. exfalso. apply Hnz.
    apply (proj2 (ct_xor_or_acc_zero_iff a b 0 Hlen Ha Hb Hacc0)).
    split; [reflexivity | exact Heq].
Qed.

Definition secure_zero (buf : list Z) : list Z :=
  map (fun _ => 0) buf.

Theorem secure_zero_len : forall buf,
  length (secure_zero buf) = length buf.
Proof.
  intro buf. unfold secure_zero. apply length_map.
Qed.

Theorem secure_zero_all_zero : forall buf,
  Forall (fun b => b = 0) (secure_zero buf).
Proof.
  induction buf as [| x xs IH]; simpl.
  - constructor.
  - constructor; [reflexivity | exact IH].
Qed.

(** ** RFC 5869 HKDF-SHA-384 *)

Definition hkdf_extract (salt ikm : list Z) : list Z :=
  let s := match salt with
           | [] => repeat 0 hkdf_hash_len
           | _ => salt
           end in
  hmac_sha384 s ikm.

Theorem hkdf_extract_len_48 : forall salt ikm,
  length (hkdf_extract salt ikm) = 48%nat.
Proof.
  intros salt ikm. unfold hkdf_extract.
  apply hmac_output_len_48.
Qed.

Fixpoint hkdf_expand_blocks
  (prk info prev : list Z) (ctr remaining : nat) : list Z :=
  match remaining with
  | O => []
  | S rem' =>
      let t_i := hmac_sha384 prk (prev ++ info ++ [Z.of_nat ctr]) in
      t_i ++ hkdf_expand_blocks prk info t_i (S ctr) rem'
  end.

Lemma hkdf_expand_blocks_len : forall prk info prev ctr remaining,
  length (hkdf_expand_blocks prk info prev ctr remaining) = (remaining * 48)%nat.
Proof.
  intros prk info prev ctr remaining.
  revert prev ctr.
  induction remaining as [| rem' IH]; intros prev ctr; cbn [hkdf_expand_blocks].
  - reflexivity.
  - cbv zeta. rewrite length_app, hmac_output_len_48, IH. lia.
Qed.

Definition hkdf_expand (prk info : list Z) (L : nat) : option (list Z) :=
  if (hkdf_max_okm_len <? L)%nat then None
  else
    let n_blocks := ((L + 47) / 48)%nat in
    let raw := hkdf_expand_blocks prk info [] 1%nat n_blocks in
    Some (firstn L raw).

Definition hkdf_sha384 (salt ikm info : list Z) (L : nat) : option (list Z) :=
  hkdf_expand (hkdf_extract salt ikm) info L.

Theorem hkdf_expand_len_exact : forall prk info L,
  (L <= hkdf_max_okm_len)%nat ->
  exists okm, hkdf_expand prk info L = Some okm /\ length okm = L.
Proof.
  intros prk info L Hle.
  unfold hkdf_expand.
  rewrite (proj2 (Nat.ltb_ge hkdf_max_okm_len L) Hle).
  eexists. split; [reflexivity |].
  rewrite length_firstn, hkdf_expand_blocks_len.
  assert (Hge : (L <= ((L + 47) / 48) * 48)%nat).
  {
    pose proof (Nat.div_mod (L + 47) 48 ltac:(lia)) as Hdm.
    pose proof (Nat.mod_upper_bound (L + 47) 48 ltac:(lia)) as Hrem.
    lia.
  }
  lia.
Qed.

Theorem hkdf_expand_rejects_overflow : forall prk info L,
  (hkdf_max_okm_len < L)%nat ->
  hkdf_expand prk info L = None.
Proof.
  intros prk info L Hgt.
  unfold hkdf_expand.
  rewrite (proj2 (Nat.ltb_lt hkdf_max_okm_len L) Hgt).
  reflexivity.
Qed.

(** ** Concrete RFC 4231 HMAC-SHA-384 & RFC 5869 HKDF-SHA-384 KAT Vectors *)

Definition kat_rfc4231_tc1_key : list Z := repeat 0x0b 20.
Definition kat_rfc4231_tc1_msg : list Z :=
  [0x48; 0x69; 0x20; 0x54; 0x68; 0x65; 0x72; 0x65].
Definition kat_rfc4231_tc1_mac : list Z :=
[
  0xaf; 0xd0; 0x39; 0x44; 0xd8; 0x48; 0x95; 0x62; 0x6b; 0x08; 0x25; 0xf4;
  0xab; 0x46; 0x90; 0x7f; 0x15; 0xf9; 0xda; 0xdb; 0xe4; 0x10; 0x1e; 0xc6;
  0x82; 0xaa; 0x03; 0x4c; 0x7c; 0xeb; 0xc5; 0x9c; 0xfa; 0xea; 0x9e; 0xa9;
  0x07; 0x6e; 0xde; 0x7f; 0x4a; 0xf1; 0x52; 0xe8; 0xb2; 0xfa; 0x9c; 0xb6
].

Definition kat_rfc4231_tc2_key : list Z :=
  [0x4a; 0x65; 0x66; 0x65].
Definition kat_rfc4231_tc2_msg : list Z :=
[
  0x77; 0x68; 0x61; 0x74; 0x20; 0x64; 0x6f; 0x20; 0x79; 0x61; 0x20; 0x77;
  0x61; 0x6e; 0x74; 0x20; 0x66; 0x6f; 0x72; 0x20; 0x6e; 0x6f; 0x74; 0x68;
  0x69; 0x6e; 0x67; 0x3f
].
Definition kat_rfc4231_tc2_mac : list Z :=
[
  0xaf; 0x45; 0xd2; 0xe3; 0x76; 0x48; 0x40; 0x31; 0x61; 0x7f; 0x78; 0xd2;
  0xb5; 0x8a; 0x6b; 0x1b; 0x9c; 0x7e; 0xf4; 0x64; 0xf5; 0xa0; 0x1b; 0x47;
  0xe4; 0x2e; 0xc3; 0x73; 0x63; 0x22; 0x44; 0x5e; 0x8e; 0x22; 0x40; 0xca;
  0x5e; 0x69; 0xe2; 0xc7; 0x8b; 0x32; 0x39; 0xec; 0xfa; 0xb2; 0x16; 0x49
].

Definition kat_rfc4231_tc6_key : list Z := repeat 0xaa 131.
Definition kat_rfc4231_tc6_msg : list Z :=
[
  0x54; 0x65; 0x73; 0x74; 0x20; 0x55; 0x73; 0x69; 0x6e; 0x67; 0x20; 0x4c;
  0x61; 0x72; 0x67; 0x65; 0x72; 0x20; 0x54; 0x68; 0x61; 0x6e; 0x20; 0x42;
  0x6c; 0x6f; 0x63; 0x6b; 0x2d; 0x53; 0x69; 0x7a; 0x65; 0x20; 0x4b; 0x65;
  0x79; 0x20; 0x2d; 0x20; 0x48; 0x61; 0x73; 0x68; 0x20; 0x4b; 0x65; 0x79;
  0x20; 0x46; 0x69; 0x72; 0x73; 0x74
].
Definition kat_rfc4231_tc6_mac : list Z :=
[
  0x4e; 0xce; 0x08; 0x44; 0x85; 0x81; 0x3e; 0x90; 0x88; 0xd2; 0xc6; 0x3a;
  0x04; 0x1b; 0xc5; 0xb4; 0x4f; 0x9e; 0xf1; 0x01; 0x2a; 0x2b; 0x58; 0x8f;
  0x3c; 0xd1; 0x1f; 0x05; 0x03; 0x3a; 0xc4; 0xc6; 0x0c; 0x2e; 0xf6; 0xab;
  0x40; 0x30; 0xfe; 0x82; 0x96; 0x24; 0x8d; 0xf1; 0x63; 0xf4; 0x49; 0x52
].

Definition kat_hkdf_tc1_ikm : list Z := repeat 0x0b 22.
Definition kat_hkdf_tc1_salt : list Z :=
[
  0x00; 0x01; 0x02; 0x03; 0x04; 0x05; 0x06; 0x07; 0x08; 0x09; 0x0a; 0x0b;
  0x0c
].
Definition kat_hkdf_tc1_info : list Z :=
  [0xf0; 0xf1; 0xf2; 0xf3; 0xf4; 0xf5; 0xf6; 0xf7; 0xf8; 0xf9].
Definition kat_hkdf_tc1_prk : list Z :=
[
  0x70; 0x4b; 0x39; 0x99; 0x07; 0x79; 0xce; 0x1d; 0xc5; 0x48; 0x05; 0x2c;
  0x7d; 0xc3; 0x9f; 0x30; 0x35; 0x70; 0xdd; 0x13; 0xfb; 0x39; 0xf7; 0xac;
  0xc5; 0x64; 0x68; 0x0b; 0xef; 0x80; 0xe8; 0xde; 0xc7; 0x0e; 0xe9; 0xa7;
  0xe1; 0xf3; 0xe2; 0x93; 0xef; 0x68; 0xec; 0xeb; 0x07; 0x2a; 0x5a; 0xde
].
Definition kat_hkdf_tc1_okm : list Z :=
[
  0x9b; 0x50; 0x97; 0xa8; 0x60; 0x38; 0xb8; 0x05; 0x30; 0x90; 0x76; 0xa4;
  0x4b; 0x3a; 0x9f; 0x38; 0x06; 0x3e; 0x25; 0xb5; 0x16; 0xdc; 0xbf; 0x36;
  0x9f; 0x39; 0x4c; 0xfa; 0xb4; 0x36; 0x85; 0xf7; 0x48; 0xb6; 0x45; 0x77;
  0x63; 0xe4; 0xf0; 0x20; 0x4f; 0xc5
].

Definition kat_hkdf_tc2_ikm : list Z :=
[
  0x00; 0x01; 0x02; 0x03; 0x04; 0x05; 0x06; 0x07; 0x08; 0x09; 0x0a; 0x0b;
  0x0c; 0x0d; 0x0e; 0x0f; 0x10; 0x11; 0x12; 0x13; 0x14; 0x15; 0x16; 0x17;
  0x18; 0x19; 0x1a; 0x1b; 0x1c; 0x1d; 0x1e; 0x1f; 0x20; 0x21; 0x22; 0x23;
  0x24; 0x25; 0x26; 0x27; 0x28; 0x29; 0x2a; 0x2b; 0x2c; 0x2d; 0x2e; 0x2f;
  0x30; 0x31; 0x32; 0x33; 0x34; 0x35; 0x36; 0x37; 0x38; 0x39; 0x3a; 0x3b;
  0x3c; 0x3d; 0x3e; 0x3f; 0x40; 0x41; 0x42; 0x43; 0x44; 0x45; 0x46; 0x47;
  0x48; 0x49; 0x4a; 0x4b; 0x4c; 0x4d; 0x4e; 0x4f
].
Definition kat_hkdf_tc2_salt : list Z :=
[
  0x60; 0x61; 0x62; 0x63; 0x64; 0x65; 0x66; 0x67; 0x68; 0x69; 0x6a; 0x6b;
  0x6c; 0x6d; 0x6e; 0x6f; 0x70; 0x71; 0x72; 0x73; 0x74; 0x75; 0x76; 0x77;
  0x78; 0x79; 0x7a; 0x7b; 0x7c; 0x7d; 0x7e; 0x7f; 0x80; 0x81; 0x82; 0x83;
  0x84; 0x85; 0x86; 0x87; 0x88; 0x89; 0x8a; 0x8b; 0x8c; 0x8d; 0x8e; 0x8f;
  0x90; 0x91; 0x92; 0x93; 0x94; 0x95; 0x96; 0x97; 0x98; 0x99; 0x9a; 0x9b;
  0x9c; 0x9d; 0x9e; 0x9f; 0xa0; 0xa1; 0xa2; 0xa3; 0xa4; 0xa5; 0xa6; 0xa7;
  0xa8; 0xa9; 0xaa; 0xab; 0xac; 0xad; 0xae; 0xaf
].
Definition kat_hkdf_tc2_info : list Z :=
[
  0xb0; 0xb1; 0xb2; 0xb3; 0xb4; 0xb5; 0xb6; 0xb7; 0xb8; 0xb9; 0xba; 0xbb;
  0xbc; 0xbd; 0xbe; 0xbf; 0xc0; 0xc1; 0xc2; 0xc3; 0xc4; 0xc5; 0xc6; 0xc7;
  0xc8; 0xc9; 0xca; 0xcb; 0xcc; 0xcd; 0xce; 0xcf; 0xd0; 0xd1; 0xd2; 0xd3;
  0xd4; 0xd5; 0xd6; 0xd7; 0xd8; 0xd9; 0xda; 0xdb; 0xdc; 0xdd; 0xde; 0xdf;
  0xe0; 0xe1; 0xe2; 0xe3; 0xe4; 0xe5; 0xe6; 0xe7; 0xe8; 0xe9; 0xea; 0xeb;
  0xec; 0xed; 0xee; 0xef; 0xf0; 0xf1; 0xf2; 0xf3; 0xf4; 0xf5; 0xf6; 0xf7;
  0xf8; 0xf9; 0xfa; 0xfb; 0xfc; 0xfd; 0xfe; 0xff
].
Definition kat_hkdf_tc2_prk : list Z :=
[
  0xb3; 0x19; 0xf6; 0x83; 0x1d; 0xff; 0x93; 0x14; 0xef; 0xb6; 0x43; 0xba;
  0xa2; 0x92; 0x63; 0xb3; 0x0e; 0x4a; 0x8d; 0x77; 0x9f; 0xe3; 0x1e; 0x9c;
  0x90; 0x1e; 0xfd; 0x7d; 0xe7; 0x37; 0xc8; 0x5b; 0x62; 0xe6; 0x76; 0xd4;
  0xdc; 0x87; 0xb0; 0x89; 0x5c; 0x6a; 0x7d; 0xc9; 0x7b; 0x52; 0xce; 0xbb
].
Definition kat_hkdf_tc2_okm : list Z :=
[
  0x48; 0x4c; 0xa0; 0x52; 0xb8; 0xcc; 0x72; 0x4f; 0xd1; 0xc4; 0xec; 0x64;
  0xd5; 0x7b; 0x4e; 0x81; 0x8c; 0x7e; 0x25; 0xa8; 0xe0; 0xf4; 0x56; 0x9e;
  0xd7; 0x2a; 0x6a; 0x05; 0xfe; 0x06; 0x49; 0xee; 0xbf; 0x69; 0xf8; 0xd5;
  0xc8; 0x32; 0x85; 0x6b; 0xf4; 0xe4; 0xfb; 0xc1; 0x79; 0x67; 0xd5; 0x49;
  0x75; 0x32; 0x4a; 0x94; 0x98; 0x7f; 0x7f; 0x41; 0x83; 0x58; 0x17; 0xd8;
  0x99; 0x4f; 0xdb; 0xd6; 0xf4; 0xc0; 0x9c; 0x55; 0x00; 0xdc; 0xa2; 0x4a;
  0x56; 0x22; 0x2f; 0xea; 0x53; 0xd8; 0x96; 0x7a; 0x8b; 0x2e
].

Definition kat_hkdf_tc3_ikm : list Z := repeat 0x0b 22.
Definition kat_hkdf_tc3_salt : list Z := [].
Definition kat_hkdf_tc3_info : list Z := [].
Definition kat_hkdf_tc3_prk : list Z :=
[
  0x10; 0xe4; 0x0c; 0xf0; 0x72; 0xa4; 0xc5; 0x62; 0x6e; 0x43; 0xdd; 0x22;
  0xc1; 0xcf; 0x72; 0x7d; 0x4b; 0xb1; 0x40; 0x97; 0x5c; 0x9a; 0xd0; 0xcb;
  0xc8; 0xe4; 0x5b; 0x40; 0x06; 0x8f; 0x8f; 0x0b; 0xa5; 0x7c; 0xdb; 0x59;
  0x8a; 0xf9; 0xdf; 0xa6; 0x96; 0x3a; 0x96; 0x89; 0x9a; 0xf0; 0x47; 0xe5
].
Definition kat_hkdf_tc3_okm : list Z :=
[
  0xc8; 0xc9; 0x6e; 0x71; 0x0f; 0x89; 0xb0; 0xd7; 0x99; 0x0b; 0xca; 0x68;
  0xbc; 0xde; 0xc8; 0xcf; 0x85; 0x40; 0x62; 0xe5; 0x4c; 0x73; 0xa7; 0xab;
  0xc7; 0x43; 0xfa; 0xde; 0x9b; 0x24; 0x2d; 0xaa; 0xcc; 0x1c; 0xea; 0x56;
  0x70; 0x41; 0x5b; 0x52; 0x84; 0x9c
].

Theorem hmac_sha384_rfc4231_tc1_kat :
  hmac_sha384 kat_rfc4231_tc1_key kat_rfc4231_tc1_msg = kat_rfc4231_tc1_mac.
Proof.
  vm_compute. reflexivity.
Qed.

Theorem hmac_sha384_rfc4231_tc2_kat :
  hmac_sha384 kat_rfc4231_tc2_key kat_rfc4231_tc2_msg = kat_rfc4231_tc2_mac.
Proof.
  vm_compute. reflexivity.
Qed.

Theorem hmac_sha384_rfc4231_tc6_long_key_kat :
  hmac_sha384 kat_rfc4231_tc6_key kat_rfc4231_tc6_msg = kat_rfc4231_tc6_mac.
Proof.
  vm_compute. reflexivity.
Qed.

Theorem hkdf_sha384_tc1_kat :
  hkdf_extract kat_hkdf_tc1_salt kat_hkdf_tc1_ikm = kat_hkdf_tc1_prk /\
  hkdf_sha384 kat_hkdf_tc1_salt kat_hkdf_tc1_ikm kat_hkdf_tc1_info 42%nat =
    Some kat_hkdf_tc1_okm.
Proof.
  split; vm_compute; reflexivity.
Qed.

Theorem hkdf_sha384_tc2_multiblock_kat :
  hkdf_extract kat_hkdf_tc2_salt kat_hkdf_tc2_ikm = kat_hkdf_tc2_prk /\
  hkdf_sha384 kat_hkdf_tc2_salt kat_hkdf_tc2_ikm kat_hkdf_tc2_info 82%nat =
    Some kat_hkdf_tc2_okm.
Proof.
  split; vm_compute; reflexivity.
Qed.

Theorem hkdf_sha384_tc3_empty_salt_info_kat :
  hkdf_extract kat_hkdf_tc3_salt kat_hkdf_tc3_ikm = kat_hkdf_tc3_prk /\
  hkdf_sha384 kat_hkdf_tc3_salt kat_hkdf_tc3_ikm kat_hkdf_tc3_info 42%nat =
    Some kat_hkdf_tc3_okm.
Proof.
  split; vm_compute; reflexivity.
Qed.
