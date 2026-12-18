(** * Concrete Negative-Witness Theorems for CNSA 2.0 SHA-3 / SHAKE / SHA-384 / HMAC / HKDF
 *
 * Track B (Rocq 9.2, zero axioms, zero Admitted, zero classical logic).
 *
 * Demonstrates via concrete counterexamples that each cryptographic constant,
 * domain separator, padding bit, counter, and comparison loop bound is genuinely
 * load-bearing:
 *   1. negative_witness_keccak_bad_rc          : corrupting RC[0] changes sha3_256("abc")
 *   2. negative_witness_keccak_bad_rho         : corrupting RHO[0] changes sha3_256("abc")
 *   3. negative_witness_sha3_shake_domain_swap : swapping 0x06 -> 0x1F changes sha3_256("abc")
 *   4. negative_witness_keccak_dropped_pad_end : dropping 0x80 pad end byte changes sha3_256("abc")
 *   5. negative_witness_sha384_bad_k           : corrupting SHA-384 K[0] changes sha384_hash("abc")
 *   6. negative_witness_hmac_ipad_eq_opad      : setting opad == ipad collapses HMAC-SHA-384
 *   7. negative_witness_hkdf_counter_zero      : starting HKDF counter at 0 changes OKM
 *   8. negative_witness_broken_ct_memeq        : skipping last byte in ct_memeq accepts unequal tags
 *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From compcert.lib Require Import Integers.
From Sha3KdfVerified Require Import KeccakSpec Sha384Spec HmacHkdfSpec.
Import ListNotations.

Open Scope Z_scope.

(** ** Decidable Equality Helpers for Compact Proof Terms *)

Fixpoint list_Z_eqb (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => andb (Z.eqb x y) (list_Z_eqb xs ys)
  | _, _ => false
  end.

Lemma list_Z_eqb_refl : forall l, list_Z_eqb l l = true.
Proof.
  induction l as [| x xs IH]; simpl.
  - reflexivity.
  - rewrite Z.eqb_refl, IH. reflexivity.
Qed.

Definition opt_list_Z_eqb (a b : option (list Z)) : bool :=
  match a, b with
  | None, None => true
  | Some xs, Some ys => list_Z_eqb xs ys
  | _, _ => false
  end.

Lemma opt_list_Z_eqb_refl : forall o, opt_list_Z_eqb o o = true.
Proof.
  intros [xs |]; simpl; [apply list_Z_eqb_refl | reflexivity].
Qed.

Definition witness_abc : list Z := [0x61; 0x62; 0x63].

(** ** 1. Corrupted Keccak Round Constant (RC[0]: 0x01 -> 0x03) *)

Definition keccak_rc_bad : list Int64.int :=
  match keccak_rc with
  | rc0 :: rest => Int64.xor rc0 (Int64.repr 2) :: rest
  | [] => []
  end.

Definition sha3_256_bad_rc (msg : list Z) : list Z :=
  keccak_sponge_with (keccak_f1600_with keccak_rc_bad keccak_rho)
    136%nat sha3_domain_sep keccak_pad_end_byte msg 32%nat.

Theorem negative_witness_keccak_bad_rc :
  sha3_256_bad_rc witness_abc <> sha3_256 witness_abc.
Proof.
  intro H.
  assert (Hne : list_Z_eqb (sha3_256_bad_rc witness_abc) (sha3_256 witness_abc) = false)
    by (vm_compute; reflexivity).
  rewrite H, list_Z_eqb_refl in Hne. discriminate.
Qed.

(** ** 2. Corrupted Keccak Rho Offset (RHO[0]: 1 -> 2) *)

Definition keccak_rho_bad : list nat :=
  match keccak_rho with
  | _ :: rest => 2%nat :: rest
  | [] => []
  end.

Definition sha3_256_bad_rho (msg : list Z) : list Z :=
  keccak_sponge_with (keccak_f1600_with keccak_rc keccak_rho_bad)
    136%nat sha3_domain_sep keccak_pad_end_byte msg 32%nat.

Theorem negative_witness_keccak_bad_rho :
  sha3_256_bad_rho witness_abc <> sha3_256 witness_abc.
Proof.
  intro H.
  assert (Hne : list_Z_eqb (sha3_256_bad_rho witness_abc) (sha3_256 witness_abc) = false)
    by (vm_compute; reflexivity).
  rewrite H, list_Z_eqb_refl in Hne. discriminate.
Qed.

(** ** 3. SHA-3 vs. SHAKE Domain Separator Swap (0x06 -> 0x1F) *)

Definition sha3_256_shake_ds (msg : list Z) : list Z :=
  keccak_sponge 136%nat shake_domain_sep msg 32%nat.

Theorem negative_witness_sha3_shake_domain_swap :
  sha3_256_shake_ds witness_abc <> sha3_256 witness_abc.
Proof.
  intro H.
  assert (Hne : list_Z_eqb (sha3_256_shake_ds witness_abc) (sha3_256 witness_abc) = false)
    by (vm_compute; reflexivity).
  rewrite H, list_Z_eqb_refl in Hne. discriminate.
Qed.

(** ** 4. Dropped Keccak pad10*1 End Bit (0x80 -> 0x00) *)

Definition sha3_256_dropped_pad_end (msg : list Z) : list Z :=
  keccak_sponge_with keccak_f1600
    136%nat sha3_domain_sep 0 msg 32%nat.

Theorem negative_witness_keccak_dropped_pad_end :
  sha3_256_dropped_pad_end witness_abc <> sha3_256 witness_abc.
Proof.
  intro H.
  assert (Hne : list_Z_eqb (sha3_256_dropped_pad_end witness_abc) (sha3_256 witness_abc) = false)
    by (vm_compute; reflexivity).
  rewrite H, list_Z_eqb_refl in Hne. discriminate.
Qed.

(** ** 5. Corrupted SHA-384 Round Constant K[0] *)

Definition sha384_k_bad : list Int64.int :=
  match sha384_k with
  | k0 :: rest => Int64.xor k0 Int64.one :: rest
  | [] => []
  end.

Definition sha384_hash_bad_k (msg : list Z) : list Z :=
  sha384_hash_with sha384_k_bad msg.

Theorem negative_witness_sha384_bad_k :
  sha384_hash_bad_k witness_abc <> sha384_hash witness_abc.
Proof.
  intro H.
  assert (Hne : list_Z_eqb (sha384_hash_bad_k witness_abc) (sha384_hash witness_abc) = false)
    by (vm_compute; reflexivity).
  rewrite H, list_Z_eqb_refl in Hne. discriminate.
Qed.

(** ** 6. HMAC Inner/Outer Pad Collapse (opad == ipad) *)

Definition hmac_sha384_ipad_eq_opad (key msg : list Z) : list Z :=
  let k0 := hmac_key_norm key in
  let ipad_key := hmac_xor_pad hmac_ipad k0 in
  sha384_hash (ipad_key ++ sha384_hash (ipad_key ++ msg)).

Theorem negative_witness_hmac_ipad_eq_opad :
  hmac_sha384_ipad_eq_opad kat_rfc4231_tc1_key kat_rfc4231_tc1_msg <>
  hmac_sha384 kat_rfc4231_tc1_key kat_rfc4231_tc1_msg.
Proof.
  intro H.
  assert (Hne : list_Z_eqb
                  (hmac_sha384_ipad_eq_opad kat_rfc4231_tc1_key kat_rfc4231_tc1_msg)
                  (hmac_sha384 kat_rfc4231_tc1_key kat_rfc4231_tc1_msg) = false)
    by (vm_compute; reflexivity).
  rewrite H, list_Z_eqb_refl in Hne. discriminate.
Qed.

(** ** 7. HKDF-Expand Counter Starting at 0 Instead of 1 *)

Definition hkdf_expand_counter_zero (prk info : list Z) (L : nat) : option (list Z) :=
  if (hkdf_max_okm_len <? L)%nat then None
  else
    let n_blocks := ((L + 47) / 48)%nat in
    let raw := hkdf_expand_blocks prk info [] 0%nat n_blocks in
    Some (firstn L raw).

Theorem negative_witness_hkdf_counter_zero :
  hkdf_expand_counter_zero kat_hkdf_tc1_prk kat_hkdf_tc1_info 42%nat <>
  hkdf_expand kat_hkdf_tc1_prk kat_hkdf_tc1_info 42%nat.
Proof.
  intro H.
  assert (Hne : opt_list_Z_eqb
                  (hkdf_expand_counter_zero kat_hkdf_tc1_prk kat_hkdf_tc1_info 42%nat)
                  (hkdf_expand kat_hkdf_tc1_prk kat_hkdf_tc1_info 42%nat) = false)
    by (vm_compute; reflexivity).
  rewrite H, opt_list_Z_eqb_refl in Hne. discriminate.
Qed.

(** ** 8. Broken Constant-Time Comparison Skipping the Final Byte *)

Definition ct_memeq_skip_last (a b : list Z) : Z :=
  if (length a =? length b)%nat then
    ct_is_zero_byte (ct_xor_or_acc (removelast a) (removelast b) 0)
  else 0.

Theorem negative_witness_broken_ct_memeq :
  let tag1 := [0x01; 0x02; 0x03; 0x04] in
  let tag2 := [0x01; 0x02; 0x03; 0x05] in
  ct_memeq_skip_last tag1 tag2 = 1 /\
  ct_memeq tag1 tag2 = 0 /\
  tag1 <> tag2.
Proof.
  cbv zeta.
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  discriminate.
Qed.
