(** * Concrete Negative-Witness Refutation Theorems for Mldsa87Verified
 *
 * Track B: Rocq 9.2 (Stdlib + Sha3KdfVerified.KeccakSpec).
 * Zero admitted proofs, zero custom axioms, closed under the global context.
 *
 * Demonstrates constructively that 10 single-defect mutations or malformed
 * inputs for FIPS 204 ML-DSA-87 violate their algebraic, codec, or KAT specs:
 *   1.  negative_witness_corrupted_qinv
 *   2.  negative_witness_corrupted_zeta
 *   3.  negative_witness_decompose_corner
 *   4.  negative_witness_dropped_power2round_bias
 *   5.  negative_witness_nonstrict_hint
 *   6.  negative_witness_wrong_kl_domain
 *   7.  negative_witness_oversized_z_norm
 *   8.  negative_witness_corrupted_pure_prefix
 *   9.  negative_witness_bad_eta2_code
 *   10. negative_witness_acvp_sigver_bad_hint
 *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From Sha3KdfVerified Require Import KeccakSpec.
From Mldsa87Verified Require Import MldsaField MldsaNtt MldsaCodec MldsaSpec.
Import ListNotations.

Open Scope Z_scope.

(* 1. Corrupted qinv_u32 (58728449 -> 58728450) breaks Montgomery congruence *)

Definition mont_reduce_corrupted_qinv (a : Z) : Z :=
  let u := (a * (qinv_u32 + 1)) mod 4294967296 in
  let t := if Z.leb 2147483648 u then u - 4294967296 else u in
  (a - t * mldsa_q) / 4294967296.

Theorem negative_witness_corrupted_qinv :
  (mont_reduce_corrupted_qinv 1 * 4294967296 - 1) mod 8380417 <> 0.
Proof. vm_compute; discriminate. Qed.

(* 2. Corrupted zeta table entry [1] (4808194 -> 4808193) breaks NTT invertibility *)

Definition zetas_std_corrupted : list Z :=
  match zetas_std with
  | z0 :: _ :: tl => z0 :: 4808193 :: tl
  | _ => zetas_std
  end.

Fixpoint ntt_rec_with (zs : list Z) (depth : nat) (idx : nat) (p : list Z) : list Z :=
  match depth with
  | O => poly_mod_q p
  | S d =>
    let L := Nat.pow 2 d in
    let w := nth idx zs 0 in
    ntt_rec_with zs d (2 * idx) (split_plus L w p) ++
    ntt_rec_with zs d (2 * idx + 1) (split_minus L w p)
  end.

Definition ntt_corrupted_zeta (p : list Z) : list Z :=
  ntt_rec_with zetas_std_corrupted 8%nat 1%nat p.

Definition witness_poly_e128 : list Z :=
  repeat 0 128%nat ++ [1] ++ repeat 0 127%nat.

Theorem negative_witness_corrupted_zeta :
  invntt (ntt_corrupted_zeta witness_poly_e128) <> poly_mod_q witness_poly_e128.
Proof. vm_compute; discriminate. Qed.

(* 3. Dropping the Decompose corner case (r - r0 = q - 1) fails at r = q - 1 *)

Definition decompose_no_corner (r : Z) : Z * Z :=
  let rp := r mod mldsa_q in
  let r0 := mod_pm rp decompose_alpha in
  ((rp - r0) / decompose_alpha, r0).

Theorem negative_witness_decompose_corner :
  decompose_no_corner 8380416 <> decompose_spec 8380416 /\
  decompose_spec 8380416 = (0, -1).
Proof. split; vm_compute; [discriminate | reflexivity]. Qed.

(* 4. Dropping the +power2round_half - 1 rounding bias breaks Power2Round *)

Definition power2round_no_bias (r : Z) : Z * Z :=
  let r1 := r / 8192 in
  (r1, r - r1 * 8192).

Theorem negative_witness_dropped_power2round_bias :
  power2round_no_bias 4097 <> power2round_spec 4097.
Proof. vm_compute; discriminate. Qed.

(* 5. Non-strictly-increasing hint indices [5; 5] are rejected by unpack_hint *)

Definition bad_hint_nonstrict : list Z :=
  [5; 5] ++ repeat 0 73%nat ++ repeat 2 8%nat.

Theorem negative_witness_nonstrict_hint :
  unpack_hint bad_hint_nonstrict = None /\
  length bad_hint_nonstrict = 83%nat.
Proof. split; vm_compute; reflexivity. Qed.

(* 6. Wrong (k, l) keygen domain separation bytes ([6; 5] vs [8; 7]) diverge in KeyGen *)

Theorem negative_witness_wrong_kl_domain :
  keygen_internal_with_kl 6 5 acvp_keygen_tc51_xi <>
  keygen_internal acvp_keygen_tc51_xi.
Proof.
  rewrite mldsa87_acvp_keygen_kat. vm_compute; discriminate.
Qed.

(* 7. Oversized z norm boundary |z_0| = gamma1 - beta = 524168 rejected by verify_internal_mu *)

Definition boundary_oversized_z_sig : list Z :=
  firstn 64 acvp_sigver_valid_tc154_sig ++
  [0x78; 0x00; Z.lor (Z.land (nth 66 acvp_sigver_valid_tc154_sig 0) 0xF0) 0x00] ++
  skipn 67 acvp_sigver_valid_tc154_sig.

Theorem negative_witness_oversized_z_norm :
  verify_internal_mu acvp_sigver_valid_tc154_pk acvp_sigver_valid_tc154_mu boundary_oversized_z_sig = false /\
  match sig_decode boundary_oversized_z_sig with
  | Some (_, z, _) => Z.eqb (inf_norm_vec_signed z) (mldsa_gamma1 - mldsa_beta)
  | None => false
  end = true.
Proof. split; vm_compute; reflexivity. Qed.

(* 8. Corrupted pure-mode domain prefix (0x01 instead of 0x00) rejected by verification *)

Theorem negative_witness_corrupted_pure_prefix :
  verify_pure acvp_sigver_valid_tc63_pk acvp_sigver_valid_tc63_msg acvp_sigver_valid_tc63_ctx acvp_sigver_valid_tc63_sig = true /\
  match compute_mu_pure_with_prefix 1 (shake256 acvp_sigver_valid_tc63_pk 64%nat)
                                    acvp_sigver_valid_tc63_msg acvp_sigver_valid_tc63_ctx with
  | Some bad_mu => verify_internal_mu acvp_sigver_valid_tc63_pk bad_mu acvp_sigver_valid_tc63_sig
  | None => true
  end = false.
Proof.
  split; [exact mldsa87_acvp_sigver_pure_valid_kat | vm_compute; reflexivity].
Qed.

(* 9. Invalid 3-bit eta=2 code 5 (> 2*eta = 4) rejected by unpack_eta2_strict *)

Definition bad_eta2_bytes : list Z :=
  5 :: repeat 0 95%nat.

Theorem negative_witness_bad_eta2_code :
  unpack_eta2_strict bad_eta2_bytes = None /\
  nth 0 (unpack_eta2_raw bad_eta2_bytes) 0 = 5.
Proof. split; vm_compute; reflexivity. Qed.

(* 10. Official NIST ACVP malformed hint signature (tc162) rejected by verify_internal_mu and sig_decode *)

Theorem negative_witness_acvp_sigver_bad_hint :
  verify_internal_mu acvp_sigver_invalid_tc152_pk acvp_sigver_invalid_tc152_mu acvp_sigver_invalid_tc162_sig = false /\
  sig_decode acvp_sigver_invalid_tc162_sig = None.
Proof. split; vm_compute; reflexivity. Qed.
