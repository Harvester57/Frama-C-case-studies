(** * Exhaustive Print Assumptions Audit for Mldsa87Verified
 *
 * Every theorem below must report "Closed under the global context"
 * (zero Admitted, zero custom axioms, zero classical/extensionality axioms).
 *)

From Mldsa87Verified Require Import
  MldsaField MldsaNtt MldsaCodec MldsaSpec NegativeWitnesses.

(* MldsaField: locked parameters, primality, primitive 512th root, Montgomery,
   reduce32, freeze, Power2Round, Decompose, MakeHint/UseHint, HighBits stability (15 theorems) *)
Print Assumptions mldsa87_params_spec.
Print Assumptions q_prime.
Print Assumptions zeta_pow_256_neg_one.
Print Assumptions zeta_order_512.
Print Assumptions mont_reduce_mod_q.
Print Assumptions mont_reduce_bound.
Print Assumptions reduce32_mod_q.
Print Assumptions reduce32_bound.
Print Assumptions freeze_canonical.
Print Assumptions power2round_ct_eq_spec.
Print Assumptions power2round_reconstruct.
Print Assumptions decompose_ct_eq_spec.
Print Assumptions decompose_reconstruct.
Print Assumptions make_hint_use_hint_correct.
Print Assumptions highbits_add_small_eq.

(* MldsaNtt: twiddle tables, linearity, bijectivity, universal convolution,
   C int32 bounds, Montgomery NTT/InvNTT/MultiplyNTT equivalences (10 theorems) *)
Print Assumptions zetas_std_spec.
Print Assumptions zetas_mont_spec.
Print Assumptions ntt_add_linear.
Print Assumptions invntt_ntt_id.
Print Assumptions ntt_invntt_id.
Print Assumptions ntt_mul_homomorphism.
Print Assumptions ntt_c_bounds_no_int32_overflow.
Print Assumptions ntt_mont_equiv_ntt.
Print Assumptions multiply_ntts_mont_equiv.
Print Assumptions invntt_mont_equiv_invntt.

(* MldsaCodec: 6 codecs round-trips + strict checks + 4 sampler bounds (18 theorems) *)
Print Assumptions unpack_pack_t1_id.
Print Assumptions pack_unpack_t1_id.
Print Assumptions unpack_pack_t0_id.
Print Assumptions pack_unpack_t0_id.
Print Assumptions unpack_pack_eta2_id.
Print Assumptions unpack_eta2_strict_iff.
Print Assumptions pack_unpack_eta2_id.
Print Assumptions unpack_pack_w1_id.
Print Assumptions pack_unpack_w1_id.
Print Assumptions unpack_pack_z20_id.
Print Assumptions pack_unpack_z20_id.
Print Assumptions unpack_pack_hint_id.
Print Assumptions pack_unpack_hint_id.
Print Assumptions unpack_hint_strict_valid.
Print Assumptions rej_ntt_poly_bound.
Print Assumptions rej_bounded_poly_bound.
Print Assumptions expand_mask_poly_bound.
Print Assumptions sample_in_ball_weight_tau.

(* MldsaSpec: CT compare, sk codec round-trip, universal verification & end-to-end
   KeyGen->Sign->Verify soundness, rejection theorems, and 6 NIST ACVP KATs (15 theorems) *)
Print Assumptions ct_memeq_correct.
Print Assumptions sk_decode_encode_id.
Print Assumptions mldsa87_verify_accepts_valid_sig.
Print Assumptions mldsa87_keygen_sign_verify_sound.
Print Assumptions mldsa87_keygen_sign_pure_verify_pure_sound.
Print Assumptions mldsa87_verify_rejects_oversized_z.
Print Assumptions mldsa87_verify_rejects_bad_hint.
Print Assumptions mldsa87_verify_rejects_oversized_ctx.
Print Assumptions mldsa87_verify_rejects_wrong_ctilde.
Print Assumptions mldsa87_acvp_keygen_kat.
Print Assumptions mldsa87_acvp_siggen_hedged_kat.
Print Assumptions mldsa87_acvp_sigver_valid_kat.
Print Assumptions mldsa87_acvp_sigver_invalid_kat.
Print Assumptions mldsa87_acvp_siggen_det_multirej_kat.
Print Assumptions mldsa87_acvp_sigver_pure_valid_kat.

(* NegativeWitnesses: 10 concrete single-defect refutation witnesses *)
Print Assumptions negative_witness_corrupted_qinv.
Print Assumptions negative_witness_corrupted_zeta.
Print Assumptions negative_witness_decompose_corner.
Print Assumptions negative_witness_dropped_power2round_bias.
Print Assumptions negative_witness_nonstrict_hint.
Print Assumptions negative_witness_wrong_kl_domain.
Print Assumptions negative_witness_oversized_z_norm.
Print Assumptions negative_witness_corrupted_pure_prefix.
Print Assumptions negative_witness_bad_eta2_code.
Print Assumptions negative_witness_acvp_sigver_bad_hint.
