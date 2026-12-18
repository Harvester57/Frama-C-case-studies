(** * Exhaustive Print Assumptions Audit for Mlkem1024Verified
 *
 * Every theorem below must report "Closed under the global context"
 * (zero Admitted, zero custom axioms, zero classical/extensionality axioms).
 *)

From Mlkem1024Verified Require Import
  MlkemField MlkemNtt MlkemCodec MlkemSpec NegativeWitnesses.

(* MlkemField: primality, primitive 256th root, Montgomery, Barrett, freeze, Compress/Decompress *)
Print Assumptions q_prime.
Print Assumptions zeta_pow_128_neg_one.
Print Assumptions zeta_order_256.
Print Assumptions mont_reduce_mod_q.
Print Assumptions mont_reduce_bound.
Print Assumptions barrett_reduce_mod_q.
Print Assumptions barrett_reduce_bound.
Print Assumptions freeze_canonical.
Print Assumptions compress_ct_eq_spec.
Print Assumptions compress_decompress_error_bound.

(* MlkemNtt: twiddle tables, linearity, bijectivity, universal convolution, C int16 bounds *)
Print Assumptions zetas_std_spec.
Print Assumptions zetas_mont_spec.
Print Assumptions ntt_add_linear.
Print Assumptions invntt_ntt_id.
Print Assumptions ntt_invntt_id.
Print Assumptions ntt_mul_homomorphism.
Print Assumptions ntt_c_bounds_no_int16_overflow.
Print Assumptions ntt_mont_equiv_ntt.
Print Assumptions invntt_mont_equiv_invntt.

(* MlkemCodec: ByteEncode/ByteDecode round-trips, strict 12-bit check, CBD2, SampleNTT *)
Print Assumptions byte_decode_encode_id.
Print Assumptions byte_encode_decode_id.
Print Assumptions byte_decode_12_strict_iff.
Print Assumptions cbd2_coeff_bound.
Print Assumptions sample_ntt_coeff_bound.

(* MlkemSpec: CT primitives, K-PKE bounded-noise, FO decaps, Section 7 checks, NIST ACVP KATs *)
Print Assumptions ct_memeq_correct.
Print Assumptions ct_cmov_correct.
Print Assumptions secure_zero_all_zero.
Print Assumptions kpke_decrypt_encrypt_correct.
Print Assumptions mlkem1024_decaps_valid_ct.
Print Assumptions mlkem1024_decaps_implicit_reject.
Print Assumptions mlkem1024_check_ek_rejects_noncanonical.
Print Assumptions mlkem1024_check_dk_rejects_bad_hash.
Print Assumptions mlkem1024_acvp_keygen_kat.
Print Assumptions mlkem1024_acvp_encap_kat.
Print Assumptions mlkem1024_acvp_decap_valid_kat.
Print Assumptions mlkem1024_acvp_decap_implicit_reject_kat.

(* NegativeWitnesses: 8 concrete single-defect refutation witnesses *)
Print Assumptions negative_witness_corrupted_zeta.
Print Assumptions negative_witness_dropped_invntt_scale.
Print Assumptions negative_witness_dropped_compress_bias.
Print Assumptions negative_witness_missing_k4_domain_byte.
Print Assumptions negative_witness_noncanonical_ek_coeff.
Print Assumptions negative_witness_bad_dk_hash.
Print Assumptions negative_witness_broken_fo_implicit_reject.
Print Assumptions negative_witness_flipped_ct_cmov.
