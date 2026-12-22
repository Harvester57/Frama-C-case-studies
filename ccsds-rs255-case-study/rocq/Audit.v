(** * Exhaustive Print Assumptions Audit for CcsdsRs255Verified
 *
 * Every theorem below must report "Closed under the global context"
 * (zero Admitted, zero custom axioms, zero classical/extensionality axioms).
 *)

From CcsdsRs255Verified Require Import
  CcsdsGf256 CcsdsRsPoly CcsdsRsDecode CcsdsFrameSpec NegativeWitnesses.

Print Assumptions gf_add_comm.
Print Assumptions gf_add_assoc.
Print Assumptions gf_add_cancel.
Print Assumptions gf_mul_comm.
Print Assumptions gf_mul_assoc.
Print Assumptions gf_mul_distrib_l.
Print Assumptions gf_mul_distrib_r.
Print Assumptions gf_inv_bound.
Print Assumptions gf_inv_0.
Print Assumptions gf_mul_inv_r.
Print Assumptions gf_inv_eq_pow254.
Print Assumptions gf_inv_involutive.
Print Assumptions gf_alpha_order_255.
Print Assumptions gf_beta_order_255.
Print Assumptions gf_gamma_order_85.
Print Assumptions dual_basis_trace_orthogonal.
Print Assumptions conv_to_dual_eq_trace.
Print Assumptions dual_to_conv_conv_to_dual_id.
Print Assumptions conv_to_dual_dual_to_conv_id.
Print Assumptions rs_gen_poly_palindromic.
Print Assumptions rs_gen_poly_roots.
Print Assumptions rs_encode_zero_syndromes.
Print Assumptions rs_encode_conv_valid_codeword.
Print Assumptions rs_dual_encode_equiv.
Print Assumptions rs_min_distance_33.
Print Assumptions rs_bounded_distance_unique.
Print Assumptions rs_decode_zero_errors.
Print Assumptions rs_decode_sound_le_16.
Print Assumptions rs_decode_single_error.
Print Assumptions kat_rs_conv_encode_ramp.
Print Assumptions kat_rs_dual_encode_ramp.
Print Assumptions kat_rs_decode_16_scattered.
Print Assumptions kat_rs_decode_16_burst.
Print Assumptions kat_rs_decode_dual_16_scattered.
Print Assumptions kat_rs_decode_17_err_reject.
Print Assumptions kat_rs_shortened_q32_dual_16err.
Print Assumptions kat_rs_interleaved_i5_80byte_burst.
Print Assumptions crc16_check_value_29b1.
Print Assumptions crc16_detects_single_bit_error.
Print Assumptions prng_table_10_1_first8.
Print Assumptions prng_period_255.
Print Assumptions derandomize_involutive.
Print Assumptions spp_hdr_roundtrip.
Print Assumptions tm_frame_roundtrip.
Print Assumptions cadu_e2e_16_error_recovery.
Print Assumptions negative_witness_wrong_gf_poly_0x11b.
Print Assumptions negative_witness_wrong_dual_basis_col.
Print Assumptions negative_witness_wrong_gen_poly_coeff.
Print Assumptions negative_witness_wrong_forney_fcr.
Print Assumptions negative_witness_17_errors_rejected.
Print Assumptions negative_witness_wrong_crc16_init.
Print Assumptions negative_witness_wrong_prng_tap.
Print Assumptions negative_witness_nonzero_spp_version_rejected.
Print Assumptions negative_witness_corrupted_asm_rejected.
Print Assumptions negative_witness_corrupted_fecf_rejected.
Print Assumptions negative_witness_nonzero_tm_version_cadu_rx_rejected.
Print Assumptions negative_witness_bm_el_gt_16_rejected.
