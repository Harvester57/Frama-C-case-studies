(** * Exhaustive Print Assumptions Audit for Aes256GcmVerified
 *
 * Every theorem below must report "Closed under the global context"
 * (zero Admitted, zero custom axioms, zero classical/extensionality axioms).
 *)

From Aes256GcmVerified Require Import
  Gf256 Aes256Spec Gf128Ghash Aes256GcmSpec NegativeWitnesses.

(* Gf256.v: GF(2^8) field laws, MDS invertibility, S-box bijection, Rcon *)
Print Assumptions gf_add_comm.
Print Assumptions gf_add_assoc.
Print Assumptions gf_add_cancel.
Print Assumptions gf_mul_comm.
Print Assumptions gf_mul_assoc.
Print Assumptions gf_mul_distrib_l.
Print Assumptions gf_mul_distrib_r.
Print Assumptions gf_mul_inv_r.
Print Assumptions gf_inv_involutive.
Print Assumptions inv_mix_word_mix_word_id.
Print Assumptions mix_word_inv_mix_word_id.
Print Assumptions sbox_eq_alg.
Print Assumptions inv_sbox_eq_alg.
Print Assumptions inv_sbox_sbox_id.
Print Assumptions sbox_inv_sbox_id.
Print Assumptions aes256_rcon7_powers.

(* Aes256Spec.v: Universal 14-round AES-256 invertibility + NIST KATs *)
Print Assumptions aes256_decrypt_encrypt_id.
Print Assumptions aes256_encrypt_decrypt_id.
Print Assumptions fips197_appendix_c3_encrypt.
Print Assumptions fips197_appendix_c3_decrypt.
Print Assumptions sp800_38a_f15_blk1_encrypt.
Print Assumptions sp800_38a_f15_blk1_decrypt.
Print Assumptions sp800_38a_f15_blk4_encrypt.
Print Assumptions sp800_38a_f15_blk4_decrypt.
Print Assumptions acvp_ecb256_tg9_tc635_encrypt.

(* Gf128Ghash.v: GF(2^128) commutative ring laws, poly/CT equivalence, GHASH, inc32 *)
Print Assumptions gf128_add_comm.
Print Assumptions gf128_add_assoc.
Print Assumptions gf128_mul_0_l.
Print Assumptions gf128_mul_0_r.
Print Assumptions gf128_mul_one_l.
Print Assumptions gf128_mul_one_r.
Print Assumptions gf128_mul_comm.
Print Assumptions gf128_mul_assoc.
Print Assumptions gf128_mul_distrib_l.
Print Assumptions gf128_mul_distrib_r.
Print Assumptions gf128_mul_eq_poly_mul.
Print Assumptions gf128_mul_ct_eq_mul.
Print Assumptions gf128_mul_ct_eq_poly.
Print Assumptions ghash_blocks_acc_app.
Print Assumptions ghash_blocks_snoc.
Print Assumptions inc32_preserves_upper96.
Print Assumptions inc32_lower32_mod.
Print Assumptions inc32_wraparound_exact.

(* Aes256GcmSpec.v: Universal SP 800-38D GCM + RFC 8446 TLS 1.3 + ACVP/CS6 KATs *)
Print Assumptions gctr_with_rk_involutive.
Print Assumptions gcm_open_seal_id.
Print Assumptions gcm_open_rejects_forged_tag.
Print Assumptions tls13_nonce_injective.
Print Assumptions tls13_unprotect_protect_id.
Print Assumptions tls13_unprotect_rejects_all_zero_inner.
Print Assumptions tls13_protect_rejects_seq_exhausted.
Print Assumptions tls13_unprotect_rejects_seq_exhausted.
Print Assumptions kat_gcm_mcgrew_tc13_seal.
Print Assumptions kat_gcm_mcgrew_tc14_seal.
Print Assumptions kat_gcm_acvp_cavs256_ex5_seal.
Print Assumptions kat_gcm_acvp_cavs256_ex5_open.
Print Assumptions kat_gcm_mcgrew_tc17_iv64_seal.
Print Assumptions kat_gcm_inc32_wraparound_j0.
Print Assumptions kat_gcm_inc32_wraparound_seal.
Print Assumptions kat_tls13_client_app_seq0_protect.
Print Assumptions kat_tls13_client_app_seq0_unprotect.
Print Assumptions kat_tls13_client_app_seq1_protect.
Print Assumptions kat_tls13_client_app_seq1_unprotect.
Print Assumptions kat_tls13_server_app_seq2_protect.
Print Assumptions kat_tls13_server_app_seq2_unprotect.

(* NegativeWitnesses.v: 9 adversarial non-vacuity refutation witnesses *)
Print Assumptions negative_witness_dropped_subword_mod8_4.
Print Assumptions negative_witness_corrupted_gf128_R.
Print Assumptions negative_witness_inc32_carry_into_iv.
Print Assumptions negative_witness_ghash_byte_length_vs_bit_length.
Print Assumptions negative_witness_1bit_tag_forgery.
Print Assumptions negative_witness_1bit_aad_forgery.
Print Assumptions negative_witness_tls13_wrong_nonce_offset.
Print Assumptions negative_witness_tls13_all_zero_inner_plaintext.
Print Assumptions negative_witness_tls13_seq_exhausted.
