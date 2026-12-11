(** * Exhaustive Print Assumptions Audit for Aes128Verified
 *
 * Every theorem below must report "Closed under the global context"
 * (zero Admitted, zero custom axioms, zero classical/extensionality axioms).
 *)

From Aes128Verified Require Import Gf256 AesSboxProof Aes128Spec AesNegativeWitnesses.

Print Assumptions gf_add_comm.
Print Assumptions gf_add_assoc.
Print Assumptions gf_add_cancel.
Print Assumptions gf_mul_comm.
Print Assumptions gf_mul_assoc.
Print Assumptions gf_mul_distrib_l.
Print Assumptions gf_mul_distrib_r.
Print Assumptions gf_mul_inv_r.
Print Assumptions gf_inv_involutive.
Print Assumptions gf_mul2_eq.
Print Assumptions gf_mul3_eq.
Print Assumptions gf_mul9_eq.
Print Assumptions gf_mul11_eq.
Print Assumptions gf_mul13_eq.
Print Assumptions gf_mul14_eq.
Print Assumptions inv_mix_word_mix_word_id.
Print Assumptions mix_word_inv_mix_word_id.
Print Assumptions sbox_table_eq_alg.
Print Assumptions inv_sbox_table_eq_alg.
Print Assumptions inv_sbox_sbox_id.
Print Assumptions sbox_inv_sbox_id.
Print Assumptions aes128_decrypt_encrypt_id.
Print Assumptions aes128_encrypt_decrypt_id.
Print Assumptions fips197_appendix_b_encrypt.
Print Assumptions fips197_appendix_b_decrypt.
Print Assumptions fips197_appendix_c1_encrypt.
Print Assumptions fips197_appendix_c1_decrypt.
Print Assumptions foundation_aes128_example_b1_encrypt.
Print Assumptions foundation_aes128_example_b1_decrypt.
Print Assumptions negative_witness_bad_rcon.
Print Assumptions negative_witness_bad_shift_rows.
Print Assumptions negative_witness_bad_xtime.
Print Assumptions negative_witness_bad_sbox_alg.
Print Assumptions negative_witness_bad_sbox_bijection.
