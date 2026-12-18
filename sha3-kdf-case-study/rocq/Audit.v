(** * Exhaustive Print Assumptions Audit for Sha3KdfVerified
 *
 * Every theorem below must report "Closed under the global context"
 * (zero Admitted, zero custom axioms, zero classical/extensionality axioms).
 *)

From Sha3KdfVerified Require Import
  KeccakSpec Sha384Spec HmacHkdfSpec NegativeWitnesses.

(* KeccakSpec: FIPS 202 Keccak-f[1600] bijectivity, padding, lengths, domain separation, KATs *)
Print Assumptions lane_of_bits_inv.
Print Assumptions bits_of_lane_inv.
Print Assumptions keccak_theta_bijective.
Print Assumptions keccak_rho_bijective.
Print Assumptions keccak_pi_bijective.
Print Assumptions keccak_chi_bijective.
Print Assumptions keccak_iota_bijective.
Print Assumptions keccak_round_bijective.
Print Assumptions keccak_f1600_bijective.
Print Assumptions pad10star1_injective.
Print Assumptions sha3_shake_domain_disjoint.
Print Assumptions sha3_256_len_32.
Print Assumptions sha3_384_len_48.
Print Assumptions sha3_512_len_64.
Print Assumptions shake128_len.
Print Assumptions shake256_len.
Print Assumptions sha3_256_empty_kat.
Print Assumptions sha3_256_abc_kat.
Print Assumptions sha3_384_abc_kat.
Print Assumptions sha3_512_abc_kat.
Print Assumptions shake128_abc_kat.
Print Assumptions shake256_abc_kat.

(* Sha384Spec: FIPS 180-4 SHA-384 padding, length, determinism, KATs *)
Print Assumptions sha384_pad_length_multiple_128.
Print Assumptions sha384_pad_injective.
Print Assumptions sha384_output_len_48.
Print Assumptions sha384_deterministic.
Print Assumptions sha384_empty_kat.
Print Assumptions sha384_abc_kat.
Print Assumptions sha384_multiblock_kat.

(* HmacHkdfSpec: FIPS 198-1 HMAC-SHA-384, ct_memeq, secure_zero, RFC 5869 HKDF-SHA-384 *)
Print Assumptions hmac_key_norm_len_128.
Print Assumptions hmac_ipad_neq_opad.
Print Assumptions hmac_output_len_48.
Print Assumptions ct_memeq_binary.
Print Assumptions ct_memeq_correct.
Print Assumptions secure_zero_len.
Print Assumptions secure_zero_all_zero.
Print Assumptions hkdf_extract_len_48.
Print Assumptions hkdf_expand_len_exact.
Print Assumptions hkdf_expand_rejects_overflow.
Print Assumptions hmac_sha384_rfc4231_tc1_kat.
Print Assumptions hmac_sha384_rfc4231_tc2_kat.
Print Assumptions hmac_sha384_rfc4231_tc6_long_key_kat.
Print Assumptions hkdf_sha384_tc1_kat.
Print Assumptions hkdf_sha384_tc2_multiblock_kat.
Print Assumptions hkdf_sha384_tc3_empty_salt_info_kat.

(* NegativeWitnesses: 8 concrete negative witnesses *)
Print Assumptions negative_witness_keccak_bad_rc.
Print Assumptions negative_witness_keccak_bad_rho.
Print Assumptions negative_witness_sha3_shake_domain_swap.
Print Assumptions negative_witness_keccak_dropped_pad_end.
Print Assumptions negative_witness_sha384_bad_k.
Print Assumptions negative_witness_hmac_ipad_eq_opad.
Print Assumptions negative_witness_hkdf_counter_zero.
Print Assumptions negative_witness_broken_ct_memeq.
