(** * Exhaustive Print Assumptions Audit for AnssiX509Verified
 *
 * Every Theorem, Lemma, Corollary, Proposition, and Fact declaration across
 * all 3 specification/witness modules must report
 * "Closed under the global context" (zero Admitted, zero custom axioms,
 * zero classical/extensionality axioms).
 *)

From AnssiX509Verified Require Import
  DerCodecSpec X509GrammarSpec NegativeWitnesses.

(* DerCodecSpec: 17 Lemmas + 14 universal Theorems *)
Print Assumptions byte_ok_b_iff.
Print Assumptions forallb_byte_ok_iff.
Print Assumptions bufs_differ_iff_neq.
Print Assumptions get_length_hdr_bounds.
Print Assumptions get_length_hdr_app.
Print Assumptions get_length_bounds.
Print Assumptions der_len_encode_decode_id.
Print Assumptions der_len_canonical_unique.
Print Assumptions der_len_rejects_indefinite_0x80.
Print Assumptions der_len_rejects_nonminimal_1b.
Print Assumptions der_len_rejects_nonminimal_2b.
Print Assumptions der_len_rejects_nonminimal_3b.
Print Assumptions der_len_rejects_nonminimal_4b.
Print Assumptions get_identifier_high_tag_bounds.
Print Assumptions get_identifier_high_tag_app.
Print Assumptions get_identifier_bounds.
Print Assumptions get_identifier_app.
Print Assumptions der_id_len_bounds.
Print Assumptions parse_id_len_app.
Print Assumptions decode_uint_be_bounds.
Print Assumptions decode_uint_be_inj.
Print Assumptions minimal_int_bytes_ok.
Print Assumptions minimal_int_range.
Print Assumptions pow2_strict_mono.
Print Assumptions minimal_int_same_length.
Print Assumptions minimal_der_int_injective.
Print Assumptions der_int_canonical_unique.
Print Assumptions der_int_rejects_redundant_padding.
Print Assumptions der_bool_canonical_only_00_ff.
Print Assumptions der_null_exact_05_00.
Print Assumptions time_u64_strictly_monotonic.

(* X509GrammarSpec: 7 Lemmas + 17 universal Theorems + 8 ground vm_compute KATs *)
Print Assumptions length_slice.
Print Assumptions length_firstn_skipn_exact.
Print Assumptions parse_time_bounds.
Print Assumptions parse_sig_alg_id_bounds.
Print Assumptions parse_cert_version_bounds.
Print Assumptions parse_spki_body_bounds.
Print Assumptions parse_integer_bounds.
Print Assumptions cert_relaxed_eaten_bounds.
Print Assumptions cert_relaxed_status_spec.
Print Assumptions cert_rejects_trailing_bytes.
Print Assumptions cert_appended_trailing_bytes_rejected.
Print Assumptions cert_rejects_non_v3.
Print Assumptions cert_valid_implies_v3.
Print Assumptions cert_valid_implies_validity_ordered.
Print Assumptions cert_rejects_sig_alg_mismatch.
Print Assumptions cert_slices_in_bounds.
Print Assumptions crl_relaxed_eaten_bounds.
Print Assumptions crl_relaxed_status_spec.
Print Assumptions crl_valid_implies_v2.
Print Assumptions crl_valid_implies_validity_ordered.
Print Assumptions crl_rejects_trailing_bytes.
Print Assumptions crl_appended_trailing_bytes_rejected.
Print Assumptions crl_rejects_sig_alg_mismatch.
Print Assumptions crl_slices_in_bounds.
Print Assumptions kat_der_primitives.
Print Assumptions kat_cert_p384_root_ca.
Print Assumptions kat_cert_p384_leaf.
Print Assumptions kat_cert_p256_sha256.
Print Assumptions kat_cert_ed25519.
Print Assumptions kat_crl_p384_with_revoked.
Print Assumptions kat_crl_p384_no_revoked.
Print Assumptions kat_relaxed_stream_cert_and_crl.

(* NegativeWitnesses: 16 concrete vm_compute negative-witness Theorems *)
Print Assumptions neg_witness_indefinite_len_0x80.
Print Assumptions neg_witness_nonminimal_len_1b.
Print Assumptions neg_witness_nonminimal_len_2b.
Print Assumptions neg_witness_nonminimal_len_3b_4b.
Print Assumptions neg_witness_len_overflow_and_5b.
Print Assumptions neg_witness_nonminimal_int.
Print Assumptions neg_witness_noncanonical_bool.
Print Assumptions neg_witness_bad_null.
Print Assumptions neg_witness_cert_trailing_bytes.
Print Assumptions neg_witness_cert_non_v3.
Print Assumptions neg_witness_cert_sig_alg_mismatch.
Print Assumptions neg_witness_cert_inverted_validity.
Print Assumptions neg_witness_crl_trailing_bytes.
Print Assumptions neg_witness_crl_sig_alg_mismatch.
Print Assumptions neg_witness_crl_inverted_validity.
Print Assumptions neg_witness_relaxed_3way_status.
