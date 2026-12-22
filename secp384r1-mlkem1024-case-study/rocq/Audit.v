(** * Exhaustive Print Assumptions Audit for SecP384r1Mlkem1024Verified
 *
 * Every theorem below must report "Closed under the global context"
 * (zero Admitted, zero custom axioms, zero classical/extensionality axioms).
 *)

From SecP384r1Mlkem1024Verified Require Import
  P384EcdhSpec HybridKemSpec Tls13HkdfSpec NegativeWitnesses.

(* P384EcdhSpec: big-endian 48B codec, SEC 1 97B point codec, CT ECDH, commutativity, ACVP KAT *)
Print Assumptions p384_p_n_be_spec.
Print Assumptions bytes48_be_roundtrip.
Print Assumptions p384_uncompressed_roundtrip.
Print Assumptions p384_uncompressed_rejects_bad_tag.
Print Assumptions p384_uncompressed_rejects_noncanonical.
Print Assumptions p384_uncompressed_rejects_off_curve.
Print Assumptions p384_gen_mul_nonzero.
Print Assumptions p384_ecdh_ct_equiv.
Print Assumptions p384_ecdh_commutativity.
Print Assumptions p384_ecdh_acvp_kat.

(* HybridKemSpec: RFC 10024 SecP384r1MLKEM1024 share/SS lengths, combiner order, agreement, FO tamper, KAT *)
Print Assumptions hybrid_client_share_len_1665.
Print Assumptions hybrid_server_share_len_1665.
Print Assumptions hybrid_ss_len_80.
Print Assumptions hybrid_ss_sp800_56cr2_order.
Print Assumptions hybrid_client_server_agree.
Print Assumptions hybrid_mlkem_tamper_implicit_reject.
Print Assumptions hybrid_rejects_invalid_peer_point.
Print Assumptions hybrid_rejects_invalid_ek.
Print Assumptions hybrid_secp384r1_mlkem1024_kat.

(* Tls13HkdfSpec: RFC 8446 Section 7.1/7.3 HkdfLabel injectivity, key schedule lengths, agreement, KATs *)
Print Assumptions tls13_empty_sha384_hash_kat.
Print Assumptions tls13_hkdf_label_len.
Print Assumptions tls13_hkdf_label_injective.
Print Assumptions tls13_hkdf_expand_label_len.
Print Assumptions tls13_derive_secret_len_48.
Print Assumptions tls13_traffic_keys_len_32_12.
Print Assumptions tls13_handshake_keys_client_server_agree.
Print Assumptions tls13_secp384r1_mlkem1024_schedule_kat.
Print Assumptions tls13_acvp_rfc8446_sha384_kat.

(* NegativeWitnesses: 8 concrete single-defect refutation witnesses *)
Print Assumptions negative_witness_bad_uncompressed_tag.
Print Assumptions negative_witness_noncanonical_x_coord.
Print Assumptions negative_witness_off_curve_point.
Print Assumptions negative_witness_zero_scalar.
Print Assumptions negative_witness_swapped_hybrid_ss_order.
Print Assumptions negative_witness_wrong_tls13_prefix.
Print Assumptions negative_witness_zero_context_vs_empty_hash.
Print Assumptions negative_witness_swapped_hs_traffic_labels.
