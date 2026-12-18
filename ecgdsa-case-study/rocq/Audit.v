(** * Exhaustive Print Assumptions Audit for BP256Verified
 *
 * Every theorem below must report "Closed under the global context"
 * (zero Admitted, zero custom axioms, zero classical/extensionality axioms).
 *)

From BP256Verified Require Import
  BP256Field BP256Prime EcGroupLaw EcJacobian BP256EcgdsaProof BP256NegativeWitnesses.

(* BP256Field: 8x32-bit limb arithmetic, CIOS Montgomery multiplication, Bezout, div2, OS2I/I2OS *)
Print Assumptions r256_eq_pow.
Print Assumptions bp256_limbs_val_eq.
Print Assumptions n256_limbs_val_eq.
Print Assumptions bp256_r2_limbs_val_eq.
Print Assumptions n256_r2_limbs_val_eq.
Print Assumptions bp256_m0inv_spec.
Print Assumptions n256_m0inv_spec.
Print Assumptions bp256_bezout_r2.
Print Assumptions bp256_bezout_rinv.
Print Assumptions n256_bezout_r2.
Print Assumptions n256_bezout_rinv.
Print Assumptions limbs_add_carry_sound.
Print Assumptions limbs_sub_borrow_sound.
Print Assumptions mod_add_limbs_sound.
Print Assumptions mod_sub_limbs_sound.
Print Assumptions limbs_mul_add_sound.
Print Assumptions cios_prod_fits_uint64.
Print Assumptions cios_step_sound.
Print Assumptions cios_mont_mul_generic_sound.
Print Assumptions bp256_cios_mont_mul_sound.
Print Assumptions n256_cios_mont_mul_sound.
Print Assumptions bp256_mont_mul_correct.
Print Assumptions n256_mont_mul_correct.
Print Assumptions fe_div2_limbs_sound.
Print Assumptions os2i_bounds.
Print Assumptions os2i_i2os_roundtrip.
Print Assumptions i2os_os2i_roundtrip.

(* BP256Prime: Constructive Pocklington primality, Fermat, inverse, no 2-torsion, sqrt *)
Print Assumptions fermat_little_theorem.
Print Assumptions fermat_pow_p.
Print Assumptions finv_spec.
Print Assumptions finv_bounds.
Print Assumptions pocklington_1.
Print Assumptions pocklington_2.
Print Assumptions bp256_p_prime.
Print Assumptions bp256_n_prime.
Print Assumptions fp_inv_correct.
Print Assumptions fn_inv_correct.
Print Assumptions bp256_p_mod_4.
Print Assumptions bp256_b3_eq.
Print Assumptions bp256_non_singular.
Print Assumptions G_on_curve_eq.
Print Assumptions G_on_curve_bounds_eq.
Print Assumptions bp256_no_2_torsion.
Print Assumptions fp_mod_sqrt_eq_pow.
Print Assumptions fp_mod_sqrt_bounds.
Print Assumptions mp_mod_sqrt_correct.

(* EcGroupLaw: Generic arbitrary-a short Weierstrass affine group law *)
Print Assumptions aff_add_on_curve.
Print Assumptions aff_add_id_l.
Print Assumptions aff_add_id_r.
Print Assumptions aff_add_inv_l.
Print Assumptions aff_add_inv_r.
Print Assumptions aff_add_comm.
Print Assumptions aff_add_assoc.
Print Assumptions aff_mul_add.
Print Assumptions aff_mul_mul.
Print Assumptions aff_mul_hom.
Print Assumptions aff_mul_mod_order.
Print Assumptions ec_mul_add.
Print Assumptions ec_mul_mul.
Print Assumptions ec_mul_mod_order.

(* EcJacobian: Arbitrary-a Jacobian, 257-step 3k-NAF, 257-step Solinas twin-mult, RCB 2016 Alg 1 CT *)
Print Assumptions ec_projectify_sound.
Print Assumptions ec_affinify_sound.
Print Assumptions ec_jdouble_sound.
Print Assumptions ec_jadd_sound.
Print Assumptions ec_jadd_full_sound.
Print Assumptions ec_jsub_full_sound.
Print Assumptions ec_mult_naf_sound.
Print Assumptions ec_twin_mult_sound.
Print Assumptions ec_jac_to_hom_sound.
Print Assumptions ec_hom_to_jac_sound.
Print Assumptions ec_rcb_add_sound.
Print Assumptions ec_mult_ct_sound.

(* BP256EcgdsaProof: Generator order, codecs, BSI TR-03111 ECGDSA soundness, KAT1-3 *)
Print Assumptions G_on_curve.
Print Assumptions G_proj_on_curve.
Print Assumptions G_order_n.
Print Assumptions decompress_correct.
Print Assumptions uncompressed_roundtrip_correct.
Print Assumptions plain_sig_roundtrip_correct.
Print Assumptions ecgdsa_public_key_ct_equiv.
Print Assumptions ecgdsa_sign_ct_equiv.
Print Assumptions ecgdsa_sign_verify_sound.
Print Assumptions ecgdsa_sign_ct_verify_sound.
Print Assumptions kat1_bp256_pubkey.
Print Assumptions kat1_bp256_pubkey_ct.
Print Assumptions kat1_bp256_sign.
Print Assumptions kat1_bp256_sign_ct.
Print Assumptions kat1_bp256_verify.
Print Assumptions kat2_bp256_pubkey.
Print Assumptions kat2_bp256_sign.
Print Assumptions kat2_bp256_verify.
Print Assumptions kat3_bp256_pubkey.
Print Assumptions kat3_bp256_sign.
Print Assumptions kat3_bp256_verify.

(* BP256NegativeWitnesses: 8 concrete negative witnesses *)
Print Assumptions negative_witness_r_zero_rejected.
Print Assumptions negative_witness_s_zero_rejected.
Print Assumptions negative_witness_r_ge_n_rejected.
Print Assumptions negative_witness_s_ge_n_rejected.
Print Assumptions negative_witness_d_zero_keygen_rejected.
Print Assumptions negative_witness_wrong_a_minus3.
Print Assumptions negative_witness_swapped_sign_plus_e.
Print Assumptions negative_witness_tampered_sig_rejected.
