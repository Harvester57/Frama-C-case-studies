(** * Exhaustive Print Assumptions Audit for P384Verified
 *
 * Every theorem below must report "Closed under the global context"
 * (zero Admitted, zero custom axioms, zero classical/extensionality axioms).
 *)

From P384Verified Require Import
  P384Field P384Prime EcGroupLaw EcJacobian P384EcdsaProof P384NegativeWitnesses.

(* P384Field: 6x64-bit limb arithmetic, CIOS Montgomery multiplication, Bezout, div2 *)
Print Assumptions r384_eq_pow.
Print Assumptions p384_limbs_val_eq.
Print Assumptions n384_limbs_val_eq.
Print Assumptions p384_r2_limbs_val_eq.
Print Assumptions n384_r2_limbs_val_eq.
Print Assumptions p384_m0inv_spec.
Print Assumptions n384_m0inv_spec.
Print Assumptions p384_bezout_r2.
Print Assumptions p384_bezout_rinv.
Print Assumptions n384_bezout_r2.
Print Assumptions n384_bezout_rinv.
Print Assumptions limbs_add_carry_sound.
Print Assumptions limbs_sub_borrow_sound.
Print Assumptions mod_add_limbs_sound.
Print Assumptions mod_sub_limbs_sound.
Print Assumptions limbs_mul_add_sound.
Print Assumptions cios_prod_fits_uint64.
Print Assumptions cios_step_sound.
Print Assumptions cios_mont_mul_generic_sound.
Print Assumptions p384_cios_mont_mul_sound.
Print Assumptions n384_cios_mont_mul_sound.
Print Assumptions p384_fe_mul_mont_sound.
Print Assumptions n384_sc_mul_mont_sound.
Print Assumptions fe_div2_limbs_sound.

(* P384Prime: Constructive Pocklington primality, Fermat, inverse, no 2-torsion, sqrt *)
Print Assumptions fermat_little_theorem.
Print Assumptions p384_prime.
Print Assumptions n384_prime.
Print Assumptions fp_inv_correct.
Print Assumptions fn_inv_correct.
Print Assumptions p384_mod_4.
Print Assumptions p384_non_singular.
Print Assumptions p384_no_2_torsion.
Print Assumptions G_on_curve_eq.
Print Assumptions mp_mod_sqrt_chain_eq_pow.
Print Assumptions mp_mod_sqrt_correct.

(* EcGroupLaw: Generic a = -3 short Weierstrass affine group law *)
Print Assumptions aff_add_on_curve.
Print Assumptions aff_add_id_l.
Print Assumptions aff_add_id_r.
Print Assumptions aff_add_inv_l.
Print Assumptions aff_add_inv_r.
Print Assumptions aff_add_comm.
Print Assumptions aff_add_assoc.
Print Assumptions aff_mul_add.
Print Assumptions aff_mul_hom.
Print Assumptions aff_mul_mod_order.

(* EcJacobian: Jacobian routines, 3k-NAF, Solinas twin-mult, RCB 2016 CT *)
Print Assumptions ec_projectify_sound.
Print Assumptions ec_affinify_sound.
Print Assumptions ec_double_sound.
Print Assumptions ec_add_sound.
Print Assumptions ec_full_add_sound.
Print Assumptions ec_full_sub_sound.
Print Assumptions ec_mult_sound.
Print Assumptions ec_twin_mult_sound.
Print Assumptions ec_jac_to_hom_sound.
Print Assumptions ec_hom_to_jac_sound.
Print Assumptions ec_rcb_add_sound.
Print Assumptions ec_mult_ct_sound.

(* P384EcdsaProof: Generator order, compression, ECDSA soundness, Foundation KATs *)
Print Assumptions G_on_curve.
Print Assumptions G_order_n.
Print Assumptions decompress_correct.
Print Assumptions ecdsa_public_key_ct_equiv.
Print Assumptions ecdsa_sign_ct_equiv.
Print Assumptions ecdsa_sign_verify_sound.
Print Assumptions ecdsa_sign_ct_verify_sound.
Print Assumptions foundation_p384_pubkey.
Print Assumptions foundation_p384_pubkey_ct.
Print Assumptions foundation_p384_sign.
Print Assumptions foundation_p384_sign_ct.
Print Assumptions foundation_p384_verify.

(* P384NegativeWitnesses: 6 concrete negative witnesses *)
Print Assumptions negative_witness_skipped_rs_bounds.
Print Assumptions negative_witness_wrong_b.
Print Assumptions negative_witness_bad_ec_double_const.
Print Assumptions negative_witness_broken_mod_sqrt_step.
Print Assumptions negative_witness_off_by_one_ec_mult.
Print Assumptions negative_witness_dropped_limb_carry.
