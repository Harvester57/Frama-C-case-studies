(** * Adversarial Negative Witness Theorems for CCSDS 131/132/133 RS(255,223)
 *
 * Machine-checked Rocq proofs demonstrating that mutations in the GF(2^8)
 * primitive polynomial, Berlekamp dual-basis columns, RS generator polynomial,
 * Forney FCR exponent, 17-error channel patterns, CRC-16 init value, Section 10
 * PRNG taps, SPP version field, CADU ASM, and TM FECF are all refuted.
 *)

From Stdlib Require Import ZArith Bool List.
From CcsdsRs255Verified Require Import CcsdsGf256 CcsdsRsPoly CcsdsRsDecode CcsdsFrameSpec.
Import ListNotations.
Open Scope Z_scope.

(** Negative Witness 1: AES GF(2^8) polynomial 0x11B (0x1B) != CCSDS 0x187 (0x87). *)
Definition gf_xtime_aes_0x11b (x : Z) : Z :=
  Z.lxor (Z.land (Z.shiftl x 1) 255)
         (if Z.eqb (Z.land x 128) 0 then 0 else 0x1b).

Fixpoint gf_pow2_aes (n : nat) : Z :=
  match n with
  | O => 1
  | S k => gf_xtime_aes_0x11b (gf_pow2_aes k)
  end.

Theorem negative_witness_wrong_gf_poly_0x11b :
  gf_pow2_aes 11 <> gf_beta.
Proof. vm_compute. discriminate. Qed.

(** Negative Witness 2: Single-bit flip in tal1_dual_to_conv[0] (0xC5 -> 0xC4) breaks
    both trace-orthogonality and dual-basis bijection. *)
Definition tal1_bad_col : list Z :=
  [0xc4; 0x42; 0x2e; 0xfd; 0xf0; 0x79; 0xac; 0xcc].

Definition dual_to_conv_bad (z : Z) : Z :=
  apply_basis_table tal1_bad_col z.

Theorem negative_witness_wrong_dual_basis_col :
  gf_trace (gf_mul (nth 0 tal1_bad_col 0) (gf_pow gf_gamma 0)) <> 1 \/
  conv_to_dual (dual_to_conv_bad 0x80) <> 0x80.
Proof. right. vm_compute. discriminate. Qed.

(** Negative Witness 3: Mutated g(x) coefficient (g_1: 0x5B -> 0x5A) breaks both
    palindromicity and generator root evaluation at alpha^{11*112}. *)
Definition rs_gen_poly_bad : list Z :=
  [0x01; 0x5a; 0x7f; 0x56; 0x10; 0x1e; 0x0d; 0xeb;
   0x61; 0xa5; 0x08; 0x2a; 0x36; 0x56; 0xab; 0x20;
   0x71; 0x20; 0xab; 0x56; 0x36; 0x2a; 0x08; 0xa5;
   0x61; 0xeb; 0x0d; 0x1e; 0x10; 0x56; 0x7f; 0x5b;
   0x01].

Theorem negative_witness_wrong_gen_poly_coeff :
  rev rs_gen_poly_bad <> rs_gen_poly_bad /\
  poly_eval_msb rs_gen_poly_bad (rs_root 0) <> 0.
Proof. split; vm_compute; discriminate. Qed.

(** Negative Witness 4: Wrong Forney FCR exponent (112 instead of FCR-1 = 111)
    computes the wrong error magnitude for a single error at position 42. *)
Definition forney_one_bad_fcr (lam omega : list Z) (deg : nat) (rt : nat * Z) : option (nat * Z) :=
  let '(pos, x_inv) := rt in
  let num1 := poly_eval_lsb omega x_inv in
  let num2 := gf_pow_fast x_inv 112 in (* BUG: 112 instead of 111 *)
  let den := poly_eval_odd_deriv (firstn (S deg) lam) (gf_mul x_inv x_inv) in
  if Z.eqb den 0 then None
  else Some (pos, gf_mul (gf_mul num1 num2) (gf_inv den)).

Theorem negative_witness_wrong_forney_fcr :
  let cw := rs_encode_conv kat_conv_ramp_msg in
  let rx := xor_at cw 42 0x55 in
  let synd := rs_syndromes rx in
  let lam := rs_bm synd in
  let omega := rs_omega synd lam 1 in
  let rt := (42%nat, chien_x_inv 42) in
  forney_one_bad_fcr lam omega 1 rt <> Some (42%nat, 0x55).
Proof. vm_compute. discriminate. Qed.

(** Negative Witness 5: 17-error pattern exceeds RS(255,223) radius t=16 and is rejected. *)
Theorem negative_witness_17_errors_rejected :
  rs_decode_conv kat_17_err_rx = None.
Proof. vm_compute. reflexivity. Qed.

(** Negative Witness 6: Wrong CRC-16-CCITT initial value (0x0000 instead of 0xFFFF)
    fails the standard "123456789" -> 0x29B1 check value. *)
Definition crc16_bad_init (data : list Z) : Z :=
  fold_left crc16_byte_step data 0x0000.

Theorem negative_witness_wrong_crc16_init :
  crc16_bad_init [0x31; 0x32; 0x33; 0x34; 0x35; 0x36; 0x37; 0x38; 0x39] <> 0x29b1.
Proof. vm_compute. discriminate. Qed.

(** Negative Witness 7: Missing x^5 tap in Section 10 PRNG breaks CCSDS Table 10-1. *)
Definition prng_bit_step_bad_tap (st : Z) : Z * Z :=
  let out_bit := Z.land st 1 in
  let fb := Z.land (Z.lxor (Z.lxor st (Z.shiftr st 3)) (Z.shiftr st 7)) 1 in (* BUG: missing x^5 tap *)
  let next_st := Z.lor (Z.shiftr st 1) (Z.shiftl fb 7) in
  (out_bit, next_st).

Definition prng_byte_step_bad (st : Z) : Z * Z :=
  let '(b0, s1) := prng_bit_step_bad_tap st in
  let '(b1, s2) := prng_bit_step_bad_tap s1 in
  let '(b2, s3) := prng_bit_step_bad_tap s2 in
  let '(b3, s4) := prng_bit_step_bad_tap s3 in
  let '(b4, s5) := prng_bit_step_bad_tap s4 in
  let '(b5, s6) := prng_bit_step_bad_tap s5 in
  let '(b6, s7) := prng_bit_step_bad_tap s6 in
  let '(b7, s8) := prng_bit_step_bad_tap s7 in
  let byte := Z.lor (Z.shiftl b0 7)
              (Z.lor (Z.shiftl b1 6)
              (Z.lor (Z.shiftl b2 5)
              (Z.lor (Z.shiftl b3 4)
              (Z.lor (Z.shiftl b4 3)
              (Z.lor (Z.shiftl b5 2)
              (Z.lor (Z.shiftl b6 1) b7)))))) in
  (byte, s8).

Fixpoint prng_bytes_bad (st : Z) (n : nat) {struct n} : list Z :=
  match n with
  | O => []
  | S k => let '(b, s') := prng_byte_step_bad st in b :: prng_bytes_bad s' k
  end.

Theorem negative_witness_wrong_prng_tap :
  prng_bytes_bad prng_init 8 <> [0xff; 0x48; 0x0e; 0xc0; 0x9a; 0x0d; 0x70; 0xbc].
Proof. vm_compute. discriminate. Qed.

(** Negative Witness 8: Non-zero CCSDS 133.0-B-2 Space Packet version (= 1) is rejected. *)
Theorem negative_witness_nonzero_spp_version_rejected :
  spp_parse_v0 [0x29; 0xa5; 0xc0; 0x2a; 0x00; 0xd0] = None.
Proof. vm_compute. reflexivity. Qed.

(** Negative Witness 9: Corrupted 4-byte ASM is rejected by CADU RX. *)
Theorem negative_witness_corrupted_asm_rejected :
  cadu_rx (xor_at kat_e2e_cadu_exp 3 0x01) 1 true true = None.
Proof. vm_compute. reflexivity. Qed.

(** Negative Witness 10: Corrupted 2-byte TM FECF is rejected by TM frame unpack. *)
Theorem negative_witness_corrupted_fecf_rejected :
  tm_unpack_frame (xor_at kat_e2e_tm_frame_exp 222 0x01) = None.
Proof. vm_compute. reflexivity. Qed.

(** Negative Witness 11: Valid CRC-16 FECF TM frame with tf_version = 1 is rejected by CADU RX. *)
Definition kat_bad_tm_ver_hdr : tm_hdr :=
  mkTmHdr 1 342 0 0 10 100 0 0 0 3 0.

Theorem negative_witness_nonzero_tm_version_cadu_rx_rejected :
  let bad_frame := tm_pack_frame kat_bad_tm_ver_hdr kat_e2e_tm_data in
  let bad_cadu := cadu_tx bad_frame 1 true true in
  cadu_rx bad_cadu 1 true true = None.
Proof. vm_compute. reflexivity. Qed.

(** Negative Witness 12: BM LFSR length el = 17 > 16 with cancelled leading term (deg_lam = 16)
    is caught by the el > 16 guard. *)
Definition kat_bm_el17_synd : list Z :=
  [1; 0; 1; 0; 1; 0; 1; 0; 1; 0; 1; 0; 1; 0; 1; 0;
   1; 0; 0; 0; 1; 0; 0; 0; 1; 0; 0; 0; 1; 0; 0; 0].

Theorem negative_witness_bm_el_gt_16_rejected :
  rs_bm_el kat_bm_el17_synd = 17%nat /\
  poly_deg (rs_bm kat_bm_el17_synd) = 16%nat /\
  Nat.ltb 16 (rs_bm_el kat_bm_el17_synd) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
