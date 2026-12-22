(** * CCSDS 131.0-B-5 GF(2^8) Field Arithmetic and Berlekamp Dual-Basis
 *
 * Formalizes GF(2^8) = F_2[x] / (x^8 + x^7 + x^2 + x + 1) (polynomial 0x187,
 * low 8 bits 0x87), primitive elements alpha = 0x02, beta = alpha^11 = 0xAD,
 * gamma = alpha^117 = 0x4D, and the Berlekamp dual-basis bijection
 * (tal_conv_to_dual / tal1_dual_to_conv) with trace-orthogonality
 * Tr(l_j * (alpha^117)^m) = delta_{j,m}.
 *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

(** Valid byte predicate: exact [0, 255] domain of C uint8_t. *)
Definition valid_byte (x : Z) : Prop := 0 <= x < 256.

(** Exhaustive finite enumeration of [0, 255] for machine-checked reflection. *)
Definition all_bytes : list Z :=
  map Z.of_nat (seq 0 256).

Lemma in_all_bytes : forall x : Z, valid_byte x -> In x all_bytes.
Proof.
  intros x [Hlo Hhi].
  unfold all_bytes.
  apply in_map_iff.
  exists (Z.to_nat x).
  split.
  - apply Z2Nat.id; lia.
  - apply in_seq; lia.
Qed.

Lemma forall_byte_reflect : forall (P : Z -> bool),
  forallb P all_bytes = true ->
  forall x : Z, valid_byte x -> P x = true.
Proof.
  intros P H x Hx.
  rewrite forallb_forall in H.
  apply H. apply in_all_bytes; exact Hx.
Qed.

Lemma forall_byte2_reflect : forall (P : Z -> Z -> bool),
  forallb (fun a => forallb (fun b => P a b) all_bytes) all_bytes = true ->
  forall a b : Z, valid_byte a -> valid_byte b -> P a b = true.
Proof.
  intros P H a b Ha Hb.
  rewrite forallb_forall in H.
  specialize (H a (in_all_bytes a Ha)).
  rewrite forallb_forall in H.
  apply H. apply in_all_bytes; exact Hb.
Qed.

(** Locked CCSDS 131.0-B-5 GF(2^8) constants. *)
Definition gf_poly : Z := 0x87.
Definition gf_alpha : Z := 0x02.
Definition gf_beta : Z := 0xad.
Definition gf_gamma : Z := 0x4d.

(** GF(2^8) addition (bitwise XOR). *)
Definition gf_add (a b : Z) : Z := Z.lxor a b.

(** CCSDS xtime: multiplication by alpha = 0x02 modulo 0x187. *)
Definition gf_xtime (x : Z) : Z :=
  Z.lxor (Z.land (Z.shiftl x 1) 255)
         (if Z.eqb (Z.land x 128) 0 then 0 else 0x87).

Definition gf_mul_bit (a b bit : Z) : Z :=
  if Z.eqb (Z.land (Z.shiftr b bit) 1) 0 then 0 else a.

(** Unrolled 8-step GF(2^8) multiplication modulo 0x187. *)
Definition gf_mul (a b : Z) : Z :=
  let a0 := Z.land a 255 in
  let a1 := gf_xtime a0 in
  let a2 := gf_xtime a1 in
  let a3 := gf_xtime a2 in
  let a4 := gf_xtime a3 in
  let a5 := gf_xtime a4 in
  let a6 := gf_xtime a5 in
  let a7 := gf_xtime a6 in
  Z.lxor (gf_mul_bit a0 b 0)
  (Z.lxor (gf_mul_bit a1 b 1)
  (Z.lxor (gf_mul_bit a2 b 2)
  (Z.lxor (gf_mul_bit a3 b 3)
  (Z.lxor (gf_mul_bit a4 b 4)
  (Z.lxor (gf_mul_bit a5 b 5)
  (Z.lxor (gf_mul_bit a6 b 6)
          (gf_mul_bit a7 b 7))))))).

(** Structural exponentiation in GF(2^8). *)
Fixpoint gf_pow (a : Z) (n : nat) : Z :=
  match n with
  | O => 1
  | S k => gf_mul a (gf_pow a k)
  end.

(** Binary exponentiation for fast vm_compute evaluation. *)
Fixpoint gf_pow_pos (a : Z) (p : positive) : Z :=
  match p with
  | xH => Z.land a 255
  | xO q => let h := gf_pow_pos a q in gf_mul h h
  | xI q => let h := gf_pow_pos a q in gf_mul a (gf_mul h h)
  end.

Definition gf_pow_fast (a : Z) (n : nat) : Z :=
  match N.of_nat n with
  | N0 => 1
  | Npos p => gf_pow_pos a p
  end.

(** Fixed-schedule addition chain x^254 = x^{-1} (with 0 -> 0). *)
Definition gf_inv (x : Z) : Z :=
  let x2   := gf_mul x x in
  let x3   := gf_mul x2 x in
  let x6   := gf_mul x3 x3 in
  let x12  := gf_mul x6 x6 in
  let x14  := gf_mul x12 x2 in
  let x15  := gf_mul x14 x in
  let x30  := gf_mul x15 x15 in
  let x60  := gf_mul x30 x30 in
  let x120 := gf_mul x60 x60 in
  let x240 := gf_mul x120 x120 in
  gf_mul x240 x14.

Arguments gf_xtime : simpl never.
Arguments gf_mul : simpl never.
Arguments gf_inv : simpl never.

(** Byte bounds and additive group laws. *)
Lemma valid_byte_testbit_hi : forall x n : Z,
  valid_byte x -> 8 <= n -> Z.testbit x n = false.
Proof.
  intros x n [Hlo Hhi] Hn.
  apply Z.bits_above_log2; [lia |].
  assert (Hlog : Z.log2 x < 8).
  { destruct (Z.eq_dec x 0) as [-> | Hnz].
    - simpl; lia.
    - apply Z.log2_lt_pow2; lia. }
  lia.
Qed.

Lemma bounded_from_bits : forall x : Z,
  0 <= x -> (forall n, 8 <= n -> Z.testbit x n = false) -> valid_byte x.
Proof.
  intros x Hnonneg Hhi.
  unfold valid_byte; split; [exact Hnonneg |].
  destruct (Z.eq_dec x 0) as [-> | Hnz]; [lia |].
  assert (Hpos : 0 < x) by lia.
  assert (Hlt : Z.log2 x < 8).
  { destruct (Z_lt_ge_dec (Z.log2 x) 8) as [H | H]; [exact H |].
    pose proof (Z.bit_log2 x Hpos) as Hb.
    rewrite (Hhi (Z.log2 x) ltac:(lia)) in Hb. discriminate. }
  apply Z.log2_lt_pow2 in Hlt; [| exact Hpos].
  change (2 ^ 8) with 256 in Hlt. exact Hlt.
Qed.

Lemma gf_add_bound : forall a b : Z,
  valid_byte a -> valid_byte b -> valid_byte (gf_add a b).
Proof.
  intros a b Ha Hb.
  unfold gf_add.
  apply bounded_from_bits.
  - apply Z.lxor_nonneg; split; unfold valid_byte in *; lia.
  - intros n Hn.
    rewrite Z.lxor_spec, (valid_byte_testbit_hi a n Ha Hn), (valid_byte_testbit_hi b n Hb Hn).
    reflexivity.
Qed.

Theorem gf_add_comm : forall a b : Z, gf_add a b = gf_add b a.
Proof. intros a b. unfold gf_add. apply Z.lxor_comm. Qed.

Theorem gf_add_assoc : forall a b c : Z, gf_add (gf_add a b) c = gf_add a (gf_add b c).
Proof. intros a b c. unfold gf_add. apply Z.lxor_assoc. Qed.

Lemma gf_add_0_l : forall a : Z, gf_add 0 a = a.
Proof. intro a. unfold gf_add. apply Z.lxor_0_l. Qed.

Lemma gf_add_0_r : forall a : Z, gf_add a 0 = a.
Proof. intro a. unfold gf_add. apply Z.lxor_0_r. Qed.

Lemma gf_add_self : forall a : Z, gf_add a a = 0.
Proof. intro a. unfold gf_add. apply Z.lxor_nilpotent. Qed.

Theorem gf_add_cancel : forall a b : Z, gf_add (gf_add a b) b = a.
Proof.
  intros a b. rewrite gf_add_assoc, gf_add_self, gf_add_0_r. reflexivity.
Qed.

Lemma gf_add_eq_0 : forall a b : Z, gf_add a b = 0 <-> a = b.
Proof.
  intros a b. split; intro H.
  - pose proof (f_equal (fun z => gf_add z b) H) as H1.
    cbv beta in H1.
    rewrite gf_add_cancel, gf_add_0_l in H1. exact H1.
  - subst. apply gf_add_self.
Qed.

Lemma gf_add_interchange : forall a b c d : Z,
  gf_add (gf_add a b) (gf_add c d) = gf_add (gf_add a c) (gf_add b d).
Proof.
  intros a b c d.
  rewrite !gf_add_assoc. f_equal.
  rewrite <- !gf_add_assoc. f_equal.
  apply gf_add_comm.
Qed.

(** Bounds and linearity of gf_xtime. *)
Lemma gf_xtime_bound : forall x : Z, valid_byte x -> valid_byte (gf_xtime x).
Proof.
  intros x Hx.
  assert (H : forallb (fun a => (0 <=? gf_xtime a) && (gf_xtime a <? 256)) all_bytes = true)
    by (vm_compute; reflexivity).
  pose proof (forall_byte_reflect _ H x Hx) as H1.
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in H1. exact H1.
Qed.

Lemma gf_xtime_linear : forall a b : Z,
  valid_byte a -> valid_byte b ->
  gf_xtime (gf_add a b) = gf_add (gf_xtime a) (gf_xtime b).
Proof.
  intros a b Ha Hb.
  assert (H : forallb (fun x => forallb (fun y =>
    Z.eqb (gf_xtime (gf_add x y)) (gf_add (gf_xtime x) (gf_xtime y))) all_bytes) all_bytes = true)
    by (vm_compute; reflexivity).
  pose proof (forall_byte2_reflect _ H a b Ha Hb) as H1.
  apply Z.eqb_eq in H1. exact H1.
Qed.

(** Bounds, commutativity, identity, and distributivity for gf_mul. *)
Lemma gf_mul_bound : forall a b : Z,
  valid_byte a -> valid_byte b -> valid_byte (gf_mul a b).
Proof.
  intros a b Ha Hb.
  assert (H : forallb (fun x => forallb (fun y =>
    (0 <=? gf_mul x y) && (gf_mul x y <? 256)) all_bytes) all_bytes = true)
    by (vm_compute; reflexivity).
  pose proof (forall_byte2_reflect _ H a b Ha Hb) as H1.
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in H1. exact H1.
Qed.

Theorem gf_mul_comm : forall a b : Z,
  valid_byte a -> valid_byte b -> gf_mul a b = gf_mul b a.
Proof.
  intros a b Ha Hb.
  assert (H : forallb (fun x => forallb (fun y =>
    Z.eqb (gf_mul x y) (gf_mul y x)) all_bytes) all_bytes = true)
    by (vm_compute; reflexivity).
  pose proof (forall_byte2_reflect _ H a b Ha Hb) as H1.
  apply Z.eqb_eq in H1. exact H1.
Qed.

Lemma gf_mul_0_l : forall b : Z, valid_byte b -> gf_mul 0 b = 0.
Proof.
  intros b Hb.
  assert (H : forallb (fun y => Z.eqb (gf_mul 0 y) 0) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H b Hb).
Qed.

Lemma gf_mul_0_r : forall a : Z, valid_byte a -> gf_mul a 0 = 0.
Proof.
  intros a Ha. rewrite gf_mul_comm; [apply gf_mul_0_l; exact Ha | exact Ha | unfold valid_byte; lia].
Qed.

Lemma gf_mul_1_l : forall b : Z, valid_byte b -> gf_mul 1 b = b.
Proof.
  intros b Hb.
  assert (H : forallb (fun y => Z.eqb (gf_mul 1 y) y) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H b Hb).
Qed.

Lemma gf_mul_1_r : forall a : Z, valid_byte a -> gf_mul a 1 = a.
Proof.
  intros a Ha. rewrite gf_mul_comm; [apply gf_mul_1_l; exact Ha | exact Ha | unfold valid_byte; lia].
Qed.

Lemma gf_mul_bit_linear_l : forall x y b bit : Z,
  gf_mul_bit (gf_add x y) b bit = gf_add (gf_mul_bit x b bit) (gf_mul_bit y b bit).
Proof.
  intros x y b bit. unfold gf_mul_bit.
  destruct (Z.eqb (Z.land (Z.shiftr b bit) 1) 0); [symmetry; apply gf_add_0_l | reflexivity].
Qed.

Lemma gf_land_255_id : forall x : Z, valid_byte x -> Z.land x 255 = x.
Proof.
  intros x Hx.
  assert (H : forallb (fun a => Z.eqb (Z.land a 255) a) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H x Hx).
Qed.

Theorem gf_mul_distrib_r : forall a b c : Z,
  valid_byte a -> valid_byte b -> valid_byte c ->
  gf_mul (gf_add a b) c = gf_add (gf_mul a c) (gf_mul b c).
Proof.
  intros a b c Ha Hb Hc.
  unfold gf_mul.
  pose proof (gf_add_bound a b Ha Hb) as Hab.
  rewrite (gf_land_255_id (gf_add a b) Hab), (gf_land_255_id a Ha), (gf_land_255_id b Hb).
  pose proof (gf_xtime_bound a Ha) as Ha1.
  pose proof (gf_xtime_bound b Hb) as Hb1.
  pose proof (gf_xtime_bound _ Ha1) as Ha2.
  pose proof (gf_xtime_bound _ Hb1) as Hb2.
  pose proof (gf_xtime_bound _ Ha2) as Ha3.
  pose proof (gf_xtime_bound _ Hb2) as Hb3.
  pose proof (gf_xtime_bound _ Ha3) as Ha4.
  pose proof (gf_xtime_bound _ Hb3) as Hb4.
  pose proof (gf_xtime_bound _ Ha4) as Ha5.
  pose proof (gf_xtime_bound _ Hb4) as Hb5.
  pose proof (gf_xtime_bound _ Ha5) as Ha6.
  pose proof (gf_xtime_bound _ Hb5) as Hb6.
  rewrite (gf_xtime_linear a b Ha Hb).
  rewrite (gf_xtime_linear _ _ Ha1 Hb1).
  rewrite (gf_xtime_linear _ _ Ha2 Hb2).
  rewrite (gf_xtime_linear _ _ Ha3 Hb3).
  rewrite (gf_xtime_linear _ _ Ha4 Hb4).
  rewrite (gf_xtime_linear _ _ Ha5 Hb5).
  rewrite (gf_xtime_linear _ _ Ha6 Hb6).
  change Z.lxor with gf_add.
  rewrite !gf_mul_bit_linear_l.
  symmetry.
  rewrite gf_add_interchange; f_equal.
  rewrite gf_add_interchange; f_equal.
  rewrite gf_add_interchange; f_equal.
  rewrite gf_add_interchange; f_equal.
  rewrite gf_add_interchange; f_equal.
  rewrite gf_add_interchange; f_equal.
  apply gf_add_interchange.
Qed.

Theorem gf_mul_distrib_l : forall a b c : Z,
  valid_byte a -> valid_byte b -> valid_byte c ->
  gf_mul a (gf_add b c) = gf_add (gf_mul a b) (gf_mul a c).
Proof.
  intros a b c Ha Hb Hc.
  rewrite (gf_mul_comm a (gf_add b c) Ha (gf_add_bound b c Hb Hc)).
  rewrite (gf_mul_distrib_r b c a Hb Hc Ha).
  rewrite (gf_mul_comm b a Hb Ha), (gf_mul_comm c a Hc Ha).
  reflexivity.
Qed.

(** Associativity via 8-element F_2-basis decomposition (512 basis checks). *)
Definition basis_bytes : list Z := [1; 2; 4; 8; 16; 32; 64; 128].

Lemma byte_basis_decomp : forall x : Z,
  valid_byte x ->
  x = gf_add (if Z.testbit x 0 then 1 else 0)
     (gf_add (if Z.testbit x 1 then 2 else 0)
     (gf_add (if Z.testbit x 2 then 4 else 0)
     (gf_add (if Z.testbit x 3 then 8 else 0)
     (gf_add (if Z.testbit x 4 then 16 else 0)
     (gf_add (if Z.testbit x 5 then 32 else 0)
     (gf_add (if Z.testbit x 6 then 64 else 0)
             (if Z.testbit x 7 then 128 else 0))))))).
Proof.
  intros x Hx.
  assert (H : forallb (fun a =>
    Z.eqb a
      (gf_add (if Z.testbit a 0 then 1 else 0)
      (gf_add (if Z.testbit a 1 then 2 else 0)
      (gf_add (if Z.testbit a 2 then 4 else 0)
      (gf_add (if Z.testbit a 3 then 8 else 0)
      (gf_add (if Z.testbit a 4 then 16 else 0)
      (gf_add (if Z.testbit a 5 then 32 else 0)
      (gf_add (if Z.testbit a 6 then 64 else 0)
              (if Z.testbit a 7 then 128 else 0))))))))) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H x Hx).
Qed.

Lemma gf_mul_assoc_basis : forall a b c : Z,
  In a basis_bytes -> In b basis_bytes -> In c basis_bytes ->
  gf_mul (gf_mul a b) c = gf_mul a (gf_mul b c).
Proof.
  intros a b c Ha Hb Hc.
  assert (H : forallb (fun x => forallb (fun y => forallb (fun z =>
    Z.eqb (gf_mul (gf_mul x y) z) (gf_mul x (gf_mul y z)))
    basis_bytes) basis_bytes) basis_bytes = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H a Ha).
  rewrite forallb_forall in H. specialize (H b Hb).
  rewrite forallb_forall in H. specialize (H c Hc).
  apply Z.eqb_eq; exact H.
Qed.

Lemma basis_valid : forall x : Z, In x basis_bytes -> valid_byte x.
Proof.
  intros x H. simpl in H. unfold valid_byte.
  repeat (destruct H as [<- | H]; [lia |]). contradiction.
Qed.

Lemma gf_mul_assoc_l_basis : forall a b c : Z,
  valid_byte a -> In b basis_bytes -> In c basis_bytes ->
  gf_mul (gf_mul a b) c = gf_mul a (gf_mul b c).
Proof.
  intros a b c Ha Hb Hc.
  pose proof (basis_valid b Hb) as Hbv.
  pose proof (basis_valid c Hc) as Hcv.
  pose proof (gf_mul_bound b c Hbv Hcv) as Hbc.
  rewrite (byte_basis_decomp a Ha).
  assert (Hstep : forall x y : Z,
    valid_byte x -> valid_byte y ->
    gf_mul (gf_mul x b) c = gf_mul x (gf_mul b c) ->
    gf_mul (gf_mul y b) c = gf_mul y (gf_mul b c) ->
    gf_mul (gf_mul (gf_add x y) b) c = gf_mul (gf_add x y) (gf_mul b c)).
  { intros x y Hx Hy Hxy1 Hxy2.
    rewrite (gf_mul_distrib_r x y b Hx Hy Hbv).
    rewrite (gf_mul_distrib_r _ _ c (gf_mul_bound x b Hx Hbv) (gf_mul_bound y b Hy Hbv) Hcv).
    rewrite (gf_mul_distrib_r x y (gf_mul b c) Hx Hy Hbc).
    rewrite Hxy1, Hxy2. reflexivity. }
  assert (Hbit : forall k : Z, In k basis_bytes -> forall cond : bool,
    valid_byte (if cond then k else 0) /\
    gf_mul (gf_mul (if cond then k else 0) b) c = gf_mul (if cond then k else 0) (gf_mul b c)).
  { intros k Hk []; split.
    - apply basis_valid; exact Hk.
    - apply gf_mul_assoc_basis; assumption.
    - unfold valid_byte; lia.
    - rewrite !gf_mul_0_l; [reflexivity | exact Hbc | exact Hcv | exact Hbv]. }
  assert (H0 : In 1 basis_bytes) by (simpl; auto 10).
  assert (H1 : In 2 basis_bytes) by (simpl; auto 10).
  assert (H2 : In 4 basis_bytes) by (simpl; auto 10).
  assert (H3 : In 8 basis_bytes) by (simpl; auto 10).
  assert (H4 : In 16 basis_bytes) by (simpl; auto 10).
  assert (H5 : In 32 basis_bytes) by (simpl; auto 10).
  assert (H6 : In 64 basis_bytes) by (simpl; auto 10).
  assert (H7 : In 128 basis_bytes) by (simpl; auto 10).
  destruct (Hbit 1 H0 (Z.testbit a 0)) as [V0 E0].
  destruct (Hbit 2 H1 (Z.testbit a 1)) as [V1 E1].
  destruct (Hbit 4 H2 (Z.testbit a 2)) as [V2 E2].
  destruct (Hbit 8 H3 (Z.testbit a 3)) as [V3 E3].
  destruct (Hbit 16 H4 (Z.testbit a 4)) as [V4 E4].
  destruct (Hbit 32 H5 (Z.testbit a 5)) as [V5 E5].
  destruct (Hbit 64 H6 (Z.testbit a 6)) as [V6 E6].
  destruct (Hbit 128 H7 (Z.testbit a 7)) as [V7 E7].
  repeat (apply Hstep; [exact V0 || exact V1 || exact V2 || exact V3 || exact V4 || exact V5 || exact V6 || apply gf_add_bound; assumption |
                        repeat apply gf_add_bound; assumption |
                        assumption | ]).
  exact E7.
Qed.

Lemma gf_mul_assoc_lr_basis : forall a b c : Z,
  valid_byte a -> valid_byte b -> In c basis_bytes ->
  gf_mul (gf_mul a b) c = gf_mul a (gf_mul b c).
Proof.
  intros a b c Ha Hb Hc.
  pose proof (basis_valid c Hc) as Hcv.
  rewrite (byte_basis_decomp b Hb).
  assert (Hstep : forall x y : Z,
    valid_byte x -> valid_byte y ->
    gf_mul (gf_mul a x) c = gf_mul a (gf_mul x c) ->
    gf_mul (gf_mul a y) c = gf_mul a (gf_mul y c) ->
    gf_mul (gf_mul a (gf_add x y)) c = gf_mul a (gf_mul (gf_add x y) c)).
  { intros x y Hx Hy Hxy1 Hxy2.
    rewrite (gf_mul_distrib_l a x y Ha Hx Hy).
    rewrite (gf_mul_distrib_r _ _ c (gf_mul_bound a x Ha Hx) (gf_mul_bound a y Ha Hy) Hcv).
    rewrite (gf_mul_distrib_r x y c Hx Hy Hcv).
    rewrite (gf_mul_distrib_l a _ _ Ha (gf_mul_bound x c Hx Hcv) (gf_mul_bound y c Hy Hcv)).
    rewrite Hxy1, Hxy2. reflexivity. }
  assert (Hbit : forall k : Z, In k basis_bytes -> forall cond : bool,
    valid_byte (if cond then k else 0) /\
    gf_mul (gf_mul a (if cond then k else 0)) c = gf_mul a (gf_mul (if cond then k else 0) c)).
  { intros k Hk []; split.
    - apply basis_valid; exact Hk.
    - apply gf_mul_assoc_l_basis; assumption.
    - unfold valid_byte; lia.
    - rewrite (gf_mul_0_r a Ha), (gf_mul_0_l c Hcv), (gf_mul_0_r a Ha).
      reflexivity. }
  assert (H0 : In 1 basis_bytes) by (simpl; auto 10).
  assert (H1 : In 2 basis_bytes) by (simpl; auto 10).
  assert (H2 : In 4 basis_bytes) by (simpl; auto 10).
  assert (H3 : In 8 basis_bytes) by (simpl; auto 10).
  assert (H4 : In 16 basis_bytes) by (simpl; auto 10).
  assert (H5 : In 32 basis_bytes) by (simpl; auto 10).
  assert (H6 : In 64 basis_bytes) by (simpl; auto 10).
  assert (H7 : In 128 basis_bytes) by (simpl; auto 10).
  destruct (Hbit 1 H0 (Z.testbit b 0)) as [V0 E0].
  destruct (Hbit 2 H1 (Z.testbit b 1)) as [V1 E1].
  destruct (Hbit 4 H2 (Z.testbit b 2)) as [V2 E2].
  destruct (Hbit 8 H3 (Z.testbit b 3)) as [V3 E3].
  destruct (Hbit 16 H4 (Z.testbit b 4)) as [V4 E4].
  destruct (Hbit 32 H5 (Z.testbit b 5)) as [V5 E5].
  destruct (Hbit 64 H6 (Z.testbit b 6)) as [V6 E6].
  destruct (Hbit 128 H7 (Z.testbit b 7)) as [V7 E7].
  repeat (apply Hstep; [exact V0 || exact V1 || exact V2 || exact V3 || exact V4 || exact V5 || exact V6 || apply gf_add_bound; assumption |
                        repeat apply gf_add_bound; assumption |
                        assumption | ]).
  exact E7.
Qed.

Theorem gf_mul_assoc : forall a b c : Z,
  valid_byte a -> valid_byte b -> valid_byte c ->
  gf_mul (gf_mul a b) c = gf_mul a (gf_mul b c).
Proof.
  intros a b c Ha Hb Hc.
  rewrite (byte_basis_decomp c Hc).
  assert (Hstep : forall x y : Z,
    valid_byte x -> valid_byte y ->
    gf_mul (gf_mul a b) x = gf_mul a (gf_mul b x) ->
    gf_mul (gf_mul a b) y = gf_mul a (gf_mul b y) ->
    gf_mul (gf_mul a b) (gf_add x y) = gf_mul a (gf_mul b (gf_add x y))).
  { intros x y Hx Hy Hxy1 Hxy2.
    rewrite (gf_mul_distrib_l (gf_mul a b) x y (gf_mul_bound a b Ha Hb) Hx Hy).
    rewrite (gf_mul_distrib_l b x y Hb Hx Hy).
    rewrite (gf_mul_distrib_l a _ _ Ha (gf_mul_bound b x Hb Hx) (gf_mul_bound b y Hb Hy)).
    rewrite Hxy1, Hxy2. reflexivity. }
  assert (Hbit : forall k : Z, In k basis_bytes -> forall cond : bool,
    valid_byte (if cond then k else 0) /\
    gf_mul (gf_mul a b) (if cond then k else 0) = gf_mul a (gf_mul b (if cond then k else 0))).
  { intros k Hk []; split.
    - apply basis_valid; exact Hk.
    - apply gf_mul_assoc_lr_basis; assumption.
    - unfold valid_byte; lia.
    - rewrite (gf_mul_0_r (gf_mul a b) (gf_mul_bound a b Ha Hb)),
              (gf_mul_0_r b Hb), (gf_mul_0_r a Ha).
      reflexivity. }
  assert (H0 : In 1 basis_bytes) by (simpl; auto 10).
  assert (H1 : In 2 basis_bytes) by (simpl; auto 10).
  assert (H2 : In 4 basis_bytes) by (simpl; auto 10).
  assert (H3 : In 8 basis_bytes) by (simpl; auto 10).
  assert (H4 : In 16 basis_bytes) by (simpl; auto 10).
  assert (H5 : In 32 basis_bytes) by (simpl; auto 10).
  assert (H6 : In 64 basis_bytes) by (simpl; auto 10).
  assert (H7 : In 128 basis_bytes) by (simpl; auto 10).
  destruct (Hbit 1 H0 (Z.testbit c 0)) as [V0 E0].
  destruct (Hbit 2 H1 (Z.testbit c 1)) as [V1 E1].
  destruct (Hbit 4 H2 (Z.testbit c 2)) as [V2 E2].
  destruct (Hbit 8 H3 (Z.testbit c 3)) as [V3 E3].
  destruct (Hbit 16 H4 (Z.testbit c 4)) as [V4 E4].
  destruct (Hbit 32 H5 (Z.testbit c 5)) as [V5 E5].
  destruct (Hbit 64 H6 (Z.testbit c 6)) as [V6 E6].
  destruct (Hbit 128 H7 (Z.testbit c 7)) as [V7 E7].
  repeat (apply Hstep; [exact V0 || exact V1 || exact V2 || exact V3 || exact V4 || exact V5 || exact V6 || apply gf_add_bound; assumption |
                        repeat apply gf_add_bound; assumption |
                        assumption | ]).
  exact E7.
Qed.

(** Exponentiation lemmas and equivalence with binary exponentiation. *)
Lemma gf_pow_S : forall a : Z, forall n : nat,
  gf_pow a (S n) = gf_mul a (gf_pow a n).
Proof. reflexivity. Qed.

Lemma gf_pow_bound : forall a : Z, forall n : nat,
  valid_byte a -> valid_byte (gf_pow a n).
Proof.
  intros a n Ha. induction n as [| k IH]; simpl.
  - unfold valid_byte; lia.
  - apply gf_mul_bound; assumption.
Qed.

Lemma gf_pow_add : forall a : Z, forall m n : nat,
  valid_byte a ->
  gf_pow a (m + n) = gf_mul (gf_pow a m) (gf_pow a n).
Proof.
  intros a m n Ha. induction m as [| k IH]; simpl.
  - symmetry. apply gf_mul_1_l, gf_pow_bound; exact Ha.
  - rewrite IH, gf_mul_assoc; [reflexivity | exact Ha | apply gf_pow_bound; exact Ha | apply gf_pow_bound; exact Ha].
Qed.

Lemma gf_pow_1 : forall n : nat, gf_pow 1 n = 1.
Proof.
  induction n as [| k IH]; simpl; [reflexivity |].
  rewrite IH. vm_compute; reflexivity.
Qed.

Lemma gf_pow_mul : forall a : Z, forall m n : nat,
  valid_byte a ->
  gf_pow (gf_pow a m) n = gf_pow a (m * n).
Proof.
  intros a m n Ha. induction n as [| k IH]; simpl.
  - rewrite Nat.mul_0_r. reflexivity.
  - rewrite IH, <- gf_pow_add; [| exact Ha].
    f_equal. lia.
Qed.

Lemma gf_pow_pos_eq : forall a : Z, forall p : positive,
  valid_byte a ->
  gf_pow_pos a p = gf_pow a (Pos.to_nat p).
Proof.
  intros a p Ha. induction p as [q IH | q IH |]; cbn [gf_pow_pos].
  - rewrite IH, Pos2Nat.inj_xI. cbn [gf_pow].
    replace (2 * Pos.to_nat q)%nat with (Pos.to_nat q + Pos.to_nat q)%nat by lia.
    rewrite gf_pow_add; [reflexivity | exact Ha].
  - rewrite IH, Pos2Nat.inj_xO.
    replace (2 * Pos.to_nat q)%nat with (Pos.to_nat q + Pos.to_nat q)%nat by lia.
    rewrite gf_pow_add; [reflexivity | exact Ha].
  - simpl. rewrite gf_land_255_id; [| exact Ha].
    rewrite gf_mul_1_r; [reflexivity | exact Ha].
Qed.

Lemma gf_pow_fast_eq : forall a : Z, forall n : nat,
  valid_byte a ->
  gf_pow_fast a n = gf_pow a n.
Proof.
  intros a n Ha. unfold gf_pow_fast.
  destruct n as [| k]; simpl; [reflexivity |].
  rewrite gf_pow_pos_eq; [| exact Ha].
  rewrite SuccNat2Pos.id_succ. reflexivity.
Qed.

Lemma gf_pow_fast_bound : forall a : Z, forall n : nat,
  valid_byte a -> valid_byte (gf_pow_fast a n).
Proof.
  intros a n Ha. rewrite gf_pow_fast_eq; [apply gf_pow_bound; exact Ha | exact Ha].
Qed.

(** Multiplicative inverse theorems and integral domain property. *)
Theorem gf_inv_bound : forall x : Z, valid_byte x -> valid_byte (gf_inv x).
Proof.
  intros x Hx.
  assert (H : forallb (fun a => (0 <=? gf_inv a) && (gf_inv a <? 256)) all_bytes = true)
    by (vm_compute; reflexivity).
  pose proof (forall_byte_reflect _ H x Hx) as H1.
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in H1. exact H1.
Qed.

Theorem gf_inv_0 : gf_inv 0 = 0.
Proof. vm_compute. reflexivity. Qed.

Theorem gf_mul_inv_r : forall x : Z,
  valid_byte x -> x <> 0 -> gf_mul x (gf_inv x) = 1.
Proof.
  intros x Hx Hnz.
  assert (H : forallb (fun a => Z.eqb a 0 || Z.eqb (gf_mul a (gf_inv a)) 1) all_bytes = true)
    by (vm_compute; reflexivity).
  pose proof (forall_byte_reflect _ H x Hx) as H1.
  rewrite orb_true_iff, !Z.eqb_eq in H1.
  destruct H1 as [Hz | Hone]; [contradiction | exact Hone].
Qed.

Lemma gf_mul_inv_l : forall x : Z,
  valid_byte x -> x <> 0 -> gf_mul (gf_inv x) x = 1.
Proof.
  intros x Hx Hnz.
  rewrite gf_mul_comm; [apply gf_mul_inv_r; assumption | apply gf_inv_bound; exact Hx | exact Hx].
Qed.

Theorem gf_inv_eq_pow254 : forall x : Z,
  valid_byte x -> gf_inv x = gf_pow x 254.
Proof.
  intros x Hx.
  rewrite <- gf_pow_fast_eq; [| exact Hx].
  assert (H : forallb (fun a => Z.eqb (gf_inv a) (gf_pow_fast a 254)) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H x Hx).
Qed.

Theorem gf_inv_involutive : forall x : Z, valid_byte x -> gf_inv (gf_inv x) = x.
Proof.
  intros x Hx.
  assert (H : forallb (fun a => Z.eqb (gf_inv (gf_inv a)) a) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H x Hx).
Qed.

Lemma gf_mul_eq_0 : forall a b : Z,
  valid_byte a -> valid_byte b -> gf_mul a b = 0 -> a = 0 \/ b = 0.
Proof.
  intros a b Ha Hb Hab.
  destruct (Z.eq_dec a 0) as [-> | Hanz]; [left; reflexivity |].
  right.
  pose proof (f_equal (gf_mul (gf_inv a)) Hab) as H1.
  rewrite <- gf_mul_assoc in H1; [| apply gf_inv_bound; exact Ha | exact Ha | exact Hb].
  rewrite (gf_mul_inv_l a Ha Hanz) in H1.
  rewrite (gf_mul_1_l b Hb) in H1.
  rewrite (gf_mul_0_r (gf_inv a) (gf_inv_bound a Ha)) in H1.
  exact H1.
Qed.

Lemma gf_mul_nonzero : forall a b : Z,
  valid_byte a -> valid_byte b -> a <> 0 -> b <> 0 -> gf_mul a b <> 0.
Proof.
  intros a b Ha Hb Hanz Hbnz H0.
  destruct (gf_mul_eq_0 a b Ha Hb H0); contradiction.
Qed.

Lemma gf_pow_nonzero : forall a : Z, forall n : nat,
  valid_byte a -> a <> 0 -> gf_pow a n <> 0.
Proof.
  intros a n Ha Hnz. induction n as [| k IH]; simpl.
  - discriminate.
  - apply gf_mul_nonzero; [exact Ha | apply gf_pow_bound; exact Ha | exact Hnz | exact IH].
Qed.

Lemma gf_inv_nonzero : forall a : Z,
  valid_byte a -> a <> 0 -> gf_inv a <> 0.
Proof.
  intros a Ha Hnz H0.
  pose proof (gf_mul_inv_r a Ha Hnz) as H1.
  rewrite H0, gf_mul_0_r in H1; [discriminate | exact Ha].
Qed.

Lemma gf_pow_mul_inv : forall a : Z, forall n : nat,
  valid_byte a -> a <> 0 ->
  gf_mul (gf_pow a n) (gf_pow (gf_inv a) n) = 1.
Proof.
  intros a n Ha Hnz. induction n as [| k IH]; simpl.
  - vm_compute; reflexivity.
  - pose proof (gf_inv_bound a Ha) as Hi.
    pose proof (gf_pow_bound a k Ha) as Hpk.
    pose proof (gf_pow_bound (gf_inv a) k Hi) as Hpik.
    rewrite (gf_mul_assoc a (gf_pow a k) _ Ha Hpk (gf_mul_bound _ _ Hi Hpik)).
    rewrite <- (gf_mul_assoc (gf_pow a k) (gf_inv a) (gf_pow (gf_inv a) k) Hpk Hi Hpik).
    rewrite (gf_mul_comm (gf_pow a k) (gf_inv a) Hpk Hi).
    rewrite (gf_mul_assoc (gf_inv a) (gf_pow a k) (gf_pow (gf_inv a) k) Hi Hpk Hpik).
    rewrite IH, (gf_mul_1_r (gf_inv a) Hi).
    apply gf_mul_inv_r; assumption.
Qed.

Lemma gf_pow_255 : forall x : Z,
  valid_byte x -> x <> 0 -> gf_pow x 255 = 1.
Proof.
  intros x Hx Hnz.
  rewrite (gf_pow_S x 254).
  rewrite <- (gf_inv_eq_pow254 x Hx).
  apply gf_mul_inv_r; assumption.
Qed.

Lemma gf_pow_mod_255 : forall a : Z, forall n : nat,
  valid_byte a -> a <> 0 ->
  gf_pow a n = gf_pow a (n mod 255).
Proof.
  intros a n Ha Hnz.
  pose proof (Nat.div_mod n 255 ltac:(lia)) as Hdm.
  rewrite Hdm at 1.
  rewrite gf_pow_add; [| exact Ha].
  rewrite <- gf_pow_mul; [| exact Ha].
  rewrite (gf_pow_255 a Ha Hnz).
  rewrite gf_pow_1.
  apply gf_mul_1_l, gf_pow_bound; exact Ha.
Qed.

(** Primitive element relations and exact multiplicative orders = 255. *)
Lemma gf_beta_eq : gf_pow gf_alpha 11 = gf_beta.
Proof. vm_compute. reflexivity. Qed.

Lemma gf_gamma_eq : gf_pow gf_alpha 117 = gf_gamma.
Proof. vm_compute. reflexivity. Qed.

Theorem gf_alpha_order_255 :
  gf_pow gf_alpha 255 = 1 /\
  (forall k : nat, (1 <= k < 255)%nat -> gf_pow gf_alpha k <> 1).
Proof.
  split.
  - rewrite <- gf_pow_fast_eq; [vm_compute; reflexivity | unfold gf_alpha, valid_byte; lia].
  - assert (H : forallb (fun k => negb (Z.eqb (gf_pow_fast gf_alpha k) 1)) (seq 1 254) = true)
      by (vm_compute; reflexivity).
    intros k Hk.
    rewrite <- gf_pow_fast_eq; [| unfold gf_alpha, valid_byte; lia].
    rewrite forallb_forall in H.
    assert (Hin : In k (seq 1 254)) by (apply in_seq; lia).
    specialize (H k Hin).
    rewrite negb_true_iff, Z.eqb_neq in H. exact H.
Qed.

Theorem gf_beta_order_255 :
  gf_pow gf_beta 255 = 1 /\
  (forall k : nat, (1 <= k < 255)%nat -> gf_pow gf_beta k <> 1).
Proof.
  split.
  - rewrite <- gf_pow_fast_eq; [vm_compute; reflexivity | unfold gf_beta, valid_byte; lia].
  - assert (H : forallb (fun k => negb (Z.eqb (gf_pow_fast gf_beta k) 1)) (seq 1 254) = true)
      by (vm_compute; reflexivity).
    intros k Hk.
    rewrite <- gf_pow_fast_eq; [| unfold gf_beta, valid_byte; lia].
    rewrite forallb_forall in H.
    assert (Hin : In k (seq 1 254)) by (apply in_seq; lia).
    specialize (H k Hin).
    rewrite negb_true_iff, Z.eqb_neq in H. exact H.
Qed.

(** gamma = alpha^117 has exact multiplicative order 85 = 255 / gcd(117, 255),
    and degree 8 over GF(2) since 85 divides 2^8 - 1 = 255 and no smaller 2^d - 1. *)
Theorem gf_gamma_order_85 :
  gf_pow gf_gamma 85 = 1 /\
  (forall k : nat, (1 <= k < 85)%nat -> gf_pow gf_gamma k <> 1).
Proof.
  split.
  - rewrite <- gf_pow_fast_eq; [vm_compute; reflexivity | unfold gf_gamma, valid_byte; lia].
  - assert (H : forallb (fun k => negb (Z.eqb (gf_pow_fast gf_gamma k) 1)) (seq 1 84) = true)
      by (vm_compute; reflexivity).
    intros k Hk.
    rewrite <- gf_pow_fast_eq; [| unfold gf_gamma, valid_byte; lia].
    rewrite forallb_forall in H.
    assert (Hin : In k (seq 1 84)) by (apply in_seq; lia).
    specialize (H k Hin).
    rewrite negb_true_iff, Z.eqb_neq in H. exact H.
Qed.

Lemma gf_beta_pow_inj : forall i j : nat,
  (i < 255)%nat -> (j < 255)%nat ->
  gf_pow gf_beta i = gf_pow gf_beta j -> i = j.
Proof.
  assert (Hlt : forall a b : nat, (a < b)%nat -> (b < 255)%nat ->
    gf_pow gf_beta a <> gf_pow gf_beta b).
  { intros a b Hab Hb Heq.
    assert (Hbv : valid_byte gf_beta) by (unfold gf_beta, valid_byte; lia).
    assert (Hbnz : gf_beta <> 0) by (unfold gf_beta; discriminate).
    replace b with (a + (b - a))%nat in Heq by lia.
    rewrite gf_pow_add in Heq; [| exact Hbv].
    pose proof (f_equal (gf_mul (gf_inv (gf_pow gf_beta a))) Heq) as H1.
    pose proof (gf_pow_bound gf_beta a Hbv) as Hpa.
    pose proof (gf_pow_nonzero gf_beta a Hbv Hbnz) as Hpanz.
    pose proof (gf_inv_bound _ Hpa) as Hipa.
    pose proof (gf_pow_bound gf_beta (b - a) Hbv) as Hpba.
    rewrite (gf_mul_inv_l _ Hpa Hpanz) in H1.
    rewrite <- (gf_mul_assoc _ _ _ Hipa Hpa Hpba) in H1.
    rewrite (gf_mul_inv_l _ Hpa Hpanz) in H1.
    rewrite (gf_mul_1_l _ Hpba) in H1.
    destruct gf_beta_order_255 as [_ Hord].
    apply (Hord (b - a)%nat ltac:(lia)). symmetry; exact H1. }
  intros i j Hi Hj Heq.
  destruct (Nat.lt_trichotomy i j) as [H | [H | H]].
  - exfalso. exact (Hlt i j H Hj Heq).
  - exact H.
  - exfalso. exact (Hlt j i H Hi (eq_sym Heq)).
Qed.

(** * Berlekamp Dual-Basis Representation (CCSDS 131.0-B-5 Annex F)
 *
 * Exact 4-way synchronized basis vectors matching CCSDS_131_133_MANIFEST.json
 * and scripts/check_spec_sync.py.
 *)
Definition tal_conv_to_dual : list Z :=
  [0x8d; 0xef; 0xec; 0x86; 0xfa; 0x99; 0xaf; 0x7b].

Definition tal1_dual_to_conv : list Z :=
  [0xc5; 0x42; 0x2e; 0xfd; 0xf0; 0x79; 0xac; 0xcc].

(** Field trace Tr_{GF(2^8)/GF(2)}(x) = sum_{k=0}^7 x^{2^k}. *)
Definition gf_trace (x : Z) : Z :=
  let x0 := Z.land x 255 in
  let x1 := gf_mul x0 x0 in
  let x2 := gf_mul x1 x1 in
  let x3 := gf_mul x2 x2 in
  let x4 := gf_mul x3 x3 in
  let x5 := gf_mul x4 x4 in
  let x6 := gf_mul x5 x5 in
  let x7 := gf_mul x6 x6 in
  gf_add x0 (gf_add x1 (gf_add x2 (gf_add x3 (gf_add x4 (gf_add x5 (gf_add x6 x7)))))).

Definition bit_sel (x pos val : Z) : Z :=
  if Z.eqb (Z.land (Z.shiftr x pos) 1) 0 then 0 else val.

Definition apply_basis_table (tab : list Z) (x : Z) : Z :=
  gf_add (bit_sel x 7 (nth 0 tab 0))
  (gf_add (bit_sel x 6 (nth 1 tab 0))
  (gf_add (bit_sel x 5 (nth 2 tab 0))
  (gf_add (bit_sel x 4 (nth 3 tab 0))
  (gf_add (bit_sel x 3 (nth 4 tab 0))
  (gf_add (bit_sel x 2 (nth 5 tab 0))
  (gf_add (bit_sel x 1 (nth 6 tab 0))
          (bit_sel x 0 (nth 7 tab 0)))))))).

Definition conv_to_dual (u : Z) : Z := apply_basis_table tal_conv_to_dual u.
Definition dual_to_conv (z : Z) : Z := apply_basis_table tal1_dual_to_conv z.

Definition conv_to_dual_trace (u : Z) : Z :=
  Z.lor (Z.shiftl (gf_trace (gf_mul u (gf_pow_fast gf_gamma 0))) 7)
  (Z.lor (Z.shiftl (gf_trace (gf_mul u (gf_pow_fast gf_gamma 1))) 6)
  (Z.lor (Z.shiftl (gf_trace (gf_mul u (gf_pow_fast gf_gamma 2))) 5)
  (Z.lor (Z.shiftl (gf_trace (gf_mul u (gf_pow_fast gf_gamma 3))) 4)
  (Z.lor (Z.shiftl (gf_trace (gf_mul u (gf_pow_fast gf_gamma 4))) 3)
  (Z.lor (Z.shiftl (gf_trace (gf_mul u (gf_pow_fast gf_gamma 5))) 2)
  (Z.lor (Z.shiftl (gf_trace (gf_mul u (gf_pow_fast gf_gamma 6))) 1)
         (gf_trace (gf_mul u (gf_pow_fast gf_gamma 7))))))))).

Lemma conv_to_dual_bound : forall u : Z, valid_byte u -> valid_byte (conv_to_dual u).
Proof.
  intros u Hu.
  assert (H : forallb (fun a => (0 <=? conv_to_dual a) && (conv_to_dual a <? 256)) all_bytes = true)
    by (vm_compute; reflexivity).
  pose proof (forall_byte_reflect _ H u Hu) as H1.
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in H1. exact H1.
Qed.

Lemma dual_to_conv_bound : forall z : Z, valid_byte z -> valid_byte (dual_to_conv z).
Proof.
  intros z Hz.
  assert (H : forallb (fun a => (0 <=? dual_to_conv a) && (dual_to_conv a <? 256)) all_bytes = true)
    by (vm_compute; reflexivity).
  pose proof (forall_byte_reflect _ H z Hz) as H1.
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in H1. exact H1.
Qed.

Theorem dual_basis_trace_orthogonal : forall j m : nat,
  (j < 8)%nat -> (m < 8)%nat ->
  gf_trace (gf_mul (nth j tal1_dual_to_conv 0) (gf_pow gf_gamma m)) =
  if Nat.eqb j m then 1 else 0.
Proof.
  intros j m Hj Hm.
  rewrite <- gf_pow_fast_eq; [| unfold gf_gamma, valid_byte; lia].
  assert (H : forallb (fun jj => forallb (fun mm =>
    Z.eqb (gf_trace (gf_mul (nth jj tal1_dual_to_conv 0) (gf_pow_fast gf_gamma mm)))
          (if Nat.eqb jj mm then 1 else 0)) (seq 0 8)) (seq 0 8) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in H.
  specialize (H j ltac:(apply in_seq; lia)).
  rewrite forallb_forall in H.
  specialize (H m ltac:(apply in_seq; lia)).
  apply Z.eqb_eq in H. exact H.
Qed.

Theorem conv_to_dual_eq_trace : forall u : Z,
  valid_byte u -> conv_to_dual u = conv_to_dual_trace u.
Proof.
  intros u Hu.
  assert (H : forallb (fun a => Z.eqb (conv_to_dual a) (conv_to_dual_trace a)) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H u Hu).
Qed.

Theorem dual_to_conv_conv_to_dual_id : forall x : Z,
  valid_byte x -> dual_to_conv (conv_to_dual x) = x.
Proof.
  intros x Hx.
  assert (H : forallb (fun a => Z.eqb (dual_to_conv (conv_to_dual a)) a) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H x Hx).
Qed.

Theorem conv_to_dual_dual_to_conv_id : forall x : Z,
  valid_byte x -> conv_to_dual (dual_to_conv x) = x.
Proof.
  intros x Hx.
  assert (H : forallb (fun a => Z.eqb (conv_to_dual (dual_to_conv a)) a) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H x Hx).
Qed.
