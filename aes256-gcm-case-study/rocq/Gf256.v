(** * GF(2^8) Field Arithmetic, AES S-Box Bijection, Rcon, and MDS Invertibility
 *
 * Formalizes GF(2^8) = F_2[x] / (x^8 + x^4 + x^3 + x + 1) (polynomial 0x11b)
 * over bounded Z in [0, 255], matching FIPS 197 Sections 4, 5.1, 5.2, 5.3,
 * the closed ACSL specification, and the constant-time C99 implementation.
 *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

(** Valid byte predicate: exact [0, 255] domain of C uint8_t. *)
Definition valid_byte (x : Z) : Prop := 0 <= x < 256.

(** 4-byte AES column word and 16-byte AES state block (column-major). *)
Record aes_word : Type := mkWord {
  wb0 : Z;
  wb1 : Z;
  wb2 : Z;
  wb3 : Z
}.

Definition valid_word (w : aes_word) : Prop :=
  valid_byte (wb0 w) /\ valid_byte (wb1 w) /\
  valid_byte (wb2 w) /\ valid_byte (wb3 w).

Record aes_block : Type := mkBlock {
  bc0 : aes_word;
  bc1 : aes_word;
  bc2 : aes_word;
  bc3 : aes_word
}.

Definition valid_block (b : aes_block) : Prop :=
  valid_word (bc0 b) /\ valid_word (bc1 b) /\
  valid_word (bc2 b) /\ valid_word (bc3 b).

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

(** GF(2^8) addition (bitwise XOR). *)
Definition gf_add (a b : Z) : Z := Z.lxor a b.

(** FIPS-197 xtime: multiplication by x = 0x02 modulo 0x11b. *)
Definition gf_xtime (x : Z) : Z :=
  Z.lxor (Z.land (Z.shiftl x 1) 255)
         (if Z.eqb (Z.land x 128) 0 then 0 else 27).

Definition gf_mul_bit (a b bit : Z) : Z :=
  if Z.eqb (Z.land (Z.shiftr b bit) 1) 0 then 0 else a.

(** Unrolled 8-step GF(2^8) multiplication. *)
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

(** Constant multipliers for MixColumns / InvMixColumns. *)
Definition gf_mul2 (x : Z) : Z := gf_xtime x.
Definition gf_mul3 (x : Z) : Z := Z.lxor (gf_xtime x) x.
Definition gf_mul9 (x : Z) : Z :=
  Z.lxor (gf_xtime (gf_xtime (gf_xtime x))) x.
Definition gf_mul11 (x : Z) : Z :=
  Z.lxor (Z.lxor (gf_xtime (gf_xtime (gf_xtime x))) (gf_xtime x)) x.
Definition gf_mul13 (x : Z) : Z :=
  Z.lxor (Z.lxor (gf_xtime (gf_xtime (gf_xtime x))) (gf_xtime (gf_xtime x))) x.
Definition gf_mul14 (x : Z) : Z :=
  Z.lxor (Z.lxor (gf_xtime (gf_xtime (gf_xtime x))) (gf_xtime (gf_xtime x))) (gf_xtime x).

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

(** Bounds, commutativity, identity, and inverse laws for gf_mul and gf_inv. *)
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

Lemma gf_add_interchange : forall a b c d : Z,
  gf_add (gf_add a b) (gf_add c d) = gf_add (gf_add a c) (gf_add b d).
Proof.
  intros a b c d.
  rewrite !gf_add_assoc. f_equal.
  rewrite <- !gf_add_assoc. f_equal.
  apply gf_add_comm.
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

(** Associativity via 8-element F_2-basis decomposition (8x8x8 = 512 checks). *)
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

(** Multiplicative inverse theorems for GF(2^8). *)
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

Theorem gf_inv_involutive : forall x : Z, valid_byte x -> gf_inv (gf_inv x) = x.
Proof.
  intros x Hx.
  assert (H : forallb (fun a => Z.eqb (gf_inv (gf_inv a)) a) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H x Hx).
Qed.

(** Exact byte-level equivalences for constant multipliers 2, 3, 9, 11, 13, 14. *)
Theorem gf_mul2_eq : forall x : Z, valid_byte x -> gf_mul2 x = gf_mul 2 x.
Proof.
  intros x Hx.
  assert (H : forallb (fun a => Z.eqb (gf_mul2 a) (gf_mul 2 a)) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H x Hx).
Qed.

Theorem gf_mul3_eq : forall x : Z, valid_byte x -> gf_mul3 x = gf_mul 3 x.
Proof.
  intros x Hx.
  assert (H : forallb (fun a => Z.eqb (gf_mul3 a) (gf_mul 3 a)) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H x Hx).
Qed.

Theorem gf_mul9_eq : forall x : Z, valid_byte x -> gf_mul9 x = gf_mul 9 x.
Proof.
  intros x Hx.
  assert (H : forallb (fun a => Z.eqb (gf_mul9 a) (gf_mul 9 a)) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H x Hx).
Qed.

Theorem gf_mul11_eq : forall x : Z, valid_byte x -> gf_mul11 x = gf_mul 11 x.
Proof.
  intros x Hx.
  assert (H : forallb (fun a => Z.eqb (gf_mul11 a) (gf_mul 11 a)) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H x Hx).
Qed.

Theorem gf_mul13_eq : forall x : Z, valid_byte x -> gf_mul13 x = gf_mul 13 x.
Proof.
  intros x Hx.
  assert (H : forallb (fun a => Z.eqb (gf_mul13 a) (gf_mul 13 a)) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H x Hx).
Qed.

Theorem gf_mul14_eq : forall x : Z, valid_byte x -> gf_mul14 x = gf_mul 14 x.
Proof.
  intros x Hx.
  assert (H : forallb (fun a => Z.eqb (gf_mul14 a) (gf_mul 14 a)) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H x Hx).
Qed.

(** AES MixColumns / InvMixColumns word transforms (FIPS-197 Sections 5.1.3 & 5.3.3). *)
Definition mix_word (w : aes_word) : aes_word :=
  mkWord
    (gf_add (gf_add (gf_add (gf_mul2 (wb0 w)) (gf_mul3 (wb1 w))) (wb2 w)) (wb3 w))
    (gf_add (gf_add (gf_add (wb0 w) (gf_mul2 (wb1 w))) (gf_mul3 (wb2 w))) (wb3 w))
    (gf_add (gf_add (gf_add (wb0 w) (wb1 w)) (gf_mul2 (wb2 w))) (gf_mul3 (wb3 w)))
    (gf_add (gf_add (gf_add (gf_mul3 (wb0 w)) (wb1 w)) (wb2 w)) (gf_mul2 (wb3 w))).

Definition inv_mix_word (w : aes_word) : aes_word :=
  mkWord
    (gf_add (gf_add (gf_add (gf_mul14 (wb0 w)) (gf_mul11 (wb1 w))) (gf_mul13 (wb2 w))) (gf_mul9 (wb3 w)))
    (gf_add (gf_add (gf_add (gf_mul9 (wb0 w))  (gf_mul14 (wb1 w))) (gf_mul11 (wb2 w))) (gf_mul13 (wb3 w)))
    (gf_add (gf_add (gf_add (gf_mul13 (wb0 w)) (gf_mul9 (wb1 w)))  (gf_mul14 (wb2 w))) (gf_mul11 (wb3 w)))
    (gf_add (gf_add (gf_add (gf_mul11 (wb0 w)) (gf_mul13 (wb1 w))) (gf_mul9 (wb2 w)))  (gf_mul14 (wb3 w))).

Lemma gf_mul2_bound : forall x : Z, valid_byte x -> valid_byte (gf_mul2 x).
Proof. intros x Hx. rewrite (gf_mul2_eq x Hx). apply gf_mul_bound; [unfold valid_byte; lia | exact Hx]. Qed.
Lemma gf_mul3_bound : forall x : Z, valid_byte x -> valid_byte (gf_mul3 x).
Proof. intros x Hx. rewrite (gf_mul3_eq x Hx). apply gf_mul_bound; [unfold valid_byte; lia | exact Hx]. Qed.
Lemma gf_mul9_bound : forall x : Z, valid_byte x -> valid_byte (gf_mul9 x).
Proof. intros x Hx. rewrite (gf_mul9_eq x Hx). apply gf_mul_bound; [unfold valid_byte; lia | exact Hx]. Qed.
Lemma gf_mul11_bound : forall x : Z, valid_byte x -> valid_byte (gf_mul11 x).
Proof. intros x Hx. rewrite (gf_mul11_eq x Hx). apply gf_mul_bound; [unfold valid_byte; lia | exact Hx]. Qed.
Lemma gf_mul13_bound : forall x : Z, valid_byte x -> valid_byte (gf_mul13 x).
Proof. intros x Hx. rewrite (gf_mul13_eq x Hx). apply gf_mul_bound; [unfold valid_byte; lia | exact Hx]. Qed.
Lemma gf_mul14_bound : forall x : Z, valid_byte x -> valid_byte (gf_mul14 x).
Proof. intros x Hx. rewrite (gf_mul14_eq x Hx). apply gf_mul_bound; [unfold valid_byte; lia | exact Hx]. Qed.

Lemma mix_word_valid : forall w : aes_word, valid_word w -> valid_word (mix_word w).
Proof.
  intros [b0 b1 b2 b3] [H0 [H1 [H2 H3]]].
  unfold mix_word, valid_word; simpl.
  split; [| split; [| split]]; auto 8 using gf_add_bound, gf_mul2_bound, gf_mul3_bound.
Qed.

Lemma inv_mix_word_valid : forall w : aes_word, valid_word w -> valid_word (inv_mix_word w).
Proof.
  intros [b0 b1 b2 b3] [H0 [H1 [H2 H3]]].
  unfold inv_mix_word, valid_word; simpl.
  split; [| split; [| split]]; auto 8 using gf_add_bound, gf_mul9_bound, gf_mul11_bound, gf_mul13_bound, gf_mul14_bound.
Qed.

Lemma gf_lin4_reduce : forall c0 c1 c2 c3
  a00 a01 a02 a03
  a10 a11 a12 a13
  a20 a21 a22 a23
  a30 a31 a32 a33
  x0 x1 x2 x3 : Z,
  valid_byte c0 -> valid_byte c1 -> valid_byte c2 -> valid_byte c3 ->
  valid_byte a00 -> valid_byte a01 -> valid_byte a02 -> valid_byte a03 ->
  valid_byte a10 -> valid_byte a11 -> valid_byte a12 -> valid_byte a13 ->
  valid_byte a20 -> valid_byte a21 -> valid_byte a22 -> valid_byte a23 ->
  valid_byte a30 -> valid_byte a31 -> valid_byte a32 -> valid_byte a33 ->
  valid_byte x0 -> valid_byte x1 -> valid_byte x2 -> valid_byte x3 ->
  gf_add (gf_add (gf_add
    (gf_mul c0 (gf_add (gf_add (gf_add (gf_mul a00 x0) (gf_mul a01 x1)) (gf_mul a02 x2)) (gf_mul a03 x3)))
    (gf_mul c1 (gf_add (gf_add (gf_add (gf_mul a10 x0) (gf_mul a11 x1)) (gf_mul a12 x2)) (gf_mul a13 x3))))
    (gf_mul c2 (gf_add (gf_add (gf_add (gf_mul a20 x0) (gf_mul a21 x1)) (gf_mul a22 x2)) (gf_mul a23 x3))))
    (gf_mul c3 (gf_add (gf_add (gf_add (gf_mul a30 x0) (gf_mul a31 x1)) (gf_mul a32 x2)) (gf_mul a33 x3)))
  =
  gf_add (gf_add (gf_add
    (gf_mul (gf_add (gf_add (gf_add (gf_mul c0 a00) (gf_mul c1 a10)) (gf_mul c2 a20)) (gf_mul c3 a30)) x0)
    (gf_mul (gf_add (gf_add (gf_add (gf_mul c0 a01) (gf_mul c1 a11)) (gf_mul c2 a21)) (gf_mul c3 a31)) x1))
    (gf_mul (gf_add (gf_add (gf_add (gf_mul c0 a02) (gf_mul c1 a12)) (gf_mul c2 a22)) (gf_mul c3 a32)) x2))
    (gf_mul (gf_add (gf_add (gf_add (gf_mul c0 a03) (gf_mul c1 a13)) (gf_mul c2 a23)) (gf_mul c3 a33)) x3).
Proof.
  intros.
  assert (Hrow : forall c k0 k1 k2 k3 : Z,
    valid_byte c -> valid_byte k0 -> valid_byte k1 -> valid_byte k2 -> valid_byte k3 ->
    gf_mul c (gf_add (gf_add (gf_add (gf_mul k0 x0) (gf_mul k1 x1)) (gf_mul k2 x2)) (gf_mul k3 x3)) =
    gf_add (gf_add (gf_add (gf_mul (gf_mul c k0) x0) (gf_mul (gf_mul c k1) x1))
                           (gf_mul (gf_mul c k2) x2))
           (gf_mul (gf_mul c k3) x3)).
  { intros c k0 k1 k2 k3 Hc Hk0 Hk1 Hk2 Hk3.
    pose proof (gf_mul_bound k0 x0 Hk0 ltac:(assumption)) as B0.
    pose proof (gf_mul_bound k1 x1 Hk1 ltac:(assumption)) as B1.
    pose proof (gf_mul_bound k2 x2 Hk2 ltac:(assumption)) as B2.
    pose proof (gf_mul_bound k3 x3 Hk3 ltac:(assumption)) as B3.
    rewrite (gf_mul_distrib_l c _ _ Hc (gf_add_bound _ _ (gf_add_bound _ _ B0 B1) B2) B3).
    rewrite (gf_mul_distrib_l c _ _ Hc (gf_add_bound _ _ B0 B1) B2).
    rewrite (gf_mul_distrib_l c _ _ Hc B0 B1).
    rewrite <- (gf_mul_assoc c k0 x0 Hc Hk0 ltac:(assumption)).
    rewrite <- (gf_mul_assoc c k1 x1 Hc Hk1 ltac:(assumption)).
    rewrite <- (gf_mul_assoc c k2 x2 Hc Hk2 ltac:(assumption)).
    rewrite <- (gf_mul_assoc c k3 x3 Hc Hk3 ltac:(assumption)).
    reflexivity. }
  assert (Hcol : forall k0 k1 k2 k3 x : Z,
    valid_byte k0 -> valid_byte k1 -> valid_byte k2 -> valid_byte k3 -> valid_byte x ->
    gf_mul (gf_add (gf_add (gf_add k0 k1) k2) k3) x =
    gf_add (gf_add (gf_add (gf_mul k0 x) (gf_mul k1 x)) (gf_mul k2 x)) (gf_mul k3 x)).
  { intros k0 k1 k2 k3 x Hk0 Hk1 Hk2 Hk3 Hx.
    rewrite (gf_mul_distrib_r _ _ x (gf_add_bound _ _ (gf_add_bound _ _ Hk0 Hk1) Hk2) Hk3 Hx).
    rewrite (gf_mul_distrib_r _ _ x (gf_add_bound _ _ Hk0 Hk1) Hk2 Hx).
    rewrite (gf_mul_distrib_r _ _ x Hk0 Hk1 Hx).
    reflexivity. }
  rewrite (Hrow c0 a00 a01 a02 a03 ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)).
  rewrite (Hrow c1 a10 a11 a12 a13 ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)).
  rewrite (Hrow c2 a20 a21 a22 a23 ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)).
  rewrite (Hrow c3 a30 a31 a32 a33 ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)).
  rewrite (Hcol (gf_mul c0 a00) (gf_mul c1 a10) (gf_mul c2 a20) (gf_mul c3 a30) x0
    (gf_mul_bound c0 a00 ltac:(assumption) ltac:(assumption))
    (gf_mul_bound c1 a10 ltac:(assumption) ltac:(assumption))
    (gf_mul_bound c2 a20 ltac:(assumption) ltac:(assumption))
    (gf_mul_bound c3 a30 ltac:(assumption) ltac:(assumption)) ltac:(assumption)).
  rewrite (Hcol (gf_mul c0 a01) (gf_mul c1 a11) (gf_mul c2 a21) (gf_mul c3 a31) x1
    (gf_mul_bound c0 a01 ltac:(assumption) ltac:(assumption))
    (gf_mul_bound c1 a11 ltac:(assumption) ltac:(assumption))
    (gf_mul_bound c2 a21 ltac:(assumption) ltac:(assumption))
    (gf_mul_bound c3 a31 ltac:(assumption) ltac:(assumption)) ltac:(assumption)).
  rewrite (Hcol (gf_mul c0 a02) (gf_mul c1 a12) (gf_mul c2 a22) (gf_mul c3 a32) x2
    (gf_mul_bound c0 a02 ltac:(assumption) ltac:(assumption))
    (gf_mul_bound c1 a12 ltac:(assumption) ltac:(assumption))
    (gf_mul_bound c2 a22 ltac:(assumption) ltac:(assumption))
    (gf_mul_bound c3 a32 ltac:(assumption) ltac:(assumption)) ltac:(assumption)).
  rewrite (Hcol (gf_mul c0 a03) (gf_mul c1 a13) (gf_mul c2 a23) (gf_mul c3 a33) x3
    (gf_mul_bound c0 a03 ltac:(assumption) ltac:(assumption))
    (gf_mul_bound c1 a13 ltac:(assumption) ltac:(assumption))
    (gf_mul_bound c2 a23 ltac:(assumption) ltac:(assumption))
    (gf_mul_bound c3 a33 ltac:(assumption) ltac:(assumption)) ltac:(assumption)).
  assert (H4x4 : forall p00 p01 p02 p03 p10 p11 p12 p13 p20 p21 p22 p23 p30 p31 p32 p33 : Z,
    gf_add (gf_add (gf_add
      (gf_add (gf_add (gf_add p00 p01) p02) p03)
      (gf_add (gf_add (gf_add p10 p11) p12) p13))
      (gf_add (gf_add (gf_add p20 p21) p22) p23))
      (gf_add (gf_add (gf_add p30 p31) p32) p33) =
    gf_add (gf_add (gf_add
      (gf_add (gf_add (gf_add p00 p10) p20) p30)
      (gf_add (gf_add (gf_add p01 p11) p21) p31))
      (gf_add (gf_add (gf_add p02 p12) p22) p32))
      (gf_add (gf_add (gf_add p03 p13) p23) p33)).
  { intros.
    assert (H2x4 : forall u0 u1 u2 u3 v0 v1 v2 v3 : Z,
      gf_add (gf_add (gf_add (gf_add u0 u1) u2) u3)
             (gf_add (gf_add (gf_add v0 v1) v2) v3) =
      gf_add (gf_add (gf_add (gf_add u0 v0) (gf_add u1 v1)) (gf_add u2 v2)) (gf_add u3 v3)).
    { intros.
      rewrite gf_add_interchange. f_equal.
      rewrite gf_add_interchange. f_equal.
      apply gf_add_interchange. }
    rewrite (H2x4 p00 p01 p02 p03 p10 p11 p12 p13).
    rewrite (H2x4 (gf_add p00 p10) (gf_add p01 p11) (gf_add p02 p12) (gf_add p03 p13) p20 p21 p22 p23).
    rewrite (H2x4 (gf_add (gf_add p00 p10) p20) (gf_add (gf_add p01 p11) p21)
                  (gf_add (gf_add p02 p12) p22) (gf_add (gf_add p03 p13) p23) p30 p31 p32 p33).
    reflexivity. }
  apply H4x4.
Qed.

Lemma gf_lin4_eval : forall c0 c1 c2 c3
  a00 a01 a02 a03
  a10 a11 a12 a13
  a20 a21 a22 a23
  a30 a31 a32 a33
  x0 x1 x2 x3 k0 k1 k2 k3 : Z,
  valid_byte c0 -> valid_byte c1 -> valid_byte c2 -> valid_byte c3 ->
  valid_byte a00 -> valid_byte a01 -> valid_byte a02 -> valid_byte a03 ->
  valid_byte a10 -> valid_byte a11 -> valid_byte a12 -> valid_byte a13 ->
  valid_byte a20 -> valid_byte a21 -> valid_byte a22 -> valid_byte a23 ->
  valid_byte a30 -> valid_byte a31 -> valid_byte a32 -> valid_byte a33 ->
  valid_byte x0 -> valid_byte x1 -> valid_byte x2 -> valid_byte x3 ->
  gf_add (gf_add (gf_add (gf_mul c0 a00) (gf_mul c1 a10)) (gf_mul c2 a20)) (gf_mul c3 a30) = k0 ->
  gf_add (gf_add (gf_add (gf_mul c0 a01) (gf_mul c1 a11)) (gf_mul c2 a21)) (gf_mul c3 a31) = k1 ->
  gf_add (gf_add (gf_add (gf_mul c0 a02) (gf_mul c1 a12)) (gf_mul c2 a22)) (gf_mul c3 a32) = k2 ->
  gf_add (gf_add (gf_add (gf_mul c0 a03) (gf_mul c1 a13)) (gf_mul c2 a23)) (gf_mul c3 a33) = k3 ->
  gf_add (gf_add (gf_add
    (gf_mul c0 (gf_add (gf_add (gf_add (gf_mul a00 x0) (gf_mul a01 x1)) (gf_mul a02 x2)) (gf_mul a03 x3)))
    (gf_mul c1 (gf_add (gf_add (gf_add (gf_mul a10 x0) (gf_mul a11 x1)) (gf_mul a12 x2)) (gf_mul a13 x3))))
    (gf_mul c2 (gf_add (gf_add (gf_add (gf_mul a20 x0) (gf_mul a21 x1)) (gf_mul a22 x2)) (gf_mul a23 x3))))
    (gf_mul c3 (gf_add (gf_add (gf_add (gf_mul a30 x0) (gf_mul a31 x1)) (gf_mul a32 x2)) (gf_mul a33 x3)))
  =
  gf_add (gf_add (gf_add (gf_mul k0 x0) (gf_mul k1 x1)) (gf_mul k2 x2)) (gf_mul k3 x3).
Proof.
  intros. subst. apply gf_lin4_reduce; assumption.
Qed.

Ltac solve_mds_side :=
  first
    [ assumption
    | (unfold valid_byte; lia)
    | (vm_compute; reflexivity) ].

(** MDS column invertibility theorems for all 2^32 valid 4-byte columns. *)
Theorem inv_mix_word_mix_word_id : forall w : aes_word,
  valid_word w -> inv_mix_word (mix_word w) = w.
Proof.
  intros [b0 b1 b2 b3] [H0 [H1 [H2 H3]]].
  unfold inv_mix_word, mix_word; simpl.
  pose proof (mix_word_valid (mkWord b0 b1 b2 b3) (conj H0 (conj H1 (conj H2 H3)))) as Hmv.
  unfold mix_word, valid_word in Hmv; simpl in Hmv.
  destruct Hmv as [M0 [M1 [M2 M3]]].
  rewrite (gf_mul14_eq _ M0), (gf_mul11_eq _ M1), (gf_mul13_eq _ M2), (gf_mul9_eq _ M3).
  rewrite (gf_mul9_eq _ M0), (gf_mul14_eq _ M1), (gf_mul11_eq _ M2), (gf_mul13_eq _ M3).
  rewrite (gf_mul13_eq _ M0), (gf_mul9_eq _ M1), (gf_mul14_eq _ M2), (gf_mul11_eq _ M3).
  rewrite (gf_mul11_eq _ M0), (gf_mul13_eq _ M1), (gf_mul9_eq _ M2), (gf_mul14_eq _ M3).
  rewrite (gf_mul2_eq b0 H0), (gf_mul3_eq b0 H0),
          (gf_mul2_eq b1 H1), (gf_mul3_eq b1 H1),
          (gf_mul2_eq b2 H2), (gf_mul3_eq b2 H2),
          (gf_mul2_eq b3 H3), (gf_mul3_eq b3 H3).
  f_equal.
  - replace b2 with (gf_mul 1 b2) at 1 4 by (apply gf_mul_1_l; exact H2).
    replace b3 with (gf_mul 1 b3) at 1 2 by (apply gf_mul_1_l; exact H3).
    replace b0 with (gf_mul 1 b0) at 2 3 by (apply gf_mul_1_l; exact H0).
    replace b1 with (gf_mul 1 b1) at 3 4 by (apply gf_mul_1_l; exact H1).
    rewrite (gf_lin4_eval 14 11 13 9 2 3 1 1 1 2 3 1 1 1 2 3 3 1 1 2 b0 b1 b2 b3 1 0 0 0);
      [rewrite (gf_mul_1_l b0 H0), (gf_mul_0_l b1 H1), (gf_mul_0_l b2 H2), (gf_mul_0_l b3 H3), !gf_add_0_r; reflexivity | solve_mds_side ..].
  - replace b2 with (gf_mul 1 b2) at 1 4 by (apply gf_mul_1_l; exact H2).
    replace b3 with (gf_mul 1 b3) at 1 2 by (apply gf_mul_1_l; exact H3).
    replace b0 with (gf_mul 1 b0) at 2 3 by (apply gf_mul_1_l; exact H0).
    replace b1 with (gf_mul 1 b1) at 3 4 by (apply gf_mul_1_l; exact H1).
    rewrite (gf_lin4_eval 9 14 11 13 2 3 1 1 1 2 3 1 1 1 2 3 3 1 1 2 b0 b1 b2 b3 0 1 0 0);
      [rewrite (gf_mul_0_l b0 H0), (gf_mul_1_l b1 H1), (gf_mul_0_l b2 H2), (gf_mul_0_l b3 H3), gf_add_0_l, !gf_add_0_r; reflexivity | solve_mds_side ..].
  - replace b2 with (gf_mul 1 b2) at 1 4 by (apply gf_mul_1_l; exact H2).
    replace b3 with (gf_mul 1 b3) at 1 2 by (apply gf_mul_1_l; exact H3).
    replace b0 with (gf_mul 1 b0) at 2 3 by (apply gf_mul_1_l; exact H0).
    replace b1 with (gf_mul 1 b1) at 3 4 by (apply gf_mul_1_l; exact H1).
    rewrite (gf_lin4_eval 13 9 14 11 2 3 1 1 1 2 3 1 1 1 2 3 3 1 1 2 b0 b1 b2 b3 0 0 1 0);
      [rewrite (gf_mul_0_l b0 H0), (gf_mul_0_l b1 H1), (gf_mul_1_l b2 H2), (gf_mul_0_l b3 H3), !gf_add_0_l, gf_add_0_r; reflexivity | solve_mds_side ..].
  - replace b2 with (gf_mul 1 b2) at 1 4 by (apply gf_mul_1_l; exact H2).
    replace b3 with (gf_mul 1 b3) at 1 2 by (apply gf_mul_1_l; exact H3).
    replace b0 with (gf_mul 1 b0) at 2 3 by (apply gf_mul_1_l; exact H0).
    replace b1 with (gf_mul 1 b1) at 3 4 by (apply gf_mul_1_l; exact H1).
    rewrite (gf_lin4_eval 11 13 9 14 2 3 1 1 1 2 3 1 1 1 2 3 3 1 1 2 b0 b1 b2 b3 0 0 0 1);
      [rewrite (gf_mul_0_l b0 H0), (gf_mul_0_l b1 H1), (gf_mul_0_l b2 H2), (gf_mul_1_l b3 H3), !gf_add_0_l; reflexivity | solve_mds_side ..].
Qed.

Theorem mix_word_inv_mix_word_id : forall w : aes_word,
  valid_word w -> mix_word (inv_mix_word w) = w.
Proof.
  intros [b0 b1 b2 b3] [H0 [H1 [H2 H3]]].
  unfold mix_word, inv_mix_word; simpl.
  pose proof (inv_mix_word_valid (mkWord b0 b1 b2 b3) (conj H0 (conj H1 (conj H2 H3)))) as Himv.
  unfold inv_mix_word, valid_word in Himv; simpl in Himv.
  destruct Himv as [M0 [M1 [M2 M3]]].
  rewrite (gf_mul2_eq _ M0), (gf_mul3_eq _ M1), (gf_mul2_eq _ M1), (gf_mul3_eq _ M2),
          (gf_mul2_eq _ M2), (gf_mul3_eq _ M3), (gf_mul3_eq _ M0), (gf_mul2_eq _ M3).
  rewrite (gf_mul14_eq b0 H0), (gf_mul11_eq b0 H0), (gf_mul13_eq b0 H0), (gf_mul9_eq b0 H0),
          (gf_mul14_eq b1 H1), (gf_mul11_eq b1 H1), (gf_mul13_eq b1 H1), (gf_mul9_eq b1 H1),
          (gf_mul14_eq b2 H2), (gf_mul11_eq b2 H2), (gf_mul13_eq b2 H2), (gf_mul9_eq b2 H2),
          (gf_mul14_eq b3 H3), (gf_mul11_eq b3 H3), (gf_mul13_eq b3 H3), (gf_mul9_eq b3 H3) in *.
  f_equal.
  - replace (gf_add (gf_add (gf_add (gf_mul 13 b0) (gf_mul 9 b1)) (gf_mul 14 b2)) (gf_mul 11 b3))
      with (gf_mul 1 (gf_add (gf_add (gf_add (gf_mul 13 b0) (gf_mul 9 b1)) (gf_mul 14 b2)) (gf_mul 11 b3)))
      by (apply gf_mul_1_l; exact M2).
    replace (gf_add (gf_add (gf_add (gf_mul 11 b0) (gf_mul 13 b1)) (gf_mul 9 b2)) (gf_mul 14 b3))
      with (gf_mul 1 (gf_add (gf_add (gf_add (gf_mul 11 b0) (gf_mul 13 b1)) (gf_mul 9 b2)) (gf_mul 14 b3)))
      by (apply gf_mul_1_l; exact M3).
    rewrite (gf_lin4_eval 2 3 1 1 14 11 13 9 9 14 11 13 13 9 14 11 11 13 9 14 b0 b1 b2 b3 1 0 0 0);
      [rewrite (gf_mul_1_l b0 H0), (gf_mul_0_l b1 H1), (gf_mul_0_l b2 H2), (gf_mul_0_l b3 H3), !gf_add_0_r; reflexivity | solve_mds_side ..].
  - replace (gf_add (gf_add (gf_add (gf_mul 14 b0) (gf_mul 11 b1)) (gf_mul 13 b2)) (gf_mul 9 b3))
      with (gf_mul 1 (gf_add (gf_add (gf_add (gf_mul 14 b0) (gf_mul 11 b1)) (gf_mul 13 b2)) (gf_mul 9 b3)))
      by (apply gf_mul_1_l; exact M0).
    replace (gf_add (gf_add (gf_add (gf_mul 11 b0) (gf_mul 13 b1)) (gf_mul 9 b2)) (gf_mul 14 b3))
      with (gf_mul 1 (gf_add (gf_add (gf_add (gf_mul 11 b0) (gf_mul 13 b1)) (gf_mul 9 b2)) (gf_mul 14 b3)))
      by (apply gf_mul_1_l; exact M3).
    rewrite (gf_lin4_eval 1 2 3 1 14 11 13 9 9 14 11 13 13 9 14 11 11 13 9 14 b0 b1 b2 b3 0 1 0 0);
      [rewrite (gf_mul_0_l b0 H0), (gf_mul_1_l b1 H1), (gf_mul_0_l b2 H2), (gf_mul_0_l b3 H3), gf_add_0_l, !gf_add_0_r; reflexivity | solve_mds_side ..].
  - replace (gf_add (gf_add (gf_add (gf_mul 14 b0) (gf_mul 11 b1)) (gf_mul 13 b2)) (gf_mul 9 b3))
      with (gf_mul 1 (gf_add (gf_add (gf_add (gf_mul 14 b0) (gf_mul 11 b1)) (gf_mul 13 b2)) (gf_mul 9 b3)))
      by (apply gf_mul_1_l; exact M0).
    replace (gf_add (gf_add (gf_add (gf_mul 9 b0) (gf_mul 14 b1)) (gf_mul 11 b2)) (gf_mul 13 b3))
      with (gf_mul 1 (gf_add (gf_add (gf_add (gf_mul 9 b0) (gf_mul 14 b1)) (gf_mul 11 b2)) (gf_mul 13 b3)))
      by (apply gf_mul_1_l; exact M1).
    rewrite (gf_lin4_eval 1 1 2 3 14 11 13 9 9 14 11 13 13 9 14 11 11 13 9 14 b0 b1 b2 b3 0 0 1 0);
      [rewrite (gf_mul_0_l b0 H0), (gf_mul_0_l b1 H1), (gf_mul_1_l b2 H2), (gf_mul_0_l b3 H3), !gf_add_0_l, gf_add_0_r; reflexivity | solve_mds_side ..].
  - replace (gf_add (gf_add (gf_add (gf_mul 9 b0) (gf_mul 14 b1)) (gf_mul 11 b2)) (gf_mul 13 b3))
      with (gf_mul 1 (gf_add (gf_add (gf_add (gf_mul 9 b0) (gf_mul 14 b1)) (gf_mul 11 b2)) (gf_mul 13 b3)))
      by (apply gf_mul_1_l; exact M1).
    replace (gf_add (gf_add (gf_add (gf_mul 13 b0) (gf_mul 9 b1)) (gf_mul 14 b2)) (gf_mul 11 b3))
      with (gf_mul 1 (gf_add (gf_add (gf_add (gf_mul 13 b0) (gf_mul 9 b1)) (gf_mul 14 b2)) (gf_mul 11 b3)))
      by (apply gf_mul_1_l; exact M2).
    rewrite (gf_lin4_eval 3 1 1 2 14 11 13 9 9 14 11 13 13 9 14 11 11 13 9 14 b0 b1 b2 b3 0 0 0 1);
      [rewrite (gf_mul_0_l b0 H0), (gf_mul_0_l b1 H1), (gf_mul_0_l b2 H2), (gf_mul_1_l b3 H3), !gf_add_0_l; reflexivity | solve_mds_side ..].
Qed.

(** * FIPS 197 AES S-Box, Inverse S-Box, and AES-256 Round Constants *)

Definition rotl8 (y k : Z) : Z :=
  Z.land (Z.lor (Z.shiftl y k) (Z.shiftr y (8 - k))) 255.

Definition aes_affine (y : Z) : Z :=
  Z.lxor y
  (Z.lxor (rotl8 y 1)
  (Z.lxor (rotl8 y 2)
  (Z.lxor (rotl8 y 3)
  (Z.lxor (rotl8 y 4) 0x63)))).

Definition aes_inv_affine (y : Z) : Z :=
  Z.lxor (rotl8 y 1)
  (Z.lxor (rotl8 y 3)
  (Z.lxor (rotl8 y 6) 0x05)).

Definition sbox_alg (x : Z) : Z := aes_affine (gf_inv x).
Definition inv_sbox_alg (x : Z) : Z := gf_inv (aes_inv_affine x).

(** FIPS 197 Figure 7 S-Box lookup table (audited by check_spec_sync.py). *)
Definition aes256_sbox_bytes : list Z := [
  0x63; 0x7c; 0x77; 0x7b; 0xf2; 0x6b; 0x6f; 0xc5; 0x30; 0x01; 0x67; 0x2b; 0xfe; 0xd7; 0xab; 0x76;
  0xca; 0x82; 0xc9; 0x7d; 0xfa; 0x59; 0x47; 0xf0; 0xad; 0xd4; 0xa2; 0xaf; 0x9c; 0xa4; 0x72; 0xc0;
  0xb7; 0xfd; 0x93; 0x26; 0x36; 0x3f; 0xf7; 0xcc; 0x34; 0xa5; 0xe5; 0xf1; 0x71; 0xd8; 0x31; 0x15;
  0x04; 0xc7; 0x23; 0xc3; 0x18; 0x96; 0x05; 0x9a; 0x07; 0x12; 0x80; 0xe2; 0xeb; 0x27; 0xb2; 0x75;
  0x09; 0x83; 0x2c; 0x1a; 0x1b; 0x6e; 0x5a; 0xa0; 0x52; 0x3b; 0xd6; 0xb3; 0x29; 0xe3; 0x2f; 0x84;
  0x53; 0xd1; 0x00; 0xed; 0x20; 0xfc; 0xb1; 0x5b; 0x6a; 0xcb; 0xbe; 0x39; 0x4a; 0x4c; 0x58; 0xcf;
  0xd0; 0xef; 0xaa; 0xfb; 0x43; 0x4d; 0x33; 0x85; 0x45; 0xf9; 0x02; 0x7f; 0x50; 0x3c; 0x9f; 0xa8;
  0x51; 0xa3; 0x40; 0x8f; 0x92; 0x9d; 0x38; 0xf5; 0xbc; 0xb6; 0xda; 0x21; 0x10; 0xff; 0xf3; 0xd2;
  0xcd; 0x0c; 0x13; 0xec; 0x5f; 0x97; 0x44; 0x17; 0xc4; 0xa7; 0x7e; 0x3d; 0x64; 0x5d; 0x19; 0x73;
  0x60; 0x81; 0x4f; 0xdc; 0x22; 0x2a; 0x90; 0x88; 0x46; 0xee; 0xb8; 0x14; 0xde; 0x5e; 0x0b; 0xdb;
  0xe0; 0x32; 0x3a; 0x0a; 0x49; 0x06; 0x24; 0x5c; 0xc2; 0xd3; 0xac; 0x62; 0x91; 0x95; 0xe4; 0x79;
  0xe7; 0xc8; 0x37; 0x6d; 0x8d; 0xd5; 0x4e; 0xa9; 0x6c; 0x56; 0xf4; 0xea; 0x65; 0x7a; 0xae; 0x08;
  0xba; 0x78; 0x25; 0x2e; 0x1c; 0xa6; 0xb4; 0xc6; 0xe8; 0xdd; 0x74; 0x1f; 0x4b; 0xbd; 0x8b; 0x8a;
  0x70; 0x3e; 0xb5; 0x66; 0x48; 0x03; 0xf6; 0x0e; 0x61; 0x35; 0x57; 0xb9; 0x86; 0xc1; 0x1d; 0x9e;
  0xe1; 0xf8; 0x98; 0x11; 0x69; 0xd9; 0x8e; 0x94; 0x9b; 0x1e; 0x87; 0xe9; 0xce; 0x55; 0x28; 0xdf;
  0x8c; 0xa1; 0x89; 0x0d; 0xbf; 0xe6; 0x42; 0x68; 0x41; 0x99; 0x2d; 0x0f; 0xb0; 0x54; 0xbb; 0x16
].

(** FIPS 197 Figure 14 Inverse S-Box lookup table (audited by check_spec_sync.py). *)
Definition aes256_inv_sbox_bytes : list Z := [
  0x52; 0x09; 0x6a; 0xd5; 0x30; 0x36; 0xa5; 0x38; 0xbf; 0x40; 0xa3; 0x9e; 0x81; 0xf3; 0xd7; 0xfb;
  0x7c; 0xe3; 0x39; 0x82; 0x9b; 0x2f; 0xff; 0x87; 0x34; 0x8e; 0x43; 0x44; 0xc4; 0xde; 0xe9; 0xcb;
  0x54; 0x7b; 0x94; 0x32; 0xa6; 0xc2; 0x23; 0x3d; 0xee; 0x4c; 0x95; 0x0b; 0x42; 0xfa; 0xc3; 0x4e;
  0x08; 0x2e; 0xa1; 0x66; 0x28; 0xd9; 0x24; 0xb2; 0x76; 0x5b; 0xa2; 0x49; 0x6d; 0x8b; 0xd1; 0x25;
  0x72; 0xf8; 0xf6; 0x64; 0x86; 0x68; 0x98; 0x16; 0xd4; 0xa4; 0x5c; 0xcc; 0x5d; 0x65; 0xb6; 0x92;
  0x6c; 0x70; 0x48; 0x50; 0xfd; 0xed; 0xb9; 0xda; 0x5e; 0x15; 0x46; 0x57; 0xa7; 0x8d; 0x9d; 0x84;
  0x90; 0xd8; 0xab; 0x00; 0x8c; 0xbc; 0xd3; 0x0a; 0xf7; 0xe4; 0x58; 0x05; 0xb8; 0xb3; 0x45; 0x06;
  0xd0; 0x2c; 0x1e; 0x8f; 0xca; 0x3f; 0x0f; 0x02; 0xc1; 0xaf; 0xbd; 0x03; 0x01; 0x13; 0x8a; 0x6b;
  0x3a; 0x91; 0x11; 0x41; 0x4f; 0x67; 0xdc; 0xea; 0x97; 0xf2; 0xcf; 0xce; 0xf0; 0xb4; 0xe6; 0x73;
  0x96; 0xac; 0x74; 0x22; 0xe7; 0xad; 0x35; 0x85; 0xe2; 0xf9; 0x37; 0xe8; 0x1c; 0x75; 0xdf; 0x6e;
  0x47; 0xf1; 0x1a; 0x71; 0x1d; 0x29; 0xc5; 0x89; 0x6f; 0xb7; 0x62; 0x0e; 0xaa; 0x18; 0xbe; 0x1b;
  0xfc; 0x56; 0x3e; 0x4b; 0xc6; 0xd2; 0x79; 0x20; 0x9a; 0xdb; 0xc0; 0xfe; 0x78; 0xcd; 0x5a; 0xf4;
  0x1f; 0xdd; 0xa8; 0x33; 0x88; 0x07; 0xc7; 0x31; 0xb1; 0x12; 0x10; 0x59; 0x27; 0x80; 0xec; 0x5f;
  0x60; 0x51; 0x7f; 0xa9; 0x19; 0xb5; 0x4a; 0x0d; 0x2d; 0xe5; 0x7a; 0x9f; 0x93; 0xc9; 0x9c; 0xef;
  0xa0; 0xe0; 0x3b; 0x4d; 0xae; 0x2a; 0xf5; 0xb0; 0xc8; 0xeb; 0xbb; 0x3c; 0x83; 0x53; 0x99; 0x61;
  0x17; 0x2b; 0x04; 0x7e; 0xba; 0x77; 0xd6; 0x26; 0xe1; 0x69; 0x14; 0x63; 0x55; 0x21; 0x0c; 0x7d
].

(** FIPS 197 AES-256 7-entry round constant table (audited by check_spec_sync.py). *)
Definition aes256_rcon7 : list Z := [
  0x01; 0x02; 0x04; 0x08; 0x10; 0x20; 0x40
].

Definition sbox (x : Z) : Z :=
  if (0 <=? x) && (x <? 256) then nth (Z.to_nat x) aes256_sbox_bytes 0 else 0.

Definition inv_sbox (x : Z) : Z :=
  if (0 <=? x) && (x <? 256) then nth (Z.to_nat x) aes256_inv_sbox_bytes 0 else 0.

Theorem sbox_eq_alg : forall x : Z,
  valid_byte x -> sbox x = sbox_alg x.
Proof.
  intros x Hx.
  assert (H : forallb (fun a => Z.eqb (sbox a) (sbox_alg a)) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H x Hx).
Qed.

Theorem inv_sbox_eq_alg : forall x : Z,
  valid_byte x -> inv_sbox x = inv_sbox_alg x.
Proof.
  intros x Hx.
  assert (H : forallb (fun a => Z.eqb (inv_sbox a) (inv_sbox_alg a)) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H x Hx).
Qed.

Theorem sbox_bound : forall x : Z,
  valid_byte x -> valid_byte (sbox x).
Proof.
  intros x Hx.
  assert (H : forallb (fun a => (0 <=? sbox a) && (sbox a <? 256)) all_bytes = true)
    by (vm_compute; reflexivity).
  pose proof (forall_byte_reflect _ H x Hx) as H1.
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in H1. exact H1.
Qed.

Theorem inv_sbox_bound : forall x : Z,
  valid_byte x -> valid_byte (inv_sbox x).
Proof.
  intros x Hx.
  assert (H : forallb (fun a => (0 <=? inv_sbox a) && (inv_sbox a <? 256)) all_bytes = true)
    by (vm_compute; reflexivity).
  pose proof (forall_byte_reflect _ H x Hx) as H1.
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in H1. exact H1.
Qed.

Theorem inv_sbox_sbox_id : forall x : Z,
  valid_byte x -> inv_sbox (sbox x) = x.
Proof.
  intros x Hx.
  assert (H : forallb (fun a => Z.eqb (inv_sbox (sbox a)) a) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H x Hx).
Qed.

Theorem sbox_inv_sbox_id : forall x : Z,
  valid_byte x -> sbox (inv_sbox x) = x.
Proof.
  intros x Hx.
  assert (H : forallb (fun a => Z.eqb (sbox (inv_sbox a)) a) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H x Hx).
Qed.

Theorem inv_affine_affine_id : forall x : Z,
  valid_byte x -> aes_inv_affine (aes_affine x) = x.
Proof.
  intros x Hx.
  assert (H : forallb (fun a => Z.eqb (aes_inv_affine (aes_affine a)) a) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H x Hx).
Qed.

Theorem affine_inv_affine_id : forall x : Z,
  valid_byte x -> aes_affine (aes_inv_affine x) = x.
Proof.
  intros x Hx.
  assert (H : forallb (fun a => Z.eqb (aes_affine (aes_inv_affine a)) a) all_bytes = true)
    by (vm_compute; reflexivity).
  apply Z.eqb_eq, (forall_byte_reflect _ H x Hx).
Qed.

Theorem aes256_rcon7_powers :
  aes256_rcon7 =
    [1;
     gf_xtime 1;
     gf_xtime (gf_xtime 1);
     gf_xtime (gf_xtime (gf_xtime 1));
     gf_xtime (gf_xtime (gf_xtime (gf_xtime 1)));
     gf_xtime (gf_xtime (gf_xtime (gf_xtime (gf_xtime 1))));
     gf_xtime (gf_xtime (gf_xtime (gf_xtime (gf_xtime (gf_xtime 1)))))].
Proof. vm_compute. reflexivity. Qed.
