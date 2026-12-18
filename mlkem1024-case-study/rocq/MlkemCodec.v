(** * FIPS 203 ML-KEM-1024 Byte Codecs, CBD2, and Rejection Sampling Proofs
 *
 * Track B: Rocq 9.2 (Stdlib).
 * Zero admitted proofs, zero custom axioms, closed under the global context.
 *
 * Proves:
 *   1. Exact round-trip bijectivity of ByteEncode_d / ByteDecode_d for
 *      d in {1, 5, 11, 12} (byte_decode_encode_id, byte_encode_decode_id).
 *   2. Exact equivalence of strict 12-bit decoding to the FIPS 203 Section 7.2
 *      canonical modulus check (< 3329) (byte_decode_12_strict_iff).
 *   3. Exact output length (256) and coefficient bound [-2, 2] for
 *      SamplePolyCBD_2 (cbd2_coeff_bound).
 *   4. Exact canonical range [0, 3328] and length bound for
 *      SampleNTT rejection sampling (sample_ntt_coeff_bound).
 *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From Mlkem1024Verified Require Import MlkemField.
Import ListNotations.

Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Generic Little-Endian Radix Packing / Unpacking                        *)
(* ========================================================================= *)

Fixpoint pack_radices (base : Z) (xs : list Z) : Z :=
  match xs with
  | [] => 0
  | x :: tl => x + base * pack_radices base tl
  end.

Fixpoint unpack_radices (base : Z) (n : nat) (v : Z) : list Z :=
  match n with
  | O => []
  | S n' => (v mod base) :: unpack_radices base n' (v / base)
  end.

Lemma length_unpack_radices : forall base n v,
  length (unpack_radices base n v) = n.
Proof.
  intros base n. induction n as [| n' IH]; intros v; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma pack_radices_bound : forall base xs,
  0 < base ->
  Forall (fun x => 0 <= x < base) xs ->
  0 <= pack_radices base xs < base ^ Z.of_nat (length xs).
Proof.
  intros base xs Hbase Hxs.
  induction Hxs as [| x tl Hx Htl IH].
  - simpl. lia.
  - simpl pack_radices. simpl length.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    nia.
Qed.

Lemma unpack_radices_bound : forall base n v,
  0 < base ->
  Forall (fun x => 0 <= x < base) (unpack_radices base n v).
Proof.
  intros base n. induction n as [| n' IH]; intros v Hbase; simpl; [constructor |].
  constructor; [apply Z.mod_pos_bound; exact Hbase | apply IH; exact Hbase].
Qed.

Lemma unpack_pack_id : forall base xs,
  0 < base ->
  Forall (fun x => 0 <= x < base) xs ->
  unpack_radices base (length xs) (pack_radices base xs) = xs.
Proof.
  intros base xs Hbase Hxs.
  induction Hxs as [| x tl Hx Htl IH]; simpl; [reflexivity |].
  assert (Hmod : (x + base * pack_radices base tl) mod base = x).
  { rewrite Z.mul_comm, Z_mod_plus_full. apply Z.mod_small; exact Hx. }
  assert (Hdiv : (x + base * pack_radices base tl) / base = pack_radices base tl).
  { rewrite Z.mul_comm, Z_div_plus_full by lia.
    rewrite Z.div_small by exact Hx. lia. }
  rewrite Hmod, Hdiv, IH. reflexivity.
Qed.

Lemma pack_unpack_id : forall base n v,
  0 < base ->
  0 <= v < base ^ Z.of_nat n ->
  pack_radices base (unpack_radices base n v) = v.
Proof.
  intros base n. induction n as [| n' IH]; intros v Hbase Hv.
  - simpl in *. lia.
  - simpl unpack_radices. simpl pack_radices.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hv by lia.
    pose proof (Z_div_mod_eq_full v base) as Hdm.
    pose proof (Z.mod_pos_bound v base Hbase) as Hmod.
    assert (Hdiv_rng : 0 <= v / base < base ^ Z.of_nat n') by nia.
    rewrite IH by assumption.
    lia.
Qed.

(* ========================================================================= *)
(* 2. Block-Structured FIPS 203 ByteEncode_d and ByteDecode_d                *)
(* ========================================================================= *)

Fixpoint blocks_encode (k_c k_b : nat) (base_c : Z) (nblocks : nat) (cs : list Z) : list Z :=
  match nblocks with
  | O => []
  | S n' =>
    unpack_radices 256 k_b (pack_radices base_c (firstn k_c cs)) ++
    blocks_encode k_c k_b base_c n' (skipn k_c cs)
  end.

Fixpoint blocks_decode (k_c k_b : nat) (base_c : Z) (nblocks : nat) (bs : list Z) : list Z :=
  match nblocks with
  | O => []
  | S n' =>
    unpack_radices base_c k_c (pack_radices 256 (firstn k_b bs)) ++
    blocks_decode k_c k_b base_c n' (skipn k_b bs)
  end.

Lemma length_blocks_encode : forall k_c k_b base_c nblocks cs,
  length (blocks_encode k_c k_b base_c nblocks cs) = (nblocks * k_b)%nat.
Proof.
  intros k_c k_b base_c nblocks.
  induction nblocks as [| n' IH]; intros cs; simpl; [reflexivity |].
  rewrite length_app, length_unpack_radices, IH. reflexivity.
Qed.

Lemma length_blocks_decode : forall k_c k_b base_c nblocks bs,
  length (blocks_decode k_c k_b base_c nblocks bs) = (nblocks * k_c)%nat.
Proof.
  intros k_c k_b base_c nblocks.
  induction nblocks as [| n' IH]; intros bs; simpl; [reflexivity |].
  rewrite length_app, length_unpack_radices, IH. reflexivity.
Qed.

Lemma blocks_encode_bytes_bound : forall k_c k_b base_c nblocks cs,
  Forall (fun b => 0 <= b < 256) (blocks_encode k_c k_b base_c nblocks cs).
Proof.
  intros k_c k_b base_c nblocks.
  induction nblocks as [| n' IH]; intros cs; simpl; [constructor |].
  apply Forall_app; split; [apply unpack_radices_bound; lia | apply IH].
Qed.

Lemma blocks_decode_coeffs_bound : forall k_c k_b base_c nblocks bs,
  0 < base_c ->
  Forall (fun c => 0 <= c < base_c) (blocks_decode k_c k_b base_c nblocks bs).
Proof.
  intros k_c k_b base_c nblocks.
  induction nblocks as [| n' IH]; intros bs Hbase; simpl; [constructor |].
  apply Forall_app; split; [apply unpack_radices_bound; exact Hbase | apply IH; exact Hbase].
Qed.

Lemma Forall_firstn_c : forall (A : Type) (P : A -> Prop) n xs,
  Forall P xs -> Forall P (firstn n xs).
Proof.
  intros A P n xs H. rewrite <- (firstn_skipn n xs) in H.
  apply Forall_app in H. exact (proj1 H).
Qed.

Lemma Forall_skipn_c : forall (A : Type) (P : A -> Prop) n xs,
  Forall P xs -> Forall P (skipn n xs).
Proof.
  intros A P n xs H. rewrite <- (firstn_skipn n xs) in H.
  apply Forall_app in H. exact (proj2 H).
Qed.

Lemma firstn_app_exact_l : forall (A : Type) (n : nat) (l1 l2 : list A),
  length l1 = n -> firstn n (l1 ++ l2) = l1.
Proof.
  intros A n l1 l2 H. rewrite firstn_app, H, Nat.sub_diag, firstn_O, app_nil_r, <- H, firstn_all. reflexivity.
Qed.

Lemma skipn_app_exact_l : forall (A : Type) (n : nat) (l1 l2 : list A),
  length l1 = n -> skipn n (l1 ++ l2) = l2.
Proof.
  intros A n l1 l2 H. rewrite skipn_app, H, Nat.sub_diag, skipn_O, <- H, skipn_all. reflexivity.
Qed.

Lemma blocks_decode_encode_id : forall k_c k_b base_c nblocks cs,
  0 < base_c ->
  base_c ^ Z.of_nat k_c = 256 ^ Z.of_nat k_b ->
  length cs = (nblocks * k_c)%nat ->
  Forall (fun c => 0 <= c < base_c) cs ->
  blocks_decode k_c k_b base_c nblocks (blocks_encode k_c k_b base_c nblocks cs) = cs.
Proof.
  intros k_c k_b base_c nblocks.
  induction nblocks as [| n' IH]; intros cs Hbase Hpow Hlen Hcs.
  - destruct cs; simpl in *; [reflexivity | lia].
  - simpl.
    set (hd := firstn k_c cs).
    set (tl := skipn k_c cs).
    assert (Hhd_len : length hd = k_c) by (unfold hd; rewrite length_firstn; lia).
    assert (Htl_len : length tl = (n' * k_c)%nat) by (unfold tl; rewrite length_skipn; lia).
    assert (Hhd_fa : Forall (fun c => 0 <= c < base_c) hd) by (apply Forall_firstn_c; exact Hcs).
    assert (Htl_fa : Forall (fun c => 0 <= c < base_c) tl) by (apply Forall_skipn_c; exact Hcs).
    assert (Hu_len : length (unpack_radices 256 k_b (pack_radices base_c hd)) = k_b)
      by apply length_unpack_radices.
    rewrite firstn_app_exact_l by exact Hu_len.
    rewrite skipn_app_exact_l by exact Hu_len.
    assert (Hp_bnd : 0 <= pack_radices base_c hd < 256 ^ Z.of_nat k_b).
    { rewrite <- Hpow, <- Hhd_len. apply pack_radices_bound; assumption. }
    rewrite pack_unpack_id by (lia || exact Hp_bnd).
    rewrite <- Hhd_len at 1.
    rewrite unpack_pack_id by assumption.
    rewrite IH by assumption.
    unfold hd, tl. apply firstn_skipn.
Qed.

Lemma blocks_encode_decode_id : forall k_c k_b base_c nblocks bs,
  0 < base_c ->
  base_c ^ Z.of_nat k_c = 256 ^ Z.of_nat k_b ->
  length bs = (nblocks * k_b)%nat ->
  Forall (fun b => 0 <= b < 256) bs ->
  blocks_encode k_c k_b base_c nblocks (blocks_decode k_c k_b base_c nblocks bs) = bs.
Proof.
  intros k_c k_b base_c nblocks.
  induction nblocks as [| n' IH]; intros bs Hbase Hpow Hlen Hbs.
  - destruct bs; simpl in *; [reflexivity | lia].
  - simpl.
    set (hd := firstn k_b bs).
    set (tl := skipn k_b bs).
    assert (Hhd_len : length hd = k_b) by (unfold hd; rewrite length_firstn; lia).
    assert (Htl_len : length tl = (n' * k_b)%nat) by (unfold tl; rewrite length_skipn; lia).
    assert (Hhd_fa : Forall (fun b => 0 <= b < 256) hd) by (apply Forall_firstn_c; exact Hbs).
    assert (Htl_fa : Forall (fun b => 0 <= b < 256) tl) by (apply Forall_skipn_c; exact Hbs).
    assert (Hu_len : length (unpack_radices base_c k_c (pack_radices 256 hd)) = k_c)
      by apply length_unpack_radices.
    rewrite firstn_app_exact_l by exact Hu_len.
    rewrite skipn_app_exact_l by exact Hu_len.
    assert (Hp_bnd : 0 <= pack_radices 256 hd < base_c ^ Z.of_nat k_c).
    { rewrite Hpow, <- Hhd_len. apply pack_radices_bound; [lia | exact Hhd_fa]. }
    rewrite pack_unpack_id by assumption.
    rewrite <- Hhd_len at 1.
    rewrite unpack_pack_id by (lia || exact Hhd_fa).
    rewrite IH by assumption.
    unfold hd, tl. apply firstn_skipn.
Qed.

(* Concrete FIPS 203 ML-KEM-1024 encoders/decoders for d in {1, 5, 11, 12} *)

Definition byte_encode_1 (cs : list Z) : list Z :=
  blocks_encode 8%nat 1%nat 2 32%nat cs.

Definition byte_decode_1 (bs : list Z) : list Z :=
  blocks_decode 8%nat 1%nat 2 32%nat bs.

Definition byte_encode_5 (cs : list Z) : list Z :=
  blocks_encode 8%nat 5%nat 32 32%nat cs.

Definition byte_decode_5 (bs : list Z) : list Z :=
  blocks_decode 8%nat 5%nat 32 32%nat bs.

Definition byte_encode_11 (cs : list Z) : list Z :=
  blocks_encode 8%nat 11%nat 2048 32%nat cs.

Definition byte_decode_11 (bs : list Z) : list Z :=
  blocks_decode 8%nat 11%nat 2048 32%nat bs.

Definition byte_encode_12 (cs : list Z) : list Z :=
  blocks_encode 2%nat 3%nat 4096 128%nat cs.

Definition byte_decode_12_raw (bs : list Z) : list Z :=
  blocks_decode 2%nat 3%nat 4096 128%nat bs.

Definition byte_decode_12 (bs : list Z) : list Z :=
  map (fun c => c mod 3329) (byte_decode_12_raw bs).

Definition byte_decode_12_strict (bs : list Z) : option (list Z) :=
  let cs := byte_decode_12_raw bs in
  if Nat.eqb (length bs) 384%nat && forallb (fun c => Z.ltb c 3329) cs then
    Some cs
  else
    None.

Definition byte_encode (d : nat) (cs : list Z) : list Z :=
  match d with
  | 1%nat => byte_encode_1 cs
  | 5%nat => byte_encode_5 cs
  | 11%nat => byte_encode_11 cs
  | 12%nat => byte_encode_12 cs
  | _ => []
  end.

Definition byte_decode (d : nat) (bs : list Z) : list Z :=
  match d with
  | 1%nat => byte_decode_1 bs
  | 5%nat => byte_decode_5 bs
  | 11%nat => byte_decode_11 bs
  | 12%nat => byte_decode_12 bs
  | _ => []
  end.

Lemma byte_decode_encode_1_id : forall cs,
  length cs = 256%nat ->
  Forall (fun c => 0 <= c < 2) cs ->
  byte_decode_1 (byte_encode_1 cs) = cs.
Proof.
  intros cs Hlen Hfa. unfold byte_decode_1, byte_encode_1.
  apply blocks_decode_encode_id; [lia | reflexivity | exact Hlen | exact Hfa].
Qed.

Lemma byte_encode_decode_1_id : forall bs,
  length bs = 32%nat ->
  Forall (fun b => 0 <= b < 256) bs ->
  byte_encode_1 (byte_decode_1 bs) = bs.
Proof.
  intros bs Hlen Hfa. unfold byte_decode_1, byte_encode_1.
  apply blocks_encode_decode_id; [lia | reflexivity | exact Hlen | exact Hfa].
Qed.

Lemma byte_decode_encode_5_id : forall cs,
  length cs = 256%nat ->
  Forall (fun c => 0 <= c < 32) cs ->
  byte_decode_5 (byte_encode_5 cs) = cs.
Proof.
  intros cs Hlen Hfa. unfold byte_decode_5, byte_encode_5.
  apply blocks_decode_encode_id; [lia | reflexivity | exact Hlen | exact Hfa].
Qed.

Lemma byte_encode_decode_5_id : forall bs,
  length bs = 160%nat ->
  Forall (fun b => 0 <= b < 256) bs ->
  byte_encode_5 (byte_decode_5 bs) = bs.
Proof.
  intros bs Hlen Hfa. unfold byte_decode_5, byte_encode_5.
  apply blocks_encode_decode_id; [lia | reflexivity | exact Hlen | exact Hfa].
Qed.

Lemma byte_decode_encode_11_id : forall cs,
  length cs = 256%nat ->
  Forall (fun c => 0 <= c < 2048) cs ->
  byte_decode_11 (byte_encode_11 cs) = cs.
Proof.
  intros cs Hlen Hfa. unfold byte_decode_11, byte_encode_11.
  apply blocks_decode_encode_id; [lia | reflexivity | exact Hlen | exact Hfa].
Qed.

Lemma byte_encode_decode_11_id : forall bs,
  length bs = 352%nat ->
  Forall (fun b => 0 <= b < 256) bs ->
  byte_encode_11 (byte_decode_11 bs) = bs.
Proof.
  intros bs Hlen Hfa. unfold byte_decode_11, byte_encode_11.
  apply blocks_encode_decode_id; [lia | reflexivity | exact Hlen | exact Hfa].
Qed.

Lemma byte_decode_encode_12_raw_id : forall cs,
  length cs = 256%nat ->
  Forall (fun c => 0 <= c < 4096) cs ->
  byte_decode_12_raw (byte_encode_12 cs) = cs.
Proof.
  intros cs Hlen Hfa. unfold byte_decode_12_raw, byte_encode_12.
  apply blocks_decode_encode_id; [lia | reflexivity | exact Hlen | exact Hfa].
Qed.

Lemma byte_encode_decode_12_raw_id : forall bs,
  length bs = 384%nat ->
  Forall (fun b => 0 <= b < 256) bs ->
  byte_encode_12 (byte_decode_12_raw bs) = bs.
Proof.
  intros bs Hlen Hfa. unfold byte_decode_12_raw, byte_encode_12.
  apply blocks_encode_decode_id; [lia | reflexivity | exact Hlen | exact Hfa].
Qed.

Lemma map_mod_id : forall m xs,
  Forall (fun x => 0 <= x < m) xs ->
  map (fun x => x mod m) xs = xs.
Proof.
  intros m xs Hfa. induction Hfa as [| x tl Hx Htl IH]; simpl; [reflexivity |].
  rewrite Z.mod_small by exact Hx. rewrite IH. reflexivity.
Qed.

Lemma byte_decode_encode_12_id : forall cs,
  length cs = 256%nat ->
  Forall (fun c => 0 <= c < 3329) cs ->
  byte_decode_12 (byte_encode_12 cs) = cs.
Proof.
  intros cs Hlen Hfa. unfold byte_decode_12.
  rewrite byte_decode_encode_12_raw_id.
  - apply map_mod_id; exact Hfa.
  - exact Hlen.
  - rewrite Forall_forall in *. intros x Hx. specialize (Hfa x Hx). lia.
Qed.

Theorem byte_decode_encode_id : forall (d : nat) (cs : list Z),
  (d = 1%nat \/ d = 5%nat \/ d = 11%nat \/ d = 12%nat) ->
  length cs = 256%nat ->
  Forall (fun c => 0 <= c < (if Nat.eqb d 12%nat then 3329 else 2 ^ Z.of_nat d)) cs ->
  byte_decode d (byte_encode d cs) = cs.
Proof.
  intros d cs Hd Hlen Hfa.
  destruct Hd as [-> | [-> | [-> | ->]]]; simpl in *.
  - apply byte_decode_encode_1_id; assumption.
  - apply byte_decode_encode_5_id; assumption.
  - apply byte_decode_encode_11_id; assumption.
  - apply byte_decode_encode_12_id; assumption.
Qed.

Theorem byte_encode_decode_id : forall (d : nat) (bs : list Z),
  (d = 1%nat \/ d = 5%nat \/ d = 11%nat \/ d = 12%nat) ->
  length bs = (32 * d)%nat ->
  Forall (fun b => 0 <= b < 256) bs ->
  (d = 12%nat -> Forall (fun c => c < 3329) (byte_decode_12_raw bs)) ->
  byte_encode d (byte_decode d bs) = bs.
Proof.
  intros d bs Hd Hlen Hfa H12.
  destruct Hd as [-> | [-> | [-> | ->]]]; simpl in *.
  - apply byte_encode_decode_1_id; assumption.
  - apply byte_encode_decode_5_id; assumption.
  - apply byte_encode_decode_11_id; assumption.
  - unfold byte_decode_12.
    assert (Hlt : Forall (fun c => 0 <= c < 3329) (byte_decode_12_raw bs)).
    { pose proof (blocks_decode_coeffs_bound 2%nat 3%nat 4096 128%nat bs ltac:(lia)) as Hraw.
      specialize (H12 eq_refl).
      rewrite Forall_forall in *. intros c Hc.
      specialize (Hraw c Hc). specialize (H12 c Hc). lia. }
    rewrite map_mod_id by exact Hlt.
    apply byte_encode_decode_12_raw_id; assumption.
Qed.

Theorem byte_decode_12_strict_iff : forall (bs : list Z) (cs : list Z),
  byte_decode_12_strict bs = Some cs <->
  (length bs = 384%nat /\
   cs = byte_decode_12_raw bs /\
   length cs = 256%nat /\
   Forall (fun c => 0 <= c < 3329) cs).
Proof.
  intros bs cs.
  unfold byte_decode_12_strict.
  pose proof (length_blocks_decode 2%nat 3%nat 4096 128%nat bs) as Hlen_raw.
  pose proof (blocks_decode_coeffs_bound 2%nat 3%nat 4096 128%nat bs ltac:(lia)) as Hbnd_raw.
  fold (byte_decode_12_raw bs) in Hlen_raw, Hbnd_raw.
  simpl in Hlen_raw.
  split.
  - intros H.
    destruct (Nat.eqb (length bs) 384%nat && forallb (fun c => Z.ltb c 3329) (byte_decode_12_raw bs)) eqn:E;
      [| discriminate].
    inversion H; subst; clear H.
    apply andb_prop in E. destruct E as [Hbl Hfor].
    rewrite Nat.eqb_eq in Hbl.
    rewrite forallb_forall in Hfor.
    repeat split; try assumption.
    rewrite Forall_forall in *.
    intros c Hc.
    specialize (Hbnd_raw c Hc).
    specialize (Hfor c Hc). rewrite Z.ltb_lt in Hfor. lia.
  - intros [Hbl [Heq [_ Hfa]]].
    subst cs.
    assert (E1 : Nat.eqb (length bs) 384%nat = true) by (apply Nat.eqb_eq; exact Hbl).
    assert (E2 : forallb (fun c => Z.ltb c 3329) (byte_decode_12_raw bs) = true).
    { rewrite forallb_forall. rewrite Forall_forall in Hfa.
      intros c Hc. apply Z.ltb_lt. specialize (Hfa c Hc). lia. }
    rewrite E1, E2. reflexivity.
Qed.

(* ========================================================================= *)
(* 3. SamplePolyCBD_2 (FIPS 203 Algorithm 8, eta = 2)                        *)
(* ========================================================================= *)

Definition cbd2_nibble (n : Z) : Z :=
  (n mod 2) + ((n / 2) mod 2) - ((n / 4) mod 2) - ((n / 8) mod 2).

Fixpoint sample_poly_cbd2_signed (bs : list Z) : list Z :=
  match bs with
  | [] => []
  | b :: tl =>
    let u := b mod 256 in
    cbd2_nibble (u mod 16) :: cbd2_nibble (u / 16) :: sample_poly_cbd2_signed tl
  end.

Definition sample_poly_cbd2 (bs : list Z) : list Z :=
  map (fun x => x mod 3329) (sample_poly_cbd2_signed bs).

Lemma cbd2_nibble_bound : forall n : Z,
  -2 <= cbd2_nibble n <= 2.
Proof.
  intros n. unfold cbd2_nibble.
  pose proof (Z.mod_pos_bound n 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (n / 2) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (n / 4) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (n / 8) 2 ltac:(lia)).
  lia.
Qed.

Lemma sample_poly_cbd2_signed_props : forall bs : list Z,
  length (sample_poly_cbd2_signed bs) = (2 * length bs)%nat /\
  Forall (fun c => -2 <= c <= 2) (sample_poly_cbd2_signed bs).
Proof.
  induction bs as [| b tl [IHlen IHfa]]; simpl.
  - split; [reflexivity | constructor].
  - split; [lia |].
    constructor; [apply cbd2_nibble_bound |].
    constructor; [apply cbd2_nibble_bound | exact IHfa].
Qed.

Theorem cbd2_coeff_bound : forall bs : list Z,
  length bs = 128%nat ->
  length (sample_poly_cbd2_signed bs) = 256%nat /\
  Forall (fun c => -2 <= c <= 2) (sample_poly_cbd2_signed bs).
Proof.
  intros bs Hlen.
  destruct (sample_poly_cbd2_signed_props bs) as [Hl Hfa].
  split; [lia | exact Hfa].
Qed.

(* ========================================================================= *)
(* 4. SampleNTT Rejection Sampling (FIPS 203 Algorithm 7)                    *)
(* ========================================================================= *)

Fixpoint sample_ntt_loop (bs : list Z) (need : nat) : list Z :=
  match need with
  | O => []
  | S n1 =>
    match bs with
    | b0 :: b1 :: b2 :: tl =>
      let u0 := b0 mod 256 in
      let u1 := b1 mod 256 in
      let u2 := b2 mod 256 in
      let d1 := u0 + 256 * (u1 mod 16) in
      let d2 := (u1 / 16) + 16 * u2 in
      if Z.ltb d1 3329 then
        match n1 with
        | O => [d1]
        | S n2 =>
          if Z.ltb d2 3329 then d1 :: d2 :: sample_ntt_loop tl n2
          else d1 :: sample_ntt_loop tl n1
        end
      else
        if Z.ltb d2 3329 then d2 :: sample_ntt_loop tl n1
        else sample_ntt_loop tl (S n1)
    | _ => []
    end
  end.

Lemma sample_ntt_loop_aux : forall m bs need,
  (length bs <= m)%nat ->
  Forall (fun c => 0 <= c < 3329) (sample_ntt_loop bs need) /\
  (length (sample_ntt_loop bs need) <= need)%nat.
Proof.
  induction m as [| m' IH]; intros bs need Hlen.
  - destruct bs; simpl in *; try lia.
    destruct need; simpl; split; try constructor; lia.
  - destruct need as [| n1]; [destruct bs; simpl; split; [constructor | lia | constructor | lia] |].
    destruct bs as [| b0 [| b1 [| b2 tl]]];
      try (simpl; split; [constructor | lia]).
    cbn [sample_ntt_loop].
    set (u0 := b0 mod 256).
    set (u1 := b1 mod 256).
    set (u2 := b2 mod 256).
    pose proof (Z.mod_pos_bound b0 256 ltac:(lia)) as Hu0.
    pose proof (Z.mod_pos_bound b1 256 ltac:(lia)) as Hu1.
    pose proof (Z.mod_pos_bound b2 256 ltac:(lia)) as Hu2.
    pose proof (Z.mod_pos_bound u1 16 ltac:(lia)) as Hu1m.
    assert (Hu1d : 0 <= u1 / 16) by (apply Z.div_pos; lia).
    fold u0 in Hu0 |- *. fold u1 in Hu1 |- *. fold u2 in Hu2 |- *.
    set (d1 := u0 + 256 * (u1 mod 16)).
    set (d2 := u1 / 16 + 16 * u2).
    fold d1 d2.
    assert (Hd1_nn : 0 <= d1) by lia.
    assert (Hd2_nn : 0 <= d2) by lia.
    assert (Htl_len : (length tl <= m')%nat) by (simpl in Hlen; lia).
    destruct (Z.ltb d1 3329) eqn:H1.
    + apply Z.ltb_lt in H1.
      destruct n1 as [| n2].
      * simpl; split; [constructor; [lia | constructor] | lia].
      * destruct (Z.ltb d2 3329) eqn:H2.
        -- apply Z.ltb_lt in H2.
           destruct (IH tl n2 Htl_len) as [IHfa IHlen].
           simpl; split; [constructor; [lia | constructor; [lia | exact IHfa]] | lia].
        -- destruct (IH tl (S n2) Htl_len) as [IHfa IHlen].
           simpl; split; [constructor; [lia | exact IHfa] | lia].
    + destruct (Z.ltb d2 3329) eqn:H2.
      * apply Z.ltb_lt in H2.
        destruct (IH tl n1 Htl_len) as [IHfa IHlen].
        simpl; split; [constructor; [lia | exact IHfa] | lia].
      * destruct (IH tl (S n1) Htl_len) as [IHfa IHlen].
        split; assumption.
Qed.

Theorem sample_ntt_coeff_bound : forall (bs : list Z) (need : nat),
  Forall (fun c => 0 <= c < 3329) (sample_ntt_loop bs need) /\
  (length (sample_ntt_loop bs need) <= need)%nat.
Proof.
  intros bs need.
  apply (sample_ntt_loop_aux (length bs) bs need ltac:(lia)).
Qed.
