(** * FIPS 204 ML-DSA-87 Bit-Packing Codecs, Hint Codec, and Samplers
 *
 * Track B: Rocq 9.2 (Stdlib).
 * Zero admitted proofs, zero custom axioms, closed under the global context.
 *
 * Proves:
 *   1. Round-trip bijectivity for all 6 FIPS 204 ML-DSA-87 codecs:
 *      - t1 (10-bit SimpleBitPack, 320 bytes): unpack_pack_t1_id, pack_unpack_t1_id
 *      - t0 (13-bit BitPack, 416 bytes): unpack_pack_t0_id, pack_unpack_t0_id
 *      - eta2 (3-bit BitPack, 96 bytes) + strict rejection:
 *        unpack_pack_eta2_id, pack_unpack_eta2_id, unpack_eta2_strict_iff
 *      - w1 (4-bit SimpleBitPack, 128 bytes): unpack_pack_w1_id, pack_unpack_w1_id
 *      - z20 (20-bit BitPack, 640 bytes): unpack_pack_z20_id, pack_unpack_z20_id
 *      - hint (HintBitPack/HintBitUnpack, 83 bytes):
 *        unpack_pack_hint_id, pack_unpack_hint_id, unpack_hint_strict_valid
 *   2. Sampler range and structural invariants:
 *      - rej_ntt_poly_bound: all entries in [0, q-1]
 *      - rej_bounded_poly_bound: all entries in [-2, 2]
 *      - expand_mask_poly_bound: length 256, all entries in [-gamma1+1, gamma1]
 *      - sample_in_ball_weight_tau: length 256, entries in {-1, 0, 1}, exact weight 60.
 *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From Mldsa87Verified Require Import MldsaField.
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

Arguments blocks_encode : simpl never.
Arguments blocks_decode : simpl never.

Lemma Some_inj : forall (A : Type) (x y : A), Some x = Some y -> x = y.
Proof. intros A x y H. inversion H; reflexivity. Qed.

Lemma map_sub_invol : forall (b : Z) (xs : list Z),
  map (fun x => b - x) (map (fun x => b - x) xs) = xs.
Proof.
  intros b xs. rewrite map_map.
  transitivity (map (fun x => x) xs); [apply map_ext; intros x; lia | apply map_id].
Qed.

(* ========================================================================= *)
(* 2. The 5 Bit-Packed Polynomial Codecs (t1, t0, eta2, w1, z20)             *)
(* ========================================================================= *)

(* 2.1 t1: 10-bit SimpleBitPack (320 bytes) *)
Definition pack_t1 (cs : list Z) : list Z :=
  blocks_encode 4%nat 5%nat 1024 64%nat cs.

Definition unpack_t1 (bs : list Z) : list Z :=
  blocks_decode 4%nat 5%nat 1024 64%nat bs.

Theorem unpack_pack_t1_id : forall cs,
  length cs = 256%nat ->
  Forall (fun c => 0 <= c < 1024) cs ->
  unpack_t1 (pack_t1 cs) = cs.
Proof.
  intros cs Hlen Hfa. unfold unpack_t1, pack_t1.
  apply blocks_decode_encode_id; [lia | reflexivity | exact Hlen | exact Hfa].
Qed.

Theorem pack_unpack_t1_id : forall bs,
  length bs = 320%nat ->
  Forall (fun b => 0 <= b < 256) bs ->
  pack_t1 (unpack_t1 bs) = bs.
Proof.
  intros bs Hlen Hfa. unfold unpack_t1, pack_t1.
  apply blocks_encode_decode_id; [lia | reflexivity | exact Hlen | exact Hfa].
Qed.

(* 2.2 t0: 13-bit BitPack(4095, 4096) (416 bytes) *)
Definition pack_t0 (cs : list Z) : list Z :=
  blocks_encode 8%nat 13%nat 8192 32%nat (map (fun c => 4096 - c) cs).

Definition unpack_t0 (bs : list Z) : list Z :=
  map (fun u => 4096 - u) (blocks_decode 8%nat 13%nat 8192 32%nat bs).

Theorem unpack_pack_t0_id : forall cs,
  length cs = 256%nat ->
  Forall (fun c => -4095 <= c <= 4096) cs ->
  unpack_t0 (pack_t0 cs) = cs.
Proof.
  intros cs Hlen Hfa. unfold unpack_t0, pack_t0.
  rewrite blocks_decode_encode_id.
  - apply map_sub_invol.
  - lia.
  - reflexivity.
  - rewrite length_map; exact Hlen.
  - rewrite Forall_map. eapply Forall_impl; [| exact Hfa]. intros c Hc; cbv beta in *; lia.
Qed.

Theorem pack_unpack_t0_id : forall bs,
  length bs = 416%nat ->
  Forall (fun b => 0 <= b < 256) bs ->
  pack_t0 (unpack_t0 bs) = bs.
Proof.
  intros bs Hlen Hfa. unfold unpack_t0, pack_t0.
  rewrite map_sub_invol.
  apply blocks_encode_decode_id; [lia | reflexivity | exact Hlen | exact Hfa].
Qed.

(* 2.3 eta2: 3-bit BitPack(2, 2) (96 bytes) + strict rejection *)
Definition pack_eta2 (cs : list Z) : list Z :=
  blocks_encode 8%nat 3%nat 8 32%nat (map (fun c => 2 - c) cs).

Definition unpack_eta2_raw (bs : list Z) : list Z :=
  blocks_decode 8%nat 3%nat 8 32%nat bs.

Definition unpack_eta2 (bs : list Z) : list Z :=
  map (fun u => 2 - u) (unpack_eta2_raw bs).

Definition unpack_eta2_strict (bs : list Z) : option (list Z) :=
  let us := unpack_eta2_raw bs in
  if Nat.eqb (length bs) 96%nat && forallb (fun u => Z.leb u 4) us then
    Some (map (fun u => 2 - u) us)
  else
    None.

Theorem unpack_pack_eta2_id : forall cs,
  length cs = 256%nat ->
  Forall (fun c => -2 <= c <= 2) cs ->
  unpack_eta2_strict (pack_eta2 cs) = Some cs.
Proof.
  intros cs Hlen Hfa.
  unfold unpack_eta2_strict, unpack_eta2_raw, pack_eta2.
  assert (Hraw : blocks_decode 8%nat 3%nat 8 32%nat (blocks_encode 8%nat 3%nat 8 32%nat (map (fun c => 2 - c) cs)) =
                 map (fun c => 2 - c) cs).
  { apply blocks_decode_encode_id; [lia | reflexivity | rewrite length_map; exact Hlen |].
    rewrite Forall_map. eapply Forall_impl; [| exact Hfa]; intros c Hc; cbv beta in *; lia. }
  rewrite Hraw.
  rewrite length_blocks_encode. simpl (32 * 3)%nat. rewrite Nat.eqb_refl.
  assert (Hfor : forallb (fun u => Z.leb u 4) (map (fun c => 2 - c) cs) = true).
  { rewrite forallb_forall. intros u Hu. apply in_map_iff in Hu.
    destruct Hu as [c [<- Hcin]]. rewrite Forall_forall in Hfa.
    specialize (Hfa c Hcin). apply Z.leb_le; lia. }
  rewrite Hfor. cbn [andb]. f_equal. apply map_sub_invol.
Qed.

Theorem unpack_eta2_strict_iff : forall bs cs,
  unpack_eta2_strict bs = Some cs <->
  (length bs = 96%nat /\
   cs = unpack_eta2 bs /\
   length cs = 256%nat /\
   Forall (fun u => 0 <= u <= 4) (unpack_eta2_raw bs) /\
   Forall (fun c => -2 <= c <= 2) cs).
Proof.
  intros bs cs.
  unfold unpack_eta2_strict, unpack_eta2. cbv zeta.
  pose proof (length_blocks_decode 8%nat 3%nat 8 32%nat bs) as Hlen_raw.
  pose proof (blocks_decode_coeffs_bound 8%nat 3%nat 8 32%nat bs ltac:(lia)) as Hbnd_raw.
  fold (unpack_eta2_raw bs) in Hlen_raw, Hbnd_raw.
  change (32 * 8)%nat with 256%nat in Hlen_raw.
  split.
  - intros H.
    destruct (Nat.eqb (length bs) 96%nat && forallb (fun u => Z.leb u 4) (unpack_eta2_raw bs)) eqn:E in H;
      [| discriminate].
    apply Some_inj in H. subst cs.
    apply andb_prop in E. destruct E as [Hbl Hfor].
    rewrite Nat.eqb_eq in Hbl. rewrite forallb_forall in Hfor.
    assert (Hu4 : Forall (fun u => 0 <= u <= 4) (unpack_eta2_raw bs)).
    { rewrite Forall_forall in *. intros u Hu.
      specialize (Hbnd_raw u Hu). specialize (Hfor u Hu). rewrite Z.leb_le in Hfor. lia. }
    split; [exact Hbl |].
    split; [reflexivity |].
    split; [rewrite length_map; exact Hlen_raw |].
    split; [exact Hu4 |].
    rewrite Forall_map. eapply Forall_impl; [| exact Hu4]. intros u Hu; cbv beta in *; lia.
  - intros [Hbl [Heq [_ [Hu4 _]]]].
    subst cs.
    assert (E1 : Nat.eqb (length bs) 96%nat = true) by (apply Nat.eqb_eq; exact Hbl).
    assert (E2 : forallb (fun u => Z.leb u 4) (unpack_eta2_raw bs) = true).
    { rewrite forallb_forall. rewrite Forall_forall in Hu4.
      intros u Hu. apply Z.leb_le. specialize (Hu4 u Hu). lia. }
    rewrite E1, E2. reflexivity.
Qed.

Theorem pack_unpack_eta2_id : forall bs cs,
  Forall (fun b => 0 <= b < 256) bs ->
  unpack_eta2_strict bs = Some cs ->
  pack_eta2 cs = bs.
Proof.
  intros bs cs Hbs Hst.
  apply unpack_eta2_strict_iff in Hst.
  destruct Hst as [Hbl [-> _]].
  unfold pack_eta2, unpack_eta2, unpack_eta2_raw.
  rewrite map_sub_invol.
  apply blocks_encode_decode_id; [lia | reflexivity | exact Hbl | exact Hbs].
Qed.

(* 2.4 w1: 4-bit SimpleBitPack (128 bytes) *)
Definition pack_w1 (cs : list Z) : list Z :=
  blocks_encode 2%nat 1%nat 16 128%nat cs.

Definition unpack_w1 (bs : list Z) : list Z :=
  blocks_decode 2%nat 1%nat 16 128%nat bs.

Theorem unpack_pack_w1_id : forall cs,
  length cs = 256%nat ->
  Forall (fun c => 0 <= c < 16) cs ->
  unpack_w1 (pack_w1 cs) = cs.
Proof.
  intros cs Hlen Hfa. unfold unpack_w1, pack_w1.
  apply blocks_decode_encode_id; [lia | reflexivity | exact Hlen | exact Hfa].
Qed.

Theorem pack_unpack_w1_id : forall bs,
  length bs = 128%nat ->
  Forall (fun b => 0 <= b < 256) bs ->
  pack_w1 (unpack_w1 bs) = bs.
Proof.
  intros bs Hlen Hfa. unfold unpack_w1, pack_w1.
  apply blocks_encode_decode_id; [lia | reflexivity | exact Hlen | exact Hfa].
Qed.

(* 2.5 z20: 20-bit BitPack(gamma1 - 1, gamma1) (640 bytes) *)
Definition pack_z20 (cs : list Z) : list Z :=
  blocks_encode 2%nat 5%nat 1048576 128%nat (map (fun c => 524288 - c) cs).

Definition unpack_z20 (bs : list Z) : list Z :=
  map (fun u => 524288 - u) (blocks_decode 2%nat 5%nat 1048576 128%nat bs).

Theorem unpack_pack_z20_id : forall cs,
  length cs = 256%nat ->
  Forall (fun c => -524287 <= c <= 524288) cs ->
  unpack_z20 (pack_z20 cs) = cs.
Proof.
  intros cs Hlen Hfa. unfold unpack_z20, pack_z20.
  rewrite blocks_decode_encode_id.
  - apply map_sub_invol.
  - lia.
  - reflexivity.
  - rewrite length_map; exact Hlen.
  - rewrite Forall_map. eapply Forall_impl; [| exact Hfa]. intros c Hc; cbv beta in *; lia.
Qed.

Theorem pack_unpack_z20_id : forall bs,
  length bs = 640%nat ->
  Forall (fun b => 0 <= b < 256) bs ->
  pack_z20 (unpack_z20 bs) = bs.
Proof.
  intros bs Hlen Hfa. unfold unpack_z20, pack_z20.
  rewrite map_sub_invol.
  apply blocks_encode_decode_id; [lia | reflexivity | exact Hlen | exact Hfa].
Qed.

(* ========================================================================= *)
(* 3. HintBitPack / HintBitUnpack (FIPS 204 Algorithms 20-21, 83 bytes)      *)
(* ========================================================================= *)

Definition hint_poly_indices_len (n : nat) (p : list Z) : list Z :=
  map Z.of_nat (filter (fun j => negb (Z.eqb (nth j p 0) 0)) (seq 0 n)).

Definition hint_poly_indices (p : list Z) : list Z :=
  hint_poly_indices_len 256%nat p.

Lemma in_hint_poly_indices_len : forall n p x,
  In x (hint_poly_indices_len n p) <->
  exists j, (j < n)%nat /\ x = Z.of_nat j /\ nth j p 0 <> 0.
Proof.
  intros n p x. unfold hint_poly_indices_len.
  rewrite in_map_iff. split.
  - intros [j [<- Hjf]]. apply filter_In in Hjf. destruct Hjf as [Hs Hnz].
    apply in_seq in Hs. rewrite negb_true_iff, Z.eqb_neq in Hnz.
    exists j; repeat split; lia || exact Hnz.
  - intros [j [Hj [-> Hnz]]]. exists j; split; [reflexivity |].
    apply filter_In; split; [apply in_seq; lia |].
    rewrite negb_true_iff, Z.eqb_neq; exact Hnz.
Qed.

Lemma in_hint_poly_indices : forall p x,
  In x (hint_poly_indices p) <->
  exists j, (j < 256)%nat /\ x = Z.of_nat j /\ nth j p 0 <> 0.
Proof. intros p x. exact (in_hint_poly_indices_len 256%nat p x). Qed.

Definition poly_of_indices (idxs : list Z) : list Z :=
  map (fun j => if existsb (Z.eqb (Z.of_nat j)) idxs then 1 else 0) (seq 0 256).

Arguments hint_poly_indices : simpl never.
Arguments poly_of_indices : simpl never.

Fixpoint strictly_increasing_above (lo : Z) (xs : list Z) : bool :=
  match xs with
  | [] => true
  | x :: tl => Z.ltb lo x && Z.ltb x 256 && strictly_increasing_above x tl
  end.

Definition strictly_increasing_indices (xs : list Z) : bool :=
  strictly_increasing_above (-1) xs.

Fixpoint hint_pack_collect (hs : list (list Z)) (acc_len : Z) : list Z * list Z :=
  match hs with
  | [] => ([], [])
  | p :: tl =>
    let idxs := hint_poly_indices p in
    let new_len := acc_len + Z.of_nat (length idxs) in
    let '(rest_idxs, rest_offs) := hint_pack_collect tl new_len in
    (idxs ++ rest_idxs, new_len :: rest_offs)
  end.

Definition pack_hint (hs : list (list Z)) : list Z :=
  let '(all_idxs, offs) := hint_pack_collect hs 0 in
  all_idxs ++ repeat 0 (75 - length all_idxs)%nat ++ offs.

Fixpoint hint_unpack_polys (body : list Z) (offs : list Z) (prev : Z) : option (list (list Z)) :=
  match offs with
  | [] => Some []
  | off :: rest =>
    if Z.leb prev off && Z.leb off 75 then
      let seg := firstn (Z.to_nat (off - prev)) (skipn (Z.to_nat prev) body) in
      if strictly_increasing_indices seg then
        match hint_unpack_polys body rest off with
        | Some tl => Some (poly_of_indices seg :: tl)
        | None => None
        end
      else None
    else None
  end.

Definition unpack_hint (y : list Z) : option (list (list Z)) :=
  if Nat.eqb (length y) 83%nat then
    let body := firstn 75 y in
    let offs := skipn 75 y in
    let last_off := nth 7 offs 0 in
    if Z.leb 0 last_off && Z.leb last_off 75 &&
       forallb (Z.eqb 0) (skipn (Z.to_nat last_off) body) then
      hint_unpack_polys body offs 0
    else None
  else None.

Definition poly_weight (p : list Z) : nat :=
  length (filter (fun x => negb (Z.eqb x 0)) p).

Definition hint_vec_weight (hs : list (list Z)) : nat :=
  fold_right (fun p acc => (length (hint_poly_indices p) + acc)%nat) 0%nat hs.

Definition valid_hint_poly (p : list Z) : Prop :=
  length p = 256%nat /\ Forall (fun x => x = 0 \/ x = 1) p.

Definition valid_hint_vec (hs : list (list Z)) : Prop :=
  length hs = 8%nat /\
  Forall valid_hint_poly hs /\
  (hint_vec_weight hs <= 75)%nat.

Lemma strictly_increasing_above_mono : forall lo1 lo2 xs,
  lo1 <= lo2 ->
  strictly_increasing_above lo2 xs = true ->
  strictly_increasing_above lo1 xs = true.
Proof.
  intros lo1 lo2 [| x tl] Hle H; simpl in *; [reflexivity |].
  apply andb_prop in H. destruct H as [H1 H2].
  apply andb_prop in H1. destruct H1 as [Hlo Hhi].
  rewrite Z.ltb_lt in Hlo, Hhi.
  rewrite (proj2 (Z.ltb_lt lo1 x) ltac:(lia)), (proj2 (Z.ltb_lt x 256) Hhi), H2.
  reflexivity.
Qed.

Lemma strictly_increasing_above_all : forall lo xs,
  strictly_increasing_above lo xs = true ->
  Forall (fun x => lo < x < 256) xs.
Proof.
  intros lo xs. revert lo.
  induction xs as [| x tl IH]; intros lo H; simpl in *; [constructor |].
  apply andb_prop in H. destruct H as [H1 H2].
  apply andb_prop in H1. destruct H1 as [Hlo Hhi].
  rewrite Z.ltb_lt in Hlo, Hhi.
  constructor; [lia |].
  eapply Forall_impl; [| apply (IH x H2)]. intros y Hy; cbv beta in *; lia.
Qed.

Lemma filter_seq_inc : forall (f : nat -> bool) start len lo,
  lo < Z.of_nat start ->
  (start + len <= 256)%nat ->
  strictly_increasing_above lo (map Z.of_nat (filter f (seq start len))) = true.
Proof.
  intros f start len. revert start.
  induction len as [| l' IH]; intros start lo Hlo Hmax; simpl; [reflexivity |].
  destruct (f start) eqn:Hf; simpl.
  - rewrite (proj2 (Z.ltb_lt lo (Z.of_nat start)) Hlo).
    rewrite (proj2 (Z.ltb_lt (Z.of_nat start) 256) ltac:(lia)).
    simpl. apply IH; lia.
  - apply IH; lia.
Qed.

Lemma hint_poly_indices_strict : forall p,
  strictly_increasing_indices (hint_poly_indices p) = true.
Proof.
  intros p. unfold strictly_increasing_indices, hint_poly_indices, hint_poly_indices_len.
  apply filter_seq_inc; lia.
Qed.

Lemma length_poly_of_indices : forall idxs,
  length (poly_of_indices idxs) = 256%nat.
Proof.
  intros idxs. unfold poly_of_indices. rewrite length_map, length_seq. reflexivity.
Qed.

Lemma poly_of_indices_bits : forall idxs,
  Forall (fun x => x = 0 \/ x = 1) (poly_of_indices idxs).
Proof.
  intros idxs. unfold poly_of_indices.
  rewrite Forall_map, Forall_forall. intros j _.
  destruct (existsb (Z.eqb (Z.of_nat j)) idxs); [right | left]; reflexivity.
Qed.

Lemma nth_poly_of_indices : forall idxs k,
  (k < 256)%nat ->
  nth k (poly_of_indices idxs) 0 =
    if existsb (Z.eqb (Z.of_nat k)) idxs then 1 else 0.
Proof.
  intros idxs k Hk. unfold poly_of_indices.
  set (f := fun j : nat => if existsb (Z.eqb (Z.of_nat j)) idxs then 1 else 0).
  rewrite (nth_indep _ 0 (f 0%nat)) by (rewrite length_map, length_seq; exact Hk).
  rewrite map_nth, seq_nth by exact Hk.
  subst f; reflexivity.
Qed.

Lemma filter_seq_existsb : forall start len idxs,
  (start + len <= 256)%nat ->
  strictly_increasing_above (Z.of_nat start - 1) idxs = true ->
  Forall (fun x => x < Z.of_nat (start + len)) idxs ->
  map Z.of_nat (filter (fun j => existsb (Z.eqb (Z.of_nat j)) idxs) (seq start len)) = idxs.
Proof.
  intros start len. revert start.
  induction len as [| l' IH]; intros start idxs Hmax Hinc Hup.
  - destruct idxs as [| x tl]; [reflexivity |].
    simpl in Hinc. apply andb_prop in Hinc. destruct Hinc as [H1 _].
    apply andb_prop in H1. destruct H1 as [Hlo _]. rewrite Z.ltb_lt in Hlo.
    inversion Hup; subst; lia.
  - simpl seq. simpl filter.
    destruct idxs as [| x tl].
    + simpl existsb. apply (IH (S start) []); try lia; try reflexivity; constructor.
    + simpl in Hinc. apply andb_prop in Hinc. destruct Hinc as [H1 Htl].
      apply andb_prop in H1. destruct H1 as [Hlo Hhi]. rewrite Z.ltb_lt in Hlo, Hhi.
      inversion Hup as [| ? ? Hx_up Htl_up]; subst.
      destruct (Z.eqb (Z.of_nat start) x) eqn:Heq.
      * apply Z.eqb_eq in Heq. subst x.
        simpl existsb. rewrite Z.eqb_refl. simpl.
        f_equal.
        assert (Hext : filter (fun j => (Z.of_nat j =? Z.of_nat start) || existsb (Z.eqb (Z.of_nat j)) tl) (seq (S start) l') =
                       filter (fun j => existsb (Z.eqb (Z.of_nat j)) tl) (seq (S start) l')).
        { apply filter_ext_in. intros j Hj. apply in_seq in Hj.
          assert (Hne : Z.eqb (Z.of_nat j) (Z.of_nat start) = false) by (apply Z.eqb_neq; lia).
          rewrite Hne. reflexivity. }
        rewrite Hext. apply IH; try lia.
        -- eapply strictly_increasing_above_mono; [| exact Htl]; lia.
        -- eapply Forall_impl; [| exact Htl_up]; intros y Hy; cbv beta in *; lia.
      * pose proof (proj1 (Z.eqb_neq _ _) Heq) as Heq_ne.
        assert (Hnf : existsb (Z.eqb (Z.of_nat start)) tl = false).
        { destruct (existsb (Z.eqb (Z.of_nat start)) tl) eqn:Hex; [| reflexivity].
          apply existsb_exists in Hex. destruct Hex as [y [Hy Heqy]].
          apply Z.eqb_eq in Heqy. pose proof (strictly_increasing_above_all _ _ Htl) as Hfa.
          rewrite Forall_forall in Hfa. specialize (Hfa y Hy). lia. }
        change (existsb (Z.eqb (Z.of_nat start)) (x :: tl))
          with ((Z.of_nat start =? x) || existsb (Z.eqb (Z.of_nat start)) tl).
        rewrite Heq, Hnf. cbn [orb].
        apply (IH (S start) (x :: tl)); try lia.
        -- cbn [strictly_increasing_above]. rewrite (proj2 (Z.ltb_lt (Z.of_nat (S start) - 1) x) ltac:(lia)), (proj2 (Z.ltb_lt x 256) Hhi), Htl. reflexivity.
        -- eapply Forall_impl; [| exact Hup]; intros y Hy; cbv beta in *; lia.
Qed.

Lemma hint_poly_indices_of_indices : forall idxs,
  strictly_increasing_indices idxs = true ->
  hint_poly_indices (poly_of_indices idxs) = idxs.
Proof.
  intros idxs Hinc.
  unfold hint_poly_indices, hint_poly_indices_len.
  assert (Hext : filter (fun j => negb (Z.eqb (nth j (poly_of_indices idxs) 0) 0)) (seq 0 256) =
                 filter (fun j => existsb (Z.eqb (Z.of_nat j)) idxs) (seq 0 256)).
  { apply filter_ext_in. intros j Hj. apply in_seq in Hj.
    rewrite nth_poly_of_indices by lia.
    destruct (existsb (Z.eqb (Z.of_nat j)) idxs); reflexivity. }
  rewrite Hext.
  apply filter_seq_existsb; [lia | exact Hinc |].
  pose proof (strictly_increasing_above_all _ _ Hinc) as Hfa.
  eapply Forall_impl; [| exact Hfa]; intros x Hx; cbv beta in *; simpl; lia.
Qed.

Lemma poly_of_indices_hint_poly : forall p,
  valid_hint_poly p ->
  poly_of_indices (hint_poly_indices p) = p.
Proof.
  intros p [Hlen Hbits].
  apply (nth_ext _ _ 0 0); [rewrite length_poly_of_indices; lia |].
  intros i Hi. rewrite length_poly_of_indices in Hi.
  rewrite nth_poly_of_indices by exact Hi.
  assert (Hbi : nth i p 0 = 0 \/ nth i p 0 = 1).
  { rewrite Forall_forall in Hbits. apply Hbits, nth_In; lia. }
  destruct (existsb (Z.eqb (Z.of_nat i)) (hint_poly_indices p)) eqn:Hex.
  - apply existsb_exists in Hex. destruct Hex as [x [Hin Hxeq]].
    apply Z.eqb_eq in Hxeq. subst x.
    apply in_hint_poly_indices in Hin.
    destruct Hin as [j [_ [Hji Hnz]]].
    assert (j = i) by lia; subst j. lia.
  - destruct Hbi as [H0 | H1]; [lia |].
    exfalso.
    assert (Hin : In (Z.of_nat i) (hint_poly_indices p)).
    { apply in_hint_poly_indices. exists i; repeat split; lia. }
    assert (Htr : existsb (Z.eqb (Z.of_nat i)) (hint_poly_indices p) = true).
    { apply existsb_exists. exists (Z.of_nat i). split; [exact Hin | apply Z.eqb_refl]. }
    rewrite Hex in Htr; discriminate.
Qed.

Local Opaque hint_poly_indices poly_of_indices.

Lemma last_irrel : forall (A : Type) (xs : list A) (d1 d2 : A),
  xs <> [] -> last xs d1 = last xs d2.
Proof.
  intros A. induction xs as [| x [| y tl] IH]; intros d1 d2 Hne; simpl;
    [contradiction | reflexivity | apply IH; discriminate].
Qed.

Lemma hint_pack_collect_props : forall hs acc,
  let '(all_idxs, offs) := hint_pack_collect hs acc in
  length offs = length hs /\
  length all_idxs = hint_vec_weight hs /\
  (hs <> [] -> last offs acc = acc + Z.of_nat (length all_idxs)).
Proof.
  induction hs as [| p tl IH]; intros acc; simpl.
  - repeat split; try reflexivity; intros H; contradiction.
  - specialize (IH (acc + Z.of_nat (length (hint_poly_indices p)))).
    destruct (hint_pack_collect tl (acc + Z.of_nat (length (hint_poly_indices p)))) as [ri ro] eqn:E.
    destruct IH as [Hlo [Hli Hlast]].
    repeat split; [simpl; lia | simpl; rewrite length_app; lia |].
    intros _. destruct tl as [| p2 tl2].
    + simpl in E. inversion E; subst; simpl; rewrite app_nil_r; lia.
    + assert (Hne : p2 :: tl2 <> []) by discriminate.
      specialize (Hlast Hne).
      destruct ro as [| o0 ro'] eqn:Ero; [simpl in Hlo; lia |].
      replace (last ((acc + Z.of_nat (length (hint_poly_indices p))) :: o0 :: ro') acc)
        with (last (o0 :: ro') acc) by reflexivity.
      rewrite (last_irrel _ (o0 :: ro') acc (acc + Z.of_nat (length (hint_poly_indices p)))) by discriminate.
      rewrite Hlast, length_app. lia.
Qed.

Lemma hint_unpack_polys_collect : forall hs acc prefix suffix,
  Forall valid_hint_poly hs ->
  acc = Z.of_nat (length prefix) ->
  (length prefix + hint_vec_weight hs <= 75)%nat ->
  let '(all_idxs, offs) := hint_pack_collect hs acc in
  hint_unpack_polys (prefix ++ all_idxs ++ suffix) offs acc = Some hs.
Proof.
  induction hs as [| p tl IH]; intros acc prefix suffix Hfa Hacc Hw; simpl; [reflexivity |].
  inversion Hfa as [| ? ? Hp Htl]; subst.
  specialize (IH (Z.of_nat (length prefix) + Z.of_nat (length (hint_poly_indices p)))
                 (prefix ++ hint_poly_indices p) suffix Htl
                 ltac:(rewrite length_app; lia)
                 ltac:(rewrite length_app; simpl in Hw; lia)).
  destruct (hint_pack_collect tl (Z.of_nat (length prefix) + Z.of_nat (length (hint_poly_indices p))))
    as [ri ro] eqn:E.
  cbn [hint_unpack_polys].
  assert (Hle1 : Z.leb (Z.of_nat (length prefix))
                       (Z.of_nat (length prefix) + Z.of_nat (length (hint_poly_indices p))) = true)
    by (apply Z.leb_le; lia).
  assert (Hle2 : Z.leb (Z.of_nat (length prefix) + Z.of_nat (length (hint_poly_indices p))) 75 = true)
    by (apply Z.leb_le; simpl in Hw; lia).
  rewrite Hle1, Hle2. cbn [andb].
  assert (Hseg : firstn (Z.to_nat (Z.of_nat (length prefix) + Z.of_nat (length (hint_poly_indices p)) -
                                   Z.of_nat (length prefix)))
                   (skipn (Z.to_nat (Z.of_nat (length prefix)))
                          (prefix ++ (hint_poly_indices p ++ ri) ++ suffix)) =
                 hint_poly_indices p).
  { rewrite Nat2Z.id, skipn_app_exact_l by reflexivity.
    replace (Z.to_nat (Z.of_nat (length prefix) + Z.of_nat (length (hint_poly_indices p)) -
                       Z.of_nat (length prefix)))
      with (length (hint_poly_indices p)) by lia.
    rewrite <- app_assoc. apply firstn_app_exact_l; reflexivity. }
  rewrite Hseg, hint_poly_indices_strict.
  rewrite <- app_assoc in IH.
  replace (prefix ++ (hint_poly_indices p ++ ri) ++ suffix)
    with (prefix ++ hint_poly_indices p ++ ri ++ suffix)
    by (rewrite !app_assoc; reflexivity).
  rewrite IH, poly_of_indices_hint_poly by exact Hp.
  reflexivity.
Qed.

Theorem unpack_pack_hint_id : forall hs,
  valid_hint_vec hs ->
  unpack_hint (pack_hint hs) = Some hs.
Proof.
  intros hs [Hlen [Hfa Hw]].
  unfold unpack_hint, pack_hint.
  pose proof (hint_pack_collect_props hs 0) as Hcol.
  destruct (hint_pack_collect hs 0) as [all_idxs offs] eqn:E.
  destruct Hcol as [Hlo [Hli Hlast]].
  assert (Hbody_len : length (all_idxs ++ repeat 0 (75 - length all_idxs)%nat) = 75%nat).
  { rewrite length_app, repeat_length; lia. }
  assert (Htot_len : length (all_idxs ++ repeat 0 (75 - length all_idxs)%nat ++ offs) = 83%nat).
  { rewrite !length_app, repeat_length; lia. }
  rewrite Htot_len. change (Nat.eqb 83 83) with true.
  rewrite app_assoc.
  rewrite firstn_app_exact_l by exact Hbody_len.
  rewrite skipn_app_exact_l by exact Hbody_len.
  assert (Hne : hs <> []) by (destruct hs; [simpl in Hlen; lia | discriminate]).
  specialize (Hlast Hne).
  assert (Hnth7 : nth 7 offs 0 = Z.of_nat (length all_idxs)).
  { assert (Hlo8 : length offs = 8%nat) by lia.
    destruct offs as [| o0 [| o1 [| o2 [| o3 [| o4 [| o5 [| o6 [| o7 [| ? ?]]]]]]]]];
      simpl in Hlo8; try lia.
    simpl in Hlast |- *. lia. }
  rewrite Hnth7.
  rewrite (proj2 (Z.leb_le 0 (Z.of_nat (length all_idxs))) ltac:(lia)),
          (proj2 (Z.leb_le (Z.of_nat (length all_idxs)) 75) ltac:(lia)).
  rewrite Nat2Z.id, skipn_app_exact_l by reflexivity.
  assert (Hpad0 : forallb (Z.eqb 0) (repeat 0 (75 - length all_idxs)) = true).
  { rewrite forallb_forall. intros x Hx. apply repeat_spec in Hx. subst; reflexivity. }
  rewrite Hpad0. simpl.
  pose proof (hint_unpack_polys_collect hs 0 [] (repeat 0 (75 - length all_idxs)) Hfa eq_refl ltac:(simpl; lia)) as Hu.
  rewrite E in Hu. simpl in Hu. exact Hu.
Qed.

Lemma hint_unpack_polys_props : forall body offs prev hs,
  length body = 75%nat ->
  0 <= prev <= 75 ->
  hint_unpack_polys body offs prev = Some hs ->
  length hs = length offs /\
  Forall valid_hint_poly hs /\
  hint_pack_collect hs prev =
    (firstn (Z.to_nat (last offs prev - prev)) (skipn (Z.to_nat prev) body), offs) /\
  prev <= last offs prev <= 75.
Proof.
  intros body offs.
  induction offs as [| off rest IH]; intros prev hs Hbl Hprev H.
  - simpl in H. apply Some_inj in H. subst hs. simpl.
    replace (Z.to_nat (prev - prev)) with 0%nat by lia.
    repeat split; try constructor; try reflexivity; lia.
  - simpl in H.
    destruct (Z.leb prev off && Z.leb off 75) eqn:Hord in H; [| discriminate].
    apply andb_prop in Hord. destruct Hord as [Hpo Ho75].
    rewrite Z.leb_le in Hpo, Ho75.
    set (seg := firstn (Z.to_nat (off - prev)) (skipn (Z.to_nat prev) body)) in *.
    destruct (strictly_increasing_indices seg) eqn:Hinc in H; [| discriminate].
    destruct (hint_unpack_polys body rest off) as [tl |] eqn:Hrec in H; [| discriminate].
    apply Some_inj in H. subst hs.
    destruct (IH off tl Hbl ltac:(lia) Hrec) as [Hltl [Hfatl [Hcol Hlast]]].
    assert (Hseg_len : length seg = Z.to_nat (off - prev)).
    { unfold seg. rewrite length_firstn, length_skipn. lia. }
    assert (Hpi : hint_poly_indices (poly_of_indices seg) = seg)
      by (apply hint_poly_indices_of_indices; exact Hinc).
    assert (Hvp : valid_hint_poly (poly_of_indices seg)).
    { split; [apply length_poly_of_indices | apply poly_of_indices_bits]. }
    repeat split.
    + simpl; lia.
    + constructor; assumption.
    + simpl. rewrite Hpi.
      replace (prev + Z.of_nat (length seg)) with off by lia.
      rewrite Hcol. f_equal.
      destruct rest as [| o2 rest'].
      * simpl. replace (Z.to_nat (off - off)) with 0%nat by lia.
        simpl firstn. rewrite app_nil_r. reflexivity.
      * rewrite (last_irrel _ (o2 :: rest') prev off) by discriminate.
        unfold seg.
        replace (Z.to_nat (last (o2 :: rest') off - prev))
          with (Z.to_nat (off - prev) + Z.to_nat (last (o2 :: rest') off - off))%nat by lia.
        assert (Hsplit : forall (A : Type) (n m : nat) (l : list A),
          firstn (n + m) l = firstn n l ++ firstn m (skipn n l)).
        { clear. induction n as [| n' IHn]; intros m l; simpl; [reflexivity |].
          destruct l; simpl; [rewrite firstn_nil; reflexivity | f_equal; apply IHn]. }
        rewrite Hsplit. f_equal.
        rewrite skipn_skipn.
        replace (Z.to_nat (off - prev) + Z.to_nat prev)%nat with (Z.to_nat off) by lia.
        reflexivity.
    + destruct rest as [| o2 rest']; [simpl; lia |].
      change (last (off :: o2 :: rest') prev) with (last (o2 :: rest') prev).
      rewrite (last_irrel _ (o2 :: rest') prev off) by discriminate. lia.
    + destruct rest as [| o2 rest']; [simpl; lia |].
      change (last (off :: o2 :: rest') prev) with (last (o2 :: rest') prev).
      rewrite (last_irrel _ (o2 :: rest') prev off) by discriminate. lia.
Qed.

Lemma forallb_zero_eq_repeat : forall xs,
  forallb (Z.eqb 0) xs = true -> xs = repeat 0 (length xs).
Proof.
  induction xs as [| x tl IH]; intros H; simpl in *; [reflexivity |].
  apply andb_prop in H. destruct H as [Hx Htl].
  destruct x; try discriminate. f_equal. apply IH; exact Htl.
Qed.

Theorem pack_unpack_hint_id : forall y hs,
  unpack_hint y = Some hs ->
  pack_hint hs = y.
Proof.
  intros y hs Hu.
  unfold unpack_hint in Hu. cbv zeta in Hu.
  destruct (Nat.eqb (length y) 83%nat) eqn:Hlen in Hu; [| discriminate].
  rewrite Nat.eqb_eq in Hlen.
  set (body := firstn 75 y) in *.
  set (offs := skipn 75 y) in *.
  set (last_off := nth 7 offs 0) in *.
  destruct (Z.leb 0 last_off && Z.leb last_off 75 &&
            forallb (Z.eqb 0) (skipn (Z.to_nat last_off) body)) eqn:Hchk in Hu; [| discriminate].
  apply andb_prop in Hchk. destruct Hchk as [Hlo Hpad].
  apply andb_prop in Hlo. destruct Hlo as [Hl0 Hl75].
  rewrite Z.leb_le in Hl0, Hl75.
  assert (Hbl : length body = 75%nat) by (unfold body; rewrite length_firstn; lia).
  assert (Hol : length offs = 8%nat) by (unfold offs; rewrite length_skipn; lia).
  destruct (hint_unpack_polys_props body offs 0 hs Hbl ltac:(lia) Hu)
    as [Hlhs [Hfa [Hcol Hlast]]].
  assert (Hlast_eq : last offs 0 = last_off).
  { unfold last_off.
    destruct offs as [| o0 [| o1 [| o2 [| o3 [| o4 [| o5 [| o6 [| o7 [| ? ?]]]]]]]]];
      simpl in Hol; try lia; reflexivity. }
  rewrite Hlast_eq in Hcol.
  unfold pack_hint. rewrite Hcol.
  replace (Z.to_nat (last_off - 0)) with (Z.to_nat last_off) by lia.
  simpl (Z.to_nat 0). simpl skipn.
  rewrite length_firstn, Hbl.
  replace (75 - Nat.min (Z.to_nat last_off) 75)%nat with (length (skipn (Z.to_nat last_off) body))
    by (rewrite length_skipn; lia).
  rewrite <- (forallb_zero_eq_repeat _ Hpad).
  rewrite app_assoc, firstn_skipn.
  unfold body, offs. apply firstn_skipn.
Qed.

Theorem unpack_hint_strict_valid : forall y hs,
  unpack_hint y = Some hs ->
  length y = 83%nat /\
  valid_hint_vec hs /\
  forallb (Z.eqb 0) (skipn (Z.to_nat (nth 82 y 0)) (firstn 75 y)) = true.
Proof.
  intros y hs Hu.
  unfold unpack_hint in Hu. cbv zeta in Hu.
  destruct (Nat.eqb (length y) 83%nat) eqn:Hlen in Hu; [| discriminate].
  rewrite Nat.eqb_eq in Hlen.
  set (body := firstn 75 y) in *.
  set (offs := skipn 75 y) in *.
  destruct (Z.leb 0 (nth 7 offs 0) && Z.leb (nth 7 offs 0) 75 &&
            forallb (Z.eqb 0) (skipn (Z.to_nat (nth 7 offs 0)) body)) eqn:Hchk in Hu; [| discriminate].
  apply andb_prop in Hchk. destruct Hchk as [Hlo Hpad].
  apply andb_prop in Hlo. destruct Hlo as [Hl0 Hl75].
  rewrite Z.leb_le in Hl0, Hl75.
  assert (Hbl : length body = 75%nat) by (unfold body; rewrite length_firstn; lia).
  assert (Hol : length offs = 8%nat) by (unfold offs; rewrite length_skipn; lia).
  destruct (hint_unpack_polys_props body offs 0 hs Hbl ltac:(lia) Hu)
    as [Hlhs [Hfa [Hcol Hlast]]].
  pose proof (hint_pack_collect_props hs 0) as Hcp.
  rewrite Hcol in Hcp. destruct Hcp as [_ [Hwt _]].
  assert (Hnth82 : nth 7 offs 0 = nth 82 y 0).
  { unfold offs. rewrite nth_skipn. reflexivity. }
  repeat split.
  - exact Hlen.
  - lia.
  - exact Hfa.
  - rewrite <- Hwt, length_firstn, length_skipn, Hbl. lia.
  - rewrite <- Hnth82. exact Hpad.
Qed.

Transparent hint_poly_indices poly_of_indices.

(* ========================================================================= *)
(* 4. FIPS 204 Samplers (Algorithms 29, 30, 31, 34)                          *)
(* ========================================================================= *)

(* 4.1 RejNTTPoly (Algorithm 30): block step & fail-closed option loop *)
Fixpoint rej_ntt_poly_step (bs : list Z) (need : nat) : list Z * nat :=
  match need with
  | O => ([], O)
  | S n' =>
    match bs with
    | b0 :: b1 :: b2 :: tl =>
      let u0 := b0 mod 256 in
      let u1 := b1 mod 256 in
      let u2 := (b2 mod 256) mod 128 in
      let val := u0 + 256 * u1 + 65536 * u2 in
      if Z.ltb val mldsa_q then
        let '(rest, rem) := rej_ntt_poly_step tl n' in
        (val :: rest, rem)
      else
        rej_ntt_poly_step tl (S n')
    | _ => ([], S n')
    end
  end.

Definition rej_ntt_poly_loop (bs : list Z) (need : nat) : option (list Z) :=
  let '(p, rem) := rej_ntt_poly_step bs need in
  if Nat.eqb rem 0%nat then Some p else None.

Lemma rej_ntt_poly_step_aux : forall m bs need,
  (length bs <= m)%nat ->
  let '(p, rem) := rej_ntt_poly_step bs need in
  Forall (fun c => 0 <= c < mldsa_q) p /\
  (length p + rem = need)%nat.
Proof.
  induction m as [| m' IH]; intros bs need Hlen.
  - destruct bs; simpl in *; try lia.
    destruct need; simpl; split; try constructor; lia.
  - destruct bs as [| b0 [| b1 [| b2 tl]]].
    + destruct need; cbn [rej_ntt_poly_step length]; split; [constructor | lia | constructor | lia].
    + destruct need; cbn [rej_ntt_poly_step length]; split; [constructor | lia | constructor | lia].
    + destruct need; cbn [rej_ntt_poly_step length]; split; [constructor | lia | constructor | lia].
    + destruct need as [| n']; [cbn [rej_ntt_poly_step length]; split; [constructor | lia] |].
      cbn [rej_ntt_poly_step].
    pose proof (Z.mod_pos_bound b0 256 ltac:(lia)) as Hu0.
    pose proof (Z.mod_pos_bound b1 256 ltac:(lia)) as Hu1.
    pose proof (Z.mod_pos_bound (b2 mod 256) 128 ltac:(lia)) as Hu2.
    set (val := b0 mod 256 + 256 * (b1 mod 256) + 65536 * ((b2 mod 256) mod 128)).
    assert (Htl : (length tl <= m')%nat) by (simpl in Hlen; lia).
      destruct (Z.ltb val mldsa_q) eqn:Hlt.
      * apply Z.ltb_lt in Hlt.
        pose proof (IH tl n' Htl) as IH'.
        destruct (rej_ntt_poly_step tl n') as [rest rem].
        destruct IH' as [IHfa IHlen].
        simpl; split; [constructor; [lia | exact IHfa] | lia].
      * apply (IH tl (S n') Htl).
Qed.

Lemma rej_ntt_poly_step_props : forall bs need,
  let '(p, rem) := rej_ntt_poly_step bs need in
  Forall (fun c => 0 <= c < mldsa_q) p /\
  (length p + rem = need)%nat.
Proof.
  intros bs need. apply (rej_ntt_poly_step_aux (length bs) bs need ltac:(lia)).
Qed.

Theorem rej_ntt_poly_bound : forall bs need p,
  rej_ntt_poly_loop bs need = Some p ->
  Forall (fun c => 0 <= c < mldsa_q) p /\
  length p = need.
Proof.
  intros bs need p H.
  unfold rej_ntt_poly_loop in H.
  pose proof (rej_ntt_poly_step_props bs need) as Hp.
  destruct (rej_ntt_poly_step bs need) as [q rem].
  destruct (Nat.eqb rem 0%nat) eqn:E in H; [| discriminate].
  apply Nat.eqb_eq in E. apply Some_inj in H. subst q rem.
  destruct Hp as [Hfa Hlen]. split; [exact Hfa | lia].
Qed.

(* 4.2 RejBoundedPoly for eta = 2 (Algorithm 31): block step & fail-closed option loop *)
Fixpoint rej_bounded_poly_step (bs : list Z) (need : nat) : list Z * nat :=
  match need with
  | O => ([], O)
  | S n1 =>
    match bs with
    | [] => ([], S n1)
    | b :: tl =>
      let u := b mod 256 in
      let z0 := u mod 16 in
      let z1 := u / 16 in
      if Z.ltb z0 15 then
        let c0 := mldsa_eta - (z0 mod 5) in
        match n1 with
        | O => ([c0], O)
        | S n2 =>
          if Z.ltb z1 15 then
            let '(rest, rem) := rej_bounded_poly_step tl n2 in
            (c0 :: (mldsa_eta - (z1 mod 5)) :: rest, rem)
          else
            let '(rest, rem) := rej_bounded_poly_step tl (S n2) in
            (c0 :: rest, rem)
        end
      else
        if Z.ltb z1 15 then
          let '(rest, rem) := rej_bounded_poly_step tl n1 in
          ((mldsa_eta - (z1 mod 5)) :: rest, rem)
        else
          rej_bounded_poly_step tl (S n1)
    end
  end.

Definition rej_bounded_poly_loop (bs : list Z) (need : nat) : option (list Z) :=
  let '(p, rem) := rej_bounded_poly_step bs need in
  if Nat.eqb rem 0%nat then Some p else None.

Lemma rej_bounded_poly_step_aux : forall m bs need,
  (length bs <= m)%nat ->
  let '(p, rem) := rej_bounded_poly_step bs need in
  Forall (fun c => -mldsa_eta <= c <= mldsa_eta) p /\
  (length p + rem = need)%nat.
Proof.
  induction m as [| m' IH]; intros bs need Hlen.
  - destruct bs; simpl in *; try lia.
    destruct need; simpl; split; try constructor; lia.
  - destruct bs as [| b tl].
    + destruct need; cbn [rej_bounded_poly_step length]; split; [constructor | lia | constructor | lia].
    + destruct need as [| n1]; [cbn [rej_bounded_poly_step length]; split; [constructor | lia] |].
      cbn [rej_bounded_poly_step]. cbv zeta.
    set (u := b mod 256). fold u.
    pose proof (Z.mod_pos_bound (u mod 16) 5 ltac:(lia)) as Hm0.
    pose proof (Z.mod_pos_bound (u / 16) 5 ltac:(lia)) as Hm1.
    assert (Htl : (length tl <= m')%nat) by (simpl in Hlen; lia).
    unfold mldsa_eta in *.
      destruct (Z.ltb (u mod 16) 15).
      * destruct n1 as [| n2].
        -- split; [constructor; [lia | constructor] | cbn [length]; lia].
        -- destruct (Z.ltb (u / 16) 15).
           ++ pose proof (IH tl n2 Htl) as IH'.
              destruct (rej_bounded_poly_step tl n2) as [rest rem].
              destruct IH' as [IHfa IHlen].
              split; [constructor; [lia | constructor; [lia | exact IHfa]] | cbn [length]; lia].
           ++ pose proof (IH tl (S n2) Htl) as IH'.
              destruct (rej_bounded_poly_step tl (S n2)) as [rest rem].
              destruct IH' as [IHfa IHlen].
              split; [constructor; [lia | exact IHfa] | cbn [length]; lia].
      * destruct (Z.ltb (u / 16) 15).
        -- pose proof (IH tl n1 Htl) as IH'.
           destruct (rej_bounded_poly_step tl n1) as [rest rem].
           destruct IH' as [IHfa IHlen].
           split; [constructor; [lia | exact IHfa] | cbn [length]; lia].
        -- apply (IH tl (S n1) Htl).
Qed.

Lemma rej_bounded_poly_step_props : forall bs need,
  let '(p, rem) := rej_bounded_poly_step bs need in
  Forall (fun c => -mldsa_eta <= c <= mldsa_eta) p /\
  (length p + rem = need)%nat.
Proof.
  intros bs need. apply (rej_bounded_poly_step_aux (length bs) bs need ltac:(lia)).
Qed.

Theorem rej_bounded_poly_bound : forall bs need p,
  rej_bounded_poly_loop bs need = Some p ->
  Forall (fun c => -mldsa_eta <= c <= mldsa_eta) p /\
  length p = need.
Proof.
  intros bs need p H.
  unfold rej_bounded_poly_loop in H.
  pose proof (rej_bounded_poly_step_props bs need) as Hp.
  destruct (rej_bounded_poly_step bs need) as [q rem].
  destruct (Nat.eqb rem 0%nat) eqn:E in H; [| discriminate].
  apply Nat.eqb_eq in E. apply Some_inj in H. subst q rem.
  destruct Hp as [Hfa Hlen]. split; [exact Hfa | lia].
Qed.

(* 4.3 ExpandMask polynomial unpacking (Algorithm 34) *)
Definition expand_mask_poly (bs : list Z) : list Z :=
  unpack_z20 bs.

Theorem expand_mask_poly_bound : forall bs,
  length bs = 640%nat ->
  length (expand_mask_poly bs) = mldsa_n /\
  Forall (fun c => -(mldsa_gamma1 - 1) <= c <= mldsa_gamma1) (expand_mask_poly bs).
Proof.
  intros bs Hlen. unfold expand_mask_poly, unpack_z20, mldsa_n, mldsa_gamma1.
  split.
  - rewrite length_map, length_blocks_decode. reflexivity.
  - rewrite Forall_map.
    pose proof (blocks_decode_coeffs_bound 2%nat 5%nat 1048576 128%nat bs ltac:(lia)) as Hraw.
    eapply Forall_impl; [| exact Hraw]. intros u Hu; cbv beta in *; lia.
Qed.

(* 4.4 SampleInBall (Algorithm 29): fail-closed option semantics *)
Fixpoint list_set (xs : list Z) (idx : nat) (v : Z) : list Z :=
  match xs, idx with
  | [], _ => []
  | _ :: tl, O => v :: tl
  | x :: tl, S i' => x :: list_set tl i' v
  end.

Lemma length_list_set : forall xs idx v,
  length (list_set xs idx v) = length xs.
Proof.
  induction xs as [| x tl IH]; intros [| i'] v; simpl; [reflexivity | reflexivity | reflexivity | f_equal; apply IH].
Qed.

Lemma nth_list_set_eq : forall xs idx v,
  (idx < length xs)%nat ->
  nth idx (list_set xs idx v) 0 = v.
Proof.
  induction xs as [| x tl IH]; intros [| i'] v H; simpl in *; try lia; try reflexivity.
  apply IH; lia.
Qed.

Lemma nth_list_set_ne : forall xs idx k v,
  idx <> k ->
  nth k (list_set xs idx v) 0 = nth k xs 0.
Proof.
  induction xs as [| x tl IH]; intros [| i'] [| k'] v Hne; simpl in *; try reflexivity; try lia.
  apply IH; lia.
Qed.

Lemma Forall_list_set : forall (P : Z -> Prop) xs idx v,
  Forall P xs -> P v -> Forall P (list_set xs idx v).
Proof.
  intros P xs. induction xs as [| x tl IH]; intros [| i'] v Hfa Hv; simpl;
    try constructor; inversion Hfa; subst; try assumption.
  apply IH; assumption.
Qed.

Lemma poly_weight_list_set : forall xs idx v,
  (idx < length xs)%nat ->
  poly_weight (list_set xs idx v) =
    match Z.eqb (nth idx xs 0) 0, Z.eqb v 0 with
    | true, false => S (poly_weight xs)
    | false, true => pred (poly_weight xs)
    | _, _ => poly_weight xs
    end.
Proof.
  unfold poly_weight.
  induction xs as [| x tl IH]; intros [| i'] v H; simpl in *; try lia.
  - destruct (Z.eqb x 0), (Z.eqb v 0); simpl; reflexivity.
  - specialize (IH i' v ltac:(lia)).
    destruct (Z.eqb x 0) eqn:Hx; simpl.
    + exact IH.
    + destruct (Z.eqb (nth i' tl 0) 0) eqn:E, (Z.eqb v 0); simpl; try lia.
      assert (Hpos : (1 <= length (filter (fun y => negb (Z.eqb y 0)) tl))%nat).
      { assert (Hin : In (nth i' tl 0) (filter (fun y => negb (Z.eqb y 0)) tl)).
        { apply filter_In; split; [apply nth_In; lia |].
          rewrite E; reflexivity. }
        destruct (filter (fun y => negb (Z.eqb y 0)) tl); simpl in *; [contradiction | lia]. }
      lia.
Qed.

Fixpoint find_le_byte_opt (bound : nat) (bs : list Z) : option (nat * list Z) :=
  match bs with
  | [] => None
  | b :: tl =>
    let u := Z.to_nat (b mod 256) in
    if Nat.leb u bound then Some (u, tl) else find_le_byte_opt bound tl
  end.

Lemma find_le_byte_opt_le : forall bound bs j rem',
  find_le_byte_opt bound bs = Some (j, rem') ->
  (j <= bound)%nat.
Proof.
  intros bound bs. induction bs as [| b tl IH]; intros j rem' H; simpl in *; [discriminate |].
  destruct (Nat.leb (Z.to_nat (b mod 256)) bound) eqn:Hle.
  - apply Nat.leb_le in Hle. inversion H; subst; exact Hle.
  - apply (IH j rem' H).
Qed.

Definition byte_bit (bs : list Z) (bit_idx : nat) : Z :=
  let byte := nth (Nat.div bit_idx 8) bs 0 mod 256 in
  let sh := Z.of_nat (Nat.modulo bit_idx 8) in
  (Z.shiftr byte sh) mod 2.

Definition sample_in_ball_step (sign_bytes : list Z) (i j : nat) (c : list Z) : list Z :=
  let old_j := nth j c 0 in
  let sign_bit := byte_bit sign_bytes (i - (mldsa_n - mldsa_tau))%nat in
  let sgn := if Z.eqb sign_bit 0 then 1 else -1 in
  list_set (list_set c i old_j) j sgn.

Lemma sample_in_ball_step_inv : forall sign_bytes i j c,
  (196 <= i < 256)%nat ->
  (j <= i)%nat ->
  length c = 256%nat ->
  Forall (fun x => x = -1 \/ x = 0 \/ x = 1) c ->
  (forall k, (i <= k < 256)%nat -> nth k c 0 = 0) ->
  poly_weight c = (i - 196)%nat ->
  let c2 := sample_in_ball_step sign_bytes i j c in
  length c2 = 256%nat /\
  Forall (fun x => x = -1 \/ x = 0 \/ x = 1) c2 /\
  (forall k, (S i <= k < 256)%nat -> nth k c2 0 = 0) /\
  poly_weight c2 = (S i - 196)%nat.
Proof.
  intros sign_bytes i j c Hi Hjle Hlen Hfa Hzero Hwt c2.
  unfold c2, sample_in_ball_step, mldsa_n, mldsa_tau.
  change (256 - 60)%nat with 196%nat.
  set (old_j := nth j c 0).
  set (sgn := if Z.eqb (byte_bit sign_bytes (i - 196)) 0 then 1 else -1).
  assert (Hsgn_val : sgn = -1 \/ sgn = 1).
  { unfold sgn; destruct (Z.eqb (byte_bit sign_bytes (i - 196)) 0); [right | left]; reflexivity. }
  assert (Hold_val : old_j = -1 \/ old_j = 0 \/ old_j = 1).
  { unfold old_j. rewrite Forall_forall in Hfa. apply Hfa, nth_In; lia. }
  set (c1 := list_set c i old_j).
  assert (Hc1_len : length c1 = 256%nat) by (unfold c1; rewrite length_list_set; exact Hlen).
  assert (Hc1_fa : Forall (fun x => x = -1 \/ x = 0 \/ x = 1) c1)
    by (apply Forall_list_set; assumption).
  repeat split.
  - rewrite length_list_set; exact Hc1_len.
  - apply Forall_list_set; [exact Hc1_fa | destruct Hsgn_val; auto].
  - intros k Hk. unfold c1.
    rewrite nth_list_set_ne by lia.
    rewrite nth_list_set_ne by lia.
    apply Hzero; lia.
  - assert (Hci0 : nth i c 0 = 0) by (apply Hzero; lia).
    assert (Hsgn_nz : Z.eqb sgn 0 = false) by (destruct Hsgn_val as [-> | ->]; reflexivity).
    destruct (Nat.eq_dec j i) as [-> | Hne].
    + assert (Hold0 : old_j = 0) by (unfold old_j; exact Hci0).
      unfold c1.
      rewrite poly_weight_list_set by (rewrite length_list_set; lia).
      rewrite nth_list_set_eq by lia.
      rewrite Hold0, Hsgn_nz.
      rewrite poly_weight_list_set by lia.
      rewrite Hci0. simpl. lia.
    + unfold c1.
      rewrite poly_weight_list_set by (rewrite length_list_set; lia).
      rewrite nth_list_set_ne by lia.
      fold old_j.
      rewrite Hsgn_nz.
      rewrite poly_weight_list_set by lia.
      rewrite Hci0.
      destruct (Z.eqb old_j 0); simpl; lia.
Qed.

Fixpoint sample_in_ball_loop (sign_bytes : list Z) (i : nat) (steps : nat) (c : list Z) (rem : list Z) : option (list Z) :=
  match steps with
  | O => Some c
  | S s' =>
    match find_le_byte_opt i rem with
    | None => None
    | Some (j, rem') =>
      sample_in_ball_loop sign_bytes (S i) s' (sample_in_ball_step sign_bytes i j c) rem'
    end
  end.

Definition sample_in_ball_signed (stream : list Z) : option (list Z) :=
  if Nat.leb 8%nat (length stream) then
    sample_in_ball_loop (firstn 8 stream) (mldsa_n - mldsa_tau)%nat mldsa_tau (repeat 0 mldsa_n) (skipn 8 stream)
  else None.

Lemma sample_in_ball_loop_inv : forall sign_bytes steps i c rem out,
  (196 <= i)%nat ->
  (i + steps = 256)%nat ->
  length c = 256%nat ->
  Forall (fun x => x = -1 \/ x = 0 \/ x = 1) c ->
  (forall k, (i <= k < 256)%nat -> nth k c 0 = 0) ->
  poly_weight c = (i - 196)%nat ->
  sample_in_ball_loop sign_bytes i steps c rem = Some out ->
  length out = 256%nat /\
  Forall (fun x => x = -1 \/ x = 0 \/ x = 1) out /\
  poly_weight out = 60%nat.
Proof.
  intros sign_bytes steps.
  induction steps as [| s' IH]; intros i c rem out Hi Hsum Hlen Hfa Hzero Hwt Hres.
  - simpl in Hres. apply Some_inj in Hres. subst out. repeat split; [exact Hlen | exact Hfa | lia].
  - simpl in Hres.
    destruct (find_le_byte_opt i rem) as [[j rem'] |] eqn:Hfind; [| discriminate].
    pose proof (find_le_byte_opt_le i rem j rem' Hfind) as Hjle.
    destruct (sample_in_ball_step_inv sign_bytes i j c ltac:(lia) Hjle Hlen Hfa Hzero Hwt)
      as [Hl2 [Hfa2 [Hz2 Hwt2]]].
    apply (IH (S i) (sample_in_ball_step sign_bytes i j c) rem' out); try lia; assumption.
Qed.

Theorem sample_in_ball_weight_tau : forall (stream : list Z) (c : list Z),
  sample_in_ball_signed stream = Some c ->
  length c = mldsa_n /\
  Forall (fun x => x = -1 \/ x = 0 \/ x = 1) c /\
  poly_weight c = mldsa_tau.
Proof.
  intros stream c H.
  unfold sample_in_ball_signed, mldsa_n, mldsa_tau in *.
  destruct (Nat.leb 8 (length stream)) in H; [| discriminate].
  apply (sample_in_ball_loop_inv (firstn 8 stream) 60%nat 196%nat (repeat 0 256%nat) (skipn 8 stream) c); try lia; try exact H.
  - apply repeat_length.
  - rewrite Forall_forall. intros x Hx. apply repeat_spec in Hx. subst; right; left; reflexivity.
  - intros k Hk. apply nth_repeat.
  - vm_compute; reflexivity.
Qed.
