(** * FIPS 180-4 SHA-384 Formal Specification and Proofs
 *
 * Track B: Rocq 9.2 (Stdlib + compcert.lib.Integers).
 * Zero admitted proofs, zero custom axioms, closed under the global context.
 *
 * Proves:
 *   1. Exact FIPS 180-4 SHA-384 padding length divisibility by 128 bytes
 *      (sha384_pad_length_multiple_128).
 *   2. Unconditional injectivity of FIPS 180-4 SHA-384 padding
 *      (sha384_pad_injective).
 *   3. Exact 48-byte digest length invariant (sha384_output_len_48) and
 *      functional determinism (sha384_deterministic).
 *   4. Concrete NIST FIPS 180-4 KAT theorems (empty, "abc", 896-bit 2-block)
 *      proved via vm_compute; reflexivity.
 *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From compcert.lib Require Import Integers.
Import ListNotations.

Open Scope Z_scope.

(* ========================================================================= *)
(* 1. FIPS 180-4 SHA-384 Constants                                           *)
(* ========================================================================= *)

(** Initial hash value H^(0) for SHA-384 (FIPS 180-4 Section 5.3.4). *)
Definition sha384_h0 : list Int64.int :=
  [ Int64.repr 0xcbbb9d5dc1059ed8;
    Int64.repr 0x629a292a367cd507;
    Int64.repr 0x9159015a3070dd17;
    Int64.repr 0x152fecd8f70e5939;
    Int64.repr 0x67332667ffc00b31;
    Int64.repr 0x8eb44a8768581511;
    Int64.repr 0xdb0c2e0d64f98fa7;
    Int64.repr 0x47b5481dbefa4fa4 ].

(** 80 round constants K_0..K_79 for SHA-384/SHA-512 (FIPS 180-4 Section 4.2.3). *)
Definition sha384_k : list Int64.int :=
  [ Int64.repr 0x428a2f98d728ae22; Int64.repr 0x7137449123ef65cd;
    Int64.repr 0xb5c0fbcfec4d3b2f; Int64.repr 0xe9b5dba58189dbbc;
    Int64.repr 0x3956c25bf348b538; Int64.repr 0x59f111f1b605d019;
    Int64.repr 0x923f82a4af194f9b; Int64.repr 0xab1c5ed5da6d8118;
    Int64.repr 0xd807aa98a3030242; Int64.repr 0x12835b0145706fbe;
    Int64.repr 0x243185be4ee4b28c; Int64.repr 0x550c7dc3d5ffb4e2;
    Int64.repr 0x72be5d74f27b896f; Int64.repr 0x80deb1fe3b1696b1;
    Int64.repr 0x9bdc06a725c71235; Int64.repr 0xc19bf174cf692694;
    Int64.repr 0xe49b69c19ef14ad2; Int64.repr 0xefbe4786384f25e3;
    Int64.repr 0x0fc19dc68b8cd5b5; Int64.repr 0x240ca1cc77ac9c65;
    Int64.repr 0x2de92c6f592b0275; Int64.repr 0x4a7484aa6ea6e483;
    Int64.repr 0x5cb0a9dcbd41fbd4; Int64.repr 0x76f988da831153b5;
    Int64.repr 0x983e5152ee66dfab; Int64.repr 0xa831c66d2db43210;
    Int64.repr 0xb00327c898fb213f; Int64.repr 0xbf597fc7beef0ee4;
    Int64.repr 0xc6e00bf33da88fc2; Int64.repr 0xd5a79147930aa725;
    Int64.repr 0x06ca6351e003826f; Int64.repr 0x142929670a0e6e70;
    Int64.repr 0x27b70a8546d22ffc; Int64.repr 0x2e1b21385c26c926;
    Int64.repr 0x4d2c6dfc5ac42aed; Int64.repr 0x53380d139d95b3df;
    Int64.repr 0x650a73548baf63de; Int64.repr 0x766a0abb3c77b2a8;
    Int64.repr 0x81c2c92e47edaee6; Int64.repr 0x92722c851482353b;
    Int64.repr 0xa2bfe8a14cf10364; Int64.repr 0xa81a664bbc423001;
    Int64.repr 0xc24b8b70d0f89791; Int64.repr 0xc76c51a30654be30;
    Int64.repr 0xd192e819d6ef5218; Int64.repr 0xd69906245565a910;
    Int64.repr 0xf40e35855771202a; Int64.repr 0x106aa07032bbd1b8;
    Int64.repr 0x19a4c116b8d2d0c8; Int64.repr 0x1e376c085141ab53;
    Int64.repr 0x2748774cdf8eeb99; Int64.repr 0x34b0bcb5e19b48a8;
    Int64.repr 0x391c0cb3c5c95a63; Int64.repr 0x4ed8aa4ae3418acb;
    Int64.repr 0x5b9cca4f7763e373; Int64.repr 0x682e6ff3d6b2b8a3;
    Int64.repr 0x748f82ee5defb2fc; Int64.repr 0x78a5636f43172f60;
    Int64.repr 0x84c87814a1f0ab72; Int64.repr 0x8cc702081a6439ec;
    Int64.repr 0x90befffa23631e28; Int64.repr 0xa4506cebde82bde9;
    Int64.repr 0xbef9a3f7b2c67915; Int64.repr 0xc67178f2e372532b;
    Int64.repr 0xca273eceea26619c; Int64.repr 0xd186b8c721c0c207;
    Int64.repr 0xeada7dd6cde0eb1e; Int64.repr 0xf57d4f7fee6ed178;
    Int64.repr 0x06f067aa72176fba; Int64.repr 0x0a637dc5a2c898a6;
    Int64.repr 0x113f9804bef90dae; Int64.repr 0x1b710b35131c471b;
    Int64.repr 0x28db77f523047d84; Int64.repr 0x32caab7b40c72493;
    Int64.repr 0x3c9ebe0a15c9bebc; Int64.repr 0x431d67c49c100d4c;
    Int64.repr 0x4cc5d4becb3e42b6; Int64.repr 0x597f299cfc657e2a;
    Int64.repr 0x5fcb6fab3ad6faec; Int64.repr 0x6c44198c4a475817 ].

(* ========================================================================= *)
(* 2. Big-Endian Serialization and FIPS 180-4 Section 5.1.2 Padding          *)
(* ========================================================================= *)

Definition encode_be64 (w : Int64.int) : list Z :=
  let u := Int64.unsigned w in
  [ Z.land (Z.shiftr u 56) 0xFF;
    Z.land (Z.shiftr u 48) 0xFF;
    Z.land (Z.shiftr u 40) 0xFF;
    Z.land (Z.shiftr u 32) 0xFF;
    Z.land (Z.shiftr u 24) 0xFF;
    Z.land (Z.shiftr u 16) 0xFF;
    Z.land (Z.shiftr u 8)  0xFF;
    Z.land u 0xFF ].

Definition encode_be128 (v : Z) : list Z :=
  [ Z.land (Z.shiftr v 120) 0xFF;
    Z.land (Z.shiftr v 112) 0xFF;
    Z.land (Z.shiftr v 104) 0xFF;
    Z.land (Z.shiftr v 96)  0xFF;
    Z.land (Z.shiftr v 88)  0xFF;
    Z.land (Z.shiftr v 80)  0xFF;
    Z.land (Z.shiftr v 72)  0xFF;
    Z.land (Z.shiftr v 64)  0xFF;
    Z.land (Z.shiftr v 56)  0xFF;
    Z.land (Z.shiftr v 48)  0xFF;
    Z.land (Z.shiftr v 40)  0xFF;
    Z.land (Z.shiftr v 32)  0xFF;
    Z.land (Z.shiftr v 24)  0xFF;
    Z.land (Z.shiftr v 16)  0xFF;
    Z.land (Z.shiftr v 8)   0xFF;
    Z.land v 0xFF ].

Definition sha384_zero_pad_len (n : nat) : nat :=
  (239 - (n mod 128)) mod 128.

Definition sha384_pad (msg : list Z) : list Z :=
  let bit_len : Z := 8 * Z.of_nat (length msg) in
  msg ++ [0x80] ++ repeat 0 (sha384_zero_pad_len (length msg)) ++ encode_be128 bit_len.

Theorem sha384_pad_length_multiple_128 : forall msg : list Z,
  (length (sha384_pad msg) mod 128 = 0)%nat.
Proof.
  intros msg.
  unfold sha384_pad, sha384_zero_pad_len.
  rewrite !length_app, repeat_length.
  change (length [0x80]) with 1%nat.
  change (length (encode_be128 (8 * Z.of_nat (length msg)))) with 16%nat.
  set (n := length msg).
  pose proof (Nat.div_mod n 128 ltac:(lia)) as Hdm.
  assert (Hr : (n mod 128 < 128)%nat) by (apply Nat.mod_upper_bound; lia).
  destruct (le_lt_dec (n mod 128) 111%nat) as [Hle | Hgt].
  - assert (Hz : ((239 - n mod 128) mod 128 = 111 - n mod 128)%nat).
    {
      replace (239 - n mod 128)%nat with ((111 - n mod 128) + 1 * 128)%nat by lia.
      rewrite Nat.Div0.mod_add. apply Nat.mod_small; lia.
    }
    rewrite Hz.
    replace (n + (1 + (111 - n mod 128 + 16)))%nat with ((n / 128 + 1) * 128)%nat by lia.
    apply Nat.Div0.mod_mul.
  - assert (Hz : ((239 - n mod 128) mod 128 = 239 - n mod 128)%nat).
    { apply Nat.mod_small; lia. }
    rewrite Hz.
    replace (n + (1 + (239 - n mod 128 + 16)))%nat with ((n / 128 + 2) * 128)%nat by lia.
    apply Nat.Div0.mod_mul.
Qed.

Lemma app_eq_split_r : forall {A : Type} (a b c d : list A),
  a ++ b = c ++ d ->
  length b = length d ->
  a = c /\ b = d.
Proof.
  induction a as [| x a' IH]; intros b c d Heq Hlen.
  - destruct c as [| y c'].
    + split; [reflexivity | exact Heq].
    + exfalso.
      assert (Hl : length ([] ++ b) = length ((y :: c') ++ d)) by (f_equal; exact Heq).
      rewrite !length_app in Hl; simpl in Hl; lia.
  - destruct c as [| y c'].
    + exfalso.
      assert (Hl : length ((x :: a') ++ b) = length ([] ++ d)) by (f_equal; exact Heq).
      rewrite !length_app in Hl; simpl in Hl; lia.
    + simpl in Heq. inversion Heq as [[Hxy Hrest]].
      destruct (IH b c' d Hrest Hlen) as [Ha Hb].
      subst; split; reflexivity.
Qed.

Lemma sha384_app_eq_last : forall {A : Type} (l1 l2 : list A) (x1 x2 : A),
  l1 ++ [x1] = l2 ++ [x2] -> l1 = l2 /\ x1 = x2.
Proof.
  intros A l1 l2 x1 x2 H.
  destruct (app_eq_split_r l1 [x1] l2 [x2] H ltac:(reflexivity)) as [Hl Hx].
  inversion Hx. split; [exact Hl | reflexivity].
Qed.

Lemma sha384_repeat_cons_app : forall {A : Type} (x : A) (n : nat),
  repeat x n ++ [x] = x :: repeat x n.
Proof.
  intros A x n. induction n as [| n' IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma sha384_strip_repeat_zero : forall (k1 k2 : nat) (m1 m2 : list Z),
  m1 ++ [0x80] ++ repeat 0 k1 = m2 ++ [0x80] ++ repeat 0 k2 ->
  m1 = m2 /\ k1 = k2.
Proof.
  induction k1 as [| k1' IH]; intros k2 m1 m2 H.
  - destruct k2 as [| k2'].
    + simpl in H.
      destruct (sha384_app_eq_last m1 m2 0x80 0x80 H) as [Hm _].
      split; [exact Hm | reflexivity].
    + simpl in H.
      replace (m2 ++ 0x80 :: 0 :: repeat 0 k2')
        with ((m2 ++ [0x80] ++ repeat 0 k2') ++ [0]) in H.
      * destruct (sha384_app_eq_last _ _ 0x80 0 H) as [_ Hc]. discriminate.
      * rewrite <- !app_assoc. f_equal. simpl. f_equal. apply sha384_repeat_cons_app.
  - destruct k2 as [| k2'].
    + simpl in H.
      replace (m1 ++ 0x80 :: 0 :: repeat 0 k1')
        with ((m1 ++ [0x80] ++ repeat 0 k1') ++ [0]) in H.
      * destruct (sha384_app_eq_last _ _ 0 0x80 H) as [_ Hc]. discriminate.
      * rewrite <- !app_assoc. f_equal. simpl. f_equal. apply sha384_repeat_cons_app.
    + simpl in H.
      replace (m1 ++ 0x80 :: 0 :: repeat 0 k1')
        with ((m1 ++ [0x80] ++ repeat 0 k1') ++ [0]) in H.
      2:{ rewrite <- !app_assoc. f_equal. simpl. f_equal. apply sha384_repeat_cons_app. }
      replace (m2 ++ 0x80 :: 0 :: repeat 0 k2')
        with ((m2 ++ [0x80] ++ repeat 0 k2') ++ [0]) in H.
      2:{ rewrite <- !app_assoc. f_equal. simpl. f_equal. apply sha384_repeat_cons_app. }
      destruct (sha384_app_eq_last _ _ 0 0 H) as [Hpre _].
      destruct (IH k2' m1 m2 Hpre) as [Hm Hk].
      subst. split; reflexivity.
Qed.

Theorem sha384_pad_injective : forall m1 m2 : list Z,
  sha384_pad m1 = sha384_pad m2 -> m1 = m2.
Proof.
  intros m1 m2 Heq.
  unfold sha384_pad in Heq.
  rewrite !app_assoc in Heq.
  destruct (app_eq_split_r _ (encode_be128 _) _ (encode_be128 _) Heq ltac:(reflexivity))
    as [Hpre _].
  rewrite <- !app_assoc in Hpre.
  destruct (sha384_strip_repeat_zero _ _ m1 m2 Hpre) as [Hm _].
  exact Hm.
Qed.

(* ========================================================================= *)
(* 3. SHA-384 Compression Function and Hash (FIPS 180-4 Sections 4.1.3, 6.5) *)
(* ========================================================================= *)

Definition sha384_rotr64 (x : Int64.int) (r : nat) : Int64.int :=
  Int64.ror x (Int64.repr (Z.of_nat r)).

Definition sha384_shr64 (x : Int64.int) (r : nat) : Int64.int :=
  Int64.shru x (Int64.repr (Z.of_nat r)).

Definition sha384_ch (x y z : Int64.int) : Int64.int :=
  Int64.xor (Int64.and x y) (Int64.and (Int64.not x) z).

Definition sha384_maj (x y z : Int64.int) : Int64.int :=
  Int64.xor (Int64.and x y) (Int64.xor (Int64.and x z) (Int64.and y z)).

Definition sha384_Sigma0 (x : Int64.int) : Int64.int :=
  Int64.xor (sha384_rotr64 x 28)
    (Int64.xor (sha384_rotr64 x 34) (sha384_rotr64 x 39)).

Definition sha384_Sigma1 (x : Int64.int) : Int64.int :=
  Int64.xor (sha384_rotr64 x 14)
    (Int64.xor (sha384_rotr64 x 18) (sha384_rotr64 x 41)).

Definition sha384_sigma0 (x : Int64.int) : Int64.int :=
  Int64.xor (sha384_rotr64 x 1)
    (Int64.xor (sha384_rotr64 x 8) (sha384_shr64 x 7)).

Definition sha384_sigma1 (x : Int64.int) : Int64.int :=
  Int64.xor (sha384_rotr64 x 19)
    (Int64.xor (sha384_rotr64 x 61) (sha384_shr64 x 6)).

Definition sha384_byte_at (bs : list Z) (idx : nat) : Z :=
  Z.land (nth idx bs 0) 0xFF.

Definition load_be64_at (bs : list Z) (base : nat) : Int64.int :=
  Int64.repr
    (Z.lor (Z.shiftl (sha384_byte_at bs base) 56)
      (Z.lor (Z.shiftl (sha384_byte_at bs (base + 1)) 48)
        (Z.lor (Z.shiftl (sha384_byte_at bs (base + 2)) 40)
          (Z.lor (Z.shiftl (sha384_byte_at bs (base + 3)) 32)
            (Z.lor (Z.shiftl (sha384_byte_at bs (base + 4)) 24)
              (Z.lor (Z.shiftl (sha384_byte_at bs (base + 5)) 16)
                (Z.lor (Z.shiftl (sha384_byte_at bs (base + 6)) 8)
                       (sha384_byte_at bs (base + 7))))))))).

Record sha384_regs : Type := mkSha384Regs {
  ra : Int64.int; rb : Int64.int; rc : Int64.int; rd : Int64.int;
  re : Int64.int; rf : Int64.int; rg : Int64.int; rh : Int64.int
}.

(** 16-word sliding message schedule window (W[t] .. W[t+15]) for O(1) rounds. *)
Record sha512_win16 : Type := mkWin16 {
  w0  : Int64.int; w1  : Int64.int; w2  : Int64.int; w3  : Int64.int;
  w4  : Int64.int; w5  : Int64.int; w6  : Int64.int; w7  : Int64.int;
  w8  : Int64.int; w9  : Int64.int; w10 : Int64.int; w11 : Int64.int;
  w12 : Int64.int; w13 : Int64.int; w14 : Int64.int; w15 : Int64.int
}.

Definition load_win16 (blk : list Z) : sha512_win16 :=
  mkWin16
    (load_be64_at blk 0)   (load_be64_at blk 8)
    (load_be64_at blk 16)  (load_be64_at blk 24)
    (load_be64_at blk 32)  (load_be64_at blk 40)
    (load_be64_at blk 48)  (load_be64_at blk 56)
    (load_be64_at blk 64)  (load_be64_at blk 72)
    (load_be64_at blk 80)  (load_be64_at blk 88)
    (load_be64_at blk 96)  (load_be64_at blk 104)
    (load_be64_at blk 112) (load_be64_at blk 120).

Definition shift_win16 (win : sha512_win16) : sha512_win16 :=
  let w_next :=
    Int64.add (Int64.add (sha384_sigma1 (w14 win)) (w9 win))
              (Int64.add (sha384_sigma0 (w1 win)) (w0 win)) in
  mkWin16
    (w1 win)  (w2 win)  (w3 win)  (w4 win)
    (w5 win)  (w6 win)  (w7 win)  (w8 win)
    (w9 win)  (w10 win) (w11 win) (w12 win)
    (w13 win) (w14 win) (w15 win) w_next.

Definition sha384_round_step (st : sha384_regs * sha512_win16) (kt : Int64.int)
  : sha384_regs * sha512_win16 :=
  let '(r, win) := st in
  let wt := w0 win in
  let t1 := Int64.add (Int64.add (Int64.add (rh r) (sha384_Sigma1 (re r)))
                                 (sha384_ch (re r) (rf r) (rg r)))
                      (Int64.add kt wt) in
  let t2 := Int64.add (sha384_Sigma0 (ra r)) (sha384_maj (ra r) (rb r) (rc r)) in
  let r' := mkSha384Regs
              (Int64.add t1 t2) (ra r) (rb r) (rc r)
              (Int64.add (rd r) t1) (re r) (rf r) (rg r) in
  (r', shift_win16 win).

Definition regs_of_list (h : list Int64.int) : sha384_regs :=
  mkSha384Regs
    (nth 0 h Int64.zero) (nth 1 h Int64.zero)
    (nth 2 h Int64.zero) (nth 3 h Int64.zero)
    (nth 4 h Int64.zero) (nth 5 h Int64.zero)
    (nth 6 h Int64.zero) (nth 7 h Int64.zero).

Definition sha384_compress_block_with (k_tbl : list Int64.int)
  (h : list Int64.int) (blk : list Z) : list Int64.int :=
  let r0 := regs_of_list h in
  let win0 := load_win16 blk in
  let ks := map (fun i => nth i k_tbl Int64.zero) (seq 0 80) in
  let '(rf', _) := fold_left sha384_round_step ks (r0, win0) in
  [ Int64.add (ra r0) (ra rf');
    Int64.add (rb r0) (rb rf');
    Int64.add (rc r0) (rc rf');
    Int64.add (rd r0) (rd rf');
    Int64.add (re r0) (re rf');
    Int64.add (rf r0) (rf rf');
    Int64.add (rg r0) (rg rf');
    Int64.add (rh r0) (rh rf') ].

Definition sha384_compress_block (h : list Int64.int) (blk : list Z)
  : list Int64.int :=
  sha384_compress_block_with sha384_k h blk.

Fixpoint sha384_compress_blocks (fuel : nat) (k_tbl : list Int64.int)
  (h : list Int64.int) (rem : list Z) : list Int64.int :=
  match fuel with
  | O => h
  | S fuel' =>
    match rem with
    | [] => h
    | _ =>
      let blk := firstn 128 rem in
      let rest := skipn 128 rem in
      sha384_compress_blocks fuel' k_tbl (sha384_compress_block_with k_tbl h blk) rest
    end
  end.

Definition sha384_finalize_bytes (h : list Int64.int) : list Z :=
  encode_be64 (nth 0 h Int64.zero) ++
  encode_be64 (nth 1 h Int64.zero) ++
  encode_be64 (nth 2 h Int64.zero) ++
  encode_be64 (nth 3 h Int64.zero) ++
  encode_be64 (nth 4 h Int64.zero) ++
  encode_be64 (nth 5 h Int64.zero).

Definition sha384_hash_with (k_tbl : list Int64.int) (msg : list Z) : list Z :=
  let padded := sha384_pad msg in
  let h_final := sha384_compress_blocks (length padded) k_tbl sha384_h0 padded in
  sha384_finalize_bytes h_final.

Definition sha384_hash (msg : list Z) : list Z :=
  sha384_hash_with sha384_k msg.

(* ========================================================================= *)
(* 4. Structural Theorems                                                    *)
(* ========================================================================= *)

Theorem sha384_output_len_48 : forall msg : list Z,
  length (sha384_hash msg) = 48%nat.
Proof.
  intros msg.
  unfold sha384_hash, sha384_hash_with, sha384_finalize_bytes, encode_be64.
  simpl. reflexivity.
Qed.

Theorem sha384_deterministic : forall m1 m2 : list Z,
  m1 = m2 -> sha384_hash m1 = sha384_hash m2.
Proof.
  intros m1 m2 ->. reflexivity.
Qed.

(* ========================================================================= *)
(* 5. Concrete NIST FIPS 180-4 KAT Theorems (matching NIST_RFC_MANIFEST.json)*)
(* ========================================================================= *)

Theorem sha384_empty_kat :
  sha384_hash [] =
  [ 0x38; 0xb0; 0x60; 0xa7; 0x51; 0xac; 0x96; 0x38;
    0x4c; 0xd9; 0x32; 0x7e; 0xb1; 0xb1; 0xe3; 0x6a;
    0x21; 0xfd; 0xb7; 0x11; 0x14; 0xbe; 0x07; 0x43;
    0x4c; 0x0c; 0xc7; 0xbf; 0x63; 0xf6; 0xe1; 0xda;
    0x27; 0x4e; 0xde; 0xbf; 0xe7; 0x6f; 0x65; 0xfb;
    0xd5; 0x1a; 0xd2; 0xf1; 0x48; 0x98; 0xb9; 0x5b ].
Proof. vm_compute; reflexivity. Qed.

Theorem sha384_abc_kat :
  sha384_hash [0x61; 0x62; 0x63] =
  [ 0xcb; 0x00; 0x75; 0x3f; 0x45; 0xa3; 0x5e; 0x8b;
    0xb5; 0xa0; 0x3d; 0x69; 0x9a; 0xc6; 0x50; 0x07;
    0x27; 0x2c; 0x32; 0xab; 0x0e; 0xde; 0xd1; 0x63;
    0x1a; 0x8b; 0x60; 0x5a; 0x43; 0xff; 0x5b; 0xed;
    0x80; 0x86; 0x07; 0x2b; 0xa1; 0xe7; 0xcc; 0x23;
    0x58; 0xba; 0xec; 0xa1; 0x34; 0xc8; 0x25; 0xa7 ].
Proof. vm_compute; reflexivity. Qed.

Theorem sha384_multiblock_kat :
  sha384_hash
    [ 0x61; 0x62; 0x63; 0x64; 0x65; 0x66; 0x67; 0x68;
      0x62; 0x63; 0x64; 0x65; 0x66; 0x67; 0x68; 0x69;
      0x63; 0x64; 0x65; 0x66; 0x67; 0x68; 0x69; 0x6a;
      0x64; 0x65; 0x66; 0x67; 0x68; 0x69; 0x6a; 0x6b;
      0x65; 0x66; 0x67; 0x68; 0x69; 0x6a; 0x6b; 0x6c;
      0x66; 0x67; 0x68; 0x69; 0x6a; 0x6b; 0x6c; 0x6d;
      0x67; 0x68; 0x69; 0x6a; 0x6b; 0x6c; 0x6d; 0x6e;
      0x68; 0x69; 0x6a; 0x6b; 0x6c; 0x6d; 0x6e; 0x6f;
      0x69; 0x6a; 0x6b; 0x6c; 0x6d; 0x6e; 0x6f; 0x70;
      0x6a; 0x6b; 0x6c; 0x6d; 0x6e; 0x6f; 0x70; 0x71;
      0x6b; 0x6c; 0x6d; 0x6e; 0x6f; 0x70; 0x71; 0x72;
      0x6c; 0x6d; 0x6e; 0x6f; 0x70; 0x71; 0x72; 0x73;
      0x6d; 0x6e; 0x6f; 0x70; 0x71; 0x72; 0x73; 0x74;
      0x6e; 0x6f; 0x70; 0x71; 0x72; 0x73; 0x74; 0x75 ] =
  [ 0x09; 0x33; 0x0c; 0x33; 0xf7; 0x11; 0x47; 0xe8;
    0x3d; 0x19; 0x2f; 0xc7; 0x82; 0xcd; 0x1b; 0x47;
    0x53; 0x11; 0x1b; 0x17; 0x3b; 0x3b; 0x05; 0xd2;
    0x2f; 0xa0; 0x80; 0x86; 0xe3; 0xb0; 0xf7; 0x12;
    0xfc; 0xc7; 0xc7; 0x1a; 0x55; 0x7e; 0x2d; 0xb9;
    0x66; 0xc3; 0xe9; 0xfa; 0x91; 0x74; 0x60; 0x39 ].
Proof. vm_compute; reflexivity. Qed.
