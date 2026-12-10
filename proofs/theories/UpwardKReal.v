(* Round-up expansions of k limbs, for every k, in the real model: the definitions
   (docs/developer/design/upward-k.md, "Values", "The networks" and "The invariant, its test and
   its fallback"). The proofs: UpwardKRealSum.v (the blocks, the sum), UpwardKRealMul.v (the
   product), UpwardKRealInvariant.v (the invariant and the order), UpwardKRealGuard.v (the test,
   the fallback, the guarded forms and what the case table of the interval product needs),
   UpwardKRealInstances.v (two limbs, and four).

   The model is the library's real-number model (Format.v, Upward2RealSum.v): numbers of the
   format F of precision prec, with gradual underflow below 2^emin and NO overflow; RU is Flocq's
   round radix2 (FLT_exp emin prec) Zceil, the rounding toward +infinity, which is also
   Statements.RU. Every operation of a network that rounds is one rounding RU of its exact result.
   A limb list is a list of real numbers, head first; its value is the sum of its limbs (lsum).
   The definitions are generic in the number of limbs k: one definition for lists of every
   length.

   Sources. The definitions transcribe, operation for operation (the same operations, the same
   operands in the same order, the same min and max forms), the networks of the probe of
   experiments/upward-k/: the sum of py/upk.py (add_k, heads, renorm, the fallback; first
   written in Rocq by the probe, rocq/UpkDefs.v, ported here) and the REPAIRED product of
   py/mulfix.py, mul_kv(o, P, Q, flags) with flags 9 = ORDER | CHAINFIRST (cpp/mulv.hpp is the
   same in C++), the only variant transcribed. They are built from the two-limb blocks
   (Upward2RealSum.two_sum, fast_two_sum, two_sum_nonpos, add_up, sub_up), so that at k = 2 the
   sum with one level fewer gathered exactly is the shipped Upward2RealSum.add_r, and the
   product is the shipped Upward2RealDefs.pair_mul up to the order of the two operands of its
   last sum (UpwardKRealInstances.v). The algorithms come from the literature the design page
   cites: the accurate double-word sum of JMP17 with every two-sum rounded upward, 2Sum (Knuth,
   Moller 1965), Fast2Sum (Dekker 1971) and its error under rounding upward (BGM17), the
   renormalization by repeated vector sums (JMMP16; Priest 1991), the summation of partial
   products by levels (the quad-double product of QD; no code taken from any of them).

   The definitions:
   - lsum: the value of a list; rusum_left, rusum_bottom: a number at least the sum of a list,
     by additions rounded up from the first term, or from the last term up;
   - heads x0 y0 m: RU(x0 + y0) and m numbers whose sum is at least its error (two_sum's error,
     then the cascade of the experimental four-limb header);
   - gather m cs ps: the levels 1..k of the sum, the first m gathered by two_sum_nonpos with their
     errors carried one level down, the others rounded into one number;
   - vsum, renorm top b k: k limbs from a list of terms, by repeated vector sums from the last
     term up; the pass that makes the last two limbs keeps no error, so the last pair is an
     upper-normalized pair by construction;
   - add_k m x y: the sum of two k-limb lists; the type uses m = k - 1;
   - mul_up, fma_up, fms_up: mul_ru, fma_ru and fms_ru on one lane, RU(a b), RU(a b + c),
     RU(a b - c); two_sum3 a b: s = RU(a + b), r = RU(a - s), then fast_two_sum(r, b), the error
     of the sum as two numbers (the experimental renorm4_mul's idiom); two_sum3_any: the same
     after ordering the operands by magnitude;
   - mul_k P Q: the repaired product of two k-limb lists (one lane of the interval product):
     the leading product and its error, the products of the levels 1..k-2 and their errors, the
     chain of fused operations of the levels k-1 and below; levels 1..k-2 gathered "products
     first", level k-1 summed "chain first"; then renorm_mul, the renormalization with
     fast_two_sum at the top, two_sum below and two_sum3_any at the positions up to k - 3;
   - pairs_ok, canonical_k: the invariant, every adjacent pair upper-normalized,
     z_i = RU(z_i + z_{i+1}), and every limb a number of F;
   - test: the listings' test of the invariant, RU(z_i + z_{i+1}) = z_i for i = 0..k-3 (the last
     pair is upper-normalized by construction and is not tested);
   - fallback_two, safe_n n, safe, gadd m, gmul n: the guard: keep z where the test passes, else
     renormalize again (renorm with two_sum at the top) up to n times, keeping the first result
     that passes, else two_sum(z0, RU-sum of the rest) padded with zeros; safe makes k - 2 passes
     (two at four limbs; the design page's fallback);
   - lexmax_first, lexmax: the greater of two canonical lists, the first pair of limbs that
     differ deciding (the probe's form); lexmax_sel: the same in the form of the two-limb
     listing's lexmax (max_nl of the heads, two tests eq, selects of the later limbs), which at
     k = 2 is Upward2RealDefs.lexmax. Both give the greater value only on CANONICAL lists: the
     product's candidates are guarded first, then compared (UpwardKRealGuard.zero_zero_guarded). *)
From Stdlib Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core.
From Kairn Require Import Format.
From Kairn Require Upward2RealSum Upward2RealDefs.
Import ListNotations.
Open Scope R_scope.

Fixpoint lsum (l : list R) : R :=
  match l with
  | [] => 0
  | a :: l' => a + lsum l'
  end.

(* f applied limb by limb to two lists (the shorter one's length). *)
Fixpoint map2 (f : R -> R -> R) (a b : list R) : list R :=
  match a, b with
  | x :: a', y :: b' => f x y :: map2 f a' b'
  | _, _ => []
  end.

Section Defs.
Variable emin prec : Z.

Notation RU := (round radix2 (FLT_exp emin prec) Zceil).
Notation add_up := (Upward2RealSum.add_up emin prec).
Notation sub_up := (Upward2RealSum.sub_up emin prec).
Notation two_sum := (Upward2RealSum.two_sum emin prec).
Notation fast_two_sum := (Upward2RealSum.fast_two_sum emin prec).
Notation two_sum_nonpos := (Upward2RealSum.two_sum_nonpos emin prec).

(** * Sums rounded up of a list *)

Fixpoint rusum_from (acc : R) (l : list R) : R :=
  match l with
  | [] => acc
  | t :: l' => rusum_from (add_up acc t) l'
  end.

Definition rusum_left (l : list R) : R :=
  match l with
  | [] => 0
  | a :: l' => rusum_from a l'
  end.

Fixpoint rusum_bottom (l : list R) : R :=
  match l with
  | [] => 0
  | a :: l' =>
      match l' with
      | [] => a
      | _ :: _ => add_up (rusum_bottom l') a
      end
  end.

(** * The heads of the sum *)

(* The cascade of the experimental four-limb header: with a the operand of the greater magnitude
   and b the other, n_1 = RU(RU(a - s) - c_1), c_2 = RU(b + n_1), n_2 = RU(n_1 - c_2), ... *)
Fixpoint casc (b n prev : R) (j : nat) : list R :=
  match j with
  | O => []
  | S j' =>
      let n' := sub_up n prev in
      let c := add_up b n' in
      c :: casc b n' c j'
  end.

Definition heads (x0 y0 : R) (m : nat) : R * list R :=
  let '(s, c1) := two_sum x0 y0 in
  match m with
  | S (S m'') =>
      let big := Rle_bool (Rabs y0) (Rabs x0) in
      let a := if big then x0 else y0 in
      let b := if big then y0 else x0 in
      (s, c1 :: casc b (sub_up a s) c1 (S m''))
  | _ => (s, [c1])
  end.

(** * The levels of the sum *)

(* acc, then two_sum_nonpos(acc, t) for each term t: the sum and the errors. *)
Fixpoint tsn_from (acc : R) (l : list R) : R * list R :=
  match l with
  | [] => (acc, [])
  | t :: l' =>
      let '(a, e) := two_sum_nonpos acc t in
      let '(r, es) := tsn_from a l' in
      (r, e :: es)
  end.

Fixpoint zipw (f : R -> R -> R * R) (a b : list R) : list (R * R) :=
  match a, b with
  | x :: a', y :: b' => f x y :: zipw f a' b'
  | _, _ => []
  end.

Fixpoint gather (m : nat) (cs : list R) (ps : list (R * R)) (eprev carries : list R) : list R :=
  match cs, ps with
  | c :: cs', (s, e) :: ps' =>
      match m with
      | S m' =>
          let '(t, errs) := tsn_from c (s :: eprev ++ carries) in
          t :: gather m' cs' ps' [e] errs
      | O => rusum_left (c :: s :: eprev ++ carries) :: gather O cs' ps' [e] []
      end
  | _, _ => [rusum_left (eprev ++ carries)]
  end.

(** * Renormalization *)

Fixpoint vsum (l : list R) : R * list R :=
  match l with
  | [] => (0, [])
  | t :: l' =>
      match l' with
      | [] => (t, [])
      | _ :: _ =>
          let '(v, es) := vsum l' in
          let '(v', w) := two_sum_nonpos t v in
          (v', w :: es)
      end
  end.

Fixpoint renorm (top : R -> R -> R * R) (b : list R) (k : nat) : list R :=
  match k with
  | O => []
  | S O => [rusum_bottom b]
  | S ((S k'') as k1) =>
      match b with
      | [] => repeat 0 (S k1)
      | b0 :: rest =>
          match rest with
          | [] => b0 :: repeat 0 k1
          | _ :: _ =>
              match k'' with
              | O => let '(z0, z1) := top b0 (rusum_bottom rest) in [z0; z1]
              | S _ =>
                  let '(v, es) := vsum rest in
                  let '(z0, w1) := top b0 v in
                  z0 :: renorm two_sum_nonpos (w1 :: es) k1
              end
          end
      end
  end.

(** * The sum *)

Definition add_k (m : nat) (x y : list R) : list R :=
  match x, y with
  | x0 :: xs, y0 :: ys =>
      match xs with
      | [] => [add_up x0 y0]
      | _ :: _ =>
          let '(s0, cs) := heads x0 y0 (length xs) in
          let ps := zipw two_sum_nonpos xs ys in
          match gather m cs ps [] [] with
          | t1 :: trest =>
              let '(v, g) := two_sum s0 t1 in
              renorm two_sum (v :: g :: trest) (S (length xs))
          | [] => []
          end
      end
  | _, _ => []
  end.

(** * The operations of the product, and two_sum3 *)

Definition mul_up (a b : R) : R := RU (a * b).
Definition fma_up (a b c : R) : R := RU (a * b + c).
Definition fms_up (a b c : R) : R := RU (a * b - c).

(* two_sum3(a, b) -> (s, y, k): s = RU(a + b), r = RU(a - s), (y, k) = fast_two_sum(r, b). *)
Definition two_sum3 (a b : R) : R * R * R :=
  let s := add_up a b in
  let r := sub_up a s in
  let '(y, k) := fast_two_sum r b in
  (s, y, k).

(* two_sum3_any(a, b): the operand of the greater magnitude first (one comparison, two
   selects). *)
Definition two_sum3_any (a b : R) : R * R * R :=
  let m := Rle_bool (Rabs b) (Rabs a) in
  two_sum3 (if m then a else b) (if m then b else a).

(* acc, then two_sum(acc, t) for each term t; and the same with two_sum3_any, whose errors are
   two numbers each, in the order y, k. *)
Fixpoint ts_from (acc : R) (l : list R) : R * list R :=
  match l with
  | [] => (acc, [])
  | t :: l' =>
      let '(a, e) := two_sum acc t in
      let '(r, es) := ts_from a l' in
      (r, e :: es)
  end.

Fixpoint ts3_from (acc : R) (l : list R) : R * list R :=
  match l with
  | [] => (acc, [])
  | t :: l' =>
      let '(a, y, k) := two_sum3_any acc t in
      let '(r, es) := ts3_from a l' in
      (r, y :: k :: es)
  end.

(* The products of two tails of a level: two_sum3_any where use3 holds, two_sum otherwise. *)
Definition ts_by (use3 : bool) (acc : R) (l : list R) : R * list R :=
  if use3 then ts3_from acc l else ts_from acc l.

(* The last step of a level, the products' partial sum pa with the errors' ea: two_sum_nonpos
   where the level has no product of two tails (ps empty), else two_sum3_any where use3 holds,
   two_sum otherwise. *)
Definition level_comb (use3 : bool) (ps : list R) (pa ea : R) : R * list R :=
  match ps with
  | [] => let '(s, e) := two_sum_nonpos pa ea in (s, [e])
  | _ :: _ =>
      if use3 then let '(s, y, k) := two_sum3_any pa ea in (s, [y; k])
      else let '(s, e) := two_sum pa ea in (s, [e])
  end.

(** * The product (mulfix.mul_kv with flags 9: ORDER and CHAINFIRST) *)

Section Product.
Variables P Q : list R.

(* The product p_i q_j rounded up, and its error rounded up. *)
Definition mterm (i j : nat) : R := mul_up (nth i P 0) (nth j Q 0).
Definition eterm (i j : nat) : R := fms_up (nth i P 0) (nth j Q 0) (mterm i j).

(* The errors of level j >= 1: those of the products of level j - 1, i = 0..j-1 (level 1: the
   error of the leading product p = mterm 0 0). *)
Definition lerrs (j : nat) : list R := map (fun i => eterm i (Nat.pred j - i)) (seq 0 j).

(* Level j of 1..k-2, "products first", with the errors carried from level j - 1: the products
   by a head, m_{0,j} and m_{j,0}, by two_sum_nonpos; then the products of two tails m_{i,j-i},
   0 < i < j, by two_sum3_any at the levels up to k - 3 and by two_sum at level k - 2; apart,
   the errors of the level and the carries by two_sum_nonpos; then the two partial sums, by
   two_sum_nonpos where the level has no product of two tails (j = 1), else as the products of
   two tails. The level's number, and its errors, which go one level down. *)
Definition level (k j : nat) (carries : list R) : R * list R :=
  let use3 := Nat.leb j (k - 3) in
  let '(pa0, c1) := two_sum_nonpos (mterm 0 j) (mterm j 0) in
  let ps := map (fun i => mterm i (j - i)) (seq 1 (Nat.pred j)) in
  let '(pa, c2) := ts_by use3 pa0 ps in
  let L := lerrs j ++ carries in
  let '(ea, c3) := tsn_from (hd 0 L) (tl L) in
  let '(acc, c4) := level_comb use3 ps pa ea in
  (acc, c1 :: c2 ++ c3 ++ c4).

(* n levels from level j: their numbers t_j, ..., t_{j+n-1}, and the last carries. *)
Fixpoint levels (k j n : nat) (carries : list R) : list R * list R :=
  match n with
  | O => ([], carries)
  | S n' =>
      let '(t, c) := level k j carries in
      let '(ts, c') := levels k (S j) n' c in
      (t :: ts, c')
  end.

(* The pairs (i, j) of the chain: the levels 2k-2 down to k-1, and within a level i from k-1
   down, 0 <= j = lev - i < k. *)
Definition chain_pairs (k : nat) : list (nat * nat) :=
  flat_map (fun lev =>
    flat_map (fun i => if Nat.leb i lev && Nat.ltb (lev - i) k then [(i, (lev - i)%nat)] else [])
      (rev (seq 0 k)))
    (rev (seq (k - 1) k)).

Definition chain_step (c : R) (ij : nat * nat) : R := fma_up (nth (fst ij) P 0) (nth (snd ij) Q 0) c.

(* The chain of fused operations: the first pair's product rounded up, then one fma_up per
   pair. *)
Definition chain (k : nat) : R :=
  match chain_pairs k with
  | [] => 0
  | ij :: rest => fold_left chain_step rest (mul_up (nth (fst ij) P 0) (nth (snd ij) Q 0))
  end.

End Product.

(* The first pass of the product's renormalization over the terms after the head: two_sum3_any
   at the first n positions (positions 1..n of the list of terms), two_sum below; the errors in
   the order of the positions, y then k for two_sum3_any. *)
Fixpoint vsum_m (n : nat) (l : list R) : R * list R :=
  match l with
  | [] => (0, [])
  | t :: l' =>
      match l' with
      | [] => (t, [])
      | _ :: _ =>
          let '(v, es) := vsum_m (Nat.pred n) l' in
          match n with
          | O => let '(v', w) := two_sum t v in (v', w :: es)
          | S _ => let '(s, y, k3) := two_sum3_any t v in (s, y :: k3 :: es)
          end
      end
  end.

(* The product's renormalization: fast_two_sum at the top of the first pass, two_sum3_any at the
   positions up to k - 3 and two_sum below; the later passes are renorm's, with two_sum_nonpos. *)
Definition renorm_mul (b : list R) (k : nat) : list R :=
  match k with
  | O => []
  | S O => [rusum_bottom b]
  | S (S k'') =>
      match b with
      | [] => repeat 0 k
      | b0 :: rest =>
          match rest with
          | [] => b0 :: repeat 0 (S k'')
          | _ :: _ =>
              match k'' with
              | O => let '(z0, z1) := fast_two_sum b0 (rusum_bottom rest) in [z0; z1]
              | S k3 =>
                  let '(v, es) := vsum_m k3 rest in
                  let '(z0, w1) := fast_two_sum b0 v in
                  z0 :: renorm two_sum_nonpos (w1 :: es) (S k'')
              end
          end
      end
  end.

(* The product of two lists of k = length P limbs (Q of the same length). *)
Definition mul_k (P Q : list R) : list R :=
  match length P with
  | O => []
  | S O => [mul_up (nth 0 P 0) (nth 0 Q 0)]
  | S (S k2) =>
      let p := mterm P Q 0 0 in
      let '(ts, carries) := levels P Q (S (S k2)) 1 k2 [] in
      let tlast := rusum_left (chain P Q (S (S k2)) :: lerrs P Q (S k2) ++ carries) in
      renorm_mul (p :: ts ++ [tlast]) (S (S k2))
  end.

(** * The invariant, its test and the guard *)

Fixpoint pairs_ok (z : list R) : Prop :=
  match z with
  | [] => True
  | a :: z' =>
      match z' with
      | [] => True
      | b :: _ => Upward2RealSum.upper_normalized emin prec a b /\ pairs_ok z'
      end
  end.

Definition canonical_k (z : list R) : Prop :=
  Forall (generic_format radix2 (FLT_exp emin prec)) z /\ pairs_ok z.

(* The test of the listings: RU(z_i + z_{i+1}) = z_i for every pair but the last. *)
Fixpoint test (z : list R) : bool :=
  match z with
  | a :: z' =>
      match z' with
      | b :: (_ :: _) => Req_bool (RU (a + b)) a && test z'
      | _ => true
      end
  | [] => true
  end.

Definition fallback_two (z : list R) : list R :=
  match z with
  | [] => []
  | z0 :: rest =>
      match rest with
      | [] => [z0]
      | _ :: _ =>
          let '(h, l) := two_sum z0 (rusum_bottom rest) in
          h :: l :: repeat 0 (Nat.pred (length rest))
      end
  end.

(* Keep z where the test passes; else renormalize again, up to n times, keeping the first
   result that passes; else fallback_two. *)
Fixpoint safe_n (n : nat) (z : list R) : list R :=
  if test z then z
  else
    match n with
    | O => fallback_two z
    | S n' => safe_n n' (renorm two_sum z (length z))
    end.

Definition safe (z : list R) : list R := safe_n (length z - 2) z.

Definition gadd (m : nat) (x y : list R) : list R := safe (add_k m x y).
Definition gmul (n : nat) (P Q : list R) : list R := safe_n n (mul_k P Q).

(** * The greater of two canonical lists *)

(* The first pair of limbs that differ decides; equal lists give z. lexmax_first z w = true
   when z is chosen. *)
Fixpoint lexmax_first (z w : list R) : bool :=
  match z, w with
  | a :: z', b :: w' =>
      if Req_EM_T a b then lexmax_first z' w' else if Rlt_dec b a then true else false
  | _, _ => true
  end.

Definition lexmax (z w : list R) : list R := if lexmax_first z w then z else w.

(* The form of the two-limb listing's lexmax, limb by limb: m = max_nl(a, b) of the heads,
   ea = eq(m, a), eb = eq(m, b), and the later limbs selected: the greater of the rests where
   both tests hold, else z's where ea holds, else w's. *)
Fixpoint lexmax_sel (z w : list R) : list R :=
  match z, w with
  | a :: z', b :: w' =>
      let m := Upward2RealDefs.vmax a b in
      let ea := Upward2RealDefs.eqb m a in
      let eb := Upward2RealDefs.eqb m b in
      m :: map2 (Upward2RealDefs.blend (ea && eb)) (lexmax_sel z' w')
              (map2 (Upward2RealDefs.blend ea) z' w')
  | _, _ => []
  end.

End Defs.
