(* Round-up expansions of k limbs, generic in k: the definitions (a probe, not part of the
   library's build).

   The model is the library's real model (Format.v, Upward2RealSum.v): numbers of the format F of
   precision prec with gradual underflow below 2^emin and NO overflow; RU is Flocq's
   round radix2 (FLT_exp emin prec) Zceil. A limb list is a list of real numbers, head first.

   Every definition transcribes experiments/upward-k/py/upk.py operation for operation, in the
   same order and with the same operands, and is built from the two-limb file's own blocks
   (Upward2RealSum.two_sum, fast_two_sum, two_sum_nonpos, add_up, sub_up), so that the instance
   k = 2 of the sum with m = 0 is the shipped two-limb listing Upward2RealSum.add_r by
   computation (UpkInstances.v).

   - rusum_left, rusum_bottom: one number at least the sum of a list, by additions rounded up
     from the first term, or from the last term up;
   - heads x0 y0 m: s = RU(x0 + y0) and m numbers whose sum is at least the error x0 + y0 - s:
     two_sum's error, then the cascade of the experimental four-limb header (the operand a of
     the greater magnitude, the other b: n_1 = RU(RU(a - s) - c_1), c_2 = RU(b + n_1), ...);
   - gather m cs ps: the levels 1..k of the sum: level j holds c_j, s_j, e_{j-1} and the errors
     carried from level j - 1; the first m levels are gathered by two_sum_nonpos with their
     errors carried down, the others rounded into one number;
   - vsum, renorm: k limbs from a list of terms by repeated vector sums from the bottom; the last
     pass keeps no error, so the last pair is upper-normalized by construction;
   - add_k m x y: the sum of two k-limb lists;
   - pairs_ok, canonical_k: the invariant, every adjacent pair upper-normalized
     (z_i = RU(z_i + z_{i+1})) and every limb a number of F; test: the invariant's test;
   - fallback_two, safe_n, safe, gadd: the fallback, generic: keep the result where the test
     passes, else renormalize again (up to k - 2 times; once is the four-limb design's F-A) and
     keep the first result that passes, else two_sum(z0, RU-sum of the rest) padded with zeros;
   - spread, spread_cheap, ball_add, ball_add_cheap: the round-up ball's sum in its two-lane
     form (upk.ball_add_B), with the k-limb spread and with the limbwise one. *)
From Stdlib Require Import Reals ZArith Lia Lra List.
From Flocq Require Import Core.
From Kairn Require Import Format.
From Kairn Require Upward2RealSum.
Import ListNotations.
Open Scope R_scope.

Fixpoint lsum (l : list R) : R :=
  match l with
  | [] => 0
  | a :: l' => a + lsum l'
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

(** * The heads *)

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

(** * The levels *)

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

(** * The invariant, its test and the fallback *)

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

Fixpoint test (z : list R) : bool :=
  match z with
  | [] => true
  | a :: z' =>
      match z' with
      | [] => true
      | b :: _ => (if Req_EM_T a (RU (a + b)) then true else false) && test z'
      end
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

(* upk.safe: keep z where the test passes; else renormalize again, up to n times, keeping the
   first result that passes; else fallback_two. n = 1 is the four-limb design's F-A; safe uses
   upk's default, k - 2 passes (at least one), which the measurements found necessary from k = 5
   on (README, the invariant). *)
Fixpoint safe_n (n : nat) (z : list R) : list R :=
  if test z then z
  else
    match n with
    | O => fallback_two z
    | S n' => safe_n n' (renorm two_sum z (length z))
    end.

Definition safe (z : list R) : list R := safe_n (Nat.max 1 (length z - 2)) z.

Definition gadd (m : nat) (x y : list R) : list R := safe (add_k m x y).

(* upk.lexmax: the greater of two canonical expansions, the first pair of limbs that differ
   decides; equal lists give z. lexmax_first z w = true when z is chosen. *)
Fixpoint lexmax_first (z w : list R) : bool :=
  match z, w with
  | a :: z', b :: w' =>
      if Req_EM_T a b then lexmax_first z' w' else if Rlt_dec b a then true else false
  | _, _ => true
  end.

Definition lexmax (z w : list R) : list R := if lexmax_first z w then z else w.

(** * The ball rounded upward: the sum, two-lane form *)

Fixpoint zip_add (a b : list R) : list R :=
  match a, b with
  | x :: a', y :: b' => add_up x y :: zip_add a' b'
  | _, _ => []
  end.

(* upk.spread: the RU-sum of the k-limb sum of z and n (add_k with its default m = k - 1), an
   upper bound of sum z + sum n. upk.spread_cheap: the RU-sum of the limbwise RU(z_i + n_i). *)
Definition spread (z n : list R) : R := rusum_bottom (add_k (Nat.pred (length z)) z n).
Definition spread_cheap (z n : list R) : R := rusum_bottom (zip_add z n).

(* upk.ball_add_B: the centre z is the sum `add` of the centres (add_k m, or the guarded gadd m);
   n is the same sum of the negated centres, at least -(cx + cy); w is at least sum z + sum n, so
   at least |sum z - (cx + cy)|; the radius is RU(RU(rx + ry) + w). *)
Definition ball_add (add : list R -> list R -> list R)
    (cx : list R) (rx : R) (cy : list R) (ry : R) : list R * R :=
  let z := add cx cy in
  let n := add (map Ropp cx) (map Ropp cy) in
  let w := spread z n in
  (z, add_up (add_up rx ry) w).

Definition ball_add_cheap (add : list R -> list R -> list R)
    (cx : list R) (rx : R) (cy : list R) (ry : R) : list R * R :=
  let z := add cx cy in
  let n := add (map Ropp cx) (map Ropp cy) in
  let w := spread_cheap z n in
  (z, add_up (add_up rx ry) w).

(* upk.mag: an upper bound of |sum c|, the greater of the RU-sums of c and of -c. *)
Definition mag (c : list R) : R := Rmax (rusum_bottom c) (rusum_bottom (map Ropp c)).

(* upk.ball_add_A: one lane; the radius RU(RU(rx + ry) + e), e = RU(A1 mag(z) + RU(B/(1-A) + B)),
   A1 = RU(A/(1-A)), for an excess bound sum z - (cx + cy) <= A |cx + cy| + B of the sum. *)
Definition ball_add_A (A B : R) (add : list R -> list R -> list R)
    (cx : list R) (rx : R) (cy : list R) (ry : R) : list R * R :=
  let z := add cx cy in
  let mz := mag z in
  let A1 := RU (A / (1 - A)) in
  let e := RU (A1 * mz + RU (B / (1 - A) + B)) in
  (z, add_up (add_up rx ry) e).

End Defs.
