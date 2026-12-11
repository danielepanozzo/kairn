(* The round-up interval of k limbs in the IEEE model, for every k: printed by gen/kairn_gen/upward_generic.py from
   gen/kairn_gen/upward_generic.desc (do not edit: change the description and run
   python3 gen/kairn-gen generic). The networks and the kernels as Rocq functions recursive in the
   number of limbs (lists of floats), operation for operation those of gen/kairn_gen/upward_k.py;
   each Kernel of the description printed lane by lane (glang.py, "The projection"). The same
   description is printed as the C++ template upward_generic_printed.hpp (glang_cpp.py).

   The operations are those of the generated models (IeeeUpwardOperations.v, IeeeOperations.v):
   add_ru, sub_ru, mul_ru, fma_ru, fms_ru (rounded upward, overflow included), min_nl and max_nl
   (variables with the properties min_nl_ok and max_nl_ok in the proofs), abs, neg, lt, le, eq,
   the constants +0, +inf and Omega (cmax), and selects (if b then x else y). Every definition is
   that of the hand-written model of the probe, experiments/upward-generic/rocq/GenDefs.v (the
   tests compare the two; check_rocq.sh checks them equal by conversion and compiles the proofs on
   this model). *)
From Stdlib Require Import Reals ZArith List Bool.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary.
From Kairn Require IeeeOperations IeeeUpwardOperations.
Import ListNotations.

Section GenDefs.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus nan_mult : float -> float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_opp nan_abs : float -> nan_of.
Variable nan_const : nan_of.
Variable min_nl max_nl : float -> float -> float.
Variable le0 : float -> bool.

Notation add_ru := (IeeeUpwardOperations.add_ru prec emax nan_plus).
Notation sub_ru := (IeeeUpwardOperations.sub_ru prec emax nan_minus).
Notation mul_ru := (IeeeUpwardOperations.mul_ru prec emax nan_mult).
Notation fma_ru := (IeeeUpwardOperations.fma_ru prec emax nan_fma).
Notation fms_ru := (IeeeUpwardOperations.fms_ru prec emax nan_opp nan_fma).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation fneg := (IeeeOperations.neg prec emax nan_opp).
Notation fle := (IeeeOperations.le prec emax).
Notation flt := (IeeeOperations.lt prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation cmax := (IeeeUpwardOperations.cmax prec emax).
Notation cnan := (IeeeOperations.cnan prec emax nan_const).
Notation unord := (IeeeUpwardOperations.unord prec emax).

(* The description of the round-up interval of k limbs for every k, in the language of glang.py:
   the networks as Rocq functions recursive in the number of limbs (lists of floats), operation for
   operation those of gen/kairn_gen/upward_k.py, and the kernels on the two lanes of an interval
   (Kernel: a pair X{XU,XN}, XU the upper bound's limbs, XN the negated lower bound's). kairn-gen
   generic prints it as the Rocq model (each Kernel projected onto its lanes) and as the C++
   template (experiments/upward-generic/printed/). *)
(** * The blocks (upward_k.py: two_sum, fast_two_sum, two_sum_nonpos, rusum_left, rusum_bottom) *)
Definition two_sum (a b : float) : float * float :=
  let s := add_ru a b in
  let e1 := add_ru (sub_ru a s) b in
  let e2 := add_ru (sub_ru b s) a in
  (s, min_nl e1 e2).

Definition fast_two_sum (a b : float) : float * float :=
  let s := add_ru a b in
  (s, add_ru (sub_ru a s) b).

Definition two_sum_nonpos (a b : float) : float * float := fast_two_sum (min_nl a b) (max_nl a b).

Fixpoint rusum_from (acc : float) (l : list float) : float :=
  match l with
  | [] => acc
  | t :: l' => rusum_from (add_ru acc t) l'
  end.

Definition rusum_left (l : list float) : float :=
  match l with
  | [] => pzero
  | a :: l' => rusum_from a l'
  end.

Fixpoint rusum_bottom (l : list float) : float :=
  match l with
  | [] => pzero
  | a :: l' =>
      match l' with
      | [] => a
      | _ :: _ => add_ru (rusum_bottom l') a
      end
  end.

(** * The heads (upward_k.py: heads) *)
(* The cascade: n' = RU(n - prev), c = RU(b + n'), j times. *)
Fixpoint casc (b n prev : float) (j : nat) : list float :=
  match j with
  | O => []
  | S j' =>
      let n' := sub_ru n prev in
      let c := add_ru b n' in
      c :: casc b n' c j'
  end.

Definition heads (x0 y0 : float) (m : nat) : float * list float :=
  let '(s, c1) := two_sum x0 y0 in
  match m with
  | S (S m'') =>
      let big := fle (fabs y0) (fabs x0) in
      let a := if big then x0 else y0 in
      let b := if big then y0 else x0 in
      (s, c1 :: casc b (sub_ru a s) c1 (S m''))
  | _ => (s, [c1])
  end.

(** * The levels of the sum (upward_k.py: the level loop of add_k_heads, m = k - 1) *)
Fixpoint tsn_from (acc : float) (l : list float) : float * list float :=
  match l with
  | [] => (acc, [])
  | t :: l' =>
      let '(a, e) := two_sum_nonpos acc t in
      let '(r, es) := tsn_from a l' in
      (r, e :: es)
  end.

Fixpoint zipw (f : float -> float -> float * float) (a b : list float) : list (float * float) :=
  match a, b with
  | x :: a', y :: b' => f x y :: zipw f a' b'
  | _, _ => []
  end.

(* Level j holds c_j, s_j, the error e_(j-1) of the later limbs (eprev) and the carries of level
   j - 1; it is gathered by two_sum_nonpos and its errors are carried one level down; the last
   level (eprev and the carries) is summed rounded up. *)
Fixpoint gather (cs : list float) (ps : list (float * float)) (eprev carries : list float) : list float :=
  match cs, ps with
  | c :: cs', (s, e) :: ps' =>
      let '(t, errs) := tsn_from c (s :: eprev ++ carries) in
      t :: gather cs' ps' [e] errs
  | _, _ => [rusum_left (eprev ++ carries)]
  end.

(** * The renormalization (upward_k.py: renorm, with lower = two_sum_nonpos) *)
Fixpoint vsum (l : list float) : float * list float :=
  match l with
  | [] => (pzero, [])
  | t :: l' =>
      match l' with
      | [] => (t, [])
      | _ :: _ =>
          let '(v, es) := vsum l' in
          let '(v', w) := two_sum_nonpos t v in
          (v', w :: es)
      end
  end.

Fixpoint renorm (top : float -> float -> float * float) (b : list float) (k : nat) : list float :=
  match k with
  | O => []
  | S O => [rusum_bottom b]
  | S ((S k'') as k1) =>
      match b with
      | [] => repeat pzero (S k1)
      | b0 :: rest =>
          match rest with
          | [] => b0 :: repeat pzero k1
          | _ :: _ =>
              match k'' with
              | O =>
                  let '(z0, z1) := top b0 (rusum_bottom rest) in
                  [z0; z1]
              | S _ =>
                  let '(v, es) := vsum rest in
                  let '(z0, w1) := top b0 v in
                  z0 :: renorm two_sum_nonpos (w1 :: es) k1
              end
          end
      end
  end.

(** * The sum of two expansions of k limbs (upward_k.py: add_k_heads), with the heads' sum *)
Definition add_k_heads (x y : list float) : float * list float :=
  match x, y with
  | x0 :: xs, y0 :: ys =>
      match xs with
      | [] =>
          let s := add_ru x0 y0 in
          (s, [s])
      | _ :: _ =>
          let '(s0, cs) := heads x0 y0 (length xs) in
          let ps := zipw two_sum_nonpos xs ys in
          match gather cs ps [] [] with
          | t1 :: trest =>
              let '(v, g) := two_sum s0 t1 in
              (s0, renorm two_sum (v :: g :: trest) (S (length xs)))
          | [] => (s0, [])
          end
      end
  | _, _ => (pzero, [])
  end.

(** * The test of the invariant and the guard (upward_k.py: tested, fallback_two, guard) *)
(* RU(z_i + z_(i+1)) == z_i for every pair but the last. *)
Fixpoint test (z : list float) : bool :=
  match z with
  | a :: ((b :: _ :: _) as z') => andb (feq (add_ru a b) a) (test z')
  | _ => true
  end.

Definition fallback_two (z : list float) : list float :=
  match z with
  | [] => []
  | z0 :: rest =>
      match rest with
      | [] => [z0]
      | _ :: _ =>
          let '(h, l) := two_sum z0 (rusum_bottom rest) in
          h :: l :: repeat pzero (Nat.pred (length rest))
      end
  end.

(* z where the test passes; else the first of up to n renormalizations that passes; else the
   two-limb normalization of the last. *)
Fixpoint safe_n (n : nat) (z : list float) : list float :=
  if test z then
    z
  else
    match n with
    | O => fallback_two z
    | S n' => safe_n n' (renorm two_sum z (length z))
    end.

(* The guard of one lane: max(1, k - 2) passes (decision 16). In C++ the fallback of the kernels'
   guards, never inlined (@cold: a hint to the C++ printer, nothing in Rocq). *)
(* @cold *)
Definition guard (z : list float) : list float := safe_n (Nat.max 1 (length z - 2)) z.

(** * The specials (upward_k.py: clamp, _specials_sum) *)
Definition clamp (z : list float) : list float :=
  match z with
  | [] => []
  | h :: t =>
      let mb := negb (flt (fabs h) cmax) in
      h :: map (fun v => if mb then pzero else v) t
  end.

Definition specials_sum (s0 : float) (g : list float) : list float :=
  match g with
  | [] => []
  | g0 :: gt => clamp ((if feq s0 pinf then pinf else g0) :: gt)
  end.

(** * The sum's kernels *)
(* One lane of x + y, with the per-lane guard. *)
Definition add_lane (x y : list float) : list float :=
  let '(s0, z) := add_k_heads x y in
  specials_sum s0 (guard z).

(* x + y on the interval: both lanes, the guard's fast path where both lanes' tests pass (one
   select, the C++ branch), the per-lane guard otherwise, then the specials. The arguments are
   bound-major: XU (the upper bound's limbs), XN (the negated lower bound's), as the vocabulary
   (IeeeUpwardVocabularyK.v). *)
Definition upward_add_k (XU XN YU YN : list float) : list float * list float :=
  let '(su, zu) := add_k_heads XU YU in
  let '(sn, zn) := add_k_heads XN YN in
  let okall := andb (test zu) (test zn) in
  let gu := if okall then zu else guard zu in
  let gn := if okall then zn else guard zn in
  (specials_sum su gu, specials_sum sn gn).

(* x - y: the sum on y's lanes exchanged. *)
Definition upward_sub_k (XU XN YU YN : list float) : list float * list float :=
  upward_add_k XU XN YN YU.

(* -x: the lanes exchanged. *)
Definition upward_neg_k (XU XN : list float) : list float * list float := (XN, XU).

(* x + t: the sum with y = (t, +0, ..., +0) and (-t, +0, ..., +0), then the select for a t that
   is not finite (the whole line, or the empty set when x is). *)
Definition upward_add_num_k (XU XN : list float) (t : float) : list float * list float :=
  let k := length XU in
  let tu := t :: repeat pzero (Nat.pred k) in
  let tn := fneg t :: repeat pzero (Nat.pred k) in
  let '(zu, zn) := upward_add_k XU XN tu tn in
  let nf := negb (flt (fabs t) pinf) in
  let sel_nf :=
    fun (x0 : float) (z : list float) =>
      match z with
      | [] => []
      | z0 :: zt => (if nf then add_ru x0 pinf else z0) :: map (fun v => if nf then pzero else v) zt
      end in
  (sel_nf (hd pzero XU) zu, sel_nf (hd pzero XN) zn).

(** * The product (upward_k.py: two_sum3, two_sum3_any, mul_k_lead, renorm with exact3) *)
Definition two_sum3 (a b : float) : float * float * float :=
  let s := add_ru a b in
  let r := sub_ru a s in
  let '(y, k) := fast_two_sum r b in
  (s, y, k).

Definition two_sum3_any (a b : float) : float * float * float :=
  let m := fle (fabs b) (fabs a) in
  two_sum3 (if m then a else b) (if m then b else a).

Fixpoint ts_from (acc : float) (l : list float) : float * list float :=
  match l with
  | [] => (acc, [])
  | t :: l' =>
      let '(a, e) := two_sum acc t in
      let '(r, es) := ts_from a l' in
      (r, e :: es)
  end.

Fixpoint ts3_from (acc : float) (l : list float) : float * list float :=
  match l with
  | [] => (acc, [])
  | t :: l' =>
      let '(a, y, k) := two_sum3_any acc t in
      let '(r, es) := ts3_from a l' in
      (r, y :: k :: es)
  end.

Section Product.
Variables P Q : list float.

Definition mterm (i j : nat) : float := mul_ru (nth i P pzero) (nth j Q pzero).

Definition eterm (i j : nat) : float := fms_ru (nth i P pzero) (nth j Q pzero) (mterm i j).

(* The errors of level j >= 1: those of the products of level j - 1 (level 1: the leading
   product's). *)
Definition lerrs (j : nat) : list float := map (fun i => eterm i (Nat.pred j - i)) (seq 0 j).

(* Level j of 1..k-2, products first (upward_k.py: the loop "the levels" of mul_k_lead): the
   products by a head by two_sum_nonpos, then the products of two tails by two_sum3_any (levels up
   to k - 3) or two_sum (level k - 2); apart, the level's errors and the carries by
   two_sum_nonpos; then the two partial sums. *)
Definition level (k j : nat) (carries : list float) : float * list float :=
  let use3 := Nat.leb j (k - 3) in
  let '(pa0, c1) := two_sum_nonpos (mterm 0 j) (mterm j 0) in
  let ps := map (fun i => mterm i (j - i)) (seq 1 (Nat.pred j)) in
  let '(pa, c2) := if use3 then ts3_from pa0 ps else ts_from pa0 ps in
  let L := lerrs j ++ carries in
  let '(ea, c3) := tsn_from (hd pzero L) (tl L) in
  let '(acc, c4) :=
    match ps with
    | [] =>
        let '(s, e) := two_sum_nonpos pa ea in
        (s, [e])
    | _ :: _ =>
        if use3 then
          let '(s, y, k3) := two_sum3_any pa ea in
          (s, [y; k3])
        else
          let '(s, e) := two_sum pa ea in
          (s, [e])
    end in
  (acc, c1 :: c2 ++ c3 ++ c4).

Fixpoint levels (k j n : nat) (carries : list float) : list float * list float :=
  match n with
  | O => ([], carries)
  | S n' =>
      let '(t, c) := level k j carries in
      let '(ts, c') := levels k (S j) n' c in
      (t :: ts, c')
  end.

Definition chain_pairs (k : nat) : list (nat * nat) :=
  flat_map (fun lev => flat_map (fun i => if Nat.leb i lev && Nat.ltb (lev - i) k then [(i, (lev - i)%nat)] else []) (rev (seq 0 k))) (rev (seq (k - 1) k)).

Definition chain (k : nat) : float :=
  match chain_pairs k with
  | [] => pzero
  | ij :: rest => fold_left (fun c ij => fma_ru (nth (fst ij) P pzero) (nth (snd ij) Q pzero) c) rest (mul_ru (nth (fst ij) P pzero) (nth (snd ij) Q pzero))
  end.

End Product.

(* The first pass of the product's renormalization over the terms after the head: two_sum3_any at
   the first n positions, two_sum below (upward_k.py: renorm with lower = two_sum, exact3). *)
Fixpoint vsum_m (n : nat) (l : list float) : float * list float :=
  match l with
  | [] => (pzero, [])
  | t :: l' =>
      match l' with
      | [] => (t, [])
      | _ :: _ =>
          let '(v, es) := vsum_m (Nat.pred n) l' in
          match n with
          | O =>
              let '(v', w) := two_sum t v in
              (v', w :: es)
          | S _ =>
              let '(s, y, k3) := two_sum3_any t v in
              (s, y :: k3 :: es)
          end
      end
  end.

Definition renorm_mul (b : list float) (k : nat) : list float :=
  match k with
  | O => []
  | S O => [rusum_bottom b]
  | S (S k'') =>
      match b with
      | [] => repeat pzero k
      | b0 :: rest =>
          match rest with
          | [] => b0 :: repeat pzero (S k'')
          | _ :: _ =>
              match k'' with
              | O =>
                  let '(z0, z1) := fast_two_sum b0 (rusum_bottom rest) in
                  [z0; z1]
              | S k3 =>
                  let '(v, es) := vsum_m k3 rest in
                  let '(z0, w1) := fast_two_sum b0 v in
                  z0 :: renorm two_sum_nonpos (w1 :: es) (S k'')
              end
          end
      end
  end.

(* One lane of the product (upward_k.py: mul_k_lead): the leading product and the network. *)
Definition mul_k_lead (P Q : list float) : float * list float :=
  match length P with
  | O => (pzero, [])
  | S O =>
      let p := mul_ru (nth 0 P pzero) (nth 0 Q pzero) in
      (p, [p])
  | S (S k2) =>
      let p := mterm P Q 0 0 in
      let '(ts, carries) := levels P Q (S (S k2)) 1 k2 [] in
      let tlast := rusum_left (chain P Q (S (S k2)) :: lerrs P Q (S k2) ++ carries) in
      (p, renorm_mul (p :: ts ++ [tlast]) (S (S k2)))
  end.

(* One candidate lane of a product: the network, the per-lane guard and the clamp; and whether its
   leading product is not below Omega in magnitude (or a NaN) (upward_k.py: _product, _big). *)
Definition product_lane (P Q : list float) : bool * list float :=
  let '(p, z) := mul_k_lead P Q in
  (negb (flt (fabs p) cmax), clamp (guard z)).

(* The lexicographic maximum of two lists (upward_k.py: lexmax): a > b at the first limb where
   they differ; equal lists give b. *)
Fixpoint lex_gt (a b : list float) : bool :=
  match a, b with
  | [x], [y] => flt y x
  | x :: a', y :: b' => orb (flt y x) (andb (feq x y) (lex_gt a' b'))
  | _, _ => false
  end.

Definition lexmax (a b : list float) : list float :=
  let g := lex_gt a b in
  map (fun xy => if g then fst xy else snd xy) (combine a b).

(** * The kernels of the product (upward_k.py: kernel_mul, kernel_sqr, kernel_mul_special,
    kernel_mul_num) *)
(* The guard of the two lanes of a product (upward_k.py: guard with both). *)
Definition guard2 (zu zn : list float) : list float * list float :=
  let okall := andb (test zu) (test zn) in
  (if okall then zu else guard zu, if okall then zn else guard zn).

(* One candidate (upward_k.py: _product, _big): mul_k_lead on both lanes, the guard, the clamp; and
   whether a lane's leading product is not below Omega in magnitude (or a NaN). *)
Definition product2 (PU PN QU QN : list float) : bool * (list float * list float) :=
  let '(pu, zu) := mul_k_lead PU QU in
  let '(pn, zn) := mul_k_lead PN QN in
  let big := orb (negb (flt (fabs pu) cmax)) (negb (flt (fabs pn) cmax)) in
  let '(gu, gn) := guard2 zu zn in
  (big, (clamp gu, clamp gn)).

(* The slow path: the product of two-limb intervals of the heads, padded with +0
   (upward_mul_special_4 at four limbs). In C++ never inlined (@cold). *)
Definition mul_special_k (k : nat) (xu0 xn0 yu0 yn0 : float) : list float * list float :=
  let negyu := fneg yu0 in
  let negyn := fneg yn0 in
  let q1u := mul_ru xu0 yu0 in
  let q1n := mul_ru xn0 yu0 in
  let q2u := mul_ru xn0 yn0 in
  let q2n := mul_ru xu0 yn0 in
  let q3u := mul_ru xn0 negyu in
  let q3n := mul_ru xu0 negyu in
  let q4u := mul_ru xu0 negyn in
  let q4n := mul_ru xn0 negyn in
  let m1u := if unord q1u q1u then pzero else q1u in
  let m1n := if unord q1n q1n then pzero else q1n in
  let m4u := max_nl q4u (max_nl q3u (max_nl q2u m1u)) in
  let m4n := max_nl q4n (max_nl q3n (max_nl q2n m1n)) in
  ((if unord xu0 yu0 then cnan else m4u) :: repeat pzero (Nat.pred k),
   (if unord xn0 yn0 then cnan else m4n) :: repeat pzero (Nat.pred k)).

(* x * y: the case table on the heads' signs, one candidate, or two and their lexicographic
   maximum where both operands contain 0 inside, or the slow path. *)
Definition upward_mul_k (XU XN YU YN : list float) : list float * list float :=
  let k := length XU in
  let bx := le0 (hd pzero XU) in
  let ax := le0 (hd pzero XN) in
  let dy := le0 (hd pzero YU) in
  let cy := le0 (hd pzero YN) in
  let nax := negb ax in
  let xneg := andb bx nax in
  let nbx := negb bx in
  let xz := andb nax nbx in
  let ncy := negb cy in
  let yneg := andb dy ncy in
  let ndy := negb dy in
  let yz := andb ncy ndy in
  let pa := if ax then XU else XN in
  let pbu := if yneg then XN else pa in
  let pbn := if yneg then XU else pa in
  let PU := if cy then XU else pbu in
  let PN := if cy then XN else pbn in
  let qa := if cy then YU else YN in
  let qbu := if xneg then YN else qa in
  let qbn := if xneg then YU else qa in
  let qcu := if ax then YU else qbu in
  let qcn := if ax then YN else qbn in
  let sa := orb (andb ax cy) (andb xneg yneg) in
  let sb := orb (andb ax yneg) (andb xneg cy) in
  let qdu := if sb then map fneg qcu else qcu in
  let QU := if sa then qcu else qdu in
  let QN := if sa then map fneg qcn else qcn in
  let '(fbig, (fu, fn)) := product2 PU PN QU QN in
  let zz := andb xz yz in
  let ok := andb (negb zz) (negb fbig) in
  let '(kbig, (ku, kn)) := product2 XN XN YN YU in
  let '(hbig, (hu, hn)) := product2 XU XU YU YN in
  let okz := andb zz (negb (orb kbig hbig)) in
  let '(su, sn) := mul_special_k k (hd pzero XU) (hd pzero XN) (hd pzero YU) (hd pzero YN) in
  let tu := if okz then lexmax ku hu else su in
  let tn := if okz then lexmax kn hn else sn in
  (if ok then fu else tu, if ok then fn else tn).

(* x * x: M the greater of the two bounds, m the other where x has one sign (0 otherwise);
   P = (M, m), Q = (M, -m). *)
Definition upward_sqr_k (XU XN : list float) : list float * list float :=
  let k := length XU in
  let bz := le0 (hd pzero XU) in
  let az := le0 (hd pzero XN) in
  let shn := if az then XN else XU in
  let keep := orb az bz in
  let khn := if keep then shn else repeat pzero k in
  let PU := lexmax XU XN in
  let '(fbig, (fu, fn)) := product2 PU khn PU (map fneg khn) in
  let '(su, sn) := mul_special_k k (hd pzero XU) (hd pzero XN) (hd pzero XU) (hd pzero XN) in
  (if negb fbig then fu else su, if negb fbig then fn else sn).

(* x * t (upward_k.py: kernel_mul_num, with actual +0 limbs): the product of P, x with its lanes
   exchanged where t < 0, by Q = (|t|, +0, ..., +0) in both lanes; the slow path with the interval
   of t (t, -t, a -0 made +0; t infinite or a NaN: the whole line) where the candidate is big,
   which it is also for t infinite or a NaN (proved: GenMulKernel.upward_mul_num_k_correct). *)
Definition upward_mul_num_k (XU XN : list float) (t : float) : list float * list float :=
  let k := length XU in
  let tneg := flt t pzero in
  let PU := if tneg then XN else XU in
  let PN := if tneg then XU else XN in
  let ta := fabs t in
  let ft := flt ta pinf in
  let tz := feq t pzero in
  let mt := if tz then pzero else fneg t in
  let tu := if ft then t else pinf in
  let tn := if ft then mt else pinf in
  let Q := ta :: repeat pzero (Nat.pred k) in
  let '(fbig, (fu, fn)) := product2 PU PN Q Q in
  let '(su, sn) := mul_special_k k (hd pzero XU) (hd pzero XN) tu tn in
  (if negb fbig then fu else su, if negb fbig then fn else sn).

End GenDefs.
