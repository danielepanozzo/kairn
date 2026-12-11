(* The comparisons of the generic model with the shipped one (GenCheck4.v, GenCheckMul.v and
   GenCheckNear.v run them). Does the generic model (UpwardKModel.v) at k = 4 compute what the
   shipped four-limb model (proofs/gen/Upward4Model.v, printed from the listings) computes? And
   at k = 2, what the shipped two-limb model computes? Not a proof: both models evaluated inside
   Rocq (vm_compute) on pseudo-random operands of a small format (4 bits, emax 8): either every
   limb drawn on its own (NaN, infinities, zeros of both signs, finite numbers that overflow now
   and then: operands mostly not states, every branch of the guard taken) or expansions near the
   canonical ones (gen_near). The NaN functions return one NaN, min_nl and max_nl are the
   comparisons, le0 is le with +0; two results agree when their limbs are the same IEEE numbers
   (any NaN equal to any NaN). experiments/upward-generic/README.md, question 1, gives the
   counts. *)
From Stdlib Require Import ZArith List Bool.
From Flocq Require Import Core Binary.
From Kairn Require IeeeOperations IeeeUpwardOperations.
From Kairn.Gen Require Upward4Model Upward2Model.
From Kairn.Gen Require UpwardKModel.
Import ListNotations.

Definition prec : Z := 4.
Definition emax : Z := 8.
#[local] Instance hp : Prec_gt_0 prec := eq_refl.
#[local] Instance he : BinarySingleNaN.Prec_lt_emax prec emax := eq_refl.

Notation float := (binary_float prec emax).
Definition qnan : {x : float | is_nan prec emax x = true} := exist _ (@B754_nan prec emax false 1 eq_refl) eq_refl.
Definition np (_ _ : float) := qnan.
Definition n1 (_ : float) := qnan.
Definition mn (a b : float) : float := if IeeeOperations.lt prec emax b a then b else a.
Definition mx (a b : float) : float := if IeeeOperations.lt prec emax a b then b else a.

Definition beqf (a b : float) : bool :=
  match a, b with
  | B754_zero _ _ s, B754_zero _ _ s' => Bool.eqb s s'
  | B754_infinity _ _ s, B754_infinity _ _ s' => Bool.eqb s s'
  | B754_nan _ _ _ _ _, B754_nan _ _ _ _ _ => true
  | B754_finite _ _ s m e _, B754_finite _ _ s' m' e' _ => Bool.eqb s s' && Pos.eqb m m' && Z.eqb e e'
  | _, _ => false
  end.
Fixpoint beql (a b : list float) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => beqf x y && beql a' b'
  | _, _ => false
  end.

Definition next (s : Z) : Z := Z.modulo (s * 1103515245 + 12345) 2147483648.
Definition draw (s : Z) (n : Z) : Z := Z.modulo (Z.div s 65536) n.

Definition gen_float (s : Z) : float * Z :=
  let s1 := next s in let s2 := next s1 in let s3 := next s2 in let s4 := next s3 in
  let r := draw s1 64 in
  let m := draw s2 32 in
  let e := (draw s3 14 - 9)%Z in
  let sg := Z.eqb (draw s4 2) 1 in
  let f :=
    if Z.eqb r 0 then @B754_nan prec emax false 1 eq_refl
    else if Z.eqb r 1 then @B754_infinity prec emax false
    else if Z.eqb r 2 then @B754_infinity prec emax true
    else if Z.eqb r 3 then @B754_zero prec emax true
    else if Z.ltb r 6 then @B754_zero prec emax false
    else binary_normalize prec emax hp he BinarySingleNaN.mode_NE (if sg then (- m)%Z else m) e false in
  (f, s4).

Fixpoint gen_n (n : nat) (s : Z) : list float * Z :=
  match n with
  | O => ([], s)
  | S n' => let '(f, s') := gen_float s in let '(l, s'') := gen_n n' s' in (f :: l, s'')
  end.

(* Operands near the canonical ones, so that the guard's test passes often: an expansion of
   `len` limbs is a finite head m 2^e (m of 4 bits) and later limbs each +0 (one in four) or
   -m' 2^e' with m' < 16 and e' at least 4 below the exponent of the limb before, so below the
   gap of the limb before. `count` such expansions, one after the other. *)
Fixpoint gen_tail (n : nat) (s e : Z) : list float * Z :=
  match n with
  | O => ([], s)
  | S n' =>
    let s1 := next s in let s2 := next s1 in let s3 := next s2 in
    let e' := (e - 4 - draw s3 3)%Z in
    let f := if Z.eqb (draw s1 4) 0 then @B754_zero prec emax false
             else binary_normalize prec emax hp he BinarySingleNaN.mode_NE (- (1 + draw s2 15))%Z e' false in
    let '(l, s4) := gen_tail n' s3 e' in (f :: l, s4)
  end.

Definition gen_exp (len : nat) (s : Z) : list float * Z :=
  let s1 := next s in let s2 := next s1 in let s3 := next s2 in
  let m := (8 + draw s1 8)%Z in
  let e := (draw s2 10 - 8)%Z in
  let h := binary_normalize prec emax hp he BinarySingleNaN.mode_NE
             (if Z.eqb (draw s3 2) 1 then (- m)%Z else m) e false in
  let '(t, s4) := gen_tail (Nat.pred len) s3 (e + 3)%Z in (h :: t, s4).

Fixpoint gen_near (count len : nat) (s : Z) : list float * Z :=
  match count with
  | O => ([], s)
  | S c' => let '(l, s') := gen_exp len s in let '(r, s'') := gen_near c' len s' in (l ++ r, s'')
  end.

Definition t8 (z : float * float * float * float * float * float * float * float) : list float * list float :=
  let '(a0, a1, a2, a3, b0, b1, b2, b3) := z in ([a0; a1; a2; a3], [b0; b1; b2; b3]).
Definition t4 (z : float * float * float * float) : list float * list float :=
  let '(a0, a1, b0, b1) := z in ([a0; a1], [b0; b1]).
Definition beqp (a b : list float * list float) : bool := beql (fst a) (fst b) && beql (snd a) (snd b).

Definition case_add4 (l : list float) : bool :=
  match l with
  | [xu0; xu1; xu2; xu3; xn0; xn1; xn2; xn3; yu0; yu1; yu2; yu3; yn0; yn1; yn2; yn3] =>
    beqp (t8 (Upward4Model.upward_add_4 prec emax np np n1 mn mx
                xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3))
         (UpwardKModel.upward_add_k prec emax np np n1 mn mx
                [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3] [yu0; yu1; yu2; yu3] [yn0; yn1; yn2; yn3])
  | _ => false
  end.

Definition case_sub4 (l : list float) : bool :=
  match l with
  | [xu0; xu1; xu2; xu3; xn0; xn1; xn2; xn3; yu0; yu1; yu2; yu3; yn0; yn1; yn2; yn3] =>
    beqp (t8 (Upward4Model.upward_sub_4 prec emax np np n1 mn mx
                xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3))
         (UpwardKModel.upward_sub_k prec emax np np n1 mn mx
                [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3] [yu0; yu1; yu2; yu3] [yn0; yn1; yn2; yn3])
  | _ => false
  end.

Definition case_add_num4 (l : list float) : bool :=
  match l with
  | [xu0; xu1; xu2; xu3; xn0; xn1; xn2; xn3; t] =>
    beqp (t8 (Upward4Model.upward_add_num_4 prec emax np np n1 n1 mn mx
                xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 t))
         (UpwardKModel.upward_add_num_k prec emax np np n1 n1 mn mx
                [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3] t)
  | _ => false
  end.

Definition case_add2 (l : list float) : bool :=
  match l with
  | [xu0; xu1; xn0; xn1; yu0; yu1; yn0; yn1] =>
    beqp (t4 (Upward2Model.upward_add_2 prec emax np np n1 mn mx xu0 xu1 xn0 xn1 yu0 yu1 yn0 yn1))
         (UpwardKModel.upward_add_k prec emax np np n1 mn mx [xu0; xu1] [xn0; xn1] [yu0; yu1] [yn0; yn1])
  | _ => false
  end.

Definition le0f (a : float) : bool := IeeeOperations.le prec emax a (IeeeOperations.pzero prec emax).

Definition case_mul4 (l : list float) : bool :=
  match l with
  | [xu0; xu1; xu2; xu3; xn0; xn1; xn2; xn3; yu0; yu1; yu2; yu3; yn0; yn1; yn2; yn3] =>
    beqp (t8 (Upward4Model.upward_mul_4 prec emax np np np (fun _ _ _ => qnan) n1 n1 qnan mn mx le0f
                xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3))
         (UpwardKModel.upward_mul_k prec emax np np np (fun _ _ _ => qnan) n1 n1 qnan mn mx le0f
                [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3] [yu0; yu1; yu2; yu3] [yn0; yn1; yn2; yn3])
  | _ => false
  end.

Definition case_sqr4 (l : list float) : bool :=
  match l with
  | [xu0; xu1; xu2; xu3; xn0; xn1; xn2; xn3] =>
    beqp (t8 (Upward4Model.upward_sqr_4 prec emax np np np (fun _ _ _ => qnan) n1 n1 qnan mn mx le0f
                xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3))
         (UpwardKModel.upward_sqr_k prec emax np np np (fun _ _ _ => qnan) n1 n1 qnan mn mx le0f
                [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3])
  | _ => false
  end.

Definition case_mul_num4 (l : list float) : bool :=
  match l with
  | [xu0; xu1; xu2; xu3; xn0; xn1; xn2; xn3; t] =>
    beqp (t8 (Upward4Model.upward_mul_num_4 prec emax np np np (fun _ _ _ => qnan) n1 n1 qnan mn mx
                xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 t))
         (UpwardKModel.upward_mul_num_k prec emax np np np (fun _ _ _ => qnan) n1 n1 qnan mn mx
                [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3] t)
  | _ => false
  end.

(* n cases drawn by gen: the number that disagree, and the first seed that does. *)
Fixpoint runw (gen : Z -> list float * Z) (case : list float -> bool) (n : nat) (s : Z) (bad : nat)
  (first : option Z) : nat * option Z :=
  match n with
  | O => (bad, first)
  | S n' =>
    let '(l, s') := gen s in
    if case l then runw gen case n' s' bad first
    else runw gen case n' s' (S bad) (match first with None => Some s | Some _ => first end)
  end.

(* Every limb drawn on its own. *)
Definition run (case : list float -> bool) (size : nat) (n : nat) (s : Z) (bad : nat) (first : option Z) :=
  runw (gen_n size) case n s bad first.

(* `count` expansions of `len` limbs near the canonical ones (and a number t drawn on its own,
   with_t). *)
Definition run_near (case : list float -> bool) (count len : nat) (n : nat) (s : Z) :=
  runw (gen_near count len) case n s 0 None.
Definition run_near_t (case : list float -> bool) (count len : nat) (n : nat) (s : Z) :=
  runw (fun s => let '(l, s') := gen_near count len s in let '(t, s'') := gen_float s' in (l ++ [t], s''))
    case n s 0 None.

(* How many of n near-canonical cases of the sum take the fast path (both lanes' tests pass
   before the guard): the near-canonical draw must exercise it. *)
Definition fast_path_add4 (l : list float) : bool :=
  match l with
  | [xu0; xu1; xu2; xu3; xn0; xn1; xn2; xn3; yu0; yu1; yu2; yu3; yn0; yn1; yn2; yn3] =>
    let zu := snd (UpwardKModel.add_k_heads prec emax np np n1 mn mx [xu0; xu1; xu2; xu3] [yu0; yu1; yu2; yu3]) in
    let zn := snd (UpwardKModel.add_k_heads prec emax np np n1 mn mx [xn0; xn1; xn2; xn3] [yn0; yn1; yn2; yn3]) in
    negb (UpwardKModel.test prec emax np zu && UpwardKModel.test prec emax np zn)
  | _ => false
  end.

