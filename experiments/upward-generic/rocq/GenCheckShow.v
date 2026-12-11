(* The first disagreement of each comparison that has one (README.md, question 1): the operands
   and the two results, as Flocq numbers (B754_finite sign mantissa exponent). *)
From Stdlib Require Import ZArith List.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Upward4Model Upward2Model.
From Kairn.Gen Require UpwardKModel.
From UG Require Import GenCheckBase.
Import ListNotations.
#[local] Existing Instances hp he.

Definition show_add_num4 (s : Z) :=
  match fst (gen_n 9 s) with
  | [xu0; xu1; xu2; xu3; xn0; xn1; xn2; xn3; t] as l =>
    (l, t8 (Upward4Model.upward_add_num_4 prec emax np np n1 n1 mn mx xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 t),
     UpwardKModel.upward_add_num_k prec emax np np n1 n1 mn mx [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3] t)
  | l => (l, ([], []), ([], []))
  end.

Definition show_add2 (s : Z) :=
  match fst (gen_n 8 s) with
  | [xu0; xu1; xn0; xn1; yu0; yu1; yn0; yn1] as l =>
    (l, t4 (Upward2Model.upward_add_2 prec emax np np n1 mn mx xu0 xu1 xn0 xn1 yu0 yu1 yn0 yn1),
     UpwardKModel.upward_add_k prec emax np np n1 mn mx [xu0; xu1] [xn0; xn1] [yu0; yu1] [yn0; yn1])
  | l => (l, ([], []), ([], []))
  end.

Definition show_add2_near (s : Z) :=
  match fst (gen_near 4 2 s) with
  | [xu0; xu1; xn0; xn1; yu0; yu1; yn0; yn1] as l =>
    (l, t4 (Upward2Model.upward_add_2 prec emax np np n1 mn mx xu0 xu1 xn0 xn1 yu0 yu1 yn0 yn1),
     UpwardKModel.upward_add_k prec emax np np n1 mn mx [xu0; xu1] [xn0; xn1] [yu0; yu1] [yn0; yn1])
  | l => (l, ([], []), ([], []))
  end.

(* B2R of each limb, to read the values. *)
Definition vals (l : list float) : list (Z * Z) :=
  map (fun f => match f with
                | B754_finite _ _ s m e _ => ((if s then - Zpos m else Zpos m)%Z, e)
                | _ => (0%Z, 0%Z)
                end) l.

Eval vm_compute in show_add_num4 967050983.
Eval vm_compute in show_add2 4.
Eval vm_compute in let '(l, a, b) := show_add2_near 1966956721 in
  (vals l, (vals (fst a), vals (snd a)), (vals (fst b), vals (snd b))).
