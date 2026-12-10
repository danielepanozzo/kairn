(* The walk of a chain of ulet (Ulet.v). On a goal

     ulet a1 (fun x1 => ulet a2 (fun x2 => ... r')) = r -> G

   walk_ulet takes the statements off the chain one at a time (Ulet.ulet_peel): each becomes a
   variable named as the chain names it (x1, then x2, ...; a name already used gets a fresh
   variant) with its equation in the context, Ex1 : x1 = a1, Ex2 : x2 = a2, ..., and the goal
   becomes r' = r -> G with r' the chain's final value. The kernel checks each step against the
   chain as written (Ulet.v), so the cost of a walk grows with the chain as written, not with its
   size with every value inlined.

   How a kernel's proof uses it: put the generated function's result in the goal as
   K args = r -> G (by generalizing its result, or by revert of an equation), unfold the
   function there only (cbv beta delta [K]: no zeta, no other constant), then walk_ulet.
   Written in Ltac2 (to read the binder's name and to build the motive); callable from Ltac. *)
From Kairn Require Import Ulet.
From Ltac2 Require Import Ltac2.

(* One step: true when the goal was ulet a f = r -> G, false (and nothing done) otherwise. *)
Ltac2 ulet_step () : bool :=
  lazy_match! goal with
  | [ |- ulet ?a ?f = ?r -> ?g ] =>
      let base :=
        match Constr.Unsafe.kind f with
        | Constr.Unsafe.Lambda b _ =>
            match Constr.Binder.name b with Some id => id | None => @v end
        | _ => @v
        end in
      let x := Fresh.in_goal base in
      let ex := Fresh.in_goal (Option.get (Ident.of_string (String.app "E" (Ident.to_string x)))) in
      let motive := '(fun t => t = $r -> $g) in
      refine '(ulet_peel _ _ $a $f $motive _);
      Std.intros false [Std.IntroNaming (Std.IntroIdentifier x);
                        Std.IntroNaming (Std.IntroIdentifier ex)];
      ltac1:(cbv beta);
      true
  | [ |- _ ] => false
  end.

Ltac2 rec ulet_walk_all () : unit :=
  if ulet_step () then ulet_walk_all () else ().

Ltac walk_ulet := ltac2:(ulet_walk_all ()).

