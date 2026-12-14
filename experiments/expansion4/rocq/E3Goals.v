(* EXPERIMENT (experiments/expansion4/README.md, step E3): the problems whose certificates are checked:
   the base clauses of the network followed by a negated goal. *)
From Stdlib Require Import ZArith List.
From E4 Require Import E3Dl E3Gen.
Import ListNotations.

Definition gate_ab (t : nat) : N * N :=
  match nth t add44_gates_o (KTS, 0%N, 0%N, 0%N) with (_, a, b, _) => (a, b) end.
Definition out_obj (i : nat) : N := getr add44_out i.

(* the Fast2Sum gate t (from 0) meets its exactness condition *)
Definition crit_prob (t : nat) : list atom * list (list Z) :=
  let (a, b) := gate_ab t in intern base_cls (crit_goal a b).
(* the result's limbs i and i + 1 are normalized *)
Definition o3_prob (i : nat) : list atom * list (list Z) :=
  intern base_cls (o3_goal (out_obj i) (out_obj (S i))).
(* the error of the sum t (from 0) whose error is dropped is at most 2^(M(z0) + k - 4p) *)
Definition o2r_prob (t : N) (k : Z) : list atom * list (list Z) :=
  intern base_cls (o2r_goal (oe t) (out_obj 0) k).
