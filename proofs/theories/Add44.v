(* The sum add_4_4 and the difference sub_4_4 of four-limb numbers (gen/kernels/add_4_4.kernel,
   gen/kernels/sub_4_4.kernel): the theorems of the generated statements add_4_4_spec and
   sub_4_4_spec (proofs/gen/Statements.v), from precision 18, with the constant 16 / (1 - 2u).

   The proof is in Add44Top.v, on the network of the sum as a list of gates (Add44Value.v,
   add44_gates, run by Add44Net.v). Here the generated model of the kernel, Model.add_4_4 (a chain
   of calls of two_sum, fast_two_sum and rounded sums, written by the generator from the kernel
   file), is shown to compute what that network computes (add_4_4_grun, by the symbolic run
   net_link of NetProg.v, which names the results of each call and never writes a value out in
   terms of the inputs; and run_grun, for the network's run itself). The network is thus tied to
   the kernel description by a proof, not by a transcription compared by testing. *)
From Stdlib Require Import Reals ZArith List Lia Lra.
From Flocq Require Import Core.
From Kairn.Gen Require Import Model Statements.
From Kairn Require Import Format NetProg Add44Net Add44Value Add44Top.
Import ListNotations.
Open Scope R_scope.

(* The four output limbs: registers 0 to 3 of the network. *)
Definition outs {T} (d0 : T) (r : list T) : T * T * T * T := (nth 0 r d0, nth 1 r d0, nth 2 r d0, nth 3 r d0).

(* The registers at the start: x0 y0 x1 y1 x2 y2 x3 y3 (Add44Value.v, add44_init). *)
Definition regs0 {T} (x0 x1 x2 x3 y0 y1 y2 y3 : T) : list T := [x0; y0; x1; y1; x2; y2; x3; y3].

(** * The generated model is the network *)

Section Real.
Variables emin prec : Z.
Variable choice : Z -> bool.

Notation rnd := (round radix2 (FLT_exp emin prec) (Znearest choice)).

(* The generated chain of calls computes the network's registers. *)
Lemma add_4_4_grun : forall x0 x1 x2 x3 y0 y1 y2 y3,
  Model.add_4_4 emin prec choice x0 x1 x2 x3 y0 y1 y2 y3 =
  outs 0 (grun 0 (fun a b => rnd (a + b)) (Model.two_sum emin prec choice)
             (Model.fast_two_sum emin prec choice) add44_gates (regs0 x0 x1 x2 x3 y0 y1 y2 y3)).
Proof.
intros. unfold Model.add_4_4, add44_gates, regs0. net_link. reflexivity.
Qed.

End Real.

Lemma setn_setl : forall r i v, setn r i v = setl r i v.
Proof. induction r as [|h t IH]; intros [|i] v; simpl; auto. now rewrite IH. Qed.

(* A gate of Add44Net.v (rounding to nearest, ties to even) changes the registers as gstep. *)
Lemma step_gstep : forall emin prec g (s : list R * R),
  fst (Add44Net.step emin prec g s) =
  gstep 0 (fun a b => round radix2 (FLT_exp emin prec) (Znearest tie_even) (a + b))
        (Model.two_sum emin prec tie_even) (Model.fast_two_sum emin prec tie_even) g (fst s).
Proof.
intros emin prec [i j|i j|i j] [r d]; cbn [Add44Net.step gstep fst]; unfold get; now rewrite !setn_setl.
Qed.

(* The run of Add44Net.v keeps the same registers as grun. *)
Lemma run_grun : forall emin prec gs r d,
  fst (Add44Net.run emin prec gs (r, d)) =
  grun 0 (fun a b => round radix2 (FLT_exp emin prec) (Znearest tie_even) (a + b))
       (Model.two_sum emin prec tie_even) (Model.fast_two_sum emin prec tie_even) gs r.
Proof.
intros emin prec gs. induction gs as [|g t IH]; intros r d; [reflexivity|].
cbn [Add44Net.run grun].
generalize (step_gstep emin prec g (r, d)). cbn [fst]. intros E.
destruct (Add44Net.step emin prec g (r, d)) as [r' d'] eqn:S. cbn [fst] in E. subst r'. apply IH.
Qed.

Lemma add_4_4_network : forall emin prec x0 x1 x2 x3 y0 y1 y2 y3,
  Model.add_4_4 emin prec tie_even x0 x1 x2 x3 y0 y1 y2 y3 =
  Add44Value.add_4_4 emin prec x0 x1 x2 x3 y0 y1 y2 y3.
Proof.
intros. rewrite add_4_4_grun. unfold Add44Value.add_4_4, add44_run, add44_init.
rewrite run_grun. unfold outs, regs0, get. cbv zeta. reflexivity.
Qed.

(** * The theorems of the generated statements *)

Theorem add_4_4_correct : Statements.add_4_4_spec.
Proof.
intros emin prec Hp x0 x1 x2 x3 y0 y1 y2 y3 Hx Hy.
rewrite add_4_4_network. exact (add_4_4_proved emin prec Hp x0 x1 x2 x3 y0 y1 y2 y3 Hx Hy).
Qed.

Theorem sub_4_4_correct : Statements.sub_4_4_spec.
Proof.
intros emin prec Hp x0 x1 x2 x3 y0 y1 y2 y3 Hx Hy.
assert (E : Model.sub_4_4 emin prec tie_even x0 x1 x2 x3 y0 y1 y2 y3 =
            Add44Top.sub_4_4 emin prec x0 x1 x2 x3 y0 y1 y2 y3).
{ unfold Model.sub_4_4, Add44Top.sub_4_4. cbv zeta. rewrite add_4_4_network.
  now destruct (Add44Value.add_4_4 emin prec x0 x1 x2 x3 (- y0) (- y1) (- y2) (- y3))
    as [[[z0 z1] z2] z3]. }
rewrite E. exact (sub_4_4_proved emin prec Hp x0 x1 x2 x3 y0 y1 y2 y3 Hx Hy).
Qed.
