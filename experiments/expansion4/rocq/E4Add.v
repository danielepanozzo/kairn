(* EXPERIMENT (experiments/expansion4/README.md, "The proof route"): not part of the library's proofs.

   The four-limb sum of rounding to nearest (cpp/nets4.hpp, add44: the network of Zhang and Aiken,
   MultiFloats.jl mfadd / FPANVerifier add444, MIT) as a program of E4Net.v, its statement in the form
   of the two-limb statements (proofs/gen/Statements.v, add_2_2_spec), and the reduction of that
   statement to three obligations:
     O1  every Fast2Sum gate meets an exactness condition (pre),
     O2  the four dropped rounding errors together are at most c u^4 |x + y|,
     O3  the result is normalized.
   Proved here (no axiom but Fast2Sum_mag_exact of E4Net.v, which O1's last case uses): the value of
   the result plus the dropped errors is exactly x + y under O1 (add_4_4_value), and the statement
   follows from O1, O2, O3 (add_4_4_correct_from). The obligations are stated at the end, ADMITTED. *)
From Stdlib Require Import Reals ZArith Lia Lra List.
From Flocq Require Import Core.
From Kairn.Gen Require Import Model Statements.
From Kairn Require Import Format EFT.
From E4 Require Import E4Net.
Import ListNotations.
Open Scope R_scope.

(* Registers: a b c d e f g h = 0 .. 7, initially x0 y0 x1 y1 x2 y2 x3 y3. Gate for gate the network
   of add44 in cpp/nets4.hpp (13 TwoSum, 14 Fast2Sum, 4 sums whose error is dropped). *)
Definition add44_gates : list gate :=
  [TS 0 1; TS 2 3; TS 4 5; TS 6 7; FS 0 2; PL 1 7; TS 3 4; TS 5 6; TS 1 6; FS 2 3; TS 4 5;
   FS 0 2; FS 3 4; TS 1 3; FS 2 6; PL 4 5; TS 1 2; TS 3 4; FS 0 1; TS 2 3; PL 4 6; FS 1 2;
   TS 3 4; FS 0 1; FS 2 3; FS 1 2; PL 3 4; FS 0 1; FS 2 3; FS 1 2; FS 2 3].

Definition add44_init (x0 x1 x2 x3 y0 y1 y2 y3 : R) : list R * R :=
  ([x0; y0; x1; y1; x2; y2; x3; y3], 0).

Section Add44.
Variable emin prec : Z.

Definition add44_run (x0 x1 x2 x3 y0 y1 y2 y3 : R) : list R * R :=
  run emin prec add44_gates (add44_init x0 x1 x2 x3 y0 y1 y2 y3).

Definition add_4_4 (x0 x1 x2 x3 y0 y1 y2 y3 : R) : R * R * R * R :=
  let r := fst (add44_run x0 x1 x2 x3 y0 y1 y2 y3) in (get r 0, get r 1, get r 2, get r 3).

(* The sum of the rounding errors that the network drops. *)
Definition add_4_4_dropped (x0 x1 x2 x3 y0 y1 y2 y3 : R) : R :=
  snd (add44_run x0 x1 x2 x3 y0 y1 y2 y3).

End Add44.

(* The invariant of four limbs, the two-limb one extended (proofs/gen/Statements.v, normalized_2). *)
Definition normalized_4 (emin prec : Z) (x0 x1 x2 x3 : R) : Prop :=
  fmt emin prec x0 /\ fmt emin prec x1 /\ fmt emin prec x2 /\ fmt emin prec x3 /\
  x0 = RN emin prec (x0 + x1) /\ x1 = RN emin prec (x1 + x2) /\ x2 = RN emin prec (x2 + x3).

(* The statement, in the form of add_2_2_spec: from precision pmin, constant c (a function of the
   precision, as 3 / (1 - 4u) is at two limbs). *)
Definition add_4_4_spec (pmin : Z) (c : Z -> R) : Prop :=
  forall emin prec : Z, (pmin <= prec)%Z ->
  forall x0 x1 x2 x3 y0 y1 y2 y3 : R,
  normalized_4 emin prec x0 x1 x2 x3 ->
  normalized_4 emin prec y0 y1 y2 y3 ->
  let '(z0, z1, z2, z3) := add_4_4 emin prec x0 x1 x2 x3 y0 y1 y2 y3 in
  normalized_4 emin prec z0 z1 z2 z3 /\
  Rabs ((z0 + z1 + z2 + z3) - ((x0 + x1 + x2 + x3) + (y0 + y1 + y2 + y3)))
    <= c prec * u prec ^ 4 * Rabs ((x0 + x1 + x2 + x3) + (y0 + y1 + y2 + y3)).

(** * The registers e f g h end at zero *)

Lemma run_firstn_skipn : forall emin prec k gs s,
  run emin prec gs s = run emin prec (skipn k gs) (run emin prec (firstn k gs) s).
Proof. intros. rewrite <- run_app. now rewrite firstn_skipn. Qed.

Lemma run_length : forall emin prec gs s, length (fst (run emin prec gs s)) = length (fst s).
Proof.
induction gs as [|g t IH]; intros s; cbn [run]; auto. rewrite IH. apply step_length.
Qed.

Lemma firstn_S_nth : forall (gs : list gate) n g, nth_error gs n = Some g -> firstn (S n) gs = firstn n gs ++ [g].
Proof.
induction gs as [|h t IH]; intros [|m] g H; cbn in H |- *; try discriminate.
- now injection H as ->.
- f_equal. now apply IH.
Qed.

(* The last write of register k is PL i k at position n (gates 0 .. n-1 before it). *)
Lemma last_write_zero : forall emin prec gs n i k s,
  nth_error gs n = Some (PL i k) -> i <> k -> (k < length (fst s))%nat ->
  forallb (fun g => negb (writes g k)) (skipn (S n) gs) = true ->
  get (fst (run emin prec gs s)) k = 0.
Proof.
intros emin prec gs n i k s Hn Hik Hk Hw.
rewrite (run_firstn_skipn emin prec (S n) gs s).
rewrite run_get_other by exact Hw.
rewrite (firstn_S_nth gs n _ Hn), run_app. cbn [run].
apply step_PL_zero; auto. now rewrite run_length.
Qed.

Section Value.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Hypothesis Hp : (2 <= prec)%Z.

Lemma add44_tail_zero : forall x0 x1 x2 x3 y0 y1 y2 y3,
  let r := fst (add44_run emin prec x0 x1 x2 x3 y0 y1 y2 y3) in
  get r 4 = 0 /\ get r 5 = 0 /\ get r 6 = 0 /\ get r 7 = 0.
Proof.
intros. unfold r, add44_run.
split; [|split; [|split]].
- apply (last_write_zero emin prec add44_gates 26 3 4); cbn; try reflexivity; lia.
- apply (last_write_zero emin prec add44_gates 15 4 5); cbn; try reflexivity; lia.
- apply (last_write_zero emin prec add44_gates 20 4 6); cbn; try reflexivity; lia.
- apply (last_write_zero emin prec add44_gates 5 1 7); cbn; try reflexivity; lia.
Qed.

Lemma add44_wf : forall s : list R * R, length (fst s) = 8%nat -> Forall (gate_wf (length (fst s))) add44_gates.
Proof.
intros s H. rewrite H. unfold add44_gates.
repeat constructor; lia.
Qed.

(* Under O1, the result plus the dropped errors is exactly x + y. *)
Theorem add_4_4_value : forall x0 x1 x2 x3 y0 y1 y2 y3,
  Forall (fmt emin prec) [x0; y0; x1; y1; x2; y2; x3; y3] ->
  pre emin prec add44_gates (add44_init x0 x1 x2 x3 y0 y1 y2 y3) ->
  let '(z0, z1, z2, z3) := add_4_4 emin prec x0 x1 x2 x3 y0 y1 y2 y3 in
  z0 + z1 + z2 + z3 + add_4_4_dropped emin prec x0 x1 x2 x3 y0 y1 y2 y3
    = (x0 + x1 + x2 + x3) + (y0 + y1 + y2 + y3).
Proof.
intros x0 x1 x2 x3 y0 y1 y2 y3 Hf Hpre.
unfold add_4_4, add_4_4_dropped.
generalize (run_value emin prec Hp add44_gates (add44_init x0 x1 x2 x3 y0 y1 y2 y3)
              (add44_wf (add44_init x0 x1 x2 x3 y0 y1 y2 y3) eq_refl) Hf Hpre).
clear Hf Hpre.  (* else cbn below runs the network symbolically *)
generalize (add44_tail_zero x0 x1 x2 x3 y0 y1 y2 y3).
generalize (run_length emin prec add44_gates (add44_init x0 x1 x2 x3 y0 y1 y2 y3)).
unfold add44_run.
destruct (run emin prec add44_gates (add44_init x0 x1 x2 x3 y0 y1 y2 y3)) as [r d].
cbn [fst snd add44_init length].
intros Hl [H4 [H5 [H6 H7]]] Hv.
do 8 (destruct r as [|? r]; cbn in Hl; try discriminate).
destruct r; cbn in Hl; try discriminate.
unfold get in H4, H5, H6, H7 |- *. cbn [nth lsum fst snd] in H4, H5, H6, H7, Hv |- *. lra.
Qed.

End Value.

(** * The statement from the three obligations *)

Theorem add_4_4_correct_from : forall (pmin : Z) (c : Z -> R),
  (2 <= pmin)%Z ->
  (* O1 *)
  (forall emin prec, (pmin <= prec)%Z -> forall x0 x1 x2 x3 y0 y1 y2 y3,
     normalized_4 emin prec x0 x1 x2 x3 -> normalized_4 emin prec y0 y1 y2 y3 ->
     pre emin prec add44_gates (add44_init x0 x1 x2 x3 y0 y1 y2 y3)) ->
  (* O2 *)
  (forall emin prec, (pmin <= prec)%Z -> forall x0 x1 x2 x3 y0 y1 y2 y3,
     normalized_4 emin prec x0 x1 x2 x3 -> normalized_4 emin prec y0 y1 y2 y3 ->
     Rabs (add_4_4_dropped emin prec x0 x1 x2 x3 y0 y1 y2 y3)
       <= c prec * u prec ^ 4 * Rabs ((x0 + x1 + x2 + x3) + (y0 + y1 + y2 + y3))) ->
  (* O3 *)
  (forall emin prec, (pmin <= prec)%Z -> forall x0 x1 x2 x3 y0 y1 y2 y3,
     normalized_4 emin prec x0 x1 x2 x3 -> normalized_4 emin prec y0 y1 y2 y3 ->
     let '(z0, z1, z2, z3) := add_4_4 emin prec x0 x1 x2 x3 y0 y1 y2 y3 in
     normalized_4 emin prec z0 z1 z2 z3) ->
  add_4_4_spec pmin c.
Proof.
intros pmin c Hpm O1 O2 O3 emin prec Hprec x0 x1 x2 x3 y0 y1 y2 y3 Hx Hy.
assert (Hp : (2 <= prec)%Z) by lia.
assert (Hg : Prec_gt_0 prec) by (unfold Prec_gt_0; lia).
generalize (add_4_4_value emin prec Hp x0 x1 x2 x3 y0 y1 y2 y3).
generalize (O2 emin prec Hprec x0 x1 x2 x3 y0 y1 y2 y3 Hx Hy).
generalize (O3 emin prec Hprec x0 x1 x2 x3 y0 y1 y2 y3 Hx Hy).
destruct (add_4_4 emin prec x0 x1 x2 x3 y0 y1 y2 y3) as [[[z0 z1] z2] z3].
intros Hn Hd Hv. split; [exact Hn|].
pose proof (O1 emin prec Hprec x0 x1 x2 x3 y0 y1 y2 y3 Hx Hy) as P1.
destruct Hx as [F0 [F1 [F2 [F3 _]]]]. destruct Hy as [G0 [G1 [G2 [G3 _]]]].
specialize (Hv (ltac:(repeat constructor; assumption)) P1).
replace (z0 + z1 + z2 + z3 - (x0 + x1 + x2 + x3 + (y0 + y1 + y2 + y3)))
  with (- add_4_4_dropped emin prec x0 x1 x2 x3 y0 y1 y2 y3) by lra.
now rewrite Rabs_Ropp.
Qed.

(** * The three obligations: ADMITTED (conjectures of the experiment; README, "The proof route")

   Evidence, not proof: exhaustive runs of the window model at 2 to 4 bits and random runs to 12 bits
   (results/exh), random and adversarial runs in binary32 and binary64 (results/hw). The instrumented
   run (exh4 gates) shows that the Fast2Sum gates 1, 2, 3, 4 and 6 of the network do meet operands with
   |b| > |a|: the condition |b| <= |a| of EFT.v is not enough, the exponent condition is needed
   (Fast2Sum_mag_exact). The constant 8 is the published leading-order one, taken here for every
   precision from 3 on; the largest ratio seen is 1.47. *)

Lemma add_4_4_O1 : forall emin prec, (3 <= prec)%Z -> forall x0 x1 x2 x3 y0 y1 y2 y3,
  normalized_4 emin prec x0 x1 x2 x3 -> normalized_4 emin prec y0 y1 y2 y3 ->
  pre emin prec add44_gates (add44_init x0 x1 x2 x3 y0 y1 y2 y3).
Admitted.

Lemma add_4_4_O2 : forall emin prec, (3 <= prec)%Z -> forall x0 x1 x2 x3 y0 y1 y2 y3,
  normalized_4 emin prec x0 x1 x2 x3 -> normalized_4 emin prec y0 y1 y2 y3 ->
  Rabs (add_4_4_dropped emin prec x0 x1 x2 x3 y0 y1 y2 y3)
    <= 8 * u prec ^ 4 * Rabs ((x0 + x1 + x2 + x3) + (y0 + y1 + y2 + y3)).
Admitted.

Lemma add_4_4_O3 : forall emin prec, (3 <= prec)%Z -> forall x0 x1 x2 x3 y0 y1 y2 y3,
  normalized_4 emin prec x0 x1 x2 x3 -> normalized_4 emin prec y0 y1 y2 y3 ->
  let '(z0, z1, z2, z3) := add_4_4 emin prec x0 x1 x2 x3 y0 y1 y2 y3 in
  normalized_4 emin prec z0 z1 z2 z3.
Admitted.

Theorem add_4_4_correct : add_4_4_spec 3 (fun _ => 8).
Proof.
apply add_4_4_correct_from; [lia | exact add_4_4_O1 | exact add_4_4_O2 | exact add_4_4_O3].
Qed.
