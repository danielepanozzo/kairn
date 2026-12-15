(* add_4_4 and sub_4_4 in the IEEE model (proofs/gen/IeeeModel.v), for finite normalized operands.

   1. The programs. The generated chains of calls IeeeModel.add_4_4 and Model.add_4_4 compute the
      network add44_gates (Add44.v, add_4_4_grun, and add_4_4_grun_ieee below, by the symbolic run of
      NetProg.v), and the network's program, written by NetProg.compile, is the generated program
      IeeeModel.add_4_4_prog (checked by computation, add_compile). Hence the outputs of the chains
      of calls are the values of the program at positions 120, 126, 129 and 131 (add_4_4_runR,
      add_4_4_runB); likewise for sub_4_4, whose program starts with the four negations.

   2. Bridge (add_4_4_bridge). If the four output limbs are finite then every value of the program
      is finite and equal, as a real number, to that of the real model: every value is in the cone
      of one of the four outputs (checked by computation, add_covers), and IeeeBridge.run_sim
      relates the two models. Unlike the two-limb kernels, the cone of z0 alone does not cover the
      program: 13 values before z0 (error terms of TwoSum and Fast2Sum gates whose sum is used only
      by z1, z2, z3) and those after z0 are outside it, so the hypothesis is that all four output
      limbs are finite, not only z0.

   3. Correctness (add_4_4_values_correct). Hence, if the four output limbs are finite, the result
      is normalized and |z - (x + y)| <= 16/(1 - 2u) u^4 |x + y| (Add44.v, add_4_4_correct, from
      precision 18). An overflow inside the kernel never produces a result whose four limbs are
      finite and wrong.

   The statements, in the form of proofs/gen/IeeeStatements.v, are at the end of the file:
   add_4_4_ieee_bridge, add_4_4_ieee_correct, sub_4_4_ieee_bridge, sub_4_4_ieee_correct. *)
From Stdlib Require Import Reals ZArith List Arith Bool Lia Lra.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Model Statements IeeeStatements.
From Kairn Require Import Format Normalized Program IeeeBridge IeeeEFT IeeeVocabulary NetProg Add44Net Add44Value Add44.
From Kairn Require IeeeOperations Add44Top.
From Kairn.Gen Require IeeeModel.
Import ListNotations.
Open Scope R_scope.

(** * The programs *)

(* Where the registers x0 y0 x1 y1 x2 y2 x3 y3 of the network are among the inputs of the program,
   x0 x1 x2 x3 y0 y1 y2 y3 (for sub_4_4, y is replaced by its negation, at positions 8 to 11). *)
Definition add_m0 : list (option nat) := [Some 0; Some 4; Some 1; Some 5; Some 2; Some 6; Some 3; Some 7]%nat.
Definition sub_m0 : list (option nat) :=
  [Some 0; Some 8; Some 1; Some 9; Some 2; Some 10; Some 3; Some 11]%nat.

(* The network's program is the generated one; the output registers 0 to 3 are at 120, 126, 129,
   131 (124, 130, 133, 135 for sub_4_4, after the four negations). *)
Lemma add_compile :
  match compile add44_gates add_m0 8 with
  | Some (c, m) => c = IeeeModel.add_4_4_prog /\
      nth 0 m None = Some 120%nat /\ nth 1 m None = Some 126%nat /\
      nth 2 m None = Some 129%nat /\ nth 3 m None = Some 131%nat
  | None => False
  end.
Proof. vm_compute. repeat split. Qed.

Lemma sub_compile :
  match compile add44_gates sub_m0 12 with
  | Some (c, m) => IeeeModel.sub_4_4_prog = [Ineg 4; Ineg 5; Ineg 6; Ineg 7] ++ c /\
      nth 0 m None = Some 124%nat /\ nth 1 m None = Some 130%nat /\
      nth 2 m None = Some 133%nat /\ nth 3 m None = Some 135%nat
  | None => False
  end.
Proof. vm_compute. repeat split. Qed.

Section Link.
Variable T : Type.
Variable d0 : T.
Variable add sub : T -> T -> T.
Variable neg : T -> T.
Variable tsf fsf : T -> T -> T * T.
Variable step : list T -> instr -> T.
Hypothesis step_add : forall e a b, step e (Iadd a b) = add (nth a e d0) (nth b e d0).
Hypothesis step_sub : forall e a b, step e (Isub a b) = sub (nth a e d0) (nth b e d0).
Hypothesis step_neg : forall e a, step e (Ineg a) = neg (nth a e d0).
Hypothesis tsf_vals : forall a b, tsf a b = (nth 0 (ts_vals add sub a b) d0, nth 5 (ts_vals add sub a b) d0).
Hypothesis fsf_vals : forall a b, fsf a b = (nth 0 (fs_vals add sub a b) d0, nth 2 (fs_vals add sub a b) d0).

Lemma at_pos_m0 : forall (m : list (option nat)) (r e : list T),
  length m = 8%nat -> length r = 8%nat ->
  (forall i a, (i < 8)%nat -> nth i m None = Some a -> (a < length e)%nat /\ nth a e d0 = nth i r d0) ->
  at_pos T d0 m r e.
Proof.
intros m r e Hm Hr H. split; [congruence|]. intros i a Ha.
destruct (Nat.lt_ge_cases i 8) as [Hi|Hi]; [now apply H|].
rewrite nth_overflow in Ha by lia. discriminate.
Qed.

Ltac at_pos_8 :=
  apply at_pos_m0; [reflexivity|reflexivity|];
  intros i a Hi Ha;
  do 8 (destruct i as [|i]; [cbn in Ha; injection Ha as <-; split; [cbn; lia|reflexivity]|]); lia.

Lemma add_prog : forall x0 x1 x2 x3 y0 y1 y2 y3,
  outs d0 (grun d0 add tsf fsf add44_gates (regs0 x0 x1 x2 x3 y0 y1 y2 y3)) =
  (nth 120 (Program.run step IeeeModel.add_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) d0,
   nth 126 (Program.run step IeeeModel.add_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) d0,
   nth 129 (Program.run step IeeeModel.add_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) d0,
   nth 131 (Program.run step IeeeModel.add_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) d0).
Proof.
intros x0 x1 x2 x3 y0 y1 y2 y3. pose proof add_compile as C.
destruct (compile add44_gates add_m0 8) as [[c m]|] eqn:E; [|contradiction].
destruct C as [<- [H0 [H1 [H2 H3]]]].
assert (P : at_pos T d0 add_m0 (regs0 x0 x1 x2 x3 y0 y1 y2 y3) [x0; x1; x2; x3; y0; y1; y2; y3])
  by at_pos_8.
destruct (run_compile T d0 add sub tsf fsf step step_add step_sub tsf_vals fsf_vals
            add44_gates add_m0 8 c m _ _ E P eq_refl) as [_ [_ Q]].
unfold outs.
rewrite (proj2 (Q 0%nat 120%nat H0)), (proj2 (Q 1%nat 126%nat H1)), (proj2 (Q 2%nat 129%nat H2)),
  (proj2 (Q 3%nat 131%nat H3)).
reflexivity.
Qed.

Lemma sub_prog : forall x0 x1 x2 x3 y0 y1 y2 y3,
  outs d0 (grun d0 add tsf fsf add44_gates (regs0 x0 x1 x2 x3 (neg y0) (neg y1) (neg y2) (neg y3))) =
  (nth 124 (Program.run step IeeeModel.sub_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) d0,
   nth 130 (Program.run step IeeeModel.sub_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) d0,
   nth 133 (Program.run step IeeeModel.sub_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) d0,
   nth 135 (Program.run step IeeeModel.sub_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) d0).
Proof.
intros x0 x1 x2 x3 y0 y1 y2 y3. pose proof sub_compile as C.
destruct (compile add44_gates sub_m0 12) as [[c m]|] eqn:E; [|contradiction].
destruct C as [-> [H0 [H1 [H2 H3]]]].
set (e' := [x0; x1; x2; x3; y0; y1; y2; y3] ++ [neg y0; neg y1; neg y2; neg y3]).
assert (R : Program.run step [Ineg 4; Ineg 5; Ineg 6; Ineg 7] [x0; x1; x2; x3; y0; y1; y2; y3] = e').
{ cbn [Program.run]. rewrite !step_neg. reflexivity. }
rewrite Program.run_app, R.
assert (P : at_pos T d0 sub_m0 (regs0 x0 x1 x2 x3 (neg y0) (neg y1) (neg y2) (neg y3)) e')
  by at_pos_8.
destruct (run_compile T d0 add sub tsf fsf step step_add step_sub tsf_vals fsf_vals
            add44_gates sub_m0 12 c m _ e' E P eq_refl) as [_ [_ Q]].
unfold outs.
rewrite (proj2 (Q 0%nat 124%nat H0)), (proj2 (Q 1%nat 130%nat H1)), (proj2 (Q 2%nat 133%nat H2)),
  (proj2 (Q 3%nat 135%nat H3)).
reflexivity.
Qed.

Lemma add_prog_vals : forall x0 x1 x2 x3 y0 y1 y2 y3,
  Program.run step IeeeModel.add_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3] =
  [x0; x1; x2; x3; y0; y1; y2; y3] ++ gvals d0 add sub tsf fsf add44_gates (regs0 x0 x1 x2 x3 y0 y1 y2 y3).
Proof.
intros x0 x1 x2 x3 y0 y1 y2 y3. pose proof add_compile as C.
destruct (compile add44_gates add_m0 8) as [[c m]|] eqn:E; [|contradiction].
destruct C as [<- _].
assert (P : at_pos T d0 add_m0 (regs0 x0 x1 x2 x3 y0 y1 y2 y3) [x0; x1; x2; x3; y0; y1; y2; y3])
  by at_pos_8.
exact (proj1 (run_compile T d0 add sub tsf fsf step step_add step_sub tsf_vals fsf_vals
                add44_gates add_m0 8 c m _ _ E P eq_refl)).
Qed.

Lemma sub_prog_vals : forall x0 x1 x2 x3 y0 y1 y2 y3,
  Program.run step IeeeModel.sub_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3] =
  ([x0; x1; x2; x3; y0; y1; y2; y3] ++ [neg y0; neg y1; neg y2; neg y3]) ++
  gvals d0 add sub tsf fsf add44_gates (regs0 x0 x1 x2 x3 (neg y0) (neg y1) (neg y2) (neg y3)).
Proof.
intros x0 x1 x2 x3 y0 y1 y2 y3. pose proof sub_compile as C.
destruct (compile add44_gates sub_m0 12) as [[c m]|] eqn:E; [|contradiction].
destruct C as [-> _].
set (e' := [x0; x1; x2; x3; y0; y1; y2; y3] ++ [neg y0; neg y1; neg y2; neg y3]).
assert (R : Program.run step [Ineg 4; Ineg 5; Ineg 6; Ineg 7] [x0; x1; x2; x3; y0; y1; y2; y3] = e').
{ cbn [Program.run]. rewrite !step_neg. reflexivity. }
rewrite Program.run_app, R.
assert (P : at_pos T d0 sub_m0 (regs0 x0 x1 x2 x3 (neg y0) (neg y1) (neg y2) (neg y3)) e')
  by at_pos_8.
exact (proj1 (run_compile T d0 add sub tsf fsf step step_add step_sub tsf_vals fsf_vals
                add44_gates sub_m0 12 c m _ e' E P eq_refl)).
Qed.

End Link.

(** * The real model *)

Lemma add_4_4_runR :
  forall emin prec choice x0 x1 x2 x3 y0 y1 y2 y3,
  Model.add_4_4 emin prec choice x0 x1 x2 x3 y0 y1 y2 y3 =
  (nth 120 (runR emin prec choice IeeeModel.add_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) 0,
   nth 126 (runR emin prec choice IeeeModel.add_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) 0,
   nth 129 (runR emin prec choice IeeeModel.add_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) 0,
   nth 131 (runR emin prec choice IeeeModel.add_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) 0).
Proof.
intros. rewrite add_4_4_grun. unfold runR.
apply (add_prog R 0 (fun a b => round radix2 (FLT_exp emin prec) (Znearest choice) (a + b))
         (fun a b => round radix2 (FLT_exp emin prec) (Znearest choice) (a - b))
         (Model.two_sum emin prec choice) (Model.fast_two_sum emin prec choice)
         (stepR emin prec choice)); intros; reflexivity.
Qed.

Lemma sub_4_4_runR :
  forall emin prec choice x0 x1 x2 x3 y0 y1 y2 y3,
  Model.sub_4_4 emin prec choice x0 x1 x2 x3 y0 y1 y2 y3 =
  (nth 124 (runR emin prec choice IeeeModel.sub_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) 0,
   nth 130 (runR emin prec choice IeeeModel.sub_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) 0,
   nth 133 (runR emin prec choice IeeeModel.sub_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) 0,
   nth 135 (runR emin prec choice IeeeModel.sub_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) 0).
Proof.
intros. unfold Model.sub_4_4. cbv zeta. rewrite add_4_4_grun. unfold runR.
rewrite <- (sub_prog R 0 (fun a b => round radix2 (FLT_exp emin prec) (Znearest choice) (a + b))
              (fun a b => round radix2 (FLT_exp emin prec) (Znearest choice) (a - b)) Ropp
              (Model.two_sum emin prec choice) (Model.fast_two_sum emin prec choice)
              (stepR emin prec choice)) by (intros; reflexivity).
lazymatch goal with |- match ?P with pair _ _ => _ end = _ => destruct P as [[[z0 z1] z2] z3] end.
reflexivity.
Qed.

(** * The magnitudes of the registers *)

(* The sum of the magnitudes of the registers. *)
Definition labs (r : list R) : R := lsum (map Rabs r).

Lemma labs_nonneg : forall r, 0 <= labs r.
Proof.
unfold labs. induction r as [|h t IH]; cbn [map lsum]; [lra|]. generalize (Rabs_pos h). lra.
Qed.

Lemma map_abs_setn : forall r i v, map Rabs (setn r i v) = setn (map Rabs r) i (Rabs v).
Proof.
induction r as [|h t IH]; intros [|i] v; cbn [setn map]; try reflexivity. now rewrite IH.
Qed.

Lemma get_abs : forall r i, get (map Rabs r) i = Rabs (get r i).
Proof.
unfold get. induction r as [|h t IH]; intros [|i]; cbn [map nth]; try reflexivity;
  try (symmetry; apply Rabs_R0).
apply IH.
Qed.

Lemma labs_setn : forall r i v, (i < length r)%nat -> labs (setn r i v) = labs r - Rabs (get r i) + Rabs v.
Proof.
intros r i v Hi. unfold labs. rewrite map_abs_setn, lsum_setn by (now rewrite length_map).
now rewrite get_abs.
Qed.

(* Writing a' and b' in registers i and j adds |a'| + |b'| - |r_i| - |r_j| to the magnitudes. *)
Lemma labs_pair : forall r i j a' b', (i < length r)%nat -> (j < length r)%nat -> i <> j ->
  labs (setn (setn r i a') j b') = labs r - (Rabs (get r i) + Rabs (get r j)) + (Rabs a' + Rabs b').
Proof.
intros r i j a' b' Hi Hj Hij.
rewrite labs_setn by (now rewrite setn_length). rewrite labs_setn by exact Hi.
rewrite get_setn_other by exact Hij. ring.
Qed.

Lemma labs_two : forall r i j, (i < length r)%nat -> (j < length r)%nat -> i <> j ->
  Rabs (get r i) + Rabs (get r j) <= labs r.
Proof.
intros r i j Hi Hj Hij. generalize (labs_pair r i j 0 0 Hi Hj Hij) (labs_nonneg (setn (setn r i 0) j 0)).
rewrite Rabs_R0. lra.
Qed.

(** * The IEEE model *)

Section IeeeAdd44.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus : float -> float -> nan_of.
Variable nan_minus : float -> float -> nan_of.
Variable nan_opp : float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.

Notation emin := (3 - emax - prec)%Z.
Notation fin x := (is_finite prec emax x = true).
Notation b2r := (B2R prec emax).
Notation stB := (stepB prec emax nan_plus nan_minus nan_opp nan_fma).
Notation runB := (Program.run stB).
Notation runR := (runR emin prec tie_even).
Notation d0 := (d0 prec emax).
Notation finite_all := (Forall (fun x : float => fin x)).
Notation fadd := (IeeeOperations.add prec emax nan_plus).
Notation fsub := (IeeeOperations.sub prec emax nan_minus).
Notation fneg := (IeeeOperations.neg prec emax nan_opp).

Lemma add_4_4_grun_ieee : forall x0 x1 x2 x3 y0 y1 y2 y3 : float,
  IeeeModel.add_4_4 prec emax nan_plus nan_minus x0 x1 x2 x3 y0 y1 y2 y3 =
  outs d0 (grun d0 fadd (IeeeModel.two_sum prec emax nan_plus nan_minus)
             (IeeeModel.fast_two_sum prec emax nan_plus nan_minus) add44_gates
             (regs0 x0 x1 x2 x3 y0 y1 y2 y3)).
Proof.
intros. unfold IeeeModel.add_4_4, add44_gates, regs0. net_link. reflexivity.
Qed.

Lemma add_4_4_runB : forall x0 x1 x2 x3 y0 y1 y2 y3 : float,
  IeeeModel.add_4_4 prec emax nan_plus nan_minus x0 x1 x2 x3 y0 y1 y2 y3 =
  (nth 120 (runB IeeeModel.add_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) d0, nth 126 (runB IeeeModel.add_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) d0,
   nth 129 (runB IeeeModel.add_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) d0, nth 131 (runB IeeeModel.add_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) d0).
Proof.
intros. rewrite add_4_4_grun_ieee.
apply (add_prog float d0 fadd fsub (IeeeModel.two_sum prec emax nan_plus nan_minus)
         (IeeeModel.fast_two_sum prec emax nan_plus nan_minus) stB); intros; reflexivity.
Qed.

Lemma sub_4_4_runB : forall x0 x1 x2 x3 y0 y1 y2 y3 : float,
  IeeeModel.sub_4_4 prec emax nan_plus nan_minus nan_opp x0 x1 x2 x3 y0 y1 y2 y3 =
  (nth 124 (runB IeeeModel.sub_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) d0, nth 130 (runB IeeeModel.sub_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) d0,
   nth 133 (runB IeeeModel.sub_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) d0, nth 135 (runB IeeeModel.sub_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) d0).
Proof.
intros. unfold IeeeModel.sub_4_4. cbv zeta. rewrite add_4_4_grun_ieee.
rewrite <- (sub_prog float d0 fadd fsub fneg (IeeeModel.two_sum prec emax nan_plus nan_minus)
              (IeeeModel.fast_two_sum prec emax nan_plus nan_minus) stB) by (intros; reflexivity).
lazymatch goal with |- match ?P with pair _ _ => _ end = _ => destruct P as [[[z0 z1] z2] z3] end.
reflexivity.
Qed.

(** * Bridge *)

(* Every value of a program is finite if the values at the positions s are, and every value
   computed by the program is in their cone. *)
Lemma covers_set_sound :
  forall p (e : list float) s, finite_all e -> wf p (length e) = true ->
  forallb (fun k => mem k (cone p (length e) s)) (seq (length e) (length p)) = true ->
  (forall k, In k s -> fin (nth k (runB p e) d0)) -> finite_all (runB p e).
Proof.
intros p e s Fe Hwf Hc Hs. apply Forall_nth. intros k d Hk.
rewrite (nth_indep _ d d0) by exact Hk. rewrite Program.run_length in Hk.
destruct (Nat.lt_ge_cases k (length e)) as [H|H].
- rewrite Program.run_nth_old by exact H. now apply nth_fin.
- apply (cone_sound prec emax nan_plus nan_minus nan_opp nan_fma p e s Hwf Hs).
  apply mem_In. rewrite forallb_forall in Hc. apply Hc. apply in_seq. lia.
Qed.

Lemma add_covers :
  wf IeeeModel.add_4_4_prog 8 = true /\
  forallb (fun k => mem k (cone IeeeModel.add_4_4_prog 8 [120; 126; 129; 131]%nat))
    (seq 8 (length IeeeModel.add_4_4_prog)) = true.
Proof. split; vm_compute; reflexivity. Qed.

Lemma sub_covers :
  wf IeeeModel.sub_4_4_prog 8 = true /\
  forallb (fun k => mem k (cone IeeeModel.sub_4_4_prog 8 [124; 130; 133; 135]%nat))
    (seq 8 (length IeeeModel.sub_4_4_prog)) = true.
Proof. split; vm_compute; reflexivity. Qed.

Theorem prog_bridge :
  forall p (e : list float) s, finite_all e -> wf p (length e) = true ->
  forallb (fun k => mem k (cone p (length e) s)) (seq (length e) (length p)) = true ->
  (forall k, In k s -> fin (nth k (runB p e) d0)) ->
  finite_all (runB p e) /\ map b2r (runB p e) = runR p (map b2r e).
Proof.
intros p e s Fe Hwf Hc Hs.
assert (F : finite_all (runB p e)) by (apply (covers_set_sound p e s); assumption).
split; [exact F|].
exact (proj2 (run_sim prec emax nan_plus nan_minus nan_opp nan_fma p e Fe) F).
Qed.

Theorem add_4_4_values :
  forall x0 x1 x2 x3 y0 y1 y2 y3 : float,
  fin x0 -> fin x1 -> fin x2 -> fin x3 -> fin y0 -> fin y1 -> fin y2 -> fin y3 ->
  let '(z0, z1, z2, z3) := IeeeModel.add_4_4 prec emax nan_plus nan_minus x0 x1 x2 x3 y0 y1 y2 y3 in
  fin z0 -> fin z1 -> fin z2 -> fin z3 ->
  finite_all (runB IeeeModel.add_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) /\
  (b2r z0, b2r z1, b2r z2, b2r z3) =
  Model.add_4_4 emin prec tie_even (b2r x0) (b2r x1) (b2r x2) (b2r x3) (b2r y0) (b2r y1) (b2r y2) (b2r y3).
Proof.
intros x0 x1 x2 x3 y0 y1 y2 y3 F0 F1 F2 F3 G0 G1 G2 G3.
rewrite add_4_4_runB. intros Z0 Z1 Z2 Z3.
destruct (prog_bridge IeeeModel.add_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3] [120; 126; 129; 131]%nat)
  as [F M].
- repeat constructor; assumption.
- exact (proj1 add_covers).
- exact (proj2 add_covers).
- intros k Hk. repeat (destruct Hk as [<-|Hk]; [assumption|]). destruct Hk.
- split; [exact F|]. rewrite add_4_4_runR. cbn [map] in M.
  repeat f_equal; now apply sim_nth.
Qed.

Theorem sub_4_4_values :
  forall x0 x1 x2 x3 y0 y1 y2 y3 : float,
  fin x0 -> fin x1 -> fin x2 -> fin x3 -> fin y0 -> fin y1 -> fin y2 -> fin y3 ->
  let '(z0, z1, z2, z3) := IeeeModel.sub_4_4 prec emax nan_plus nan_minus nan_opp x0 x1 x2 x3 y0 y1 y2 y3 in
  fin z0 -> fin z1 -> fin z2 -> fin z3 ->
  finite_all (runB IeeeModel.sub_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) /\
  (b2r z0, b2r z1, b2r z2, b2r z3) =
  Model.sub_4_4 emin prec tie_even (b2r x0) (b2r x1) (b2r x2) (b2r x3) (b2r y0) (b2r y1) (b2r y2) (b2r y3).
Proof.
intros x0 x1 x2 x3 y0 y1 y2 y3 F0 F1 F2 F3 G0 G1 G2 G3.
rewrite sub_4_4_runB. intros Z0 Z1 Z2 Z3.
destruct (prog_bridge IeeeModel.sub_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3] [124; 130; 133; 135]%nat)
  as [F M].
- repeat constructor; assumption.
- exact (proj1 sub_covers).
- exact (proj2 sub_covers).
- intros k Hk. repeat (destruct Hk as [<-|Hk]; [assumption|]). destruct Hk.
- split; [exact F|]. rewrite sub_4_4_runR. cbn [map] in M.
  repeat f_equal; now apply sim_nth.
Qed.

(** * No spurious overflow *)

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation rnd := (round radix2 fexp (Znearest tie_even)).
Notation inrange := (inrange emax).
Notation Omega := (Omega prec emax).
Notation H := (bpow radix2 (emax - 1)).
Notation U := (bpow radix2 (emax - prec)).

Section Range.
Hypothesis Hp8 : (8 <= prec)%Z.

Let Hp2 : (2 <= prec)%Z.
Proof. lia. Qed.
Let U0 : 0 < U.
Proof. apply bpow_gt_0. Qed.
Let EO : Omega = 2 * H - U.
Proof.
assert (T1 : bpow radix2 emax = 2 * H) by apply top_half. unfold IeeeBridge.Omega. now rewrite T1.
Qed.
Let T128 : 128 * U <= H.
Proof.
assert (E7 : bpow radix2 7 = 128) by reflexivity.
rewrite <- E7, <- bpow_plus. apply bpow_le. lia.
Qed.

(* A rounded sum of two numbers whose magnitudes add up to at most H + 40 U is in range, within
   U / 2 of the exact sum. *)
Lemma sum_small : forall a b, Rabs a + Rabs b <= H + 40 * U ->
  inrange (rnd (a + b)) /\ Rabs (rnd (a + b) - (a + b)) <= / 2 * U /\
  Rabs (rnd (a + b)) <= Rabs a + Rabs b + / 2 * U.
Proof.
intros a b Hab.
assert (Is : inrange (rnd (a + b))).
{ apply (rnd_le_Omega prec emax). rewrite EO. apply Rle_trans with (1 := Rabs_triang _ _). lra. }
assert (Es : Rabs (rnd (a + b) - (a + b)) <= / 2 * U) by now apply (round_error_top prec emax).
split; [exact Is|]. split; [exact Es|].
replace (rnd (a + b)) with ((a + b) + (rnd (a + b) - (a + b))) by ring.
apply Rle_trans with (1 := Rabs_triang _ _). generalize (Rabs_triang a b). lra.
Qed.

(* One gate: its values are in range, and it adds at most U to the magnitudes of the registers
   (each gate keeps the sum of its two registers but for one rounding error, at most U / 2, which
   a TwoSum or an exact Fast2Sum moves into its second register). *)
Lemma gate_range :
  forall g (s : list R * R),
  gate_wf (length (fst s)) g -> Forall format (fst s) ->
  (match g with FS i j => fs_ok (get (fst s) i) (get (fst s) j) | _ => True end) ->
  labs (fst s) <= H + 40 * U ->
  Forall inrange (gate_vals 0 (fun a b => rnd (a + b)) (fun a b => rnd (a - b)) g (fst s)) /\
  labs (fst (Add44Net.step emin prec g s)) <= labs (fst s) + U.
Proof.
intros g [r d] Hw Hf Hok HL. cbn [fst] in Hw, Hf, Hok, HL |- *.
assert (Fg : forall k, format (get r k)) by (intros k; apply Forall_get; [exact Hf | apply generic_format_0]).
destruct g as [i j|i j|i j]; destruct Hw as [Hi [Hj Hij]];
  generalize (labs_two r i j Hi Hj Hij); intros Hab;
  destruct (sum_small (get r i) (get r j) ltac:(lra)) as [Is [Es As]];
  generalize (Rabs_pos (get r i)) (Rabs_pos (get r j)); intros Pa Pb;
  cbn [gate_vals Add44Net.step fst]; rewrite labs_pair by assumption.
- (* TwoSum *)
  assert (Ha : Rabs (get r i) <= Omega) by (rewrite EO; lra).
  assert (Hb : Rabs (get r j) <= Omega) by (rewrite EO; lra).
  assert (Hne : Rabs (get r j) <> Omega) by (apply Rlt_not_eq; rewrite EO; lra).
  destruct (two_sum_call_range prec emax Hp2 (get r i) (get r j) (Fg i) (Fg j) Ha Hb Hne Is)
    as [Ibb [It0 [It1 [It2 [Ie Ee]]]]].
  assert (Efst : fst (Model.two_sum emin prec tie_even (get r i) (get r j)) = rnd (get r i + get r j))
    by reflexivity.
  assert (Esnd : snd (Model.two_sum emin prec tie_even (get r i) (get r j)) =
                 - (rnd (get r i + get r j) - (get r i + get r j))).
  { rewrite Ropp_minus_distr. exact Ee. }
  split.
  + unfold ts_vals. cbv beta zeta. repeat (apply Forall_cons || apply Forall_nil); assumption.
  + rewrite Efst, Esnd, Rabs_Ropp. lra.
- (* Fast2Sum, exact by the precondition *)
  assert (Hb : Rabs (get r j) <= Omega - / 2 * U) by (rewrite EO; lra).
  destruct (fast_two_sum_call_range prec emax (get r i) (get r j) (Fg j) Hb Is) as [Iz He].
  assert (Efst : fst (Model.fast_two_sum emin prec tie_even (get r i) (get r j)) = rnd (get r i + get r j))
    by reflexivity.
  assert (Esnd : snd (Model.fast_two_sum emin prec tie_even (get r i) (get r j)) =
                 - (rnd (get r i + get r j) - (get r i + get r j))).
  { generalize (fast_two_sum_ok_exact emin prec Hp2 (get r i) (get r j) (Fg i) (Fg j) Hok).
    rewrite Efst. lra. }
  split.
  + unfold fs_vals. cbv beta zeta. repeat (apply Forall_cons || apply Forall_nil); try assumption.
    apply (le_bpow_inrange emax) with (emax - prec)%Z; [lia | exact He].
  + rewrite Efst, Esnd, Rabs_Ropp. lra.
- (* rounded sum, register j emptied *)
  split.
  + repeat (apply Forall_cons || apply Forall_nil). exact Is.
  + rewrite Rabs_R0. lra.
Qed.

(* A run: every value of every gate is in range while the magnitudes of the registers, plus U for
   each gate to come, stay below H + 40 U. *)
Lemma gvals_range :
  forall gs (s : list R * R),
  Forall (gate_wf (length (fst s))) gs -> Forall format (fst s) -> Add44Net.pre emin prec gs s ->
  labs (fst s) + INR (length gs) * U <= H + 40 * U ->
  Forall inrange (gvals 0 (fun a b => rnd (a + b)) (fun a b => rnd (a - b))
                    (Model.two_sum emin prec tie_even) (Model.fast_two_sum emin prec tie_even) gs (fst s)).
Proof.
induction gs as [|g t IH]; intros s Hw Hf Hpre HL; cbn [gvals]; [constructor|].
inversion Hw as [|? ? Hg Ht]; subst. destruct Hpre as [Hok Hpre].
cbn [length] in HL. rewrite S_INR in HL. generalize (pos_INR (length t)). intros Pt.
assert (P0 : 0 <= INR (length t) * U) by (apply Rmult_le_pos; lra).
destruct (gate_range g s Hg Hf Hok ltac:(lra)) as [G L].
apply Forall_app. split; [exact G|].
rewrite <- step_gstep. apply IH.
- rewrite step_length. exact Ht.
- now apply step_format.
- exact Hpre.
- lra.
Qed.

(* The registers at the start: normalized operands whose leading limbs are at most 2^(emax - 2). *)
Lemma labs_init : forall x0 x1 x2 x3 y0 y1 y2 y3,
  normalized_4 emin prec x0 x1 x2 x3 -> normalized_4 emin prec y0 y1 y2 y3 ->
  Rabs x0 <= bpow radix2 (emax - 2) -> Rabs y0 <= bpow radix2 (emax - 2) ->
  labs (regs0 x0 x1 x2 x3 y0 y1 y2 y3) <= H + 2 * U.
Proof.
intros x0 x1 x2 x3 y0 y1 y2 y3 [Fx0 [Fx1 [Fx2 [Fx3 [Nx0 [Nx1 Nx2]]]]]] [Fy0 [Fy1 [Fy2 [Fy3 [Ny0 [Ny1 Ny2]]]]]]
  Hx Hy.
assert (Hg : Prec_gt_0 prec) by exact prec_gt_0_.
assert (Tail : forall a b, normalized_2 emin prec a b -> Rabs b <= u prec * Rabs a)
  by (intros a b N; exact (normalized_2_tail_rel emin prec a b N)).
assert (u0 : 0 < u prec) by (unfold u; apply bpow_gt_0).
assert (u1 : u prec <= 1).
{ unfold u. change 1 with (bpow radix2 0). apply bpow_le. lia. }
assert (T2 : H = 2 * bpow radix2 (emax - 2)).
{ replace (emax - 1)%Z with (1 + (emax - 2))%Z by ring. now rewrite bpow_plus, pow2_1. }
assert (T6 : u prec * bpow radix2 (emax - 2) = / 4 * U).
{ unfold u. rewrite <- bpow_plus.
  replace (emax - prec)%Z with (2 + (- prec + (emax - 2)))%Z by ring.
  rewrite (bpow_plus radix2 2), pow2_2. field. }
assert (X1 : Rabs x1 <= / 4 * U).
{ rewrite <- T6. apply Rle_trans with (1 := Tail x0 x1 (conj Fx0 (conj Fx1 Nx0))).
  apply Rmult_le_compat_l; lra. }
assert (X2 : Rabs x2 <= / 4 * U).
{ apply Rle_trans with (1 := Tail x1 x2 (conj Fx1 (conj Fx2 Nx1))).
  apply Rle_trans with (Rabs x1); [|exact X1].
  rewrite <- (Rmult_1_l (Rabs x1)) at 2. apply Rmult_le_compat_r; [apply Rabs_pos | exact u1]. }
assert (X3 : Rabs x3 <= / 4 * U).
{ apply Rle_trans with (1 := Tail x2 x3 (conj Fx2 (conj Fx3 Nx2))).
  apply Rle_trans with (Rabs x2); [|exact X2].
  rewrite <- (Rmult_1_l (Rabs x2)) at 2. apply Rmult_le_compat_r; [apply Rabs_pos | exact u1]. }
assert (Y1 : Rabs y1 <= / 4 * U).
{ rewrite <- T6. apply Rle_trans with (1 := Tail y0 y1 (conj Fy0 (conj Fy1 Ny0))).
  apply Rmult_le_compat_l; lra. }
assert (Y2 : Rabs y2 <= / 4 * U).
{ apply Rle_trans with (1 := Tail y1 y2 (conj Fy1 (conj Fy2 Ny1))).
  apply Rle_trans with (Rabs y1); [|exact Y1].
  rewrite <- (Rmult_1_l (Rabs y1)) at 2. apply Rmult_le_compat_r; [apply Rabs_pos | exact u1]. }
assert (Y3 : Rabs y3 <= / 4 * U).
{ apply Rle_trans with (1 := Tail y2 y3 (conj Fy2 (conj Fy3 Ny2))).
  apply Rle_trans with (Rabs y2); [|exact Y2].
  rewrite <- (Rmult_1_l (Rabs y2)) at 2. apply Rmult_le_compat_r; [apply Rabs_pos | exact u1]. }
unfold labs, regs0. cbn [map lsum]. lra.
Qed.

(* Every value of the real model of the program of add_4_4 is in range when the operands are
   normalized and their leading limbs at most 2^(emax - 2). *)
Lemma add_4_4_range : (18 <= prec)%Z ->
  forall x0 x1 x2 x3 y0 y1 y2 y3 : float,
  normalized_4 emin prec (b2r x0) (b2r x1) (b2r x2) (b2r x3) ->
  normalized_4 emin prec (b2r y0) (b2r y1) (b2r y2) (b2r y3) ->
  Rabs (b2r x0) <= bpow radix2 (emax - 2) -> Rabs (b2r y0) <= bpow radix2 (emax - 2) ->
  Forall inrange (runR IeeeModel.add_4_4_prog [b2r x0; b2r x1; b2r x2; b2r x3; b2r y0; b2r y1; b2r y2; b2r y3]).
Proof.
intros Hp18 x0 x1 x2 x3 y0 y1 y2 y3 Nx Ny Hx Hy.
unfold IeeeBridge.runR.
rewrite (add_prog_vals R 0 (fun a b => rnd (a + b)) (fun a b => rnd (a - b))
           (Model.two_sum emin prec tie_even) (Model.fast_two_sum emin prec tie_even)
           (stepR emin prec tie_even)) by (intros; reflexivity).
apply Forall_app. split.
{ repeat (apply Forall_cons || apply Forall_nil); apply b2r_inrange. }
pose proof (labs_init _ _ _ _ _ _ _ _ Nx Ny Hx Hy) as L0.
assert (L31 : INR (length add44_gates) = 31) by (cbn; lra).
apply (gvals_range add44_gates (add44_init (b2r x0) (b2r x1) (b2r x2) (b2r x3) (b2r y0) (b2r y1) (b2r y2) (b2r y3))).
- apply add44_wf. reflexivity.
- destruct Nx as [F0 [F1 [F2 [F3 _]]]]. destruct Ny as [G0 [G1 [G2 [G3 _]]]].
  cbn [fst add44_init]. repeat (apply Forall_cons || apply Forall_nil); assumption.
- exact (Add44Top.O1 emin prec Hp18 _ _ _ _ _ _ _ _ Nx Ny).
- cbn [fst add44_init]. rewrite L31. unfold regs0 in L0. lra.
Qed.

(* The same for sub_4_4, on x and -y. *)
Lemma sub_4_4_range : (18 <= prec)%Z ->
  forall x0 x1 x2 x3 y0 y1 y2 y3 : float,
  normalized_4 emin prec (b2r x0) (b2r x1) (b2r x2) (b2r x3) ->
  normalized_4 emin prec (b2r y0) (b2r y1) (b2r y2) (b2r y3) ->
  Rabs (b2r x0) <= bpow radix2 (emax - 2) -> Rabs (b2r y0) <= bpow radix2 (emax - 2) ->
  Forall inrange (runR IeeeModel.sub_4_4_prog [b2r x0; b2r x1; b2r x2; b2r x3; b2r y0; b2r y1; b2r y2; b2r y3]).
Proof.
intros Hp18 x0 x1 x2 x3 y0 y1 y2 y3 Nx Ny Hx Hy.
assert (In' : forall t : float, inrange (- b2r t)).
{ intros t. unfold IeeeBridge.inrange. rewrite Rabs_Ropp. apply b2r_inrange. }
unfold IeeeBridge.runR.
rewrite (sub_prog_vals R 0 (fun a b => rnd (a + b)) (fun a b => rnd (a - b)) Ropp
           (Model.two_sum emin prec tie_even) (Model.fast_two_sum emin prec tie_even)
           (stepR emin prec tie_even)) by (intros; reflexivity).
apply Forall_app. split.
{ apply Forall_app. split;
    repeat (apply Forall_cons || apply Forall_nil); first [apply b2r_inrange | apply In']. }
pose proof (Add44Top.normalized_4_opp emin prec _ _ _ _ Ny) as Ny'.
assert (Hy' : Rabs (- b2r y0) <= bpow radix2 (emax - 2)) by now rewrite Rabs_Ropp.
pose proof (labs_init _ _ _ _ _ _ _ _ Nx Ny' Hx Hy') as L0.
assert (L31 : INR (length add44_gates) = 31) by (cbn; lra).
apply (gvals_range add44_gates
         (add44_init (b2r x0) (b2r x1) (b2r x2) (b2r x3) (- b2r y0) (- b2r y1) (- b2r y2) (- b2r y3))).
- apply add44_wf. reflexivity.
- destruct Nx as [F0 [F1 [F2 [F3 _]]]]. destruct Ny' as [G0 [G1 [G2 [G3 _]]]].
  cbn [fst add44_init]. repeat (apply Forall_cons || apply Forall_nil); assumption.
- exact (Add44Top.O1 emin prec Hp18 _ _ _ _ _ _ _ _ Nx Ny').
- cbn [fst add44_init]. rewrite L31. unfold regs0 in L0. lra.
Qed.

End Range.

(* No spurious overflow: with the leading limbs of the operands at most 2^(emax - 2), a quarter of
   2^emax, every value of the program is finite, the four output limbs included. *)
Theorem add_4_4_values_finite :
  (18 <= prec)%Z ->
  forall x0 x1 x2 x3 y0 y1 y2 y3 : float,
  fin x0 -> fin x1 -> fin x2 -> fin x3 -> fin y0 -> fin y1 -> fin y2 -> fin y3 ->
  normalized_4 emin prec (b2r x0) (b2r x1) (b2r x2) (b2r x3) ->
  normalized_4 emin prec (b2r y0) (b2r y1) (b2r y2) (b2r y3) ->
  Rabs (b2r x0) <= bpow radix2 (emax - 2) -> Rabs (b2r y0) <= bpow radix2 (emax - 2) ->
  finite_all (runB IeeeModel.add_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) /\
  let '(z0, z1, z2, z3) := IeeeModel.add_4_4 prec emax nan_plus nan_minus x0 x1 x2 x3 y0 y1 y2 y3 in
  fin z0 /\ fin z1 /\ fin z2 /\ fin z3.
Proof.
intros Hp18 x0 x1 x2 x3 y0 y1 y2 y3 F0 F1 F2 F3 G0 G1 G2 G3 Nx Ny Hx Hy.
assert (Fe : finite_all [x0; x1; x2; x3; y0; y1; y2; y3]) by (repeat constructor; assumption).
assert (F : finite_all (runB IeeeModel.add_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3])).
{ apply (run_sim prec emax nan_plus nan_minus nan_opp nan_fma IeeeModel.add_4_4_prog _ Fe).
  cbn [map]. exact (add_4_4_range ltac:(lia) Hp18 x0 x1 x2 x3 y0 y1 y2 y3 Nx Ny Hx Hy). }
split; [exact F|]. rewrite add_4_4_runB. repeat split; now apply nth_fin.
Qed.

Theorem sub_4_4_values_finite :
  (18 <= prec)%Z ->
  forall x0 x1 x2 x3 y0 y1 y2 y3 : float,
  fin x0 -> fin x1 -> fin x2 -> fin x3 -> fin y0 -> fin y1 -> fin y2 -> fin y3 ->
  normalized_4 emin prec (b2r x0) (b2r x1) (b2r x2) (b2r x3) ->
  normalized_4 emin prec (b2r y0) (b2r y1) (b2r y2) (b2r y3) ->
  Rabs (b2r x0) <= bpow radix2 (emax - 2) -> Rabs (b2r y0) <= bpow radix2 (emax - 2) ->
  finite_all (runB IeeeModel.sub_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3]) /\
  let '(z0, z1, z2, z3) := IeeeModel.sub_4_4 prec emax nan_plus nan_minus nan_opp x0 x1 x2 x3 y0 y1 y2 y3 in
  fin z0 /\ fin z1 /\ fin z2 /\ fin z3.
Proof.
intros Hp18 x0 x1 x2 x3 y0 y1 y2 y3 F0 F1 F2 F3 G0 G1 G2 G3 Nx Ny Hx Hy.
assert (Fe : finite_all [x0; x1; x2; x3; y0; y1; y2; y3]) by (repeat constructor; assumption).
assert (F : finite_all (runB IeeeModel.sub_4_4_prog [x0; x1; x2; x3; y0; y1; y2; y3])).
{ apply (run_sim prec emax nan_plus nan_minus nan_opp nan_fma IeeeModel.sub_4_4_prog _ Fe).
  cbn [map]. exact (sub_4_4_range ltac:(lia) Hp18 x0 x1 x2 x3 y0 y1 y2 y3 Nx Ny Hx Hy). }
split; [exact F|]. rewrite sub_4_4_runB. repeat split; now apply nth_fin.
Qed.

End IeeeAdd44.

(** * The statements of proofs/gen/IeeeStatements.v *)

Theorem add_4_4_ieee_bridge : add_4_4_ieee_bridge_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_fma Hp18 x0 x1 x2 x3 y0 y1 y2 y3
  F0 F1 F2 F3 G0 G1 G2 G3 Nx Ny.
(* Through the four limbs of the result, so that the elaborator never unfolds the kernel. *)
generalize (add_4_4_values prec emax nan_plus nan_minus nan_opp nan_fma x0 x1 x2 x3 y0 y1 y2 y3
              F0 F1 F2 F3 G0 G1 G2 G3).
destruct (IeeeModel.add_4_4 prec emax nan_plus nan_minus x0 x1 x2 x3 y0 y1 y2 y3) as [[[z0 z1] z2] z3].
exact (fun H => H).
Qed.

Theorem sub_4_4_ieee_bridge : sub_4_4_ieee_bridge_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_fma Hp18 x0 x1 x2 x3 y0 y1 y2 y3
  F0 F1 F2 F3 G0 G1 G2 G3 Nx Ny.
(* Through the four limbs of the result, so that the elaborator never unfolds the kernel. *)
generalize (sub_4_4_values prec emax nan_plus nan_minus nan_opp nan_fma x0 x1 x2 x3 y0 y1 y2 y3
              F0 F1 F2 F3 G0 G1 G2 G3).
destruct (IeeeModel.sub_4_4 prec emax nan_plus nan_minus nan_opp x0 x1 x2 x3 y0 y1 y2 y3) as [[[z0 z1] z2] z3].
exact (fun H => H).
Qed.

Theorem add_4_4_ieee_correct : add_4_4_ieee_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus Hp18 x0 x1 x2 x3 y0 y1 y2 y3 F0 F1 F2 F3 G0 G1 G2 G3 Nx Ny.
generalize (add_4_4_values prec emax nan_plus nan_minus (fun x => nan_plus x x) (fun x y _ => nan_plus x y)
              x0 x1 x2 x3 y0 y1 y2 y3 F0 F1 F2 F3 G0 G1 G2 G3)
           (add_4_4_correct (ieee_emin prec emax) prec Hp18 _ _ _ _ _ _ _ _ Nx Ny).
destruct (IeeeModel.add_4_4 prec emax nan_plus nan_minus x0 x1 x2 x3 y0 y1 y2 y3) as [[[z0 z1] z2] z3].
intros B C Z0 Z1 Z2 Z3. destruct (B Z0 Z1 Z2 Z3) as [_ E].
unfold ieee_emin, val in *. rewrite <- E in C. exact C.
Qed.

Theorem sub_4_4_ieee_correct : sub_4_4_ieee_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp Hp18 x0 x1 x2 x3 y0 y1 y2 y3 F0 F1 F2 F3 G0 G1 G2 G3 Nx Ny.
generalize (sub_4_4_values prec emax nan_plus nan_minus nan_opp (fun x y _ => nan_plus x y)
              x0 x1 x2 x3 y0 y1 y2 y3 F0 F1 F2 F3 G0 G1 G2 G3)
           (sub_4_4_correct (ieee_emin prec emax) prec Hp18 _ _ _ _ _ _ _ _ Nx Ny).
destruct (IeeeModel.sub_4_4 prec emax nan_plus nan_minus nan_opp x0 x1 x2 x3 y0 y1 y2 y3)
  as [[[z0 z1] z2] z3].
intros B C Z0 Z1 Z2 Z3. destruct (B Z0 Z1 Z2 Z3) as [_ E].
unfold ieee_emin, val in *. rewrite <- E in C. exact C.
Qed.

Theorem add_4_4_ieee_finite : add_4_4_ieee_finite_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_fma Hp18 x0 x1 x2 x3 y0 y1 y2 y3
  F0 F1 F2 F3 G0 G1 G2 G3 Nx Ny Hx Hy.
exact (add_4_4_values_finite prec emax nan_plus nan_minus nan_opp nan_fma Hp18 x0 x1 x2 x3 y0 y1 y2 y3
         F0 F1 F2 F3 G0 G1 G2 G3 Nx Ny Hx Hy).
Qed.

Theorem sub_4_4_ieee_finite : sub_4_4_ieee_finite_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_fma Hp18 x0 x1 x2 x3 y0 y1 y2 y3
  F0 F1 F2 F3 G0 G1 G2 G3 Nx Ny Hx Hy.
exact (sub_4_4_values_finite prec emax nan_plus nan_minus nan_opp nan_fma Hp18 x0 x1 x2 x3 y0 y1 y2 y3
         F0 F1 F2 F3 G0 G1 G2 G3 Nx Ny Hx Hy).
Qed.
