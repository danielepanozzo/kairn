(* The number of the two-limb product by a number of the round-up interval padded to a state, in
   the IEEE model: what the slow path of upward_mul_num_2 (gen/kernels/upward_mul_num_2.kernel)
   gives upward_mul_special_2, the one-limb product on the heads padded with second limbs +0
   (docs/developer/design/upward-multi.md, "The product, two limbs", decision 9), whose theorem is
   IeeeUpward2MulSpecial.upward_mul_special_2_correct.

   Main theorem:
   - number_state: the number t of upward_mul_num_2 padded to a state as the listing does it,
     (t, +0, -t, +0) for a finite t (+0 for -t when t is a zero) and (+inf, +0, +inf, +0), the
     whole line, otherwise: a nonempty state that has every member of in_number_1 t. *)
From Stdlib Require Import Reals ZArith Lia Lra.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeInterval1 IeeeDirected IeeeExt.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardExact.
From Kairn Require Import IeeeUpward2Facts.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeOps IeeeUpwardOps.
From Kairn Require IeeeUpward2Exact.
Open Scope R_scope.

Section NumberState.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Notation xv := (@xval prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).

Variable nan_opp nan_abs : float -> nan_of.

Notation fneg := (IeeeOperations.neg prec emax nan_opp).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation flt := (IeeeOperations.lt prec emax).
Notation feq := (IeeeOperations.eq prec emax).

Theorem number_state :
  forall t : float,
  let tu := if flt (fabs t) pinf then t else pinf in
  let tn := if flt (fabs t) pinf then (if feq t pzero then pzero else fneg t) else pinf in
  upward_nonempty_2 tu pzero tn pzero /\
  (forall s : R, in_number_1 t s -> in_upward_2 tu pzero tn pzero s).
Proof.
intros t tu tn. unfold tu, tn. clear tu tn.
assert (Z := upward2_pzero_zero prec emax).
rewrite (IeeeOps.lt_abs_pinf prec emax nan_abs t).
destruct (is_finite prec emax t) eqn:Ft.
- (* [t, t]: the bounds (t, +0) and (-t, +0) *)
  set (mt := if feq t pzero then pzero else fneg t).
  assert (Vt : xv t = XFin (val t)) by exact (upward_xval_finite prec emax t Ft).
  assert (Vm : xv mt = XFin (- val t)).
  { unfold mt. rewrite (eq_xval prec emax), Vt.
    change (xv pzero) with (XFin 0). cbn [xeq].
    destruct (Req_bool_spec (val t) 0) as [E|E].
    - change (xv pzero) with (XFin 0). rewrite E. f_equal. ring.
    - rewrite (xval_neg prec emax nan_opp), Vt. reflexivity. }
  destruct (upward_xval_real prec emax mt _ Vm) as [Fm _].
  assert (Bt : upward_bound_2 t pzero) by (left; exact (upper_pair_zero prec emax t _ Ft Z)).
  assert (Bm : upward_bound_2 mt pzero) by (left; exact (upper_pair_zero prec emax mt _ Fm Z)).
  assert (Xt : xval_2 t pzero = XFin (val t))
    by (rewrite (IeeeUpward2Exact.u2_xval_2_pzero prec emax); exact Vt).
  assert (Xm : xopp (xval_2 mt pzero) = XFin (val t)).
  { rewrite (IeeeUpward2Exact.u2_xval_2_pzero prec emax), Vm. cbn [xopp]. f_equal. ring. }
  split.
  + split; [exact Bt|split; [exact Bm|]]. rewrite Xt, Xm.
    split; [cbn; apply Rle_bool_true; apply Rle_refl|split; reflexivity].
  + intros s K. rewrite (K Ft). unfold in_upward_2, xmember. rewrite Xt, Xm.
    split; cbn; apply Rle_bool_true; apply Rle_refl.
- (* the whole line: (+inf, +0, +inf, +0) *)
  assert (Bi : upward_bound_2 pinf pzero) by exact (upward_bound_inf prec emax _ Z).
  assert (Xi : xval_2 pinf pzero = XInf false)
    by (rewrite (IeeeUpward2Exact.u2_xval_2_pzero prec emax); reflexivity).
  split.
  + split; [exact Bi|split; [exact Bi|]]. rewrite Xi.
    split; [reflexivity|split; reflexivity].
  + intros s _. unfold in_upward_2, xmember. rewrite Xi. split; reflexivity.
Qed.

End NumberState.
