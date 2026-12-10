(* The sum and the difference of the round-up interval of k limbs, in the IEEE model, for EVERY
   k >= 2 (experiments/upward-generic/README.md, questions 1 and 2): one lane on all values
   (add_lane_ok), then the interval kernels (upward_add_k_correct, upward_sub_k_correct) in the
   words of the generated four-limb statements (proofs/gen/Upward4Statements.v) over lists of any
   length. A probe: nothing here is part of the library's build. *)
From Stdlib Require Import Reals ZArith List Bool Lia Lra.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeExt IeeeDirected IeeeInterval1 IeeeIntervalVocabulary.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import IeeeUpwardMax IeeeUpwardOps IeeeUpwardKFacts.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeUpwardOps2 Upward2RealSum.
From Kairn Require IeeeUpward4SumSteps IeeeUpward4SumLane.
From UG Require GenDefs GenSum.
Import ListNotations.
Open Scope R_scope.

(** * The statements, for every k *)

(* The shape of upward_add_4_spec, over lists XU, XN, YU, YN of one length k >= 2 (the generic
   model's arguments are bound-major: the upper bound's limbs, then the negated lower bound's). *)
Definition upward_add_k_spec : Prop :=
  forall (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec)
         (prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax)
         (nan_plus nan_minus : nan2 prec emax) (nan_abs : nan1 prec emax)
         (min_nl max_nl : binary_float prec emax -> binary_float prec emax -> binary_float prec emax)
         (min_nl_ok_ : IeeeUpwardOperations.min_nl_ok prec emax min_nl)
         (max_nl_ok_ : IeeeUpwardOperations.max_nl_ok prec emax max_nl),
  forall (k : nat) (XU XN YU YN : list (binary_float prec emax)),
  (2 <= k)%nat -> length XU = k -> length XN = k -> length YU = k -> length YN = k ->
  upward_k XU XN -> upward_k YU YN ->
  let '(ZU, ZN) := GenDefs.upward_add_k prec emax nan_plus nan_minus nan_abs min_nl max_nl XU XN YU YN in
  let X := in_upward_k XU XN in
  let Y := in_upward_k YU YN in
  length ZU = k /\ length ZN = k /\
  upward_k ZU ZN /\
  (upward_empty_k ZU ZN <-> upward_empty_k XU XN \/ upward_empty_k YU YN) /\
  (forall x y : R, X x -> Y y -> in_upward_k ZU ZN (x + y)) /\
  (upward_bounded_k ZU ZN -> forall z : R, range_2 Rplus X Y z -> Rabs z <= omega prec emax).

Definition upward_sub_k_spec : Prop :=
  forall (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec)
         (prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax)
         (nan_plus nan_minus : nan2 prec emax) (nan_abs : nan1 prec emax)
         (min_nl max_nl : binary_float prec emax -> binary_float prec emax -> binary_float prec emax)
         (min_nl_ok_ : IeeeUpwardOperations.min_nl_ok prec emax min_nl)
         (max_nl_ok_ : IeeeUpwardOperations.max_nl_ok prec emax max_nl),
  forall (k : nat) (XU XN YU YN : list (binary_float prec emax)),
  (2 <= k)%nat -> length XU = k -> length XN = k -> length YU = k -> length YN = k ->
  upward_k XU XN -> upward_k YU YN ->
  let '(ZU, ZN) := GenDefs.upward_sub_k prec emax nan_plus nan_minus nan_abs min_nl max_nl XU XN YU YN in
  let X := in_upward_k XU XN in
  let Y := in_upward_k YU YN in
  length ZU = k /\ length ZN = k /\
  upward_k ZU ZN /\
  (upward_empty_k ZU ZN <-> upward_empty_k XU XN \/ upward_empty_k YU YN) /\
  (forall x y : R, X x -> Y y -> in_upward_k ZU ZN (x - y)) /\
  (upward_bounded_k ZU ZN -> forall z : R, range_2 Rminus X Y z -> Rabs z <= omega prec emax).

Section Kernel.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus : float -> float -> nan_of.
Variable nan_abs : float -> nan_of.
Variable min_nl max_nl : float -> float -> float.
Hypothesis min_ok : IeeeUpwardOperations.min_nl_ok prec emax min_nl.
Hypothesis max_ok : IeeeUpwardOperations.max_nl_ok prec emax max_nl.
Local Set Default Proof Using "All".

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation RUf := (round radix2 fexp Zceil).
Notation Om := (omega prec emax).
Notation xv := (@xval prec emax).
Notation add_ru := (IeeeUpwardOperations.add_ru prec emax nan_plus).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation flt := (IeeeOperations.lt prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation cmax := (IeeeUpwardOperations.cmax prec emax).

Local Notation two_sum := (GenDefs.two_sum prec emax nan_plus nan_minus min_nl).
Local Notation rusum_bottom := (GenDefs.rusum_bottom prec emax nan_plus).
Local Notation two_sum_nonpos := (GenDefs.two_sum_nonpos prec emax nan_plus nan_minus min_nl max_nl).
Local Notation heads := (GenDefs.heads prec emax nan_plus nan_minus nan_abs min_nl).
Local Notation gather := (GenDefs.gather prec emax nan_plus nan_minus min_nl max_nl).
Local Notation zipw := (@GenDefs.zipw prec emax).
Local Notation renorm := (GenDefs.renorm prec emax nan_plus nan_minus min_nl max_nl).
Local Notation add_k_heads := (GenDefs.add_k_heads prec emax nan_plus nan_minus nan_abs min_nl max_nl).
Local Notation test := (GenDefs.test prec emax nan_plus).
Local Notation fallback_two := (GenDefs.fallback_two prec emax nan_plus nan_minus min_nl).
Local Notation safe_n := (GenDefs.safe_n prec emax nan_plus nan_minus min_nl max_nl).
Local Notation guard := (GenDefs.guard prec emax nan_plus nan_minus min_nl max_nl).
Local Notation clamp := (GenDefs.clamp prec emax nan_abs).
Local Notation specials_sum := (GenDefs.specials_sum prec emax nan_abs).
Local Notation add_lane := (GenDefs.add_lane prec emax nan_plus nan_minus nan_abs min_nl max_nl).
Local Notation upward_add_k := (GenDefs.upward_add_k prec emax nan_plus nan_minus nan_abs min_nl max_nl).

Local Notation fins := (GenSum.fins prec emax).
Local Notation nps := (GenSum.nps prec emax).
Local Notation last_ok := (GenSum.last_ok prec emax).
Local Notation psum := (GenSum.psum prec emax).
Local Notation ru_pairs := (IeeeUpward4SumSteps.ru_pairs prec emax).
Local Notation G x := (x prec emax _ _ nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok) (only parsing).
Local Notation S4 x := (x prec emax _ _ nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok) (only parsing).

(** * Lengths, on all values *)

Lemma safe_n_length : forall n (z : list float), (2 <= length z)%nat -> length (safe_n n z) = length z.
Proof.
induction n as [|n IH]; intros z Hz; cbn [GenDefs.safe_n]; destruct (test z); try reflexivity.
- destruct z as [|z0 [|z1 rest]]; cbn [length] in Hz; try lia. cbn [GenDefs.fallback_two].
  destruct (two_sum z0 (rusum_bottom (z1 :: rest))) as [h l]. cbn [length Nat.pred].
  rewrite repeat_length. reflexivity.
- rewrite IH; rewrite (GenSum.renorm_length prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok);
    try lia; reflexivity.
Qed.

Lemma specials_length : forall s0 g, length (specials_sum s0 g) = length g.
Proof.
intros s0 [|g0 gt]; [reflexivity|]. cbn [GenDefs.specials_sum GenDefs.clamp length].
rewrite length_map. reflexivity.
Qed.

Lemma add_k_heads_eq : forall (x0 x1 y0 : float) xs' ys,
  add_k_heads (x0 :: x1 :: xs') (y0 :: ys) =
  (let '(s0, cs) := heads x0 y0 (S (length xs')) in
   let ps := zipw two_sum_nonpos (x1 :: xs') ys in
   match gather cs ps [] [] with
   | t1 :: trest => let '(v, g) := two_sum s0 t1 in (s0, renorm two_sum (v :: g :: trest) (S (S (length xs'))))
   | [] => (s0, [])
   end).
Proof. reflexivity. Qed.

Lemma heads_fst : forall x0 y0 m, fst (heads x0 y0 m) = add_ru x0 y0.
Proof.
intros x0 y0 m. unfold GenDefs.heads. destruct (two_sum x0 y0) as [s c1] eqn:E.
replace s with (fst (two_sum x0 y0)) by (rewrite E; reflexivity).
destruct m as [|[|m]]; reflexivity.
Qed.

Lemma gather_nonempty : forall cs ps e c, gather cs ps e c <> [].
Proof.
intros [|c cs] ps e cr; cbn [GenDefs.gather]; [discriminate|].
destruct ps as [|[s e'] ps]; [discriminate|].
match goal with |- context [GenDefs.tsn_from ?a ?b ?c ?d ?e ?f ?g ?h] =>
  destruct (GenDefs.tsn_from a b c d e f g h) end.
discriminate.
Qed.

(* On all values: the heads' sum, the length, and a NaN head that propagates. *)
Lemma add_k_heads_any : forall (x0 x1 y0 : float) xs' ys,
  fst (add_k_heads (x0 :: x1 :: xs') (y0 :: ys)) = add_ru x0 y0 /\
  length (snd (add_k_heads (x0 :: x1 :: xs') (y0 :: ys))) = S (S (length xs')) /\
  (nan (add_ru x0 y0) -> nan (hd pzero (snd (add_k_heads (x0 :: x1 :: xs') (y0 :: ys))))).
Proof.
intros x0 x1 y0 xs' ys. rewrite add_k_heads_eq.
assert (Hf := heads_fst x0 y0 (S (length xs'))).
destruct (heads x0 y0 (S (length xs'))) as [s0 cs]. cbn [fst] in Hf. subst s0.
cbv beta iota zeta.
destruct (gather cs (zipw two_sum_nonpos (x1 :: xs') ys) [] []) as [|t1 trest] eqn:Eg.
- elim (gather_nonempty _ _ _ _ Eg).
- destruct (two_sum (add_ru x0 y0) t1) as [v g] eqn:Ets. cbn [fst snd].
  split; [reflexivity|].
  split; [apply (GenSum.renorm_length prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok); lia|].
  intros N. apply (GenSum.renorm_ts_nan prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok); [lia|].
  replace v with (fst (two_sum (add_ru x0 y0) t1)) by (rewrite Ets; reflexivity).
  apply add_ru_nan_l. exact N.
Qed.

(** * The network on finite operands *)

Lemma add_k_heads_ok : forall (x0 y0 : float) (xs ys : list float),
  length xs = length ys -> xs <> [] -> finite x0 -> finite y0 -> val x0 + val y0 <= Om ->
  fins xs -> nps xs -> fins ys -> nps ys ->
  finite (fst (add_k_heads (x0 :: xs) (y0 :: ys))) /\
  fins (snd (add_k_heads (x0 :: xs) (y0 :: ys))) /\
  nps (tl (snd (add_k_heads (x0 :: xs) (y0 :: ys)))) /\
  val x0 + val y0 + val_k xs + val_k ys <= val_k (snd (add_k_heads (x0 :: xs) (y0 :: ys))) /\
  last_ok (snd (add_k_heads (x0 :: xs) (y0 :: ys))).
Proof.
intros x0 y0 [|x1 xs'] ys Len NE Fx Fy K Fxs Nxs Fys Nys; [elim NE; reflexivity|].
rewrite add_k_heads_eq.
destruct (heads x0 y0 (S (length xs'))) as [s0 cs] eqn:Eh.
cbv beta iota zeta.
destruct (G GenSum.heads_ok x0 y0 _ s0 cs Eh Fx Fy K) as [Fs [Fcs [Ncs [Lh [Lcs _]]]]].
destruct (G GenSum.zipw_ok (x1 :: xs') ys Len Fxs Nxs Fys Nys) as [Pp [Lp Lnp]].
assert (LenC : length cs = length (zipw two_sum_nonpos (x1 :: xs') ys)).
{ rewrite Lcs, Lnp. cbn [length]. lia. }
destruct (G GenSum.gather_ok cs (zipw two_sum_nonpos (x1 :: xs') ys) [] [] LenC Fcs Ncs Pp
            (Forall_nil _) (Forall_nil _) (Forall_nil _) (Forall_nil _)) as [Fg [Ng [Lg Lng]]].
destruct (gather cs (zipw two_sum_nonpos (x1 :: xs') ys) [] []) as [|t1 trest] eqn:Eg.
{ cbn [length] in Lng. discriminate. }
inversion Fg as [|? ? Ft1 Ftr]; subst. inversion Ng as [|? ? Nt1 Ntr]; subst.
assert (Ks := S4 IeeeUpward4SumSteps.val_Om s0).
destruct (two_sum s0 t1) as [v g] eqn:Ets.
destruct (G GenSum.ts_ok s0 t1 v g Ets Fs Ft1 ltac:(lra)) as [Fv [Fgg [Ngg [Lts [_ [Mv _]]]]]].
destruct (G GenSum.renorm_ts_ok (S (S (length xs'))) v (g :: trest) ltac:(lia) Fv
            ltac:(constructor; assumption) ltac:(constructor; assumption)) as [Len' [F [N [_ [L C]]]]].
cbn [fst snd]. split; [exact Fs|]. split; [exact F|]. split; [exact N|]. split; [|exact C].
rewrite !(G GenSum.vk_cons) in L. rewrite !(G GenSum.vk_cons), (G GenSum.vk_nil) in Lg.
lra.
Qed.

(** * The specials *)

Lemma specials_fin : forall (s0 g0 : float) gt, finite s0 -> finite g0 ->
  specials_sum s0 (g0 :: gt) = g0 :: map (fun a => if negb (Rlt_bool (Rabs (val g0)) Om) then pzero else a) gt.
Proof.
intros s0 g0 gt Fs Fg. cbn [GenDefs.specials_sum GenDefs.clamp].
assert (Hs : feq s0 pinf = false) by (rewrite (eq_xval prec emax), (upward_xval_finite prec emax s0 Fs); reflexivity).
rewrite Hs. cbv beta iota zeta.
assert (K : flt (fabs g0) cmax = Rlt_bool (Rabs (val g0)) Om).
{ destruct (flt (fabs g0) cmax) eqn:K.
  - apply (IeeeUpwardOps2.lt_abs_cmax prec emax nan_abs) in K. destruct K as [_ K].
    rewrite (Rlt_bool_true _ _ K). reflexivity.
  - destruct (Rlt_bool_spec (Rabs (val g0)) Om) as [Q|Q]; [|reflexivity].
    rewrite (proj2 (IeeeUpwardOps2.lt_abs_cmax prec emax nan_abs g0) (conj Fg Q)) in K.
    discriminate K. }
rewrite K. reflexivity.
Qed.

Lemma specials_pinf : forall (g0 : float) gt,
  specials_sum pinf (g0 :: gt) = pinf :: map (fun _ => pzero) gt.
Proof.
intros g0 gt. cbn [GenDefs.specials_sum GenDefs.clamp].
assert (Hs : feq pinf pinf = true) by (rewrite (eq_xval prec emax); reflexivity). rewrite Hs.
cbv beta iota zeta.
assert (K : flt (fabs pinf) cmax = false).
{ destruct (flt (fabs pinf) cmax) eqn:K; [|reflexivity].
  apply (IeeeUpwardOps2.lt_abs_cmax prec emax nan_abs) in K. destruct K as [K _]. discriminate K. }
rewrite K. reflexivity.
Qed.

Lemma specials_nan : forall (s0 g0 : float) gt, nan s0 -> nan g0 ->
  specials_sum s0 (g0 :: gt) = g0 :: map (fun _ => pzero) gt.
Proof.
intros s0 g0 gt Ns Ng. cbn [GenDefs.specials_sum GenDefs.clamp].
assert (Hs : feq s0 pinf = false)
  by (rewrite (eq_xval prec emax), (proj2 (upward_xval_nan prec emax s0) Ns); reflexivity).
rewrite Hs. cbv beta iota zeta.
assert (K : flt (fabs g0) cmax = false).
{ destruct (flt (fabs g0) cmax) eqn:K; [|reflexivity].
  apply (IeeeUpwardOps2.lt_abs_cmax prec emax nan_abs) in K. destruct K as [K _].
  elim (IeeeUpwardOps2.upward_nan_finite prec emax g0 Ng K). }
rewrite K. reflexivity.
Qed.

Lemma zeros_map : forall (l : list float), Forall (fun a => zero a) (map (fun _ => pzero) l).
Proof. induction l; constructor; [exists false; reflexivity|assumption]. Qed.

Lemma pinf_bound : forall (V : xreal) (l : list float), V <> XNaN ->
  upward_bound_k (pinf :: map (fun _ => pzero) l) /\ xle V (xval_k (pinf :: map (fun _ => pzero) l)) = true.
Proof.
intros V l N. split.
- right. split; [reflexivity|apply zeros_map].
- change (xval_k (pinf :: map (fun _ => pzero) l)) with (XInf false).
  destruct V as [|[|]|r]; try reflexivity. elim N. reflexivity.
Qed.

Lemma upper_pairs_nps : forall l (h : float), upper_pairs (h :: l) -> nps l.
Proof.
induction l as [|a l IH]; intros h P; constructor.
- exact (S4 IeeeUpward4SumSteps.upper_pair_nonpos h a (proj1 P)).
- exact (IH a (proj2 P)).
Qed.

(** * One lane, on all values *)

Theorem add_lane_ok : forall x y : list float, length x = length y -> (2 <= length x)%nat ->
  length (add_lane x y) = length x /\
  (nan (hd pzero x) \/ nan (hd pzero y) ->
   nan (hd pzero (add_lane x y)) /\ Forall (fun a => zero a) (tl (add_lane x y))) /\
  (upward_bound_k x -> upward_bound_k y ->
   upward_bound_k (add_lane x y) /\ xle (xadd (xval_k x) (xval_k y)) (xval_k (add_lane x y)) = true).
Proof.
intros x y Len Hk.
destruct x as [|x0 [|x1 xs']]; cbn [length] in Hk; try lia.
destruct y as [|y0 ys]; [discriminate|].
destruct ys as [|y1 ys']; [cbn [length] in Len; lia|].
injection Len as Len.
unfold GenDefs.add_lane.
destruct (add_k_heads_any x0 x1 y0 xs' (y1 :: ys')) as [Hs [Hl Hn]].
destruct (add_k_heads (x0 :: x1 :: xs') (y0 :: y1 :: ys')) as [s0 z] eqn:Ez.
cbn [fst snd] in Hs, Hl, Hn. subst s0.
assert (Gl : length (guard z) = length z) by (unfold GenDefs.guard; apply safe_n_length; lia).
destruct (guard z) as [|g0 gt] eqn:Eg; [cbn [length] in Gl; lia|].
split; [rewrite specials_length; cbn [length] in *; lia|].
split.
- (* a NaN operand: a NaN head, the later limbs zeros *)
  intros N. cbn [hd] in N.
  assert (Ns : nan (add_ru x0 y0)) by (destruct N as [N|N]; [apply add_ru_nan_l|apply add_ru_nan_r]; exact N).
  assert (Ng : nan g0).
  { replace g0 with (hd pzero (guard z)) by (rewrite Eg; reflexivity). unfold GenDefs.guard.
    apply (GenSum.safe_n_nan prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok); [lia|exact (Hn Ns)]. }
  rewrite (specials_nan _ g0 gt Ns Ng). split; [exact Ng|apply zeros_map].
- intros Bx By.
  assert (NN := S4 IeeeUpward4SumLane.bounds_xadd_not_nan _ _ _ _ Bx By).
  destruct (upward_bound_k_cases prec emax x0 (x1 :: xs') Bx) as [[Px [Vx _]]|[Ex [_ [Vx _]]]].
  2:{ assert (P : add_ru x0 y0 = pinf).
      { apply (IeeeUpward4SumLane.add_ru_pinf_l prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok);
          [exact Ex|exact (IeeeUpward4SumLane.bound_k_not_nan prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok _ _ By)
          |exact (IeeeUpward4SumLane.bound_k_not_ninf prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok _ _ By)]. }
      rewrite P, specials_pinf. apply pinf_bound. exact NN. }
  destruct (upward_bound_k_cases prec emax y0 (y1 :: ys') By) as [[Py [Vy _]]|[Ey [_ [Vy _]]]].
  2:{ assert (P : add_ru x0 y0 = pinf).
      { apply (IeeeUpward4SumLane.add_ru_pinf_r prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok);
          [exact Ey|exact (IeeeUpward4SumLane.bound_k_not_nan prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok _ _ Bx)
          |exact (IeeeUpward4SumLane.bound_k_not_ninf prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok _ _ Bx)]. }
      rewrite P, specials_pinf. apply pinf_bound. exact NN. }
  destruct (upper_exp_finite prec emax _ _ Px) as [Fx Fxs].
  destruct (upper_exp_finite prec emax _ _ Py) as [Fy Fys].
  assert (Nxs : nps (x1 :: xs')) by (pose proof Px as [_ [P _]]; exact (upper_pairs_nps _ x0 P)).
  assert (Nys : nps (y1 :: ys')) by (pose proof Py as [_ [P _]]; exact (upper_pairs_nps _ y0 P)).
  destruct (Rle_or_lt (val x0 + val y0) Om) as [K|K].
  2:{ rewrite (IeeeUpward4SumLane.add_ru_over prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok
                 x0 y0 Fx Fy K), specials_pinf.
      apply pinf_bound. exact NN. }
  destruct (add_k_heads_ok x0 y0 (x1 :: xs') (y1 :: ys') ltac:(cbn [length]; lia) ltac:(discriminate)
              Fx Fy K Fxs Nxs Fys Nys) as [Fs [Fz [Nz [Lz Cz]]]].
  rewrite Ez in Fs, Fz, Nz, Lz, Cz. cbn [fst snd] in Fs, Fz, Nz, Lz, Cz.
  assert (Hz : (2 <= length z)%nat) by lia.
  destruct (G GenSum.guard_ok (Nat.max 1 (length z - 2)) z _ Hz Fz Nz Lz Cz) as [_ [Fg [Ng [Sg Pg]]]].
  fold (guard z) in Fg, Ng, Sg, Pg. rewrite Eg in Fg, Ng, Sg, Pg.
  inversion Fg as [|? ? Fg0 Fgt]; subst. cbn [tl hd] in Ng, Pg.
  rewrite (specials_fin _ g0 gt Fs Fg0).
  rewrite Vx, Vy. cbn [xadd].
  apply (S4 IeeeUpward4SumSteps.specials_k); try assumption; [|reflexivity].
  change (val_k (x0 :: x1 :: xs')) with (val x0 + val_k (x1 :: xs')).
  change (val_k (y0 :: y1 :: ys')) with (val y0 + val_k (y1 :: ys')).
  lra.
Qed.

(** * The interval *)

(* The guard's select on both lanes' tests is the per-lane guard. *)
Lemma upward_add_k_lanes : forall XU XN YU YN,
  upward_add_k XU XN YU YN = (add_lane XU YU, add_lane XN YN).
Proof.
intros XU XN YU YN. unfold GenDefs.upward_add_k, GenDefs.add_lane.
destruct (add_k_heads XU YU) as [su zu]. destruct (add_k_heads XN YN) as [sn zn].
destruct (test zu) eqn:Tu; destruct (test zn) eqn:Tn; cbn [andb]; try reflexivity.
unfold GenDefs.guard. rewrite !(G GenSum.safe_n_pass); auto.
Qed.

End Kernel.

(* Two lanes of the empty set: NaN heads, zeros after. *)
Lemma empty_of_lanes_k : forall (prec emax : Z) (zu zn : binary_float prec emax) zus zns,
  nan zu /\ Forall (fun a => zero a) zus -> nan zn /\ Forall (fun a => zero a) zns ->
  upward_empty_k (zu :: zus) (zn :: zns).
Proof.
intros prec emax zu zn zus zns [Nu Zu] [Nn Zn]. split; [exact Nu|]. split; [exact Nn|].
split; eapply Forall_impl; try eassumption; intros a Z; right; exact Z.
Qed.

Theorem upward_add_k_correct : upward_add_k_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax k XU XN YU YN
  Hk LXU LXN LYU LYN CX CY.
rewrite (upward_add_k_lanes prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax).
destruct (add_lane_ok prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax XU YU
            ltac:(lia) ltac:(lia)) as [LU [NU BU]].
destruct (add_lane_ok prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax XN YN
            ltac:(lia) ltac:(lia)) as [LN [NN BN]].
revert LU NU BU LN NN BN.
generalize (GenDefs.add_lane prec emax nan_plus nan_minus nan_abs min_nl max_nl XU YU)
           (GenDefs.add_lane prec emax nan_plus nan_minus nan_abs min_nl max_nl XN YN).
intros ZU ZN LU NU BU LN NN BN. cbv beta iota zeta.
split; [lia|]. split; [lia|].
destruct XU as [|xu xus]; [cbn in LXU; lia|]. destruct XN as [|xn xns]; [cbn in LXN; lia|].
destruct YU as [|yu yus]; [cbn in LYU; lia|]. destruct YN as [|yn yns]; [cbn in LYN; lia|].
destruct ZU as [|zu zus]; [cbn in LU; lia|]. destruct ZN as [|zn zns]; [cbn in LN; lia|].
apply (upwardk_binary_facts prec emax Rplus xu xn yu yn zu zn xus xns yus yns zus zns
         (xadd (xopp (xval_k (xn :: xns))) (xopp (xval_k (yn :: yns))))
         (xadd (xval_k (xu :: xus)) (xval_k (yu :: yus))) CX CY).
- intros EXY.
  assert (Nu : nan xu \/ nan yu) by (destruct EXY as [[N _]|[N _]]; [left|right]; exact N).
  assert (Nn : nan xn \/ nan yn) by (destruct EXY as [[_ [N _]]|[_ [N _]]]; [left|right]; exact N).
  exact (empty_of_lanes_k prec emax _ _ _ _ (NU Nu) (NN Nn)).
- intros NX NY. pose proof NX as [Bxu [Bxn Xx]]. pose proof NY as [Byu [Byn Xy]].
  destruct (BU Bxu Byu) as [Bu Lu]. destruct (BN Bxn Byn) as [Bn Ln].
  split; [exact (range_add_lower _ _ _ _ Xx Xy)|].
  split; [exact (range_add_upper _ _ _ _ Xx Xy)|].
  split; [exact Bu|split; [exact Bn|split; [|exact Lu]]].
  rewrite xadd_opp. apply xle_opp. exact Ln.
Qed.

Theorem upward_sub_k_correct : upward_sub_k_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax k XU XN YU YN
  Hk LXU LXN LYU LYN CX CY.
unfold GenDefs.upward_sub_k.
rewrite (upward_add_k_lanes prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax).
destruct (add_lane_ok prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax XU YN
            ltac:(lia) ltac:(lia)) as [LU [NU BU]].
destruct (add_lane_ok prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax XN YU
            ltac:(lia) ltac:(lia)) as [LN [NN BN]].
revert LU NU BU LN NN BN.
generalize (GenDefs.add_lane prec emax nan_plus nan_minus nan_abs min_nl max_nl XU YN)
           (GenDefs.add_lane prec emax nan_plus nan_minus nan_abs min_nl max_nl XN YU).
intros ZU ZN LU NU BU LN NN BN. cbv beta iota zeta.
split; [lia|]. split; [lia|].
destruct XU as [|xu xus]; [cbn in LXU; lia|]. destruct XN as [|xn xns]; [cbn in LXN; lia|].
destruct YU as [|yu yus]; [cbn in LYU; lia|]. destruct YN as [|yn yns]; [cbn in LYN; lia|].
destruct ZU as [|zu zus]; [cbn in LU; lia|]. destruct ZN as [|zn zns]; [cbn in LN; lia|].
apply (upwardk_binary_facts prec emax Rminus xu xn yu yn zu zn xus xns yus yns zus zns
         (xadd (xopp (xval_k (xn :: xns))) (xopp (xval_k (yu :: yus))))
         (xadd (xval_k (xu :: xus)) (xval_k (yn :: yns))) CX CY).
- intros EXY.
  assert (Nu : nan xu \/ nan yn) by (destruct EXY as [[N _]|[_ [N _]]]; [left|right]; exact N).
  assert (Nn : nan xn \/ nan yu) by (destruct EXY as [[_ [N _]]|[N _]]; [left|right]; exact N).
  exact (empty_of_lanes_k prec emax _ _ _ _ (NU Nu) (NN Nn)).
- intros NX NY. pose proof NX as [Bxu [Bxn Xx]]. pose proof NY as [Byu [Byn Xy]].
  destruct (BU Bxu Byn) as [Bu Lu]. destruct (BN Bxn Byu) as [Bn Ln].
  split; [exact (range_sub_lower _ _ _ _ Xx Xy)|].
  split; [generalize (range_sub_upper _ _ _ _ Xx Xy); rewrite xopp_involutive; intros K; exact K|].
  split; [exact Bu|split; [exact Bn|split; [|exact Lu]]].
  rewrite xadd_opp. apply xle_opp. exact Ln.
Qed.
