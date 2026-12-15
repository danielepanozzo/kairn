(* Stage S1: the IEEE-model theorems of the interval kernels of this file.

   The roundings of an interval to integers, in the IEEE model, on all values:
   interval_floor_k, interval_ceil_k, interval_trunc_k, interval_round_even_k and
   interval_round_away_k, with bounds of one limb (k = 1) and of two limbs (k = 2) (stage S1
   listing). Each applies the rounding of a number to each bound (floor_1 ... round_away_1,
   floor_2 ... round_away_2); those of two limbs return the empty set ((+infinity, +0),
   (-infinity, +0)) themselves when the leading limb of the lower bound is not below
   +infinity.

   Notation as in IeeeInterval1.v and IeeeIntervalExact.v: xval and xval_2 are the extended
   real numbers a limb and a canonical 2-limb value stand for; xint f is the rounding f to an
   integer on the extended real numbers, an infinity or a NaN unchanged (IeeeVocabulary.v); an
   interval, its members, its emptiness and the bounds of a set of real numbers are those of
   IeeeIntervalVocabulary.v. f is one of Flocq's Zfloor, Zceil, Ztrunc, ZnearestE (to nearest,
   ties to even) and ZnearestA (to nearest, ties away from zero). X is the operand and Z the
   result.

   What is proved. For a canonical X, from precision 2, and for two limbs in the wide format
   2 prec < emax that the statements of floor_2 ... round_away_2 ask for:
     I1  Z is canonical;
     I2  Z is empty exactly when X is;
     I3  f(x) is a member of Z for every member x of X, unbounded X included;
     I4  for a nonempty X, the bounds of Z are the bounds of the exact range {f(x) : x in X}.
         Since f is nondecreasing these are f of the bounds of X, an infinite bound of X
         staying that infinity (range_int_lower, range_int_upper);
     I5  for a bounded X, Z is bounded exactly when every member of the exact range is at
         most Omega (one limb) or 2^emax (two limbs) in magnitude: both sides hold.
   The theorems K_correct at the end of the file establish the generated statements
   (proofs/gen/IeeeStatements.v).

   What they rest on: the statements of the roundings of a number, proved in IeeeExactOne.v
   and IeeeExactTwo.v. For one limb, xval (f_1 a) = xround RN (xint f (xval a)); for two
   limbs, f_2 of a canonical value is canonical and xval_2 (f_2 x0 x1) = xint f (xval_2 x0 x1).
   For one limb the rounding to nearest and the overflow of xround change nothing here: f of
   a number of the format is a number of the format below 2^emax in magnitude
   (rnd_format_float). Either the number is at least 2^(prec - 1) in magnitude, and then it
   is an integer, which f returns; or it is smaller, and then f of it is an integer of
   magnitude at most 2^(prec - 1), a number of the format.

   The proofs. Everything is said first of extended real numbers, for any rounding to an
   integer of Flocq (Valid_rnd: nondecreasing, and an integer unchanged), which returns the
   integer just below or just above its operand (Zrnd_DN_or_UP), so less than 1 away from
   it. xint f maps a member x of [a, b] to the member f(x) of [xint f a, xint f b]
   (xint_member); the lower bound of the exact range of f on a nonempty [a, b] is xint f a,
   since f(a) is the image of the member a when a is a real number, and when a = -infinity
   the images f(x) < x + 1 of the members x go below every real number; the upper bound
   likewise. Then one theorem for each number of limbs, for any kernel of which the
   statement of the rounding of a number holds (interval_round_1_all, interval_round_2_all),
   and each K_correct is that theorem at the kernel of its rounding of a number. *)
From Stdlib Require Import Reals ZArith Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Model Statements IeeeStatements.
From Kairn Require Import Format Normalized IeeeBridge IeeeVocabulary IeeeOps IeeeExt IeeeFull.
From Kairn Require Import Rectangle IeeeDirected IeeeIntervalVocabulary IeeeInterval1 IeeeInterval2.
From Kairn Require Import IeeeBallConvert IeeeIntervalExact.
From Kairn Require IeeeExactOne IeeeExactTwo.
From Kairn Require IeeeOperations.
From Kairn.Gen Require IeeeModel.
Open Scope R_scope.

(** * A rounding to an integer, on extended real numbers *)

Section Rnd.
Variable rnd : R -> Z.
Context {valid_rnd_ : Valid_rnd rnd}.

(* f is nondecreasing, and less than 1 away from its operand. *)
Lemma rnd_le : forall x y : R, x <= y -> IZR (rnd x) <= IZR (rnd y).
Proof. intros x y H. apply IZR_le. exact (@Zrnd_le rnd valid_rnd_ x y H). Qed.

Lemma rnd_near : forall x : R, x - 1 < IZR (rnd x) < x + 1.
Proof.
intros x. generalize (Zfloor_lb x) (Zfloor_ub x) (Zceil_ub x) (Zceil_lb x). intros A B C D.
destruct (@Zrnd_DN_or_UP rnd valid_rnd_ x) as [E|E]; rewrite E; lra.
Qed.

(* xint f is an infinity exactly when its operand is that infinity. *)
Lemma xint_inf : forall (a : xreal) (s : bool), xint rnd a = XInf s <-> a = XInf s.
Proof. intros [|s'|r] s; cbn [xint]; split; intros H; trivial; discriminate H. Qed.

(* A member x of [a, b] gives the member f(x) of [xint f a, xint f b]. *)
Lemma xint_member :
  forall (a b : xreal) (x : R),
  xmember a b x -> xmember (xint rnd a) (xint rnd b) (IZR (rnd x)).
Proof.
intros a b x [H K]. split.
- destruct a as [|[|]|r]; cbn [xint xle] in H |- *; trivial.
  apply Rle_bool_true. apply rnd_le. now apply Rle_bool_inv.
- destruct b as [|[|]|r]; cbn [xint xle] in K |- *; trivial.
  apply Rle_bool_true. apply rnd_le. now apply Rle_bool_inv.
Qed.

Lemma xint_nonempty :
  forall a b : xreal, xnonempty a b -> xnonempty (xint rnd a) (xint rnd b).
Proof.
intros a b H. destruct (xnonempty_member a b H) as [x Hx].
exact (xmember_nonempty _ _ _ (xint_member a b x Hx)).
Qed.

(* The bounds of the exact range of f on a nonempty [a, b] are xint f a and xint f b. *)
Lemma range_int_lower :
  forall a b : xreal, xnonempty a b ->
  range_lower (range_1 (fun x : R => IZR (rnd x)) (xmember a b)) (xint rnd a).
Proof.
intros a b H. split.
- intros z [x [Hx E]]. rewrite E. exact (proj1 (xint_member a b x Hx)).
- intros t Ht. assert (Na := proj1 (proj2 H)).
  destruct a as [|[|]|r]; cbn in Na; try discriminate Na.
  + (* a = -infinity: f(x) < x + 1 for members x as low as one likes *)
    destruct (xmember_approach_lower _ _ H (t - 1) eq_refl) as [x [X1 X2]].
    exists (IZR (rnd x)). split; [exists x; split; [exact X1|reflexivity]|].
    generalize (rnd_near x). lra.
  + (* a real: f(a) is the image of the member a *)
    cbn [xint xlt] in Ht. apply Rlt_bool_inv in Ht. exists (IZR (rnd r)).
    split; [exists r; split; [exact (xmember_lower r b H)|reflexivity]|exact Ht].
Qed.

Lemma range_int_upper :
  forall a b : xreal, xnonempty a b ->
  range_upper (range_1 (fun x : R => IZR (rnd x)) (xmember a b)) (xint rnd b).
Proof.
intros a b H. split.
- intros z [x [Hx E]]. rewrite E. exact (proj2 (xint_member a b x Hx)).
- intros t Ht. assert (Nb := proj2 (proj2 H)).
  destruct b as [|[|]|r]; cbn in Nb; try discriminate Nb.
  + (* b = +infinity: f(x) > x - 1 for members x as high as one likes *)
    destruct (xmember_approach_upper _ _ H (t + 1) eq_refl) as [x [X1 X2]].
    exists (IZR (rnd x)). split; [exists x; split; [exact X1|reflexivity]|].
    generalize (rnd_near x). lra.
  + (* b real: f(b) is the image of the member b *)
    cbn [xint xlt] in Ht. apply Rlt_bool_inv in Ht. exists (IZR (rnd r)).
    split; [exists r; split; [exact (xmember_upper a r H)|reflexivity]|exact Ht].
Qed.

End Rnd.

(** * Limbs *)

Section IeeeRound.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation fin x := (is_finite prec emax x = true).
Notation b2r := (B2R prec emax).
Notation flt := (IeeeOperations.lt prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation ninf := (B754_infinity prec emax true).
Notation xv := (@xval prec emax).
Notation xv2 := (@xval_2 prec emax).
Notation Om := (Omega prec emax).

Let Hprec : (0 < prec)%Z.
Proof. exact prec_gt_0_. Qed.
Let Hemax : (prec < emax)%Z.
Proof. exact prec_lt_emax_. Qed.

Variable rnd : R -> Z.
Context {valid_rnd_ : Valid_rnd rnd}.

(* f of a number of the format is a number of the format, below 2^emax in magnitude. A
   number at least 2^(prec - 1) in magnitude has an exponent at least 0, so it is an integer,
   which f returns; f of a smaller number is an integer of magnitude at most 2^(prec - 1). *)
Lemma rnd_format_float :
  forall a : float,
  format (IZR (rnd (b2r a))) /\ Rabs (IZR (rnd (b2r a))) < bpow radix2 emax.
Proof.
intros a. generalize (b2r_format prec emax a) (b2r_Omega prec emax a). generalize (b2r a).
intros v Fv Bv.
assert (P1 : 0 < bpow radix2 (prec - 1)) by apply bpow_gt_0.
assert (T : bpow radix2 (prec - 1) < bpow radix2 emax) by (apply bpow_lt; lia).
destruct (Rlt_le_dec (Rabs v) (bpow radix2 (prec - 1))) as [S|S].
- (* below 2^(prec - 1) *)
  assert (EN : IZR ((radix2 ^ (prec - 1))%Z) = bpow radix2 (prec - 1))
    by (apply IZR_Zpower; lia).
  apply Rabs_lt_inv in S.
  assert (L : (- (radix2 ^ (prec - 1)) <= Zfloor v)%Z).
  { apply Zfloor_lub. rewrite opp_IZR, EN. lra. }
  assert (U : (Zceil v <= radix2 ^ (prec - 1))%Z).
  { apply Zceil_glb. rewrite EN. lra. }
  assert (FC : (Zfloor v <= Zceil v)%Z).
  { apply le_IZR. generalize (Zfloor_lb v) (Zceil_ub v). lra. }
  assert (BZ : (- (radix2 ^ (prec - 1)) <= rnd v <= radix2 ^ (prec - 1))%Z).
  { destruct (@Zrnd_DN_or_UP rnd valid_rnd_ v) as [E|E]; rewrite E; lia. }
  assert (BR : Rabs (IZR (rnd v)) <= bpow radix2 (prec - 1)).
  { rewrite <- EN. apply Rabs_le. rewrite <- opp_IZR.
    split; apply IZR_le; lia. }
  split.
  + apply generic_format_FLT. apply (FLT_spec _ _ _ _ (Float radix2 (rnd v) 0)).
    * unfold F2R. simpl. ring.
    * change (Fnum (Float radix2 (rnd v) 0)) with (rnd v).
      apply lt_IZR. rewrite abs_IZR, IZR_Zpower by lia.
      apply Rle_lt_trans with (1 := BR). apply bpow_lt. lia.
    * change (Fexp (Float radix2 (rnd v) 0)) with 0%Z. lia.
  + lra.
- (* at least 2^(prec - 1): an integer *)
  assert (M : (prec <= mag radix2 v)%Z) by (apply mag_ge_bpow; exact S).
  assert (C : (0 <= cexp radix2 fexp v)%Z) by (unfold cexp, FLT_exp; lia).
  assert (E : v = IZR ((Ztrunc (scaled_mantissa radix2 fexp v) * radix2 ^ cexp radix2 fexp v)%Z)).
  { rewrite mult_IZR, IZR_Zpower by exact C. exact Fv. }
  assert (R : IZR (rnd v) = v).
  { revert E. generalize (Ztrunc (scaled_mantissa radix2 fexp v) * radix2 ^ cexp radix2 fexp v)%Z.
    intros n E. rewrite E, (@Zrnd_IZR rnd valid_rnd_). reflexivity. }
  rewrite R. split; [exact Fv|].
  apply Rabs_lt. generalize (Omega_lt_top prec emax). lra.
Qed.

(* Hence the rounding to nearest and the overflow of xround leave f of a limb as it is. *)
Lemma xround_xint :
  forall a : float,
  xround emax (RN (ieee_emin prec emax) prec) (xint rnd (xv a)) = xint rnd (xv a).
Proof.
intros a.
destruct (xval_cases prec emax a) as [[_ E]|[[s E]|E]]; rewrite E; cbn [xint xround]; trivial.
destruct (rnd_format_float a) as [Fm B].
unfold RN, ieee_emin.
rewrite (@round_generic radix2 fexp (Znearest tie_even) (valid_rnd_N tie_even) _ Fm).
unfold overflow_of. now rewrite Rlt_bool_true by exact B.
Qed.

(** ** Bounds of one limb *)

(* round1 is a rounding of a number of one limb to an integer by f, as its statement says. *)
Variable round1 : float -> float.
Hypothesis round1_xval :
  forall a : float,
  xv (round1 a) = xround emax (RN (ieee_emin prec emax) prec) (xint rnd (xv a)).

Lemma round1_xint : forall a : float, xv (round1 a) = xint rnd (xv a).
Proof. intros a. rewrite round1_xval. apply xround_xint. Qed.

(* round1 on each bound, for a canonical operand: I1 to I5. *)
Theorem interval_round_1_all :
  forall xl xu : float,
  interval_1 xl xu ->
  interval_1 (round1 xl) (round1 xu) /\
  (interval_empty_1 (round1 xl) (round1 xu) <-> interval_empty_1 xl xu) /\
  (forall x : R, in_interval_1 xl xu x ->
   in_interval_1 (round1 xl) (round1 xu) (IZR (rnd x))) /\
  (interval_nonempty_1 xl xu ->
   forall lo hi : xreal,
   range_lower (range_1 (fun x : R => IZR (rnd x)) (in_interval_1 xl xu)) lo ->
   range_upper (range_1 (fun x : R => IZR (rnd x)) (in_interval_1 xl xu)) hi ->
   xval (round1 xl) = lo /\ xval (round1 xu) = hi) /\
  (interval_bounded_1 xl xu ->
   (interval_bounded_1 (round1 xl) (round1 xu) <->
    forall z : R,
    range_1 (fun x : R => IZR (rnd x)) (in_interval_1 xl xu) z ->
    Rabs z <= omega prec emax)).
Proof.
intros xl xu CX.
assert (El := round1_xint xl). assert (Eu := round1_xint xu).
assert (I3 : forall x : R, in_interval_1 xl xu x ->
             in_interval_1 (round1 xl) (round1 xu) (IZR (rnd x))).
{ intros x Hx. unfold in_interval_1 in *. rewrite El, Eu. now apply xint_member. }
assert (I2 : interval_empty_1 (round1 xl) (round1 xu) <-> interval_empty_1 xl xu).
{ rewrite 2!(interval_empty_1_xval prec emax), El, Eu, 2!xint_inf. tauto. }
split; [|split; [exact I2|split; [exact I3|split]]].
- (* I1 *)
  destruct CX as [E|N]; [left; now apply I2|right].
  unfold interval_nonempty_1 in *. rewrite El, Eu. now apply xint_nonempty.
- (* I4 *)
  intros NX lo hi Hlo Hhi.
  destruct (xnonempty_member _ _ NX) as [mx Mx].
  assert (Ex : exists z : R, range_1 (fun x : R => IZR (rnd x)) (in_interval_1 xl xu) z).
  { exists (IZR (rnd mx)), mx. split; [exact Mx|reflexivity]. }
  rewrite El, Eu. split.
  + exact (range_lower_unique _ _ _ Ex (range_int_lower rnd _ _ NX) Hlo).
  + exact (range_upper_unique _ _ _ Ex (range_int_upper rnd _ _ NX) Hhi).
- (* I5 *)
  intros [Fl Fu].
  assert (BZ : interval_bounded_1 (round1 xl) (round1 xu)).
  { split.
    + apply (xval_fin_inv prec emax (round1 xl) (IZR (rnd (b2r xl)))).
      rewrite El, (xval_fin prec emax xl Fl). reflexivity.
    + apply (xval_fin_inv prec emax (round1 xu) (IZR (rnd (b2r xu)))).
      rewrite Eu, (xval_fin prec emax xu Fu). reflexivity. }
  split; [intros _ z [x [Hx E]]|intros _; exact BZ].
  rewrite E. exact (bounded_within prec emax _ _ _ BZ (I3 x Hx)).
Qed.

(** ** Bounds of two limbs *)

(* A canonical 2-limb value that stands for a real number has a finite leading limb. *)
Lemma xval_2_real_lead : forall (x0 x1 : float) (r : R), xv2 x0 x1 = XFin r -> fin x0.
Proof.
intros x0 x1 r. unfold xval_2.
destruct (is_finite prec emax x0); [intros _; reflexivity|].
destruct (is_nan prec emax x0); intros H; discriminate H.
Qed.

(* round2 is a rounding of a 2-limb value to an integer by f, as its statement says. *)
Variable nan_opp : float -> nan_of.
Notation neg := (IeeeOperations.neg prec emax nan_opp).
Variable round2 : float -> float -> float * float.
Hypothesis round2_xval :
  forall x0 x1 : float, canonical_2 x0 x1 ->
  let '(z0, z1) := round2 x0 x1 in
  canonical_2 z0 z1 /\ xval_2 z0 z1 = xint rnd (xval_2 x0 x1).

(* round2 on each bound, the empty set returned as such, for a canonical operand: I1 to I5.
   The listing is that of the kernels interval_f_2 of proofs/gen/IeeeModel.v. *)
Theorem interval_round_2_all :
  forall xl0 xl1 xu0 xu1 : float,
  interval_2 xl0 xl1 xu0 xu1 ->
  let '(zl0, zl1, zu0, zu1) :=
    (let '(f0, f1) := round2 xl0 xl1 in
     let '(g0, g1) := round2 xu0 xu1 in
     let ne := flt xl0 pinf in
     let mi := neg pinf in
     let zl0 := if ne then f0 else pinf in
     let zl1 := if ne then f1 else pzero in
     let zu0 := if ne then g0 else mi in
     let zu1 := if ne then g1 else pzero in
     (zl0, zl1, zu0, zu1)) in
  interval_2 zl0 zl1 zu0 zu1 /\
  (interval_empty_2 zl0 zl1 zu0 zu1 <-> interval_empty_2 xl0 xl1 xu0 xu1) /\
  (forall x : R, in_interval_2 xl0 xl1 xu0 xu1 x ->
   in_interval_2 zl0 zl1 zu0 zu1 (IZR (rnd x))) /\
  (interval_nonempty_2 xl0 xl1 xu0 xu1 ->
   forall lo hi : xreal,
   range_lower (range_1 (fun x : R => IZR (rnd x)) (in_interval_2 xl0 xl1 xu0 xu1)) lo ->
   range_upper (range_1 (fun x : R => IZR (rnd x)) (in_interval_2 xl0 xl1 xu0 xu1)) hi ->
   xval_2 zl0 zl1 = lo /\ xval_2 zu0 zu1 = hi) /\
  (interval_bounded_2 xl0 xl1 xu0 xu1 ->
   (interval_bounded_2 zl0 zl1 zu0 zu1 <->
    forall z : R,
    range_1 (fun x : R => IZR (rnd x)) (in_interval_2 xl0 xl1 xu0 xu1) z ->
    Rabs z <= bpow radix2 emax)).
Proof.
intros xl0 xl1 xu0 xu1 CX.
destruct (interval_2_canonical prec emax _ _ _ _ CX) as [Cl Ch].
destruct (interval_2_iff prec emax _ _ _ _ Cl Ch) as [EX _].
generalize (round2_xval xl0 xl1 Cl) (round2_xval xu0 xu1 Ch).
destruct (round2 xl0 xl1) as [f0 f1]. destruct (round2 xu0 xu1) as [g0 g1].
intros [Cf Ef] [Cg Eg]. cbv beta iota zeta.
rewrite (lt_xval prec emax xl0 pinf). change (xv pinf) with (XInf false).
rewrite <- (xlt_xval_2_pinf prec emax xl0 xl1).
destruct (xlt (xv2 xl0 xl1) (XInf false)) eqn:NE; cbv beta iota.
- (* the operand is not empty: round2 on each bound *)
  assert (NX : interval_nonempty_2 xl0 xl1 xu0 xu1).
  { destruct CX as [Em|N]; [|exact N].
    destruct (proj1 EX Em) as [E0 _]. rewrite E0 in NE. cbn in NE. discriminate NE. }
  assert (N := proj2 (proj2 NX)).
  assert (I3 : forall x : R, in_interval_2 xl0 xl1 xu0 xu1 x ->
               in_interval_2 f0 f1 g0 g1 (IZR (rnd x))).
  { intros x Hx. unfold in_interval_2 in *. rewrite Ef, Eg. now apply xint_member. }
  split; [|split; [|split; [exact I3|split]]].
  + (* I1 *)
    right. split; [exact Cf|split; [exact Cg|]]. rewrite Ef, Eg. now apply xint_nonempty.
  + (* I2 *)
    destruct (interval_2_iff prec emax _ _ _ _ Cf Cg) as [EZ _].
    rewrite EZ, EX, Ef, Eg, 2!xint_inf. tauto.
  + (* I4 *)
    intros _ lo hi Hlo Hhi.
    destruct (xnonempty_member _ _ N) as [mx Mx].
    assert (Ex : exists z : R,
                 range_1 (fun x : R => IZR (rnd x)) (in_interval_2 xl0 xl1 xu0 xu1) z).
    { exists (IZR (rnd mx)), mx. split; [exact Mx|reflexivity]. }
    rewrite Ef, Eg. split.
    * exact (range_lower_unique _ _ _ Ex (range_int_lower rnd _ _ N) Hlo).
    * exact (range_upper_unique _ _ _ Ex (range_int_upper rnd _ _ N) Hhi).
  + (* I5: the members of the exact range are between the bounds of Z, which are finite
       canonical values, below 2^emax in magnitude *)
    intros [Fl Fu].
    rewrite (xval_2_fin prec emax xl0 xl1 Fl) in Ef. rewrite (xval_2_fin prec emax xu0 xu1 Fu) in Eg.
    assert (Ff : fin f0) by exact (xval_2_real_lead f0 f1 _ Ef).
    assert (Fg : fin g0) by exact (xval_2_real_lead g0 g1 _ Eg).
    split; [intros _|intros _; split; assumption].
    intros z [x [Hx E]]. rewrite E. cbv beta.
    destruct (canonical_2_finite prec emax f0 f1 Cf Ff) as [_ Nf].
    destruct (canonical_2_finite prec emax g0 g1 Cg Fg) as [_ Ng].
    assert (Qf := normalized_inrange prec emax f0 f1 Nf).
    assert (Qg := normalized_inrange prec emax g0 g1 Ng).
    destruct (I3 x Hx) as [H K].
    rewrite (xval_2_fin prec emax f0 f1 Ff) in H. rewrite (xval_2_fin prec emax g0 g1 Fg) in K.
    cbn [xle] in H, K. apply Rle_bool_inv in H. apply Rle_bool_inv in K.
    apply Rabs_lt_inv in Qf. apply Rabs_lt_inv in Qg. apply Rabs_le. lra.
- (* the operand is empty: so is the result *)
  assert (Em : interval_empty_2 xl0 xl1 xu0 xu1).
  { destruct CX as [Em|[_ [_ [_ [N2 _]]]]]; [exact Em|]. rewrite N2 in NE. discriminate NE. }
  assert (E0 : xv2 xl0 xl1 = XInf false) by exact (proj1 (proj1 EX Em)).
  change (neg pinf) with ninf.
  assert (EZ : interval_empty_2 pinf pzero ninf pzero).
  { split; [reflexivity|split; [exists false; reflexivity|split; [reflexivity|]]].
    exists false; reflexivity. }
  split; [left; exact EZ|split; [split; intros _; assumption|split; [|split]]].
  + intros x [H _]. rewrite E0 in H. cbn in H. discriminate H.
  + intros [_ [_ [_ [N2 _]]]]. rewrite E0 in N2. cbn in N2. discriminate N2.
  + intros [Fl _]. destruct Em as [El _]. rewrite El in Fl. discriminate Fl.
Qed.

End IeeeRound.

(** * The generated statements *)

(* One limb: interval_round_1_all at the rounding of a number of one limb, whose statement
   (IeeeExactOne.v) is the hypothesis round1_xval. *)
Theorem interval_floor_1_correct : interval_floor_1_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs Hp2 xl xu CX.
exact (interval_round_1_all prec emax Zfloor
         (IeeeModel.floor_1 prec emax nan_plus nan_minus nan_opp nan_abs)
         (IeeeExactOne.floor_1_correct prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs Hp2)
         xl xu CX).
Qed.

Theorem interval_ceil_1_correct : interval_ceil_1_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs Hp2 xl xu CX.
exact (interval_round_1_all prec emax Zceil
         (IeeeModel.ceil_1 prec emax nan_plus nan_minus nan_opp nan_abs)
         (IeeeExactOne.ceil_1_correct prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs Hp2)
         xl xu CX).
Qed.

Theorem interval_trunc_1_correct : interval_trunc_1_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs Hp2 xl xu CX.
exact (interval_round_1_all prec emax Ztrunc
         (IeeeModel.trunc_1 prec emax nan_plus nan_minus nan_opp nan_abs)
         (IeeeExactOne.trunc_1_correct prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs Hp2)
         xl xu CX).
Qed.

Theorem interval_round_even_1_correct : interval_round_even_1_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs Hp2 xl xu CX.
exact (interval_round_1_all prec emax ZnearestE
         (IeeeModel.round_even_1 prec emax nan_plus nan_minus nan_opp nan_abs)
         (IeeeExactOne.round_even_1_correct prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs
            Hp2)
         xl xu CX).
Qed.

Theorem interval_round_away_1_correct : interval_round_away_1_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs nan_fma Hp2 xl xu CX.
exact (interval_round_1_all prec emax ZnearestA
         (IeeeModel.round_away_1 prec emax nan_plus nan_minus nan_opp nan_abs nan_fma)
         (IeeeExactOne.round_away_1_correct prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs
            nan_fma Hp2)
         xl xu CX).
Qed.

(* Two limbs: interval_round_2_all at the rounding of a 2-limb value, whose statement
   (IeeeExactTwo.v) is the hypothesis round2_xval, in the wide format 2 prec < emax for all
   but trunc_2, which does not ask for it. *)
Theorem interval_floor_2_correct : interval_floor_2_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs Hp2 xl0 xl1 xu0 xu1 CX W.
exact (interval_round_2_all prec emax Zfloor nan_opp
         (IeeeModel.floor_2 prec emax nan_plus nan_minus nan_opp nan_abs)
         (fun x0 x1 C => IeeeExactTwo.floor_2_correct prec emax Hp0 He nan_plus nan_minus nan_opp
                           nan_abs Hp2 x0 x1 C W)
         xl0 xl1 xu0 xu1 CX).
Qed.

Theorem interval_ceil_2_correct : interval_ceil_2_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs Hp2 xl0 xl1 xu0 xu1 CX W.
exact (interval_round_2_all prec emax Zceil nan_opp
         (IeeeModel.ceil_2 prec emax nan_plus nan_minus nan_opp nan_abs)
         (fun x0 x1 C => IeeeExactTwo.ceil_2_correct prec emax Hp0 He nan_plus nan_minus nan_opp
                           nan_abs Hp2 x0 x1 C W)
         xl0 xl1 xu0 xu1 CX).
Qed.

Theorem interval_trunc_2_correct : interval_trunc_2_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs Hp2 xl0 xl1 xu0 xu1 CX _.
exact (interval_round_2_all prec emax Ztrunc nan_opp
         (IeeeModel.trunc_2 prec emax nan_plus nan_minus nan_opp nan_abs)
         (fun x0 x1 C => IeeeExactTwo.trunc_2_correct prec emax Hp0 He nan_plus nan_minus nan_opp
                           nan_abs Hp2 x0 x1 C)
         xl0 xl1 xu0 xu1 CX).
Qed.

Theorem interval_round_even_2_correct : interval_round_even_2_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs Hp2 xl0 xl1 xu0 xu1 CX W.
exact (interval_round_2_all prec emax ZnearestE nan_opp
         (IeeeModel.round_even_2 prec emax nan_plus nan_minus nan_opp nan_abs)
         (fun x0 x1 C => IeeeExactTwo.round_even_2_correct prec emax Hp0 He nan_plus nan_minus
                           nan_opp nan_abs Hp2 x0 x1 C W)
         xl0 xl1 xu0 xu1 CX).
Qed.

Theorem interval_round_away_2_correct : interval_round_away_2_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs nan_fma Hp2 xl0 xl1 xu0 xu1 CX W.
exact (interval_round_2_all prec emax ZnearestA nan_opp
         (IeeeModel.round_away_2 prec emax nan_plus nan_minus nan_opp nan_abs nan_fma)
         (fun x0 x1 C => IeeeExactTwo.round_away_2_correct prec emax Hp0 He nan_plus nan_minus
                           nan_opp nan_abs nan_fma Hp2 x0 x1 C W)
         xl0 xl1 xu0 xu1 CX).
Qed.
