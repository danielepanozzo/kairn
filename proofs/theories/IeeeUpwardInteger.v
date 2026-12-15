(* The roundings to an integer of the round-up interval, in the IEEE model, on all values:
   floor, ceil, trunc, round_away (to nearest, ties away from zero) and round_even (to
   nearest, ties to even) of an interval (docs/developer/design/upward.md, "The exact
   operations of stage S1", and "Statements"). The theorems K_correct at the end of the file
   establish the generated statements K_spec of proofs/gen/UpwardStatements.v about the
   generated models of proofs/gen/UpwardModel.v: upward_floor_1, upward_ceil_1,
   upward_trunc_1, upward_round_away_1 and upward_round_even_1. For every precision from 1
   on, every emax above the precision, and every choice of the NaN each operation returns.

   Notation: as in IeeeUpwardOps.v. A state (u, n) is the interval [-n, u]; p is the
   precision, C = 2^(p-1) (the constant up_hprec of the listings, 1/(2u) rounded up, which
   is exact), RU(y) the rounding of y upward in the format, and xval t the extended real
   number a number t of the program stands for (a real number, an infinity or a NaN).
   f is one of Flocq's Zfloor, Zceil, Ztrunc, ZnearestA and ZnearestE, and xint f the
   rounding f on extended real numbers, which leaves an infinity and a NaN as they are.

   What is proved. For each kernel, the statement's five parts: the result is canonical; it
   is empty exactly when the operand is; it contains f(x) for every member x; for a nonempty
   operand [a, b] its bounds are those of the set of the f(x), namely f(a) and f(b) (with an
   infinite bound staying infinite); and for a bounded operand the result is bounded, as
   every f(x) is at most Omega in magnitude. The result is exact: no rounding outward.

   The algorithm (the listings of the round-up interval). Each lane t is rounded on its own:
   - The ceiling of a small lane, |t| < C (all five kernels). With k = C of the sign of t
     (k = +C for t >= 0 and for -0, since -0 < 0 is false), t + k lies between C and 2C in
     magnitude, where the numbers of the format are exactly the integers; rounded upward it is
     ceil(t) + k, and subtracting k again is exact: c = RU(RU(t + k) - k) = ceil(t). This is
     the classic addition and subtraction of 2^(p-1) (J.-M. Muller et al., Handbook of
     Floating-Point Arithmetic, 2nd ed., 2018, section 5.4), here rounded upward, which gives
     the ceiling where rounding to nearest gives the nearest integer.
   - floor steps down by 1 where t < c; ceil keeps c; trunc takes c for a negative t and the
     floor otherwise.
   - round_away and round_even compute e = RU(c - t), which is c - t exactly, except for
     0 < t < 1/2, where c - t = 1 - t may not be a number, but then both c - t and e are above
     1/2 (Sterbenz's lemma gives the exactness). Compared with 1/2 (the constant up_half),
     e tells the nearest integer: c below the tie, c - 1 above it; on the tie round_away takes
     the one away from zero, and round_even the even one of f = c - 1 and c, computed as
     RU(RU(f + k) + k) - k - k: f + 2k lies between 2C and 4C in magnitude, where the numbers
     are the even integers, so rounding upward gives the least even integer at least f, plus
     2k.
   - A lane with |t| >= C is already an integer (its exponent is at least 0), and +infinity
     and a NaN fail the test |t| < C: those lanes come out as they are, which is what every
     rounding to an integer does.
   The stored lanes: floor(X) = [floor a, floor b] is stored (floor u, ceil n), since
   -floor(-n) = ceil(n); ceil(X) is (ceil u, floor n); trunc and the two roundings to nearest
   are odd, so they are applied to both lanes.

   How the proof is organized, and why.
   - Every operation of the listings, a comparison, a negation, an absolute value or a sum
     rounded upward, gives a result whose meaning depends only on what its operands stand for
     (lt_xval, le_xval, xval_neg, xval_abs, add_ru_xval). So the proof reasons only about the
     extended real numbers of the lanes, never about signed zeros or NaN payloads.
   - The lane lemmas (lane_floor_xval and the four others): for every number t of the program,
     the lane computed from t stands for xint f (xval t). They are proved once for each lane
     form and shared by the five kernels (floor and ceil use the same two forms, exchanged).
     Each step of a small lane is a sum rounded upward whose value is given by one of three
     facts of the format: an integer at most 2^p in magnitude is a number (no rounding); on
     [2^(p-1+e), 2^(p+e)) in magnitude the numbers are the multiples of 2^e (RU_band), with
     e = 0 for t + k and e = 1 for f + 2k; and Sterbenz's lemma for c - t. No sum comes near
     the overflow: every value is below 4C = 2^(p+1) <= 2^emax.
   - The constant up_half is 1/2 rounded upward: 1/2 itself when 1/2 is a number of the
     format, which is the case whenever a number of the format is not an integer (then the
     smallest exponent is negative: not_int_emin). For an integer lane only its sign matters.
   - The assembly (upward_int_facts): from the two lane facts, the five parts of a statement
     follow from three properties of f, which all five roundings have: it is nondecreasing, it
     is within 1 of its argument, and f(-x) = -f'(x) with f' the rounding of the other lane
     (floor and ceil exchange, the others are their own f'). Monotony gives the members and
     the bounds f(a), f(b); being within 1 gives the infinite bounds. *)
From Stdlib Require Import Reals ZArith Bool Lia Lra Psatz.
From Flocq Require Import Core Binary Sterbenz.
From Kairn Require Import IeeeBridge IeeeVocabulary IeeeOps IeeeExt IeeeDirected.
From Kairn Require Import Rectangle IeeeIntervalVocabulary IeeeInterval1 IeeeIntervalExact.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardMax IeeeUpwardOps IeeeUpwardProduct.
From Kairn Require IeeeOperations IeeeUpwardOperations.
From Kairn.Gen Require Import UpwardStatements.
From Kairn.Gen Require UpwardModel.
Open Scope R_scope.

(** * The five roundings to an integer *)

Local Lemma ui_Zceil_shift : forall (x : R) (n : Z), Zceil (x + IZR n) = (Zceil x + n)%Z.
Proof.
intros x n. apply Zceil_imp. rewrite minus_IZR, !plus_IZR.
generalize (Zceil_ub x) (Zceil_lb x). intros L U. split; lra.
Qed.

(* Each is within 1 of its argument. *)
Local Lemma floor_near1 : forall x : R, Rabs (IZR (Zfloor x) - x) <= 1.
Proof. intros x. generalize (Zfloor_lb x) (Zfloor_ub x). intros L U. apply Rabs_le. lra. Qed.

Local Lemma ceil_near1 : forall x : R, Rabs (IZR (Zceil x) - x) <= 1.
Proof. intros x. generalize (Zceil_ub x) (Zceil_lb x). intros L U. apply Rabs_le. lra. Qed.

Local Lemma trunc_near1 : forall x : R, Rabs (IZR (Ztrunc x) - x) <= 1.
Proof.
intros x. unfold Ztrunc. destruct (Rlt_bool x 0); [apply ceil_near1|apply floor_near1].
Qed.

Local Lemma nearest_near1 : forall (ch : Z -> bool) (x : R), Rabs (IZR (Znearest ch x) - x) <= 1.
Proof.
intros ch x. rewrite Rabs_minus_sym. generalize (Znearest_half ch x). intros H. lra.
Qed.

(* Each is nondecreasing. *)
Local Lemma trunc_mono : forall x y : R, x <= y -> (Ztrunc x <= Ztrunc y)%Z.
Proof. exact Ztrunc_le. Qed.

Local Lemma nearest_mono :
  forall (ch : Z -> bool) (x y : R), x <= y -> (Znearest ch x <= Znearest ch y)%Z.
Proof. intros ch x y H. exact (Zrnd_le (Znearest ch) x y H). Qed.

(* f(-x) = -f'(x). *)
Local Lemma floor_odd : forall x : R, Zfloor (- x) = (- Zceil x)%Z.
Proof. intros x. unfold Zceil. ring. Qed.

Local Lemma ceil_odd : forall x : R, Zceil (- x) = (- Zfloor x)%Z.
Proof. intros x. unfold Zceil. rewrite Ropp_involutive. reflexivity. Qed.

Local Lemma Znearest_ext :
  forall (c c' : Z -> bool) (x : R), (forall n : Z, c n = c' n) -> Znearest c x = Znearest c' x.
Proof. intros c c' x H. unfold Znearest. rewrite H. reflexivity. Qed.

Local Lemma away_odd : forall x : R, ZnearestA (- x) = (- ZnearestA x)%Z.
Proof.
intros x. rewrite Znearest_opp. f_equal. apply Znearest_ext. intros n. cbv beta.
destruct (Zle_bool_spec 0 n); destruct (Zle_bool_spec 0 (- (n + 1))); cbn [negb];
  first [reflexivity|exfalso; lia].
Qed.

Local Lemma even_odd : forall x : R, ZnearestE (- x) = (- ZnearestE x)%Z.
Proof.
intros x. rewrite Znearest_opp. f_equal. apply Znearest_ext. intros n. cbv beta.
rewrite Bool.negb_involutive, Z.even_opp, Z.even_add. destruct (Z.even n); reflexivity.
Qed.

(* Each returns an integer as it is. *)
Local Lemma nearest_IZR : forall (ch : Z -> bool) (n : Z), Znearest ch (IZR n) = n.
Proof. intros ch n. exact (Zrnd_IZR (Znearest ch) n). Qed.

(* Rounding to nearest near the ceiling: the ceiling below the tie, the floor above it. *)
Local Lemma near_ceil :
  forall (ch : Z -> bool) (r : R), IZR (Zceil r) - r < / 2 -> Znearest ch r = Zceil r.
Proof.
intros ch r H. apply Znearest_imp. generalize (Zceil_ub r). intros U.
rewrite Rabs_left1 by lra. lra.
Qed.

Local Lemma near_floor :
  forall (ch : Z -> bool) (r : R), / 2 < IZR (Zceil r) - r -> Znearest ch r = (Zceil r - 1)%Z.
Proof.
intros ch r H. apply Znearest_imp. generalize (Zceil_lb r). intros L.
rewrite minus_IZR. rewrite Rabs_pos_eq by lra. lra.
Qed.

(* The floor next to the ceiling. *)
Local Lemma floor_lt_ceil : forall r : R, r < IZR (Zceil r) -> Zfloor r = (Zceil r - 1)%Z.
Proof.
intros r H. apply Zfloor_imp. replace (Zceil r - 1 + 1)%Z with (Zceil r) by ring.
rewrite minus_IZR. generalize (Zceil_lb r). intros L. split; lra.
Qed.

Local Lemma floor_ge_ceil : forall r : R, IZR (Zceil r) <= r -> Zfloor r = Zceil r.
Proof.
intros r H. apply Zfloor_imp. rewrite plus_IZR. generalize (Zceil_ub r). intros U. split; lra.
Qed.

(* On a tie, r = ceil(r) - 1/2: the floor is ceil(r) - 1, rounding away from zero takes the
   one of the larger magnitude, and rounding to even the even one, which is twice the
   ceiling of half the floor. *)
Local Lemma floor_tie : forall r : R, IZR (Zceil r) - r = / 2 -> Zfloor r = (Zceil r - 1)%Z.
Proof. intros r T. apply floor_lt_ceil. lra. Qed.

Local Lemma away_tie :
  forall r : R, IZR (Zceil r) - r = / 2 ->
  ZnearestA r = if Rlt_bool r 0 then (Zceil r - 1)%Z else Zceil r.
Proof.
intros r T. unfold Znearest. rewrite (floor_tie r T).
rewrite Rcompare_Eq by (rewrite minus_IZR; lra).
destruct (Rlt_bool_spec r 0) as [N|N].
- rewrite Zle_bool_false; [reflexivity|].
  assert (K : IZR (Zceil r) < IZR 1) by lra. apply lt_IZR in K. lia.
- rewrite Zle_bool_true; [reflexivity|].
  assert (K : IZR 0 < IZR (Zceil r)) by lra. apply lt_IZR in K. lia.
Qed.

Local Lemma ceil_half :
  forall f : Z, (2 * Zceil (IZR f / 2))%Z = if Z.even f then f else (f + 1)%Z.
Proof.
intros f. destruct (Z.even f) eqn:E.
- apply Z.even_spec in E. destruct E as [m Hm]. subst f.
  replace (IZR (2 * m) / 2) with (IZR m) by (rewrite mult_IZR; field).
  rewrite Zceil_IZR. reflexivity.
- assert (O : Z.odd f = true) by (rewrite <- Z.negb_even, E; reflexivity).
  apply Z.odd_spec in O. destruct O as [m Hm]. subst f. cbv iota.
  rewrite (Zceil_imp (m + 1)); [ring|].
  replace (m + 1 - 1)%Z with m by ring. rewrite !plus_IZR, mult_IZR. split; lra.
Qed.

Local Lemma even_tie :
  forall r : R, IZR (Zceil r) - r = / 2 -> ZnearestE r = (2 * Zceil (IZR (Zceil r - 1) / 2))%Z.
Proof.
intros r T. unfold Znearest. rewrite (floor_tie r T).
rewrite Rcompare_Eq by (rewrite minus_IZR; lra).
rewrite ceil_half. destruct (Z.even (Zceil r - 1)); [reflexivity|].
change (Zceil r = (Zceil r - 1 + 1)%Z). ring.
Qed.

(** * Extended real numbers *)

Local Lemma xint_nan : forall (f : R -> Z) (v : xreal), xint f v = XNaN -> v = XNaN.
Proof. intros f [|s|r] H; cbn in H; [reflexivity|discriminate H|discriminate H]. Qed.

Section IeeeUpwardInteger.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation RUf := (round radix2 fexp Zceil).
Notation xv := (@xval prec emax).
Notation Om := (Omega prec emax).
Notation P := (bpow radix2 (prec - 1)).
Notation PZ := (2 ^ (prec - 1))%Z.

Let Hprec : (0 < prec)%Z.
Proof. exact prec_gt_0_. Qed.
Let Hemax : (prec < emax)%Z.
Proof. exact prec_lt_emax_. Qed.

(** * The assembly of a statement from its two lanes *)

Section Assembly.
(* g: the rounding of the bounds; gN: the rounding of the stored lane n, with g(-x) = -gN(x). *)
Variable g gN : R -> Z.
Hypothesis g_mono : forall x y : R, x <= y -> (g x <= g y)%Z.
Hypothesis g_near : forall x : R, Rabs (IZR (g x) - x) <= 1.
Hypothesis g_odd : forall x : R, g (- x) = (- gN x)%Z.

Local Lemma xint_opp : forall v : xreal, xopp (xint gN v) = xint g (xopp v).
Proof. intros [|s|r]; cbn [xint xopp]; try reflexivity. rewrite g_odd, opp_IZR. reflexivity. Qed.

Local Lemma xint_xle : forall v w : xreal, xle v w = true -> xle (xint g v) (xint g w) = true.
Proof.
intros [|[|]|v] [|[|]|w]; cbn [xint xle]; try (intros H; exact H).
intros H. apply Rle_bool_true. apply IZR_le. apply g_mono. apply Rle_bool_inv. exact H.
Qed.

(* The bounds of the image of a nonempty interval [a, b]: g(a) and g(b). *)
Local Lemma image_lower :
  forall a b : xreal, xnonempty a b ->
  range_lower (range_1 (fun x : R => IZR (g x)) (xmember a b)) (xint g a).
Proof.
intros a b H. split.
- intros z [x [[Hx _] E]]. cbv beta in E. subst z.
  change (XFin (IZR (g x))) with (xint g (XFin x)). apply xint_xle. exact Hx.
- intros s Hs. destruct a as [|[|]|ra].
  + destruct H as [K _]. discriminate K.
  + destruct (xmember_approach_lower _ _ H (s - 1) eq_refl) as [x [Hx Lx]].
    exists (IZR (g x)). split; [exists x; split; [exact Hx|reflexivity]|].
    generalize (g_near x). intros N. apply Rabs_le_inv in N. lra.
  + destruct H as [_ [K _]]. discriminate K.
  + cbn [xint xlt] in Hs. apply Rlt_bool_inv in Hs.
    exists (IZR (g ra)). split; [exists ra; split; [exact (xmember_lower ra b H)|reflexivity]|].
    exact Hs.
Qed.

Local Lemma image_upper :
  forall a b : xreal, xnonempty a b ->
  range_upper (range_1 (fun x : R => IZR (g x)) (xmember a b)) (xint g b).
Proof.
intros a b H. split.
- intros z [x [[_ Hx] E]]. cbv beta in E. subst z.
  change (XFin (IZR (g x))) with (xint g (XFin x)). apply xint_xle. exact Hx.
- intros s Hs. destruct b as [|[|]|rb].
  + destruct H as [K _]. destruct a as [|[|]|ra]; discriminate K.
  + destruct H as [_ [_ K]]. discriminate K.
  + destruct (xmember_approach_upper _ _ H (s + 1) eq_refl) as [x [Hx Lx]].
    exists (IZR (g x)). split; [exists x; split; [exact Hx|reflexivity]|].
    generalize (g_near x). intros N. apply Rabs_le_inv in N. lra.
  + cbn [xint xlt] in Hs. apply Rlt_bool_inv in Hs.
    exists (IZR (g rb)). split; [exists rb; split; [exact (xmember_upper a rb H)|reflexivity]|].
    exact Hs.
Qed.

(* A state whose lanes stand for g of the upper bound and gN of the stored lane n of a
   canonical state: the five parts of the statement of the rounding g. *)
Theorem upward_int_facts :
  forall xu xn zu zn : float,
  upward_1 xu xn -> xv zu = xint g (xv xu) -> xv zn = xint gN (xv xn) ->
  upward_1 zu zn /\
  (upward_empty_1 zu zn <-> upward_empty_1 xu xn) /\
  (forall x : R, in_upward_1 xu xn x -> in_upward_1 zu zn (IZR (g x))) /\
  (upward_nonempty_1 xu xn ->
   forall lo hi : xreal,
   range_lower (range_1 (fun x : R => IZR (g x)) (in_upward_1 xu xn)) lo ->
   range_upper (range_1 (fun x : R => IZR (g x)) (in_upward_1 xu xn)) hi ->
   xopp (xv zn) = lo /\ xv zu = hi) /\
  (upward_bounded_1 xu xn ->
   (upward_bounded_1 zu zn <->
    forall z : R,
    range_1 (fun x : R => IZR (g x)) (in_upward_1 xu xn) z ->
    Rabs z <= omega prec emax)).
Proof.
intros xu xn zu zn CX Eu En.
assert (El : xopp (xv zn) = xint g (xopp (xv xn))) by (rewrite En; apply xint_opp).
(* the members *)
assert (I3 : forall x : R, in_upward_1 xu xn x -> in_upward_1 zu zn (IZR (g x))).
{ intros x [H1 H2]. unfold in_upward_1, xmember. rewrite El, Eu.
  change (XFin (IZR (g x))) with (xint g (XFin x)).
  split; apply xint_xle; assumption. }
(* the empty set *)
assert (NU : nan zu <-> nan xu).
{ split; intros K; apply (upward_xval_nan prec emax); apply (upward_xval_nan prec emax) in K.
  - rewrite Eu in K. exact (xint_nan g _ K).
  - rewrite Eu, K. reflexivity. }
assert (NN : nan zn <-> nan xn).
{ split; intros K; apply (upward_xval_nan prec emax); apply (upward_xval_nan prec emax) in K.
  - rewrite En in K. exact (xint_nan gN _ K).
  - rewrite En, K. reflexivity. }
assert (I2 : upward_empty_1 zu zn <-> upward_empty_1 xu xn) by (unfold upward_empty_1; tauto).
assert (NE : upward_nonempty_1 xu xn -> upward_nonempty_1 zu zn).
{ intros NX. destruct (upward_nonempty_member prec emax xu xn NX) as [m Hm].
  exact (in_upward_nonempty prec emax zu zn _ (I3 m Hm)). }
split; [destruct CX as [EX|NX]; [left; apply I2; exact EX|right; exact (NE NX)]|].
split; [exact I2|]. split; [exact I3|]. split.
- (* the bounds: g(a) and g(b) *)
  intros NX lo hi L H.
  destruct (upward_nonempty_member prec emax xu xn NX) as [m Hm].
  assert (Ex : exists z : R, range_1 (fun x : R => IZR (g x)) (in_upward_1 xu xn) z)
    by (exists (IZR (g m)), m; split; [exact Hm|reflexivity]).
  split.
  + rewrite El. exact (range_lower_unique _ _ _ Ex (image_lower _ _ NX) L).
  + rewrite Eu. exact (range_upper_unique _ _ _ Ex (image_upper _ _ NX) H).
- (* bounded: the lanes are finite, and every g(x) is between them *)
  intros [Fu Fn].
  rewrite (upward_xval_finite prec emax xu Fu) in Eu.
  rewrite (upward_xval_finite prec emax xn Fn) in En. cbn [xint] in Eu, En.
  destruct (upward_xval_real prec emax zu _ Eu) as [Gu _].
  destruct (upward_xval_real prec emax zn _ En) as [Gn _].
  split; intros _; [|split; assumption].
  intros z [x [Hx Ez]]. cbv beta in Ez. subst z.
  destruct (I3 x Hx) as [A B].
  rewrite (upward_xval_finite prec emax zn Gn) in A.
  rewrite (upward_xval_finite prec emax zu Gu) in B.
  cbn [xopp xle] in A, B. apply Rle_bool_inv in A. apply Rle_bool_inv in B.
  generalize (b2r_Omega prec emax zu) (b2r_Omega prec emax zn). unfold val in *. intros Bu Bn.
  change (omega prec emax) with (Omega prec emax). apply Rabs_le. lra.
Qed.

End Assembly.

(** * The format *)

Variable nan_plus : float -> float -> nan_of.
Variable nan_opp : float -> nan_of.
Variable nan_abs : float -> nan_of.

Notation add_ru := (IeeeUpwardOperations.add_ru prec emax nan_plus).
Notation neg := (IeeeOperations.neg prec emax nan_opp).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation flt := (IeeeOperations.lt prec emax).
Notation fle := (IeeeOperations.le prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation up_one := (UpwardModel.up_one prec emax).
Notation up_half := (UpwardModel.up_half prec emax).
Notation up_hprec := (UpwardModel.up_hprec prec emax).

Local Lemma PZ_val : IZR PZ = P.
Proof. rewrite <- (IZR_Zpower radix2) by lia. reflexivity. Qed.

Local Lemma pow_prec : (2 ^ prec = 2 * PZ)%Z.
Proof. rewrite <- Z.pow_succ_r by lia. f_equal. lia. Qed.

Local Lemma PZ_pos : (1 <= PZ)%Z.
Proof. generalize (Z.pow_pos_nonneg 2 (prec - 1) ltac:(lia) ltac:(lia)). lia. Qed.

Local Lemma bpow_prec : bpow radix2 prec = 2 * P.
Proof.
rewrite <- PZ_val, <- (IZR_Zpower radix2) by lia.
change (Zpower radix2 prec) with (2 ^ prec)%Z. rewrite pow_prec, mult_IZR. reflexivity.
Qed.

(* An integer at most 2^p in magnitude is a number of the format, below 2^emax. *)
Local Lemma ui_format_int : forall n : Z, (Z.abs n <= 2 ^ prec)%Z -> format (IZR n).
Proof.
intros n H.
destruct (Z.eq_dec (Z.abs n) (2 ^ prec)) as [E|E].
- assert (B : format (bpow radix2 prec)) by (apply generic_format_bpow; unfold FLT_exp; lia).
  assert (V : IZR (2 ^ prec) = bpow radix2 prec)
    by (rewrite <- (IZR_Zpower radix2) by lia; reflexivity).
  assert (D : n = (2 ^ prec)%Z \/ n = (- 2 ^ prec)%Z) by lia.
  destruct D as [D|D]; rewrite D; [rewrite V; exact B|].
  rewrite opp_IZR, V. apply generic_format_opp. exact B.
- apply generic_format_FLT.
  apply (FLT_spec _ _ _ _ (Float radix2 n 0)).
  + unfold F2R. cbn [Fnum Fexp]. change (bpow radix2 0) with 1. ring.
  + cbn [Fnum]. change (Zpower radix2 prec) with (2 ^ prec)%Z. lia.
  + cbn [Fexp]. lia.
Qed.

Local Lemma ui_int_inrange :
  forall n : Z, (Z.abs n <= 2 ^ prec)%Z -> Rabs (IZR n) < bpow radix2 emax.
Proof.
intros n H. rewrite <- abs_IZR. apply Rle_lt_trans with (bpow radix2 prec).
- rewrite <- (IZR_Zpower radix2) by lia. change (Zpower radix2 prec) with (2 ^ prec)%Z.
  apply IZR_le. exact H.
- apply bpow_lt. exact Hemax.
Qed.

Local Lemma int_inrange4 :
  forall n : Z, (Z.abs n < 4 * PZ)%Z -> Rabs (IZR n) < bpow radix2 emax.
Proof.
intros n H. rewrite <- abs_IZR. apply Rlt_le_trans with (bpow radix2 (prec + 1)).
- rewrite bpow_plus, bpow_prec. change (bpow radix2 1) with 2. rewrite <- PZ_val.
  replace (2 * IZR PZ * 2) with (IZR (4 * PZ)) by (rewrite mult_IZR; ring).
  apply IZR_lt. exact H.
- apply bpow_le. lia.
Qed.

(* A number of the format at least 2^(p-1) in magnitude is an integer: its exponent is at
   least 0. *)
Local Lemma ui_format_large_int :
  forall x : R, format x -> P <= Rabs x -> exists n : Z, x = IZR n.
Proof.
intros x Fx Hx.
assert (Hc : (0 <= cexp radix2 fexp x)%Z).
{ unfold cexp, FLT_exp.
  assert (M : (prec <= mag radix2 x)%Z) by (apply mag_ge_bpow; exact Hx). lia. }
exists (Ztrunc (scaled_mantissa radix2 fexp x) * Zpower radix2 (cexp radix2 fexp x))%Z.
rewrite mult_IZR, (IZR_Zpower radix2) by exact Hc.
exact Fx.
Qed.

(* A number of the format that is not an integer: the smallest exponent is negative, and
   1/2 is a number of the format. *)
Local Lemma not_int_emin : forall r : R, format r -> r < IZR (Zceil r) -> (emin <= -1)%Z.
Proof.
intros r Fr L. destruct (Z_lt_le_dec emin 0) as [E|E]; [lia|exfalso].
assert (Hc : (0 <= cexp radix2 fexp r)%Z) by (unfold cexp, FLT_exp; lia).
assert (En : r = IZR (Ztrunc (scaled_mantissa radix2 fexp r) * Zpower radix2 (cexp radix2 fexp r))).
{ rewrite mult_IZR, (IZR_Zpower radix2) by exact Hc. exact Fr. }
rewrite En, Zceil_IZR in L. lra.
Qed.

(* Rounding upward where the numbers of the format are the multiples of 2^e. *)
Local Lemma RU_band :
  forall (e : Z) (y : R), (emin <= e)%Z ->
  bpow radix2 (prec + e - 1) <= Rabs y < bpow radix2 (prec + e) ->
  RUf y = IZR (Zceil (y * bpow radix2 (- e))) * bpow radix2 e.
Proof.
intros e y He Hy.
assert (E : cexp radix2 fexp y = e).
{ unfold cexp. rewrite (mag_unique radix2 y (prec + e) Hy). unfold FLT_exp. lia. }
unfold round, F2R, scaled_mantissa. rewrite E. reflexivity.
Qed.

(* Between 2^(p-1) and 2^p: the integers. *)
Local Lemma RU_band0 : forall y : R, P <= Rabs y < 2 * P -> RUf y = IZR (Zceil y).
Proof.
intros y Hy. rewrite (RU_band 0 y).
- change (bpow radix2 (- 0)) with 1. change (bpow radix2 0) with 1. rewrite !Rmult_1_r.
  reflexivity.
- lia.
- rewrite Z.add_0_r, bpow_prec. exact Hy.
Qed.

(* Between 2^p and 2^(p+1): the even integers. *)
Local Lemma RU_band1 : forall y : R, 2 * P <= Rabs y < 4 * P -> RUf y = 2 * IZR (Zceil (y / 2)).
Proof.
intros y Hy. rewrite (RU_band 1 y).
- change (bpow radix2 (- (1))) with (/ 2). change (bpow radix2 1) with 2. unfold Rdiv. ring.
- lia.
- replace (prec + 1 - 1)%Z with prec by ring. rewrite bpow_plus, bpow_prec.
  change (bpow radix2 1) with 2. destruct Hy as [H1 H2]. split; lra.
Qed.

(* The rounding up of a real number, as the program computes it: when its rounding RU(y) is
   below 2^emax in magnitude, the number RU(y). *)
Local Lemma xru_val :
  forall y v : R, RUf y = v -> Rabs v < bpow radix2 emax -> xru prec emax (XFin y) = XFin v.
Proof.
intros y v E H.
assert (Fv : format v) by (rewrite <- E; apply generic_format_round; auto with typeclass_instances).
assert (B : Rabs v <= Om) by (apply (inrange_le_Omega prec emax); assumption).
apply Rabs_le_inv in B.
destruct (round_UP_pt radix2 fexp y) as [_ [Ge Least]]. rewrite E in Ge, Least.
rewrite (xru_real prec emax y).
rewrite (Rlt_bool_false Om y) by lra.
destruct (Rlt_bool_spec y (- Om)) as [D|D]; cbv iota; f_equal.
- assert (K : v <= - Om).
  { apply Least; [apply generic_format_opp; apply (format_Omega prec emax)|lra]. }
  lra.
- exact E.
Qed.

(** * The sums of the listings *)

(* A sum rounded upward of two lanes that stand for x and y: RU(x + y), when that is below
   2^emax in magnitude; and x + y itself when it is an integer at most 2^p in magnitude. *)
Local Lemma add_val :
  forall (a b : float) (x y v : R), xv a = XFin x -> xv b = XFin y ->
  RUf (x + y) = v -> Rabs v < bpow radix2 emax -> xv (add_ru a b) = XFin v.
Proof.
intros a b x y v Va Vb E H. rewrite (add_ru_xval prec emax nan_plus), Va, Vb. cbn [xadd].
exact (xru_val _ _ E H).
Qed.

Local Lemma add_int :
  forall (a b : float) (x y : R) (n : Z), xv a = XFin x -> xv b = XFin y ->
  x + y = IZR n -> (Z.abs n <= 2 ^ prec)%Z -> xv (add_ru a b) = XFin (IZR n).
Proof.
intros a b x y n Va Vb E H.
apply (add_val a b x y); [exact Va|exact Vb| |exact (ui_int_inrange n H)].
rewrite E. apply round_generic; auto with typeclass_instances. exact (ui_format_int n H).
Qed.

Local Lemma val_format : forall (t : float) (r : R), xv t = XFin r -> format r.
Proof.
intros t r Vt. destruct (upward_xval_real prec emax t r Vt) as [_ V].
rewrite <- V. apply (b2r_format prec emax).
Qed.

(** * The constants *)

Local Lemma C_val : xv up_hprec = XFin P.
Proof.
unfold UpwardModel.up_hprec.
assert (E : 1 / (2 * bpow radix2 (- prec)) = P).
{ rewrite bpow_opp, bpow_prec. unfold Rdiv. rewrite Rinv_mult, Rinv_inv. field. }
assert (F : format P) by (apply generic_format_bpow; unfold FLT_exp; lia).
rewrite E, (round_generic radix2 fexp Zceil P F).
assert (R : Rabs P < bpow radix2 emax)
  by (rewrite Rabs_pos_eq by (apply bpow_ge_0); apply bpow_lt; lia).
destruct (const_of_spec prec emax P F R) as [Fc Vc].
rewrite (xval_fin prec emax _ Fc), Vc. reflexivity.
Qed.

Local Lemma one_val : xv up_one = XFin 1.
Proof.
unfold UpwardModel.up_one.
rewrite (round_generic radix2 fexp Zceil 1 (format_1 prec emax)).
assert (R : Rabs 1 < bpow radix2 emax) by (apply (le_1_inrange prec emax); lra).
destruct (const_of_spec prec emax 1 (format_1 prec emax) R) as [F V].
rewrite (xval_fin prec emax _ F), V. reflexivity.
Qed.

Local Lemma mo_val : xv (neg up_one) = XFin (- 1).
Proof. rewrite (xval_neg prec emax nan_opp), one_val. reflexivity. Qed.

Local Lemma half_val : xv up_half = XFin (RUf (1 / 2)).
Proof.
unfold UpwardModel.up_half.
assert (F : format (RUf (1 / 2))) by (apply generic_format_round; auto with typeclass_instances).
assert (H0 : 0 <= 1 / 2) by lra. assert (H1 : 1 / 2 <= 1) by lra.
assert (R : Rabs (RUf (1 / 2)) < bpow radix2 emax).
{ apply (le_1_inrange prec emax). split.
  - apply round_ge_generic; auto with typeclass_instances. apply generic_format_0.
  - apply round_le_generic; auto with typeclass_instances. apply (format_1 prec emax). }
destruct (const_of_spec prec emax _ F R) as [Fc Vc].
rewrite (xval_fin prec emax _ Fc), Vc. reflexivity.
Qed.

Local Lemma half_pos : 0 < RUf (1 / 2).
Proof. destruct (round_UP_pt radix2 fexp (1 / 2)) as [_ [G _]]. lra. Qed.

Local Lemma half_exact : (emin <= -1)%Z -> RUf (1 / 2) = / 2.
Proof.
intros Em. assert (B : bpow radix2 (-1) = / 2) by reflexivity.
assert (F : format (/ 2)) by (rewrite <- B; apply generic_format_bpow; unfold FLT_exp; lia).
replace (1 / 2) with (/ 2) by field. apply round_generic; auto with typeclass_instances.
Qed.

(** * The lanes *)

(* k: 2^(p-1) of the sign of t; c: RU(RU(t + k) - k); e: RU(c - t); f: RU(c - 1); b: the
   last four sums of round_even. *)
Local Definition up_k (t : float) : float := if flt t pzero then neg up_hprec else up_hprec.
Local Definition up_c (t : float) : float := add_ru (add_ru t (up_k t)) (neg (up_k t)).
Local Definition up_e (t : float) : float := add_ru (up_c t) (neg t).
Local Definition up_f (t : float) : float := add_ru (up_c t) (neg up_one).
Local Definition up_b (t : float) : float :=
  add_ru (add_ru (add_ru (add_ru (up_f t) (up_k t)) (up_k t)) (neg (up_k t))) (neg (up_k t)).
(* The test |t| < 2^(p-1). *)
Local Definition small (t : float) : bool := flt (fabs t) up_hprec.

Local Definition lane_floor (t : float) : float :=
  if small t then add_ru (up_c t) (if flt t (up_c t) then neg up_one else pzero) else t.
Local Definition lane_ceil (t : float) : float :=
  if small t then add_ru (up_c t) (if flt t (up_c t) then pzero else pzero) else t.
Local Definition lane_trunc (t : float) : float :=
  if small t
  then add_ru (up_c t) (if flt t pzero then pzero
                        else if flt t (up_c t) then neg up_one else pzero)
  else t.
Local Definition lane_away (t : float) : float :=
  if small t
  then add_ru (up_c t) (if orb (flt up_half (up_e t)) (andb (flt t pzero) (fle up_half (up_e t)))
                        then neg up_one else pzero)
  else t.
Local Definition lane_even (t : float) : float :=
  if small t
  then (if flt (up_e t) up_half then up_c t else if flt up_half (up_e t) then up_f t else up_b t)
  else t.

(* The listings are these lanes. *)
Local Lemma floor_eq :
  forall xu xn : float,
  UpwardModel.upward_floor_1 prec emax nan_plus nan_opp nan_abs xu xn = (lane_floor xu, lane_ceil xn).
Proof. reflexivity. Qed.

Local Lemma ceil_eq :
  forall xu xn : float,
  UpwardModel.upward_ceil_1 prec emax nan_plus nan_opp nan_abs xu xn = (lane_ceil xu, lane_floor xn).
Proof. reflexivity. Qed.

Local Lemma trunc_eq :
  forall xu xn : float,
  UpwardModel.upward_trunc_1 prec emax nan_plus nan_opp nan_abs xu xn = (lane_trunc xu, lane_trunc xn).
Proof. reflexivity. Qed.

Local Lemma away_eq :
  forall xu xn : float,
  UpwardModel.upward_round_away_1 prec emax nan_plus nan_opp nan_abs xu xn
  = (lane_away xu, lane_away xn).
Proof. reflexivity. Qed.

Local Lemma even_eq :
  forall xu xn : float,
  UpwardModel.upward_round_even_1 prec emax nan_plus nan_opp nan_abs xu xn
  = (lane_even xu, lane_even xn).
Proof. reflexivity. Qed.

(** ** The test |t| < 2^(p-1) *)

Local Lemma small_cases :
  forall t : float,
  (exists r : R, xv t = XFin r /\ Rabs r < P) \/ (forall r : R, xv t = XFin r -> P <= Rabs r).
Proof.
intros t. destruct (xv t) as [|s|r].
- right. intros r K. discriminate K.
- right. intros r K. discriminate K.
- destruct (Rlt_or_le (Rabs r) P) as [H|H].
  + left. exists r. split; [reflexivity|exact H].
  + right. intros r' K. injection K as K. subst r'. exact H.
Qed.

Local Lemma small_true : forall (t : float) (r : R), xv t = XFin r -> Rabs r < P -> small t = true.
Proof.
intros t r Vt Hr. unfold small.
rewrite (lt_xval prec emax), (xval_abs prec emax nan_abs), Vt, C_val.
cbn [xabs xlt]. apply Rlt_bool_true. exact Hr.
Qed.

Local Lemma small_false :
  forall t : float, (forall r : R, xv t = XFin r -> P <= Rabs r) -> small t = false.
Proof.
intros t H. unfold small. rewrite (lt_xval prec emax), (xval_abs prec emax nan_abs), C_val.
destruct (xv t) as [|s|r] eqn:E; cbn [xabs xlt]; [reflexivity|reflexivity|].
apply Rlt_bool_false. exact (H r eq_refl).
Qed.

(* A lane at least 2^(p-1) in magnitude, an infinity or a NaN: every rounding to an integer
   leaves it as it is. *)
Local Lemma large_xint :
  forall f : R -> Z, (forall n : Z, f (IZR n) = n) ->
  forall t : float, (forall r : R, xv t = XFin r -> P <= Rabs r) -> xv t = xint f (xv t).
Proof.
intros f Hf t H. destruct (xv t) as [|s|r] eqn:E; cbn [xint]; try reflexivity.
destruct (ui_format_large_int r (val_format t r E) (H r eq_refl)) as [n En].
rewrite En, Hf. reflexivity.
Qed.

(** ** The ceiling of a small lane *)

Local Lemma ceil_bounds : forall r : R, Rabs r < P -> (- PZ < Zceil r <= PZ)%Z.
Proof.
intros r Hr. apply Rabs_lt_inv in Hr. rewrite <- PZ_val in Hr.
generalize (Zceil_ub r) (Zceil_lb r). intros U L. split.
- apply lt_IZR. rewrite opp_IZR. lra.
- assert (K : IZR (Zceil r) < IZR (PZ + 1)) by (rewrite plus_IZR; lra).
  apply lt_IZR in K. lia.
Qed.

Local Lemma k_spec :
  forall (t : float) (r : R), xv t = XFin r ->
  exists kZ : Z, xv (up_k t) = XFin (IZR kZ) /\
                 ((kZ = (- PZ)%Z /\ r < 0) \/ (kZ = PZ /\ 0 <= r)).
Proof.
intros t r Vt. unfold up_k. rewrite (lt_xval prec emax), Vt, (xval_pzero prec emax).
cbn [xlt]. destruct (Rlt_bool_spec r 0) as [N|N].
- exists (- PZ)%Z. split; [|left; split; [reflexivity|exact N]].
  rewrite (xval_neg prec emax nan_opp), C_val. cbn [xopp]. rewrite opp_IZR, PZ_val. reflexivity.
- exists PZ. split; [|right; split; [reflexivity|exact N]].
  rewrite C_val, PZ_val. reflexivity.
Qed.

(* c = RU(RU(t + k) - k) is the ceiling of t. *)
Local Lemma c_val :
  forall (t : float) (r : R), xv t = XFin r -> Rabs r < P -> xv (up_c t) = XFin (IZR (Zceil r)).
Proof.
intros t r Vt Hr. unfold up_c.
destruct (k_spec t r Vt) as [kZ [Vk K]].
assert (KZ : kZ = (- PZ)%Z \/ kZ = PZ) by (destruct K as [[E _]|[E _]]; [left|right]; exact E).
assert (CB := ceil_bounds r Hr). generalize PZ_pos pow_prec. intros P1 P2.
assert (Vs : xv (add_ru t (up_k t)) = XFin (IZR (Zceil r + kZ))).
{ apply (add_val _ _ r (IZR kZ)); [exact Vt|exact Vk| |apply ui_int_inrange; lia].
  rewrite RU_band0.
  - rewrite ui_Zceil_shift. reflexivity.
  - apply Rabs_lt_inv in Hr. rewrite <- PZ_val in Hr |- *.
    destruct K as [[E N]|[E N]]; rewrite E.
    + rewrite opp_IZR. rewrite Rabs_left by lra. split; lra.
    + rewrite Rabs_pos_eq by lra. split; lra. }
apply (add_int _ _ (IZR (Zceil r + kZ)) (- IZR kZ)).
- exact Vs.
- rewrite (xval_neg prec emax nan_opp), Vk. reflexivity.
- rewrite plus_IZR. ring.
- lia.
Qed.

(* e = RU(c - t): exact, except where c - t is above 1/2; below 1 in any case. *)
Local Lemma e_val :
  forall (t : float) (r : R), xv t = XFin r -> Rabs r < P ->
  xv (up_e t) = XFin (RUf (IZR (Zceil r) - r)).
Proof.
intros t r Vt Hr. unfold up_e.
assert (X0 : 0 <= IZR (Zceil r) - r) by (generalize (Zceil_ub r); lra).
assert (X1 : IZR (Zceil r) - r <= 1) by (generalize (Zceil_lb r); lra).
apply (add_val _ _ (IZR (Zceil r)) (- r)).
- exact (c_val t r Vt Hr).
- rewrite (xval_neg prec emax nan_opp), Vt. reflexivity.
- reflexivity.
- apply (le_1_inrange prec emax). split.
  + apply round_ge_generic; auto with typeclass_instances. apply generic_format_0.
  + apply round_le_generic; auto with typeclass_instances. apply (format_1 prec emax).
Qed.

Local Lemma e_exact :
  forall r : R, format r -> Rabs r < P -> IZR (Zceil r) - r <= / 2 ->
  RUf (IZR (Zceil r) - r) = IZR (Zceil r) - r.
Proof.
intros r Fr Hr Hx. apply round_generic; auto with typeclass_instances.
assert (CB := ceil_bounds r Hr). generalize PZ_pos pow_prec. intros P1 P2.
assert (Fc : format (IZR (Zceil r))) by (apply ui_format_int; lia).
generalize (Zceil_ub r) (Zceil_lb r). intros U L.
destruct (Z.lt_trichotomy (Zceil r) 0) as [N|[Z0|Q]].
- (* c <= -1: Sterbenz's lemma on -t and -c *)
  assert (Nc : IZR (Zceil r) <= -1) by (apply IZR_le; lia).
  replace (IZR (Zceil r) - r) with ((- r) - (- IZR (Zceil r))) by ring.
  apply sterbenz; auto with typeclass_instances; try (apply generic_format_opp; assumption);
    lra.
- (* c = 0: e = -t *)
  rewrite Z0. replace (IZR 0 - r) with (- r) by ring. apply generic_format_opp. exact Fr.
- (* c >= 1: Sterbenz's lemma on c and t *)
  assert (Pc : 1 <= IZR (Zceil r)) by (apply IZR_le; lia).
  apply sterbenz; auto with typeclass_instances; lra.
Qed.

Local Lemma e_above : forall r : R, / 2 < IZR (Zceil r) - r -> / 2 < RUf (IZR (Zceil r) - r).
Proof.
intros r H. destruct (round_UP_pt radix2 fexp (IZR (Zceil r) - r)) as [_ [G _]]. lra.
Qed.

(* f = RU(c - 1) = c - 1. *)
Local Lemma f_val :
  forall (t : float) (r : R), xv t = XFin r -> Rabs r < P ->
  xv (up_f t) = XFin (IZR (Zceil r - 1)).
Proof.
intros t r Vt Hr. unfold up_f.
assert (CB := ceil_bounds r Hr). generalize PZ_pos pow_prec. intros P1 P2.
apply (add_int _ _ (IZR (Zceil r)) (- 1)); [exact (c_val t r Vt Hr)|exact mo_val| |lia].
rewrite minus_IZR. ring.
Qed.

(* On a tie, b = 2 ceil(f/2), the even one of f and f + 1: f + 2k is between 2^p and 2^(p+1)
   in magnitude, where the numbers are the even integers. *)
Local Lemma b_val :
  forall (t : float) (r : R), xv t = XFin r -> Rabs r < P -> IZR (Zceil r) - r = / 2 ->
  xv (up_b t) = XFin (IZR (2 * Zceil (IZR (Zceil r - 1) / 2))).
Proof.
intros t r Vt Hr T. unfold up_b.
assert (Vf := f_val t r Vt Hr).
destruct (k_spec t r Vt) as [kZ [Vk K]].
assert (Vnk : xv (neg (up_k t)) = XFin (- IZR kZ))
  by (rewrite (xval_neg prec emax nan_opp), Vk; reflexivity).
assert (CB := ceil_bounds r Hr). generalize PZ_pos pow_prec. intros P1 P2.
set (c := Zceil r) in *. set (f := (c - 1)%Z) in *. set (m := Zceil (IZR f / 2)).
assert (Ef : f = (c - 1)%Z) by reflexivity.
(* the sign of t on a tie *)
assert (KC : (kZ = (- PZ)%Z /\ (c <= 0)%Z) \/ (kZ = PZ /\ (1 <= c)%Z)).
{ destruct K as [[E N]|[E N]]; [left|right]; split; trivial.
  - assert (Q : IZR c < IZR 1) by lra. apply lt_IZR in Q. lia.
  - assert (Q : IZR 0 < IZR c) by lra. apply lt_IZR in Q. lia. }
assert (M : (f <= 2 * m <= f + 1)%Z).
{ generalize (Zceil_ub (IZR f / 2)) (Zceil_lb (IZR f / 2)). fold m. intros U L. split.
  - apply le_IZR. rewrite mult_IZR. lra.
  - assert (Q : IZR (2 * m) < IZR (f + 2)) by (rewrite mult_IZR, plus_IZR; lra).
    apply lt_IZR in Q. lia. }
apply (add_int _ _ (IZR (2 * m + kZ)) (- IZR kZ)); [| exact Vnk | | lia];
  [|rewrite plus_IZR; ring].
apply (add_int _ _ (IZR (2 * m + 2 * kZ)) (- IZR kZ)); [| exact Vnk | | lia];
  [|rewrite !plus_IZR, !mult_IZR; ring].
apply (add_val _ _ (IZR (f + kZ)) (IZR kZ)); [| exact Vk | | apply int_inrange4; lia].
- apply (add_int _ _ (IZR f) (IZR kZ)); [exact Vf|exact Vk| |lia]. rewrite plus_IZR. ring.
- rewrite RU_band1.
  + replace ((IZR (f + kZ) + IZR kZ) / 2) with (IZR f / 2 + IZR kZ)
      by (rewrite plus_IZR; field).
    rewrite ui_Zceil_shift. fold m. rewrite !plus_IZR, !mult_IZR. ring.
  + rewrite <- plus_IZR, <- abs_IZR, <- PZ_val.
    replace (2 * IZR PZ) with (IZR (2 * PZ)) by (rewrite mult_IZR; ring).
    replace (4 * IZR PZ) with (IZR (4 * PZ)) by (rewrite mult_IZR; ring).
    split; [apply IZR_le|apply IZR_lt]; lia.
Qed.

(** ** The five lanes *)

Theorem lane_floor_xval : forall t : float, xv (lane_floor t) = xint Zfloor (xv t).
Proof.
intros t. unfold lane_floor. destruct (small_cases t) as [[r [Vt Hr]]|L].
- rewrite (small_true t r Vt Hr). cbv beta iota. rewrite Vt. cbn [xint].
  assert (Vc := c_val t r Vt Hr). assert (CB := ceil_bounds r Hr).
  generalize PZ_pos pow_prec. intros P1 P2.
  rewrite (lt_xval prec emax t (up_c t)), Vt, Vc. cbn [xlt].
  destruct (Rlt_bool_spec r (IZR (Zceil r))) as [I|I].
  + rewrite (floor_lt_ceil r I).
    apply (add_int _ _ (IZR (Zceil r)) (- 1)); [exact Vc|exact mo_val| |lia].
    rewrite minus_IZR. ring.
  + rewrite (floor_ge_ceil r I).
    apply (add_int _ _ (IZR (Zceil r)) 0); [exact Vc|exact (xval_pzero prec emax)|ring|lia].
- rewrite (small_false t L). cbv beta iota. apply large_xint; [exact Zfloor_IZR|exact L].
Qed.

Theorem lane_ceil_xval : forall t : float, xv (lane_ceil t) = xint Zceil (xv t).
Proof.
intros t. unfold lane_ceil. destruct (small_cases t) as [[r [Vt Hr]]|L].
- rewrite (small_true t r Vt Hr). cbv beta iota. rewrite Vt. cbn [xint].
  assert (Vc := c_val t r Vt Hr). assert (CB := ceil_bounds r Hr).
  generalize PZ_pos pow_prec. intros P1 P2.
  destruct (flt t (up_c t));
    (apply (add_int _ _ (IZR (Zceil r)) 0); [exact Vc|exact (xval_pzero prec emax)|ring|lia]).
- rewrite (small_false t L). cbv beta iota. apply large_xint; [exact Zceil_IZR|exact L].
Qed.

Theorem lane_trunc_xval : forall t : float, xv (lane_trunc t) = xint Ztrunc (xv t).
Proof.
intros t. unfold lane_trunc. destruct (small_cases t) as [[r [Vt Hr]]|L].
- rewrite (small_true t r Vt Hr). cbv beta iota. rewrite Vt. cbn [xint].
  assert (Vc := c_val t r Vt Hr). assert (CB := ceil_bounds r Hr).
  generalize PZ_pos pow_prec. intros P1 P2.
  rewrite !(lt_xval prec emax), Vt, Vc, (xval_pzero prec emax). cbn [xlt].
  destruct (Rlt_bool_spec r 0) as [N|N].
  + rewrite (Ztrunc_ceil r (Rlt_le _ _ N)).
    apply (add_int _ _ (IZR (Zceil r)) 0); [exact Vc|exact (xval_pzero prec emax)|ring|lia].
  + rewrite (Ztrunc_floor r N).
    destruct (Rlt_bool_spec r (IZR (Zceil r))) as [I|I].
    * rewrite (floor_lt_ceil r I).
      apply (add_int _ _ (IZR (Zceil r)) (- 1)); [exact Vc|exact mo_val| |lia].
      rewrite minus_IZR. ring.
    * rewrite (floor_ge_ceil r I).
      apply (add_int _ _ (IZR (Zceil r)) 0); [exact Vc|exact (xval_pzero prec emax)|ring|lia].
- rewrite (small_false t L). cbv beta iota. apply large_xint; [exact Ztrunc_IZR|exact L].
Qed.

Theorem lane_away_xval : forall t : float, xv (lane_away t) = xint ZnearestA (xv t).
Proof.
intros t. unfold lane_away. destruct (small_cases t) as [[r [Vt Hr]]|L].
- rewrite (small_true t r Vt Hr). cbv beta iota. rewrite Vt. cbn [xint].
  assert (Fr := val_format t r Vt).
  assert (Vc := c_val t r Vt Hr). assert (Ve := e_val t r Vt Hr).
  assert (CB := ceil_bounds r Hr). generalize PZ_pos pow_prec. intros P1 P2.
  rewrite !(lt_xval prec emax), (le_xval prec emax), Vt, Ve, half_val, (xval_pzero prec emax).
  cbn [xlt xle].
  generalize (Zceil_ub r) (Zceil_lb r). intros U L.
  destruct (Rlt_or_le r (IZR (Zceil r))) as [NI|I].
  + (* not an integer: up_half is 1/2 *)
    rewrite (half_exact (not_int_emin r Fr NI)).
    destruct (Rtotal_order (IZR (Zceil r) - r) (/ 2)) as [Lt|[Eq|Gt]].
    * (* below the tie: c *)
      rewrite (e_exact r Fr Hr (Rlt_le _ _ Lt)).
      rewrite (Rlt_bool_false (/ 2) (IZR (Zceil r) - r)) by lra.
      rewrite (Rle_bool_false (/ 2) (IZR (Zceil r) - r)) by lra.
      rewrite andb_false_r. cbn [orb].
      rewrite (near_ceil _ r Lt).
      apply (add_int _ _ (IZR (Zceil r)) 0); [exact Vc|exact (xval_pzero prec emax)|ring|lia].
    * (* the tie: away from zero *)
      rewrite (e_exact r Fr Hr (Req_le _ _ Eq)), Eq.
      rewrite (Rlt_bool_false (/ 2) (/ 2)) by lra.
      rewrite (Rle_bool_true (/ 2) (/ 2)) by lra.
      rewrite andb_true_r, orb_false_l, (away_tie r Eq).
      destruct (Rlt_bool r 0).
      -- apply (add_int _ _ (IZR (Zceil r)) (- 1)); [exact Vc|exact mo_val| |lia].
         rewrite minus_IZR. ring.
      -- apply (add_int _ _ (IZR (Zceil r)) 0); [exact Vc|exact (xval_pzero prec emax)|ring|lia].
    * (* above the tie: c - 1 *)
      rewrite (Rlt_bool_true (/ 2) _ (e_above r Gt)). cbn [orb].
      rewrite (near_floor _ r Gt).
      apply (add_int _ _ (IZR (Zceil r)) (- 1)); [exact Vc|exact mo_val| |lia].
      rewrite minus_IZR. ring.
  + (* an integer: e = 0 *)
    assert (X0 : IZR (Zceil r) - r = 0) by lra.
    rewrite X0, round_0 by auto with typeclass_instances.
    rewrite (Rlt_bool_false (RUf (1 / 2)) 0) by (generalize half_pos; lra).
    rewrite (Rle_bool_false (RUf (1 / 2)) 0) by exact half_pos.
    rewrite andb_false_r. cbn [orb].
    rewrite (near_ceil _ r) by lra.
    apply (add_int _ _ (IZR (Zceil r)) 0); [exact Vc|exact (xval_pzero prec emax)|ring|lia].
- rewrite (small_false t L). cbv beta iota. apply large_xint; [apply nearest_IZR|exact L].
Qed.

Theorem lane_even_xval : forall t : float, xv (lane_even t) = xint ZnearestE (xv t).
Proof.
intros t. unfold lane_even. destruct (small_cases t) as [[r [Vt Hr]]|L].
- rewrite (small_true t r Vt Hr). cbv beta iota. rewrite Vt. cbn [xint].
  assert (Fr := val_format t r Vt).
  assert (Vc := c_val t r Vt Hr). assert (Ve := e_val t r Vt Hr).
  rewrite !(lt_xval prec emax), Ve, half_val. cbn [xlt].
  generalize (Zceil_ub r) (Zceil_lb r). intros U L.
  destruct (Rlt_or_le r (IZR (Zceil r))) as [NI|I].
  + (* not an integer: up_half is 1/2 *)
    rewrite (half_exact (not_int_emin r Fr NI)).
    destruct (Rtotal_order (IZR (Zceil r) - r) (/ 2)) as [Lt|[Eq|Gt]].
    * (* below the tie: c *)
      rewrite (e_exact r Fr Hr (Rlt_le _ _ Lt)).
      rewrite (Rlt_bool_true (IZR (Zceil r) - r) (/ 2) Lt). cbv iota.
      rewrite Vc, (near_ceil _ r Lt). reflexivity.
    * (* the tie: the even one *)
      rewrite (e_exact r Fr Hr (Req_le _ _ Eq)), Eq.
      rewrite (Rlt_bool_false (/ 2) (/ 2)) by lra. cbv iota.
      rewrite (b_val t r Vt Hr Eq), (even_tie r Eq). reflexivity.
    * (* above the tie: f = c - 1 *)
      assert (G := e_above r Gt).
      rewrite (Rlt_bool_false (RUf (IZR (Zceil r) - r)) (/ 2)) by lra.
      rewrite (Rlt_bool_true (/ 2) _ G). cbv iota.
      rewrite (f_val t r Vt Hr), (near_floor _ r Gt). reflexivity.
  + (* an integer: e = 0 *)
    assert (X0 : IZR (Zceil r) - r = 0) by lra.
    rewrite X0, round_0 by auto with typeclass_instances.
    rewrite (Rlt_bool_true 0 (RUf (1 / 2)) half_pos). cbv iota.
    rewrite Vc, (near_ceil _ r) by lra. reflexivity.
- rewrite (small_false t L). cbv beta iota. apply large_xint; [apply nearest_IZR|exact L].
Qed.

End IeeeUpwardInteger.

(** * The generated statements *)

Theorem upward_floor_1_correct : upward_floor_1_spec.
Proof.
intros prec emax Hp He nan_plus nan_opp nan_abs xu xn CX.
rewrite (floor_eq prec emax nan_plus nan_opp nan_abs xu xn). cbv beta iota.
apply (upward_int_facts prec emax Zfloor Zceil).
- exact Zfloor_le.
- exact floor_near1.
- exact floor_odd.
- exact CX.
- apply lane_floor_xval.
- apply lane_ceil_xval.
Qed.

Theorem upward_ceil_1_correct : upward_ceil_1_spec.
Proof.
intros prec emax Hp He nan_plus nan_opp nan_abs xu xn CX.
rewrite (ceil_eq prec emax nan_plus nan_opp nan_abs xu xn). cbv beta iota.
apply (upward_int_facts prec emax Zceil Zfloor).
- exact Zceil_le.
- exact ceil_near1.
- exact ceil_odd.
- exact CX.
- apply lane_ceil_xval.
- apply lane_floor_xval.
Qed.

Theorem upward_trunc_1_correct : upward_trunc_1_spec.
Proof.
intros prec emax Hp He nan_plus nan_opp nan_abs xu xn CX.
rewrite (trunc_eq prec emax nan_plus nan_opp nan_abs xu xn). cbv beta iota.
apply (upward_int_facts prec emax Ztrunc Ztrunc).
- exact trunc_mono.
- exact trunc_near1.
- exact Ztrunc_opp.
- exact CX.
- apply lane_trunc_xval.
- apply lane_trunc_xval.
Qed.

Theorem upward_round_away_1_correct : upward_round_away_1_spec.
Proof.
intros prec emax Hp He nan_plus nan_opp nan_abs xu xn CX.
rewrite (away_eq prec emax nan_plus nan_opp nan_abs xu xn). cbv beta iota.
apply (upward_int_facts prec emax ZnearestA ZnearestA).
- apply nearest_mono.
- apply nearest_near1.
- exact away_odd.
- exact CX.
- apply lane_away_xval.
- apply lane_away_xval.
Qed.

Theorem upward_round_even_1_correct : upward_round_even_1_spec.
Proof.
intros prec emax Hp He nan_plus nan_opp nan_abs xu xn CX.
rewrite (even_eq prec emax nan_plus nan_opp nan_abs xu xn). cbv beta iota.
apply (upward_int_facts prec emax ZnearestE ZnearestE).
- apply nearest_mono.
- apply nearest_near1.
- exact even_odd.
- exact CX.
- apply lane_even_xval.
- apply lane_even_xval.
Qed.
