(* The square of a state of two limbs of the round-up interval, upward_sqr_2
   (gen/kernels/upward_sqr_2.kernel: sqr_r of the experimental header of 0.5.0;
   docs/developer/design/upward-multi.md, "The product, two limbs"), in the IEEE model: the
   theorem of its generated statement, upward_sqr_2_correct.

   The listing takes M = lexmax of the two bounds' pairs (the greater head, and on equal heads
   the greater second limb: max_nl and the test same), whose value is max(hi x, -lo x), and m,
   the lower bound's pair when its head tests <= 0 (x >= 0), else the upper bound's pair when its
   head tests <= 0 (x <= 0), else (+0, +0); lane 0 multiplies M by M, lane 1 m by -m
   (IeeeUpward2MulLane.mul_lane). Its result is the two lanes when both leading products pass
   the test (ok), else the slow path upward_mul_special_2(x, x).

   What is proved, for every precision from 7, every choice of the NaN each operation returns,
   every max_nl with max_nl_ok and max_nl_nan_ok, every sign test le0 with sign_ok and every test
   same with same_ok:
   - sqr_eq: the generated function is sqr_pick of the test ok, the two lanes and the slow path,
     by computation;
   - on ok: the leading product of lane 0 is finite, so M's head is: x is not the empty set
     (whose heads are NaNs, and max_nl of two NaNs is a NaN: max_nl_nan_ok, the property the
     statement assumes for this, upward-multi.md, decision 10), and no bound of x is +infinity
     (max_nl_ok: M's head is at least both heads): both bounds are upper pairs (sqr_heads);
   - the listing's lexmax of the two bounds is the real model's (lexmax_real_gen: when the
     greater head is a zero both heads are, since x is nonempty, and then so are their second
     limbs, whatever same answers); so lane 0 is two upper pairs with heads >= 0, lane 1 an upper
     pair with a head <= 0 times its negation, the two kinds of IeeeUpward2MulLane.lane_kind; the
     result contains the square of a member, so its lower bound is at most its upper one, and both
     lanes compute the real model's Upward2RealMulKernels.sqr_by exactly (sqr_lanes, by
     IeeeUpward2Mul.two_lanes);
   - the five conclusions then follow from the real model's sqr_by_correct (canonical, and
     containment) and sqr_by_width (the distance to the exact range, 40 u^2 |v| + 8 eta)
     (sqr_finish);
   - otherwise the result is the slow path's, whose theorem
     (IeeeUpward2MulSpecial.upward_mul_special_2_correct, on x and x) gives I1, I2, I3 and I5';
     its I4' holds since its hypotheses (a bounded x, exact bounds within 2^(emax-1)) make ok
     true: the fast-path lemma (sqr_fast_path), from IeeeUpward2MulNumLane.heads_product_not_big
     on M by M and on m by -m, whose values' products are squares of members of x. *)
From Stdlib Require Import Reals ZArith Bool Lia Lra.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Statements.
From Kairn Require Import Format Directed2.
From Kairn Require Import Upward2RealDefs Upward2RealOrder Upward2RealPairMul Upward2RealMulKernels.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeInterval1 IeeeDirected.
From Kairn Require Import IeeeUpwardOperations IeeeUpwardVocabulary IeeeUpwardVocabulary2.
From Kairn Require Import IeeeUpward2Facts IeeeUpward2SumFacts.
From Kairn Require Import IeeeUpward2MulLane IeeeUpward2MulSpecial.
From Kairn Require IeeeOperations IeeeUpward2Mul IeeeUpward2MulNumLane.
From Kairn.Gen Require Import Upward2Statements.
From Kairn.Gen Require Upward2Model.
Open Scope R_scope.

Section Sqr2.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus nan_mult : float -> float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_opp nan_abs : float -> nan_of.
Variable nan_const : nan_of.
Variable max_nl : float -> float -> float.
Hypothesis max_nl_ok_ : IeeeUpwardOperations.max_nl_ok prec emax max_nl.
Hypothesis max_nl_nan_ok_ : IeeeUpwardOperations.max_nl_nan_ok prec emax max_nl.
Variable le0 : float -> bool.
Hypothesis le0_ok_ : IeeeUpwardOperations.sign_ok prec emax le0.
Variable same : float -> float -> bool.
Hypothesis same_ok_ : IeeeUpwardOperations.same_ok prec emax same.

Notation emin := (3 - emax - prec)%Z.
Notation xv := (@xval prec emax).
Notation Om := (omega prec emax).
Notation fneg := (IeeeOperations.neg prec emax nan_opp).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation mul_ru := (IeeeUpwardOperations.mul_ru prec emax nan_mult).
Notation lane := (mul_lane prec emax nan_plus nan_minus nan_mult nan_fma nan_opp).
Notation notbig := (IeeeUpward2MulLane.notbig prec emax nan_abs).
Notation lexmax_f := (IeeeUpward2MulLane.lexmax_f prec emax max_nl same).
Notation special := (Upward2Model.upward_mul_special_2 prec emax nan_mult nan_opp nan_const max_nl).
Local Notation rg uh ul nh nl := (mkR (mkV (val uh) (val nh)) (mkV (val ul) (val nl))).

(** * The listing in three pieces *)

(* The pair m of lane 1, as the listing selects it with the tests bz = le0(xuh), az = le0(xnh):
   its head and its second limb. *)
Definition sq_kh (bz az : bool) (xuh xnh : float) : float :=
  if orb az bz then (if az then xnh else xuh) else pzero.
Definition sq_kl (bz az : bool) (xul xnl : float) : float :=
  if orb az bz then (if az then xnl else xul) else pzero.

(* The two lanes: M by M, and m by -m. *)
Definition sq_lanes (xuh xul xnh xnl : float)
  : float * (float * float) * (float * (float * float)) :=
  let m := lexmax_f xuh xul xnh xnl in
  let kh := sq_kh (le0 xuh) (le0 xnh) xuh xnh in
  let kl := sq_kl (le0 xuh) (le0 xnh) xul xnl in
  (lane (fst m) (snd m) (fst m) (snd m), lane kh kl (fneg kh) (fneg kl)).

Definition sq_ok (xuh xul xnh xnl : float) : bool :=
  let L := sq_lanes xuh xul xnh xnl in
  negb (orb (negb (notbig (fst (fst L)))) (negb (notbig (fst (snd L))))).

Definition sq_f (xuh xul xnh xnl : float) : float * float * float * float :=
  let L := sq_lanes xuh xul xnh xnl in
  (fst (snd (fst L)), snd (snd (fst L)), fst (snd (snd L)), snd (snd (snd L))).

Definition sqr_pick (ok : bool) (f s : float * float * float * float)
  : float * float * float * float :=
  let '(fuh, ful, fnh, fnl) := f in
  let '(suh, sul, snh, snl) := s in
  (if ok then fuh else suh, if ok then ful else sul,
   if ok then fnh else snh, if ok then fnl else snl).

Lemma sqr_eq :
  forall xuh xul xnh xnl : float,
  Upward2Model.upward_sqr_2 prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const
    max_nl le0 same xuh xul xnh xnl =
  sqr_pick (sq_ok xuh xul xnh xnl) (sq_f xuh xul xnh xnl) (special xuh xul xnh xnl xuh xul xnh xnl).
Proof. intros. reflexivity. Qed.

Lemma pick_ok : forall f s, sqr_pick true f s = f.
Proof. intros [[[a b] c] d] [[[e g] h] i]. reflexivity. Qed.

Lemma pick_special : forall f s, sqr_pick false f s = s.
Proof. intros [[[a b] c] d] [[[e g] h] i]. reflexivity. Qed.

(** * The listing's lexmax *)

(* lexmax_f computes the real model's lexmax of two pairs with finite limbs when a zero greater
   head makes both heads zeros, and a zero head has a zero second limb: if the greater head is a
   zero, same may answer either way on it, and every choice gives the second limb 0. *)
Lemma lexmax_real_gen :
  forall ah al bh bl : float, finite ah -> finite al -> finite bh -> finite bl ->
  (Rmax (val ah) (val bh) = 0 -> val ah = 0 /\ val bh = 0) ->
  (val ah = 0 -> val al = 0) -> (val bh = 0 -> val bl = 0) ->
  let m := lexmax_f ah al bh bl in
  let r := lexmax (val ah) (val al) (val bh) (val bl) in
  finite (fst m) /\ finite (snd m) /\ val (fst m) = fst r /\ val (snd m) = snd r.
Proof.
intros ah al bh bl Fah Fal Fbh Fbl H0 Za Zb. cbv zeta.
unfold IeeeUpward2MulLane.lexmax_f, lexmax, vmax, eqb, blend. cbv zeta. cbn [fst snd].
destruct (max_nl_real prec emax max_nl max_nl_ok_ ah bh Fah Fbh) as [Fm [Vm _]].
destruct (max_nl_real prec emax max_nl max_nl_ok_ al bl Fal Fbl) as [F1 [V1 _]].
set (mh := max_nl ah bh) in *.
assert (Vr : val mh = (if Rlt_bool (val bh) (val ah) then val ah else val bh)).
{ rewrite Vm. unfold Rmax. destruct (Rlt_bool_spec (val bh) (val ah));
  destruct (Rle_dec (val ah) (val bh)); lra. }
split; [exact Fm|]. rewrite <- Vr.
destruct (Req_dec (val mh) 0) as [Z|Z].
- (* the greater head is a zero: both heads and both second limbs are zeros *)
  assert (AB : val ah = 0 /\ val bh = 0) by (apply H0; rewrite <- Vm; exact Z).
  destruct AB as [A0 B0].
  assert (A1 := Za A0). assert (B1 := Zb B0).
  rewrite Z, A0, B0. rewrite (Req_bool_true 0 0 eq_refl).
  destruct (same mh ah); destruct (same mh bh); cbn [andb];
    (split; [assumption|split; [reflexivity|]]); rewrite ?V1; rewrite ?A1, ?B1;
    unfold Rmax; try destruct (Rle_dec 0 0); try destruct (Rlt_bool 0 0); reflexivity.
- rewrite (same_real prec emax same same_ok_ mh ah Fm Fah Z),
    (same_real prec emax same same_ok_ mh bh Fm Fbh Z).
  destruct (Req_bool (val mh) (val ah)); destruct (Req_bool (val mh) (val bh)); cbn [andb];
    (split; [assumption|split; [reflexivity|]]); try reflexivity.
  rewrite V1. unfold Rmax. destruct (Rlt_bool_spec (val bl) (val al));
    destruct (Rle_dec (val al) (val bl)); lra.
Qed.

(** * On ok *)

(* On ok, x is nonempty and bounded: the leading product of lane 0 is finite, so M's head is,
   which is a NaN for the empty set (max_nl_nan_ok) and +infinity for an unbounded x
   (max_nl_ok). *)
Lemma sqr_heads :
  forall xuh xul xnh xnl : float, upward_2 xuh xul xnh xnl ->
  sq_ok xuh xul xnh xnl = true -> upper_pair xuh xul /\ upper_pair xnh xnl.
Proof.
intros xuh xul xnh xnl CX OK.
unfold sq_ok, sq_lanes in OK. cbv zeta in OK. cbn [fst snd] in OK.
apply negb_true_iff, orb_false_iff in OK. destruct OK as [O1 _].
apply negb_false_iff in O1.
apply (IeeeUpward2Mul.notbig_lane prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs)
  in O1.
destruct O1 as [Fm _].
change (fst (lexmax_f xuh xul xnh xnl)) with (max_nl xuh xnh) in Fm.
destruct CX as [E|[Bu [Bn _]]].
- destruct E as [Nu [Nn _]].
  elim (upward2_nan_not_finite prec emax _ (max_nl_nan_ok_ xuh xnh Nu Nn) Fm).
- assert (Nu := upward2_bound_not_nan prec emax _ _ Bu).
  assert (Nn := upward2_bound_not_nan prec emax _ _ Bn).
  destruct (proj2 (max_nl_ok_ xuh xnh Nn) Nu) as [_ [L1 L2]].
  rewrite (upward_xval_finite prec emax _ Fm) in L1, L2.
  split.
  + destruct Bu as [P|[Eu _]]; [exact P|]. subst xuh. cbn in L1. discriminate L1.
  + destruct Bn as [P|[En _]]; [exact P|]. subst xnh. cbn in L2. discriminate L2.
Qed.

(* M: the listing's lexmax of the two bounds is the real model's, upper-normalized, with a head
   >= 0 (x is nonempty), and its value is max(hi x, -lo x). *)
Lemma sqr_M :
  forall xuh xul xnh xnl : float,
  upper_pair xuh xul -> upper_pair xnh xnl -> - (val xnh + val xnl) <= val xuh + val xul ->
  finite (fst (lexmax_f xuh xul xnh xnl)) /\ finite (snd (lexmax_f xuh xul xnh xnl)) /\
  val (fst (lexmax_f xuh xul xnh xnl)) = fst (lexmax (val xuh) (val xul) (val xnh) (val xnl)) /\
  val (snd (lexmax_f xuh xul xnh xnl)) = snd (lexmax (val xuh) (val xul) (val xnh) (val xnl)) /\
  upper_normalized emin prec (val (fst (lexmax_f xuh xul xnh xnl)))
    (val (snd (lexmax_f xuh xul xnh xnl))) /\
  0 <= val (fst (lexmax_f xuh xul xnh xnl)) /\
  val (fst (lexmax_f xuh xul xnh xnl)) + val (snd (lexmax_f xuh xul xnh xnl))
    = Rmax (val xuh + val xul) (val xnh + val xnl).
Proof.
intros xuh xul xnh xnl Pxu Pxn Ex.
assert (Nxu := upper_pair_normalized prec emax _ _ Pxu).
assert (Nxn := upper_pair_normalized prec emax _ _ Pxn).
destruct (upper_pair_sign prec emax _ _ Pxu) as [_ [_ Zu]].
destruct (upper_pair_sign prec emax _ _ Pxn) as [_ [_ Zn]].
assert (Lxu := upper_pair_l_nonpos prec emax _ _ Pxu).
assert (Lxn := upper_pair_l_nonpos prec emax _ _ Pxn).
assert (H0 : Rmax (val xuh) (val xnh) = 0 -> val xuh = 0 /\ val xnh = 0).
{ intros K. generalize (Rmax_l (val xuh) (val xnh)) (Rmax_r (val xuh) (val xnh)). rewrite K.
  intros K1 K2. split; lra. }
destruct (lexmax_real_gen _ _ _ _ (proj1 Pxu) (proj1 (proj2 Pxu)) (proj1 Pxn) (proj1 (proj2 Pxn))
            H0 Zu Zn) as [FM1 [FM2 [VM1 VM2]]].
destruct (lexmax_correct emin prec _ _ _ _ Nxu Nxn) as [_ [VM NM]].
assert (R0 : 0 <= fst (lexmax (val xuh) (val xul) (val xnh) (val xnl))).
{ unfold lexmax, vmax. cbn [fst]. destruct (Rlt_bool_spec (val xnh) (val xuh)); lra. }
rewrite VM1, VM2.
split; [exact FM1|split; [exact FM2|split; [reflexivity|split; [reflexivity|]]]].
split; [exact NM|split; [exact R0|exact VM]].
Qed.

(* m: the pair of lane 1 has the real model's limbs (sqr_low) and a head <= 0. *)
Lemma sq_k_facts :
  forall xuh xul xnh xnl : float, upper_pair xuh xul -> upper_pair xnh xnl ->
  finite (sq_kh (le0 xuh) (le0 xnh) xuh xnh) /\ finite (sq_kl (le0 xuh) (le0 xnh) xul xnl) /\
  val (sq_kh (le0 xuh) (le0 xnh) xuh xnh)
    = fst (sqr_low (le0 xnh) (le0 xuh) (val xuh) (val xnh) (val xul) (val xnl)) /\
  val (sq_kl (le0 xuh) (le0 xnh) xul xnl)
    = snd (sqr_low (le0 xnh) (le0 xuh) (val xuh) (val xnh) (val xul) (val xnl)) /\
  val (sq_kh (le0 xuh) (le0 xnh) xuh xnh) <= 0.
Proof.
intros xuh xul xnh xnl Pxu Pxn.
destruct (IeeeUpward2Mul.le0_spec_ieee prec emax le0 le0_ok_ xuh (proj1 Pxu)) as [Sx _].
destruct (IeeeUpward2Mul.le0_spec_ieee prec emax le0 le0_ok_ xnh (proj1 Pxn)) as [Sa _].
revert Sx Sa. unfold sq_kh, sq_kl, sqr_low.
destruct (le0 xnh); destruct (le0 xuh); cbn [orb fst snd]; intros Sx Sa;
  (split; [|split; [|split; [|split]]]);
  first [ exact (proj1 Pxu) | exact (proj1 (proj2 Pxu)) | exact (proj1 Pxn)
        | exact (proj1 (proj2 Pxn)) | reflexivity | exact (Sa eq_refl) | exact (Sx eq_refl)
        | apply Rle_refl ].
Qed.

(* A lane M by M passes the test when (M's value)^2 is at most 2^(emax-1); a lane m by -m when
   (m's value)^2 is (IeeeUpward2MulNumLane.heads_product_not_big). *)
Lemma lane0_not_big :
  (7 <= prec)%Z ->
  forall mh ml : float, finite mh -> upper_normalized emin prec (val mh) (val ml) ->
  Rabs ((val mh + val ml) * (val mh + val ml)) <= bpow radix2 (emax - 1) ->
  notbig (mul_ru mh mh) = true.
Proof.
intros H7 mh ml F N C.
destruct (small_tail_upper_normalized emin prec _ _ N) as [T _].
exact (IeeeUpward2MulNumLane.heads_product_not_big prec emax nan_mult nan_abs H7 _ _ _ _
         F F T T C).
Qed.

Lemma lane1_not_big :
  (7 <= prec)%Z ->
  forall kh kl : float, finite kh -> upper_normalized emin prec (val kh) (val kl) ->
  Rabs ((val kh + val kl) * (val kh + val kl)) <= bpow radix2 (emax - 1) ->
  notbig (mul_ru kh (fneg kh)) = true.
Proof.
intros H7 kh kl F N C.
destruct (small_tail_upper_normalized emin prec _ _ N) as [T T'].
rewrite <- (IeeeUpward2Mul.fneg_val prec emax nan_opp kh) in T'.
apply (IeeeUpward2MulNumLane.heads_product_not_big prec emax nan_mult nan_abs H7 _ _ _ _ F
         (IeeeUpward2Mul.fneg_finite' prec emax nan_opp _ F) T T').
rewrite (IeeeUpward2Mul.fneg_val prec emax nan_opp).
replace ((val kh + val kl) * (- val kh + - val kl))
  with (- ((val kh + val kl) * (val kh + val kl))) by ring.
rewrite Rabs_Ropp. exact C.
Qed.

(* The value of m squared is 0 or the square of a member of x. *)
Lemma sqr_low_square :
  forall (ap bn : bool) (uh nh ul nl : R), - (nh + nl) <= uh + ul ->
  (fst (sqr_low ap bn uh nh ul nl) + snd (sqr_low ap bn uh nh ul nl)) *
  (fst (sqr_low ap bn uh nh ul nl) + snd (sqr_low ap bn uh nh ul nl)) = 0 \/
  exists t, - (nh + nl) <= t <= uh + ul /\
  (fst (sqr_low ap bn uh nh ul nl) + snd (sqr_low ap bn uh nh ul nl)) *
  (fst (sqr_low ap bn uh nh ul nl) + snd (sqr_low ap bn uh nh ul nl)) = t * t.
Proof.
intros [|] [|] uh nh ul nl E; cbn [sqr_low fst snd];
  first [ right; exists (- (nh + nl)); split; [split; lra|ring]
        | right; exists (uh + ul); split; [split; lra|ring]
        | left; ring ].
Qed.

(* The real model's square, read on the limbs of x with the listing's tests. *)
Definition sq_real (xuh xul xnh xnl : float) : Rg :=
  sqr_by emin prec (le0 xuh, le0 xnh) (rg xuh xul xnh xnl).

(* On ok, the two lanes are the real model's, computed exactly. *)
Lemma sqr_lanes :
  (7 <= prec)%Z ->
  forall xuh xul xnh xnl : float,
  upper_pair xuh xul -> upper_pair xnh xnl -> - (val xnh + val xnl) <= val xuh + val xul ->
  sq_ok xuh xul xnh xnl = true ->
  let Rz := sq_real xuh xul xnh xnl in
  let '(zuh, zul, znh, znl) := sq_f xuh xul xnh xnl in
  xv zuh = XFin (lane0 (hreg Rz)) /\ xv zul = XFin (lane0 (lreg Rz)) /\
  xv znh = XFin (lane1 (hreg Rz)) /\ xv znl = XFin (lane1 (lreg Rz)) /\
  Rabs (lane0 (hreg Rz)) < Om /\ Rabs (lane1 (hreg Rz)) < Om.
Proof.
intros H7 xuh xul xnh xnl Pxu Pxn Ex OK.
destruct (sqr_M _ _ _ _ Pxu Pxn Ex) as [FM1 [FM2 [VM1 [VM2 [NM [R0 _]]]]]].
destruct (sq_k_facts _ _ _ _ Pxu Pxn) as [Fk1 [Fk2 [Vk1 [Vk2 Kn]]]].
assert (Nxu := upper_pair_normalized prec emax _ _ Pxu).
assert (Nxn := upper_pair_normalized prec emax _ _ Pxn).
assert (Nk := sqr_low_normalized emin prec (le0 xnh) (le0 xuh) _ _ _ _ Nxu Nxn).
rewrite <- Vk1, <- Vk2 in Nk.
(* the containment of the real model: its lower bound is at most its upper one *)
assert (CXr : canonical emin prec (rg xuh xul xnh xnl)) by (split; assumption).
destruct (sqr_by_correct emin prec (le0 xuh) (le0 xnh) _ CXr
            (proj1 (IeeeUpward2Mul.le0_spec_ieee prec emax le0 le0_ok_ xuh (proj1 Pxu)))
            (proj1 (IeeeUpward2Mul.le0_spec_ieee prec emax le0 le0_ok_ xnh (proj1 Pxn))))
  as [_ MR].
assert (Mx : mem (rg xuh xul xnh xnl) (val xuh + val xul))
  by (unfold mem, hi, nlo; cbn [lane0 lane1 hreg lreg]; lra).
destruct (MR _ Mx) as [Cp1 Cp2].
assert (Cp := Rle_trans _ _ _ Cp1 Cp2). clear MR Cp1 Cp2.
(* the two lanes and their kinds *)
unfold sq_real. unfold sq_ok in OK. unfold sq_f, sq_lanes in OK |- *. cbv zeta in OK |- *.
cbn [fst snd] in OK |- *.
apply negb_true_iff, orb_false_iff in OK. destruct OK as [N0 N1].
apply negb_false_iff in N0. apply negb_false_iff in N1.
rewrite sqr_by_eq in Cp |- *. cbv zeta in Cp |- *.
unfold hi, nlo in Cp. cbn [lane0 lane1 hreg lreg] in Cp |- *.
rewrite <- VM1, <- VM2, <- Vk1, <- Vk2 in Cp |- *.
rewrite <- (IeeeUpward2Mul.fneg_val prec emax nan_opp (sq_kh (le0 xuh) (le0 xnh) xuh xnh)),
  <- (IeeeUpward2Mul.fneg_val prec emax nan_opp (sq_kl (le0 xuh) (le0 xnh) xul xnl))
  in Cp |- *.
assert (K0 : lane_kind emin prec (val (fst (lexmax_f xuh xul xnh xnl)))
               (val (snd (lexmax_f xuh xul xnh xnl))) (val (fst (lexmax_f xuh xul xnh xnl)))
               (val (snd (lexmax_f xuh xul xnh xnl))))
  by (left; split; [exact NM|split; [exact NM|split; exact R0]]).
assert (K1 : lane_kind emin prec (val (sq_kh (le0 xuh) (le0 xnh) xuh xnh))
               (val (sq_kl (le0 xuh) (le0 xnh) xul xnl))
               (val (fneg (sq_kh (le0 xuh) (le0 xnh) xuh xnh)))
               (val (fneg (sq_kl (le0 xuh) (le0 xnh) xul xnl)))).
{ right. rewrite !(IeeeUpward2Mul.fneg_val prec emax nan_opp), !Ropp_involutive.
  split; [exact Nk|split; [exact Nk|split; [exact Kn|lra]]]. }
exact (IeeeUpward2Mul.two_lanes prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs
         H7 _ _ _ _ _ _ _ _ FM1 FM2 FM1 FM2 Fk1 Fk2
         (IeeeUpward2Mul.fneg_finite' prec emax nan_opp _ Fk1)
         (IeeeUpward2Mul.fneg_finite' prec emax nan_opp _ Fk2) K0 K1 N0 N1 Cp).
Qed.

(** * The five conclusions from the real model's *)

Lemma sqr_finish :
  (7 <= prec)%Z ->
  forall (xuh xul xnh xnl zuh zul znh znl : float) (Rz : Rg),
  upward_2 xuh xul xnh xnl -> upper_pair xuh xul -> upper_pair xnh xnl ->
  xv zuh = XFin (lane0 (hreg Rz)) -> xv zul = XFin (lane0 (lreg Rz)) ->
  xv znh = XFin (lane1 (hreg Rz)) -> xv znl = XFin (lane1 (lreg Rz)) ->
  Rabs (lane0 (hreg Rz)) < Om -> Rabs (lane1 (hreg Rz)) < Om ->
  canonical emin prec Rz ->
  (forall s, mem (rg xuh xul xnh xnl) s -> mem Rz (s * s)) ->
  (forall v, (forall s, mem (rg xuh xul xnh xnl) s -> s * s <= v) ->
   hi Rz - v <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin) ->
  (forall v, (forall s, mem (rg xuh xul xnh xnl) s -> v <= s * s) ->
   v - (- nlo Rz) <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin) ->
  upward_2 zuh zul znh znl /\
  (upward_empty_2 zuh zul znh znl <-> upward_empty_2 xuh xul xnh xnl) /\
  (forall x : R, in_upward_2 xuh xul xnh xnl x -> in_upward_2 zuh zul znh znl (x * x)) /\
  (upward_bounded_2 xuh xul xnh xnl ->
   forall lo hi : R,
   range_lower (range_1 (fun x : R => x * x) (in_upward_2 xuh xul xnh xnl)) (XFin lo) ->
   range_upper (range_1 (fun x : R => x * x) (in_upward_2 xuh xul xnh xnl)) (XFin hi) ->
   Rabs lo <= bpow radix2 (emax - 1) -> Rabs hi <= bpow radix2 (emax - 1) ->
   upward_bounded_2 zuh zul znh znl /\
   lo - (- (val znh + val znl))
     <= 40 * (bpow radix2 (- prec)) ^ 2 * Rabs lo + 8 * bpow radix2 (ieee_emin prec emax) /\
   (val zuh + val zul) - hi
     <= 40 * (bpow radix2 (- prec)) ^ 2 * Rabs hi + 8 * bpow radix2 (ieee_emin prec emax)) /\
  (upward_bounded_2 zuh zul znh znl ->
   forall z : R, range_1 (fun x : R => x * x) (in_upward_2 xuh xul xnh xnl) z ->
   Rabs z <= omega prec emax).
Proof.
intros H7 xuh xul xnh xnl zuh zul znh znl Rz CX Pxu Pxn Zuh Zul Znh Znl Au An CR MR WU WL.
destruct (IeeeUpward2Mul.pairs_nonempty prec emax _ _ _ _ CX Pxu Pxn) as [NX Ex].
(* the members of the operand *)
assert (MX : forall t, in_upward_2 xuh xul xnh xnl t <-> mem (rg xuh xul xnh xnl) t).
{ intros t. unfold in_upward_2, xmember, mem, hi, nlo. cbn [lane0 lane1 hreg lreg].
  rewrite (upper_pair_xval_2 prec emax _ _ Pxu), (upper_pair_xval_2 prec emax _ _ Pxn).
  cbn [xopp].
  split; intros [K1 K2]; split.
  - apply upward2_xle_fin in K1. lra.
  - apply upward2_xle_fin in K2. lra.
  - apply upward2_xle_fin. lra.
  - apply upward2_xle_fin. lra. }
assert (Mx0 : mem (rg xuh xul xnh xnl) (val xuh + val xul))
  by (unfold mem, hi, nlo; cbn [lane0 lane1 hreg lreg]; lra).
destruct (MR _ Mx0) as [M1 M2]. unfold hi, nlo in M1, M2.
(* the result: two upper pairs *)
destruct (upward_xval_real prec emax _ _ Zuh) as [Fzuh Vzuh].
destruct (upward_xval_real prec emax _ _ Zul) as [Fzul Vzul].
destruct (upward_xval_real prec emax _ _ Znh) as [Fznh Vznh].
destruct (upward_xval_real prec emax _ _ Znl) as [Fznl Vznl].
destruct CR as [[_ [_ Ru]] [_ [_ Rn]]].
assert (Pzu : upper_pair zuh zul).
{ split; [exact Fzuh|split; [exact Fzul|split]].
  - rewrite Vzuh, Vzul. exact Ru.
  - intros K. rewrite Vzuh in K. lra. }
assert (Pzn : upper_pair znh znl).
{ split; [exact Fznh|split; [exact Fznl|split]].
  - rewrite Vznh, Vznl. exact Rn.
  - intros K. rewrite Vznh in K. lra. }
assert (Nz : upward_nonempty_2 zuh zul znh znl).
{ split; [left; exact Pzu|split; [left; exact Pzn|]].
  rewrite (upper_pair_xval_2 prec emax _ _ Pzu), (upper_pair_xval_2 prec emax _ _ Pzn).
  split; [|split; reflexivity]. cbn [xopp]. apply upward2_xle_fin.
  rewrite Vzuh, Vzul, Vznh, Vznl. lra. }
(* I3 *)
assert (I3 : forall x : R, in_upward_2 xuh xul xnh xnl x -> in_upward_2 zuh zul znh znl (x * x)).
{ intros x Hx. apply MX in Hx. destruct (MR _ Hx) as [K1 K2].
  unfold hi, nlo in K1, K2.
  unfold in_upward_2, xmember.
  rewrite (upper_pair_xval_2 prec emax _ _ Pzu), (upper_pair_xval_2 prec emax _ _ Pzn).
  cbn [xopp]. rewrite Vzuh, Vzul, Vznh, Vznl.
  split; apply upward2_xle_fin; lra. }
split; [right; exact Nz|].
split.
{ split.
  - intros E. elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ E Nz).
  - intros E. elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ E NX). }
split; [exact I3|].
split.
{ intros _ lo0 hi0 [L _] [U _] _ _.
  assert (Lo : forall s, mem (rg xuh xul xnh xnl) s -> lo0 <= s * s).
  { intros s Hs. apply MX in Hs.
    apply upward2_xle_fin. apply L. exists s. split; [exact Hs|reflexivity]. }
  assert (Hi : forall s, mem (rg xuh xul xnh xnl) s -> s * s <= hi0).
  { intros s Hs. apply MX in Hs.
    apply upward2_xle_fin. apply U. exists s. split; [exact Hs|reflexivity]. }
  assert (E1 : 40 * (bpow radix2 (- prec)) ^ 2 = 40 * (u prec * u prec)) by (unfold u; ring).
  assert (E2 : bpow radix2 (ieee_emin prec emax) = eta emin) by reflexivity.
  rewrite E1, E2.
  split; [split; assumption|split].
  - rewrite Vznh, Vznl. exact (WL lo0 Lo).
  - rewrite Vzuh, Vzul. exact (WU hi0 Hi). }
intros Bz z [x [Hx E]]. subst z.
exact (upward_2_bounded_range prec emax _ _ _ _ Nz (proj1 Bz) (proj2 Bz) _ (I3 x Hx)).
Qed.

(** * The fast-path lemma *)

(* A bounded x whose exact range of squares has bounds within 2^(emax-1): M's value is hi x or
   -lo x and m's is 0, -lo x or hi x, whose squares are in that range, so both leading products
   pass the test: ok holds. *)
Lemma sqr_fast_path :
  (7 <= prec)%Z ->
  forall xuh xul xnh xnl : float,
  upward_2 xuh xul xnh xnl -> upward_bounded_2 xuh xul xnh xnl ->
  forall lo hi : R,
  range_lower (range_1 (fun x : R => x * x) (in_upward_2 xuh xul xnh xnl)) (XFin lo) ->
  range_upper (range_1 (fun x : R => x * x) (in_upward_2 xuh xul xnh xnl)) (XFin hi) ->
  Rabs lo <= bpow radix2 (emax - 1) -> Rabs hi <= bpow radix2 (emax - 1) ->
  sq_ok xuh xul xnh xnl = true.
Proof.
intros H7 xuh xul xnh xnl CX BX lo0 hi0 [L _] [U _] Blo Bhi.
destruct (upward2_bounded_pairs prec emax _ _ _ _ CX BX) as [Pxu Pxn].
destruct (IeeeUpward2Mul.pairs_nonempty prec emax _ _ _ _ CX Pxu Pxn) as [_ Ex].
assert (Mx : forall t, - (val xnh + val xnl) <= t <= val xuh + val xul ->
             in_upward_2 xuh xul xnh xnl t).
{ intros t [T1 T2]. unfold in_upward_2, xmember.
  rewrite (upper_pair_xval_2 prec emax _ _ Pxu), (upper_pair_xval_2 prec emax _ _ Pxn).
  cbn [xopp]. split; apply upward2_xle_fin; assumption. }
destruct (Rabs_le_inv _ _ Blo) as [B1 B2]. destruct (Rabs_le_inv _ _ Bhi) as [B3 B4].
assert (Cr : forall t, - (val xnh + val xnl) <= t <= val xuh + val xul ->
             Rabs (t * t) <= bpow radix2 (emax - 1)).
{ intros t Ht.
  assert (Rz : range_1 (fun x : R => x * x) (in_upward_2 xuh xul xnh xnl) (t * t))
    by (exists t; split; [apply Mx; exact Ht|reflexivity]).
  generalize (L _ Rz) (U _ Rz). rewrite !upward2_xle_fin. intros K1 K2.
  apply Rabs_le. lra. }
destruct (sqr_M _ _ _ _ Pxu Pxn Ex) as [FM1 [_ [_ [_ [NM [_ VM]]]]]].
destruct (sq_k_facts _ _ _ _ Pxu Pxn) as [Fk1 [_ [Vk1 [Vk2 _]]]].
assert (Nk := sqr_low_normalized emin prec (le0 xnh) (le0 xuh) _ _ _ _
                (upper_pair_normalized prec emax _ _ Pxu) (upper_pair_normalized prec emax _ _ Pxn)).
rewrite <- Vk1, <- Vk2 in Nk.
assert (N0 := lane0_not_big H7 _ _ FM1 NM).
assert (N1 := lane1_not_big H7 _ _ Fk1 Nk).
unfold sq_ok, sq_lanes. cbv zeta. cbn [fst snd].
rewrite !(IeeeUpward2Mul.lane_fst prec emax nan_plus nan_minus nan_mult nan_fma nan_opp).
rewrite N0; [rewrite N1; [reflexivity|]|].
- (* m by -m *)
  rewrite Vk1, Vk2.
  destruct (sqr_low_square (le0 xnh) (le0 xuh) _ _ _ _ Ex) as [Z|[t [Ht E]]].
  + rewrite Z, Rabs_R0. apply bpow_ge_0.
  + rewrite E. apply Cr. exact Ht.
- (* M by M *)
  rewrite VM. unfold Rmax. destruct (Rle_dec (val xuh + val xul) (val xnh + val xnl)).
  + replace ((val xnh + val xnl) * (val xnh + val xnl))
      with ((- (val xnh + val xnl)) * (- (val xnh + val xnl))) by ring.
    apply Cr. lra.
  + apply Cr. lra.
Qed.

(** * The theorem, in the section *)

Theorem sqr_main :
  (7 <= prec)%Z ->
  forall xuh xul xnh xnl : float,
  upward_2 xuh xul xnh xnl ->
  let '(zuh, zul, znh, znl) :=
    Upward2Model.upward_sqr_2 prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs
      nan_const max_nl le0 same xuh xul xnh xnl in
  let X := in_upward_2 xuh xul xnh xnl in
  let A := 40 * (bpow radix2 (- prec)) ^ 2 in
  let B := 8 * bpow radix2 (ieee_emin prec emax) in
  upward_2 zuh zul znh znl /\
  (upward_empty_2 zuh zul znh znl <-> upward_empty_2 xuh xul xnh xnl) /\
  (forall x : R, X x -> in_upward_2 zuh zul znh znl (x * x)) /\
  (upward_bounded_2 xuh xul xnh xnl ->
   forall lo hi : R,
   range_lower (range_1 (fun x : R => x * x) X) (XFin lo) ->
   range_upper (range_1 (fun x : R => x * x) X) (XFin hi) ->
   Rabs lo <= bpow radix2 (emax - 1) -> Rabs hi <= bpow radix2 (emax - 1) ->
   upward_bounded_2 zuh zul znh znl /\
   lo - (- (val znh + val znl)) <= A * Rabs lo + B /\
   (val zuh + val zul) - hi <= A * Rabs hi + B) /\
  (upward_bounded_2 zuh zul znh znl ->
   forall z : R, range_1 (fun x : R => x * x) X z -> Rabs z <= omega prec emax).
Proof.
intros H7 xuh xul xnh xnl CX.
rewrite sqr_eq.
destruct (sq_ok xuh xul xnh xnl) eqn:OK.
- (* the two lanes *)
  rewrite pick_ok.
  destruct (sqr_heads _ _ _ _ CX OK) as [Pxu Pxn].
  destruct (IeeeUpward2Mul.pairs_nonempty prec emax _ _ _ _ CX Pxu Pxn) as [_ Ex].
  generalize (sqr_lanes H7 _ _ _ _ Pxu Pxn Ex OK).
  destruct (sq_f xuh xul xnh xnl) as [[[zuh zul] znh] znl].
  cbv beta iota zeta. intros [Zuh [Zul [Znh [Znl [Au An]]]]].
  assert (CXr : canonical emin prec (rg xuh xul xnh xnl))
    by (split; apply (upper_pair_normalized prec emax); assumption).
  assert (Sx := IeeeUpward2Mul.le0_spec_ieee prec emax le0 le0_ok_ xuh (proj1 Pxu)).
  assert (Sa := IeeeUpward2Mul.le0_spec_ieee prec emax le0 le0_ok_ xnh (proj1 Pxn)).
  destruct (sqr_by_correct emin prec (le0 xuh) (le0 xnh) _ CXr (proj1 Sx) (proj1 Sa)) as [CR MR].
  destruct (sqr_by_width emin prec H7 (le0 xuh) (le0 xnh) _ CXr Ex Sx Sa) as [WU WL].
  exact (sqr_finish H7 _ _ _ _ zuh zul znh znl (sq_real xuh xul xnh xnl) CX Pxu Pxn
           Zuh Zul Znh Znl Au An CR MR WU WL).
- (* the slow path *)
  rewrite pick_special.
  pose proof (upward_mul_special_2_correct prec emax prec_gt_0_ prec_lt_emax_ nan_mult nan_opp
                nan_const max_nl max_nl_ok_ xuh xul xnh xnl xuh xul xnh xnl CX CX) as SP.
  revert SP. destruct (special xuh xul xnh xnl xuh xul xnh xnl) as [[[zuh zul] znh] znl].
  cbv beta iota zeta. intros [I1 [I2 [I3 I5]]].
  split; [exact I1|split; [tauto|split; [intros x Hx; exact (I3 x x Hx Hx)|split]]].
  + intros BX lo0 hi0 L U Blo Bhi. exfalso.
    assert (K := sqr_fast_path H7 _ _ _ _ CX BX lo0 hi0 L U Blo Bhi).
    rewrite OK in K. discriminate K.
  + intros Bz z [x [Hx E]]. apply (I5 Bz z). exists x, x.
    split; [exact Hx|split; [exact Hx|exact E]].
Qed.

End Sqr2.

Theorem upward_sqr_2_correct : upward_sqr_2_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const max_nl Hmax
  Hnan le0 Hle0 same Hsame.
exact (@sqr_main prec emax Hp He nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const
         max_nl Hmax Hnan le0 Hle0 same Hsame).
Qed.
