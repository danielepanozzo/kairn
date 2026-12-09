(* The product of two states of two limbs of the round-up interval, upward_mul_2
   (gen/kernels/upward_mul_2.kernel; docs/developer/design/upward-multi.md, "The product, two
   limbs"), in the IEEE model: the theorem of its generated statement, upward_mul_2_correct.

   The listing tests the signs of the four heads (le0), selects by them the two lanes of one row
   of the table kCases (two pairs per lane, the second one negated where the row says), and
   computes the two lanes (IeeeUpward2MulLane.mul_lane); the two candidates of the row where both
   operands contain 0 in their interior (k: the products of the lower bound of x, h: those of
   its upper bound) are computed as well and compared lane by lane by lexmax. Its result is the
   selected row's lanes
   when the row is not that one and both leading products pass the test (ok), else the lexmax of
   the candidates when the row is that one and their four leading products pass the test (okz),
   else the slow path upward_mul_special_2.

   What is proved, for every precision from 7, every choice of the NaN each operation returns,
   every max_nl with max_nl_ok, every sign test le0 with sign_ok and every test same with
   same_ok:
   - mul2_eq: the generated function is mul2_pick of five pieces (the test ok, the test okz, the
     row's lanes, the lexmax of the candidates, the slow path), by computation;
   - on ok: every head is finite (a used head by the test of its leading product, an unused one
     by its sign test, which is true: ok_heads), the selected lanes are a row of the real model's
     table Upward2RealMulKernels.mul_table_by with the same tests (sel_facts), each lane of one of
     the two kinds of IeeeUpward2MulLane.lane_kind; so each lane's head is at most pred(Omega)
     (lane_head) and, since the result contains a product of members, at least -pred(Omega): the
     lanes compute the real model's values exactly (two_lanes, by mul_lane_real);
   - on okz: the four candidates are lanes of two upper pairs with heads >= 0, so their heads are
     in [0, pred(Omega)] and they compute the real model's values, and the listing's lexmax is the
     real model's (lexmax_real): the result is the real model's mul_zero_zero, the table's row of
     the tests all false (okz_lanes);
   - the five conclusions then follow from the real model's mul_table_by_correct (canonical, and
     containment) and mul_table_by_width (the distance to the exact range, 40 u^2 |v| + 8 eta)
     (mul2_finish);
   - otherwise the result is the slow path's, whose theorem
     (IeeeUpward2MulSpecial.upward_mul_special_2_correct) gives I1, I2, I3 and I5'; its I4' holds
     since its hypotheses (bounded operands, exact bounds within 2^(emax-1)) make ok or okz true:
     the fast-path lemma (fast_path), from IeeeUpward2MulLane.heads_product_not_big on the four
     pairs of bounds, whose products are corners of the exact range. *)
From Stdlib Require Import Reals ZArith Bool Lia Lra.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Statements.
From Kairn Require Import Format Directed2.
From Kairn Require Import Upward2RealDefs Upward2RealOrder Upward2RealPairMul Upward2RealMulKernels.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeInterval1 IeeeDirected.
From Kairn Require Import IeeeUpwardOperations IeeeUpwardVocabulary IeeeUpwardVocabulary2.
From Kairn Require Import IeeeUpward2Facts IeeeUpward2SumFacts.
From Kairn Require Import IeeeUpward2MulLane IeeeUpward2MulSpecial.
From Kairn Require IeeeOperations.
From Kairn.Gen Require Import Upward2Statements.
From Kairn.Gen Require Upward2Model.
Open Scope R_scope.

Section Mul2.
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
Variable le0 : float -> bool.
Hypothesis le0_ok_ : IeeeUpwardOperations.sign_ok prec emax le0.
Variable same : float -> float -> bool.
Hypothesis same_ok_ : IeeeUpwardOperations.same_ok prec emax same.

Notation emin := (3 - emax - prec)%Z.
Notation xv := (@xval prec emax).
Notation Om := (omega prec emax).
Notation fneg := (IeeeOperations.neg prec emax nan_opp).
Notation mul_ru := (IeeeUpwardOperations.mul_ru prec emax nan_mult).
Notation lane := (mul_lane prec emax nan_plus nan_minus nan_mult nan_fma nan_opp).
Notation notbig := (IeeeUpward2MulLane.notbig prec emax nan_abs).
Notation lexmax_f := (IeeeUpward2MulLane.lexmax_f prec emax max_nl same).
Notation special := (Upward2Model.upward_mul_special_2 prec emax nan_mult nan_opp nan_const max_nl).
Local Notation reg uh nh ul nl := (mkR (mkV uh nh) (mkV ul nl)).

(** * The listing in five pieces *)

(* The selects of the two lanes, as the listing writes them. *)
Definition sel_u (bx ax dy cy : bool) (xuh xul xnh xnl yuh yul ynh ynl : float)
  : float * float * float * float :=
  let nax := negb ax in
  let xneg := andb bx nax in
  let ncy := negb cy in
  let yneg := andb dy ncy in
  let phau := if ax then xuh else xnh in
  let plau := if ax then xul else xnl in
  let phbu := if yneg then xnh else phau in
  let plbu := if yneg then xnl else plau in
  let phu := if cy then xuh else phbu in
  let plu := if cy then xul else plbu in
  let qhau := if cy then yuh else ynh in
  let qlau := if cy then yul else ynl in
  let qhbu := if xneg then ynh else qhau in
  let qlbu := if xneg then ynl else qlau in
  let qhcu := if ax then yuh else qhbu in
  let qlcu := if ax then yul else qlbu in
  let sap := andb ax cy in
  let san := andb xneg yneg in
  let sa := orb sap san in
  let sbp := andb ax yneg in
  let sbn := andb xneg cy in
  let sb := orb sbp sbn in
  let fhau := qhcu in
  let flau := qlcu in
  let fhbu := fneg qhcu in
  let flbu := fneg qlcu in
  let qhdu := if sb then fhbu else qhcu in
  let qldu := if sb then flbu else qlcu in
  let qhu := if sa then fhau else qhdu in
  let qlu := if sa then flau else qldu in
  (phu, plu, qhu, qlu).

Definition sel_n (bx ax dy cy : bool) (xuh xul xnh xnl yuh yul ynh ynl : float)
  : float * float * float * float :=
  let nax := negb ax in
  let xneg := andb bx nax in
  let ncy := negb cy in
  let yneg := andb dy ncy in
  let phan := if ax then xuh else xnh in
  let plan := if ax then xul else xnl in
  let phbn := if yneg then xuh else phan in
  let plbn := if yneg then xul else plan in
  let phn := if cy then xnh else phbn in
  let pln := if cy then xnl else plbn in
  let qhan := if cy then yuh else ynh in
  let qlan := if cy then yul else ynl in
  let qhbn := if xneg then yuh else qhan in
  let qlbn := if xneg then yul else qlan in
  let qhcn := if ax then ynh else qhbn in
  let qlcn := if ax then ynl else qlbn in
  let sap := andb ax cy in
  let san := andb xneg yneg in
  let sa := orb sap san in
  let sbp := andb ax yneg in
  let sbn := andb xneg cy in
  let sb := orb sbp sbn in
  let fhan := fneg qhcn in
  let flan := fneg qlcn in
  let fhbn := qhcn in
  let flbn := qlcn in
  let qhdn := if sb then fhbn else qhcn in
  let qldn := if sb then flbn else qlcn in
  let qhn := if sa then fhan else qhdn in
  let qln := if sa then flan else qldn in
  (phn, pln, qhn, qln).

Definition lane4 (s : float * float * float * float) : float * (float * float) :=
  let '(ph, pl, qh, ql) := s in lane ph pl qh ql.

(* The row where both operands contain 0 in their interior. *)
Definition m2_zz (bx ax dy cy : bool) : bool :=
  andb (andb (negb ax) (negb bx)) (andb (negb cy) (negb dy)).

Definition m2_ok (xuh xul xnh xnl yuh yul ynh ynl : float) : bool :=
  let bx := le0 xuh in
  let ax := le0 xnh in
  let dy := le0 yuh in
  let cy := le0 ynh in
  let fu := lane4 (sel_u bx ax dy cy xuh xul xnh xnl yuh yul ynh ynl) in
  let fn := lane4 (sel_n bx ax dy cy xuh xul xnh xnl yuh yul ynh ynl) in
  andb (negb (m2_zz bx ax dy cy)) (negb (orb (negb (notbig (fst fu))) (negb (notbig (fst fn))))).

Definition m2_okz (xuh xul xnh xnl yuh yul ynh ynl : float) : bool :=
  let ku := lane xnh xnl ynh ynl in
  let kn := lane xnh xnl yuh yul in
  let hu := lane xuh xul yuh yul in
  let hn := lane xuh xul ynh ynl in
  andb (m2_zz (le0 xuh) (le0 xnh) (le0 yuh) (le0 ynh))
    (negb (orb (orb (negb (notbig (fst ku))) (negb (notbig (fst kn))))
               (orb (negb (notbig (fst hu))) (negb (notbig (fst hn)))))).

Definition m2_f (xuh xul xnh xnl yuh yul ynh ynl : float) : float * float * float * float :=
  let bx := le0 xuh in
  let ax := le0 xnh in
  let dy := le0 yuh in
  let cy := le0 ynh in
  let fu := lane4 (sel_u bx ax dy cy xuh xul xnh xnl yuh yul ynh ynl) in
  let fn := lane4 (sel_n bx ax dy cy xuh xul xnh xnl yuh yul ynh ynl) in
  (fst (snd fu), snd (snd fu), fst (snd fn), snd (snd fn)).

Definition m2_m (xuh xul xnh xnl yuh yul ynh ynl : float) : float * float * float * float :=
  let ku := lane xnh xnl ynh ynl in
  let kn := lane xnh xnl yuh yul in
  let hu := lane xuh xul yuh yul in
  let hn := lane xuh xul ynh ynl in
  let mu := lexmax_f (fst (snd ku)) (snd (snd ku)) (fst (snd hu)) (snd (snd hu)) in
  let mn := lexmax_f (fst (snd kn)) (snd (snd kn)) (fst (snd hn)) (snd (snd hn)) in
  (fst mu, snd mu, fst mn, snd mn).

Definition mul2_pick (ok okz : bool) (f m s : float * float * float * float)
  : float * float * float * float :=
  let '(fuh, ful, fnh, fnl) := f in
  let '(muh, mul, mnh, mnl) := m in
  let '(suh, sul, snh, snl) := s in
  (if ok then fuh else if okz then muh else suh,
   if ok then ful else if okz then mul else sul,
   if ok then fnh else if okz then mnh else snh,
   if ok then fnl else if okz then mnl else snl).

Lemma mul2_eq :
  forall xuh xul xnh xnl yuh yul ynh ynl : float,
  Upward2Model.upward_mul_2 prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const
    max_nl le0 same xuh xul xnh xnl yuh yul ynh ynl =
  mul2_pick (m2_ok xuh xul xnh xnl yuh yul ynh ynl) (m2_okz xuh xul xnh xnl yuh yul ynh ynl)
    (m2_f xuh xul xnh xnl yuh yul ynh ynl) (m2_m xuh xul xnh xnl yuh yul ynh ynl)
    (special xuh xul xnh xnl yuh yul ynh ynl).
Proof. intros. reflexivity. Qed.

Lemma pick_ok : forall okz f m s, mul2_pick true okz f m s = f.
Proof. intros okz [[[a b] c] d] [[[e g] h] i] [[[j k] l] n]. reflexivity. Qed.

Lemma pick_okz : forall f m s, mul2_pick false true f m s = m.
Proof. intros [[[a b] c] d] [[[e g] h] i] [[[j k] l] n]. reflexivity. Qed.

Lemma pick_special : forall f m s, mul2_pick false false f m s = s.
Proof. intros [[[a b] c] d] [[[e g] h] i] [[[j k] l] n]. reflexivity. Qed.

(** * Single values *)

Local Notation rg uh ul nh nl := (mkR (mkV (val uh) (val nh)) (mkV (val ul) (val nl))).
Local Notation pm a b c d := (pair_mul emin prec (val a) (val b) (val c) (val d)).
Local Notation pO := (pred radix2 (FLT_exp emin prec) Om).

Lemma fneg_finite : forall a : float, finite (fneg a) -> finite a.
Proof. intros a F. unfold finite, IeeeOperations.neg in *. rewrite is_finite_Bopp in F. exact F. Qed.

Lemma fneg_finite' : forall a : float, finite a -> finite (fneg a).
Proof. intros a F. unfold finite, IeeeOperations.neg in *. rewrite is_finite_Bopp. exact F. Qed.

Lemma fneg_val : forall a : float, val (fneg a) = - val a.
Proof. intros a. unfold val, IeeeOperations.neg. apply B2R_Bopp. Qed.

Lemma lane_fst : forall ph pl qh ql : float, fst (lane ph pl qh ql) = mul_ru ph qh.
Proof. reflexivity. Qed.

Lemma notbig_lane :
  forall ph pl qh ql : float, notbig (fst (lane ph pl qh ql)) = true -> finite ph /\ finite qh.
Proof.
intros ph pl qh ql K. rewrite lane_fst in K.
destruct (notbig_mul prec emax nan_mult nan_abs ph qh K) as [A [B _]]. split; assumption.
Qed.

(* What the sign test says of a finite head, in the real model's terms: true on a head < 0,
   false on a head > 0, either on a zero. *)
Lemma le0_spec_ieee : forall h : float, finite h -> le0_spec (le0 h) (val h).
Proof.
intros h F. unfold le0_spec.
destruct h as [s|s|s pl Hpl|s m e He]; try discriminate F.
- unfold val. cbn [B2R]. split; intros _; lra.
- assert (Nn : ~ nan (B754_finite prec emax s m e He)) by (unfold nan; cbn; discriminate).
  assert (Nz : ~ zero (B754_finite prec emax s m e He)) by (intros [s' K]; discriminate K).
  rewrite (le0_ok_ _ Nn Nz), (upward_xval_finite prec emax _ F). cbn [xlt].
  destruct (Rlt_bool_spec (val (B754_finite prec emax s m e He)) 0) as [K|K];
    split; intros E; try discriminate E; lra.
Qed.

(* A bound whose head tests <= 0 is an upper pair: +infinity tests > 0. *)
Lemma le0_true_upper : forall h l : float, upward_bound_2 h l -> le0 h = true -> upper_pair h l.
Proof.
intros h l [P|[E _]] T; [exact P|]. subst h.
assert (Nn : ~ nan (infinity prec emax false)) by (unfold nan; cbn; discriminate).
assert (Nz : ~ zero (infinity prec emax false)) by (intros [s' K]; discriminate K).
rewrite (le0_ok_ _ Nn Nz) in T. cbn in T. discriminate T.
Qed.

Lemma nonempty_of_finite :
  forall uh ul nh nl : float, upward_2 uh ul nh nl -> finite uh \/ finite nh ->
  upward_nonempty_2 uh ul nh nl.
Proof.
intros uh ul nh nl [E|N] F; [exfalso|exact N].
destruct E as [Nu [Nn _]].
destruct F as [F|F].
- exact (IeeeUpward2Facts.upward2_nan_not_finite prec emax uh Nu F).
- exact (IeeeUpward2Facts.upward2_nan_not_finite prec emax nh Nn F).
Qed.

(* A state whose bounds are upper pairs is nonempty: its lower bound is at most its upper one. *)
Lemma pairs_nonempty :
  forall uh ul nh nl : float, upward_2 uh ul nh nl -> upper_pair uh ul -> upper_pair nh nl ->
  upward_nonempty_2 uh ul nh nl /\ - (val nh + val nl) <= val uh + val ul.
Proof.
intros uh ul nh nl C Pu Pn.
assert (N := nonempty_of_finite uh ul nh nl C (or_introl (proj1 Pu))).
split; [exact N|]. destruct N as [_ [_ [K _]]].
rewrite (upper_pair_xval_2 prec emax _ _ Pu), (upper_pair_xval_2 prec emax _ _ Pn) in K.
cbn [xopp] in K. apply upward2_xle_fin in K. exact K.
Qed.

Lemma pred_omega_facts :
  (7 <= prec)%Z -> generic_format radix2 (FLT_exp emin prec) pO /\ 8 <= pO /\ pO < Om.
Proof.
intros H7.
assert (FO := upward2_format_omega prec emax).
assert (O0 := upward2_omega_pos prec emax).
assert (Og := omega_ge prec emax H7). assert (B8 := emax_ge_256 prec emax H7).
assert (He := emin_nonpos prec emax H7).
assert (F8 : generic_format radix2 (FLT_exp emin prec) 8).
{ change 8 with (bpow radix2 3). apply generic_format_bpow. unfold FLT_exp.
  generalize prec_gt_0_. unfold Prec_gt_0. lia. }
assert (L8 : 8 < Om) by lra.
split; [apply generic_format_pred; auto with typeclass_instances|split].
- apply pred_ge_gt; auto with typeclass_instances.
- apply pred_lt_id. intros K. lra.
Qed.

(** * One lane, two lanes *)

(* The head of a lane of either kind whose leading product passes the test is at most
   pred(Omega). *)
Lemma lane_upper_pred :
  (7 <= prec)%Z -> forall A B C D : float,
  lane_kind emin prec (val A) (val B) (val C) (val D) -> notbig (fst (lane A B C D)) = true ->
  fst (snd (pm A B C D)) <= pO.
Proof.
intros H7 A B C D K N.
destruct (pred_omega_facts H7) as [PF [P8 _]].
rewrite lane_fst in N.
destruct (notbig_mul prec emax nan_mult nan_abs A C N) as [_ [_ [_ L]]].
apply (lane_head emin prec H7 (emin_nonpos prec emax H7) _ _ _ _ _ K PF P8).
assert (FR := ru_format emin prec (val A * val C)).
assert (FO := upward2_format_omega prec emax).
destruct (Rabs_def2 _ _ L) as [L1 _].
apply pred_ge_gt; auto with typeclass_instances.
Qed.

(* A lane of either kind whose leading product passes the test and whose real head is at least
   -pred(Omega) computes the real model's pair_mul, and its head is below Omega in magnitude. *)
Lemma one_lane :
  (7 <= prec)%Z -> forall A B C D : float,
  finite A -> finite B -> finite C -> finite D ->
  lane_kind emin prec (val A) (val B) (val C) (val D) -> notbig (fst (lane A B C D)) = true ->
  - pO <= fst (snd (pm A B C D)) ->
  xv (fst (snd (lane A B C D))) = XFin (fst (snd (pm A B C D))) /\
  xv (snd (snd (lane A B C D))) = XFin (snd (snd (pm A B C D))) /\
  Rabs (fst (snd (pm A B C D))) < Om.
Proof.
intros H7 A B C D FA FB FC FD K N G.
destruct (pred_omega_facts H7) as [_ [_ PL]].
assert (U := lane_upper_pred H7 A B C D K N).
destruct (lane_kind_up_or_neg emin prec _ _ _ _ K) as [UP UQ].
assert (Rg : - Om <= fst (snd (pm A B C D)) <= Om) by lra.
destruct (mul_lane_real prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs H7
            A B C D FA FB FC FD UP UQ N Rg) as [_ [V W]].
split; [exact V|split; [exact W|]]. apply Rabs_def1; lra.
Qed.

(* Two lanes of a result that contains a product of members (its lower bound is at most its
   upper one): each head is at least minus the other, so both are in [-pred(Omega),
   pred(Omega)]. *)
Lemma two_lanes :
  (7 <= prec)%Z -> forall A B C D E F G H : float,
  finite A -> finite B -> finite C -> finite D -> finite E -> finite F -> finite G -> finite H ->
  lane_kind emin prec (val A) (val B) (val C) (val D) ->
  lane_kind emin prec (val E) (val F) (val G) (val H) ->
  notbig (fst (lane A B C D)) = true -> notbig (fst (lane E F G H)) = true ->
  - (fst (snd (pm E F G H)) + snd (snd (pm E F G H)))
    <= fst (snd (pm A B C D)) + snd (snd (pm A B C D)) ->
  xv (fst (snd (lane A B C D))) = XFin (fst (snd (pm A B C D))) /\
  xv (snd (snd (lane A B C D))) = XFin (snd (snd (pm A B C D))) /\
  xv (fst (snd (lane E F G H))) = XFin (fst (snd (pm E F G H))) /\
  xv (snd (snd (lane E F G H))) = XFin (snd (snd (pm E F G H))) /\
  Rabs (fst (snd (pm A B C D))) < Om /\ Rabs (fst (snd (pm E F G H))) < Om.
Proof.
intros H7 A B C D E F G H FA FB FC FD FE FF FG FH K0 K1 N0 N1 Cp.
assert (U0 := lane_upper_pred H7 A B C D K0 N0).
assert (U1 := lane_upper_pred H7 E F G H K1 N1).
assert (L0 : snd (snd (pm A B C D)) <= 0)
  by exact (upper_normalized_l_nonpos emin prec _ _
              (pair_mul_normalized emin prec (val A) (val B) (val C) (val D))).
assert (L1 : snd (snd (pm E F G H)) <= 0)
  by exact (upper_normalized_l_nonpos emin prec _ _
              (pair_mul_normalized emin prec (val E) (val F) (val G) (val H))).
destruct (one_lane H7 A B C D FA FB FC FD K0 N0 ltac:(lra)) as [V0 [W0 A0]].
destruct (one_lane H7 E F G H FE FF FG FH K1 N1 ltac:(lra)) as [V1 [W1 A1]].
exact (conj V0 (conj W0 (conj V1 (conj W1 (conj A0 A1))))).
Qed.

(** * The selected row *)

(* Each lane of the row is of one of the two kinds; read in the real model, the selects are the
   row of the table mul_table_by for the same tests. *)
Ltac kind_tac :=
  unfold lane_kind;
  first
  [ left; split; [assumption|split; [assumption|split; lra]]
  | right; split; [assumption|split; [rewrite !Ropp_involutive; assumption|split; lra]] ].

Lemma sel_facts :
  forall (bx ax dy cy : bool) (xuh xul xnh xnl yuh yul ynh ynl : float),
  m2_zz bx ax dy cy = false ->
  upper_pair xuh xul -> upper_pair xnh xnl -> upper_pair yuh yul -> upper_pair ynh ynl ->
  - (val xnh + val xnl) <= val xuh + val xul -> - (val ynh + val ynl) <= val yuh + val yul ->
  le0_spec bx (val xuh) -> le0_spec ax (val xnh) -> le0_spec dy (val yuh) ->
  le0_spec cy (val ynh) ->
  let '(A, B, C, D) := sel_u bx ax dy cy xuh xul xnh xnl yuh yul ynh ynl in
  let '(E, F, G, H) := sel_n bx ax dy cy xuh xul xnh xnl yuh yul ynh ynl in
  (finite A /\ finite B /\ finite C /\ finite D /\
   finite E /\ finite F /\ finite G /\ finite H) /\
  lane_kind emin prec (val A) (val B) (val C) (val D) /\
  lane_kind emin prec (val E) (val F) (val G) (val H) /\
  mul_table_by emin prec bx ax dy cy (rg xuh xul xnh xnl) (rg yuh yul ynh ynl) =
  mkR (mkV (fst (snd (pm A B C D))) (fst (snd (pm E F G H))))
      (mkV (snd (snd (pm A B C D))) (snd (snd (pm E F G H)))).
Proof.
intros bx ax dy cy xuh xul xnh xnl yuh yul ynh ynl Z Pxu Pxn Pyu Pyn Ex Ey Sx Sa Sd Sc.
assert (Nxu := upper_pair_normalized prec emax _ _ Pxu).
assert (Nxn := upper_pair_normalized prec emax _ _ Pxn).
assert (Nyu := upper_pair_normalized prec emax _ _ Pyu).
assert (Nyn := upper_pair_normalized prec emax _ _ Pyn).
destruct (upper_pair_sign prec emax _ _ Pxu) as [[Xu _] _].
destruct (upper_pair_sign prec emax _ _ Pxn) as [[Xn _] _].
destruct (upper_pair_sign prec emax _ _ Pyu) as [[Yu _] _].
destruct (upper_pair_sign prec emax _ _ Pyn) as [[Yn _] _].
assert (Lxu := upper_pair_l_nonpos prec emax _ _ Pxu).
assert (Lxn := upper_pair_l_nonpos prec emax _ _ Pxn).
assert (Lyu := upper_pair_l_nonpos prec emax _ _ Pyu).
assert (Lyn := upper_pair_l_nonpos prec emax _ _ Pyn).
(* a bound <= 0 makes the other >= 0, since the lower bound is at most the upper one *)
assert (Cx1 : val xuh <= 0 -> 0 <= val xnh) by (intros K; apply Xu in K; lra).
assert (Cx2 : val xnh <= 0 -> 0 <= val xuh) by (intros K; apply Xn in K; lra).
assert (Cy1 : val yuh <= 0 -> 0 <= val ynh) by (intros K; apply Yu in K; lra).
assert (Cy2 : val ynh <= 0 -> 0 <= val yuh) by (intros K; apply Yn in K; lra).
clear Xu Xn Yu Yn.
assert (Fxu := proj1 Pxu). assert (Fxul := proj1 (proj2 Pxu)).
assert (Fxn := proj1 Pxn). assert (Fxnl := proj1 (proj2 Pxn)).
assert (Fyu := proj1 Pyu). assert (Fyul := proj1 (proj2 Pyu)).
assert (Fyn := proj1 Pyn). assert (Fynl := proj1 (proj2 Pyn)).
destruct Sx as [Sx1 Sx0]. destruct Sa as [Sa1 Sa0].
destruct Sd as [Sd1 Sd0]. destruct Sc as [Sc1 Sc0].
destruct bx, ax, dy, cy; try discriminate Z;
  cbn [sel_u sel_n negb andb orb];
  repeat match goal with
         | K : true = true -> _ |- _ => specialize (K eq_refl)
         | K : false = false -> _ |- _ => specialize (K eq_refl)
         | K : true = false -> _ |- _ => clear K
         | K : false = true -> _ |- _ => clear K
         end;
  repeat match goal with
         | K : val ?a <= 0 -> 0 <= val ?b, L : val ?a <= 0 |- _ => specialize (K L)
         end;
  rewrite ?fneg_val;
  (split; [repeat split; first [assumption|apply fneg_finite'; assumption]|]);
  (split; [kind_tac|split; [kind_tac|reflexivity]]).
Qed.

(* On ok, every head is finite: a used one by the test of its leading product, an unused one by
   its sign test, which the row makes true. *)
Lemma ok_heads :
  forall xuh xul xnh xnl yuh yul ynh ynl : float,
  upward_2 xuh xul xnh xnl -> upward_2 yuh yul ynh ynl ->
  m2_ok xuh xul xnh xnl yuh yul ynh ynl = true ->
  upper_pair xuh xul /\ upper_pair xnh xnl /\ upper_pair yuh yul /\ upper_pair ynh ynl.
Proof.
intros xuh xul xnh xnl yuh yul ynh ynl CX CY OK.
assert (NX := nonempty_of_finite _ _ _ _ CX).
assert (NY := nonempty_of_finite _ _ _ _ CY).
assert (U : forall h l : float, upward_bound_2 h l -> finite h \/ le0 h = true -> upper_pair h l).
{ intros h l B [F|T]; [exact (upward2_bound_finite prec emax h l B F)|exact (le0_true_upper h l B T)]. }
unfold m2_ok in OK.
destruct (le0 xuh) eqn:Bx; destruct (le0 xnh) eqn:Ax; destruct (le0 yuh) eqn:Dy;
  destruct (le0 ynh) eqn:Cy;
  cbn [m2_zz sel_u sel_n lane4 negb andb orb] in OK; try discriminate OK;
  apply negb_true_iff, orb_false_iff in OK; destruct OK as [O1 O2];
  apply negb_false_iff in O1; apply negb_false_iff in O2;
  apply notbig_lane in O1; apply notbig_lane in O2;
  destruct O1 as [F1 F2]; destruct O2 as [F3 F4];
  repeat match goal with H : finite (fneg _) |- _ => apply fneg_finite in H end;
  destruct (NX ltac:(auto)) as [Bxu [Bxn _]]; destruct (NY ltac:(auto)) as [Byu [Byn _]];
  (split; [apply U; auto|split; [apply U; auto|split; apply U; auto]]).
Qed.

(* On ok, the result is the real model's row for the tests, computed exactly. *)
Lemma ok_lanes :
  (7 <= prec)%Z ->
  forall xuh xul xnh xnl yuh yul ynh ynl : float,
  upper_pair xuh xul -> upper_pair xnh xnl -> upper_pair yuh yul -> upper_pair ynh ynl ->
  - (val xnh + val xnl) <= val xuh + val xul -> - (val ynh + val ynl) <= val yuh + val yul ->
  m2_ok xuh xul xnh xnl yuh yul ynh ynl = true ->
  let Rz := mul_table_by emin prec (le0 xuh) (le0 xnh) (le0 yuh) (le0 ynh)
              (rg xuh xul xnh xnl) (rg yuh yul ynh ynl) in
  let '(zuh, zul, znh, znl) := m2_f xuh xul xnh xnl yuh yul ynh ynl in
  xv zuh = XFin (lane0 (hreg Rz)) /\ xv zul = XFin (lane0 (lreg Rz)) /\
  xv znh = XFin (lane1 (hreg Rz)) /\ xv znl = XFin (lane1 (lreg Rz)) /\
  Rabs (lane0 (hreg Rz)) < Om /\ Rabs (lane1 (hreg Rz)) < Om.
Proof.
intros H7 xuh xul xnh xnl yuh yul ynh ynl Pxu Pxn Pyu Pyn Ex Ey OK.
assert (CXr : canonical emin prec (rg xuh xul xnh xnl))
  by (split; apply (upper_pair_normalized prec emax); assumption).
assert (CYr : canonical emin prec (rg yuh yul ynh ynl))
  by (split; apply (upper_pair_normalized prec emax); assumption).
assert (Sx := le0_spec_ieee xuh (proj1 Pxu)). assert (Sa := le0_spec_ieee xnh (proj1 Pxn)).
assert (Sd := le0_spec_ieee yuh (proj1 Pyu)). assert (Sc := le0_spec_ieee ynh (proj1 Pyn)).
destruct (mul_table_by_correct emin prec _ _ _ _ _ _ CXr CYr Sx Sa Sd Sc) as [_ MR].
(* the result contains a product of members *)
assert (Cp : - nlo (mul_table_by emin prec (le0 xuh) (le0 xnh) (le0 yuh) (le0 ynh)
                      (rg xuh xul xnh xnl) (rg yuh yul ynh ynl))
             <= hi (mul_table_by emin prec (le0 xuh) (le0 xnh) (le0 yuh) (le0 ynh)
                      (rg xuh xul xnh xnl) (rg yuh yul ynh ynl))).
{ assert (Mx : mem (rg xuh xul xnh xnl) (val xuh + val xul))
    by (unfold mem, hi, nlo; cbn [lane0 lane1 hreg lreg]; lra).
  assert (My : mem (rg yuh yul ynh ynl) (val yuh + val yul))
    by (unfold mem, hi, nlo; cbn [lane0 lane1 hreg lreg]; lra).
  destruct (MR _ _ Mx My) as [K1 K2]. lra. }
unfold m2_ok in OK. cbv zeta in OK.
apply andb_true_iff in OK. destruct OK as [Z OK]. apply negb_true_iff in Z.
unfold m2_f. cbv beta iota zeta.
pose proof (sel_facts _ _ _ _ _ _ _ _ _ _ _ _ Z Pxu Pxn Pyu Pyn Ex Ey Sx Sa Sd Sc) as SF.
revert OK SF.
destruct (sel_u (le0 xuh) (le0 xnh) (le0 yuh) (le0 ynh) xuh xul xnh xnl yuh yul ynh ynl)
  as [[[A B] C] D].
destruct (sel_n (le0 xuh) (le0 xnh) (le0 yuh) (le0 ynh) xuh xul xnh xnl yuh yul ynh ynl)
  as [[[E F] G] H].
cbn [lane4]. cbv beta iota. intros OK SF.
apply negb_true_iff, orb_false_iff in OK. destruct OK as [N0 N1].
apply negb_false_iff in N0. apply negb_false_iff in N1.
destruct SF as [[FA [FB [FC [FD [FE [FF [FG FH]]]]]]] [K0 [K1 ER]]].
rewrite ER in Cp |- *. unfold hi, nlo in Cp. cbn [lane0 lane1 hreg lreg] in Cp |- *.
exact (two_lanes H7 A B C D E F G H FA FB FC FD FE FF FG FH K0 K1 N0 N1 Cp).
Qed.

(** * The candidates where both operands contain 0 in their interior *)

Lemma okz_lanes :
  (7 <= prec)%Z ->
  forall xuh xul xnh xnl yuh yul ynh ynl : float,
  upward_2 xuh xul xnh xnl -> upward_2 yuh yul ynh ynl ->
  m2_okz xuh xul xnh xnl yuh yul ynh ynl = true ->
  le0 xuh = false /\ le0 xnh = false /\ le0 yuh = false /\ le0 ynh = false /\
  upper_pair xuh xul /\ upper_pair xnh xnl /\ upper_pair yuh yul /\ upper_pair ynh ynl /\
  let Rz := mul_zero_zero emin prec (rg xuh xul xnh xnl) (rg yuh yul ynh ynl) in
  let '(zuh, zul, znh, znl) := m2_m xuh xul xnh xnl yuh yul ynh ynl in
  xv zuh = XFin (lane0 (hreg Rz)) /\ xv zul = XFin (lane0 (lreg Rz)) /\
  xv znh = XFin (lane1 (hreg Rz)) /\ xv znl = XFin (lane1 (lreg Rz)) /\
  Rabs (lane0 (hreg Rz)) < Om /\ Rabs (lane1 (hreg Rz)) < Om.
Proof.
intros H7 xuh xul xnh xnl yuh yul ynh ynl CX CY OKZ.
unfold m2_okz in OKZ. cbv zeta in OKZ.
apply andb_true_iff in OKZ. destruct OKZ as [Z OKZ].
unfold m2_zz in Z.
destruct (le0 xuh) eqn:Bx; destruct (le0 xnh) eqn:Ax; destruct (le0 yuh) eqn:Dy;
  destruct (le0 ynh) eqn:Cy; try discriminate Z. clear Z.
apply negb_true_iff, orb_false_iff in OKZ. destruct OKZ as [O1 O2].
apply orb_false_iff in O1. apply orb_false_iff in O2.
destruct O1 as [N1 N2]. destruct O2 as [N3 N4].
apply negb_false_iff in N1. apply negb_false_iff in N2.
apply negb_false_iff in N3. apply negb_false_iff in N4.
destruct (notbig_lane _ _ _ _ N1) as [Fxn Fyn].
destruct (notbig_lane _ _ _ _ N3) as [Fxu Fyu].
destruct (nonempty_of_finite _ _ _ _ CX (or_introl Fxu)) as [Bxu [Bxn _]].
destruct (nonempty_of_finite _ _ _ _ CY (or_introl Fyu)) as [Byu [Byn _]].
assert (Pxu := upward2_bound_finite prec emax _ _ Bxu Fxu).
assert (Pxn := upward2_bound_finite prec emax _ _ Bxn Fxn).
assert (Pyu := upward2_bound_finite prec emax _ _ Byu Fyu).
assert (Pyn := upward2_bound_finite prec emax _ _ Byn Fyn).
do 4 (split; [reflexivity|]).
do 4 (split; [assumption|]).
(* the tests are false: the heads are >= 0 *)
assert (Sxu : 0 <= val xuh)
  by (generalize (le0_spec_ieee xuh Fxu); rewrite Bx; intros [_ K]; exact (K eq_refl)).
assert (Sxn : 0 <= val xnh)
  by (generalize (le0_spec_ieee xnh Fxn); rewrite Ax; intros [_ K]; exact (K eq_refl)).
assert (Syu : 0 <= val yuh)
  by (generalize (le0_spec_ieee yuh Fyu); rewrite Dy; intros [_ K]; exact (K eq_refl)).
assert (Syn : 0 <= val ynh)
  by (generalize (le0_spec_ieee ynh Fyn); rewrite Cy; intros [_ K]; exact (K eq_refl)).
(* each candidate: two upper pairs with heads >= 0 *)
assert (Kk : forall a b c d : float, upper_pair a b -> upper_pair c d -> 0 <= val a -> 0 <= val c ->
          notbig (fst (lane a b c d)) = true ->
          (finite (fst (snd (lane a b c d))) /\ finite (snd (snd (lane a b c d))) /\
           val (fst (snd (lane a b c d))) = fst (snd (pm a b c d)) /\
           val (snd (snd (lane a b c d))) = snd (snd (pm a b c d))) /\
          0 <= fst (snd (pm a b c d)) /\ fst (snd (pm a b c d)) <= pO /\
          (fst (snd (pm a b c d)) = 0 -> snd (snd (pm a b c d)) = 0)).
{ intros a b c d Pa Pc Sa Sc N.
  assert (Na := upper_pair_normalized prec emax _ _ Pa).
  assert (Nc := upper_pair_normalized prec emax _ _ Pc).
  assert (K : lane_kind emin prec (val a) (val b) (val c) (val d))
    by (left; split; [exact Na|split; [exact Nc|split; assumption]]).
  assert (P0 := lane_plus_nonneg emin prec _ _ _ _ Na Nc Sa Sc).
  assert (U := lane_upper_pred H7 a b c d K N).
  destruct (pred_omega_facts H7) as [_ [P8 _]].
  destruct (one_lane H7 a b c d (proj1 Pa) (proj1 (proj2 Pa)) (proj1 Pc) (proj1 (proj2 Pc)) K N
              ltac:(lra)) as [V [W _]].
  destruct (upward_xval_real prec emax _ _ V) as [F1 V1].
  destruct (upward_xval_real prec emax _ _ W) as [F2 V2].
  split; [split; [exact F1|split; [exact F2|split; assumption]]|split; [exact P0|split; [exact U|]]].
  destruct (upper_normalized_sign emin prec _ _
              (pair_mul_normalized emin prec (val a) (val b) (val c) (val d))) as [_ [_ Zr]].
  exact Zr. }
destruct (Kk _ _ _ _ Pxn Pyn Sxn Syn N1) as [[Fk1 [Fk2 [Vk1 Vk2]]] [Gk0 [Gk1 Zk]]].
destruct (Kk _ _ _ _ Pxn Pyu Sxn Syu N2) as [[Fl1 [Fl2 [Vl1 Vl2]]] [Gl0 [Gl1 Zl]]].
destruct (Kk _ _ _ _ Pxu Pyu Sxu Syu N3) as [[Fh1 [Fh2 [Vh1 Vh2]]] [Gh0 [Gh1 Zh]]].
destruct (Kk _ _ _ _ Pxu Pyn Sxu Syn N4) as [[Fg1 [Fg2 [Vg1 Vg2]]] [Gg0 [Gg1 Zg]]].
(* the listing's lexmax of the candidates *)
destruct (lexmax_real prec emax max_nl same max_nl_ok_ same_ok_
            _ _ _ _ Fk1 Fk2 Fh1 Fh2 ltac:(rewrite Vk1; exact Gk0) ltac:(rewrite Vh1; exact Gh0)
            ltac:(rewrite Vk1, Vk2; exact Zk) ltac:(rewrite Vh1, Vh2; exact Zh))
  as [Fu1 [Fu2 [Vu1 Vu2]]].
destruct (lexmax_real prec emax max_nl same max_nl_ok_ same_ok_
            _ _ _ _ Fl1 Fl2 Fg1 Fg2 ltac:(rewrite Vl1; exact Gl0) ltac:(rewrite Vg1; exact Gg0)
            ltac:(rewrite Vl1, Vl2; exact Zl) ltac:(rewrite Vg1, Vg2; exact Zg))
  as [Fn1 [Fn2 [Vn1 Vn2]]].
rewrite Vk1, Vk2, Vh1, Vh2 in Vu1, Vu2. rewrite Vl1, Vl2, Vg1, Vg2 in Vn1, Vn2.
(* the head of a lexmax of two heads in [0, pred(Omega)] *)
assert (LM : forall a b c d : R, 0 <= a <= pO -> 0 <= c <= pO -> Rabs (fst (lexmax a b c d)) < Om).
{ intros a b c d Ha Hc. destruct (pred_omega_facts H7) as [_ [_ PL]].
  change (fst (lexmax a b c d)) with (vmax a c). unfold vmax.
  destruct (Rlt_bool c a); rewrite Rabs_pos_eq by lra; lra. }
unfold m2_m. cbv beta iota zeta.
change (lane0 (hreg (mul_zero_zero emin prec (rg xuh xul xnh xnl) (rg yuh yul ynh ynl))))
  with (fst (lexmax (fst (snd (pm xnh xnl ynh ynl))) (snd (snd (pm xnh xnl ynh ynl)))
                    (fst (snd (pm xuh xul yuh yul))) (snd (snd (pm xuh xul yuh yul))))).
change (lane0 (lreg (mul_zero_zero emin prec (rg xuh xul xnh xnl) (rg yuh yul ynh ynl))))
  with (snd (lexmax (fst (snd (pm xnh xnl ynh ynl))) (snd (snd (pm xnh xnl ynh ynl)))
                    (fst (snd (pm xuh xul yuh yul))) (snd (snd (pm xuh xul yuh yul))))).
change (lane1 (hreg (mul_zero_zero emin prec (rg xuh xul xnh xnl) (rg yuh yul ynh ynl))))
  with (fst (lexmax (fst (snd (pm xnh xnl yuh yul))) (snd (snd (pm xnh xnl yuh yul)))
                    (fst (snd (pm xuh xul ynh ynl))) (snd (snd (pm xuh xul ynh ynl))))).
change (lane1 (lreg (mul_zero_zero emin prec (rg xuh xul xnh xnl) (rg yuh yul ynh ynl))))
  with (snd (lexmax (fst (snd (pm xnh xnl yuh yul))) (snd (snd (pm xnh xnl yuh yul)))
                    (fst (snd (pm xuh xul ynh ynl))) (snd (snd (pm xuh xul ynh ynl))))).
rewrite (upward_xval_finite prec emax _ Fu1), (upward_xval_finite prec emax _ Fu2),
  (upward_xval_finite prec emax _ Fn1), (upward_xval_finite prec emax _ Fn2), Vu1, Vu2, Vn1, Vn2.
split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split]]]].
- apply LM; lra.
- apply LM; lra.
Qed.

(** * The five conclusions from the real model's *)

Lemma mul2_finish :
  (7 <= prec)%Z ->
  forall (xuh xul xnh xnl yuh yul ynh ynl zuh zul znh znl : float) (Rz : Rg),
  upward_2 xuh xul xnh xnl -> upward_2 yuh yul ynh ynl ->
  upper_pair xuh xul -> upper_pair xnh xnl -> upper_pair yuh yul -> upper_pair ynh ynl ->
  xv zuh = XFin (lane0 (hreg Rz)) -> xv zul = XFin (lane0 (lreg Rz)) ->
  xv znh = XFin (lane1 (hreg Rz)) -> xv znl = XFin (lane1 (lreg Rz)) ->
  Rabs (lane0 (hreg Rz)) < Om -> Rabs (lane1 (hreg Rz)) < Om ->
  canonical emin prec Rz ->
  (forall t s, mem (rg xuh xul xnh xnl) t -> mem (rg yuh yul ynh ynl) s -> mem Rz (t * s)) ->
  (forall v, (forall t s, mem (rg xuh xul xnh xnl) t -> mem (rg yuh yul ynh ynl) s -> t * s <= v) ->
   hi Rz - v <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin) ->
  (forall v, (forall t s, mem (rg xuh xul xnh xnl) t -> mem (rg yuh yul ynh ynl) s -> v <= t * s) ->
   v - (- nlo Rz) <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin) ->
  upward_2 zuh zul znh znl /\
  (upward_empty_2 zuh zul znh znl <->
   upward_empty_2 xuh xul xnh xnl \/ upward_empty_2 yuh yul ynh ynl) /\
  (forall x y : R, in_upward_2 xuh xul xnh xnl x -> in_upward_2 yuh yul ynh ynl y ->
   in_upward_2 zuh zul znh znl (x * y)) /\
  (upward_bounded_2 xuh xul xnh xnl -> upward_bounded_2 yuh yul ynh ynl ->
   forall lo hi : R,
   range_lower (range_2 Rmult (in_upward_2 xuh xul xnh xnl) (in_upward_2 yuh yul ynh ynl)) (XFin lo) ->
   range_upper (range_2 Rmult (in_upward_2 xuh xul xnh xnl) (in_upward_2 yuh yul ynh ynl)) (XFin hi) ->
   Rabs lo <= bpow radix2 (emax - 1) -> Rabs hi <= bpow radix2 (emax - 1) ->
   upward_bounded_2 zuh zul znh znl /\
   lo - (- (val znh + val znl))
     <= 40 * (bpow radix2 (- prec)) ^ 2 * Rabs lo + 8 * bpow radix2 (ieee_emin prec emax) /\
   (val zuh + val zul) - hi
     <= 40 * (bpow radix2 (- prec)) ^ 2 * Rabs hi + 8 * bpow radix2 (ieee_emin prec emax)) /\
  (upward_bounded_2 zuh zul znh znl ->
   forall z : R, range_2 Rmult (in_upward_2 xuh xul xnh xnl) (in_upward_2 yuh yul ynh ynl) z ->
   Rabs z <= omega prec emax).
Proof.
intros H7 xuh xul xnh xnl yuh yul ynh ynl zuh zul znh znl Rz CX CY Pxu Pxn Pyu Pyn
  Zuh Zul Znh Znl Au An CR MR WU WL.
destruct (pairs_nonempty _ _ _ _ CX Pxu Pxn) as [NX Ex].
destruct (pairs_nonempty _ _ _ _ CY Pyu Pyn) as [NY Ey].
(* the members of the operands *)
assert (MX : forall t, in_upward_2 xuh xul xnh xnl t <-> mem (rg xuh xul xnh xnl) t).
{ intros t. unfold in_upward_2, xmember, mem, hi, nlo. cbn [lane0 lane1 hreg lreg].
  rewrite (upper_pair_xval_2 prec emax _ _ Pxu), (upper_pair_xval_2 prec emax _ _ Pxn).
  cbn [xopp].
  split; intros [K1 K2]; split.
  - apply upward2_xle_fin in K1. lra.
  - apply upward2_xle_fin in K2. lra.
  - apply upward2_xle_fin. lra.
  - apply upward2_xle_fin. lra. }
assert (MY : forall t, in_upward_2 yuh yul ynh ynl t <-> mem (rg yuh yul ynh ynl) t).
{ intros t. unfold in_upward_2, xmember, mem, hi, nlo. cbn [lane0 lane1 hreg lreg].
  rewrite (upper_pair_xval_2 prec emax _ _ Pyu), (upper_pair_xval_2 prec emax _ _ Pyn).
  cbn [xopp].
  split; intros [K1 K2]; split.
  - apply upward2_xle_fin in K1. lra.
  - apply upward2_xle_fin in K2. lra.
  - apply upward2_xle_fin. lra.
  - apply upward2_xle_fin. lra. }
assert (Mx0 : mem (rg xuh xul xnh xnl) (val xuh + val xul))
  by (unfold mem, hi, nlo; cbn [lane0 lane1 hreg lreg]; lra).
assert (My0 : mem (rg yuh yul ynh ynl) (val yuh + val yul))
  by (unfold mem, hi, nlo; cbn [lane0 lane1 hreg lreg]; lra).
destruct (MR _ _ Mx0 My0) as [M1 M2]. unfold hi, nlo in M1, M2.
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
assert (I3 : forall x y : R, in_upward_2 xuh xul xnh xnl x -> in_upward_2 yuh yul ynh ynl y ->
             in_upward_2 zuh zul znh znl (x * y)).
{ intros x y Hx Hy. apply MX in Hx. apply MY in Hy. destruct (MR _ _ Hx Hy) as [K1 K2].
  unfold hi, nlo in K1, K2.
  unfold in_upward_2, xmember.
  rewrite (upper_pair_xval_2 prec emax _ _ Pzu), (upper_pair_xval_2 prec emax _ _ Pzn).
  cbn [xopp]. rewrite Vzuh, Vzul, Vznh, Vznl.
  split; apply upward2_xle_fin; lra. }
split; [right; exact Nz|].
split.
{ split.
  - intros E. elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ E Nz).
  - intros [E|E].
    + elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ E NX).
    + elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ E NY). }
split; [exact I3|].
split.
{ intros _ _ lo0 hi0 [L _] [U _] _ _.
  assert (Lo : forall t s, mem (rg xuh xul xnh xnl) t -> mem (rg yuh yul ynh ynl) s -> lo0 <= t * s).
  { intros t s Ht Hs. apply MX in Ht. apply MY in Hs.
    apply upward2_xle_fin. apply L. exists t, s. split; [exact Ht|split; [exact Hs|reflexivity]]. }
  assert (Hi : forall t s, mem (rg xuh xul xnh xnl) t -> mem (rg yuh yul ynh ynl) s -> t * s <= hi0).
  { intros t s Ht Hs. apply MX in Ht. apply MY in Hs.
    apply upward2_xle_fin. apply U. exists t, s. split; [exact Ht|split; [exact Hs|reflexivity]]. }
  assert (E1 : 40 * (bpow radix2 (- prec)) ^ 2 = 40 * (u prec * u prec)) by (unfold u; ring).
  assert (E2 : bpow radix2 (ieee_emin prec emax) = eta emin) by reflexivity.
  rewrite E1, E2.
  split; [split; assumption|split].
  - rewrite Vznh, Vznl. exact (WL lo0 Lo).
  - rewrite Vzuh, Vzul. exact (WU hi0 Hi). }
intros Bz z [x [y [Hx [Hy E]]]]. subst z.
exact (upward_2_bounded_range prec emax _ _ _ _ Nz (proj1 Bz) (proj2 Bz) _ (I3 x y Hx Hy)).
Qed.

(** * The fast-path lemma *)

(* Bounded operands whose exact range has bounds within 2^(emax-1): the four products of bounds
   are members of the range, so within 2^(emax-1), and every leading product of heads that the
   listing may form passes the test: ok or okz holds. *)
Lemma fast_path :
  (7 <= prec)%Z ->
  forall xuh xul xnh xnl yuh yul ynh ynl : float,
  upward_2 xuh xul xnh xnl -> upward_2 yuh yul ynh ynl ->
  upward_bounded_2 xuh xul xnh xnl -> upward_bounded_2 yuh yul ynh ynl ->
  forall lo hi : R,
  range_lower (range_2 Rmult (in_upward_2 xuh xul xnh xnl) (in_upward_2 yuh yul ynh ynl)) (XFin lo) ->
  range_upper (range_2 Rmult (in_upward_2 xuh xul xnh xnl) (in_upward_2 yuh yul ynh ynl)) (XFin hi) ->
  Rabs lo <= bpow radix2 (emax - 1) -> Rabs hi <= bpow radix2 (emax - 1) ->
  m2_ok xuh xul xnh xnl yuh yul ynh ynl = true \/ m2_okz xuh xul xnh xnl yuh yul ynh ynl = true.
Proof.
intros H7 xuh xul xnh xnl yuh yul ynh ynl CX CY BX BY lo0 hi0 [L _] [U _] Blo Bhi.
destruct (upward2_bounded_pairs prec emax _ _ _ _ CX BX) as [Pxu Pxn].
destruct (upward2_bounded_pairs prec emax _ _ _ _ CY BY) as [Pyu Pyn].
destruct (pairs_nonempty _ _ _ _ CX Pxu Pxn) as [_ Ex].
destruct (pairs_nonempty _ _ _ _ CY Pyu Pyn) as [_ Ey].
assert (Mx : forall t, - (val xnh + val xnl) <= t <= val xuh + val xul ->
             in_upward_2 xuh xul xnh xnl t).
{ intros t [T1 T2]. unfold in_upward_2, xmember.
  rewrite (upper_pair_xval_2 prec emax _ _ Pxu), (upper_pair_xval_2 prec emax _ _ Pxn).
  cbn [xopp]. split; apply upward2_xle_fin; assumption. }
assert (My : forall s, - (val ynh + val ynl) <= s <= val yuh + val yul ->
             in_upward_2 yuh yul ynh ynl s).
{ intros s [S1 S2]. unfold in_upward_2, xmember.
  rewrite (upper_pair_xval_2 prec emax _ _ Pyu), (upper_pair_xval_2 prec emax _ _ Pyn).
  cbn [xopp]. split; apply upward2_xle_fin; assumption. }
destruct (Rabs_le_inv _ _ Blo) as [B1 B2]. destruct (Rabs_le_inv _ _ Bhi) as [B3 B4].
assert (Cr : forall t s, - (val xnh + val xnl) <= t <= val xuh + val xul ->
             - (val ynh + val ynl) <= s <= val yuh + val yul ->
             Rabs (t * s) <= bpow radix2 (emax - 1)).
{ intros t s Ht Hs.
  assert (Rz : range_2 Rmult (in_upward_2 xuh xul xnh xnl) (in_upward_2 yuh yul ynh ynl) (t * s))
    by (exists t, s; split; [apply Mx; exact Ht|split; [apply My; exact Hs|reflexivity]]).
  generalize (L _ Rz) (U _ Rz). rewrite !upward2_xle_fin. intros K1 K2.
  apply Rabs_le. lra. }
assert (C1 : Rabs ((val xuh + val xul) * (val yuh + val yul)) <= bpow radix2 (emax - 1))
  by (apply Cr; lra).
assert (C2 : Rabs ((val xuh + val xul) * (val ynh + val ynl)) <= bpow radix2 (emax - 1)).
{ replace ((val xuh + val xul) * (val ynh + val ynl))
    with (- ((val xuh + val xul) * (- (val ynh + val ynl)))) by ring.
  rewrite Rabs_Ropp. apply Cr; lra. }
assert (C3 : Rabs ((val xnh + val xnl) * (val yuh + val yul)) <= bpow radix2 (emax - 1)).
{ replace ((val xnh + val xnl) * (val yuh + val yul))
    with (- ((- (val xnh + val xnl)) * (val yuh + val yul))) by ring.
  rewrite Rabs_Ropp. apply Cr; lra. }
assert (C4 : Rabs ((val xnh + val xnl) * (val ynh + val ynl)) <= bpow radix2 (emax - 1)).
{ replace ((val xnh + val xnl) * (val ynh + val ynl))
    with ((- (val xnh + val xnl)) * (- (val ynh + val ynl))) by ring.
  apply Cr; lra. }
destruct (heads_product_not_big prec emax nan_mult nan_opp nan_abs H7 _ _ _ _ Pxu Pyu C1)
  as [N1 N1'].
destruct (heads_product_not_big prec emax nan_mult nan_opp nan_abs H7 _ _ _ _ Pxu Pyn C2)
  as [N2 N2'].
destruct (heads_product_not_big prec emax nan_mult nan_opp nan_abs H7 _ _ _ _ Pxn Pyu C3)
  as [N3 N3'].
destruct (heads_product_not_big prec emax nan_mult nan_opp nan_abs H7 _ _ _ _ Pxn Pyn C4)
  as [N4 N4'].
unfold m2_ok, m2_okz.
destruct (le0 xuh); destruct (le0 xnh); destruct (le0 yuh); destruct (le0 ynh);
  cbn [m2_zz sel_u sel_n lane4 negb andb orb]; rewrite ?lane_fst;
  rewrite ?N1, ?N1', ?N2, ?N2', ?N3, ?N3', ?N4, ?N4'; cbn [negb andb orb]; auto.
Qed.

(** * The theorem, in the section *)

Theorem mul2_main :
  (7 <= prec)%Z ->
  forall xuh xul xnh xnl yuh yul ynh ynl : float,
  upward_2 xuh xul xnh xnl ->
  upward_2 yuh yul ynh ynl ->
  let '(zuh, zul, znh, znl) :=
    Upward2Model.upward_mul_2 prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs
      nan_const max_nl le0 same xuh xul xnh xnl yuh yul ynh ynl in
  let X := in_upward_2 xuh xul xnh xnl in
  let Y := in_upward_2 yuh yul ynh ynl in
  let A := 40 * (bpow radix2 (- prec)) ^ 2 in
  let B := 8 * bpow radix2 (ieee_emin prec emax) in
  upward_2 zuh zul znh znl /\
  (upward_empty_2 zuh zul znh znl <->
   upward_empty_2 xuh xul xnh xnl \/ upward_empty_2 yuh yul ynh ynl) /\
  (forall x y : R, X x -> Y y -> in_upward_2 zuh zul znh znl (x * y)) /\
  (upward_bounded_2 xuh xul xnh xnl -> upward_bounded_2 yuh yul ynh ynl ->
   forall lo hi : R,
   range_lower (range_2 Rmult X Y) (XFin lo) ->
   range_upper (range_2 Rmult X Y) (XFin hi) ->
   Rabs lo <= bpow radix2 (emax - 1) -> Rabs hi <= bpow radix2 (emax - 1) ->
   upward_bounded_2 zuh zul znh znl /\
   lo - (- (val znh + val znl)) <= A * Rabs lo + B /\
   (val zuh + val zul) - hi <= A * Rabs hi + B) /\
  (upward_bounded_2 zuh zul znh znl ->
   forall z : R, range_2 Rmult X Y z -> Rabs z <= omega prec emax).
Proof.
intros H7 xuh xul xnh xnl yuh yul ynh ynl CX CY.
rewrite mul2_eq.
destruct (m2_ok xuh xul xnh xnl yuh yul ynh ynl) eqn:OK;
  [|destruct (m2_okz xuh xul xnh xnl yuh yul ynh ynl) eqn:OKZ].
- (* the row of the tests *)
  rewrite pick_ok.
  destruct (ok_heads _ _ _ _ _ _ _ _ CX CY OK) as [Pxu [Pxn [Pyu Pyn]]].
  destruct (pairs_nonempty _ _ _ _ CX Pxu Pxn) as [_ Ex].
  destruct (pairs_nonempty _ _ _ _ CY Pyu Pyn) as [_ Ey].
  generalize (ok_lanes H7 _ _ _ _ _ _ _ _ Pxu Pxn Pyu Pyn Ex Ey OK).
  destruct (m2_f xuh xul xnh xnl yuh yul ynh ynl) as [[[zuh zul] znh] znl].
  cbv beta iota zeta. intros [Zuh [Zul [Znh [Znl [Au An]]]]].
  assert (CXr : canonical emin prec (rg xuh xul xnh xnl))
    by (split; apply (upper_pair_normalized prec emax); assumption).
  assert (CYr : canonical emin prec (rg yuh yul ynh ynl))
    by (split; apply (upper_pair_normalized prec emax); assumption).
  destruct (mul_table_by_correct emin prec _ _ _ _ _ _ CXr CYr
              (le0_spec_ieee xuh (proj1 Pxu)) (le0_spec_ieee xnh (proj1 Pxn))
              (le0_spec_ieee yuh (proj1 Pyu)) (le0_spec_ieee ynh (proj1 Pyn))) as [CR MR].
  destruct (mul_table_by_width emin prec H7 (le0 xuh) (le0 xnh) (le0 yuh) (le0 ynh) _ _
              CXr CYr Ex Ey) as [WU WL].
  exact (mul2_finish H7 _ _ _ _ _ _ _ _ zuh zul znh znl _ CX CY Pxu Pxn Pyu Pyn
           Zuh Zul Znh Znl Au An CR MR WU WL).
- (* the candidates where both operands contain 0 in their interior *)
  rewrite pick_okz.
  destruct (okz_lanes H7 _ _ _ _ _ _ _ _ CX CY OKZ)
    as [Bx [Ax [Dy [Cy [Pxu [Pxn [Pyu [Pyn K]]]]]]]].
  revert K. destruct (m2_m xuh xul xnh xnl yuh yul ynh ynl) as [[[zuh zul] znh] znl].
  cbv beta iota zeta. intros [Zuh [Zul [Znh [Znl [Au An]]]]].
  destruct (pairs_nonempty _ _ _ _ CX Pxu Pxn) as [_ Ex].
  destruct (pairs_nonempty _ _ _ _ CY Pyu Pyn) as [_ Ey].
  assert (CXr : canonical emin prec (rg xuh xul xnh xnl))
    by (split; apply (upper_pair_normalized prec emax); assumption).
  assert (CYr : canonical emin prec (rg yuh yul ynh ynl))
    by (split; apply (upper_pair_normalized prec emax); assumption).
  assert (Sx : le0_spec false (val xuh))
    by (generalize (le0_spec_ieee xuh (proj1 Pxu)); rewrite Bx; auto).
  assert (Sa : le0_spec false (val xnh))
    by (generalize (le0_spec_ieee xnh (proj1 Pxn)); rewrite Ax; auto).
  assert (Sd : le0_spec false (val yuh))
    by (generalize (le0_spec_ieee yuh (proj1 Pyu)); rewrite Dy; auto).
  assert (Sc : le0_spec false (val ynh))
    by (generalize (le0_spec_ieee ynh (proj1 Pyn)); rewrite Cy; auto).
  destruct (mul_table_by_correct emin prec false false false false _ _ CXr CYr Sx Sa Sd Sc)
    as [CR MR].
  destruct (mul_table_by_width emin prec H7 false false false false _ _ CXr CYr Ex Ey)
    as [WU WL].
  exact (mul2_finish H7 _ _ _ _ _ _ _ _ zuh zul znh znl
           (mul_table_by emin prec false false false false (rg xuh xul xnh xnl) (rg yuh yul ynh ynl))
           CX CY Pxu Pxn Pyu Pyn Zuh Zul Znh Znl Au An CR MR WU WL).
- (* the slow path *)
  rewrite pick_special.
  pose proof (upward_mul_special_2_correct prec emax prec_gt_0_ prec_lt_emax_ nan_mult nan_opp
                nan_const max_nl max_nl_ok_ xuh xul xnh xnl yuh yul ynh ynl CX CY) as SP.
  revert SP. destruct (special xuh xul xnh xnl yuh yul ynh ynl) as [[[zuh zul] znh] znl].
  cbv beta iota zeta. intros [I1 [I2 [I3 I5]]].
  split; [exact I1|split; [exact I2|split; [exact I3|split; [|exact I5]]]].
  intros BX BY lo0 hi0 L U Blo Bhi. exfalso.
  destruct (fast_path H7 _ _ _ _ _ _ _ _ CX CY BX BY lo0 hi0 L U Blo Bhi) as [K|K];
    [rewrite OK in K|rewrite OKZ in K]; discriminate K.
Qed.

End Mul2.

Theorem upward_mul_2_correct : upward_mul_2_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const max_nl Hmax
  le0 Hle0 same Hsame.
exact (@mul2_main prec emax Hp He nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const
         max_nl Hmax le0 Hle0 same Hsame).
Qed.
