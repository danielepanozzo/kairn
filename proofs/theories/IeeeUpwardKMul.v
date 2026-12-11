(* The product, the square and the product by a number of the round-up interval of k limbs, in the
   IEEE model, for EVERY k >= 3 (docs/developer/design/upward-k.md, "Every number of limbs"): the
   interval kernels UpwardKModel.upward_mul_k, upward_sqr_k and upward_mul_num_k, the generated
   statements upward_mul_k_spec, upward_sqr_k_spec and upward_mul_num_k_spec
   (proofs/gen/UpwardKStatements.v), from the product lane IeeeUpwardKMulLane.product_lane_ok,
   under the precision condition 4 (k - 1)^2 <= 2^prec (prec_min_mul k <= prec).

   The argument is the four-limb one (proofs/theories/IeeeUpward4Mul.v, IeeeUpward4Sqr.v,
   IeeeUpward4MulNum.v), over lists:
   - the product: on the test ok, the lanes of the row of the case table that the sign tests
     select are of the two kinds of IeeeUpwardKMulLane.v, with the exact products the greatest
     and minus the least of the four corners (row_ok_k); on the test okz (both operands across 0), the four
     lanes are of the first kind and the lexicographic maximum of two lanes is above both
     (lexmax_ok, from UpwardKRealInvariant.lexlt_value); otherwise the slow path, the one-limb
     product on the heads padded with +0 (special_ok, from IeeeUpwardArith.upward_mul_1_correct);
   - the square: lane 0 multiplies M by M (M the lexmax of the bounds, of the first kind), lane 1
     m by -m (of the second kind), as at four limbs;
   - the product by a number: both lanes multiply a bound of x by (|t|, +0, ..., +0), of the first
     kind where the bound's head is >= 0, of the second otherwise.
   The lemmas of the four-limb files that are about reals, single floats, or lists of any length
   are used as they are. *)
From Stdlib Require Import Reals ZArith List Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeInterval1 IeeeDirected IeeeExt.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import Rectangle IeeeUpwardExact IeeeUpwardKFacts IeeeUpward2Facts.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeOps IeeeUpwardBits IeeeUpward2MulLane.
From Kairn Require UpwardKReal UpwardKRealInvariant IeeeUpward4Glue.
From Kairn Require IeeeUpward4MulWalk IeeeUpward4Mul IeeeUpward4Sqr IeeeUpward4MulNum.
From Kairn Require IeeeUpward4MulFacts IeeeUpwardArith.
From Kairn.Gen Require UpwardModel UpwardKModel.
From Kairn.Gen Require Import UpwardKStatements.
From Kairn Require IeeeUpwardKSumNet IeeeUpwardKMulNet IeeeUpwardKMulLane.
Import ListNotations.
Open Scope R_scope.

Section Kernel.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus nan_mult : float -> float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_opp nan_abs : float -> nan_of.
Variable nan_const : nan_of.
Variable min_nl max_nl : float -> float -> float.
Hypothesis min_ok : IeeeUpwardOperations.min_nl_ok prec emax min_nl.
Hypothesis max_ok : IeeeUpwardOperations.max_nl_ok prec emax max_nl.
Variable le0 : float -> bool.
Hypothesis le0_ok : IeeeUpwardOperations.sign_ok prec emax le0.
Local Set Default Proof Using "All".

Notation Om := (omega prec emax).
Notation xv := (@xval prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation fpinf := (IeeeOperations.pinf prec emax).
Notation fneg := (IeeeOperations.neg prec emax nan_opp).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation flt := (IeeeOperations.lt prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation cmax := (IeeeUpwardOperations.cmax prec emax).
Notation mul_ru := (IeeeUpwardOperations.mul_ru prec emax nan_mult).

Local Notation product_lane :=
  (UpwardKModel.product_lane prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl).
Local Notation mul_k_lead :=
  (UpwardKModel.mul_k_lead prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl).
Local Notation product2 :=
  (UpwardKModel.product2 prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl).
Local Notation guard2 := (UpwardKModel.guard2 prec emax nan_plus nan_minus min_nl max_nl).
Local Notation guard := (UpwardKModel.guard prec emax nan_plus nan_minus min_nl max_nl).
Local Notation test := (UpwardKModel.test prec emax nan_plus).
Local Notation lex_gt := (UpwardKModel.lex_gt prec emax).
Local Notation lexmax := (UpwardKModel.lexmax prec emax).
Local Notation mul_special_k := (UpwardKModel.mul_special_k prec emax nan_mult nan_opp nan_const max_nl).
Local Notation upward_mul_k := (UpwardKModel.upward_mul_k prec emax nan_plus nan_minus nan_mult nan_fma
  nan_opp nan_abs nan_const min_nl max_nl le0).
Local Notation upward_sqr_k := (UpwardKModel.upward_sqr_k prec emax nan_plus nan_minus nan_mult nan_fma
  nan_opp nan_abs nan_const min_nl max_nl le0).
Local Notation upward_mul_num_k := (UpwardKModel.upward_mul_num_k prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl).
Local Notation plus_kind_k := (IeeeUpwardKMulLane.plus_kind_k prec emax).
Local Notation minus_kind_k := (IeeeUpwardKMulLane.minus_kind_k prec emax).
Local Notation ratio_tail := (IeeeUpwardKMulLane.ratio_tail prec emax).
Local Notation fins := (fun l : list float => Forall (fun a => finite a) l).
Local Notation sgn := IeeeUpward4Mul.sgn.

Local Notation G x := (x prec emax _ _ nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok)
  (only parsing).
Local Notation M x :=
  (x prec emax _ _ nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl min_ok max_ok)
  (only parsing).
Local Notation W4 x :=
  (x prec emax _ _ nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const min_nl max_nl
     min_ok max_ok le0 le0_ok) (only parsing).
Local Notation N4 x :=
  (x prec emax _ _ nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const min_nl max_nl
     min_ok max_ok) (only parsing).

(** * Single values and lists *)

Lemma rle_true : forall a b : R, Rle_bool a b = true -> a <= b.
Proof. intros a b K. revert K. destruct (Rle_bool_spec a b) as [H|H]; intros K; [exact H|discriminate K]. Qed.

Lemma fneg_val : forall a : float, val (fneg a) = - val a.
Proof. intros a. unfold val, IeeeOperations.neg. apply B2R_Bopp. Qed.

Lemma fneg_fin : forall a : float, finite a -> finite (fneg a).
Proof. intros a F. unfold finite, IeeeOperations.neg in *. rewrite is_finite_Bopp. exact F. Qed.

Lemma vk_map_fneg : forall l : list float, val_k (map fneg l) = - val_k l.
Proof.
induction l as [|a l IH]; [unfold val_k; cbn [map fold_right]; ring|].
cbn [map]. rewrite !(val_k_cons prec emax), IH, fneg_val. ring.
Qed.

Lemma fins_map_fneg : forall l : list float, fins l -> fins (map fneg l).
Proof. intros l H. apply Forall_map. eapply Forall_impl; [|exact H]. exact fneg_fin. Qed.

Lemma zeros_fin : forall m, fins (repeat pzero m).
Proof. induction m as [|m IH]; [constructor|constructor; [cbv beta; reflexivity|exact IH]]. Qed.

Lemma zeros_zero : forall m, Forall (fun a => zero a) (repeat pzero m).
Proof.
induction m as [|m IH]; [constructor|constructor; [exact (upward2_pzero_zero prec emax)|exact IH]].
Qed.

Lemma vk_zeros : forall m, val_k (repeat pzero m) = 0.
Proof. intros m. exact (val_k_zeros prec emax _ (zeros_zero m)). Qed.

Lemma exp_xle : forall (z : list float) (V : R), upper_exp z -> V <= val_k z ->
  xle (XFin V) (xval_k z) = true.
Proof.
intros [|h t] V U L; [destruct U|].
rewrite (xval_k_fin prec emax h t (proj1 (upper_exp_finite prec emax h t U))). cbn [xle].
apply Rle_bool_true. exact L.
Qed.

Lemma xle_exp : forall (z : list float) (V : R), upper_exp z -> xle (XFin V) (xval_k z) = true ->
  V <= val_k z.
Proof.
intros [|h t] V U L; [destruct U|].
rewrite (xval_k_fin prec emax h t (proj1 (upper_exp_finite prec emax h t U))) in L.
cbn [xle] in L. exact (rle_true _ _ L).
Qed.

Lemma bound_fin_exp : forall z : list float, upward_bound_k z -> finite (hd pzero z) -> upper_exp z.
Proof. intros [|h t] B F; [destruct B|]. exact (upward_bound_k_finite prec emax h t B F). Qed.

(** * The lanes of a candidate *)

Lemma guard_pass : forall z, test z = true -> guard z = z.
Proof. intros z T. unfold UpwardKModel.guard. exact (G IeeeUpwardKSumNet.safe_n_pass _ z T). Qed.

Lemma guard2_eq : forall zu zn, guard2 zu zn = (guard zu, guard zn).
Proof.
intros zu zn. unfold UpwardKModel.guard2. cbv zeta.
destruct (test zu) eqn:Tu; destruct (test zn) eqn:Tn; cbn [andb]; try reflexivity.
rewrite (guard_pass zu Tu), (guard_pass zn Tn). reflexivity.
Qed.

Lemma product2_eq : forall PU PN QU QN, product2 PU PN QU QN =
  (orb (fst (product_lane PU QU)) (fst (product_lane PN QN)),
   (snd (product_lane PU QU), snd (product_lane PN QN))).
Proof.
intros PU PN QU QN. unfold UpwardKModel.product2, UpwardKModel.product_lane.
destruct (mul_k_lead PU QU) as [pu zu]. destruct (mul_k_lead PN QN) as [pn zn].
rewrite guard2_eq. reflexivity.
Qed.

Lemma product_lane_fst : forall P Q : list float, (2 <= length P)%nat ->
  fst (product_lane P Q) = negb (flt (fabs (mul_ru (nth 0 P pzero) (nth 0 Q pzero))) cmax).
Proof.
intros P Q H. assert (E := M IeeeUpwardKMulLane.mul_k_lead_fst P Q H).
unfold UpwardKModel.product_lane. destruct (mul_k_lead P Q) as [p z]. cbn [fst] in E |- *.
rewrite E. reflexivity.
Qed.

(* The leading product of a lane whose test passes: its operands are finite. *)
Lemma lane_heads : forall (k : nat) (P Q : list float), (2 <= k)%nat -> length P = k ->
  fst (product_lane P Q) = false -> finite (nth 0 P pzero) /\ finite (nth 0 Q pzero).
Proof.
intros k P Q H L T. rewrite (product_lane_fst P Q ltac:(lia)) in T. apply negb_false_iff in T.
destruct (IeeeUpward2MulLane.notbig_mul prec emax nan_mult nan_abs _ _ T) as [A [B _]].
split; assumption.
Qed.

(* A lane whose test passes, on operands of one of the two kinds: an upper expansion above P Q. *)
Lemma lane_ok : forall (k : nat) (P Q : list float),
  (3 <= k)%nat -> (IeeeUpwardKMulLane.prec_min_mul k <= prec)%Z -> length P = k -> length Q = k ->
  fins P -> fins Q -> plus_kind_k P Q \/ minus_kind_k P Q -> fst (product_lane P Q) = false ->
  length (snd (product_lane P Q)) = k /\ upper_exp (snd (product_lane P Q)) /\
  upward_bound_k (snd (product_lane P Q)) /\
  val_k P * val_k Q <= val_k (snd (product_lane P Q)).
Proof.
intros k P Q Hk Hp LP LQ FP FQ Kind Tst. subst k.
destruct (M IeeeUpwardKMulLane.product_lane_ok P Q (eq_sym LQ) Hk Hp FP FQ Kind Tst) as [L [F [B X]]].
assert (U := bound_fin_exp _ B F).
split; [exact L|]. split; [exact U|]. split; [exact B|]. exact (xle_exp _ _ U X).
Qed.

(** * Upper expansions over lists *)

Lemma pairs_ratio : forall t (h : float), upper_pairs (h :: t) -> ratio_tail (Rabs (val h)) t.
Proof.
induction t as [|a t IH]; intros h P; [exact I|].
destruct P as [Pa Pt].
destruct (W4 IeeeUpward4Mul.pair_facts h a Pa) as [N R].
split; [exact N|]. split; [exact R|]. exact (IH a Pt).
Qed.

Lemma ratio_nonpos : forall (l : list float) prev, ratio_tail prev l -> Forall (fun a => val a <= 0) l.
Proof.
induction l as [|a l IH]; intros prev H; [constructor|].
constructor; [exact (proj1 H)|exact (IH _ (proj2 (proj2 H)))].
Qed.

Lemma exp_tail : forall (h : float) t, upper_exp (h :: t) ->
  ratio_tail (Rabs (val h)) t /\ Forall (fun a => val a <= 0) t.
Proof.
intros h t [_ [P _]]. assert (R := pairs_ratio t h P). split; [exact R|exact (ratio_nonpos t _ R)].
Qed.

Lemma plus_of_k : forall (p0 q0 : float) ps qs, upper_exp (p0 :: ps) -> upper_exp (q0 :: qs) ->
  0 <= val p0 -> 0 <= val q0 -> plus_kind_k (p0 :: ps) (q0 :: qs).
Proof.
intros p0 q0 ps qs Ep Eq P Q. destruct (exp_tail p0 ps Ep) as [Rp _].
destruct (exp_tail q0 qs Eq) as [Rq _].
rewrite (Rabs_pos_eq _ P) in Rp. rewrite (Rabs_pos_eq _ Q) in Rq.
unfold IeeeUpwardKMulLane.plus_kind_k. split; [exact P|]. split; [exact Q|]. split; assumption.
Qed.

Lemma minus_of_k : forall (p0 q0 : float) ps qs, upper_exp (p0 :: ps) -> upper_exp (q0 :: qs) ->
  val p0 <= 0 -> val q0 <= 0 -> minus_kind_k (p0 :: ps) (map fneg (q0 :: qs)).
Proof.
intros p0 q0 ps qs Ep Eq P Q. destruct (exp_tail p0 ps Ep) as [_ Np].
destruct (exp_tail q0 qs Eq) as [_ Nq].
unfold IeeeUpwardKMulLane.minus_kind_k. split; [constructor; [exact P|exact Np]|].
cbn [map]. constructor; [cbv beta; rewrite fneg_val; lra|].
apply Forall_map. eapply Forall_impl; [|exact Nq]. intros a H. cbv beta in *. rewrite fneg_val. lra.
Qed.

(* The sign of the value is the sign of the head. *)
Lemma exp_sign : forall (h : float) t, upper_exp (h :: t) ->
  (val h <= 0 -> val_k (h :: t) <= 0) /\ (0 <= val h -> 0 <= val_k (h :: t)).
Proof.
intros h t U. destruct (upper_exp_sign prec emax h t U) as [[A _] [[_ B] _]].
split; [exact A|]. intros P. destruct (Rle_or_lt 0 (val_k (h :: t))) as [K|K]; [exact K|].
apply B in K. lra.
Qed.

(* An operand one of whose heads is finite is nonempty, and its bounds are upper expansions when
   each head is finite or tests <= 0. *)
Lemma state_exps_k : forall (u n : float) us ns, upward_k (u :: us) (n :: ns) ->
  finite u \/ finite n -> finite u \/ le0 u = true -> finite n \/ le0 n = true ->
  upward_nonempty_k (u :: us) (n :: ns) /\ upper_exp (u :: us) /\ upper_exp (n :: ns).
Proof.
intros u n us ns [E|N] F Hu Hn.
- exfalso. destruct E as [Nu [Nn _]].
  destruct F as [F|F]; [exact (upwardk_nan_not_finite prec emax u Nu F)|].
  exact (upwardk_nan_not_finite prec emax n Nn F).
- split; [exact N|]. destruct N as [Bu [Bn _]].
  split; [exact (W4 IeeeUpward4Mul.bound_exp _ _ Bu Hu)|exact (W4 IeeeUpward4Mul.bound_exp _ _ Bn Hn)].
Qed.

Lemma nonempty_le_k : forall (u n : float) us ns, upward_nonempty_k (u :: us) (n :: ns) ->
  finite u -> finite n -> - val_k (n :: ns) <= val_k (u :: us).
Proof.
intros u n us ns [_ [_ [K _]]] Fu Fn.
rewrite (xval_k_fin prec emax _ _ Fu), (xval_k_fin prec emax _ _ Fn) in K. cbn [xopp xle] in K.
exact (rle_true _ _ K).
Qed.

Lemma members_between_k : forall (u n : float) us ns, finite u -> finite n ->
  forall x : R, in_upward_k (u :: us) (n :: ns) x -> - val_k (n :: ns) <= x <= val_k (u :: us).
Proof.
intros u n us ns Fu Fn x [K1 K2].
rewrite (xval_k_fin prec emax _ _ Fn) in K1. rewrite (xval_k_fin prec emax _ _ Fu) in K2.
cbn [xopp xle] in K1, K2. apply rle_true in K1. apply rle_true in K2. lra.
Qed.

(** * The lexicographic maximum *)

Lemma map_sel_combine : forall (g : bool) (a b : list float), length a = length b ->
  map (fun xy : float * float => if g then fst xy else snd xy) (combine a b) = if g then a else b.
Proof.
intros g. induction a as [|x a IH]; intros [|y b] L; cbn [length] in L; try discriminate L.
- destruct g; reflexivity.
- cbn [combine map fst snd]. rewrite IH by lia. destruct g; reflexivity.
Qed.

Lemma lexmax_sel : forall a b : list float, length a = length b ->
  lexmax a b = if lex_gt a b then a else b.
Proof. intros a b L. unfold UpwardKModel.lexmax. exact (map_sel_combine (lex_gt a b) a b L). Qed.

Lemma lex_gt_iff : forall a b : list float, length a = length b -> fins a -> fins b ->
  (lex_gt a b = true <-> UpwardKRealInvariant.lexlt (map val b) (map val a)).
Proof.
induction a as [|x a IH]; intros [|y b] L Fa Fb; cbn [length] in L; try discriminate L.
- cbn. split; [discriminate|intros []].
- assert (Fx : finite x) by exact (Forall_inv Fa).
  assert (Fa' : fins a) by exact (Forall_inv_tail Fa).
  assert (Fy : finite y) by exact (Forall_inv Fb).
  assert (Fb' : fins b) by exact (Forall_inv_tail Fb).
  assert (Elt : flt y x = Rlt_bool (val y) (val x)) by exact (IeeeUpward4Glue.g_lt _ y x eq_refl Fy Fx).
  assert (Eeq : feq x y = Req_bool (val x) (val y)) by exact (IeeeUpward4Glue.g_eq _ x y eq_refl Fx Fy).
  destruct a as [|x1 a']; destruct b as [|y1 b']; cbn [length] in L; try lia.
  + change (lex_gt [x] [y]) with (flt y x).
    change (UpwardKRealInvariant.lexlt (map val [y]) (map val [x])) with
      (val y < val x \/ (val y = val x /\ False)).
    rewrite Elt. destruct (Rlt_bool_spec (val y) (val x)) as [H|H]; split; intros K.
    * left. exact H.
    * reflexivity.
    * discriminate K.
    * destruct K as [K|[_ K]]; [lra|destruct K].
  + change (lex_gt (x :: x1 :: a') (y :: y1 :: b'))
      with (orb (flt y x) (andb (feq x y) (lex_gt (x1 :: a') (y1 :: b')))).
    change (UpwardKRealInvariant.lexlt (map val (y :: y1 :: b')) (map val (x :: x1 :: a'))) with
      (val y < val x \/ (val y = val x /\
         UpwardKRealInvariant.lexlt (map val (y1 :: b')) (map val (x1 :: a')))).
    rewrite Elt, Eeq. specialize (IH (y1 :: b') ltac:(cbn [length]; lia) Fa' Fb').
    destruct (Rlt_bool_spec (val y) (val x)) as [H|H];
      destruct (Req_bool_spec (val x) (val y)) as [E|E]; cbn [orb andb].
    * split; intros _; [left; exact H|reflexivity].
    * split; intros _; [left; exact H|reflexivity].
    * split; intros K.
      -- right. split; [lra|]. apply IH. exact K.
      -- destruct K as [K|[_ K]]; [lra|]. apply IH. exact K.
    * split; intros K; [discriminate K|]. destruct K as [K|[K _]]; [lra|elim E; lra].
Qed.

(* The lexicographic maximum of two upper expansions of one length: one of them, at least both in
   value. *)
Lemma lexmax_ok : forall a b : list float, length a = length b -> upper_exp a -> upper_exp b ->
  (lexmax a b = a \/ lexmax a b = b) /\ val_k a <= val_k (lexmax a b) /\ val_k b <= val_k (lexmax a b).
Proof.
intros a b L Ua Ub.
assert (Fa : fins a) by (destruct a as [|h t]; [destruct Ua|exact (proj1 Ua)]).
assert (Fb : fins b) by (destruct b as [|h t]; [destruct Ub|exact (proj1 Ub)]).
assert (Ca := upper_exp_canonical prec emax a Ua). assert (Cb := upper_exp_canonical prec emax b Ub).
assert (Lm : length (map val a) = length (map val b)) by (rewrite !length_map; exact L).
rewrite (lexmax_sel a b L). rewrite !(val_k_lsum prec emax).
destruct (lex_gt a b) eqn:Gt; cbv iota.
- assert (Lt := UpwardKRealInvariant.lexlt_value (3 - emax - prec) prec _ _ Cb Ca (eq_sym Lm)
                  (proj1 (lex_gt_iff a b L Fa Fb) Gt)).
  split; [left; reflexivity|]. split; lra.
- assert (N : ~ UpwardKRealInvariant.lexlt (map val b) (map val a)).
  { intros H. rewrite (proj2 (lex_gt_iff a b L Fa Fb) H) in Gt. discriminate Gt. }
  split; [right; reflexivity|].
  destruct (UpwardKRealInvariant.lex_total (map val b) (map val a) (eq_sym Lm)) as [H|[H|H]].
  + elim (N H).
  + rewrite H. split; lra.
  + assert (Lt := UpwardKRealInvariant.lexlt_value (3 - emax - prec) prec _ _ Ca Cb Lm H).
    split; lra.
Qed.

(** * The four conclusions from two bounds *)

(* Nonempty operands with finite heads, and two upper expansions above the corners. *)
Lemma finish_k :
  forall (xu xn yu yn : float) (xus xns yus yns ZU ZN : list float) (VU VN : R),
  upward_nonempty_k (xu :: xus) (xn :: xns) -> upward_nonempty_k (yu :: yus) (yn :: yns) ->
  finite xu -> finite xn -> finite yu -> finite yn ->
  upper_exp ZU -> upper_exp ZN -> VU <= val_k ZU -> VN <= val_k ZN ->
  IeeeUpward4Mul.cmax_le (- val_k (xn :: xns)) (val_k (xu :: xus)) (- val_k (yn :: yns))
    (val_k (yu :: yus)) VU ->
  IeeeUpward4Mul.cmin_ge (- val_k (xn :: xns)) (val_k (xu :: xus)) (- val_k (yn :: yns))
    (val_k (yu :: yus)) (- VN) ->
  let X := in_upward_k (xu :: xus) (xn :: xns) in
  let Y := in_upward_k (yu :: yus) (yn :: yns) in
  upward_k ZU ZN /\
  (upward_empty_k ZU ZN <-> upward_empty_k (xu :: xus) (xn :: xns) \/
                            upward_empty_k (yu :: yus) (yn :: yns)) /\
  (forall x y : R, X x -> Y y -> in_upward_k ZU ZN (x * y)) /\
  (upward_bounded_k ZU ZN -> forall z : R, range_2 Rmult X Y z -> Rabs z <= Om).
Proof.
intros xu xn yu yn xus xns yus yns ZU ZN VU VN NX NY Fxu Fxn Fyu Fyn Gu Gn Vu Vn CU CN.
destruct ZU as [|zu zus]; [destruct Gu|]. destruct ZN as [|zn zns]; [destruct Gn|].
assert (Bu : upward_bound_k (zu :: zus)) by (left; exact Gu).
assert (Bn : upward_bound_k (zn :: zns)) by (left; exact Gn).
assert (Lu := exp_xle _ _ Gu Vu). assert (Ln := exp_xle _ _ Gn Vn).
cbv zeta.
set (a := xopp (xval_k (xn :: xns))). set (b := xval_k (xu :: xus)).
set (c := xopp (xval_k (yn :: yns))). set (d := xval_k (yu :: yus)).
assert (CX : upward_k (xu :: xus) (xn :: xns)) by (right; exact NX).
assert (CY : upward_k (yu :: yus) (yn :: yns)) by (right; exact NY).
apply (upwardk_binary_facts prec emax Rmult xu xn yu yn zu zn xus xns yus yns zus zns
         (xmin (xmin (xmul0 a c) (xmul0 a d)) (xmin (xmul0 b c) (xmul0 b d)))
         (xmax (xmax (xmul0 a c) (xmul0 a d)) (xmax (xmul0 b c) (xmul0 b d))) CX CY).
- intros [EX|EY]; exfalso.
  + exact (upward_empty_not_nonempty_k prec emax _ _ _ _ EX NX).
  + exact (upward_empty_not_nonempty_k prec emax _ _ _ _ EY NY).
- intros _ _. destruct NX as [_ [_ Xx]]. destruct NY as [_ [_ Xy]].
  split; [exact (range_mul_lower a b c d Xx Xy)|].
  split; [exact (range_mul_upper a b c d Xx Xy)|].
  split; [exact Bu|split; [exact Bn|]].
  unfold a, b, c, d. rewrite (xval_k_fin prec emax _ _ Fxu), (xval_k_fin prec emax _ _ Fxn).
  rewrite (xval_k_fin prec emax _ _ Fyu), (xval_k_fin prec emax _ _ Fyn). cbn [xopp xmul0].
  destruct CU as [U1 [U2 [U3 U4]]]. destruct CN as [N1 [N2 [N3 N4]]].
  split.
  + apply (xle_trans _ (XFin (- VN))).
    * change (XFin (- VN)) with (xopp (XFin VN)). apply xle_opp. exact Ln.
    * apply (W4 IeeeUpward4Mul.lo_ge); assumption.
  + apply (xle_trans _ (XFin VU)); [apply (W4 IeeeUpward4Mul.hi_le); assumption|exact Lu].
Qed.

(* A nonempty operand x and two upper expansions, one above every op x and one whose negation is
   below every op x. *)
Lemma unary_finish_k :
  forall (op : R -> R) (xu xn : float) (xus xns ZU ZN : list float) (VU VN : R),
  upward_nonempty_k (xu :: xus) (xn :: xns) ->
  upper_exp ZU -> upper_exp ZN -> VU <= val_k ZU -> VN <= val_k ZN ->
  (forall x : R, in_upward_k (xu :: xus) (xn :: xns) x -> - VN <= op x <= VU) ->
  upward_k ZU ZN /\ (upward_empty_k ZU ZN <-> upward_empty_k (xu :: xus) (xn :: xns)) /\
  (forall x : R, in_upward_k (xu :: xus) (xn :: xns) x -> in_upward_k ZU ZN (op x)) /\
  (upward_bounded_k ZU ZN ->
   forall z : R, range_1 op (in_upward_k (xu :: xus) (xn :: xns)) z -> Rabs z <= Om).
Proof.
intros op xu xn xus xns ZU ZN VU VN NX Gu Gn Vu Vn C.
destruct ZU as [|zu zus]; [destruct Gu|]. destruct ZN as [|zn zns]; [destruct Gn|].
exact (W4 IeeeUpward4Sqr.unary_bounds op xu xn zu zn xus xns zus zns VU VN NX
         (or_introl Gu) (or_introl Gn) (exp_xle _ _ Gu Vu) (exp_xle _ _ Gn Vn) C).
Qed.

(* The same for x t, t in a nonempty set T. *)
Lemma num_finish_k :
  forall (xu xn : float) (xus xns ZU ZN : list float) (T : R -> Prop) (VU VN : R),
  upward_nonempty_k (xu :: xus) (xn :: xns) -> (exists t0 : R, T t0) ->
  upper_exp ZU -> upper_exp ZN -> VU <= val_k ZU -> VN <= val_k ZN ->
  (forall x t' : R, in_upward_k (xu :: xus) (xn :: xns) x -> T t' -> - VN <= x * t' <= VU) ->
  upward_k ZU ZN /\ (upward_empty_k ZU ZN <-> upward_empty_k (xu :: xus) (xn :: xns)) /\
  (forall x t' : R, in_upward_k (xu :: xus) (xn :: xns) x -> T t' -> in_upward_k ZU ZN (x * t')) /\
  (upward_bounded_k ZU ZN ->
   forall z : R, range_2 Rmult (in_upward_k (xu :: xus) (xn :: xns)) T z -> Rabs z <= Om).
Proof.
intros xu xn xus xns ZU ZN T VU VN NX NT Gu Gn Vu Vn C.
destruct ZU as [|zu zus]; [destruct Gu|]. destruct ZN as [|zn zns]; [destruct Gn|].
exact (N4 IeeeUpward4MulNum.num_bounds xu xn zu zn xus xns zus zns T VU VN NX NT
         (or_introl Gu) (or_introl Gn) (exp_xle _ _ Gu Vu) (exp_xle _ _ Gn Vn) C).
Qed.

(** * The slow path *)

Lemma mul_special_k_eq : forall (k : nat) (a b c d : float),
  mul_special_k k a b c d =
  let '(zu, zn) := UpwardModel.upward_mul_1 prec emax nan_mult nan_opp nan_const max_nl a b c d in
  (zu :: repeat pzero (Nat.pred k), zn :: repeat pzero (Nat.pred k)).
Proof. reflexivity. Qed.

(* The one-limb product on the heads, padded with +0: the four conclusions for any operands. *)
Lemma special_ok : forall (k : nat) (xu0 xn0 yu0 yn0 : float) xus xns yus yns (su sn : list float),
  (1 <= k)%nat -> upward_k (xu0 :: xus) (xn0 :: xns) -> upward_k (yu0 :: yus) (yn0 :: yns) ->
  (su, sn) = mul_special_k k xu0 xn0 yu0 yn0 ->
  let X := in_upward_k (xu0 :: xus) (xn0 :: xns) in
  let Y := in_upward_k (yu0 :: yus) (yn0 :: yns) in
  length su = k /\ length sn = k /\ upward_k su sn /\
  (upward_empty_k su sn <-> upward_empty_k (xu0 :: xus) (xn0 :: xns) \/
                            upward_empty_k (yu0 :: yus) (yn0 :: yns)) /\
  (forall x y : R, X x -> Y y -> in_upward_k su sn (x * y)) /\
  (upward_bounded_k su sn -> forall z : R, range_2 Rmult X Y z -> Rabs z <= Om).
Proof.
intros k xu0 xn0 yu0 yn0 xus xns yus yns su sn Hk CX CY Esp. cbv zeta.
rewrite mul_special_k_eq in Esp.
destruct (IeeeUpward4MulFacts.uk_heads_1 prec emax xu0 xn0 xus xns CX) as [HX [EX MX]].
destruct (IeeeUpward4MulFacts.uk_heads_1 prec emax yu0 yn0 yus yns CY) as [HY [EY MY]].
pose proof (IeeeUpwardArith.upward_mul_1_correct prec emax prec_gt_0_ prec_lt_emax_ nan_mult nan_opp
              nan_const max_nl max_ok xu0 xn0 yu0 yn0 HX HY) as K.
destruct (UpwardModel.upward_mul_1 prec emax nan_mult nan_opp nan_const max_nl xu0 xn0 yu0 yn0)
  as [zu zn].
cbv beta iota in Esp. injection Esp as -> ->.
destruct K as [CZ [EZ [IZ _]]].
destruct (IeeeUpward4MulFacts.uk_pad_1 prec emax zu zn (Nat.pred k) CZ) as [C4 [E4 [M4 B4]]].
split; [cbn [length]; rewrite repeat_length; lia|].
split; [cbn [length]; rewrite repeat_length; lia|].
split; [exact C4|split; [|split]].
- revert E4 EZ EX EY. tauto.
- intros x y Kx Ky. apply M4. exact (IZ x y (MX x Kx) (MY y Ky)).
- intros [Fu Fn] z [x [y [Kx [Ky E]]]]. subst z.
  destruct (IZ x y (MX x Kx) (MY y Ky)) as [K1 K2].
  rewrite (upward_xval_finite prec emax zn Fn) in K1. cbn [xopp] in K1.
  rewrite (upward_xval_finite prec emax zu Fu) in K2.
  apply upward2_xle_fin in K1. apply upward2_xle_fin in K2.
  generalize (upward2_val_omega prec emax zu) (upward2_val_omega prec emax zn). intros P Q.
  apply Rabs_le. lra.
Qed.

(** * The product: the case table over lists *)

(* The selects of upward_mul_k, a list for each operand (IeeeUpward4MulWalk.sel_pu and the others
   at four limbs, limb by limb). *)
Definition lsel_pu (ax cy dy : bool) (u n : list float) : list float :=
  if cy then u else if andb dy (negb cy) then n else if ax then u else n.
Definition lsel_pn (ax cy dy : bool) (u n : list float) : list float :=
  if cy then n else if andb dy (negb cy) then u else if ax then u else n.
Definition lsel_cu (bx ax cy : bool) (u n : list float) : list float :=
  if ax then u else if andb bx (negb ax) then n else if cy then u else n.
Definition lsel_cn (bx ax cy : bool) (u n : list float) : list float :=
  if ax then n else if andb bx (negb ax) then u else if cy then u else n.
Definition lsel_qu (sa sb : bool) (c : list float) : list float :=
  if sa then c else if sb then map fneg c else c.
Definition lsel_qn (sa : bool) (c : list float) : list float := if sa then map fneg c else c.

(* The result of upward_mul_k in pieces. *)
Definition mul_parts (k : nat) (XU XN YU YN ZU ZN : list float) : Prop :=
  let bx := le0 (hd pzero XU) in let ax := le0 (hd pzero XN) in
  let dy := le0 (hd pzero YU) in let cy := le0 (hd pzero YN) in
  let sa := IeeeUpward4MulWalk.sel_sa bx ax dy cy in
  let sb := IeeeUpward4MulWalk.sel_sb bx ax dy cy in
  let zz := IeeeUpward4MulWalk.sel_zz bx ax dy cy in
  let PU := lsel_pu ax cy dy XU XN in let PN := lsel_pn ax cy dy XU XN in
  let QU := lsel_qu sa sb (lsel_cu bx ax cy YU YN) in
  let QN := lsel_qn sa (lsel_cn bx ax cy YU YN) in
  exists (ok okz : bool) (su sn : list float),
  ok = andb (negb zz) (negb (orb (fst (product_lane PU QU)) (fst (product_lane PN QN)))) /\
  okz = andb zz (negb (orb (orb (fst (product_lane XN YN)) (fst (product_lane XN YU)))
                           (orb (fst (product_lane XU YU)) (fst (product_lane XU YN))))) /\
  (su, sn) = mul_special_k k (hd pzero XU) (hd pzero XN) (hd pzero YU) (hd pzero YN) /\
  ZU = (if ok then snd (product_lane PU QU)
        else if okz then lexmax (snd (product_lane XN YN)) (snd (product_lane XU YU)) else su) /\
  ZN = (if ok then snd (product_lane PN QN)
        else if okz then lexmax (snd (product_lane XN YU)) (snd (product_lane XU YN)) else sn).

Lemma upward_mul_k_parts : forall XU XN YU YN,
  let '(ZU, ZN) := upward_mul_k XU XN YU YN in mul_parts (length XU) XU XN YU YN ZU ZN.
Proof.
intros XU XN YU YN. unfold UpwardKModel.upward_mul_k. cbv zeta. rewrite !product2_eq. cbv beta iota.
destruct (mul_special_k (length XU) (hd pzero XU) (hd pzero XN) (hd pzero YU) (hd pzero YN))
  as [su sn] eqn:Esp.
cbv beta iota. unfold mul_parts. cbv zeta.
eexists. eexists. exists su, sn.
split; [reflexivity|]. split; [reflexivity|]. split; [symmetry; exact Esp|].
split; reflexivity.
Qed.

Lemma lsel_lengths : forall (bx ax dy cy : bool) (XU XN YU YN : list float) (k : nat),
  length XU = k -> length XN = k -> length YU = k -> length YN = k ->
  length (lsel_pu ax cy dy XU XN) = k /\ length (lsel_pn ax cy dy XU XN) = k /\
  length (lsel_qu (IeeeUpward4MulWalk.sel_sa bx ax dy cy) (IeeeUpward4MulWalk.sel_sb bx ax dy cy)
            (lsel_cu bx ax cy YU YN)) = k /\
  length (lsel_qn (IeeeUpward4MulWalk.sel_sa bx ax dy cy) (lsel_cn bx ax cy YU YN)) = k.
Proof.
intros bx ax dy cy XU XN YU YN k A B C D.
destruct bx, ax, dy, cy;
  cbn [lsel_pu lsel_pn lsel_cu lsel_cn lsel_qu lsel_qn IeeeUpward4MulWalk.sel_sa
       IeeeUpward4MulWalk.sel_sb andb orb negb];
  rewrite ?length_map; repeat split; assumption.
Qed.

Lemma heads_sel : forall (bx ax dy cy : bool) (xu0 xn0 yu0 yn0 : float) xus xns yus yns,
  nth 0 (lsel_pu ax cy dy (xu0 :: xus) (xn0 :: xns)) pzero =
    IeeeUpward4MulWalk.sel_pu prec emax ax cy dy xu0 xn0 /\
  nth 0 (lsel_pn ax cy dy (xu0 :: xus) (xn0 :: xns)) pzero =
    IeeeUpward4MulWalk.sel_pn prec emax ax cy dy xu0 xn0 /\
  nth 0 (lsel_qu (IeeeUpward4MulWalk.sel_sa bx ax dy cy) (IeeeUpward4MulWalk.sel_sb bx ax dy cy)
           (lsel_cu bx ax cy (yu0 :: yus) (yn0 :: yns))) pzero =
    IeeeUpward4MulWalk.sel_qu prec emax nan_opp (IeeeUpward4MulWalk.sel_sa bx ax dy cy)
      (IeeeUpward4MulWalk.sel_sb bx ax dy cy) (IeeeUpward4MulWalk.sel_cu prec emax bx ax cy yu0 yn0) /\
  nth 0 (lsel_qn (IeeeUpward4MulWalk.sel_sa bx ax dy cy) (lsel_cn bx ax cy (yu0 :: yus) (yn0 :: yns)))
    pzero =
    IeeeUpward4MulWalk.sel_qn prec emax nan_opp (IeeeUpward4MulWalk.sel_sa bx ax dy cy)
      (IeeeUpward4MulWalk.sel_sb bx ax dy cy) (IeeeUpward4MulWalk.sel_cn prec emax bx ax cy yu0 yn0).
Proof. intros. destruct bx, ax, dy, cy; repeat split; reflexivity. Qed.

(* The row's two lanes: finite operands of the two kinds, the exact products the greatest
   corner and minus the least one (IeeeUpward4Mul.row_ok over lists). *)
Lemma row_ok_k :
  forall (bx ax dy cy : bool) (xu0 xn0 yu0 yn0 : float) (xus xns yus yns : list float),
  IeeeUpward4MulWalk.sel_zz bx ax dy cy = false ->
  sgn bx (val xu0) -> sgn ax (val xn0) -> sgn dy (val yu0) -> sgn cy (val yn0) ->
  upper_exp (xu0 :: xus) -> upper_exp (xn0 :: xns) -> upper_exp (yu0 :: yus) -> upper_exp (yn0 :: yns) ->
  - val_k (xn0 :: xns) <= val_k (xu0 :: xus) -> - val_k (yn0 :: yns) <= val_k (yu0 :: yus) ->
  let sa := IeeeUpward4MulWalk.sel_sa bx ax dy cy in
  let sb := IeeeUpward4MulWalk.sel_sb bx ax dy cy in
  let PU := lsel_pu ax cy dy (xu0 :: xus) (xn0 :: xns) in
  let PN := lsel_pn ax cy dy (xu0 :: xus) (xn0 :: xns) in
  let QU := lsel_qu sa sb (lsel_cu bx ax cy (yu0 :: yus) (yn0 :: yns)) in
  let QN := lsel_qn sa (lsel_cn bx ax cy (yu0 :: yus) (yn0 :: yns)) in
  (fins PU /\ fins QU /\ fins PN /\ fins QN) /\
  (plus_kind_k PU QU \/ minus_kind_k PU QU) /\ (plus_kind_k PN QN \/ minus_kind_k PN QN) /\
  IeeeUpward4Mul.cmax_le (- val_k (xn0 :: xns)) (val_k (xu0 :: xus)) (- val_k (yn0 :: yns))
    (val_k (yu0 :: yus)) (val_k PU * val_k QU) /\
  IeeeUpward4Mul.cmin_ge (- val_k (xn0 :: xns)) (val_k (xu0 :: xus)) (- val_k (yn0 :: yns))
    (val_k (yu0 :: yus)) (- (val_k PN * val_k QN)).
Proof.
intros bx ax dy cy xu0 xn0 yu0 yn0 xus xns yus yns Z [Sx1 Sx0] [Sa1 Sa0] [Sd1 Sd0] [Sc1 Sc0]
  Exu Exn Eyu Eyn Lx Ly.
cbv zeta.
destruct (exp_sign _ _ Exu) as [Txu1 Txu0]. destruct (exp_sign _ _ Exn) as [Txn1 Txn0].
destruct (exp_sign _ _ Eyu) as [Tyu1 Tyu0]. destruct (exp_sign _ _ Eyn) as [Tyn1 Tyn0].
assert (Fxu : fins (xu0 :: xus)) by exact (proj1 Exu).
assert (Fxn : fins (xn0 :: xns)) by exact (proj1 Exn).
assert (Fyu : fins (yu0 :: yus)) by exact (proj1 Eyu).
assert (Fyn : fins (yn0 :: yns)) by exact (proj1 Eyn).
(* A nonempty operand one of whose heads is <= 0 has its other head >= 0. *)
assert (Dxu : val xn0 <= 0 -> 0 <= val xu0).
{ intros S. specialize (Txn1 S). assert (H := upper_exp_le_head prec emax _ _ Exu). lra. }
assert (Dxn : val xu0 <= 0 -> 0 <= val xn0).
{ intros S. specialize (Txu1 S). assert (H := upper_exp_le_head prec emax _ _ Exn). lra. }
assert (Dyu : val yn0 <= 0 -> 0 <= val yu0).
{ intros S. specialize (Tyn1 S). assert (H := upper_exp_le_head prec emax _ _ Eyu). lra. }
assert (Dyn : val yu0 <= 0 -> 0 <= val yn0).
{ intros S. specialize (Tyu1 S). assert (H := upper_exp_le_head prec emax _ _ Eyn). lra. }
destruct bx, ax, dy, cy; cbn [IeeeUpward4MulWalk.sel_zz andb orb negb] in Z; try discriminate Z;
  cbn [lsel_pu lsel_pn lsel_cu lsel_cn lsel_qu lsel_qn IeeeUpward4MulWalk.sel_sa
       IeeeUpward4MulWalk.sel_sb andb orb negb];
  repeat match goal with
         | K : true = true -> _ |- _ => specialize (K eq_refl)
         | K : false = false -> _ |- _ => specialize (K eq_refl)
         | K : true = false -> _ |- _ => clear K
         | K : false = true -> _ |- _ => clear K
         end;
  repeat match goal with
         | K : val ?a <= 0 -> _, L : val ?a <= 0 |- _ => specialize (K L)
         | K : 0 <= val ?a -> _, L : 0 <= val ?a |- _ => specialize (K L)
         end;
  rewrite ?vk_map_fneg;
  (split; [repeat split; first [assumption | apply fins_map_fneg; assumption]|]);
  (split; [first [left; apply plus_of_k; assumption | right; apply minus_of_k; assumption]|]);
  (split; [first [left; apply plus_of_k; assumption | right; apply minus_of_k; assumption]|]);
  unfold IeeeUpward4Mul.cmax_le, IeeeUpward4Mul.cmin_ge; repeat split; nra.
Qed.

Theorem mul_k_main : forall (k : nat) (XU XN YU YN ZU ZN : list float),
  (3 <= k)%nat -> (IeeeUpwardKMulLane.prec_min_mul k <= prec)%Z ->
  length XU = k -> length XN = k -> length YU = k -> length YN = k ->
  upward_k XU XN -> upward_k YU YN -> mul_parts k XU XN YU YN ZU ZN ->
  let X := in_upward_k XU XN in
  let Y := in_upward_k YU YN in
  length ZU = k /\ length ZN = k /\
  upward_k ZU ZN /\
  (upward_empty_k ZU ZN <-> upward_empty_k XU XN \/ upward_empty_k YU YN) /\
  (forall x y : R, X x -> Y y -> in_upward_k ZU ZN (x * y)) /\
  (upward_bounded_k ZU ZN -> forall z : R, range_2 Rmult X Y z -> Rabs z <= Om).
Proof.
intros k XU XN YU YN ZU ZN Hk Hp LXU LXN LYU LYN CX CY W. cbv zeta.
destruct XU as [|xu0 xus]; [cbn [length] in LXU; lia|].
destruct XN as [|xn0 xns]; [cbn [length] in LXN; lia|].
destruct YU as [|yu0 yus]; [cbn [length] in LYU; lia|].
destruct YN as [|yn0 yns]; [cbn [length] in LYN; lia|].
assert (Hk2 : (2 <= k)%nat) by lia.
unfold mul_parts in W. cbn [hd] in W. cbv zeta in W.
destruct W as [ok [okz [su [sn [Eok [Eokz [Esp [EZU EZN]]]]]]]].
destruct ok; cbv iota in EZU, EZN; subst ZU ZN.
- (* ok: the row's lanes *)
  symmetry in Eok. apply andb_prop in Eok. destruct Eok as [Z Eok].
  apply negb_true_iff in Z. apply negb_true_iff in Eok. apply orb_false_iff in Eok.
  destruct Eok as [Su Sn].
  destruct (lsel_lengths (le0 xu0) (le0 xn0) (le0 yu0) (le0 yn0) _ _ _ _ k LXU LXN LYU LYN)
    as [LPU [LPN [LQU LQN]]].
  destruct (lane_heads k _ _ Hk2 LPU Su) as [Fpu0 Fqu0].
  destruct (lane_heads k _ _ Hk2 LPN Sn) as [Fpn0 Fqn0].
  destruct (heads_sel (le0 xu0) (le0 xn0) (le0 yu0) (le0 yn0) xu0 xn0 yu0 yn0 xus xns yus yns)
    as [H1 [H2 [H3 H4]]].
  rewrite H1 in Fpu0. rewrite H2 in Fpn0. rewrite H3 in Fqu0. rewrite H4 in Fqn0.
  destruct (W4 IeeeUpward4Mul.row_heads (le0 xu0) (le0 xn0) (le0 yu0) (le0 yn0) xu0 xn0 yu0 yn0 Z
              Fpu0 Fqu0 Fpn0 Fqn0) as [Hx [Hy [Hxu [Hxn [Hyu Hyn]]]]].
  destruct (state_exps_k _ _ _ _ CX Hx Hxu Hxn) as [NX [Uxu Uxn]].
  destruct (state_exps_k _ _ _ _ CY Hy Hyu Hyn) as [NY [Uyu Uyn]].
  assert (Fxu := proj1 (upper_exp_finite prec emax _ _ Uxu)).
  assert (Fxn := proj1 (upper_exp_finite prec emax _ _ Uxn)).
  assert (Fyu := proj1 (upper_exp_finite prec emax _ _ Uyu)).
  assert (Fyn := proj1 (upper_exp_finite prec emax _ _ Uyn)).
  destruct (row_ok_k (le0 xu0) (le0 xn0) (le0 yu0) (le0 yn0) xu0 xn0 yu0 yn0 xus xns yus yns Z
              (W4 IeeeUpward4Mul.le0_sgn _ Fxu) (W4 IeeeUpward4Mul.le0_sgn _ Fxn)
              (W4 IeeeUpward4Mul.le0_sgn _ Fyu) (W4 IeeeUpward4Mul.le0_sgn _ Fyn)
              Uxu Uxn Uyu Uyn (nonempty_le_k _ _ _ _ NX Fxu Fxn) (nonempty_le_k _ _ _ _ NY Fyu Fyn))
    as [[FPU [FQU [FPN FQN]]] [Ku [Kn [CU CN]]]].
  destruct (lane_ok k _ _ Hk Hp LPU LQU FPU FQU Ku Su) as [Lu [Gu [_ Vu]]].
  destruct (lane_ok k _ _ Hk Hp LPN LQN FPN FQN Kn Sn) as [Ln [Gn [_ Vn]]].
  split; [exact Lu|]. split; [exact Ln|].
  exact (finish_k _ _ _ _ _ _ _ _ _ _ _ _ NX NY Fxu Fxn Fyu Fyn Gu Gn Vu Vn CU CN).
- destruct okz; cbv iota.
  + (* okz: both operands across 0, the lexmax of k and h *)
    symmetry in Eokz. apply andb_prop in Eokz. destruct Eokz as [Z Eokz].
    apply negb_true_iff in Eokz. apply orb_false_iff in Eokz. destruct Eokz as [Ek Eh].
    apply orb_false_iff in Ek. apply orb_false_iff in Eh.
    destruct Ek as [Sku Skn]. destruct Eh as [Shu Shn].
    destruct (lane_heads k _ _ Hk2 LXN Sku) as [Fxn Fyn].
    destruct (lane_heads k _ _ Hk2 LXU Shu) as [Fxu Fyu].
    cbn [nth] in Fxn, Fyn, Fxu, Fyu.
    unfold IeeeUpward4MulWalk.sel_zz in Z.
    apply andb_prop in Z. destruct Z as [Zx Zy]. apply andb_prop in Zx. apply andb_prop in Zy.
    destruct Zx as [Ax Bx]. destruct Zy as [Cy Dy].
    apply negb_true_iff in Ax. apply negb_true_iff in Bx.
    apply negb_true_iff in Cy. apply negb_true_iff in Dy.
    destruct (state_exps_k _ _ _ _ CX (or_introl Fxu) (or_introl Fxu) (or_introl Fxn))
      as [NX [Uxu Uxn]].
    destruct (state_exps_k _ _ _ _ CY (or_introl Fyu) (or_introl Fyu) (or_introl Fyn))
      as [NY [Uyu Uyn]].
    assert (Pxu := proj2 (W4 IeeeUpward4Mul.le0_sgn _ Fxu) Bx).
    assert (Pxn := proj2 (W4 IeeeUpward4Mul.le0_sgn _ Fxn) Ax).
    assert (Pyu := proj2 (W4 IeeeUpward4Mul.le0_sgn _ Fyu) Dy).
    assert (Pyn := proj2 (W4 IeeeUpward4Mul.le0_sgn _ Fyn) Cy).
    destruct (lane_ok k _ _ Hk Hp LXN LYN (proj1 Uxn) (proj1 Uyn)
                (or_introl (plus_of_k _ _ _ _ Uxn Uyn Pxn Pyn)) Sku) as [Lku [Gku [_ Vku]]].
    destruct (lane_ok k _ _ Hk Hp LXN LYU (proj1 Uxn) (proj1 Uyu)
                (or_introl (plus_of_k _ _ _ _ Uxn Uyu Pxn Pyu)) Skn) as [Lkn [Gkn [_ Vkn]]].
    destruct (lane_ok k _ _ Hk Hp LXU LYU (proj1 Uxu) (proj1 Uyu)
                (or_introl (plus_of_k _ _ _ _ Uxu Uyu Pxu Pyu)) Shu) as [Lhu [Ghu [_ Vhu]]].
    destruct (lane_ok k _ _ Hk Hp LXU LYN (proj1 Uxu) (proj1 Uyn)
                (or_introl (plus_of_k _ _ _ _ Uxu Uyn Pxu Pyn)) Shn) as [Lhn [Ghn [_ Vhn]]].
    set (ku := snd (product_lane (xn0 :: xns) (yn0 :: yns))) in *.
    set (kn := snd (product_lane (xn0 :: xns) (yu0 :: yus))) in *.
    set (hu := snd (product_lane (xu0 :: xus) (yu0 :: yus))) in *.
    set (hn := snd (product_lane (xu0 :: xus) (yn0 :: yns))) in *.
    destruct (lexmax_ok ku hu (eq_trans Lku (eq_sym Lhu)) Gku Ghu) as [Mu [Mu1 Mu2]].
    destruct (lexmax_ok kn hn (eq_trans Lkn (eq_sym Lhn)) Gkn Ghn) as [Mn [Mn1 Mn2]].
    assert (Gmu : upper_exp (lexmax ku hu)) by (destruct Mu as [E|E]; rewrite E; assumption).
    assert (Gmn : upper_exp (lexmax kn hn)) by (destruct Mn as [E|E]; rewrite E; assumption).
    assert (Lmu : length (lexmax ku hu) = k) by (destruct Mu as [E|E]; rewrite E; assumption).
    assert (Lmn : length (lexmax kn hn) = k) by (destruct Mn as [E|E]; rewrite E; assumption).
    assert (Txu := proj2 (exp_sign _ _ Uxu) Pxu). assert (Txn := proj2 (exp_sign _ _ Uxn) Pxn).
    assert (Tyu := proj2 (exp_sign _ _ Uyu) Pyu). assert (Tyn := proj2 (exp_sign _ _ Uyn) Pyn).
    destruct (W4 IeeeUpward4Mul.zz_corners _ _ _ _ _ _ _ _ _ _ Txu Txn Tyu Tyn Vku Vkn Vhu Vhn
                Mu1 Mu2 Mn1 Mn2) as [CU CN].
    split; [exact Lmu|]. split; [exact Lmn|].
    exact (finish_k _ _ _ _ _ _ _ _ _ _ _ _ NX NY Fxu Fxn Fyu Fyn Gmu Gmn
             (Rle_refl _) (Rle_refl _) CU CN).
  + (* the slow path *)
    exact (special_ok k _ _ _ _ _ _ _ _ su sn ltac:(lia) CX CY Esp).
Qed.

(** * The square *)

Definition sqr_parts (k : nat) (XU XN ZU ZN : list float) : Prop :=
  let bz := le0 (hd pzero XU) in let az := le0 (hd pzero XN) in
  let khn := if orb az bz then (if az then XN else XU) else repeat pzero k in
  let PU := lexmax XU XN in
  exists (su sn : list float) (fbig : bool),
  (su, sn) = mul_special_k k (hd pzero XU) (hd pzero XN) (hd pzero XU) (hd pzero XN) /\
  fbig = orb (fst (product_lane PU PU)) (fst (product_lane khn (map fneg khn))) /\
  ZU = (if negb fbig then snd (product_lane PU PU) else su) /\
  ZN = (if negb fbig then snd (product_lane khn (map fneg khn)) else sn).

Lemma upward_sqr_k_parts : forall XU XN,
  let '(ZU, ZN) := upward_sqr_k XU XN in sqr_parts (length XU) XU XN ZU ZN.
Proof.
intros XU XN. unfold UpwardKModel.upward_sqr_k. cbv zeta. rewrite product2_eq. cbv beta iota.
destruct (mul_special_k (length XU) (hd pzero XU) (hd pzero XN) (hd pzero XU) (hd pzero XN))
  as [su sn] eqn:Esp.
cbv beta iota. unfold sqr_parts. cbv zeta.
exists su, sn. eexists. split; [symmetry; exact Esp|]. split; [reflexivity|]. split; reflexivity.
Qed.

(* M's head finite: both heads of x are, a head +infinity being the one the lexmax takes. *)
Lemma sqr_heads_k : forall (xu0 xn0 : float) xus xns,
  (1 <= length xus)%nat -> length xus = length xns ->
  upward_k (xu0 :: xus) (xn0 :: xns) ->
  finite (nth 0 (lexmax (xu0 :: xus) (xn0 :: xns)) pzero) -> finite xu0 /\ finite xn0.
Proof.
intros xu0 xn0 xus xns H1 L C F.
rewrite (lexmax_sel (xu0 :: xus) (xn0 :: xns) ltac:(cbn [length]; lia)) in F.
destruct xus as [|xu1 xus']; [cbn [length] in H1; lia|].
destruct xns as [|xn1 xns']; [cbn [length] in L; lia|].
change (lex_gt (xu0 :: xu1 :: xus') (xn0 :: xn1 :: xns'))
  with (orb (flt xn0 xu0) (andb (feq xu0 xn0) (lex_gt (xu1 :: xus') (xn1 :: xns')))) in F.
destruct C as [E|N].
- exfalso. destruct E as [Nu [Nn _]].
  destruct (orb (flt xn0 xu0) (andb (feq xu0 xn0) (lex_gt (xu1 :: xus') (xn1 :: xns'))));
    cbn [nth] in F;
    [exact (upwardk_nan_not_finite prec emax xu0 Nu F)|exact (upwardk_nan_not_finite prec emax xn0 Nn F)].
- destruct N as [Bu [Bn _]].
  destruct (upward_bound_k_cases prec emax _ _ Bu) as [[Uu _]|[Pu _]];
    destruct (upward_bound_k_cases prec emax _ _ Bn) as [[Un _]|[Pn _]].
  + exact (conj (proj1 (upper_exp_finite prec emax _ _ Uu)) (proj1 (upper_exp_finite prec emax _ _ Un))).
  + exfalso. subst xn0. assert (Fu := proj1 (upper_exp_finite prec emax _ _ Uu)).
    rewrite (W4 IeeeUpward4Sqr.flt_pinf_l xu0), (W4 IeeeUpward4Sqr.feq_fin_pinf _ Fu) in F.
    cbn [andb orb nth] in F. discriminate F.
  + exfalso. subst xu0. assert (Fn := proj1 (upper_exp_finite prec emax _ _ Un)).
    rewrite (W4 IeeeUpward4Sqr.flt_fin_pinf _ Fn) in F. cbn [orb nth] in F. discriminate F.
  + exfalso. subst xu0 xn0.
    destruct (orb (flt (infinity prec emax false) (infinity prec emax false))
                (andb (feq (infinity prec emax false) (infinity prec emax false))
                   (lex_gt (xu1 :: xus') (xn1 :: xns')))); cbn [nth] in F; discriminate F.
Qed.

(* Lane 0: M M is at least every x x. *)
Lemma sqr_u_lane_k : forall (k : nat) (Ml : list float) (VXU VXN : R),
  (3 <= k)%nat -> (IeeeUpwardKMulLane.prec_min_mul k <= prec)%Z -> length Ml = k -> upper_exp Ml ->
  - VXN <= VXU -> VXU <= val_k Ml -> VXN <= val_k Ml ->
  fst (product_lane Ml Ml) = false ->
  length (snd (product_lane Ml Ml)) = k /\ upper_exp (snd (product_lane Ml Ml)) /\
  val_k Ml * val_k Ml <= val_k (snd (product_lane Ml Ml)) /\
  (forall x : R, - VXN <= x <= VXU -> x * x <= val_k Ml * val_k Ml).
Proof.
intros k Ml VXU VXN Hk Hp LM UM Lx M1 M2 Su.
destruct Ml as [|m0 ms]; [destruct UM|].
assert (P0 : 0 <= val m0) by (assert (H := upper_exp_le_head prec emax _ _ UM); lra).
destruct (lane_ok k _ _ Hk Hp LM LM (proj1 UM) (proj1 UM) (or_introl (plus_of_k _ _ _ _ UM UM P0 P0)) Su)
  as [L [G [_ V]]].
split; [exact L|split; [exact G|split; [exact V|]]].
intros x [Hl Hu].
assert (A1 : 0 <= val_k (m0 :: ms) - x) by lra.
assert (A2 : 0 <= val_k (m0 :: ms) + x) by lra.
nra.
Qed.

Lemma zeros_kind : forall m, minus_kind_k (repeat pzero m) (map fneg (repeat pzero m)).
Proof.
induction m as [|m [IH1 IH2]]; [split; constructor|].
cbn [repeat map]. split; constructor; try assumption; cbv beta; rewrite ?fneg_val;
  change (val pzero) with 0; lra.
Qed.

(* Lane 1: minus m (-m) is at most every x x. *)
Lemma sqr_n_lane_k : forall (k : nat) (az bz : bool) (xu0 xn0 : float) (xus xns : list float),
  (3 <= k)%nat -> (IeeeUpwardKMulLane.prec_min_mul k <= prec)%Z ->
  length (xu0 :: xus) = k -> length (xn0 :: xns) = k ->
  sgn az (val xn0) -> sgn bz (val xu0) ->
  upper_exp (xu0 :: xus) -> upper_exp (xn0 :: xns) ->
  let khn := if orb az bz then (if az then xn0 :: xns else xu0 :: xus) else repeat pzero k in
  fst (product_lane khn (map fneg khn)) = false ->
  exists VN : R, length (snd (product_lane khn (map fneg khn))) = k /\
    upper_exp (snd (product_lane khn (map fneg khn))) /\
    VN <= val_k (snd (product_lane khn (map fneg khn))) /\
    (forall x : R, - val_k (xn0 :: xns) <= x <= val_k (xu0 :: xus) -> - VN <= x * x).
Proof.
intros k az bz xu0 xn0 xus xns Hk Hp LU LN [Sa1 Sa0] [Sb1 Sb0] Uxu Uxn. cbv zeta. intros Sn.
destruct (exp_sign _ _ Uxn) as [Tn1 _]. destruct (exp_sign _ _ Uxu) as [Tu1 _].
destruct az; [|destruct bz]; cbn [orb] in Sn |- *.
- (* a >= 0: m is the lower bound negated *)
  specialize (Sa1 eq_refl). specialize (Tn1 Sa1).
  destruct (lane_ok k _ _ Hk Hp LN (eq_trans (length_map _ _) LN) (proj1 Uxn)
              (fins_map_fneg _ (proj1 Uxn)) (or_intror (minus_of_k _ _ _ _ Uxn Uxn Sa1 Sa1)) Sn)
    as [L [G [_ V]]].
  exists (val_k (xn0 :: xns) * val_k (map fneg (xn0 :: xns))).
  split; [exact L|split; [exact G|split; [exact V|]]].
  rewrite vk_map_fneg. intros x [Hl Hu].
  assert (A1 : 0 <= x + val_k (xn0 :: xns)) by lra.
  assert (A2 : 0 <= x - val_k (xn0 :: xns)) by lra.
  nra.
- (* b <= 0: m is the upper bound *)
  specialize (Sb1 eq_refl). specialize (Tu1 Sb1).
  destruct (lane_ok k _ _ Hk Hp LU (eq_trans (length_map _ _) LU) (proj1 Uxu)
              (fins_map_fneg _ (proj1 Uxu)) (or_intror (minus_of_k _ _ _ _ Uxu Uxu Sb1 Sb1)) Sn)
    as [L [G [_ V]]].
  exists (val_k (xu0 :: xus) * val_k (map fneg (xu0 :: xus))).
  split; [exact L|split; [exact G|split; [exact V|]]].
  rewrite vk_map_fneg. intros x [Hl Hu].
  assert (A1 : 0 <= val_k (xu0 :: xus) - x) by lra.
  assert (A2 : 0 <= - val_k (xu0 :: xus) - x) by lra.
  nra.
- (* 0 is inside x: m is 0 *)
  destruct (lane_ok k _ _ Hk Hp (repeat_length _ _) (eq_trans (length_map _ _) (repeat_length _ _))
              (zeros_fin k) (fins_map_fneg _ (zeros_fin k)) (or_intror (zeros_kind k)) Sn)
    as [L [G [_ V]]].
  exists (val_k (repeat pzero k) * val_k (map fneg (repeat pzero k))).
  split; [exact L|split; [exact G|split; [exact V|]]].
  rewrite vk_map_fneg, vk_zeros. intros x _. nra.
Qed.

Theorem sqr_k_main : forall (k : nat) (XU XN ZU ZN : list float),
  (3 <= k)%nat -> (IeeeUpwardKMulLane.prec_min_mul k <= prec)%Z ->
  length XU = k -> length XN = k -> upward_k XU XN -> sqr_parts k XU XN ZU ZN ->
  let X := in_upward_k XU XN in
  length ZU = k /\ length ZN = k /\
  upward_k ZU ZN /\
  (upward_empty_k ZU ZN <-> upward_empty_k XU XN) /\
  (forall x : R, X x -> in_upward_k ZU ZN (x * x)) /\
  (upward_bounded_k ZU ZN -> forall z : R, range_1 (fun x : R => x * x) X z -> Rabs z <= Om).
Proof.
intros k XU XN ZU ZN Hk Hp LXU LXN CX W. cbv zeta.
destruct XU as [|xu0 xus]; [cbn [length] in LXU; lia|].
destruct XN as [|xn0 xns]; [cbn [length] in LXN; lia|].
assert (Hk2 : (2 <= k)%nat) by lia.
unfold sqr_parts in W. cbn [hd] in W. cbv zeta in W.
destruct W as [su [sn [fbig [Esp [Ebig [EZU EZN]]]]]].
destruct fbig; cbn [negb] in EZU, EZN; subst ZU ZN.
- (* the slow path *)
  destruct (special_ok k _ _ _ _ _ _ _ _ su sn ltac:(lia) CX CX Esp) as [L1 [L2 [I1 [I2 [I3 I5]]]]].
  split; [exact L1|]. split; [exact L2|]. split; [exact I1|]. split; [tauto|]. split.
  + intros x Hx. exact (I3 x x Hx Hx).
  + intros B z [x [Hx E]]. apply (I5 B z). exists x, x. split; [exact Hx|split; [exact Hx|exact E]].
- (* the two lanes *)
  symmetry in Ebig. apply orb_false_iff in Ebig. destruct Ebig as [Su Sn].
  assert (LPU : length (lexmax (xu0 :: xus) (xn0 :: xns)) = k).
  { rewrite (lexmax_sel _ _ (eq_trans LXU (eq_sym LXN))).
    destruct (lex_gt (xu0 :: xus) (xn0 :: xns)); assumption. }
  destruct (lane_heads k _ _ Hk2 LPU Su) as [Fm0 _].
  destruct (sqr_heads_k xu0 xn0 xus xns ltac:(cbn [length] in LXU; lia)
              ltac:(cbn [length] in LXU, LXN; lia) CX Fm0) as [Fxu Fxn].
  destruct (state_exps_k _ _ _ _ CX (or_introl Fxu) (or_introl Fxu) (or_introl Fxn))
    as [NX [Uxu Uxn]].
  assert (Lx := nonempty_le_k _ _ _ _ NX Fxu Fxn).
  destruct (lexmax_ok _ _ (eq_trans LXU (eq_sym LXN)) Uxu Uxn) as [Mx [M1 M2]].
  assert (Um : upper_exp (lexmax (xu0 :: xus) (xn0 :: xns)))
    by (destruct Mx as [E|E]; rewrite E; assumption).
  destruct (sqr_u_lane_k k _ (val_k (xu0 :: xus)) (val_k (xn0 :: xns)) Hk Hp LPU Um Lx M1 M2 Su)
    as [Lu [Gu [Vu Cu]]].
  destruct (sqr_n_lane_k k (le0 xn0) (le0 xu0) xu0 xn0 xus xns Hk Hp LXU LXN
              (W4 IeeeUpward4Mul.le0_sgn _ Fxn) (W4 IeeeUpward4Mul.le0_sgn _ Fxu) Uxu Uxn Sn)
    as [VN [Ln [Gn [Vn Cn]]]].
  split; [exact Lu|]. split; [exact Ln|].
  apply (unary_finish_k (fun x : R => x * x) _ _ _ _ _ _ _ VN NX Gu Gn Vu Vn).
  intros x Hx. destruct (members_between_k _ _ _ _ Fxu Fxn x Hx) as [Hl Hu].
  split; [exact (Cn x (conj Hl Hu))|exact (Cu x (conj Hl Hu))].
Qed.

(** * The product by a number *)

Definition num_parts (k : nat) (XU XN : list float) (t : float) (ZU ZN : list float) : Prop :=
  let b := flt t pzero in
  let PU := if b then XN else XU in let PN := if b then XU else XN in
  let Q := fabs t :: repeat pzero (Nat.pred k) in
  let ft := flt (fabs t) fpinf in
  let tu := if ft then t else fpinf in
  let tn := if ft then (if feq t pzero then pzero else fneg t) else fpinf in
  exists (su sn : list float) (fbig : bool),
  (su, sn) = mul_special_k k (hd pzero XU) (hd pzero XN) tu tn /\
  fbig = orb (fst (product_lane PU Q)) (fst (product_lane PN Q)) /\
  ZU = (if negb fbig then snd (product_lane PU Q) else su) /\
  ZN = (if negb fbig then snd (product_lane PN Q) else sn).

Lemma upward_mul_num_k_parts : forall XU XN t,
  let '(ZU, ZN) := upward_mul_num_k XU XN t in num_parts (length XU) XU XN t ZU ZN.
Proof.
intros XU XN t. unfold UpwardKModel.upward_mul_num_k. cbv zeta. rewrite product2_eq. cbv beta iota.
destruct (mul_special_k (length XU) (hd pzero XU) (hd pzero XN)
            (if flt (fabs t) fpinf then t else fpinf)
            (if flt (fabs t) fpinf then (if feq t pzero then pzero else fneg t) else fpinf))
  as [su sn] eqn:Esp.
cbv beta iota. unfold num_parts. cbv zeta.
exists su, sn. eexists. split; [symmetry; exact Esp|]. split; [reflexivity|]. split; reflexivity.
Qed.

(* The number t of the slow path padded as the description does it: (t, +0, ...) and (-t, +0, ...)
   for a finite t (+0 for -t when t is a zero), (+inf, +0, ...) twice, the whole line, otherwise. *)
Lemma number_state_k :
  forall (m : nat) (t : float),
  let tu := if flt (fabs t) fpinf then t else fpinf in
  let tn := if flt (fabs t) fpinf then (if feq t pzero then pzero else fneg t) else fpinf in
  upward_nonempty_k (tu :: repeat pzero m) (tn :: repeat pzero m) /\
  (forall s : R, in_number_1 t s -> in_upward_k (tu :: repeat pzero m) (tn :: repeat pzero m) s).
Proof.
intros m t tu tn. unfold tu, tn. clear tu tn.
assert (Zs := zeros_zero m).
rewrite (IeeeOps.lt_abs_pinf prec emax nan_abs t).
destruct (is_finite prec emax t) eqn:Ft.
- (* [t, t] *)
  set (mt := if feq t pzero then pzero else fneg t).
  assert (Vt : xv t = XFin (val t)) by exact (upward_xval_finite prec emax t Ft).
  assert (Vm : xv mt = XFin (- val t)).
  { unfold mt. rewrite (eq_xval prec emax), Vt.
    change (xv pzero) with (XFin 0). cbn [xeq].
    destruct (Req_bool_spec (val t) 0) as [E|E].
    - change (xv pzero) with (XFin 0). rewrite E. f_equal. ring.
    - rewrite (xval_neg prec emax nan_opp), Vt. reflexivity. }
  destruct (upward_xval_real prec emax mt _ Vm) as [Fm _].
  assert (Em : val mt = - val t).
  { rewrite (upward_xval_finite prec emax mt Fm) in Vm. injection Vm as E. exact E. }
  assert (Bt : upward_bound_k (t :: repeat pzero m))
    by (left; exact (upper_exp_zeros prec emax t _ Ft Zs)).
  assert (Bm : upward_bound_k (mt :: repeat pzero m))
    by (left; exact (upper_exp_zeros prec emax mt _ Fm Zs)).
  assert (Xt : xval_k (t :: repeat pzero m) = XFin (val t)).
  { rewrite (xval_k_fin prec emax _ _ Ft). f_equal. rewrite (val_k_cons prec emax), vk_zeros. ring. }
  assert (Xm : xopp (xval_k (mt :: repeat pzero m)) = XFin (val t)).
  { rewrite (xval_k_fin prec emax _ _ Fm). cbn [xopp]. f_equal.
    rewrite (val_k_cons prec emax), vk_zeros, Em. ring. }
  split.
  + split; [exact Bt|split; [exact Bm|]]. rewrite Xt, Xm.
    split; [cbn; apply Rle_bool_true; apply Rle_refl|split; reflexivity].
  + intros s K. rewrite (K Ft). unfold in_upward_k, xmember. rewrite Xt, Xm.
    split; cbn; apply Rle_bool_true; apply Rle_refl.
- (* the whole line *)
  assert (Bi : upward_bound_k (fpinf :: repeat pzero m)) by exact (upward_bound_k_inf prec emax _ Zs).
  assert (Xi : xval_k (fpinf :: repeat pzero m) = XInf false) by reflexivity.
  split.
  + split; [exact Bi|split; [exact Bi|]]. rewrite Xi.
    split; [reflexivity|split; reflexivity].
  + intros s _. unfold in_upward_k, xmember. rewrite Xi. split; reflexivity.
Qed.

Lemma zeros_ratio : forall m prev, 0 <= prev -> ratio_tail prev (repeat pzero m).
Proof.
induction m as [|m IH]; intros prev P; [exact I|].
cbn [repeat IeeeUpwardKMulLane.ratio_tail]. change (val pzero) with 0. rewrite Rabs_R0.
split; [lra|split; [|apply IH; lra]].
assert (R := bpow_gt_0 radix2 (1 - prec)). nra.
Qed.

Lemma zeros_nonneg : forall m, Forall (fun a => 0 <= val a) (repeat pzero m).
Proof.
induction m as [|m IH]; [constructor|constructor; [cbv beta; change (val pzero) with 0; lra|exact IH]].
Qed.

Lemma vk_num : forall (t : float) m, val_k (fabs t :: repeat pzero m) = Rabs (val t).
Proof.
intros t m. rewrite (val_k_cons prec emax), vk_zeros.
assert (V : val (fabs t) = Rabs (val t)) by exact (IeeeOps.abs_val prec emax nan_abs t). lra.
Qed.

(* A bound of x by (|t|, +0, ..., +0): of the first kind or of the second. *)
Lemma num_kind : forall (p0 : float) ps (t : float) (m : nat), upper_exp (p0 :: ps) ->
  plus_kind_k (p0 :: ps) (fabs t :: repeat pzero m) \/
  minus_kind_k (p0 :: ps) (fabs t :: repeat pzero m).
Proof.
intros p0 ps t m U.
assert (Pt : 0 <= val (fabs t)).
{ assert (V : val (fabs t) = Rabs (val t)) by exact (IeeeOps.abs_val prec emax nan_abs t).
  rewrite V. apply Rabs_pos. }
destruct (Rle_or_lt 0 (val p0)) as [P|N].
- left. destruct (exp_tail p0 ps U) as [Rp _]. rewrite (Rabs_pos_eq _ P) in Rp.
  unfold IeeeUpwardKMulLane.plus_kind_k. split; [exact P|split; [exact Pt|split; [exact Rp|]]].
  exact (zeros_ratio m _ Pt).
- right. destruct (exp_tail p0 ps U) as [_ Np]. split.
  + constructor; [cbv beta; lra|exact Np].
  + constructor; [exact Pt|exact (zeros_nonneg m)].
Qed.

Theorem num_k_main : forall (k : nat) (XU XN : list float) (t : float) (ZU ZN : list float),
  (3 <= k)%nat -> (IeeeUpwardKMulLane.prec_min_mul k <= prec)%Z ->
  length XU = k -> length XN = k -> upward_k XU XN -> num_parts k XU XN t ZU ZN ->
  let X := in_upward_k XU XN in
  let T := in_number_1 t in
  length ZU = k /\ length ZN = k /\
  upward_k ZU ZN /\
  (upward_empty_k ZU ZN <-> upward_empty_k XU XN) /\
  (forall x t' : R, X x -> T t' -> in_upward_k ZU ZN (x * t')) /\
  (upward_bounded_k ZU ZN -> forall z : R, range_2 Rmult X T z -> Rabs z <= Om).
Proof.
intros k XU XN t ZU ZN Hk Hp LXU LXN CX W. cbv zeta.
destruct XU as [|xu0 xus]; [cbn [length] in LXU; lia|].
destruct XN as [|xn0 xns]; [cbn [length] in LXN; lia|].
assert (Hk2 : (2 <= k)%nat) by lia.
unfold num_parts in W. cbn [hd] in W. cbv zeta in W.
destruct W as [su [sn [fbig [Esp [Ebig [EZU EZN]]]]]].
assert (LQ : length (fabs t :: repeat pzero (Nat.pred k)) = k)
  by (cbn [length]; rewrite repeat_length; lia).
assert (FQ0 : forall F : finite (fabs t), fins (fabs t :: repeat pzero (Nat.pred k)))
  by (intros F; constructor; [exact F|exact (zeros_fin _)]).
destruct fbig; cbn [negb] in EZU, EZN; subst ZU ZN.
- (* the slow path *)
  pose proof (number_state_k (Nat.pred k) t) as NS. cbv zeta in NS. destruct NS as [NT MT].
  destruct (special_ok k _ _ _ _ _ _ _ _ su sn ltac:(lia) CX (or_intror NT) Esp)
    as [L1 [L2 [I1 [I2 [I3 I5]]]]].
  split; [exact L1|]. split; [exact L2|]. split; [exact I1|]. split; [|split].
  + split; intros H.
    * destruct (proj1 I2 H) as [H'|H']; [exact H'|].
      exfalso. exact (upward_empty_not_nonempty_k prec emax _ _ _ _ H' NT).
    * apply I2. left. exact H.
  + intros x t' Hx Ht. exact (I3 x t' Hx (MT t' Ht)).
  + intros B z [x [t' [Hx [Ht E]]]]. apply (I5 B z).
    exists x, t'. split; [exact Hx|split; [exact (MT t' Ht)|exact E]].
- (* the two lanes *)
  symmetry in Ebig. apply orb_false_iff in Ebig. destruct Ebig as [Su Sn].
  assert (LPU : length (if flt t pzero then xn0 :: xns else xu0 :: xus) = k)
    by (destruct (flt t pzero); assumption).
  assert (LPN : length (if flt t pzero then xu0 :: xus else xn0 :: xns) = k)
    by (destruct (flt t pzero); assumption).
  destruct (lane_heads k _ _ Hk2 LPU Su) as [Fpu Fta].
  destruct (lane_heads k _ _ Hk2 LPN Sn) as [Fpn _].
  cbn [nth] in Fta.
  assert (Ft : finite t).
  { unfold finite in Fta |- *. rewrite (IeeeOps.abs_finite prec emax nan_abs) in Fta. exact Fta. }
  assert (FQ := FQ0 Fta).
  assert (Fx : finite xu0 /\ finite xn0)
    by (revert Fpu Fpn; destruct (flt t pzero); cbn [nth]; intros Fpu Fpn; split; assumption).
  destruct Fx as [Fxu Fxn].
  destruct (state_exps_k _ _ _ _ CX (or_introl Fxu) (or_introl Fxu) (or_introl Fxn))
    as [NX [Uxu Uxn]].
  assert (Lx := nonempty_le_k _ _ _ _ NX Fxu Fxn).
  destruct (N4 IeeeUpward4MulNum.num_sign t Ft) as [Sneg Spos].
  assert (NT : exists t0 : R, in_number_1 t t0) by exact (ex_intro _ (val t) (fun _ => eq_refl)).
  revert Su Sn LPU LPN Sneg Spos. destruct (flt t pzero); intros Su Sn LPU LPN Sneg Spos.
  + (* t < 0: lane 0 multiplies the lower bound, lane 1 the upper one *)
    specialize (Sneg eq_refl).
    destruct (lane_ok k _ _ Hk Hp LXN LQ (proj1 Uxn) FQ (num_kind _ _ t _ Uxn) Su) as [L1 [G1 [_ V1]]].
    destruct (lane_ok k _ _ Hk Hp LXU LQ (proj1 Uxu) FQ (num_kind _ _ t _ Uxu) Sn) as [L2 [G2 [_ V2]]].
    rewrite vk_num in V1, V2.
    split; [exact L1|]. split; [exact L2|].
    apply (num_finish_k _ _ _ _ _ _ (in_number_1 t) _ _ NX NT G1 G2 V1 V2).
    intros x t' Hx Ht. rewrite (Ht Ft).
    destruct (members_between_k _ _ _ _ Fxu Fxn x Hx) as [Hl Hu].
    rewrite (Rabs_left _ Sneg). split; nra.
  + (* t >= 0 *)
    specialize (Spos eq_refl).
    destruct (lane_ok k _ _ Hk Hp LXU LQ (proj1 Uxu) FQ (num_kind _ _ t _ Uxu) Su) as [L1 [G1 [_ V1]]].
    destruct (lane_ok k _ _ Hk Hp LXN LQ (proj1 Uxn) FQ (num_kind _ _ t _ Uxn) Sn) as [L2 [G2 [_ V2]]].
    rewrite vk_num in V1, V2.
    split; [exact L1|]. split; [exact L2|].
    apply (num_finish_k _ _ _ _ _ _ (in_number_1 t) _ _ NX NT G1 G2 V1 V2).
    intros x t' Hx Ht. rewrite (Ht Ft).
    destruct (members_between_k _ _ _ _ Fxu Fxn x Hx) as [Hl Hu].
    rewrite (Rabs_pos_eq _ Spos). split; nra.
Qed.

End Kernel.

(** * The theorems of the statements *)

Theorem upward_mul_k_correct : upward_mul_k_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const min_nl max_nl
  Hmin Hmax le0 Hle0 k XU XN YU YN Hk Hpm LXU LXN LYU LYN CX CY.
generalize (upward_mul_k_parts prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const
              min_nl max_nl Hmin Hmax le0 Hle0 XU XN YU YN).
destruct (UpwardKModel.upward_mul_k prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const
            min_nl max_nl le0 XU XN YU YN) as [ZU ZN].
intros W. rewrite LXU in W.
exact (mul_k_main prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const min_nl max_nl
         Hmin Hmax le0 Hle0 k XU XN YU YN ZU ZN Hk
         (IeeeUpwardKMulLane.prec_min_mul_of prec k Hk Hpm) LXU LXN LYU LYN CX CY W).
Qed.

Theorem upward_sqr_k_correct : upward_sqr_k_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const min_nl max_nl
  Hmin Hmax le0 Hle0 k XU XN Hk Hpm LXU LXN CX.
generalize (upward_sqr_k_parts prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const
              min_nl max_nl Hmin Hmax le0 Hle0 XU XN).
destruct (UpwardKModel.upward_sqr_k prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const
            min_nl max_nl le0 XU XN) as [ZU ZN].
intros W. rewrite LXU in W.
exact (sqr_k_main prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const min_nl max_nl
         Hmin Hmax le0 Hle0 k XU XN ZU ZN Hk
         (IeeeUpwardKMulLane.prec_min_mul_of prec k Hk Hpm) LXU LXN CX W).
Qed.

(* The product by a number has no sign test of its own: the helpers above are taken with the IEEE
   comparison with +0 (as IeeeUpward4MulNum.v does). *)
Theorem upward_mul_num_k_correct : upward_mul_num_k_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const min_nl max_nl
  Hmin Hmax k XU XN t Hk Hpm LXU LXN CX.
generalize (upward_mul_num_k_parts prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs
              nan_const min_nl max_nl Hmin Hmax (IeeeUpwardOperations.le0_cmp prec emax)
              (IeeeUpwardBits.le0_cmp_ok prec emax) XU XN t).
destruct (UpwardKModel.upward_mul_num_k prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs
            nan_const min_nl max_nl XU XN t) as [ZU ZN].
intros W. rewrite LXU in W.
exact (num_k_main prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const min_nl max_nl
         Hmin Hmax (IeeeUpwardOperations.le0_cmp prec emax) (IeeeUpwardBits.le0_cmp_ok prec emax)
         k XU XN t ZU ZN Hk
         (IeeeUpwardKMulLane.prec_min_mul_of prec k Hk Hpm) LXU LXN CX W).
Qed.
