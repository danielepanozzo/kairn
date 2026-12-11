(* The network of one lane of the product of k limbs, in the IEEE model, for EVERY k >= 3
   (docs/developer/design/upward-k.md, "Every number of limbs"): UpwardKModel.mul_k_lead from the
   leading product to the renormalization, by induction on the lists, on finite operands whose
   products satisfy the bounds below.

   The argument is the four-limb one (proofs/theories/IeeeUpward4MulLane.v): every block moves the
   total up and keeps its later values at most 0, so the result is above P Q; and an operation
   rounded upward is finite when its exact value is at most Omega. What is new is how the
   positive values are bounded for any k. A lane's products p_i q_j are at most 0 when i or j is
   0 (the products of a head by a later limb), and at most 2 w for i, j >= 1, where
       w = 2^(1-p) U,  U = 2^(emax - p)
   (IeeeUpwardKMulLane.v derives both from the kinds of lanes: |p_i| <= 2^(1-p) p_0, |q_j| <= 2^(1-p) q_0
   and p_0 q_0 <= Omega). Every positive value of the network is then at most n w for a natural
   number n, the count of such products that flow into it times 2: an operation whose exact
   value is at most n w + n' w rounds up to at most (n + n') w, because (n + n') w is a number
   of the format (an integer below 2^p times a power of 2 at least the smallest subnormal), so
   the rounding upward adds nothing. All the positive values meet in the value v that the head
   line adds to the leading product: v <= 2 (k - 1)^2 w, the (k - 1)^2 products of two later
   limbs counted once each (UpwardKMulSums.v). Where 4 (k - 1)^2 <= 2^p, that is at most U, so the
   head line p + v is at most Omega as soon as p <= Omega - U, which the test of the leading
   product gives (IeeeUpwardKMulLane.v).

   The precision condition 4 (k - 1)^2 <= 2^p is the only place where k enters: p >= 4 at k = 3,
   6 at k = 4, 8 at k = 8; float's 24 bits allow k up to 2049.

   The blocks: ts_from_ok, ts3_from_ok (the products of two later limbs of a level, by two_sum or
   two_sum3_any), level_ok, levels_ok (the levels 1 .. k - 2, by induction), chain_ok (the fma
   chain of the levels k - 1 .. 2 k - 2), vsum_m_ok and renorm_mul_ok (the renormalization), and
   mul_k_lead_ok, the lane: a list of k limbs, finite, its later limbs at most 0, its last pair
   normalized, of sum at least P Q. *)
From Stdlib Require Import Reals ZArith List Bool Lia Lra.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeExt IeeeDirected IeeeInterval1 IeeeIntervalVocabulary.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import IeeeUpwardMax IeeeUpwardOps.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeUpwardOps2 Upward2RealSum.
From Kairn Require IeeeUpward4SumSteps IeeeUpward4MulSteps.
From Kairn.Gen Require UpwardKModel.
From Kairn Require IeeeUpwardKSumNet.
From Kairn Require Import UpwardKMulSums.
Import ListNotations.
Open Scope R_scope.

Section MulLane.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus nan_mult : float -> float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_opp nan_abs : float -> nan_of.
Variable min_nl max_nl : float -> float -> float.
Hypothesis min_ok : IeeeUpwardOperations.min_nl_ok prec emax min_nl.
Hypothesis max_ok : IeeeUpwardOperations.max_nl_ok prec emax max_nl.
Local Set Default Proof Using "All".

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation Om := (omega prec emax).
Notation U := (bpow radix2 (emax - prec)).
Notation add_ru := (IeeeUpwardOperations.add_ru prec emax nan_plus).
Notation sub_ru := (IeeeUpwardOperations.sub_ru prec emax nan_minus).
Notation mul_ru := (IeeeUpwardOperations.mul_ru prec emax nan_mult).
Notation fma_ru := (IeeeUpwardOperations.fma_ru prec emax nan_fma).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation fle := (IeeeOperations.le prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).

(* The unit of the positive values of a lane: uw = 2^(1-p) U. *)
Notation uw := (bpow radix2 (emax - prec + (1 - prec))).

Local Notation two_sum := (UpwardKModel.two_sum prec emax nan_plus nan_minus min_nl).
Local Notation two_sum_nonpos := (UpwardKModel.two_sum_nonpos prec emax nan_plus nan_minus min_nl max_nl).
Local Notation fast_two_sum := (UpwardKModel.fast_two_sum prec emax nan_plus nan_minus).
Local Notation rusum_from := (UpwardKModel.rusum_from prec emax nan_plus).
Local Notation rusum_left := (UpwardKModel.rusum_left prec emax nan_plus).
Local Notation tsn_from := (UpwardKModel.tsn_from prec emax nan_plus nan_minus min_nl max_nl).
Local Notation renorm := (UpwardKModel.renorm prec emax nan_plus nan_minus min_nl max_nl).
Local Notation two_sum3_any := (UpwardKModel.two_sum3_any prec emax nan_plus nan_minus nan_abs).
Local Notation ts_from := (UpwardKModel.ts_from prec emax nan_plus nan_minus min_nl).
Local Notation ts3_from := (UpwardKModel.ts3_from prec emax nan_plus nan_minus nan_abs).
Local Notation vsum_m := (UpwardKModel.vsum_m prec emax nan_plus nan_minus nan_abs min_nl).
Local Notation renorm_mul := (UpwardKModel.renorm_mul prec emax nan_plus nan_minus nan_abs min_nl max_nl).
Local Notation mterm := (UpwardKModel.mterm prec emax nan_mult).
Local Notation eterm := (UpwardKModel.eterm prec emax nan_mult nan_fma nan_opp).
Local Notation lerrs := (UpwardKModel.lerrs prec emax nan_mult nan_fma nan_opp).
Local Notation level :=
  (UpwardKModel.level prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl).
Local Notation levels :=
  (UpwardKModel.levels prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl).
Local Notation chain := (UpwardKModel.chain prec emax nan_mult nan_fma).
Local Notation mul_k_lead :=
  (UpwardKModel.mul_k_lead prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl).

Local Notation fins := (IeeeUpwardKSumNet.fins prec emax).
Local Notation nps := (IeeeUpwardKSumNet.nps prec emax).
Local Notation last_ok := (IeeeUpwardKSumNet.last_ok prec emax).
Local Notation G x := (x prec emax _ _ nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok)
  (only parsing).
Local Notation M x :=
  (x prec emax _ _ nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl min_ok max_ok)
  (only parsing).

(** * The unit and the format *)

Lemma uw_eq : uw = bpow radix2 (1 - prec) * U.
Proof. rewrite <- bpow_plus. f_equal. ring. Qed.

Lemma uw_nonneg : forall c : nat, 0 <= INR c * uw.
Proof. intros c. apply Rmult_le_pos; [apply pos_INR|apply bpow_ge_0]. Qed.

Lemma uw_U : forall c : nat, 2 * INR c <= bpow radix2 prec -> INR c * uw <= U.
Proof.
intros c H. rewrite uw_eq.
assert (E : bpow radix2 (1 - prec) * bpow radix2 prec = 2).
{ rewrite <- bpow_plus. replace (1 - prec + prec)%Z with 1%Z by ring. reflexivity. }
assert (Pp := bpow_gt_0 radix2 prec). assert (Up := bpow_gt_0 radix2 (emax - prec)).
assert (L : INR c * bpow radix2 (1 - prec) <= 1).
{ apply Rmult_le_reg_r with (bpow radix2 prec); [exact Pp|].
  rewrite Rmult_assoc, E. lra. }
nra.
Qed.

Lemma uw_fmt : forall c : nat, 2 * INR c <= bpow radix2 prec -> format (INR c * uw).
Proof.
intros c H. apply generic_format_FLT.
exists (Float radix2 (Z.of_nat c) (emax - prec + (1 - prec))).
- unfold F2R. cbn [Fnum Fexp]. rewrite INR_IZR_INZ. reflexivity.
- cbn [Fnum]. assert (Hp : (0 < prec)%Z) by exact prec_gt_0_.
  rewrite Z.abs_eq by lia. apply lt_IZR. rewrite IZR_Zpower by lia.
  rewrite <- INR_IZR_INZ. assert (Pp := bpow_gt_0 radix2 prec). assert (Pc := pos_INR c). lra.
- cbn [Fexp]. assert (He : (prec < emax)%Z) by exact prec_lt_emax_.
  assert (Hp : (0 < prec)%Z) by exact prec_gt_0_. lia.
Qed.

(** * Lists *)

Lemma fin_nth : forall (l : list float) i, Forall (fun a => finite a) l -> finite (nth i l pzero).
Proof.
intros l i H. destruct (Nat.lt_ge_cases i (length l)) as [L|L].
- rewrite Forall_forall in H. apply H. apply nth_In. exact L.
- rewrite nth_overflow by exact L. reflexivity.
Qed.

Lemma val_nth_over : forall (l : list float) i, (length l <= i)%nat -> val (nth i l pzero) = 0.
Proof. intros l i H. rewrite nth_overflow by exact H. reflexivity. Qed.

Lemma vk_map : forall (f : nat -> float) l, val_k (map f l) = rsum (fun i => val (f i)) l.
Proof.
intros f l. induction l as [|i l IH]; [reflexivity|].
cbn [map]. rewrite (G IeeeUpwardKSumNet.vk_cons), IH, rsum_cons. reflexivity.
Qed.

Lemma vk_seq : forall l : list float, val_k l = rsum (fun i => val (nth i l pzero)) (seq 0 (length l)).
Proof.
induction l as [|x l IH]; [reflexivity|].
cbn [length]. rewrite (G IeeeUpwardKSumNet.vk_cons), IH. cbn [seq].
rewrite rsum_cons, rsum_seq_shift. reflexivity.
Qed.

Lemma hd_tl_ok : forall L : list float, fins L -> nps L ->
  finite (hd pzero L) /\ val (hd pzero L) <= 0 /\ fins (tl L) /\ nps (tl L) /\
  val_k L = val (hd pzero L) + val_k (tl L).
Proof.
intros [|x L] F N; cbn [hd tl].
- rewrite (G IeeeUpwardKSumNet.vk_nil), (G IeeeUpwardKSumNet.pzero_val).
  split; [exact (G IeeeUpwardKSumNet.pzero_fin)|]. split; [lra|]. split; [constructor|]. split; [constructor|]. ring.
- inversion F; subst. inversion N; subst. rewrite (G IeeeUpwardKSumNet.vk_cons).
  repeat split; try assumption.
Qed.

(** * two_sum3_any *)

Lemma ts3_ok : forall a b s y k3 : float, two_sum3_any a b = (s, y, k3) ->
  finite a -> finite b -> val a + val b <= Om ->
  finite s /\ finite y /\ finite k3 /\ val y <= 0 /\ val k3 <= 0 /\
  val a + val b <= val s + val y + val k3 /\
  (forall h : R, format h -> - Om <= h -> val a + val b <= h -> val s <= h).
Proof.
intros a b s y k3 E Fa Fb K.
unfold UpwardKModel.two_sum3_any, UpwardKModel.two_sum3, UpwardKModel.fast_two_sum in E.
cbv beta zeta iota in E. injection E as <- <- <-.
exact (M IeeeUpward4MulSteps.tsa_block a b (fle (fabs b) (fabs a)) _ _ _ _ _ _ _
         eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Fa Fb K).
Qed.

(** * The blocks with positive values, below a cap C w *)

Section Cap.
Variable C : nat.
Hypothesis HC : 2 * INR C <= bpow radix2 prec.
Hypothesis Hp2 : (2 <= prec)%Z.

Lemma U_Om : U <= Om.
Proof.
assert (H := IeeeUpward4MulSteps.U_le_Om prec emax Hp2).
assert (P := bpow_gt_0 radix2 (emax - prec)). lra.
Qed.

Lemma cap_U : forall c : nat, (c <= C)%nat -> INR c * uw <= U.
Proof. intros c H. apply uw_U. apply le_INR in H. lra. Qed.

Lemma cap_fmt : forall c : nat, (c <= C)%nat -> format (INR c * uw).
Proof. intros c H. apply uw_fmt. apply le_INR in H. lra. Qed.

Lemma cap_Om : forall c : nat, (c <= C)%nat -> INR c * uw <= Om.
Proof. intros c H. generalize (cap_U c H) U_Om. lra. Qed.

(* One addition rounded upward of two values at most ca w and cb w: at most (ca + cb) w. *)
Lemma uadd_c : forall (z a b : float) (ca cb : nat), z = add_ru a b -> finite a -> finite b ->
  val a <= INR ca * uw -> val b <= INR cb * uw -> (ca + cb <= C)%nat ->
  finite z /\ val a + val b <= val z /\ val z <= INR (ca + cb) * uw.
Proof.
intros z a b ca cb Ez Fa Fb Ha Hb Hc.
assert (K : val a + val b <= INR (ca + cb) * uw) by (rewrite plus_INR; lra).
assert (K2 := cap_Om _ Hc). assert (Op := G IeeeUpward4SumSteps.Om_pos).
assert (P := uw_nonneg (ca + cb)).
destruct (G IeeeUpward4SumSteps.uadd z a b Ez Fa Fb ltac:(lra)) as [Fz [Lz [Gz _]]].
split; [exact Fz|]. split; [exact Lz|]. apply Gz; [apply cap_fmt; exact Hc|lra|exact K].
Qed.

Lemma ts_from_ok : forall (l : list float) (acc r : float) (es : list float) (ca cb : nat),
  ts_from acc l = (r, es) -> finite acc -> val acc <= INR ca * uw ->
  Forall (fun t => finite t /\ val t <= INR cb * uw) l -> (ca + length l * cb <= C)%nat ->
  finite r /\ val r <= INR (ca + length l * cb) * uw /\ fins es /\ nps es /\
  val acc + val_k l <= val r + val_k es.
Proof.
induction l as [|t l IH]; intros acc r es ca cb E Fa Ha Hl Hc.
- cbn [UpwardKModel.ts_from] in E. injection E as <- <-. cbn [length] in *.
  replace (ca + 0 * cb)%nat with ca by lia. rewrite (G IeeeUpwardKSumNet.vk_nil).
  split; [exact Fa|]. split; [exact Ha|]. split; [constructor|]. split; [constructor|]. lra.
- inversion Hl as [|? ? [Ft Ht] Hl']; subst. cbn [UpwardKModel.ts_from] in E.
  destruct (two_sum acc t) as [a e] eqn:E1.
  destruct (ts_from a l) as [r' es'] eqn:E2. injection E as <- <-.
  cbn [length] in Hc |- *. rewrite Nat.mul_succ_l in Hc |- *.
  assert (Hc1 : (ca + cb <= C)%nat) by lia.
  assert (K : val acc + val t <= INR (ca + cb) * uw) by (rewrite plus_INR; lra).
  assert (K2 := cap_Om (ca + cb) Hc1).
  destruct (G IeeeUpwardKSumNet.ts_ok acc t a e E1 Fa Ft ltac:(lra)) as [Fa' [Fe [Ne [L [_ [_ [_ Ea]]]]]]].
  destruct (uadd_c a acc t ca cb Ea Fa Ft Ha Ht Hc1) as [_ [_ Ha']].
  destruct (IH a r' es' (ca + cb)%nat cb E2 Fa' Ha' Hl' ltac:(lia)) as [Fr [Hr [Fes [Nes Ls]]]].
  replace (ca + (length l * cb + cb))%nat with (ca + cb + length l * cb)%nat by lia.
  rewrite !(G IeeeUpwardKSumNet.vk_cons).
  split; [exact Fr|]. split; [exact Hr|]. split; [constructor; assumption|].
  split; [constructor; assumption|]. lra.
Qed.

Lemma ts3_from_ok : forall (l : list float) (acc r : float) (es : list float) (ca cb : nat),
  ts3_from acc l = (r, es) -> finite acc -> val acc <= INR ca * uw ->
  Forall (fun t => finite t /\ val t <= INR cb * uw) l -> (ca + length l * cb <= C)%nat ->
  finite r /\ val r <= INR (ca + length l * cb) * uw /\ fins es /\ nps es /\
  val acc + val_k l <= val r + val_k es.
Proof.
induction l as [|t l IH]; intros acc r es ca cb E Fa Ha Hl Hc.
- cbn [UpwardKModel.ts3_from] in E. injection E as <- <-. cbn [length] in *.
  replace (ca + 0 * cb)%nat with ca by lia. rewrite (G IeeeUpwardKSumNet.vk_nil).
  split; [exact Fa|]. split; [exact Ha|]. split; [constructor|]. split; [constructor|]. lra.
- inversion Hl as [|? ? [Ft Ht] Hl']; subst. cbn [UpwardKModel.ts3_from] in E.
  destruct (two_sum3_any acc t) as [[a y] k3] eqn:E1.
  destruct (ts3_from a l) as [r' es'] eqn:E2. injection E as <- <-.
  cbn [length] in Hc |- *. rewrite Nat.mul_succ_l in Hc |- *.
  assert (Hc1 : (ca + cb <= C)%nat) by lia.
  assert (K : val acc + val t <= INR (ca + cb) * uw) by (rewrite plus_INR; lra).
  assert (K2 := cap_Om (ca + cb) Hc1). assert (P := uw_nonneg (ca + cb)).
  assert (Op := G IeeeUpward4SumSteps.Om_pos).
  destruct (ts3_ok acc t a y k3 E1 Fa Ft ltac:(lra)) as [Fa' [Fy [Fk [Ny [Nk [L Ga]]]]]].
  assert (Ha' : val a <= INR (ca + cb) * uw) by (apply Ga; [apply cap_fmt; exact Hc1|lra|exact K]).
  destruct (IH a r' es' (ca + cb)%nat cb E2 Fa' Ha' Hl' ltac:(lia)) as [Fr [Hr [Fes [Nes Ls]]]].
  replace (ca + (length l * cb + cb))%nat with (ca + cb + length l * cb)%nat by lia.
  rewrite !(G IeeeUpwardKSumNet.vk_cons).
  split; [exact Fr|]. split; [exact Hr|].
  split; [constructor; [exact Fy|constructor; [exact Fk|exact Fes]]|].
  split; [constructor; [exact Ny|constructor; [exact Nk|exact Nes]]|]. lra.
Qed.

(* The last partial sum of a level (the match of UpwardKModel.level on the products of two later
   limbs). *)
Definition level_tail (ps : list float) (u3 : bool) (pa ea : float) : float * list float :=
  match ps with
  | [] => let '(s, e) := two_sum_nonpos pa ea in (s, [e])
  | _ :: _ =>
      if u3 then let '(s, y, k3) := two_sum3_any pa ea in (s, [y; k3])
      else let '(s, e) := two_sum pa ea in (s, [e])
  end.

Lemma level_tail_ok : forall (ps : list float) (u3 : bool) (pa ea acc : float) (c4 : list float),
  level_tail ps u3 pa ea = (acc, c4) ->
  finite pa -> finite ea -> val ea <= 0 -> (ps = [] -> val pa <= 0) -> val pa <= Om ->
  finite acc /\ val acc <= Rmax (val pa) 0 /\ fins c4 /\ nps c4 /\
  val pa + val ea <= val acc + val_k c4.
Proof.
intros ps u3 pa ea acc c4 E Fp Fe Ne Hp Kp. unfold level_tail in E.
assert (Kpa := G IeeeUpward4SumSteps.val_Om pa).
destruct ps as [|t ps'].
- destruct (two_sum_nonpos pa ea) as [s e] eqn:E1. cbv beta iota in E. injection E as <- <-.
  destruct (G IeeeUpwardKSumNet.fts_ok pa ea s e E1 Fp Fe (Hp eq_refl) Ne) as [Fs [Fe' [Ns [Ne' [L _]]]]].
  rewrite (G IeeeUpwardKSumNet.vk_cons), (G IeeeUpwardKSumNet.vk_nil).
  split; [exact Fs|]. split; [apply Rle_trans with 0; [exact Ns|apply Rmax_r]|].
  split; [constructor; [exact Fe'|constructor]|]. split; [constructor; [exact Ne'|constructor]|].
  lra.
- destruct u3.
  + destruct (two_sum3_any pa ea) as [[s y] k3] eqn:E1. cbv beta iota in E. injection E as <- <-.
    destruct (ts3_ok pa ea s y k3 E1 Fp Fe ltac:(lra)) as [Fs [Fy [Fk [Ny [Nk [L Gs]]]]]].
    rewrite !(G IeeeUpwardKSumNet.vk_cons), (G IeeeUpwardKSumNet.vk_nil).
    split; [exact Fs|].
    split; [apply Rle_trans with (val pa); [apply Gs; [apply (G IeeeUpward4SumSteps.val_fmt)|lra|lra]
                                           |apply Rmax_l]|].
    split; [constructor; [exact Fy|constructor; [exact Fk|constructor]]|].
    split; [constructor; [exact Ny|constructor; [exact Nk|constructor]]|]. lra.
  + destruct (two_sum pa ea) as [s e] eqn:E1. cbv beta iota in E. injection E as <- <-.
    destruct (G IeeeUpwardKSumNet.ts_ok pa ea s e E1 Fp Fe ltac:(lra)) as [Fs [Fe' [Ne' [L [_ [Mb _]]]]]].
    rewrite (G IeeeUpwardKSumNet.vk_cons), (G IeeeUpwardKSumNet.vk_nil).
    split; [exact Fs|]. split; [apply Rle_trans with (val pa); [apply Mb; exact Ne|apply Rmax_l]|].
    split; [constructor; [exact Fe'|constructor]|]. split; [constructor; [exact Ne'|constructor]|].
    lra.
Qed.

(* The first pass of the renormalization, on values each at most its c w. *)
Lemma vsum_m_cons2 : forall n (t u : float) l, vsum_m n (t :: u :: l) =
  (let '(v, es) := vsum_m (Nat.pred n) (u :: l) in
   match n with
   | O => let '(v', e) := two_sum t v in (v', e :: es)
   | S _ => let '(s, y, k3) := two_sum3_any t v in (s, y :: k3 :: es)
   end).
Proof. reflexivity. Qed.

Lemma vsum_m_ok : forall (l : list float) n (cs : list nat), l <> [] ->
  Forall2 (fun t c => finite t /\ val t <= INR c * uw) l cs -> (list_sum cs <= C)%nat ->
  finite (fst (vsum_m n l)) /\ val (fst (vsum_m n l)) <= INR (list_sum cs) * uw /\
  fins (snd (vsum_m n l)) /\ nps (snd (vsum_m n l)) /\
  val_k l <= val (fst (vsum_m n l)) + val_k (snd (vsum_m n l)).
Proof.
induction l as [|t l IH]; intros n cs NE B Hc; [elim NE; reflexivity|].
inversion B as [|? ct ? cs' [Ft Ht] B']; subst.
cbn [list_sum fold_right] in Hc |- *. fold (list_sum cs') in Hc |- *.
destruct l as [|u l''].
- inversion B'; subst. cbn [UpwardKModel.vsum_m fst snd list_sum fold_right].
  rewrite (G IeeeUpwardKSumNet.vk_cons), (G IeeeUpwardKSumNet.vk_nil), Nat.add_0_r.
  split; [exact Ft|]. split; [exact Ht|]. split; [constructor|]. split; [constructor|]. lra.
- rewrite vsum_m_cons2.
  destruct (IH (Nat.pred n) cs' ltac:(discriminate) B' ltac:(lia)) as [Fv [Hv [Fes [Nes Lv]]]].
  destruct (vsum_m (Nat.pred n) (u :: l'')) as [v es] eqn:Ev. cbn [fst snd] in *.
  assert (K : val t + val v <= INR (ct + list_sum cs') * uw) by (rewrite plus_INR; lra).
  assert (K2 := cap_Om _ Hc). assert (P := uw_nonneg (ct + list_sum cs')).
  assert (Op := G IeeeUpward4SumSteps.Om_pos).
  rewrite ((G IeeeUpwardKSumNet.vk_cons) t (u :: l'')). destruct n as [|n'].
  + destruct (two_sum t v) as [v' e] eqn:E1. cbn [fst snd].
    destruct (G IeeeUpwardKSumNet.ts_ok t v v' e E1 Ft Fv ltac:(lra)) as [Fv' [Fe [Ne [L [_ [_ [_ Ev']]]]]]].
    destruct (uadd_c v' t v ct (list_sum cs') Ev' Ft Fv Ht Hv Hc) as [_ [_ Hv']].
    rewrite ((G IeeeUpwardKSumNet.vk_cons) e es).
    split; [exact Fv'|]. split; [exact Hv'|]. split; [constructor; assumption|].
    split; [constructor; assumption|]. lra.
  + destruct (two_sum3_any t v) as [[s y] k3] eqn:E1. cbn [fst snd].
    destruct (ts3_ok t v s y k3 E1 Ft Fv ltac:(lra)) as [Fs [Fy [Fk [Ny [Nk [L Gs]]]]]].
    rewrite ((G IeeeUpwardKSumNet.vk_cons) y (k3 :: es)), ((G IeeeUpwardKSumNet.vk_cons) k3 es).
    split; [exact Fs|]. split; [apply Gs; [apply cap_fmt; exact Hc|lra|exact K]|].
    split; [constructor; [exact Fy|constructor; [exact Fk|exact Fes]]|].
    split; [constructor; [exact Ny|constructor; [exact Nk|exact Nes]]|]. lra.
Qed.

(* A sum rounded upward from a value at most c w, of numbers at most 0. *)
Lemma rusum_from_pos : forall (l : list float) (acc : float) (ca : nat),
  finite acc -> val acc <= INR ca * uw -> (ca <= C)%nat -> fins l -> nps l ->
  finite (rusum_from acc l) /\ val (rusum_from acc l) <= INR ca * uw /\
  val acc + val_k l <= val (rusum_from acc l).
Proof.
induction l as [|t l IH]; intros acc ca Fa Ha Hc Fl Nl.
- cbn [UpwardKModel.rusum_from]. rewrite (G IeeeUpwardKSumNet.vk_nil).
  split; [exact Fa|]. split; [exact Ha|]. lra.
- inversion Fl as [|? ? Ft Fl']; subst. inversion Nl as [|? ? Nt Nl']; subst.
  cbn [UpwardKModel.rusum_from].
  destruct (uadd_c (add_ru acc t) acc t ca 0 eq_refl Fa Ft Ha
              ltac:(rewrite INR_0, Rmult_0_l; exact Nt) ltac:(lia)) as [Fv [Lv Hv]].
  rewrite Nat.add_0_r in Hv.
  destruct (IH _ ca Fv Hv Hc Fl' Nl') as [F [H L]]. rewrite (G IeeeUpwardKSumNet.vk_cons).
  split; [exact F|]. split; [exact H|]. lra.
Qed.

(* The renormalization of the product: fast_two_sum at the head, then two_sum_nonpos. *)
Lemma renorm_mul_eq : forall (p r0 : float) rest' k3,
  renorm_mul (p :: r0 :: rest') (S (S (S k3))) =
  (let '(v, es) := vsum_m k3 (r0 :: rest') in
   let '(z0, e1) := fast_two_sum p v in z0 :: renorm two_sum_nonpos (e1 :: es) (S (S k3))).
Proof. reflexivity. Qed.

Lemma renorm_mul_ok : forall (p : float) (rest : list float) (cs : list nat) (k1 : nat) z,
  renorm_mul (p :: rest) (S k1) = z ->
  (2 <= k1)%nat -> rest <> [] -> finite p ->
  Forall2 (fun t c => finite t /\ val t <= INR c * uw) rest cs -> (list_sum cs <= C)%nat ->
  val p + U <= Om ->
  length z = S k1 /\ fins z /\ nps (tl z) /\ val p + val_k rest <= val_k z /\ last_ok z.
Proof.
intros p rest cs k1 z Ez Hk1 NE Fp B Hc Hp. subst z.
destruct k1 as [|[|k3]]; [lia|lia|].
destruct rest as [|r0 rest']; [elim NE; reflexivity|].
rewrite renorm_mul_eq.
destruct (vsum_m_ok (r0 :: rest') k3 cs ltac:(discriminate) B Hc) as [Fv [Hv [Fes [Nes Lv]]]].
destruct (vsum_m k3 (r0 :: rest')) as [v es] eqn:Ev. cbn [fst snd] in *.
destruct (fast_two_sum p v) as [z0 e1] eqn:Ef.
unfold UpwardKModel.fast_two_sum in Ef. cbv zeta in Ef. injection Ef as <- <-.
assert (K : val p + val v <= Om) by (generalize (cap_U _ Hc); lra).
destruct (M IeeeUpward4MulSteps.fhead_block p v _ _ _ eq_refl eq_refl eq_refl Fp Fv K)
  as [Fz0 [Fe1 [Ne1 L1]]].
set (e1 := add_ru (sub_ru p (add_ru p v)) v) in *.
destruct (G IeeeUpwardKSumNet.renorm_np_ok (S (S k3)) (e1 :: es) ltac:(lia)
            ltac:(constructor; assumption) ltac:(constructor; assumption)) as [Len [F [N [L' C']]]].
set (R := renorm two_sum_nonpos (e1 :: es) (S (S k3))) in *. clearbody R e1.
rewrite (G IeeeUpwardKSumNet.vk_cons) in L'.
change (val_k (add_ru p v :: R)) with (val (add_ru p v) + val_k R).
split; [cbn [length]; rewrite Len; reflexivity|].
split; [constructor; assumption|]. split; [exact N|]. split; [lra|].
destruct R as [|a [|b' t']]; cbn [length] in Len; try lia. exact C'.
Qed.

(** * One lane *)

Section Lane.
Variable k : nat.
Variable P Q : list float.
Hypothesis Hk : (3 <= k)%nat.
Hypothesis HlP : length P = k.
Hypothesis HlQ : length Q = k.
Hypothesis HFP : Forall (fun a => finite a) P.
Hypothesis HFQ : Forall (fun a => finite a) Q.
(* The products of a head by a later limb are at most 0, those of two later limbs at most 2 w,
   the leading one at most Omega, and the rounded leading product at most Omega - U. *)
Hypothesis H0 : forall i j : nat, (i = 0 \/ j = 0)%nat -> (i + j <> 0)%nat ->
  val (nth i P pzero) * val (nth j Q pzero) <= 0.
Hypothesis H2 : forall i j : nat, (1 <= i)%nat -> (1 <= j)%nat ->
  val (nth i P pzero) * val (nth j Q pzero) <= INR 2 * uw.
Hypothesis H00 : val (nth 0 P pzero) * val (nth 0 Q pzero) <= Om.
Hypothesis Hhead : val (mterm P Q 0 0) + U <= Om.
(* The cap: twice the (k - 1)^2 products of two later limbs. *)
Hypothesis HCk : C = (2 * (k - 1) * (k - 1))%nat.

Local Notation pv := (fun i : nat => val (nth i P pzero)).
Local Notation qv := (fun i : nat => val (nth i Q pzero)).

Lemma C_ge : forall n : nat, (n <= k)%nat -> (2 * n <= C)%nat.
Proof.
intros n H. rewrite HCk. remember (k - 2)%nat as m eqn:Em.
replace (k - 1)%nat with (S m) by lia. nia.
Qed.

Lemma C_ge_2 : (2 <= C)%nat.
Proof. apply (Nat.le_trans _ (2 * 1)); [lia|apply C_ge; lia]. Qed.

(** ** The products and their errors *)

Lemma prod_le_2w : forall i j, (i + j <> 0)%nat ->
  val (nth i P pzero) * val (nth j Q pzero) <= INR 2 * uw.
Proof.
intros i j Z. assert (P2 := uw_nonneg 2).
destruct (Nat.eq_dec i 0) as [Ei|Ei]; [apply Rle_trans with 0; [apply H0; lia|exact P2]|].
destruct (Nat.eq_dec j 0) as [Ej|Ej]; [apply Rle_trans with 0; [apply H0; lia|exact P2]|].
apply H2; lia.
Qed.

Lemma prod_any : forall i j, val (nth i P pzero) * val (nth j Q pzero) <= Om ->
  finite (mterm P Q i j) /\ finite (eterm P Q i j) /\ val (eterm P Q i j) <= 0 /\
  val (nth i P pzero) * val (nth j Q pzero) <= val (mterm P Q i j) + val (eterm P Q i j) /\
  (forall g : R, format g -> - Om <= g -> val (nth i P pzero) * val (nth j Q pzero) <= g ->
   val (mterm P Q i j) <= g).
Proof.
intros i j K.
exact (M IeeeUpward4MulSteps.uprod (mterm P Q i j) (eterm P Q i j) (nth i P pzero) (nth j Q pzero)
         eq_refl eq_refl (fin_nth P i HFP) (fin_nth Q j HFQ) K).
Qed.

Lemma prod_le_Om : forall i j, val (nth i P pzero) * val (nth j Q pzero) <= Om.
Proof.
intros i j. destruct (Nat.eq_dec (i + j) 0) as [Z|Z].
- replace i with 0%nat by lia. replace j with 0%nat by lia. exact H00.
- apply Rle_trans with (INR 2 * uw); [apply prod_le_2w; exact Z|apply cap_Om; exact C_ge_2].
Qed.

Lemma prod_all : forall i j,
  finite (mterm P Q i j) /\ finite (eterm P Q i j) /\ val (eterm P Q i j) <= 0 /\
  val (nth i P pzero) * val (nth j Q pzero) <= val (mterm P Q i j) + val (eterm P Q i j).
Proof.
intros i j. destruct (prod_any i j (prod_le_Om i j)) as [F1 [F2 [N [L _]]]].
split; [exact F1|]. split; [exact F2|]. split; [exact N|exact L].
Qed.

Lemma prod_bound : forall i j, (i + j <> 0)%nat ->
  val (mterm P Q i j) <= INR 2 * uw /\ ((i = 0 \/ j = 0)%nat -> val (mterm P Q i j) <= 0).
Proof.
intros i j Z. assert (K2 := prod_le_2w i j Z).
destruct (prod_any i j (prod_le_Om i j)) as [_ [_ [_ [_ Gm]]]].
assert (Op := G IeeeUpward4SumSteps.Om_pos). assert (P2 := uw_nonneg 2).
split.
- apply Gm; [apply cap_fmt; exact C_ge_2|lra|exact K2].
- intros H. apply Gm; [apply generic_format_0|lra|apply H0; [exact H|exact Z]].
Qed.

Lemma lerrs_ok : forall j, fins (lerrs P Q j) /\ nps (lerrs P Q j).
Proof.
intros j. unfold UpwardKModel.lerrs, IeeeUpwardKSumNet.fins, IeeeUpwardKSumNet.nps.
split; apply Forall_forall; intros x Hx; apply in_map_iff in Hx; destruct Hx as [i [<- _]];
  destruct (prod_all i (Nat.pred j - i)) as [_ [F [N _]]]; assumption.
Qed.

(* The exact products of level j are at most its rounded products and their errors. *)
Lemma level_products : forall j, (1 <= j)%nat ->
  diag pv qv j <=
  val (mterm P Q 0 j) + val (mterm P Q j 0) +
  val_k (map (fun i => mterm P Q i (j - i)) (seq 1 (Nat.pred j))) + val_k (lerrs P Q (S j)).
Proof.
intros j Hj. unfold diag.
apply Rle_trans with
  (rsum (fun i => val (mterm P Q i (j - i)) + val (eterm P Q i (j - i))) (seq 0 (S j))).
{ apply rsum_le. intros i _. cbv beta. exact (proj2 (proj2 (proj2 (prod_all i (j - i))))). }
rewrite rsum_plus. unfold UpwardKModel.lerrs. rewrite !vk_map. cbn [Nat.pred]. cbv beta.
rewrite (rsum_level (fun i => val (mterm P Q i (j - i))) j Hj). cbv beta.
replace (j - 0)%nat with j by lia. replace (j - j)%nat with 0%nat by lia. lra.
Qed.

(** ** The levels *)

Lemma level_eq : forall j carries, level P Q k j carries =
  (let '(pa0, c1) := two_sum_nonpos (mterm P Q 0 j) (mterm P Q j 0) in
   let ps := map (fun i => mterm P Q i (j - i)) (seq 1 (Nat.pred j)) in
   let '(pa, c2) := if Nat.leb j (k - 3) then ts3_from pa0 ps else ts_from pa0 ps in
   let '(ea, c3) := tsn_from (hd pzero (lerrs P Q j ++ carries)) (tl (lerrs P Q j ++ carries)) in
   let '(acc, c4) := level_tail ps (Nat.leb j (k - 3)) pa ea in
   (acc, c1 :: c2 ++ c3 ++ c4)).
Proof. reflexivity. Qed.

Lemma level_ok : forall j carries acc c', level P Q k j carries = (acc, c') ->
  (1 <= j)%nat -> (j <= k - 2)%nat -> fins carries -> nps carries ->
  finite acc /\ val acc <= INR (2 * Nat.pred j) * uw /\ fins c' /\ nps c' /\
  val (mterm P Q 0 j) + val (mterm P Q j 0) +
  val_k (map (fun i => mterm P Q i (j - i)) (seq 1 (Nat.pred j))) + val_k (lerrs P Q j) +
  val_k carries <= val acc + val_k c'.
Proof.
intros j carries acc c' E Hj Hjk Fc Nc. rewrite level_eq in E.
destruct (two_sum_nonpos (mterm P Q 0 j) (mterm P Q j 0)) as [pa0 c1] eqn:E1.
cbv beta iota zeta in E.
set (ps := map (fun i => mterm P Q i (j - i)) (seq 1 (Nat.pred j))) in E |- *.
destruct (if Nat.leb j (k - 3) then ts3_from pa0 ps else ts_from pa0 ps) as [pa c2] eqn:E2.
cbv beta iota in E.
destruct (tsn_from (hd pzero (lerrs P Q j ++ carries)) (tl (lerrs P Q j ++ carries)))
  as [ea c3] eqn:E3.
cbv beta iota in E.
destruct (level_tail ps (Nat.leb j (k - 3)) pa ea) as [acc' c4] eqn:E4.
cbv beta iota in E. injection E as <- <-.
destruct (prod_bound 0 j ltac:(lia)) as [_ N0j]. destruct (prod_bound j 0 ltac:(lia)) as [_ Nj0].
destruct (prod_all 0 j) as [Fm0j _]. destruct (prod_all j 0) as [Fmj0 _].
destruct (G IeeeUpwardKSumNet.fts_ok _ _ pa0 c1 E1 Fm0j Fmj0 (N0j (or_introl eq_refl)) (Nj0 (or_intror eq_refl)))
  as [Fpa0 [Fc1 [Npa0 [Nc1 [L1 _]]]]].
assert (Hps : Forall (fun t => finite t /\ val t <= INR 2 * uw) ps).
{ unfold ps. apply Forall_forall. intros t Ht. apply in_map_iff in Ht. destruct Ht as [i [<- Hi]].
  apply in_seq in Hi.
  split; [exact (proj1 (prod_all i (j - i)))|exact (proj1 (prod_bound i (j - i) ltac:(lia)))]. }
assert (Lps : length ps = Nat.pred j) by (unfold ps; rewrite length_map, length_seq; reflexivity).
assert (Kc : (2 * Nat.pred j <= C)%nat) by (generalize (C_ge j ltac:(lia)); lia).
assert (HC2 : (0 + length ps * 2 <= C)%nat) by (rewrite Lps; lia).
assert (Hpa0 : val pa0 <= INR 0 * uw) by (rewrite INR_0, Rmult_0_l; exact Npa0).
assert (HPA : finite pa /\ val pa <= INR (0 + length ps * 2) * uw /\ fins c2 /\ nps c2 /\
              val pa0 + val_k ps <= val pa + val_k c2).
{ destruct (Nat.leb j (k - 3)).
  - exact (ts3_from_ok ps pa0 pa c2 0 2 E2 Fpa0 Hpa0 Hps HC2).
  - exact (ts_from_ok ps pa0 pa c2 0 2 E2 Fpa0 Hpa0 Hps HC2). }
destruct HPA as [Fpa [Hpa [Fc2 [Nc2 L2]]]].
rewrite Lps in Hpa. replace (0 + Nat.pred j * 2)%nat with (2 * Nat.pred j)%nat in Hpa by lia.
destruct (lerrs_ok j) as [Fle Nle].
destruct (hd_tl_ok (lerrs P Q j ++ carries) ((G IeeeUpwardKSumNet.fins_app) _ _ Fle Fc)
            ((G IeeeUpwardKSumNet.nps_app) _ _ Nle Nc)) as [Fh [Nh [Ftl [Ntl EL]]]].
destruct (G IeeeUpwardKSumNet.tsn_from_ok _ _ ea c3 E3 Fh Nh Ftl Ntl) as [Fea [Nea [Fc3 [Nc3 L3]]]].
assert (Kpa : val pa <= Om) by (generalize (cap_Om _ Kc); lra).
assert (Hz : ps = [] -> val pa <= 0).
{ intros Ez. rewrite Ez in Lps. cbn [length] in Lps. rewrite <- Lps in Hpa.
  rewrite Nat.mul_0_r, INR_0, Rmult_0_l in Hpa. exact Hpa. }
destruct (level_tail_ok ps _ pa ea acc' c4 E4 Fpa Fea Nea Hz Kpa) as [Facc [Hacc [Fc4 [Nc4 L4]]]].
rewrite (G IeeeUpwardKSumNet.vk_app) in EL.
split; [exact Facc|].
split; [apply Rle_trans with (Rmax (val pa) 0); [exact Hacc|apply Rmax_lub; [exact Hpa|apply uw_nonneg]]|].
split; [constructor; [exact Fc1|apply (G IeeeUpwardKSumNet.fins_app); [exact Fc2|apply (G IeeeUpwardKSumNet.fins_app); assumption]]|].
split; [constructor; [exact Nc1|apply (G IeeeUpwardKSumNet.nps_app); [exact Nc2|apply (G IeeeUpwardKSumNet.nps_app); assumption]]|].
rewrite (G IeeeUpwardKSumNet.vk_cons), !(G IeeeUpwardKSumNet.vk_app). lra.
Qed.

Lemma levels_ok : forall n j carries ts c', levels P Q k j n carries = (ts, c') ->
  (1 <= j)%nat -> (j + n <= k - 1)%nat -> fins carries -> nps carries ->
  length ts = n /\
  Forall2 (fun t c => finite t /\ val t <= INR c * uw) ts (map (fun j' => 2 * Nat.pred j')%nat (seq j n)) /\
  fins c' /\ nps c' /\
  rsum (diag pv qv) (seq j n) + val_k (lerrs P Q j) + val_k carries <=
  val_k ts + val_k (lerrs P Q (j + n)) + val_k c'.
Proof.
induction n as [|n IH]; intros j carries ts c' E Hj Hjn Fc Nc.
- cbn [UpwardKModel.levels] in E. injection E as <- <-. rewrite Nat.add_0_r.
  cbn [seq map length]. rewrite rsum_nil, (G IeeeUpwardKSumNet.vk_nil).
  split; [reflexivity|]. split; [constructor|]. split; [exact Fc|]. split; [exact Nc|]. lra.
- cbn [UpwardKModel.levels] in E.
  destruct (level P Q k j carries) as [t c] eqn:El.
  destruct (levels P Q k (S j) n c) as [ts' c''] eqn:Els. injection E as <- <-.
  destruct (level_ok j carries t c El Hj ltac:(lia) Fc Nc) as [Ft [Ht [Fc' [Nc' Lt]]]].
  destruct (IH (S j) c ts' c'' Els ltac:(lia) ltac:(lia) Fc' Nc') as [Len [B [Fc'' [Nc'' Ls]]]].
  assert (Xj := level_products j Hj).
  split; [cbn [length]; rewrite Len; reflexivity|].
  split; [cbn [seq map]; constructor; [split; assumption|exact B]|].
  split; [exact Fc''|]. split; [exact Nc''|].
  cbn [seq]. rewrite rsum_cons, (G IeeeUpwardKSumNet.vk_cons). replace (j + S n)%nat with (S j + n)%nat by lia.
  lra.
Qed.

(** ** The chain of the lower levels *)

(* The count of a pair: 2 for a product of two later limbs, 0 otherwise. *)
Definition cf (i j : nat) : nat :=
  if andb (andb (Nat.leb 1 i) (Nat.ltb i k)) (andb (Nat.leb 1 j) (Nat.ltb j k)) then 2%nat else 0%nat.

Lemma pair_bound : forall i j, (i < k)%nat -> (j < k)%nat -> (i + j <> 0)%nat ->
  val (nth i P pzero) * val (nth j Q pzero) <= INR (cf i j) * uw.
Proof.
intros i j Hi Hj Z. unfold cf.
destruct (Nat.eq_dec i 0) as [Ei|Ei].
- subst i. cbn [Nat.leb andb]. rewrite INR_0, Rmult_0_l. apply H0; lia.
- rewrite (proj2 (Nat.leb_le 1 i)), (proj2 (Nat.ltb_lt i k)) by lia. cbn [andb].
  destruct (Nat.eq_dec j 0) as [Ej|Ej].
  + subst j. cbn [Nat.leb andb]. rewrite INR_0, Rmult_0_l. apply H0; lia.
  + rewrite (proj2 (Nat.leb_le 1 j)), (proj2 (Nat.ltb_lt j k)) by lia. cbn [andb]. apply H2; lia.
Qed.

Local Notation fstep :=
  (fun (c : float) (ij : nat * nat) => fma_ru (nth (fst ij) P pzero) (nth (snd ij) Q pzero) c).

Lemma fold_fma_ok : forall (rest : list (nat * nat)) (c : float) (cc : nat) (S0 : R),
  finite c -> val c <= INR cc * uw -> S0 <= val c ->
  (forall i j, In (i, j) rest -> (i < k)%nat /\ (j < k)%nat /\ (i + j <> 0)%nat) ->
  (cc + list_sum (map (fun ij => cf (fst ij) (snd ij)) rest) <= C)%nat ->
  finite (fold_left fstep rest c) /\
  val (fold_left fstep rest c) <= INR (cc + list_sum (map (fun ij => cf (fst ij) (snd ij)) rest)) * uw /\
  S0 + psum2 (fun i j => val (nth i P pzero) * val (nth j Q pzero)) rest <= val (fold_left fstep rest c).
Proof.
induction rest as [|[i j] rest IH]; intros c cc S0 Fc Hc Sc Hin Hcap.
- cbn [fold_left map list_sum fold_right]. rewrite Nat.add_0_r. unfold psum2. cbn [fold_right].
  split; [exact Fc|]. split; [exact Hc|]. lra.
- cbn [fold_left map list_sum fold_right fst snd] in Hcap |- *.
  fold (list_sum (map (fun ij => cf (fst ij) (snd ij)) rest)) in Hcap |- *.
  destruct (Hin i j (or_introl eq_refl)) as [Hi [Hj Z]].
  assert (Kp := pair_bound i j Hi Hj Z).
  assert (Hc1 : (cc + cf i j <= C)%nat) by lia.
  assert (K : val (nth i P pzero) * val (nth j Q pzero) + val c <= INR (cc + cf i j) * uw)
    by (rewrite plus_INR; lra).
  assert (K2 := cap_Om _ Hc1). assert (Op := G IeeeUpward4SumSteps.Om_pos).
  assert (P0 := uw_nonneg (cc + cf i j)).
  destruct (M IeeeUpward4MulSteps.ufma (fma_ru (nth i P pzero) (nth j Q pzero) c) (nth i P pzero)
              (nth j Q pzero) c eq_refl (fin_nth P i HFP) (fin_nth Q j HFQ) Fc ltac:(lra))
    as [Fz [Lz Gz]].
  assert (Hz : val (fma_ru (nth i P pzero) (nth j Q pzero) c) <= INR (cc + cf i j) * uw)
    by (apply Gz; [apply cap_fmt; exact Hc1|lra|exact K]).
  destruct (IH _ (cc + cf i j)%nat (S0 + val (nth i P pzero) * val (nth j Q pzero)) Fz Hz
              ltac:(lra) ltac:(intros a b Hab; apply Hin; right; exact Hab) ltac:(lia)) as [F [H L]].
  replace (cc + (cf i j + list_sum (map (fun ij => cf (fst ij) (snd ij)) rest)))%nat
    with (cc + cf i j + list_sum (map (fun ij => cf (fst ij) (snd ij)) rest))%nat by lia.
  unfold psum2 in L |- *. cbn [fold_right fst snd].
  split; [exact F|]. split; [exact H|]. lra.
Qed.

(** ** The count of the products of two later limbs: (k - 1)^2, each counted 2 *)

Definition aind (i : nat) : R := if andb (Nat.leb 1 i) (Nat.ltb i k) then 1 else 0.

Lemma cf_INR : forall i j, INR (cf i j) = aind i * (2 * aind j).
Proof.
intros i j. unfold cf, aind.
destruct (andb (Nat.leb 1 i) (Nat.ltb i k)); destruct (andb (Nat.leb 1 j) (Nat.ltb j k));
  cbn [andb INR]; ring.
Qed.

Lemma aind_zero : forall i, (k <= i)%nat -> aind i = 0.
Proof.
intros i H. unfold aind. rewrite (proj2 (Nat.ltb_ge i k)) by exact H. rewrite andb_false_r.
reflexivity.
Qed.

Lemma aind_one : forall i, (1 <= i)%nat -> (i < k)%nat -> aind i = 1.
Proof.
intros i H1 H2'. unfold aind.
rewrite (proj2 (Nat.leb_le 1 i)), (proj2 (Nat.ltb_lt i k)) by assumption. reflexivity.
Qed.

Lemma aind0 : aind 0 = 0.
Proof. reflexivity. Qed.

Lemma aind_sum : rsum aind (seq 0 k) = INR (k - 1).
Proof.
assert (E : k = S (k - 1)) by lia. rewrite E at 1. cbn [seq]. rewrite rsum_cons, aind0.
rewrite (rsum_ext aind (fun _ => 1) (seq 1 (k - 1))).
2:{ intros i Hi. apply in_seq in Hi. apply aind_one; lia. }
rewrite rsum_const, length_seq. ring.
Qed.

Lemma level_coef : forall j, (1 <= j)%nat -> (j <= k - 2)%nat ->
  INR (2 * Nat.pred j) = diag aind (fun i => 2 * aind i) j.
Proof.
intros j Hj Hjk. unfold diag. rewrite (rsum_level _ j Hj). cbv beta.
rewrite aind0, Nat.sub_diag, aind0.
rewrite (rsum_ext _ (fun _ => 2) (seq 1 (Nat.pred j))).
2:{ intros i Hi. apply in_seq in Hi. cbv beta. rewrite (aind_one i), (aind_one (j - i)) by lia. ring. }
rewrite rsum_const, length_seq, mult_INR. change (INR 2) with (1 + 1). ring.
Qed.

Lemma coef_total :
  (list_sum (map (fun j => 2 * Nat.pred j) (seq 1 (k - 2))) +
   list_sum (map (fun ij => cf (fst ij) (snd ij)) (UpwardKModel.chain_pairs k)))%nat = C.
Proof.
apply INR_eq. rewrite plus_INR, INR_list_sum_map, INR_list_sum_pairs.
rewrite (psum2_ext _ (fun i j => aind i * (2 * aind j))) by (intros i j _; apply cf_INR).
rewrite (rsum_ext _ (diag aind (fun i => 2 * aind i)) (seq 1 (k - 2))).
2:{ intros j Hj. apply in_seq in Hj. cbv beta. apply level_coef; lia. }
assert (E := levels_chain_product aind (fun i => 2 * aind i) k ltac:(lia) aind_zero
               ltac:(intros j Hj; cbv beta; rewrite aind_zero by exact Hj; ring)).
assert (E0 : rsum (diag aind (fun i => 2 * aind i)) (seq 0 (k - 1)) =
             rsum (diag aind (fun i => 2 * aind i)) (seq 1 (k - 2))).
{ replace (k - 1)%nat with (S (k - 2)) by lia. cbn [seq]. rewrite rsum_cons.
  unfold diag at 1. cbv beta. change (seq 0 1) with [0%nat]. rewrite rsum_cons, rsum_nil, aind0.
  ring. }
rewrite E0 in E. cbv beta in E. rewrite E, rsum_scal, aind_sum, HCk, !mult_INR.
change (INR 2) with (1 + 1). ring.
Qed.

Lemma chain_ok :
  finite (chain P Q k) /\
  val (chain P Q k) <= INR (list_sum (map (fun ij => cf (fst ij) (snd ij)) (UpwardKModel.chain_pairs k))) * uw /\
  psum2 (fun i j => val (nth i P pzero) * val (nth j Q pzero)) (UpwardKModel.chain_pairs k) <= val (chain P Q k).
Proof.
assert (Hcc : (list_sum (map (fun ij => cf (fst ij) (snd ij)) (UpwardKModel.chain_pairs k)) <= C)%nat)
  by (generalize coef_total; lia).
assert (Hin : forall i j, In (i, j) (UpwardKModel.chain_pairs k) ->
                (i < k)%nat /\ (j < k)%nat /\ (i + j <> 0)%nat).
{ intros i j H. destruct (chain_pairs_in k i j H) as [A [B D]]. split; [exact A|]. split; [exact B|lia]. }
unfold UpwardKModel.chain.
destruct (UpwardKModel.chain_pairs k) as [|[i0 j0] rest] eqn:Ec.
- cbn [map list_sum fold_right]. unfold psum2; cbn [fold_right]. rewrite (G IeeeUpwardKSumNet.pzero_val).
  split; [exact (G IeeeUpwardKSumNet.pzero_fin)|]. split; [rewrite INR_0; lra|lra].
- cbn [map list_sum fold_right fst snd] in Hcc |- *.
  fold (list_sum (map (fun ij => cf (fst ij) (snd ij)) rest)) in Hcc |- *.
  destruct (Hin i0 j0 (or_introl eq_refl)) as [Hi [Hj Z]].
  assert (Kp := pair_bound i0 j0 Hi Hj Z).
  assert (Hc1 : (cf i0 j0 <= C)%nat) by lia.
  assert (K2 := cap_Om _ Hc1). assert (Op := G IeeeUpward4SumSteps.Om_pos).
  destruct (M IeeeUpward4MulSteps.umul (mul_ru (nth i0 P pzero) (nth j0 Q pzero)) (nth i0 P pzero)
              (nth j0 Q pzero) eq_refl (fin_nth P i0 HFP) (fin_nth Q j0 HFQ) ltac:(lra))
    as [Fm [Lm Gm]].
  assert (Hm : val (mul_ru (nth i0 P pzero) (nth j0 Q pzero)) <= INR (cf i0 j0) * uw)
    by (apply Gm; [apply cap_fmt; exact Hc1|generalize (uw_nonneg (cf i0 j0)); lra|exact Kp]).
  destruct (fold_fma_ok rest _ (cf i0 j0) (val (nth i0 P pzero) * val (nth j0 Q pzero)) Fm Hm Lm
              ltac:(intros a b Hab; apply Hin; right; exact Hab) Hcc) as [F [H L]].
  unfold psum2 in L |- *. cbn [fold_right fst snd].
  split; [exact F|]. split; [exact H|]. lra.
Qed.

(** ** The lane *)

Lemma mul_k_lead_eq : mul_k_lead P Q =
  (let p := mterm P Q 0 0 in
   let '(ts, carries) := levels P Q k 1 (k - 2) [] in
   let tlast := rusum_left (chain P Q k :: lerrs P Q (k - 1) ++ carries) in
   (p, renorm_mul (p :: ts ++ [tlast]) k)).
Proof.
unfold UpwardKModel.mul_k_lead. rewrite HlP.
assert (E : k = S (S (k - 2))) by lia. rewrite E at 1. cbv beta iota.
rewrite <- E. replace (S (k - 2)) with (k - 1)%nat by lia. reflexivity.
Qed.

Theorem mul_k_lead_ok : forall p z, mul_k_lead P Q = (p, z) ->
  p = mterm P Q 0 0 /\ length z = k /\ fins z /\ nps (tl z) /\
  val_k P * val_k Q <= val_k z /\ last_ok z.
Proof.
intros p z E. rewrite mul_k_lead_eq in E. cbv zeta in E.
destruct (levels P Q k 1 (k - 2) []) as [ts carries] eqn:El.
cbv beta iota in E. injection E as <- <-. split; [reflexivity|].
destruct (levels_ok (k - 2) 1 [] ts carries El ltac:(lia) ltac:(lia) (Forall_nil _) (Forall_nil _))
  as [Lts [Bts [Fca [Nca Lsum]]]].
replace (1 + (k - 2))%nat with (k - 1)%nat in Lsum by lia.
destruct chain_ok as [Fch [Hch Lch]].
destruct (lerrs_ok (k - 1)) as [Fle Nle].
assert (Hcc := coef_total).
destruct (rusum_from_pos (lerrs P Q (k - 1) ++ carries) (chain P Q k) _ Fch Hch ltac:(lia)
            ((G IeeeUpwardKSumNet.fins_app) _ _ Fle Fca) ((G IeeeUpwardKSumNet.nps_app) _ _ Nle Nca)) as [Ftl [Htl Ltl]].
change (rusum_left (chain P Q k :: lerrs P Q (k - 1) ++ carries))
  with (rusum_from (chain P Q k) (lerrs P Q (k - 1) ++ carries)).
set (tlast := rusum_from (chain P Q k) (lerrs P Q (k - 1) ++ carries)) in *.
destruct (prod_all 0 0) as [Fp [Fe0 [Ne0 L00]]].
assert (B : Forall2 (fun t c => finite t /\ val t <= INR c * uw) (ts ++ [tlast])
              (map (fun j => 2 * Nat.pred j)%nat (seq 1 (k - 2)) ++
               [list_sum (map (fun ij => cf (fst ij) (snd ij)) (UpwardKModel.chain_pairs k))])).
{ apply Forall2_app; [exact Bts|constructor; [split; assumption|constructor]]. }
assert (Hs : (list_sum (map (fun j => 2 * Nat.pred j)%nat (seq 1 (k - 2)) ++
               [list_sum (map (fun ij => cf (fst ij) (snd ij)) (UpwardKModel.chain_pairs k))]) <= C)%nat).
{ rewrite list_sum_app. cbn [list_sum fold_right]. lia. }
remember (renorm_mul (mterm P Q 0 0 :: ts ++ [tlast]) k) as z eqn:Ez.
assert (Ez' : renorm_mul (mterm P Q 0 0 :: ts ++ [tlast]) (S (k - 1)) = z)
  by (rewrite Ez; f_equal; lia).
destruct (renorm_mul_ok (mterm P Q 0 0) (ts ++ [tlast]) _ (k - 1) z Ez' ltac:(lia)
            ltac:(intros H; apply app_eq_nil in H; destruct H as [_ H]; discriminate H)
            Fp B Hs Hhead) as [Lz [Fz [Nz [Sz Cz]]]].
split; [lia|]. split; [exact Fz|]. split; [exact Nz|]. split; [|exact Cz].
rewrite (vk_seq P), (vk_seq Q), HlP, HlQ.
rewrite <- (levels_chain_product pv qv k ltac:(lia)).
2:{ intros i Hi. cbv beta. apply val_nth_over. rewrite HlP. exact Hi. }
2:{ intros j Hj. cbv beta. apply val_nth_over. rewrite HlQ. exact Hj. }
cbv beta.
assert (Ek : (k - 1 = S (k - 2))%nat) by lia. rewrite Ek at 1.
change (seq 0 (S (k - 2))) with (0%nat :: seq 1 (k - 2)). rewrite rsum_cons.
assert (D0 : diag pv qv 0 = val (nth 0 P pzero) * val (nth 0 Q pzero)).
{ unfold diag. change (seq 0 1) with [0%nat]. rewrite rsum_cons, rsum_nil. cbv beta.
  change (0 - 0)%nat with 0%nat. ring. }
assert (VL1 : val_k (lerrs P Q 1) = val (eterm P Q 0 0)).
{ unfold UpwardKModel.lerrs. cbn [seq map Nat.pred Nat.sub]. rewrite (G IeeeUpwardKSumNet.vk_cons), (G IeeeUpwardKSumNet.vk_nil). ring. }
rewrite D0.
rewrite (G IeeeUpwardKSumNet.vk_app) in Ltl, Sz. rewrite (G IeeeUpwardKSumNet.vk_cons), (G IeeeUpwardKSumNet.vk_nil) in Sz.
rewrite (G IeeeUpwardKSumNet.vk_nil), VL1 in Lsum.
lra.
Qed.

End Lane.

End Cap.

End MulLane.
