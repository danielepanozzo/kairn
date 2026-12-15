(* Part of the proof of the four-limb sum add_4_4 (Add44.v), from step E3 of experiments/expansion4
   (README.md, where the method is described).

   The run of the sum network add44 (Add44Value.v) and the objects of the abstraction (AbsClauses.v).
   - TwoSum for Fast2Sum: when a Fast2Sum gate meets fs_ok, it computes what TwoSum computes, so a run
     whose Fast2Sum gates all meet fs_ok in the run where they are TwoSum gates is that run (run_ts).
   - The objects: the eight inputs, then for gate t the exact sum c = a + b (object 8 + 3 t), its
     rounding s = RN(c) (9 + 3 t) and the error e = c - s (10 + 3 t). Their values (vals) are defined
     from the gate list of AbsClauses.v; along the run with TwoSum gates, every register holds the value of
     the object AbsClauses.v says it holds, and the sum d of the dropped errors is that of the objects e of
     the gates PL (net_inv).
   - The attributes: for any values that are multiples of 2^emin, there are integers sigma with which
     every object has its attributes (sigma_exists). *)
From Stdlib Require Import Reals ZArith List Lia Lra.
From Flocq Require Import Core.
From Kairn.Gen Require Import Model Statements.
From Kairn Require Import Format EFT.
From Kairn Require Import Add44Net Add44Value AbsAttr AbsFacts1 AbsFacts2 AbsClauses AbsSound.
Import ListNotations.
Open Scope R_scope.

(** * The gates of AbsClauses.v are those of Add44Value.v *)

Definition net_gate (g : kind * nat * nat) : gate :=
  match g with (KTS, i, j) => TS i j | (KFS, i, j) => FS i j | (KPL, i, j) => PL i j end.

Lemma add44_net_gates : map net_gate add44_net = add44_gates.
Proof. reflexivity. Qed.

Definition tsify (g : gate) : gate := match g with FS i j => TS i j | _ => g end.

(* every gate reads two different registers that hold an object *)
Fixpoint reads_ok (net : list (kind * nat * nat)) (t : N) (r : list (option N)) : bool :=
  match net with
  | [] => true
  | g :: rest =>
      let '(_, i, j) := g in
      match nth i r None, nth j r None with Some _, Some _ => true | _, _ => false end &&
      Nat.ltb i (length r) && Nat.ltb j (length r) && negb (Nat.eqb i j) && reads_ok rest (t + 1) (rstep r g t)
  end.

Lemma add44_reads_ok : reads_ok add44_net 0 init_regs = true.
Proof. vm_compute. reflexivity. Qed.

(* every gate's operands come before its outputs, numbered in increasing order *)
Fixpoint gates_wf (gs : list (kind * N * N * N)) (n : N) : bool :=
  match gs with
  | [] => true
  | g :: rest => let '(_, a, b, t) := g in
      (a <? oc t)%N && (b <? oc t)%N && (n <=? oc t)%N && gates_wf rest (oe t + 1)
  end.

Lemma add44_gates_wf : gates_wf add44_gates_o 8 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma add44_out_eq : add44_out = [Some 90%N; Some 96%N; Some 99%N; Some 100%N; None; None; None; None].
Proof. vm_compute. reflexivity. Qed.

Lemma add44_gates_length : length add44_gates_o = 31%nat.
Proof. vm_compute. reflexivity. Qed.

Section Run.
Variables emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Hypothesis Hp3 : (3 <= prec)%Z.

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation rnd := (round radix2 fexp (Znearest tie_even)).
Notation two_sum := (Model.two_sum emin prec tie_even).
Notation fast_two_sum := (Model.fast_two_sum emin prec tie_even).

Lemma Hp2 : (2 <= prec)%Z. Proof. lia. Qed.

(** * TwoSum for Fast2Sum *)

Lemma fs_eq_ts : forall a b, format a -> format b -> fs_ok a b -> fast_two_sum a b = two_sum a b.
Proof.
intros a b Fa Fb H.
pose proof (fast_two_sum_ok_exact emin prec Hp2 a b Fa Fb H) as E1.
pose proof (two_sum_exact emin prec Hp2 a b Fa Fb) as [_ E2].
assert (F : fst (fast_two_sum a b) = fst (two_sum a b)) by reflexivity.
destruct (fast_two_sum a b) as [s1 e1], (two_sum a b) as [s2 e2]. cbn in *. f_equal; lra.
Qed.

(* every Fast2Sum gate meets fs_ok in the run where the Fast2Sum gates are TwoSum gates *)
Fixpoint pre_ts (gs : list gate) (s : list R * R) : Prop :=
  match gs with
  | [] => True
  | g :: t =>
      (match g with FS i j => fs_ok (get (fst s) i) (get (fst s) j) | _ => True end) /\
      pre_ts t (step emin prec (tsify g) s)
  end.

Theorem run_ts : forall gs s, Forall format (fst s) -> pre_ts gs s ->
  run emin prec gs s = run emin prec (map tsify gs) s /\ pre emin prec gs s.
Proof.
induction gs as [|g rest IH]; intros [r d] F P; cbn [run pre pre_ts map] in *; [tauto|].
destruct P as [P0 P1].
assert (SE : step emin prec g (r, d) = step emin prec (tsify g) (r, d)).
{ destruct g as [i j|i j|i j]; cbn [tsify]; auto. cbn [step]. cbn [fst] in P0.
  rewrite (fs_eq_ts (get r i) (get r j)); auto; apply Forall_get; auto; apply generic_format_0. }
assert (F' : Forall format (fst (step emin prec (tsify g) (r, d)))) by exact (step_format emin prec (tsify g) (r, d) F).
destruct (IH _ F' P1) as [IH1 IH2].
rewrite SE. split; [exact IH1|]. split; [|exact IH2].
destruct g; cbn [tsify] in *; auto.
Qed.

(** * The values of the objects *)

Definition upd (v : N -> R) (o : N) (x : R) : N -> R := fun o' => if N.eqb o' o then x else v o'.

Fixpoint vals_from (gs : list (kind * N * N * N)) (v : N -> R) : N -> R :=
  match gs with
  | [] => v
  | g :: rest =>
      let '(_, a, b, t) := g in
      let C := v a + v b in
      vals_from rest (upd (upd (upd v (oc t) C) (os t) (rnd C)) (oe t) (C - rnd C))
  end.

Lemma vals_from_old : forall gs v n o, gates_wf gs n = true -> (o < n)%N -> vals_from gs v o = v o.
Proof.
induction gs as [|[[[k a] b] t] rest IH]; intros v n o W Lo; cbn [vals_from gates_wf] in *; auto.
repeat rewrite Bool.andb_true_iff in W. destruct W as [[[Wa Wb] Wn] W].
apply N.leb_le in Wn.
rewrite (IH _ (oe t + 1)%N); auto.
- unfold upd, oc, os, oe in *.
  destruct (N.eqb_spec o (10 + 3 * t)); [lia|]. destruct (N.eqb_spec o (9 + 3 * t)); [lia|].
  destruct (N.eqb_spec o (8 + 3 * t)); [lia|]. reflexivity.
- unfold oe, oc in *. lia.
Qed.

Definition gate_eqs (V : N -> R) (g : kind * N * N * N) : Prop :=
  let '(_, a, b, t) := g in
  V (oc t) = V a + V b /\ V (os t) = rnd (V (oc t)) /\ V (oe t) = V (oc t) - V (os t).

Lemma vals_from_gate : forall gs v n g, gates_wf gs n = true -> In g gs -> gate_eqs (vals_from gs v) g.
Proof.
induction gs as [|[[[k' a'] b'] t'] rest IH]; intros v n [[[k a] b] t] W Hin; cbn in Hin; [contradiction|].
cbn [vals_from gates_wf] in *.
repeat rewrite Bool.andb_true_iff in W. destruct W as [[[Wa Wb] Wn] W].
apply N.ltb_lt in Wa. apply N.ltb_lt in Wb. apply N.leb_le in Wn.
destruct Hin as [E | Hin].
- injection E as -> -> -> ->. unfold gate_eqs.
  set (v' := upd (upd (upd v (oc t) (v a + v b)) (os t) (rnd (v a + v b))) (oe t) (v a + v b - rnd (v a + v b))).
  assert (Hold : forall o, (o < oe t + 1)%N -> vals_from rest v' o = v' o)
    by (intros; eapply vals_from_old; eauto).
  rewrite !Hold by (unfold oc, os, oe in *; lia).
  unfold v', upd. unfold oc, os, oe in *.
  repeat match goal with |- context [N.eqb ?x ?y] => destruct (N.eqb_spec x y); try lia end.
  repeat split; ring.
- eapply IH; eauto.
Qed.

(* all the values are multiples of 2^emin *)
Lemma vals_from_mult : forall gs v, (forall o, mult emin (v o)) -> forall o, mult emin (vals_from gs v o).
Proof.
induction gs as [|[[[k a] b] t] rest IH]; intros v H; cbn [vals_from]; auto.
apply IH. intros o. unfold upd.
destruct (N.eqb o (oe t)); [|destruct (N.eqb o (os t)); [|destruct (N.eqb o (oc t))]]; auto.
- apply mult_minus; [apply mult_plus; auto|]. apply (fmt_emin emin prec). apply generic_format_round;
  auto with typeclass_instances.
- apply (fmt_emin emin prec). apply generic_format_round; auto with typeclass_instances.
- apply mult_plus; auto.
Qed.

(** * The registers along the run hold the values of their objects *)

Definition oval (V : N -> R) (oo : option N) : R := match oo with Some o => V o | None => 0 end.

Lemma map_setr : forall V r i v, map (oval V) (setr r i v) = setn (map (oval V) r) i (oval V v).
Proof. intros V. induction r as [|h t IH]; intros [|i] v; cbn; auto. f_equal. apply IH. Qed.

Lemma get_map : forall V r i, get (map (oval V) r) i = oval V (nth i r None).
Proof. intros V. induction r as [|h t IH]; intros [|i]; cbn; auto. apply IH. Qed.

Fixpoint dsum (V : N -> R) (net : list (kind * nat * nat)) (t : N) : R :=
  match net with
  | [] => 0
  | g :: rest => let '(k, _, _) := g in (match k with KPL => V (oe t) | _ => 0 end) + dsum V rest (t + 1)
  end.

Theorem net_inv : forall V net t r R d,
  R = map (oval V) r -> Forall format R -> reads_ok net t r = true ->
  (forall g, In g (gates_from net t r) -> gate_eqs V g) ->
  run emin prec (map tsify (map net_gate net)) (R, d) = (map (oval V) (regs_after net t r), d + dsum V net t) /\
  (forall k a b t', In (k, a, b, t') (gates_from net t r) -> format (V a) /\ format (V b)) /\
  ((forall a b t', In (KFS, a, b, t') (gates_from net t r) -> fs_ok (V a) (V b)) ->
     pre_ts (map net_gate net) (R, d)).
Proof.
intros V net. induction net as [|[[k i] j] rest IH]; intros t r R d ER FR RO GE.
{ cbn. rewrite ER. split; [f_equal; ring | split; [intros; contradiction | auto]]. }
cbn [reads_ok] in RO.
destruct (nth i r None) as [oi|] eqn:Ei; [|discriminate]. destruct (nth j r None) as [oj|] eqn:Ej; [|discriminate].
repeat rewrite Bool.andb_true_iff in RO. destruct RO as [[[[_ Li] Lj] Nij] RO].
apply Nat.ltb_lt in Li. apply Nat.ltb_lt in Lj. apply Bool.negb_true_iff, Nat.eqb_neq in Nij.
cbn [gates_from] in GE |- *.
assert (Ga : getr r i = oi) by (unfold getr; now rewrite Ei).
assert (Gb : getr r j = oj) by (unfold getr; now rewrite Ej).
rewrite Ga, Gb in *.
destruct (GE _ (or_introl eq_refl)) as [Ec [Es Ee]].
assert (Va : get R i = V oi) by (rewrite ER, get_map, Ei; reflexivity).
assert (Vb : get R j = V oj) by (rewrite ER, get_map, Ej; reflexivity).
assert (Fa : format (V oi)) by (rewrite <- Va; apply Forall_get; auto; apply generic_format_0).
assert (Fb : format (V oj)) by (rewrite <- Vb; apply Forall_get; auto; apply generic_format_0).
assert (ST : step emin prec (tsify (net_gate (k, i, j))) (R, d) =
             (map (oval V) (rstep r (k, i, j) t), d + match k with KPL => V (oe t) | _ => 0 end)).
{ unfold rstep. rewrite !map_setr, <- ER. cbn [oval].
  destruct k; cbn [net_gate tsify step oval]; rewrite Va, Vb.
  - pose proof (two_sum_exact emin prec Hp2 (V oi) (V oj) Fa Fb) as [S1 S2].
    f_equal; [|ring]. f_equal; [f_equal; rewrite S1, Es, Ec; reflexivity|]. rewrite Ee, Es, Ec, <- S1. lra.
  - pose proof (two_sum_exact emin prec Hp2 (V oi) (V oj) Fa Fb) as [S1 S2].
    f_equal; [|ring]. f_equal; [f_equal; rewrite S1, Es, Ec; reflexivity|]. rewrite Ee, Es, Ec, <- S1. lra.
  - f_equal; [f_equal; rewrite Es, Ec; reflexivity|]. rewrite Ee, Es, Ec. ring. }
assert (FR' : Forall format (map (oval V) (rstep r (k, i, j) t))).
{ pose proof (step_format emin prec (tsify (net_gate (k, i, j))) (R, d) FR) as F. rewrite ST in F. exact F. }
assert (GE' : forall g, In g (gates_from rest (t + 1) (rstep r (k, i, j) t)) -> gate_eqs V g)
  by (intros g Hg; apply GE; now right).
destruct (IH (t + 1)%N (rstep r (k, i, j) t) _ (d + match k with KPL => V (oe t) | _ => 0 end) eq_refl FR' RO GE')
  as [IH1 [IH2 IH3]].
split; [|split].
- cbn [map run regs_after dsum]. rewrite ST, IH1. f_equal. ring.
- intros k' a b t' [E | Hin]; [injection E as -> -> -> ->; auto | eapply IH2; eauto].
- intros HF. cbn [map pre_ts]. split.
  + destruct k; cbn [net_gate]; auto. cbn [fst]. rewrite Va, Vb. apply (HF oi oj t). now left.
  + rewrite ST. apply IH3. intros a b t' Hin. apply (HF a b t'). now right.
Qed.

End Run.

(** * Integers for the attributes *)

Definition fieldof (t : att) (k : N) : Z :=
  match k with
  | 0%N => aZ t | 1%N => aS t | 2%N => aM t | 3%N => aV t | 4%N => aH t | 5%N => aN t | 6%N => aL t
  | _ => 0%Z
  end.

Lemma att_zero_ok : att_ok 0 zero_att.
Proof.
unfold att_ok, zero_att; cbn. split; [left; split; reflexivity|].
split; [right; split; [lra | reflexivity]|]. intros H; exfalso; apply H; reflexivity.
Qed.

Theorem sigma_exists : forall (V : N -> R) (emin : Z), (forall o, mult emin (V o)) ->
  forall n : nat, exists sigma : N -> Z, sigma 0%N = 0%Z /\ forall o, (N.to_nat o < n)%nat -> aok sigma V o.
Proof.
intros V emin HM n. induction n as [|n IH].
{ exists (fun _ => 0%Z). split; [reflexivity|]. intros o H; lia. }
destruct IH as [sg [S0 H]].
set (o := N.of_nat n).
assert (T : exists t, att_ok (V o) t /\ (V o = 0 -> t = zero_att)).
{ destruct (Req_dec (V o) 0) as [Z|Z].
  - exists zero_att. rewrite Z. split; [exact att_zero_ok | auto].
  - destruct (att_exists (V o) emin (HM o)) as [t Ht]. exists t. split; [exact Ht | intros; contradiction]. }
destruct T as [t [Ht Hz]].
exists (fun m => if andb (N.leb (va 0 o) m) (N.leb m (va 6 o)) then fieldof t (m - va 0 o) else sg m).
split.
{ unfold va. destruct (N.leb_spec (8 * o + 0 + 1) 0); [lia|]. exact S0. }
intros o' Ho'.
assert (Eatt : forall s1 s2 : N -> Z, (forall k, (k <= 6)%N -> s1 (va k o') = s2 (va k o')) ->
          att_of s1 o' = att_of s2 o').
{ intros s1 s2 E. unfold att_of. rewrite !E by lia. reflexivity. }
destruct (Nat.eq_dec (N.to_nat o') n) as [Eo | Eo].
- (* the new object *)
  assert (Oo : o' = o) by (unfold o; lia). subst o'.
  assert (At : att_of (fun m => if andb (N.leb (va 0 o) m) (N.leb m (va 6 o)) then fieldof t (m - va 0 o)
                                else sg m) o = t).
  { unfold att_of, va.
    repeat match goal with |- context [N.leb ?x ?y] => destruct (N.leb_spec x y); try lia end.
    cbn [andb].
    replace (8 * o + 0 + 1 - (8 * o + 0 + 1))%N with 0%N by lia.
    replace (8 * o + 1 + 1 - (8 * o + 0 + 1))%N with 1%N by lia.
    replace (8 * o + 2 + 1 - (8 * o + 0 + 1))%N with 2%N by lia.
    replace (8 * o + 3 + 1 - (8 * o + 0 + 1))%N with 3%N by lia.
    replace (8 * o + 4 + 1 - (8 * o + 0 + 1))%N with 4%N by lia.
    replace (8 * o + 5 + 1 - (8 * o + 0 + 1))%N with 5%N by lia.
    replace (8 * o + 6 + 1 - (8 * o + 0 + 1))%N with 6%N by lia.
    destruct t; reflexivity. }
  unfold aok. rewrite At. split; auto.
- (* an older object: its variables are below those of o *)
  assert (Lo : (N.to_nat o' < n)%nat) by lia.
  destruct (H o' Lo) as [H1 H2]. unfold aok.
  rewrite (Eatt _ sg). { split; auto. }
  intros k Hk. unfold va, o.
  destruct (N.leb_spec (8 * N.of_nat n + 0 + 1) (8 * o' + k + 1)); [|reflexivity]. lia.
Qed.
