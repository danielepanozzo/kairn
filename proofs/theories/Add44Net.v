(* Part of the proof of the four-limb sum add_4_4 (Add44.v), from experiments/expansion4
   (README.md, "The proof route").

   Accumulation networks as programs over registers. A network is a list of gates on a list of
   registers holding numbers of the format: TS i j replaces (r_i, r_j) by TwoSum (r_i, r_j), FS i j by
   Fast2Sum (r_i, r_j), and PL i j replaces r_i by RN (r_i + r_j) and r_j by 0, adding the rounding
   error r_i + r_j - RN (r_i + r_j) to a separate accumulator d (the error the network drops). The
   functions TwoSum and Fast2Sum are those of the library's generated model (proofs/gen/Model.v), so
   that a network written here computes what the library's listings would.

   Proved here, for every network and every precision >= 2 (no axiom): the value of the registers plus
   d is invariant along a run, provided every Fast2Sum gate meets one of its exactness conditions at
   its step. The conditions are: |b| <= |a|, or a = 0, or b = 0 (from EFT.v), or the exponent
   condition mag b <= mag a (Fast2Sum_mag_exact below; the textbook result, Handbook of
   Floating-Point Arithmetic, 2nd ed., section 4.3, radix 2). *)
From Stdlib Require Import Reals ZArith Lia Lra List.
From Flocq Require Import Core Plus_error.
From Kairn.Gen Require Import Model Statements.
From Kairn Require Import Format EFT.
Import ListNotations.
Open Scope R_scope.

Inductive gate : Type :=
  | TS (i j : nat)
  | FS (i j : nat)
  | PL (i j : nat).

Fixpoint setn (r : list R) (i : nat) (v : R) : list R :=
  match r, i with
  | [], _ => []
  | _ :: t, O => v :: t
  | h :: t, S k => h :: setn t k v
  end.

Definition get (r : list R) (i : nat) : R := nth i r 0.

Fixpoint lsum (r : list R) : R :=
  match r with
  | [] => 0
  | h :: t => h + lsum t
  end.

Lemma setn_length : forall r i v, length (setn r i v) = length r.
Proof. induction r as [|h t IH]; intros [|k] v; simpl; auto. Qed.

Lemma get_setn_same : forall r i v, (i < length r)%nat -> get (setn r i v) i = v.
Proof.
induction r as [|h t IH]; intros [|k] v H; simpl in *; try lia; auto.
unfold get in *. simpl. apply IH. lia.
Qed.

Lemma get_setn_other : forall r i k v, i <> k -> get (setn r i v) k = get r k.
Proof.
induction r as [|h t IH]; intros [|i'] [|k'] v H; simpl; auto; try lia.
unfold get in *. simpl. apply IH. lia.
Qed.

Lemma lsum_setn : forall r i v, (i < length r)%nat -> lsum (setn r i v) = lsum r - get r i + v.
Proof.
induction r as [|h t IH]; intros [|k] v H; simpl in *; try lia.
- unfold get. simpl. ring.
- rewrite IH by lia. unfold get. simpl. ring.
Qed.

Lemma Forall_setn : forall (P : R -> Prop) r i v, Forall P r -> P v -> Forall P (setn r i v).
Proof.
induction r as [|h t IH]; intros i v Hr Hv; simpl; auto.
inversion Hr; subst. destruct i; constructor; auto.
Qed.

Lemma Forall_get : forall (P : R -> Prop) r i, Forall P r -> P 0 -> P (get r i).
Proof.
intros P r i Hr H0. unfold get. revert i. induction Hr as [|h t Hh Ht IH]; intros [|k]; simpl; auto.
Qed.

Section Run.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Hypothesis Hp : (2 <= prec)%Z.

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation rnd := (round radix2 fexp (Znearest tie_even)).
Notation two_sum := (Model.two_sum emin prec tie_even).
Notation fast_two_sum := (Model.fast_two_sum emin prec tie_even).

Definition step (g : gate) (s : list R * R) : list R * R :=
  let (r, d) := s in
  match g with
  | TS i j => let p := two_sum (get r i) (get r j) in (setn (setn r i (fst p)) j (snd p), d)
  | FS i j => let p := fast_two_sum (get r i) (get r j) in (setn (setn r i (fst p)) j (snd p), d)
  | PL i j => let v := rnd (get r i + get r j) in (setn (setn r i v) j 0, d + (get r i + get r j - v))
  end.

Fixpoint run (gs : list gate) (s : list R * R) : list R * R :=
  match gs with
  | [] => s
  | g :: t => run t (step g s)
  end.

(* The exactness conditions of Fast2Sum used below. *)
Definition fs_ok (a b : R) : Prop :=
  a = 0 \/ b = 0 \/ Rabs b <= Rabs a \/ (mag radix2 b <= mag radix2 a)%Z.

(* Every Fast2Sum gate of the run meets fs_ok at its step. *)
Fixpoint pre (gs : list gate) (s : list R * R) : Prop :=
  match gs with
  | [] => True
  | g :: t =>
      (match g with FS i j => fs_ok (get (fst s) i) (get (fst s) j) | _ => True end) /\ pre t (step g s)
  end.

Definition gate_wf (n : nat) (g : gate) : Prop :=
  match g with
  | TS i j | FS i j | PL i j => (i < n)%nat /\ (j < n)%nat /\ i <> j
  end.

Lemma rnd_fmt : forall x, format x -> rnd x = x.
Proof. intros x Fx. apply round_generic; auto with typeclass_instances. Qed.
Lemma rnd_zero : rnd 0 = 0.
Proof. apply round_0; auto with typeclass_instances. Qed.

(* Multiples of a power of two (the same as UpwardKRealPasses.v's, restated here). *)
Definition multk (e : Z) (x : R) : Prop := exists n : Z, x = IZR n * bpow radix2 e.

Lemma multk_add : forall e x y, multk e x -> multk e y -> multk e (x + y).
Proof. intros e x y [a Ha] [b Hb]. exists (a + b)%Z. rewrite Ha, Hb, plus_IZR. ring. Qed.
Lemma multk_opp : forall e x, multk e x -> multk e (- x).
Proof. intros e x [a Ha]. exists (- a)%Z. rewrite Ha, opp_IZR. ring. Qed.
Lemma multk_sub : forall e x y, multk e x -> multk e y -> multk e (x - y).
Proof. intros e x y Hx Hy. unfold Rminus. apply multk_add; [exact Hx | now apply multk_opp]. Qed.
Lemma multk_abs : forall e x, multk e x -> multk e (Rabs x).
Proof. intros e x Hx. unfold Rabs. destruct (Rcase_abs x); [now apply multk_opp | exact Hx]. Qed.
Lemma multk_fmt : forall e x, format x -> (e <= cexp radix2 fexp x)%Z -> multk e x.
Proof. intros e x Fx H. destruct (ex_shift radix2 fexp x e Fx H) as [n Hn]. now exists n. Qed.
Lemma multk_bpow : forall e e', (e <= e')%Z -> multk e (bpow radix2 e').
Proof.
intros e e' H. exists (Zpower radix2 (e' - e)). rewrite IZR_Zpower by lia.
rewrite <- bpow_plus. f_equal. ring.
Qed.
Lemma fmt_multk : forall e x, (emin <= e)%Z -> multk e x -> Rabs x <= bpow radix2 (e + prec) ->
  format x.
Proof. intros e x He [n Hn] H. subst x. now apply (format_multiple emin prec). Qed.
Lemma multk_gap : forall e X r, multk e X -> multk e r -> X - bpow radix2 e < r -> r < X -> False.
Proof.
intros e X r [a Ha] [c Hc] H1 H2. subst X r.
assert (Hb : 0 < bpow radix2 e) by apply bpow_gt_0.
assert (K1 : (c < a)%Z).
{ apply lt_IZR. apply Rmult_lt_reg_r with (bpow radix2 e); assumption. }
assert (K2 : (a - 1 < c)%Z).
{ apply lt_IZR. apply Rmult_lt_reg_r with (bpow radix2 e); [assumption|].
  rewrite minus_IZR.
  replace ((IZR a - IZR 1) * bpow radix2 e) with (IZR a * bpow radix2 e - bpow radix2 e)
    by (simpl; ring).
  exact H1. }
lia.
Qed.

(* Fast2Sum is exact in radix 2 when the exponent of b is not above that of a. The case |b| <= |a|
   is EFT.v's. Otherwise a and b lie in one binade [2^(E-1), 2^E) and are multiples of 2^k, k the
   exponent of their last place. If |a + b| <= 2^(k + prec), a + b is a number of the format and s =
   a + b. Otherwise s is a multiple of 2^k too, the error d = s - (a + b) is at most 2^k (half an ulp
   of a number below 2^(E+1)), |b| <= 2^E - 2^k, so s - a = b + d is a multiple of 2^k of magnitude
   at most 2^E: a number of the format, and so is b - (s - a) = - d. *)
Lemma Fast2Sum_mag_exact :
  forall a b, format a -> format b -> a <> 0 -> b <> 0 -> (mag radix2 b <= mag radix2 a)%Z ->
  fst (fast_two_sum a b) + snd (fast_two_sum a b) = a + b.
Proof.
intros a b Fa Fb Ha Hb Hm.
destruct (Rle_or_lt (Rabs b) (Rabs a)) as [Hab|Hab].
{ now apply (fast_two_sum_exact emin prec Hp a b Fa Fb Hab). }
assert (Hm' : (mag radix2 a <= mag radix2 b)%Z) by (apply mag_le_abs; [exact Ha | lra]).
assert (Hgt := mag_generic_gt radix2 fexp b Hb Fb).
set (k := cexp radix2 fexp b) in *.
assert (Hk : (emin <= k)%Z) by (unfold k, cexp, FLT_exp; lia).
assert (HkE : (mag radix2 b <= k + prec)%Z) by (unfold k, cexp, FLT_exp; lia).
assert (Ma : multk k a) by (apply multk_fmt; [exact Fa | unfold k, cexp, FLT_exp; lia]).
assert (Mb : multk k b) by (apply multk_fmt; [exact Fb | unfold k; lia]).
assert (Bb := bpow_mag_gt radix2 b).
assert (Bk : 0 < bpow radix2 k) by apply bpow_gt_0.
(* |b| <= 2^E - 2^k *)
assert (Gb : Rabs b <= bpow radix2 (mag radix2 b) - bpow radix2 k).
{ destruct (Rle_or_lt (Rabs b) (bpow radix2 (mag radix2 b) - bpow radix2 k)) as [G|G]; [exact G|].
  exfalso. apply (multk_gap k (bpow radix2 (mag radix2 b)) (Rabs b)); auto.
  - apply multk_bpow. lia.
  - now apply multk_abs. }
assert (BE : bpow radix2 (mag radix2 b) <= bpow radix2 (k + prec)) by (apply bpow_le; lia).
unfold Model.fast_two_sum. cbn [fst snd].
destruct (Rle_or_lt (Rabs (a + b)) (bpow radix2 (k + prec))) as [Hs|Hs].
- (* a + b is a number of the format *)
  assert (F : format (a + b)) by (apply (fmt_multk k); [exact Hk | now apply multk_add | exact Hs]).
  rewrite (rnd_fmt (a + b) F).
  replace (a + b - a) with b by ring. rewrite (rnd_fmt b Fb), Rminus_diag, rnd_zero. ring.
- set (s := rnd (a + b)).
  assert (Fs : format s) by (apply generic_format_round; auto with typeclass_instances).
  assert (Fk : format (bpow radix2 (k + prec))) by (apply generic_format_bpow; unfold FLT_exp; lia).
  assert (Ls : bpow radix2 (k + prec) <= Rabs s).
  { unfold s. apply abs_round_ge_generic. all: try (now auto with typeclass_instances). all: lra. }
  assert (Ms : multk k s).
  { apply multk_fmt; [exact Fs|].
    assert (M : (k + prec + 1 <= mag radix2 s)%Z).
    { apply mag_ge_bpow. now replace (k + prec + 1 - 1)%Z with (k + prec)%Z by ring. }
    unfold cexp, FLT_exp. lia. }
  (* the error of s *)
  assert (Hd : Rabs (s - (a + b)) <= bpow radix2 k).
  { assert (Hab' : Rabs (a + b) <= bpow radix2 (mag radix2 b + 1)).
    { rewrite bpow_plus. change (bpow radix2 1) with 2.
      generalize (Rabs_triang a b). lra. }
    generalize (round_error_bpow emin prec tie_even (a + b) (mag radix2 b + 1) Hab'). intros R.
    fold s in R.
    assert (L : bpow radix2 (Z.max (mag radix2 b + 1 - prec) emin) <= bpow radix2 (k + 1)).
    { apply bpow_le. unfold k, cexp, FLT_exp in *. lia. }
    rewrite bpow_plus in L. change (bpow radix2 1) with 2 in L. lra. }
  assert (Fz : format (s - a)).
  { apply (fmt_multk k); [exact Hk | now apply multk_sub |].
    replace (s - a) with (b + (s - (a + b))) by ring.
    generalize (Rabs_triang b (s - (a + b))). lra. }
  rewrite (rnd_fmt (s - a) Fz).
  assert (Fe : format (b - (s - a))).
  { apply (fmt_multk k); [exact Hk | apply multk_sub; [exact Mb | now apply multk_sub] |].
    replace (b - (s - a)) with (- (s - (a + b))) by ring. rewrite Rabs_Ropp.
    assert (bpow radix2 k <= bpow radix2 (k + prec)) by (apply bpow_le; lia). lra. }
  rewrite (rnd_fmt (b - (s - a)) Fe). ring.
Qed.

Lemma fast_two_sum_ok_exact :
  forall a b, format a -> format b -> fs_ok a b ->
  fst (fast_two_sum a b) + snd (fast_two_sum a b) = a + b.
Proof.
intros a b Fa Fb [Ha | [Hb | [Hab | Hm]]].
- subst a. unfold Model.fast_two_sum. cbn [fst snd].
  rewrite Rplus_0_l, !(rnd_fmt b Fb), Rminus_0_r, !(rnd_fmt b Fb), Rminus_diag, rnd_zero. ring.
- subst b. unfold Model.fast_two_sum. cbn [fst snd].
  rewrite Rplus_0_r, !(rnd_fmt a Fa), Rminus_diag, rnd_zero, Rminus_0_l, Ropp_0, rnd_zero. ring.
- now apply (fast_two_sum_exact emin prec Hp a b Fa Fb Hab).
- destruct (Req_dec a 0) as [Ha | Ha].
  + subst a. unfold Model.fast_two_sum. cbn [fst snd].
    rewrite Rplus_0_l, !(rnd_fmt b Fb), Rminus_0_r, !(rnd_fmt b Fb), Rminus_diag, rnd_zero. ring.
  + destruct (Req_dec b 0) as [Hb | Hb].
    * subst b. unfold Model.fast_two_sum. cbn [fst snd].
      rewrite Rplus_0_r, !(rnd_fmt a Fa), Rminus_diag, rnd_zero, Rminus_0_l, Ropp_0, rnd_zero. ring.
    * now apply Fast2Sum_mag_exact.
Qed.

Lemma fmt_fst_two_sum : forall a b, format (fst (two_sum a b)).
Proof. intros. unfold Model.two_sum. cbn. apply generic_format_round; auto with typeclass_instances. Qed.
Lemma fmt_snd_two_sum : forall a b, format (snd (two_sum a b)).
Proof. intros. unfold Model.two_sum. cbn. apply generic_format_round; auto with typeclass_instances. Qed.
Lemma fmt_fst_fast_two_sum : forall a b, format (fst (fast_two_sum a b)).
Proof. intros. unfold Model.fast_two_sum. cbn. apply generic_format_round; auto with typeclass_instances. Qed.
Lemma fmt_snd_fast_two_sum : forall a b, format (snd (fast_two_sum a b)).
Proof. intros. unfold Model.fast_two_sum. cbn. apply generic_format_round; auto with typeclass_instances. Qed.

Lemma format_0' : format 0.
Proof. apply generic_format_0. Qed.

Lemma step_format : forall g s, Forall format (fst s) -> Forall format (fst (step g s)).
Proof.
intros [i j|i j|i j] [r d] H; cbn [step fst snd] in *; repeat apply Forall_setn; auto using fmt_fst_two_sum,
  fmt_snd_two_sum, fmt_fst_fast_two_sum, fmt_snd_fast_two_sum, format_0'.
apply generic_format_round; auto with typeclass_instances.
Qed.

Lemma step_length : forall g s, length (fst (step g s)) = length (fst s).
Proof. intros [i j|i j|i j] [r d]; cbn [step fst snd]; now rewrite !setn_length. Qed.

(* One gate keeps the value of the registers plus d. *)
Lemma step_value :
  forall g s, gate_wf (length (fst s)) g -> Forall format (fst s) ->
  (match g with FS i j => fs_ok (get (fst s) i) (get (fst s) j) | _ => True end) ->
  lsum (fst (step g s)) + snd (step g s) = lsum (fst s) + snd s.
Proof.
intros [i j|i j|i j] [r d] [Hi [Hj Hij]] Hf Hok; cbn [step fst snd length] in *.
- rewrite lsum_setn by (now rewrite setn_length).
  rewrite lsum_setn by exact Hi.
  rewrite get_setn_other by auto.
  assert (E : fst (two_sum (get r i) (get r j)) + snd (two_sum (get r i) (get r j)) = get r i + get r j).
  { apply (two_sum_exact emin prec Hp); apply Forall_get; auto using format_0'. }
  lra.
- rewrite lsum_setn by (now rewrite setn_length).
  rewrite lsum_setn by exact Hi.
  rewrite get_setn_other by auto.
  assert (E : fst (fast_two_sum (get r i) (get r j)) + snd (fast_two_sum (get r i) (get r j)) = get r i + get r j).
  { apply fast_two_sum_ok_exact; auto; apply Forall_get; auto using format_0'. }
  lra.
- rewrite lsum_setn by (now rewrite setn_length).
  rewrite lsum_setn by exact Hi.
  rewrite get_setn_other by auto.
  ring.
Qed.

(* A run keeps the value of the registers plus d, if every gate is well formed and every Fast2Sum
   gate meets its condition. *)
Theorem run_value :
  forall gs s, Forall (gate_wf (length (fst s))) gs -> Forall format (fst s) -> pre gs s ->
  lsum (fst (run gs s)) + snd (run gs s) = lsum (fst s) + snd s.
Proof.
induction gs as [|g t IH]; intros s Hw Hf Hpre; cbn [run pre] in *; auto.
inversion Hw as [|? ? Hg Ht]; subst. destruct Hpre as [Hok Hpre].
rewrite IH.
- now apply step_value.
- rewrite step_length. exact Ht.
- now apply step_format.
- exact Hpre.
Qed.

(* Writes: a gate changes only its two registers. *)
Definition writes (g : gate) (k : nat) : bool :=
  match g with TS i j | FS i j | PL i j => Nat.eqb i k || Nat.eqb j k end.

Lemma step_get_other : forall g s k, writes g k = false -> get (fst (step g s)) k = get (fst s) k.
Proof.
intros [i j|i j|i j] [r d] k H; cbn [step fst snd writes] in *; apply Bool.orb_false_elim in H; destruct H as [H1 H2];
  apply Nat.eqb_neq in H1; apply Nat.eqb_neq in H2; now rewrite !get_setn_other.
Qed.

Lemma run_get_other : forall gs s k, forallb (fun g => negb (writes g k)) gs = true ->
  get (fst (run gs s)) k = get (fst s) k.
Proof.
induction gs as [|g t IH]; intros s k H; simpl in *; auto.
apply andb_prop in H. destruct H as [H1 H2]. rewrite IH by auto.
apply step_get_other. now apply Bool.negb_true_iff.
Qed.

(* After PL i k, register k holds 0. *)
Lemma step_PL_zero : forall i k s, (k < length (fst s))%nat -> i <> k -> get (fst (step (PL i k) s)) k = 0.
Proof.
intros i k [r d] H Hik. cbn [step fst snd] in *. rewrite get_setn_same; auto. now rewrite setn_length.
Qed.

Lemma run_app : forall g1 g2 s, run (g1 ++ g2) s = run g2 (run g1 s).
Proof. induction g1 as [|g t IH]; intros; simpl; auto. Qed.

End Run.
