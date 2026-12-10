(* Round-up expansions of k limbs, for every k, in the real model: the sum's network gives P_hyp,
   so the guarded sum takes at most k - 2 passes and never its fallback (docs/developer/design/
   upward-k.md, "The invariant, its test and its fallback"). Model and definitions: UpwardKReal.v;
   the passes and the renormalization of aligned lists: UpwardKRealPasses.v.

   Proved, for every k >= 3 and every m (the number of gathered levels), with canonical operands
   x and y of k limbs, under two hypotheses on the precision:
   - (4 <= prec), used once, for the head sum (head_mult);
   - 2k + 1 <= 2^prec, used for the levels (gather_lev): below a level t_j the sum of the lower
     levels is more than -(n_j + 4) ulp(t_j), with n_j <= 2j - 1 <= 2k - 3 the errors that the
     level carries down, so it is more than -2^prec ulp(t_j).
   These are hypotheses of the proof, not of the network: experiments/upward-k/py/p1/
   check_levels.py measured P_hyp, head_mult, lev_ok and lev_aligned with no failure at
   precisions 2 and 3, where 4 <= prec fails, and at precision 4 with k = 8, where 2k + 1 <= 2^prec
   fails; the sum below a level never reached -2 ulp(t_j) (results/p1/). Both hold in binary32
   (k <= 2^23 - 1) and binary64 (k <= 2^52 - 1). No hypothesis on underflow: every bound is a
   quantum argument in FLT, gradual underflow included.

   The proof:
   - heads_ok: the heads s0 = RU(x0 + y0), c_1, ..., c_(k-1) are numbers of F, <= 0, and every
     tail of the cascade sums to more than -ulp of the limb above it (ctails), by the cascade's
     chain D_i >= D_(i-1) - c_i (casc_ok);
   - zipw_ok: the pairs (S_i, E_i) = two_sum_nonpos(x_i, y_i) are exact, E_i > -ulp(S_i), and the
     pairs below sum to more than -2 ulp(S_i) (the operands' tails, ulp(x_i), ulp(y_i) <= ulp(S_i));
   - gather_lev: the levels t_1, ..., t_k are <= 0 and lev_ok: the sum below each t_j is more than
     -2^prec ulp(t_j); so the levels are aligned (lev_aligned): each t_j is a multiple of the ulp
     of the vector sum of the levels below it;
   - head_mult: s0 is a multiple of ulp(t_1), as |t_1| < |c_1| + ulp(x_0) + ulp(y_0): either
     |t_1| <= |s0|, or the head sum cancels and s0 is a multiple of the smaller head's ulp, which
     is at least ulp(t_1);
   - add_k_P: so (v, g) = two_sum(s0, t_1) are multiples of ulp(t_1), the terms g, t_2, ..., t_k
     are aligned, v is a multiple of the ulp of their vector sum (if that sum exceeds
     2^prec ulp(t_1), g is not zero, s0 + t_1 is not in F, and ulp(v) is large enough), and
     UpwardKRealPasses.top_P gives P_hyp;
   - gadd_k_passes: with UpwardKRealPasses.gadd_from_P, the guarded sum returns the i-th pass of
     the network's result for some i <= k - 2, canonical and of the network's value exactly. *)
From Stdlib Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core Plus_error.
From Kairn Require Import Format.
From Kairn Require Upward2RealSum.
From Kairn Require Import UpwardKReal UpwardKRealSum UpwardKRealInvariant UpwardKRealGuard.
From Kairn Require Import UpwardKRealPasses.
Import ListNotations.
Open Scope R_scope.

Section Net.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation RU := (round radix2 fexp Zceil).
Notation unorm := (Upward2RealSum.upper_normalized emin prec).
Notation two_sum := (Upward2RealSum.two_sum emin prec).
Notation two_sum_nonpos := (Upward2RealSum.two_sum_nonpos emin prec).
Notation add_up := (Upward2RealSum.add_up emin prec).
Notation sub_up := (Upward2RealSum.sub_up emin prec).
Notation rusum_from := (UpwardKReal.rusum_from emin prec).
Notation rusum_left := (UpwardKReal.rusum_left emin prec).
Notation casc := (UpwardKReal.casc emin prec).
Notation heads := (UpwardKReal.heads emin prec).
Notation tsn_from := (UpwardKReal.tsn_from emin prec).
Notation gather := (UpwardKReal.gather emin prec).
Notation vsum := (UpwardKReal.vsum emin prec).
Notation renorm := (UpwardKReal.renorm emin prec).
Notation canonical_k := (UpwardKReal.canonical_k emin prec).
Notation add_k := (UpwardKReal.add_k emin prec).
Notation gadd := (UpwardKReal.gadd emin prec).
Notation mult := UpwardKRealPasses.mult.
Notation qe := (UpwardKRealPasses.qe emin prec).
Notation aligned := (UpwardKRealPasses.aligned emin prec).
Notation P_hyp := (UpwardKRealPasses.P_hyp emin prec).
Notation guarded := (UpwardKRealPasses.guarded emin prec).

Notation Hprec := (UpwardKRealPasses.Hprec prec).
Notation RUf := (UpwardKRealPasses.RUf emin prec).
Notation RUge := (UpwardKRealPasses.RUge emin prec).
Notation RUleast := (UpwardKRealPasses.RUleast emin prec).
Notation RUid := (UpwardKRealPasses.RUid emin prec).
Notation RUnp := (UpwardKRealPasses.RUnp emin prec).
Notation RU_gap := (UpwardKRealPasses.RU_gap emin prec).
Notation qe_ge := (UpwardKRealPasses.qe_ge emin prec).
Notation qe_le := (UpwardKRealPasses.qe_le emin prec).
Notation qe_lt_p := (UpwardKRealPasses.qe_lt_p emin prec).
Notation qe_of_big := (UpwardKRealPasses.qe_of_big emin prec).
Notation qe_normal := (UpwardKRealPasses.qe_normal emin prec).
Notation abs_lt_qe := (UpwardKRealPasses.abs_lt_qe emin prec).
Notation ulp_qe := (UpwardKRealPasses.ulp_qe emin prec).
Notation mult_qe := (UpwardKRealPasses.mult_qe emin prec).
Notation mult_self := (UpwardKRealPasses.mult_self emin prec).
Notation RU_mult := (UpwardKRealPasses.RU_mult emin prec).
Notation fmt_mult := (UpwardKRealPasses.fmt_mult emin prec).
Notation bpow_fmt := (UpwardKRealPasses.bpow_fmt emin prec).
Notation unorm_np := (UpwardKRealPasses.unorm_np emin prec).
Notation canon_cons2 := (UpwardKRealPasses.canon_cons2 emin prec).
Notation tail_window := (UpwardKRealPasses.tail_window emin prec).
Notation vsum_ge_sum := (UpwardKRealPasses.vsum_ge_sum emin prec).
Notation two_sum_exact0 := (UpwardKRealPasses.two_sum_exact0 emin prec).

Lemma bpow_p2 : forall e, bpow radix2 (e + 2) = 4 * bpow radix2 e.
Proof. intros e. rewrite bpow_plus. change (bpow radix2 2) with 4. ring. Qed.

Lemma bpow_of_Z : forall e n, (0 <= e)%Z -> (n <= 2 ^ e)%Z -> IZR n <= bpow radix2 e.
Proof. intros e n He H. rewrite <- IZR_Zpower by exact He. apply IZR_le. exact H. Qed.

(** * Lists *)

Lemma lsum_lb : forall B l, Forall (fun e => - B < e <= 0) l -> - INR (length l) * B <= lsum l.
Proof.
intros B. induction l as [|a l IH]; intros H; cbn [lsum length]; [simpl; lra|].
assert (Ha := Forall_inv H). generalize (IH (Forall_inv_tail H)). rewrite S_INR. lra.
Qed.

Lemma canon_tail_np : forall z a, canonical_k (a :: z) -> Forall le0r z.
Proof.
induction z as [|b z IH]; intros a C; [constructor|].
destruct (canon_cons2 _ _ _ C) as [Fa [Fb [N C']]].
constructor; [exact (unorm_np _ _ Fa N) | exact (IH b C')].
Qed.

(** * Left sums *)

Lemma rusum_from_le : forall l acc, format acc -> Forall le0r l -> rusum_from acc l <= acc.
Proof.
induction l as [|t l IH]; intros acc Fa Nl; cbn [UpwardKReal.rusum_from]; [lra|].
assert (Nt : t <= 0) by exact (Forall_inv Nl).
assert (K : add_up acc t <= acc).
{ unfold Upward2RealSum.add_up. apply RUleast; [exact Fa | lra]. }
generalize (IH (add_up acc t) (UpwardKRealSum.add_up_fmt emin prec acc t) (Forall_inv_tail Nl)).
lra.
Qed.

Lemma rusum_left_np : forall l, Forall format l -> Forall le0r l -> rusum_left l <= 0.
Proof.
intros [|a l] Fl Nl; cbn [UpwardKReal.rusum_left]; [lra|].
assert (Na : a <= 0) by exact (Forall_inv Nl).
generalize (rusum_from_le l a (Forall_inv Fl) (Forall_inv_tail Nl)). lra.
Qed.

Lemma rusum_left_le2 : forall c s l, format c -> format s -> c <= 0 -> s <= 0 -> Forall le0r l ->
  rusum_left (c :: s :: l) <= c /\ rusum_left (c :: s :: l) <= s.
Proof.
intros c s l Fc Fs Hc Hs Nl. cbn [UpwardKReal.rusum_left UpwardKReal.rusum_from].
assert (K1 : add_up c s <= c) by (unfold Upward2RealSum.add_up; apply RUleast; [exact Fc | lra]).
assert (K2 : add_up c s <= s) by (unfold Upward2RealSum.add_up; apply RUleast; [exact Fs | lra]).
generalize (rusum_from_le l (add_up c s) (UpwardKRealSum.add_up_fmt emin prec c s) Nl). lra.
Qed.

(* The chain of two_sum_nonpos of a gathered level: exact, its result is at most each term, and
   its errors are more than -ulp of its result. *)
Lemma tsn_chain : forall l acc, format acc -> acc <= 0 -> Forall format l -> Forall le0r l ->
  fst (tsn_from acc l) + lsum (snd (tsn_from acc l)) = acc + lsum l /\
  format (fst (tsn_from acc l)) /\ fst (tsn_from acc l) <= acc /\
  Forall format (snd (tsn_from acc l)) /\ length (snd (tsn_from acc l)) = length l /\
  Forall (fun e => - bpow radix2 (qe (fst (tsn_from acc l))) < e <= 0) (snd (tsn_from acc l)).
Proof.
induction l as [|t l IH]; intros acc Fa Ha Fl Nl.
- cbn [UpwardKReal.tsn_from fst snd lsum length].
  split; [ring|]. split; [exact Fa|]. split; [lra|]. split; [constructor|].
  split; [reflexivity | constructor].
- assert (Ft := Forall_inv Fl). assert (Nt : t <= 0) by exact (Forall_inv Nl).
  cbn [UpwardKReal.tsn_from].
  destruct (two_sum_nonpos acc t) as [a e] eqn:E.
  destruct (Upward2RealSum.two_sum_nonpos_spec emin prec acc t a e Fa Ft Ha Nt E) as [Hs He].
  assert (Fa' : format a) by (rewrite Hs; apply RUf).
  assert (Ha' : a <= acc) by (rewrite Hs; apply RUleast; [exact Fa | lra]).
  assert (Ex : a + e = acc + t).
  { generalize (Upward2RealSum.two_sum_nonpos_exact emin prec acc t Fa Ft Ha Nt). rewrite E.
    cbn [fst snd]. intros H; exact H. }
  assert (Fe : format e) by (rewrite He; apply RUf).
  assert (Ge : - bpow radix2 (qe a) < e).
  { generalize (RU_gap (acc + t)). rewrite <- Hs. lra. }
  assert (Ge0 : e <= 0) by (generalize (RUge (acc + t)); rewrite <- Hs; lra).
  generalize (IH a Fa' ltac:(lra) (Forall_inv_tail Fl) (Forall_inv_tail Nl)).
  destruct (tsn_from a l) as [r es]. cbn [fst snd lsum length].
  intros [X1 [X2 [X3 [X4 [X5 X6]]]]].
  assert (Q : (qe a <= qe r)%Z).
  { apply qe_le. rewrite 2!Rabs_left1 by lra. lra. }
  assert (B : bpow radix2 (qe a) <= bpow radix2 (qe r)) by (apply bpow_le; exact Q).
  split; [lra|]. split; [exact X2|]. split; [lra|]. split; [constructor; assumption|].
  split; [lia|]. constructor; [split; lra | exact X6].
Qed.

Lemma tsn_from_le_first : forall c s l, format c -> c <= 0 -> format s -> s <= 0 ->
  Forall format l -> Forall le0r l -> fst (tsn_from c (s :: l)) <= s.
Proof.
intros c s l Fc Hc Fs Hs Fl Nl. cbn [UpwardKReal.tsn_from].
destruct (two_sum_nonpos c s) as [a e] eqn:E.
destruct (Upward2RealSum.two_sum_nonpos_spec emin prec c s a e Fc Fs Hc Hs E) as [Ha _].
assert (Fa : format a) by (rewrite Ha; apply RUf).
assert (K : a <= s) by (rewrite Ha; apply RUleast; [exact Fs | lra]).
generalize (proj1 (proj2 (proj2 (tsn_chain l a Fa ltac:(lra) Fl Nl)))).
destruct (tsn_from a l) as [r es]. cbn [fst]. intros H. lra.
Qed.

(** * The heads *)

Fixpoint ctails (l : list R) : Prop :=
  match l with
  | [] => True
  | c :: l' => - bpow radix2 (qe c) < lsum l' /\ ctails l'
  end.

Lemma casc_ok : forall j b n prev, format b -> b + n - prev <= 0 ->
  Forall format (casc b n prev j) /\ Forall le0r (casc b n prev j) /\ ctails (casc b n prev j) /\
  b + n - prev <= lsum (casc b n prev j).
Proof.
induction j as [|j IH]; intros b n prev Fb H.
- cbn [UpwardKReal.casc lsum ctails]. split; [constructor|]. split; [constructor|].
  split; [exact I | lra].
- cbn [UpwardKReal.casc].
  set (n' := sub_up n prev). set (c := add_up b n').
  assert (K : n' <= - b).
  { unfold n', Upward2RealSum.sub_up. apply RUleast; [now apply generic_format_opp | lra]. }
  assert (Kn : n - prev <= n') by (unfold n', Upward2RealSum.sub_up; apply RUge).
  assert (Kc : b + n' <= c) by (unfold c, Upward2RealSum.add_up; apply RUge).
  assert (Kc0 : c <= 0) by (unfold c, Upward2RealSum.add_up; apply RUnp; lra).
  assert (Fc : format c) by (unfold c; apply (UpwardKRealSum.add_up_fmt emin prec)).
  assert (Gc : c - bpow radix2 (qe c) < b + n') by (unfold c, Upward2RealSum.add_up; apply RU_gap).
  destruct (IH b n' c Fb ltac:(lra)) as [F [N [T L]]].
  split; [constructor; assumption|]. split; [constructor; [exact Kc0 | exact N]|].
  split; [split; [lra | exact T]|]. cbn [lsum]. lra.
Qed.

Lemma heads_ok : forall x0 y0 n, format x0 -> format y0 -> (2 <= n)%nat ->
  fst (heads x0 y0 n) = RU (x0 + y0) /\
  hd 0 (snd (heads x0 y0 n)) = RU (x0 + y0 - RU (x0 + y0)) /\
  Forall format (snd (heads x0 y0 n)) /\ Forall le0r (snd (heads x0 y0 n)) /\
  ctails (snd (heads x0 y0 n)) /\ length (snd (heads x0 y0 n)) = n.
Proof.
intros x0 y0 n F0 G0 Hn. unfold UpwardKReal.heads.
destruct (two_sum x0 y0) as [s c1] eqn:E.
destruct (Upward2RealSum.two_sum_spec emin prec x0 y0 s c1 F0 G0 E) as [Hs Hc].
assert (Fc : format c1) by (rewrite Hc; apply RUf).
assert (Gc0 : x0 + y0 - s <= c1) by (rewrite Hc; apply RUge).
assert (Nc : c1 <= 0).
{ rewrite Hc. apply RUnp. rewrite Hs. generalize (RUge (x0 + y0)). lra. }
assert (Gc : c1 - bpow radix2 (qe c1) < x0 + y0 - s) by (rewrite Hc; apply RU_gap).
destruct n as [|[|n]]; try lia.
cbn [fst snd hd].
split; [exact Hs|]. split; [rewrite Hc, Hs; reflexivity|].
assert (Hcase : forall a b, format a -> format b -> Rabs b <= Rabs a -> a + b = x0 + y0 ->
  Forall format (c1 :: casc b (sub_up a s) c1 (S n)) /\
  Forall le0r (c1 :: casc b (sub_up a s) c1 (S n)) /\
  ctails (c1 :: casc b (sub_up a s) c1 (S n)) /\
  length (c1 :: casc b (sub_up a s) c1 (S n)) = S (S n)).
{ intros a b Fa Fb Bab Eab.
  assert (Es : s = add_up a b) by (rewrite Hs; unfold Upward2RealSum.add_up; now rewrite Eab).
  assert (En : sub_up a s = a - s).
  { rewrite Es at 1. rewrite (Upward2RealSum.sub_up_exact emin prec a b Fa Fb Bab).
    now rewrite <- Es. }
  rewrite En.
  destruct (casc_ok (S n) b (a - s) c1 Fb ltac:(lra)) as [F [N [T L]]].
  split; [constructor; assumption|]. split; [constructor; [exact Nc | exact N]|].
  split; [split; [lra | exact T]|].
  cbn [length]. rewrite (UpwardKRealSum.casc_len emin prec). reflexivity. }
destruct (Rle_bool_spec (Rabs y0) (Rabs x0)) as [B|B]; cbv beta iota.
- apply Hcase; [assumption | assumption | exact B | ring].
- apply Hcase; [assumption | assumption | lra | ring].
Qed.

(** * The pairs of the lower limbs *)

Definition pair_np (p : R * R) : Prop :=
  format (fst p) /\ format (snd p) /\ fst p <= 0 /\ snd p <= 0.

Fixpoint ptails (ps : list (R * R)) : Prop :=
  match ps with
  | [] => True
  | p :: ps' => - bpow radix2 (qe (fst p)) < snd p /\
      - (2 * bpow radix2 (qe (fst p))) < lsum (map psum ps') /\ ptails ps'
  end.

Lemma zipw_ok : forall xs ys, length xs = length ys -> canonical_k xs -> canonical_k ys ->
  Forall le0r xs -> Forall le0r ys ->
  lsum (map psum (zipw two_sum_nonpos xs ys)) = lsum xs + lsum ys /\
  Forall pair_np (zipw two_sum_nonpos xs ys) /\ ptails (zipw two_sum_nonpos xs ys).
Proof.
induction xs as [|x xs IH]; intros [|y ys] Hl Cx Cy Nx Ny; cbn [length] in Hl; try lia.
- cbn [UpwardKReal.zipw map lsum ptails]. split; [ring|]. split; [constructor | exact I].
- assert (Nx0 : x <= 0) by exact (Forall_inv Nx). assert (Ny0 : y <= 0) by exact (Forall_inv Ny).
  assert (Fx0 : format x) by exact (Forall_inv (proj1 Cx)).
  assert (Fy0 : format y) by exact (Forall_inv (proj1 Cy)).
  destruct (IH ys ltac:(lia) (canonical_tail emin prec x xs Cx) (canonical_tail emin prec y ys Cy)
              (Forall_inv_tail Nx) (Forall_inv_tail Ny)) as [Sx [Px Tx]].
  destruct (tail_window x xs Cx Nx0) as [Wx _].
  destruct (tail_window y ys Cy Ny0) as [Wy _].
  cbn [UpwardKReal.zipw map lsum ptails].
  destruct (two_sum_nonpos x y) as [s e] eqn:E.
  destruct (Upward2RealSum.two_sum_nonpos_spec emin prec x y s e Fx0 Fy0 Nx0 Ny0 E) as [Hs He].
  assert (Ex : s + e = x + y).
  { generalize (Upward2RealSum.two_sum_nonpos_exact emin prec x y Fx0 Fy0 Nx0 Ny0). rewrite E.
    cbn [fst snd]. intros H; exact H. }
  assert (Fs : format s) by (rewrite Hs; apply RUf).
  assert (Fe : format e) by (rewrite He; apply RUf).
  assert (Ns : s <= 0) by (rewrite Hs; apply RUnp; lra).
  assert (Gs : s - bpow radix2 (qe s) < x + y) by (rewrite Hs; apply RU_gap).
  assert (Ne : e <= 0) by (generalize (RUge (x + y)); rewrite <- Hs; lra).
  assert (Sx0 : s <= x) by (rewrite Hs; apply RUleast; [exact Fx0 | lra]).
  assert (Sy0 : s <= y) by (rewrite Hs; apply RUleast; [exact Fy0 | lra]).
  assert (Bx : bpow radix2 (qe x) <= bpow radix2 (qe s)).
  { apply bpow_le, qe_le. rewrite 2!Rabs_left1 by lra. lra. }
  assert (By : bpow radix2 (qe y) <= bpow radix2 (qe s)).
  { apply bpow_le, qe_le. rewrite 2!Rabs_left1 by lra. lra. }
  rewrite Sx. unfold psum at 1. cbn [fst snd].
  split; [lra|]. split; [constructor; [repeat split; assumption | exact Px]|].
  split; [lra|]. split; [lra | exact Tx].
Qed.

(** * The levels *)

Lemma gather_len : forall cs ps m eprev carries, length cs = length ps ->
  length (gather m cs ps eprev carries) = S (length cs).
Proof.
induction cs as [|c cs IH]; intros [|[s e] ps] m eprev carries Hl; cbn [length] in Hl; try lia.
- reflexivity.
- destruct m as [|m]; cbn [UpwardKReal.gather length].
  + rewrite IH by lia. reflexivity.
  + destruct (tsn_from c (s :: eprev ++ carries)) as [t errs]. cbn [length].
    rewrite IH by lia. reflexivity.
Qed.

Lemma gather_head : forall m c cs p ps,
  hd 0 (gather m (c :: cs) (p :: ps) [] []) = RU (c + fst p).
Proof.
intros m c cs [s e] ps. cbn [fst]. destruct m as [|m]; cbn [UpwardKReal.gather app].
- reflexivity.
- cbn [UpwardKReal.tsn_from]. rewrite <- (Upward2RealSum.two_sum_nonpos_fst emin prec c s).
  destruct (two_sum_nonpos c s) as [a e']. reflexivity.
Qed.

(* The sum below each level is more than -2^prec times the level's ulp. *)
Fixpoint lev_ok (l : list R) : Prop :=
  match l with
  | [] => True
  | t :: l' => - bpow radix2 (qe t + prec) < lsum l' /\ lev_ok l'
  end.

Lemma lev_bound : forall t n X, INR (n + 4) <= bpow radix2 prec ->
  - INR (n + 4) * bpow radix2 (qe t) < X -> - bpow radix2 (qe t + prec) < X.
Proof.
intros t n X H1 H2. rewrite bpow_plus.
assert (B : 0 < bpow radix2 (qe t)) by apply bpow_gt_0.
assert (K : INR (n + 4) * bpow radix2 (qe t) <= bpow radix2 prec * bpow radix2 (qe t))
  by (apply Rmult_le_compat_r; lra).
lra.
Qed.

Lemma INR_4 : forall n, INR (n + 4) = INR n + 4.
Proof. intros n. rewrite plus_INR. simpl. lra. Qed.

(* The levels of the sum: not positive, and lev_ok, while the count of the carried errors stays
   below the hypothesis on the precision. *)
Lemma gather_lev : forall cs ps m eprev carries, length cs = length ps ->
  Forall format cs -> Forall le0r cs -> ctails cs -> Forall pair_np ps -> ptails ps ->
  Forall format eprev -> Forall le0r eprev -> (length eprev <= 1)%nat ->
  Forall format carries -> Forall le0r carries ->
  INR (length carries + 2 * length cs + 4) <= bpow radix2 prec ->
  Forall le0r (gather m cs ps eprev carries) /\ lev_ok (gather m cs ps eprev carries).
Proof.
induction cs as [|c cs IH];
  intros [|[s e] ps] m eprev carries Hl Fc Nc Tc Pp Tp Fe Ne Le Fk Nk Hb; cbn [length] in Hl;
  try lia.
- (* the bottom *)
  cbn [UpwardKReal.gather lev_ok lsum].
  assert (H0 : rusum_left (eprev ++ carries) <= 0).
  { apply rusum_left_np; apply Forall_app; split; assumption. }
  split; [constructor; [exact H0 | constructor]|].
  split; [|exact I]. generalize (bpow_gt_0 radix2 (qe (rusum_left (eprev ++ carries)) + prec)).
  lra.
- assert (Fc0 := Forall_inv Fc). assert (Nc0 : c <= 0) by exact (Forall_inv Nc).
  destruct Tc as [Tc0 Tc'].
  destruct (Forall_inv Pp) as [Fs [Fe0 [Ns Ne0]]]. cbn [fst snd] in Fs, Fe0, Ns, Ne0.
  destruct Tp as [Tp1 [Tp2 Tp']]. cbn [fst snd] in Tp1, Tp2.
  assert (Fl' : Forall format (eprev ++ carries)) by (apply Forall_app; split; assumption).
  assert (Nl' : Forall le0r (eprev ++ carries)) by (apply Forall_app; split; assumption).
  assert (Fe1 : Forall format [e]) by (constructor; [exact Fe0 | constructor]).
  assert (Ne1 : Forall le0r [e]) by (constructor; [exact Ne0 | constructor]).
  destruct m as [|m]; cbn [UpwardKReal.gather].
  + (* a level summed by rusum_left: no carries below it *)
    destruct (rusum_left_le2 c s (eprev ++ carries) Fc0 Fs Nc0 Ns Nl') as [Tc Ts].
    set (t := rusum_left (c :: s :: eprev ++ carries)) in *.
    destruct (IH ps O [e] [] ltac:(lia) (Forall_inv_tail Fc) (Forall_inv_tail Nc) Tc'
                (Forall_inv_tail Pp) Tp' Fe1 Ne1 ltac:(cbn [length]; lia) (Forall_nil _)
                (Forall_nil _)
                (Rle_trans _ _ _ (le_INR (length (@nil R) + 2 * length cs + 4)
                   (length carries + 2 * length (c :: cs) + 4) ltac:(cbn [length]; lia)) Hb))
      as [NR LR].
    assert (GR := UpwardKRealSum.gather_ge emin prec cs ps O [e] [] ltac:(lia)).
    split; [constructor; [unfold le0r; lra | exact NR]|].
    split; [|exact LR].
    assert (Bc : bpow radix2 (qe c) <= bpow radix2 (qe t)).
    { apply bpow_le, qe_le. rewrite 2!Rabs_left1 by lra. lra. }
    assert (Bs : bpow radix2 (qe s) <= bpow radix2 (qe t)).
    { apply bpow_le, qe_le. rewrite 2!Rabs_left1 by lra. lra. }
    apply (lev_bound t 0).
    * apply Rle_trans with (2 := Hb). apply le_INR. lia.
    * rewrite INR_4. cbn [lsum INR] in GR |- *. lra.
  + (* a gathered level: exact, it carries its errors down *)
    generalize (tsn_chain (s :: eprev ++ carries) c Fc0 Nc0 (Forall_cons _ Fs Fl')
                  (@Forall_cons R le0r s _ Ns Nl'))
      (tsn_from_le_first c s (eprev ++ carries) Fc0 Nc0 Fs Ns Fl' Nl').
    destruct (tsn_from c (s :: eprev ++ carries)) as [t errs]. cbn [fst snd].
    intros [X1 [X2 [X3 [X4 [X5 X6]]]]] X7.
    assert (Nerr : Forall le0r errs).
    { apply Forall_impl with (2 := X6). intros q [_ Hq]. exact Hq. }
    assert (Le' : (length errs + 2 * length cs + 4 <= length carries + 2 * length (c :: cs) + 4)%nat).
    { rewrite X5. cbn [length]. rewrite length_app. lia. }
    destruct (IH ps m [e] errs ltac:(lia) (Forall_inv_tail Fc) (Forall_inv_tail Nc) Tc'
                (Forall_inv_tail Pp) Tp' Fe1 Ne1 ltac:(cbn [length]; lia) X4 Nerr
                (Rle_trans _ _ _ (le_INR _ _ Le') Hb)) as [NR LR].
    assert (GR := UpwardKRealSum.gather_ge emin prec cs ps m [e] errs ltac:(lia)).
    split; [constructor; [unfold le0r; lra | exact NR]|].
    split; [|exact LR].
    assert (Bc : bpow radix2 (qe c) <= bpow radix2 (qe t)).
    { apply bpow_le, qe_le. rewrite 2!Rabs_left1 by lra. lra. }
    assert (Bs : bpow radix2 (qe s) <= bpow radix2 (qe t)).
    { apply bpow_le, qe_le. rewrite 2!Rabs_left1 by lra. lra. }
    assert (Ler := lsum_lb _ errs X6).
    apply (lev_bound t (length errs)).
    * apply Rle_trans with (2 := Hb). apply le_INR. lia.
    * rewrite INR_4. cbn [lsum] in GR. lra.
Qed.

Lemma lev_aligned : forall l, Forall format l -> Forall le0r l -> lev_ok l -> aligned l.
Proof.
induction l as [|t l IH]; intros Fl Nl Ll; [exact I|].
destruct l as [|t' l]; [exact I|].
destruct Ll as [L0 Ll'].
rewrite (UpwardKRealPasses.aligned_cons2 emin prec).
split; [|exact (IH (Forall_inv_tail Fl) (Forall_inv_tail Nl) Ll')].
apply (UpwardKRealPasses.mult_le (qe t)); [|exact (mult_self t (Forall_inv Fl))].
apply qe_lt_p; [apply qe_ge|].
assert (G := vsum_ge_sum (t' :: l) (Forall_inv_tail Fl) (Forall_inv_tail Nl)).
assert (N0 := vsum_fst_nonpos emin prec (t' :: l) (Forall_inv_tail Nl)).
rewrite Rabs_left1 by exact N0. lra.
Qed.

(** * The head sum *)

(* With |b| <= |a|: s0 = RU(a + b) is a multiple of ulp(T) when |T| < |c_1| + ulp(a) + ulp(b),
   c_1 = RU(a + b - s0). Either |T| <= |s0|, or s0 is a multiple of ulp(b) (a and b are) and
   ulp(T) <= ulp(b): when the exponents of a and b are far apart, or a + b is not in F, s0 is
   too large for |T| to exceed it (4 <= prec). *)
Lemma head_mult_ord : (4 <= prec)%Z -> forall a b T, format a -> format b -> format T ->
  Rabs b <= Rabs a ->
  Rabs T < Rabs (RU (a + b - RU (a + b))) + bpow radix2 (qe a) + bpow radix2 (qe b) ->
  mult (qe T) (RU (a + b)).
Proof.
intros Hp4 a b T Fa Fb FT Bab HT.
assert (Hq : (qe b <= qe a)%Z) by (apply qe_le; exact Bab).
assert (Ma : mult (qe b) a) by (apply mult_qe; [exact Fa | exact Bab]).
assert (Mb : mult (qe b) b) by (now apply mult_self).
assert (Mab : mult (qe b) (a + b)) by (now apply UpwardKRealPasses.mult_add).
assert (Ms : mult (qe b) (RU (a + b))) by (apply RU_mult; [apply qe_ge | exact Mab]).
assert (Fs : format (RU (a + b))) by apply RUf.
destruct (Rle_or_lt (Rabs T) (Rabs (RU (a + b)))) as [HTs|HTs].
{ now apply mult_qe. }
apply (UpwardKRealPasses.mult_le (qe b)); [|exact Ms].
apply qe_lt_p; [apply qe_ge|].
assert (Gs : a + b <= RU (a + b)) by apply RUge.
assert (Hc0 : RU (a + b - RU (a + b)) <= 0) by (apply RUnp; lra).
assert (Hc1 : a + b - RU (a + b) <= RU (a + b - RU (a + b))) by apply RUge.
assert (Hc : Rabs (RU (a + b - RU (a + b))) <= RU (a + b) - (a + b))
  by (rewrite Rabs_left1 by exact Hc0; lra).
set (s := RU (a + b)) in *.
set (c := RU (a + b - s)) in *.
assert (Bqa := bpow_gt_0 radix2 (qe a)). assert (Bqb := bpow_gt_0 radix2 (qe b)).
assert (Lab := Rabs_triang a b).
assert (Aa := abs_lt_qe a). assert (Ab := abs_lt_qe b).
assert (Hp := Hprec).
destruct (Z_le_gt_dec (qe a) (qe b + 1)) as [Hc2|Hc2].
- (* the exponents of the heads are close *)
  assert (Ba : bpow radix2 (qe a) <= 2 * bpow radix2 (qe b))
    by (rewrite <- bpow_2; apply bpow_le; lia).
  destruct (Req_dec s (a + b)) as [Es|Es].
  + (* the head sum is exact: c_1 = 0 *)
    assert (Ec : c = 0).
    { unfold c. rewrite Es. replace (a + b - (a + b)) with 0 by ring.
      apply RUid, generic_format_0. }
    rewrite Ec, Rabs_R0 in HT.
    assert (B4 : 4 * bpow radix2 (qe b) <= bpow radix2 (qe b + prec)).
    { rewrite <- bpow_p2. apply bpow_le. lia. }
    lra.
  + (* the head sum is not exact: s0 is larger than |T| *)
    exfalso.
    assert (NF : ~ format (a + b)) by (intros K; apply Es; unfold s; now apply RUid).
    assert (Big : bpow radix2 (qe b + prec) < Rabs (a + b)).
    { destruct (Rlt_or_le (bpow radix2 (qe b + prec)) (Rabs (a + b))) as [K|K]; [exact K|].
      exfalso. apply NF. apply (fmt_mult (qe b)); [apply qe_ge | exact Mab | exact K]. }
    assert (QE : (qe b + 1 <= qe (a + b))%Z).
    { apply qe_of_big; [generalize (qe_ge b); lia|].
      replace (qe b + 1 + prec - 1)%Z with (qe b + prec)%Z by ring. lra. }
    assert (NE : bpow radix2 (qe (a + b) + prec - 1) <= Rabs (a + b))
      by (apply qe_normal; generalize (qe_ge b); lia).
    assert (FE : format (bpow radix2 (qe (a + b) + prec - 1)))
      by (apply bpow_fmt; generalize (qe_ge b); lia).
    assert (Ss : bpow radix2 (qe (a + b) + prec - 1) <= Rabs s).
    { destruct (Rle_or_lt 0 (a + b)) as [P|P].
      - rewrite Rabs_pos_eq in NE by exact P. rewrite Rabs_pos_eq by lra. lra.
      - rewrite Rabs_left in NE by exact P.
        assert (K : s <= - bpow radix2 (qe (a + b) + prec - 1)).
        { unfold s. apply RUleast; [now apply generic_format_opp | lra]. }
        rewrite Rabs_left1 by (generalize (bpow_gt_0 radix2 (qe (a + b) + prec - 1)); lra).
        lra. }
    assert (Z : a + b <> 0).
    { intros Z. rewrite Z, Rabs_R0 in Big. generalize (bpow_gt_0 radix2 (qe b + prec)). lra. }
    assert (Ed : s - (a + b) < bpow radix2 (qe (a + b))).
    { generalize (error_lt_ulp radix2 fexp Zceil (a + b) Z). rewrite ulp_qe. fold s.
      rewrite Rabs_pos_eq by lra. lra. }
    assert (B1 : 2 * bpow radix2 (qe b) <= bpow radix2 (qe (a + b)))
      by (rewrite <- bpow_2; apply bpow_le; lia).
    assert (B2 : 4 * bpow radix2 (qe (a + b)) <= bpow radix2 (qe (a + b) + prec - 1))
      by (rewrite <- bpow_p2; apply bpow_le; lia).
    lra.
- (* the exponents of the heads are far apart: s0 is larger than |T| *)
  exfalso.
  assert (Qa : (emin < qe a)%Z) by (generalize (qe_ge b); lia).
  assert (NA : bpow radix2 (qe a + prec - 1) <= Rabs a) by (now apply qe_normal).
  assert (B1 : bpow radix2 (qe a + prec - 1) = 2 * bpow radix2 (qe a + prec - 2))
    by (rewrite <- bpow_2; f_equal; ring).
  assert (B2 : bpow radix2 (qe b + prec) <= bpow radix2 (qe a + prec - 2))
    by (apply bpow_le; lia).
  assert (Tri : Rabs a - Rabs b <= Rabs (a + b)).
  { replace (a + b) with (a - - b) by ring. rewrite <- (Rabs_Ropp b). apply Rabs_triang_inv. }
  assert (Lab' : bpow radix2 (qe a + prec - 2) < Rabs (a + b)) by lra.
  assert (FX : format (bpow radix2 (qe a + prec - 2))) by (apply bpow_fmt; lia).
  assert (Ss : bpow radix2 (qe a + prec - 2) <= Rabs s).
  { destruct (Rle_or_lt 0 (a + b)) as [P|P].
    - rewrite Rabs_pos_eq in Lab' by exact P. rewrite Rabs_pos_eq by lra. lra.
    - rewrite Rabs_left in Lab' by exact P.
      assert (K : s <= - bpow radix2 (qe a + prec - 2)).
      { unfold s. apply RUleast; [now apply generic_format_opp | lra]. }
      rewrite Rabs_left1 by (generalize (bpow_gt_0 radix2 (qe a + prec - 2)); lra). lra. }
  assert (Z : a + b <> 0).
  { intros Z. rewrite Z, Rabs_R0 in Lab'. generalize (bpow_gt_0 radix2 (qe a + prec - 2)). lra. }
  assert (Ed : s - (a + b) < bpow radix2 (qe (a + b))).
  { generalize (error_lt_ulp radix2 fexp Zceil (a + b) Z). rewrite ulp_qe. fold s.
    rewrite Rabs_pos_eq by lra. lra. }
  assert (QE : (qe (a + b) <= qe a + 1)%Z).
  { apply qe_lt_p; [generalize (qe_ge a); lia|].
    assert (B3 : bpow radix2 (qe b + prec) <= bpow radix2 (qe a + prec)) by (apply bpow_le; lia).
    assert (B4 : bpow radix2 (qe a + 1 + prec) = 2 * bpow radix2 (qe a + prec))
      by (rewrite <- bpow_2; f_equal; ring).
    lra. }
  assert (B5 : bpow radix2 (qe (a + b)) <= 2 * bpow radix2 (qe a))
    by (rewrite <- bpow_2; apply bpow_le; lia).
  assert (B6 : bpow radix2 (qe b) <= bpow radix2 (qe a)) by (apply bpow_le; lia).
  assert (B7 : 4 * bpow radix2 (qe a) <= bpow radix2 (qe a + prec - 2))
    by (rewrite <- bpow_p2; apply bpow_le; lia).
  lra.
Qed.

Lemma head_mult : (4 <= prec)%Z -> forall a b T, format a -> format b -> format T ->
  Rabs T < Rabs (RU (a + b - RU (a + b))) + bpow radix2 (qe a) + bpow radix2 (qe b) ->
  mult (qe T) (RU (a + b)).
Proof.
intros Hp4 a b T Fa Fb FT HT.
destruct (Rle_or_lt (Rabs b) (Rabs a)) as [B|B].
- now apply head_mult_ord.
- replace (a + b) with (b + a) by ring. apply head_mult_ord; try assumption; [lra|].
  replace (b + a) with (a + b) by ring. lra.
Qed.

(** * The sum's network gives P_hyp *)

Theorem add_k_P : forall m x y, length x = length y -> (3 <= length x)%nat ->
  canonical_k x -> canonical_k y -> (4 <= prec)%Z ->
  (2 * Z.of_nat (length x) + 1 <= 2 ^ prec)%Z ->
  P_hyp (add_k m x y).
Proof.
intros m x y Hl Hk Cx Cy Hp4 Hpow.
assert (Hp := Hprec).
destruct x as [|x0 [|x1 xs]]; cbn [length] in Hk; try lia.
destruct y as [|y0 [|y1 ys]]; cbn [length] in Hl; try lia.
destruct (canon_cons2 _ _ _ Cx) as [Fx0 [Fx1 [Nx01 Cx1]]].
destruct (canon_cons2 _ _ _ Cy) as [Fy0 [Fy1 [Ny01 Cy1]]].
assert (Nxs : Forall le0r (x1 :: xs)) by exact (canon_tail_np _ x0 Cx).
assert (Nys : Forall le0r (y1 :: ys)) by exact (canon_tail_np _ y0 Cy).
assert (Hx1 : x1 <= 0) by exact (Forall_inv Nxs).
assert (Hy1 : y1 <= 0) by exact (Forall_inv Nys).
unfold Upward2RealSum.upper_normalized in Nx01, Ny01.
assert (Bx1 : - bpow radix2 (qe x0) < x1) by (generalize (RU_gap (x0 + x1)); rewrite <- Nx01; lra).
assert (By1 : - bpow radix2 (qe y0) < y1) by (generalize (RU_gap (y0 + y1)); rewrite <- Ny01; lra).
(* the bound on the carried errors *)
assert (Hbound : INR (length (@nil R) + 2 * S (length xs) + 4) <= bpow radix2 prec).
{ rewrite INR_IZR_INZ. apply bpow_of_Z; [lia|].
  assert (E2 : (2 ^ prec = 2 * 2 ^ (prec - 1))%Z)
    by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  cbn [length] in Hpow |- *. lia. }
rewrite (add_k_cons2 emin prec). cbn [length].
(* the heads *)
destruct (heads_ok x0 y0 (S (length xs)) Fx0 Fy0 ltac:(lia)) as [Hs0 [Hc1 [Fcs [Ncs [Tcs Lcs]]]]].
revert Hs0 Hc1 Fcs Ncs Tcs Lcs.
destruct (heads x0 y0 (S (length xs))) as [s0 cs]. cbn [fst snd].
intros Hs0 Hc1 Fcs Ncs Tcs Lcs.
destruct cs as [|c1 cs']; [cbn [length] in Lcs; lia|]. cbn [hd] in Hc1.
assert (Fs0 : format s0) by (rewrite Hs0; apply RUf).
(* the pairs *)
destruct (zipw_ok (x1 :: xs) (y1 :: ys) ltac:(cbn [length]; lia) Cx1 Cy1 Nxs Nys)
  as [Sz [Pz Tz]].
set (ps := zipw two_sum_nonpos (x1 :: xs) (y1 :: ys)) in *.
assert (Lps : length ps = S (length xs)) by (unfold ps; apply zipw_len; cbn [length]; lia).
assert (Fps : Forall (fun p => format (fst p) /\ format (snd p)) ps).
{ apply Forall_impl with (2 := Pz). intros p [F1 [F2 _]]. split; assumption. }
(* the levels *)
assert (Ht1 : hd 0 (gather m (c1 :: cs') ps [] []) = RU (c1 + RU (x1 + y1))).
{ change ps with (two_sum_nonpos x1 y1 :: zipw two_sum_nonpos xs ys).
  rewrite gather_head, (Upward2RealSum.two_sum_nonpos_fst emin prec). reflexivity. }
assert (Lg : length (gather m (c1 :: cs') ps [] []) = S (S (length xs)))
  by (rewrite gather_len; cbn [length] in *; lia).
destruct (gather_lev (c1 :: cs') ps m [] [] ltac:(lia) Fcs Ncs Tcs Pz Tz (Forall_nil _)
            (Forall_nil _) ltac:(cbn [length]; lia) (Forall_nil _) (Forall_nil _)
            ltac:(rewrite Lcs; exact Hbound)) as [NT LT].
assert (FT := UpwardKRealSum.gather_fmt emin prec (c1 :: cs') ps m [] [] Fcs Fps (Forall_nil _)
                (Forall_nil _)).
revert Ht1 Lg NT LT FT.
destruct (gather m (c1 :: cs') ps [] []) as [|t1 trest]; intros Ht1 Lg NT LT FT;
  [cbn [length] in Lg; lia|].
cbn [hd] in Ht1. cbv beta iota.
destruct LT as [LT1 LT'].
assert (Ft1 := Forall_inv FT). assert (Ftr := Forall_inv_tail FT).
assert (Nt1 : t1 <= 0) by exact (Forall_inv NT). assert (Ntr := Forall_inv_tail NT).
destruct trest as [|t2 trest']; [cbn [length] in Lg; lia|].
(* the top two_sum *)
destruct (two_sum s0 t1) as [v g] eqn:Evg.
destruct (Upward2RealSum.two_sum_spec emin prec s0 t1 v g Fs0 Ft1 Evg) as [Hv Hg].
assert (Fv : format v) by (rewrite Hv; apply RUf).
assert (Fg : format g) by (rewrite Hg; apply RUf).
assert (Gv : s0 + t1 <= v) by (rewrite Hv; apply RUge).
assert (Ng : g <= 0) by (rewrite Hg; apply RUnp; lra).
(* s0, t1, v and g are multiples of ulp(t1) *)
assert (HT : Rabs t1 < Rabs (RU (x0 + y0 - RU (x0 + y0))) + bpow radix2 (qe x0) +
                       bpow radix2 (qe y0)).
{ rewrite <- Hc1. assert (Nc1 : c1 <= 0) by exact (Forall_inv Ncs).
  generalize (RUge (c1 + RU (x1 + y1))) (RUge (x1 + y1)). rewrite <- Ht1. intros G1 G2.
  rewrite 2!Rabs_left1 by lra. lra. }
assert (Ms0 : mult (qe t1) s0) by (rewrite Hs0; now apply head_mult).
assert (Mt1 : mult (qe t1) t1) by (now apply mult_self).
assert (Mst : mult (qe t1) (s0 + t1)) by (now apply UpwardKRealPasses.mult_add).
assert (Mv : mult (qe t1) v) by (rewrite Hv; apply RU_mult; [apply qe_ge | exact Mst]).
assert (Mg : mult (qe t1) g).
{ rewrite Hg. apply RU_mult; [apply qe_ge|]. now apply UpwardKRealPasses.mult_sub. }
(* the terms g, t2, ..., tk are aligned *)
assert (Atr := lev_aligned _ Ftr Ntr LT').
assert (Ac : aligned (g :: t2 :: trest')).
{ rewrite (UpwardKRealPasses.aligned_cons2 emin prec). split; [|exact Atr].
  apply (UpwardKRealPasses.mult_le (qe t1)); [|exact Mg].
  apply qe_lt_p; [apply qe_ge|].
  assert (G := vsum_ge_sum (t2 :: trest') Ftr Ntr).
  assert (N0 := vsum_fst_nonpos emin prec (t2 :: trest') Ntr).
  rewrite Rabs_left1 by exact N0. lra. }
assert (Fc : Forall format (g :: t2 :: trest')) by (constructor; assumption).
assert (Nc : Forall le0r (g :: t2 :: trest')) by (constructor; [exact Ng | exact Ntr]).
(* v is a multiple of the ulp of their vector sum *)
assert (MvV : mult (qe (fst (vsum (g :: t2 :: trest')))) v).
{ assert (GV := vsum_ge_sum (g :: t2 :: trest') Fc Nc).
  assert (NV := vsum_fst_nonpos emin prec (g :: t2 :: trest') Nc).
  set (V := fst (vsum (g :: t2 :: trest'))) in *.
  change (lsum (g :: t2 :: trest')) with (g + lsum (t2 :: trest')) in GV.
  destruct (Rlt_or_le (Rabs V) (bpow radix2 (qe t1 + prec))) as [Small|Large].
  - apply (UpwardKRealPasses.mult_le (qe t1)); [|exact Mv].
    apply qe_lt_p; [apply qe_ge | exact Small].
  - rewrite Rabs_left1 in Large by exact NV.
    assert (Gneg : g < 0) by lra.
    assert (NF : ~ format (s0 + t1)).
    { intros K. rewrite (two_sum_exact0 s0 t1 Fs0 Ft1 K) in Evg.
      injection Evg as _ E0. lra. }
    assert (Big : bpow radix2 (qe t1 + prec) < Rabs (s0 + t1)).
    { destruct (Rlt_or_le (bpow radix2 (qe t1 + prec)) (Rabs (s0 + t1))) as [K|K]; [exact K|].
      exfalso. apply NF. apply (fmt_mult (qe t1)); [apply qe_ge | exact Mst | exact K]. }
    assert (Fb : format (bpow radix2 (qe t1 + prec)))
      by (apply bpow_fmt; generalize (qe_ge t1); lia).
    assert (Av : bpow radix2 (qe t1 + prec) <= Rabs v).
    { destruct (Rle_or_lt 0 (s0 + t1)) as [P|P].
      - rewrite Rabs_pos_eq in Big by exact P. rewrite Rabs_pos_eq by lra. lra.
      - rewrite Rabs_left in Big by exact P.
        assert (K : v <= - bpow radix2 (qe t1 + prec)).
        { rewrite Hv. apply RUleast; [now apply generic_format_opp | lra]. }
        rewrite Rabs_left1 by (generalize (bpow_gt_0 radix2 (qe t1 + prec)); lra). lra. }
    assert (Qv : (qe t1 + 1 <= qe v)%Z).
    { apply qe_of_big; [generalize (qe_ge t1); lia|].
      replace (qe t1 + 1 + prec - 1)%Z with (qe t1 + prec)%Z by ring. exact Av. }
    assert (Gg : - bpow radix2 (qe v) < g).
    { assert (K1 : s0 + t1 - v <= g) by (rewrite Hg; apply RUge).
      generalize (RU_gap (s0 + t1)). rewrite <- Hv. lra. }
    apply (UpwardKRealPasses.mult_le (qe v)); [|now apply mult_self].
    apply qe_lt_p; [apply qe_ge|].
    assert (B1 : bpow radix2 (qe v) <= bpow radix2 (qe v + prec - 1)) by (apply bpow_le; lia).
    assert (B2 : bpow radix2 (qe t1 + prec) <= bpow radix2 (qe v + prec - 1))
      by (apply bpow_le; lia).
    assert (B3 : bpow radix2 (qe v + prec) = 2 * bpow radix2 (qe v + prec - 1))
      by (rewrite <- bpow_2; f_equal; ring).
    rewrite Rabs_left1 by exact NV. lra. }
apply (UpwardKRealPasses.top_P emin prec v (g :: t2 :: trest') (S (S (length xs))));
  try assumption; cbn [length] in *; lia.
Qed.

(* So the guarded sum takes at most k - 2 passes and never its two-limb fallback: it returns the
   i-th pass of the network's result for some i <= k - 2, canonical, of the same length, and of
   the network's value exactly. *)
Corollary gadd_k_passes : forall m x y, length x = length y -> (3 <= length x)%nat ->
  canonical_k x -> canonical_k y -> (4 <= prec)%Z ->
  (2 * Z.of_nat (length x) + 1 <= 2 ^ prec)%Z ->
  guarded (length x - 2) (add_k m x y) (gadd m x y).
Proof.
intros m x y Hl Hk Cx Cy Hp4 Hpow.
apply (UpwardKRealPasses.gadd_from_P emin prec); [exact Hl | exact Hk|].
now apply add_k_P.
Qed.

End Net.
