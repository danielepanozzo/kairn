(* The ball rounded upward: the sum (a probe).

   A ball is a centre, a list of limbs c, and a radius r; it stands for the reals X with
   |X - sum c| <= r. Model: UpkDefs.v (format F, gradual underflow, no overflow, RU).

   - ball_add_contains: the two-lane sum (UpkDefs.ball_add = upk.ball_add_B) contains X + Y for
     every k and ALL real centres of the same length, for any sum `add` that is an upper bound
     and keeps the length: the centre z = add cx cy, n = add (-cx) (-cy), the spread
     w = RU-sum of add_k z n, the radius RU(RU(rx + ry) + w). Only the upper-bound chains are used
     (UpkSum.add_k_upper), no exactness, no excess bound. ball_add_cheap_contains: the same with
     the limbwise spread.
   - ball_gadd: with the guarded sum the centre is canonical too (instances: add_k m, gadd m).
   - ball_add_A2: the one-lane, a-priori form (upk.ball_add_A) at k = 2 with the network
     add_k 0 (the two-limb listing add_r) and the PROVED two-limb excess bound
     (Upward2RealSum.add_r_excess: A = 64 u^2, B = 16 eta, prec >= 6, operands in F and
     upper-normalized): it contains X + Y. A generic-k form would need a generic excess bound,
     which is not proved (see README). *)
From Stdlib Require Import Reals ZArith Lia Lra List.
From Flocq Require Import Core.
From Kairn Require Import Format.
From Kairn Require Upward2RealSum.
From Upk Require Import UpkDefs UpkSum.
Import ListNotations.
Open Scope R_scope.

Section Ball.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation format := (generic_format radix2 (FLT_exp emin prec)).
Notation RU := (round radix2 (FLT_exp emin prec) Zceil).
Notation add_up := (Upward2RealSum.add_up emin prec).
Notation unorm := (Upward2RealSum.upper_normalized emin prec).
Notation rusum_bottom := (rusum_bottom emin prec).
Notation add_k := (add_k emin prec).
Notation gadd := (gadd emin prec).
Notation canonical_k := (canonical_k emin prec).
Notation spread := (spread emin prec).
Notation spread_cheap := (spread_cheap emin prec).
Notation zip_add := (zip_add emin prec).
Notation ball_add := (ball_add emin prec).
Notation ball_add_cheap := (ball_add_cheap emin prec).
Notation mag := (mag emin prec).
Notation ball_add_A := (ball_add_A emin prec).

(* A sum of limb lists that is an upper bound and keeps the length. *)
Definition sum_ok (add : list R -> list R -> list R) : Prop :=
  forall x y, length x = length y -> lsum x + lsum y <= lsum (add x y) /\ length (add x y) = length x.

Lemma add_k_ok : forall m, sum_ok (add_k m).
Proof.
intros m x y H. split; [now apply add_k_upper | now apply add_k_length].
Qed.

Lemma gadd_ok : forall m, sum_ok (gadd m).
Proof.
intros m x y H. destruct (gadd_correct emin prec m x y H) as [_ [G L]]. split; assumption.
Qed.

Lemma spread_ge : forall z n, length z = length n -> lsum z + lsum n <= spread z n.
Proof.
intros z n H. unfold UpkDefs.spread.
generalize (add_k_upper emin prec (Nat.pred (length z)) z n H)
  (rusum_bottom_ge emin prec (add_k (Nat.pred (length z)) z n)). lra.
Qed.

Lemma zip_add_ge : forall z n, length z = length n -> lsum z + lsum n <= lsum (zip_add z n).
Proof.
induction z as [|a z IH]; intros [|b n] H; simpl in H; try lia; [simpl; lra|].
cbn [UpkDefs.zip_add lsum]. generalize (add_up_ge emin prec a b) (IH n ltac:(lia)). lra.
Qed.

Lemma spread_cheap_ge : forall z n, length z = length n -> lsum z + lsum n <= spread_cheap z n.
Proof.
intros z n H. unfold UpkDefs.spread_cheap.
generalize (zip_add_ge z n H) (rusum_bottom_ge emin prec (zip_add z n)). lra.
Qed.

(* The arithmetic of the two-lane radius: z >= C, n >= -C, w >= z + n. *)
Lemma two_lane_radius : forall X Y cx cy rx ry Z N w,
  Rabs (X - cx) <= rx -> Rabs (Y - cy) <= ry ->
  cx + cy <= Z -> - cx - cy <= N -> Z + N <= w ->
  Rabs (X + Y - Z) <= add_up (add_up rx ry) w.
Proof.
intros X Y cx cy rx ry Z N w HX HY Hz Hn Hw.
apply Rabs_le_inv in HX. apply Rabs_le_inv in HY.
generalize (add_up_ge emin prec rx ry) (add_up_ge emin prec (add_up rx ry) w). intros K1 K2.
apply Rabs_le. split; lra.
Qed.

Theorem ball_add_contains : forall add, sum_ok add ->
  forall cx rx cy ry X Y, length cx = length cy ->
  Rabs (X - lsum cx) <= rx -> Rabs (Y - lsum cy) <= ry ->
  Rabs (X + Y - lsum (fst (ball_add add cx rx cy ry))) <= snd (ball_add add cx rx cy ry).
Proof.
intros add Ha cx rx cy ry X Y Hl HX HY. unfold UpkDefs.ball_add. cbn [fst snd].
destruct (Ha cx cy Hl) as [Gz Lz].
assert (Hl' : length (map Ropp cx) = length (map Ropp cy)) by now rewrite !length_map.
destruct (Ha _ _ Hl') as [Gn Ln]. rewrite !lsum_map_opp in Gn.
assert (Hw : lsum (add cx cy) + lsum (add (map Ropp cx) (map Ropp cy)) <=
             spread (add cx cy) (add (map Ropp cx) (map Ropp cy))).
{ apply spread_ge. rewrite Lz, Ln, length_map. reflexivity. }
apply (two_lane_radius X Y (lsum cx) (lsum cy) rx ry _ (lsum (add (map Ropp cx) (map Ropp cy)))
  _ HX HY Gz); [lra | exact Hw].
Qed.

Theorem ball_add_cheap_contains : forall add, sum_ok add ->
  forall cx rx cy ry X Y, length cx = length cy ->
  Rabs (X - lsum cx) <= rx -> Rabs (Y - lsum cy) <= ry ->
  Rabs (X + Y - lsum (fst (ball_add_cheap add cx rx cy ry))) <= snd (ball_add_cheap add cx rx cy ry).
Proof.
intros add Ha cx rx cy ry X Y Hl HX HY. unfold UpkDefs.ball_add_cheap. cbn [fst snd].
destruct (Ha cx cy Hl) as [Gz Lz].
assert (Hl' : length (map Ropp cx) = length (map Ropp cy)) by now rewrite !length_map.
destruct (Ha _ _ Hl') as [Gn Ln]. rewrite !lsum_map_opp in Gn.
assert (Hw : lsum (add cx cy) + lsum (add (map Ropp cx) (map Ropp cy)) <=
             spread_cheap (add cx cy) (add (map Ropp cx) (map Ropp cy))).
{ apply spread_cheap_ge. rewrite Lz, Ln, length_map. reflexivity. }
apply (two_lane_radius X Y (lsum cx) (lsum cy) rx ry _ (lsum (add (map Ropp cx) (map Ropp cy)))
  _ HX HY Gz); [lra | exact Hw].
Qed.

Theorem ball_gadd : forall m cx rx cy ry X Y, length cx = length cy ->
  Rabs (X - lsum cx) <= rx -> Rabs (Y - lsum cy) <= ry ->
  canonical_k (fst (ball_add (gadd m) cx rx cy ry)) /\
  length (fst (ball_add (gadd m) cx rx cy ry)) = length cx /\
  format (snd (ball_add (gadd m) cx rx cy ry)) /\
  Rabs (X + Y - lsum (fst (ball_add (gadd m) cx rx cy ry))) <= snd (ball_add (gadd m) cx rx cy ry).
Proof.
intros m cx rx cy ry X Y Hl HX HY.
destruct (gadd_correct emin prec m cx cy Hl) as [C [_ L]].
split; [exact C | split; [exact L | split]].
- unfold UpkDefs.ball_add. cbn [snd]. apply (add_up_fmt emin prec).
- apply ball_add_contains; [apply gadd_ok | exact Hl | exact HX | exact HY].
Qed.

(** * The a-priori form at k = 2 *)

Lemma mag_ge : forall z, Rabs (lsum z) <= mag z.
Proof.
intros z. unfold UpkDefs.mag.
generalize (rusum_bottom_ge emin prec z) (rusum_bottom_ge emin prec (map Ropp z)).
rewrite lsum_map_opp. intros H1 H2.
apply Rabs_le. generalize (Rmax_l (rusum_bottom z) (rusum_bottom (map Ropp z)))
  (Rmax_r (rusum_bottom z) (rusum_bottom (map Ropp z))). split; lra.
Qed.

(* From an excess bound S - C <= A |C| + B (S >= C) to a bound on S - C that reads only S. *)
Lemma a_priori_radius : forall A B C S mz A1 B1,
  0 <= A < 1 -> 0 <= B -> C <= S -> S - C <= A * Rabs C + B -> Rabs S <= mz ->
  A / (1 - A) <= A1 -> B / (1 - A) + B <= B1 -> S - C <= A1 * mz + B1.
Proof.
intros A B C S mz A1 B1 HA HB HCS Hex HS HA1 HB1.
assert (Hd : 0 < 1 - A) by lra.
set (q := A / (1 - A)) in *. set (p := B / (1 - A)) in *.
assert (Hq : q * (1 - A) = A) by (unfold q; field; lra).
assert (Hp : p * (1 - A) = B) by (unfold p; field; lra).
assert (q0 : 0 <= q)
  by (unfold q, Rdiv; apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; lra]).
assert (p0 : 0 <= p)
  by (unfold p, Rdiv; apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; lra]).
assert (Key : (1 - A) * Rabs C <= Rabs S + B).
{ destruct (Rle_or_lt 0 C) as [HC|HC].
  - rewrite Rabs_pos_eq by exact HC.
    generalize (Rle_abs S). assert (0 <= A * C) by (apply Rmult_le_pos; lra). nra.
  - rewrite Rabs_left in Hex |- * by exact HC.
    generalize (Rle_abs (- S)). rewrite Rabs_Ropp. nra. }
assert (K1 : A * Rabs C <= q * (Rabs S + B)).
{ rewrite <- Hq at 1. rewrite Rmult_assoc. apply Rmult_le_compat_l; assumption. }
assert (K2 : q * B <= p).
{ replace (q * B) with (A * p) by (unfold q, p; field; lra).
  assert (A * p <= 1 * p) by (apply Rmult_le_compat_r; lra). lra. }
assert (K3 : q * Rabs S <= A1 * mz).
{ apply Rmult_le_compat; [exact q0 | apply Rabs_pos | exact HA1 | exact HS]. }
assert (E : q * (Rabs S + B) = q * Rabs S + q * B) by ring.
apply Rle_trans with (A * Rabs C + B); [exact Hex|].
apply Rle_trans with (q * (Rabs S + B) + B); [lra|].
rewrite E. lra.
Qed.

Notation u := (bpow radix2 (- prec)).
Notation eta := (bpow radix2 emin).

Lemma A2_lt_1 : (6 <= prec)%Z -> 0 <= 64 * (u * u) < 1.
Proof.
intros Hp.
assert (H6 : u <= / 64).
{ change (/ 64) with (bpow radix2 (-6)). apply bpow_le. lia. }
assert (H0 : 0 < u) by apply bpow_gt_0.
split; nra.
Qed.

Theorem ball_add_A2 : (6 <= prec)%Z ->
  forall xh xl yh yl rx ry X Y,
  format xh -> format xl -> format yh -> format yl -> unorm xh xl -> unorm yh yl ->
  Rabs (X - lsum [xh; xl]) <= rx -> Rabs (Y - lsum [yh; yl]) <= ry ->
  let zr := ball_add_A (64 * (u * u)) (16 * eta) (add_k 0) [xh; xl] rx [yh; yl] ry in
  Rabs (X + Y - lsum (fst zr)) <= snd zr.
Proof.
intros Hp xh xl yh yl rx ry X Y Fxh Fxl Fyh Fyl Nx Ny HX HY zr.
unfold zr, UpkDefs.ball_add_A. cbn [fst snd].
set (A := 64 * (u * u)). set (B := 16 * eta).
assert (E : add_k 0 [xh; xl] [yh; yl] =
  [fst (Upward2RealSum.add_r emin prec xh xl yh yl); snd (Upward2RealSum.add_r emin prec xh xl yh yl)])
  by reflexivity.
set (z := add_k 0 [xh; xl] [yh; yl]).
set (C := lsum [xh; xl] + lsum [yh; yl]).
assert (Hup : C <= lsum z) by (unfold C, z; apply (add_k_upper emin prec); reflexivity).
assert (Hex : lsum z - C <= A * Rabs C + B).
{ unfold z. rewrite E. unfold C. cbn [lsum]. rewrite !Rplus_0_r.
  generalize (Upward2RealSum.add_r_excess emin prec Hp xh xl yh yl Fxh Fxl Fyh Fyl Nx Ny).
  unfold A, B. lra. }
assert (HA : 0 <= A < 1) by (unfold A; now apply A2_lt_1).
assert (HB : 0 <= B) by (unfold B; generalize (bpow_gt_0 radix2 emin); lra).
assert (Ha1 : A / (1 - A) <= RU (A / (1 - A))) by apply (Upward2RealSum.RU_ge emin prec).
assert (Hb1 : B / (1 - A) + B <= RU (B / (1 - A) + B)) by apply (Upward2RealSum.RU_ge emin prec).
assert (He : lsum z - C <= RU (A / (1 - A)) * mag z + RU (B / (1 - A) + B)).
{ apply (a_priori_radius A B); try assumption. apply mag_ge. }
assert (He' := Upward2RealSum.RU_ge emin prec (RU (A / (1 - A)) * mag z + RU (B / (1 - A) + B))).
apply Rabs_le_inv in HX. apply Rabs_le_inv in HY.
generalize (add_up_ge emin prec rx ry)
  (add_up_ge emin prec (add_up rx ry) (RU (RU (A / (1 - A)) * mag z + RU (B / (1 - A) + B)))).
intros K1 K2. unfold C in Hup, He.
apply Rabs_le. split; lra.
Qed.

End Ball.
