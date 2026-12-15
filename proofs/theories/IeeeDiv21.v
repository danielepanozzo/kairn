(* div_2_1 and div_2_1_entry in the IEEE model: a 2-limb number divided by a number of the
   format (JMP17 Algorithm 15, DWDivFP3), with infinities and NaNs.

   The kernel (proofs/gen/IeeeModel.v), each operation an operation of Flocq's
   binary_float rounded to nearest even:
       th = div x0 a                         the leading quotient
       ph = prod th a, pl = fms th a ph      TwoProd(th, a), with an FMA
       dh = sub x0 ph, dt = sub dh pl        the remainder x0 - th a
       d  = add dt x1                        the remainder of x = x0 + x1
       tl = div d a                          the correction of the quotient
       (z0, z1) = Fast2Sum(th, tl).
   div_2_1_entry is div_2_1 on the guarded a (rule R3, the factors of a fused operation).

   What is proved.
   - div_2_1_ieee_correct (div_2_1_ieee_spec of proofs/gen/IeeeStatements.v): for finite
     x0, x1, a with x normalized and a <> 0, a finite z0 means a finite z1, and the pair has
     the claims of the real model: it is normalized and
         |z - x/a| <= 3 u^2 |x/a| + eta + 2 eta/|a|;
   - div_2_1_ieee_finite (div_2_1_ieee_finite_spec): z0 and z1 are finite when
     |x| <= 2^(emax-1) and |x/a| <= 2^(emax-1), H below;
   - the same two for div_2_1_entry;
   - div_2_1_core: these facts and two more that the full kernels of IeeeDivSqrt.v use: a
     finite z0 means a finite x0, a finite a and a <> 0, and a z0 that is not finite means
     that the rounded quotient of the leading limbs RN(x0/a) is not zero.

   Sources. JMP17: M. Joldes, J.-M. Muller, V. Popescu, "Tight and rigorous error bounds for
   basic building blocks of double-word arithmetic", ACM TOMS 44(2), 2017, Algorithm 15.
   The claims of the real model are those of Div21.v (div_2_1_correct), which proves them
   with gradual underflow and cites the published analysis. The IEEE operations: Flocq's
   Binary.v (Bdiv_correct, Bplus_correct, Bminus_correct, Bfma_correct), through
   IeeeBridge.v and IeeeDivSqrtOps.v.

   The plan, in plain words. The IEEE model computes what the real model computes as long
   as nothing overflows: an operation on finite operands returns the rounded real result
   when that result is below 2^emax, and an infinity otherwise. The program of
   IeeeBridge.v has no division, so the kernel is followed here operation by operation:
   for each value, "finite" is the same as "the value of the real model is in range", and
   then the two values are equal (div_2_1_core, the assertions S...). Then:

   1. Correctness. A finite z0 is the sum of a finite th and a finite tl, so every value
      before them is finite (an operation with a non-finite operand is not finite; the
      quotient is the one exception, a finite number over an infinity being a zero, but a
      finite pl needs a finite a). So th and tl are those of the real model, and its claims
      give a normalized pair; then the last two operations of Fast2Sum are in range
      (IeeeBridge.f2s_tail_range) and z1 is finite.

   2. Threshold. With |x| <= H = 2^(emax-1) and |x/a| <= H, every value of the real model
      is in range (div_2_1_range). With M = u|x0| + |a| eta + eta, the remainders ph - th a,
      pl, dh, dt and d are at most a few M, and d/a at most 11 (u |x0/a| + eta + 1), which
      is far below Omega = 2H - U (U = 2^(emax - prec)). The leading quotient |x0/a| is at
      most 16/15 H. The sum th + tl is the value of the real model, which is within
      3u^2|x/a| + eta + 2 eta/|a| of x/a, so its leading limb is in range
      (quot_lead_inrange).

   3. Overflow. If RN(x0/a) = 0, every value is 0 or x0: ph = pl = 0, dh = dt = x0,
      d = RN(x0 + x1) = x0 (x is normalized) and tl = RN(x0/a) = 0, all in range, so z0 is
      finite. So a z0 that is not finite has a leading quotient that does not round to
      zero, which is what the fix-up of the full kernel needs to give the infinity of the
      right sign.

   The precision is that of the claims: at least 4 bits. *)
From Stdlib Require Import Reals ZArith List Arith Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Model Statements IeeeStatements.
From Kairn Require Import Format Normalized Div21 IeeeBridge IeeeVocabulary IeeeOps IeeeFull.
From Kairn Require Import IeeeMul22 IeeeDivSqrtOps.
From Kairn Require IeeeOperations.
From Kairn.Gen Require IeeeModel.
Open Scope R_scope.

Section IeeeDiv21.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus : float -> float -> nan_of.
Variable nan_minus : float -> float -> nan_of.
Variable nan_opp : float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_div : float -> float -> nan_of.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation rnd := (round radix2 fexp (Znearest tie_even)).
Notation fin x := (is_finite prec emax x = true).
Notation b2r := (B2R prec emax).
Notation add := (IeeeOperations.add prec emax nan_plus).
Notation sub := (IeeeOperations.sub prec emax nan_minus).
Notation fms := (IeeeOperations.fms prec emax nan_opp nan_fma).
Notation prod := (IeeeOperations.prod prec emax nan_fma).
Notation fdiv := (IeeeOperations.div prec emax nan_div).
Notation inrange := (inrange emax).
Notation Omega := (Omega prec emax).
Notation H := (bpow radix2 (emax - 1)).
Notation U := (bpow radix2 (emax - prec)).
Notation div21 := (IeeeModel.div_2_1 prec emax nan_plus nan_minus nan_opp nan_fma nan_div).
Notation f2s := (IeeeModel.fast_two_sum prec emax nan_plus nan_minus).

Let Hprec : (0 < prec)%Z.
Proof. exact prec_gt_0_. Qed.
Let Hemax : (prec < emax)%Z.
Proof. exact prec_lt_emax_. Qed.

Lemma div_2_1_eq :
  forall x0 x1 a : float,
  div21 x0 x1 a =
  f2s (fdiv x0 a)
      (fdiv (add (sub (sub x0 (prod (fdiv x0 a) a)) (fms (fdiv x0 a) a (prod (fdiv x0 a) a))) x1) a).
Proof. intros. reflexivity. Qed.

(* The real model, with the names of the listing. *)
Lemma div_2_1_model :
  forall X0 X1 A : R,
  let Th := rnd (X0 / A) in let Ph := rnd (Th * A) in let Pl := rnd (Th * A - Ph) in
  let Dh := rnd (X0 - Ph) in let Dt := rnd (Dh - Pl) in let D := rnd (Dt + X1) in
  let Tl := rnd (D / A) in
  Model.div_2_1 emin prec tie_even X0 X1 A = fast_two_sum emin prec tie_even Th Tl.
Proof. intros. rewrite div_2_1_g. reflexivity. Qed.

(* A quotient whose real result is within the claims of the exact quotient q, with
   |q| <= H: the leading limb is in range. *)
Lemma quot_lead_inrange :
  (4 <= prec)%Z ->
  forall Z0 Z1 q m c, normalized_2 emin prec Z0 Z1 -> Rabs q <= H -> eta emin <= m ->
  0 <= c <= 32 ->
  Rabs ((Z0 + Z1) - q) <= c * u prec ^ 2 * Rabs q + 1 * eta emin + 2 * eta emin / m ->
  inrange Z0.
Proof.
intros Hp Z0 Z1 q m c NZ Hq Hm Hc B.
generalize (u_le_16 prec Hp) (eta_le_64 prec emax Hp) (H_ge_8U prec emax Hp) (U_ge_2 prec emax).
intros u16 e64 H8 U2.
assert (u0 : 0 < u prec) by apply bpow_gt_0.
assert (e0 : 0 < eta emin) by apply bpow_gt_0.
assert (uu : u prec ^ 2 <= / 256) by nra.
assert (K1 : u prec ^ 2 * Rabs q <= / 256 * H).
{ apply Rmult_le_compat; [nra|apply Rabs_pos|exact uu|exact Hq]. }
assert (K2 : c * (u prec ^ 2 * Rabs q) <= 32 * (/ 256 * H)).
{ apply Rmult_le_compat; [lra|apply Rmult_le_pos; [nra|apply Rabs_pos]|lra|exact K1]. }
assert (K3 : eta emin / m <= 1).
{ apply Rmult_le_reg_r with m. lra. unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. lra. }
assert (K4 : 2 * eta emin / m = 2 * (eta emin / m)) by (unfold Rdiv; ring).
apply (lead_inrange prec emax Hp Z0 Z1 NZ).
assert (T : Rabs (Z0 + Z1) <= Rabs q + Rabs ((Z0 + Z1) - q)).
{ replace (Z0 + Z1) with (q + ((Z0 + Z1) - q)) at 1 by ring. apply Rabs_triang. }
rewrite Rmult_assoc in B. lra.
Qed.

(* Every value of the real model is in range when |x| <= H and |x/a| <= H. *)
Lemma div_2_1_range :
  (4 <= prec)%Z ->
  forall X0 X1 A : R, normalized_2 emin prec X0 X1 -> format A -> A <> 0 -> Rabs A <= Omega ->
  Rabs (X0 + X1) <= H -> Rabs ((X0 + X1) / A) <= H ->
  let Th := rnd (X0 / A) in let Ph := rnd (Th * A) in let Pl := rnd (Th * A - Ph) in
  let Dh := rnd (X0 - Ph) in let Dt := rnd (Dh - Pl) in let D := rnd (Dt + X1) in
  let Tl := rnd (D / A) in
  inrange Th /\ inrange Ph /\ inrange Pl /\ inrange Dh /\ inrange Dt /\ inrange D /\ inrange Tl.
Proof.
intros Hp X0 X1 A Nx FA ZA AO HX HQ Th Ph Pl Dh Dt D Tl.
generalize (u_le_16 prec Hp) (eta_le_64 prec emax Hp) (H_ge_8U prec emax Hp) (U_ge_2 prec emax)
  (Omega_2H prec emax) (U_eq prec emax).
intros u16 e64 H8 U2 EO EU.
assert (u0 : 0 < u prec) by apply bpow_gt_0.
assert (e0 : 0 < eta emin) by apply bpow_gt_0.
assert (uH : u prec * H = / 2 * U) by (rewrite EU; field).
set (m := Rabs A).
assert (m0 : 0 < m) by (apply Rabs_pos_lt; exact ZA).
assert (me : eta emin <= m) by (apply (eta_le_abs prec emax); assumption).
assert (mO : m * eta emin <= / 2) by (apply (eta_Omega prec emax Hp); assumption).
set (al := Rabs X0).
assert (al0 : 0 <= al) by apply Rabs_pos.
assert (alH : al <= H) by exact (lead_le_bpow prec emax X0 X1 (emax - 1) Nx HX).
assert (X1u : Rabs X1 <= u prec * al) by exact (normalized_2_tail_rel emin prec X0 X1 Nx).
assert (hd : (1 - u prec) * al <= Rabs (X0 + X1)) by exact (normalized_2_head_le prec emax X0 X1 Nx).
(* the exact quotient of the leading limb *)
set (P := X0 / A) in *.
assert (EP : X0 = P * A) by (unfold P; field; exact ZA).
assert (Pm : al = Rabs P * m) by (unfold al, m; rewrite <- Rabs_mult, <- EP; reflexivity).
assert (Qm : Rabs ((X0 + X1) / A) * m = Rabs (X0 + X1)).
{ unfold m. rewrite <- Rabs_mult. f_equal. field. exact ZA. }
assert (PH : Rabs P <= 16 / 15 * H).
{ assert (K : (1 - u prec) * Rabs P * m <= H * m).
  { rewrite Rmult_assoc, <- Pm. apply Rle_trans with (1 := hd). rewrite <- Qm.
    apply Rmult_le_compat_r; lra. }
  assert (K2 : (1 - u prec) * Rabs P <= H) by (apply Rmult_le_reg_r with m; lra).
  assert (K3 : u prec * Rabs P <= / 16 * Rabs P) by (apply Rmult_le_compat_r; [apply Rabs_pos|lra]).
  lra. }
assert (ITh : inrange Th).
{ unfold Th. apply (rnd_le_Omega prec emax). rewrite EO. lra. }
assert (ETh : Rabs (Th - P) <= u prec * Rabs P + / 2 * eta emin) by exact (rnd_err_le prec emax P).
set (M := u prec * al + m * eta emin + eta emin).
assert (EM : M = u prec * al + m * eta emin + eta emin) by reflexivity.
assert (ua0 : 0 <= u prec * al) by (apply Rmult_le_pos; lra).
assert (me0 : 0 <= m * eta emin) by (apply Rmult_le_pos; lra).
assert (M0 : eta emin <= M) by lra.
assert (uM : u prec * M <= / 16 * M) by (apply Rmult_le_compat_r; lra).
assert (uaH : u prec * al <= u prec * H) by (apply Rmult_le_compat_l; lra).
assert (MU : M <= / 2 * U + 1) by lra.
(* the remainder of th, and the product th a *)
assert (R0 : Rabs (Th * A - X0) <= u prec * al + / 2 * (m * eta emin)).
{ replace (Th * A - X0) with ((Th - P) * A) by (rewrite EP; ring).
  rewrite Rabs_mult. fold m.
  apply Rle_trans with ((u prec * Rabs P + / 2 * eta emin) * m).
  - apply Rmult_le_compat_r; lra.
  - rewrite Pm. apply Req_le. ring. }
assert (TA : Rabs (Th * A) <= al + M).
{ replace (Th * A) with (X0 + (Th * A - X0)) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _). fold al. lra. }
assert (IPh : inrange Ph).
{ unfold Ph. apply (rnd_le_Omega prec emax). rewrite EO. lra. }
assert (EPh : Rabs (Th * A - Ph) <= 2 * M).
{ unfold Ph. replace (Th * A - rnd (Th * A)) with (- (rnd (Th * A) - Th * A)) by ring.
  rewrite Rabs_Ropp. apply Rle_trans with (1 := rnd_err_le prec emax (Th * A)).
  assert (K : u prec * Rabs (Th * A) <= u prec * (al + M)) by (apply Rmult_le_compat_l; lra).
  lra. }
assert (BPl : Rabs Pl <= 3 * M).
{ unfold Pl. apply Rle_trans with (1 := rnd_abs_lin prec emax _ _ EPh). lra. }
assert (IPl : inrange Pl) by (apply (le_Omega_inrange prec emax); rewrite EO; lra).
assert (XPh : Rabs (X0 - Ph) <= 3 * M).
{ replace (X0 - Ph) with (- (Th * A - X0) + (Th * A - Ph)) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp. lra. }
assert (BDh : Rabs Dh <= 4 * M).
{ unfold Dh. apply Rle_trans with (1 := rnd_abs_lin prec emax _ _ XPh). lra. }
assert (IDh : inrange Dh) by (apply (le_Omega_inrange prec emax); rewrite EO; lra).
assert (BDt : Rabs Dt <= 8 * M).
{ unfold Dt. assert (K : Rabs (Dh - Pl) <= 7 * M).
  { unfold Rminus. apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp. lra. }
  apply Rle_trans with (1 := rnd_abs_lin prec emax _ _ K). lra. }
assert (IDt : inrange Dt) by (apply (le_Omega_inrange prec emax); rewrite EO; lra).
assert (BD : Rabs D <= 11 * M).
{ unfold D. assert (K : Rabs (Dt + X1) <= 9 * M).
  { apply Rle_trans with (1 := Rabs_triang _ _). lra. }
  apply Rle_trans with (1 := rnd_abs_lin prec emax _ _ K). lra. }
assert (ID : inrange D) by (apply (le_Omega_inrange prec emax); rewrite EO; lra).
(* the correction of the quotient *)
assert (DAm : Rabs (D / A) * m = Rabs D).
{ unfold m. rewrite <- Rabs_mult. f_equal. field. exact ZA. }
assert (K : Rabs D <= 11 * (u prec * Rabs P + eta emin + 1) * m).
{ apply Rle_trans with (1 := BD). rewrite EM, Pm. lra. }
assert (BQ : Rabs (D / A) <= 11 * (u prec * Rabs P + eta emin + 1)).
{ apply Rmult_le_reg_r with m. lra. lra. }
assert (uP : u prec * Rabs P <= u prec * (16 / 15 * H)) by (apply Rmult_le_compat_l; lra).
assert (ITl : inrange Tl).
{ unfold Tl. apply (rnd_le_Omega prec emax). rewrite EO. lra. }
repeat split; assumption.
Qed.

(* The kernel, followed operation by operation. *)
Lemma div_2_1_core :
  (4 <= prec)%Z ->
  forall x0 x1 a : float,
  let '(z0, z1) := div21 x0 x1 a in
  (fin z0 -> fin x0 /\ fin a /\ b2r a <> 0) /\
  (fin x0 -> fin x1 -> fin a -> b2r a <> 0 -> normalized_2 emin prec (b2r x0) (b2r x1) ->
   (fin z0 ->
    fin z1 /\ normalized_2 emin prec (b2r z0) (b2r z1) /\
    Rabs ((b2r z0 + b2r z1) - ((b2r x0 + b2r x1) / b2r a))
    <= 3 * u prec ^ 2 * Rabs ((b2r x0 + b2r x1) / b2r a) + 1 * eta emin
       + 2 * eta emin / Rabs (b2r a)) /\
   (Rabs (b2r x0 + b2r x1) <= H -> Rabs ((b2r x0 + b2r x1) / b2r a) <= H -> fin z0) /\
   (is_finite prec emax z0 = false -> rnd (b2r x0 / b2r a) <> 0)).
Proof.
intros Hp x0 x1 a.
rewrite div_2_1_eq.
set (th := fdiv x0 a). set (ph := prod th a). set (pl := fms th a ph).
set (dh := sub x0 ph). set (dt := sub dh pl). set (d := add dt x1). set (tl := fdiv d a).
generalize (f2s_step prec emax nan_plus nan_minus th tl).
destruct (f2s th tl) as [z0 z1]. intros [C2 V2].
split.
{ (* the cone of z0 *)
  intros Fz. destruct (C2 Fz) as [Fth Ftl].
  assert (Fd : fin d) by exact (div_finite_l prec emax nan_div d a Ftl).
  destruct (add_finite_inv prec emax nan_plus dt x1 Fd) as [Fdt _].
  destruct (sub_finite_inv prec emax nan_minus dh pl Fdt) as [_ Fpl].
  destruct (fms_finite_inv prec emax nan_opp nan_fma th a ph Fpl) as [_ [Fa _]].
  split; [exact (div_finite_l prec emax nan_div x0 a Fth)|].
  split; [exact Fa|exact (div_nonzero prec emax nan_div x0 a Fth Fa)]. }
intros F0 F1 Fa Za Nx.
set (X0 := b2r x0) in *. set (X1 := b2r x1) in *. set (A := b2r a) in *.
set (Th := rnd (X0 / A)). set (Ph := rnd (Th * A)). set (Pl := rnd (Th * A - Ph)).
set (Dh := rnd (X0 - Ph)). set (Dt := rnd (Dh - Pl)). set (D := rnd (Dt + X1)).
set (Tl := rnd (D / A)).
(* each operation: finite exactly when the value of the real model is in range *)
assert (Sth : (fin th <-> inrange Th) /\ (fin th -> b2r th = Th))
  by exact (div_spec prec emax nan_div x0 a F0 Fa Za).
assert (Sph : fin th -> (fin ph <-> inrange Ph) /\ (fin ph -> b2r ph = Ph)).
{ intros Fth. unfold Ph. rewrite <- (proj2 Sth Fth), <- (Rplus_0_r (b2r th * A)).
  exact (prod_spec prec emax nan_fma th a Fth Fa). }
assert (Spl : fin th -> fin ph -> (fin pl <-> inrange Pl) /\ (fin pl -> b2r pl = Pl)).
{ intros Fth Fph. unfold Pl. rewrite <- (proj2 (Sph Fth) Fph), <- (proj2 Sth Fth).
  exact (fms_spec prec emax nan_opp nan_fma th a ph Fth Fa Fph). }
assert (Sdh : fin th -> fin ph -> (fin dh <-> inrange Dh) /\ (fin dh -> b2r dh = Dh)).
{ intros Fth Fph. unfold Dh. rewrite <- (proj2 (Sph Fth) Fph).
  exact (sub_spec prec emax nan_minus x0 ph F0 Fph). }
assert (Sdt : fin th -> fin ph -> fin pl -> fin dh ->
              (fin dt <-> inrange Dt) /\ (fin dt -> b2r dt = Dt)).
{ intros Fth Fph Fpl Fdh. unfold Dt.
  rewrite <- (proj2 (Sdh Fth Fph) Fdh), <- (proj2 (Spl Fth Fph) Fpl).
  exact (sub_spec prec emax nan_minus dh pl Fdh Fpl). }
assert (Sd : fin th -> fin ph -> fin pl -> fin dh -> fin dt ->
             (fin d <-> inrange D) /\ (fin d -> b2r d = D)).
{ intros Fth Fph Fpl Fdh Fdt. unfold D. rewrite <- (proj2 (Sdt Fth Fph Fpl Fdh) Fdt).
  exact (add_spec prec emax nan_plus dt x1 Fdt F1). }
assert (Stl : fin th -> fin ph -> fin pl -> fin dh -> fin dt -> fin d ->
              (fin tl <-> inrange Tl) /\ (fin tl -> b2r tl = Tl)).
{ intros Fth Fph Fpl Fdh Fdt Fd. unfold Tl. rewrite <- (proj2 (Sd Fth Fph Fpl Fdh Fdt) Fd).
  exact (div_spec prec emax nan_div d a Fd Fa Za). }
(* a finite tl: every value before it is finite and is that of the real model *)
assert (Back : fin tl -> fin th /\ b2r th = Th /\ b2r tl = Tl).
{ intros Ftl.
  assert (Fd : fin d) by exact (div_finite_l prec emax nan_div d a Ftl).
  destruct (add_finite_inv prec emax nan_plus dt x1 Fd) as [Fdt _].
  destruct (sub_finite_inv prec emax nan_minus dh pl Fdt) as [Fdh Fpl].
  destruct (fms_finite_inv prec emax nan_opp nan_fma th a ph Fpl) as [Fth [_ Fph]].
  split; [exact Fth|split; [exact (proj2 Sth Fth)|]].
  exact (proj2 (Stl Fth Fph Fpl Fdh Fdt Fd) Ftl). }
(* values of the real model in range: tl is finite *)
assert (Fwd : inrange Th -> inrange Ph -> inrange Pl -> inrange Dh -> inrange Dt ->
              inrange D -> inrange Tl -> fin tl).
{ intros I1 I2 I3 I4 I5 I6 I7.
  assert (Fth : fin th) by (apply (proj1 Sth); exact I1).
  assert (Fph : fin ph) by (apply (proj1 (Sph Fth)); exact I2).
  assert (Fpl : fin pl) by (apply (proj1 (Spl Fth Fph)); exact I3).
  assert (Fdh : fin dh) by (apply (proj1 (Sdh Fth Fph)); exact I4).
  assert (Fdt : fin dt) by (apply (proj1 (Sdt Fth Fph Fpl Fdh)); exact I5).
  assert (Fd : fin d) by (apply (proj1 (Sd Fth Fph Fpl Fdh Fdt)); exact I6).
  apply (proj1 (Stl Fth Fph Fpl Fdh Fdt Fd)); exact I7. }
(* the real model *)
assert (FA : format A) by apply (b2r_format prec emax).
assert (EMod : Model.div_2_1 emin prec tie_even X0 X1 A = fast_two_sum emin prec tie_even Th Tl)
  by exact (div_2_1_model X0 X1 A).
generalize (div_2_1_correct emin prec Hp X0 X1 A Nx FA Za). rewrite EMod.
destruct (fast_two_sum emin prec tie_even Th Tl) as [Z0 Z1] eqn:EZ. intros [NZ BZ].
assert (E0 : rnd (Th + Tl) = Z0).
{ change Z0 with (fst (Z0, Z1)). rewrite <- EZ. reflexivity. }
assert (R0 : rnd 0 = 0) by (apply round_0; auto with typeclass_instances).
assert (I0 : inrange 0) by (unfold IeeeBridge.inrange; rewrite Rabs_R0; apply bpow_gt_0).
split; [|split].
- (* correctness *)
  intros Fz. destruct (C2 Fz) as [Fth Ftl]. destruct (Back Ftl) as [_ [Eth Etl]].
  destruct (V2 Fth Ftl) as [_ V]. rewrite Eth, Etl, EZ in V. cbn [fst snd] in V.
  destruct (V Fz NZ) as [Fz1 E]. injection E as E1 E2. rewrite E1, E2.
  split; [exact Fz1|split; assumption].
- (* threshold *)
  intros HX HQ.
  destruct (div_2_1_range Hp X0 X1 A Nx FA Za (b2r_le_Omega prec emax a) HX HQ)
    as [I1 [I2 [I3 [I4 [I5 [I6 I7]]]]]].
  assert (Ftl : fin tl) by exact (Fwd I1 I2 I3 I4 I5 I6 I7).
  destruct (Back Ftl) as [Fth [Eth Etl]].
  apply (proj2 (proj1 (V2 Fth Ftl))). rewrite Eth, Etl, E0.
  apply (quot_lead_inrange Hp Z0 Z1 ((X0 + X1) / A) (Rabs A) 3 NZ HQ).
  + apply (eta_le_abs prec emax); assumption.
  + lra.
  + exact BZ.
- (* overflow: the leading quotient does not round to zero *)
  intros Nz K.
  assert (EPh : Ph = 0) by (unfold Ph; rewrite K, Rmult_0_l; exact R0).
  assert (EPl : Pl = 0) by (unfold Pl; rewrite K, EPh, Rmult_0_l, Rminus_0_r; exact R0).
  assert (RX : rnd X0 = X0).
  { apply round_generic; auto with typeclass_instances. apply (b2r_format prec emax). }
  assert (EDh : Dh = X0) by (unfold Dh; rewrite EPh, Rminus_0_r; exact RX).
  assert (EDt : Dt = X0) by (unfold Dt; rewrite EDh, EPl, Rminus_0_r; exact RX).
  assert (ED : D = X0).
  { unfold D. rewrite EDt. destruct Nx as [_ [_ Hn]]. symmetry. exact Hn. }
  assert (ETl : Tl = 0) by (unfold Tl; rewrite ED; exact K).
  assert (IX : inrange X0) by apply (b2r_inrange prec emax).
  assert (I1 : inrange Th) by (rewrite K; exact I0).
  assert (Ftl : fin tl).
  { apply Fwd; trivial; [rewrite EPh|rewrite EPl|rewrite EDh|rewrite EDt|rewrite ED|rewrite ETl];
      assumption. }
  destruct (Back Ftl) as [Fth [Eth Etl]].
  assert (Fz : fin z0).
  { apply (proj2 (proj1 (V2 Fth Ftl))). rewrite Eth, Etl, K, ETl, Rplus_0_r, R0. exact I0. }
  congruence.
Qed.

End IeeeDiv21.

(** * The generated statements (proofs/gen/IeeeStatements.v) *)

Theorem div_2_1_ieee_correct : div_2_1_ieee_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_fma nan_div Hp4 x0 x1 a F0 F1 Fa Nx Za.
generalize (div_2_1_core prec emax nan_plus nan_minus nan_opp nan_fma nan_div Hp4 x0 x1 a).
destruct (IeeeModel.div_2_1 prec emax nan_plus nan_minus nan_opp nan_fma nan_div x0 x1 a)
  as [z0 z1].
intros [_ K]. exact (proj1 (K F0 F1 Fa Za Nx)).
Qed.

Theorem div_2_1_ieee_finite : div_2_1_ieee_finite_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_fma nan_div Hp4 x0 x1 a F0 F1 Fa Nx Za
  HX HQ.
generalize (div_2_1_core prec emax nan_plus nan_minus nan_opp nan_fma nan_div Hp4 x0 x1 a).
destruct (IeeeModel.div_2_1 prec emax nan_plus nan_minus nan_opp nan_fma nan_div x0 x1 a)
  as [z0 z1].
intros [_ K]. destruct (K F0 F1 Fa Za Nx) as [C [T _]].
assert (Fz : is_finite prec emax z0 = true) by exact (T HX HQ).
split; [exact Fz|exact (proj1 (C Fz))].
Qed.

(* div_2_1_entry is div_2_1 on the guard of a, which is a finite number of the same value. *)
Lemma div_2_1_entry_eq :
  forall prec emax {Hp : Prec_gt_0 prec} {He : BinarySingleNaN.Prec_lt_emax prec emax}
         nan_plus nan_minus nan_opp nan_fma nan_div x0 x1 a,
  IeeeModel.div_2_1_entry prec emax nan_plus nan_minus nan_opp nan_fma nan_div x0 x1 a =
  IeeeModel.div_2_1 prec emax nan_plus nan_minus nan_opp nan_fma nan_div x0 x1
    (IeeeOperations.guard prec emax nan_plus a).
Proof.
intros. unfold IeeeModel.div_2_1_entry. cbv zeta.
destruct (IeeeModel.div_2_1 prec emax nan_plus nan_minus nan_opp nan_fma nan_div x0 x1
            (IeeeOperations.guard prec emax nan_plus a)). reflexivity.
Qed.

Theorem div_2_1_entry_ieee_correct : div_2_1_entry_ieee_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_fma nan_div Hp4 x0 x1 a F0 F1 Fa Nx Za.
rewrite div_2_1_entry_eq.
generalize (div_2_1_core prec emax nan_plus nan_minus nan_opp nan_fma nan_div Hp4 x0 x1
              (IeeeOperations.guard prec emax nan_plus a)).
rewrite (guard_val prec emax nan_plus a), (guard_finite prec emax nan_plus a).
destruct (IeeeModel.div_2_1 prec emax nan_plus nan_minus nan_opp nan_fma nan_div x0 x1
            (IeeeOperations.guard prec emax nan_plus a)) as [z0 z1].
intros [_ K]. exact (proj1 (K F0 F1 Fa Za Nx)).
Qed.

Theorem div_2_1_entry_ieee_finite : div_2_1_entry_ieee_finite_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_fma nan_div Hp4 x0 x1 a F0 F1 Fa Nx Za
  HX HQ.
rewrite div_2_1_entry_eq.
generalize (div_2_1_core prec emax nan_plus nan_minus nan_opp nan_fma nan_div Hp4 x0 x1
              (IeeeOperations.guard prec emax nan_plus a)).
rewrite (guard_val prec emax nan_plus a), (guard_finite prec emax nan_plus a).
destruct (IeeeModel.div_2_1 prec emax nan_plus nan_minus nan_opp nan_fma nan_div x0 x1
            (IeeeOperations.guard prec emax nan_plus a)) as [z0 z1].
intros [_ K]. destruct (K F0 F1 Fa Za Nx) as [C [T _]].
assert (Fz : is_finite prec emax z0 = true) by exact (T HX HQ).
split; [exact Fz|exact (proj1 (C Fz))].
Qed.
