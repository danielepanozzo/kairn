(* The bridge from the real model to the IEEE model for straight-line programs rounded upward,
   in one direction (docs/developer/design/upward-multi.md, "The two models").

   A program is a list of instructions over the operations of the two-limb listings: the sums,
   differences, products and fused multiply-adds rounded toward +infinity (add_ru, sub_ru,
   mul_ru, fma_ru, fms_ru), the exact neg and abs, the minimum min_nl and the maximum max_nl, the
   comparisons lt, le, eq, unord, the bit tests le0, lt0 and same, the operations and, or, not on
   masks, the selects of a limb and of a mask, and copy. Its values are the inputs (the
   arguments of the kernel and its constants: 0, const inf, const nan, const max, ...), then one
   value per instruction; an operand is a position in that list, as in Program.v.

   The two runs of a program:
   - urunB, the IEEE model: Flocq's binary_float prec emax with the operations of
     IeeeUpwardOperations.v and IeeeOperations.v (Bplus, Bminus, Bmult, Bfma with mode_UP,
     Bopp, Babs, Bltb, Bleb, Beqb), and min_nl, max_nl, le0, lt0, same as variables of the
     section with their properties min_nl_ok, max_nl_ok, sign_ok (one hypothesis for le0, one
     for lt0) and same_ok, as in the generated models. A value is a limb (Limb x) or a mask
     (Mask m).
   - urunR, the real model of the two-limb proofs (Upward2RealSum.v and the files of
     Upward2Real*.v, the probes of experiments/upward2/proofs/ moved into the library): each
     operation rounded up in FLT_exp emin prec, RU of proofs/gen/Statements.v, with no largest
     number (here emin = 3 - emax - prec, the smallest exponent of the IEEE format). A value is an
     extended real number RX x (a real number XFin r, an infinity or a NaN: the constants), a
     mask RMask m, or RAny, the value this model does not compute: an arithmetic operation of
     which an operand is not a real number, a minimum or maximum whose second operand is a
     NaN (min_nl_ok and max_nl_ok say nothing of that case), an operation on a value of the
     other kind. The theorem says nothing about the IEEE values at those positions. The
     minimum and the maximum of two real numbers are written XFin (Rmin a b) and
     XFin (Rmax a b) (xmin_r, xmax_r: the same values as xmin and xmax of Rectangle.v), so
     that the real run of a listing computes past them: in the listings a minimum feeds later
     sums (the error term of every two_sum).

   The tests whose answer the real values do not decide. A comparison of two extended real
   numbers is decided (Flocq's Bcompare compares values, so +0 and -0 compare equal; every
   comparison with a NaN is false). The bit tests are not decided on zeros: le0 and lt0
   answer as the IEEE comparison with 0 on every operand that is neither a NaN nor a zero
   (where a <= 0 and a < 0 agree), either answer otherwise (sign_ok); same answers true on
   equal values that are not zeros and false on different values, either answer on two zeros
   and on a NaN (same_ok). The real run takes those
   answers from an oracle o : nat -> bool, by position: urunR o. The bridge instantiates the
   oracle with the answers of the IEEE run (uoracle), so that the real run is defined for
   every program; a statement that does not depend on these answers is proved for every
   oracle (bridge_up_forall). When the operand is a real number r <> 0, the oracle is not
   consulted (ustepR_le0_real, ustepR_lt0_real, ustepR_same_real).

   What is proved:
   - bridge_up: for IEEE inputs related to the real inputs (urel: a limb x and RX (xval x), a
     mask and the same mask), if every real number of the real run is below 2^emax in magnitude
     (uinrange), then every IEEE value is related to the real value at its position: a limb
     whose real value is RX (XFin r) is finite with value r (bridge_read), a limb whose real
     value is an infinity or a NaN is that infinity or a NaN, and a mask has the real run's
     answer (bridge_read_mask). With finite inputs this is the design page's statement
     (bridge_up_finite): every IEEE value is finite with the real run's value, and every
     comparison has the real run's answer.
   - bridge_up_forall: the same, for a property of the real run proved for every oracle.
   One direction only: under rounding upward a negative overflow gives -Omega, a finite number,
   so an IEEE run can be finite where the real run is out of range (IeeeBridge.v's run_sim is
   an equivalence for rounding to nearest, which this cannot be).

   The operations, one by one (bu_add_ru_in, bu_sub_ru_in, bu_mul_ru_in, bu_fma_ru_in,
   bu_fms_ru_in): finite operands whose result rounded up is below 2^emax give a finite result
   with that value, from Flocq's Bplus_correct, Bminus_correct, Bmult_correct and Bfma_correct
   with mode_UP; fms_ru a b c is fma_ru of a, b and the exact negation of c (fms_ru_fma,
   IeeeUpwardOps2.v; B2R_Bopp). neg and abs are exact on all values (xval_neg, xval_abs);
   min_nl and max_nl give the smaller and the greater extended real number of two operands that
   are not NaN, and the second operand when the first is a NaN (min_nl_nan, min_nl_xval,
   max_nl_nan and max_nl_xval of IeeeUpwardMax.v, from min_nl_ok and max_nl_ok).

   How a kernel's proof uses it (the step "in range" of the design page):
   1. The listing as data: a list of uinstr whose positions are the kernel's arguments, then
      its constants, then one position per statement of the listing (a pair line is two
      statements; a call of another kernel is written inline). A select of limbs is Usel, a
      select of masks Uselm.
   2. The glue to the generated function (proofs/gen/Upward2Model.v writes each kernel as a
      chain of lets over the same operations, `if m then a else b` for a select): one lemma
      K x.. = (ufl (urunB K_prog K_in) k0, ...), where K_in lists the arguments as Limb and
      the constants as Limb pzero, Limb pinf, ..., proved by
        cbv [K urunB urun ustepB ufl ubo getF getB nth app K_prog]; reflexivity
      (unfolding the called kernels too). The IEEE step is written so that this is a
      computation: a select returns Limb (if m then a else b), not one of its operands.
      two_sum_ru_run, fast_two_sum_ru_run and abs_sel_run below are of this form.
   3. The real inputs: urel_inputs relates K_in to map uinput K_in; a finite argument x
      stands for RX (XFin (val x)) (upward_xval_finite), 0 and const inf for RX (XFin 0) and
      RX (XInf false) by computation, const nan for RX XNaN (cnan_nan), and const max, cmax of
      IeeeUpwardOperations.v, for RX (XFin Omega) (cmax_xval, IeeeUpwardOps2.v).
   4. The real run: urunR o K_prog K_inR computes (cbv, or reflexivity against a stated list)
      to the list of the values of the real model, written with RU, Rmin, Rmax and the
      comparisons Rlt_bool, Rle_bool, Req_bool of the values; a select whose mask is such a
      comparison is resolved by a case on it. For a short listing a lemma states that list;
      for a kernel, the computed list is discharged by bu_range from hypotheses on its
      rounded values (IeeeUpward2Glue.v does this for upward_add_2). The lemma of magnitudes
      of the kernel gives every real number of it below 2^emax.
   5. bridge_up, then bridge_read at the output positions: the IEEE outputs are finite with
      the values of the real-model functions (Upward2Real*.v). If the listing has le0, lt0 or
      same on values that can be zeros, the real-model statement is proved for every oracle
      (each use is shown indifferent to the answer on a zero, as the comments of the C++
      header argue per use) and bridge_up_forall is used instead; abs_sel_bridge below is an
      example.

   Demonstrations, on listings of the design page's sum ("The sum, two limbs"):
   - two_sum_ru: Knuth's TwoSum rounded up with the minimum of its two error terms
     ([Knuth, TAOCP], docs/developer/design/phase0/references.md), two_sum of
     Upward2RealSum.v;
   - fast_two_sum_ru: Dekker's Fast2Sum rounded up ([Dekker 1971], fast_two_sum of
     Upward2RealSum.v) followed by the specials of the sum's listing: the head +infinity when
     the sum is +infinity (eq, select) and the second limb 0 when the head is not below
     const max (abs, lt, not, select); const max is an argument mx, any finite limb, so the
     theorem holds of cmax;
   - abs_sel: select(le0(x), neg(x), x), whose answer on a zero does not matter: the form
     for every oracle.
   Each states that the IEEE results are finite with the values of the real model, under the
   hypothesis that the intermediate values of the real model are below 2^emax. *)
From Stdlib Require Import Reals ZArith List Arith Bool Lia Lra.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Statements.
From Kairn Require Import IeeeVocabulary Rectangle IeeeExt IeeeDirected.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardMax IeeeUpwardOps.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeUpwardOps2 IeeeUpwardBits.
From Kairn Require Upward2RealSum.
Import ListNotations.
Open Scope R_scope.

(** * Programs *)

(* The instructions. The operands are positions in the list of values.
     Uadd a b, Usub a b, Umul a b    add_ru, sub_ru, mul_ru
     Ufma a b c, Ufms a b c          fma_ru a b c = RU(ab + c), fms_ru a b c = RU(ab - c)
     Uneg a, Uabs a                  neg, abs (exact)
     Umin a b, Umax a b              min_nl, max_nl
     Ult a b, Ule a b, Ueq a b       lt, le, eq (masks)
     Uunord a b                      unord: a or b is a NaN
     Ule0 a, Ult0 a, Usame a b       the bit tests le0, lt0, same
     Uand a b, Uor a b, Unot a       and, or, not of masks
     Usel m a b                      select of limbs: a when the mask m is true, else b
     Uselm m a b                     select of masks
     Ucopy a                         copy *)
Inductive uinstr : Set :=
  | Uadd (a b : nat)
  | Usub (a b : nat)
  | Umul (a b : nat)
  | Ufma (a b c : nat)
  | Ufms (a b c : nat)
  | Uneg (a : nat)
  | Uabs (a : nat)
  | Umin (a b : nat)
  | Umax (a b : nat)
  | Ult (a b : nat)
  | Ule (a b : nat)
  | Ueq (a b : nat)
  | Uunord (a b : nat)
  | Ule0 (a : nat)
  | Ult0 (a : nat)
  | Usame (a b : nat)
  | Uand (a b : nat)
  | Uor (a b : nat)
  | Unot (a : nat)
  | Usel (m a b : nat)
  | Uselm (m a b : nat)
  | Ucopy (a : nat).

Section URun.
Variable T : Type.
(* The meaning of one instruction, given the values defined so far. *)
Variable step : list T -> uinstr -> T.

(* The list of all values: the inputs e, then the value of each instruction. *)
Fixpoint urun (p : list uinstr) (e : list T) : list T :=
  match p with
  | [] => e
  | i :: q => urun q (e ++ [step e i])
  end.

Lemma urun_prefix : forall p e, exists t, urun p e = e ++ t.
Proof.
induction p as [|i q IH]; intros e; cbn [urun].
- exists []. now rewrite app_nil_r.
- destruct (IH (e ++ [step e i])) as [t Ht]. exists (step e i :: t).
  rewrite Ht, <- app_assoc. reflexivity.
Qed.

Lemma urun_nth_old :
  forall p e k d, (k < length e)%nat -> nth k (urun p e) d = nth k e d.
Proof. intros p e k d H. destruct (urun_prefix p e) as [t ->]. now apply app_nth1. Qed.

Lemma urun_Forall_prefix : forall (P : T -> Prop) p e, Forall P (urun p e) -> Forall P e.
Proof.
intros P p e H. destruct (urun_prefix p e) as [t E]. rewrite E in H.
apply Forall_app in H. now destruct H.
Qed.

End URun.

Arguments urun {T} step p e.

(** * Values *)

(* A value of the IEEE run: a limb or a mask. *)
Inductive uval (F : Type) : Type :=
  | Limb (x : F)
  | Mask (m : bool).
Arguments Limb {F} x.
Arguments Mask {F} m.

(* The limb of a value (d for a mask), the mask of a value (false for a limb). *)
Definition getF {F : Type} (d : F) (v : uval F) : F :=
  match v with Limb x => x | Mask _ => d end.
Definition getB {F : Type} (v : uval F) : bool :=
  match v with Mask m => m | Limb _ => false end.

(* The answers of an IEEE run, by position: the oracle of the real run that the bridge takes. *)
Definition uoracle {F : Type} (B : list (uval F)) (n : nat) : bool := getB (nth n B (Mask false)).

(* A value of the real run: an extended real number, a mask, or a value it does not compute. *)
Inductive rval : Type :=
  | RX (x : xreal)
  | RMask (m : bool)
  | RAny.

(* A value is in range: a real number below 2^emax in magnitude, or not a real number. *)
Definition uinrange (emax : Z) (v : rval) : Prop :=
  match v with
  | RX (XFin r) => Rabs r < bpow radix2 emax
  | _ => True
  end.

(* An extended real number is a NaN; a NaN or a zero; the unordered test of two. *)
Definition xnanb (x : xreal) : bool := match x with XNaN => true | _ => false end.
Definition xzeronan (x : xreal) : bool :=
  match x with XNaN => true | XFin r => Req_bool r 0 | XInf _ => false end.
Definition xunord (x y : xreal) : bool := xnanb x || xnanb y.

(* The operations of the real run that do not round. *)
Definition rmap (h : xreal -> xreal) (v : rval) : rval :=
  match v with RX x => RX (h x) | _ => RAny end.

(* The minimum or maximum h of two values that are not NaN; the second when the first is a
   NaN; nothing when the second is a NaN. *)
Definition rminmax (h : xreal -> xreal -> xreal) (v w : rval) : rval :=
  match v, w with
  | RX x, RX y => if xnanb y then RAny else if xnanb x then RX y else RX (h x y)
  | _, _ => RAny
  end.

(* A comparison c of two extended real numbers; d, the oracle's answer, otherwise. *)
Definition rcmp (c : xreal -> xreal -> bool) (d : bool) (v w : rval) : rval :=
  match v, w with
  | RX x, RX y => RMask (c x y)
  | _, _ => RMask d
  end.

(* A test le0 or lt0: the comparison c with 0 of a value that is neither a NaN nor a zero;
   the oracle's answer d otherwise. *)
Definition rsign (c : xreal -> xreal -> bool) (d : bool) (v : rval) : rval :=
  match v with
  | RX x => if xzeronan x then RMask d else RMask (c x (XFin 0))
  | _ => RMask d
  end.

(* The test same: the equality of two values that are not NaN, except on equal zeros; the
   oracle's answer d on those and on NaN. *)
Definition rsame (d : bool) (v w : rval) : rval :=
  match v, w with
  | RX x, RX y =>
      if xnanb x || xnanb y || (xeq x y && xzeronan x) then RMask d else RMask (xeq x y)
  | _, _ => RMask d
  end.

Definition rbool2 (f : bool -> bool -> bool) (v w : rval) : rval :=
  match v, w with RMask a, RMask b => RMask (f a b) | _, _ => RAny end.
Definition rnot (v : rval) : rval :=
  match v with RMask a => RMask (negb a) | _ => RAny end.

(* A select, of a limb (pick = rlimb) or of a mask (pick = rmaskv). *)
Definition rlimb (v : rval) : rval := match v with RX x => RX x | _ => RAny end.
Definition rmaskv (v : rval) : rval := match v with RMask m => RMask m | _ => RAny end.
Definition rsel (pick : rval -> rval) (m v w : rval) : rval :=
  match m with RMask c => if c then pick v else pick w | _ => RAny end.

Lemma bu_xmin_fin : forall x y : R, xmin (XFin x) (XFin y) = XFin (Rmin x y).
Proof.
intros x y. unfold xmin, xlt. destruct (Rlt_bool_spec y x) as [H|H].
- rewrite Rmin_right by lra. reflexivity.
- rewrite Rmin_left by lra. reflexivity.
Qed.

Lemma bu_xmax_fin : forall x y : R, xmax (XFin x) (XFin y) = XFin (Rmax x y).
Proof.
intros x y. unfold xmax, xlt. destruct (Rlt_bool_spec x y) as [H|H].
- rewrite Rmax_right by lra. reflexivity.
- rewrite Rmax_left by lra. reflexivity.
Qed.

Lemma bu_xeq_eq : forall x y : xreal, xeq x y = true -> x = y.
Proof.
intros [|s|r] [|s'|r'] H; cbn [xeq] in H; try discriminate H.
- apply Bool.eqb_prop in H. now subst.
- destruct (Req_bool_spec r r') as [E|E]; [now subst|discriminate H].
Qed.

Lemma bu_xeq_refl : forall x : xreal, x <> XNaN -> xeq x x = true.
Proof.
intros [|s|r] H; cbn [xeq].
- now elim H.
- apply Bool.eqb_reflx.
- now apply Req_bool_true.
Qed.

(* The minimum and the maximum of the real run: Rmin and Rmax on two real numbers, written so
   that a later operation of the run sees a real number (xmin and xmax reduce only to a test of
   Rlt_bool); xmin and xmax otherwise. *)
Definition xmin_r (x y : xreal) : xreal :=
  match x, y with XFin a, XFin b => XFin (Rmin a b) | _, _ => xmin x y end.
Definition xmax_r (x y : xreal) : xreal :=
  match x, y with XFin a, XFin b => XFin (Rmax a b) | _, _ => xmax x y end.

Lemma xmin_r_eq : forall x y : xreal, xmin_r x y = xmin x y.
Proof. intros [|s|a] [|s'|b]; try reflexivity. cbn [xmin_r]. symmetry. apply bu_xmin_fin. Qed.

Lemma xmax_r_eq : forall x y : xreal, xmax_r x y = xmax x y.
Proof. intros [|s|a] [|s'|b]; try reflexivity. cbn [xmax_r]. symmetry. apply bu_xmax_fin. Qed.

(** * The real run *)

Section RealRun.
Variable emin prec : Z.

(* An operation rounded up, on real numbers only. *)
Definition rarith2 (g : R -> R -> R) (v w : rval) : rval :=
  match v, w with
  | RX (XFin x), RX (XFin y) => RX (XFin (RU emin prec (g x y)))
  | _, _ => RAny
  end.
Definition rarith3 (g : R -> R -> R -> R) (u v w : rval) : rval :=
  match u, v, w with
  | RX (XFin x), RX (XFin y), RX (XFin z) => RX (XFin (RU emin prec (g x y z)))
  | _, _, _ => RAny
  end.

(* The answers of the tests that the real values do not decide, by position. *)
Variable o : nat -> bool.

Definition ustepR (e : list rval) (i : uinstr) : rval :=
  match i with
  | Uadd a b => rarith2 Rplus (nth a e RAny) (nth b e RAny)
  | Usub a b => rarith2 Rminus (nth a e RAny) (nth b e RAny)
  | Umul a b => rarith2 Rmult (nth a e RAny) (nth b e RAny)
  | Ufma a b c => rarith3 (fun x y z => x * y + z) (nth a e RAny) (nth b e RAny) (nth c e RAny)
  | Ufms a b c => rarith3 (fun x y z => x * y - z) (nth a e RAny) (nth b e RAny) (nth c e RAny)
  | Uneg a => rmap xopp (nth a e RAny)
  | Uabs a => rmap xabs (nth a e RAny)
  | Umin a b => rminmax xmin_r (nth a e RAny) (nth b e RAny)
  | Umax a b => rminmax xmax_r (nth a e RAny) (nth b e RAny)
  | Ult a b => rcmp xlt (o (length e)) (nth a e RAny) (nth b e RAny)
  | Ule a b => rcmp xle (o (length e)) (nth a e RAny) (nth b e RAny)
  | Ueq a b => rcmp xeq (o (length e)) (nth a e RAny) (nth b e RAny)
  | Uunord a b => rcmp xunord (o (length e)) (nth a e RAny) (nth b e RAny)
  | Ule0 a => rsign xle (o (length e)) (nth a e RAny)
  | Ult0 a => rsign xlt (o (length e)) (nth a e RAny)
  | Usame a b => rsame (o (length e)) (nth a e RAny) (nth b e RAny)
  | Uand a b => rbool2 andb (nth a e RAny) (nth b e RAny)
  | Uor a b => rbool2 orb (nth a e RAny) (nth b e RAny)
  | Unot a => rnot (nth a e RAny)
  | Usel m a b => rsel rlimb (nth m e RAny) (nth a e RAny) (nth b e RAny)
  | Uselm m a b => rsel rmaskv (nth m e RAny) (nth a e RAny) (nth b e RAny)
  | Ucopy a => nth a e RAny
  end.

Definition urunR (p : list uinstr) (e : list rval) : list rval := urun ustepR p e.

(* On a real number that is not zero, the bit tests do not consult the oracle. *)
Lemma ustepR_le0_real :
  forall e a r, nth a e RAny = RX (XFin r) -> r <> 0 ->
  ustepR e (Ule0 a) = RMask (Rle_bool r 0).
Proof.
intros e a r E N. cbn [ustepR]. rewrite E. cbn [rsign xzeronan xle].
rewrite Req_bool_false by exact N. reflexivity.
Qed.

Lemma ustepR_lt0_real :
  forall e a r, nth a e RAny = RX (XFin r) -> r <> 0 ->
  ustepR e (Ult0 a) = RMask (Rlt_bool r 0).
Proof.
intros e a r E N. cbn [ustepR]. rewrite E. cbn [rsign xzeronan xlt].
rewrite Req_bool_false by exact N. reflexivity.
Qed.

Lemma ustepR_same_real :
  forall e a b r s, nth a e RAny = RX (XFin r) -> nth b e RAny = RX (XFin s) ->
  r <> 0 \/ s <> 0 -> ustepR e (Usame a b) = RMask (Req_bool r s).
Proof.
intros e a b r s Ea Eb N. cbn [ustepR]. rewrite Ea, Eb. cbn [rsame xnanb xeq xzeronan orb].
destruct (Req_bool_spec r s) as [E|E]; [|reflexivity].
subst s. rewrite Req_bool_false; [reflexivity|]. destruct N; assumption.
Qed.

End RealRun.

(** * The demonstrations as programs *)

(* two_sum(a, b): inputs a (0), b (1). *)
Definition two_sum_prog : list uinstr :=
  [Uadd 0 1;       (* 2  s  = add_ru(a, b) *)
   Usub 0 2;       (* 3  ra = sub_ru(a, s) *)
   Uadd 3 1;       (* 4  ta = add_ru(ra, b) *)
   Usub 1 2;       (* 5  rb = sub_ru(b, s) *)
   Uadd 5 0;       (* 6  tb = add_ru(rb, a) *)
   Umin 4 6].      (* 7  e  = min_nl(ta, tb) *)

(* fast_two_sum(a, b) and the specials: inputs a (0), b (1), const inf (2), const max (3),
   0 (4). *)
Definition fast_two_sum_prog : list uinstr :=
  [Uadd 0 1;       (* 5  s    = add_ru(a, b) *)
   Usub 0 5;       (* 6  z    = sub_ru(a, s) *)
   Uadd 6 1;       (* 7  e    = add_ru(z, b) *)
   Ueq 5 2;        (* 8  pinf = eq(s, const inf) *)
   Usel 8 2 5;     (* 9  zh   = select(pinf, const inf, s) *)
   Uabs 9;         (* 10 az   = abs(zh) *)
   Ult 10 3;       (* 11 lm   = lt(az, const max) *)
   Unot 11;        (* 12 big  = not(lm) *)
   Usel 12 4 7].   (* 13 zl   = select(big, 0, e) *)

(* select(le0(x), neg(x), x): input x (0). *)
Definition abs_sel_prog : list uinstr :=
  [Ule0 0;         (* 1  n = le0(x) *)
   Uneg 0;         (* 2  m = neg(x) *)
   Usel 1 2 0].    (* 3  y = select(n, m, x) *)

(* Their real runs, computed. *)
Lemma two_sum_real :
  forall emin prec o x y,
  urunR emin prec o two_sum_prog [RX (XFin x); RX (XFin y)] =
  [RX (XFin x); RX (XFin y);
   RX (XFin (RU emin prec (x + y)));
   RX (XFin (RU emin prec (x - RU emin prec (x + y))));
   RX (XFin (RU emin prec (RU emin prec (x - RU emin prec (x + y)) + y)));
   RX (XFin (RU emin prec (y - RU emin prec (x + y))));
   RX (XFin (RU emin prec (RU emin prec (y - RU emin prec (x + y)) + x)));
   RX (XFin (Rmin (RU emin prec (RU emin prec (x - RU emin prec (x + y)) + y))
                  (RU emin prec (RU emin prec (y - RU emin prec (x + y)) + x))))].
Proof. intros. reflexivity. Qed.

Lemma fast_two_sum_real :
  forall emin prec o x y m,
  urunR emin prec o fast_two_sum_prog
    [RX (XFin x); RX (XFin y); RX (XInf false); RX (XFin m); RX (XFin 0)] =
  [RX (XFin x); RX (XFin y); RX (XInf false); RX (XFin m); RX (XFin 0);
   RX (XFin (RU emin prec (x + y)));
   RX (XFin (RU emin prec (x - RU emin prec (x + y))));
   RX (XFin (RU emin prec (RU emin prec (x - RU emin prec (x + y)) + y)));
   RMask false;
   RX (XFin (RU emin prec (x + y)));
   RX (XFin (Rabs (RU emin prec (x + y))));
   RMask (Rlt_bool (Rabs (RU emin prec (x + y))) m);
   RMask (negb (Rlt_bool (Rabs (RU emin prec (x + y))) m));
   if negb (Rlt_bool (Rabs (RU emin prec (x + y))) m) then RX (XFin 0)
   else RX (XFin (RU emin prec (RU emin prec (x - RU emin prec (x + y)) + y)))].
Proof. intros. reflexivity. Qed.

Lemma abs_sel_real :
  forall emin prec o x,
  urunR emin prec o abs_sel_prog [RX (XFin x)] =
  [RX (XFin x);
   (if Req_bool x 0 then RMask (o 1%nat) else RMask (Rle_bool x 0));
   RX (XFin (- x));
   rsel rlimb (if Req_bool x 0 then RMask (o 1%nat) else RMask (Rle_bool x 0))
     (RX (XFin (- x))) (RX (XFin x))].
Proof. intros. reflexivity. Qed.

(** * The range of a computed real run *)

(* Forall (uinrange emax) of a computed real run (a list written out), from hypotheses on its
   real numbers: each value is not a real number (a mask, an infinity), an input (B2R of a
   finite limb: abs_B2R_lt_emax), 0, a hypothesis of the context, the absolute value or the
   negation of one, or the minimum or the maximum of two of these (Rmin_case, Rmax_case: the
   minima nested inside the operands stay folded, as the hypotheses write them). Used by the
   demonstrations below and by the glue of the generated kernels (IeeeUpward2Glue.v). *)
Ltac bu_range_one :=
  first [ exact I | assumption | apply abs_B2R_lt_emax
        | rewrite Rabs_R0; apply bpow_gt_0
        | rewrite Rabs_Rabsolu; first [assumption | apply abs_B2R_lt_emax]
        | rewrite Rabs_Ropp; first [assumption | apply abs_B2R_lt_emax] ].
Ltac bu_range :=
  repeat (first [apply Forall_nil | apply Forall_cons]);
  cbn [uinrange];
  first [ bu_range_one
        | match goal with
          | |- Rabs (Rmin ?a ?b) < ?X =>
              apply (Rmin_case a b (fun r => Rabs r < X)); cbv beta; bu_range_one
          | |- Rabs (Rmax ?a ?b) < ?X =>
              apply (Rmax_case a b (fun r => Rabs r < X)); cbv beta; bu_range_one
          end ].

(** * The IEEE run and the bridge *)

Section IeeeRun.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus : float -> float -> nan_of.
Variable nan_minus : float -> float -> nan_of.
Variable nan_mult : float -> float -> nan_of.
Variable nan_opp : float -> nan_of.
Variable nan_abs : float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable min_nl max_nl : float -> float -> float.
Variable le0 lt0 : float -> bool.
Variable same : float -> float -> bool.

Notation emin := (3 - emax - prec)%Z.
Notation RUp := (RU emin prec).
Notation fin x := (is_finite prec emax x = true).
Notation b2r := (B2R prec emax).
Notation xv := (@xval prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation fneg := (IeeeOperations.neg prec emax nan_opp).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation flt := (IeeeOperations.lt prec emax).
Notation fle := (IeeeOperations.le prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation add_ru := (IeeeUpwardOperations.add_ru prec emax nan_plus).
Notation sub_ru := (IeeeUpwardOperations.sub_ru prec emax nan_minus).
Notation mul_ru := (IeeeUpwardOperations.mul_ru prec emax nan_mult).
Notation fma_ru := (IeeeUpwardOperations.fma_ru prec emax nan_fma).
Notation fms_ru := (IeeeUpwardOperations.fms_ru prec emax nan_opp nan_fma).
Notation unord := (IeeeUpwardOperations.unord prec emax).
Notation gF := (getF pzero).
Notation runR := (urunR emin prec).
Notation stepR := (ustepR emin prec).

(* The limb and the mask at position a. *)
Definition ufl (e : list (uval float)) (a : nat) : float := gF (nth a e (Mask false)).
Definition ubo (e : list (uval float)) (a : nat) : bool := getB (nth a e (Mask false)).

Definition ustepB (e : list (uval float)) (i : uinstr) : uval float :=
  match i with
  | Uadd a b => Limb (add_ru (ufl e a) (ufl e b))
  | Usub a b => Limb (sub_ru (ufl e a) (ufl e b))
  | Umul a b => Limb (mul_ru (ufl e a) (ufl e b))
  | Ufma a b c => Limb (fma_ru (ufl e a) (ufl e b) (ufl e c))
  | Ufms a b c => Limb (fms_ru (ufl e a) (ufl e b) (ufl e c))
  | Uneg a => Limb (fneg (ufl e a))
  | Uabs a => Limb (fabs (ufl e a))
  | Umin a b => Limb (min_nl (ufl e a) (ufl e b))
  | Umax a b => Limb (max_nl (ufl e a) (ufl e b))
  | Ult a b => Mask (flt (ufl e a) (ufl e b))
  | Ule a b => Mask (fle (ufl e a) (ufl e b))
  | Ueq a b => Mask (feq (ufl e a) (ufl e b))
  | Uunord a b => Mask (unord (ufl e a) (ufl e b))
  | Ule0 a => Mask (le0 (ufl e a))
  | Ult0 a => Mask (lt0 (ufl e a))
  | Usame a b => Mask (same (ufl e a) (ufl e b))
  | Uand a b => Mask (andb (ubo e a) (ubo e b))
  | Uor a b => Mask (orb (ubo e a) (ubo e b))
  | Unot a => Mask (negb (ubo e a))
  | Usel m a b => Limb (if ubo e m then ufl e a else ufl e b)
  | Uselm m a b => Mask (if ubo e m then ubo e a else ubo e b)
  | Ucopy a => nth a e (Mask false)
  end.

Definition urunB (p : list uinstr) (e : list (uval float)) : list (uval float) := urun ustepB p e.

(* An IEEE value and the real value at the same position: a limb stands for the extended real
   number (a finite limb for its value, an infinity for itself, a NaN for XNaN), a mask is the
   same mask; RAny relates to every value. *)
Definition urel (v : uval float) (w : rval) : Prop :=
  match v, w with
  | _, RAny => True
  | Limb x, RX r => xv x = r
  | Mask m, RMask m' => m = m'
  | _, _ => False
  end.

(* The real input of an IEEE input. *)
Definition uinput (v : uval float) : rval :=
  match v with Limb x => RX (xv x) | Mask m => RMask m end.

Lemma urel_inputs : forall eB, Forall2 urel eB (map uinput eB).
Proof.
induction eB as [|v eB IH].
- constructor.
- constructor; [|exact IH]. destruct v; reflexivity.
Qed.

Lemma urel_nth :
  forall eB eR, Forall2 urel eB eR -> forall k, urel (nth k eB (Mask false)) (nth k eR RAny).
Proof.
intros eB eR H. induction H as [|v w eB eR Hvw H IH]; intros [|k].
- exact I.
- exact I.
- exact Hvw.
- exact (IH k).
Qed.

(** ** The operations that round, in range *)

Lemma bu_add_ru_in :
  forall a b : float, fin a -> fin b ->
  Rabs (RUp (b2r a + b2r b)) < bpow radix2 emax ->
  xv (add_ru a b) = XFin (RUp (b2r a + b2r b)).
Proof.
intros a b Fa Fb In.
generalize (Bplus_correct prec emax prec_gt_0_ prec_lt_emax_ nan_plus BinarySingleNaN.mode_UP
              a b Fa Fb).
change (Bplus prec emax prec_gt_0_ prec_lt_emax_ nan_plus BinarySingleNaN.mode_UP a b)
  with (add_ru a b).
change (round radix2 (SpecFloat.fexp prec emax)
          (BinarySingleNaN.round_mode BinarySingleNaN.mode_UP) (b2r a + b2r b))
  with (RUp (b2r a + b2r b)).
rewrite (Rlt_bool_true _ _ In). intros [E [F _]].
rewrite (xval_fin prec emax _ F), E. reflexivity.
Qed.

Lemma bu_sub_ru_in :
  forall a b : float, fin a -> fin b ->
  Rabs (RUp (b2r a - b2r b)) < bpow radix2 emax ->
  xv (sub_ru a b) = XFin (RUp (b2r a - b2r b)).
Proof.
intros a b Fa Fb In.
generalize (Bminus_correct prec emax prec_gt_0_ prec_lt_emax_ nan_minus BinarySingleNaN.mode_UP
              a b Fa Fb).
change (Bminus prec emax prec_gt_0_ prec_lt_emax_ nan_minus BinarySingleNaN.mode_UP a b)
  with (sub_ru a b).
change (round radix2 (SpecFloat.fexp prec emax)
          (BinarySingleNaN.round_mode BinarySingleNaN.mode_UP) (b2r a - b2r b))
  with (RUp (b2r a - b2r b)).
rewrite (Rlt_bool_true _ _ In). intros [E [F _]].
rewrite (xval_fin prec emax _ F), E. reflexivity.
Qed.

Lemma bu_mul_ru_in :
  forall a b : float, fin a -> fin b ->
  Rabs (RUp (b2r a * b2r b)) < bpow radix2 emax ->
  xv (mul_ru a b) = XFin (RUp (b2r a * b2r b)).
Proof.
intros a b Fa Fb In.
generalize (Bmult_correct prec emax prec_gt_0_ prec_lt_emax_ nan_mult BinarySingleNaN.mode_UP a b).
change (Bmult prec emax prec_gt_0_ prec_lt_emax_ nan_mult BinarySingleNaN.mode_UP a b)
  with (mul_ru a b).
change (round radix2 (SpecFloat.fexp prec emax)
          (BinarySingleNaN.round_mode BinarySingleNaN.mode_UP) (b2r a * b2r b))
  with (RUp (b2r a * b2r b)).
rewrite (Rlt_bool_true _ _ In). intros [E [F _]]. rewrite Fa, Fb in F.
rewrite (xval_fin prec emax _ F), E. reflexivity.
Qed.

Lemma bu_fma_ru_in :
  forall a b c : float, fin a -> fin b -> fin c ->
  Rabs (RUp (b2r a * b2r b + b2r c)) < bpow radix2 emax ->
  xv (fma_ru a b c) = XFin (RUp (b2r a * b2r b + b2r c)).
Proof.
intros a b c Fa Fb Fc In.
generalize (Bfma_correct prec emax prec_gt_0_ prec_lt_emax_ nan_fma BinarySingleNaN.mode_UP
              a b c Fa Fb Fc).
cbv zeta.
change (Bfma prec emax prec_gt_0_ prec_lt_emax_ nan_fma BinarySingleNaN.mode_UP a b c)
  with (fma_ru a b c).
change (round radix2 (SpecFloat.fexp prec emax)
          (BinarySingleNaN.round_mode BinarySingleNaN.mode_UP) (b2r a * b2r b + b2r c))
  with (RUp (b2r a * b2r b + b2r c)).
rewrite (Rlt_bool_true _ _ In). intros [E [F _]].
rewrite (xval_fin prec emax _ F), E. reflexivity.
Qed.

Lemma bu_fms_ru_in :
  forall a b c : float, fin a -> fin b -> fin c ->
  Rabs (RUp (b2r a * b2r b - b2r c)) < bpow radix2 emax ->
  xv (fms_ru a b c) = XFin (RUp (b2r a * b2r b - b2r c)).
Proof.
intros a b c Fa Fb Fc In. rewrite IeeeUpwardOps2.fms_ru_fma. unfold IeeeOperations.neg.
assert (Fc' : fin (Bopp prec emax nan_opp c)) by (rewrite is_finite_Bopp; exact Fc).
assert (E : b2r a * b2r b - b2r c = b2r a * b2r b + b2r (Bopp prec emax nan_opp c))
  by (rewrite B2R_Bopp; ring).
rewrite E in In |- *. now apply bu_fma_ru_in.
Qed.

(** ** The exact operations, the minimum and the tests *)

Hypothesis min_ok : IeeeUpwardOperations.min_nl_ok prec emax min_nl.
Hypothesis max_ok : IeeeUpwardOperations.max_nl_ok prec emax max_nl.
Hypothesis le0_ok : IeeeUpwardOperations.sign_ok prec emax le0.
Hypothesis lt0_ok : IeeeUpwardOperations.sign_ok prec emax lt0.
Hypothesis same_ok_ : IeeeUpwardOperations.same_ok prec emax same.

Lemma bu_zero_xval : forall a : float, zero a -> xv a = XFin 0.
Proof. intros a [s ->]. reflexivity. Qed.

Lemma bu_xnan_xval : forall a : float, xnanb (xv a) = is_nan prec emax a.
Proof. intros [s|s|s pl H|s m e H]; reflexivity. Qed.

Lemma bu_unord_xval : forall a b : float, unord a b = xunord (xv a) (xv b).
Proof. intros a b. unfold IeeeUpwardOperations.unord, xunord. now rewrite !bu_xnan_xval. Qed.

(* The test le0 on an operand that is neither a NaN nor a zero: the comparison a <= 0, which
   there is a < 0, the answer sign_ok gives. (For lt0, sign_ok lt0 is itself that statement.) *)
Lemma bu_le0_xval : forall a : float, ~ nan a -> ~ zero a -> le0 a = xle (xv a) (XFin 0).
Proof.
intros a Na Za. rewrite (le0_ok a Na Za). symmetry. apply IeeeUpwardBits.upward_xle_xlt_0.
- exact (upward_not_nan_xval prec emax a Na).
- intros K. apply Za. now apply (xval_zero_iff prec emax).
Qed.

(** ** One instruction *)

Lemma rel_arith2 :
  forall (f : float -> float -> float) (g : R -> R -> R),
  (forall a b : float, fin a -> fin b ->
   Rabs (RUp (g (b2r a) (b2r b))) < bpow radix2 emax ->
   xv (f a b) = XFin (RUp (g (b2r a) (b2r b)))) ->
  forall A B VA VB, urel A VA -> urel B VB ->
  uinrange emax (rarith2 emin prec g VA VB) ->
  urel (Limb (f (gF A) (gF B))) (rarith2 emin prec g VA VB).
Proof.
intros f g Hf A B VA VB RA RB In.
destruct VA as [[|s|x]|ma|]; try exact I.
destruct VB as [[|s'|y]|mb|]; try exact I.
destruct A as [a|ma]; [|destruct RA]. destruct B as [b|mb]; [|destruct RB].
cbn [urel getF rarith2 uinrange] in RA, RB, In |- *.
destruct (upward_xval_real prec emax a x RA) as [Fa Ea].
destruct (upward_xval_real prec emax b y RB) as [Fb Eb].
subst x y. now apply Hf.
Qed.

Lemma rel_arith3 :
  forall (f : float -> float -> float -> float) (g : R -> R -> R -> R),
  (forall a b c : float, fin a -> fin b -> fin c ->
   Rabs (RUp (g (b2r a) (b2r b) (b2r c))) < bpow radix2 emax ->
   xv (f a b c) = XFin (RUp (g (b2r a) (b2r b) (b2r c)))) ->
  forall A B C VA VB VC, urel A VA -> urel B VB -> urel C VC ->
  uinrange emax (rarith3 emin prec g VA VB VC) ->
  urel (Limb (f (gF A) (gF B) (gF C))) (rarith3 emin prec g VA VB VC).
Proof.
intros f g Hf A B C VA VB VC RA RB RC In.
destruct VA as [[|s|x]|ma|]; try exact I.
destruct VB as [[|s'|y]|mb|]; try exact I.
destruct VC as [[|s''|z]|mc|]; try exact I.
destruct A as [a|ma]; [|destruct RA]. destruct B as [b|mb]; [|destruct RB].
destruct C as [c|mc]; [|destruct RC].
cbn [urel getF rarith3 uinrange] in RA, RB, RC, In |- *.
destruct (upward_xval_real prec emax a x RA) as [Fa Ea].
destruct (upward_xval_real prec emax b y RB) as [Fb Eb].
destruct (upward_xval_real prec emax c z RC) as [Fc Ec].
subst x y z. now apply Hf.
Qed.

Lemma rel_unary :
  forall (f : float -> float) (h : xreal -> xreal),
  (forall a : float, xv (f a) = h (xv a)) ->
  forall A VA, urel A VA -> urel (Limb (f (gF A))) (rmap h VA).
Proof.
intros f h Hf A VA RA. destruct VA as [x|ma|]; try exact I.
destruct A as [a|ma]; [|destruct RA]. cbn [urel getF rmap] in RA |- *. subst x. apply Hf.
Qed.

Lemma rel_minmax :
  forall (m : float -> float -> float) (h : xreal -> xreal -> xreal),
  (forall a b : float, nan a -> ~ nan b -> m a b = b) ->
  (forall a b : float, ~ nan a -> ~ nan b -> xv (m a b) = h (xv a) (xv b)) ->
  forall A B VA VB, urel A VA -> urel B VB ->
  urel (Limb (m (gF A) (gF B))) (rminmax h VA VB).
Proof.
intros m h Hn Hv A B VA VB RA RB.
destruct VA as [x|ma|]; try exact I. destruct VB as [y|mb|]; try exact I.
destruct A as [a|ma]; [|destruct RA]. destruct B as [b|mb]; [|destruct RB].
cbn [urel getF rminmax] in RA, RB |- *. subst x y.
rewrite !bu_xnan_xval.
destruct (is_nan prec emax b) eqn:Nb; [exact I|].
assert (Nb' : ~ nan b) by (unfold nan; rewrite Nb; discriminate).
destruct (is_nan prec emax a) eqn:Na; cbn [urel].
- now rewrite (Hn a b Na Nb').
- apply Hv; [unfold nan; rewrite Na; discriminate|exact Nb'].
Qed.

Lemma rel_cmp :
  forall (f : float -> float -> bool) (c : xreal -> xreal -> bool),
  (forall a b : float, f a b = c (xv a) (xv b)) ->
  forall d A B VA VB, urel A VA -> urel B VB -> d = f (gF A) (gF B) ->
  urel (Mask (f (gF A) (gF B))) (rcmp c d VA VB).
Proof.
intros f c Hf d A B VA VB RA RB Hd.
destruct VA as [x|ma|]; [destruct VB as [y|mb|]| |]; cbn [rcmp urel];
  try (symmetry; exact Hd).
destruct A as [a|ma]; [|destruct RA]. destruct B as [b|mb]; [|destruct RB].
cbn [urel getF] in RA, RB |- *. subst x y. apply Hf.
Qed.

Lemma rel_sign :
  forall (f : float -> bool) (c : xreal -> xreal -> bool),
  (forall a : float, ~ nan a -> ~ zero a -> f a = c (xv a) (XFin 0)) ->
  forall d A VA, urel A VA -> d = f (gF A) ->
  urel (Mask (f (gF A))) (rsign c d VA).
Proof.
intros f c Hf d A VA RA Hd.
destruct VA as [x|ma|]; cbn [rsign urel]; try (symmetry; exact Hd).
destruct A as [a|ma]; [|destruct RA]. cbn [urel getF] in RA, Hd |- *. subst x.
destruct (xzeronan (xv a)) eqn:Z; cbn [urel]; [symmetry; exact Hd|].
apply Hf.
- intros N. apply (proj2 (upward_xval_nan prec emax a)) in N. rewrite N in Z.
  cbn [xzeronan] in Z. discriminate Z.
- intros K. rewrite (bu_zero_xval a K) in Z. cbn [xzeronan] in Z.
  rewrite Req_bool_true in Z by reflexivity. discriminate Z.
Qed.

Lemma rel_same :
  forall d A B VA VB, urel A VA -> urel B VB -> d = same (gF A) (gF B) ->
  urel (Mask (same (gF A) (gF B))) (rsame d VA VB).
Proof.
intros d A B VA VB RA RB Hd.
destruct VA as [x|ma|]; [destruct VB as [y|mb|]| |]; cbn [rsame urel];
  try (symmetry; exact Hd).
destruct A as [a|ma]; [|destruct RA]. destruct B as [b|mb]; [|destruct RB].
cbn [urel getF] in RA, RB, Hd |- *. subst x y.
rewrite !bu_xnan_xval.
destruct (is_nan prec emax a) eqn:Na; [cbn [orb urel]; symmetry; exact Hd|].
destruct (is_nan prec emax b) eqn:Nb; [cbn [orb urel]; symmetry; exact Hd|].
assert (Na' : ~ nan a) by (unfold nan; rewrite Na; discriminate).
assert (Nb' : ~ nan b) by (unfold nan; rewrite Nb; discriminate).
destruct (same_ok_ a b Na' Nb') as [S1 S2].
cbn [orb]. destruct (xeq (xv a) (xv b)) eqn:E.
- apply bu_xeq_eq in E.
  destruct (xzeronan (xv a)) eqn:Z; cbn [andb urel]; [symmetry; exact Hd|].
  apply S2; [exact E|]. intros K. rewrite (bu_zero_xval a K) in Z. cbn [xzeronan] in Z.
  rewrite Req_bool_true in Z by reflexivity. discriminate Z.
- cbn [andb urel]. destruct (same a b); [|reflexivity].
  exfalso. rewrite (S1 eq_refl) in E.
  rewrite bu_xeq_refl in E; [discriminate E|]. exact (upward_not_nan_xval prec emax b Nb').
Qed.

Lemma rel_bool2 :
  forall (f : bool -> bool -> bool) A B VA VB, urel A VA -> urel B VB ->
  urel (Mask (f (getB A) (getB B))) (rbool2 f VA VB).
Proof.
intros f A B VA VB RA RB. destruct VA as [x|ma|]; try exact I.
destruct VB as [y|mb|]; try exact I.
destruct A as [a|ma']; [destruct RA|]. destruct B as [b|mb']; [destruct RB|].
cbn [urel getB rbool2] in RA, RB |- *. now subst.
Qed.

Lemma rel_not : forall A VA, urel A VA -> urel (Mask (negb (getB A))) (rnot VA).
Proof.
intros A VA RA. destruct VA as [x|ma|]; try exact I.
destruct A as [a|ma']; [destruct RA|]. cbn [urel getB rnot] in RA |- *. now subst.
Qed.

Lemma rel_limb : forall A VA, urel A VA -> urel (Limb (gF A)) (rlimb VA).
Proof.
intros A VA RA. destruct VA as [x|ma|]; try exact I.
destruct A as [a|ma]; [|destruct RA]. exact RA.
Qed.

Lemma rel_maskv : forall A VA, urel A VA -> urel (Mask (getB A)) (rmaskv VA).
Proof.
intros A VA RA. destruct VA as [x|ma|]; try exact I.
destruct A as [a|ma']; [destruct RA|]. exact RA.
Qed.

Lemma rel_sel_limb :
  forall M A B VM VA VB, urel M VM -> urel A VA -> urel B VB ->
  urel (Limb (if getB M then gF A else gF B)) (rsel rlimb VM VA VB).
Proof.
intros M A B VM VA VB RM RA RB. destruct VM as [x|c|]; try exact I.
destruct M as [mm|c']; [destruct RM|]. cbn [urel] in RM. subst c'. cbn [getB rsel].
destruct c; apply rel_limb; assumption.
Qed.

Lemma rel_sel_mask :
  forall M A B VM VA VB, urel M VM -> urel A VA -> urel B VB ->
  urel (Mask (if getB M then getB A else getB B)) (rsel rmaskv VM VA VB).
Proof.
intros M A B VM VA VB RM RA RB. destruct VM as [x|c|]; try exact I.
destruct M as [mm|c']; [destruct RM|]. cbn [urel] in RM. subst c'. cbn [getB rsel].
destruct c; apply rel_maskv; assumption.
Qed.

(* One instruction: with related operands, an in-range real value and the oracle's answer at
   this position equal to the IEEE mask, the two values are related. *)
Lemma ustep_rel :
  forall o eB eR i, Forall2 urel eB eR ->
  o (length eR) = getB (ustepB eB i) ->
  uinrange emax (stepR o eR i) ->
  urel (ustepB eB i) (stepR o eR i).
Proof.
intros o eB eR i H Ho In. assert (R := urel_nth eB eR H).
destruct i as [a b|a b|a b|a b c|a b c|a|a|a b|a b|a b|a b|a b|a b|a|a|a b|a b|a b|a|m a b
              |m a b|a];
  cbn [ustepB ustepR getB ufl ubo] in Ho, In |- *.
- apply rel_arith2; [exact bu_add_ru_in|apply R|apply R|exact In].
- apply rel_arith2; [exact bu_sub_ru_in|apply R|apply R|exact In].
- apply rel_arith2; [exact bu_mul_ru_in|apply R|apply R|exact In].
- apply rel_arith3; [exact bu_fma_ru_in|apply R|apply R|apply R|exact In].
- apply rel_arith3; [exact bu_fms_ru_in|apply R|apply R|apply R|exact In].
- apply rel_unary; [exact (xval_neg prec emax nan_opp)|apply R].
- apply rel_unary; [exact (xval_abs prec emax nan_abs)|apply R].
- apply rel_minmax; [exact (min_nl_nan prec emax min_nl min_ok)| |apply R|apply R].
  intros x y Nx Ny. rewrite xmin_r_eq. exact (min_nl_xval prec emax min_nl min_ok x y Nx Ny).
- apply rel_minmax; [exact (max_nl_nan prec emax max_nl max_ok)| |apply R|apply R].
  intros x y Nx Ny. rewrite xmax_r_eq. exact (max_nl_xval prec emax max_nl max_ok x y Nx Ny).
- apply rel_cmp; [exact (lt_xval prec emax)|apply R|apply R|exact Ho].
- apply rel_cmp; [exact (le_xval prec emax)|apply R|apply R|exact Ho].
- apply rel_cmp; [exact (eq_xval prec emax)|apply R|apply R|exact Ho].
- apply rel_cmp; [exact bu_unord_xval|apply R|apply R|exact Ho].
- apply rel_sign; [exact bu_le0_xval|apply R|exact Ho].
- apply rel_sign; [exact lt0_ok|apply R|exact Ho].
- apply rel_same; [apply R|apply R|exact Ho].
- apply rel_bool2; apply R.
- apply rel_bool2; apply R.
- apply rel_not; apply R.
- apply rel_sel_limb; apply R.
- apply rel_sel_mask; apply R.
- apply R.
Qed.

(** ** A whole program *)

Lemma urun_rel :
  forall p o eB eR, Forall2 urel eB eR ->
  (forall n, (length eB <= n)%nat -> o n = getB (nth n (urun ustepB p eB) (Mask false))) ->
  Forall (uinrange emax) (urun (stepR o) p eR) ->
  Forall2 urel (urun ustepB p eB) (urun (stepR o) p eR).
Proof.
induction p as [|i q IH]; intros o eB eR H Ho In; cbn [urun] in Ho, In |- *.
- exact H.
- assert (Hlen : length eB = length eR) by exact (Forall2_length H).
  assert (Hs : urel (ustepB eB i) (stepR o eR i)).
  { apply ustep_rel; [exact H| |].
    - rewrite <- Hlen, (Ho (length eB) (le_n _)).
      rewrite urun_nth_old by (rewrite length_app; cbn; lia).
      rewrite app_nth2 by lia. rewrite Nat.sub_diag. reflexivity.
    - apply urun_Forall_prefix in In. apply Forall_app in In. destruct In as [_ In].
      inversion In. assumption. }
  apply IH.
  + apply Forall2_app; [exact H|]. constructor; [exact Hs|constructor].
  + intros n Hn. apply Ho. rewrite length_app in Hn. cbn in Hn. lia.
  + exact In.
Qed.

(* The bridge. For IEEE inputs related to the real inputs, if every real number of the real
   run (with the IEEE run's answers as oracle) is below 2^emax in magnitude, every IEEE value
   is related to the real value at its position. *)
Theorem bridge_up :
  forall p eB eR, Forall2 urel eB eR ->
  Forall (uinrange emax) (runR (uoracle (urunB p eB)) p eR) ->
  Forall2 urel (urunB p eB) (runR (uoracle (urunB p eB)) p eR).
Proof.
intros p eB eR H In. unfold urunR in *. unfold urunB in *.
apply urun_rel; [exact H| |exact In].
intros n _. reflexivity.
Qed.

(* The same for a property of the real run that holds for every answer of the tests that the
   real values do not decide. *)
Theorem bridge_up_forall :
  forall (P : list rval -> Prop) p eB eR, Forall2 urel eB eR ->
  (forall o, Forall (uinrange emax) (runR o p eR) /\ P (runR o p eR)) ->
  exists vR, P vR /\ Forall2 urel (urunB p eB) vR.
Proof.
intros P p eB eR H HP. destruct (HP (uoracle (urunB p eB))) as [In Pv].
exists (runR (uoracle (urunB p eB)) p eR). split; [exact Pv|]. now apply bridge_up.
Qed.

(* Reading the result: a position whose real value is a real number r holds a finite limb of
   value r; one whose real value is an extended real number x, a limb standing for x; one
   whose real value is a mask, that mask. *)
Lemma bridge_read :
  forall B R k r, Forall2 urel B R -> nth k R RAny = RX (XFin r) ->
  finite (ufl B k) /\ val (ufl B k) = r.
Proof.
intros B R k r H E. generalize (urel_nth B R H k). rewrite E. unfold ufl.
destruct (nth k B (Mask false)) as [x|m]; cbn [urel getF]; [|intros []].
intros X. exact (upward_xval_real prec emax x r X).
Qed.

Lemma bridge_read_x :
  forall B R k x, Forall2 urel B R -> nth k R RAny = RX x -> xv (ufl B k) = x.
Proof.
intros B R k x H E. generalize (urel_nth B R H k). rewrite E. unfold ufl.
destruct (nth k B (Mask false)) as [a|m]; cbn [urel getF]; [exact (fun X => X)|intros []].
Qed.

Lemma bridge_read_mask :
  forall B R k m, Forall2 urel B R -> nth k R RAny = RMask m -> ubo B k = m.
Proof.
intros B R k m H E. generalize (urel_nth B R H k). rewrite E. unfold ubo.
destruct (nth k B (Mask false)) as [a|m']; cbn [urel getB]; [intros []|exact (fun X => X)].
Qed.

(* The design page's statement, for inputs that are finite numbers (no constants): if every
   real number of the real run is below 2^emax in magnitude, every IEEE value whose real value
   is a real number is finite with that value, and every mask is the real run's answer. *)
Lemma urel_finite_inputs :
  forall xs : list float, Forall (fun x => finite x) xs ->
  Forall2 urel (map Limb xs) (map (fun x => RX (XFin (val x))) xs).
Proof.
intros xs H. induction H as [|x xs Fx _ IH].
- constructor.
- constructor; [|exact IH]. exact (upward_xval_finite prec emax x Fx).
Qed.

Theorem bridge_up_finite :
  forall p (xs : list float), Forall (fun x => finite x) xs ->
  let R := runR (uoracle (urunB p (map Limb xs))) p (map (fun x => RX (XFin (val x))) xs) in
  Forall (uinrange emax) R ->
  forall k,
  (forall r, nth k R RAny = RX (XFin r) ->
   finite (ufl (urunB p (map Limb xs)) k) /\ val (ufl (urunB p (map Limb xs)) k) = r) /\
  (forall m, nth k R RAny = RMask m -> ubo (urunB p (map Limb xs)) k = m).
Proof.
intros p xs F R In k. assert (B := bridge_up p _ _ (urel_finite_inputs xs F) In).
split.
- intros r E. exact (bridge_read _ _ k r B E).
- intros m E. exact (bridge_read_mask _ _ k m B E).
Qed.

(** * Demonstrations *)

(* two_sum rounded up, as the generator writes a listing. *)
Definition two_sum_ru (a b : float) : float * float :=
  let s := add_ru a b in
  let ra := sub_ru a s in
  let ta := add_ru ra b in
  let rb := sub_ru b s in
  let tb := add_ru rb a in
  let e := min_nl ta tb in
  (s, e).

Lemma two_sum_ru_run :
  forall a b : float,
  two_sum_ru a b =
  (ufl (urunB two_sum_prog [Limb a; Limb b]) 2, ufl (urunB two_sum_prog [Limb a; Limb b]) 7).
Proof.
intros a b. cbv [two_sum_ru urunB urun ustepB ufl ubo getF getB nth app two_sum_prog].
reflexivity.
Qed.

Theorem two_sum_ru_bridge :
  forall a b : float, finite a -> finite b ->
  Rabs (RUp (val a + val b)) < bpow radix2 emax ->
  Rabs (RUp (val a - RUp (val a + val b))) < bpow radix2 emax ->
  Rabs (RUp (RUp (val a - RUp (val a + val b)) + val b)) < bpow radix2 emax ->
  Rabs (RUp (val b - RUp (val a + val b))) < bpow radix2 emax ->
  Rabs (RUp (RUp (val b - RUp (val a + val b)) + val a)) < bpow radix2 emax ->
  finite (fst (two_sum_ru a b)) /\ finite (snd (two_sum_ru a b)) /\
  (val (fst (two_sum_ru a b)), val (snd (two_sum_ru a b))) =
    Upward2RealSum.two_sum emin prec (val a) (val b).
Proof.
intros a b Fa Fb H1 H2 H3 H4 H5. rewrite two_sum_ru_run. cbn [fst snd].
assert (In := urel_inputs [Limb a; Limb b]). cbn [map uinput] in In.
rewrite (upward_xval_finite prec emax a Fa), (upward_xval_finite prec emax b Fb) in In.
generalize (bridge_up two_sum_prog _ _ In). rewrite two_sum_real.
intros B. specialize (B ltac:(bu_range)).
destruct (bridge_read _ _ 2 _ B eq_refl) as [F2 V2].
destruct (bridge_read _ _ 7 _ B eq_refl) as [F7 V7].
rewrite V2, V7. split; [exact F2|split; [exact F7|reflexivity]].
Qed.

(* fast_two_sum rounded up and the specials; mx stands for const max (the theorem holds for
   every finite mx, so for cmax: cmax_finite, IeeeUpwardOps2.v). *)
Definition fast_two_sum_ru (a b mx : float) : float * float :=
  let s := add_ru a b in
  let z := sub_ru a s in
  let e := add_ru z b in
  let p := feq s pinf in
  let zh := if p then pinf else s in
  let az := fabs zh in
  let lm := flt az mx in
  let big := negb lm in
  let zl := if big then pzero else e in
  (zh, zl).

Lemma fast_two_sum_ru_run :
  forall a b mx : float,
  fast_two_sum_ru a b mx =
  (ufl (urunB fast_two_sum_prog [Limb a; Limb b; Limb pinf; Limb mx; Limb pzero]) 9,
   ufl (urunB fast_two_sum_prog [Limb a; Limb b; Limb pinf; Limb mx; Limb pzero]) 13).
Proof.
intros a b mx.
cbv [fast_two_sum_ru urunB urun ustepB ufl ubo getF getB nth app fast_two_sum_prog].
reflexivity.
Qed.

Theorem fast_two_sum_ru_bridge :
  forall a b mx : float, finite a -> finite b -> finite mx ->
  Rabs (RUp (val a + val b)) < bpow radix2 emax ->
  Rabs (RUp (val a - RUp (val a + val b))) < bpow radix2 emax ->
  Rabs (RUp (RUp (val a - RUp (val a + val b)) + val b)) < bpow radix2 emax ->
  finite (fst (fast_two_sum_ru a b mx)) /\ finite (snd (fast_two_sum_ru a b mx)) /\
  val (fst (fast_two_sum_ru a b mx)) =
    fst (Upward2RealSum.fast_two_sum emin prec (val a) (val b)) /\
  val (snd (fast_two_sum_ru a b mx)) =
    (if Rlt_bool (Rabs (RUp (val a + val b))) (val mx)
     then snd (Upward2RealSum.fast_two_sum emin prec (val a) (val b)) else 0).
Proof.
intros a b mx Fa Fb Fm H1 H2 H3. rewrite fast_two_sum_ru_run. cbn [fst snd].
assert (In := urel_inputs [Limb a; Limb b; Limb pinf; Limb mx; Limb pzero]).
cbn [map uinput] in In.
rewrite (upward_xval_finite prec emax a Fa), (upward_xval_finite prec emax b Fb),
  (upward_xval_finite prec emax mx Fm) in In.
change (xv pinf) with (XInf false) in In. change (xv pzero) with (XFin 0) in In.
generalize (bridge_up fast_two_sum_prog _ _ In). rewrite fast_two_sum_real.
destruct (Rlt_bool (Rabs (RUp (val a + val b))) (val mx)); cbn [negb];
  intros B; specialize (B ltac:(bu_range));
  destruct (bridge_read _ _ 9 _ B eq_refl) as [F9 V9];
  destruct (bridge_read _ _ 13 _ B eq_refl) as [F13 V13];
  rewrite V9, V13; (split; [exact F9|split; [exact F13|split; reflexivity]]).
Qed.

(* select(le0(x), neg(x), x): the answer of le0 on a zero does not matter, since -0 and +0
   have the same value; proved for every oracle. *)
Definition abs_sel (x : float) : float :=
  let n := le0 x in
  let m := fneg x in
  if n then m else x.

Lemma abs_sel_run : forall x : float, abs_sel x = ufl (urunB abs_sel_prog [Limb x]) 3.
Proof.
intros x. cbv [abs_sel urunB urun ustepB ufl ubo getF getB nth app abs_sel_prog].
reflexivity.
Qed.

Theorem abs_sel_bridge :
  forall x : float, finite x -> finite (abs_sel x) /\ val (abs_sel x) = Rabs (val x).
Proof.
intros x Fx. rewrite abs_sel_run.
assert (In := urel_inputs [Limb x]). cbn [map uinput] in In.
rewrite (upward_xval_finite prec emax x Fx) in In.
assert (HP : forall o,
  Forall (uinrange emax) (runR o abs_sel_prog [RX (XFin (val x))]) /\
  nth 3 (runR o abs_sel_prog [RX (XFin (val x))]) RAny = RX (XFin (Rabs (val x)))).
{ intros o. rewrite abs_sel_real. assert (A := abs_B2R_lt_emax prec emax x).
  destruct (Req_bool_spec (val x) 0) as [Z|Z].
  - destruct (o 1%nat); cbn [rsel rlimb nth]; (split; [bu_range|]);
      rewrite Z, Rabs_R0; try rewrite Ropp_0; reflexivity.
  - cbn [rsel rlimb]. destruct (Rle_bool_spec (val x) 0) as [Le|Gt]; cbn [nth];
      (split; [bu_range|]).
    + rewrite Rabs_left1 by exact Le. reflexivity.
    + rewrite Rabs_pos_eq by lra. reflexivity. }
destruct (bridge_up_forall (fun l => nth 3 l RAny = RX (XFin (Rabs (val x)))) abs_sel_prog _ _
            In HP) as [l [L B]].
exact (bridge_read _ _ 3 _ B L).
Qed.

End IeeeRun.
