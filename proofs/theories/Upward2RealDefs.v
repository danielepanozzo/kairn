(* The two-limb interval rounded upward, in the real model: the definitions of its product
   (docs/developer/design/upward-multi.md, "The product, two limbs"), its registers, and what
   a pair of registers stands for. The proofs: Upward2RealOrder.v, Upward2RealPairMul.v,
   Upward2RealMulBranch.v, Upward2RealExcess.v, Upward2RealMulKernels.v.

   The model is the one of the library's real-number proofs (Format.v): the format
   FLT(emin, prec) of Flocq, precision prec, gradual underflow, smallest positive number
   eta = 2^emin, NO OVERFLOW (no largest number, no infinity, no NaN), and RU the rounding
   toward +infinity of that format, RU of proofs/gen/Statements.v, which is
   round radix2 (FLT_exp emin prec) Zceil. So the special values, the slow path
   upward_mul_special_2, the tests big(p) of the fast path and the signed zeros are outside
   the model; what is modelled is the fast path, on numbers of the format.

   Notation: u = 2^-prec and eta = 2^emin (Statements.v). An interval x = [a, b] is two
   registers of two lanes, H = (uh, nh) and L = (ul, nl), lane 0 for the upper bound and
   lane 1 for the negated lower bound: uh + ul = b and nh + nl = -a.

   The definitions, and the operations of the design page's listings they stand for:
   - add_up, sub_up, mul_up, fma_up: add_ru, sub_ru, mul_ru, fma_ru on one lane; neg: neg,
     exact. fma_up a b (neg p) is fms_ru(a, b, p): the same value, RU(a b - p), since a
     difference of reals is the sum with the negation;
   - vmax: max_nl on operands that are not NaN (a > b ? a : b; equal reals are the same real,
     so the order of the operands does not matter, and the model has no signed zeros); eqb:
     eq; blend: select; le0: the test le0 with its exact answer, h <= 0 (on a zero the
     operation le0 of the IR may answer either way: mul_branch_by of
     Upward2RealMulKernels.v takes the answers as arguments);
   - upper_pair, upper_normalized: an upper pair (h, l) of v (h + l >= v), and an
     upper-normalized pair (h and l in the format, h = RU(h + l));
   - fast_two_sum: s = add_ru(a, b), t = add_ru(sub_ru(a, s), b);
   - pair_mul: pair_mul of "The product, two limbs": p, e, the three operations of c, w and
     fast_two_sum(p, w); it returns p and the pair (zh, zl);
   - lexmax: the greater of two upper-normalized pairs (mh = max_nl(ah, bh), two tests eq,
     the second limb by two selects);
   - the registers: V, two lanes (lane0, lane1), and Rg, the two registers H and L (hreg,
     lreg); swap, dup0 and dup1 (bcast0 and bcast1 of the listing), flip (the negation of the
     lanes a mask names), mall, mlane1, mswap; pair_mul_v and lexmax_v, the same operations
     on the two lanes;
   - the case table kCases (index xc + 4 yc, xc and yc the two sign tests of an operand),
     lanes (the lanes of x or y that a lane of P or Q takes), mul_one (one pair_mul per lane:
     z1 of the listing), mul_case (the operands P and Q of one case, Q flipped by the case's
     sign), mul_zero_zero (z2, z3 and z4 = lexmax(z2, z3) of the case where both operands
     contain zero) and mul_branch: the fast path of upward_mul_2 printed as the form branch,
     a case split on the four sign tests bx, ax, dy, cy of the listing; the listing writes
     the same case analysis with selects (mul_table_by, Upward2RealMulKernels.v, is shown to
     be the same function);
   - hi, nlo, canonical, mem: what a pair of registers stands for: lane 0 of (H, L) is an
     upper pair (uh, ul) of the upper bound, lane 1 an upper pair (nh, nl) of the negated
     lower bound; the interval it stands for is [-(nh + nl), uh + ul]. *)
From Stdlib Require Import Reals ZArith Bool.
From Flocq Require Import Core.
From Kairn.Gen Require Import Statements.
Open Scope R_scope.

(** * The operations of one lane *)

Definition add_up (emin prec : Z) (a b : R) : R := RU emin prec (a + b).
Definition sub_up (emin prec : Z) (a b : R) : R := RU emin prec (a - b).
Definition mul_up (emin prec : Z) (a b : R) : R := RU emin prec (a * b).
Definition fma_up (emin prec : Z) (a b c : R) : R := RU emin prec (a * b + c).
Definition neg (a : R) : R := - a.

Definition vmax (a b : R) : R := if Rlt_bool b a then a else b.
Definition eqb (a b : R) : bool := Req_bool a b.
Definition blend (m : bool) (a b : R) : R := if m then a else b.
Definition le0 (a : R) : bool := Rle_bool a 0.

(** * Upper pairs *)

(* (h, l) is an upper pair of v: h + l >= v. *)
Definition upper_pair (h l v : R) : Prop := v <= h + l.

(* (h, l) is upper-normalized: both are numbers of the format and h = RU(h + l). *)
Definition upper_normalized (emin prec : Z) (h l : R) : Prop :=
  fmt emin prec h /\ fmt emin prec l /\ RU emin prec (h + l) = h.

(** * The building blocks *)

(* fast_two_sum(a, b) -> (s, t): s = RU(a + b), t = RU(RU(a - s) + b). *)
Definition fast_two_sum (emin prec : Z) (a b : R) : R * R :=
  let s := add_up emin prec a b in
  let t := add_up emin prec (sub_up emin prec a s) b in
  (s, t).

(* pair_mul(P, Q) -> (p, (zh, zl)). *)
Definition pair_mul (emin prec : Z) (ph pl qh ql : R) : R * (R * R) :=
  let p := mul_up emin prec ph qh in
  let e := fma_up emin prec ph qh (neg p) in
  let c := fma_up emin prec ph ql (fma_up emin prec pl qh (mul_up emin prec pl ql)) in
  let w := add_up emin prec e c in
  (p, fast_two_sum emin prec p w).

(* lexmax(a, b) -> (mh, ml). *)
Definition lexmax (ah al bh bl : R) : R * R :=
  let mh := vmax ah bh in
  let ea := eqb mh ah in
  let eb := eqb mh bh in
  let ml := blend (ea && eb) (vmax al bl) (blend ea al bl) in
  (mh, ml).

(** * Registers of two lanes *)

(* A register of two lanes, and the struct R of the experimental header of 0.5.0: the heads h and
   the second limbs l. Records, not pairs: the lanes of a register and the two results of a
   pair_mul are then told apart by name, which also keeps the kernel's conversion checks on the
   right path (with pairs everywhere, it compared a lane of a register with a limb of a result
   and spent minutes before backtracking). *)
Record V : Type := mkV { lane0 : R; lane1 : R }.
Record Rg : Type := mkR { hreg : V; lreg : V }.
Definition M : Type := (bool * bool)%type.

Definition swap (a : V) : V := mkV (lane1 a) (lane0 a).
Definition dup0 (a : V) : V := mkV (lane0 a) (lane0 a).
Definition dup1 (a : V) : V := mkV (lane1 a) (lane1 a).
Definition flip (m : M) (a : V) : V :=
  mkV (if fst m then - lane0 a else lane0 a) (if snd m then - lane1 a else lane1 a).
Definition mall : M := (true, true).
Definition mlane1 : M := (false, true).
Definition mswap (m : M) : M := (snd m, fst m).

(* pair_mul on the two lanes: the register p and the pair of registers (zh, zl). *)
Definition pair_mul_v (emin prec : Z) (ph pl qh ql : V) : V * Rg :=
  let r0 := pair_mul emin prec (lane0 ph) (lane0 pl) (lane0 qh) (lane0 ql) in
  let r1 := pair_mul emin prec (lane1 ph) (lane1 pl) (lane1 qh) (lane1 ql) in
  (mkV (fst r0) (fst r1), mkR (mkV (fst (snd r0)) (fst (snd r1))) (mkV (snd (snd r0)) (snd (snd r1)))).

Definition lexmax_v (ah al bh bl : V) : Rg :=
  let m0 := lexmax (lane0 ah) (lane0 al) (lane0 bh) (lane0 bl) in
  let m1 := lexmax (lane1 ah) (lane1 al) (lane1 bh) (lane1 bl) in
  mkR (mkV (fst m0) (fst m1)) (mkV (snd m0) (snd m1)).

(** * The product, form "branch" (its fast path) *)

Record Case := mkCase { p0 : Z; p1 : Z; q0 : Z; q1 : Z; s0 : Z; s1 : Z }.

(* kCases[16], index xc + 4 yc. *)
Definition kCases (k : nat) : Case :=
  match k with
  | 0 => mkCase (-1) (-1) (-1) (-1) 0 0     (* x ∋ 0, y ∋ 0: two candidates *)
  | 1 => mkCase 1 1 1 0 0 0                 (* x <= 0, y ∋ 0 *)
  | 2 => mkCase 0 0 0 1 0 0                 (* x >= 0, y ∋ 0 *)
  | 3 => mkCase 0 0 0 1 0 0                 (* x = 0, y ∋ 0 (as x >= 0) *)
  | 4 => mkCase 1 0 1 1 0 0                 (* x ∋ 0, y <= 0 *)
  | 5 => mkCase 1 0 1 0 0 1                 (* x <= 0, y <= 0 *)
  | 6 => mkCase 1 0 0 1 1 0                 (* x >= 0, y <= 0 *)
  | 7 => mkCase 1 0 0 1 1 0                 (* x = 0, y <= 0 *)
  | 8 => mkCase 0 1 0 0 0 0                 (* x ∋ 0, y >= 0 *)
  | 9 => mkCase 0 1 1 0 1 0                 (* x <= 0, y >= 0 *)
  | 10 => mkCase 0 1 0 1 0 1                (* x >= 0, y >= 0 *)
  | 11 => mkCase 0 1 0 1 0 1                (* x = 0, y >= 0 *)
  | 12 => mkCase 0 1 0 0 0 0                (* x ∋ 0, y = 0 (as y >= 0) *)
  | 13 => mkCase 0 1 1 0 1 0                (* x <= 0, y = 0 *)
  | 14 => mkCase 0 1 0 1 0 1                (* x >= 0, y = 0 *)
  | _ => mkCase 0 1 0 1 0 1                 (* 15: x = 0, y = 0 *)
  end.

(* lanes<P0, P1>(a). *)
Definition lanes (P0 P1 : Z) (a : V) : V :=
  if (Z.eqb P0 0 && Z.eqb P1 1)%bool then a
  else if (Z.eqb P0 1 && Z.eqb P1 0)%bool then swap a
  else if Z.eqb P0 0 then dup0 a
  else dup1 a.

(* mul_one(p, q, x, y), its fast path: the pair (zh, zl) of pair_mul. In the model nothing
   overflows, so the test big(pr) that leads to mul_special is never taken. *)
Definition mul_one (emin prec : Z) (p q : Rg) : Rg :=
  snd (pair_mul_v emin prec (hreg p) (lreg p) (hreg q) (lreg q)).

(* The integer flags of a Case read as C++ conditions: nonzero is true. *)
Definition nz (k : Z) : bool := negb (Z.eqb k 0).

(* mul_case<K>(x, y). *)
Definition mul_case (emin prec : Z) (k : nat) (x y : Rg) : Rg :=
  let c := kCases k in
  let p : Rg := mkR (lanes (p0 c) (p1 c) (hreg x)) (lanes (p0 c) (p1 c) (lreg x)) in
  let q : Rg := mkR (lanes (q0 c) (q1 c) (hreg y)) (lanes (q0 c) (q1 c) (lreg y)) in
  let q : Rg :=
    if (nz (s0 c) || nz (s1 c))%bool then
      let s := if (nz (s0 c) && nz (s1 c))%bool then mall
               else if nz (s1 c) then mlane1 else mswap mlane1 in
      mkR (flip s (hreg q)) (flip s (lreg q))
    else q in
  mul_one emin prec p q.

(* mul_zero_zero(x, y), its fast path. *)
Definition mul_zero_zero (emin prec : Z) (x y : Rg) : Rg :=
  let a := pair_mul_v emin prec (dup1 (hreg x)) (dup1 (lreg x)) (swap (hreg y)) (swap (lreg y)) in
  let b := pair_mul_v emin prec (dup0 (hreg x)) (dup0 (lreg x)) (hreg y) (lreg y) in
  lexmax_v (hreg (snd a)) (lreg (snd a)) (hreg (snd b)) (lreg (snd b)).

(* mul_branch(x, y). *)
Definition mul_branch (emin prec : Z) (x y : Rg) : Rg :=
  let xn := le0 (lane0 (hreg x)) in   (* b <= 0 *)
  let xp := le0 (lane1 (hreg x)) in   (* a >= 0 *)
  let yn := le0 (lane0 (hreg y)) in   (* d <= 0 *)
  let yp := le0 (lane1 (hreg y)) in   (* c >= 0 *)
  if xp then
    (if yp then mul_case emin prec 10 x y
     else if yn then mul_case emin prec 6 x y
     else mul_case emin prec 2 x y)
  else if xn then
    (if yp then mul_case emin prec 9 x y
     else if yn then mul_case emin prec 5 x y
     else mul_case emin prec 1 x y)
  else if yp then mul_case emin prec 8 x y
  else if yn then mul_case emin prec 4 x y
  else mul_zero_zero emin prec x y.

(** * What a pair of registers stands for *)

(* The value of the upper pair of the upper bound, uh + ul, and of the negated lower bound,
   nh + nl. *)
Definition hi (x : Rg) : R := lane0 (hreg x) + lane0 (lreg x).
Definition nlo (x : Rg) : R := lane1 (hreg x) + lane1 (lreg x).

(* The invariant of the type in the model: both lanes upper-normalized. *)
Definition canonical (emin prec : Z) (x : Rg) : Prop :=
  upper_normalized emin prec (lane0 (hreg x)) (lane0 (lreg x)) /\
  upper_normalized emin prec (lane1 (hreg x)) (lane1 (lreg x)).

(* t is in the interval [-(nh + nl), uh + ul]. *)
Definition mem (x : Rg) (t : R) : Prop := - nlo x <= t <= hi x.
