(* The decoder of the compact certificates of the sum add_4_4 (certs/Add44Cert_NAME.v). UNTRUSTED:
   nothing here is part of what has to be believed. A certificate file holds a string; there,
   Eval vm_compute runs decode on it, which writes out a certificate in the format of DlCheck.v (a list
   of theory and RUP steps, with all the hints), and that written-out certificate, a plain term of
   lists and numbers, is the definition cert_NAME; the lemma of the file checks it with
   DlCheck.check, proved sound (AbsRefute.refutes_sound). Whatever this file computes, right or wrong,
   the lemma depends only on the written-out certificate and on the checker: the string, the decoder
   and the primitive strings, arrays and 63-bit integers it uses do not occur in its proof, and so
   are not among the assumptions of the theorems (Print Assumptions). Rocq's virtual machine computes
   the decoding and checks the certificate (vm_compute, vm_cast_no_check): it is in the trusted base
   of these proofs (docs/concepts/guarantees.md).

   What the string holds (written by experiments/expansion4/cpp/e3pack.cpp):
   - the steps of the solver's certificate, in order, with the hints of the RUP steps left out and the
     theory steps that repeat an earlier one dropped;
   - each theory step as its cycle: the first literal, then each next literal as its position among
     the literals that can follow (those whose constraint starts where the previous one ends);
   - each RUP step as its clause, literals sorted by atom number, as differences of atom numbers;
   - numbers coded with an adaptive binary range coder (in the manner of LZMA's), six bits per
     character, characters '0' (48) to 'o' (111); characters below '0' (line breaks) are skipped.
   The hints of each RUP step are found again here by unit propagation (two watched literals) over
   all the clauses stored so far, from the negation of the step's clause, and conflict analysis: the
   reasons of the literals that lead to the conflict, in the order of propagation, then the clause
   in conflict. *)
From Stdlib Require Import ZArith List Uint63.
From Corelib Require PrimArray PrimString.
From Kairn Require Import DlCheck AbsClauses AbsRefute.
Import ListNotations.

Local Open Scope uint63_scope.
Notation array := PrimArray.array.
Notation aget := PrimArray.get.
Notation aset := PrimArray.set.
Notation amake := PrimArray.make.
Notation pstring := PrimString.string.

Definition to_nat (k : int) : nat := Z.to_nat (to_Z k).
Definition NONE : int := 0 - 1.

(** * Range decoder *)

Record rc := RC { rs : pstring; rpos : int; rrange : int; rcode : int; rpr : array int }.

Fixpoint next_digit (fuel : nat) (s : pstring) (pos : int) : int * int :=
  match fuel with
  | O => (0, pos)
  | S f =>
      if pos <? PrimString.length s then
        let c := PrimString.get s pos in
        if c <? 48 then next_digit f s (pos + 1) else (c - 48, pos + 1)
      else (0, pos)
  end.

Fixpoint normalize (fuel : nat) (st : rc) : rc :=
  match fuel with
  | O => st
  | S f =>
      if rrange st <? 16777216 then
        let (d, p) := next_digit 8 (rs st) (rpos st) in
        normalize f (RC (rs st) p (rrange st << 6) (((rcode st << 6) lor d) land 1073741823) (rpr st))
      else st
  end.

Definition rc_init (s : pstring) (nprobs : int) : rc :=
  let fix go (n : nat) (pos code : int) : int * int :=
    match n with
    | O => (pos, code)
    | S n' => let (d, p) := next_digit 8 s pos in go n' p (((code << 6) lor d) land 1073741823)
    end in
  let (pos, code) := go 6%nat 0 0 in
  RC s pos 1073741823 code (amake nprobs 1024).

Definition dbit (st : rc) (i : int) : rc * bool :=
  let pr := rpr st in
  let p := aget pr i in
  let bound := (rrange st >> 11) * p in
  if rcode st <? bound then
    (normalize 4 (RC (rs st) (rpos st) bound (rcode st) (aset pr i (p + ((2048 - p) >> 5)))), false)
  else
    (normalize 4 (RC (rs st) (rpos st) (rrange st - bound) (rcode st - bound) (aset pr i (p - (p >> 5)))),
     true).

Fixpoint dlen (fuel : nat) (st : rc) (base i : int) : rc * int :=
  match fuel with
  | O => (st, i)
  | S f => let (st', b) := dbit st (base + i) in if b then dlen f st' base (i + 1) else (st', i)
  end.

Fixpoint dmant (fuel : nat) (st : rc) (base j acc : int) : rc * int :=
  match fuel with
  | O => (st, acc)
  | S f =>
      if j =? 0 then (st, acc)
      else let (st', b) := dbit st (base + j) in
           dmant f st' base (j - 1) ((acc << 1) lor (if b then 1 else 0))
  end.

(* A number v >= 0 in context ctx: the length k of v + 1 (k + 1 bits) in unary, then its k low bits. *)
Definition dnum (st : rc) (ctx : int) : rc * int :=
  let (st1, k) := dlen 40 st (ctx * 2048) 0 in
  let (st2, m) := dmant 40 st1 (ctx * 2048 + 64 + k * 32) k 1 in
  (st2, m - 1).

Definition P_KIND := 16384.
Definition P_SIGN0 := 16385.
Definition P_SIGN1 := 16386.
Definition NPROBS := 16400.

(** * Clause database with unit propagation *)

(* Literals are 2 a + s for atom a (s = 1: negated). Atom values: 0 unassigned, 1 true, 2 false. *)
Record db := DB {
  dva : array int;            (* atom -> value *)
  drsn : array int;           (* atom -> reason clause, 0 none *)
  dstp : array int;           (* atom -> stamp of the last analysis that met it *)
  ddcs : array int;           (* atom -> stamp of the last clause whose negation set it *)
  dcls : array (list int);    (* clause id -> literals, the two watched ones first *)
  dwl : array (list int);     (* literal -> ids of the clauses that watch it *)
  dtr : array int;            (* trail *)
  dtn : int;                  (* trail length *)
  dconf0 : int                (* a clause false without any assumption, 0 none *)
}.

Definition lval (va : array int) (l : int) : int :=
  let v := aget va (l >> 1) in
  if v =? 0 then 0 else if (l land 1) =? 0 then v else 3 - v.

Definition assign (d : db) (l r : int) : db :=
  let a := l >> 1 in
  DB (aset (dva d) a (if (l land 1) =? 0 then 1 else 2)) (aset (drsn d) a r) (dstp d) (ddcs d)
     (dcls d) (dwl d) (aset (dtr d) (dtn d) l) (dtn d + 1) (dconf0 d).

Definition set_cls (d : db) (id : int) (c : list int) : db :=
  DB (dva d) (drsn d) (dstp d) (ddcs d) (aset (dcls d) id c) (dwl d) (dtr d) (dtn d) (dconf0 d).

Definition set_wl (d : db) (x : int) (w : list int) : db :=
  DB (dva d) (drsn d) (dstp d) (ddcs d) (dcls d) (aset (dwl d) x w) (dtr d) (dtn d) (dconf0 d).

Definition add_watch (d : db) (x id : int) : db := set_wl d x (id :: aget (dwl d) x).

(* the first literal of c that is not false, and the others *)
Fixpoint find_nonfalse (va : array int) (c : list int) (acc : list int) : option (int * list int) :=
  match c with
  | [] => None
  | l :: c' => if lval va l =? 2 then find_nonfalse va c' (l :: acc) else Some (l, rev_append acc c')
  end.

(* x has become false: visit the clauses that watch it. The clause in conflict, or 0. *)
Fixpoint visit (d : db) (x : int) (ws keep : list int) : db * int :=
  match ws with
  | [] => (set_wl d x keep, 0)
  | id :: rest =>
      match aget (dcls d) id with
      | l0 :: l1 :: more =>
          let other := if l0 =? x then l1 else l0 in
          let ov := lval (dva d) other in
          if ov =? 1 then visit d x rest (id :: keep)
          else match find_nonfalse (dva d) more [] with
               | Some (y, more') =>
                   visit (add_watch (set_cls d id (other :: y :: x :: more')) y id) x rest keep
               | None =>
                   if ov =? 2 then (set_wl d x (id :: rev_append rest keep), id)
                   else visit (assign d other id) x rest (id :: keep)
               end
      | _ => visit d x rest (id :: keep)
      end
  end.

Fixpoint prop (fuel : nat) (d : db) (qh : int) : db * int :=
  match fuel with
  | O => (d, 0)
  | S f =>
      if qh <? dtn d then
        let (d', c) := visit d (aget (dtr d) qh lxor 1) (aget (dwl d) (aget (dtr d) qh lxor 1)) [] in
        if c =? 0 then prop f d' (qh + 1) else (d', c)
      else (d, 0)
  end.

Fixpoint undo (fuel : nat) (d : db) (mark : int) : db :=
  match fuel with
  | O => d
  | S f =>
      if mark <? dtn d then
        let a := aget (dtr d) (dtn d - 1) >> 1 in
        undo f (DB (aset (dva d) a 0) (aset (drsn d) a 0) (dstp d) (ddcs d) (dcls d) (dwl d) (dtr d)
                   (dtn d - 1) (dconf0 d)) mark
      else d
  end.

(* Conflict analysis. Atoms met get stamp s; those with a reason, not set by the negation of the
   clause being checked (ddcs = s), are pending until the walk back along the trail reaches them. *)
Fixpoint mark_lits (d : db) (s : int) (ls : list int) (skip pending : int) : db * int :=
  match ls with
  | [] => (d, pending)
  | l :: r =>
      let a := l >> 1 in
      if orb (a =? skip) (aget (dstp d) a =? s) then mark_lits d s r skip pending
      else
        let d' := DB (dva d) (drsn d) (aset (dstp d) a s) (ddcs d) (dcls d) (dwl d) (dtr d) (dtn d)
                     (dconf0 d) in
        if andb (0 <? aget (drsn d) a) (negb (aget (ddcs d) a =? s))
        then mark_lits d' s r skip (pending + 1) else mark_lits d' s r skip pending
  end.

Fixpoint walk (fuel : nat) (d : db) (s i pending : int) (acc : list int) : db * list int :=
  match fuel with
  | O => (d, acc)
  | S f =>
      if orb (pending =? 0) (i =? 0) then (d, acc)
      else
        let a := aget (dtr d) (i - 1) >> 1 in
        let r := aget (drsn d) a in
        if andb (andb (aget (dstp d) a =? s) (0 <? r)) (negb (aget (ddcs d) a =? s)) then
          let (d', p) := mark_lits d s (aget (dcls d) r) a (pending - 1) in
          walk f d' s (i - 1) p (r :: acc)
        else walk f d s (i - 1) pending acc
  end.

Definition analyze (fuel : nat) (d : db) (s conf : int) : db * list int :=
  let (d1, p) := mark_lits d s (aget (dcls d) conf) NONE 0 in
  let (d2, hs) := walk fuel d1 s (dtn d1) p [] in
  (d2, hs ++ [conf]).

(** * Adding a clause, at level 0 *)

Fixpoint dedup (c acc : list int) : option (list int) :=
  match c with
  | [] => Some (rev acc)
  | l :: c' =>
      if existsb (fun m => m =? (l lxor 1)) acc then None
      else if existsb (fun m => m =? l) acc then dedup c' acc else dedup c' (l :: acc)
  end.

(* the literals that are not false first *)
Definition order (va : array int) (c : list int) : list int :=
  filter (fun l => negb (lval va l =? 2)) c ++ filter (fun l => lval va l =? 2) c.

Definition set_conf0 (d : db) (c : int) : db :=
  if dconf0 d =? 0 then
    DB (dva d) (drsn d) (dstp d) (ddcs d) (dcls d) (dwl d) (dtr d) (dtn d) c
  else d.

Definition add_clause (fuel : nat) (d : db) (id : int) (c0 : list int) : db :=
  match dedup c0 [] with
  | None => set_cls d id c0       (* contains l and its negation: never unit, not watched *)
  | Some c1 =>
      let c := order (dva d) c1 in
      let d1 := set_cls d id c in
      match c with
      | [] => set_conf0 d1 id
      | [u] =>
          let v := lval (dva d1) u in
          if v =? 2 then set_conf0 d1 id
          else if v =? 1 then d1
          else let m := dtn d1 in
               let (d2, cf) := prop fuel (assign d1 u id) m in
               if cf =? 0 then d2 else set_conf0 d2 cf
      | u :: w :: _ =>
          let d2 := add_watch (add_watch d1 u id) w id in
          let vu := lval (dva d2) u in
          let vw := lval (dva d2) w in
          if vu =? 2 then set_conf0 d2 id
          else if andb (vu =? 0) (vw =? 2) then
            let m := dtn d2 in
            let (d3, cf) := prop fuel (assign d2 u id) m in
            if cf =? 0 then d3 else set_conf0 d3 cf
          else d2
      end
  end.

(* The hints of the clause c (stamp s): set its negation, propagate, analyse, undo. *)
Fixpoint negate (d : db) (s : int) (c : list int) : db * int :=
  match c with
  | [] => (d, 0)
  | l :: c' =>
      let a := l >> 1 in
      let d1 := DB (dva d) (drsn d) (dstp d) (aset (ddcs d) a s) (dcls d) (dwl d) (dtr d) (dtn d)
                   (dconf0 d) in
      let v := lval (dva d1) l in
      if v =? 0 then negate (assign d1 (l lxor 1) 0) s c'
      else if v =? 2 then negate d1 s c'
      else (* l is true: the clause that set it is in conflict with the negation *)
        let r := aget (drsn d1) a in (d1, if r =? 0 then NONE else r)
  end.

(* Every atom of c gets stamp s: the checker sets them all at once, by the negation of c. *)
Fixpoint stamp (d : db) (s : int) (c : list int) : db :=
  match c with
  | [] => d
  | l :: c' => stamp (DB (dva d) (drsn d) (dstp d) (aset (ddcs d) (l >> 1) s) (dcls d) (dwl d) (dtr d)
                         (dtn d) (dconf0 d)) s c'
  end.

(* A literal of c already true: the reason of the first such literal on the trail, so that every
   atom its reasons depend on comes earlier on the trail, where each literal of c is false. *)
Fixpoint first_true (fuel : nat) (d : db) (s : int) (c : list int) (i : int) : int :=
  match fuel with
  | O => 0
  | S f =>
      if i <? dtn d then
        let t := aget (dtr d) i in
        if andb (aget (ddcs d) (t >> 1) =? s) (existsb (fun l => l =? t) c) then aget (drsn d) (t >> 1)
        else first_true f d s c (i + 1)
      else 0
  end.

(* The hints of the clause c (stamp s): set its negation, propagate, analyse, undo. *)
Definition hints (fuel : nat) (d : db) (s : int) (c : list int) : db * list int :=
  let d0 := stamp d s c in
  if existsb (fun l => lval (dva d0) l =? 1) c then
    let r := first_true fuel d0 s c 0 in
    if r =? 0 then (d0, []) else analyze fuel d0 s r
  else if negb (dconf0 d0 =? 0) then analyze fuel d0 s (dconf0 d0)
  else
    let m := dtn d0 in
    let (d1, cf) := negate d0 s c in
    let (d2, cf2) := if cf =? 0 then prop fuel d1 m else (d1, cf) in
    let (d3, hs) := if cf2 =? 0 then (d2, [])
                    else if cf2 =? NONE then (d2, []) else analyze fuel d2 s cf2 in
    (undo fuel d3 m, hs).

(** * Output in the format of DlCheck.v *)

Fixpoint pos_table (n : nat) (t : array positive) (i : int) (p : positive) : array positive :=
  match n with
  | O => t
  | S n' => pos_table n' (aset t i p) (i + 1) (Pos.succ p)
  end.

Definition zlit (pt : array positive) (l : int) : Z :=
  if (l land 1) =? 0 then Zpos (aget pt (l >> 1)) else Zneg (aget pt (l >> 1)).

Definition of_lit (z : Z) : int :=
  match z with
  | Zpos k => (of_Z (Zpos k)) << 1
  | Zneg k => ((of_Z (Zpos k)) << 1) lor 1
  | Z0 => 0
  end.

(** * The decoder *)

Record env := ENV { eadj : array (list int); efuel : nat; ept : array positive }.


Fixpoint nth_int (l : list int) (k : int) : int :=
  match l with [] => 0 | x :: r => if k =? 0 then x else nth_int r (k - 1) end.

(* the cycle of a theory step: its first literal, then positions among the next literals *)
Fixpoint dcycle (n : nat) (e : env) (st : rc) (prev : int) (acc : list int) : rc * list int :=
  match n with
  | O => (st, rev acc)
  | S n' =>
      let (st', k) := dnum st 4 in
      (* the literal follows prev: its constraint starts at the end node of prev's *)
      let l := nth_int (aget (eadj e) prev) k in
      dcycle n' e st' l (l :: acc)
  end.

Fixpoint dlemma (n : nat) (st : rc) (prev : int) (acc : list int) (first : bool) : rc * list int :=
  match n with
  | O => (st, rev acc)
  | S n' =>
      let (st1, dlt) := dnum st (if first then 5 else 6) in
      let (st2, sg) := dbit st1 (if first then P_SIGN0 else P_SIGN1) in
      let a := prev + dlt in
      dlemma n' st2 a (((a << 1) lor (if sg then 1 else 0)) :: acc) false
  end.

Fixpoint dsteps (n : nat) (e : env) (st : rc) (d : db) (id : int) (acc : list step) : list step :=
  match n with
  | O => rev acc
  | S n' =>
      let pt := ept e in
      let (st1, kind) := dbit st P_KIND in
      if kind then
        let (st2, m) := dnum st1 1 in
        let (st3, l0) := dnum st2 3 in
        let (st4, cyc) := dcycle (to_nat (m - 1)) e st3 l0 [l0] in
        let zc := map (zlit pt) cyc in
        dsteps n' e st4 (add_clause (efuel e) d id cyc) (id + 1)
          (Theory (aget pt id) zc zc :: acc)
      else
        let (st2, m) := dnum st1 2 in
        let (st3, c) := dlemma (to_nat m) st2 0 [] true in
        let (d1, hs) := hints (efuel e) d id c in
        dsteps n' e st3 (add_clause (efuel e) d1 id c) (id + 1)
          (Rup (aget pt id) (map (zlit pt) c) (map (aget pt) hs) :: acc)
  end.

(* the end node of the constraint of the negation of literal l (DlCheck.v, Theory) and its start node *)
Definition lit_ends (am : array (int * int)) (l : int) : int * int :=
  let (x, y) := aget am (l >> 1) in if (l land 1) =? 0 then (y, x) else (x, y).

Fixpoint load_atoms (atoms : list atom) (i : int) (am : array (int * int)) : array (int * int) :=
  match atoms with
  | [] => am
  | a :: r => load_atoms r (i + 1) (aset am i (of_Z (Z.of_N (ax a)), of_Z (Z.of_N (ay a))))
  end.

(* adj.[l] = the literals whose constraint starts where l's ends, in increasing order *)
Fixpoint build_adj (n : nat) (am : array (int * int)) (l : int) (byu : array (list int)) :
    array (list int) :=
  match n with
  | O => byu
  | S n' =>
      let (u, _) := lit_ends am l in
      build_adj n' am (l - 1) (aset byu u (l :: aget byu u))
  end.

Fixpoint lit_adj (n : nat) (am : array (int * int)) (byu : array (list int)) (l : int)
    (adj : array (list int)) : array (list int) :=
  match n with
  | O => adj
  | S n' =>
      let (_, v) := lit_ends am l in
      lit_adj n' am byu (l + 1) (aset adj l (aget byu v))
  end.

Fixpoint load_cls (fuel : nat) (cls : list (list Z)) (d : db) (id : int) : db * int :=
  match cls with
  | [] => (d, id)
  | c :: r => load_cls fuel r (add_clause fuel d id (map of_lit c)) (id + 1)
  end.

Definition decode (prob : list atom * list (list Z)) (s : pstring) : list step :=
  let (atoms, cls) := prob in
  let na := of_Z (Z.of_nat (length atoms)) in
  let nl := 2 * na + 2 in
  let am := load_atoms atoms 1 (amake (na + 1) (0, 0)) in
  let nv := (1 + fold_left (fun m a => Z.max m (Z.max (Z.of_N (ax a)) (Z.of_N (ay a)))) atoms 0)%Z in
  let byu := build_adj (to_nat (2 * na)) am (2 * na + 1) (amake (of_Z nv) []) in
  let adj := lit_adj (to_nat (2 * na)) am byu 2 (amake nl []) in
  let st0 := rc_init s NPROBS in
  let (st1, nsteps) := dnum st0 0 in
  let ncl := of_Z (Z.of_nat (length cls)) in
  let nid := ncl + nsteps + 2 in
  let fuel := to_nat (na + 2) in
  let pt := pos_table (to_nat nid) (amake nid 1%positive) 1 1%positive in
  let d0 := DB (amake (na + 1) 0) (amake (na + 1) 0) (amake (na + 1) 0) (amake (na + 1) 0)
               (amake nid []) (amake nl []) (amake (na + 1) 0) 0 0 in
  let (d1, id) := load_cls fuel cls d0 1 in
  dsteps (to_nat nsteps) (ENV adj fuel pt) st1 d1 id [].

(* The certificate in pieces of at most n steps, so that no term Rocq writes out or checks is a list
   tens of thousands deep (its recursive functions would run out of stack). *)
Fixpoint chunks_go (k : nat) (n : nat) (l : list step) (cur : list step) (acc : list (list step))
    : list (list step) :=
  match l with
  | [] => rev (rev cur :: acc)
  | x :: r =>
      match k with
      | O => chunks_go (Nat.pred n) n r [x] (rev cur :: acc)
      | S k' => chunks_go k' n r (x :: cur) acc
      end
  end.

Definition chunks (n : nat) (l : list step) : list (list step) := chunks_go n n l [] [].
