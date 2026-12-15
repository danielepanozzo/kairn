(* DlCheck.v -- a reflective checker of refutation certificates for clauses over
   integer difference constraints whose constants are linear in a parameter p.

   WHAT IS CHECKED

   An atom is a difference constraint  sigma x - sigma y <= c0 + c1 * p  between
   two integer variables x, y (numbered by N), for an integer parameter p.  A
   literal is an integer: k > 0 is atom number k (counting from 1 in the list of
   atoms), -k its negation, and 0 (or the number of a missing atom) is a literal
   that is always false.  A clause is a list of literals, read as a disjunction.

   A certificate is a list of steps.  The original clauses are stored under the
   ids 1..n; each step adds one clause under its own id (overwriting is allowed).
   There are two kinds of step:

   - Theory id cl cycle.  Every literal of cycle must be in cl.  The negation of
     each cycle literal is a difference constraint  sigma u - sigma v <= d0 + d1 p
     (for atom k = x - y <= c0 + c1 p, the negation of k is
     y - x <= (-c0 - 1) + (-c1) p, and the negation of -k is the atom itself).
     These constraints, in the given order, must form a closed path (the v of
     each is the u of the next, and the v of the last is the u of the first).
     With D0, D1 the sums of the d0 and d1, the step is accepted iff D1 <= 0
     and D0 + D1 * pmin < 0.

   - Rup id cl hints.  Reverse unit propagation with hints, as in LRAT: start
     from the partial assignment that makes every literal of cl false (if cl
     contains k and -k for an atom k that exists, the step is accepted at once),
     then go through the hint clauses in order; each one must either have all its
     literals false (a conflict: the step is accepted) or exactly one literal
     not false and none true (that literal is then made true; repeats of that
     same literal in the hint clause are allowed).  Running out of hints, a
     missing id, a true literal or two different unassigned literals reject.

   The certificate is accepted iff every step is accepted, in order, and the last
   step is a Rup step whose clause is empty.

   WHY IT IS SOUND (theorem check_sound below)

   Fix p >= pmin and sigma such that every original clause holds.  We show that
   every clause ever stored holds under (p, sigma); since the last step stores
   the empty clause, which never holds, there is no such (p, sigma).

   - Theory: if no literal of cl held, every cycle literal would be false, so
     each negated constraint would hold.  Adding them up along the closed path,
     the left-hand sides cancel to 0, so 0 <= D0 + D1 p.  But D1 <= 0 and
     p >= pmin give D1 p <= D1 pmin, so D0 + D1 p <= D0 + D1 pmin < 0.  This
     holds for every sigma and every p >= pmin (theorem theory_ok_sound).

   - Rup: suppose no literal of cl held.  The checker keeps a map from atom
     numbers to booleans with the invariant that the literal it records as true
     really holds under (p, sigma).  The initial map records the negation of each
     literal of cl (literals of missing atoms and 0 are skipped: they are false,
     but their negation is not true).  A hint clause is a stored clause, so it
     holds: when all its literals but one are false under the map, the remaining
     one holds and can be recorded; when all are false, we have a contradiction
     (theorem rup_ok_sound).

   The meaning of the input is given by atom_sem, lit_sem and clause_sem, and by
   the statement of check_sound.  These, and the Rocq kernel with its virtual
   machine (vm_compute), are all that has to be trusted; the checker's code is
   proved.  The certificates come from an untrusted solver.

   The hint format of the Rup steps follows the idea of LRAT: L. Cruz-Filipe,
   M. J. H. Heule, W. A. Hunt Jr., M. Kaufmann, P. Schneider-Kamp, "Efficient
   certified RAT verification", CADE 2017.  Only the idea is used; no code is
   copied from anywhere.

   Data structures: the atoms, the clause store and the partial assignment are
   all PositiveMap trees (logarithmic lookups), built once per check (atoms) or
   once per Rup step (assignment).  The loops over steps, hints and literals are
   tail recursive.  The file uses only the Rocq standard library and no axiom.

   Besides check / check_sound (refutation), check_derives / check_derives_sound
   certify a lemma clause: a clause stored by the certificate whose literals are
   all in the goal clause. *)

From Stdlib Require Import ZArith List Bool Lia.
From Stdlib Require Import FMapPositive.
Import ListNotations.

(* ===================================================================== *)
(* 1. The meaning of the input (trusted).                                 *)
(* ===================================================================== *)

Record atom := mkAtom { ax : N; ay : N; ac0 : Z; ac1 : Z }.
(* meaning: sigma ax - sigma ay <= ac0 + ac1 * p *)

Definition atom_sem (p : Z) (sigma : N -> Z) (a : atom) : Prop :=
  (sigma (ax a) - sigma (ay a) <= ac0 a + ac1 a * p)%Z.

(* Atom number k is the k-th element of the list, counting from 1. *)
Definition atom_at (atoms : list atom) (k : positive) : option atom :=
  nth_error atoms (Nat.pred (Pos.to_nat k)).

Definition lit_sem (atoms : list atom) (p : Z) (sigma : N -> Z) (l : Z) : Prop :=
  match l with
  | Z0 => False
  | Zpos k => match atom_at atoms k with
              | Some a => atom_sem p sigma a
              | None => False
              end
  | Zneg k => match atom_at atoms k with
              | Some a => ~ atom_sem p sigma a
              | None => False
              end
  end.

Definition clause_sem (atoms : list atom) (p : Z) (sigma : N -> Z) (c : list Z) : Prop :=
  exists l, In l c /\ lit_sem atoms p sigma l.

Inductive step :=
  | Theory (id : positive) (cl : list Z) (cycle : list Z)
  | Rup (id : positive) (cl : list Z) (hints : list positive).

Arguments atom_at : simpl never.

Lemma lit_sem_pos : forall atoms p sigma k,
  lit_sem atoms p sigma (Zpos k) =
  match atom_at atoms k with Some a => atom_sem p sigma a | None => False end.
Proof. reflexivity. Qed.

Lemma lit_sem_neg : forall atoms p sigma k,
  lit_sem atoms p sigma (Zneg k) =
  match atom_at atoms k with Some a => ~ atom_sem p sigma a | None => False end.
Proof. reflexivity. Qed.

Lemma atom_sem_dec : forall p sigma a, atom_sem p sigma a \/ ~ atom_sem p sigma a.
Proof.
  intros p sigma a. unfold atom_sem.
  destruct (Z.leb_spec (sigma (ax a) - sigma (ay a)) (ac0 a + ac1 a * p));
    [left | right]; lia.
Qed.

Lemma lit_sem_dec : forall atoms p sigma l,
  lit_sem atoms p sigma l \/ ~ lit_sem atoms p sigma l.
Proof.
  intros atoms p sigma [|k|k].
  - right. intros [].
  - rewrite lit_sem_pos. destruct (atom_at atoms k) as [a|].
    + apply atom_sem_dec.
    + right. intros [].
  - rewrite lit_sem_neg. destruct (atom_at atoms k) as [a|].
    + destruct (atom_sem_dec p sigma a); [right | left]; tauto.
    + right. intros [].
Qed.

(* A clause holds, or all its literals are false. *)
Lemma clause_sem_dec : forall atoms p sigma c,
  clause_sem atoms p sigma c \/ (forall l, In l c -> ~ lit_sem atoms p sigma l).
Proof.
  intros atoms p sigma c. induction c as [|l c IH].
  - right. intros l [].
  - destruct (lit_sem_dec atoms p sigma l) as [Hl|Hl].
    + left. exists l. split; [left; reflexivity | exact Hl].
    + destruct IH as [[l' [Hin Hl']]|Hall].
      * left. exists l'. split; [right; exact Hin | exact Hl'].
      * right. intros l' [<-|Hin]; [exact Hl | exact (Hall l' Hin)].
Qed.

Lemma lit_pos_neg : forall atoms p sigma k,
  lit_sem atoms p sigma (Zpos k) -> lit_sem atoms p sigma (Zneg k) -> False.
Proof.
  intros atoms p sigma k. rewrite lit_sem_pos, lit_sem_neg.
  destruct (atom_at atoms k); tauto.
Qed.

(* ===================================================================== *)
(* 2. The atom map, built once.                                           *)
(* ===================================================================== *)

Definition amap := PositiveMap.t atom.

Fixpoint build_amap (l : list atom) (k : positive) (m : amap) : amap :=
  match l with
  | [] => m
  | a :: l' => build_amap l' (Pos.succ k) (PositiveMap.add k a m)
  end.

Definition atom_map (atoms : list atom) : amap :=
  build_amap atoms 1%positive (PositiveMap.empty atom).

Arguments atom_map : simpl never.

Lemma build_amap_find : forall l k m j,
  PositiveMap.find j (build_amap l k m) =
  if (Pos.to_nat j <? Pos.to_nat k)%nat then PositiveMap.find j m
  else match nth_error l (Pos.to_nat j - Pos.to_nat k) with
       | Some a => Some a
       | None => PositiveMap.find j m
       end.
Proof.
  induction l as [|a l IH]; intros k m j; simpl.
  - destruct (Pos.to_nat j <? Pos.to_nat k)%nat; [reflexivity|].
    destruct (Pos.to_nat j - Pos.to_nat k)%nat; reflexivity.
  - rewrite IH, Pos2Nat.inj_succ.
    destruct (Pos.eq_dec j k) as [->|Hjk].
    + rewrite PositiveMap.gss, Nat.sub_diag.
      rewrite (proj2 (Nat.ltb_lt _ _)) by lia.
      rewrite (proj2 (Nat.ltb_ge _ _)) by lia.
      reflexivity.
    + rewrite PositiveMap.gso by exact Hjk.
      assert (Pos.to_nat j <> Pos.to_nat k)
        by (intro E; apply Hjk; apply Pos2Nat.inj; exact E).
      destruct (Nat.ltb_spec (Pos.to_nat j) (Pos.to_nat k)).
      * rewrite (proj2 (Nat.ltb_lt _ _)) by lia. reflexivity.
      * rewrite (proj2 (Nat.ltb_ge _ _)) by lia.
        replace (Pos.to_nat j - Pos.to_nat k)%nat
          with (S (Pos.to_nat j - S (Pos.to_nat k))) by lia.
        reflexivity.
Qed.

Lemma atom_map_find : forall atoms k,
  PositiveMap.find k (atom_map atoms) = atom_at atoms k.
Proof.
  intros atoms k. unfold atom_map, atom_at. rewrite build_amap_find.
  change (Pos.to_nat 1) with 1%nat.
  pose proof (Pos2Nat.is_pos k).
  rewrite (proj2 (Nat.ltb_ge _ _)) by lia.
  replace (Pos.to_nat k - 1)%nat with (Nat.pred (Pos.to_nat k)) by lia.
  destruct (nth_error atoms (Nat.pred (Pos.to_nat k))); [reflexivity|].
  apply PositiveMap.gempty.
Qed.

(* ===================================================================== *)
(* 3. Theory steps: negative cycles.                                      *)
(* ===================================================================== *)

(* sigma du - sigma dv <= dd0 + dd1 * p *)
Record dcon := mkDcon { du : N; dv : N; dd0 : Z; dd1 : Z }.

(* The constraint that holds when literal l is false. *)
Definition neg_dcon (am : amap) (l : Z) : option dcon :=
  match l with
  | Z0 => None
  | Zpos k => match PositiveMap.find k am with
              | Some a => Some (mkDcon (ay a) (ax a) (- ac0 a - 1) (- ac1 a))
              | None => None
              end
  | Zneg k => match PositiveMap.find k am with
              | Some a => Some (mkDcon (ax a) (ay a) (ac0 a) (ac1 a))
              | None => None
              end
  end.

(* Walk the cycle from vertex cur, accumulating the sums (s0, s1); every
   literal must be in cl; the path must end at start. *)
Fixpoint cycle_sums (am : amap) (cl : list Z) (start cur : N) (cyc : list Z)
    (s0 s1 : Z) : option (Z * Z) :=
  match cyc with
  | [] => if N.eqb cur start then Some (s0, s1) else None
  | l :: cyc' =>
      if existsb (Z.eqb l) cl then
        match neg_dcon am l with
        | Some d =>
            if N.eqb (du d) cur
            then cycle_sums am cl start (dv d) cyc' (s0 + dd0 d) (s1 + dd1 d)
            else None
        | None => None
        end
      else None
  end.

Definition theory_ok (pmin : Z) (am : amap) (cl cyc : list Z) : bool :=
  match cyc with
  | [] => false
  | l :: _ =>
      match neg_dcon am l with
      | None => false
      | Some d =>
          match cycle_sums am cl (du d) (du d) cyc 0 0 with
          | Some (s0, s1) => (s1 <=? 0)%Z && (s0 + s1 * pmin <? 0)%Z
          | None => false
          end
      end
  end.

Lemma neg_dcon_sem : forall atoms p sigma l d,
  neg_dcon (atom_map atoms) l = Some d -> ~ lit_sem atoms p sigma l ->
  (sigma (du d) - sigma (dv d) <= dd0 d + dd1 d * p)%Z.
Proof.
  intros atoms p sigma l d Hd Hl. destruct l as [|k|k]; simpl in Hd.
  - discriminate Hd.
  - rewrite lit_sem_pos in Hl. rewrite atom_map_find in Hd.
    revert Hd Hl. destruct (atom_at atoms k) as [a|]; intros Hd Hl; [|discriminate Hd].
    injection Hd as <-. simpl. unfold atom_sem in Hl. lia.
  - rewrite lit_sem_neg in Hl. rewrite atom_map_find in Hd.
    revert Hd Hl. destruct (atom_at atoms k) as [a|]; intros Hd Hl; [|discriminate Hd].
    injection Hd as <-. simpl.
    destruct (atom_sem_dec p sigma a) as [Ha|Ha]; [exact Ha | tauto].
Qed.

Lemma cycle_sums_sound : forall atoms p sigma cl,
  (forall l, In l cl -> ~ lit_sem atoms p sigma l) ->
  forall cyc start cur s0 s1 t0 t1,
  cycle_sums (atom_map atoms) cl start cur cyc s0 s1 = Some (t0, t1) ->
  (sigma cur - sigma start <= (t0 - s0) + (t1 - s1) * p)%Z.
Proof.
  intros atoms p sigma cl Hcl cyc.
  induction cyc as [|l cyc IH]; intros start cur s0 s1 t0 t1; simpl.
  - destruct (N.eqb_spec cur start) as [->|_]; intros H; [|discriminate H].
    injection H as E0 E1. subst. lia.
  - destruct (existsb (Z.eqb l) cl) eqn:Hin; [|intros H; discriminate H].
    destruct (neg_dcon (atom_map atoms) l) as [d|] eqn:Hd; [|intros H; discriminate H].
    destruct (N.eqb_spec (du d) cur) as [Hu|_]; intros H; [|discriminate H].
    specialize (IH _ _ _ _ _ _ H).
    apply existsb_exists in Hin. destruct Hin as [l' [Hl' Heq]].
    apply Z.eqb_eq in Heq. subst l'.
    pose proof (neg_dcon_sem atoms p sigma l d Hd (Hcl l Hl')) as Hc.
    rewrite Hu in Hc. lia.
Qed.

(* A Theory clause holds for every sigma and every p >= pmin. *)
Theorem theory_ok_sound : forall pmin atoms cl cyc,
  theory_ok pmin (atom_map atoms) cl cyc = true ->
  forall p (sigma : N -> Z), (pmin <= p)%Z -> clause_sem atoms p sigma cl.
Proof.
  intros pmin atoms cl cyc Hok p sigma Hp.
  destruct (clause_sem_dec atoms p sigma cl) as [H|Hall]; [exact H|exfalso].
  revert Hok. unfold theory_ok.
  destruct cyc as [|l cyc']; [intros H; discriminate H|].
  destruct (neg_dcon (atom_map atoms) l) as [d|]; [|intros H; discriminate H].
  destruct (cycle_sums (atom_map atoms) cl (du d) (du d) (l :: cyc') 0 0)
    as [[t0 t1]|] eqn:Hc; [|intros H; discriminate H].
  intros Hok. apply andb_prop in Hok. destruct Hok as [H1 H0].
  apply Z.leb_le in H1. apply Z.ltb_lt in H0.
  pose proof (cycle_sums_sound atoms p sigma cl Hall _ _ _ _ _ _ _ Hc) as Hs.
  assert (t1 * p <= t1 * pmin)%Z by (apply Z.mul_le_mono_nonpos_l; lia).
  lia.
Qed.

(* ===================================================================== *)
(* 4. Rup steps: reverse unit propagation with hints.                     *)
(* ===================================================================== *)

(* Partial assignment: atom number -> truth value of the atom. *)
Definition asg := PositiveMap.t bool.

(* Clause store: id -> clause. *)
Definition store := PositiveMap.t (list Z).

(* Value of a literal; 0 is always false. *)
Definition lit_val (a : asg) (l : Z) : option bool :=
  match l with
  | Z0 => Some false
  | Zpos k => PositiveMap.find k a
  | Zneg k => match PositiveMap.find k a with
              | Some b => Some (negb b)
              | None => None
              end
  end.

Inductive scan_res := SConflict | SUnit (l : Z) | SBad.

(* found: the one literal seen so far that is not false. *)
Fixpoint scan (a : asg) (c : list Z) (found : option Z) : scan_res :=
  match c with
  | [] => match found with None => SConflict | Some l => SUnit l end
  | l :: c' =>
      match lit_val a l with
      | Some true => SBad
      | Some false => scan a c' found
      | None =>
          match found with
          | None => scan a c' (Some l)
          | Some l0 => if Z.eqb l l0 then scan a c' found else SBad
          end
      end
  end.

Definition set_true (a : asg) (l : Z) : asg :=
  match l with
  | Z0 => a
  | Zpos k => PositiveMap.add k true a
  | Zneg k => PositiveMap.add k false a
  end.

Fixpoint rup_hints (s : store) (a : asg) (hints : list positive) : bool :=
  match hints with
  | [] => false
  | h :: hs =>
      match PositiveMap.find h s with
      | None => false
      | Some c =>
          match scan a c None with
          | SConflict => true
          | SUnit l => rup_hints s (set_true a l) hs
          | SBad => false
          end
      end
  end.

(* Make literal l false.  None: l is already true (cl contains k and -k).
   Literals of missing atoms, and 0, are skipped. *)
Definition falsify (am : amap) (a : asg) (l : Z) : option asg :=
  match l with
  | Z0 => Some a
  | Zpos k =>
      match PositiveMap.find k am with
      | None => Some a
      | Some _ =>
          match PositiveMap.find k a with
          | Some true => None
          | Some false => Some a
          | None => Some (PositiveMap.add k false a)
          end
      end
  | Zneg k =>
      match PositiveMap.find k am with
      | None => Some a
      | Some _ =>
          match PositiveMap.find k a with
          | Some true => Some a
          | Some false => None
          | None => Some (PositiveMap.add k true a)
          end
      end
  end.

Fixpoint init_asg (am : amap) (cl : list Z) (a : asg) : option asg :=
  match cl with
  | [] => Some a
  | l :: cl' =>
      match falsify am a l with
      | None => None
      | Some a' => init_asg am cl' a'
      end
  end.

Definition rup_ok (am : amap) (s : store) (cl : list Z) (hints : list positive) : bool :=
  match init_asg am cl (PositiveMap.empty bool) with
  | None => true
  | Some a => rup_hints s a hints
  end.

(* Invariant of the assignment: what it records as true holds. *)
Definition asg_ok (atoms : list atom) (p : Z) (sigma : N -> Z) (a : asg) : Prop :=
  forall k b, PositiveMap.find k a = Some b ->
    lit_sem atoms p sigma (if b then Zpos k else Zneg k).

(* Invariant of the store: every stored clause holds. *)
Definition store_ok (atoms : list atom) (p : Z) (sigma : N -> Z) (s : store) : Prop :=
  forall id c, PositiveMap.find id s = Some c -> clause_sem atoms p sigma c.

Lemma asg_ok_add : forall atoms p sigma a k (b : bool),
  asg_ok atoms p sigma a ->
  lit_sem atoms p sigma (if b then Zpos k else Zneg k) ->
  asg_ok atoms p sigma (PositiveMap.add k b a).
Proof.
  intros atoms p sigma a k b Ha Hl k' b' H.
  destruct (Pos.eq_dec k' k) as [->|Hne].
  - rewrite PositiveMap.gss in H. injection H as <-. exact Hl.
  - rewrite PositiveMap.gso in H by exact Hne. exact (Ha _ _ H).
Qed.

Lemma asg_ok_empty : forall atoms p sigma, asg_ok atoms p sigma (PositiveMap.empty bool).
Proof.
  intros atoms p sigma k b H. rewrite PositiveMap.gempty in H. discriminate H.
Qed.

Lemma lit_val_false : forall atoms p sigma a l, asg_ok atoms p sigma a ->
  lit_val a l = Some false -> ~ lit_sem atoms p sigma l.
Proof.
  intros atoms p sigma a [|k|k] Ha; unfold lit_val.
  - intros _ [].
  - intros H Hl. exact (lit_pos_neg atoms p sigma k Hl (Ha k false H)).
  - destruct (PositiveMap.find k a) as [b|] eqn:E; intros H; [|discriminate H].
    destruct b; simpl in H; [|discriminate H].
    intros Hl. exact (lit_pos_neg atoms p sigma k (Ha k true E) Hl).
Qed.

Lemma set_true_ok : forall atoms p sigma a l, asg_ok atoms p sigma a ->
  lit_sem atoms p sigma l -> asg_ok atoms p sigma (set_true a l).
Proof.
  intros atoms p sigma a [|k|k] Ha Hl.
  - exact Ha.
  - exact (asg_ok_add atoms p sigma a k true Ha Hl).
  - exact (asg_ok_add atoms p sigma a k false Ha Hl).
Qed.

Lemma scan_conflict : forall a c found, scan a c found = SConflict ->
  found = None /\ forall l, In l c -> lit_val a l = Some false.
Proof.
  intros a c. induction c as [|l c IH]; intros found; simpl.
  - destruct found; intros H; [discriminate H|]. split; [reflexivity | intros l []].
  - destruct (lit_val a l) as [[|]|] eqn:E.
    + intros H. discriminate H.
    + intros H. destruct (IH found H) as [Hf Hall]. split; [exact Hf|].
      intros l' [<-|Hl']; [exact E | exact (Hall l' Hl')].
    + destruct found as [l0|].
      * destruct (Z.eqb l l0); intros H; [|discriminate H].
        destruct (IH _ H) as [Hf _]. discriminate Hf.
      * intros H. destruct (IH _ H) as [Hf _]. discriminate Hf.
Qed.

Lemma scan_unit : forall a c found u, scan a c found = SUnit u ->
  (found = None \/ found = Some u) /\
  forall l, In l c -> l = u \/ lit_val a l = Some false.
Proof.
  intros a c. induction c as [|l c IH]; intros found u; simpl.
  - destruct found as [l0|]; intros H; [|discriminate H].
    injection H as E. subst. split; [right; reflexivity | intros l []].
  - destruct (lit_val a l) as [[|]|] eqn:E.
    + intros H. discriminate H.
    + intros H. destruct (IH found u H) as [Hf Hall]. split; [exact Hf|].
      intros l' [<-|Hl']; [right; exact E | exact (Hall l' Hl')].
    + destruct found as [l0|].
      * destruct (Z.eqb_spec l l0) as [El|_]; intros H; [|discriminate H].
        destruct (IH _ _ H) as [[Hf|Hf] Hall]; [discriminate Hf|].
        injection Hf as Eu. subst.
        split; [right; reflexivity|].
        intros l' [<-|Hl']; [left; reflexivity | exact (Hall l' Hl')].
      * intros H. destruct (IH _ _ H) as [[Hf|Hf] Hall]; [discriminate Hf|].
        injection Hf as Eu. subst.
        split; [left; reflexivity|].
        intros l' [<-|Hl']; [left; reflexivity | exact (Hall l' Hl')].
Qed.

Lemma rup_hints_sound : forall atoms p sigma s hints a,
  store_ok atoms p sigma s -> asg_ok atoms p sigma a ->
  rup_hints s a hints = true -> False.
Proof.
  intros atoms p sigma s hints.
  induction hints as [|h hs IH]; intros a Hs Ha; simpl.
  - intros H. discriminate H.
  - destruct (PositiveMap.find h s) as [c|] eqn:Hc; [|intros H; discriminate H].
    destruct (Hs h c Hc) as [l0 [Hin Hl0]].
    destruct (scan a c None) as [|u|] eqn:Hscan.
    + intros _. destruct (scan_conflict a c None Hscan) as [_ Hall].
      exact (lit_val_false atoms p sigma a l0 Ha (Hall l0 Hin) Hl0).
    + apply IH; [exact Hs|]. apply set_true_ok; [exact Ha|].
      destruct (scan_unit a c None u Hscan) as [_ Hall].
      destruct (Hall l0 Hin) as [<-|Hf]; [exact Hl0|].
      destruct (lit_val_false atoms p sigma a l0 Ha Hf Hl0).
    + intros H. discriminate H.
Qed.

Lemma falsify_sound : forall atoms p sigma a l,
  asg_ok atoms p sigma a -> ~ lit_sem atoms p sigma l ->
  match falsify (atom_map atoms) a l with
  | None => False
  | Some a' => asg_ok atoms p sigma a'
  end.
Proof.
  intros atoms p sigma a l Ha Hl. destruct l as [|k|k]; simpl.
  - exact Ha.
  - rewrite atom_map_find. rewrite lit_sem_pos in Hl. revert Hl.
    destruct (atom_at atoms k) as [t|] eqn:E; intros Hl; [|exact Ha].
    destruct (PositiveMap.find k a) as [[|]|] eqn:F.
    + apply Hl. pose proof (Ha k true F) as Hk.
      change (lit_sem atoms p sigma (Zpos k)) in Hk. rewrite lit_sem_pos, E in Hk. exact Hk.
    + exact Ha.
    + apply (asg_ok_add atoms p sigma a k false Ha).
      change (lit_sem atoms p sigma (Zneg k)). rewrite lit_sem_neg, E. exact Hl.
  - rewrite atom_map_find. rewrite lit_sem_neg in Hl. revert Hl.
    destruct (atom_at atoms k) as [t|] eqn:E; intros Hl; [|exact Ha].
    destruct (PositiveMap.find k a) as [[|]|] eqn:F.
    + exact Ha.
    + apply Hl. pose proof (Ha k false F) as Hk.
      change (lit_sem atoms p sigma (Zneg k)) in Hk. rewrite lit_sem_neg, E in Hk. exact Hk.
    + apply (asg_ok_add atoms p sigma a k true Ha).
      change (lit_sem atoms p sigma (Zpos k)). rewrite lit_sem_pos, E.
      destruct (atom_sem_dec p sigma t) as [Ht|Ht]; [exact Ht | tauto].
Qed.

Lemma init_asg_sound : forall atoms p sigma cl a,
  asg_ok atoms p sigma a -> (forall l, In l cl -> ~ lit_sem atoms p sigma l) ->
  match init_asg (atom_map atoms) cl a with
  | None => False
  | Some a' => asg_ok atoms p sigma a'
  end.
Proof.
  intros atoms p sigma cl. induction cl as [|l cl IH]; intros a Ha Hall; simpl.
  - exact Ha.
  - pose proof (falsify_sound atoms p sigma a l Ha (Hall l (or_introl eq_refl))) as Hf.
    revert Hf. destruct (falsify (atom_map atoms) a l) as [a'|]; intros Hf.
    + apply IH; [exact Hf|]. intros l' Hl'. apply Hall. right. exact Hl'.
    + exact Hf.
Qed.

(* A Rup clause holds under (p, sigma) whenever every stored clause does. *)
Theorem rup_ok_sound : forall atoms p sigma s cl hints,
  store_ok atoms p sigma s -> rup_ok (atom_map atoms) s cl hints = true ->
  clause_sem atoms p sigma cl.
Proof.
  intros atoms p sigma s cl hints Hs Hok.
  destruct (clause_sem_dec atoms p sigma cl) as [H|Hall]; [exact H|exfalso].
  pose proof (init_asg_sound atoms p sigma cl _ (asg_ok_empty atoms p sigma) Hall) as Hi.
  revert Hok Hi. unfold rup_ok.
  destruct (init_asg (atom_map atoms) cl (PositiveMap.empty bool)) as [a|].
  - intros Hok Hi. exact (rup_hints_sound atoms p sigma s hints a Hs Hi Hok).
  - intros _ Hi. exact Hi.
Qed.

(* ===================================================================== *)
(* 5. Whole certificates.                                                 *)
(* ===================================================================== *)

Definition step_id (st : step) : positive :=
  match st with Theory id _ _ => id | Rup id _ _ => id end.

Definition step_cl (st : step) : list Z :=
  match st with Theory _ cl _ => cl | Rup _ cl _ => cl end.

Definition step_ok (pmin : Z) (am : amap) (s : store) (st : step) : bool :=
  match st with
  | Theory _ cl cyc => theory_ok pmin am cl cyc
  | Rup _ cl hints => rup_ok am s cl hints
  end.

(* Store the original clauses under ids id, id+1, ... *)
Fixpoint load (cls : list (list Z)) (id : positive) (s : store) : store :=
  match cls with
  | [] => s
  | c :: cs => load cs (Pos.succ id) (PositiveMap.add id c s)
  end.

(* Check the steps in order; the final store if all are accepted. *)
Fixpoint run (pmin : Z) (am : amap) (s : store) (cert : list step) : option store :=
  match cert with
  | [] => Some s
  | st :: rest =>
      if step_ok pmin am s st
      then run pmin am (PositiveMap.add (step_id st) (step_cl st) s) rest
      else None
  end.

(* The last step is a Rup step with the empty clause. *)
Fixpoint ends_empty (cert : list step) : bool :=
  match cert with
  | [] => false
  | st :: rest =>
      match rest with
      | [] => match st with Rup _ [] _ => true | _ => false end
      | _ :: _ => ends_empty rest
      end
  end.

(* The store after checking all steps, if they are all accepted. *)
Definition derive (pmin : Z) (atoms : list atom) (cls : list (list Z))
    (cert : list step) : option store :=
  run pmin (atom_map atoms) (load cls 1%positive (PositiveMap.empty (list Z))) cert.

Definition check (pmin : Z) (atoms : list atom) (cls : list (list Z))
    (cert : list step) : bool :=
  if ends_empty cert then
    match derive pmin atoms cls cert with
    | Some _ => true
    | None => false
    end
  else false.

Lemma store_ok_add : forall atoms p sigma s id c,
  store_ok atoms p sigma s -> clause_sem atoms p sigma c ->
  store_ok atoms p sigma (PositiveMap.add id c s).
Proof.
  intros atoms p sigma s id c Hs Hc id' c' H.
  destruct (Pos.eq_dec id' id) as [->|Hne].
  - rewrite PositiveMap.gss in H. injection H as <-. exact Hc.
  - rewrite PositiveMap.gso in H by exact Hne. exact (Hs _ _ H).
Qed.

Lemma load_ok : forall atoms p sigma cls id s,
  Forall (clause_sem atoms p sigma) cls -> store_ok atoms p sigma s ->
  store_ok atoms p sigma (load cls id s).
Proof.
  intros atoms p sigma cls. induction cls as [|c cs IH]; intros id s Hf Hs; simpl.
  - exact Hs.
  - inversion Hf as [|? ? Hc Hcs]; subst.
    apply IH; [exact Hcs|]. apply store_ok_add; assumption.
Qed.

Lemma step_ok_sound : forall pmin atoms p sigma s st, (pmin <= p)%Z ->
  store_ok atoms p sigma s -> step_ok pmin (atom_map atoms) s st = true ->
  clause_sem atoms p sigma (step_cl st).
Proof.
  intros pmin atoms p sigma s [id cl cyc|id cl hints] Hp Hs H.
  - exact (theory_ok_sound pmin atoms cl cyc H p sigma Hp).
  - exact (rup_ok_sound atoms p sigma s cl hints Hs H).
Qed.

Theorem run_sound : forall pmin atoms p (sigma : N -> Z), (pmin <= p)%Z ->
  forall cert s s', store_ok atoms p sigma s ->
  run pmin (atom_map atoms) s cert = Some s' ->
  store_ok atoms p sigma s' /\
  Forall (fun st => clause_sem atoms p sigma (step_cl st)) cert.
Proof.
  intros pmin atoms p sigma Hp cert.
  induction cert as [|st rest IH]; intros s s' Hs; simpl.
  - intros H. injection H as <-. split; [exact Hs | constructor].
  - destruct (step_ok pmin (atom_map atoms) s st) eqn:Hst; [|intros H; discriminate H].
    intros H. pose proof (step_ok_sound pmin atoms p sigma s st Hp Hs Hst) as Hc.
    destruct (IH _ _ (store_ok_add atoms p sigma s (step_id st) (step_cl st) Hs Hc) H)
      as [Hs' Hf].
    split; [exact Hs' | constructor; assumption].
Qed.

(* Helper for derivations that end in a lemma rather than in the empty clause:
   if derive succeeds, every clause of the final store and the clause of every
   step hold under any (p, sigma) with p >= pmin satisfying the originals. *)
Theorem derive_sound : forall pmin atoms cls cert s,
  derive pmin atoms cls cert = Some s ->
  forall p (sigma : N -> Z), (pmin <= p)%Z -> Forall (clause_sem atoms p sigma) cls ->
  (forall id c, PositiveMap.find id s = Some c -> clause_sem atoms p sigma c) /\
  Forall (fun st => clause_sem atoms p sigma (step_cl st)) cert.
Proof.
  intros pmin atoms cls cert s Hd p sigma Hp Hcls.
  assert (H0 : store_ok atoms p sigma (PositiveMap.empty (list Z))).
  { intros id c H. rewrite PositiveMap.gempty in H. discriminate H. }
  exact (run_sound pmin atoms p sigma Hp cert _ s
           (load_ok atoms p sigma cls 1%positive _ Hcls H0) Hd).
Qed.

Lemma ends_empty_in : forall cert, ends_empty cert = true ->
  exists st, In st cert /\ step_cl st = [].
Proof.
  induction cert as [|st rest IH]; simpl.
  - intros H. discriminate H.
  - destruct rest as [|st' rest'].
    + destruct st as [id cl cyc|id cl hints]; simpl; [intros H; discriminate H|].
      destruct cl as [|l cl']; simpl; [|intros H; discriminate H].
      intros _. exists (Rup id [] hints). split; [left; reflexivity | reflexivity].
    + intros H. destruct (IH H) as [x [Hx Hcl]].
      exists x. split; [right; exact Hx | exact Hcl].
Qed.

Theorem check_sound : forall pmin atoms cls cert, check pmin atoms cls cert = true ->
  forall p (sigma : N -> Z), (pmin <= p)%Z -> Forall (clause_sem atoms p sigma) cls -> False.
Proof.
  intros pmin atoms cls cert Hc p sigma Hp Hcls. revert Hc. unfold check.
  destruct (ends_empty cert) eqn:He; [|intros H; discriminate H].
  destruct (derive pmin atoms cls cert) as [s|] eqn:Hd; [|intros H; discriminate H].
  intros _.
  destruct (derive_sound pmin atoms cls cert s Hd p sigma Hp Hcls) as [_ Hf].
  destruct (ends_empty_in cert He) as [st [Hin Hcl]].
  rewrite Forall_forall in Hf. destruct (Hf st Hin) as [l [Hl _]].
  rewrite Hcl in Hl. exact Hl.
Qed.

(* Lemma clauses: the certificate stores, under id gid, a clause whose literals
   are all in goal (goal may have more literals); then goal holds. *)
Definition check_derives (pmin : Z) (atoms : list atom) (cls : list (list Z))
    (cert : list step) (gid : positive) (goal : list Z) : bool :=
  match derive pmin atoms cls cert with
  | Some s =>
      match PositiveMap.find gid s with
      | Some c => forallb (fun l => existsb (Z.eqb l) goal) c
      | None => false
      end
  | None => false
  end.

Theorem check_derives_sound : forall pmin atoms cls cert gid goal,
  check_derives pmin atoms cls cert gid goal = true ->
  forall p (sigma : N -> Z), (pmin <= p)%Z -> Forall (clause_sem atoms p sigma) cls ->
  clause_sem atoms p sigma goal.
Proof.
  intros pmin atoms cls cert gid goal Hc p sigma Hp Hcls. revert Hc. unfold check_derives.
  destruct (derive pmin atoms cls cert) as [s|] eqn:Hd; [|intros H; discriminate H].
  destruct (PositiveMap.find gid s) as [c|] eqn:Hg; [|intros H; discriminate H].
  intros Hsub.
  destruct (derive_sound pmin atoms cls cert s Hd p sigma Hp Hcls) as [Hs _].
  destruct (Hs gid c Hg) as [l [Hin Hl]].
  rewrite forallb_forall in Hsub. specialize (Hsub l Hin).
  apply existsb_exists in Hsub. destruct Hsub as [l' [Hl' Heq]].
  apply Z.eqb_eq in Heq. subst l'.
  exists l. split; [exact Hl' | exact Hl].
Qed.

(* ===================================================================== *)
(* 6. A small test.                                                       *)
(* ===================================================================== *)

Module E3DlTest.

(* Variables 0, 1, 2.  Atoms:
     1: x0 - x1 <= -1
     2: x2 - x1 <= 0
     3: x0 - x2 <= 3 - p
     4: x1 - x2 <= 7          (used only as a case split) *)
Definition t_atoms : list atom :=
  [ mkAtom 0 1 (-1) 0; mkAtom 2 1 0 0; mkAtom 0 2 3 (-1); mkAtom 1 2 7 0 ].

(* Original clauses 1..4:  -1,  4 \/ 2,  -4 \/ 2,  3. *)
Definition t_cls : list (list Z) := [ [-1]; [4; 2]; [-4; 2]; [3] ]%Z.

(* 5: the negations of 1, -3, -2 are x1 - x0 <= 0, x0 - x2 <= 3 - p,
      x2 - x1 <= 0, a cycle 1 -> 0 -> 2 -> 1 of weight 3 - p, negative for
      p >= 4 (D0 = 3, D1 = -1).
   6: clause 2 by case split on atom 4 (hints 2, 3).
   7: the empty clause: -1, 3, 2 by units, then clause 5 is false. *)
Definition t_cert : list step :=
  [ Theory 5 [1; -2; -3]%Z [1; -3; -2]%Z;
    Rup 6 [2]%Z [2; 3]%positive;
    Rup 7 []%Z [1; 4; 6; 5]%positive ].

Lemma t_check : check 4 t_atoms t_cls t_cert = true.
Proof. vm_compute. reflexivity. Qed.

Lemma t_refuted : forall p (sigma : N -> Z), (4 <= p)%Z ->
  Forall (clause_sem t_atoms p sigma) t_cls -> False.
Proof.
  intros p sigma Hp H. exact (check_sound 4 t_atoms t_cls t_cert t_check p sigma Hp H).
Qed.

(* Rejections: for pmin = 3 the cycle has weight 0 at p = 3; without hint 3 the
   step 6 finds no conflict; a cycle out of order does not close; a cycle literal
   missing from the clause. *)
Lemma t_reject_pmin : check 3 t_atoms t_cls t_cert = false.
Proof. vm_compute. reflexivity. Qed.

Lemma t_reject_hint :
  check 4 t_atoms t_cls
    [ Theory 5 [1; -2; -3]%Z [1; -3; -2]%Z;
      Rup 6 [2]%Z [2]%positive;
      Rup 7 []%Z [1; 4; 6; 5]%positive ] = false.
Proof. vm_compute. reflexivity. Qed.

Lemma t_reject_order :
  check 4 t_atoms t_cls
    [ Theory 5 [1; -2; -3]%Z [1; -2; -3]%Z;
      Rup 6 [2]%Z [2; 3]%positive;
      Rup 7 []%Z [1; 4; 6; 5]%positive ] = false.
Proof. vm_compute. reflexivity. Qed.

Lemma t_reject_member :
  check 4 t_atoms t_cls
    [ Theory 5 [1; -3]%Z [1; -3; -2]%Z;
      Rup 6 [2]%Z [2; 3]%positive;
      Rup 7 []%Z [1; 4; 6; 5]%positive ] = false.
Proof. vm_compute. reflexivity. Qed.

(* Tautologies: 4 \/ -4 is accepted with no hint; 9 \/ -9 is not, since there is
   no atom 9 (both literals are false). *)
Lemma t_tautology :
  check 4 t_atoms t_cls
    [ Theory 5 [1; -2; -3]%Z [1; -3; -2]%Z;
      Rup 6 [2]%Z [2; 3]%positive;
      Rup 8 [4; -4]%Z []%positive;
      Rup 7 []%Z [1; 4; 6; 5]%positive ] = true.
Proof. vm_compute. reflexivity. Qed.

Lemma t_reject_missing :
  check 4 t_atoms t_cls
    [ Theory 5 [1; -2; -3]%Z [1; -3; -2]%Z;
      Rup 6 [2]%Z [2; 3]%positive;
      Rup 8 [9; -9]%Z []%positive;
      Rup 7 []%Z [1; 4; 6; 5]%positive ] = false.
Proof. vm_compute. reflexivity. Qed.

(* A lemma clause: the first two steps store clause 2 under id 6, so the weaker
   clause 2 \/ 3 holds. *)
Lemma t_derives :
  check_derives 4 t_atoms t_cls
    [ Theory 5 [1; -2; -3]%Z [1; -3; -2]%Z; Rup 6 [2]%Z [2; 3]%positive ]
    6 [2; 3]%Z = true.
Proof. vm_compute. reflexivity. Qed.

Lemma t_lemma : forall p (sigma : N -> Z), (4 <= p)%Z ->
  Forall (clause_sem t_atoms p sigma) t_cls -> clause_sem t_atoms p sigma [2; 3]%Z.
Proof.
  intros p sigma Hp H. exact (check_derives_sound _ _ _ _ _ _ t_derives p sigma Hp H).
Qed.

End E3DlTest.

Print Assumptions check_derives_sound.

Print Assumptions check_sound.
