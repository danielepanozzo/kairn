(* An accumulation network (Add44Net.v: gates TwoSum, Fast2Sum and rounded sum on a list of
   registers) as a straight-line program of Program.v, the form in which the generator prints a
   kernel for the theorems that relate the IEEE model to the real one (proofs/gen/IeeeModel.v,
   K_prog).

   The network is run here over any type T of values (grun), with the calls of TwoSum and Fast2Sum
   given as functions tsf and fsf and the rounded sum as add: over the real numbers these are
   Model.two_sum, Model.fast_two_sum and the rounded sum of Model.v, over the IEEE numbers those of
   IeeeModel.v. compile writes the program of a list of gates: a TwoSum is six instructions, a
   Fast2Sum three, a rounded sum one, in the order of the generated listings of two_sum,
   fast_two_sum and add. run_compile says, for any type of values, any functions tsf and fsf that
   compute TwoSum and Fast2Sum by these instructions, and any semantics of the instructions add and
   sub, that the program computes the inputs followed by the values of the gates in order (gvals),
   while the registers of the network end at the positions that compile returns.

   With this, a kernel generated as a chain of calls (Model.add_4_4, IeeeModel.add_4_4) is related
   to its generated program in two steps that Rocq checks: the chain of calls is the network run
   (the tactic net_link below, a symbolic run that names the results of each call), and the
   network's program is the generated one (compile gives the same list of instructions, by
   computation). *)
From Stdlib Require Import List Arith Lia.
From Kairn Require Import Program Add44Net.
Import ListNotations.

Fixpoint setl {A} (l : list A) (i : nat) (v : A) : list A :=
  match l, i with
  | [], _ => []
  | _ :: t, O => v :: t
  | h :: t, S k => h :: setl t k v
  end.

Lemma setl_length : forall A (l : list A) i v, length (setl l i v) = length l.
Proof. intros A l. induction l as [|h t IH]; intros [|k] v; simpl; auto. Qed.

Lemma nth_setl_same : forall A (l : list A) i v d, (i < length l)%nat -> nth i (setl l i v) d = v.
Proof.
intros A l. induction l as [|h t IH]; intros [|k] v d H; simpl in *; try lia; try reflexivity;
  try (apply IH; lia).
Qed.

Lemma nth_setl_other : forall A (l : list A) i k v d, i <> k -> nth k (setl l i v) d = nth k l d.
Proof.
intros A l. induction l as [|h t IH]; intros [|i] [|k] v d H; simpl; auto; try lia;
  try (apply IH; lia).
Qed.

(** * The network over any type *)

Section Generic.
Variable T : Type.
Variable d0 : T.
Variable add sub : T -> T -> T.
Variable tsf fsf : T -> T -> T * T.

(* The values of the instructions of a TwoSum and of a Fast2Sum, in order. *)
Definition ts_vals (a b : T) : list T :=
  let s := add a b in
  let bb := sub s a in
  let t0 := sub s bb in
  let t1 := sub a t0 in
  let t2 := sub b bb in
  let e := add t1 t2 in
  [s; bb; t0; t1; t2; e].

Definition fs_vals (a b : T) : list T :=
  let s := add a b in
  let z := sub s a in
  let e := sub b z in
  [s; z; e].

(* One gate on the registers r. A rounded sum PL i j leaves d0 in register j (Add44Net.v leaves 0
   there and counts the error apart). *)
Definition gstep (g : gate) (r : list T) : list T :=
  match g with
  | TS i j => let p := tsf (nth i r d0) (nth j r d0) in setl (setl r i (fst p)) j (snd p)
  | FS i j => let p := fsf (nth i r d0) (nth j r d0) in setl (setl r i (fst p)) j (snd p)
  | PL i j => setl (setl r i (add (nth i r d0) (nth j r d0))) j d0
  end.

Fixpoint grun (gs : list gate) (r : list T) : list T :=
  match gs with
  | [] => r
  | g :: t => grun t (gstep g r)
  end.

Lemma grun_cons : forall g gs r, grun (g :: gs) r = grun gs (gstep g r).
Proof. reflexivity. Qed.

(* The values of the instructions of one gate, and of all the gates, in order. *)
Definition gate_vals (g : gate) (r : list T) : list T :=
  match g with
  | TS i j => ts_vals (nth i r d0) (nth j r d0)
  | FS i j => fs_vals (nth i r d0) (nth j r d0)
  | PL i j => [add (nth i r d0) (nth j r d0)]
  end.

Fixpoint gvals (gs : list gate) (r : list T) : list T :=
  match gs with
  | [] => []
  | g :: t => gate_vals g r ++ gvals t (gstep g r)
  end.

(** * The program of a network *)

(* m: for each register, the position of its value, or None once a rounded sum has emptied it. *)
Definition gate_code (g : gate) (m : list (option nat)) (n : nat) :
    option (list instr * list (option nat)) :=
  match g with
  | TS i j =>
      match nth i m None, nth j m None with
      | Some a, Some b =>
          if Nat.eqb i j then None else
          Some ([Iadd a b; Isub n a; Isub n (n + 1); Isub a (n + 2); Isub b (n + 1);
                 Iadd (n + 3) (n + 4)],
                setl (setl m i (Some n)) j (Some (n + 5)))
      | _, _ => None
      end
  | FS i j =>
      match nth i m None, nth j m None with
      | Some a, Some b =>
          if Nat.eqb i j then None else
          Some ([Iadd a b; Isub n a; Isub b (n + 1)], setl (setl m i (Some n)) j (Some (n + 2)))
      | _, _ => None
      end
  | PL i j =>
      match nth i m None, nth j m None with
      | Some a, Some b =>
          if Nat.eqb i j then None else Some ([Iadd a b], setl (setl m i (Some n)) j None)
      | _, _ => None
      end
  end.

Fixpoint compile (gs : list gate) (m : list (option nat)) (n : nat) :
    option (list instr * list (option nat)) :=
  match gs with
  | [] => Some ([], m)
  | g :: t =>
      match gate_code g m n with
      | None => None
      | Some (c, m1) =>
          match compile t m1 (n + length c) with
          | None => None
          | Some (c', m2) => Some (c ++ c', m2)
          end
      end
  end.

(* The semantics of the instructions Iadd and Isub, and the calls computed by them. *)
Variable step : list T -> instr -> T.
Hypothesis step_add : forall e a b, step e (Iadd a b) = add (nth a e d0) (nth b e d0).
Hypothesis step_sub : forall e a b, step e (Isub a b) = sub (nth a e d0) (nth b e d0).
Hypothesis tsf_vals : forall a b, tsf a b = (nth 0 (ts_vals a b) d0, nth 5 (ts_vals a b) d0).
Hypothesis fsf_vals : forall a b, fsf a b = (nth 0 (fs_vals a b) d0, nth 2 (fs_vals a b) d0).

(* The registers are at their positions in the list of values e. *)
Definition at_pos (m : list (option nat)) (r e : list T) : Prop :=
  length m = length r /\
  forall i a, nth i m None = Some a -> (a < length e)%nat /\ nth a e d0 = nth i r d0.

Lemma nth_e : forall (e l : list T) k, (k < length e)%nat -> nth k (e ++ l) d0 = nth k e d0.
Proof. intros. now apply app_nth1. Qed.

Lemma nth_l : forall (e l : list T) k, nth (length e + k) (e ++ l) d0 = nth k l d0.
Proof. intros. rewrite app_nth2 by lia. f_equal. lia. Qed.

Lemma at_pos_app : forall m r e l, at_pos m r e -> at_pos m r (e ++ l).
Proof.
intros m r e l [Hl H]. split; [exact Hl|]. intros i a Ha. destruct (H i a Ha) as [Hlt E].
split. rewrite length_app. lia. rewrite nth_e by exact Hlt. exact E.
Qed.

Lemma at_pos_set : forall m r e i k v, (i < length r)%nat -> at_pos m r e ->
  (k < length e)%nat -> nth k e d0 = v -> at_pos (setl m i (Some k)) (setl r i v) e.
Proof.
intros m r e i k v Hi [Hl H] Hk Hv. split. now rewrite !setl_length.
intros i' a Ha. destruct (Nat.eq_dec i i') as [<-|Hne].
- rewrite nth_setl_same in Ha by lia. injection Ha as <-. split. exact Hk.
  rewrite nth_setl_same by lia. exact Hv.
- rewrite nth_setl_other in Ha by exact Hne. rewrite nth_setl_other by exact Hne. now apply H.
Qed.

Lemma at_pos_kill : forall m r e i v, (i < length r)%nat -> at_pos m r e ->
  at_pos (setl m i None) (setl r i v) e.
Proof.
intros m r e i v Hi [Hl H]. split. now rewrite !setl_length.
intros i' a Ha. destruct (Nat.eq_dec i i') as [<-|Hne].
- rewrite nth_setl_same in Ha by lia. discriminate.
- rewrite nth_setl_other in Ha by exact Hne. rewrite nth_setl_other by exact Hne. now apply H.
Qed.

Lemma nth_some_lt : forall (m : list (option nat)) i a, nth i m None = Some a -> (i < length m)%nat.
Proof.
intros m i a H. destruct (Nat.lt_ge_cases i (length m)) as [Hl|Hl]; [exact Hl|].
rewrite nth_overflow in H by exact Hl. discriminate.
Qed.

Lemma nth_l0 : forall (e l : list T), nth (length e) (e ++ l) d0 = nth 0 l d0.
Proof. intros. rewrite <- (Nat.add_0_r (length e)) at 1. apply nth_l. Qed.

(* Rewrites the reads of the values: an operand before the gate is read in e, one of the gate's
   own values (at length e + c) in the list that follows e. *)
Ltac reads e := repeat first [ rewrite (nth_l0 e) | rewrite (nth_l e) | rewrite (nth_e e) by lia ].

Lemma gate_code_sound : forall g m n c m1 r e,
  gate_code g m n = Some (c, m1) -> at_pos m r e -> length e = n ->
  Program.run step c e = e ++ gate_vals g r /\ at_pos m1 (gstep g r) (Program.run step c e).
Proof.
intros g m n c m1 r e Hc Hm Hn. pose proof Hm as [Hl Hp].
destruct g as [i j|i j|i j]; cbn [gate_code] in Hc;
  destruct (nth i m None) as [a|] eqn:Ea; try discriminate;
  destruct (nth j m None) as [b|] eqn:Eb; try discriminate;
  destruct (Nat.eqb_spec i j) as [|Hij]; try discriminate;
  injection Hc as <- <-;
  destruct (Hp i a Ea) as [Ha Va]; destruct (Hp j b Eb) as [Hb Vb];
  assert (Hi : (i < length r)%nat) by (rewrite <- Hl; eapply nth_some_lt; eauto);
  assert (Hj : (j < length r)%nat) by (rewrite <- Hl; eapply nth_some_lt; eauto);
  subst n.
- (* TwoSum: six values *)
  assert (R : Program.run step [Iadd a b; Isub (length e) a; Isub (length e) (length e + 1);
                        Isub a (length e + 2); Isub b (length e + 1);
                        Iadd (length e + 3) (length e + 4)] e
              = e ++ ts_vals (nth i r d0) (nth j r d0)).
  { cbn [Program.run]. rewrite <- ?app_assoc. cbn [app].
    rewrite ?step_add, ?step_sub. rewrite <- ?app_assoc. cbn [app].
    reads e. cbn [nth]. rewrite ?Va, ?Vb. reflexivity. }
  rewrite R. split; [reflexivity|]. cbn [gstep]. rewrite tsf_vals. cbn [fst snd].
  apply at_pos_set.
  + now rewrite setl_length.
  + apply at_pos_set; [exact Hi|now apply at_pos_app|rewrite length_app; cbn; lia|].
    now rewrite nth_l0.
  + rewrite length_app. cbn. lia.
  + now rewrite nth_l.
- (* Fast2Sum: three values *)
  assert (R : Program.run step [Iadd a b; Isub (length e) a; Isub b (length e + 1)] e
              = e ++ fs_vals (nth i r d0) (nth j r d0)).
  { cbn [Program.run]. rewrite <- ?app_assoc. cbn [app].
    rewrite ?step_add, ?step_sub. rewrite <- ?app_assoc. cbn [app].
    reads e. cbn [nth]. rewrite ?Va, ?Vb. reflexivity. }
  rewrite R. split; [reflexivity|]. cbn [gstep]. rewrite fsf_vals. cbn [fst snd].
  apply at_pos_set.
  + now rewrite setl_length.
  + apply at_pos_set; [exact Hi|now apply at_pos_app|rewrite length_app; cbn; lia|].
    now rewrite nth_l0.
  + rewrite length_app. cbn. lia.
  + now rewrite nth_l.
- (* rounded sum: one value *)
  cbn [Program.run gate_vals]. rewrite step_add, Va, Vb. split; [reflexivity|]. cbn [gstep].
  apply at_pos_kill. now rewrite setl_length.
  apply at_pos_set; [exact Hi|now apply at_pos_app|rewrite length_app; cbn; lia|].
  now rewrite nth_l0.
Qed.

Theorem run_compile : forall gs m n c m' r e,
  compile gs m n = Some (c, m') -> at_pos m r e -> length e = n ->
  Program.run step c e = e ++ gvals gs r /\ at_pos m' (grun gs r) (Program.run step c e).
Proof.
induction gs as [|g t IH]; intros m n c m' r e Hc Hm Hn.
- cbn [compile] in Hc. injection Hc as <- <-. cbn. rewrite app_nil_r. split; [reflexivity|exact Hm].
- cbn [compile] in Hc. destruct (gate_code g m n) as [[c1 m1]|] eqn:Hg; [|discriminate].
  destruct (compile t m1 (n + length c1)) as [[c2 m2]|] eqn:Ht; [|discriminate].
  injection Hc as <- <-.
  destruct (gate_code_sound g m n c1 m1 r e Hg Hm Hn) as [R1 P1].
  assert (Hlen : length (Program.run step c1 e) = n + length c1).
  { rewrite Program.run_length. lia. }
  destruct (IH m1 (n + length c1) c2 m2 (gstep g r) (Program.run step c1 e) Ht P1 Hlen) as [R2 P2].
  rewrite Program.run_app. split.
  + rewrite R2, R1. cbn [gvals]. now rewrite <- app_assoc.
  + exact P2.
Qed.

(* The value of register i at the end, read in the program's values. *)
Corollary run_compile_reg : forall gs m n c m' r e i a,
  compile gs m n = Some (c, m') -> at_pos m r e -> length e = n -> nth i m' None = Some a ->
  nth a (Program.run step c e) d0 = nth i (grun gs r) d0.
Proof.
intros gs m n c m' r e i a Hc Hm Hn Ha.
destruct (run_compile gs m n c m' r e Hc Hm Hn) as [_ [_ P]]. now apply P.
Qed.

End Generic.

Arguments gstep {T} d0 add tsf fsf g r.
Arguments grun {T} d0 add tsf fsf gs r.
Arguments gvals {T} d0 add sub tsf fsf gs r.
Arguments gate_vals {T} d0 add sub g r.
Arguments ts_vals {T} add sub a b.
Arguments fs_vals {T} add sub a b.

(* The symbolic run that relates a chain of calls of two_sum, fast_two_sum and rounded sums (the
   left-hand side) to grun (the right-hand side): the rounded sums of the chain are first written in
   place (they are each used once), then each gate is taken in turn; the call a TwoSum or Fast2Sum
   gate makes is named on both sides at once (destruct), so that no value is ever written out in
   terms of the inputs. *)
Ltac net_link :=
  cbv zeta;
  repeat lazymatch goal with
         | |- context [grun _ _ _ _ (PL _ _ :: _) _] =>
             rewrite grun_cons; cbn [gstep nth setl fst snd]
         | |- context [grun _ _ _ _ (_ :: _) _] =>
             rewrite grun_cons; cbn [gstep nth setl fst snd];
             lazymatch goal with
             | |- match ?C with pair _ _ => _ end = _ => destruct C; cbv beta iota
             end
         end.
