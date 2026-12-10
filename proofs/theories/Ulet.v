(* ulet: a let that the kernel's conversion does not inline. Written by hand; the generated model of
   the four-limb round-up interval (proofs/gen/Upward4Model.v) writes each statement of a listing
   as ulet e (fun x => ...) where the other models write let x := e in ...

   ulet a f is f a, by definition (ulet_let: it is the let x := a in f x, by reflexivity), so the
   model means what the let would. Why it is there: Rocq's kernel compares two terms by reducing
   them to weak head normal form, and that reduction substitutes every let (zeta), so a long chain
   of lets is compared with every bound value inlined, and with no sharing: the inlined outputs of
   the four-limb listings reach 10^14 to 10^15 nodes, out of reach (measured: a proof that walks the
   let-chain of upward_add_4 one statement at a time costs more at each step than the chain inlined
   so far). The weak head normal form stops at a constant, so a chain of ulet is compared as it is
   written: the same walk over the 477 statements of upward_add_4 written with ulet is checked by
   the kernel in about 8 s, after about 25 s of tactics, on an AMD EPYC 7452
   (docs/developer/design/upward-k.md, "Linking each size to the generic definitions").

   ulet_peel takes the first statement off a chain: it becomes a variable x with its equation
   x = a, and the rest of the chain is f x. UletWalk.v walks a whole chain this way. *)

Definition ulet {A B : Type} (a : A) (f : A -> B) : B := f a.

Lemma ulet_let : forall (A B : Type) (a : A) (f : A -> B), ulet a f = (let x := a in f x).
Proof. reflexivity. Qed.

(* A property of the chain, from the property of the rest for the named value. *)
Lemma ulet_peel :
  forall (A B : Type) (a : A) (f : A -> B) (P : B -> Prop),
  (forall x : A, x = a -> P (f x)) -> P (ulet a f).
Proof. intros A B a f P H. exact (H a eq_refl). Qed.
