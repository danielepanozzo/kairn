(* The negative control of the one exception of the assumption check: the built-in primitives that
   the certificates of the four-limb sum use (63-bit integers, strings, arrays), allowed only to the
   theorems that audit/audit.py names in CERTIFICATE_THEOREMS (the owner's decision of 2026-12-16).
   Three theorems, the first two listed there for this file, the third not:
   - listed_primitives_only depends on two of those primitives and on nothing else: accepted;
   - listed_extra_axiom depends on the same two and on an axiom that is not allowed: rejected;
   - unlisted_primitive depends on the same two primitives only, but is not listed: rejected.
   The Makefile (audit-primitives) expects exactly these three verdicts, so that each rejection is
   for its one difference with the accepted theorem: the axiom, then the list. This file is not
   part of the library. *)
From Corelib Require PrimInt63.

Axiom not_allowed : True.

Theorem listed_primitives_only : forall x : PrimInt63.int, PrimInt63.add x x = PrimInt63.add x x.
Proof. reflexivity. Qed.

Theorem listed_extra_axiom :
  (forall x : PrimInt63.int, PrimInt63.add x x = PrimInt63.add x x) /\ True.
Proof. split. reflexivity. exact not_allowed. Qed.

Theorem unlisted_primitive : forall x : PrimInt63.int, PrimInt63.add x x = PrimInt63.add x x.
Proof. reflexivity. Qed.

Print Assumptions listed_primitives_only.
Print Assumptions listed_extra_axiom.
Print Assumptions unlisted_primitive.
