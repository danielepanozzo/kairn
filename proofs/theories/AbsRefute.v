(* Part of the proof of the four-limb sum add_4_4 (Add44.v), from step E3 of experiments/expansion4
   (README.md, where the method is described).

   A goal refuted by a certificate: the checker of DlCheck.v accepts the certificate for the clauses cs
   followed by the goal's clauses gs (all numbered by AbsClauses.intern). The checked instances
   (certs/Add44Cert_NAME.v, by the virtual machine) are stated through the definition refutes, so that using
   them elsewhere matches its arguments and never makes Rocq unfold the computation again. *)
From Stdlib Require Import ZArith List.
From Kairn Require Import DlCheck AbsClauses AbsSem.
Import ListNotations.

Definition refutes (cs : list rclause) (pmin : Z) (gs : list rclause) (cert : list step) : bool :=
  let (atoms, cls) := intern cs gs in check pmin atoms cls cert.

(* every attribute assignment, at every precision p >= pmin, that satisfies the clauses cs falsifies
   some clause of the goal gs *)
Theorem refutes_sound : forall cs pmin gs cert p sigma, refutes cs pmin gs cert = true ->
  (pmin <= p)%Z -> Forall (csem p sigma) cs -> ~ Forall (csem p sigma) gs.
Proof.
intros cs pmin gs cert p sigma H. exact (check_intern_sound pmin cs gs cert p sigma H).
Qed.
