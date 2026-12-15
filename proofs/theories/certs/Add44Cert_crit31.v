(* The certificate of the goal crit31 of the sum add_4_4 (proofs/theories/Add44Top.v), written by
   experiments/expansion4/py/e3mkcert.py from the solver's certificate
   (experiments/expansion4/cpp/run_e3.sh). The string is untrusted data: DlDecode.decode writes
   out from it, with the virtual machine, the certificate cert_crit31 (a plain list of steps),
   and the lemma checks that certificate with DlCheck.check, proved sound. The string and the
   decoder do not occur in the lemma's proof. *)
From Stdlib Require Import ZArith List.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Kairn Require Import DlCheck AbsClauses AbsRefute DlDecode.

Definition data_crit31 : PrimString.string := "
0n>W_l6<Z@?>301DNnPXlNE7OmYkKf0>C[<OC=HZQfO0FGI2P7_Bli3NPLZWIL;dAaC;0@KI]^0FURNjA2?\30Qm<T56LU^H??PO
j9M2K]Z=RT7ThF>Ij=ekOi8;jU;9gl=fXSck057AGd8ZDR9?mIOaUlkghH]5_=:kG_fk7^P0S=2HkOXS;8LC0
"%pstring.

Definition cert_crit31 : list (list step) :=
  Eval vm_compute in chunks 400 (decode (intern base_cls (crit_goal 97 94)) data_crit31).

Lemma crit31_ok : exists c, refutes base_cls 2 (crit_goal 97 94) c = true.
Proof. exists (concat cert_crit31). vm_cast_no_check (eq_refl true). Qed.
