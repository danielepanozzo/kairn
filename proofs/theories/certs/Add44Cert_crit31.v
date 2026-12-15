(* The certificate of the goal crit31 of the sum add_4_4 (proofs/theories/Add44Top.v), written by
   experiments/expansion4/py/e3mkcert.py from the solver's certificate
   (experiments/expansion4/cpp/run_e3.sh). The string and the decoder are untrusted: cert_crit31
   is the list of steps that DlDecode.decode makes of the string, and the lemma checks it with
   DlCheck.check, proved sound, whatever that list is. Rocq's virtual machine runs the decoder
   and the checker in one computation (vm_cast_no_check), so that the proof holds the string
   and the decoder, and its assumptions list Rocq's primitive integers, strings and arrays
   beside the four axioms (the owner's decision of 2026-12-16: proofs/audit/audit.py, and
   docs/getting-started/guarantees.md). *)
From Stdlib Require Import ZArith List.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Kairn Require Import DlCheck AbsClauses AbsRefute DlDecode.

Definition data_crit31 : PrimString.string := "
0n>W_l6<Z@?>301DNnPXlNE7OmYkKf0>C[<OC=HZQfO0FGI2P7_Bli3NPLZWIL;dAaC;0@KI]^0FURNjA2?\30Qm<T56LU^H??PO
j9M2K]Z=RT7ThF>Ij=ekOi8;jU;9gl=fXSck057AGd8ZDR9?mIOaUlkghH]5_=:kG_fk7^P0S=2HkOXS;8LC0
"%pstring.

Definition cert_crit31 : list step := decode (intern base_cls (crit_goal 97 94)) data_crit31.

Lemma crit31_ok : exists c, refutes base_cls 2 (crit_goal 97 94) c = true.
Proof. exists cert_crit31. vm_cast_no_check (eq_refl true). Qed.
