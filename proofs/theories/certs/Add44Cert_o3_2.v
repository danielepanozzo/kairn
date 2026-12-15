(* The certificate of the goal o3_2 of the sum add_4_4 (proofs/theories/Add44Top.v), written by
   experiments/expansion4/py/e3mkcert.py from the solver's certificate
   (experiments/expansion4/cpp/run_e3.sh). The string is untrusted data: DlDecode.decode writes
   out from it, with the virtual machine, the certificate cert_o3_2 (a plain list of steps),
   and the lemma checks that certificate with DlCheck.check, proved sound. The string and the
   decoder do not occur in the lemma's proof. *)
From Stdlib Require Import ZArith List.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Kairn Require Import DlCheck AbsClauses AbsRefute DlDecode.

Definition data_o3_2 : PrimString.string := "
0m:O_aeBY0n=RYhDlbP>EYVAoUim0h?acF5jOfaEfH`=[Xn=C^0KHABGh32jiXMVV;[bN8>Eic26k_Gcn[[knJnTb\GhiBQhH<K;
of2hTVm>bL[VQAJMIOYQcdFIH3UoHgf_ZT4IV
"%pstring.

Definition cert_o3_2 : list (list step) :=
  Eval vm_compute in chunks 400 (decode (intern base_cls (o3_goal 99 100)) data_o3_2).

Lemma o3_2_ok : exists c, refutes base_cls 2 (o3_goal 99 100) c = true.
Proof. exists (concat cert_o3_2). vm_cast_no_check (eq_refl true). Qed.
