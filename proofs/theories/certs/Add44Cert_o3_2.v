(* The certificate of the goal o3_2 of the sum add_4_4 (proofs/theories/Add44Top.v), written by
   experiments/expansion4/py/e3mkcert.py from the solver's certificate
   (experiments/expansion4/cpp/run_e3.sh). The string and the decoder are untrusted: cert_o3_2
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

Definition data_o3_2 : PrimString.string := "
0m:O_aeBY0n=RYhDlbP>EYVAoUim0h?acF5jOfaEfH`=[Xn=C^0KHABGh32jiXMVV;[bN8>Eic26k_Gcn[[knJnTb\GhiBQhH<K;
of2hTVm>bL[VQAJMIOYQcdFIH3UoHgf_ZT4IV
"%pstring.

Definition cert_o3_2 : list step := decode (intern base_cls (o3_goal 99 100)) data_o3_2.

Lemma o3_2_ok : exists c, refutes base_cls 2 (o3_goal 99 100) c = true.
Proof. exists cert_o3_2. vm_cast_no_check (eq_refl true). Qed.
