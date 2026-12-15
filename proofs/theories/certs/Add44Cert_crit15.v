(* The certificate of the goal crit15 of the sum add_4_4 (proofs/theories/Add44Top.v), written by
   experiments/expansion4/py/e3mkcert.py from the solver's certificate
   (experiments/expansion4/cpp/run_e3.sh). The string and the decoder are untrusted: cert_crit15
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

Definition data_crit15 : PrimString.string := "
0oTBAhI`?8IW<cI\EdKDU[GanM7QCNf88ecdXkHXOQ];fT^g13<:C6F=A[L2bCh<MA`1a5Fge03>Sk?MOoieV5lZXb;\nB=iPMkI
BQ29C8]<GXVCBLSNnK13``mWa==Ta;TAUnNNZM?aFdg90?>h\g`?`m8D29C\`gJdA@\YlD3E9:P]o8f3mTO\5ZLYG60<Im]ZV5>K
9fX:>;alTOOV^\WI[iDjUUKl:G4O@ENNmbem9=[?B`45H?oO:;DH]VS6bOQLjYf@lG[ae\<j>bQ0HZC335nif^Hab]Gjd<H>]Cij
S1N1\R2AkA]BO\jjODom^4>I9nE^H1?nSL?;kaYbUH[^:KF2e3F5m7UDJ>O@7MNLhOL;ekiATCMbTj>n\]7Eo:f>nn3R?9X9RS7K
_3bSAnKEFX9M1fUZ[:;_X:6F@T[Lo_BIGlG4<Y1L1HUG7Rbc3iCeX8JE2\bX[Oc@mf2B>MJEAF5cfo4WTgK@GY5iB8`oRAAg;PVG
m<JhX9Ao15]N5CG7<ITbV2aGG>4[HD=@>=UbjU>SFi^STFQR]85lZZVJ:KP>Bfda]YJ]bbnVQ^2j>b381^oj4ABei9ANP8Fok;HX
alll]\]OF8ER]gOS>nVlZP6?lVgP88gI0b<Xf`7Q`64hV_b7^^DSfS=:L;NfnndenbnCZMAe@J::ZQ7=6NgMaN9[:akT^C@m<0LK
Z>YGe95[\9gYEGmMY=X2dbCGJ\SkVj;hCgecA=?<\D1j5j^<Z:T0<?FhHW_N>e6oTZo_Yh9:3`C4V_WNSYjj\acQP0Bdji1B]\G<
_;Dh_LThh?]21HJA3]9kGN\>LV;?>GBS]e]^oQfZj7D9[_XI5E@N<6B1`Xk3o<][UZCYQk5Ba<CUh0^b?hN]Kcg`?Y@hnaZ:E^DE
G>GahL==I[AVTGcAgd:31L<]Q[2U0HGC>jEc3YZQh2GKEKfQFM5RXNMC5QMK^_k2YP8]NkI8EbZJ3jCDnmmhPLMBe=^L4f7Pn5VG
FfMJF0Zjk539;oOhcLkXi7CVcA^io7CNEJXHQ8Jj`J_Zbf6GJmM?37KIK4Y]_COYJ0enAGRYST:oNPK9=<C6c^\;QXCU9WeR\4eE
Kad9gY;<>66>m>o5K:6R]Rm00
"%pstring.

Definition cert_crit15 : list step := decode (intern base_cls (crit_goal 43 34)) data_crit15.

Lemma crit15_ok : exists c, refutes base_cls 2 (crit_goal 43 34) c = true.
Proof. exists cert_crit15. vm_cast_no_check (eq_refl true). Qed.
