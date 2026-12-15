(* The certificate of the goal crit5 of the sum add_4_4 (proofs/theories/Add44Top.v), written by
   experiments/expansion4/py/e3mkcert.py from the solver's certificate
   (experiments/expansion4/cpp/run_e3.sh). The string and the decoder are untrusted: cert_crit5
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

Definition data_crit5 : PrimString.string := "
0oOL?P\M@iocSKVhh;gX;BfTRY]9c4i_SV3G2YV:QXShJXlXJ[nYG5D>ROgdE96Q_LKH7ZWSL_Z?ZGmM3JD;_nIjY3I3]N@\W9Zl
c0KYbSK12@l^2B1nChoPj18^o[7D0lifH`aG4cKDT3F5\Aad5@6N30j0=T`8A1\_F28G^?@EiMF5LMcIROL77L:0lRYX0C5F@_M2
6683kdVL48a7^da?T3c`:]^<:IEPd2`F1kY;@[e78e1<XPm4Fj87UB1<FE4>Xe2INfLR]JF^A9He@5F;6f[Iol2_hoATb__m^6c<
8QiK9Lh;5nJHX;28A]]<hI4CE:nN]TJJ`0L5a0R>bkG\ViB79Y1[6_fhKNVlLJO80Z\l;:8Ck<MDRO\n4IB5GZS7]PYXe[klk5O7
HcM95nK79?D<hVEPfT9UY:m<DLYOZHlbWmZ\SX?`93Ohn7o@;2Im]YIEAZ4i14Xe^SSmXM4NjRm>8Yf6@0k_hjA3:lSkOKl[I\81
F9JQ=UC4ojM4l=5>13RIF[jXAi@KEPHGL]>o0dlGh?3PFok`93?miW2a[;U7`MR7I:RdGnbK3F4i]e\FPWc9mJ8LZ2Yja?P]Kgc1
Ch`9ZMT3EXj\6J6B@eZ?^86MmXd:1Q_QGVaVKE[QU?<HVVPgb?ZHNNhdF^\\=WMPVKWg7Y96^0]>8ch[CYOo82R2M>kUR_ZVQoDn
]Rk8aj_Vin3dIaV;Xm6TLm>```Y2O_cPOK7aXQRRJPl>2]e4`JNRfdcQ:W3:AAS2VPWVd\?17`<GAi<U;>:`mTkofb`VDI<R2\Qn
\_>DcS:TR^Zk?hI>i?f0A=NTh584OEWhdVS`?:ji0
"%pstring.

Definition cert_crit5 : list step := decode (intern base_cls (crit_goal 9 12)) data_crit5.

Lemma crit5_ok : exists c, refutes base_cls 2 (crit_goal 9 12) c = true.
Proof. exists cert_crit5. vm_cast_no_check (eq_refl true). Qed.
