(* The certificate of the goal crit10 of the sum add_4_4 (proofs/theories/Add44Top.v), written by
   experiments/expansion4/py/e3mkcert.py from the solver's certificate
   (experiments/expansion4/cpp/run_e3.sh). The string and the decoder are untrusted: cert_crit10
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

Definition data_crit10 : PrimString.string := "
0oi9HdHkCBO0^DBOGYV;Y][1IY>EQER]X0_7BoNWHUHZh7Ano67JU5d@OgY8OY=<d;AVhLfWQMa4W=SOc\Z1V4Te2ULQ=mWM\1VA
T2b?B3We@m1k0`X0U<6ZeAe^9E=b?:I:B=X9k8iSQBo=Hg1W<NO4[5<?Gf`PEYn[n814?8MFGQe3Naj1cB=LkNE:BF^4YD7C[hCl
VXln1LKc0B\mPjZhdGN_[ajHT3g=Mb\MVafN:[d`CUbL;2hG0C]Nm;OdC>9HNcIdGZY4h:]A9?PbjCUZXooXaORLUkZfZeDnT1O6
0]cKn=TI8CD0a0Ba<S:gaJ638m>@Xh8g>2gRIUd1JgU:OZ;he3I[Y4LCIPR511hB2mRW\CE]J1TZGO3eg0:VX;^MJ1>l7Sn4LThD
n4k0FR`\Z`1SE<S:J0S1lX@Y8AP@CnmlfB_LDYbV6^aemCQZJ1IUEncA=3nhIZ7TME`LFHm^JS@[`85nCh<]H?:h:dBbNIc<?9ZG
00Dk=`aE6lcJT[IceFS;CPX8YCIS2=5:Ud@65fa>o<@GQYWLm1:k5UV0gfE2bgg8O`LJD:@nonKRm7bPGN66ZonJ]Z\V]P`dX2YJ
A@0TJSIn8h<_kHCO^:\S^O7iC[l5RCFN4];KDedO]T@k81gmKLI8gNjUEFTFilV_IGP<<md?2mFL_e9oFSMRVhd=b`dU_ZQJZHi\
817^5OE`M>2gb_YDV_M[Q]<<_6>T[>IYV3We>H@IaJEf0<`@hHX:f<GgB8TcGm^A?\>_J\GGIN=W]DEBmOBT:l\4W58h\:c\DmAD
ecEFAe>95Ab9@`RMU3I3jQmEWlm9_=C11S5egF<:2j`EL:N?f3MBN8@OI9640i:>Rj]E8RaBJDA3[;`VabG;h?V09?fAQhA[h2eZ
oF[M3bLTMKm`hmBemVXbc=2`\4CgG;Q>Kj5m93Dbi0ofcbWY3UmNSDafNFjHBA=76NR5KCZ6;:LVDJOWK;iS0Y3@[JdnhRab=<>9
Ef\L;66;iid_XPHH[?Y`H@Ya;R^VkH0[4QamJQmFVP05H>DL:=[OJfZck1aX>2UlGN@0oRmHkIXU^jCE]:?Jg16_b9KL`S;RMDC<
BOP\Q@`Uh4<FN]nEkB_]h[AMdM?@nOhV9K2jh]WV]n_?4bkdZNGC2E>VU3=F6Nh>U^jB4>gKObEYXmMSi5Aak\A08jQ1i1HT7_[e
F7`LfeB4;H@;KFe4AecR2U0giRSCW:ddR<`;5nMV@:EhhIC`gF\jC8?W_KYl]Z;Scai[bHUfLfKh7VGSGgoLiL9Z;R8dh>flT]G1
;N@7oE?R<=`GY]\5^ROHclY_XBUGd:FD4`[0nWkC[N1]YDdl72I]DKfcGP39m]?YQQm;Ecfg\chLU;Zh\[@\m04O^9gkHj`LF6EV
hf6AI<ZSb\1INCYiKTbk2<1k@kfcbRU?PFddgWBj\caLENiC[:W_0BoM\QMd1]`h3GM@G7938GFiaIj=Pi`l[R0B\lV3b3e_gheU
BXiF`[_ghc4OW@<<EejCa5DnOKM4V:1bRLk7bgAM>M8LEdk7N[AeME9lUUCCCb2a2kbXS8=i3;F_mglM71?if>WIb>`26JYf613J
m59a?iILh9fS<cOn;eWSCbF_VF`Be[a6lXhoEV^=cJF?PYS3HBACAEjjR4[0IB[V@=U^6QRCiV0lJD_XFlIgO8ViWEkmP7mB2DeI
BKBIP\>`DPFVoehHZd0__EclYP;9KhPIKeBSjGOjCLS9D;==IXAPh5j6ff2ml5[GGDDo?jK>jY:74OcY2`Cl8;jSaGkc6MEJi8KN
NUa\7<?^N<Vm3T8ITQl_dkf\4<M?KNcoB3L[AJl1G>b2MM0\A^:TS:bbQfm:g?_JP`P\bombUIi9082W5ojYfKI=X=`UFnFebLVG
;nK1VlH2RKHgh=_d2kM>9T9laZ6H2ONDW5Aa1bhj]h`ZKN>kK[X=VJ9eYJ71I8R[7RADgocgMS2D7ja=3BL63?aCMQPU\B[GT5VL
0J\SeIQ6Cm3<:R9QPc\FTl50O>5AVZo?FkWDBd\6U5IE^m^Q^BB`aEQRMS:\TD]9TbO1Co1ge?gEjnfcjV;N::U1[e6D?WLK5jZK
aH_iQ4CFc;0WCGgIgAjMA1eMBe[iR^h>RLOhLTY0aXkXQM74oJWAlc_5BmO8FYWi<G7@JiG4\G7A]n=g`@4BAZikMST]7mLM1EY7
K_W[YRm0=io8c=MK`fVjN1ACnX:XZm9IVWZR46OFIE\SiGl]mmlm1k]g2EWiKhc0CN8KE6Y]F9W6Em=`<FY1aTfZYKR6belDgJh9
1d<laA5UEm[fJ4<>FCY;k]6ei:SOVfE1HcF<ZP`jnITG2m\Vl=G;K]eJXDOSH[OT5BjhX@=eA^nh@NaEZ[OOHDS<eE[GkWB4b=OV
aL4J9[j;9H4=1d\J@d_TVnnQeeB;gi6nAHF>aDP^mjNgfD1:;PKS7Z;b0bm[?d5<\b>cJUVDR[6maYbE1k\fEc`SdLO:4RMQ7IN=
UFojH=L_@jH[eRA<[@m@9SJ\UXi^^K8ab:3J4ZmDMFEC==UUUFaS7iCNhWKI0@LDF3o:<2n\g>34Y>d]:8I=_`48m51GABVDc7>E
81amiT58dNLRAJdJ[Rf]\=DQCJ0U`PX2Dc[E`Eo<]>hPCFbFMIV\g8Of\ZU?@S[Km[gPIESPn_DEN?Ei@KCQAhM?PY`enHcUf3_2
EDFDdAZ=ZiV3XiXmh41Pe3?S4PCEHCUQSbgghCHHQX;A[P[R8IXaHahfldCY`1>0[o`cSJRU0bi9_AB6GN\CE3gUAOa6^T<jgKaU
`6olX6cB9?dkFHB:Me6o2dM6ak06Vm>WGH:TAcV\E2LRJV2W:bcDB>d4HhFFXMg6;BfB9`Tgb\5Zef?YOURH\\BX``<kW7fT4f5=
M6kF\Y=:;ikL\kPaEc]7ggF?9N=2>bbT?J1IA5haYhS;YE>7NQh[4]9Gak>6;KRm7J[_[g7UC1WoEGbFUedmNJGei@A;[f^UPH]A
3YgfnVDkdkiSVfEeeS_k4N]M2BKcTEg1U8]FAHO9_O;n`UNImaCW?0C]h:la8V`I<]3[<3W`1^ZYD\eCPlEN45AcRAaCd]71b_hM
LHDC>1IMD@ngNnHBX15b:8QOPBP`nPoCHQL^I@EAOA@^;Ze^]]Q;j[`@dRP;hJ__;4e[g8RhkmMbb`oSR1g:8SdHflaGANQ:9OR5
d865YWC6HWV6dTV^SP7O<l:=8]UC83^kKcIC=C=;GHV\_6QhA^GAf5kFE0PBUP=:3=JPUTEQ:HmfIeoE>SMkCn^K:QKKPb3;H?=P
34GRPCDCAeDULdGS?kVAYe@A504R_=cBh@LT^i2\T;Z23i:2gJ@b@kY[cDPCZ>9OQJng6aGWY_JS:9P]dfbXn18_CBOLSb3nnEU:
=EfLLeFl1=[CI_YnH?nn67[dVlDdOZF^fcXbSUN\5;YFWJh=ZW^7agfSd?97f@JU]ChSl@fe:c2;WU=cg`>4QXoJC`Bg6mNjCmEI
2@9Nn:jZnLKimo0D9fTlnD58c03YUN]?lNXe3:nTEKYE1XiASAUN]GehAX6@PU;[<<QRY\ZVK?aOV_H[YlS7V>VCGh`4]8`N6<bH
fQhdfeLgkQa67;WdQ21[G_I8e@FgbCQ<9U?S^fa]2kJ0_i8D<L8SO^Y`:F6P@1W]l@Thi46g:OO2Jheof2g>:F8iM=<\0:<3`0H:
eM]YfFnDKF>B=8^:cXnKPVNV8]Q834@OEW^70OMLTDULMUHU=2GKZ9F_=CRd\8Cf>>278?KD]J73f6U=PO_IZH=cbS=3QafNHQ_o
KNn4\RnPhAYH@LQAHZGM:AaU`5AJmaXo]RS_b>hKH]a:kE84ZFKP9?cYo7P44@@aH5mZXjkCH5KimaPh>aiUg53LUo2S\]\Wk`4C
Xof7Ya2KT^Tj>EXGg<YCDNg?_K>6?\k^^O5OP\YQWWiYViQPUc3[PEB\=`5ngU1`:GaQ9JBdHQ9C\31bFL>i0^Q9ZNOl2n<::U<]
0M2VIV85bjA=E4P`<]bX^n=@[kUQ2I6mV_7BP7]@CIO9UfLR]8if5MM;9j8jYamBlaUjFS^:k;;IB6@C]9aSe\ZLB6jgaCJhZN[8
k7YPiQDj6h>WA;gBi<64L?c_o\fHGoNdNAF@K_XR`fRWR>U>W`K_ODlTG[UFDRfMjDTS;CUiC]VdC9I:idhB^5?:Y76A;NeOLna5
IGQ`=mG@:LdNHN80aVYB@18oTBbX;J[OXVhcmPWfJ3L3NkIijSeH5bH]0XVG`=VPRg<b;ZHAi15F4B<O7o3;bc<nVii05lK9M0Gb
:Yanc5cH:mcAVFEb?3ZY:lh0P48LN^nKkASL7_m<OPR0Tg^E4]g`\\dEGOTC?46dH5XFY@Eba@@Nj<kBfj[Gb5\jRVo3k43cCb9e
8800G1XXPS3g_o3OEDf42eY40n>:`ia7kVYEQMUi@j4MKXeL0ReW0bR1>JdK1BL7D@V\YkJ>AecdHh_\nQk:GSb7EEBWTIcchfF;
Bd;^Q\eoT@QFjT?RaTTj2T[Y;G_b=F9IY5caQejUZYCATRXM?gaNL<=Y`jG_ZSd5jP7QT0E9\<GiG;RSY^THkCXU8[g?\[3a0K`E
I\9>M6?>]@YI]KRJ@32A]@GPLf^;NDodH=1FRHL7hX@TPPT1I=Sn<NLbQh7nS2^^ESU852@0Xf3L5lgEQUnCU_BF;IhWLhBIKHTP
\`AkM`bc6l]C9CaYZmohgQ]B>\@oLjG=@F_WH\eYFDO;7<lnF4Yaf:P@^mPjBi??OcD]a;89d2NULcao8hN0Jm6]mggO>^6hK=Ke
8ohjLCoY7QU364N31aXRW;i^=:8H`<V00MNWC5j`N?IIDc9QU?TjUB78Gl4;9gN]JL>1^X^OCUT211IOgG>d8\YP_lS4iobXK_R`
TMDSo;X@faSU9DbbNXIbMfdBXmXdD^`PDjB]MT????15h:R]@eH;IHiWYMX148L:BHEQ93l@YfYT@4iHHHE;Oj>T@Z<m=<nL^>h8
bV=1`2Z7a`YDWR3eG<XK[]`6K2:G0>>^^A\G0T3JLiN60djY44[:?U^?K4d?\EKZ_;X?ChNX6JW;o0YkSSKf4=RZM[022eedF9kC
h@W288;JjCk_\BW5U;]`EDKX<`^6h>:CgU4]5ee]5TODU`h93eD7QLOo>24GAH5F:T4@M[AM;9A\iNVmCT46f^Y<Bb893HXEm4eP
HU;>nFcGREka6PZ]=@`K]CfXQh6\^GCj;;Qc1_ER779[83n1b;3d_\K`P]hTVPUaP7Y2[iH=_1cn^5QMF@l_I7PU1MkCD\ni<WkS
8CA<>8lC]Te_C<Z7`1>30E4L2W6A;B?5DhiE\2Mc1md`HJPm5IMG3_n3HGLnW:aY[7QH7CHojla:oh[]JbXT\Gjl`Y6CfEY>NNSH
?h\e^e\OeNNTC_fGNdT<E=C?K1cCjjg4efJWgQ71D4YKN8i3cXjG1Cga7Fb7^P@^Al5dG1Cmo5GWU9;T4f3aY:S3W7WU^Hn<HSOQ
iOj;1kNb2`Y0
"%pstring.

Definition cert_crit10 : list step := decode (intern base_cls (crit_goal 22 27)) data_crit10.

Lemma crit10_ok : exists c, refutes base_cls 2 (crit_goal 22 27) c = true.
Proof. exists cert_crit10. vm_cast_no_check (eq_refl true). Qed.
