(* The negation of the round-up interval of k limbs, in the IEEE model, for EVERY k
   (docs/developer/design/upward-k.md, "Every number of limbs"): UpwardKModel.upward_neg_k
   exchanges the two lanes, which is exact (IeeeUpward4Exact.k_neg_facts, a lemma over lists of
   any length). The theorem is the generated statement upward_neg_k_spec
   (proofs/gen/UpwardKStatements.v). *)
From Stdlib Require Import Reals ZArith List Lia.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeUpwardVocabulary.
From Kairn Require Import IeeeUpwardVocabularyK.
From Kairn.Gen Require UpwardKModel.
From Kairn.Gen Require Import UpwardKStatements.
From Kairn Require IeeeUpward4Exact.
Import ListNotations.

Theorem upward_neg_k_correct : upward_neg_k_spec.
Proof.
intros prec emax Hp He k XU XN Hk LXU LXN CX.
unfold UpwardKModel.upward_neg_k. cbv beta iota zeta.
destruct XU as [|xu xus]; [cbn in LXU; lia|]. destruct XN as [|xn xns]; [cbn in LXN; lia|].
split; [exact LXN|]. split; [exact LXU|].
exact (IeeeUpward4Exact.k_neg_facts prec emax xu xn xus xns CX).
Qed.
