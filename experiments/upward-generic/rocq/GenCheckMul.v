(* GenCheckBase.v's comparisons of the products at k = 4: the generic upward_mul_k and
   upward_sqr_k (UpwardKModel.v) against the shipped upward_mul_4 and upward_sqr_4
   (proofs/gen/Upward4Model.v), on 5000 pseudo-random operands each. The result: the number of
   cases that disagree and the first seed that does (README.md, question 1). *)
From Stdlib Require Import ZArith List.
From UG Require Import GenCheckBase.
Time Eval vm_compute in run case_mul4 16 5000 5 0 None.
Time Eval vm_compute in run case_sqr4 8 5000 6 0 None.
