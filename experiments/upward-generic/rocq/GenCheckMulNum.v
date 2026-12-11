(* GenCheckBase.v's comparison of the product by a number at k = 4: the generic upward_mul_num_k
   (UpwardKModel.v, computing on +0 limbs) against the shipped upward_mul_num_4
   (proofs/gen/Upward4Model.v, the zero limbs folded), on 5000 operands drawn limb by limb and 5000
   near-canonical states, a number t drawn on its own. The result: the number of cases that
   disagree and the first seed that does (README.md, question 1). *)
From Stdlib Require Import ZArith List.
From UG Require Import GenCheckBase.
Time Eval vm_compute in run case_mul_num4 9 5000 7 0 None.
Time Eval vm_compute in run_near_t case_mul_num4 2 4 5000 18.
