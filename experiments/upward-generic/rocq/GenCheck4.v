(* GenCheckBase.v's comparisons of the sums on operands drawn limb by limb (README.md,
   question 1): the generic model against the shipped kernels at k = 4 (sum, difference, sum with
   a number) and k = 2 (sum), 20000 cases each. The result of each: the number of cases that
   disagree and the first seed that does (GenCheckShow.v prints that case). *)
From Stdlib Require Import ZArith List.
From UG Require Import GenCheckBase.
Time Eval vm_compute in run case_add4 16 20000 1 0 None.
Time Eval vm_compute in run case_sub4 16 20000 2 0 None.
Time Eval vm_compute in run case_add_num4 9 20000 3 0 None.
Time Eval vm_compute in run case_add2 8 20000 4 0 None.
