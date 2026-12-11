(* GenCheckBase.v's comparisons on operands near the canonical ones (README.md, question 1): the
   generic model against the shipped kernels at k = 4 (sum, difference, sum with a number,
   product, square) and k = 2 (sum), 5000 cases each. The result of each: the number of cases
   that disagree and the first seed that does. The first line counts the cases of the sum that
   take the fast path (`run` counts the cases where fast_path_add4 is false, that is where both
   tests pass). *)
From Stdlib Require Import ZArith List.
From UG Require Import GenCheckBase.
Time Eval vm_compute in run_near fast_path_add4 4 4 5000 11.
Time Eval vm_compute in run_near case_add4 4 4 5000 12.
Time Eval vm_compute in run_near case_sub4 4 4 5000 13.
Time Eval vm_compute in run_near_t case_add_num4 2 4 5000 14.
Time Eval vm_compute in run_near case_mul4 4 4 5000 15.
Time Eval vm_compute in run_near case_sqr4 2 4 5000 16.
Time Eval vm_compute in run_near case_add2 4 2 5000 17.
