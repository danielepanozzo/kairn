(* The axioms each theorem of the probe depends on (experiments/upward-generic/README.md). The sum,
   the difference, the sum with a number, the product lane, the product, the square and the
   product by a number, for every k: the axioms of the real numbers only, as the library's own
   audit allows (proofs/audit/allowed_axioms.txt). No Admitted is left in the probe. *)
From UG Require GenSumKernel GenSumNum GenMul GenMulKernel.

Print Assumptions GenSumKernel.upward_add_k_correct.
Print Assumptions GenSumKernel.upward_sub_k_correct.
Print Assumptions GenSumNum.upward_add_num_k_correct.
Print Assumptions GenMul.product_lane_ok.
Print Assumptions GenMulKernel.upward_mul_k_correct.
Print Assumptions GenMulKernel.upward_sqr_k_correct.
Print Assumptions GenMulKernel.upward_mul_num_k_correct.
