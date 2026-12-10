(* The axioms each theorem of the probe depends on (experiments/upward-generic/README.md, "The
   Admitted"). The sum and the difference for every k: the axioms of the real numbers only, as
   the library's own audit allows (proofs/audit/allowed_axioms.txt). The product lane: its own
   Admitted, by design. *)
From UG Require GenSumKernel GenSumNum GenMul.

Print Assumptions GenSumKernel.upward_add_k_correct.
Print Assumptions GenSumKernel.upward_sub_k_correct.
Print Assumptions GenSumNum.upward_add_num_k_correct.
Print Assumptions GenMul.product_lane_ok.
