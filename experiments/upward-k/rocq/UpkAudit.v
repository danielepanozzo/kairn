(* The probe's audit: the axioms each main theorem rests on. Every list printed must be a
   subset of proofs/audit/allowed_axioms.txt (the classical reals of the standard library,
   functional extensionality, excluded middle). Run by `sh build.sh audit`. *)
From Upk Require Import UpkDefs UpkSum UpkInvariant UpkPasses UpkBall UpkInstances UpkUnrolled.

Print Assumptions UpkSum.add_k_upper.
Print Assumptions UpkSum.add_k_length.
Print Assumptions UpkSum.add_k_format.
Print Assumptions UpkSum.add_k_tail_nonpos.
Print Assumptions UpkSum.add_k_last.
Print Assumptions UpkSum.gadd_correct.

Print Assumptions UpkInvariant.canonical_strong.
Print Assumptions UpkInvariant.head_round.
Print Assumptions UpkInvariant.head_nonpos_iff.
Print Assumptions UpkInvariant.truncate.
Print Assumptions UpkInvariant.canonical_unique.
Print Assumptions UpkInvariant.lexlt_iff.
Print Assumptions UpkInvariant.lexmax_value.

Print Assumptions UpkPasses.vsum_canon.
Print Assumptions UpkPasses.carry_chain.
Print Assumptions UpkPasses.pass_step.
Print Assumptions UpkPasses.passes_suffice.
Print Assumptions UpkPasses.safe_from_P.
Print Assumptions UpkPasses.gadd_from_P.
Print Assumptions UpkPasses.tsn_exact.
Print Assumptions UpkPasses.heads_np.
Print Assumptions UpkPasses.levels_exact.

Print Assumptions UpkBall.ball_add_contains.
Print Assumptions UpkBall.ball_add_cheap_contains.
Print Assumptions UpkBall.ball_gadd.
Print Assumptions UpkBall.ball_add_A2.

Print Assumptions UpkInstances.add_k_2_is_add_r.
Print Assumptions UpkInstances.add_r_from_generic.
Print Assumptions UpkInstances.guarded_4.

Print Assumptions UpkUnrolled.add2_m0_correct.
Print Assumptions UpkUnrolled.add3_m2_correct.
Print Assumptions UpkUnrolled.add4_m3_correct.
