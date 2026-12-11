(* Printed by gen/kairn_gen/upward_generic.py: each definition of the printed model
   GenDefs.v (UGP, this directory) that the hand-written model of the probe has
   (experiments/upward-generic/rocq/GenDefs.v, UG) is that one, by conversion. Checked by
   check_rocq.sh. *)
Require UG.GenDefs UGP.GenDefs.

Lemma same_two_sum : @UGP.GenDefs.two_sum = @UG.GenDefs.two_sum.
Proof. reflexivity. Qed.
Lemma same_fast_two_sum : @UGP.GenDefs.fast_two_sum = @UG.GenDefs.fast_two_sum.
Proof. reflexivity. Qed.
Lemma same_two_sum_nonpos : @UGP.GenDefs.two_sum_nonpos = @UG.GenDefs.two_sum_nonpos.
Proof. reflexivity. Qed.
Lemma same_rusum_from : @UGP.GenDefs.rusum_from = @UG.GenDefs.rusum_from.
Proof. reflexivity. Qed.
Lemma same_rusum_left : @UGP.GenDefs.rusum_left = @UG.GenDefs.rusum_left.
Proof. reflexivity. Qed.
Lemma same_rusum_bottom : @UGP.GenDefs.rusum_bottom = @UG.GenDefs.rusum_bottom.
Proof. reflexivity. Qed.
Lemma same_casc : @UGP.GenDefs.casc = @UG.GenDefs.casc.
Proof. reflexivity. Qed.
Lemma same_heads : @UGP.GenDefs.heads = @UG.GenDefs.heads.
Proof. reflexivity. Qed.
Lemma same_tsn_from : @UGP.GenDefs.tsn_from = @UG.GenDefs.tsn_from.
Proof. reflexivity. Qed.
Lemma same_zipw : @UGP.GenDefs.zipw = @UG.GenDefs.zipw.
Proof. reflexivity. Qed.
Lemma same_gather : @UGP.GenDefs.gather = @UG.GenDefs.gather.
Proof. reflexivity. Qed.
Lemma same_vsum : @UGP.GenDefs.vsum = @UG.GenDefs.vsum.
Proof. reflexivity. Qed.
Lemma same_renorm : @UGP.GenDefs.renorm = @UG.GenDefs.renorm.
Proof. reflexivity. Qed.
Lemma same_add_k_heads : @UGP.GenDefs.add_k_heads = @UG.GenDefs.add_k_heads.
Proof. reflexivity. Qed.
Lemma same_test : @UGP.GenDefs.test = @UG.GenDefs.test.
Proof. reflexivity. Qed.
Lemma same_fallback_two : @UGP.GenDefs.fallback_two = @UG.GenDefs.fallback_two.
Proof. reflexivity. Qed.
Lemma same_safe_n : @UGP.GenDefs.safe_n = @UG.GenDefs.safe_n.
Proof. reflexivity. Qed.
Lemma same_guard : @UGP.GenDefs.guard = @UG.GenDefs.guard.
Proof. reflexivity. Qed.
Lemma same_clamp : @UGP.GenDefs.clamp = @UG.GenDefs.clamp.
Proof. reflexivity. Qed.
Lemma same_specials_sum : @UGP.GenDefs.specials_sum = @UG.GenDefs.specials_sum.
Proof. reflexivity. Qed.
Lemma same_add_lane : @UGP.GenDefs.add_lane = @UG.GenDefs.add_lane.
Proof. reflexivity. Qed.
Lemma same_upward_add_k : @UGP.GenDefs.upward_add_k = @UG.GenDefs.upward_add_k.
Proof. reflexivity. Qed.
Lemma same_upward_sub_k : @UGP.GenDefs.upward_sub_k = @UG.GenDefs.upward_sub_k.
Proof. reflexivity. Qed.
Lemma same_upward_neg_k : @UGP.GenDefs.upward_neg_k = @UG.GenDefs.upward_neg_k.
Proof. reflexivity. Qed.
Lemma same_upward_add_num_k : @UGP.GenDefs.upward_add_num_k = @UG.GenDefs.upward_add_num_k.
Proof. reflexivity. Qed.
Lemma same_two_sum3 : @UGP.GenDefs.two_sum3 = @UG.GenDefs.two_sum3.
Proof. reflexivity. Qed.
Lemma same_two_sum3_any : @UGP.GenDefs.two_sum3_any = @UG.GenDefs.two_sum3_any.
Proof. reflexivity. Qed.
Lemma same_ts_from : @UGP.GenDefs.ts_from = @UG.GenDefs.ts_from.
Proof. reflexivity. Qed.
Lemma same_ts3_from : @UGP.GenDefs.ts3_from = @UG.GenDefs.ts3_from.
Proof. reflexivity. Qed.
Lemma same_mterm : @UGP.GenDefs.mterm = @UG.GenDefs.mterm.
Proof. reflexivity. Qed.
Lemma same_eterm : @UGP.GenDefs.eterm = @UG.GenDefs.eterm.
Proof. reflexivity. Qed.
Lemma same_lerrs : @UGP.GenDefs.lerrs = @UG.GenDefs.lerrs.
Proof. reflexivity. Qed.
Lemma same_level : @UGP.GenDefs.level = @UG.GenDefs.level.
Proof. reflexivity. Qed.
Lemma same_levels : @UGP.GenDefs.levels = @UG.GenDefs.levels.
Proof. reflexivity. Qed.
Lemma same_chain_pairs : @UGP.GenDefs.chain_pairs = @UG.GenDefs.chain_pairs.
Proof. reflexivity. Qed.
Lemma same_chain : @UGP.GenDefs.chain = @UG.GenDefs.chain.
Proof. reflexivity. Qed.
Lemma same_vsum_m : @UGP.GenDefs.vsum_m = @UG.GenDefs.vsum_m.
Proof. reflexivity. Qed.
Lemma same_renorm_mul : @UGP.GenDefs.renorm_mul = @UG.GenDefs.renorm_mul.
Proof. reflexivity. Qed.
Lemma same_mul_k_lead : @UGP.GenDefs.mul_k_lead = @UG.GenDefs.mul_k_lead.
Proof. reflexivity. Qed.
Lemma same_product_lane : @UGP.GenDefs.product_lane = @UG.GenDefs.product_lane.
Proof. reflexivity. Qed.
Lemma same_lex_gt : @UGP.GenDefs.lex_gt = @UG.GenDefs.lex_gt.
Proof. reflexivity. Qed.
Lemma same_lexmax : @UGP.GenDefs.lexmax = @UG.GenDefs.lexmax.
Proof. reflexivity. Qed.
Lemma same_guard2 : @UGP.GenDefs.guard2 = @UG.GenDefs.guard2.
Proof. reflexivity. Qed.
Lemma same_product2 : @UGP.GenDefs.product2 = @UG.GenDefs.product2.
Proof. reflexivity. Qed.
Lemma same_mul_special_k : @UGP.GenDefs.mul_special_k = @UG.GenDefs.mul_special_k.
Proof. reflexivity. Qed.
Lemma same_upward_mul_k : @UGP.GenDefs.upward_mul_k = @UG.GenDefs.upward_mul_k.
Proof. reflexivity. Qed.
Lemma same_upward_sqr_k : @UGP.GenDefs.upward_sqr_k = @UG.GenDefs.upward_sqr_k.
Proof. reflexivity. Qed.
Lemma same_upward_mul_num_k : @UGP.GenDefs.upward_mul_num_k = @UG.GenDefs.upward_mul_num_k.
Proof. reflexivity. Qed.
