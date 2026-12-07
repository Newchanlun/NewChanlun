import Research2597.Defs
import Research2597.Structure
import Research2597.CasesAndWitnesses

/-!
# 票 #2597 公理核验清单

逐条对 `Defs.lean`、`Structure.lean`、`CasesAndWitnesses.lean` 中的全部公开定理执行 `#print axioms`，
确保无 `sorryAx`、无 `Lean.ofReduceBool`、无自定义公理。
-/

-- Defs.lean
#print axioms Research2597.secondStrengthWith_core_eq
#print axioms Research2597.c0_eq_main
#print axioms Research2597.main_none_of_not_firstPoint

-- Structure.lean：买卖镜像等变
#print axioms Research2597.firstPoint_mirror
#print axioms Research2597.completedTurnNoDiv_mirror
#print axioms Research2597.subFirstAnchor_mirror
#print axioms Research2597.morphPullbackAnchor_mirror
#print axioms Research2597.localTurnAnchor_mirror
#print axioms Research2597.secondStrengthCore_mirror
#print axioms Research2597.secondStrength_main_mirror
#print axioms Research2597.secondStrengthWith_mirror_of_anchor

-- Structure.lean：在线性与事后非因果性
#print axioms Research2597.realConsolRetestJudge_causal
#print axioms Research2597.divJudge_prefix_causal
#print axioms Research2597.secondStrengthWith_core_causal
#print axioms Research2597.c2b_prefix_causal
#print axioms Research2597.smallDivTriggersBigTurn_false_of_oldTrend_none
#print axioms Research2597.turnWithoutSameLevelDiv_false_of_oldTrend_none
#print axioms Research2597.c1a_empty_tail_at_turn_none
#print axioms Research2597.c1a_c1b_no_post_turn_block_none

-- Structure.lean：与现行 secondStrength? 的一致域
#print axioms Research2597.firstPoint_implies_completedTurnNoDiv
#print axioms Research2597.firstPoint_implies_localTurnAnchor
#print axioms Research2597.firstPoint_implies_recent_some
#print axioms Research2597.c6_eq_main_of_firstPoint
#print axioms Research2597.c5a_eq_main_of_firstPoint_and_retest
#print axioms Research2597.c3_eq_main_of_firstPoint_and_retest
#print axioms Research2597.c4a_eq_main_of_firstPoint_and_pullback
#print axioms Research2597.c2aPos_eq_main_of_firstPoint_and_subFirst
#print axioms Research2597.secondStrengthCombined_eq_main_of_some

-- Structure.lean：与三类点、震荡点互斥及深度 0 空集
#print axioms Research2597.secondPointCore_requireTransition_phase
#print axioms Research2597.secondPointWith_requireTransition_phase
#print axioms Research2597.secondPointCore_requireTransition_disjoint_thirdPoint
#print axioms Research2597.secondPointCore_requireTransition_disjoint_oscillationPoint
#print axioms Research2597.secondPointWith_requireTransition_disjoint_third_and_osc
#print axioms Research2597.c2_depth0_none

-- Structure.lean：#2555 四条恒假规则上的可达与不可达
#print axioms Research2597.completedTurnNoDiv_implies_firstPointWith_true
#print axioms Research2597.noCap_no_trend
#print axioms Research2597.sameLevel0_d1_c0_c3_c1_none
#print axioms Research2597.sameLevelSearchLead0_d1_c0_c3_c1_none
#print axioms Research2597.sameLevelSearchLead1_d1_c0_c3_c1_none
#print axioms Research2597.noCap_c0_c3_c1_none
#print axioms Research2597.sameRule_c2a_none_on_three_rules

-- CasesAndWitnesses.lean：原文判例与分歧/可达见证
#print axioms Research2597.eval_T1a_053_smallToBig_and_c1_flip
#print axioms Research2597.eval_T1b_below_center
#print axioms Research2597.eval_T2_break_with_consolDiv
#print axioms Research2597.eval_T5_break_without_consolDiv_split
#print axioms Research2597.eval_T6_strongest_and_third_relation
#print axioms Research2597.eval_T3_072_pure_morphology
#print axioms Research2597.eval_T4_101_oscillation_eliminates_noPhase
#print axioms Research2597.eval_T7_054_depth0_no_prior_center
#print axioms Research2597.wit_shortest_3seg_c5a_vs_c6
#print axioms Research2597.wit_reach_four_rules_c2b_c4a_c5a_c6
#print axioms Research2597.wit_reach_sameLevelSearchLead1_c2a_sameRule
#print axioms Research2597.wit_div_c2b_vs_c2a_single_center_sub
#print axioms Research2597.wit_div_c3_vs_c2a_c5a
#print axioms Research2597.wit_div_c3_vs_c2_no_sub
#print axioms Research2597.wit_combined_c0_plus_c5a
