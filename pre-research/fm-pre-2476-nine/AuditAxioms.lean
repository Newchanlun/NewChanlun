import ChanExplore.CommonLaws
import ChanExplore.DropNine
import ChanExplore.LevelRelations
import ChanExplore.ExpandUpper
import ChanExplore.ParityAlt
import ChanExplore.SplitNineLaws
import ChanExplore.RegroupLaws

-- 1. 现行默认档 carryNineRule CarryNineParams.default（含复用 + 新增五律）
#print axioms PreTower.carry_det
#print axioms PreTower.TopZero.carry_minThree
#print axioms PreTower.TopZero.z4_carry_all
#print axioms ChanExplore.CommonLaws.carryNine_contracts
#print axioms ChanExplore.CommonLaws.carryNine_seeded
#print axioms ChanExplore.CommonLaws.carryNine_orderInvariant
#print axioms ChanExplore.CommonLaws.carryNine_mirrorInvariant
#print axioms ChanExplore.CommonLaws.carryNine_stable
#print axioms ChanExplore.CommonLaws.carryNine_interfaceLaws

-- 2. 单变量九段三分 splitNineRule（复用）
#print axioms ChanExplore.SplitNine.splitNine_det
#print axioms ChanExplore.SplitNine.splitNine_minThree
#print axioms ChanExplore.SplitNine.splitNine_topZeroUnique
#print axioms ChanExplore.SplitNine.splitNine_contracts
#print axioms ChanExplore.SplitNine.splitNine_seeded_false_witness
#print axioms ChanExplore.SplitNine.splitNine_not_interfaceLaws
#print axioms ChanExplore.SplitNine.splitNine_orderInvariant
#print axioms ChanExplore.SplitNine.splitNine_mirrorInvariant
#print axioms ChanExplore.SplitNine.splitNine_stable
#print axioms ChanExplore.SplitNine.splitNine_four_interface_laws
#print axioms ChanExplore.SplitNine.s1c_topZero_tower_l0_collapse

-- 3. 重切三块 regroupRule（复用）
#print axioms ChanExplore.Regroup.regroup_det
#print axioms ChanExplore.Regroup.regroup_minThree
#print axioms ChanExplore.Regroup.regroup_topZeroUnique
#print axioms ChanExplore.Regroup.regroup_contracts
#print axioms ChanExplore.Regroup.regroup_seeded
#print axioms ChanExplore.Regroup.regroup_orderInvariant
#print axioms ChanExplore.Regroup.regroup_mirrorInvariant
#print axioms ChanExplore.Regroup.regroup_stable
#print axioms ChanExplore.Regroup.regroup_interfaceLaws

-- 4. A 项旧教义候选 dropRule（新增）
#print axioms ChanExplore.DropNine.stepDropState_valid
#print axioms ChanExplore.DropNine.walkDropState_valid_append
#print axioms ChanExplore.DropNine.evalDropState_valid
#print axioms ChanExplore.DropNine.evalDropState_cons
#print axioms ChanExplore.DropNine.stepDropState_of_prefix
#print axioms ChanExplore.DropNine.evalDropState_of_prefix
#print axioms ChanExplore.DropNine.drop_det
#print axioms ChanExplore.DropNine.drop_minThree
#print axioms ChanExplore.DropNine.drop_topZeroUnique
#print axioms ChanExplore.DropNine.drop_contracts
#print axioms ChanExplore.DropNine.drop_seeded
#print axioms ChanExplore.DropNine.evalDropState_mapEmb
#print axioms ChanExplore.DropNine.dropClass_mapEmb
#print axioms ChanExplore.DropNine.drop_orderInvariant
#print axioms ChanExplore.DropNine.evalDropState_dual
#print axioms ChanExplore.DropNine.dropClass_dual
#print axioms ChanExplore.DropNine.drop_mirrorInvariant
#print axioms ChanExplore.DropNine.drop_stable
#print axioms ChanExplore.DropNine.drop_interfaceLaws
#print axioms ChanExplore.DropNine.drop_representative_eval_check

-- 5. B 项 057:42 约束 + C 项第 0 层及以上关系 + D 项两种升级判据（新增）
#print axioms ChanExplore.LevelRelations.lesson57_not_nine_extension
#print axioms ChanExplore.LevelRelations.c_clean_stage_detBlocks_eq
#print axioms ChanExplore.LevelRelations.c_noNine_stage_carry_eq_split
#print axioms ChanExplore.LevelRelations.c_clean_tower_all_levels_eq
#print axioms ChanExplore.LevelRelations.c_noNine_tower_all_four_eq
#print axioms ChanExplore.LevelRelations.c_all_six_pairs_l1_divergence_witnesses
#print axioms ChanExplore.LevelRelations.d_constructive_false_of_lt_nine
#print axioms ChanExplore.LevelRelations.d_sufficient_expansion_imp_constructive
#print axioms ChanExplore.LevelRelations.d_sufficient_odd_adjacent_core_disjoint_imp_expands
#print axioms ChanExplore.LevelRelations.d_bidirectional_shortest_witnesses

-- 6. E 项途径二上层表示候选（新增）
#print axioms ChanExplore.ExpandUpper.firstPath2Split?_isSome_eq_earlyTimingPullback
#print axioms ChanExplore.ExpandUpper.firstPath2Split?_spec
#print axioms ChanExplore.ExpandUpper.e_path2_min_len_seven
#print axioms ChanExplore.ExpandUpper.e_no_minThree_triSplit_of_lt_nine
#print axioms ChanExplore.ExpandUpper.firstPath2Trigger?_spec
#print axioms ChanExplore.ExpandUpper.firstPath2Split?_mapEmb
#print axioms ChanExplore.ExpandUpper.firstPath2Trigger?_mapEmb
#print axioms ChanExplore.ExpandUpper.firstPath2Split?_dual
#print axioms ChanExplore.ExpandUpper.firstPath2Trigger?_dual
#print axioms ChanExplore.ExpandUpper.firstPath2Split?_of_prefix
#print axioms ChanExplore.ExpandUpper.firstPath2Trigger?_of_prefix
#print axioms ChanExplore.ExpandUpper.firstPath2Trigger?_gt_len_of_none
#print axioms ChanExplore.ExpandUpper.expandTwo_minThree
#print axioms ChanExplore.ExpandUpper.expandTwo_det
#print axioms ChanExplore.ExpandUpper.expandTwo_topZeroUnique
#print axioms ChanExplore.ExpandUpper.expandTwo_contracts
#print axioms ChanExplore.ExpandUpper.expandTwo_seeded
#print axioms ChanExplore.ExpandUpper.expandTwo_orderInvariant
#print axioms ChanExplore.ExpandUpper.expandTwo_mirrorInvariant
#print axioms ChanExplore.ExpandUpper.expandTwo_stable
#print axioms ChanExplore.ExpandUpper.expandTwo_interfaceLaws
#print axioms ChanExplore.ExpandUpper.expandTwo_witness_eval
#print axioms ChanExplore.ExpandUpper.expandThree_contracts
#print axioms ChanExplore.ExpandUpper.expandThree_orderInvariant
#print axioms ChanExplore.ExpandUpper.expandThree_mirrorInvariant
#print axioms ChanExplore.ExpandUpper.expandThree_det
#print axioms ChanExplore.ExpandUpper.expandThree_dExpOnly7_eval
#print axioms ChanExplore.ExpandUpper.expandThree_not_minThree
#print axioms ChanExplore.ExpandUpper.expandThree_not_seeded
#print axioms ChanExplore.ExpandUpper.expandThree_not_stable

-- 7. G 项偶数长块与第 1 层方向交替（新增）
#print axioms ChanExplore.ParityAlt.g_l1_alternates_iff_nonlast_blocks_odd
#print axioms ChanExplore.ParityAlt.g_tower_l1_alternates_iff
#print axioms ChanExplore.ParityAlt.g_no_even_block_of_len_le_four
#print axioms ChanExplore.ParityAlt.g_no_l1_non_alt_of_len_le_seven
#print axioms ChanExplore.ParityAlt.g_shortest_even_block_5
#print axioms ChanExplore.ParityAlt.g_shortest_l1_non_alt_8
#print axioms ChanExplore.ParityAlt.g_mechanism_witnesses
