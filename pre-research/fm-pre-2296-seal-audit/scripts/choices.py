from pathlib import Path
import json
w=Path(__file__).resolve().parents[1];f=w/'checkout/formal_math';L=w/'logs'
s=json.loads((L/'symbols.json').read_text());lock=json.loads((f/'statement-lock.json').read_text())
names = '''
Defs.Signal.firstPoint Defs.Signal.StrengthJudge Defs.Dynamics.divJudge DivJudgeIndepOfIndex DirReader DirectionReadersDefs.readOpen DirectionReadersDefs.readClose DirectionReadersDefs.readPrice DirectionReadersDefs.readOpenClose DirectionReadersDefs.readOpenPrice DirectionReadersDefs.readClosePrice DirectionReadersDefs.readAllThree DirectionReadersDefs.firstPointWith firstPointWith_main_eq firstPointNoConnDir firstPoint_noConnDir DirectionReadersDefs.c9 c9_implies_c8 c9_eq_c8 Fm2555BridgeFramesWitnesses.P33.verified_t Fm2555BridgeFramesWitnesses.P49.verified_t DirectionReadersStructure.firstPointWith_mirror
Defs.Signal.oscillationPoint isConfirmedOscillationBuy isConfirmedOscillationSell oscillationPointWith oscillationPointWith_main_eq confirmedOscBuyWith confirmedOscSellWith confirmedOscBuyWith_main_eq confirmedOscSellWith_main_eq oscillation_open_blocks_confirmation_on_even oscillation_close_guarantees_confirmation osc_open_blocks_confirmed_witness osc_next_restore_23segs
Defs.Alt.Seg Defs.Alt.Seg.ofBounds Defs.Alt.Seg.mapEmb Defs.Alt.dualSeg Defs.Signal.Decomposition Defs.Signal.Decomposition.ofTowerStage? Defs.Level.BlockRule.coarsen Defs.Level.Stage.ascend Defs.Level.LevelTower.closingDir? ofTowerStage_closingDir_eq tower_open_close_iff_odd tower_seam_alternates RealEndpoints.frame_iff extra_f2Deep
Defs.Level.sameLevelRule Defs.Level.sameLevelSearchLeadRule Defs.Level.noCapRule Defs.Level.carryNineRule Defs.Level.cleanSplitRule DirectionReadersDefs.firstPointWith sameLevel0_firstPoint_false sameLevelSearchLead0_firstPoint_false sameLevelSearchLead1_firstPoint_false noCap_firstPoint_false carryNine_default_and_cleanSplit_firstPoint_33segs
Defs.Dynamics.MakesNewExtreme Defs.Dynamics.DivGeometry.passes ExtremeRefKind makesNewExtremeWith passesWith makesNewExtremeWith_earlierOnly_eq passesWith_earlierOnly_eq c1_eq_c3_of_no_anchor all_four_agree_of_earlier_dominates realTrendSeparation wit_all_four_not_implies_firstExit_endpoint
Defs.Dynamics.DivGeometry.confirmedCase? Defs.Dynamics.DivGeometry.consolWindowPair Defs.Dynamics.trendEndClassify InternalScopeMode DivergenceLimitsInternalBranch.confirmedCaseWith confirmedCaseWith_zStart_eq confirmedCaseWith_zStart_eq_repeatOnly b1_eq_b4_when_adjacent_centers second_branch_entry_always_none Fm2556InternalBranchWitnesses.confirmedWholeEntry P25.multiConnection P25.wholeEntryInternal P21.entryRefChanges wit_b4_internal_vs_b1235_reverseThird
Defs.Dynamics.NestedDivChain Defs.Dynamics.StrictNestedDivChain RightEndPolicy nestedDivChainWith strictNestedDivChainWith PinnedNestedDivChain StrictPinnedNestedDivChain nestedDivChainWith_unconstrained_eq strictNestedDivChainWith_unconstrained_eq nested_n2_n3a_n3b_equiv pinned_implies_unconstrained n1_eq_pinned_of_singleton wit_n1_true_n23_false_early_end nestedDivChain_erase
Defs.Limits.BoundedTerminationSpec BoundedTerminationUniform BoundedTerminationPerLayer BoundedTerminationAtDepth t1_eq_main t2_iff_forall_t3 t1_implies_t2 t3_of_liveness_and_cap_bridge CarryCapBridge wit_geometric_t2_true_t1_false unboundedDepthUniform wit_single_layer_liveness_t3_true_t2_false Closeout2322Regressions.Paper.no_uniform
Defs.Signal.secondStrength? Defs.Signal.isSecondBuy Defs.Signal.isSecondSell Defs.Signal.firstPoint sameFrameRetrospective w17a_core_vs_hull_buy w17a_core_vs_hull_sell w18_touch_zg_is_not_merged
Defs.Signal.BreakoutRetest Defs.Signal.firstExit Defs.Signal.firstPoint Defs.Signal.thirdGeometry Defs.Center.thirdAt Defs.Center.thirdShapeAt Fm10bChoiceSignal.A1With Fm10bChoiceSignal.S4_actual_A2_F1 w16_breakout_retest_switches window_exit_implies_firstExit_of_extreme_at_end wit_all_four_not_implies_firstExit_endpoint
Defs.Level.IsLocalCanonical Defs.Level.IsCanonical Defs.Level.GlobalPref Defs.Level.GlobalPrefLaws Defs.Level.IsGlobalCanonical Defs.Level.IsGlobalCanonicalBy CanonicalTower.sameCuts_of_localCanonical CanonicalTower.run_of_localCanonical witness_over_nine_restart
Defs.Level.carryNineRule Defs.Level.cleanSplitRule Defs.Level.cleanNineAt Defs.Level.earlyTimingPullback Defs.Level.nineAt Defs.Level.blockExtWithin Defs.Level.expandsWith cleanSplit_eq_carry_of_not_cleanNine cleanSplit_eq_carry_tower_iff witness_shortest_l0_diff9 witness_shortest_l1_diff13 witness_nonclean_last_fail9 w11d_gap_pullback_upgrades carryNine_ordinary_unconfirmed carryNine_beforeCap_unconfirmed
'''.strip().splitlines()
out=['# 十二项的实物与锁边界','', '依据提交 2a84466a7c 的源码声明与 3564 键 JSON 精确匹配。“否”是未入锁，不是未入库。字段和生成项另见 F2 直接依赖表。']
for i,l in enumerate(names,1):
 out+=['',f'## {i}','','|全限定名|位置|受锁|','|:--|:--|:--|']
 for n in l.split():
  hits=[d for d in s if d['name'].endswith('.'+n) or d['name']==n]
  if len(hits)!=1: print(i,n,[(x['name'],x['file']) for x in hits]);continue
  d=hits[0];out.append(f"| `{d['name']}` | {d['file']}:{d['line']} | "+('是' if d['name'] in lock else '否')+' |')
(L/'12项声明.md').write_text('\n'.join(out)+'\n')
