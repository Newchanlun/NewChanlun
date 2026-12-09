# 结论对账核对底稿（#2695 FM-24、#2696 FM-33）

基线提交：`8852fec33e6a2750b45f803e6a93bb354efb75fe`（PR #2703 squash 合入主干）。

## 文件与公开定理计数复核

| 文件 | 总行数 | 公开 `theorem` | 公开 `def` 与 `abbrev` | 归属 |
|---|---:|---:|---:|---|
| `formal_math/Chan/Proofs/TrendTypeBasics.lean` | 895 | 25 | 5 | #2695 |
| `formal_math/ChanTest/TrendTypeWitnesses.lean` | 443 | 17 | 67 | #2695 |
| `formal_math/Chan/Proofs/SegmentBasics.lean` | 9326 | 35 | 19 | #2696 |
| `formal_math/ChanTest/SegmentBasicsWitnesses.lean` | 586 | 20 | 28 | #2696 |
| `formal_math/Chan/Proofs/SegmentBasicsMain.lean` | 651 | 1 | 0 | #2696 |
| `formal_math/ChanTest/SegmentBasicsMainRefutation.lean` | 53 | 1 | 1 | #2696 |

合计 99 条公开 `theorem`（`Chan/Proofs/` 61 条、`ChanTest/` 38 条），均已纳入对应评论。

## #2695（FM-24）全限定名核对表（共 52 项）

| 全限定名 | 文件路径:行号 | 声明关键字 |
|---|---|---|
| `Chan.Audit.Literal.b23_unconditionalHigherCenterWithoutLivenessLiteral` | `formal_math/Chan/Audit/Literal/SignalsAndLevels.lean:445` | `def` |
| `Chan.Audit.Math.LiteralRefutations.refute_b23_unconditionalHigherCenterWithoutLivenessLiteral` | `formal_math/Chan/Audit/Math/LiteralRefutations.lean:239` | `theorem` |
| `Chan.Defs.Alt.Zigzag` | `formal_math/Chan/Defs/Alt/Zigzag.lean:24` | `abbrev` |
| `Chan.Defs.Level.TrendFormingProspect` | `formal_math/Chan/Defs/Level/TrendType.lean:59` | `def` |
| `Chan.Defs.Level.classifyTrend` | `formal_math/Chan/Defs/Level/TrendType.lean:46` | `def` |
| `Chan.Proofs.TrendTypeBasics.IsClassifiedChain` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:98` | `def` |
| `Chan.Proofs.TrendTypeBasics.IsConsolidation` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:29` | `def` |
| `Chan.Proofs.TrendTypeBasics.IsDowntrend` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:37` | `def` |
| `Chan.Proofs.TrendTypeBasics.IsUptrend` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:33` | `def` |
| `Chan.Proofs.TrendTypeBasics.classifyTrend_dual_of_centers` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:472` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.classifyTrend_eq_consolidation_iff` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:130` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.classifyTrend_eq_downtrend_iff` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:164` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.classifyTrend_eq_none_iff` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:205` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.classifyTrend_eq_none_of_adjacent_expandsWith` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:881` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.classifyTrend_eq_none_of_adjacent_overlaps` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:238` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.classifyTrend_eq_none_of_mixed_direction` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:252` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.classifyTrend_eq_uptrend_iff` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:144` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.classifyTrend_existsUnique_of_isSome` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:302` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.classifyTrend_finishedDual` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:526` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.classifyTrend_finishedDual_downtrend_iff` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:541` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.classifyTrend_finishedDual_uptrend_iff` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:532` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.classifyTrend_isSome_iff` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:189` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.classifyTrend_isSome_imp_len_ge_three` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:753` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.classifyTrend_trichotomy_of_isSome` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:310` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.finishedDual` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:73` | `def` |
| `Chan.Proofs.TrendTypeBasics.finished_decomp_exists_iff` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:733` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.next_classified_block_exists_of_canSeed` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:767` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.three_consecutive_blocks_higher_center_iff_of_zigzag` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:864` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.three_segs_canSeed_iff_of_adjacent_overlaps` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:783` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.trendFormingProspect_atCut_ge_six` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:426` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.trendFormingProspect_dual` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:550` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.trendKind_clauses_pairwise_disjoint` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:274` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.trendKind_dual_dual` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:455` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.trend_len_ge_seven_of_zigzag` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:371` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.trend_len_ge_six` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:329` | `theorem` |
| `ChanTest.TrendTypeWitnesses.wit_all_down_seed_still_uptrend` | `formal_math/ChanTest/TrendTypeWitnesses.lean:114` | `theorem` |
| `ChanTest.TrendTypeWitnesses.wit_altSeq_six_segs_uptrend_tight` | `formal_math/ChanTest/TrendTypeWitnesses.lean:137` | `theorem` |
| `ChanTest.TrendTypeWitnesses.wit_alternation_no_successor_counterexample` | `formal_math/ChanTest/TrendTypeWitnesses.lean:394` | `theorem` |
| `ChanTest.TrendTypeWitnesses.wit_alternation_same_kind_adjacent_blocks` | `formal_math/ChanTest/TrendTypeWitnesses.lean:434` | `theorem` |
| `ChanTest.TrendTypeWitnesses.wit_core_disjoint_zZone_overlap_not_trend` | `formal_math/ChanTest/TrendTypeWitnesses.lean:374` | `theorem` |
| `ChanTest.TrendTypeWitnesses.wit_decomp_three_segs_consolidation_tight` | `formal_math/ChanTest/TrendTypeWitnesses.lean:238` | `theorem` |
| `ChanTest.TrendTypeWitnesses.wit_dual_swaps_uptrend_downtrend_and_keeps_consolidation` | `formal_math/ChanTest/TrendTypeWitnesses.lean:223` | `theorem` |
| `ChanTest.TrendTypeWitnesses.wit_mixed_direction_classify_none` | `formal_math/ChanTest/TrendTypeWitnesses.lean:94` | `theorem` |
| `ChanTest.TrendTypeWitnesses.wit_next_block_exists_instance` | `formal_math/ChanTest/TrendTypeWitnesses.lean:275` | `theorem` |
| `ChanTest.TrendTypeWitnesses.wit_no_seed_no_classified_block` | `formal_math/ChanTest/TrendTypeWitnesses.lean:246` | `theorem` |
| `ChanTest.TrendTypeWitnesses.wit_three_blocks_zigzag_disjoint_no_higher_center` | `formal_math/ChanTest/TrendTypeWitnesses.lean:332` | `theorem` |
| `ChanTest.TrendTypeWitnesses.wit_three_blocks_zigzag_overlap_gives_higher_center` | `formal_math/ChanTest/TrendTypeWitnesses.lean:300` | `theorem` |
| `ChanTest.TrendTypeWitnesses.wit_three_segs_overlap13_without_adjacent_no_higher_center` | `formal_math/ChanTest/TrendTypeWitnesses.lean:348` | `theorem` |
| `ChanTest.TrendTypeWitnesses.wit_touching_zZone_classify_none` | `formal_math/ChanTest/TrendTypeWitnesses.lean:71` | `theorem` |
| `ChanTest.TrendTypeWitnesses.wit_trendFormingProspect_six_segs_tight` | `formal_math/ChanTest/TrendTypeWitnesses.lean:176` | `theorem` |
| `ChanTest.TrendTypeWitnesses.wit_zero_center_classify_none` | `formal_math/ChanTest/TrendTypeWitnesses.lean:53` | `theorem` |
| `ChanTest.TrendTypeWitnesses.wit_zigzag_seven_segs_uptrend_tight` | `formal_math/ChanTest/TrendTypeWitnesses.lean:161` | `theorem` |

## #2696（FM-33）全限定名核对表（共 75 项）

| 全限定名 | 文件路径:行号 | 声明关键字 |
|---|---|---|
| `Chan.Proofs.PenBasics.fm32AllAdjValid` | `formal_math/Chan/Proofs/PenBasics.lean:33` | `abbrev` |
| `Chan.Proofs.PenBasics.fm32RawSettledAllAdjValid` | `formal_math/Chan/Proofs/PenBasics.lean:43` | `abbrev` |
| `Chan.Proofs.SegLand.parsePens_main_deterministic` | `formal_math/Chan/Proofs/SegLandPipeline.lean:101` | `theorem` |
| `Chan.Proofs.SegLand.parsePens_main_wellformed_and_parseSegments_eq` | `formal_math/Chan/Proofs/SegLandPipeline.lean:84` | `theorem` |
| `Chan.Proofs.SegLand.parseSegments_main_eq_map_toSeg` | `formal_math/Chan/Proofs/SegLandMain.lean:687` | `theorem` |
| `Chan.Proofs.SegLand.parseSegments_nonmain_eq_map_toSeg` | `formal_math/Chan/Proofs/SegLandMain.lean:827` | `theorem` |
| `Chan.Proofs.SegLand.parseSegments_three_nonmain_eq_map_toSeg` | `formal_math/Chan/Proofs/SegLandMain.lean:841` | `theorem` |
| `Chan.Proofs.SegLand.pipeline_main_confirmed_stable_kline_of_pen_prefix` | `formal_math/Chan/Proofs/SegLandPipeline.lean:191` | `theorem` |
| `Chan.Proofs.SegLand.pipeline_main_confirmed_stable_pen_prefix` | `formal_math/Chan/Proofs/SegLandPipeline.lean:181` | `theorem` |
| `Chan.Proofs.SegLand.pipeline_main_deterministic` | `formal_math/Chan/Proofs/SegLandPipeline.lean:170` | `theorem` |
| `Chan.Proofs.SegLand.pipeline_main_wellformed_and_m4_exact` | `formal_math/Chan/Proofs/SegLandPipeline.lean:155` | `theorem` |
| `Chan.Proofs.SegLand.pipeline_nonmain_m4_exact` | `formal_math/Chan/Proofs/SegLandPipeline.lean:212` | `theorem` |
| `Chan.Proofs.SegLand.segmentTrace_main_alternates` | `formal_math/Chan/Proofs/SegLandMain.lean:679` | `theorem` |
| `Chan.Proofs.SegLand.segmentTrace_main_confirmed_stable_append` | `formal_math/Chan/Proofs/SegLandMain.lean:601` | `theorem` |
| `Chan.Proofs.SegLand.segmentTrace_main_confirmed_stable_take` | `formal_math/Chan/Proofs/SegLandMain.lean:663` | `theorem` |
| `Chan.Proofs.SegLand.segmentTrace_main_deterministic` | `formal_math/Chan/Proofs/SegLandMain.lean:556` | `theorem` |
| `Chan.Proofs.SegLand.segmentTrace_main_wellformed` | `formal_math/Chan/Proofs/SegLandMain.lean:436` | `theorem` |
| `Chan.Proofs.SegLand.segmentTrace_nonmain_alternates` | `formal_math/Chan/Proofs/SegLandMain.lean:819` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_case2_pending_secondStack_bounded_fin` | `formal_math/Chan/Proofs/SegmentBasics.lean:908` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_confirmedWithClock_map_fst_eq` | `formal_math/Chan/Proofs/SegmentBasics.lean:3293` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_different_starts_never_align` | `formal_math/Chan/Proofs/SegmentBasics.lean:6851` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_exists_confirmed_segment_strict_internal_extreme` | `formal_math/Chan/Proofs/SegmentBasics.lean:8127` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_fin_case2_pending_secondStack_unbounded` | `formal_math/Chan/Proofs/SegmentBasics.lean:1266` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_merged_allAdj_confirmedAtClock_causal_one` | `formal_math/Chan/Proofs/SegmentBasics.lean:3334` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_merged_allAdj_confirmedCountUpToClock_causal_one` | `formal_math/Chan/Proofs/SegmentBasics.lean:3362` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_merged_confirmedAtClock_unbounded` | `formal_math/Chan/Proofs/SegmentBasics.lean:9196` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_merged_confirmedCountUpToClock_unbounded` | `formal_math/Chan/Proofs/SegmentBasics.lean:9209` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_merged_confirmed_seg_erased_after_delay` | `formal_math/Chan/Proofs/SegmentBasics.lean:9178` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_no_turn_inclusionFree_fin_len_le` | `formal_math/Chan/Proofs/SegmentBasics.lean:869` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_no_turn_strict_bar_fin_len_le` | `formal_math/Chan/Proofs/SegmentBasics.lean:886` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_observeBreakMain_noGap_no_revive_after_advance` | `formal_math/Chan/Proofs/SegmentBasics.lean:214` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_observeBreakMain_secondFractal_no_revive_after_advance` | `formal_math/Chan/Proofs/SegmentBasics.lean:224` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_observeBreak_no_revive_after_advance` | `formal_math/Chan/Proofs/SegmentBasics.lean:205` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_pen_confirmedAtClock_causal_zero` | `formal_math/Chan/Proofs/SegmentBasics.lean:3305` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_pen_confirmedCountUpToClock_causal_zero` | `formal_math/Chan/Proofs/SegmentBasics.lean:3320` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_pen_confirmedEndingAt_latency_unbounded` | `formal_math/Chan/Proofs/SegmentBasics.lean:6960` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_pen_confirmedEndingAt_unbounded` | `formal_math/Chan/Proofs/SegmentBasics.lean:6999` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_pen_triple_overlaps_iff` | `formal_math/Chan/Proofs/SegmentBasics.lean:2277` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_pen_triple_overlaps_of_no_break_start` | `formal_math/Chan/Proofs/SegmentBasics.lean:2336` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_rat_case2_pending_unbounded` | `formal_math/Chan/Proofs/SegmentBasics.lean:1696` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_raw_allAdj_settledConfirmedAtRightEnd_causal_one` | `formal_math/Chan/Proofs/SegmentBasics.lean:3390` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_raw_allAdj_settledConfirmedCountUpToRightEnd_causal_one` | `formal_math/Chan/Proofs/SegmentBasics.lean:3407` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_raw_confirmedAtClockEnd_unbounded` | `formal_math/Chan/Proofs/SegmentBasics.lean:9278` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_raw_confirmedCountUpToClockEnd_unbounded` | `formal_math/Chan/Proofs/SegmentBasics.lean:9291` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_raw_confirmed_seg_erased_after_delay` | `formal_math/Chan/Proofs/SegmentBasics.lean:9252` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_segmentBreak_all_cfg_noGap_tie_positive_control` | `formal_math/Chan/Proofs/SegmentBasics.lean:538` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_segmentBreak_noGap_prefix_no_revive` | `formal_math/Chan/Proofs/SegmentBasics.lean:357` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_segmentBreak_no_revive` | `formal_math/Chan/Proofs/SegmentBasics.lean:421` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_segmentTrace_main_confirmed_iff_has_successor_of_pos` | `formal_math/Chan/Proofs/SegmentBasicsMain.lean:588` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_segmentTrace_nonmain_confirmed_iff_has_successor` | `formal_math/Chan/Proofs/SegmentBasics.lean:2199` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_segmentTrace_nonmain_deterministic` | `formal_math/Chan/Proofs/SegmentBasics.lean:2263` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_segmentTrace_pen_count_odd` | `formal_math/Chan/Proofs/SegmentBasics.lean:189` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_segment_pen_count_odd` | `formal_math/Chan/Proofs/SegmentBasics.lean:179` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_standardizeSegment_not_polyline` | `formal_math/Chan/Proofs/SegmentBasics.lean:8083` | `theorem` |
| `ChanTest.SegmentBasicsMainRefutation.refute_fm33_segmentTrace_main_confirmed_iff_has_successor` | `formal_math/ChanTest/SegmentBasicsMainRefutation.lean:16` | `theorem` |
| `ChanTest.SegmentBasicsWitnesses.cex_5b_nonmain_last_confirmed` | `formal_math/ChanTest/SegmentBasicsWitnesses.lean:500` | `theorem` |
| `ChanTest.SegmentBasicsWitnesses.cex_item3_lattice_pending_stack_grows` | `formal_math/ChanTest/SegmentBasicsWitnesses.lean:524` | `theorem` |
| `ChanTest.SegmentBasicsWitnesses.cex_item4a_other_start_pairs` | `formal_math/ChanTest/SegmentBasicsWitnesses.lean:576` | `theorem` |
| `ChanTest.SegmentBasicsWitnesses.cex_item7_end_indexed_latency` | `formal_math/ChanTest/SegmentBasicsWitnesses.lean:563` | `theorem` |
| `ChanTest.SegmentBasicsWitnesses.cex_item7_ordinal_and_count_artifacts` | `formal_math/ChanTest/SegmentBasicsWitnesses.lean:545` | `theorem` |
| `ChanTest.SegmentBasicsWitnesses.fm33_witness_item1_and_5a_nonvacuous` | `formal_math/ChanTest/SegmentBasicsWitnesses.lean:160` | `theorem` |
| `ChanTest.SegmentBasicsWitnesses.fm33_witness_item2_noGap_revocation_and_positive_control` | `formal_math/ChanTest/SegmentBasicsWitnesses.lean:180` | `theorem` |
| `ChanTest.SegmentBasicsWitnesses.fm33_witness_item2_secondFractal_revocation_and_positive_control` | `formal_math/ChanTest/SegmentBasicsWitnesses.lean:193` | `theorem` |
| `ChanTest.SegmentBasicsWitnesses.fm33_witness_item3_fin4_pending_bounded` | `formal_math/ChanTest/SegmentBasicsWitnesses.lean:221` | `theorem` |
| `ChanTest.SegmentBasicsWitnesses.fm33_witness_item3_rat_dense_pending` | `formal_math/ChanTest/SegmentBasicsWitnesses.lean:271` | `theorem` |
| `ChanTest.SegmentBasicsWitnesses.fm33_witness_item3_raw_pens_unbounded_with_inclusion` | `formal_math/ChanTest/SegmentBasicsWitnesses.lean:253` | `theorem` |
| `ChanTest.SegmentBasicsWitnesses.fm33_witness_item4a_different_starts_disjoint_cuts` | `formal_math/ChanTest/SegmentBasicsWitnesses.lean:300` | `theorem` |
| `ChanTest.SegmentBasicsWitnesses.fm33_witness_item4b_confirmed_standardize_not_polyline` | `formal_math/ChanTest/SegmentBasicsWitnesses.lean:325` | `theorem` |
| `ChanTest.SegmentBasicsWitnesses.fm33_witness_item5b_local_converse_counterexample` | `formal_math/ChanTest/SegmentBasicsWitnesses.lean:342` | `theorem` |
| `ChanTest.SegmentBasicsWitnesses.fm33_witness_item5c_triple_overlap_and_drop_premise` | `formal_math/ChanTest/SegmentBasicsWitnesses.lean:358` | `theorem` |
| `ChanTest.SegmentBasicsWitnesses.fm33_witness_item6_confirmed_internal_extrema` | `formal_math/ChanTest/SegmentBasicsWitnesses.lean:381` | `theorem` |
| `ChanTest.SegmentBasicsWitnesses.fm33_witness_item7_allAdj_delay_zero_counterexample` | `formal_math/ChanTest/SegmentBasicsWitnesses.lean:449` | `theorem` |
| `ChanTest.SegmentBasicsWitnesses.fm33_witness_item7_confirmed_seg_erased` | `formal_math/ChanTest/SegmentBasicsWitnesses.lean:412` | `theorem` |
| `ChanTest.SegmentBasicsWitnesses.fm33_witness_item7_pen_level_and_nonmain_rewrite` | `formal_math/ChanTest/SegmentBasicsWitnesses.lean:476` | `theorem` |
| `ChanTest.SegmentBasicsWitnesses.fm33_witness_order_premises` | `formal_math/ChanTest/SegmentBasicsWitnesses.lean:149` | `theorem` |

注：`draft-2695.md` 与 `draft-2696.md` 中未以全限定名出现的辅助缩写或见证定义名（如 `fm33MergedConfirmedAtClock`、`fm33RawConfirmedAtClockEnd`、`fm33RawSettledConfirmedAtRightEnd`、`cand5b`、`zeroLenPens`、`InfPath`、`StageReader`、`BoundedTerminationSpec` 等）均已在 `8852fec33e6a2750b45f803e6a93bb354efb75fe` 对应源文件中核对拼写与定义体一致；PR #2703 第一轮独审提及的 `ChanTest.TrendTypeWitnesses.mkSeg.congr_simp` 系 Lean `simp` 自动生成定理，非源文件字面声明，未写入 `draft-2695.md`。

## 拿不准

1. **#2695 第 1 项与第 7a 项的结论类别（「定理，附反例」与「定理」之间）**：第 1 项既有 7 条充要与充分无值定理，又附了针对「`classifyTrend` 不检查成核三段方向」的反例见证 `wit_all_down_seed_still_uptrend` 及相触、混杂两例无值见证；第 7a 项票面列在「反例与审计」下，而本票同时给出了一般否定定理 `classifyTrend_eq_none_of_adjacent_expandsWith` 与具体见证 `wit_core_disjoint_zZone_overlap_not_trend`。两项目前均标为「定理，附反例」，若按「只以主交付形态定类」口径也可标为「定理」。
2. **#2695 第 6b 项（分解定理二）的结论类别（「定理」与「部分完成」之间）**：本票以 `classifyTrend_isSome_imp_len_ge_three` 证出任意 `List (Seg P)` 上有分类完成块跨度至少为 3 个本层输入段（紧性见 `wit_decomp_three_segs_consolidation_tight`）。票面第 6 项仅列「分解定理一（存在性）与二」，未指明分解定理二是否也要求与具体规则产出的塔对齐；按现行 `Finished` 口径已完整交付故标「定理」，若口径要求同 6a 一并落到具体规则塔上，则应改为「部分完成」。
3. **#2696 第 3b 项与第 6 项的结论类别（「定理」与「反例（内核见证）」之间）**：两项在票面上均出自卡片反例栏（稠密序上未决链反例、最高点不在端点的线段），但本票交付的是参数化于一般 `N ≥ 1` 或一般 `policy`、`r`、`tie`（带 `fm33HasInfiniteAsc P` 前提）的存在性定理（`fm33_rat_case2_pending_unbounded`、`fm33_exists_confirmed_segment_strict_internal_extreme`）配具体内核见证。因其核心交付是一般存在性定理而非单点见证，目前标为「定理」；若按票面定位侧重反例性质，也可考虑「反例（内核见证）」或「定理，附反例」。
4. **#2696 第 4a、4b 项的结论类别（「反例（内核见证）」与「定理，附反例」之间）**：票面两句为待判真伪的正向命题（「不同起点的划分在有限个线段后重合」「端点标准化之后仍是折线」），本票既证出了带价格前提的一般存在性否证定理（`fm33_different_starts_never_align`、`fm33_standardizeSegment_not_polyline`），又给出了具体内核见证。为避免把已证否的正向命题标成「定理」导致误读，目前按总计划第 5.2 节「允许以反例收口」标为「反例（内核见证）」并在首句写明由一般否证定理与内核见证收口；若规则要求只要含 `Chan/Proofs/` 一般定理就标「定理」或「定理，附反例」，此处需调整类别词。
5. **#2696 第 5a 项的结论类别与「终止」表述**：主配置确定性在主干已有（`segmentTrace_main_deterministic` 等），三种非主配置由本票新证（`fm33_segmentTrace_nonmain_deterministic`），目前合并标为「定理」并在句中分列主干与本票；若按主干已有优先拆成 5a 主配置（主干已有）与 5a 非主配置（定理）也可。另 Lean 侧两条定理陈述的是按 `fuel : Nat` 结构递归的纯函数在 `fuel ≥ (pens.drop start).length` 下的燃料无关确定性，终止性与输出唯一性由全函数定义直接携带，未另设单独终止谓词。
6. **#2696 「阶梯读数」第二、三级尝试数 0 的来源**：#2696 评论 4（`issuecomment-7542298830`）与评论 5（`issuecomment-7542542381`）未逐字写出「第二、三级尝试 0 条」，但主冻结件 36 条在第一级证出 35 条、证否 1 条，补充陈述 1 条在第一级证出 1/1，无剩余待证项进入第二、三级，故按零尝试记入并在本节说明。
