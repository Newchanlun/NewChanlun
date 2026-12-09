# W4 批 5 结论对账核对底稿（#2708 FM-25、#2709 FM-34）

基线提交：`2663371682bef0190d9b2f47372d38bd724701f3`（PR #2726 squash 合入主干）。

本底稿逐条核对 `draft-2708.md` 与 `draft-2709.md` 中出现的全部全限定名（含命名空间拼写、所在文件路径、声明起始行号与声明关键字），并列出起草过程中拿不准的结论类别与表述。

## 一、#2708（FM-25）全限定名核对表（共 96 项）

| 全限定名 | 文件路径:行号 | 声明关键字 |
|---|---|---|
| `Chan.Defs.Center.thirdAt` | `formal_math/Chan/Defs/Center/Center.lean:138` | `def` |
| `Chan.Proofs.SignalBasics.thirdPoint_implies_thirdAt` | `formal_math/Chan/Proofs/SignalBasics.lean:194` | `theorem` |
| `Chan.Proofs.SignalBasics.isThirdBuy_implies_thirdAt` | `formal_math/Chan/Proofs/SignalBasics.lean:218` | `theorem` |
| `Chan.Proofs.SignalBasics.isThirdSell_implies_thirdAt` | `formal_math/Chan/Proofs/SignalBasics.lean:228` | `theorem` |
| `Chan.Proofs.SignalBasics.isPseudoThirdBuy_implies_thirdAt` | `formal_math/Chan/Proofs/SignalBasics.lean:238` | `theorem` |
| `Chan.Proofs.SignalBasics.isPseudoThirdSell_implies_thirdAt` | `formal_math/Chan/Proofs/SignalBasics.lean:248` | `theorem` |
| `ChanTest.SignalWitnesses.premise_witness_third_and_pseudo_both_sides` | `formal_math/ChanTest/SignalWitnesses.lean:440` | `theorem` |
| `Chan.Proofs.SecondPointCandidatesAgreement.firstPoint_implies_completedTurnNoDiv` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean:45` | `theorem` |
| `Chan.Proofs.SecondPointCandidatesAgreement.firstPoint_implies_localTurnAnchor` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean:76` | `theorem` |
| `Chan.Proofs.SecondPointCandidatesAgreement.firstPoint_implies_recent_some` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean:105` | `theorem` |
| `Chan.Proofs.SignalBasics.firstPoint_implies_structure_and_judge` | `formal_math/Chan/Proofs/SignalBasics.lean:278` | `theorem` |
| `ChanTest.SignalWitnesses.strongest_dual_view_third_buy_coincide` | `formal_math/ChanTest/SignalWitnesses.lean:119` | `theorem` |
| `ChanTest.SignalWitnesses.premise_witness_first_and_second_sell` | `formal_math/ChanTest/SignalWitnesses.lean:426` | `theorem` |
| `Chan.Proofs.SecondPointCandidatesDefs.main_none_of_not_firstPoint` | `formal_math/Chan/Proofs/SecondPointCandidatesDefs.lean:456` | `theorem` |
| `Chan.Proofs.SignalBasics.secondStrength_some_implies_firstPoint` | `formal_math/Chan/Proofs/SignalBasics.lean:329` | `theorem` |
| `Chan.Proofs.SignalBasics.isSecondBuy_implies_isFirstBuy` | `formal_math/Chan/Proofs/SignalBasics.lean:360` | `theorem` |
| `Chan.Proofs.SignalBasics.isSecondSell_implies_isFirstSell` | `formal_math/Chan/Proofs/SignalBasics.lean:370` | `theorem` |
| `ChanTest.SignalWitnesses.fixture_second_strength_three_tiers_ok` | `formal_math/ChanTest/SignalWitnesses.lean:542` | `theorem` |
| `Chan.Proofs.SignalBasics.secondStrength_strongest_implies_departure_ge_seed_add_three` | `formal_math/Chan/Proofs/SignalBasics.lean:383` | `theorem` |
| `Chan.Proofs.DirectionReadersCoupling.firstPoint_oscillation_disjoint` | `formal_math/Chan/Proofs/DirectionReadersCoupling.lean:52` | `theorem` |
| `Chan.Proofs.DirectionReadersCoupling.oscillation_buy_sell_disjoint` | `formal_math/Chan/Proofs/DirectionReadersCoupling.lean:65` | `theorem` |
| `Chan.Proofs.DirectionReadersCoupling.firstPoint_buy_sell_disjoint` | `formal_math/Chan/Proofs/DirectionReadersCoupling.lean:87` | `theorem` |
| `Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq` | `formal_math/Chan/Proofs/DirectionReadersDefs.lean:166` | `theorem` |
| `Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq` | `formal_math/Chan/Proofs/DirectionReadersDefs.lean:211` | `theorem` |
| `Chan.Proofs.SignalBasics.firstPoint_secondStrength_disjoint` | `formal_math/Chan/Proofs/SignalBasics.lean:481` | `theorem` |
| `Chan.Proofs.SignalBasics.firstPoint_thirdPoint_disjoint` | `formal_math/Chan/Proofs/SignalBasics.lean:494` | `theorem` |
| `Chan.Proofs.SignalBasics.secondStrength_thirdPoint_disjoint` | `formal_math/Chan/Proofs/SignalBasics.lean:502` | `theorem` |
| `Chan.Proofs.SignalBasics.secondStrength_oscillationPoint_disjoint` | `formal_math/Chan/Proofs/SignalBasics.lean:512` | `theorem` |
| `Chan.Proofs.SignalBasics.thirdPoint_oscillationPoint_disjoint` | `formal_math/Chan/Proofs/SignalBasics.lean:521` | `theorem` |
| `Chan.Proofs.SignalBasics.secondStrength_buy_sell_disjoint` | `formal_math/Chan/Proofs/SignalBasics.lean:529` | `theorem` |
| `Chan.Proofs.SignalBasics.thirdPoint_buy_sell_disjoint` | `formal_math/Chan/Proofs/SignalBasics.lean:563` | `theorem` |
| `Chan.Proofs.SignalBasics.strongest_not_same_center_thirdAt` | `formal_math/Chan/Proofs/SignalBasics.lean:578` | `theorem` |
| `Chan.Proofs.SignalBasics.strongest_thirdPoint_on_extended_view` | `formal_math/Chan/Proofs/SignalBasics.lean:997` | `theorem` |
| `Chan.Proofs.SignalBasics.thirdPoint_depth_partition` | `formal_math/Chan/Proofs/SignalBasics.lean:258` | `theorem` |
| `Chan.Proofs.SignalBasics.StructuralCompletenessR1` | `formal_math/Chan/Proofs/SignalBasics.lean:37` | `def` |
| `Chan.Proofs.SignalBasics.StructuralCompletenessR2` | `formal_math/Chan/Proofs/SignalBasics.lean:48` | `def` |
| `Chan.Proofs.SignalBasics.structuralCompletenessR1_false` | `formal_math/Chan/Proofs/SignalBasics.lean:962` | `theorem` |
| `Chan.Proofs.SignalBasics.structuralCompletenessR2_false` | `formal_math/Chan/Proofs/SignalBasics.lean:978` | `theorem` |
| `ChanTest.SignalWitnesses.completeness_structural_consolidation_counterexample` | `formal_math/ChanTest/SignalWitnesses.lean:186` | `theorem` |
| `ChanTest.SignalWitnesses.consolidation_end_signal_in_alt_ledger` | `formal_math/ChanTest/SignalWitnesses.lean:299` | `theorem` |
| `ChanTest.SignalWitnesses.nondiv_trend_end_reading_sensitive` | `formal_math/ChanTest/SignalWitnesses.lean:249` | `theorem` |
| `Chan.Proofs.RhythmTimelineBasics.reorigin?_isSome_iff` | `formal_math/Chan/Proofs/RhythmTimelineBasics.lean:495` | `theorem` |
| `Chan.Proofs.RhythmTimelineBasics.reorigin?_fields` | `formal_math/Chan/Proofs/RhythmTimelineBasics.lean:500` | `theorem` |
| `Chan.Proofs.RhythmTimelineBasics.firstPointAt_le_length` | `formal_math/Chan/Proofs/RhythmTimelineBasics.lean:542` | `theorem` |
| `Chan.Proofs.SignalBasics.recent_spec` | `formal_math/Chan/Proofs/SignalBasics.lean:63` | `theorem` |
| `Chan.Proofs.SignalBasics.recent_mono` | `formal_math/Chan/Proofs/SignalBasics.lean:90` | `theorem` |
| `Chan.Proofs.SignalBasics.prices?_isSome_iff` | `formal_math/Chan/Proofs/SignalBasics.lean:105` | `theorem` |
| `Chan.Proofs.SignalBasics.prices?_eq_some_spec` | `formal_math/Chan/Proofs/SignalBasics.lean:110` | `theorem` |
| `Chan.Proofs.SignalBasics.phaseAt_isSome_iff` | `formal_math/Chan/Proofs/SignalBasics.lean:126` | `theorem` |
| `Chan.Proofs.SignalBasics.phaseAt_origin` | `formal_math/Chan/Proofs/SignalBasics.lean:149` | `theorem` |
| `Chan.Proofs.SignalBasics.cut_zero_no_signal` | `formal_math/Chan/Proofs/SignalBasics.lean:165` | `theorem` |
| `ChanTest.SignalWitnesses.premise_witness_recent_and_rhythm` | `formal_math/ChanTest/SignalWitnesses.lean:626` | `theorem` |
| `Chan.Proofs.DirectionReadersStructure.oscillationPointWith_mirror` | `formal_math/Chan/Proofs/DirectionReadersStructure.lean:262` | `theorem` |
| `Chan.Proofs.DirectionReadersStructure.firstPointWith_mirror` | `formal_math/Chan/Proofs/DirectionReadersStructure.lean:383` | `theorem` |
| `Chan.Proofs.SecondPointCandidatesMirror.firstPoint_mirror` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:206` | `theorem` |
| `Chan.Proofs.SecondPointCandidatesMirror.secondStrengthCore_mirror` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:368` | `theorem` |
| `Chan.Proofs.SecondPointCandidatesMirror.secondStrength_main_mirror` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:463` | `theorem` |
| `Chan.Proofs.SignalBasics.thirdGeometry_mirror` | `formal_math/Chan/Proofs/SignalBasics.lean:657` | `theorem` |
| `Chan.Proofs.SignalBasics.thirdPoint_mirror` | `formal_math/Chan/Proofs/SignalBasics.lean:699` | `theorem` |
| `Chan.Proofs.SignalBasics.isThirdBuy_mirror` | `formal_math/Chan/Proofs/SignalBasics.lean:706` | `theorem` |
| `Chan.Proofs.SignalBasics.isPseudoThirdBuy_mirror` | `formal_math/Chan/Proofs/SignalBasics.lean:714` | `theorem` |
| `Chan.Proofs.SignalBasics.isConfirmedOscillation_mirror` | `formal_math/Chan/Proofs/SignalBasics.lean:724` | `theorem` |
| `Chan.Proofs.SignalBasics.constructionOutcome?_mirror` | `formal_math/Chan/Proofs/SignalBasics.lean:779` | `theorem` |
| `Chan.Proofs.SignalBasics.rhythmAt?_mirror` | `formal_math/Chan/Proofs/SignalBasics.lean:823` | `theorem` |
| `Chan.Proofs.SignalBasics.rhythmDual` | `formal_math/Chan/Proofs/SignalBasics.lean:28` | `def` |
| `ChanTest.SignalWitnesses.premise_witness_dual_decomp_mirror` | `formal_math/ChanTest/SignalWitnesses.lean:492` | `theorem` |
| `Chan.Proofs.RhythmBasics.rhythm_step` | `formal_math/Chan/Proofs/RhythmBasics.lean:531` | `theorem` |
| `Chan.Proofs.RhythmBasics.rhythm_middle_absorbing` | `formal_math/Chan/Proofs/RhythmBasics.lean:598` | `theorem` |
| `Chan.Proofs.RhythmBasics.constructionOutcome?_sides_exclusive` | `formal_math/Chan/Proofs/RhythmBasics.lean:364` | `theorem` |
| `Chan.Proofs.RhythmTimelineBasics.rhythmTimeline_latestPoint_step` | `formal_math/Chan/Proofs/RhythmTimelineBasics.lean:902` | `theorem` |
| `Chan.Proofs.RhythmTimelineBasics.faithful_active` | `formal_math/Chan/Proofs/RhythmTimelineBasics.lean:972` | `theorem` |
| `Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_policy_eq_of_noOverlap` | `formal_math/Chan/Proofs/RhythmTimelineBasics.lean:1106` | `theorem` |
| `ChanTest.SignalWitnesses.phase_non_monotone_osc_dep_osc` | `formal_math/ChanTest/SignalWitnesses.lean:48` | `theorem` |
| `ChanTest.SignalWitnesses.same_rule_two_decomps_opposite_thirdSell` | `formal_math/ChanTest/SignalWitnesses.lean:325` | `theorem` |
| `ChanTest.SignalWitnesses.same_rule_two_decomps_opposite_thirdSell_full` | `formal_math/ChanTest/SignalWitnesses.lean:349` | `theorem` |
| `ChanTest.SignalWitnesses.fm82_bottom_views_opposite_thirdSell_at_9` | `formal_math/ChanTest/SignalWitnesses.lean:362` | `theorem` |
| `Chan.Audit.Separation.Fm82SecondBuy.v4WeakButV1Rejects` | `formal_math/Chan/Audit/Separation/Fm82SecondBuy.lean:133` | `theorem` |
| `ChanTest.SignalWitnesses.v4_vs_v1_min_length_ten` | `formal_math/ChanTest/SignalWitnesses.lean:371` | `theorem` |
| `Chan.Audit.Cases.Fm82BottomThirdSell.thirdSellThenNonBreakingSecondBuy` | `formal_math/Chan/Audit/Cases/Fm82BottomThirdSell.lean:29` | `theorem` |
| `Chan.Audit.Cases.Fm82BottomThirdSell.integerProjectionExact` | `formal_math/Chan/Audit/Cases/Fm82BottomThirdSell.lean:54` | `theorem` |
| `Chan.Audit.Cases.Fm82BottomThirdSell.computedScenarioSeparates` | `formal_math/Chan/Audit/Cases/Fm82BottomThirdSell.lean:64` | `theorem` |
| `Chan.Audit.Cases.Fm82BottomThirdSell.literalSeparationFromHistory` | `formal_math/Chan/Audit/Cases/Fm82BottomThirdSell.lean:71` | `theorem` |
| `Chan.Audit.Separation.Fm82ThirdPoints.destroyedButEntryOutside` | `formal_math/Chan/Audit/Separation/Fm82ThirdPoints.lean:115` | `theorem` |
| `Chan.Audit.Separation.Fm82ThirdPoints.destroyedButNotListed` | `formal_math/Chan/Audit/Separation/Fm82ThirdPoints.lean:125` | `theorem` |
| `Chan.Audit.Separation.Fm82ThirdPoints.destroyedButOnlyPseudo` | `formal_math/Chan/Audit/Separation/Fm82ThirdPoints.lean:135` | `theorem` |
| `Chan.Audit.Separation.Fm82ThirdPoints.fixedPairSeparates` | `formal_math/Chan/Audit/Separation/Fm82ThirdPoints.lean:98` | `theorem` |
| `Chan.Defs.Signal.StageLedger` | `formal_math/Chan/Defs/Signal/Phase.lean:41` | `structure` |
| `Chan.Defs.Signal.Decomposition` | `formal_math/Chan/Defs/Signal/Phase.lean:66` | `structure` |
| `Chan.Defs.Dynamics.DivFrame` | `formal_math/Chan/Defs/Dynamics/Divergence.lean:47` | `structure` |
| `ChanTest.SignalWitnesses.fixture_transition_only_ok` | `formal_math/ChanTest/SignalWitnesses.lean:509` | `theorem` |
| `ChanTest.SignalWitnesses.fixture_oscillation_both_ok` | `formal_math/ChanTest/SignalWitnesses.lean:527` | `theorem` |
| `ChanTest.SignalWitnesses.fixture_divframe_trend_ok` | `formal_math/ChanTest/SignalWitnesses.lean:571` | `theorem` |
| `ChanTest.SignalWitnesses.fixture_divframe_consol_ok` | `formal_math/ChanTest/SignalWitnesses.lean:612` | `theorem` |
| `Chan.Defs.Level.classifyTrend` | `formal_math/Chan/Defs/Level/TrendType.lean:46` | `def` |
| `Chan.Defs.Signal.firstPoint` | `formal_math/Chan/Defs/Signal/Points.lean:73` | `def` |
| `Chan.Defs.Signal.thirdPoint` | `formal_math/Chan/Defs/Signal/Points.lean:173` | `def` |

## 二、#2709（FM-34）全限定名核对表（共 62 项）

| 全限定名 | 文件路径:行号 | 声明关键字 |
|---|---|---|
| `Chan.Defs.Alt.AltSeq.alternating` | `formal_math/Chan/Defs/Alt/Basic.lean:81` | `field` |
| `Chan.Proofs.BaseInstanceBasics.baseInterface_output_alternating` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:1043` | `theorem` |
| `Chan.Proofs.SegLand.pipeline_main_wellformed_and_m4_exact` | `formal_math/Chan/Proofs/SegLandPipeline.lean:155` | `theorem` |
| `Chan.Proofs.SegLand.pipeline_nonmain_m4_exact` | `formal_math/Chan/Proofs/SegLandPipeline.lean:212` | `theorem` |
| `Chan.Proofs.BaseInstanceBasics.HasStrictPriceDir` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:42` | `def` |
| `Chan.Proofs.BaseInstanceBasics.IsZigzagAlt` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:36` | `def` |
| `Chan.Defs.Alt.Zigzag` | `formal_math/Chan/Defs/Alt/Zigzag.lean:24` | `abbrev` |
| `Chan.Proofs.BaseInstanceBasics.HasJoinedEndpoints` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:47` | `def` |
| `Chan.Proofs.BaseInstanceBasics.priceDir_chain_of_strictPriceDir` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:1049` | `theorem` |
| `Chan.Proofs.BaseInstanceBasics.directPivots_kind_alternating` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:1071` | `theorem` |
| `Chan.Proofs.BaseInstanceBasics.priceRuns_strictPriceDir` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:1113` | `theorem` |
| `Chan.Proofs.BaseInstanceBasics.segmentBase_strictPriceDir_and_joined` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:1139` | `theorem` |
| `Chan.Proofs.BaseInstanceBasics.fractalDirectBase_strictPriceDir_zigzag_joined` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:1180` | `theorem` |
| `Chan.Proofs.BaseInstanceBasics.klineOverlapBase_strictPriceDir_zigzag_joined` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:1217` | `theorem` |
| `Chan.Proofs.BaseInstanceBasics.tickBase_strictPriceDir_zigzag_joined_spans` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:1232` | `theorem` |
| `ChanTest.BaseInstanceWitnesses.segmentBase_not_zigzag_all_configs` | `formal_math/ChanTest/BaseInstanceWitnesses.lean:93` | `theorem` |
| `ChanTest.BaseInstanceWitnesses.raw_priceRuns_without_normalize_not_zigzag` | `formal_math/ChanTest/BaseInstanceWitnesses.lean:114` | `theorem` |
| `ChanTest.BaseInstanceWitnesses.klineOverlapBase_adjacent_spans_overlap` | `formal_math/ChanTest/BaseInstanceWitnesses.lean:127` | `theorem` |
| `ChanTest.BaseInstanceWitnesses.fourBases_empty_on_flat_inputs` | `formal_math/ChanTest/BaseInstanceWitnesses.lean:136` | `theorem` |
| `ChanTest.BaseInstanceWitnesses.fourBases_nonempty_alternating_witnesses` | `formal_math/ChanTest/BaseInstanceWitnesses.lean:162` | `theorem` |
| `Chan.Defs.Base.BaseInterface` | `formal_math/Chan/Defs/Base/Instance.lean:46` | `structure` |
| `Chan.Defs.Base.segmentBase` | `formal_math/Chan/Defs/Base/Instance.lean:54` | `def` |
| `Chan.Defs.Base.fractalDirectBase` | `formal_math/Chan/Defs/Base/Instance.lean:73` | `def` |
| `Chan.Defs.Base.klineOverlapBase` | `formal_math/Chan/Defs/Base/Instance.lean:128` | `def` |
| `Chan.Defs.Base.tickBase` | `formal_math/Chan/Defs/Base/Instance.lean:135` | `def` |
| `Chan.Proofs.BaseInstanceBasics.fourBases_empty_input_nil` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:1295` | `theorem` |
| `Chan.Proofs.SegLand.segmentBase_eq_nil_of_le` | `formal_math/Chan/Proofs/SegLandPipeline.lean:41` | `theorem` |
| `Chan.Proofs.BaseInstanceBasics.baseLevel_atMost_preorder` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:1307` | `theorem` |
| `Chan.Defs.Base.BaseLevel.atMost` | `formal_math/Chan/Defs/Base/Instance.lean:28` | `def` |
| `ChanTest.BaseInstanceWitnesses.baseLevel_atMost_witness` | `formal_math/ChanTest/BaseInstanceWitnesses.lean:305` | `theorem` |
| `Chan.Proofs.SegmentBasics.fm33_raw_confirmed_seg_erased_after_delay` | `formal_math/Chan/Proofs/SegmentBasics.lean:9252` | `theorem` |
| `Chan.Proofs.CanonicalTower.localCanonical_carry_param_eq` | `formal_math/Chan/Proofs/CanonicalTowerExistence.lean:263` | `theorem` |
| `Chan.Proofs.CanonicalTower.localCanonical_nocap_eq` | `formal_math/Chan/Proofs/CanonicalTowerExistence.lean:269` | `theorem` |
| `Chan.Proofs.LivenessBasics.three_pow_rows_le` | `formal_math/Chan/Proofs/LivenessBasics.lean:553` | `theorem` |
| `Chan.Proofs.AltBasics.altSeq_dir_eq_iff_parity` | `formal_math/Chan/Proofs/AltBasics.lean:182` | `theorem` |
| `Chan.Proofs.BaseInstanceBasics.segmentBase_localCanonical_carry_eq` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:1328` | `theorem` |
| `Chan.Proofs.BaseInstanceBasics.fractalDirectBase_localCanonical_carry_eq` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:1339` | `theorem` |
| `Chan.Proofs.BaseInstanceBasics.klineOverlapBase_localCanonical_carry_eq` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:1349` | `theorem` |
| `Chan.Proofs.BaseInstanceBasics.tickBase_localCanonical_carry_eq` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:1359` | `theorem` |
| `ChanTest.BaseInstanceWitnesses.fourBases_core_instantiation_witnesses` | `formal_math/ChanTest/BaseInstanceWitnesses.lean:318` | `theorem` |
| `Chan.Audit.Separation.Fm84BasesAndRules.differentBasesDifferentDepth` | `formal_math/Chan/Audit/Separation/Fm84BasesAndRules.lean:43` | `theorem` |
| `Chan.Audit.Separation.Fm80Base.firstCentersFromOneFeed` | `formal_math/Chan/Audit/Separation/Fm80Base.lean:32` | `theorem` |
| `ChanTest.BaseInstanceWitnesses.levelOfTower` | `formal_math/ChanTest/BaseInstanceWitnesses.lean:58` | `def` |
| `ChanTest.BaseInstanceWitnesses.same_bars_nonempty_segment_vs_fractal_kline_levels` | `formal_math/ChanTest/BaseInstanceWitnesses.lean:225` | `theorem` |
| `ChanTest.BaseInstanceWitnesses.same_ticks_three_bases_three_levels` | `formal_math/ChanTest/BaseInstanceWitnesses.lean:288` | `theorem` |
| `Chan.Proxy.macdSeq` | `formal_math/Chan/Proxy/Macd.lean:38` | `def` |
| `Chan.Proofs.BaseInstanceBasics.coarseClose` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:52` | `def` |
| `Chan.Proxy.MacdParams.firstValue` | `formal_math/Chan/Proxy/Macd.lean:24` | `def` |
| `Chan.Audit.Math.Fm84M14.refutePointwiseSignEquiv` | `formal_math/Chan/Audit/Math/Fm84M14.lean:208` | `theorem` |
| `Chan.Audit.Math.Fm84M14.proxyOnTwoPrices` | `formal_math/Chan/Audit/Math/Fm84M14.lean:25` | `theorem` |
| `Chan.Proofs.ProxyKernel.fine_paths_agree_on_coarse_samples` | `formal_math/Chan/Proofs/ProxyKernel.lean:1082` | `theorem` |
| `Chan.Proofs.ProxyKernel.fine_ema_separates` | `formal_math/Chan/Proofs/ProxyKernel.lean:1088` | `theorem` |
| `ChanTest.ProxyKernelWitnesses.fine_macd_hist_separates` | `formal_math/ChanTest/ProxyKernelMacdWitnesses.lean:14` | `theorem` |
| `Chan.Proofs.BaseInstanceBasics.coarseClose_fineZero_eq_fineLeadPulse` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:1374` | `theorem` |
| `Chan.Proofs.BaseInstanceBasics.fineZero` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:56` | `def` |
| `Chan.Proofs.BaseInstanceBasics.fineLeadPulse` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:60` | `def` |
| `Chan.Proofs.BaseInstanceBasics.proxy_macdSeq_dif_separates_on_same_coarseClose` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:1385` | `theorem` |
| `Chan.Proofs.BaseInstanceBasics.proxy_macdSeq_hist_separates_on_same_coarseClose` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:1398` | `theorem` |
| `Chan.Proofs.BaseInstanceBasics.proxy_fine_macd_ne_coarse_macd` | `formal_math/Chan/Proofs/BaseInstanceBasics.lean:1424` | `theorem` |
| `ChanTest.BaseInstanceWitnesses.proxy_macdSeq_leadPulse_separates_k2_k5` | `formal_math/ChanTest/BaseInstanceWitnesses.lean:342` | `theorem` |
| `ChanTest.BaseInstanceWitnesses.proxy_macdSeq_sig1_hist_zero_boundary` | `formal_math/ChanTest/BaseInstanceWitnesses.lean:366` | `theorem` |
| `ChanTest.BaseInstanceWitnesses.proxy_macdSeq_single_impulse_cancels_dif_at_2_5` | `formal_math/ChanTest/BaseInstanceWitnesses.lean:381` | `theorem` |

## 三、拿不准

1. **#2708 第 6 项与第 8b 项的结论类别（`部分完成` 与 `未决` 之分）**：两项在跨级别本体上均属形状未定，本票只交付了单层内深度分界 `Chan.Proofs.SignalBasics.thirdPoint_depth_partition`（第 6 项）与单层内买卖镜像 7 条定理（第 8b 项）。草稿按「单层部分已交付、跨级本体未定」标为 `部分完成` 并在文中显式说明「不构成跨级本体」；若从严按「跨级本体完全未立项」计，这两项也可标为 `未决`。
2. **#2708 第 7 项的结论类别（`反例（内核见证）` 与 `未决` 之分）**：本票已证明两种读法下各存在反例分解（`structuralCompletenessR1_false`、`structuralCompletenessR2_false`）并入库三条内核见证，但在否定读法之外尚未找到更贴近票面且成立的读法。为避免读者误读为原命题成立，草稿照 `#2696` 第 4a、4b 项体例标为 `反例（内核见证）`（其中两项存在性否证定理在 `SignalBasics.lean` 中由私有构造 `r2Stage` 与一般论证证出，并非纯 `decide +kernel`）；若强调「尚未找到正面成立读法」则亦可能考虑标 `未决`。
3. **#2708 第 10b 项的结论类别（`定理，附反例` 与 `主干已有，附反例` 之分）**：版本一与版本四的 10 段分离判例在主干已由 `Chan.Audit.Separation.Fm82SecondBuy.v4WeakButV1Rejects` 承担，本票新增了 `10 ≤ d.steps.length` 一般下界（`secondStrength_some_implies_firstPoint`）与长度 10 核验见证 `v4_vs_v1_min_length_ten`。草稿因主干原缺「最小段数」一般证明而标为 `定理，附反例`；若以主干判例为主体则也可标 `主干已有，附反例`。
4. **#2708 第 12 项的结论类别（`部分完成` 与 `定理` 之分）**：本票已核实账本即 `Chan.Defs.Signal.StageLedger` 并在 `formal_math/ChanTest/SignalWitnesses.lean` 入库五组手给夹具及其内核验证定理，但反例先行报告指出仅后两组已封装 `DivFrame`，且缺卖侧趋势背驰 `DivFrame`、多完成块账本、深度 0 完成块账本、非单点段原始价列及跨级别夹具。草稿从严标为 `部分完成`；若按反例先行将其列为非阻断观察且票面只要求「定夹具覆盖哪些阶段形状并入 `ChanTest/`」理解，也可视作已完成，但八类标签里无单独「见证」类别。
5. **#2709 第 2 项的结论类别（`部分完成` 与 `定理`、`主干已有` 之分）**：现行受锁 `Chan.Defs.Base.BaseInterface` 仅含 `Input` 与 `build` 两字段、无接口律，四个基底定义本身在类型层即满足；本票另证的 `fourBases_empty_input_nil` 与 `baseLevel_atMost_preorder` 属空输入与级别序性质，并非接口律。草稿标为 `部分完成` 并注明要让「满足基底接口」有实质内容需另立 `decl` 票；若按现行声明口径认为类型层即已完全满足，则可能标 `主干已有` 或 `定理`，但易被误读为已证出接口律。
6. **#2709 第 3b 项的结论类别（`不列（票面排除）` 与 `未决` 之分）**：票面第 3 项原文同时写了「把核心定理改写成对任意基底的版本不在本票，登记为未决并写明缺什么」。草稿拆出 3b 标为 `不列（票面排除）` 并照实写明所缺前置（接口律与 `History` 前缀流到异构 `b.Input` 的受锁适配层）；若按票面后半句也可标 `未决`。
7. **#2709 第 4 项的结论类别（`主干已有，附反例` 与 `反例（内核见证）` 之分）**：本项要的是「同一段走势在两种基底下级别名不同的见证」，主干已有 `Chan.Audit.Separation.Fm84BasesAndRules.differentBasesDifferentDepth`（空底退化），本票在 `formal_math/ChanTest/BaseInstanceWitnesses.lean` 新增两条非空多基底内核见证。八类标签中无单独「见证」类别，草稿标为 `主干已有，附反例` 以标明主干已有与新增见证的承接关系；若强调新增的两条非空见证为主体也可标 `反例（内核见证）`（但语义上属于分离见证而非否证假命题）。
8. **#2709 第 5 项的结论类别（`定理，附反例` 与 `部分完成`、`反例（内核见证）` 之分）**：本项票面目标本身是否定命题（「……的说法不成立」），本票在主干 `Chan.Proxy.macdSeq` 上以 `proxy_fine_macd_ne_coarse_macd` 给出全参数否证定理并附三条内核见证，但细周期参数限定在首值播种 `Chan.Proxy.MacdParams.firstValue`、采样限定在 `coarseClose`、比较口径为逐点相等，任意播种细周期版本未写成陈述。草稿标为 `定理，附反例` 并在句首写明口径限定；若以「缺任意播种版本」为由从严判定，也可标 `部分完成`，或按否证性质标 `反例（内核见证）`。
