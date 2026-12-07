# 十二项的实物与锁边界

依据提交 2a84466a7c 的源码声明与 3564 键 JSON 精确匹配。“否”是未入锁，不是未入库。字段和生成项另见 F2 直接依赖表。

## 1

|全限定名|位置|受锁|
|:--|:--|:--|
| `Chan.Defs.Signal.firstPoint` | Chan/Defs/Signal/Points.lean:73 | 是 |
| `Chan.Defs.Signal.StrengthJudge` | Chan/Defs/Signal/Points.lean:15 | 是 |
| `Chan.Defs.Dynamics.divJudge` | Chan/Defs/Dynamics/Divergence.lean:223 | 是 |
| `Chan.Defs.Dynamics.DivJudgeIndepOfIndex` | Chan/Defs/Dynamics/Divergence.lean:264 | 是 |
| `Chan.Proofs.DirectionReadersDefs.DirReader` | Chan/Proofs/DirectionReadersDefs.lean:66 | 否 |
| `Chan.Proofs.DirectionReadersDefs.readOpen` | Chan/Proofs/DirectionReadersDefs.lean:70 | 否 |
| `Chan.Proofs.DirectionReadersDefs.readClose` | Chan/Proofs/DirectionReadersDefs.lean:75 | 否 |
| `Chan.Proofs.DirectionReadersDefs.readPrice` | Chan/Proofs/DirectionReadersDefs.lean:80 | 否 |
| `Chan.Proofs.DirectionReadersDefs.readOpenClose` | Chan/Proofs/DirectionReadersDefs.lean:85 | 否 |
| `Chan.Proofs.DirectionReadersDefs.readOpenPrice` | Chan/Proofs/DirectionReadersDefs.lean:93 | 否 |
| `Chan.Proofs.DirectionReadersDefs.readClosePrice` | Chan/Proofs/DirectionReadersDefs.lean:101 | 否 |
| `Chan.Proofs.DirectionReadersDefs.readAllThree` | Chan/Proofs/DirectionReadersDefs.lean:109 | 否 |
| `Chan.Proofs.DirectionReadersDefs.firstPointWith` | Chan/Proofs/DirectionReadersDefs.lean:124 | 否 |
| `Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq` | Chan/Proofs/DirectionReadersDefs.lean:166 | 否 |
| `Chan.Proofs.DirectionReadersDefs.firstPointNoConnDir` | Chan/Proofs/DirectionReadersDefs.lean:143 | 否 |
| `Chan.Proofs.DirectionReadersDefs.firstPoint_noConnDir` | Chan/Proofs/DirectionReadersDefs.lean:160 | 否 |
| `Chan.Proofs.DirectionReadersDefs.c9` | Chan/Proofs/DirectionReadersDefs.lean:343 | 否 |
| `Chan.Proofs.DirectionReadersDefs.c9_implies_c8` | Chan/Proofs/DirectionReadersDefs.lean:360 | 否 |
| `Chan.Proofs.DirectionReadersDefs.c9_eq_c8` | Chan/Proofs/DirectionReadersDefs.lean:374 | 否 |
| `ChanTest.Fm2555BridgeFramesWitnesses.P33.verified_t` | ChanTest/Fm2555BridgeFramesWitnesses.lean:141 | 否 |
| `ChanTest.Fm2555BridgeFramesWitnesses.P49.verified_t` | ChanTest/Fm2555BridgeFramesWitnesses.lean:244 | 否 |
| `Chan.Proofs.DirectionReadersStructure.firstPointWith_mirror` | Chan/Proofs/DirectionReadersStructure.lean:383 | 否 |

## 2

|全限定名|位置|受锁|
|:--|:--|:--|
| `Chan.Defs.Signal.oscillationPoint` | Chan/Defs/Signal/Points.lean:220 | 是 |
| `Chan.Defs.Signal.isConfirmedOscillationBuy` | Chan/Defs/Signal/Points.lean:253 | 是 |
| `Chan.Defs.Signal.isConfirmedOscillationSell` | Chan/Defs/Signal/Points.lean:270 | 是 |
| `Chan.Proofs.DirectionReadersDefs.oscillationPointWith` | Chan/Proofs/DirectionReadersDefs.lean:199 | 否 |
| `Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq` | Chan/Proofs/DirectionReadersDefs.lean:211 | 否 |
| `Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith` | Chan/Proofs/DirectionReadersDefs.lean:238 | 否 |
| `Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith` | Chan/Proofs/DirectionReadersDefs.lean:245 | 否 |
| `Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith_main_eq` | Chan/Proofs/DirectionReadersDefs.lean:252 | 否 |
| `Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith_main_eq` | Chan/Proofs/DirectionReadersDefs.lean:265 | 否 |
| `Chan.Proofs.DirectionReadersCoupling.oscillation_open_blocks_confirmation_on_even` | Chan/Proofs/DirectionReadersCoupling.lean:154 | 否 |
| `Chan.Proofs.DirectionReadersCoupling.oscillation_close_guarantees_confirmation` | Chan/Proofs/DirectionReadersCoupling.lean:189 | 否 |
| `ChanTest.Fm2555CouplingWitnesses.osc_open_blocks_confirmed_witness` | ChanTest/Fm2555CouplingWitnesses.lean:81 | 否 |
| `ChanTest.Fm2555CouplingWitnesses.osc_next_restore_23segs` | ChanTest/Fm2555CouplingWitnesses.lean:114 | 否 |

## 3

|全限定名|位置|受锁|
|:--|:--|:--|
| `Chan.Defs.Alt.Seg` | Chan/Defs/Alt/Basic.lean:44 | 是 |
| `Chan.Defs.Alt.Seg.ofBounds` | Chan/Defs/Alt/Basic.lean:97 | 是 |
| `Chan.Defs.Alt.Seg.mapEmb` | Chan/Defs/Alt/Basic.lean:71 | 是 |
| `Chan.Defs.Alt.dualSeg` | Chan/Defs/Alt/Basic.lean:62 | 是 |
| `Chan.Defs.Signal.Decomposition` | Chan/Defs/Signal/Phase.lean:66 | 是 |
| `Chan.Defs.Signal.Decomposition.ofTowerStage?` | Chan/Defs/Signal/Phase.lean:108 | 是 |
| `Chan.Defs.Level.BlockRule.coarsen` | Chan/Defs/Level/Rule.lean:81 | 是 |
| `Chan.Defs.Level.Stage.ascend` | Chan/Defs/Level/Tower.lean:24 | 是 |
| `Chan.Defs.Level.LevelTower.closingDir?` | Chan/Defs/Level/Tower.lean:74 | 是 |
| `Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq` | Chan/Proofs/TowerCloseout.lean:34 | 否 |
| `Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd` | Chan/Proofs/DirectionReadersStructure.lean:974 | 否 |
| `Chan.Proofs.DirectionReadersStructure.tower_seam_alternates` | Chan/Proofs/DirectionReadersStructure.lean:1086 | 否 |
| `Chan.Proofs.RealEndpoints.frame_iff` | Chan/Proofs/RealEndpoints.lean:467 | 否 |
| `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_f2Deep` | ChanTest/Fm2555MatrixAndExtraWitnesses.lean:141 | 否 |

## 4

|全限定名|位置|受锁|
|:--|:--|:--|
| `Chan.Defs.Level.sameLevelRule` | Chan/Defs/Level/SameLevel.lean:16 | 是 |
| `Chan.Defs.Level.sameLevelSearchLeadRule` | Chan/Defs/Level/SameLevelSearchLead.lean:21 | 是 |
| `Chan.Defs.Level.noCapRule` | Chan/Defs/Level/NoCap.lean:25 | 是 |
| `Chan.Defs.Level.carryNineRule` | Chan/Defs/Level/CarryNine.lean:181 | 是 |
| `Chan.Defs.Level.cleanSplitRule` | Chan/Defs/Level/CleanSplit.lean:158 | 是 |
| `Chan.Proofs.DirectionReadersDefs.firstPointWith` | Chan/Proofs/DirectionReadersDefs.lean:124 | 否 |
| `Chan.Proofs.DirectionReadersReachability.sameLevel0_firstPoint_false` | Chan/Proofs/DirectionReadersReachability.lean:96 | 否 |
| `Chan.Proofs.DirectionReadersReachability.sameLevelSearchLead0_firstPoint_false` | Chan/Proofs/DirectionReadersReachability.lean:109 | 否 |
| `Chan.Proofs.DirectionReadersReachability.sameLevelSearchLead1_firstPoint_false` | Chan/Proofs/DirectionReadersReachability.lean:122 | 否 |
| `Chan.Proofs.DirectionReadersReachability.noCap_firstPoint_false` | Chan/Proofs/DirectionReadersReachability.lean:527 | 否 |
| `ChanTest.Fm2555TrendReachabilityWitnesses.carryNine_default_and_cleanSplit_firstPoint_33segs` | ChanTest/Fm2555TrendReachabilityWitnesses.lean:134 | 否 |

## 5

|全限定名|位置|受锁|
|:--|:--|:--|
| `Chan.Defs.Dynamics.MakesNewExtreme` | Chan/Defs/Dynamics/Divergence.lean:37 | 是 |
| `Chan.Defs.Dynamics.DivGeometry.passes` | Chan/Defs/Dynamics/Divergence.lean:200 | 是 |
| `Chan.Proofs.DivergenceLimitsExtremeRef.ExtremeRefKind` | Chan/Proofs/DivergenceLimitsExtremeRef.lean:52 | 否 |
| `Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtremeWith` | Chan/Proofs/DivergenceLimitsExtremeRef.lean:67 | 否 |
| `Chan.Proofs.DivergenceLimitsExtremeRef.passesWith` | Chan/Proofs/DivergenceLimitsExtremeRef.lean:88 | 否 |
| `Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtremeWith_earlierOnly_eq` | Chan/Proofs/DivergenceLimitsExtremeRef.lean:95 | 否 |
| `Chan.Proofs.DivergenceLimitsExtremeRef.passesWith_earlierOnly_eq` | Chan/Proofs/DivergenceLimitsExtremeRef.lean:101 | 否 |
| `Chan.Proofs.DivergenceLimitsExtremeRef.c1_eq_c3_of_no_anchor` | Chan/Proofs/DivergenceLimitsExtremeRef.lean:377 | 否 |
| `Chan.Proofs.DivergenceLimitsExtremeRef.all_four_agree_of_earlier_dominates` | Chan/Proofs/DivergenceLimitsExtremeRef.lean:506 | 否 |
| `ChanTest.Fm2556InternalBranchWitnesses.P25.realTrendSeparation` | ChanTest/Fm2556InternalBranchWitnesses.lean:698 | 否 |
| `ChanTest.Fm2556ExtremeRefWitnesses.wit_all_four_not_implies_firstExit_endpoint` | ChanTest/Fm2556ExtremeRefWitnesses.lean:218 | 否 |

## 6

|全限定名|位置|受锁|
|:--|:--|:--|
| `Chan.Defs.Dynamics.DivGeometry.confirmedCase?` | Chan/Defs/Dynamics/Divergence.lean:377 | 是 |
| `Chan.Defs.Dynamics.DivGeometry.consolWindowPair` | Chan/Defs/Dynamics/Divergence.lean:156 | 是 |
| `Chan.Defs.Dynamics.trendEndClassify` | Chan/Defs/Dynamics/Divergence.lean:411 | 是 |
| `Chan.Proofs.DivergenceLimitsInternalBranch.InternalScopeMode` | Chan/Proofs/DivergenceLimitsInternalBranch.lean:45 | 否 |
| `Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith` | Chan/Proofs/DivergenceLimitsInternalBranch.lean:62 | 否 |
| `Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith_zStart_eq` | Chan/Proofs/DivergenceLimitsInternalBranch.lean:104 | 否 |
| `Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith_zStart_eq_repeatOnly` | Chan/Proofs/DivergenceLimitsInternalBranch.lean:350 | 否 |
| `Chan.Proofs.DivergenceLimitsInternalBranch.b1_eq_b4_when_adjacent_centers` | Chan/Proofs/DivergenceLimitsInternalBranch.lean:520 | 否 |
| `Chan.Proofs.DivergenceCloseout.second_branch_entry_always_none` | Chan/Proofs/DivergenceCloseout.lean:293 | 否 |
| `ChanTest.Fm2556InternalBranchWitnesses.confirmedWholeEntry` | ChanTest/Fm2556InternalBranchWitnesses.lean:490 | 否 |
| `ChanTest.Fm2556InternalBranchWitnesses.P25.multiConnection` | ChanTest/Fm2556InternalBranchWitnesses.lean:709 | 否 |
| `ChanTest.Fm2556InternalBranchWitnesses.P25.wholeEntryInternal` | ChanTest/Fm2556InternalBranchWitnesses.lean:721 | 否 |
| `ChanTest.Fm2556InternalBranchWitnesses.P21.entryRefChanges` | ChanTest/Fm2556InternalBranchWitnesses.lean:898 | 否 |
| `ChanTest.Fm2556InternalBranchWitnesses.wit_b4_internal_vs_b1235_reverseThird` | ChanTest/Fm2556InternalBranchWitnesses.lean:304 | 否 |

## 7

|全限定名|位置|受锁|
|:--|:--|:--|
| `Chan.Defs.Dynamics.NestedDivChain` | Chan/Defs/Dynamics/Divergence.lean:466 | 是 |
| `Chan.Defs.Dynamics.StrictNestedDivChain` | Chan/Defs/Dynamics/Divergence.lean:481 | 是 |
| `Chan.Proofs.DivergenceLimitsNestedRightEnd.RightEndPolicy` | Chan/Proofs/DivergenceLimitsNestedRightEnd.lean:46 | 否 |
| `Chan.Proofs.DivergenceLimitsNestedRightEnd.nestedDivChainWith` | Chan/Proofs/DivergenceLimitsNestedRightEnd.lean:71 | 否 |
| `Chan.Proofs.DivergenceLimitsNestedRightEnd.strictNestedDivChainWith` | Chan/Proofs/DivergenceLimitsNestedRightEnd.lean:80 | 否 |
| `Chan.Proofs.DivergenceLimitsNestedRightEnd.PinnedNestedDivChain` | Chan/Proofs/DivergenceLimitsNestedRightEnd.lean:89 | 否 |
| `Chan.Proofs.DivergenceLimitsNestedRightEnd.StrictPinnedNestedDivChain` | Chan/Proofs/DivergenceLimitsNestedRightEnd.lean:97 | 否 |
| `Chan.Proofs.DivergenceLimitsNestedRightEnd.nestedDivChainWith_unconstrained_eq` | Chan/Proofs/DivergenceLimitsNestedRightEnd.lean:103 | 否 |
| `Chan.Proofs.DivergenceLimitsNestedRightEnd.strictNestedDivChainWith_unconstrained_eq` | Chan/Proofs/DivergenceLimitsNestedRightEnd.lean:112 | 否 |
| `Chan.Proofs.DivergenceLimitsNestedRightEnd.nested_n2_n3a_n3b_equiv` | Chan/Proofs/DivergenceLimitsNestedRightEnd.lean:447 | 否 |
| `Chan.Proofs.DivergenceLimitsNestedRightEnd.pinned_implies_unconstrained` | Chan/Proofs/DivergenceLimitsNestedRightEnd.lean:494 | 否 |
| `Chan.Proofs.DivergenceLimitsNestedRightEnd.n1_eq_pinned_of_singleton` | Chan/Proofs/DivergenceLimitsNestedRightEnd.lean:505 | 否 |
| `ChanTest.Fm2556NestedAndLimitsWitnesses.wit_n1_true_n23_false_early_end` | ChanTest/Fm2556NestedAndLimitsWitnesses.lean:181 | 否 |
| `Chan.Proofs.DivergenceCloseout.nestedDivChain_erase` | Chan/Proofs/DivergenceCloseout.lean:171 | 否 |

## 8

|全限定名|位置|受锁|
|:--|:--|:--|
| `Chan.Defs.Limits.BoundedTerminationSpec` | Chan/Defs/Limits/Liveness.lean:65 | 是 |
| `Chan.Proofs.DivergenceLimitsBoundedTerm.BoundedTerminationUniform` | Chan/Proofs/DivergenceLimitsBoundedTerm.lean:58 | 否 |
| `Chan.Proofs.DivergenceLimitsBoundedTerm.BoundedTerminationPerLayer` | Chan/Proofs/DivergenceLimitsBoundedTerm.lean:68 | 否 |
| `Chan.Proofs.DivergenceLimitsBoundedTerm.BoundedTerminationAtDepth` | Chan/Proofs/DivergenceLimitsBoundedTerm.lean:81 | 否 |
| `Chan.Proofs.DivergenceLimitsBoundedTerm.t1_eq_main` | Chan/Proofs/DivergenceLimitsBoundedTerm.lean:92 | 否 |
| `Chan.Proofs.DivergenceLimitsBoundedTerm.t2_iff_forall_t3` | Chan/Proofs/DivergenceLimitsBoundedTerm.lean:112 | 否 |
| `Chan.Proofs.DivergenceLimitsBoundedTerm.t1_implies_t2` | Chan/Proofs/DivergenceLimitsBoundedTerm.lean:103 | 否 |
| `Chan.Proofs.DivergenceLimitsBoundedTerm.t3_of_liveness_and_cap_bridge` | Chan/Proofs/DivergenceLimitsBoundedTerm.lean:290 | 否 |
| `Chan.Proofs.DivergenceLimitsBoundedTerm.CarryCapBridge` | Chan/Proofs/DivergenceLimitsBoundedTerm.lean:276 | 否 |
| `ChanTest.Fm2556NestedAndLimitsWitnesses.wit_geometric_t2_true_t1_false` | ChanTest/Fm2556NestedAndLimitsWitnesses.lean:289 | 否 |
| `ChanTest.Fm2556NestedAndLimitsWitnesses.unboundedDepthUniform` | ChanTest/Fm2556NestedAndLimitsWitnesses.lean:445 | 否 |
| `ChanTest.Fm2556NestedAndLimitsWitnesses.wit_single_layer_liveness_t3_true_t2_false` | ChanTest/Fm2556NestedAndLimitsWitnesses.lean:418 | 否 |
| `ChanTest.Closeout2322Regressions.Paper.no_uniform` | ChanTest/Closeout2322Regressions.lean:1554 | 否 |

## 9

|全限定名|位置|受锁|
|:--|:--|:--|
| `Chan.Defs.Signal.secondStrength?` | Chan/Defs/Signal/Points.lean:138 | 是 |
| `Chan.Defs.Signal.isSecondBuy` | Chan/Defs/Signal/Points.lean:155 | 是 |
| `Chan.Defs.Signal.isSecondSell` | Chan/Defs/Signal/Points.lean:162 | 是 |
| `Chan.Defs.Signal.firstPoint` | Chan/Defs/Signal/Points.lean:73 | 是 |
| `ChanTest.Fm2556SmallToBigWitnesses.sameFrameRetrospective` | ChanTest/Fm2556SmallToBigWitnesses.lean:452 | 否 |
| `ChanTest.Closeout2320Regressions.w17a_core_vs_hull_buy` | ChanTest/Closeout2320Regressions.lean:301 | 否 |
| `ChanTest.Closeout2320Regressions.w17a_core_vs_hull_sell` | ChanTest/Closeout2320Regressions.lean:328 | 否 |
| `ChanTest.Closeout2320Regressions.w18_touch_zg_is_not_merged` | ChanTest/Closeout2320Regressions.lean:355 | 否 |

## 10

|全限定名|位置|受锁|
|:--|:--|:--|
| `Chan.Defs.Signal.BreakoutRetest` | Chan/Defs/Signal/Points.lean:35 | 是 |
| `Chan.Defs.Signal.firstExit` | Chan/Defs/Signal/Points.lean:56 | 是 |
| `Chan.Defs.Signal.firstPoint` | Chan/Defs/Signal/Points.lean:73 | 是 |
| `Chan.Defs.Signal.thirdGeometry` | Chan/Defs/Signal/Points.lean:116 | 是 |
| `Chan.Defs.Center.thirdAt` | Chan/Defs/Center/Center.lean:138 | 是 |
| `Chan.Defs.Center.thirdShapeAt` | Chan/Defs/Center/Center.lean:122 | 是 |
| `ChanTest.Fm10bChoiceSignal.A1With` | ChanTest/Fm10bChoiceSignal.lean:68 | 否 |
| `ChanTest.Fm10bChoiceSignal.S4_actual_A2_F1` | ChanTest/Fm10bChoiceSignal.lean:319 | 否 |
| `ChanTest.Closeout2320Regressions.w16_breakout_retest_switches` | ChanTest/Closeout2320Regressions.lean:730 | 否 |
| `Chan.Proofs.DivergenceLimitsExtremeRef.window_exit_implies_firstExit_of_extreme_at_end` | Chan/Proofs/DivergenceLimitsExtremeRef.lean:750 | 否 |
| `ChanTest.Fm2556ExtremeRefWitnesses.wit_all_four_not_implies_firstExit_endpoint` | ChanTest/Fm2556ExtremeRefWitnesses.lean:218 | 否 |

## 11

|全限定名|位置|受锁|
|:--|:--|:--|
| `Chan.Defs.Level.IsLocalCanonical` | Chan/Defs/Level/Canonical.lean:33 | 是 |
| `Chan.Defs.Level.IsCanonical` | Chan/Defs/Level/Canonical.lean:54 | 是 |
| `Chan.Defs.Level.GlobalPref` | Chan/Defs/Level/Canonical.lean:57 | 是 |
| `Chan.Defs.Level.GlobalPrefLaws` | Chan/Defs/Level/Canonical.lean:60 | 是 |
| `Chan.Defs.Level.IsGlobalCanonical` | Chan/Defs/Level/Canonical.lean:76 | 是 |
| `Chan.Defs.Level.IsGlobalCanonicalBy` | Chan/Defs/Level/Canonical.lean:87 | 是 |
| `Chan.Proofs.CanonicalTower.sameCuts_of_localCanonical` | Chan/Proofs/CanonicalTowerBase.lean:423 | 否 |
| `Chan.Proofs.CanonicalTower.run_of_localCanonical` | Chan/Proofs/CanonicalTowerBase.lean:412 | 否 |
| `ChanTest.CleanSplitWitnesses.witness_over_nine_restart` | ChanTest/CleanSplitWitnesses.lean:374 | 否 |

## 12

|全限定名|位置|受锁|
|:--|:--|:--|
| `Chan.Defs.Level.carryNineRule` | Chan/Defs/Level/CarryNine.lean:181 | 是 |
| `Chan.Defs.Level.cleanSplitRule` | Chan/Defs/Level/CleanSplit.lean:158 | 是 |
| `Chan.Defs.Level.cleanNineAt` | Chan/Defs/Level/CleanSplit.lean:22 | 是 |
| `Chan.Defs.Level.earlyTimingPullback` | Chan/Defs/Level/CarryNine.lean:115 | 是 |
| `Chan.Defs.Level.nineAt` | Chan/Defs/Level/CarryNine.lean:56 | 是 |
| `Chan.Defs.Level.blockExtWithin` | Chan/Defs/Level/Rule.lean:162 | 是 |
| `Chan.Defs.Level.expandsWith` | Chan/Defs/Level/CarryNine.lean:70 | 是 |
| `Chan.Proofs.CleanSplit.cleanSplit_eq_carry_of_not_cleanNine` | Chan/Proofs/CleanSplitRelations.lean:174 | 否 |
| `Chan.Proofs.CleanSplit.cleanSplit_eq_carry_tower_iff` | Chan/Proofs/CleanSplitRelations.lean:963 | 否 |
| `ChanTest.CleanSplitWitnesses.witness_shortest_l0_diff9` | ChanTest/CleanSplitWitnesses.lean:162 | 否 |
| `ChanTest.CleanSplitWitnesses.witness_shortest_l1_diff13` | ChanTest/CleanSplitWitnesses.lean:199 | 否 |
| `ChanTest.CleanSplitWitnesses.witness_nonclean_last_fail9` | ChanTest/CleanSplitWitnesses.lean:234 | 否 |
| `ChanTest.Closeout2320Regressions.w11d_gap_pullback_upgrades` | ChanTest/Closeout2320Regressions.lean:263 | 否 |
| `Chan.Proofs.TowerCloseout.carryNine_ordinary_unconfirmed` | Chan/Proofs/TowerCloseout.lean:52 | 否 |
| `Chan.Proofs.TowerCloseout.carryNine_beforeCap_unconfirmed` | Chan/Proofs/TowerCloseout.lean:65 | 否 |
