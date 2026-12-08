# W4 审计线结论对账核对底稿

Lean 声明及行号取 `origin/main` 的 `10cd29857b1805699638177e05324c6cf152c2e5`。台账登记见 PR #2646，以下 YAML 行号及取值取该 PR 头 `396e3232616b7fea5cf39b066b63e27ef42913ef`。各组 `history_revision` 列仅索引所在行；`HISTORY.md:5` 汇总状态，D2 的声明原位及标签见 YAML 第 1201 行。

核对 PR #2636、#2637 的 squash 提交统计；草稿的「入库与核验」指本轮入库，组内也列出主干已有的旧否证和 D2。

## #2626（FM-80）

### Lean 声明

* `Chan.Audit.Separation.Fm80LevelRules.threeMainlineRules`：`formal_math/Chan/Audit/Separation/Fm80LevelRules.lean:24`，`theorem`。
* `Chan.Audit.Math.Fm80LevelLiteral.refuteLiteralLevelAgreement`：`formal_math/Chan/Audit/Math/Fm80LevelLiteral.lean:14`，`theorem`。
* `Chan.Audit.Math.Fm80LevelLiteral.literalThreeSeparate`：`formal_math/Chan/Audit/Math/Fm80LevelLiteral.lean:21`，`theorem`。
* `Chan.Audit.Math.LiteralRefutations.refute_b2_reply019ConnectedThreeAlwaysOverlapLiteral`：`formal_math/Chan/Audit/Math/LiteralRefutations.lean:59`，`theorem`。
* `Chan.Audit.Math.LiteralRefutations.refute_b2_reply019NoBoundaryOnlyOverlapLiteral`：`formal_math/Chan/Audit/Math/LiteralRefutations.lean:79`，`theorem`。
* `Chan.Audit.Math.LiteralRefutations.refute_b2_lesson67SameUpSegAlwaysOverlapsLiteral`：`formal_math/Chan/Audit/Math/LiteralRefutations.lean:108`，`theorem`。
* `Chan.Audit.Math.LiteralRefutations.refute_b3_literalThirdDisjointFromOscillation`：`formal_math/Chan/Audit/Math/LiteralRefutations.lean:136`，`theorem`。
* `Chan.Audit.Separation.Fm80Decomp.sameRawThirdSellSeparates`：`formal_math/Chan/Audit/Separation/Fm80Decomp.lean:69`，`theorem`。
* `Chan.Audit.Separation.Fm80Base.firstCentersFromOneFeed`：`formal_math/Chan/Audit/Separation/Fm80Base.lean:32`，`theorem`。
* `Chan.Audit.Separation.Fm80Centers.fullHullVsZ`：`formal_math/Chan/Audit/Separation/Fm80Centers.lean:27`，`theorem`。
* `Chan.Audit.Separation.Fm80Centers.directionVsParity`：`formal_math/Chan/Audit/Separation/Fm80Centers.lean:56`，`theorem`。
* `Chan.Audit.Separation.Fm80UpperScan.oldScannerOutsideCandidates`：`formal_math/Chan/Audit/Separation/Fm80UpperScan.lean:55`，`theorem`。
* `Chan.Audit.Math.Fm80FixedExpansion.fixedWindowsSeparate`：`formal_math/Chan/Audit/Math/Fm80FixedExpansion.lean:56`，`theorem`。
* `Chan.Audit.Math.Fm80FixedExpansion.refuteFixedCutEquivalence`：`formal_math/Chan/Audit/Math/Fm80FixedExpansion.lean:66`，`theorem`。

### 台账

下列行号均在 `formal_math/formalization.yaml`。

* B-1：`audit_status` 第 11 行 `已分离`；`target_audit_status` 第 12 行 `已分离`；`delivery_state` 第 10 行 `待证反例陈述`；`history_revision` 第 87 行。
* B-2：`audit_status` 第 97 行 `已否证`；`target_audit_status` 第 98 行 `已否证`；`delivery_state` 第 96 行 `待证反例陈述`；`history_revision` 第 140 行。
* B-3：`audit_status` 第 151 行 `已否证`；`target_audit_status` 第 152 行 `已否证`；`delivery_state` 第 150 行 `待证反例陈述`；`history_revision` 第 207 行。
* B-4：`audit_status` 第 219 行 `已分离`；`target_audit_status` 第 220 行 `已分离`；`delivery_state` 第 218 行 `已转主线定义`；`history_revision` 第 279 行。
* B-5：`audit_status` 第 288 行 `已分离`；`target_audit_status` 第 289 行 `已分离`；`delivery_state` 第 287 行 `已转主线定义`；`history_revision` 第 328 行。

## #2627（FM-81）

### Lean 声明

* `Chan.Audit.Math.SegmentBoundaryRefutation.refute_b6_case1IgnoreBoundaryBanEquivLiteral`：`formal_math/Chan/Audit/Math/SegmentBoundaryRefutation.lean:59`，`theorem`。
* `Chan.Audit.Separation.SegmentRuleSeparation.w9_confirm_controls`：`formal_math/Chan/Audit/Separation/SegmentRuleSeparation.lean:31`，`theorem`。
* `Chan.Audit.Separation.SegmentRuleSeparation.w9pivot_same_confirmation_different_pivots`：`formal_math/Chan/Audit/Separation/SegmentRuleSeparation.lean:45`，`theorem`。
* `Chan.Audit.Separation.SegmentRuleSeparation.w9_start_changes_open_cut`：`formal_math/Chan/Audit/Separation/SegmentRuleSeparation.lean:53`，`theorem`。
* `Chan.Audit.Separation.PenRuleSeparation.mainline_old_new_pen`：`formal_math/Chan/Audit/Separation/PenRuleSeparation.lean:28`，`theorem`。
* `Chan.Audit.Separation.PenRuleSeparation.b7_oldNewPenRuleSeparated_witness`：`formal_math/Chan/Audit/Separation/PenRuleSeparation.lean:43`，`theorem`。
* `Chan.Audit.Math.PrecisionRefutation.refute_b8_for_every_positive_tol`：`formal_math/Chan/Audit/Math/PrecisionRefutation.lean:42`，`theorem`。
* `Chan.Audit.Math.PrecisionRefutation.precision_changes_pen_on_synthetic_quotes`：`formal_math/Chan/Audit/Math/PrecisionRefutation.lean:64`，`theorem`。
* `Chan.Audit.Math.LiteralRefutations.refute_b9_standardizedStrokeSegsAlwaysConnectedLiteral`：`formal_math/Chan/Audit/Math/LiteralRefutations.lean:171`，`theorem`。
* `Chan.Audit.Math.LiteralRefutations.refute_b9_standardizedAlwaysConnectedLiteral`：`formal_math/Chan/Audit/Math/LiteralRefutations.lean:195`，`theorem`。
* `Chan.Audit.Cases.SegmentStandardizationCase.mainline_actual_joint_not_standardized_joint`：`formal_math/Chan/Audit/Cases/SegmentStandardizationCase.lean:21`，`theorem`。
* `Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral`：`formal_math/Chan/Audit/Math/MainlinePenRefutations.lean:170`，`theorem`。
* `Chan.Audit.Math.MainlinePenRefutations.refute_b7_penOnlineStateAlwaysSomeLiteral`：`formal_math/Chan/Audit/Math/MainlinePenRefutations.lean:254`，`theorem`。
* `Chan.Audit.Separation.SegmentRuleSeparation.rollback_priority_on_same_pen`：`formal_math/Chan/Audit/Separation/SegmentRuleSeparation.lean:68`，`theorem`。
* `Chan.Audit.Separation.SegmentRuleSeparation.locked_literal_keeps_breaking_pen`：`formal_math/Chan/Audit/Separation/SegmentRuleSeparation.lean:79`，`theorem`。
* `Chan.Audit.Separation.SegmentRuleSeparation.plan_no_gap_third_pen_does_not_revive_mainline`：`formal_math/Chan/Audit/Separation/SegmentRuleSeparation.lean:93`，`theorem`。
* `Chan.Audit.Separation.SegmentRuleSeparation.plan_p1_1_containment_direction`：`formal_math/Chan/Audit/Separation/SegmentRuleSeparation.lean:117`，`theorem`。
* `Chan.Audit.Separation.PenRuleSeparation.plan_p1_2_six_raw_bars_not_six_between_extrema`：`formal_math/Chan/Audit/Separation/PenRuleSeparation.lean:58`，`theorem`。
* `Chan.Audit.Separation.PenRuleSeparation.plan_p1_2_merged_six_new_not_old`：`formal_math/Chan/Audit/Separation/PenRuleSeparation.lean:68`，`theorem`。

### 台账

下列行号均在 `formal_math/formalization.yaml`。

* B-6：`audit_status` 第 337 行 `null`；`target_audit_status` 第 338 行 `已分离`；`delivery_state` 第 336 行 `待证反例陈述`；`history_revision` 第 458 行。
* B-7：`audit_status` 第 469 行 `已分离`；`target_audit_status` 第 470 行 `已分离`；`delivery_state` 第 468 行 `待证反例陈述`；`history_revision` 第 548 行。
* B-8：`audit_status` 第 558 行 `已分离`；`target_audit_status` 第 559 行 `已分离`；`delivery_state` 第 557 行 `待证反例陈述`；`history_revision` 第 625 行。
* B-9：`audit_status` 第 637 行 `已否证`；`target_audit_status` 第 638 行 `已否证`；`delivery_state` 第 636 行 `待证反例陈述`；`history_revision` 第 725 行。

## #2628（FM-82）

### Lean 声明

* `Chan.Audit.Separation.Fm82SecondBuy.v4WeakButV1Rejects`：`formal_math/Chan/Audit/Separation/Fm82SecondBuy.lean:133`，`theorem`。
* `Chan.Audit.Separation.Fm82SecondBuy.bothPassWhenLowHolds`：`formal_math/Chan/Audit/Separation/Fm82SecondBuy.lean:149`，`theorem`。
* `Chan.Audit.Literal.b10_v1AndV4Separated`：`formal_math/Chan/Audit/Literal/SignalsAndLevels.lean:162`，`def`。
* `Chan.Audit.Literal.SecondBuyCandidate`：`formal_math/Chan/Audit/Literal/SignalsAndLevels.lean:91`，`structure`。
* `Chan.Audit.Cases.Fm82Lesson54.counterfactualFourLegSell`：`formal_math/Chan/Audit/Cases/Fm82Lesson54.lean:30`，`theorem`。
* `Chan.Audit.Separation.Fm82ThirdPoints.firstShapeDoesNotFallThrough`：`formal_math/Chan/Audit/Separation/Fm82ThirdPoints.lean:66`，`theorem`。
* `Chan.Audit.Separation.Fm82ThirdPoints.templateAndGeometry`：`formal_math/Chan/Audit/Separation/Fm82ThirdPoints.lean:84`，`theorem`。
* `Chan.Audit.Math.Fm82ThirdPointRefutation.refuteFixedPairUnderAlternating`：`formal_math/Chan/Audit/Math/Fm82ThirdPointRefutation.lean:16`，`theorem`。
* `Chan.Audit.Separation.Fm82WeakSafety.firstBuyAndBreakEvenByFormation`：`formal_math/Chan/Audit/Separation/Fm82WeakSafety.lean:42`，`theorem`。
* `Chan.Audit.Separation.Fm82WeakSafety.noStrictProfitEvenWithoutDeadline`：`formal_math/Chan/Audit/Separation/Fm82WeakSafety.lean:61`，`theorem`。
* `Chan.Audit.Separation.Fm82Oscillation.oscillationWithoutAnyClass`：`formal_math/Chan/Audit/Separation/Fm82Oscillation.lean:56`，`theorem`。
* `Chan.Audit.Cases.Fm82BottomThirdSell.thirdSellThenNonBreakingSecondBuy`：`formal_math/Chan/Audit/Cases/Fm82BottomThirdSell.lean:29`，`theorem`。
* `Chan.Audit.Cases.Fm82Lesson54.equalBoundaryStillOscillates`：`formal_math/Chan/Audit/Cases/Fm82Lesson54.lean:42`，`theorem`。
* `Chan.Audit.Separation.Fm82ThirdPoints.destroyedButEntryOutside`：`formal_math/Chan/Audit/Separation/Fm82ThirdPoints.lean:115`，`theorem`。
* `Chan.Audit.Separation.Fm82ThirdPoints.destroyedButNotListed`：`formal_math/Chan/Audit/Separation/Fm82ThirdPoints.lean:125`，`theorem`。
* `Chan.Audit.Separation.Fm82ThirdPoints.destroyedButOnlyPseudo`：`formal_math/Chan/Audit/Separation/Fm82ThirdPoints.lean:135`，`theorem`。
* `Chan.Audit.Cases.Fm82BottomThirdSell.literalSeparationFromHistory`：`formal_math/Chan/Audit/Cases/Fm82BottomThirdSell.lean:71`，`theorem`。

### 台账

下列行号均在 `formal_math/formalization.yaml`。

* B-10：`audit_status` 第 735 行 `null`；`target_audit_status` 第 736 行 `已分离`；`delivery_state` 第 734 行 `待证反例陈述`；`history_revision` 第 806 行。
* B-11：`audit_status` 第 817 行 `已分离`；`target_audit_status` 第 818 行 `已分离`；`delivery_state` 第 816 行 `已转主线定义`；`history_revision` 第 907 行。
* B-12：`audit_status` 第 916 行 `已分离`；`target_audit_status` 第 917 行 `已分离`；`delivery_state` 第 915 行 `已转主线定义`；`history_revision` 第 976 行。
* B-13：`audit_status` 第 985 行 `已分离`；`target_audit_status` 第 986 行 `已分离`；`delivery_state` 第 984 行 `已转主线定义`；`history_revision` 第 1020 行。
* B-14：`audit_status` 第 1030 行 `已分离`；`target_audit_status` 第 1031 行 `已分离`；`delivery_state` 第 1029 行 `待证反例陈述`；`history_revision` 第 1055 行。

## #2629（FM-83）

### Lean 声明

* `Chan.Audit.Separation.Fm83Consol.b15_singleCenterConsolNotTrend`：`formal_math/Chan/Audit/Separation/Fm83Consol.lean:126`，`theorem`。
* `Chan.Audit.Separation.Fm83Consol.b16_samePrefixDifferentConfirmation`：`formal_math/Chan/Audit/Separation/Fm83Consol.lean:139`，`theorem`。
* `Chan.Audit.Math.Fm83Return.b17_trendNeedNotReturn`：`formal_math/Chan/Audit/Math/Fm83Return.lean:180`，`theorem`。
* `Chan.Audit.Separation.Fm83Consol.b17_crossingNeedNotTouch`：`formal_math/Chan/Audit/Separation/Fm83Consol.lean:170`，`theorem`。
* `Chan.Audit.Separation.Fm83Windows.b18_independentDivergentExit`：`formal_math/Chan/Audit/Separation/Fm83Windows.lean:148`，`theorem`。
* `Chan.Audit.Separation.Fm83Windows.b18_directReversalWithoutIndependentExit`：`formal_math/Chan/Audit/Separation/Fm83Windows.lean:347`，`theorem`。
* `Chan.Audit.Separation.Fm83Windows.b19_twoLegalDecompositions`：`formal_math/Chan/Audit/Separation/Fm83Windows.lean:95`，`theorem`。
* `Chan.Audit.Separation.Fm83Nest.b20_mainAndStrictSeparate`：`formal_math/Chan/Audit/Separation/Fm83Nest.lean:179`，`theorem`。
* `Chan.Audit.Math.Fm83NestLiteral.refute_b20_everyValidNestChainHasAllSameLevelDivProposal`：`formal_math/Chan/Audit/Math/Fm83NestLiteral.lean:216`，`theorem`。
* `Chan.Audit.Separation.Fm83Turn.wit_C3_smallDiv_not_implies_reverseThird`：`formal_math/Chan/Audit/Separation/Fm83Turn.lean:286`，`theorem`。
* `Chan.Audit.Separation.Fm83Turn.wit_C3_smallDiv_and_reverseThird_both_true`：`formal_math/Chan/Audit/Separation/Fm83Turn.lean:448`，`theorem`。
* `Chan.Audit.Separation.Fm83Turn.wit_C3_reverseThird_not_implies_smallDiv`：`formal_math/Chan/Audit/Separation/Fm83Turn.lean:473`，`theorem`。
* `Chan.Audit.Separation.Fm83TrendKind.b22_formingAndFinishedSeparate`：`formal_math/Chan/Audit/Separation/Fm83TrendKind.lean:43`，`theorem`。
* `Chan.Audit.Math.LiteralRefutations.refute_b23_unconditionalHigherCenterWithoutLivenessLiteral`：`formal_math/Chan/Audit/Math/LiteralRefutations.lean:239`，`theorem`。
* `Chan.Audit.Separation.Fm83Consol.b16_postHocCannotBePrefixSignal`：`formal_math/Chan/Audit/Separation/Fm83Consol.lean:147`，`theorem`。
* `Chan.Audit.Separation.Fm83Consol.b16_confirmationUsesOwnReturnGuard`：`formal_math/Chan/Audit/Separation/Fm83Consol.lean:155`，`theorem`。
* `Chan.Audit.Separation.Fm83Turn.b18_finishedTurnWithoutThreeLabels`：`formal_math/Chan/Audit/Separation/Fm83Turn.lean:494`，`theorem`。

### 台账

下列行号均在 `formal_math/formalization.yaml`。

* B-15：`audit_status` 第 1064 行 `已分离`；`target_audit_status` 第 1065 行 `已分离`；`delivery_state` 第 1063 行 `已转主线定义`；`history_revision` 第 1094 行。
* B-16：`audit_status` 第 1104 行 `已分离`；`target_audit_status` 第 1105 行 `已分离`；`delivery_state` 第 1103 行 `待证反例陈述`；`history_revision` 第 1142 行。
* B-17：`audit_status` 第 1151 行 `null`；`target_audit_status` 第 1152 行 `已分离`；`delivery_state` 第 1150 行 `已转主线定义`；`history_revision` 第 1201 行。
* B-18：`audit_status` 第 1210 行 `已分离`；`target_audit_status` 第 1211 行 `已分离`；`delivery_state` 第 1209 行 `已转主线定义`；`history_revision` 第 1260 行。
* B-19：`audit_status` 第 1269 行 `已分离`；`target_audit_status` 第 1270 行 `已分离`；`delivery_state` 第 1268 行 `已转主线定义`；`history_revision` 第 1304 行。
* B-20：`audit_status` 第 1314 行 `已分离`；`target_audit_status` 第 1315 行 `已分离`；`delivery_state` 第 1313 行 `待证反例陈述`；`history_revision` 第 1348 行。
* B-21：`audit_status` 第 1357 行 `已分离`；`target_audit_status` 第 1358 行 `已分离`；`delivery_state` 第 1356 行 `已转主线定义`；`history_revision` 第 1377 行。
* B-22：`audit_status` 第 1387 行 `null`；`target_audit_status` 第 1388 行 `已分离`；`delivery_state` 第 1386 行 `待证反例陈述`；`history_revision` 第 1426 行。
* B-23：`audit_status` 第 1436 行 `已否证`；`target_audit_status` 第 1437 行 `已否证`；`delivery_state` 第 1435 行 `待证反例陈述`；`history_revision` 第 1511 行。

## #2630（FM-84）

### Lean 声明

* `Chan.Audit.Math.Fm84EmptyTower.legacyExistenceByEmptyTower`：`formal_math/Chan/Audit/Math/Fm84EmptyTower.lean:19`，`theorem`。
* `Chan.Audit.Math.Fm84EmptyTower.emptyTowerCannotSupplyFirstCut`：`formal_math/Chan/Audit/Math/Fm84EmptyTower.lean:34`，`theorem`。
* `Chan.Audit.Separation.Fm84TiedCuts.existsWithoutCanonicalUnique`：`formal_math/Chan/Audit/Separation/Fm84TiedCuts.lean:52`，`theorem`。
* `Chan.Audit.Math.Fm84M14.refutePointwiseSignEquiv`：`formal_math/Chan/Audit/Math/Fm84M14.lean:208`，`theorem`。
* `Chan.Audit.Separation.Fm84BasesAndRules.differentBasesDifferentDepth`：`formal_math/Chan/Audit/Separation/Fm84BasesAndRules.lean:43`，`theorem`。
* `Chan.Audit.Separation.Fm84Pending.twoExtensionReads`：`formal_math/Chan/Audit/Separation/Fm84Pending.lean:26`，`theorem`。
* `Chan.Audit.Separation.Fm84Pending.currentReadNotConfirmed`：`formal_math/Chan/Audit/Separation/Fm84Pending.lean:45`，`theorem`。
* `Chan.Audit.Separation.Fm84Pending.completedCanonical`：`formal_math/Chan/Audit/Separation/Fm84Pending.lean:57`，`theorem`。
* `Chan.Audit.Separation.Fm84BasesAndRules.differentBasesDifferentFirstLayer`：`formal_math/Chan/Audit/Separation/Fm84BasesAndRules.lean:26`，`theorem`。
* `Chan.Audit.Separation.Fm84BasesAndRules.differentRulesDifferentFirstCut`：`formal_math/Chan/Audit/Separation/Fm84BasesAndRules.lean:50`，`theorem`。
* `Chan.Audit.Math.Fm84B31.pairwiseFiniteSeparation`：`formal_math/Chan/Audit/Math/Fm84B31.lean:46`，`theorem`。
* `Chan.Audit.Math.Fm84B31.pairwiseUpperSuffixOutside`：`formal_math/Chan/Audit/Math/Fm84B31.lean:55`，`theorem`。
* `Chan.Audit.Math.Fm84B31.strengthenedPullbackClosure`：`formal_math/Chan/Audit/Math/Fm84B31.lean:19`，`theorem`。
* `Chan.Audit.Literal.b31_localPairwiseArgumentUnforced`：`formal_math/Chan/Audit/Literal/DynamicsAndAudit.lean:158`，`def`。
* `Chan.Audit.Math.Fm84EmptyTower.silentExistenceByEmptyTower`：`formal_math/Chan/Audit/Math/Fm84EmptyTower.lean:26`，`theorem`。
* `Chan.Audit.Math.LiteralRefutations.refute_b36_standAboveEdgeEnsuresPenBeforeFailureLiteral`：`formal_math/Chan/Audit/Math/LiteralRefutations.lean:295`，`theorem`。
* `Chan.Audit.Math.LiteralRefutations.b36_longWitness_no_top_fractal`：`formal_math/Chan/Audit/Math/LiteralRefutations.lean:320`，`theorem`。
* `Chan.Audit.Math.Fm84B37.countBoundary`：`formal_math/Chan/Audit/Math/Fm84B37.lean:38`，`theorem`。
* `Chan.Audit.Math.Fm84B37.withinNineWindow`：`formal_math/Chan/Audit/Math/Fm84B37.lean:57`，`theorem`。
* `Chan.Audit.Math.Fm84B37.refuteNoUpgradeBoundary`：`formal_math/Chan/Audit/Math/Fm84B37.lean:61`，`theorem`。
* `Chan.Audit.Math.Fm84B37.endingGeometryDoesNotSupplyMonitor`：`formal_math/Chan/Audit/Math/Fm84B37.lean:83`，`theorem`。
* `Chan.Audit.Math.Fm84B37.midpointExitWithoutThird`：`formal_math/Chan/Audit/Math/Fm84B37.lean:88`，`theorem`。
* `Chan.Audit.Math.LiteralRefutations.refute_b38_centerTheorem2ExhaustiveLiteral`：`formal_math/Chan/Audit/Math/LiteralRefutations.lean:356`，`theorem`。
* `Chan.Audit.Math.LiteralRefutations.refute_b38_centerTheorem2ExhaustiveSameLevelDecompLiteral`：`formal_math/Chan/Audit/Math/LiteralRefutations.lean:389`，`theorem`。
* `Chan.Audit.Math.LiteralRefutations.b38_sameLevelDistinct_no_branch`：`formal_math/Chan/Audit/Math/LiteralRefutations.lean:417`，`theorem`。
* `ChanTest.Closeout2322Witnesses.thm_returnUnderBudget_refuted_all_deadlines`：`formal_math/ChanTest/Closeout2322Witnesses.lean:511`，`theorem`。

### 台账

下列行号均在 `formal_math/formalization.yaml`。

* B-24：`audit_status` 第 1522 行 `已分离`；`target_audit_status` 第 1523 行 `已分离`；`delivery_state` 第 1521 行 `已转主线定义`；`history_revision` 第 1567 行。
* B-25：`audit_status` 第 1576 行 `已分离`；`target_audit_status` 第 1577 行 `已分离`；`delivery_state` 第 1575 行 `待证反例陈述`；`history_revision` 第 1652 行。
* B-26：`audit_status` 第 1661 行 `已分离`；`target_audit_status` 第 1662 行 `已分离`；`delivery_state` 第 1660 行 `已转主线定义`；`history_revision` 第 1706 行。
* B-27：`audit_status` 第 1717 行 `null`；`target_audit_status` 第 1718 行 `已分离`；`delivery_state` 第 1716 行 `已转主线定义`；`history_revision` 第 1787 行。
* B-28：`audit_status` 第 1796 行 `已分离`；`target_audit_status` 第 1797 行 `已分离`；`delivery_state` 第 1795 行 `已转主线定义`；`history_revision` 第 1816 行。
* B-29：`audit_status` 第 1825 行 `已分离`；`target_audit_status` 第 1826 行 `已分离`；`delivery_state` 第 1824 行 `已转主线定义`；`history_revision` 第 1845 行。
* B-30：`audit_status` 第 1854 行 `null`；`target_audit_status` 第 1855 行 `已分离`；`delivery_state` 第 1853 行 `已转主线定义`；`history_revision` 第 1884 行。
* B-31：`audit_status` 第 1894 行 `已分离`；`target_audit_status` 第 1895 行 `已分离`；`delivery_state` 第 1893 行 `待证反例陈述`；`history_revision` 第 1939 行。
* B-32：`audit_status` 第 1952 行 `已分离`；`target_audit_status` 第 1953 行 `已分离`；`delivery_state` 第 1951 行 `已转主线定义`；`history_revision` 第 1982 行。
* B-33：`audit_status` 第 1991 行 `不可证伪`；`target_audit_status` 第 1992 行 `不可证伪`；`delivery_state` 第 1990 行 `仅台账登记`；`history_revision` 第 2011 行 `null`。
* B-34：`audit_status` 第 2020 行 `不可证伪`；`target_audit_status` 第 2021 行 `不可证伪`；`delivery_state` 第 2019 行 `仅台账登记`；`history_revision` 第 2075 行 `null`。
* B-35：`audit_status` 第 2084 行 `不可证伪`；`target_audit_status` 第 2085 行 `不可证伪`；`delivery_state` 第 2083 行 `待实证回归`；`history_revision` 第 2129 行 `null`。
* B-36：`audit_status` 第 2139 行 `已否证`；`target_audit_status` 第 2140 行 `已否证`；`delivery_state` 第 2138 行 `待证反例陈述`；`history_revision` 第 2174 行。
* B-37：`audit_status` 第 2184 行 `null`；`target_audit_status` 第 2185 行 `已分离`；`delivery_state` 第 2183 行 `待证反例陈述`；`history_revision` 第 2216 行。
* B-38：`audit_status` 第 2229 行 `已否证`；`target_audit_status` 第 2230 行 `已否证`；`delivery_state` 第 2228 行 `待证反例陈述`；`history_revision` 第 2300 行。
* B-39：`audit_status` 第 2309 行 `null`；`target_audit_status` 第 2310 行 `已分离`；`delivery_state` 第 2308 行 `仅台账登记`；`history_revision` 第 2329 行 `null`。
* B-40：`audit_status` 第 2338 行 `null`；`target_audit_status` 第 2339 行 `null`；`delivery_state` 第 2337 行 `已排除`；`history_revision` 第 2353 行 `null`。

## #2631（FM-85）

### Lean 声明

* `Chan.Audit.Cases.Fm85AuthorCases.case026_seed_and_touch`：`formal_math/Chan/Audit/Cases/Fm85AuthorCases.lean:40`，`theorem`。
* `Chan.Audit.Cases.Fm85AuthorCases.case026_two_windows_at_g3`：`formal_math/Chan/Audit/Cases/Fm85AuthorCases.lean:49`，`theorem`。
* `Chan.Audit.Cases.Fm85AuthorCases.case026_as9_adjacent_windows`：`formal_math/Chan/Audit/Cases/Fm85AuthorCases.lean:72`，`theorem`。
* `Chan.Audit.Cases.Fm85AuthorCases.case026_as6_geometry_yes_formal_no`：`formal_math/Chan/Audit/Cases/Fm85AuthorCases.lean:60`，`theorem`。
* `Chan.Audit.Cases.Fm85AuthorCases.case031_as1_lows_do_not_locate_top`：`formal_math/Chan/Audit/Cases/Fm85AuthorCases.lean:89`，`theorem`。
* `Chan.Audit.Cases.Fm85AuthorCases.case043_as5_both_orientations_seed`：`formal_math/Chan/Audit/Cases/Fm85AuthorCases.lean:98`，`theorem`。
* `Chan.Audit.Math.LiteralRefutations.refute_b42_penProofCasesPartitionLiteral`：`formal_math/Chan/Audit/Math/LiteralRefutations.lean:433`，`theorem`。

### 台账

下列行号均在 `formal_math/formalization.yaml`。

* B-41：`audit_status` 第 2362 行 `判例记录`；`target_audit_status` 第 2363 行 `判例记录`；`delivery_state` 第 2361 行 `待实证回归`；`history_revision` 第 2432 行。
* B-42：`audit_status` 第 2442 行 `已否证`；`target_audit_status` 第 2443 行 `已否证`；`delivery_state` 第 2441 行 `待证反例陈述`；`history_revision` 第 2520 行。
* B-43：`audit_status` 第 2529 行 `不可证伪`；`target_audit_status` 第 2530 行 `不可证伪`；`delivery_state` 第 2528 行 `仅台账登记`；`history_revision` 第 2564 行。
* B-44：`audit_status` 第 2573 行 `判例记录`；`target_audit_status` 第 2574 行 `判例记录`；`delivery_state` 第 2572 行 `仅台账登记`；`history_revision` 第 2598 行。
* B-45：`audit_status` 第 2607 行 `不可证伪`；`target_audit_status` 第 2608 行 `不可证伪`；`delivery_state` 第 2606 行 `待实证回归`；`history_revision` 第 2647 行。
* B-46：`audit_status` 第 2656 行 `null`；`target_audit_status` 第 2657 行 `null`；`delivery_state` 第 2655 行 `已排除`；`history_revision` 第 2711 行 `null`。

## 拿不准

* #2627 附录第 1 项：票面只写「两个字面命题」，早期清点列出两条笔命题，也指出可能指 B-6 与 B-8；后续评论说三个附录项都对上，但没逐字点名这两个靶。两对的否证都在主干，原附录唯一指代标未决。
* #2626 附录第 5 项与 #2631 附录第 1 项：同图双分解及九例的完整回放不能由构造例代替。针对 `FM60A-026` 只核局部价序和关系；其余八例全部或部分缺原图端点、分钟行情、MACD 输入或分段数据，尤其 `FM60A-027`、`FM60A-028` 缺 `g7` 所在末段的内部数据。
* #2627 B-6、B-8：逆势跳空缺让两种历史读法接收同一输入的定义；`FM60A-031` 缺有来源的分钟行情。合成行情的成笔读数与局部分型探针都不是历史回放。
* #2628 B-10：结构见证已入库，旧字面载体的均线字段没有段表读取接口；改验收指针还是新增不含均线字段的结构载体与声明，由 [#2598 第 2 项](https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7508908486) 定。
* #2629 B-17、B-22：前者缺绑定同一价格路径、塔与切点的后继事件接口，不能用两条局部证书当作早晚保证的直接对照；后者缺可比较窗上的非背驰读数，不能把不读力度的形成前景当作字面条件。
* #2630 B-37 与附录第 4 项：计数、窗口和无升级模型的证书已入库；实际终结层仍缺同级监控对象及终结次级震荡区间读取器。整段已脱核的回试没有字面模型要求的震荡区间资格。
* 台账待裁：B-27、B-30、B-39 的实际状态为 `null`，目标仍为 `已分离`，保留或同时置空未定；七个已否证组的 `delivery_state` 仍为 `待证反例陈述`，待明确它记类别还是进度，若改则七组同改。见 [#2598 第 1、3 项](https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7508908486)。
