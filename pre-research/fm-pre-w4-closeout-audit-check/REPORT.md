# W4 审计线六张票结论对账评论草稿非作者核对报告

## 核对基线与依据

* 待核草稿：分支 `wip/fm-pre-research-mirror` 提交 `72126ac4d67e4fb1adc3baca1eeca0a41cca78f2`，目录 `pre-research/fm-pre-w4-closeout-audit/` 下 `draft-2626.md` 至 `draft-2631.md`（另读同目录 `CHECK.md` 仅作线索）。
* 主干源码：`origin/main` 提交 `10cd29857b1805699638177e05324c6cf152c2e5` 下 `formal_math/Chan/Audit/`、`formal_math/Chan/Defs/`、`formal_math/Chan/Hypotheses/`、`formal_math/ChanTest/` 及 `formal_math/sources/cases/fm60a/`。
* 入库 PR 与 squash 提交：
  * PR #2636：已合入，squash 提交 `ce46b9dbd552095e368e2dd0253bb966b048b5d2`（主干祖先校验通过），合并头 `dc50ea726ed52eeab5741b63b15dc9564ddc0634`，末条独审评论 `https://github.com/Newchanlun/NewChanlun/pull/2636#issuecomment-7505889636`（共 3 条评论，第 3 条，结论 `PASS`，绑定该合并头）。
  * PR #2637：已合入，squash 提交 `dbb91e0dbb40e51c31210d7258e54891cb4b56ec`（主干祖先校验通过），合并头 `69eba28b275f6512b3423a0a5cc75033322d4752`，末条独审评论 `https://github.com/Newchanlun/NewChanlun/pull/2637#issuecomment-7508348389`（共 3 条评论，第 3 条，结论 `PASS+NOTES`，绑定该合并头）。
* 台账快照：提交 `396e3232616b7fea5cf39b066b63e27ef42913ef`（PR #2646）上的 `formal_math/formalization.yaml`（46 组）与 `formal_math/HISTORY.md`。
* 票面与关联评论：`Newchanlun/NewChanlun` 的 #2626 至 #2631 正文与全部评论，以及 `https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7508908486`。

## 总结论一览

| 草稿 | 对应票 | 结论 | 需替换处数 |
|---|---|---|---:|
| `draft-2626.md` | #2626（FM-80） | 可发布 | 0 |
| `draft-2627.md` | #2627（FM-81） | 改后可发布 | 1 |
| `draft-2628.md` | #2628（FM-82） | 改后可发布 | 1 |
| `draft-2629.md` | #2629（FM-83） | 改后可发布 | 1 |
| `draft-2630.md` | #2630（FM-84） | 可发布 | 0 |
| `draft-2631.md` | #2631（FM-85） | 改后可发布 | 2 |

全量机械核验摘要：六份草稿共引用 100 组 `(草稿, 全限定名)`，在 `origin/main` 上全部存在且命名空间、拼写一字不差（缺失 0）；46 组 `audit_status` 与 `formalization.yaml` 全部逐项一致（不符 0）；六份草稿均无破折号、无装饰性表情符号、无新写 `课号:行号` 引文或新引缠论原文句子。

## 一、`draft-2626.md`（FM-80，#2626）

**结论：可发布**

### 逐项核对（A 至 G）

* **A 完整性**：通过。票面组表 5 组（B-1 至 B-5）与计划附录 5 条全部一一对应，无多出、无缺失、无错位。
* **B 名字**：通过。全部 14 个全限定名均在 `origin/main` 核实存在且拼写一致：
  * `Chan.Audit.Separation.Fm80LevelRules.threeMainlineRules`（`Fm80LevelRules.lean:24`）
  * `Chan.Audit.Math.Fm80LevelLiteral.refuteLiteralLevelAgreement`（`Fm80LevelLiteral.lean:14`）
  * `Chan.Audit.Math.Fm80LevelLiteral.literalThreeSeparate`（`Fm80LevelLiteral.lean:21`）
  * `Chan.Audit.Math.LiteralRefutations.refute_b2_reply019ConnectedThreeAlwaysOverlapLiteral`（`LiteralRefutations.lean:59`）
  * `Chan.Audit.Math.LiteralRefutations.refute_b2_reply019NoBoundaryOnlyOverlapLiteral`（`LiteralRefutations.lean:79`）
  * `Chan.Audit.Math.LiteralRefutations.refute_b2_lesson67SameUpSegAlwaysOverlapsLiteral`（`LiteralRefutations.lean:108`）
  * `Chan.Audit.Math.LiteralRefutations.refute_b3_literalThirdDisjointFromOscillation`（`LiteralRefutations.lean:136`）
  * `Chan.Audit.Separation.Fm80Decomp.sameRawThirdSellSeparates`（`Fm80Decomp.lean:69`）
  * `Chan.Audit.Separation.Fm80Base.firstCentersFromOneFeed`（`Fm80Base.lean:32`）
  * `Chan.Audit.Separation.Fm80Centers.fullHullVsZ`（`Fm80Centers.lean:27`）
  * `Chan.Audit.Separation.Fm80Centers.directionVsParity`（`Fm80Centers.lean:56`）
  * `Chan.Audit.Separation.Fm80UpperScan.oldScannerOutsideCandidates`（`Fm80UpperScan.lean:55`）
  * `Chan.Audit.Math.Fm80FixedExpansion.fixedWindowsSeparate`（`Fm80FixedExpansion.lean:56`）
  * `Chan.Audit.Math.Fm80FixedExpansion.refuteFixedCutEquivalence`（`Fm80FixedExpansion.lean:66`）
* **C 描述不宽于陈述**：通过。逐条对照 Lean 陈述确认：
  * B-1：`threeMainlineRules` 的三规则首块候选尾确为 10、9、3；`refuteLiteralLevelAgreement` 对 `segCount ≥ 3` 的全称式以 `covered = 9` 否证，`literalThreeSeparate` 见证三构造子两两不等。
  * B-2、B-3：四条均否定对应字面全称命题，手给反例与方向一致，B-3 限定主干严格口径不在否定范围内。
  * B-4：`sameRawThirdSellSeparates` 确为手给折线、三段成核档（`.seeded`）与两座手给切点合法塔，原始切点 15 的三卖为 `some true` 与 `some false`，仅 `mergedTower` 满足 `IsLocalCanonical = true`。
  * B-5：`firstCentersFromOneFeed` 的四基底首核分别为 `none`、`some (0, 4, 9)`、`some (0, 2, 9)`、`some (0, 0, 1)`。
  * 附录 1 至 4：`fullHullVsZ` 得 `(.expansionDown, .separatedDown)`；`directionVsParity` 得 `[.up, .up, .up]` 与 `([0, 4, 8], [0, 8])`；`oldScannerOutsideCandidates` 得 `hit.k = 6`、`hit.z.stop = 3`、`.viaExpand`、`thirdAt = false` 与 `firstBreakOrExpand? = none`；`fixedWindowsSeparate` 与 `refuteFixedCutEquivalence` 严格限定在两条手给折线与固定切点以及指定双读法的全称双条件上。
* **D 结论类别**：通过。B-1 至 B-5 与附录 1 至 4 标「已入库」均与票面语义相符；附录 5 标「未决」，已对照 `sources/cases/fm60a/inventory/cases.jsonl` 核实 `FM60A-026` 至 `FM60A-028` 均 `data_status = 仓内没有` 且 `image_dependent = true`，缺原图端点与 `g7` 内部数据属实。
* **E 台账状态**：通过。B-1 `已分离`、B-2 `已否证`、B-3 `已否证`、B-4 `已分离`、B-5 `已分离`，与 `formalization.yaml` 逐项一致；B-2 与 B-3 的 `delivery_state` 确为 `待证反例陈述`。
* **F 链接**：通过。PR #2636、squash 提交 `ce46b9dbd552095e368e2dd0253bb966b048b5d2`、独审评论 `#issuecomment-7505889636` 与 `#2598#issuecomment-7508908486` 第 3 项均可达且内容相符。
* **G 写法**：通过。无破折号、无装饰性表情符号、无新引 `课号:行号` 或缠论原文句子、无过程叙述或评价；提及「第 54 课」承接票面附录第 5 条原文；对 #2598 第 3 项转述准确。

### 替换清单

无。

### 观察

* B-2、B-3 的否证定理早已随 PR #2561 入库，「入库与核验」一节只列本轮入库 PR #2636；各稿均采同一口径，未造成误称。

## 二、`draft-2627.md`（FM-81，#2627）

**结论：改后可发布**

### 逐项核对（A 至 G）

* **A 完整性**：通过。票面组表 4 组（B-6 至 B-9）与计划附录 3 条全部一一对应，无多出、无缺失、无错位。
* **B 名字**：通过。全部 19 个唯一全限定名（含 2 处重复引用共 21 处）均在 `origin/main` 核实存在且拼写一致：
  * `Chan.Audit.Math.SegmentBoundaryRefutation.refute_b6_case1IgnoreBoundaryBanEquivLiteral`（`SegmentBoundaryRefutation.lean:59`）
  * `Chan.Audit.Separation.SegmentRuleSeparation.w9_confirm_controls`（`SegmentRuleSeparation.lean:31`）
  * `Chan.Audit.Separation.SegmentRuleSeparation.w9pivot_same_confirmation_different_pivots`（`SegmentRuleSeparation.lean:45`）
  * `Chan.Audit.Separation.SegmentRuleSeparation.w9_start_changes_open_cut`（`SegmentRuleSeparation.lean:53`）
  * `Chan.Audit.Separation.PenRuleSeparation.mainline_old_new_pen`（`PenRuleSeparation.lean:28`）
  * `Chan.Audit.Separation.PenRuleSeparation.b7_oldNewPenRuleSeparated_witness`（`PenRuleSeparation.lean:43`）
  * `Chan.Audit.Math.PrecisionRefutation.refute_b8_for_every_positive_tol`（`PrecisionRefutation.lean:42`）
  * `Chan.Audit.Math.PrecisionRefutation.precision_changes_pen_on_synthetic_quotes`（`PrecisionRefutation.lean:64`）
  * `Chan.Audit.Math.LiteralRefutations.refute_b9_standardizedStrokeSegsAlwaysConnectedLiteral`（`LiteralRefutations.lean:171`）
  * `Chan.Audit.Math.LiteralRefutations.refute_b9_standardizedAlwaysConnectedLiteral`（`LiteralRefutations.lean:195`）
  * `Chan.Audit.Cases.SegmentStandardizationCase.mainline_actual_joint_not_standardized_joint`（`SegmentStandardizationCase.lean:21`）
  * `Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral`（`MainlinePenRefutations.lean:170`）
  * `Chan.Audit.Math.MainlinePenRefutations.refute_b7_penOnlineStateAlwaysSomeLiteral`（`MainlinePenRefutations.lean:254`）
  * `Chan.Audit.Separation.SegmentRuleSeparation.rollback_priority_on_same_pen`（`SegmentRuleSeparation.lean:68`）
  * `Chan.Audit.Separation.SegmentRuleSeparation.locked_literal_keeps_breaking_pen`（`SegmentRuleSeparation.lean:79`）
  * `Chan.Audit.Separation.SegmentRuleSeparation.plan_no_gap_third_pen_does_not_revive_mainline`（`SegmentRuleSeparation.lean:93`）
  * `Chan.Audit.Separation.SegmentRuleSeparation.plan_p1_1_containment_direction`（`SegmentRuleSeparation.lean:117`）
  * `Chan.Audit.Separation.PenRuleSeparation.plan_p1_2_six_raw_bars_not_six_between_extrema`（`PenRuleSeparation.lean:58`）
  * `Chan.Audit.Separation.PenRuleSeparation.plan_p1_2_merged_six_new_not_old`（`PenRuleSeparation.lean:68`）
* **C 描述不宽于陈述**：发现 1 处措辞失实。
  * **B-8（第 9 行）**：草稿写「`Chan.Audit.Math.PrecisionRefutation.refute_b8_for_every_positive_tol` 否定任意正整数容差下的候选传递性」。核对 `OrderAndCenter.lean:782` 的 `b8_approxEqEquivalenceTransitivityRequirement` 与 `PrecisionRefutation.lean:42`，该定理否定的是任意正整数容差下容差近似相等关系 `b8_approxEqLiteral` 的传递性要求，并非「候选传递性」（仓内源码与台账均无「候选传递性」一词）。其余各条（B-6、B-7、B-9 与附录 1 至 3）均与 Lean 陈述、数值（64、80，六笔、九笔、五笔等）及 `Segment.lean` 中 `observeBreakMain` 与 `observeBreak` 的先后次序一致。
* **D 结论类别**：通过。B-6 的逆势跳空缺口、B-8 的 `FM60A-031`（`cases.jsonl` 确认 `data_status = 仓内没有`）与附录 1 的「票面未点名原附录的两个靶命题」（#2627 票面确仅写「1. 两个字面命题之否定。」）均属实。
* **E 台账状态**：通过。B-6 `null`、B-7 `已分离`、B-8 `已分离`、B-9 `已否证`，与 `formalization.yaml` 逐项一致；B-9 的 `delivery_state` 确为 `待证反例陈述`。
* **F 链接**：通过。PR #2636、squash 提交、独审评论与 #2598 第 3 项链接均准确。
* **G 写法**：通过。无破折号、无装饰性表情符号、无新引 `课号:行号` 或缠论原文句子、无过程叙述或评价。

### 替换清单

1. 位置：`draft-2627.md` 第 9 行（`### 各组` 下 B-8）
   * 原句：

```markdown
* **已入库** B-8：`Chan.Audit.Math.PrecisionRefutation.refute_b8_for_every_positive_tol` 否定任意正整数容差下的候选传递性；`Chan.Audit.Math.PrecisionRefutation.precision_changes_pen_on_synthetic_quotes` 在同一合成行情上经整点量化使老笔由一笔变零笔。**未决**：历史 `FM60A-031` 的 0.08 点判例缺有来源的分钟行情，标为不可回归。`audit_status`：`已分离`。
```

   * 替换句：

```markdown
* **已入库** B-8：`Chan.Audit.Math.PrecisionRefutation.refute_b8_for_every_positive_tol` 否定任意正整数容差下近似相等的传递性要求；`Chan.Audit.Math.PrecisionRefutation.precision_changes_pen_on_synthetic_quotes` 在同一合成行情上经整点量化使老笔由一笔变零笔。**未决**：历史 `FM60A-031` 的 0.08 点判例缺有来源的分钟行情，标为不可回归。`audit_status`：`已分离`。
```

### 观察

* B-9 的两条字面否证及附录 1 提及的两条主干笔字面否证分别在 PR #2561、PR #2573 已入库，「入库与核验」一节仅列本轮入库 PR #2636。

## 三、`draft-2628.md`（FM-82，#2628）

**结论：改后可发布**

### 逐项核对（A 至 G）

* **A 完整性**：通过。票面组表 5 组（B-10 至 B-14）与计划附录 6 条全部一一对应，无多出、无缺失、无错位。
* **B 名字**：通过。全部 17 个唯一全限定名（共 22 处引用）均在 `origin/main` 核实存在且拼写一致：
  * `Chan.Audit.Separation.Fm82SecondBuy.v4WeakButV1Rejects`（`Fm82SecondBuy.lean:133`）
  * `Chan.Audit.Separation.Fm82SecondBuy.bothPassWhenLowHolds`（`Fm82SecondBuy.lean:149`）
  * `Chan.Audit.Literal.b10_v1AndV4Separated`（`SignalsAndLevels.lean:162`）
  * `Chan.Audit.Literal.SecondBuyCandidate`（`SignalsAndLevels.lean:91`）
  * `Chan.Audit.Cases.Fm82Lesson54.counterfactualFourLegSell`（`Fm82Lesson54.lean:30`）
  * `Chan.Audit.Separation.Fm82ThirdPoints.firstShapeDoesNotFallThrough`（`Fm82ThirdPoints.lean:66`）
  * `Chan.Audit.Separation.Fm82ThirdPoints.templateAndGeometry`（`Fm82ThirdPoints.lean:84`）
  * `Chan.Audit.Math.Fm82ThirdPointRefutation.refuteFixedPairUnderAlternating`（`Fm82ThirdPointRefutation.lean:16`）
  * `Chan.Audit.Separation.Fm82WeakSafety.firstBuyAndBreakEvenByFormation`（`Fm82WeakSafety.lean:42`）
  * `Chan.Audit.Separation.Fm82WeakSafety.noStrictProfitEvenWithoutDeadline`（`Fm82WeakSafety.lean:61`）
  * `Chan.Audit.Separation.Fm82Oscillation.oscillationWithoutAnyClass`（`Fm82Oscillation.lean:56`）
  * `Chan.Audit.Cases.Fm82BottomThirdSell.thirdSellThenNonBreakingSecondBuy`（`Fm82BottomThirdSell.lean:29`）
  * `Chan.Audit.Cases.Fm82Lesson54.equalBoundaryStillOscillates`（`Fm82Lesson54.lean:42`）
  * `Chan.Audit.Separation.Fm82ThirdPoints.destroyedButEntryOutside`（`Fm82ThirdPoints.lean:115`）
  * `Chan.Audit.Separation.Fm82ThirdPoints.destroyedButNotListed`（`Fm82ThirdPoints.lean:125`）
  * `Chan.Audit.Separation.Fm82ThirdPoints.destroyedButOnlyPseudo`（`Fm82ThirdPoints.lean:135`）
  * `Chan.Audit.Cases.Fm82BottomThirdSell.literalSeparationFromHistory`（`Fm82BottomThirdSell.lean:71`）
* **C 描述不宽于陈述**：发现 1 处条件描述不准。
  * **附录第 4 项（第 18 行）**：草稿写「`Chan.Audit.Separation.Fm82ThirdPoints.destroyedButEntryOutside` 证破坏成立但入价在核外时几何与正式三买均假」。核对 `Chan/Defs/Signal/Points.lean:116-128` 的 `thirdGeometry`，其校验的是离开段起价是否落入**前序波动区间**（`d.steps.extract z.start i` 的凸包 `hullInterval`），而非中枢核（`core`）；上一行附录第 3 项的 `templateAndGeometry` 恰恰展示入价 3 在核 `[4, 8]` 之外但在前序波动区间内时 `thirdGeometry` 仍为真。`destroyedButEntryOutside` 中该样本前序波动区间恰好同为 `[2, 3]`，写作「入价在核外」既误述了 `thirdGeometry` 的判定条件，也与第 17 行 `templateAndGeometry` 冲突。应改为「入价在前序波动区间之外」。其余各条（B-10 至 B-14 与附录 1 至 3、5、6）陈述、手构说明、数值（14、11、切点 8/9/10、17 到 15 等）与方向均准确。
* **D 结论类别**：通过。已检索 `formal_math/Chan/Defs/`，确认主干没有读取 `isFemaleFirstKiss` 或均线女上位第一吻语境的接口，B-10 与附录 5 的「未决」缺口属实。
* **E 台账状态**：通过。B-10 `null`、B-11 至 B-14 均为 `已分离`，与 `formalization.yaml` 逐项一致。
* **F 链接**：通过。PR #2636、squash 提交、独审评论与 `#2598#issuecomment-7508908486` 第 2 项均可达且内容相符。
* **G 写法**：通过。无破折号、无装饰性表情符号、无新引 `课号:行号` 或缠论原文句子、无过程叙述或评价；对 #2598 第 2 项转述与原文一致。

### 替换清单

1. 位置：`draft-2628.md` 第 18 行（`### 计划附录条目` 第 4 项）
   * 原句：

```markdown
4. **已入库**：在手给段表与账本上，`Chan.Audit.Separation.Fm82ThirdPoints.destroyedButEntryOutside` 证破坏成立但入价在核外时几何与正式三买均假；`Chan.Audit.Separation.Fm82ThirdPoints.destroyedButNotListed` 证破坏成立但账上无可读最近枢时点位与正式三买均假；`Chan.Audit.Separation.Fm82ThirdPoints.destroyedButOnlyPseudo` 证破坏成立但深度 0 上只有类三买。
```

   * 替换句：

```markdown
4. **已入库**：在手给段表与账本上，`Chan.Audit.Separation.Fm82ThirdPoints.destroyedButEntryOutside` 证破坏成立但入价在前序波动区间之外时几何与正式三买均假；`Chan.Audit.Separation.Fm82ThirdPoints.destroyedButNotListed` 证破坏成立但账上无可读最近枢时点位与正式三买均假；`Chan.Audit.Separation.Fm82ThirdPoints.destroyedButOnlyPseudo` 证破坏成立但深度 0 上只有类三买。
```

### 观察

* 附录第 6 项称 `literalSeparationFromHistory`「将同一构造行情的核与端价投影到字面载体」，实际 `computedScenario` 还投影了实算的 `isFirstBuy` 真值作为 `hasBottomDivergence`（并非自由布尔），表述不夸大，未构成错误。

## 四、`draft-2629.md`（FM-83，#2629）

**结论：改后可发布**

### 逐项核对（A 至 G）

* **A 完整性**：通过。票面组表 9 组（B-15 至 B-23）与计划附录 4 条全部一一对应，无多出、无缺失、无错位。
* **B 名字**：通过。全部 17 个唯一全限定名（共 20 处引用）均在 `origin/main` 核实存在且拼写一致：
  * `Chan.Audit.Separation.Fm83Consol.b15_singleCenterConsolNotTrend`（`Fm83Consol.lean:126`）
  * `Chan.Audit.Separation.Fm83Consol.b16_samePrefixDifferentConfirmation`（`Fm83Consol.lean:139`）
  * `Chan.Audit.Math.Fm83Return.b17_trendNeedNotReturn`（`Fm83Return.lean:180`）
  * `Chan.Audit.Separation.Fm83Consol.b17_crossingNeedNotTouch`（`Fm83Consol.lean:170`）
  * `Chan.Audit.Separation.Fm83Windows.b18_independentDivergentExit`（`Fm83Windows.lean:148`）
  * `Chan.Audit.Separation.Fm83Windows.b18_directReversalWithoutIndependentExit`（`Fm83Windows.lean:347`）
  * `Chan.Audit.Separation.Fm83Windows.b19_twoLegalDecompositions`（`Fm83Windows.lean:95`）
  * `Chan.Audit.Separation.Fm83Nest.b20_mainAndStrictSeparate`（`Fm83Nest.lean:179`）
  * `Chan.Audit.Math.Fm83NestLiteral.refute_b20_everyValidNestChainHasAllSameLevelDivProposal`（`Fm83NestLiteral.lean:216`）
  * `Chan.Audit.Separation.Fm83Turn.wit_C3_smallDiv_not_implies_reverseThird`（`Fm83Turn.lean:286`）
  * `Chan.Audit.Separation.Fm83Turn.wit_C3_smallDiv_and_reverseThird_both_true`（`Fm83Turn.lean:448`）
  * `Chan.Audit.Separation.Fm83Turn.wit_C3_reverseThird_not_implies_smallDiv`（`Fm83Turn.lean:473`）
  * `Chan.Audit.Separation.Fm83TrendKind.b22_formingAndFinishedSeparate`（`Fm83TrendKind.lean:43`）
  * `Chan.Audit.Math.LiteralRefutations.refute_b23_unconditionalHigherCenterWithoutLivenessLiteral`（`LiteralRefutations.lean:239`）
  * `Chan.Audit.Separation.Fm83Consol.b16_postHocCannotBePrefixSignal`（`Fm83Consol.lean:147`）
  * `Chan.Audit.Separation.Fm83Consol.b16_confirmationUsesOwnReturnGuard`（`Fm83Consol.lean:155`）
  * `Chan.Audit.Separation.Fm83Turn.b18_finishedTurnWithoutThreeLabels`（`Fm83Turn.lean:494`）
* **C 描述不宽于陈述**：发现 1 处参数概念混淆。
  * **B-21（第 13 行）**：草稿写「`Chan.Audit.Separation.Fm83Turn.wit_C3_reverseThird_not_implies_smallDiv` 给出反向三类真而该分析器上任意小级和切点的触发均假」。核对 `Fm83Turn.lean:475` 与 `Chan/Defs/Dynamics/Divergence.lean:527-535`，全称量化的 `turn` 参数是原行情的**转折时点**（满足 `h.length - 1 ≤ turn` 并传入 `oldTrend? g.stage side turn`，在同文件兄弟定理里取 12 与 13），而非分解的「切点」（该帧切点表为 `[0, 8, 11]`）；同稿第 21 行亦将 `12` 正确称为「时点 12」。应将「切点」改为「转折时点」。其余各条（B-15 至 B-20、B-22、B-23 与附录 1 至 4）陈述、手给帧与局部规则限定、数值（`[8]`、`[12,8]`、`[10]`、5、时点 12 等）与方向均准确。
* **D 结论类别**：通过。已检索 `formal_math/Chan/Defs/Limits/` 与 `Chan/Defs/Level/TrendType.lean` 核实：主干确无绑定同一价格路径、塔与切点的后继事件接口（B-17 缺口属实），`TrendFormingProspect` 确不读力度或背驰（B-22 缺口属实）。
* **E 台账状态**：通过。B-15 `已分离`、B-16 `已分离`、B-17 `null`、B-18 `已分离`、B-19 `已分离`、B-20 `已分离`、B-21 `已分离`、B-22 `null`、B-23 `已否证`，与 `formalization.yaml` 逐项一致；B-23 的 `delivery_state` 确为 `待证反例陈述`。
* **F 链接**：通过。PR #2637、squash 提交 `dbb91e0dbb40e51c31210d7258e54891cb4b56ec`、独审评论 `#issuecomment-7508348389` 与 `#2598#issuecomment-7508908486` 第 3 项均可达且内容相符。
* **G 写法**：通过。无破折号、无装饰性表情符号、无新引 `课号:行号` 或缠论原文句子、无过程叙述或评价；对 #2598 第 3 项转述准确。

### 替换清单

1. 位置：`draft-2629.md` 第 13 行（`### 各组` 下 B-21）
   * 原句：

```markdown
* **已入库** B-21：对手给的已认证前后帧（并非同源两层规范塔的输出），`Chan.Audit.Separation.Fm83Turn.wit_C3_smallDiv_not_implies_reverseThird` 给出小级触发真、大级反向三类假，`Chan.Audit.Separation.Fm83Turn.wit_C3_smallDiv_and_reverseThird_both_true` 给出双真，`Chan.Audit.Separation.Fm83Turn.wit_C3_reverseThird_not_implies_smallDiv` 给出反向三类真而该分析器上任意小级和切点的触发均假。`audit_status`：`已分离`。
```

   * 替换句：

```markdown
* **已入库** B-21：对手给的已认证前后帧（并非同源两层规范塔的输出），`Chan.Audit.Separation.Fm83Turn.wit_C3_smallDiv_not_implies_reverseThird` 给出小级触发真、大级反向三类假，`Chan.Audit.Separation.Fm83Turn.wit_C3_smallDiv_and_reverseThird_both_true` 给出双真，`Chan.Audit.Separation.Fm83Turn.wit_C3_reverseThird_not_implies_smallDiv` 给出反向三类真而该分析器上任意小级和转折时点的触发均假。`audit_status`：`已分离`。
```

### 观察

* B-23 的否证定理早已随 PR #2561 入库，「入库与核验」一节只列本轮入库 PR #2637。

## 五、`draft-2630.md`（FM-84，#2630）

**结论：可发布**

### 逐项核对（A 至 G）

* **A 完整性**：通过。票面组表 17 组（B-24 至 B-40）与计划附录 4 条全部一一对应，无多出、无缺失、无错位。
* **B 名字**：通过。全部 26 个唯一全限定名（共 32 处引用）均在 `origin/main` 核实存在且拼写一致：
  * `Chan.Audit.Math.Fm84EmptyTower.legacyExistenceByEmptyTower`（`Fm84EmptyTower.lean:19`）
  * `Chan.Audit.Math.Fm84EmptyTower.emptyTowerCannotSupplyFirstCut`（`Fm84EmptyTower.lean:34`）
  * `Chan.Audit.Math.Fm84EmptyTower.silentExistenceByEmptyTower`（`Fm84EmptyTower.lean:26`）
  * `Chan.Audit.Separation.Fm84TiedCuts.existsWithoutCanonicalUnique`（`Fm84TiedCuts.lean:52`）
  * `Chan.Audit.Math.Fm84M14.refutePointwiseSignEquiv`（`Fm84M14.lean:208`）
  * `Chan.Audit.Separation.Fm84BasesAndRules.differentBasesDifferentDepth`（`Fm84BasesAndRules.lean:43`）
  * `Chan.Audit.Separation.Fm84BasesAndRules.differentBasesDifferentFirstLayer`（`Fm84BasesAndRules.lean:26`）
  * `Chan.Audit.Separation.Fm84BasesAndRules.differentRulesDifferentFirstCut`（`Fm84BasesAndRules.lean:50`）
  * `Chan.Audit.Separation.Fm84Pending.twoExtensionReads`（`Fm84Pending.lean:26`）
  * `Chan.Audit.Separation.Fm84Pending.currentReadNotConfirmed`（`Fm84Pending.lean:45`）
  * `Chan.Audit.Separation.Fm84Pending.completedCanonical`（`Fm84Pending.lean:57`）
  * `Chan.Audit.Math.Fm84B31.pairwiseFiniteSeparation`（`Fm84B31.lean:46`）
  * `Chan.Audit.Math.Fm84B31.pairwiseUpperSuffixOutside`（`Fm84B31.lean:55`）
  * `Chan.Audit.Math.Fm84B31.strengthenedPullbackClosure`（`Fm84B31.lean:19`）
  * `Chan.Audit.Literal.b31_localPairwiseArgumentUnforced`（`DynamicsAndAudit.lean:158`）
  * `Chan.Audit.Math.LiteralRefutations.refute_b36_standAboveEdgeEnsuresPenBeforeFailureLiteral`（`LiteralRefutations.lean:295`）
  * `Chan.Audit.Math.LiteralRefutations.b36_longWitness_no_top_fractal`（`LiteralRefutations.lean:320`）
  * `Chan.Audit.Math.Fm84B37.countBoundary`（`Fm84B37.lean:38`）
  * `Chan.Audit.Math.Fm84B37.withinNineWindow`（`Fm84B37.lean:57`）
  * `Chan.Audit.Math.Fm84B37.refuteNoUpgradeBoundary`（`Fm84B37.lean:61`）
  * `Chan.Audit.Math.Fm84B37.endingGeometryDoesNotSupplyMonitor`（`Fm84B37.lean:83`）
  * `Chan.Audit.Math.Fm84B37.midpointExitWithoutThird`（`Fm84B37.lean:88`）
  * `Chan.Audit.Math.LiteralRefutations.refute_b38_centerTheorem2ExhaustiveLiteral`（`LiteralRefutations.lean:356`）
  * `Chan.Audit.Math.LiteralRefutations.refute_b38_centerTheorem2ExhaustiveSameLevelDecompLiteral`（`LiteralRefutations.lean:389`）
  * `Chan.Audit.Math.LiteralRefutations.b38_sameLevelDistinct_no_branch`（`LiteralRefutations.lean:417`）
  * `ChanTest.Closeout2322Witnesses.thm_returnUnderBudget_refuted_all_deadlines`（`Closeout2322Witnesses.lean:511`）
* **C 描述不宽于陈述**：通过。逐条核对 Lean 陈述：
  * B-24：`legacyExistenceByEmptyTower`、`emptyTowerCannotSupplyFirstCut`、`existsWithoutCanonicalUnique`（常值抽取器、手给四段与并列规则）均精确。
  * B-25：`refutePointwiseSignEquiv` 的参数前提（`2 ≤ k`、`1 ≤ fast < slow`、`1 < sig` 及字面命题中 `sig' > 1` 排除细档信号周期 1）与末点脉冲构造均精确。
  * B-26、B-29、B-32：`differentBasesDifferentDepth`（行数 0、1）、`differentBasesDifferentFirstLayer`、`differentRulesDifferentFirstCut`（9 与 3）、`silentExistenceByEmptyTower` 均精确。
  * B-28：`twoExtensionReads`（八段前缀、尾 3 确认假真）、`currentReadNotConfirmed`、`completedCanonical`（追加 1、切点行 `[0,3,6,9]`）均精确。
  * B-31：`pairwiseFiniteSeparation`（向下力度 9 回核、向上力度 4 不回核，模块内谓词 `returned`）、`pairwiseUpperSuffixOutside`（恒定末价 15 恒高于核上沿 14）、`strengthenedPullbackClosure` 均精确，并明确不承担 `b31_localPairwiseArgumentUnforced`。
  * B-36、B-37、B-38 与附录 1 至 4：全部与 Lean 陈述及数值（余七根、第 9/10 次、`geometryRead` 五元组、D2 固定过冲模型与任意自然数期限）精确一致。
* **D 结论类别**：通过。B-27、B-30、B-33 至 B-35、B-39、B-40 标「性质上不适用」符合各组性质与台账口径；已检索 `formal_math/Chan/Defs/` 确认主干无同级监控对象与实际终结次级震荡读取器（B-37 与附录 4 缺口属实）；附录 2 的 D2 登记已在提交 `396e3232616b7fea5cf39b066b63e27ef42913ef` 的 `formalization.yaml` 第 1201 行（B-17 `history_revision`）与 `HISTORY.md` 第 5 行核实存在。
* **E 台账状态**：通过。17 组 `audit_status`（B-24/25/26/28/29/31/32 `已分离`，B-27/30/37/39/40 `null`，B-33/34/35 `不可证伪`，B-36/38 `已否证`）全部与 `formalization.yaml` 一致；B-27、B-30、B-39 的 `target_audit_status` 确为 `已分离`；B-36、B-38 的 `delivery_state` 确为 `待证反例陈述`。
* **F 链接**：通过。PR #2637、squash 提交、独审评论与 `#2598#issuecomment-7508908486` 第 1、3 项均准确。
* **G 写法**：通过。无破折号、无装饰性表情符号、无新引 `课号:行号` 或缠论原文句子、无过程叙述或评价；对 #2598 第 1、3 项转述准确。

### 替换清单

无。

### 观察

* B-36、B-38 的否证定理在 PR #2561 已入库，附录 2 的 D2 定理原在 `ChanTest`，「入库与核验」一节只列本轮入库 PR #2637。

## 六、`draft-2631.md`（FM-85，#2631）

**结论：改后可发布**

### 逐项核对（A 至 G）

* **A 完整性**：通过。票面组表 6 组（B-41 至 B-46）与计划附录 3 条全部一一对应，无多出、无缺失、无错位。
* **B 名字**：通过。全部 7 个唯一全限定名（共 13 处引用）均在 `origin/main` 核实存在且拼写一致：
  * `Chan.Audit.Cases.Fm85AuthorCases.case026_seed_and_touch`（`Fm85AuthorCases.lean:40`）
  * `Chan.Audit.Cases.Fm85AuthorCases.case026_two_windows_at_g3`（`Fm85AuthorCases.lean:49`）
  * `Chan.Audit.Cases.Fm85AuthorCases.case026_as9_adjacent_windows`（`Fm85AuthorCases.lean:72`）
  * `Chan.Audit.Cases.Fm85AuthorCases.case026_as6_geometry_yes_formal_no`（`Fm85AuthorCases.lean:60`）
  * `Chan.Audit.Cases.Fm85AuthorCases.case031_as1_lows_do_not_locate_top`（`Fm85AuthorCases.lean:89`）
  * `Chan.Audit.Cases.Fm85AuthorCases.case043_as5_both_orientations_seed`（`Fm85AuthorCases.lean:98`）
  * `Chan.Audit.Math.LiteralRefutations.refute_b42_penProofCasesPartitionLiteral`（`LiteralRefutations.lean:433`）
* **C 描述不宽于陈述**：7 个 Lean 定理本身的陈述转述（核宽、段 4、桥为空、5386.39 暂作低点、位置 2、`start + 3 ≤ 2`、`thirdSellAt` 判否、下上下与上下上两窗、整数对上两情形皆假）全部准确。但在附录第 1 项「未决」范围上存在收窄过宽的风险（见 D）。
* **D 结论类别**：发现 2 处缺口范围表述不完整。
  * **附录第 1 项（第 16 行）**：草稿写「**未决**：九例中其余八例仍有全部或部分不能回放，缺相应端点、分钟行情、MACD 输入或分段数据。」对照 `Fm85AuthorCases.lean:28-30` 与 `sources/cases/fm60a/author-statements/kernel-cases.jsonl`、`inventory/cases.jsonl`，`FM60A-026` 本身也只是在合成前缀（`g0` 至 `g4`，不含 `g7`）上核了局部关系，其 AS12（`d7g7` 内部三段）及原图坐标同样未能回放；写「九例中其余八例」容易给人 `FM60A-026` 已完整回放的印象，应显式说明 `FM60A-026` 仅核局部合成前缀且不含 `g7`。
  * **留给后续第 1 项（第 26 行）**：草稿写「`FM60A-027`、`FM60A-028` 的 `g7` 分歧等原图端点与末段内部三段；其余不可回放部分等对应的 5 分钟或 60 分钟行情、MACD 输入、图号端点表或全图分段。」对照 `inventory/cases.jsonl`，九例中的 `FM60A-020`、`FM60A-021`、`FM60A-031` 均需要 **1 分钟**行情（`FM60A-011`、`FM60A-012` 需 5 分钟，`FM60A-043` 需 60 分钟），此处遗漏了「1 分钟」，且 `FM60A-026` 同样缺原图端点与 `g7` 末段内部数据。应补齐 `FM60A-026` 与「1 分钟」。
* **E 台账状态**：通过。B-41 `判例记录`、B-42 `已否证`、B-43 `不可证伪`、B-44 `判例记录`、B-45 `不可证伪`、B-46 `null`，与 `formalization.yaml` 逐项一致；B-42 的 `delivery_state` 确为 `待证反例陈述`。
* **F 链接**：通过。PR #2637、squash 提交、独审评论与 `#2598#issuecomment-7508908486` 第 3 项均准确。
* **G 写法**：通过。无破折号、无装饰性表情符号、无新引 `课号:行号` 或缠论原文句子、无过程叙述或评价；对 #2598 第 3 项转述准确。

### 替换清单

1. 位置：`draft-2631.md` 第 16 行（`### 计划附录条目` 第 1 项）
   * 原句：

```markdown
1. **已入库**：`FM60A-026` 手给局部段列保留起点和触边、不触核关系，其余端点用相容值补齐。`Chan.Audit.Cases.Fm85AuthorCases.case026_seed_and_touch` 给出两段不成枢、三段成核及触边后核不变；`Chan.Audit.Cases.Fm85AuthorCases.case026_two_windows_at_g3` 给出不同核宽的两窗同在段 4 定位离开；`Chan.Audit.Cases.Fm85AuthorCases.case026_as9_adjacent_windows` 给出两窗相邻、桥为空。`Chan.Audit.Cases.Fm85AuthorCases.case031_as1_lows_do_not_locate_top` 把 5386.39 暂作低点，在手给 K 线中固定两处低价，只改一根高价便得到不同顶分型位置；`FM60A-026` 的反事实与 `FM60A-043` 的接口检查见第 2、3 项。**未决**：九例中其余八例仍有全部或部分不能回放，缺相应端点、分钟行情、MACD 输入或分段数据。
```

   * 替换句：

```markdown
1. **已入库**：`FM60A-026` 手给局部段列保留起点和触边、不触核关系，其余端点用相容值补齐。`Chan.Audit.Cases.Fm85AuthorCases.case026_seed_and_touch` 给出两段不成枢、三段成核及触边后核不变；`Chan.Audit.Cases.Fm85AuthorCases.case026_two_windows_at_g3` 给出不同核宽的两窗同在段 4 定位离开；`Chan.Audit.Cases.Fm85AuthorCases.case026_as9_adjacent_windows` 给出两窗相邻、桥为空。`Chan.Audit.Cases.Fm85AuthorCases.case031_as1_lows_do_not_locate_top` 把 5386.39 暂作低点，在手给 K 线中固定两处低价，只改一根高价便得到不同顶分型位置；`FM60A-026` 的反事实与 `FM60A-043` 的接口检查见第 2、3 项。**未决**：`FM60A-026` 仅核局部合成前缀且不含 `g7`，其余八例全部或部分不能回放，九例均缺相应原图端点、分钟行情、MACD 输入或分段数据。
```

2. 位置：`draft-2631.md` 第 26 行（`### 留给后续` 第 1 项）
   * 原句：

```markdown
* `FM60A-027`、`FM60A-028` 的 `g7` 分歧等原图端点与末段内部三段；其余不可回放部分等对应的 5 分钟或 60 分钟行情、MACD 输入、图号端点表或全图分段。
```

   * 替换句：

```markdown
* `FM60A-026` 至 `FM60A-028` 的原图端点与 `g7` 所在末段内部三段；其余不可回放部分等对应的 1 分钟、5 分钟或 60 分钟行情、MACD 输入、图号端点表或全图分段。
```

### 观察

* B-42 的否证定理早已随 PR #2561 入库，「入库与核验」一节只列本轮入库 PR #2637。

## 未能核实的条目

1. **未编译 Lean**：按任务要求本工位未启动 `lake`，全部定理陈述与定义体均以静态读源码核对，未重新运行 Lean 内核编译或公理检查（编译与公理以 PR #2636、#2637 托管检查与独立核验记录为前提）。
2. **仓外规划原件未读取**：票面引用的 `/home/workspace/fm/w2-2296-plan-appendix.md` 与 `/home/workspace/fm/FM-MASTER-PLAN-v2.md` 不在本机，因此 #2627 附录第 1 项「两个字面命题之否定」的原附录确切靶命题未能直接回查原件（草稿已将该项标为未决并并列两对已入库否证，处理相符）。
3. **PR #2646 合入提交占位符**：PR #2646 核对时处于 `open` 状态，草稿中 `{{SQUASH_2646}}` 待主控合入后回填（按任务要求不算问题）。
