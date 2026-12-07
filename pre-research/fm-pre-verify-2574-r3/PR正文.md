Refs #2565
Refs #2560
Refs #2557

本 PR（角色 `decl`）一次收清三张票中仅涉及文档串、注释与台账的欠账：甲、完成 #2560 验收最后一条，将 `formal_math/Chan/Defs/Base/Pen.lean` 中关于 `2n²+1` 燃料预算的待证注释改为已证并指向主干定理；乙、完成 #2565 第二部分，更新 `formal_math/Chan/Defs/Dynamics/Divergence.lean` 中 `confirmedCase?`、`NestedDivChain`、`StrictNestedDivChain` 的文档串并在台账登记 #2556 五处结论；丙、完成 #2557 补记要求，将 PR #2563 见证分类清单中 (a)(b)(c) 三类见证按对象登记至 `formal_math/formalization.yaml` 与 `formal_math/HISTORY.md`。本次不改任何声明的陈述或定义体，不改 `formal_math/statement-lock.json`，声明锁零差分。

## 一、三项改动摘要

### 甲、#2560 验收最后一条：`Pen.lean` 预算注释与 B-7 核查

证明已由 PR #2571（合入提交 `beca2bbd4b39f744ce1a535136cd449c97fa8a3f`）入主干。改动 `formal_math/Chan/Defs/Base/Pen.lean` 三处注释与文档串，口径严格对齐 #2560 评论第 1 条（不扩大范围）；另核查 `formalization.yaml` 与 `HISTORY.md` 的 B-7 原文，确认此前未写与预算待证义务同义的措辞，本次在 B-7 同步补记 R-5 预算充分性已证结论与定理名。

1. `Chan.Defs.Base.penPivots` 文档串（第 141 至 143 行）：

改前：
```lean
/-- 从左至右保留初始有效极值。新极值反证当前后缀时逐级重试前驱，
不按全局笔数重选首端；最后以 `2n²+1` 为燃料预算对在线链作修补与可互换等值破平
（预算充分性为待证义务，见 #2560；燃料耗尽时直接返回当前链）。
```

改后：
```lean
/-- 从左至右保留初始有效极值。新极值反证当前后缀时逐级重试前驱，
不按全局笔数重选首端；最后以 `2n²+1` 为燃料预算对在线链作修补与可互换等值破平
（预算充分性已由 #2560 证出，见 `Chan.Proofs.PenInvariantsBudget.r5_penPivots_budget_sufficient` 与
`Chan.Proofs.PenInvariantsBudget.r5_saturatePivots_reaches_fixpoint`：无额外输入前提，成功修补至多 `2n²` 次，
返回的链从链首再调用 `Chan.Defs.Base.penPivots.penRepair` 必得 `none`，因而满足 `Chan.Defs.Base.penChoicesSaturated`；
不动点到声明式饱和是单向的，上界是否紧没有证）。
```

2. `Chan.Defs.Base.penPivots.saturatePivots` 上方行注释与文档串（原第 250 至 257 行）：

改前：
```lean
  -- `2n²+1` 的预算充分性是待证义务，见 #2560。
  -- 带燃料的递归本身会终止，尚缺的是「实际锚链在该预算内到达不动点」的一般证明；燃料耗尽时函数直接返回当前链。
  -- 证明思路（未经验证）：候选按同类极值及破平顺序各取 1..n 的秩，每个端点计 n + 秩；
  -- 择优替换严格增秩，细分增加两项，扩展新增一项且至多让一个旧端点降 n-1 秩；
  -- 若每次修补总分严格增加且链无重复、至多 n 项，则总分不超过 2n²。
  /-- 在给定燃料预算内反复修补端点、替换与细分三项；遇不动点提前返回，燃料耗尽时直接返回当前链。
  `2n²+1` 预算对实际锚链到达不动点的充分性为待证义务，见 #2560。
```

改后：
```lean
  -- `2n²+1` 预算的充分性已由 #2560 证出，见 `Chan.Proofs.PenInvariantsBudget.r5_penPivots_budget_sufficient` 与
  -- `Chan.Proofs.PenInvariantsBudget.r5_saturatePivots_reaches_fixpoint`：
  -- 对任意线性序价格类型、笔规则、合并 K 线列与破平策略，设扫描到的局部分型数为 n，
  -- 从解析器实际折栈得到的锚链出发，成功修补至多 `2n²` 次；以 `2n²+1` 为燃料返回的链从链首再调用
  -- `Chan.Defs.Base.penPivots.penRepair` 必得 `none`，因而满足 `Chan.Defs.Base.penChoicesSaturated`；无额外输入前提。
  -- 不动点到声明式饱和是单向的（反向有反例，见 `ChanTest.PenInvariantsWitnesses.witness_choicesSaturated_not_fixpoint`）；上界 `2n²` 是否紧没有证。
  /-- 在给定燃料预算内反复修补端点、替换与细分三项；遇不动点提前返回，燃料耗尽时直接返回当前链。
  对解析器实际折栈得到的锚链，`2n²+1` 预算已证充分（无额外输入前提）：成功修补至多 `2n²` 次，
  返回链从链首再调用 `Chan.Defs.Base.penPivots.penRepair` 必得 `none`，因而满足 `Chan.Defs.Base.penChoicesSaturated`；
  见 `Chan.Proofs.PenInvariantsBudget.r5_penPivots_budget_sufficient` 与
  `Chan.Proofs.PenInvariantsBudget.r5_saturatePivots_reaches_fixpoint`（不动点到声明式饱和是单向的，上界是否紧没有证）。
```

### 乙、#2565 第二部分：`Divergence.lean` 文档串与 #2556 五处台账登记

第一部分定理与见证已由 PR #2568（`f9ea058a94363ceacc5c9c07c206693d59ba0823`）入主干。改动 `formal_math/Chan/Defs/Dynamics/Divergence.lean` 三处文档串（原有引文块一字未动）：

1. `Chan.Defs.Dynamics.DivGeometry.confirmedCase?` 文档串（原第 353 至 355 行）：

改前：
```lean
/-- 沿实际延拓寻找终结证据；尚未终结时不发出标签。
[079:52] 「有人可能会提这样无聊的问题，在背驰的地方让他不背驰继续上涨难道不可以吗？这是一句废话，没有任何地方是该背驰的，背驰是一个合力的结果，如果合力最终的结果把可能的背驰给破坏了，就证明这地方没出现背驰，这也是合力的结果。」
-/
```

改后：
```lean
/-- 沿实际延拓寻找终结证据；尚未终结时不发出标签。
内部反转一支现行以 `z.start` 调用 `Chan.Defs.Dynamics.ConsolDiv`：此时入枢窗恒为空
（见 `Chan.Proofs.DivergenceCloseout.last_scope_is_singleton`、
`Chan.Proofs.DivergenceCloseout.second_branch_entry_always_none`、
`Chan.Proofs.DivergenceLimitsInternalBranch.consolWindowPair_zStart_entry_none`），
该支与显式只调再离窗的写法对所有输入逐点相等
（见 `Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith_zStart_eq`、
`Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith_zStart_eq_repeatOnly`），
只经再离窗返回 `Chan.Defs.Dynamics.TrendEndCase.internalReversal`（正例见 `ChanTest.Closeout2322Witnesses.internal_reversal_reachable` 与
`ChanTest.Fm2556InternalBranchWitnesses.wit_repeat_b145_internal_b23_none`）。
以下三个未定点在 #2556 登记为未决，留给 #2296 冻结时定：首次进入的比较是否归入此支、
多段连接取整段还是末段、与反向第三类事件重叠时标签归谁。
[079:52] 「有人可能会提这样无聊的问题，在背驰的地方让他不背驰继续上涨难道不可以吗？这是一句废话，没有任何地方是该背驰的，背驰是一个合力的结果，如果合力最终的结果把可能的背驰给破坏了，就证明这地方没出现背驰，这也是合力的结果。」
-/
```

2. `Chan.Defs.Dynamics.NestedDivChain` 文档串（原第 431 至 435 行）：

改前：
```lean
/-- #2322 U-4 主口径：层深严格下降，可跳层；原始闭跨度按非严格 `SpanWithin` 嵌套，允许相等。
顶层须为背驰段，内层只须在实际分解中可观测。
[027:38] 「以万科为例子，季度图上的第三段，在月线上，可以找到针对月线最后中枢的背驰段，而这背驰段，一定在季度线的背驰段里，而且区间比之小，把这个过程从月线延伸到周线、日线、30分钟、5分钟、1分钟，甚至是每笔成交，这区间不断缩小，在理论上，甚至可以达到这样一种情况，就是明确指出，就这一笔是万科历史底部的最后一笔成交，这成交完成意味着万科一个历史性底部的形成与时代的开始。」
[056:66] 「这个例子说明，一个大的盘整背驰段的内部结构，完全可以不必有该级别的背驰，完全可以小级别转大级别，昨天的图上就有这样一个标准的例子。」
-/
```

改后：
```lean
/-- #2322 U-4 主口径：层深严格下降，可跳层；原始闭跨度按非严格 `Chan.Defs.Dynamics.SpanWithin` 嵌套，允许相等。
顶层须为背驰段，内层只须在实际分解中可观测。
本谓词不要求各层右端点等于当下（`h.length - 1`），不单独担保当下定位
（下层右端早于当下的见证见 `ChanTest.Closeout2322Witnesses.wit_checkedChain_early_right_end` 与
`ChanTest.Fm2556NestedAndLimitsWitnesses.wit_n1_true_n23_false_early_end`）；
在与本谓词合取的前提下，末项右端等于当下、各项右端等于当下、相邻右端对齐三种钉在当下的写法已证逐点等价
（见 `Chan.Proofs.DivergenceLimitsNestedRightEnd.divSegment_last_eq_now`、
`Chan.Proofs.DivergenceLimitsNestedRightEnd.nested_n2_n3a_n3b_equiv`、
`Chan.Proofs.DivergenceLimitsNestedRightEnd.pinned_implies_unconstrained`、
`Chan.Proofs.DivergenceLimitsNestedRightEnd.n1_eq_pinned_of_singleton`），
是否新增钉在当下的派生谓词留给 #2296 冻结时定。
[027:38] 「以万科为例子，季度图上的第三段，在月线上，可以找到针对月线最后中枢的背驰段，而这背驰段，一定在季度线的背驰段里，而且区间比之小，把这个过程从月线延伸到周线、日线、30分钟、5分钟、1分钟，甚至是每笔成交，这区间不断缩小，在理论上，甚至可以达到这样一种情况，就是明确指出，就这一笔是万科历史底部的最后一笔成交，这成交完成意味着万科一个历史性底部的形成与时代的开始。」
[056:66] 「这个例子说明，一个大的盘整背驰段的内部结构，完全可以不必有该级别的背驰，完全可以小级别转大级别，昨天的图上就有这样一个标准的例子。」
-/
```

3. `Chan.Defs.Dynamics.StrictNestedDivChain` 文档串（原第 441 至 443 行）：

改前：
```lean
/-- #2322 U-4 字面理想档：相邻逐层且跨度真包含；顶层背驰与下层来源验证与主口径一致。
[027:38] 「以万科为例子，季度图上的第三段，在月线上，可以找到针对月线最后中枢的背驰段，而这背驰段，一定在季度线的背驰段里，而且区间比之小，把这个过程从月线延伸到周线、日线、30分钟、5分钟、1分钟，甚至是每笔成交，这区间不断缩小，在理论上，甚至可以达到这样一种情况，就是明确指出，就这一笔是万科历史底部的最后一笔成交，这成交完成意味着万科一个历史性底部的形成与时代的开始。」
-/
```

改后：
```lean
/-- #2322 U-4 字面理想档：相邻逐层且跨度真包含；顶层背驰与下层来源验证与主口径一致。
本谓词不要求各层右端点等于当下（`h.length - 1`），不单独担保当下定位
（下层右端早于当下的见证见 `ChanTest.Closeout2322Witnesses.wit_checkedChain_early_right_end` 与
`ChanTest.Fm2556NestedAndLimitsWitnesses.wit_n1_true_n23_false_early_end`）；
在与本谓词合取的前提下，末项右端等于当下、各项右端等于当下、相邻右端对齐三种钉在当下的写法已证逐点等价
（见 `Chan.Proofs.DivergenceLimitsNestedRightEnd.divSegment_last_eq_now`、
`Chan.Proofs.DivergenceLimitsNestedRightEnd.strict_nested_n2_n3a_n3b_equiv`），
是否新增钉在当下的派生谓词留给 #2296 冻结时定。
[027:38] 「以万科为例子，季度图上的第三段，在月线上，可以找到针对月线最后中枢的背驰段，而这背驰段，一定在季度线的背驰段里，而且区间比之小，把这个过程从月线延伸到周线、日线、30分钟、5分钟、1分钟，甚至是每笔成交，这区间不断缩小，在理论上，甚至可以达到这样一种情况，就是明确指出，就这一笔是万科历史底部的最后一笔成交，这成交完成意味着万科一个历史性底部的形成与时代的开始。」
-/
```

### 丙、台账逐条目登记摘要（`formalization.yaml` 与 `HISTORY.md` 同步更新 13 条）

以下 13 条原有 `history_revision` 均在末尾同步追加（不改动任何其他字段，35 条非空 `history_revision` 与 `HISTORY.md` 保持精确同步）：

- **B-1**：登记 #2320 的 (a) 类同输入配置对照见证 `w11c_core_break_without_retest`、`w13_nocap_continuous_vs_unretested`、`w12_same_level_depth_dispatch`。
- **B-6**：登记 #2321 的 (a) 类同输入 `SegRuleConfig` 对照见证 `w9_11_12_segment_forward_and_parse`、`w9_parseSegments_strict_vs_relaxed`、`w9Pivot_parseSegments_configs`。
- **B-7**：补记 #2560 `R-5` 预算充分性已证（指向 `r5_penPivots_budget_sufficient`、`r5_saturatePivots_reaches_fixpoint` 与反例 `witness_choicesSaturated_not_fixpoint`）；登记 #2321 的 (a) 类同输入对照见证 `w4_disjointFractalPenRule_default`、`r9_internal_stack_tracking` 及五条破平见证（含 `Closeout2321Regressions.w7a_parsePens_tie_break` 与历史原件对应项 `Fm10dBaseRegressions.w7a_parsePens_tie_break`、`f4_tie_changes_pen_count`、`f7_full_tie_diverges`、`interiorTie_oldPen_tie_break`、`interiorTie_newPen_tie_break`）；保留 B-7 原有的 R-7 / #2558 句未动。
- **B-11**：登记 #2320 的 (a) 类同输入开关对照见证 `w16_breakout_retest_switches`（`BreakoutRetest`，注明正式 `thirdGeometry` 不调用该模板，U-3 冻结取舍留给 #2296）。
- **B-12**：登记 #2322 的 (a) 类同输入规格对照见证 `Paper.w23_formation_deadline_separates`、`Paper.w23_unbounded_on_path`、`Paper.w23_global_unbounded_fails`（对比 `WeakSafetySpec` 与 `UnboundedWeakSafetySpec`，区分单路径退出断言与全路径规格）。
- **B-13**：登记 #2320 的 (b) 类已裁双观察谓词回归 `w20a_oscillation_waits_for_reversal`、`w20b_gap_reversal_confirmed`、`w20c_sell_touch_unconfirmed`，以及 (c) 类归 #2555 结论的触边段方向分歧见证 `oscillationBuy_flip_reachable`（原文未定、并列登记，留给 #2296）。
- **B-15**：登记 #2556 第一处结论（创新极值参照集 C1 至 C4 四种读法原文未定、并列登记，不写淘汰；蕴含链、一致条件、镜像与因果条件、创新极值不无条件蕴含出核反例与带前提正向出核定理，及 #2322 L1/K-3 的 (c) 类见证 `wit_k3_reference_set_gap`）；登记 #2322 的 (a) 类盘整背驰双窗对照 `w13` 与 `w13_combined`（注明用两个不同帧，不是同一帧两窗并存例三）。
- **B-17**：登记 #2322 的 (a) 类同输入声明对照见证 `w15`（U-3 越沿与落核）、`thm_returnUnderBudget_refuted_all_deadlines` 与 `thm_overshoot_satisfies_crossing`（L11 过冲模型对比 `ReturnUnderBudgetStmt` 与 `BoundedCrossingReturn`）、`Paper.PullbackRegression.w26_incomparable_pullbacks`（U-7 `PullbackHyp` 与 `LinearPullbackHyp` 互不可比）。
- **B-18**：登记 #2556 第二处结论与 #2322 L2 的 (c) 类见证（`last_scope_is_singleton`、`second_branch_entry_always_none`、`internal_reversal_reachable`）：现行 `confirmedCase?` 内部反转支以 `z.start` 调 `ConsolDiv` 时入枢窗恒为空、与显式只调再离窗逐点相等、只经再离窗返回内部反转；B2/B3 恒不返回内部反转；B4（`prev.stop`）与多段连接取整段（`confirmedWholeEntry`）两种未落地候选改法并列登记；与参照集耦合及 #2479 重跑结果；三个未定点原文未定，留给 #2296。
- **B-19**：登记 #2322 的 (a) 类同输入力度读法对照 `w5`（`maAvgForce` 与 `maSignedAvgForce`），以及归 #2555 结论的 (c) 类连接段方向读取分歧见证 `trendFirstBuy_flip_reachable`（#2320 F3 独审规范塔补证）与 `wit_firstPoint_connector_dir_asymmetry`（#2322 L6，原文未定、并列登记，留给 #2296）。
- **B-20**：登记 #2322 的 (a) 类 `Paper.w17a_rejects_unobserved_lower_span`（下层可观察性与 `NestedDivChain` / `StrictNestedDivChain` 对照），以及 #2556 第三处结论与 #2322 L3 的 (c) 类见证 `wit_checkedChain_early_right_end`（两现行谓词不约束右端等于当下、不单独担保当下定位；在相应主干链谓词成立时，末项在当下、各项在当下与相邻右端对齐三种检验等价；保留现行，是否新增派生谓词留给 #2296）。
- **B-21**：登记 #2556 第五处结论与 #2322 W18a/W18b 的 (c) 类见证（`Paper.w18a_requires_sublevel_third_sell`、`Paper.w18a_literal`、`Paper.w18b`）：依正文 `053:28`「没有该级别的第一类买卖点」与 `044:24`、`044:26`、`044:30`，小转大不接进 `firstPoint`，维持现行；无本级一类点时仍可有本级二类机会而现行 `secondStrength?` 以 `firstPoint` 为前置，二类点入口留给 #2296。
- **B-24**：登记 #2556 第四处结论与 #2322 L4 的 (c) 类见证（`Paper.per_layer`、`Paper.no_uniform`）：有界终结三种规格 T1（跨层常数界，主干现行）、T2（按层给界）、T3（指定层）原文未定、并列登记，不写淘汰；记录两方向读数器见证（`wit_geometric_t2_true_t1_false` 与 `unboundedDepthUniform`）；明确「指定层有界活性加九段升级封顶推出有界终结」原命题未证，已证的是补了 `StepsMonotone` 与 `CarryCapBridge` 两个桥接前提的版本；冻结选型留给 #2296。

## 二、丙部分：PR #2563 见证分类清单到 B 条目对照表

### 1. 已登记的 (a)(b)(c)：清单 41 项，登记 42 个不同全限定名（第 42 个是 `w7a_parsePens_tie_break` 的历史原件对应声明，不是新的一种分歧）

| 类别 | 来源票与见证编号 | 主干全限定名 | 区分的对象 | 登记条目 |
|---|---|---|---|---|
| (a) | #2320 W11c | `ChanTest.Closeout2320Regressions.w11c_core_break_without_retest` | 同输入对比 `carryNineRule default`（`some 0`）与 `noCapRule`（`none`，配下条） | B-1 |
| (a) | #2320 W13 | `ChanTest.Closeout2320Regressions.w13_nocap_continuous_vs_unretested` | 同输入对比 `noCapRule`（`none`）与 `carryNineRule default`（`some 0`，配前条） | B-1 |
| (a) | #2320 W12 | `ChanTest.Closeout2320Regressions.w12_same_level_depth_dispatch` | 同输入对比 `sameLevelRule 0 noCapRule` 与 `sameLevelRule 1 seededRule` | B-1 |
| (a) | #2320 W16 | `ChanTest.Closeout2320Regressions.w16_breakout_retest_switches` | 同输入对比 `BreakoutRetest` 的 `allowGapLeave` 与 `useExitEndpoint` 开关组合 | B-11 |
| (a) | #2321 W4 | `ChanTest.Closeout2321Regressions.w4_disjointFractalPenRule_default` | 同输入对比 `disjointFractalPenRule` 作用于 `newPenRule` 与 `⟨3, 0, false⟩` | B-7 |
| (a) | #2321 R-9 | `ChanTest.Closeout2321Regressions.r9_internal_stack_tracking` | 固定 `⟨3, 0, false⟩` 同边对比打开与关闭 `disjointFractalPenRule` 并核在线栈 | B-7 |
| (a) | #2321 W7a | `ChanTest.Closeout2321Regressions.w7a_parsePens_tie_break` | 同输入对比 `PenTiePolicy.preferEarlier` 与 `PenTiePolicy.preferLater` | B-7 |
| (a) | #2321 W7a（原件） | `ChanTest.Fm10dBaseRegressions.w7a_parsePens_tie_break` | 同上（历史原件 `Fm10dRegression.lean` 第 112 行对应项） | B-7 |
| (a) | #2321 R-4 / F4 | `ChanTest.Fm10dBaseRegressionsB.f4_tie_changes_pen_count` | 同输入对比 `preferEarlier`（1 笔）与 `preferLater`（2 笔） | B-7 |
| (a) | #2321 F7 | `ChanTest.Fm10dBaseRegressionsB.f7_full_tie_diverges` | 同输入对比 `preferEarlier` 与 `preferLater` | B-7 |
| (a) | #2321 原件 L345 | `ChanTest.Fm10dBaseRegressionsB.interiorTie_oldPen_tie_break` | `oldPenRule` 同输入对比 `preferEarlier` 与 `preferLater` | B-7 |
| (a) | #2321 原件 L391 | `ChanTest.Fm10dBaseRegressionsB.interiorTie_newPen_tie_break` | `newPenRule` 同输入对比 `preferEarlier` 与 `preferLater` | B-7 |
| (a) | #2321 W9/W11/W12 | `ChanTest.Closeout2321Regressions.w9_11_12_segment_forward_and_parse` | 同一定理共用三档：在 w9 上比较主档与放宽确认档，在 w12c 上比较主档与极值转折档。 | B-6 |
| (a) | #2321 W9 | `ChanTest.Fm10dBaseRegressions.w9_parseSegments_strict_vs_relaxed` | 同输入对比 2 档 `SegRuleConfig` 配置 | B-6 |
| (a) | #2321 W9Pivot | `ChanTest.Fm10dBaseRegressions.w9Pivot_parseSegments_configs` | 同输入对比 3 档 `SegRuleConfig` 配置 | B-6 |
| (a) | #2322 W5 / U-1 | `ChanTest.Closeout2322Regressions.w5` | 同输入对比无向 `maAvgForce` 与带号 `maSignedAvgForce` | B-19 |
| (a) | #2322 W13a/b / U-2 | `ChanTest.Closeout2322Regressions.w13` | 分别核验 `ConsolDivEntry`（W13a）与 `ConsolDivRepeat`（W13b） | B-15 |
| (a) | #2322 W13 / U-2 | `ChanTest.Closeout2322Regressions.w13_combined` | 核验统一入口 `ConsolDiv` 在两个指名窗上均为真（两不同帧） | B-15 |
| (a) | #2322 W15 / U-3 | `ChanTest.Closeout2322Regressions.w15` | 同输入对比越沿 `DivConfirmed`（`DivCrossedCore`）与落核 `DivTouchedCore` | B-17 |
| (a) | #2322 L11 | `ChanTest.Closeout2322Witnesses.thm_returnUnderBudget_refuted_all_deadlines` | 过冲模型否证含落核 `BoundedReturn` 的 `ReturnUnderBudgetStmt` | B-17 |
| (a) | #2322 L11 | `ChanTest.Closeout2322Witnesses.thm_overshoot_satisfies_crossing` | 同一过冲模型满足越沿返回 `BoundedCrossingReturn` | B-17 |
| (a) | #2322 W17a / U-4 | `ChanTest.Closeout2322Regressions.Paper.w17a_rejects_unobserved_lower_span` | 核验下层可观察性并对比 `NestedDivChain` 与 `StrictNestedDivChain` | B-20 |
| (a) | #2322 W23 / U-5 | `ChanTest.Closeout2322Regressions.Paper.w23_formation_deadline_separates` | 对比 `WeakSafetySpec`（证否）与指定路径成枢后退出 | B-12 |
| (a) | #2322 W23 / U-5 | `ChanTest.Closeout2322Regressions.Paper.w23_unbounded_on_path` | 指定路径上的无期限退出单路径断言 | B-12 |
| (a) | #2322 W23 / U-5 | `ChanTest.Closeout2322Regressions.Paper.w23_global_unbounded_fails` | 同一读层器与买点上否证全路径规格 `UnboundedWeakSafetySpec` | B-12 |
| (a) | #2322 W26 / U-7 | `ChanTest.Closeout2322Regressions.Paper.PullbackRegression.w26_incomparable_pullbacks` | 对比一致正回复 `PullbackHyp` 与线性回复 `LinearPullbackHyp` 互不可比 | B-17 |
| (b) | #2320 W20a / U-4 | `ChanTest.Closeout2320Regressions.w20a_oscillation_waits_for_reversal` | 区分在线 `isOscillationBuy` 与确认 `isConfirmedOscillationBuy` | B-13 |
| (b) | #2320 W20b / U-4 | `ChanTest.Closeout2320Regressions.w20b_gap_reversal_confirmed` | 跳空反转输入上在线与确认震荡买均为真 | B-13 |
| (b) | #2320 W20c / U-4 | `ChanTest.Closeout2320Regressions.w20c_sell_touch_unconfirmed` | 区分在线 `isOscillationSell` 与确认 `isConfirmedOscillationSell` | B-13 |
| (c) | #2320 F7（#2555） | `ChanTest.Closeout2320Witnesses.oscillationBuy_flip_reachable` | 深度 1 规范塔上触边段起笔与收笔方向读法差异（#2555 原文未定、并列登记） | B-13 |
| (c) | #2320 F3（#2555） | `ChanTest.Closeout2320Witnesses.trendFirstBuy_flip_reachable` | 86 段深度 1 规范塔上连接段起笔与收笔方向读法差异（#2555 原文未定、并列登记） | B-19 |
| (c) | #2322 L6（#2555） | `ChanTest.Closeout2322Witnesses.wit_firstPoint_connector_dir_asymmetry` | 在两份手构深度 1 合法分解上保持连接段收笔、净价方向与 `divJudge` 不变，只将第 3 段起笔由向上改为向下，现行 `isFirstBuy` 在切点 8 由假变真（归 #2555，原文未定、并列登记） | B-19 |
| (c) | #2322 L1/K-3（#2556） | `ChanTest.Closeout2322Witnesses.wit_k3_reference_set_gap` | `MakesNewExtreme` 参照集范围差异（#2556 四档原文未定、并列登记） | B-15 |
| (c) | #2322 L2（#2556） | `Chan.Proofs.DivergenceCloseout.last_scope_is_singleton` | 若 z 是原作用域末项，从 z.start 重筛得到 [z]（#2556 内部反转支未决） | B-18 |
| (c) | #2322 L2（#2556） | `Chan.Proofs.DivergenceCloseout.second_branch_entry_always_none` | 若从 z.start 重筛的作用域为 [z]，则入枢窗为空（#2556 内部反转支未决） | B-18 |
| (c) | #2322 L2（#2556） | `ChanTest.Closeout2322Witnesses.internal_reversal_reachable` | 现行内部反转支经再离窗返回内部反转正例（#2556 内部反转支未决） | B-18 |
| (c) | #2322 L3（#2556） | `ChanTest.Closeout2322Witnesses.wit_checkedChain_early_right_end` | 下层右端早于当下时两现行嵌套链仍为真（#2556 保留现行，派生谓词留 #2296） | B-20 |
| (c) | #2322 L4（#2556） | `ChanTest.Closeout2322Regressions.Paper.per_layer` | 按层线性界 `k + 1` 成立（#2556 三种有界终结规格原文未定、并列登记） | B-24 |
| (c) | #2322 L4（#2556） | `ChanTest.Closeout2322Regressions.Paper.no_uniform` | 同一读层器对任意跨层常数界否证（#2556 三种规格原文未定、并列登记） | B-24 |
| (c) | #2322 W18a（#2556） | `ChanTest.Closeout2322Regressions.Paper.w18a_requires_sublevel_third_sell` | 缺最后次级中枢反向三卖时 `SmallDivTriggersBigTurn` 为假（#2556 不接 `firstPoint`） | B-21 |
| (c) | #2322 W18a（#2556） | `ChanTest.Closeout2322Regressions.Paper.w18a_literal` | 无原趋势时 `SmallDivTriggersBigTurn` 为假（#2556 不接 `firstPoint`） | B-21 |
| (c) | #2322 W18b（#2556） | `ChanTest.Closeout2322Regressions.Paper.w18b` | 无本级背驰时 `TurnWithoutSameLevelDiv` 为真（#2556 不接 `firstPoint`） | B-21 |

### 2. 未登记进 B 条目的 PR #2563 见证与理由

PR #2563 见证分类清单中除上述 (a)(b)(c) 三类外，另列有一栏「规则调用与接口覆盖」（由 PR #2563 第二轮返修从 (a) 栏拆出），以及其余常规回归与辅助定理。本次按 #2563 分类清单的 (a)(b)(c) 栏登记。规则调用、接口覆盖及未列入这三栏的常规回归不另计；清单之外也有同输入对照，例如 W4 的历史原件对应项，其分歧已由 B-7 的 W4 登记。未另计的各项如下：

- 来源 #2320 单规则调用与规范塔合法性回归：`ChanTest.Closeout2320Regressions.w9b_seeded_prefix_stability`、`w10b_legal_nonpreferred_seed_split`、`w9c_extension_count_not_block_length`、`w11a_nine_with_disjoint_hulls`、`w11b_non_seed_lead`、`w11d_gap_pullback_upgrades`、`w9d_deterministic_blocks`、`w9d_tail_nonmonotonic`、`w10a_nocap_rule_ranks`，以及 `ChanTest.Closeout2320Witnesses.oscillationTower_canonical_valid`、`trendTower_canonical_valid`（后两条仅证所用规范塔自身合法与规范，对应的方向分歧见证 `oscillationBuy_flip_reachable` 与 `trendFirstBuy_flip_reachable` 已登记于 B-13、B-19）。
- 来源 #2321 批量穷举、镜像等变核查与四类基底各自接口覆盖：`ChanExplore.PenBudgetExhaustive.budget_all_words_len_0_to_3`、`budget_inclusionFree_len_0_to_6`、`ChanTest.Fm10dBaseRegressions.w9_to_w12c_segDualOK`、`ChanTest.Closeout2321Regressions.w13_segmentBase_end_to_end`、`w14_15_fractalDirect_and_klineOverlap`、`w16_tickBase_flat_span`（及 `Fm10dBaseRegressions` 对应项），这些项目按 #2563 的批量覆盖、镜像或接口验证归类，不另计。四类基底并未在同一输入上互比；其中 W14 在同一输入上比较 `fractalDirectBase` 的两种初始方向，分别得到 2 段与 1 段。
- PR #2563 其余常规现行取值回归与一般性辅助定理（`Chan.Proofs.TowerCloseout.*`、`Chan.Proofs.PenSublist.*`、`Chan.Proofs.DivergenceCloseout.*` 除 L2 两条外的其余 8 条，及回归文件中未列入 (a)(b)(c) 的其余断言）：属基础回归或辅助性质，不在本次分离见证台账补记范围。

## 三、核验读数

### 1. Lean `#check`、代码体不变性、台账同步与引文核验

- **声明名 `#check`**：在作者原头 `a63ec84` 上，仓外脚本 `audit_checks.py` 从四个改动文件的全部新增与改动行中提取 169 个不重复全限定声明名（另含 2 处枚举/选项简称对照），生成 `check_refs.lean`，在 Lean 4.36.0 下对 69 个依赖模块完成构建并逐条 `#check`，退出码 `0`（输出 1418 行，0 失败）。返修后现头共 170 个不同全限定名，新增的是 `Chan.Defs.Signal.isFirstBuy`（第二轮核验已用 Lean 核实）。
- **代码体不变性**：剥除嵌套块注释、文档串与行注释后，`formal_math/Chan/Defs/Base/Pen.lean` 与 `formal_math/Chan/Defs/Dynamics/Divergence.lean` 相对基线逐字一致。
- **台账同步**：`formal_math/formalization.yaml` 解析为 46 条；仅 13 条的 `history_revision` 末尾追加（其余 33 条及这 13 条的所有非 `history_revision` 字段相对基线零变动）；全部 35 条非空 `history_revision` 与 `formal_math/HISTORY.md` 对应条目去掉反引号与加粗后逐条一致（0 不一致）。
- **引文四步核验**：本次新增原文摘引 1 处（B-21 引 `docs/chanlun/text/blog/053-第53课.md:28`「没有该级别的第一类买卖点」），核验第 28 行位于该课 `↑正文`（第 36 行）之前、行首无注记、行内无注且为正本连续子串；全量 `formalization.yaml` 380 条带课行引文全部命中正本连续子串（0 失败）。

### 2. 七步闸门实测读数

- 角色：`decl`；基线提交：`5231e791b9d0a748838fde20c330745b259206b4`；运行头提交：`a63ec84e2f90bb7628bf4bc31574f461cf1c9feb`；`git patch-id --stable`：`6fb75e07a377eff5b100c1faae52292461fd8323`。
- 总退出码：`0`（`FM RESULT GREEN 七步全绿`），声明锁相对基线零差分：
  - 第 1 步 `precheck`：`GREEN`（`0.6s`，`role=decl`）
  - 第 2 步 `fetch`：`GREEN`（`3.1s`，受信 840 个文件，内容 114 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树）
  - 第 3 步 `auditor`：`GREEN`（`4.7s`，`sha256=f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369`）
  - 第 4 步 `headers`：`GREEN`（`0.1s`，114 个文件头）
  - 第 5 步 `shape`：`GREEN`（`152.7s`，114 个文件分 32 组库导入，4562 条命令，122 个派生目标类节点；传递闭包 3426 个模块含工具链；1762 个外部模块通过 Lake 只读缓存核验）
  - 第 6 步 `build`：`GREEN`（`67.4s`，3772 个作业，114 个模块都有产物，`.lake` 全部目录项合乎形状表）
  - 第 7 步 `env`：`GREEN`（`6.9s`，114 个模块，3564 条锁行，声明锁零差分）

### 3. DevSkim 读数

- 以本机缓存镜像 `devskim-scanner:1.0.90` 扫描全部 4 个改动文件（`formal_math/Chan/Defs/Base/Pen.lean`、`formal_math/Chan/Defs/Dynamics/Divergence.lean`、`formal_math/formalization.yaml`、`formal_math/HISTORY.md`）：SARIF 发现数为 `0`。
- `scripts/devskim_reviewed_false_positives.py` 读数：`{"keys": [], "excluded_results": 0, "remaining_results": 0}`。
- `scripts/devskim_sarif_gate.sh` 退出码 `0`（相对 `.github/devskim-baseline.json` 零新增发现）；未改动 `.github/devskim-reviewed-1488.json`。

## 四、未做事项

- 丙部分见证仍在 `ChanTest/`（及 `Chan/Proofs/` 对应收口模块），本次不新建 `Chan/Audit/Separation/` 下的模块（该目录属 `audit` 角色路径）；是否按手册 3.4 把真歧义的一部分移入 `Chan/Audit/Separation/` 留给 #2296 冻结时定。
- 本 PR 不包含 #2570 第二部分，也不修改 #2558 的 B-7 原修订句。
- 未改动 `firstPoint`、`divJudge`、`oscillationPoint`、`Decomposition` 的文档串。
- 未改动任何受锁声明陈述或定义体、`formal_math/statement-lock.json`、`Chan/Proofs/`、`ChanTest/`、`Chan/Audit/`、`formal_math/verification/`、`lakefile.toml`、`rust/` 与旧目录 `formal/`。

## 第一轮核验与返修（主控 Claude Fable 5.2 补记）

- 上文的基线、头提交与七步读数是作者提交时的读数（头 `a63ec84e2f90bb7628bf4bc31574f461cf1c9feb`，基线 `5231e791b9d0a748838fde20c330745b259206b4`）。
- 第一轮非作者核验（`gpt-6.2-astra`）在该头上给出 `BLOCK`：七步闸门全绿（114 个模块，3772 个作业，3564 条锁行，声明锁零差分），DevSkim 零新增；两个 Lean 文件剥除注释后与基线逐字相同；从 #2563 原清单逐项对账，(a)、(b)、(c) 分别为 25、3、13 项，登记的 42 个全限定名全部核过，没有漏登或重复归项；预算注释、35 条修订句、`053:28` 摘引均通过。阻塞项是五处表述：B-6 把跨样本的对照写成了单一样本跑齐三档；B-18 把「有连接段」写成了 B4 入枢窗非空的充分条件；B-19 把 F3（固定输入、换读取器）与 L6（固定现行读取器、换输入分解）两种实验混写；本正文漏了区间套三等价的前提；本正文把「不在分类清单内」说成了「不是同输入对照」。记录在分支 `wip/fm-pre-research-mirror` 提交 `bda7cdf775e5745187263685e370419af3ffd8e3` 的 `pre-research/fm-pre-verify-2574-r1/`（含 42 项对账表）。
- 返修（主控，提交 `d8a0257c3d8689e1a86c43a3c0e3f534eaf5b275`）：两份台账的 B-6、B-18、B-19 按核验给的文字订正，B-1 的 W12 把「层深」写明为配置的目标层（备注 2）；两份台账同句，`history_revision` 与 `HISTORY.md` 35 条仍逐条一致。两个 Lean 文件未再改动。本正文五处与两条备注同步订正。
- 追平：PR #2573 合入主干后，主控把主干 `b29b1f92c761b6b19f1f810e37f245396ed0459d` 合并进本分支，无冲突。现头 `ad715a3d36c0d04a5899b658a9c1537e0d40da26`，相对新主干仍是同 4 个文件，`git patch-id --stable` 为 `cc3d1b9f4f1ec4db309dbbbbc45a94c9f9469798`。现头的七步闸门由第二轮非作者核验重跑。
- 第二轮非作者核验（`gpt-6.2-astra`）在 `ad715a3d36c0d04a5899b658a9c1537e0d40da26`（基线 `b29b1f92c761b6b19f1f810e37f245396ed0459d`）上确认：两份台账的 B-1、B-6、B-18、B-19 均已改对，35 条修订句逐条一致，四个状态字段未动，B-19 的两个全限定名经 Lean 核实；独立重做合并所得树与该头相同；七步闸门在独占缓存副本上全绿（115 个模块，3774 个作业，3564 条锁行，声明锁零差分；首次用共享缓存时第六步因 `Fin.olean` 指纹复核失败退出 2，见 #2293 的登记）。该轮裁定仍为 `BLOCK`，原因是本正文「未另计」一段里一行仍把含 W14 的一组说成「不构成同输入对照」，而 W14 就是同一输入上两种初始方向的对照。该行已按核验给的文字订正，备注（`#check` 读数注明运行头并补现头的 170 个）一并采纳。记录在分支 `wip/fm-pre-research-mirror` 提交 `37856982ed4c20ac6b65a8b197c9b43055e7e4ee` 的 `pre-research/fm-pre-verify-2574-r2/核验.md`。
- 第二次追平：第二轮核验期间主干因 #2575 前进到 `acd29594bf85431ada5fe198b5e261c01bff5556`（改 `.github/scripts/s-session-test-weights.tsv` 与 `.github/workflows/ci.yml` 两个文件）。主控已把它合并进本分支，无冲突。现头 `3127c854a601c4438679fd057cb1cb03290ca5a6`（父提交 `ad715a3d36c0d04a5899b658a9c1537e0d40da26` 与 `acd29594bf85431ada5fe198b5e261c01bff5556`），相对新主干仍是同 4 个文件，`git patch-id --stable` 仍为 `cc3d1b9f4f1ec4db309dbbbbc45a94c9f9469798`。追平引入的改动在 `.github/` 下，不适用机械重绑定豁免，由第三轮非作者核验在新头上重跑七步闸门并重绑定。上面各条里的「现头」指各条所述核验当时的头。

作者模型：gemini-4-neon（返修提交与本节由主控 Claude Fable 5.2 所作）。

