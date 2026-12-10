## 结论对账（FM-50，#2669）

### 待证清单

1. **定理，附反例。** 柱集可观测（`Chan.Defs.Limits.PrefixObservable`）与最终稳定（`Chan.Defs.Limits.EventuallyStable`）基本引理：`Chan.Proofs.LivenessBasics.prefixOf_length`、`Chan.Proofs.LivenessBasics.prefixOf_eq_iff`、`Chan.Proofs.LivenessBasics.prefixOf_isPrefix_of_le`、`Chan.Proofs.LivenessBasics.prefixOf_eq_of_le` 刻画有限前缀长度与包含；`Chan.Proofs.LivenessBasics.prefixObservable_true`、`Chan.Proofs.LivenessBasics.prefixObservable_false`、`Chan.Proofs.LivenessBasics.prefixObservable_and`、`Chan.Proofs.LivenessBasics.prefixObservable_or`、`Chan.Proofs.LivenessBasics.prefixObservable_iExists`、`Chan.Proofs.LivenessBasics.prefixObservable_exists_prefixPred`、`Chan.Proofs.LivenessBasics.prefixObservable_iff_exists_prefixPred`、`Chan.Proofs.LivenessBasics.prefixObservable_confirmed_value` 刻画 `PrefixObservable` 对有限交、任意并、有限前缀存在谓词及已确认取值的封闭与等价；`Chan.Proofs.LivenessBasics.eventuallyStable_iff_exists_tail`、`Chan.Proofs.LivenessBasics.eventuallyStable_iff_limitStable`（与 `Chan.Defs.Path.LimitStable` 逐点等价）、`Chan.Proofs.LivenessBasics.eventuallyStable_of_confirmed_prefix`、`Chan.Proofs.LivenessBasics.eventuallyStable_of_delayedCausal`、`Chan.Proofs.LivenessBasics.eventuallyStable_comp`、`Chan.Proofs.LivenessBasics.eventuallyStable_const` 刻画 `EventuallyStable`。反例与前提见证：`ChanTest.LivenessWitnesses.wit_prefixObservable_open_and_complement_fails` 与 `ChanTest.LivenessWitnesses.wit_prefixObservable_countable_inter_fails` 在 `InfPath Bool` 上否证 `PrefixObservable` 对补集与可数交封闭；`ChanTest.LivenessWitnesses.wit_eventuallyStable_not_prefixObservable_and_not_confirmed` 在手给末项读数器 `lastBoolReadout` 与手给恒假路径 `zeroBoolPath` 上见证 `EventuallyStable` 成立但该性质不满足 `PrefixObservable` 且任意前缀未 `Confirmed`；计算与前提见证见 `ChanTest.LivenessWitnesses.wit_prefixOf_basic` 与 `ChanTest.LivenessWitnesses.wit_confirmed_and_delayedCausal_premises`（手给路径与读数器）。

2. **定理。** 新式 `Chan.Defs.Limits.DecompExistsSpec` 对一切规则成立：`Chan.Proofs.LivenessBasics.decompExistsSpec_all_rules` 对任意线序载体、任意块规则、任意粗化方向策略与任意基底抽取器证明 `DecompExistsSpec` 成立，不要求接口律、确定性或三段下界（因该规格本身较宽，零起点无合法块尾时取空塔、存在合法块尾时取单行单块塔即可满足，并非有内容的完整分解存在性）。具体实例见证见 `ChanTest.LivenessWitnesses.wit_decompExistsSpec_badNoLawsRule`（在不满足 `InterfaceLaws` 的 `badNoLawsRule` 与手给单段基底 `oneSegBase` 上，手给单行塔 `oneRowBadTower` 满足 `Chan.Defs.Level.ValidDecomp = true` 及首块进展子句）。

3a. **主干已有。** 弱安全正向蕴含与第三段内不低于买入价的时刻：`Chan.Proofs.DivergenceCloseout.weakSafety_imp_unbounded` 证明同一规则、读层器与买点谓词下 `Chan.Defs.Limits.WeakSafetySpec` 推出 `Chan.Defs.Limits.UnboundedWeakSafetySpec`；`Chan.Proofs.DivergenceCloseout.weakSafety_exit_in_third_leg` 在 `x buy = z.a.range.lo`、`buy < z.c.source.first` 及第三段来源跨度内取到 `z.c.range.hi` 前提下证明第三段来源跨度内存在晚于 `buy` 且 `x buy ≤ x t` 的时刻 `t`（`ℚ` 上由观测前缀 `bounds?` 触发的版本见 `Chan.Proofs.DivergenceCloseout.third_leg_of_observed`）。

3b. **定理，附反例。** 弱安全两读法反方向与分离：`Chan.Proofs.LivenessBasics.weakSafety_of_unbounded_of_immediate_registration` 对任意线序价格 `P`（允许有最小元），在即时登记前提（中枢 `z` 出现在 `prefixOf x (t + 1)` 账本且 `z.c.source.last ≤ t` 时，已在 `prefixOf x (z.c.source.last + 1)` 账本出现）下证明 `UnboundedWeakSafetySpec` 推出 `WeakSafetySpec`。反例见证 `ChanTest.LivenessWitnesses.wit_unboundedWeakSafety_without_weakSafety` 在 `Int`、规则 `carryDefault`、手给延迟登记开关读层器 `delayedWsReader` 与手给买点谓词 `wsBuyNow` 上分离两规格，表明即时登记前提不可省；前提可满足见证见 `ChanTest.LivenessWitnesses.wit_immediate_registration_premises` 与 `ChanTest.LivenessWitnesses.wit_wsCenter_props`（手给 `immediateWsReader` 与手给三段样本 `wsSteps`）。

4. **定理，附反例。** 有界终结两读法与共用界否定：主干已有 `Chan.Proofs.DivergenceLimitsBoundedTerm.t1_eq_main`（`BoundedTerminationUniform` 与 `Chan.Defs.Limits.BoundedTerminationSpec` 定义相等）、`Chan.Proofs.DivergenceLimitsBoundedTerm.t1_implies_t2`、`Chan.Proofs.DivergenceLimitsBoundedTerm.t2_iff_forall_t3`、`Chan.Proofs.DivergenceLimitsBoundedTerm.t1_iff_forall_t3_const`、`Chan.Proofs.DivergenceLimitsBoundedTerm.t1_t2_t3_equiv_on_single_depth` 与有限活跃层深充分条件 `Chan.Proofs.DivergenceLimitsBoundedTerm.t2_implies_t1_of_bounded_depth`。本 PR 新增：`Chan.Proofs.LivenessBasics.boundedTerminationSpec_mono_bound`、`Chan.Proofs.LivenessBasics.boundedTerminationPerLayer_mono_bound`、`Chan.Proofs.LivenessBasics.exists_uniform_iff_exists_bounded_perLayer`（存在跨层共用常数界当且仅当存在有统一上界的按层界函数）与 `Chan.Proofs.LivenessBasics.not_boundedTerminationSpec_zero`（存在活跃待决实例时步数界 0 不成立）；在前提 `Chan.Proofs.CanonicalTower.MinThree rule`、任意历史基底抽取段数不超过历史长度、`ValidDecomp (towerOf h) = true` 及正层深完成与升级均由 `towerOf h` 第 `depth - 1` 行支撑下，`Chan.Proofs.LivenessBasics.three_pow_le_add_perLayer_of_minThree_tower` 对满足按层界 `BoundedTerminationPerLayer` 且在 `prefixOf x n` 正层深 `depth` 存在活跃待决对象的情形证明 `3 ^ depth ≤ n + boundFn depth`，`Chan.Proofs.LivenessBasics.not_uniform_boundedTermination_of_minThree_tower` 进一步在「对任意 `k` 存在活跃路径与 `k ≤ depth` 在 `prefixOf x 1` 上待决」前提下证明任意跨层共用常数界 `B` 的 `BoundedTerminationSpec` 均不成立。见证：`ChanTest.LivenessWitnesses.wit_carryNine_perLayer_true_uniform_false`（手给几何时钟读层器 `carryGeomClock`，仅在类型上绑定 `carryDefault`，`3 ^ k` 阈值由时钟手给，并非由九段规则机制导出；主干同类见 `ChanTest.Fm2556NestedAndLimitsWitnesses.wit_geometric_t2_true_t1_false`）见证按层界成立而任意共用界不成立；`ChanTest.LivenessWitnesses.wit_carryNine_uniform_bound_one`（手给单步时钟 `carryClockOne`，仅类型绑定 `carryDefault`）见证共用界 1 成立；`ChanTest.LivenessWitnesses.wit_minThree_tower_premises` 与 `ChanTest.LivenessWitnesses.wit_perLayer_tower_premises` 以 `carryDefault` 配手给抽取器、手给塔族与手给开关读层器 `towerBackedReader` 见证上述两条塔族定理前提可满足。

5a. **主干已有。** B-37 字面窗口与无升级边界否证证书：主干 `Chan.Audit.Math.Fm84B37.countBoundary`、`Chan.Audit.Math.Fm84B37.withinNineWindow`、`Chan.Audit.Math.Fm84B37.refuteNoUpgradeBoundary`（及 `Chan.Audit.Math.Fm84B37.seedCore`、`Chan.Audit.Math.Fm84B37.endingGeometryDoesNotSupplyMonitor`、`Chan.Audit.Math.Fm84B37.midpointExitWithoutThird`）已入库（对账见 #2630）。

5b. **未决。** B-37 实际终结层否证证书：主干仍缺同级监控对象与实际终结次级震荡读取器两项接口。

6. **未决。** 稠密性（延伸目标，不阻塞关票）：缺 `InfPath` 上的拓扑与稠密性定义。

7. **不列（票面排除）。** 票面原注：同级别规则下的规范唯一不能整句列为待证，见 FM-21；本票不列。

票外追加（复核合稿时主控裁定随本票入库，不属本票待证清单）：`Chan.Proofs.LivenessBasics.three_pow_rows_le` 在 `ValidDecomp t = true`、`MinThree rule` 与切点行数至少为 1 的前提下证明 `3 ^ t.partition.rows.length ≤ base.items.length`，补上 #2649 结论对账第 4 项未决部分所缺的成文陈述（附切点行数至少为 1 的前提；零行塔在空基底上照字面为假，见复核合稿评论）。

### 阶梯读数

第一级（`gemini-4-neon`，`thought_level: high`）：尝试 27 条，证出 27 条，其中 26 条在第一轮、`Chan.Proofs.LivenessBasics.decompExistsSpec_all_rules` 在第二轮；第二级与第三级各尝试 0 条。13 条见证文件定理随冻结件入库，不计入证明阶梯。出处：https://github.com/Newchanlun/NewChanlun/issues/2669#issuecomment-7528689033 。

### 入库与核验

PR #2682，squash 提交 df15b54b2ff28dc41614e80c141cd0f662aa8b10；独审评论：https://github.com/Newchanlun/NewChanlun/pull/2682#issuecomment-7532126759 （第二轮，PASS+NOTES）、https://github.com/Newchanlun/NewChanlun/pull/2682#issuecomment-7533028215 （追平重验，PASS+NOTES）。本票新增文件：`formal_math/Chan/Proofs/LivenessBasics.lean`（27 条公开定理、0 个公开定义）与 `formal_math/ChanTest/LivenessWitnesses.lean`（13 条公开定理）。

### 留给后续

- 第 5 项（b）未决：B-37 实际终结层否证证书，等主干补齐同级监控对象与实际终结次级震荡读取器两项接口后再接续。
- 第 6 项未决：稠密性（延伸目标，不阻塞关票），等 `InfPath` 上的拓扑与稠密性定义定型后再立项。
- 已登记的规格观察：现式 `DecompExistsSpec` 规格较宽，仅靠空塔或单块塔即对一切规则成立，小模型上试过的三个更强候选均有规则实例反例；若后续需要有内容的完整分解存在规格，等声明评审再定。
- 复核合稿评论登记：修订后的「共用界不成立」陈述 `Chan.Proofs.LivenessBasics.not_uniform_boundedTermination_of_minThree_tower`，去掉「段数不超过历史长度」前提的反例只做了纸面构造，没有内核见证。

