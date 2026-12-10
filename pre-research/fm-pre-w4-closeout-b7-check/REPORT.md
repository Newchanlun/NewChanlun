# #2730 结论对账草稿非作者核对

## 结论

改后可发布。需要 13 条替换，全部已写入 replacements.json，并生成 applied-draft-2730.md。应用稿逐条重放通过，每条原句在原草稿中恰好出现一次。

草稿与底稿的 SHA-256 分别为 b176a195dca1f355692b8a220f54af99774fdb1947775683550f8a7271ae909b、e7176d26bc85646e6d5f6549ca16533f931ebb333a2969c824463311253f4450，均与任务书一致。PR #2745 已合入，merge commit 为 1003df70fb14f6b63fd1eb06b862ffc1f16fc607。该提交相对父提交只新增任务书所列两个 Lean 文件。

## A 至 F 核对摘要

A. 完整性：票面第 1、2、3、4、5、6、7、8 项及拆分后的 5a、5b、6a、6b、6c 均有对应条目，无缺项、多项或编号错位。九个命名假设均在第 7 项表中出现。

B. 名字：独立按 namespace、section、end 与声明行重建索引，草稿涉及的 86 个 Chan、ChanTest、ChanDyn 全限定名均在该提交上恰好定位一次，无拼写或命名空间错误。MacdParams.firstValue 也已在 Chan/Proxy/Macd.lean 核到。

C. 描述：已逐条读 69 条被引用 theorem 的 Lean 陈述及相关 def、abbrev、structure，不采用文档串代替签名。两条 core_hit_in_* 的 hout、hcross、hstep 与闭式版 he、hp 均已核；三条惯性界的 stdMacd、a、见顶、DEA 峰值、s < u ≤ t、133、161 均与签名一致；efficientPriceMarket_exists_value 的量词顺序确为先给市场再取估值。原稿第 6c 项漏写观测前缀版的 bound 与 obs，已列替换。第 6b 项压缩稿已保留离开侧方向。表内手给判例已补手给限定。

D. 类别：第 6a 项从严降为部分完成，其余类别可保留。十二处详细判定见下节。

E. 阶梯：票上评论记 27 条冻结陈述全部在第一轮证出，故第一级尝试 27、证出 27；第二、三级没有可跑陈述，故各尝试 0。22 条见证不计入证明阶梯。链接 7570891529 指向该条 #2730 评论。没有把票外读数写成票上读数。

F. 写法与入库：未新增课号行号引文或缠论原文句子；无破折号、装饰性表情符号或评价性过程叙述。两个新增文件、27 与 22 条公开定理、三个 PR 评论链接及 squash 提交号均属实。留给后续已补第 6a 项配准、t = 4 非空区间、惯性界前提实例、辅助形式前提与 SymUnimodalBarGroupHyp 正仿射缺口。原稿 19562 字节，应用稿 19241 字节，净减 321 字节、633 个字符；第 7 项整段由 4069 字节缩为 3770 字节。

## D 项十二处判定

1. 第 1 项类别：保留「反例（内核见证）」。九个假设都有满足与违反见证。EfficientPriceMarket 相对估值定义，恒零估值上的违反是合法违反见证；NonIdenticalTrading 另有 w28b 与 exists_efficient_identical_market_for_path。无需降级。

2. 第 2 项类别：保留「定理」。固定 lastTradeValue 的限定写得明确，exists_efficient_nonIdentical_market_for_path 正是票面所举「任一轨迹由同时满足两前提的市场产生」的形状，另一条覆盖非趋同不成立的情形。efficientPriceMarket_exists_value 不表示任意固定估值均可。

3. 第 6a 项类别：改为「部分完成」。各 Lean 定理本身已证，但 anchor 都是外部给定，没有证明它是当前前缀由读层器读出的最后中枢。衰竭加回复只保证越沿，落核还需核外与步长前提。按票面「回到最后中枢」从严验收，不能标成完整定理交付。

4. 第 6c 项类别：保留「主干已有」。票面原话是弱安全性已由 #2669 入库，本票核对后引用，不是要求再证一个具体读层器的 WeakSafetySpec。四条主干定理与 #2669 第 3a、3b 项相符，具体 WeakSafetySpec 未证的限定必须保留。观测前缀版另有 bound、obs 前提，已补。

5. 第 8 项类别：保留「主干已有」。#2478 决定前件去留，#2484 删除旧命题并加入 DivReturnsToCenterHyp 与充分条件定理，#2296 冻结该假设。票面要求核对批 7 进入条件是否满足，这一处理已完整满足，不要求把它包装成新定理。

6. 第 5b 项推断：成立。5a 第一条保留 PullbackHyp 且任意预算不衰竭，第三条保留预算 1 的 ExhaustionHyp 且任意强度不回复；两者方向均为 .up，都没有 onset 后越沿。分别代入 crossing_in_closed_window，正好是保留另一个前提、去掉所考前提而不越沿。

7. 第 5b 项缺口：原列三类均属实。hout 反例只在独审本机 Scratch，不在提交；core_hit_in_closed_window 去衰竭、去回复只有脚本实例；没有直接对 T2 陈述的去假设反例。按票面对全部形式前提的字面口径，还不能漏掉 T3 的 hK、二次窗口 hquad、纯组合落核 hcross、等变引理的 0 < a 等辅助前提，应用稿已明确这些未系统覆盖。

8. 第 6b 项来源：草稿写法不过宽。wit_fixed_inertia_needs_outward_velocity 只断言前缀 [2, 1]、cap = 0 的延拓满足 x 2 ≤ 0。取 onset = 1、向上方向、上沿 0 的合法核即可说明去掉外向末步速度后所需对抗延拓不成立，但草稿没有把这一手给判例写成一般定理，处理正确。

9. 第 4 项来源：确认。#2322 裁定文件 formal_math/evidence/2322-fable-rulings/RULINGS.md 第 7.2 节，在提交 2f8a1ea197ff2678f8189acb8529e572ebd4a77c 上明确给出二次不等式、M 与 a ≤ t ≤ a + M。主干三条越沿定理只有存在性，时间上界由本票 crossing_in_quadratic_window 补，来源与分工均属实。

10. 第 7 项来源：ENV_AXIOM 说法属实。Main.lean 第 138、139 行直接检查 axiomInfo，runner README 第 7 步列 ENV_AXIOM。依赖闭包没有登记的结论谓词清单或现成机检，两份报告各自使用代理模块口径且结果一致，草稿已如实限定，不能据此宣称门禁 14 全过。SymUnimodalBarGroupHyp 只有正缩放，应用稿也将含平移的正仿射列为未交付。

11. 「留给后续」承接：#2598 正文第 6 项确为十六道机械门禁现状登记，门禁闭包一项指向正确。其余缺口没有现成承接票，写未排期或另裁比虚构票号正确。应用稿已把各项未决部分列入后续，没有把研究问题写成已立项。

12. 篇幅：原稿明显超过两屏。已压缩第 1、2、5a、6b 项的重复描述与第 7 项表格，并缩短新增限定，应用稿净短于原稿。所有全限定名、前提与未决项仍保留。

## 清单外观察

1. PR 第一轮独审观察 3 把 crossing_in_closed_window 也列为无内核前提实例，但 wit_dynamicsHypBundle_sat 在 consolActiveAgreement 上同时给出该定理所需 he、hp，取 budget = thrustBudget 即可。应用稿没有把这条误记为缺口。
2. 复核报告已算得 caseFPath 在 t = 4、s = 3 的 (3, 4] 上第三条界也失效。原稿只写空区间，容易把「入库定理覆盖范围」误读成「同一手给路径只能在空区间失效」，应用稿已区分二者。
3. 任务要求不编译 Lean，本次未启动 lake。结论依据为指定提交上的陈述、票据讨论、来源文件与脚本化文本核对，不新增编译背书。

## 未能独立复算的条目

1. 两组依赖闭包脚本不在仓内，本次未重跑，只核到两份报告采用各自代理口径且结果一致。草稿已明确这一证据边界。
2. DIF 峰值变体的 68.84a 线性规划读数未重跑，只核到票上评论与复核报告一致。该句归于后续研究，不影响已证三条 DEA 口径定理的类别。

以上两项不影响「改后可发布」。

## 完整替换清单

### 替换 1

位置：第 1 项整段，压缩重复描述

原句：

```text
1. **反例（内核见证）。** 九个命名假设现在都有满足见证与违反见证，逐个见第 7 项表。主干原缺的四处由本票补：`ChanTest.HypothesesWitnesses.wit_nonIdenticalTrading_sat`（手给两参与者市场 `asyncTwoPartyMarket` 满足 `NonIdenticalTrading`）；`ChanTest.HypothesesWitnesses.wit_inertiaHyp_violated`（手给 `t ↦ t^2` 不满足 `InertiaHyp _ 1`，手给 `t ↦ t^3` 对任意 `cap` 都不满足）；`ChanTest.HypothesesWitnesses.wit_symUnimodalBarGroupHyp_violated_and_odd_sat`（手给 `[]`、`[1, 2]`、`[-1]`、`[2, 1, 2]` 都不满足，手给奇长 `[1, 2, 1]` 满足）；`ChanTest.HypothesesWitnesses.wit_efficientPriceMarket_violated`（`asyncTwoPartyMarket` 对固定的恒零估值不满足）。另补 `ChanTest.HypothesesWitnesses.wit_linearPullbackHyp_violated_all_params`（手给核 `[0, 1]` 与零回复场对任意 `κ`、`slack` 都不满足）与 `ChanTest.HypothesesWitnesses.wit_dynamicsHypBundle_sat`（在 `ChanTest.DynamicsCrossingWitnesses.consolActiveAgreement` 与手给 `[1, 2, 1]` 上五项打包 `DynamicsHypBundle` 成立）。
```

替换句：

```text
1. **反例（内核见证）。** 九个命名假设的满足、违反见证见第 7 项表。本票补：`ChanTest.HypothesesWitnesses.wit_nonIdenticalTrading_sat`（手给两参与者市场 `asyncTwoPartyMarket` 满足）；`ChanTest.HypothesesWitnesses.wit_inertiaHyp_violated`（手给 `t ↦ t^2` 违反 `InertiaHyp _ 1`，`t ↦ t^3` 对任意 `cap` 违反）；`ChanTest.HypothesesWitnesses.wit_symUnimodalBarGroupHyp_violated_and_odd_sat`（手给 `[]`、`[1, 2]`、`[-1]`、`[2, 1, 2]` 违反，奇长 `[1, 2, 1]` 满足）；`ChanTest.HypothesesWitnesses.wit_efficientPriceMarket_violated`（同一市场对恒零估值违反）；`ChanTest.HypothesesWitnesses.wit_linearPullbackHyp_violated_all_params`（手给核 `[0, 1]` 与零回复场对任意 `κ`、`slack` 违反）；`ChanTest.HypothesesWitnesses.wit_dynamicsHypBundle_sat`（`ChanTest.DynamicsCrossingWitnesses.consolActiveAgreement` 与手给 `[1, 2, 1]` 上五项联合满足）。
```

### 替换 2

位置：第 2 项整段，压缩重复描述

原句：

```text
2. **定理。** 两前提在轨迹层没有内容，在固定估值 `Chan.Proofs.HypothesesBasics.lastTradeValue`（本票新造：读前缀末时刻的最后一笔成交价，末时刻无成交时取 0）下陈述：`Chan.Proofs.HypothesesBasics.exists_efficient_nonIdentical_market_for_path`（对任一价格轨迹 `x` 存在带标签市场 `m`，`tradePrice m = x`、`EfficientPriceMarket m lastTradeValue` 与 `NonIdenticalTrading m` 同时成立）；`Chan.Proofs.HypothesesBasics.exists_efficient_identical_market_for_path`（对任一 `x` 存在 `m`，`tradePrice m = x`、`EfficientPriceMarket m lastTradeValue` 且 `¬ NonIdenticalTrading m`）。估值不固定时：`Chan.Proofs.HypothesesBasics.efficientPriceMarket_exists_value`（先给市场 `m`，再存在估值 `value` 使 `EfficientPriceMarket m value`）。
```

替换句：

```text
2. **定理。** 固定本票新造的 `Chan.Proofs.HypothesesBasics.lastTradeValue`（读前缀末时刻最后一笔成交价，空前缀或末时刻无成交取 0）时：`Chan.Proofs.HypothesesBasics.exists_efficient_nonIdentical_market_for_path` 对任一轨迹 `x` 给出 `m`，使 `tradePrice m = x`、`EfficientPriceMarket m lastTradeValue` 与 `NonIdenticalTrading m` 同立；`Chan.Proofs.HypothesesBasics.exists_efficient_identical_market_for_path` 给出同前两项但 `¬ NonIdenticalTrading m` 的市场。估值不固定时，`Chan.Proofs.HypothesesBasics.efficientPriceMarket_exists_value` 先给市场 `m`，再取估值 `value` 使 `EfficientPriceMarket m value`。
```

### 替换 3

位置：第 5a 项整段，压缩重复描述

原句：

```text
5a. **反例（内核见证）。** 去衰竭、去回复：`ChanTest.HypothesesWitnesses.wit_drop_exhaustion_counterexample`（在 `ChanTest.DynamicsCrossingWitnesses.consolNoBudget` 上，手给前缀的盘整背驰与在线背驰为真，活性、惯性、`PullbackHyp`、`LinearPullbackHyp`（`κ = 1`、`slack = 0`）与 `SymUnimodalBarGroupHyp [1, 2, 1]` 成立，对任意预算不满足 `ExhaustionHyp`，`onset` 之后从不越沿）；`ChanTest.HypothesesWitnesses.wit_drop_pullback_zero_field`（手给核 `[3, 5]`、零回复场、路径 `t ↦ 6 + t` 上惯性与预算 0 的衰竭成立，对任意强度不满足 `PullbackHyp`，从不越沿）；`ChanTest.HypothesesWitnesses.wit_drop_pullback_full_model`（手给 `noPullMarket` 上背驰、活性、惯性、预算 1 的衰竭与柱组成立，对任意强度不满足 `PullbackHyp`，从不越沿且 `DivReturnsToCenterHyp` 对判据 `signalC` 不成立）；`ChanTest.HypothesesWitnesses.wit_linear_pullback_insufficient_for_crossing`（手给核 `[-1, 0]`、回复场 `p ↦ -p`、路径 `t ↦ (1/2)^t` 上 `LinearPullbackHyp`、惯性与预算 `3/2` 的衰竭成立，从不越沿）。
```

替换句：

```text
5a. **反例（内核见证）。** 去衰竭：`ChanTest.HypothesesWitnesses.wit_drop_exhaustion_counterexample` 在手给 `ChanTest.DynamicsCrossingWitnesses.consolNoBudget` 上保留盘整与在线背驰、活性、惯性、`PullbackHyp`、`LinearPullbackHyp`（`κ = 1`、`slack = 0`）与柱组 `[1, 2, 1]`，任意预算不衰竭，`onset` 后不越沿。去回复：`ChanTest.HypothesesWitnesses.wit_drop_pullback_zero_field`（手给核 `[3, 5]`、零回复场、`t ↦ 6 + t`，惯性与预算 0 衰竭成立，任意强度不回复，不越沿）；`ChanTest.HypothesesWitnesses.wit_drop_pullback_full_model`（手给 `noPullMarket` 保留背驰、活性、惯性、预算 1 衰竭与柱组，任意强度不回复，不越沿且 `DivReturnsToCenterHyp` 对 `signalC` 不成立）；`ChanTest.HypothesesWitnesses.wit_linear_pullback_insufficient_for_crossing`（手给核 `[-1, 0]`、回复场 `p ↦ -p`、路径 `t ↦ (1/2)^t`，线性回复、惯性 `1/4` 与预算 `3/2` 衰竭成立，不越沿）。
```

### 替换 4

位置：第 5b 项末句，补全形式前提缺口

原句：

```text
直接对 `Chan.Proofs.DivergenceLimitsBoundedTerm.t2_of_all_layer_liveness_and_cap_bridge` 陈述的去假设反例。
```

替换句：

```text
直接对 `Chan.Proofs.DivergenceLimitsBoundedTerm.t2_of_all_layer_liveness_and_cap_bridge` 陈述的去假设反例。按全部形式前提字面验收，其余辅助前提也未系统覆盖，如 T3 的 `hK`、二次窗口的 `hquad`、纯组合落核的 `hcross` 与等变引理的 `0 < a`；均不算完成。
```

### 替换 5

位置：第 6b 项整段，压缩重复描述

原句：

```text
6b. **定理，附反例。** 对抗延拓：`Chan.Proofs.HypothesesBasics.adversarial_extension_avoids_crossing`（对任一长 `onset + 1` 的有限前缀 `h`、任一锚定区间与方向，存在无限路径 `x` 与 `cap`，`x` 的前缀是 `h`、`InertiaHyp x cap`，且 `onset` 之后价格始终严格在离开侧核沿之外）；`Chan.Proofs.HypothesesBasics.adversarial_extension_refutes_divReturnsToCenterHyp`（当前前缀上判据 `divNow` 与最近枢配准都成立时，存在同前缀的 `x` 与 `cap`，`InertiaHyp x cap`，把 `s` 的价格与惯性上界换成它们后 `DivReturnsToCenterHyp` 不成立）；`Chan.Proofs.HypothesesBasics.adversarial_extension_fixed_inertia`（`0 ≤ cap`、`1 ≤ onset`，`x0` 在 `t + 2 ≤ onset` 处二阶差分绝对值不超过 `cap`，`onset` 时刻严格在离开侧核外且末步速度不朝核内，则存在同前缀的 `x` 满足 `InertiaHyp x cap`，`onset` 之后始终严格在核沿之外）。反例 `ChanTest.HypothesesWitnesses.wit_fixed_inertia_needs_outward_velocity`：在手给前缀 `[2, 1]` 上，任一满足 `InertiaHyp x 0` 的延拓都有 `x 2 ≤ 0`。
```

替换句：

```text
6b. **定理，附反例。** `Chan.Proofs.HypothesesBasics.adversarial_extension_avoids_crossing`：任一长 `onset + 1` 的前缀 `h`、锚定区间与方向，存在同前缀的 `x` 与 `cap`，满足惯性且 `onset` 后始终严格在离开侧核外；`Chan.Proofs.HypothesesBasics.adversarial_extension_refutes_divReturnsToCenterHyp`：当前前缀的 `divNow` 与最近枢配准成立时，给出同前缀的 `x` 与 `cap`，替换 `s` 的价格与惯性上界后 `DivReturnsToCenterHyp` 不成立；`Chan.Proofs.HypothesesBasics.adversarial_extension_fixed_inertia`：`0 ≤ cap`、`1 ≤ onset`，`t + 2 ≤ onset` 处二阶差分绝对值不超过 `cap`，`onset` 严格在离开侧核外且末步速度不朝核内，则存在同前缀的 `x` 保惯性并始终严格在离开侧核外。反例 `ChanTest.HypothesesWitnesses.wit_fixed_inertia_needs_outward_velocity`：手给前缀 `[2, 1]` 的任一 `InertiaHyp x 0` 延拓都有 `x 2 ≤ 0`。
```

### 替换 6

位置：第 6a 项类别

原句：

```text
6a. **定理，附反例。**
```

替换句：

```text
6a. **部分完成。**
```

### 替换 7

位置：第 6a 项末尾，写明未交付部分

原句：

```text
B-17 的越沿式是 `Chan.Hypotheses.DivReturnsToCenterHyp` 的后件，不带时间上界。
```

替换句：

```text
B-17 的越沿式是 `Chan.Hypotheses.DivReturnsToCenterHyp` 的后件，不带时间上界。缺口：`anchor` 外部给定，未配准为读层器读出的最后中枢；落核还需上述核外与步长前提。
```

### 替换 8

位置：第 6c 项观测前缀版前提

原句：

```text
及其 `ℚ` 上观测前缀版 `Chan.Proofs.DivergenceCloseout.third_leg_of_observed`
```

替换句：

```text
以及 `Chan.Proofs.DivergenceCloseout.third_leg_of_observed`（`ℚ` 上观测前缀版，除 `b`、`before` 外另需 `bound : z.c.source.last < N` 与 `obs : bounds? (prefixOf x N) z.c.source = some (z.c.range.lo, z.c.range.hi)`，结论相同）
```

### 替换 9

位置：第 7 项整段，补手给限定并压缩表格

原句：

```text
7. **部分完成。** 门禁 14。「不是 `axiom`」：九个都是 `def`（`SymUnimodalBarGroupHyp` 为 `abbrev`），由七步门禁第 7 步 `ENV_AXIOM` 机检。满足与违反见证、去假设反例、正仿射等变三项现行七步门禁没有机检，只能人工核。「依赖闭包不含结论谓词」现行七步门禁没有机检，仓内也没有登记的结论谓词清单；起草与反例先行各用自选代理口径的脚本实算九个假设的闭包，未命中背驰、买卖点与 `ChanDyn` 模块，脚本不在仓内。其余三项逐个：

| 命名假设 | 满足见证 | 违反见证 | 所在条件定理去假设 | 正仿射等变 |
|---|---|---|---|---|
| `Chan.Hypotheses.LivenessHyp` | `ChanTest.Fm2556NestedAndLimitsWitnesses.altPath_live_at_layer0`、`ChanTest.HypothesesWitnesses.wit_dynamicsHypBundle_sat` | `ChanTest.Closeout2322Regressions.Paper.w24_no_uniform_bound` | 见 5b，缺 T2 版 | `Chan.Proofs.HypothesesBasics.livenessHyp_posAffine_iff`（两读层器在对应前缀上段的来源与方向一致写成前提） |
| `Chan.Hypotheses.InertiaHyp` | `ChanTest.HypothesesWitnesses.wit_dynamicsHypBundle_sat` | `ChanTest.HypothesesWitnesses.wit_inertiaHyp_violated` | 本票三条界，见第 3 项 | `Chan.Proofs.HypothesesBasics.inertiaHyp_posAffine_iff` |
| `Chan.Hypotheses.ExhaustionHyp` | `ChanTest.Closeout2322Regressions.w25`、`ChanTest.HypothesesWitnesses.wit_dynamicsHypBundle_sat` | `ChanTest.DynamicsCrossingWitnesses.wit_crossed_without_budget` | 见 5a、5b，缺 `core_hit_in_closed_window` 一条 | `Chan.Proofs.HypothesesBasics.exhaustionHyp_posScale_iff`（推力只缩放）、`Chan.Proofs.HypothesesBasics.exhaustionHyp_residual_posAffine_iff`（回复场共变） |
| `Chan.Hypotheses.PullbackHyp` | `ChanTest.Closeout2322Regressions.Paper.PullbackRegression.w26_incomparable_pullbacks`、`ChanTest.HypothesesWitnesses.wit_dynamicsHypBundle_sat` | `ChanTest.Closeout2322Regressions.Paper.PullbackRegression.w26_incomparable_pullbacks` | 同上 | `Chan.Proofs.HypothesesBasics.pullbackHyp_posAffine_iff` |
| `Chan.Hypotheses.LinearPullbackHyp` | `ChanTest.Closeout2322Regressions.Paper.PullbackRegression.w26_incomparable_pullbacks` | 同左，另 `ChanTest.HypothesesWitnesses.wit_linearPullbackHyp_violated_all_params` | 不是条件定理的前提；换入越沿定理的反例见 5a 末条 | `Chan.Proofs.HypothesesBasics.linearPullbackHyp_posAffine_iff`（`κ` 不变、`slack` 乘 `a`） |
| `Chan.Hypotheses.SymUnimodalBarGroupHyp` | `ChanTest.Closeout2322Regressions.w27`、`ChanTest.HypothesesWitnesses.wit_symUnimodalBarGroupHyp_violated_and_odd_sat` | `ChanTest.HypothesesWitnesses.wit_symUnimodalBarGroupHyp_violated_and_odd_sat` | 不是条件定理的前提 | 只有正缩放（不含平移）`Chan.Proofs.HypothesesBasics.symUnimodalBarGroupHyp_posScale_iff`，另 `Chan.Proofs.HypothesesBasics.halfPeakArea_scale` |
| `Chan.Hypotheses.DivReturnsToCenterHyp` | `ChanTest.DynamicsCrossingWitnesses.wit_active_agreement` | `ChanTest.DynamicsCrossingWitnesses.wit_consol_refutes_divReturnsToCenterHyp`、`ChanTest.DynamicsCrossingWitnesses.wit_trend_refutes_divReturnsToCenterHyp` | 是条件定理的结论，不是前提；去背驰前提见 5b | `Chan.Proofs.HypothesesBasics.divReturnsToCenterHyp_posAffine_iff`（判据与最近枢配准的真值等价写成前提） |
| `Chan.Hypotheses.EfficientPriceMarket` | `ChanTest.Closeout2322Regressions.Paper.w28a` | `ChanTest.HypothesesWitnesses.wit_efficientPriceMarket_violated`（恒零估值） | 不是条件定理的前提 | `Chan.Proofs.HypothesesBasics.efficientPriceMarket_posAffine_iff`（估值对应写成前提）、`Chan.Proofs.HypothesesBasics.tradePrice_mapMarketAffine` |
| `Chan.Hypotheses.NonIdenticalTrading` | `ChanTest.HypothesesWitnesses.wit_nonIdenticalTrading_sat` | `ChanTest.Closeout2322Regressions.w28b`、`Chan.Proofs.HypothesesBasics.exists_efficient_identical_market_for_path` | 不是条件定理的前提 | `Chan.Proofs.HypothesesBasics.nonIdenticalTrading_mapMarketAffine_iff`（任意 `a`、`b`） |
```

替换句：

```text
7. **部分完成。** 门禁 14。「不是 `axiom`」：九个都是 `def`（`SymUnimodalBarGroupHyp` 为 `abbrev`），由七步门禁第 7 步 `ENV_AXIOM` 机检。满足与违反见证、去假设反例、正仿射等变三项没有机检，只能人工核。「依赖闭包不含结论谓词」也没有机检或登记的结论谓词清单；起草与反例先行各用自选代理口径的脚本实算九个假设的闭包，未命中背驰、买卖点与 `ChanDyn` 模块，脚本不在仓内。

下表判例均用手给输入、市场、路径或读层器，全称参数以签名准。五项动力学假设的联合满足见证与本票新增单项见证见第 1 项，去假设细节见第 5 项。`Chan.Hypotheses.SymUnimodalBarGroupHyp` 只有正缩放等变，含平移的正仿射要求未交付。

| 命名假设 | 满足与违反见证 | 所在条件定理去假设 | 等变 |
|---|---|---|---|
| `Chan.Hypotheses.LivenessHyp` | 满：`ChanTest.Fm2556NestedAndLimitsWitnesses.altPath_live_at_layer0`，另见联合见证；违：`ChanTest.Closeout2322Regressions.Paper.w24_no_uniform_bound` | 见 5b，缺 T2 版 | `Chan.Proofs.HypothesesBasics.livenessHyp_posAffine_iff`（以两读层器在对应前缀上的段来源与方向对应为前提） |
| `Chan.Hypotheses.InertiaHyp` | 见第 1 项及联合见证 | 三条界见第 3 项 | `Chan.Proofs.HypothesesBasics.inertiaHyp_posAffine_iff` |
| `Chan.Hypotheses.ExhaustionHyp` | 满：`ChanTest.Closeout2322Regressions.w25`，另见联合见证；违：`ChanTest.DynamicsCrossingWitnesses.wit_crossed_without_budget` | 见 5a、5b，缺 `core_hit_in_closed_window` 一条 | `Chan.Proofs.HypothesesBasics.exhaustionHyp_posScale_iff`（推力正缩放）、`Chan.Proofs.HypothesesBasics.exhaustionHyp_residual_posAffine_iff`（回复场共变） |
| `Chan.Hypotheses.PullbackHyp` | 满与违均见 `ChanTest.Closeout2322Regressions.Paper.PullbackRegression.w26_incomparable_pullbacks`，另有联合满足见证 | 同上 | `Chan.Proofs.HypothesesBasics.pullbackHyp_posAffine_iff` |
| `Chan.Hypotheses.LinearPullbackHyp` | 满与固定参数违反见 `ChanTest.Closeout2322Regressions.Paper.PullbackRegression.w26_incomparable_pullbacks`；全参数违反见第 1 项 | 不是条件定理的前提；换入越沿定理见 5a 末条 | `Chan.Proofs.HypothesesBasics.linearPullbackHyp_posAffine_iff`（`κ` 不变、`slack` 乘 `a`） |
| `Chan.Hypotheses.SymUnimodalBarGroupHyp` | 满：`ChanTest.Closeout2322Regressions.w27`，奇长满足与违反见第 1 项 | 不是条件定理的前提；对称求和去对称见 5b | 仅正缩放：`Chan.Proofs.HypothesesBasics.symUnimodalBarGroupHyp_posScale_iff`；另 `Chan.Proofs.HypothesesBasics.halfPeakArea_scale` |
| `Chan.Hypotheses.DivReturnsToCenterHyp` | 满：`ChanTest.DynamicsCrossingWitnesses.wit_active_agreement`；违：`ChanTest.DynamicsCrossingWitnesses.wit_consol_refutes_divReturnsToCenterHyp`、`ChanTest.DynamicsCrossingWitnesses.wit_trend_refutes_divReturnsToCenterHyp` | 是结论不是前提；去背驰前提见 5b | `Chan.Proofs.HypothesesBasics.divReturnsToCenterHyp_posAffine_iff`（以判据与最近枢配准真值对应为前提） |
| `Chan.Hypotheses.EfficientPriceMarket` | 满：`ChanTest.Closeout2322Regressions.Paper.w28a`；违反见第 1 项 | 不是条件定理的前提 | `Chan.Proofs.HypothesesBasics.efficientPriceMarket_posAffine_iff`（以估值对应为前提）、`Chan.Proofs.HypothesesBasics.tradePrice_mapMarketAffine` |
| `Chan.Hypotheses.NonIdenticalTrading` | 满足见第 1 项；违：`ChanTest.Closeout2322Regressions.w28b`、`Chan.Proofs.HypothesesBasics.exists_efficient_identical_market_for_path` | 不是条件定理的前提 | `Chan.Proofs.HypothesesBasics.nonIdenticalTrading_mapMarketAffine_iff`（任意 `a`、`b`） |
```

### 替换 10

位置：「留给后续」第 6a 项缺口

原句：

```text
- `Chan.Proofs.HypothesesBasics.core_hit_in_closed_window` 的四个前提没有同时成立的内核见证（复核只给了脚本实例），两条 `core_hit_in_*` 去「离开时刻严格在核外」的反例也没有入库。未排期，等主控决定是否补见证。
```

替换句：

```text
- 第 6a 项的 `anchor` 未与读层器最后中枢配准；`Chan.Proofs.HypothesesBasics.core_hit_in_closed_window` 四前提无联合内核见证（仅脚本实例），两条 `core_hit_in_*` 去「离开时刻严格在核外」的反例也未入库。未排期。
```

### 替换 11

位置：「留给后续」去惯性反例覆盖

原句：

```text
- 去惯性反例 `caseFPath` 在见顶那步以外还有一处二阶差分超界（下标 7），第三条界只在空区间上失效；只在见顶处违反惯性、且第三条界在非空区间上失效的更强反例未写。未排期，等主控决定是否补见证。
```

替换句：

```text
- 入库去惯性反例只覆盖 `t = 3` 的空区间；同一 `caseFPath` 在 `t = 4`、`s = 3` 的 `(3, 4]` 上第三条界也失效，`i = 7` 另有一处二阶差分超界，均未扩写入库。只在见顶处违反惯性且第三条界在非空区间失效的更强反例、三条惯性界各自前提的可满足实例，均未入库。未排期。
```

### 替换 12

位置：「留给后续」正仿射缺口

原句：

```text
- `Chan.Proofs.HypothesesBasics.divReturnsToCenterHyp_posAffine_iff` 把读层器（与判据）的对应写成前提，没有说出读层器本身的等变，`Chan.Proofs.HypothesesBasics.livenessHyp_posAffine_iff` 同。等读层器等变的定义，超出本票。
```

替换句：

```text
- `Chan.Proofs.HypothesesBasics.divReturnsToCenterHyp_posAffine_iff` 把读层器（与判据）的对应写成前提，没有说出读层器本身的等变，`Chan.Proofs.HypothesesBasics.livenessHyp_posAffine_iff` 同。等读层器等变的定义，超出本票。`Chan.Hypotheses.SymUnimodalBarGroupHyp` 只有正缩放等变，含平移的正仿射口径与陈述另裁。
```

### 替换 13

位置：「留给后续」第 5b 项承接

原句：

```text
- 第 5b 项所列 `Chan.Proofs.DivergenceLimitsBoundedTerm.t2_of_all_layer_liveness_and_cap_bridge` 的去假设反例未写。未排期，等主控决定是否补见证。
```

替换句：

```text
- 第 5b 项的 T2 直接去假设反例及其余辅助形式前提的逐项反例均未写，未排期。
```

## 机器校验

replacements.json 只有 draft-2730.md 一个键，值为 13 个三元组。逐条在原草稿计数均为 1，按顺序应用后与 applied-draft-2730.md 完全相同。应用稿仍含 86 个已核实全限定名，无新增未核实名字，无破折号、课号行号引文或装饰性表情符号。

RESULT: DONE
