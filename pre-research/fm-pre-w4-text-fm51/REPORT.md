## `formal_math/Chan/Proofs/HypothesesBasics.lean`（核 45 条，改 24 处）

- 第 15 行 `module-doc`（过程叙述、票面编号、含断言且缺少签名定义所在模块）
  原句：# M19a 命名假设与条件定理（FM-51，#2730）

本模块给出票 #2730（FM-51，M19a 命名假设与条件定理）的四组一般性定理证明：
1. 第 30 课两前提在轨迹层不施加约束（`EfficientPriceMarket` 与 `NonIdenticalTrading`）；
2. 九个命名假设的正仿射或正缩放等变引理，以及 `halfPeakArea` 的缩放与对称求和引理；
3. 衰竭加一致正回复下的显式二次时间上界越沿定理、闭式窗口落核定理与惯性下的 MACD 三条界；
4. 有限前缀上的对抗延拓定理（含固定惯性帽版本）。
  替换：# 命名假设与条件定理\n\n本文件收录五组主题的定理与辅助定义：轨迹与带标签市场接口定理、命名假设仿射或缩放等变与 `halfPeakArea` 引理、有界窗口越沿与带步长界落核定理、标准参数首值播种 MACD 惯性上界定理，以及有限前缀与固定惯性帽对抗延拓定理。定理签名涉及 `Chan.Hypotheses.Dynamics`、`Chan.Proxy.Macd`、`Chan.Defs.Order.Bar`、`Chan.Defs.Alt.Basic`、`Chan.Defs.Path.History`、`Chan.Defs.Level.Rule`、`Chan.Defs.Center.Center`、`Chan.Defs.Signal.Phase` 与 `Chan.Defs.Limits.Liveness` 中的定义。

- 第 39 行 `mapRestoreAffine`（定义本身不要求 `0 < a` 且未写 `a = 0` 取值）
  原句：正仿射换价 `p ↦ a * p + b` 下的回复场共变变换：`p ↦ a * restore ((p - b) / a)`。
  替换：仿射换价 `p ↦ a * p + b`（定义本身不要求 `0 < a`）下的回复场变换：`p ↦ a * restore ((p - b) / a)`（在 `ℚ` 上当 `a = 0` 时取 `0`）。

- 第 43 行 `mapOrderAffine`（定义本身不要求 `0 < a`）
  原句：正仿射换价 `p ↦ a * p + b` 作用在单笔成交事件 `Chan.Hypotheses.OrderEvent` 上，
保持参与者、买卖方向与成交数量不变，仅变换成交价。
  替换：仿射换价 `p ↦ a * p + b`（定义本身不要求 `0 < a`）作用在单笔成交事件 `Chan.Hypotheses.OrderEvent` 上，保持参与者、买卖方向与成交数量不变，仅将成交价变为 `a * e.price + b`。

- 第 48 行 `mapMarketAffine`（定义本身不要求 `0 < a`）
  原句：正仿射换价 `p ↦ a * p + b` 作用在带标签市场 `Chan.Hypotheses.TaggedMarket` 上，
保持参与者集合不变，逐笔变换成交价并同步变换开盘价。
  替换：仿射换价 `p ↦ a * p + b`（定义本身不要求 `0 < a`）作用在带标签市场 `Chan.Hypotheses.TaggedMarket` 上，保持参与者集合不变，逐笔变换成交价并将开盘价变为 `a * m.openingPrice + b`。

- 第 59 行 `lastTradeValue`（未明示为本文件构造的估值函数且缺省触发条件不完整）
  原句：与具体价格轨迹无关的统一估值口径：取当前前缀末时刻的最后一笔成交价，缺省取 `0`。
  替换：本文件构造的估值函数：取前缀 `pre` 末时刻成交列表中的最后一笔成交价；若 `pre` 为空或末时刻无成交，则返回 `0`（不向前追溯更早时刻）。

- 第 86 行 `closedWindow`（含过程标签且未说明与窗口右端点相差 `1`）
  原句：【核验工位建议追加】`crossing_in_closed_window` 的显式窗口长度。
  替换：以 `s` 的有向离沿距离 `directedEdgeDist`、有向初速 `directedOnsetVel`、预算 `budget` 与回复强度 `s.minRestoringForce` 代入 `crossingWindowBound` 得到的自然数上界参数 `M`（窗口右端点为 `s.onset + 1 + closedWindow s budget`）。

- 第 107 行 `section-doc`（含票面编号、课号引用且标题作宽泛断言）
  原句：## 一、第 30 课两前提在轨迹层没有内容（待证清单第 2 项）
  替换：## 一、价格轨迹、`EfficientPriceMarket` 与 `NonIdenticalTrading`

- 第 116 行 `exists_efficient_nonIdentical_market_for_path`（未明示 `lastTradeValue` 为本文件构造的估值函数）
  原句：对任意价格轨迹 `x : InfPath ℚ`，存在带标签市场 `m` 使其成交价投影等于 `x`，
且同时满足统一估值口径 `lastTradeValue` 下的 `EfficientPriceMarket` 与 `NonIdenticalTrading`。
  替换：对任意价格轨迹 `x : InfPath ℚ`，存在带标签市场 `m` 使其成交价投影 `tradePrice m` 等于 `x`，在本文件构造的估值函数 `lastTradeValue` 下满足 `EfficientPriceMarket m lastTradeValue`，同时满足 `NonIdenticalTrading m`。

- 第 155 行 `exists_efficient_identical_market_for_path`（含过程标签、原课引文与原文句子，且多写陈述外性质并误写两前提均不成立）
  原句：【核验工位替换第 2 条，FM-51 反例先行】对任意价格轨迹 `x : InfPath ℚ`，存在只有一名参与者的
带标签市场 `m`，其成交价投影等于 `x`，在统一估值口径 `lastTradeValue` 下满足 `EfficientPriceMarket`，
而不满足 `NonIdenticalTrading`（完全趋同：一人自我交易）。对应 [072:32]「就算一个庄家自己全买了，
一个人天天自我交易，也永远逃不出形态学画的圈圈」：两前提不成立时同样不约束轨迹。
  替换：对任意价格轨迹 `x : InfPath ℚ`，存在带标签市场 `m` 使其成交价投影 `tradePrice m` 等于 `x`，在本文件构造的估值函数 `lastTradeValue` 下满足 `EfficientPriceMarket m lastTradeValue`，且满足 `¬ NonIdenticalTrading m`。

- 第 187 行 `efficientPriceMarket_exists_value`（含过程标签与起草叙述，且「任取」易与全称量词混淆）
  原句：【核验工位建议追加】带自由估值参数的 `EfficientPriceMarket` 在市场层恒可满足：
对任意带标签市场 `m`，存在估值函数 `value` 使 `EfficientPriceMarket m value`。
这条把「估值参数任取时价格有效性没有内容」写成显式陈述。
  替换：估值函数不固定时的可满足性：对任意带标签市场 `m : TaggedMarket`，均存在估值函数 `value : List (List OrderEvent) → ℚ`（此处 `value` 随 `m` 存在量词选取，不固定为 `lastTradeValue`）使 `EfficientPriceMarket m value` 成立。

- 第 195 行 `section-doc`（含门禁与票面编号且未涵盖缩放与一般仿射引理）
  原句：## 二、门禁 14 正仿射等变引理与 `halfPeakArea` 性质（待证清单第 7 项）
  替换：## 二、命名假设的仿射与缩放等变引理及 `halfPeakArea` 性质

- 第 197 行 `livenessHyp_posAffine_iff`（未明写正缩放加平移式与同 `depth`/`bound` 条件）
  原句：`LivenessHyp` 的正仿射等变引理：当 `0 < a` 且两个读层器在对应换价前缀上的段表保持相同的
`(s.source, s.dir)` 投影集合时，换价路径满足 `LivenessHyp` 当且仅当原路径满足 `LivenessHyp`。
  替换：`LivenessHyp` 的正仿射（正缩放加平移 `i ↦ a * x i + b`，`0 < a`）等变引理：若对所有 `t : ℕ`，读层器 `readStage'` 在换价前缀 `prefixOf (fun i => a * x i + b) (t + 1)` 与 `readStage` 在原前缀 `prefixOf x (t + 1)` 的第 `depth` 层段表中具有相同的 `(s.source, s.dir)` 成员集合，则二者在相同 `depth` 与 `bound` 下满足 `LivenessHyp` 等价。

- 第 394 行 `symUnimodalBarGroupHyp_posScale_iff`（误把输入类型 `List ℚ` 说成预设非负差值量，未明示不含平移）
  原句：`SymUnimodalBarGroupHyp` 的正比例缩放等变引理：柱高为差值非负量，当 `0 < a` 时，
按 `a` 正比例缩放各柱高保持 `SymUnimodalBarGroupHyp` 等价。
  替换：`SymUnimodalBarGroupHyp` 的正比例缩放（不含平移）等变引理：当 `0 < a` 时，对任意有理列表 `heights : List ℚ`，按 `a` 缩放后的列表 `heights.map (a * ·)` 满足 `SymUnimodalBarGroupHyp` 当且仅当原列表 `heights` 满足 `SymUnimodalBarGroupHyp`。

- 第 545 行 `nonIdenticalTrading_mapMarketAffine_iff`（「仅依赖参与者与买卖方向」漏掉成交时刻分组）
  原句：`NonIdenticalTrading` 的仿射不变引理：该谓词仅依赖参与者与买卖方向，对任意 `a b : ℚ`，
换价市场 `mapMarketAffine a b m` 满足 `NonIdenticalTrading` 当且仅当 `m` 满足 `NonIdenticalTrading`。
  替换：`NonIdenticalTrading` 的仿射不变引理：对任意 `a b : ℚ` 与市场 `m`，换价市场 `mapMarketAffine a b m`（仅变换成交价与开盘价，不改变各时刻成交事件的参与者与方向）满足 `NonIdenticalTrading` 当且仅当 `m` 满足 `NonIdenticalTrading`。

- 第 563 行 `section-doc`（含票面编号且未用本仓「落核」术语）
  原句：## 三、有时间上界的窗口内越沿与带步长界的闭核返回（待证清单第 6 项）
  替换：## 三、有时间上界的窗口内越沿与带步长界的落核

- 第 606 行 `crossing_in_quadratic_window`（含票号且未展开 `crossingResidual`、`directedEdgeDist`、`directedOnsetVel`）
  原句：显式二次截止时刻越沿定理（对应 #2322 裁定第 7.2 节的二次不等式界）：
在 `ExhaustionHyp`（预算 `budget`）与 `PullbackHyp`（下界 `strength`）下，
若自然数 `M` 满足二次不等式
`dist0 + M * (vel0 + budget) - strength * (M * (M + 1)) / 2 ≤ 0`，
则存在时刻 `t` 满足 `onset < t ∧ t ≤ onset + 1 + M` 且按 `side` 越过或触及离开侧核沿。
结论是越过或触及离开侧核沿，不要求落入闭核。
  替换：显式二次截止时刻越沿定理：若残余推力 `crossingResidual price restore` 满足 `ExhaustionHyp`（方向 `side`、起始时刻 `onset`、预算 `budget`），回复场满足 `PullbackHyp anchor restore strength`，且自然数 `M` 满足 `directedEdgeDist price onset side anchor + M * (directedOnsetVel price onset side + budget) - strength * (M * (M + 1)) / 2 ≤ 0`，则存在 `t` 满足 `onset < t ∧ t ≤ onset + 1 + M` 且按 `side` 越过或触及离开侧核沿（`.up` 为 `price t ≤ anchor.hi`，`.down` 为 `anchor.lo ≤ price t`）；结论是越沿，不要求落核。

- 第 716 行 `core_hit_in_window_of_step_le_width`（「该窗口内每步」对步长起点 `k = onset` 表述有歧义）
  原句：附加步长不超过核宽条件后的有界窗口落核定理：
若 `onset` 时刻价格严格位于离开侧核外、在窗口 `(onset, bound]` 内存在某时刻按 `side` 越沿，
且该窗口内每步价格变化绝对值不超过核宽 `anchor.hi - anchor.lo`，
则在同一个有界窗口 `(onset, bound]` 内必存在时刻 `t'` 使价格落入闭核 `[anchor.lo, anchor.hi]`。
  替换：带步长上界条件的有界窗口落核定理：若 `onset` 时刻价格严格位于离开侧核外（`.up` 为 `anchor.hi < price onset`，`.down` 为 `price onset < anchor.lo`）、存在 `t` 满足 `onset < t ∧ t ≤ bound` 且按 `side` 越沿，且对所有 `onset ≤ k < bound` 有 `|price (k + 1) - price k| ≤ anchor.hi - anchor.lo`，则存在 `t'` 满足 `onset < t' ∧ t' ≤ bound` 且价格落入闭核 `[anchor.lo, anchor.hi]`。

- 第 767 行 `core_hit_in_closed_window`（含过程标签、票面编号且「同一窗口」混淆半开与左开右闭区间）
  原句：【核验工位建议追加】衰竭加回复推出在有时间上界的窗口内落入闭核（第 6 项落核式）：
在 `ExhaustionHyp` 与 `PullbackHyp` 下，若离开时刻严格位于离开侧核外、且窗口
`[s.onset, s.onset + 1 + closedWindow s budget)` 内每步价格变化绝对值不超过核宽，
则在同一窗口 `(s.onset, s.onset + 1 + closedWindow s budget]` 内存在落入闭核的时刻。
去掉步长前提的反例为 `wit_hypotheses_cross_without_core_hit`。
  替换：带步长上界条件的闭式窗口落核定理：在 `ExhaustionHyp s.residual s.side s.onset budget` 与 `PullbackHyp s.anchor s.restore s.minRestoringForce` 下，若 `s.onset` 时刻价格严格位于离开侧核外，且对所有 `s.onset ≤ k < s.onset + 1 + closedWindow s budget` 满足单步步长 `|s.price (k + 1) - s.price k| ≤ s.anchor.hi - s.anchor.lo`，则存在 `t` 满足 `s.onset < t ∧ t ≤ s.onset + 1 + closedWindow s budget` 且价格落入闭核 `[s.anchor.lo, s.anchor.hi]`。

- 第 790 行 `section-doc`（含票面编号与过程标签，且未限定标准参数首值播种 MACD）
  原句：## 三之二、惯性下的三条界（待证清单第 3 项，核验工位补写）
  替换：## 三之二、惯性假设下标准参数 `(12, 26, 9)` 首值播种 MACD 的三条界

- 第 1010 行 `macd_dif_dea_le_at_top_of_inertia`（含过程标签与票面编号，且「上确界」「跨 `t` 不可达」超出陈述并在 `a = 0` 时不成立）
  原句：【核验工位补写，第 3 项第一条】惯性下见顶那根的 DIF 与 DEA 上界：
若价格路径满足惯性假设 `InertiaHyp price a`（二阶差分绝对值不超过 `a`），且下标 `t` 是见顶那根
（下一根不高于它：`price (t + 1) ≤ price t`），则标准 `(12, 26, 9)` 首值播种的 `macdSeq` 在 `t` 处
`dif ≤ 133 * a` 且 `dea ≤ 161 * a`。常数为上确界：`133 = Σ_{j≥0} (j+1) k_j`，
`161 = 133 + (4/5)/(1/5) · Σ_{j≥0} k_j`，`k_j = (25/27)^(j+1) - (11/13)^(j+1)`；
对每个有限 `t` 可达逐 `t` 的部分和，跨 `t` 不可达。
  替换：惯性假设下标准参数 `stdMacd`（`MacdParams.firstValue 12 26 9`，三线首值播种）在 `price (t + 1) ≤ price t` 处的 DIF 与 DEA 上界：设 `InertiaHyp price a`（`a` 为 `InertiaHyp` 的二阶差分上界 `cap`）且 `price (t + 1) ≤ price t`，则 `(macdSeq stdMacd price t).dif ≤ 133 * a` 且 `(macdSeq stdMacd price t).dea ≤ 161 * a`。本定理仅针对固定参数 `stdMacd`，不针对任意 MACD 参数。

- 第 1046 行 `price_rises_of_dea_gt_of_inertia`（含过程标签与票面编号，且漏写固定参数 `stdMacd`、`a` 的身份与严格不等号）
  原句：【核验工位补写，第 3 项第二条】惯性下 DEA 高于 `161 * a` 时下一根必续涨。
  替换：惯性假设下标准参数 `stdMacd`（`MacdParams.firstValue 12 26 9`，三线首值播种）的续涨界：设 `InertiaHyp price a`（`a` 为 `InertiaHyp` 的 `cap`），若时刻 `t` 满足 `161 * a < (macdSeq stdMacd price t).dea`，则必有 `price t < price (t + 1)`。本定理仅针对固定参数 `stdMacd`。

- 第 1054 行 `green_bar_before_top_of_dea_gt_of_inertia`（含过程标签与票面编号，漏写固定参数 `stdMacd`、`a` 的身份与见顶读法，且「峰值」「见顶前」与陈述不符）
  原句：【核验工位补写，第 3 项第三条】惯性下 DEA 峰值超过 `161 * a` 则见顶前柱子必先翻绿：
若 `s ≤ t`、`t` 是见顶那根、且 `s` 处 DEA 高于 `161 * a`，则存在 `u` 满足 `s < u ≤ t`
且 `u` 处柱高 `hist < 0`。
  替换：惯性假设下标准参数 `stdMacd`（`MacdParams.firstValue 12 26 9`，三线首值播种）的负柱存在界：设 `InertiaHyp price a`（`a` 为 `InertiaHyp` 的 `cap`），若 `s ≤ t`、时刻 `t` 满足 `price (t + 1) ≤ price t` 且时刻 `s` 满足 `161 * a < (macdSeq stdMacd price s).dea`，则存在 `u` 满足 `s < u ∧ u ≤ t`（含 `u = t`）且 `(macdSeq stdMacd price u).hist < 0`。本定理仅针对固定参数 `stdMacd`。

- 第 1088 行 `section-doc`（含票面编号）
  原句：## 四、对抗延拓定理（待证清单第 6 项）
  替换：## 四、对抗延拓定理

- 第 1159 行 `adversarial_extension_fixed_inertia`（「前缀内」下标范围未明示且「永不越过」漏掉不可触及的严格不等式）
  原句：固定惯性帽下的对抗延拓定理：设 `0 ≤ cap` 与 `1 ≤ onset`，若已有路径 `x0` 在前缀内
二阶差分绝对值不超过 `cap`，且在 `onset` 时刻已严格位于离开侧核外且末步速度不朝核内，
则存在共享前缀 `prefixOf x0 (onset + 1)` 的无限路径 `x` 满足 `InertiaHyp x cap`
且对一切 `t > onset` 永不越过离开侧核沿。
  替换：固定惯性帽下的对抗延拓定理：设 `0 ≤ cap` 与 `1 ≤ onset`，若路径 `x0` 对所有 `t + 2 ≤ onset` 满足二阶差分绝对值不超过 `cap`，且在 `onset` 时刻严格位于离开侧核外、末步速度 `x0 onset - x0 (onset - 1)` 不朝核内（`.up` 时非负，`.down` 时非正），则存在共享前缀 `prefixOf x0 (onset + 1)` 的无限路径 `x` 满足 `InertiaHyp x cap`，且对一切 `onset < t` 始终严格位于离开侧核沿之外（既不越过也不触及）。

## `formal_math/ChanTest/HypothesesWitnesses.lean`（核 49 条，改 43 处）

- 第 16 行 `module-doc`（含过程叙述、票号、票面编号与断言，漏列第五组主题且缺少签名定义所在模块）
  原句：# M19a 命名假设与条件定理具体见证与反例（FM-51，#2730）

本模块收录票 #2730（FM-51）所需的具体见证、反例与前提可满足性实例，
全部在 Lean 内核内完成证明，零 `sorry`，不导入 `ChanDyn`，不导入待证陈述文件 `Fm51Stmts`。

内容分为四组：
1. 门禁 14 缺失的满足见证、违反见证与五假设打包结构 `DynamicsHypBundle` 联合满足见证；
2. 条件定理逐个去假设反例（去 `ExhaustionHyp`、去 `PullbackHyp` 零场与完整模型、
   `LinearPullbackHyp` 替代 `PullbackHyp`、去 `LivenessHyp`、去 `StepsMonotone`、
   去 `CarryCapBridge`）与去背驰前提对 `DivReturnsToCenterHyp` 的分离见证；
3. 显式二次截止时刻紧度见证（再少一步不行）、`Chan.Hypotheses` 接口上的越沿不落核见证、
   固定惯性帽对抗延拓缺外向初速条件反例、以及非对称柱列反例；
4. 拟新增带前提一般陈述的前提可满足性实例。
  替换：# 命名假设与条件定理的见证与反例\n\n本文件收录五组主题的具体见证、反例与辅助定义：命名假设满足与违反见证及 `DynamicsHypBundle` 联合满足见证、条件定理去假设反例与 `DivReturnsToCenterHyp` 前提分离见证、二次截止时刻紧度与越沿不落核及缺外向初速和非对称柱列反例、带前提陈述的前提可满足性实例，以及标准参数首值播种 MACD 惯性常数闭式与去惯性反例。定理签名涉及 `Chan.Hypotheses.Dynamics`、`Chan.Proxy.Macd`、`Chan.Defs.Order.Bar`、`Chan.Defs.Alt.Basic`、`Chan.Defs.Path.History`、`Chan.Defs.Center.Center`、`Chan.Defs.Signal.Phase`、`Chan.Defs.Limits.Liveness`、`Chan.Defs.Dynamics.Divergence`、`Chan.Defs.Dynamics.ForceSpec`、`Chan.Proofs.DivergenceLimitsBoundedTerm`、`ChanTest.DynamicsCrossingWitnesses` 与 `ChanTest.Fm2556NestedAndLimitsWitnesses` 中的定义。

- 第 41 行 `section-doc`（含门禁编号与过程用语）
  原句：## 一、门禁 14 缺失见证与五假设打包联合见证
  替换：## 一、命名假设满足与违反见证及 `DynamicsHypBundle` 联合见证

- 第 43 行 `asyncTwoPartyMarket`（未说明其余时刻返回空列表、成交数量与开盘价）
  原句：手给异步两参与者市场：时刻 0 仅参与者 0 买入价 10，时刻 1 仅参与者 1 买入价 11。
  替换：手给异步两参与者市场：参与者为 `{⟨0⟩, ⟨1⟩}`，开盘价 `10`，时刻 `0` 仅参与者 `0` 以价 `10`、量 `1` 买入（`.up`），时刻 `1` 仅参与者 `1` 以价 `11`、量 `1` 买入（`.up`），其余时刻成交列表为空 `[]`。

- 第 64 行 `wit_nonIdenticalTrading_sat`（含门禁编号）
  原句：门禁 14 满足见证：手给两参与者异步市场 `asyncTwoPartyMarket` 满足 `NonIdenticalTrading`。
  替换：满足见证：手给异步两参与者市场 `asyncTwoPartyMarket` 满足 `NonIdenticalTrading`。

- 第 79 行 `wit_inertiaHyp_violated`（含门禁编号且未明示两路径为手给）
  原句：门禁 14 违反见证：`quadPath` 违反 `InertiaHyp _ 1`（二阶差分恒为 `2`）；
`cubicPath` 对任意 `cap : ℚ` 均违反 `InertiaHyp`（第 `t` 步二阶差分为 `6 * t + 6`）。
  替换：违反见证：手给路径 `quadPath` 违反 `InertiaHyp quadPath 1`（二阶差分恒为 `2`）；手给路径 `cubicPath` 对任意 `cap : ℚ` 均违反 `InertiaHyp cubicPath cap`（从 `t` 起的二阶差分为 `6 * t + 6`）。

- 第 102 行 `wit_symUnimodalBarGroupHyp_violated_and_odd_sat`（含门禁编号、未明示列表为手给且表述略宽于陈述）
  原句：门禁 14 违反见证与奇长满足见证：分别否证 `SymUnimodalBarGroupHyp` 的四个合取条件
（空表 `[]`、非对称 `[1, 2]`、含负 `[-1]`、对称非单峰 `[2, 1, 2]`），
并见证奇数长对称单峰 `[1, 2, 1]` 满足 `SymUnimodalBarGroupHyp` 且 `2 * halfPeakArea [1, 2, 1] = 4`。
  替换：违反见证与奇长满足见证：手给四个列表 `[]`、`[1, 2]`、`[-1]`、`[2, 1, 2]`（依次不满足非空、对称、非负、左半不减四个合取项）均不满足 `SymUnimodalBarGroupHyp`；手给奇长列表 `[1, 2, 1]` 满足 `SymUnimodalBarGroupHyp` 且 `2 * halfPeakArea [1, 2, 1] = 4`。

- 第 127 行 `wit_efficientPriceMarket_violated`（含门禁编号且未说明仅因固定恒零估值而成立）
  原句：门禁 14 违反见证：`asyncTwoPartyMarket` 在恒取 `0` 的估值函数下不满足 `EfficientPriceMarket`。
  替换：违反见证：对固定手给的恒零估值函数 `fun _ => 0`，手给市场 `asyncTwoPartyMarket` 不满足 `EfficientPriceMarket`（因时刻 `0` 成交价 `10 ≠ 0`）；本反例仅针对所选恒零估值成立，不否定存在其他估值函数使该市场满足 `EfficientPriceMarket`。

- 第 136 行 `wit_linearPullbackHyp_violated_all_params`（含门禁编号且未明示核与回复场为手给）
  原句：门禁 14 强违反见证：在核 `[0, 1]` 上，零回复场对任意参数 `κ slack : ℚ`
均不满足 `LinearPullbackHyp`。
  替换：违反见证：在手给核 `[0, 1]` 与手给零回复场 `fun _ => 0` 上，对任意参数 `κ slack : ℚ` 均不满足 `LinearPullbackHyp`。

- 第 156 行 `wit_dynamicsHypBundle_sat`（含过程用语「主干」且未明示柱列为手给）
  原句：五项动力学假设打包结构 `DynamicsHypBundle` 的联合满足见证：
复用主干 `consolActiveAgreement` 并配奇数长对称单峰柱列 `[1, 2, 1]`。
  替换：五项动力学假设打包结构 `DynamicsHypBundle` 的联合满足见证：在 `ChanTest.DynamicsCrossingWitnesses.consolActiveAgreement` 与手给奇长对称单峰列表 `[1, 2, 1]` 上，`DynamicsHypBundle` 成立。

- 第 164 行 `section-doc`（含票面编号）
  原句：## 二、条件定理逐个去假设与去背驰前提的反例（待证清单第 5 项）
  替换：## 二、条件定理逐个去假设与去背驰前提的反例

- 第 166 行 `wit_drop_exhaustion_counterexample`（含过程用语「主干」且多写陈述中不存在的「最近枢配准」）
  原句：去 `ExhaustionHyp` 反例（对应 `crossing_of_exhaustion_pullback` 与
`divReturnsToCenterHyp_of_exists_exhaustion_pullback`）：
在主干实例 `consolNoBudget` 上，主干盘整背驰判据、最近枢配准、`LivenessHyp`、`InertiaHyp`、
`PullbackHyp`、`LinearPullbackHyp`（`κ = 1, slack = 0`）与 `SymUnimodalBarGroupHyp [1, 2, 1]`
全部成立，而对任意有理数预算均违反 `ExhaustionHyp`，且离开时刻 `8` 之后永不越过核上沿 `5`。
  替换：去 `ExhaustionHyp` 反例（对应 `Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback` 与 `divReturnsToCenterHyp_of_exists_exhaustion_pullback`）：在 `ChanTest.DynamicsCrossingWitnesses.consolNoBudget` 上，`ConsolDivEntry`、`DivOnline` 在手给前缀 `obsC` 与规格 `specC` 上均为 `true`，且 `LivenessHyp`、`InertiaHyp`、`PullbackHyp`、`LinearPullbackHyp`（`κ = 1, slack = 0`）与 `SymUnimodalBarGroupHyp [1, 2, 1]` 成立，而对任意预算 `b : ℚ` 均违反 `ExhaustionHyp`，且对一切 `t > consolNoBudget.onset`（即 `t > 8`）均不满足 `consolNoBudget.price t ≤ consolNoBudget.anchor.hi`（即 `≤ 5`）。

- 第 196 行 `wit_drop_pullback_zero_field`（未明示对象为手给、漏写方向与起始时刻且「永不越过」未覆盖等号）
  原句：去 `PullbackHyp` 最简零场反例（对应 `crossing_of_exhaustion_pullback_raw`）：
锚核 `[3, 5]`、零回复场 `fun _ => 0`、匀速路径 `t ↦ 6 + t`，满足 `InertiaHyp _ 0` 与
零预算 `ExhaustionHyp`，对任意 `strength : ℚ` 违反 `PullbackHyp`，且永不越过核上沿 `5`。
  替换：去 `PullbackHyp` 零场反例（对应 `Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback_raw`）：在手给锚核 `[3, 5]`、手给零回复场 `fun _ => 0` 与手给匀速路径 `t ↦ 6 + t` 上，满足 `InertiaHyp price 0` 与方向 `.up`、起点 `0`、预算 `0` 的 `ExhaustionHyp`，对任意 `strength : ℚ` 均违反 `PullbackHyp`，且对一切 `0 < t` 不满足 `price t ≤ 5`（永不越沿）。

- 第 229 行 `noPullMarket`（未明示为手给输入且对 `marketC 6` 的调用形式描述不准）
  原句：去 `PullbackHyp` 完整反模型所用输入：沿用 `marketC 6` 的前缀、读层器与震荡路径，
仅将回复场换为常值 `+2`。
  替换：手给输入 `marketC 6 (fun _ => 2) 1`：沿用 `ChanTest.DynamicsCrossingWitnesses.marketC` 在 `low = 6`、预算 `1` 下的前缀、读层器、锚核与路径，回复场取常值 `2`。

- 第 254 行 `wit_drop_pullback_full_model`（含过程用语「主干」、多写陈述中不存在的「最近枢配准」且未明示针对判据 `signalC`）
  原句：去 `PullbackHyp` 完整反模型（对应 `crossing_of_exhaustion_pullback` 与
`divReturnsToCenterHyp_of_exists_exhaustion_pullback`）：
在 `noPullMarket` 上，主干盘整背驰判据、最近枢配准、`LivenessHyp`、`InertiaHyp`、
`ExhaustionHyp`（预算 `1`）与 `SymUnimodalBarGroupHyp [1, 2, 1]` 全部成立，
而对任意 `strength : ℚ` 均违反 `PullbackHyp`，且离开后永不越沿、`¬ DivReturnsToCenterHyp`。
  替换：去 `PullbackHyp` 反模型（对应 `Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback` 与 `divReturnsToCenterHyp_of_exists_exhaustion_pullback`）：在手给输入 `noPullMarket` 上，`ConsolDivEntry`、`DivOnline` 在 `obsC` 与 `specC` 上均为 `true`，且 `LivenessHyp`、`InertiaHyp`、`ExhaustionHyp`（预算 `noPullMarket.thrustBudget = 1`）与 `SymUnimodalBarGroupHyp [1, 2, 1]` 成立，而对任意 `strength : ℚ` 均违反 `PullbackHyp`，对一切 `t > noPullMarket.onset` 不满足 `noPullMarket.price t ≤ noPullMarket.anchor.hi`，且 `¬ DivReturnsToCenterHyp noPullMarket signalC`。

- 第 301 行 `halfPowPath`（含票号）
  原句：手给几何衰减路径 `t ↦ (1 / 2)^t`（#2322 裁定第 7.2 节反例 2）。
  替换：手给几何衰减价格路径 `t ↦ (1 / 2)^t`。

- 第 319 行 `wit_linear_pullback_insufficient_for_crossing`（未明示对象为手给、漏写方向与起点，且末项陈述量词为 `0 < t` 而非一切 `t`）
  原句：`LinearPullbackHyp` 替代 `PullbackHyp` 推不出越沿的内核反例：
在核 `[-1, 0]`、回复场 `p ↦ -p` 与路径 `t ↦ (1/2)^t` 上，
`LinearPullbackHyp`（`κ = 1, slack = 0`）、`InertiaHyp`（`cap = 1/4`）与
`ExhaustionHyp`（预算 `3/2`）同时成立，而对一切 `t` 有 `0 < halfPowPath t`（永不越沿）。
  替换：`LinearPullbackHyp` 替代 `PullbackHyp` 推不出越沿的反例：在手给核 `[-1, 0]`、手给回复场 `p ↦ -p` 与手给路径 `halfPowPath`（`t ↦ (1/2)^t`）上，`LinearPullbackHyp`（`κ = 1, slack = 0`）、`InertiaHyp`（`cap = 1/4`）与方向 `.up`、起点 `0`、预算 `3/2` 的 `ExhaustionHyp` 同时成立，而不存在 `0 < t` 使 `halfPowPath t ≤ 0`（永不越沿）。

- 第 373 行 `downOnlySignalC`（含过程用语「主干」且漏写段表对齐合取项与忽略方向参数）
  原句：手给向下背驰判据：读主干 `DivOnline` 在 `.down` 方向的值。
  替换：手给向下背驰判据（忽略传入的方向参数）：要求 `d.steps = (readerC 0 h).val.steps` 且 `DivOnline baseRule analyseC 0 3 h .down specC .strict = true`。

- 第 377 行 `wit_drop_divNow_separates_divReturnsToCenterHyp`（未说明成立一侧为真空成立，且多写陈述外背景句）
  原句：去背驰前提对 `DivReturnsToCenterHyp` 的分离见证：
在 `consolNoBudget` 上，最近枢配准成立且离开后永不越沿；
取不成立的具体在线背驰判据 `downOnlySignalC` 时 `DivReturnsToCenterHyp` 成立，
而去掉背驰前提（换为恒真判据 `fun _ _ _ => True`）时 `DivReturnsToCenterHyp` 为假。
  替换：背驰判据 `divNow` 对 `DivReturnsToCenterHyp` 真值的分离见证：在 `ChanTest.DynamicsCrossingWitnesses.consolNoBudget` 上，取手给判据 `downOnlySignalC` 时 `DivReturnsToCenterHyp consolNoBudget downOnlySignalC` 真空成立（因该判据在 `obsC` 上为假，蕴含前件不成立，并非发生越沿），而换为恒真判据 `fun _ _ _ => True` 时 `¬ DivReturnsToCenterHyp consolNoBudget (fun _ _ _ => True)` 成立。

- 第 400 行 `emptyAllReader`（未明示为手给读层器）
  原句：恒返回空段表的读层器（复用 `Fm2556NestedAndLimitsWitnesses.emptyDecomp`）。
  替换：手给读层器：对任意层深 `k` 与任意历史均返回空段表分解 `ChanTest.Fm2556NestedAndLimitsWitnesses.emptyDecomp k`。

- 第 403 行 `wit_boundedTerm_drop_liveness`（漏写层深 `0`、`live` 与 `pending/complete/promoted` 谓词，且未明示 `CarryCapBridge` 真空成立）
  原句：去 `LivenessHyp` 反例（对应 `DivergenceLimitsBoundedTerm.liveness_accumulates_K_disjoint_steps`
与 `t3_of_liveness_and_cap_bridge`）：
在恒零路径与 `emptyAllReader` 上，`StepsMonotone` 与 `CarryCapBridge`（`K = 1`）均成立，
但对任意 `L` 违反 `LivenessHyp`、不累积 1 个段，且对任意 `bound` 违反 `BoundedTerminationAtDepth`。
  替换：去 `LivenessHyp` 反例（对应 `Chan.Proofs.DivergenceLimitsBoundedTerm.liveness_accumulates_K_disjoint_steps` 与 `t3_of_liveness_and_cap_bridge`）：在第 `0` 层、规则 `ruleL`、手给恒零路径 `x := fun _ => 0` 与手给读层器 `emptyAllReader` 上，`StepsMonotone` 与取 `pending = True, complete = False, promoted = False` 的 `CarryCapBridge`（`K = 1`，真空成立）均成立，而对任意 `L : ℕ` 违反 `LivenessHyp`，对任意前缀长度 `m` 不满足 `HasDisjointStepsFrom ... 0 1`，且在 `live := (· = x)` 下对任意 `bound : ℕ` 违反 `BoundedTerminationAtDepth`。

- 第 458 行 `latestOnlyReader`（未明示为手给读层器，且漏写长度 `< 2` 与层深 `k + 1` 的返回值）
  原句：非单调读层器：第 0 层对长度 `≥ 2` 的前缀仅保留最新单步段 `[h.length - 2, h.length - 1]`，
丢弃全部更早段，从而不满足 `StepsMonotone`。
  替换：手给非单调读层器：第 `0` 层对长度 `≥ 2` 的前缀返回单段分解 `singleAltStage0 (h.length - 2)`，对长度 `< 2` 的前缀返回空段表 `emptyDecomp 0`；第 `k + 1` 层恒返回 `emptyDecomp (k + 1)`。

- 第 480 行 `wit_boundedTerm_drop_stepsMonotone`（漏写层深 `0`、`live` 与 `pending/complete/promoted` 谓词，且未明示 `CarryCapBridge` 真空成立）
  原句：去 `StepsMonotone` 反例（对应 `liveness_accumulates_K_disjoint_steps` 与
`t3_of_liveness_and_cap_bridge`）：
在 `altPath` 与 `latestOnlyReader` 上，`LivenessHyp`（界 `2`）与 `CarryCapBridge`（`K = 2`）成立，
但违反 `StepsMonotone`，对任意前缀均不满足 `HasDisjointStepsFrom ... 0 2`，
且对任意 `bound` 违反 `BoundedTerminationAtDepth`。
  替换：去 `StepsMonotone` 反例（对应 `Chan.Proofs.DivergenceLimitsBoundedTerm.liveness_accumulates_K_disjoint_steps` 与 `t3_of_liveness_and_cap_bridge`）：在第 `0` 层、规则 `ruleL`、`altPath` 与手给读层器 `latestOnlyReader` 上，`LivenessHyp`（界 `2`）与取 `pending = True, complete = False, promoted = False` 的 `CarryCapBridge`（`K = 2`，真空成立）均成立，但违反 `StepsMonotone`，对任意前缀长度 `m` 不满足 `HasDisjointStepsFrom ... 0 2`，且在 `live := (· = altPath)` 下对任意 `bound : ℕ` 违反 `BoundedTerminationAtDepth`。

- 第 566 行 `wit_boundedTerm_drop_carryCapBridge`（漏写层深 `0`、`K = 1` 与 `live` 谓词，且未明写 `¬ CarryCapBridge` 合取项）
  原句：去 `CarryCapBridge` 反例（对应 `t3_of_liveness_and_cap_bridge`）：
在 `altPath` 与 `layer0OnlyReader` 上，`LivenessHyp`（界 `2`）与 `StepsMonotone` 均成立，
但无 `CarryCapBridge` 时取 `pending = True, complete = False, promoted = False` 对任意 `bound`
均违反 `BoundedTerminationAtDepth`。
  替换：去 `CarryCapBridge` 反例（对应 `Chan.Proofs.DivergenceLimitsBoundedTerm.t3_of_liveness_and_cap_bridge`）：在第 `0` 层、规则 `ruleL`、`altPath` 与 `layer0OnlyReader` 上，`LivenessHyp`（界 `2`）与 `StepsMonotone` 均成立，而取 `pending = True, complete = False, promoted = False` 时，对 `K = 1` 违反 `CarryCapBridge`，且在 `live := (· = altPath)` 下对任意 `bound : ℕ` 违反 `BoundedTerminationAtDepth`。

- 第 595 行 `section-doc`（标题「初速必要性」偏宽，宜与单反例内容一致）
  原句：## 三、紧度、越沿不落核、初速必要性与非对称反例
  替换：## 三、二次界紧度、越沿不落核、缺外向初速与非对称柱列反例

- 第 597 行 `tightParabola`（未明示为手给路径及闭式表达式）
  原句：二次截止界紧度见证所用抛物线轨道：`0, 1, 1, 0, -2, ...`（二阶差分恒为 `-1`）。
  替换：手给抛物线价格路径 `t ↦ t - t * (t - 1) / 2`：前五项为 `0, 1, 1, 0, -2`（二阶差分恒为 `-1`）。

- 第 601 行 `wit_quadratic_window_tight`（未明示对象为手给、漏写方向 `.up`，且陈述只证 `≤ 0` 未证取等）
  原句：二次截止时刻「再少一步不行」紧度见证：
在核 `[-1, 0]`、双侧对称内向常值回复场（`p < -1` 取 `1`、`0 < p` 取 `-1`、核内取 `0`）、
`onset = 0`、零预算与强度 `1` 下，`tightParabola` 满足 `ExhaustionHyp` 与 `PullbackHyp`，
二次不等式在 `M = 2` 处取等（`≤ 0`），而 `t = 1` 与 `t = 2` 均严格高于 `0`，
恰好 `t = 3 = 0 + 1 + 2` 首次触及核沿 `0`。
  替换：二次截止时刻紧度见证：在手给核 `[-1, 0]`、手给分段常值回复场（`p < -1` 取 `1`、`0 < p` 取 `-1`、核内取 `0`）、方向 `.up`、`onset = 0`、预算 `0` 与强度 `1` 下，手给路径 `tightParabola` 满足 `ExhaustionHyp` 与 `PullbackHyp`，且在 `M = 2` 处满足二次截止不等式（`≤ 0`），同时 `0 < tightParabola 1`、`0 < tightParabola 2` 且 `tightParabola 3 = 0`（在窗口右端点 `t = 0 + 1 + 2 = 3` 首次触及核沿 `0`）。

- 第 647 行 `wit_hypotheses_cross_without_core_hit`（含过程叙述「不导入 `ChanDyn`」、漏写 `onset` 在核外合取项且写陈述外轨迹细节）
  原句：`Chan.Hypotheses` 接口上的越沿不落核见证（不导入 `ChanDyn`）：
`consolActiveAgreement` 满足全部五项动力学假设 `DynamicsHypBundle` 并在 `t = 9` 越过核上沿 `5`，
但此后只在 `1` 与 `7` 间跳动，对一切 `t > 8` 均不落入闭核 `[3, 5]`
（同时反驳 `core_hit_in_window_of_step_le_width` 去掉步长不超过核宽条件后的版本）。
  替换：`Chan.Hypotheses` 接口上的越沿不落核见证：在 `ChanTest.DynamicsCrossingWitnesses.consolActiveAgreement` 与手给柱列 `[1, 2, 1]` 上，`DynamicsHypBundle` 成立，离开时刻 `onset = 8` 价格严格高于核上沿 `5`，时刻 `t = 9` 满足 `price 9 ≤ 5`（越沿），而对一切 `t > 8` 价格均不落入闭核 `[3, 5]`（表明去掉单步步长不超过核宽条件后，越沿与 `DynamicsHypBundle` 推不出落核）。

- 第 672 行 `wit_fixed_inertia_needs_outward_velocity`（陈述结论为 `x 2 ≤ 0` 而非 `x 2 = 0`，且未明示前缀为手给）
  原句：固定惯性帽对抗延拓缺「末步速度不朝核内」条件的反例：
当 `cap = 0`、锚核 `[0, 0]`、前缀 `[2, 1]`（位置 `1 > 0` 但末步速度 `-1 < 0`）时，
任何共享该前缀且满足 `InertiaHyp x 0` 的无限路径在 `t = 2` 必有 `x 2 = 0 ≤ 0`。
  替换：固定惯性帽对抗延拓缺末步速度不朝核内条件的反例：对手给前缀 `[2, 1]`（对应 `onset = 1`、末步速度 `-1 < 0`），任何满足 `prefixOf x 2 = [2, 1]` 且满足 `InertiaHyp x 0` 的无限路径 `x` 在 `t = 2` 必有 `x 2 ≤ 0`（对上沿为 `0` 的锚核在 `t = 2` 越沿）。

- 第 692 行 `wit_halfPeakArea_nonsym_counterexample`（未明示列表为手给且多写陈述外中间等式）
  原句：对称柱列求和恒等式去掉对称性前提的反例：
`[0, 1]` 非负且单调不减，但 `([0, 1] : List ℚ).sum = 1 ≠ 0 = 2 * halfPeakArea [0, 1]`。
  替换：对称柱列求和恒等式去掉对称性前提的反例：手给非对称列表 `[0, 1]` 满足 `([0, 1] : List ℚ).sum ≠ 2 * halfPeakArea [0, 1]`。

- 第 698 行 `section-doc`（含过程用语「拟新增」）
  原句：## 四、拟新增带前提陈述的前提可满足性实例
  替换：## 四、带前提定理的前提可满足性实例

- 第 700 行 `natLineMarket`（定义体未引用估值函数且未如实描述参与者、成交带与开盘价）
  原句：手给线性轨迹 `t ↦ t` 上由统一估值口径实现的带标签市场。
  替换：手给两参与者带标签市场：参与者为 `{⟨0⟩, ⟨1⟩}`，开盘价 `0`，时刻 `0` 仅参与者 `0` 以价 `0`、量 `1` 买入（`.up`），时刻 `t ≥ 1` 仅参与者 `1` 以价 `t`、量 `1` 买入（`.up`）。

- 第 713 行 `lastTradeValLocal`（含草案文件名与过程叙述，且未说明空前缀或空末时刻返回 `0`）
  原句：见证侧统一末笔估值口径（与 `Fm51Stmts` 独立定义，不导入 `Fm51Stmts`）。
  替换：本文件手给估值函数：取前缀 `pre` 末时刻成交列表中的最后一笔成交价；若 `pre` 为空或末时刻无成交，则返回 `0`（不向前追溯更早时刻）。

- 第 720 行 `scaledCenterC`（文档串错写成整套缩放测试输入与读层器，与定义体仅构造单个中枢不符）
  原句：手给空分解读层器之外的缩放测试输入：在 `consolActiveAgreement` 上对价格和锚核施加 `2 * p + 3`，
用恒返回单枢（核 `[9, 13]`）的占位读层器与恒真判据验证 `divReturnsToCenterHyp_posAffine_iff` 前提可满足。
  替换：手给中枢 `Center ℚ`：起点下标 `0`，由三段 `mkEdge 0 9 13`、`mkEdge 1 13 9`、`mkEdge 2 9 13` 构成且无延伸段，核为 `[9, 13]`。

- 第 725 行 `scaledSingleCenterStage`（未明示为手给及层深 `0`、规则 `baseRule`）
  原句：仅含单一中枢 `scaledCenterC`（核 `[9, 13]`）的合法分解，供正仿射前提可满足性实例使用。
  替换：手给第 `0` 层 `baseRule` 分解：含三段 `[mkEdge 0 9 13, mkEdge 1 13 9, mkEdge 2 9 13]`、单一中枢 `scaledCenterC`（核 `[9, 13]`）与空已完成块表。

- 第 754 行 `scaledReaderC`（漏写 `k ≠ 0` 分支返回值）
  原句：手给常值读层器：第 0 层恒返回 `scaledSingleCenterStage`。
  替换：手给常值读层器：第 `0` 层对任意历史恒返回 `scaledSingleCenterStage`，其余层 `k ≠ 0` 恒返回空段表占位分解 `plainDecomp k []`。

- 第 759 行 `scaledActiveAgreement`（仅替换了三个字段而非对全部字段作正仿射变换）
  原句：`consolActiveAgreement` 经正仿射 `p ↦ 2 * p + 3` 变换后的对齐输入实例。
  替换：手给 `DynamicsInputs` 实例：在 `ChanTest.DynamicsCrossingWitnesses.consolActiveAgreement` 基础上仅将 `readStage` 换为 `scaledReaderC`、`price` 换为 `t ↦ 2 * price t + 3`、`anchor` 换为 `scaledAnchorC`，其余字段不变。

- 第 766 行 `wit_stmts_premises_part1`（含过程用语与票面编号，且未明示 `lastTradeValLocal` 为本文件手给估值）
  原句：拟新增陈述前提可满足性实例（第一部分）：
覆盖第 2 项具体轨迹 `t ↦ t` 的两前提实现（含统一估值 `lastTradeValLocal`）与固定常值估值 `fun _ => 0` 的不可实现对照，
以及第 7 项正仿射等变（`a = 2, b = 3`）中 `livenessHyp_posAffine_iff`、
`divReturnsToCenterHyp_posAffine_iff`、`efficientPriceMarket_posAffine_iff` 与
`sum_eq_two_mul_halfPeakArea_of_reverse` 的前提可满足性。
  替换：前提可满足性实例（第一部分）：在手给市场 `natLineMarket` 上见证轨迹 `t ↦ t` 在本文件手给估值 `lastTradeValLocal` 下同时满足 `EfficientPriceMarket` 与 `NonIdenticalTrading`，并对照证出固定恒零估值 `fun _ => 0` 无法实现该轨迹；同时在 `a = 2, b = 3` 与手给输入上给出 `Chan.Proofs.HypothesesBasics` 中 `livenessHyp_posAffine_iff`、`sum_eq_two_mul_halfPeakArea_of_reverse`、`divReturnsToCenterHyp_posAffine_iff` 与 `efficientPriceMarket_posAffine_iff` 的前提可满足性见证。

- 第 854 行 `wit_stmts_premises_part2`（含过程用语与票面编号，且误列三条不在本定理陈述中的越沿定理）
  原句：拟新增陈述前提可满足性实例（第二部分）：
覆盖第 6a 项（`crossing_in_quadratic_window`、`crossingWindowBound_satisfies_quadratic`、
`crossing_in_closed_window`、`core_hit_in_window_of_step_le_width`）与第 6b 项
（`adversarial_extension_avoids_crossing`、`adversarial_extension_refutes_divReturnsToCenterHyp`、
`adversarial_extension_fixed_inertia`）的全部前提可满足性。
  替换：前提可满足性实例（第二部分）：在手给路径 `gentleReturnPath`、手给前缀 `[6, 7]`、`ChanTest.DynamicsCrossingWitnesses.consolActiveAgreement` 与手给路径 `outwardLinePath` 上，依次给出 `Chan.Proofs.HypothesesBasics` 中 `core_hit_in_window_of_step_le_width`（`onset = 0, bound = 2`）、`adversarial_extension_avoids_crossing`（`onset = 1`）、`adversarial_extension_refutes_divReturnsToCenterHyp` 与 `adversarial_extension_fixed_inertia`（`onset = 1, cap = 0`）的前提可满足性见证。

- 第 885 行 `section-doc`（缺节号且未限定标准参数首值播种 MACD）
  原句：## 惯性三条界的常数与去惯性反例
  替换：## 五、惯性假设下标准参数 `(12, 26, 9)` 首值播种 MACD 的常数闭式与去惯性反例

- 第 889 行 `stdMacdLocal`（含过程叙述「与陈述文件的 `stdMacd` 同式，独立定义」）
  原句：见证侧标准参数 `(12, 26, 9)`、三线首值播种的 MACD 参数（与陈述文件的 `stdMacd` 同式，独立定义）。
  替换：标准参数 `(12, 26, 9)`、三线首值播种的 MACD 参数 `MacdParams.firstValue 12 26 9`。

- 第 892 行 `wit_inertia_constants_closed_form`（陈述仅证三个有理数算术等式，未形式化无穷级数求和）
  原句：常数闭式：`q26 = 25/27`、`q12 = 11/13`、`q9 = 4/5` 时，
`Σ_{j≥0} (j+1) k_j = q26/(1-q26)^2 - q12/(1-q12)^2 = 133`，
`Σ_{j≥0} k_j = q26/(1-q26) - q12/(1-q12) = 7`，
`133 + (q9/(1-q9)) * 7 = 161`。
  替换：有理数闭式等式：取 `q26 = 25/27`、`q12 = 11/13`、`q9 = 4/5` 时，有 `q26 / (1 - q26)^2 - q12 / (1 - q12)^2 = 133`、`q26 / (1 - q26) - q12 / (1 - q12) = 7` 以及 `133 + (q9 / (1 - q9)) * 7 = 161`（不涉及无穷级数求和本身）。

- 第 902 行 `caseFPath`（含过程标签「情形 F 形状」且未明确越界下标起点 `i ≥ 9`）
  原句：手给价格（情形 F 形状）：`0, 2000, 4001, 6003` 逐笔加速上冲，随后 5 根各跌 `8`（共跌 `40`），此后走平于 `5963`。
  替换：手给价格路径：下标 `0` 至 `8` 依次取 `[0, 2000, 4001, 6003, 5995, 5987, 5979, 5971, 5963]`（前 4 点逐笔加速上冲，随后 5 步每步跌 `8`），下标 `≥ 9` 越界时均取 `5963`。

- 第 906 行 `wit_inertia_bounds_fail_without_inertia`（「只有见顶那一步违反」与 `caseFPath` 在 `i = 7` 另有违例不符，未明示第三条界在空区间上失效及参数与 `a` 的身份）
  原句：去掉惯性假设的反例：取 `a = 1`。见顶那根之前的两个二阶差分绝对值都不超过 `1`，
只有见顶那一步（下标 `2` 的二阶差分为 `-2010`）违反，因而 `¬ InertiaHyp caseFPath 1`；
`t = 3` 是见顶那根（`caseFPath 4 ≤ caseFPath 3`），而 `dif > 133`、`dea > 161`，
且 `u ≤ 3` 的柱子全部非负（取 `s = t = 3` 时第三条界的结论落空）。
三条界的其余前提全部成立，只缺惯性。
  替换：去掉惯性假设的反例（取 `a = 1` 作为 `InertiaHyp` 的 `cap`，参数为标准 `(12, 26, 9)` 首值播种 `stdMacdLocal`）：手给路径 `caseFPath` 对 `i < 2` 满足二阶差分绝对值不超过 `1`，但满足 `¬ InertiaHyp caseFPath 1`（除 `i = 2` 处二阶差分为 `-2010` 外，`i = 7` 处跌势走平也有二阶差分 `8`，并非仅一处违例）；在 `t = 3` 处满足 `caseFPath 4 ≤ caseFPath 3`、`133 * 1 < dif`、`161 * 1 < dea` 且对一切 `u ≤ 3` 有 `0 ≤ hist`（对第三条界而言，本见证在 `t = 3` 仅能取 `s = t = 3`，结论是在空区间 `3 < u ≤ 3` 上失效）。

## 观察

1. 已有缠论原文引文与课号登记（供主控判断）：`formal_math/Chan/Proofs/HypothesesBasics.lean` 第 155 行 `exists_efficient_identical_market_for_path` 的原文档串含 `对应 [072:32]「就算一个庄家自己全买了，一个人天天自我交易，也永远逃不出形态学画的圈圈」`，替换清单已将其移除；同一文件第 15 行 `module-doc` 与第 107 行 `section-doc` 原文含「第 30 课两前提」，替换清单也已改写为对应的 Lean 谓词名 `EfficientPriceMarket` 与 `NonIdenticalTrading`。
2. 见证名字与所证内容的落差（名字属冻结内容，不改名，均已在替换句中补清）：`wit_efficientPriceMarket_violated` 仅对固定手给恒零估值 `fun _ => 0` 成立，不否定存在其他估值函数使 `asyncTwoPartyMarket` 满足 `EfficientPriceMarket`；`wit_drop_divNow_separates_divReturnsToCenterHyp` 的正向合取项 `DivReturnsToCenterHyp consolNoBudget downOnlySignalC` 为真空成立（前件 `downOnlySignalC` 在 `obsC` 上为假，并非发生越沿）；`wit_inertia_bounds_fail_without_inertia` 中手给路径 `caseFPath` 除 `i = 2`（二阶差分 `-2010`）外，在 `i = 7`（连续跌 `8` 后走平于 `5963`）还有第二处惯性违例（二阶差分 `8`），且 `t = 0, 1, 2` 时 `dea` 均不超过 `161`，因此对第三条界在 `t = 3` 仅能取 `s = t = 3`，结论在空区间 `3 < u ≤ 3` 上失效。
3. 陈述与原文档串的实质错配：`wit_drop_exhaustion_counterexample` 与 `wit_drop_pullback_full_model` 原文档串均把「最近枢配准」写成定理合取项，但两者的 Lean 陈述均不含该合取项；`wit_stmts_premises_part2` 原文档串声称覆盖 `crossing_in_quadratic_window`、`crossingWindowBound_satisfies_quadratic` 与 `crossing_in_closed_window` 的前提可满足性，但陈述体仅含 `core_hit_in_window_of_step_le_width` 与三条对抗延拓定理的前提；`scaledCenterC` 原文档串错写成整套缩放测试输入与读层器说明；`macd_dif_dea_le_at_top_of_inertia` 原文档串写「跨 `t` 不可达」，除超出定理仅证上界的范围外，在定理允许的边界 `a = 0` 下亦不成立（`a = 0` 时 `dif = dea = 0` 在任意 `t` 均取等）。
4. 其余只读观察：`adversarial_extension_fixed_inertia` 的前提 `honset : 1 ≤ onset` 在自然数截断减法下多余（`onset = 0` 时 `x0 0 - x0 0 = 0`，零速度延拓同样成立），声明已冻结，仅作登记；`core_hit_in_closed_window` 的联合前提在 `HypothesesWitnesses.lean` 中尚无单独前提可满足性见证。
