# FM-51（#2730）陈述草稿反例先行核验报告

- 工位：非作者核验（起草方 `gemini-4-neon`）。本工位只做反例先行，不写入库证明，不发布评论。
- 任务书 `CEX-FM-51.md` SHA-256 `fee4de8e7cb7549990b47d62c5f55006d3e9351be06f8bb418fbd3e485b14e5b`，环境覆盖 `LOCAL-ENV.md` SHA-256 `a34f33d1804c625f2555971078c780d73598c702ba6c75ab1617cad3a40f1bb0`，两份均核对一致。
- 被核对象（均从本地对象库只读取出，摘要核对一致）：
  - `pack/w4-stmts/draft/Fm51Stmts.lean`（提交 `94d49aba16`）SHA-256 `37d4c5818d03df0207314381a80d858802bed870632326571c26abaed0948e16`
  - `pack/w4-stmts/draft/Fm51Witnesses.lean`（同提交）SHA-256 `b582c9ae8777bcbc0ef5517ed65e4164b4a39d72e37db1f5a7cbfdd11d7548d9`
  - 起草报告 `pre-research/fm-pre-w4-draft-fm51/REPORT.md`（提交 `cb09b3cd73`）SHA-256 `58fd40dc17242cf0355627115272c9e9bada3cb3a84e446cb8edc43c34873df7`
- 基线：主干 `2663371682bef0190d9b2f47372d38bd724701f3`，用 SafeCode 本机工作副本 `rev-src/formal_math`（含已编好的 `.lake/build`），Lean 只经 `lk.sh` 包装脚本串行运行。
- 环境：SafeCode 本机 Linux，开工时 `df -h /`：`/dev/sda3 479G 459G 21G 96% /`。

## 0. 结论摘要

可冻结 21 条，须改 1 条，须删 3 条，建议追加 5 条。

| 判定 | 陈述 |
|---|---|
| 须改 | `exists_inefficient_identical_market_for_path`（结论中的 `¬ EfficientPriceMarket m value` 因估值参数可任取而对每个市场都成立，是空洞合取；替换签名见第 3 节） |
| 须删 | `path_prop_iff_of_efficient_nonIdentical`（其中 `EfficientPriceMarket` 前提因估值自由而空洞，逻辑上等同第 5 条）、`path_prop_iff_of_fixed_lastTradeValue_nonIdentical`（与第 1 条一步互推）、`nonIdenticalTrading_constrains_no_path`（第 1 条的直接推论） |
| 建议追加 | 第 3 项三条惯性界 `macd_dif_dea_le_at_top_of_inertia`、`price_rises_of_dea_gt_of_inertia`、`green_bar_before_top_of_dea_gt_of_inertia`；`efficientPriceMarket_exists_value`；`core_hit_in_closed_window` |
| 可冻结 | 其余 21 条 |

「主干已有」不属实的行：无。第 6c 项弱安全性属实但带前提差（见 1.5）。

## 1. 第 1 点：「主干已有」与「部分覆盖」逐条核对（读陈述本身）

1.1 第 1 项见证计数。在 `Chan`、`ChanTest`、`ChanDyn`、`ChanChallenge`、`ChanExplore` 全部 `.lean` 中按九个假设名检索并读陈述：

| 假设 | 满足见证（主干） | 违反见证（主干） |
|---|---|---|
| `LivenessHyp` | `ChanTest.Fm2556NestedAndLimitsWitnesses.altPath_live_at_layer0`（:363） | `ChanTest.Closeout2322Regressions.w24_no_uniform_bound`（:1485，对任意读层器与界） |
| `InertiaHyp` | `DynamicsCrossingWitnesses` 四条与 `Fm83Return.b17_trendNeedNotReturn` | 无 |
| `ExhaustionHyp` | `w25`（:642）、`wit_active_agreement` | `wit_crossed_without_budget`（∀ b） |
| `PullbackHyp` | `w26` 常值场（强度 2） | `w26` 线性场（∀ strength） |
| `LinearPullbackHyp` | `w26` 线性场 | `w26` 常值场（仅 `κ = 1, slack = 0`） |
| `SymUnimodalBarGroupHyp` | `w27`（:649） | 无 |
| `DivReturnsToCenterHyp` | `wit_active_agreement`、`wit_crossed_without_budget` | `wit_consol_refutes_…`、`wit_trend_refutes_…` |
| `EfficientPriceMarket` | `w28a`（:1613） | 无 |
| `NonIdenticalTrading` | 无 | `w28b`（:660） |

满足 8/9、违反 6/9，起草方计数属实。

1.2 第 4 项。`Chan.Proofs.DynamicsCrossing` 的 `crossing_of_exhaustion_pullback_raw`、`_budget`、`crossing_of_exhaustion_pullback` 读过陈述：`ExhaustionHyp`（残余推力）加 `PullbackHyp` 推出 `∃ t, onset < t ∧` 越过或触及离开侧核沿，即附录所指 `crossing_of_pullback_exhaustion` 的存在性版本。属实。#2322 第 7.2 节的显式截止时刻由本稿第 6 项新陈述补，口径差说明属实。

1.3 第 5 项。主干去衰竭的反模型只有 `wit_consol_refutes_divReturnsToCenterHyp`、`wit_trend_refutes_divReturnsToCenterHyp`（`Fm83Return.b17_trendNeedNotReturn` 与后者同题），二者都没有在类型里写出 `∀ b, ¬ ExhaustionHyp`；去回复的反例主干没有（`w26` 只证线性场不满足 `PullbackHyp`，不涉越沿）。属实。

1.4 位置勘误。`ChanDyn/Well.lean` 只有定义（`WellModel` 等），零定理；`ReturnUnderBudgetStmt` 在 `ChanDyn/Thrust.lean:48`；`thm_returnUnderBudget_refuted_all_deadlines` 在 `ChanTest/Closeout2322Witnesses.lean:511`（同模型越沿正例 `thm_overshoot_satisfies_crossing` 在 :542）。票面位置有误，起草方勘误属实。

1.5 第 6c 项弱安全性。`DivergenceCloseout.weakSafety_imp_unbounded`（:187）、`weakSafety_exit_in_third_leg`（:200）、`third_leg_of_observed`（:217）、`LivenessBasics.weakSafety_of_unbounded_of_immediate_registration`（:304）与三条见证均存在，与 #2669 对账评论 3a、3b 一致。前提差：卡片原话「若其后形成该级别中枢，则存在时刻价格不低于买入价」即 `Chan.Defs.Limits.WeakSafetySpec`；主干没有对任何具体读层器与买点谓词证出 `WeakSafetySpec`，只有规格之间的蕴含，以及带显式几何前提（`x buy = z.a.range.lo`、`buy < z.c.source.first`、第三段内实际取到高点）的第三段引理。引用时应把这些前提写明，不宜记成无条件的弱安全性定理。不按「缺陈述」处理。

## 2. 逐条表（25 条原稿陈述）

穷举与实算脚本见 `scripts/`，日志见 `logs/`；探针结果见第 5 节。

| # | 陈述 | 判定 | 穷举或实算 | 读陈述所见 |
|---:|---|---|---|---|
| 1 | `exists_efficient_nonIdentical_market_for_path` | 可冻结 | 小模型 778034 个市场（`market_small_model.py`），构造：每时刻一笔、参与者 0/1 交替、价 `x t` | 最贴近票面的写法。`lastTradeValue` 是起草方新造的估值（取前缀最后时刻的最后一笔，缺省 0），等于「价格就是最新成交」，固定且与轨迹无关，所以结论不靠估值任取；它对空成交带给 0，在本构造里不触发 |
| 2 | `exists_inefficient_identical_market_for_path` | 须改 | 小模型：恒零路径上 `¬ Eff(lastTradeValue)` 的市场 0 个 | `¬ EfficientPriceMarket m value` 中 `value` 由存在量词选，任一市场都可选一个不相等的估值，此合取空洞；固定为 `lastTradeValue` 后对恒零路径不成立。替换为「有效且完全趋同的单人市场也能实现任意轨迹」，见第 3 节 |
| 3 | `path_prop_iff_of_efficient_nonIdentical` | 须删 | 小模型：对每个市场取 `value pre := tradePrice m (len pre - 1)` 即满足 `EfficientPriceMarket`，失败 0 个 | 前提里的 `∀ value` 使 `EfficientPriceMarket` 一项不起作用，陈述与第 5 条逻辑等价，文档串让人误以为价格有效性参与了约束 |
| 4 | `path_prop_iff_of_fixed_lastTradeValue_nonIdentical` | 须删 | 无需穷举 | 与第 1 条互推：取 `P y := ∃ m, tradePrice m = y ∧ …` 即由本条得第 1 条，反向平凡。重复 |
| 5 | `nonIdenticalTrading_constrains_no_path` | 须删 | 无需穷举 | 由第 1 条一步推出，且与第 3 条等价。重复 |
| 6 | `livenessHyp_posAffine_iff` | 可冻结 | 读陈述 | `hsteps` 要求两读层器在对应前缀上 `(source, dir)` 集合一致，再由 `0 < a` 保序得价格比较等价；`0 < a` 必要（负 `a` 翻转涨跌） |
| 7 | `inertiaHyp_posAffine_iff` | 可冻结 | 92160 组，`a ≤ 0` 时出现不等价，`a > 0` 时 0 例 | 方向与前提恰好 |
| 8 | `exhaustionHyp_posScale_iff` | 可冻结 | 30720 组，只在 `a ≤ 0` 不等价 | 只对正缩放成立（平移不适用于推力），起草方按缩放写，正确 |
| 9 | `exhaustionHyp_residual_posAffine_iff` | 可冻结 | 157464 组，只在 `a = -1` 不等价 | `mapRestoreAffine` 使残余推力逐项乘 `a`，是正确的共轭 |
| 10 | `pullbackHyp_posAffine_iff` | 可冻结 | 与 11 合计 13500 组，0 例 | `mapBarAffine` 本身要 `ha`，正确 |
| 11 | `linearPullbackHyp_posAffine_iff` | 可冻结 | 同上 0 例 | `κ` 无量纲不变、`slack` 乘 `a`，正确 |
| 12 | `symUnimodalBarGroupHyp_posScale_iff` | 可冻结 | 5461 条柱列，只在 `a ≤ 0` 不等价（`a = 0` 例 `[-1]`） | 只对正缩放；柱高平移不保持非负，不该有平移版 |
| 13 | `halfPeakArea_scale` | 可冻结 | 同域乘 6 个 `a`（含负数与 0）0 例 | 对任意 `a` 成立，不带 `0 < a` 正确 |
| 14 | `sum_eq_two_mul_halfPeakArea_of_reverse` | 可冻结 | 对称柱列 169 条 0 例；最短非对称反例 `[-1, 0]` | 前提最紧 |
| 15 | `divReturnsToCenterHyp_posAffine_iff` | 可冻结 | 读陈述 | 对 `s'` 只约束价格、离开时刻、方向与锚定区间，读层器与判据的对应以 `hq`、`hreg` 两个真值等价作前提，不是从读层器等变推出；陈述真，内容只剩后件「越沿」在仿射下不变。见观察 3 |
| 16 | `tradePrice_mapMarketAffine` | 可冻结 | 读陈述 | 对任意 `a b` 成立，含开盘价 |
| 17 | `efficientPriceMarket_posAffine_iff` | 可冻结 | 读陈述 | 实际只需 `a ≠ 0`，`0 < a` 充分 |
| 18 | `nonIdenticalTrading_mapMarketAffine_iff` | 可冻结 | 读陈述 | 只读参与者与方向，任意 `a b` 不变 |
| 19 | `crossing_in_quadratic_window` | 可冻结 | 1764000 组 0 例（M ≤ 3，有限视界，预算取最小可行值） | 越沿式，有时间上界；证明路线：未越沿时 `v_j ≤ v0 + budget - j·strength`，累加得 `p_{M+1} - edge ≤` 二次式 |
| 20 | `crossingWindowBound_satisfies_quadratic` | 可冻结 | 10985 组 0 例 | `0 < strength` 必要：`strength = 0` 时 `M = 1`，`dist0 = 1, vel0 + budget = 0` 得 `1 > 0`（手算） |
| 21 | `crossing_in_closed_window` | 可冻结 | 由 19、20 组合 | 越沿式，有时间上界 |
| 22 | `core_hit_in_window_of_step_le_width` | 可冻结 | 前提成立 3163 组 0 例；去 `hout` 反例 `(-1, -1)` 核 `[1,2]` 向上；去 `hstep` 反例 `(-1, 5/2)` 核 `[1,2]` 向下 | 落核式，纯组合引理（无动力学前提）；前提恰好 |
| 23 | `adversarial_extension_avoids_crossing` | 可冻结 | 构造：前缀后取常值 `hi + 1`（或 `lo - 1`），二阶差分只在有限处非零 | `cap` 由存在量词给出，内容较弱，由第 25 条补强 |
| 24 | `adversarial_extension_refutes_divReturnsToCenterHyp` | 可冻结 | 同 23 构造，前缀不变故 `hdiv`、`hreg` 在新输入上照旧成立 | `hdiv`、`hreg` 必要（否则蕴含式真空成立）。与主干 `wit_consol_…`、`wit_trend_…` 不重复：主干是固定前缀并保留活性、回复等全部假设，本条对任意前缀，只保惯性 |
| 25 | `adversarial_extension_fixed_inertia` | 可冻结 | 构造：按末步速度匀速延拓 | `honset : 1 ≤ onset` 是多余前提（`onset = 0` 时末步速度项为 `0`，常值延拓即可，结论仍真）；外向初速条件只在 `cap = 0` 时必要（见 6 节） |

第 6 项三种回到的区分与 D2 否定结果不矛盾的原因：19 至 21 是越沿式（可一步跳穿核），D2 的 `ReturnUnderBudgetStmt` 是落核式；主干过冲模型在 `0` 与 `3` 间跳过核 `[1, 2]`，步长 3 大于核宽 1，不满足 22 的 `hstep`，而同模型满足越沿式（`thm_overshoot_satisfies_crossing`），与 19 至 21 一致。草稿没有把「衰竭加回复」与「步长界」合成一条落核定理，建议追加 `core_hit_in_closed_window`（第 4 节）。

## 3. 阻断与完整替换签名

阻断 1 条：`exists_inefficient_identical_market_for_path`，属「与票面对应项意思不符」（结论的一个合取只因估值参数可任取而成立）。替换：

```lean
theorem exists_efficient_identical_market_for_path (x : InfPath ℚ) :
    ∃ m : TaggedMarket,
      tradePrice m = x ∧
      EfficientPriceMarket m lastTradeValue ∧
      ¬ NonIdenticalTrading m := by
  sorry
```

构造：单一参与者，每时刻一笔价 `x t`。对应 [072:32]「一个人天天自我交易，也永远逃不出形态学画的圈圈」。

须删 3 条（不是阻断，是重复或前提空洞）：`path_prop_iff_of_efficient_nonIdentical`、`path_prop_iff_of_fixed_lastTradeValue_nonIdentical`、`nonIdenticalTrading_constrains_no_path`。

第 2 项结论：平凡层在估值参数。凡是 `value` 可由存在量词或全称前提吸收的写法，`EfficientPriceMarket` 都不起作用；固定 `lastTradeValue` 的第 1 条不平凡，但 `lastTradeValue` 是为得到结论新造的估值（读最新成交价），在它之下 `EfficientPriceMarket` 只等于「每个时刻都有成交，或空时刻价格恰为 0」。第 1 条最贴近票面；保留第 1 条与替换后的第 2 条，再追加 `efficientPriceMarket_exists_value` 把估值层的平凡写明。

## 4. 建议追加的签名（均已在修订件中过类型检查）

```lean
theorem efficientPriceMarket_exists_value (m : TaggedMarket) :
    ∃ value : List (List OrderEvent) → ℚ, EfficientPriceMarket m value := by
  sorry

def closedWindow (s : DynamicsInputs) (budget : ℚ) : ℕ :=
  crossingWindowBound
    (directedEdgeDist s.price s.onset s.side s.anchor)
    (directedOnsetVel s.price s.onset s.side)
    budget s.minRestoringForce

theorem core_hit_in_closed_window (s : DynamicsInputs) (budget : ℚ)
    (he : ExhaustionHyp s.residual s.side s.onset budget)
    (hp : PullbackHyp s.anchor s.restore s.minRestoringForce)
    (hout : match s.side with
      | .up => s.anchor.hi < s.price s.onset
      | .down => s.price s.onset < s.anchor.lo)
    (hstep : ∀ k : ℕ, s.onset ≤ k → k < s.onset + 1 + closedWindow s budget →
      |s.price (k + 1) - s.price k| ≤ s.anchor.hi - s.anchor.lo) :
    ∃ t : ℕ, s.onset < t ∧ t ≤ s.onset + 1 + closedWindow s budget ∧
      s.anchor.lo ≤ s.price t ∧ s.price t ≤ s.anchor.hi := by
  sorry

def stdMacd : MacdParams := MacdParams.firstValue 12 26 9 (by decide)

theorem macd_dif_dea_le_at_top_of_inertia (price : InfPath ℚ) (a : ℚ)
    (hin : InertiaHyp price a) (t : ℕ) (htop : price (t + 1) ≤ price t) :
    (macdSeq stdMacd price t).dif ≤ 133 * a ∧ (macdSeq stdMacd price t).dea ≤ 161 * a := by
  sorry

theorem price_rises_of_dea_gt_of_inertia (price : InfPath ℚ) (a : ℚ)
    (hin : InertiaHyp price a) (t : ℕ) (hdea : 161 * a < (macdSeq stdMacd price t).dea) :
    price t < price (t + 1) := by
  sorry

theorem green_bar_before_top_of_dea_gt_of_inertia (price : InfPath ℚ) (a : ℚ)
    (hin : InertiaHyp price a) (s t : ℕ) (hst : s ≤ t) (htop : price (t + 1) ≤ price t)
    (hpeak : 161 * a < (macdSeq stdMacd price s).dea) :
    ∃ u : ℕ, s < u ∧ u ≤ t ∧ (macdSeq stdMacd price u).hist < 0 := by
  sorry
```

修订件需追加 `public import Chan.Proxy.Macd` 与 `open Chan.Proxy`。

## 5. 第 3 项：惯性下的三条界

5.1 形状（对照主干定义）。
- `a` 就是 `InertiaHyp price a` 的 `cap`（`0 ≤ cap ∧ ∀ t, |x(t+2) - 2x(t+1) + x t| ≤ cap`）。
- DIF、DEA、柱分别取 `macdSeq (MacdParams.firstValue 12 26 9 _) price t` 的 `.dif`、`.dea`、`.hist`（`hist = 2 * (dif - dea)`）。首值播种下 `DIF_0 = DEA_0 = 0`，且 `DIF_t = Σ_{j<t} k_j · ΔP_{t-j}`，`k_j = (25/27)^(j+1) - (11/13)^(j+1)`；在 200 条随机路径上与 `macdSeq` 逐点精确相等。
- 「见顶那根」读作下标 `t` 满足 `price (t + 1) ≤ price t`。此时 `ΔP_{t-j} ≤ ΔP_{t+1} + (j+1)a ≤ (j+1)a`，得 `DIF_t ≤ a · Σ_{j<t}(j+1)k_j`。常数 133 唯一对应这一读法：若读作 `price t ≤ price (t-1)`（首根不涨），上确界变成 126。
- 第二条是第一条 DEA 部分的逆否。第三条的「峰值」本工位按 DEA 读：若 `s ≤ t`、`DEA_s > 161a` 而 `DEA_t ≤ 161a`，则 `(s, t]` 中某根 `DEA_u < DEA_{u-1}`，等价于 `DIF_u < DEA_{u-1}`，等价于 `hist_u < 0`。按 DIF 读的变体（`DIF_s > 133a` 则必有绿柱）不能由这条初等论证得到；在第 5.3 的随机族里未见反例，未写成陈述，留作观察。

5.2 常数（精确有理数，`scripts/inertia_macd_bounds.py`）。
- `Σ_{j≥0}(j+1)k_j = q26/(1-q26)^2 - q12/(1-q12)^2 = 675/4 - 143/4 = 133`；`Σ_{j≥0} k_j = 25/2 - 11/2 = 7`；`DEA` 的界 `= 133 + (q9/(1-q9))·7 = 133 + 4·7 = 161`。内核核验 `wit_inertia_constants_closed_form`。
- 逐 `t` 的精确界 `S_dif(t) = Σ_{j<t}(j+1)k_j`、`S_dea(t) = Σ_{i<t}(1/5)(4/5)^i Σ_{j<t-i}(i+j+1)k_j`，在 `t ≤ 400`（DEA 到 160）上严格递增且严格小于 133、161；`t = 100` 时 `S_dif ≈ 132.355`、`S_dea ≈ 160.052`。
- 极值路径（二阶差分恒为 `-a`，见顶下一根速度为 0）在 `t ≤ 39` 上精确取到 `a·S_dif(t)`、`a·S_dea(t)`。
- 结论：133 与 161 是上确界，取整前就是整数，不是近似值；它们在任何有限 `t` 都不可达，`≤` 的写法成立（`a > 0` 时实际为严格小于）。

5.3 穷举。`a = 1`，初速 5 种，二阶差分 `{-1,0,1}^9`，共 98415 条路径、390072 个见顶下标，界违例 0。长视界随机族（种子 2730，1500 条路径，长至 141）见顶下标 38679 个，`DIF ≤ 133`、`DEA ≤ 161` 全部成立；「`DEA_s > 161` 则 `(s,t]` 有绿柱」实例 384389 个全部成立。

5.4 去掉惯性的反例（手给价格，`ChanTest.HypothesesCexWitnesses.wit_inertia_bounds_fail_without_inertia`，内核 `decide +kernel` 实算）。价格 `0, 2000, 4001, 6003` 逐笔加速上冲，随后 5 根各跌 8 共跌 40，再走平于 5963；`a = 1`。见顶前两个二阶差分为 `1, 1`，只有见顶那一步二阶差分为 `-2010`，故 `¬ InertiaHyp caseFPath 1`。`t = 3` 处 `price 4 = 5995 ≤ 6003`，`DIF_3 = 35398404272/43243551 ≈ 818.58 > 133`，`DEA_3 = 275584591072/1081088775 ≈ 254.91 > 161`，`u ≤ 3` 的柱全部非负。三条界的其余前提全部成立，结论全部落空（第三条取 `s = t = 3`）。注：情形 F 原参数（加速到 3.33）在 `a = 1/3` 下 DIF 只到二十余，不足以越过 133a，因此价格放大到上冲速度 2000。

5.5 证明路线（供证明阶段参考）：核表示与速度链 `ΔP_{t-j} ≤ (j+1)a`（需 `t-j ≥ 1`，惯性只约束下标 `≥ 0` 的二阶差分）、`k_j > 0`、DEA 的权 `(1/5)(4/5)^i` 非负、部分和小于级数和。

## 6. 见证文件核对（20 条）

重跑内核：`Fm51Witnesses.lean` 附加 20 条 `#print axioms` 后以 `-DwarningAsError=true` 编译，退出码 0，每条只依赖 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`（`logs/kernel_witnesses_orig.log`）；文件内无 `native_decide`、`axiom`、`unsafe`、`implemented_by`、`set_option`。

| 见证 | 所称之事是否成立 | 备注 |
|---|---|---|
| `wit_nonIdenticalTrading_sat` | 是 | 手给市场，已写明 |
| `wit_inertiaHyp_violated` | 是 | |
| `wit_symUnimodalBarGroupHyp_violated_and_odd_sat` | 是 | 四个子句各有违反 |
| `wit_efficientPriceMarket_violated` | 是，但平凡 | 只因估值取恒 0；更有力的写法是 `¬ EfficientPriceMarket asyncTwoPartyMarket lastTradeValue`（时刻 2 成交带空，`tradePrice = 11`，估值读 0），建议补 |
| `wit_linearPullbackHyp_violated_all_params` | 是 | |
| `wit_dynamicsHypBundle_sat` | 是 | 复用主干 `wit_active_agreement` |
| `wit_drop_exhaustion_counterexample` | 是 | 只去衰竭，其余假设与背驰配准保留；`∀ b` 由主干越沿定理反推 |
| `wit_drop_pullback_zero_field` | 是 | 只去回复 |
| `wit_drop_pullback_full_model` | 是 | 回复场换成常值 `+2`（外推），其余字段与 `consolNoBudget` 相同，活性、惯性证明按定义等同复用 |
| `wit_linear_pullback_insufficient_for_crossing` | 是 | `¬ PullbackHyp` 未写出，由越沿定理可推 |
| `wit_drop_divNow_separates_divReturnsToCenterHyp` | 是，但近乎空洞 | 「成立」一侧只因 `downOnlySignalC` 在该前缀上为假而真空成立；主干唯一条件定理不用 `q`，「去背驰前提反例」本项不适用，此条不宜计作门禁 14.4 的证据 |
| `wit_boundedTerm_drop_liveness` | 是 | 保留的 `CarryCapBridge` 因段表为空而真空成立，合法 |
| `wit_boundedTerm_drop_stepsMonotone` | 是 | 保留的 `CarryCapBridge`（`K = 2`）因段表至多一段而真空成立，合法 |
| `wit_boundedTerm_drop_carryCapBridge` | 是 | |
| `wit_quadratic_window_tight` | 是 | `M = 2` 取等，第 3 步首次触沿 |
| `wit_hypotheses_cross_without_core_hit` | 是 | 同时是 22 条去 `hstep` 的反例（步长 6 大于核宽 2） |
| `wit_fixed_inertia_needs_outward_velocity` | 是 | 只证明 `cap = 0` 时外向初速条件必要；文档串提到锚核 `[0, 0]`，陈述里只有 `x 2 ≤ 0`，稍宽于陈述 |
| `wit_halfPeakArea_nonsym_counterexample` | 是 | |
| `wit_stmts_premises_part1` | 是 | `efficientPriceMarket_posAffine_iff` 的前提实例用内联映射代替 `mapMarketAffine`（按定义相同）；`scaledCenterC` 文档串语句不通，不影响内容 |
| `wit_stmts_premises_part2` | 是 | |

本工位补充的见证 `Fm51CexWitnesses.lean`（`wit_inertia_constants_closed_form`、`wit_inertia_bounds_fail_without_inertia`）：附加 `#print axioms` 后以 `-DwarningAsError=true` 编译通过，两条只依赖 `[propext, Classical.choice, Quot.sound]`（`logs/kernel_cex_witnesses.log`），禁用构造扫描为零。

## 7. 门禁 14.5 依赖闭包的做法核对

另写脚本 `Scratch/fm51/DepClosure.lean`（副本在 `scripts/DepClosure.lean`）：载入主干已编译环境，对九个假设沿 `getUsedConstantsAsSet` 做传递闭包，只在定义模块名以 `Chan` 或 `ChanDyn` 开头的常量上展开，并对 `Chan.Defs.Dynamics`、`Chan.Defs.Signal.Points`、`ChanDyn`、`Chan.Proofs`、`Chan.Audit`、`Chan.Explore` 报警；以 `divReturnsToCenterHyp_of_exists_exhaustion_pullback` 作对照，确实命中 `Chan.Proofs.DynamicsCrossing`。九个假设全为 `def`（`SymUnimodalBarGroupHyp` 为可约 `def` 即 `abbrev`），包内依赖常量数 61、1、7、4、4、0、73、19、12，与起草方一致，可疑模块均为空（`logs/dep_closure.log`）。说明：仓内没有登记的结论谓词清单，「可疑模块」是本工位与起草方各自选的代理口径。

## 8. 平凡战术探针

探针文件 `Probes.lean`（由修订件 27 条加原稿被删换的 4 条，共 31 条陈述）对每条依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，共 186 次尝试。首轮在第 100 个报错处被 `maxErrors` 截停（`logs/probes_run1_maxErrors100.log`，该轮不可作结论），以 `-DmaxErrors=100000` 重跑：186 次全部报错，没有一条被任何单一战术一步证完（`logs/probes.log`，汇总 `logs/probes_summary.log`，解析脚本 `scripts/parse_probes.py`）。无超时或心跳报错。原稿 25 条与修订件新增各条均无平凡战术闭合，不因此判为空洞；第 2 项的空洞性是读陈述得出的（第 3 节），不是探针得出的。

## 9. 观察

1. 第 2 项五条之间的关系：4 ⇔ 1，3 ⇔ 5，1 ⇒ 5。只有固定估值的第 1 条不平凡。
2. `adversarial_extension_fixed_inertia` 的 `honset : 1 ≤ onset` 多余，可删以加强陈述；不删也不影响冻结。
3. `divReturnsToCenterHyp_posAffine_iff` 把读层器与判据的对应作为前提，没有说出「读层器对正仿射等变」；若门禁 14.6 想要读层器层面的等变，需另立读层器等变的定义，超出本票。
4. 第 3 项第三条按 DEA 峰值读。DIF 峰值读法在随机族中未见反例，但没有初等证明，建议登记为研究问题而不冻结。
5. 起草方第 3 节称 `crossingWindowBound` 的 `384/384` 实算、柱列 `5461` 条等数字，本工位独立重做的穷举域不同，结论一致。
6. 本机 Lean 锁由多会话共用，各次运行的墙钟时间主要是排队。

## 10. 文件与摘要

报告目录 `/home/workspace/fm/tmp-work/w4/cex-out/fm51/`。`draft/` 是被核对象的只读副本，`revised/` 是修订后的 Lean 文件（陈述件已过类型检查，27 条 `sorry`，见 `logs/typecheck_stmts_rev.log`；见证件内核通过）。本工位在 `rev-src/formal_math/Scratch/fm51/` 建的文件已删除，`lake env lean` 未在 `.lake/build` 留下产物。

| SHA-256 | 文件 |
|---|---|
| `58fd40dc17242cf0355627115272c9e9bada3cb3a84e446cb8edc43c34873df7` | `draft/DRAFT-REPORT.md` |
| `37d4c5818d03df0207314381a80d858802bed870632326571c26abaed0948e16` | `draft/Fm51Stmts.lean` |
| `b582c9ae8777bcbc0ef5517ed65e4164b4a39d72e37db1f5a7cbfdd11d7548d9` | `draft/Fm51Witnesses.lean` |
| `c0431db5242d5b3cdc0fae0ff35e774f118e968657048c00b4cab6df65142209` | `logs/dep_closure.log` |
| `8f7b1a843331e6f3798d264d3732566364754c9ac0765ff98b1fda4d194799ec` | `logs/exhaust_stmts.log` |
| `9458ddf1d2c1c6f0c2e0b72792764b99ca284274a12e260bc1b3079b7a43cc7f` | `logs/inertia_macd_bounds.log` |
| `a0859477294d967e4834bbc3dbad1051bfc69e1365a37773dd235c6301aaf28b` | `logs/kernel_cex_witnesses.log` |
| `a7a9b69441ed75de8fde252585cd839c3530af040cc150a02c0cae383b2144a0` | `logs/kernel_witnesses_orig.log` |
| `428744edaec88006e4fd7f44f827493649583c68dbb0d6a9e95a23743062f943` | `logs/market_small_model.log` |
| `816c766e1377fde5ec887b8631b4c59172201da76d870b20b4e3ea95b564fede` | `logs/probe_linemap.json` |
| `c7ea29facb38a222efc5b3f5513291aa79ee3a76e12912cbd0a3d237d47aa313` | `logs/probes.log` |
| `d45c649dd4cab52c9d9ff10bb2e45d1ed34cf9d3a6832d8b015f03b910a58ca7` | `logs/probes_run1_maxErrors100.log` |
| `2b32cb4dbcda7e02a5065af89ce88d56ad81a4a33776f2a31c96e733e3b5b61c` | `logs/probes_summary.log` |
| `eba9d34d283147286666ea7f74a7dc579f45134faebf59fd456663ddaacbfc76` | `logs/typecheck_stmts_orig.log` |
| `020a1e4644b0f05fa72f3f27a9a54012d228d312e59c953be68258b12974b03b` | `logs/typecheck_stmts_rev.log` |
| `4abd4f6a738e5825dce00fe7c46b0047ab1bf76e70c5c43939233ac4ec2fe92f` | `revised/Fm51CexWitnesses.lean` |
| `da0a27978c00d91d239e0e4b61e9f5137064fad6ec3e077c0dead423a6806e9f` | `revised/Fm51Stmts.lean` |
| `bcdac64d4f10d4be46d090c7e46e410ffcd128cfc879e27d90cf25eeaf08a5b3` | `scripts/DepClosure.lean` |
| `b9e7846d526ee1ae3038c2d22d7225667b826111d97f535cff213f4b7b644cf6` | `scripts/exhaust_stmts.py` |
| `da3f7cffa51b070d76ad848dbd7b56ddb59caf221978c8207d3fdbf9206ea668` | `scripts/inertia_macd_bounds.py` |
| `45a929d2ba75defcf6a4f0b3a67da7ce8f8b1a4486f80c3e5a1a249a864f9dfe` | `scripts/market_small_model.py` |
| `9d7cd7f472ffb3e4f1a663ce61ceedf06c45aaa32fc2dabc9fb366eb5ca92daf` | `scripts/parse_probes.py` |
| `866cbb5136c780a941250fc10ea4786e6acb3ff90eb56b25c65778913c3d5096` | `scripts/Probes.lean` |
