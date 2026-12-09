# FM-51（#2730）M19a 命名假设与条件定理：陈述起草报告

- 任务编号：#2730（仓库 `Newchanlun/NewChanlun`，模块 M19a `Chan/Hypotheses`）
- 主干基线：`2663371682bef0190d9b2f47372d38bd724701f3`
- 任务书来源：`pack/w4-stmts` 提交 `5b0508569b1765ad27bd1efba44a71d8a93dbb48` 路径 `pack/w4-stmts/briefs/DRAFT-FM-51.md`（SHA-256 `c2e7f44f2904c83ae327d6fcfb1f624aa12f18cb63b4a66e4ef933b3bdc0400e`，核对一致）
- 性质声明：本报告中的新 Lean 陈述（`Fm51Stmts.lean`）均为待证目标（`sorry`），不是已证事实；具体见证与反例（`Fm51Witnesses.lean`）均已在主干基线上由 Lean 4.36.0 内核无警告编译通过（零 `sorry`、零 `native_decide`、零自定义公理）。

## 1. 环境与磁盘读数

### 1.1 macOS 宿主机 `df -h`

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    56Gi    22%    459k  584M    0%   /
/dev/disk3s5         926Gi   826Gi    56Gi    94%     16M  584M    0%   /System/Volumes/Data
/dev/disk7s1         931Gi   912Gi    19Gi    98%     14M  203M    6%   /Volumes/AgentStorage
OrbStack:/OrbStack   111Gi    58Gi    53Gi    53%       0     0     -   /Users/silencehan/OrbStack
```

### 1.2 OrbStack Linux（`ubuntu`）`df -h` 与依赖挂载

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       111G   59G   53G  53% /
mac             927G  871G   56G  94% /mnt/mac
```

- 隔离工作目录：OrbStack Linux `/var/tmp/fm-pre-w4-draft-fm51/repo`（无 blob 稀疏克隆 `formal_math scripts`，检出 `2663371682bef0190d9b2f47372d38bd724701f3`）。
- 只读依赖挂载：将 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 以 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到 `formal_math/.lake/packages`（`findmnt` 确认 `ro`），全过程未写金源、未重编 Mathlib，仅离线构建必需的 `Chan.*` 与 `ChanTest.*` 模块。
- 共享主检出 `/Users/silencehan/Projects/NewChanlun` 零写操作、零 fetch。

## 2. 逐项对照主干

### 2.1 第 1、7 项总表：九个命名假设对照门禁 14 五项

表项来源：`formal_math/Chan/Hypotheses/Dynamics.lean`（主干基线 `2663371682`）。九个命名假设中八个为 `def`，`SymUnimodalBarGroupHyp` 为 `abbrev`，均已入 `formal_math/statement-lock.json`。

| 命名假设 | 门禁 14.1 不是 `axiom` | 门禁 14.2 满足见证 | 门禁 14.3 违反见证 | 门禁 14.4 所在条件定理逐个去假设与去背驰前提的反例 | 门禁 14.5 依赖闭包不含登记为结论谓词的常量 | 门禁 14.6 正仿射等变引理 |
|---|---|---|---|---|---|---|
| `Chan.Hypotheses.LivenessHyp` | 已有（`Dynamics.lean:16` 为 `def`，门 5 `SHAPE_DECL` 与门 7 `ENV_AXIOM` 机检） | 已有：`ChanTest.Fm2556NestedAndLimitsWitnesses.altPath_live_at_layer0`（`:363`）；`ChanTest.DynamicsCrossingWitnesses.wit_consol_refutes_divReturnsToCenterHyp`（`:344`）等四条；`Chan.Audit.Math.Fm83Return.b17_trendNeedNotReturn`（`:180`） | 已有：`ChanTest.Closeout2322Regressions.Paper.w24_no_uniform_bound`（`:1485`，对任意读层器与 `bound` 证否） | 缺（所在条件定理为 `Chan.Proofs.DivergenceLimitsBoundedTerm.liveness_accumulates_K_disjoint_steps`、`:290` `t3_of_liveness_and_cap_bridge`、`:311` `t2_of_all_layer_liveness_and_cap_bridge`；主干未见逐个去 `LivenessHyp`、`StepsMonotone`、`CarryCapBridge` 的反例，且与背驰前提无关）。本稿在 `Fm51Witnesses.lean` 补 `wit_boundedTerm_drop_liveness`、`wit_boundedTerm_drop_stepsMonotone`、`wit_boundedTerm_drop_carryCapBridge` | 主干缺专项机检（见 2.2 节）；本任务内核闭包脚本实算包内常量 61 个，模块均在 `Order`/`Path`/`Alt`/`Center`/`Level`/`Signal.Phase`/`Limits.Liveness`/`Hypotheses.Dynamics`，不含任何背驰、买卖点或回拉结论谓词 | 缺（本稿新写 `livenessHyp_posAffine_iff`） |
| `Chan.Hypotheses.InertiaHyp` | 已有（`Dynamics.lean:26` 为 `def`） | 已有：`ChanTest.DynamicsCrossingWitnesses.wit_consol_refutes_divReturnsToCenterHyp` 等四条；`Chan.Audit.Math.Fm83Return.b17_trendNeedNotReturn` | 缺（主干无 `¬ InertiaHyp` 见证）。本稿补 `wit_inertiaHyp_violated`（`t^2` 违 `cap = 1`，`t^3` 违任意 `cap`） | 不适用（当前主干 `Chan/Proofs/` 中无任何条件定理以 `InertiaHyp` 为前提；本稿新增的 `adversarial_extension_fixed_inertia` 以其前缀二阶差分条件为前提，已配去初速条件反例 `wit_fixed_inertia_needs_outward_velocity`） | 主干缺专项机检；实算包内常量 1 个（`Chan.Defs.Limits.InfPath`），不含结论谓词 | 缺（本稿新写 `inertiaHyp_posAffine_iff`） |
| `Chan.Hypotheses.ExhaustionHyp` | 已有（`Dynamics.lean:32` 为 `def`） | 已有：`ChanTest.Closeout2322Regressions.w25`（`:642`）；`ChanTest.DynamicsCrossingWitnesses.wit_active_agreement`（`:396`） | 已有：`ChanTest.DynamicsCrossingWitnesses.wit_crossed_without_budget`（`:456`，对任意 `b : Rat` 证否） | 部分覆盖：`DynamicsCrossingWitnesses.wit_consol_refutes_divReturnsToCenterHyp` 与 `wit_trend_refutes_divReturnsToCenterHyp` 保留 `PullbackHyp` 等且不越沿，但未在类型中显式断言 `∀ b, ¬ ExhaustionHyp` 与 `¬ ∃ t, ...`；去 `PullbackHyp` 反例主干全缺；对 `divReturnsToCenterHyp_of_exists_exhaustion_pullback` 本身不用 `q`，去背驰前提无反例（已由 #2484 记明）。本稿补 `wit_drop_exhaustion_counterexample`、`wit_drop_pullback_zero_field`、`wit_drop_pullback_full_model` | 主干缺专项机检；实算包内常量 7 个（`Dir` 及其构造消除子、`InfPath`、`LivenessHyp.match_1`），不含结论谓词 | 缺（本稿新写 `exhaustionHyp_posScale_iff` 与残余推力版 `exhaustionHyp_residual_posAffine_iff`） |
| `Chan.Hypotheses.PullbackHyp` | 已有（`Dynamics.lean:40` 为 `def`） | 已有：`ChanTest.Closeout2322Regressions.Paper.PullbackRegression.w26_incomparable_pullbacks`（`:1506`）；`DynamicsCrossingWitnesses` 四条；`Fm83Return.b17_trendNeedNotReturn` | 已有：`ChanTest.Closeout2322Regressions.Paper.PullbackRegression.w26_incomparable_pullbacks`（`:1505`，对任意 `strength` 证否） | 缺（`DynamicsCrossing.lean` 的四条越沿与 B-17 充分条件定理去 `PullbackHyp` 后无主干反例，#2478 的 `pullback_necessary` 未入主干）。本稿补 `wit_drop_pullback_zero_field`、`wit_drop_pullback_full_model` 与线性替代反例 `wit_linear_pullback_insufficient_for_crossing` | 主干缺专项机检；实算包内常量 4 个（`Bar` 及其构造投影子），不含结论谓词 | 缺（本稿新写 `pullbackHyp_posAffine_iff`） |
| `Chan.Hypotheses.LinearPullbackHyp` | 已有（`Dynamics.lean:47` 为 `def`） | 已有：`w26_incomparable_pullbacks`（`:1505`）；`wit_consol_refutes_divReturnsToCenterHyp`、`wit_crossed_without_budget`、`wit_trend_refutes_divReturnsToCenterHyp` | 已有：`w26_incomparable_pullbacks`（`:1506`，仅固定参数 `κ = 1, slack = 0`）。本稿另补全参数违反见证 `wit_linearPullbackHyp_violated_all_params`（对任意 `κ, slack` 证否） | 不适用（主干 `Chan/Proofs/` 无条件定理以 `LinearPullbackHyp` 为前提；它在 #2322 U-7 裁定为对照假设，且本稿 `wit_linear_pullback_insufficient_for_crossing` 见证将其换入越沿定理后结论不成立） | 主干缺专项机检；实算包内常量 4 个（`Bar` 及其构造投影子），不含结论谓词 | 缺（本稿新写 `linearPullbackHyp_posAffine_iff`，劲度 `κ` 不变、`slack` 按 `a` 缩放） |
| `Chan.Hypotheses.SymUnimodalBarGroupHyp` | 已有（`Dynamics.lean:55` 为 `abbrev`） | 已有：`ChanTest.Closeout2322Regressions.w27`（`:649`，偶长 `[1, 2, 2, 1]`）。本稿另补奇长 `[1, 2, 1]` 于 `wit_symUnimodalBarGroupHyp_violated_and_odd_sat` | 缺（主干无 `¬ SymUnimodalBarGroupHyp` 见证）。本稿补 `wit_symUnimodalBarGroupHyp_violated_and_odd_sat`（分别否证非空、对称、非负、单峰四个子句） | 不适用（主干无条件定理以其为前提；对本稿新增的 `sum_eq_two_mul_halfPeakArea_of_reverse` 已剔除非负与单峰死前提，并配去对称性反例 `wit_halfPeakArea_nonsym_counterexample`） | 主干缺专项机检；实算包内常量 0 个，不含结论谓词 | 缺（柱高为差值非负量，本稿新写正比例缩放等变 `symUnimodalBarGroupHyp_posScale_iff` 与 `halfPeakArea_scale`） |
| `Chan.Hypotheses.DivReturnsToCenterHyp` | 已有（`Dynamics.lean:100` 为 `def`） | 已有：`ChanTest.DynamicsCrossingWitnesses.wit_active_agreement`（`:403`，非空真且 `t = 9` 越沿）；`wit_crossed_without_budget`（`:453`） | 已有：`ChanTest.DynamicsCrossingWitnesses.wit_consol_refutes_divReturnsToCenterHyp`（`:357`）、`wit_trend_refutes_divReturnsToCenterHyp`（`:602`）；`Chan.Audit.Math.Fm83Return.b17_trendNeedNotReturn`（`:193`） | 部分适用：主干无条件定理以 `DivReturnsToCenterHyp` 为前提（它是 `divReturnsToCenterHyp_of_exists_exhaustion_pullback` 的结论）；就其自身去背驰前提（`divNow` 换恒真）而言，本稿补分离见证 `wit_drop_divNow_separates_divReturnsToCenterHyp` | 主干缺专项机检；实算包内常量 73 个（含 `DynamicsInputs` 与 `Decomposition.recent`，不含固定背驰或回拉结论谓词常量；本声明本身是 B-17 的经验假设） | 缺（本稿新写 `divReturnsToCenterHyp_posAffine_iff`） |
| `Chan.Hypotheses.EfficientPriceMarket` | 已有（`Dynamics.lean:144` 为 `def`） | 已有：`ChanTest.Closeout2322Regressions.Paper.w28a`（`:1613`） | 缺（主干无 `¬ EfficientPriceMarket` 见证）。本稿补 `wit_efficientPriceMarket_violated` | 不适用（当前主干无条件定理以 `EfficientPriceMarket` 为前提；第 2 项的轨迹层无内容定理本身证它与 `NonIdenticalTrading` 不对轨迹产生额外推论） | 主干缺专项机检；实算包内常量 19 个（`TaggedMarket`、`tradePrice`、`OrderEvent`、`MarketParticipant`、`Dir`、`prefixOf`、`History`），不含结论谓词 | 缺（本稿新写 `tradePrice_mapMarketAffine` 与 `efficientPriceMarket_posAffine_iff`） |
| `Chan.Hypotheses.NonIdenticalTrading` | 已有（`Dynamics.lean:151` 为 `def`） | 缺（主干只有违反见证 `w28b`，无满足见证）。本稿补 `wit_nonIdenticalTrading_sat` | 已有：`ChanTest.Closeout2322Regressions.w28b`（`:660`） | 不适用（当前主干无条件定理以 `NonIdenticalTrading` 为前提；第 2 项另证单看它也不对轨迹施加约束） | 主干缺专项机检；实算包内常量 12 个（`TaggedMarket`、`OrderEvent`、`MarketParticipant`、`Dir`），不含结论谓词 | 缺（本稿新写 `nonIdenticalTrading_mapMarketAffine_iff`，不依赖价格，任意仿射变换不变） |

附：五项假设打包结构 `Chan.Hypotheses.DynamicsHypBundle`（`Dynamics.lean:91`）主干尚无联合满足见证，本稿在 `Fm51Witnesses.lean` 补充 `wit_dynamicsHypBundle_sat`。

### 2.2 门禁 14 在 `formal_math/verification/` 下的机检现状与人工核界线

经核查 `formal_math/verification/` 全目录（`README.md`、`precheck/precheck.py`、`runner/run.py`、`runner/README.md`、`auditor/Main.lean`、`auditor/Auditor/{EnvGates,Headers,Shape}.lean`、`ci/materialize.py`、`formalization.yaml`），现行七步门禁对门禁 14 五项的实际机检能力如下：

1. **不是 `axiom`**：**已由现行门禁完整机检。** 第 5 步源码形状门 `FM.Shape.inspect`（`Shape.lean:32-36, 148`）通过 `declKinds` 白名单排除 `axiom` 声明；第 7 步环境审计门 3 `gate3`（`Main.lean:138-139, 152-155`）在内核环境层直接检查 `ENV_AXIOM` 与 `ENV_AXIOM_DEP`（仅允许 `propext`、`Classical.choice`、`Quot.sound`）。
2. **依赖闭包不含登记为结论谓词的常量**：**现行门禁仅做到模块级与锁边界级隔离，未实现结论谓词常量级机检。**
   - 已有间接机检：第 4 步 `headers` 的导入方向门（`IMPORT_EDGE` / `IMPORT_CLOSURE`，禁止 `Chan/Hypotheses` 导入 `Chan/Audit`、`ChanDyn`、`Chan/Explore`、`Chan/Proofs`）与第 7 步门 6a `LOCK_DEPENDENCY`（`EnvGates.lean:232-263`，禁止锁定声明依赖未锁定包内模块）。
   - 缺失的机检：`formal_math/verification/` 与 `formal_math/formalization.yaml` 当前**没有登记「结论谓词常量清单」的机器配置**，七步门禁也没有读取结论谓词清单并对 `Chan.Hypotheses.*` 做闭包差集判红的作业（这与 #2296 封闸审计评论 `7488999637` 第三节「第 11、13、14、16 道只承担部分要求」及 #2598 承接的门禁现状差额完全一致）。
   - 本任务实算补核：脚本 `scripts/check_dep_closure.lean` 直接加载主干已编译的 `Chan.Hypotheses.Dynamics` 内核环境，沿全部包内常量展开传递闭包，输出保存在 `logs/dep_closure.log`。结果表明 9 个命名假设均不依赖 `Chan.Defs.Dynamics.*`（背驰谓词族）、`Chan.Defs.Signal.Points`（买卖点谓词族）或 `ChanDyn.*`（动力学回拉模型族），闭包内不含任何背驰、买卖点或回拉结论谓词。
3. **满足见证、违反见证、条件定理逐个去假设与去背驰前提的反例、正仿射等变引理**：**现行 `formal_math/verification/` 无自动机检**，须靠人工与独立审阅核对具体定理与内核见证文件（由第 6 步 `lake build --wfail` 与第 7 步门 3 保证见证本身无 `sorry`、无 `native_decide`、无自定义公理）。

### 2.3 待证清单第 1 至 8 项逐条对照表

| 票面项 | 子项拆解 | 状态 | 主干已有（全限定名、文件与行号、覆盖评估） | 缺口 / 处置 |
|---|---|---|---|---|
| 第 1 项 | 九个命名假设的满足见证与违反见证 | 部分已有 | 满足已有 8/9（缺 `NonIdenticalTrading`）；违反已有 6/9（缺 `InertiaHyp`、`SymUnimodalBarGroupHyp`、`EfficientPriceMarket`）；具体全限定名见 2.1 总表 | 在 `Fm51Witnesses.lean` 补齐全部缺失见证，并补 `LinearPullbackHyp` 全参数违反、奇长 `SymUnimodalBarGroupHyp` 与 `DynamicsHypBundle` 联合满足见证 |
| 第 2 项 | 第 30 课两前提（`EfficientPriceMarket`、`NonIdenticalTrading`）在轨迹层没有内容 | 缺 | 主干仅在 `Closeout2322Regressions.lean` 有两个单点回归 `Paper.w28a`（`:1613`）与 `w28b`（`:660`），无任何轨迹层无内容一般定理 | 在 `Fm51Stmts.lean` 新增 5 条陈述（统一估值 `lastTradeValue` 实现任意轨迹、对偶同时违反、带量词/固定估值/单看非趋同三条轨迹谓词等价）；在 `Fm51Witnesses.lean` 配实算实例与固定常值估值不可达对照 |
| 第 3 项 | 惯性下的三条界（常数 133 与 161） | 形状未定 | 主干无相关定理；在 `analysis/`、`docs/`、`.chanlun/`、`#2322` 全部评论、`2322-RULINGS.md`、`2322-COLLISION-REPORT.md`、`pack/fm10e/` 与 `#2293`/`#2296`/`#2478`/`#2484` 评论中均未检索到与惯性界相关的常数 133 与 161 | 按任务书不自编常数，登记为「形状未定」，缺失要素详列第 5 节 |
| 第 4 项 | 越沿定理（附录称 `crossing_of_pullback_exhaustion`） | 主干已有（附口径差说明） | `Chan.Proofs.DynamicsCrossing`（`formal_math/Chan/Proofs/DynamicsCrossing.lean`）：`scalar_crossing`（`:40`）、`crossing_of_exhaustion_pullback_raw`（`:78`）、`crossing_of_exhaustion_pullback_budget`（`:127`）、`crossing_of_exhaustion_pullback`（`:144`）、`divReturnsToCenterHyp_of_exists_exhaustion_pullback`（`:161`）。其中 `crossing_of_exhaustion_pullback_raw`（平铺参数版）与 `crossing_of_exhaustion_pullback_budget` / `crossing_of_exhaustion_pullback`（`DynamicsInputs` 接口版）即为附录所指存在性越沿定理 | 不另写存在性越沿同题陈述。**口径差说明**：#2322 裁定 7.2 节纸面命题还给出二次不等式确定的显式截止时刻 `a + M`，而主干五条仅证 `∃ t, onset < t ∧ ...`；该显式时间上界版本归第 6a 项新写 |
| 第 5 项 | 去掉衰竭、去掉回复后的反例；每条条件定理逐个去假设、去背驰前提的反例 | 部分已有 | 已有 `DynamicsCrossingWitnesses.wit_consol_refutes_divReturnsToCenterHyp`（`:344`）、`wit_trend_refutes_divReturnsToCenterHyp`（`:589`）及 `Fm83Return.b17_trendNeedNotReturn`（`:180`）（实质去衰竭但不显式写 `∀ b, ¬ ExhaustionHyp`）；主干缺去 `PullbackHyp` 反例、缺 `LinearPullbackHyp` 替代反例、缺 `DivergenceLimitsBoundedTerm` 去 `LivenessHyp`/`StepsMonotone`/`CarryCapBridge` 反例、缺去背驰前提对 `DivReturnsToCenterHyp` 的分离见证（详见 2.4 节对照表） | 在 `Fm51Witnesses.lean` 补齐全部 8 条内核反例与分离见证 |
| 第 6a 项 | 衰竭加回复推出在有时间上界的窗口内回到最后中枢（区分越沿式、落核式、有界窗口式） | 缺（落核否定已有） | 存在性越沿式：`DynamicsCrossing.crossing_of_exhaustion_pullback` 等；D2 落核式定义：`ChanDyn.ReturnUnderBudgetStmt`（`ChanDyn/Thrust.lean:48`，`BoundedReturn` 在 `:32`），否定定理：`ChanTest.Closeout2322Witnesses.thm_returnUnderBudget_refuted_all_deadlines`（`:511`），同模型越沿正例：`thm_overshoot_satisfies_crossing`（`:542`）。主干缺 `Chan.Hypotheses` 接口上的显式时间上界越沿定理与带步长界的落核定理 | 在 `Fm51Stmts.lean` 新增 4 条陈述（二次截止窗口越沿、闭式上界 `crossingWindowBound` 满足二次式、`DynamicsInputs` 闭式窗口越沿、附加步长不超过核宽条件的闭核返回）；在 `Fm51Witnesses.lean` 配二次界紧度见证与 `Chan.Hypotheses` 接口越沿不落核反例 |
| 第 6b 项 | 对抗延拓定理 | 缺 | 主干未见针对 `Chan/Hypotheses/Dynamics.lean` 有限前缀对抗延拓的一般定理（仅有两个固定前缀的具名反模型） | 在 `Fm51Stmts.lean` 新增 3 条陈述（任意有限前缀避开越沿并保惯性、在线背驰前提下对抗延拓否证 `DivReturnsToCenterHyp`、固定惯性帽 `0 ≤ cap` 与外向初速下避开越沿）；在 `Fm51Witnesses.lean` 配缺初速条件反例 |
| 第 6c 项 | 弱安全性定理 | 主干已有 | 按 #2669（FM-50）对账评论 `7535584370` 第 3a、3b 项核对：`Chan.Proofs.DivergenceCloseout.weakSafety_imp_unbounded`（`:187`）、`weakSafety_exit_in_third_leg`（`:200`）、`third_leg_of_observed`（`:217`）；`Chan.Proofs.LivenessBasics.weakSafety_of_unbounded_of_immediate_registration`（`:304`）；见证 `ChanTest.LivenessWitnesses.wit_unboundedWeakSafety_without_weakSafety`、`wit_immediate_registration_premises`、`wit_wsCenter_props` | 直接引用主干定理与见证，不重写陈述 |
| 第 7 项 | 门禁 14 五项逐假设核对与补全 | 部分已有 | 见 2.1 总表与 2.2 节机检现状；九个命名假设的正仿射等变引理主干全缺 | 在 `Fm51Stmts.lean` 新增 13 条正仿射等变与 `halfPeakArea` 引理；在 `Fm51Witnesses.lean` 补齐缺失见证、去假设反例与前提实例 |
| 第 8 项 | B-17 声明评审（计划附录批 7 进入条件） | 已满足（本工位不裁，仅核对报告） | #2478 结论评论 `7446443031`；#2484 结论评论 `7465016199` 与交付记录评论 `7466506911`（PR #2537 删 `DivReturnsToCenterStmt` 增 `DivReturnsToCenterHyp`，PR #2541 入 `DynamicsCrossing` 与见证，PR #2543 补台账）；#2296 冻结收尾结论评论 `7488999637` 第五节己 1 与第七节复核 `PASS` 及关票评论 `7500973454` | 附录针对 B-17 三个前件去留的声明评审进入条件已完整满足（详见 2.6 节）；另附注前置票 #2708、#2718 当前仍 `open`，#2669 已 `closed` |

### 2.4 第 5、6 项相关主干公开声明逐条对照表

| 文件 | 公开声明全限定名 | 行号 | 类型与内容简述 | 覆盖评估 |
|---|---|---|---|---|
| `Chan/Proofs/DynamicsCrossing.lean` | `Chan.Proofs.DynamicsCrossing.scalar_crossing` | `:40` | 一维标量序列在非负残余和有界且外侧二阶差分 `≤ max 0 f - c` 下存在 `n > 0` 使 `x n ≤ edge` | 底层标量引理，无显式时间上界 |
| `Chan/Proofs/DynamicsCrossing.lean` | `Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback_raw` | `:78` | 平铺参数：`ExhaustionHyp` + `PullbackHyp` 推出 `∃ t > onset` 越过或触及离开侧核沿 | 覆盖第 4 项存在性越沿，不给显式窗口上界 |
| `Chan/Proofs/DynamicsCrossing.lean` | `Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback_budget` | `:127` | `DynamicsInputs` 任意预算版越沿定理 | 覆盖第 4 项存在性越沿，不给显式窗口上界 |
| `Chan/Proofs/DynamicsCrossing.lean` | `Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback` | `:144` | `DynamicsInputs` 固定预算版越沿定理 | 覆盖第 4 项存在性越沿，不给显式窗口上界 |
| `Chan/Proofs/DynamicsCrossing.lean` | `Chan.Proofs.DynamicsCrossing.divReturnsToCenterHyp_of_exists_exhaustion_pullback` | `:161` | `(∃ budget, ExhaustionHyp)` + `PullbackHyp` 推出 `∀ q, DivReturnsToCenterHyp s q` | B-17 充分条件，不使用 `q` 与配准 |
| `ChanTest/DynamicsCrossingWitnesses.lean` | `ChanTest.DynamicsCrossingWitnesses.wit_consol_refutes_divReturnsToCenterHyp` | `:344` | 盘整背驰反模型：背驰、配准、活性、惯性、一致回复、线性回复全真，而 `¬ DivReturnsToCenterHyp` | 否证 B-17；未显式写 `∀ b, ¬ ExhaustionHyp` |
| `ChanTest/DynamicsCrossingWitnesses.lean` | `ChanTest.DynamicsCrossingWitnesses.wit_active_agreement` | `:388` | 非空真见证：六项与 `DivReturnsToCenterHyp` 同真，且 `t = 9` 越沿 | 满足见证；注意该轨道跳穿核 `[3, 5]` 永不落核 |
| `ChanTest/DynamicsCrossingWitnesses.lean` | `ChanTest.DynamicsCrossingWitnesses.wit_crossed_without_budget` | `:439` | 已越沿无有限预算见证：含 `∀ b, ¬ ExhaustionHyp` 且 `t = 9` 越沿 | 说明存在有限推力预算非越沿必要条件 |
| `ChanTest/DynamicsCrossingWitnesses.lean` | `ChanTest.DynamicsCrossingWitnesses.wit_trend_refutes_divReturnsToCenterHyp` | `:589` | 两中枢趋势背驰反模型：背驰、配准、活性、惯性、一致回复、线性回复全真，而 `¬ DivReturnsToCenterHyp` | 否证 B-17；未显式写 `∀ b, ¬ ExhaustionHyp` |
| `ChanDyn/Well.lean` | `WellModel`、`WellSymmetric`、`WellTimeInvariant`、`WellBoundedRange`、`CoastingZeroThrust`、`FallsFromRest`、`WellInward` | `:13-59` | D1 单中枢二阶模型与六个谓词定义 | **本文件无任何公开定理**；票面所指 `thm_returnUnderBudget_refuted_all_deadlines` 不在此文件 |
| `ChanDyn/Thrust.lean` | `ThrustModel`、`BudgetBound`、`BoundedReturn`、`BoundedCrossingReturn`、`ReturnUnderBudgetStmt` | `:13-52` | D2 推力模型、预算界、落核返回、越沿返回与落核待检命题 | 定义落核式与 D2 越沿式；无定理 |
| `ChanTest/Closeout2322Witnesses.lean` | `ChanTest.Closeout2322Witnesses.thm_returnUnderBudget_refuted_all_deadlines` | `:511` | 过冲轨道 `0, 3, 0, 3, ...` 对任意 `deadline` 证否 `ChanDyn.ReturnUnderBudgetStmt` | D2 落核式否定结果（票面误记在 `ChanDyn/Well.lean`） |
| `ChanTest/Closeout2322Witnesses.lean` | `ChanTest.Closeout2322Witnesses.thm_overshoot_satisfies_crossing` | `:542` | 同一过冲轨道对任意 `0 < deadline` 满足 `ChanDyn.BoundedCrossingReturn` | 与上一条构成同模型落核否、越沿真的对照 |
| `Chan/Audit/Math/Fm83Return.lean` | `Chan.Audit.Math.Fm83Return.b17_trendNeedNotReturn` | `:180` | 审计层重述的两中枢趋势背驰反模型 | 与 `wit_trend_refutes_divReturnsToCenterHyp` 同题 |

### 2.5 三种回拉命题的严格区分（第 6a 项）

1. **越沿式（无显式时间上界）**：`Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback`（及 `_raw`、`_budget`）与 `Chan.Hypotheses.DivReturnsToCenterHyp` 的后件。仅断言 `∃ t, onset < t ∧ (up => price t ≤ anchor.hi | down => anchor.lo ≤ price t)`，允许一步跳穿整个闭核，不给 `t` 的上界。**已为主干定理**。
2. **有时间上界的窗口内回到（分两层）**：
   - **有界窗口越沿式**（本稿 `crossing_in_quadratic_window`、`crossing_in_closed_window`）：在 `ExhaustionHyp` 与 `PullbackHyp` 下给出显式自然数上界 `M`（二次不等式根或闭式 `crossingWindowBound`），断言 `∃ t, onset < t ∧ t ≤ onset + 1 + M ∧` 越过或触及离开侧核沿。它可由 `ExhaustionHyp + PullbackHyp` 直接推出，且有 `M - 1` 步不越沿的紧度见证 `wit_quadratic_window_tight`。
   - **有界窗口落核式**（本稿 `core_hit_in_window_of_step_le_width`）：断言 `∃ t', onset < t' ∧ t' ≤ bound ∧ anchor.lo ≤ price t' ∧ price t' ≤ anchor.hi`。在仅带 `ExhaustionHyp + PullbackHyp`（乃至全部五项假设 `DynamicsHypBundle`）时**不成立**（见本稿 `wit_hypotheses_cross_without_core_hit`）；须额外附加「离开时刻在核外」与「窗口内单步步长不超过核宽 `anchor.hi - anchor.lo`」才能在同一个有界窗口 `(onset, bound]` 内成立。
3. **D2 落核式**：`ChanDyn.ReturnUnderBudgetStmt`（`ChanDyn/Thrust.lean:48`），在 `ChanDyn.ThrustModel` 上以 `WellInward`、`BudgetBound` 与核外出发推出 `ChanDyn.BoundedReturn`（离散样本落入闭核）。该命题已在主干被 `ChanTest.Closeout2322Witnesses.thm_returnUnderBudget_refuted_all_deadlines`（`:511`）对一切自然数期限证否，原因同样是无步长上界时会一步跳穿核。

### 2.6 第 8 项核对：B-17 声明评审进入条件（不裁，仅据实报告）

- 计划附录批次表第 7 批关于 B-17 的进入条件原话为：「纸面证明没有用 `divNow`、惯性、活性三个前件，开工前须先过声明评审决定三个前件的去留」。
- **核对结论：该 B-17 声明评审进入条件已满足。** 精确依据如下：
  1. **#2478 结论评论 `7446443031`**（2026-12-05）：经非作者独审核定，旧声明 `DivReturnsToCenterStmt` 中的活性、惯性、`divNow`、最近枢配准四项前件在逻辑上多余，仅推力衰竭与一致正回复两项必需。
  2. **#2484 结论评论 `7465016199` 与交付记录评论 `7466506911`**（2026-12-06）：三张经非作者独审合入主干的 PR 已落实裁定：PR #2537（`decl`，提交 `e1fa810862`）删除旧声明 `DivReturnsToCenterStmt` 并新增不带动力学前件的显式经验假设 `Chan.Hypotheses.DivReturnsToCenterHyp`、同步更新声明锁与台账 B-17；PR #2541（`proof`，提交 `f73957fa9f`）入库 `Chan/Proofs/DynamicsCrossing.lean`（五条充分条件定理）与 `ChanTest/DynamicsCrossingWitnesses.lean`（四个见证）；PR #2543（`decl`，提交 `26548e43b2`）将台账出处改指主干声明。
  3. **#2296 冻结收尾结论评论 `7488999637`**（2026-12-07）**与关票评论 `7500973454`**（2026-12-08）：第五节「十六个声明的使用条件」编号己 1 正式冻结 `Chan.Hypotheses.DivReturnsToCenterHyp` 并写明使用条件；第七节「封闸记录」确认覆盖含 #2537 在内的全部 197 个锁差键复核 `PASS`（基线 `dacdab9ead1f96e4abd55bf39a8cc9207fd17d37`）；#2296 已关闭。
- **附注（前置依赖票状态）**：本任务只读查得 FM-50（#2669）已 `closed`，FM-25（#2708）与 FM-41（#2718）目前仍 `open`。按 #2730 票面「依赖」节，本票起草以主干为基线先做，冻结待 #2718 关票后再行执行。

## 3. 新陈述清单（`Fm51Stmts.lean`，共 25 条定理 + 9 个辅助定义）

命名空间：`Chan.Proofs.HypothesesBasics`（文件 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm51/Fm51Stmts.lean`）。

### 3.1 写之前的实算与穷举结果摘要

脚本：`scripts/explore_fm51.py`（日志：`logs/explore_fm51.log`）与 `scripts/check_dep_closure.lean`（日志：`logs/dep_closure.log`）。

1. **`SymUnimodalBarGroupHyp` 与 `halfPeakArea` 穷举**：枚举长度 `0..6`、取值 `{-1, 0, 1, 2}` 的全部 `5461` 条列表。对称列表共 `169` 条，`169/169` 满足 `sum = 2 * halfPeakArea`，其中 `131` 条不满足非负或单峰（说明精确最小前提仅为 `heights = heights.reverse`，据此避免在陈述中写死前提）；最短非对称反例 `[ -1, 0 ]`（以及非负单调例 `[0, 1]`）；满足 `SymUnimodalBarGroupHyp` 的 `38` 条列表在正缩放 `a = 3/2` 下 `38/38` 保持并满足 `halfPeakArea (map (a * ·)) = a * halfPeakArea`。
2. **显式二次截止时刻与闭式上界 `crossingWindowBound`**：对 `384` 组 `(dist0, vel0, B, gamma)` 组合实算，`384/384` 均满足 `dist0 + M * (vel0 + B) - gamma * M * (M + 1) / 2 ≤ 0`；并验证紧度轨道 `0, 1, 1, 0, -2` 在 `M = 2` 处二次式恰为 `0`、`t = 1, 2` 均 `> 0`、`t = 3 = 0 + 1 + 2` 首次触沿。
3. **线性回复反例实算**：`x(t) = (1/2)^t`、核 `[-1, 0]`、`restore(p) = -p`，前 10 项残余推力均为 `(3/4) * (1/2)^t > 0`，和为 `3069/2048 ≤ 3/2`，且 `x(9) = 1/512 > 0`。
4. **正仿射等变实算**：在 `a ∈ {1/2, 3}` 与 `b = 7/3` 上验证二阶差分缩放因子为 `a`、`b` 消去；在 `a ∈ {-1, 0}` 上验证负系数破坏正缩放等变。
5. **依赖闭包实算**：内核脚本 `check_dep_closure.lean` 实测九个命名假设均为非 `axiom`，包内常量依赖数分别为 `61, 1, 7, 4, 4, 0, 73, 19, 12`，零依赖结论谓词模块。

### 3.2 25 条新陈述逐条表（含完整签名、票面对应与前提实例）

| # | 声明名 | 票面对应 | 完整签名 | 前提可满足性实例（`Fm51Witnesses.lean`） |
|---:|---|---|---|---|
| 1 | `exists_efficient_nonIdentical_market_for_path` | 第 2 项 | `(x : InfPath ℚ) : ∃ m : TaggedMarket, tradePrice m = x ∧ EfficientPriceMarket m lastTradeValue ∧ NonIdenticalTrading m` | 无额外前提（具体实例见 `wit_stmts_premises_part1`） |
| 2 | `exists_inefficient_identical_market_for_path` | 第 2 项 | `(x : InfPath ℚ) : ∃ (m : TaggedMarket) (value : List (List OrderEvent) → ℚ), tradePrice m = x ∧ ¬ EfficientPriceMarket m value ∧ ¬ NonIdenticalTrading m` | 无额外前提（具体违反见 `wit_efficientPriceMarket_violated`、`w28b`） |
| 3 | `path_prop_iff_of_efficient_nonIdentical` | 第 2 项 | `(P : InfPath ℚ → Prop) : (∀ (m : TaggedMarket) (value : List (List OrderEvent) → ℚ), EfficientPriceMarket m value → NonIdenticalTrading m → P (tradePrice m)) ↔ (∀ x : InfPath ℚ, P x)` | 无额外前提 |
| 4 | `path_prop_iff_of_fixed_lastTradeValue_nonIdentical` | 第 2 项 | `(P : InfPath ℚ → Prop) : (∀ m : TaggedMarket, EfficientPriceMarket m lastTradeValue → NonIdenticalTrading m → P (tradePrice m)) ↔ (∀ x : InfPath ℚ, P x)` | 无额外前提 |
| 5 | `nonIdenticalTrading_constrains_no_path` | 第 2 项 | `(P : InfPath ℚ → Prop) : (∀ m : TaggedMarket, NonIdenticalTrading m → P (tradePrice m)) ↔ (∀ x : InfPath ℚ, P x)` | 无额外前提 |
| 6 | `livenessHyp_posAffine_iff` | 第 7 项（门 14 正仿射） | `(rule rule' : BlockRule.{0}) (readStage : StageReader ℚ rule) (readStage' : StageReader ℚ rule') (depth bound : ℕ) (x : InfPath ℚ) (a b : ℚ) (ha : 0 < a) (hsteps : ∀ t src d, (∃ s ∈ (readStage' depth (prefixOf (fun i => a * x i + b) (t + 1))).val.steps, s.source = src ∧ s.dir = d) ↔ (∃ s ∈ (readStage depth (prefixOf x (t + 1))).val.steps, s.source = src ∧ s.dir = d)) : LivenessHyp rule' readStage' depth bound (fun i => a * x i + b) ↔ LivenessHyp rule readStage depth bound x` | `wit_stmts_premises_part1`（`a = 2, b = 3`, `layer0OnlyReader`, `altPath`） |
| 7 | `inertiaHyp_posAffine_iff` | 第 7 项（门 14 正仿射） | `(x : InfPath ℚ) (cap a b : ℚ) (ha : 0 < a) : InertiaHyp (fun t => a * x t + b) (a * cap) ↔ InertiaHyp x cap` | `wit_stmts_premises_part1`（`0 < 2`） |
| 8 | `exhaustionHyp_posScale_iff` | 第 7 项（门 14 正仿射） | `(thrust : InfPath ℚ) (side : Dir) (onset : ℕ) (budget a : ℚ) (ha : 0 < a) : ExhaustionHyp (fun t => a * thrust t) side onset (a * budget) ↔ ExhaustionHyp thrust side onset budget` | `wit_stmts_premises_part1`（`0 < 2`） |
| 9 | `exhaustionHyp_residual_posAffine_iff` | 第 7 项（门 14 正仿射） | `(price : InfPath ℚ) (restore : ℚ → ℚ) (side : Dir) (onset : ℕ) (budget a b : ℚ) (ha : 0 < a) : ExhaustionHyp (crossingResidual (fun t => a * price t + b) (mapRestoreAffine a b restore)) side onset (a * budget) ↔ ExhaustionHyp (crossingResidual price restore) side onset budget` | `wit_stmts_premises_part1`（`0 < 2`） |
| 10 | `pullbackHyp_posAffine_iff` | 第 7 项（门 14 正仿射） | `(zone : Bar ℚ) (restore : ℚ → ℚ) (strength a b : ℚ) (ha : 0 < a) : PullbackHyp (mapBarAffine a b ha zone) (mapRestoreAffine a b restore) (a * strength) ↔ PullbackHyp zone restore strength` | `wit_stmts_premises_part1`（`0 < 2`） |
| 11 | `linearPullbackHyp_posAffine_iff` | 第 7 项（门 14 正仿射） | `(zone : Bar ℚ) (restore : ℚ → ℚ) (κ slack a b : ℚ) (ha : 0 < a) : LinearPullbackHyp (mapBarAffine a b ha zone) (mapRestoreAffine a b restore) κ (a * slack) ↔ LinearPullbackHyp zone restore κ slack` | `wit_stmts_premises_part1`（`0 < 2`） |
| 12 | `symUnimodalBarGroupHyp_posScale_iff` | 第 7 项（门 14 正仿射） | `(heights : List ℚ) (a : ℚ) (ha : 0 < a) : SymUnimodalBarGroupHyp (heights.map (a * ·)) ↔ SymUnimodalBarGroupHyp heights` | `wit_stmts_premises_part1`（`0 < 2`） |
| 13 | `halfPeakArea_scale` | 第 7 项（辅助等变） | `(heights : List ℚ) (a : ℚ) : halfPeakArea (heights.map (a * ·)) = a * halfPeakArea heights` | 无额外前提 |
| 14 | `sum_eq_two_mul_halfPeakArea_of_reverse` | 第 1/7 项（柱组性质） | `(heights : List ℚ) (hsym : heights = heights.reverse) : heights.sum = 2 * halfPeakArea heights` | `wit_stmts_premises_part1`（`[1, 2, 1]`）；去对称反例见 `wit_halfPeakArea_nonsym_counterexample` |
| 15 | `divReturnsToCenterHyp_posAffine_iff` | 第 7 项（门 14 正仿射） | `(s s' : DynamicsInputs) (q q' : History ℚ → Decomposition ℚ → Dir → Prop) (a b : ℚ) (ha : 0 < a) (hprice : ...) (honset : ...) (hside : ...) (hanchor : ...) (hq : ...) (hreg : ...) : DivReturnsToCenterHyp s' q' ↔ DivReturnsToCenterHyp s q` | `wit_stmts_premises_part1`（`a = 2, b = 3`, `consolActiveAgreement`, `scaledActiveAgreement`） |
| 16 | `tradePrice_mapMarketAffine` | 第 7 项（辅助等变） | `(m : TaggedMarket) (a b : ℚ) (t : ℕ) : tradePrice (mapMarketAffine a b m) t = a * tradePrice m t + b` | 无额外前提 |
| 17 | `efficientPriceMarket_posAffine_iff` | 第 7 项（门 14 正仿射） | `(m : TaggedMarket) (value value' : List (List OrderEvent) → ℚ) (a b : ℚ) (ha : 0 < a) (hval : ∀ t, value' (prefixOf (mapMarketAffine a b m).tape (t + 1)) = a * value (prefixOf m.tape (t + 1)) + b) : EfficientPriceMarket (mapMarketAffine a b m) value' ↔ EfficientPriceMarket m value` | `wit_stmts_premises_part1`（`a = 2, b = 3`, `asyncTwoPartyMarket`, `value = 11`, `value' = 25`） |
| 18 | `nonIdenticalTrading_mapMarketAffine_iff` | 第 7 项（门 14 正仿射） | `(m : TaggedMarket) (a b : ℚ) : NonIdenticalTrading (mapMarketAffine a b m) ↔ NonIdenticalTrading m` | 无额外前提 |
| 19 | `crossing_in_quadratic_window` | 第 6a 项（有界窗口越沿） | `(price : InfPath ℚ) (onset : ℕ) (side : Dir) (anchor : Bar ℚ) (restore : ℚ → ℚ) (budget strength : ℚ) (M : ℕ) (he : ExhaustionHyp (crossingResidual price restore) side onset budget) (hp : PullbackHyp anchor restore strength) (hquad : directedEdgeDist price onset side anchor + M * (directedOnsetVel price onset side + budget) - strength * (M * (M + 1)) / 2 ≤ 0) : ∃ t, onset < t ∧ t ≤ onset + 1 + M ∧ (up => price t ≤ anchor.hi \| down => anchor.lo ≤ price t)` | `wit_quadratic_window_tight`（同时证 `M = 2` 紧度） |
| 20 | `crossingWindowBound_satisfies_quadratic` | 第 6a 项（闭式界） | `(dist0 vel0 budget strength : ℚ) (hs : 0 < strength) : let M := crossingWindowBound dist0 vel0 budget strength; dist0 + M * (vel0 + budget) - strength * (M * (M + 1)) / 2 ≤ 0` | `wit_quadratic_window_tight`（`0 < 1`） |
| 21 | `crossing_in_closed_window` | 第 6a 项（有界窗口越沿） | `(s : DynamicsInputs) (budget : ℚ) (he : ExhaustionHyp s.residual s.side s.onset budget) (hp : PullbackHyp s.anchor s.restore s.minRestoringForce) : let M := crossingWindowBound ...; ∃ t, s.onset < t ∧ t ≤ s.onset + 1 + M ∧ ...` | `wit_dynamicsHypBundle_sat`（`consolActiveAgreement`, `budget = 1`） |
| 22 | `core_hit_in_window_of_step_le_width` | 第 6a 项（带步长界落核） | `(price : InfPath ℚ) (onset bound : ℕ) (side : Dir) (anchor : Bar ℚ) (hout : ...) (hcross : ∃ t, onset < t ∧ t ≤ bound ∧ ...) (hstep : ∀ k, onset ≤ k → k < bound → \|price (k + 1) - price k\| ≤ anchor.hi - anchor.lo) : ∃ t', onset < t' ∧ t' ≤ bound ∧ anchor.lo ≤ price t' ∧ price t' ≤ anchor.hi` | `wit_stmts_premises_part2`（`gentleReturnPath`）；去步长反例见 `wit_hypotheses_cross_without_core_hit` |
| 23 | `adversarial_extension_avoids_crossing` | 第 6b 项（对抗延拓） | `(h : History ℚ) (onset : ℕ) (hlen : h.length = onset + 1) (anchor : Bar ℚ) (side : Dir) : ∃ (x : InfPath ℚ) (cap : ℚ), prefixOf x (onset + 1) = h ∧ InertiaHyp x cap ∧ ∀ t, onset < t → (up => anchor.hi < x t \| down => x t < anchor.lo)` | `wit_stmts_premises_part2`（`[6, 7]`, `onset = 1`） |
| 24 | `adversarial_extension_refutes_divReturnsToCenterHyp` | 第 6b 项（对抗延拓） | `(s : DynamicsInputs) (divNow : History ℚ → Decomposition ℚ → Dir → Prop) (hdiv : ...) (hreg : ...) : ∃ (x : InfPath ℚ) (cap : ℚ), prefixOf x (s.onset + 1) = prefixOf s.price (s.onset + 1) ∧ InertiaHyp x cap ∧ ¬ DivReturnsToCenterHyp { s with price := x, accelerationCap := cap } divNow` | `wit_stmts_premises_part2`（`consolActiveAgreement`, `signalC`） |
| 25 | `adversarial_extension_fixed_inertia` | 第 6b 项（固定惯性对抗延拓） | `(x0 : InfPath ℚ) (onset : ℕ) (honset : 1 ≤ onset) (anchor : Bar ℚ) (side : Dir) (cap : ℚ) (hcap : 0 ≤ cap) (hpre : ...) (hout : ...) : ∃ x : InfPath ℚ, prefixOf x (onset + 1) = prefixOf x0 (onset + 1) ∧ InertiaHyp x cap ∧ ∀ t, onset < t → ...` | `wit_stmts_premises_part2`（`outwardLinePath`, `cap = 0`）；去初速反例见 `wit_fixed_inertia_needs_outward_velocity` |

## 4. 见证与反例清单（`Fm51Witnesses.lean`，共 20 条定理 + 19 个辅助定义）

命名空间：`ChanTest.HypothesesWitnesses`（文件 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm51/Fm51Witnesses.lean`）。全部 20 条定理通过 `-DwarningAsError=true` 编译且 `#print axioms` 均仅依赖 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`、零 `ChanDyn` 导入。

| # | 定理名 | 票面对应 | 证明内容摘要 |
|---:|---|---|---|
| 1 | `wit_nonIdenticalTrading_sat` | 第 1、7 项 | `NonIdenticalTrading` 满足见证（`asyncTwoPartyMarket`） |
| 2 | `wit_inertiaHyp_violated` | 第 1、7 项 | `InertiaHyp` 违反见证（`t^2` 违 `cap = 1`，`t^3` 违任意 `cap`） |
| 3 | `wit_symUnimodalBarGroupHyp_violated_and_odd_sat` | 第 1、7 项 | `SymUnimodalBarGroupHyp` 四子句逐条违反（`[]`、`[1,2]`、`[-1]`、`[2,1,2]`）及奇长 `[1,2,1]` 满足见证 |
| 4 | `wit_efficientPriceMarket_violated` | 第 1、7 项 | `EfficientPriceMarket` 违反见证（估值恒 `0` 与 `asyncTwoPartyMarket`） |
| 5 | `wit_linearPullbackHyp_violated_all_params` | 第 1、7 项 | `LinearPullbackHyp` 全参数违反见证（零回复场对任意 `κ, slack` 均不成立） |
| 6 | `wit_dynamicsHypBundle_sat` | 第 1、7 项 | 五项假设打包结构 `DynamicsHypBundle consolActiveAgreement [1, 2, 1]` 联合满足见证 |
| 7 | `wit_drop_exhaustion_counterexample` | 第 5、7 项 | 越沿定理去 `ExhaustionHyp` 反例（保留全部其余假设与背驰配准，显式证 `∀ b, ¬ ExhaustionHyp` 且永不越沿） |
| 8 | `wit_drop_pullback_zero_field` | 第 5、7 项 | `crossing_of_exhaustion_pullback_raw` 去 `PullbackHyp` 零回复场反例（`price t = 6 + t`、`budget = 0`） |
| 9 | `wit_drop_pullback_full_model` | 第 5、7 项 | 越沿定理去 `PullbackHyp` 完整反模型（`noPullMarket`，保留背驰、配准、活性、惯性、预算 `1` 衰竭、柱组，而 `∀ c, ¬ PullbackHyp` 且永不越沿） |
| 10 | `wit_linear_pullback_insufficient_for_crossing` | 第 5、7 项 | `LinearPullbackHyp` 不能替代 `PullbackHyp` 反例（`x(t) = (1/2)^t`，满足线性回复、惯性、预算 `3/2` 衰竭而永不越沿） |
| 11 | `wit_drop_divNow_separates_divReturnsToCenterHyp` | 第 5、7 项 | 去掉背驰前提（换恒真）与具名判据 `downOnlySignalC` 在 `consolNoBudget` 上分离 `DivReturnsToCenterHyp` |
| 12 | `wit_boundedTerm_drop_liveness` | 第 5、7 项 | `DivergenceLimitsBoundedTerm` 条件定理去 `LivenessHyp` 反例（保留 `StepsMonotone` 与 `CarryCapBridge`） |
| 13 | `wit_boundedTerm_drop_stepsMonotone` | 第 5、7 项 | `DivergenceLimitsBoundedTerm` 条件定理去 `StepsMonotone` 反例（`latestOnlyReader`，保留 `LivenessHyp` 与 `CarryCapBridge`） |
| 14 | `wit_boundedTerm_drop_carryCapBridge` | 第 5、7 项 | `DivergenceLimitsBoundedTerm` 条件定理去 `CarryCapBridge` 反例（保留 `LivenessHyp` 与 `StepsMonotone`） |
| 15 | `wit_quadratic_window_tight` | 第 6a 项 | 二次截止时刻紧度见证（`M = 2` 取等，`t = 1, 2` 未越沿，恰好 `t = 3` 首次触沿，再少一步不行） |
| 16 | `wit_hypotheses_cross_without_core_hit` | 第 6a 项 | `Chan.Hypotheses` 接口下五假设全真且 `t = 9` 越沿而对一切 `t > 8` 永不落闭核 `[3, 5]`（同时反驳去步长界落核） |
| 17 | `wit_fixed_inertia_needs_outward_velocity` | 第 6b 项 | 固定惯性帽对抗延拓去外向初速条件反例（`cap = 0`、前缀 `[2, 1]` 必得 `x 2 ≤ 0`） |
| 18 | `wit_halfPeakArea_nonsym_counterexample` | 第 7 项 | `sum_eq_two_mul_halfPeakArea_of_reverse` 去对称性前提反例（`[0, 1]`） |
| 19 | `wit_stmts_premises_part1` | 全陈述前提 | 第 2 项具体实现与常值估值不可达对照；第 7 项各正仿射等变陈述的前提可满足性实例 |
| 20 | `wit_stmts_premises_part2` | 全陈述前提 | 第 6a 项步长界落核与第 6b 项三条对抗延拓陈述的前提可满足性实例 |

## 5. 形状未定的项与缺失清单

- **第 3 项：惯性下的三条界（常数 133 与 161）**
  - **检索范围**：按任务书检索了共享检出与主干的 `analysis/`、`docs/`、`.chanlun/`、`#2322` 全部评论，以及 `2322-RULINGS.md`、`2322-COLLISION-REPORT.md`、`pack/fm10e/`、`#2293`、`#2296`、`#2478`、`#2484` 全部评论。`analysis/`/`docs/`/`.chanlun/` 内的 `133`/`161` 命中均为回测收益、强平次数、测试计数或代码行号，与 M19a 惯性界无关；`#2322` 评论中 `133`/`161` 零命中。
  - **缺什么**：
    1. 动力学复核线程中「惯性下的三条界」的原始数学表述（输入变量、三条不等式的精确左右端及与 `Chan.Hypotheses.InertiaHyp` 的接口对应）；
    2. 常数 `133` 与 `161` 的原始出处、精确推导公式（如是否来自某组 EMA/MACD 参数或实测数据）及有理数精确形式；
    3. 本机规划稿 `/home/workspace/fm/FM-MASTER-PLAN-v2.md`（M19a 卡片）及对应前序动力学复核线程记录中关于这三条界的原文摘录。
  - **处置**：未自编常数或冒充陈述，保持为「形状未定」，留待主控调取前序动力学复核线程原文后再补入陈述。

## 6. 观察

1. **票面文件指向勘误**：#2730 票面第 6 项括号记「主干 `ChanDyn/Well.lean` 的 `thm_returnUnderBudget_refuted_all_deadlines`」。实际核对主干 `2663371682`：`ChanDyn/Well.lean` 只有模型与谓词定义、零定理；`ReturnUnderBudgetStmt` 定义在 `ChanDyn/Thrust.lean:48`；否定定理实际全限定名为 `ChanTest.Closeout2322Witnesses.thm_returnUnderBudget_refuted_all_deadlines`（`formal_math/ChanTest/Closeout2322Witnesses.lean:511`）。
2. **`DynamicsCrossing.lean` 与裁定 7.2 节的口径差**：主干 `DynamicsCrossing.lean` 的五条定理仅证存在性越沿，未证 #2322 裁定 7.2 节以二次不等式确定的显式截止时刻 `a + M`。本稿不重写存在性越沿，而是把显式二次截止时刻与闭式上界 `crossingWindowBound` 作为第 6a 项新陈述补齐，并附紧度见证 `wit_quadratic_window_tight`。
3. **剔除死前提的实算修正**：
   - 穷举发现 `heights.sum = 2 * halfPeakArea heights` 仅需对称性 `heights = heights.reverse`，不需非空、非负或单峰；陈述 `sum_eq_two_mul_halfPeakArea_of_reverse` 按最紧前提书写。
   - 推演发现固定惯性帽对抗延拓用常速延拓即可使续段二阶差分恒为 `0`，因此前提放宽为 `0 ≤ cap`（而非 `0 < cap`），同时证明外向初速条件不可省（反例 `wit_fixed_inertia_needs_outward_velocity`）。
4. **对抗延拓陈述的口径边界**：因未见 M19a 卡片原文对「对抗延拓定理」的唯一签名，本稿在 `Fm51Stmts.lean` 给出三层递进陈述（任意前缀避越沿、在线背驰前提否证 `DivReturnsToCenterHyp`、固定惯性帽 `0 ≤ cap` 避越沿），均对齐主干 `Chan.Hypotheses` 现行类型，供反例先行阶段审定是否契合卡片原意。
5. **门禁 14 机检覆盖缺口**：当前七步门禁对门禁 14 仅机检「非 `axiom`」与模块级/锁边界导入隔离，缺结论谓词清单与闭包常量级机检；本任务在 `scripts/check_dep_closure.lean` 给出了当前主干上的实算证据，机检建设属 #2598 范围。
6. **去背驰前提对 `divReturnsToCenterHyp_of_exists_exhaustion_pullback` 的性质**：该条件定理对任意 `q` 成立（包含恒真判据），本身不依赖背驰前提，因此不存在「去掉 `q` 后定理失效」的反例；这是 #2478/#2484 把 B-17 改述为经验假设 `DivReturnsToCenterHyp` 的根因。

## 7. 交付文件 SHA-256 与产物清单

- `Fm51Stmts.lean`：`37d4c5818d03df0207314381a80d858802bed870632326571c26abaed0948e16`
- `Fm51Witnesses.lean`：`b582c9ae8777bcbc0ef5517ed65e4164b4a39d72e37db1f5a7cbfdd11d7548d9`
- 辅助脚本与日志（均位于 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm51/`）：
  - `scripts/setup_workdir.sh`：稀疏克隆与只读金源挂载脚本
  - `scripts/check_dep_closure.lean`、`logs/dep_closure.log`：九个命名假设内核依赖闭包实算
  - `scripts/explore_fm51.py`、`logs/explore_fm51.log`：小模型实算与穷举核验
  - `scripts/verify_deliverables.sh`、`logs/verify_deliverables.log`：两份 Lean 文件严格类型检查、禁用构造扫描、主干重名核查、公理检查与 SHA-256 校验
  - `logs/issue-{2730,2322,2669,2484,2296,2478}-*.txt`、`logs/2322-RULINGS.md`、`logs/2322-COLLISION-REPORT.md`、`logs/fm10e-*.md`：只读核对归档
