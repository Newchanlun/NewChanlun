# 票 #2322（FM-10e 声明包丙：M16 至 M19a 与 M19b）收口盘点报告

## 0. 盘点基线与引用实核

- 盘点执行人：`gemini-4-neon`
- 盘点对象：`Newchanlun/NewChanlun#2322`（`[task] FM-10e 声明包丙：M16、M17、M18、M19a 盲写对撞与 M19b 模型类签名`，当前状态 `OPEN`，标签 `wayfinder:task`）
- 任务目录：`/Volumes/AgentStorage/fm/tmp/fm-close-2322/`
- 基线主干提交：`origin/main` @ `55337a31d0c7a8e8c32a77a78b2c1ce4126cf8df`（经 `git rev-parse origin/main` 与 `git ls-remote origin main` 实核一致）
- 只读约束遵守情况：未触碰旧目录 `formal/`；未写入只读 Mathlib 缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`、主检出 `/Users/silencehan/Projects/NewChanlun`、冻结控制器 `/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix` 及生产引擎 `rust/`。

### 0.1 交付引用可达性实核表

所有引用均经 `git ls-remote origin` 与本地对象库 `git cat-file -t` 实核可达：

| 角色 | 远端引用 | 实核完整 40 位 SHA | 备注 |
|---|---|---|---|
| 当前主干基线 | `refs/heads/main` | `55337a31d0c7a8e8c32a77a78b2c1ce4126cf8df` | 含 #2451/#2455/#2457 及 #2474 至 #2549 后续改动 |
| 计划过程证据 | `refs/heads/evidence/2310-fm09-register` | `4b75e60e9ef92b78460a4bf017f7f9b43a0c7b9c` | 仅用于核对模块编号与 3.4 协议，不作权威引用 |
| 零泄题引文包 | `refs/heads/pack/fm10e` | `3c1fd5e022a34bfd9683e28a86569ad81f0b6cfa` | 8 文件；`citations.jsonl` 实有 `tier 1 = 73`，`tier 2 = 8`（共 81 条）；提交说明笔误写为 72 条 |
| 盲写甲方（Opus） | `refs/heads/blind/fm10e-opus` | `d722b1703fecbdcd23458f671b6831f470049904` | 相对 `8c5ad6a215` 新增 13 文件 |
| 盲写乙方（Astra） | `refs/heads/blind/fm10e-astra` | `b2bfc504fcb2a6a29c664f46c8e3f89abce65c06` | 相对 `8c5ad6a215` 新增 13 文件 |
| 第三方对撞报告 | `refs/heads/evidence/2322-fm10e-collision` | `669f65cdb3d61e53528b421d6375777b6e68db5a` | `COLLISION-REPORT.md`（536 行，覆盖 13 文件 81 定义） |
| 分离见证定理 | `refs/heads/audit/fm10e-collision` | `02d6a4de7dcb4dc4acbb4dba5ac3895854dc5fc5` | `Chan/Audit/Separation/Fm10eSeparation.lean`（18 条 `sep_*` 定理） |
| Fable 八轴裁定 | `refs/heads/evidence/2322-fable-rulings` | `2f8a1ea197ff2678f8189acb8529e572ebd4a77c` | `RULINGS.md`（639 行，裁定 `U-1` 至 `U-8` 与 M15/M17 契约） |
| 融合声明初稿（R1 前） | 历史提交（不在分支头） | `5b2096644460720c6106333a6d2f1096cb88984b` | 基线 `8c5ad6a215`，13 文件 148 公开声明 |
| 融合声明终稿（R2 PASS） | `refs/heads/decl/fm10e-dyn` | `d2d2fad1d01e67ed199ce3ae0590e4705145f8f0` | 基线 `dd0266900f`，13 文件 158 公开声明 |

---

## 1. 验收对照表（M16 至 M19a 与 M19b）

范围说明：接口约束页 `pack/fm10e/04-interface-constraints.md` 在 13 个目标文件中点名要求了 81 个公开定义。对撞报告 `COLLISION-REPORT.md` 对这 81 对定义逐对给出分类：`EQUIV` 31 对、`SEPARATED` 43 对、`UNDECIDED` 7 对，合计 81 对（另附 FM-42 外部候选对照轴 `U-8`）。81 个点名定义对中，没有无结论的定义对。

需如实注记两项范围事实：
1. 甲乙两稿在 81 个点名公开定义之外，各自引入的辅助类型或助手函数（例如甲方的 `EmaSeed`、`ForceRecipe`、`DivReturnsToCenterStmt`、`WellInward`，乙方的 `ImpulseLeg`、`ImpulseWindow`、`DivFrame`、`DynamicsInputs`）在对撞报告中随所属点名定义一并评述并按模块融合，未单独编入 81 行矩阵；
2. 分离见证的形式化覆盖并不等于 43 个 `SEPARATED` 加 7 个 `UNDECIDED` 逐条入内核：`audit/fm10e-collision` 的 `Chan/Audit/Separation/Fm10eSeparation.lean` 收录了 18 条 `sep_*` 内核分离定理（覆盖 `W1, W2, W4, W5, W6, W7, W9a/W9b, W11a/W11b, W13a/W13b, W14, W15, W16, W19, W25, W27, W28b, W29/W32, W34/W35`），其余 16 组见证（`W3, W8, W10, W12, W17, W18a/W18b, W20, W21, W22, W23, W24, W26, W28a, W30, W31, W33`）在对撞报告中做了精确有理纸面验算，未收入 `Fm10eSeparation.lean`，没有对应的盲写双稿内核分离定理（其中部分在仓外 `Fm10eRegression.lean` 对融合稿做了回归）。另外 31 个 `EQUIV` 对未在 `Chan/Proofs/` 产出双稿等价的 Lean 证明定理。

### 1.1 模块汇总计数（81 个点名公开定义）

| 模块 | 文件数 | 点名定义数 | `EQUIV` | `SEPARATED` | `UNDECIDED` | 对应裁定轴 | 对应 `Fm10eSeparation.lean` 定理数 |
|---|---:|---:|---:|---:|---:|---|---:|
| M16a | 3 | 20 | 13 | 6 | 1 | `U-1` | 4 |
| M16b | 1 | 5 | 0 | 5 | 0 | `U-8`（外部候选对照） | 3 |
| M16c | 2 | 12 | 6 | 6 | 0 | 无 | 1 |
| M17 | 1 | 11 | 2 | 6 | 3 | `U-2`, `U-3`, `U-4` | 4 |
| M18 | 1 | 8 | 3 | 4 | 1 | `U-5` | 1 |
| M19a | 1 | 11 | 2 | 7 | 2 | `U-6`, `U-7` | 3 |
| M19b | 4 | 14 | 5 | 9 | 0 | 无（`U-7` 连带） | 2 |
| 合计 | 13 | 81 | 31 | 43 | 7 | `U-1` 至 `U-8` | 18 |

### 1.2 逐模块、逐定义对验收对照表（81 对）

下表「分离见证与定理」栏标注对撞报告见证编号 `W*` 及 `audit/fm10e-collision` 中 `formal_math/Chan/Audit/Separation/Fm10eSeparation.lean` 的定理名与行号；标「仅对撞报告纸面见证」表示该见证未入 `Fm10eSeparation.lean`。

| 模块 | 文件 | 定义名（甲乙同名对） | 对撞结论 | 分离见证与定理（交付分支） | 裁定与融合稿 `decl/fm10e-dyn`（`d2d2fad1d0`）处置 |
|---|---|---|---|---|---|
| M16a | `Chan/Proxy/Ema.lean` | `EmaParams` | `SEPARATED` | `W1`；`Fm10eSeparation.lean:2589` `sep_ema_explicit_seed` | 以乙 `alpha ∈ (0,1]` 为骨，合甲显式播种，拆三构造子 `EmaSeed`（`firstValue`/`atZero`/`priorState`） |
| M16a | `Chan/Proxy/Ema.lean` | `emaSeq` | `SEPARATED` | `W1`；`Fm10eSeparation.lean:2589` `sep_ema_explicit_seed` | 经 `EmaParams.init` 区分三种播种语义 |
| M16a | `Chan/Proxy/Ema.lean` | `smaSeq` | `EQUIV` | 无 | 取乙 `ℕ+` 防零周期版 |
| M16a | `Chan/Proxy/Ema.lean` | `emaDecay` | `EQUIV` | 无 | 取乙 `ℕ+` 版 `((N:ℚ)-1)/((N:ℚ)+1)` |
| M16a | `Chan/Proxy/Ema.lean` | `ZeroAxisBoundData` | `SEPARATED` | `W2`；`Fm10eSeparation.lean:2604` `sep_zero_axis_explicit_seed` | 保留乙自动紧界 `delta`/`difWithinBound`，并入甲外给带距与显式播种 `SeedWithinDelta`/`difWithinSeedBound` |
| M16a | `Chan/Proxy/Macd.lean` | `MacdParams` | `SEPARATED` | `W3`；仅对撞报告纸面见证 | 取乙三个 `ℕ+` 周期，补入独立 `fastSeed`/`slowSeed`/`sigSeed` 与 `MacdParams.firstValue` |
| M16a | `Chan/Proxy/Macd.lean` | `MacdPoint` | `EQUIV` | 无 | 三字段 `dif`/`dea`/`hist`，修正甲注释中核常数 56 与无系数版 28 的区分 |
| M16a | `Chan/Proxy/Macd.lean` | `macdSeq` | `SEPARATED` | `W3`；仅对撞报告纸面见证 | 支持三线独立播种 |
| M16a | `Chan/Proxy/Macd.lean` | `signedSum` | `EQUIV` | 无 | 逐位等价，采纳融合实现 |
| M16a | `Chan/Proxy/Macd.lean` | `posSum` | `EQUIV` | 无 | 逐位等价，采纳融合实现 |
| M16a | `Chan/Proxy/Macd.lean` | `negSum` | `EQUIV` | 无 | 逐位等价，采纳融合实现 |
| M16a | `Chan/Proxy/Macd.lean` | `absSum` | `EQUIV` | 无 | 逐位等价，采纳融合实现 |
| M16a | `Chan/Proxy/Macd.lean` | `posVar` | `EQUIV` | 无 | 逐位等价，采纳融合实现 |
| M16a | `Chan/Proxy/Macd.lean` | `negVar` | `EQUIV` | 无 | 逐位等价，采纳乙 `posVar (fun t => -x t)` |
| M16a | `Chan/Proxy/Macd.lean` | `totalVar` | `EQUIV` | 无 | 逐位等价，采纳乙 `posVar + negVar` |
| M16a | `Chan/Proxy/Macd.lean` | `endpointDiff` | `SEPARATED` | `W4`；`Fm10eSeparation.lean:2615` `sep_endpoint_diff_reversed` | 采纳乙反向窗 `e < s` 归零，保 `posVar - negVar = endpointDiff` |
| M16a | `Chan/Proxy/MaArea.lean` | `maSignedArea` | `EQUIV` | 无 | 逐位等价，采纳融合实现 |
| M16a | `Chan/Proxy/MaArea.lean` | `maPosArea` | `EQUIV` | 无 | 逐位等价，采纳融合实现 |
| M16a | `Chan/Proxy/MaArea.lean` | `maNegArea` | `EQUIV` | 无 | 逐位等价，采纳融合实现 |
| M16a | `Chan/Proxy/MaArea.lean` | `maAvgForce` | `UNDECIDED` | `W5`；`Fm10eSeparation.lean:2623` `sep_ma_avg_force_sign` | 裁定 `U-1` 选项 B：无向绝对面积除以时长并强制 `s ≤ e`；并列保留 `maSignedAvgForce` 并新增 `MaSameSide` |
| M16b | `Chan/Defs/Dynamics/StructImpulse.lean` | `segSlope` | `SEPARATED` | `W6`；`Fm10eSeparation.lean:2640` `sep_seg_slope_endpoints` | 采纳乙 `DirectedEndpoints` 真实出入价与 `first < last` 防除零 |
| M16b | `Chan/Defs/Dynamics/StructImpulse.lean` | `impulseIn` | `SEPARATED` | `W6, W7`；`Fm10eSeparation.lean:2664` `sep_impulse_down_orientation` | 采纳乙 `side : Dir` 定向与 `ImpulseWindow` 连续交替链 |
| M16b | `Chan/Defs/Dynamics/StructImpulse.lean` | `impulsePre` | `SEPARATED` | `W6, W7`；`Fm10eSeparation.lean:2664` `sep_impulse_down_orientation` | 采纳乙 `side : Dir` 定向与 `prev.followedBy w.first` 相邻约束 |
| M16b | `Chan/Defs/Dynamics/StructImpulse.lean` | `impulseZero` | `SEPARATED` | `W6, W7`（`sep_impulse_down_orientation`）；`W8` 仅对撞报告纸面见证 | 采纳乙定向并补回甲显式基准速度参数 `v0 : ℚ` |
| M16b | `Chan/Defs/Dynamics/StructImpulse.lean` | `impulseFromRest` | `SEPARATED` | `W7`（`Fm10eSeparation.lean:2664` `sep_impulse_down_orientation`）；外部候选 `W9a, W9b`（`Fm10eSeparation.lean:2707` `sep_impulse_vs_first_breakout`） | 裁定 `U-8`：冻结期零默认值，返回 `RestImpulseReadings` 同时给末态速度与正变差；注明 FM-42 主攻口径非默认值 |
| M16c | `Chan/Defs/Dynamics/Potential.lean` | `ForceWindow` | `SEPARATED` | `W10`；仅对撞报告纸面见证 | 采纳乙 `ordered` 不变式，将 `anchor` 扩为 `Option (Span × Bar ℚ)` 同时保留覆盖跨度与核区间 |
| M16c | `Chan/Defs/Dynamics/Potential.lean` | `CausalPotential` | `EQUIV` | 无 | 采纳乙结构化因果前缀 `List ℚ → ℚ → ℚ`，不强加平移不变性 |
| M16c | `Chan/Defs/Dynamics/Potential.lean` | `PosHomogeneous` | `EQUIV` | 无 | 采纳乙前缀正齐次谓词 |
| M16c | `Chan/Defs/Dynamics/Potential.lean` | `MirrorAntiSym` | `EQUIV` | 无 | 采纳乙前缀镜像反号谓词 |
| M16c | `Chan/Defs/Dynamics/ForceSpec.lean` | `ReadingKind` | `EQUIV` | 无 | 二构造子枚举 `endpointDiff`/`posVar`，无默认 |
| M16c | `Chan/Defs/Dynamics/ForceSpec.lean` | `EndpointConv` | `EQUIV` | 无 | 三构造子枚举 `interiorOnly`/`withPredecessor`/`fromRest`，无默认 |
| M16c | `Chan/Defs/Dynamics/ForceSpec.lean` | `ForceSpec` | `SEPARATED` | 继承 `W10`；仅对撞报告纸面见证 | 四字段无默认值，内嵌融合后 `ForceWindow` |
| M16c | `Chan/Defs/Dynamics/ForceSpec.lean` | `evalForce` | `SEPARATED` | `W11a, W11b`；`Fm10eSeparation.lean:2744` `sep_eval_force_orient_and_zero` | 采纳乙势后定向 `orientValue` 及 `Option ℚ` 越界与 `first = 0` 保护 |
| M16c | `Chan/Defs/Dynamics/ForceSpec.lean` | `ReadingShiftInvariant` | `SEPARATED` | `W12`；仅对撞报告纸面见证 | 挂在读数层并吸纳甲 `ForceRecipe` 抽象，对所有合法窗口全称量化 |
| M16c | `Chan/Defs/Dynamics/ForceSpec.lean` | `PositiveAffineEquiv` | `SEPARATED` | `W12, W11`；`W12` 仅纸面见证 | 挂在 `ForceRecipe` 全窗口量化并保持 `Option` 定义域映射 |
| M16c | `Chan/Defs/Dynamics/ForceSpec.lean` | `ForceCompareMode` | `EQUIV` | 无 | 两档枚举 `strict`/`nonStrict`，标注 `[二级旁证 051:246]` |
| M16c | `Chan/Defs/Dynamics/ForceSpec.lean` | `forceWeaker` | `SEPARATED` | 继承 `W11`；`Fm10eSeparation.lean:2744` `sep_eval_force_orient_and_zero` | 基于融合后 `evalForce` 与 `ForceCompareMode` |
| M17 | `Chan/Defs/Dynamics/Divergence.lean` | `MakesNewExtreme` | `EQUIV` | 无 | 采纳乙从 `List ℚ` 按 `Span` 取极值并严格比较；K-3 参照集问题登记未裁 |
| M17 | `Chan/Defs/Dynamics/Divergence.lean` | `DivOnline` | `SEPARATED` | `W13, W14`；`Fm10eSeparation.lean:3538,3566` | 采纳乙 `TrendDiv \|\| ConsolDiv` |
| M17 | `Chan/Defs/Dynamics/Divergence.lean` | `DivConfirmed` | `UNDECIDED` | `W15`；`Fm10eSeparation.lean:3602` `sep_div_confirmed_gap_through` | 裁定 `U-3` 选项 A：主口径改为越沿 `DivCrossedCore`，落核留为具名变体 `DivTouchedCore` |
| M17 | `Chan/Defs/Dynamics/Divergence.lean` | `TrendDiv` | `SEPARATED` | `W14`；`Fm10eSeparation.lean:3566` `sep_trend_div_composite_b` | 采纳乙合并两枢间全部连接段为整段 `b`；经 `trendWindowOfDecomp?` 与 `divJudge` 共享 |
| M17 | `Chan/Defs/Dynamics/Divergence.lean` | `ConsolDiv` | `UNDECIDED` | `W13a, W13b`；`Fm10eSeparation.lean:3538` `sep_consol_div_disjoint` | 裁定 `U-2` 选项 C：经 `consolWindowPair` 并收入枢窗与再离窗，由 `spec.window` 指名且不互为退路；并列 `ConsolDivEntry`/`ConsolDivRepeat` |
| M17 | `Chan/Defs/Dynamics/Divergence.lean` | `TrendEndCase` | `EQUIV` | 无 | 三分支枚举 `divergentExit`/`internalReversal`/`reverseThird` |
| M17 | `Chan/Defs/Dynamics/Divergence.lean` | `trendEndClassify` | `SEPARATED` | `W16`；`Fm10eSeparation.lean:3622` `sep_trend_end_non_exhaustive` | 采纳乙 `confirmedCase?` 优先单标签分类 |
| M17 | `Chan/Defs/Dynamics/Divergence.lean` | `DivSegment` | `SEPARATED` | 继承 `W13, W14`；`Fm10eSeparation.lean:3538,3566` | 采纳乙布尔谓词 `source == spec.window.later && DivOnline ...` |
| M17 | `Chan/Defs/Dynamics/Divergence.lean` | `NestedDivChain` | `UNDECIDED` | `W17a, W17b`；仅对撞报告纸面见证 | 裁定 `U-4`：补齐顶层 `DivSegment` 与下层 `observedSpan`，主口径取允许跳层且非严格 `SpanWithin`；并列 `StrictNestedDivChain` |
| M17 | `Chan/Defs/Dynamics/Divergence.lean` | `SmallDivTriggersBigTurn` | `SEPARATED` | `W18a`；仅对撞报告纸面见证 | 采纳乙，含原趋势转折 `oldTrend?` 与次级三类点 `subBreak ... true` 必要条件 |
| M17 | `Chan/Defs/Dynamics/Divergence.lean` | `TurnWithoutSameLevelDiv` | `SEPARATED` | `W18b`；仅对撞报告纸面见证 | 采纳乙，限定本走势 `since` 域内无本级背驰且次级存在反向三类点或反向离开 |
| M18 | `Chan/Defs/Limits/Liveness.lean` | `InfPath` | `EQUIV` | 无 | `Nat → P` 透明缩写 |
| M18 | `Chan/Defs/Limits/Liveness.lean` | `prefixOf` | `EQUIV` | 无 | `List.ofFn (fun i : Fin n => x i.val)` |
| M18 | `Chan/Defs/Limits/Liveness.lean` | `PrefixObservable` | `SEPARATED` | `W19`；`Fm10eSeparation.lean:2755` `sep_prefix_observable_open_vs_clopen` | 采纳乙拓扑开集（柱集并）定义 |
| M18 | `Chan/Defs/Limits/Liveness.lean` | `EventuallyStable` | `EQUIV` | 无 | `Filter.EventuallyConst ... Filter.atTop` |
| M18 | `Chan/Defs/Limits/Liveness.lean` | `DecompExistsSpec` | `SEPARATED` | `W20`；仅对撞报告纸面见证 | 交付分支采纳乙带 `InterfaceLaws` 的合法塔存在（后由 #2451 加强） |
| M18 | `Chan/Defs/Limits/Liveness.lean` | `CanonicalUniqueSpec` | `SEPARATED` | `W21`；仅对撞报告纸面见证 | 交付分支采纳乙带自由 `canonical` 参数的存在唯一（后由 #2488 固定为 `LocalCanonicalDecomp`） |
| M18 | `Chan/Defs/Limits/Liveness.lean` | `BoundedTerminationSpec` | `SEPARATED` | `W22`；仅对撞报告纸面见证 | 采纳乙强制 `n < m`、带对象标识 `id` 与跨级升级析取 |
| M18 | `Chan/Defs/Limits/Liveness.lean` | `WeakSafetySpec` | `UNDECIDED` | `W23`；仅对撞报告纸面见证 | 裁定 `U-5` 选项 A：卖点不晚于同级中枢第三段完成时刻 `m`（`buy < exitTime ≤ m`）；并列 `UnboundedWeakSafetySpec` |
| M19a | `Chan/Hypotheses/Dynamics.lean` | `LivenessHyp` | `UNDECIDED` | `W24`；仅对撞报告纸面见证 | 裁定 `U-6` 选项 C：统一步数界 `bound` 内指定层深 `depth` 双向严格成段 |
| M19a | `Chan/Hypotheses/Dynamics.lean` | `InertiaHyp` | `EQUIV` | 无 | 离散二阶差分绝对值受 `cap` 约束 |
| M19a | `Chan/Hypotheses/Dynamics.lean` | `ExhaustionHyp` | `SEPARATED` | `W25`；`Fm10eSeparation.lean:2778` `sep_exhaustion_price_vs_thrust` | 采纳乙残余推力同向正部有限预算 |
| M19a | `Chan/Hypotheses/Dynamics.lean` | `PullbackHyp` | `UNDECIDED` | `W26`；仅对撞报告纸面见证 | 裁定 `U-7` 选项 B：核外一致常数正下界 `strength > 0`；并列 `LinearPullbackHyp` |
| M19a | `Chan/Hypotheses/Dynamics.lean` | `SymUnimodalBarGroupHyp` | `SEPARATED` | `W27`；`Fm10eSeparation.lean:2793` `sep_sym_unimodal_even_group` | 采纳乙奇偶兼容回文非负单峰柱组与 `halfPeakArea` |
| M19a | `Chan/Hypotheses/Dynamics.lean` | `DynamicsHypBundle` | `SEPARATED` | 继承 `W24` 至 `W27`；仅 `W25, W27` 有内核分离定理 | `Prop` 结构体独立打包五项假设，无默认值；另含展平命题 `DivReturnsToCenterStmt`（后由 #2537 改为 `DivReturnsToCenterHyp`） |
| M19a | `Chan/Hypotheses/Dynamics.lean` | `MarketParticipant` | `EQUIV` | 无 | 单字段 `id : Nat` 结构体 |
| M19a | `Chan/Hypotheses/Dynamics.lean` | `OrderEvent` | `SEPARATED` | `W28`；仅对撞报告纸面见证 | 采纳乙成交带索引时间模型并补回甲 `qty : ℚ` 字段 |
| M19a | `Chan/Hypotheses/Dynamics.lean` | `TaggedMarket` | `SEPARATED` | `W28`；仅对撞报告纸面见证 | 采纳乙无限时间成交带 `tape`、登记参与者集 `participants` 与 `tradePrice` |
| M19a | `Chan/Hypotheses/Dynamics.lean` | `EfficientPriceMarket` | `SEPARATED` | `W28a`；仅对撞报告纸面见证 | 采纳乙相对于外部估值函数 `value` 的前缀价格映射 |
| M19a | `Chan/Hypotheses/Dynamics.lean` | `NonIdenticalTrading` | `SEPARATED` | `W28b`；`Fm10eSeparation.lean:2821` `sep_non_identical_sync_pair` | 采纳乙，排除双人完全同步异日同向交易误判 |
| M19b | `ChanDyn/Well.lean` | `WellModel` | `SEPARATED` | `W29`；`Fm10eSeparation.lean:2860` `sep_modelA_damping_and_budget` | 采纳乙半隐式欧拉 `kick`/`drift`，新增阻尼字段 `rho ∈ [0,1]`，将 `inward` 抽为独立 `WellInward` |
| M19b | `ChanDyn/Well.lean` | `WellSymmetric` | `SEPARATED` | `W30`；仅对撞报告纸面见证 | 采纳乙核外等距反号对称 |
| M19b | `ChanDyn/Well.lean` | `WellTimeInvariant` | `EQUIV` | 无 | 采纳乙 `m.restoring t x = m.restoring 0 x` |
| M19b | `ChanDyn/Well.lean` | `WellBoundedRange` | `EQUIV` | 无 | 采纳乙并登记与 `PullbackHyp` 互斥 |
| M19b | `ChanDyn/Well.lean` | `CoastingZeroThrust` | `EQUIV` | 无 | 采纳乙 `∀ k : Fin steps, m.externalForce (start + k.val) = 0` |
| M19b | `ChanDyn/Well.lean` | `FallsFromRest` | `SEPARATED` | `W31`；仅对撞报告纸面见证 | 采纳乙要求 `0 < steps` 带外运动并在第 `steps` 步首次落核 |
| M19b | `ChanDyn/Thrust.lean` | `ThrustModel` | `SEPARATED` | `W29`；`Fm10eSeparation.lean:2860` `sep_modelA_damping_and_budget` | 采纳乙定常场半隐式欧拉并新增阻尼 `rho ∈ [0,1]`，补列 `BoundedCrossingReturn` 与 `ReturnUnderBudgetStmt` |
| M19b | `ChanDyn/Thrust.lean` | `BudgetBound` | `SEPARATED` | `W32`；`Fm10eSeparation.lean:2860` `sep_modelA_damping_and_budget` | 采纳乙独立预算比较 `sum |thrust| ≤ budget ≤ critical` |
| M19b | `ChanDyn/Thrust.lean` | `BoundedReturn` | `SEPARATED` | `W33`；仅对撞报告纸面见证 | 采纳乙起点严格带外且 `1..deadline` 步内落入闭核 |
| M19b | `ChanDyn/Field.lean` | `MultiCenterField` | `SEPARATED` | 关联 `W29`；无单独内核定理 | 采纳乙 `Fin n` 定常多中枢结构并将 `inward` 抽为独立 `FieldInward` |
| M19b | `ChanDyn/Field.lean` | `residualThrust` | `EQUIV` | 无 | 二阶差分减多中枢场之和 |
| M19b | `ChanDyn/Field.lean` | `NearestCenterDominates` | `EQUIV` | 无 | 最近闭区间距离及总场偏差容差 |
| M19b | `ChanDyn/Agents.lean` | `AsyncAgentSystem` | `SEPARATED` | `W34`；`Fm10eSeparation.lean:3919` `sep_modelB_async_stability` | 采纳乙多组多维向量及因果延迟时钟 `seen t i ≤ t` |
| M19b | `ChanDyn/Agents.lean` | `AsymptoticStable` | `SEPARATED` | `W35a, W35b`；`Fm10eSeparation.lean:3919` `sep_modelB_async_stability` | 采纳乙标准域内平衡、Lyapunov 稳定加吸引，并增设 `aggregatePrice` 与 `PriceAsymptoticStable` |

---

## 2. 力度四参数与五条假设核查

票面原文验收要求：「力度四参数（窗口、势函数、读法、端点约定）与假设五项齐备，不设默认值。」
手册 2.5 节 M19a 卡片与 `04-interface-constraints.md` 明确列出假设五项：活性、惯性、衰竭、回复、柱组对称单峰。

### 2.1 力度四参数核查表

| 参数名（票面原文） | 交付分支 `decl/fm10e-dyn`（`d2d2fad1d0`）声明与位置 | 今天主干 `origin/main`（`55337a31d0`）声明与位置 | 是否无默认值显式参数 | 备注 |
|---|---|---|---|---|
| 窗口 | `ForceSpec.window : ForceWindow`（`Chan/Defs/Dynamics/ForceSpec.lean:26`，类型 `ForceWindow` 定义于 `Potential.lean:14-19`） | 同左（`ForceSpec.lean:26`，`Potential.lean:14-19`），字节一致 | 是，结构体显式字段，无 `:=` 默认值，无 `Inhabited`/`default` 实例 | `ForceRecipe`（`ForceSpec.lean:33-36`）允许分离窗口后由 `ForceRecipe.atWindow` 或 `divJudge` 显式传入窗口 |
| 势函数 | `ForceSpec.potential : CausalPotential`（`ForceSpec.lean:27`，类型 `CausalPotential` 定义于 `Potential.lean:38-39`） | 同左（`ForceSpec.lean:27`，`Potential.lean:38-39`），字节一致 | 是，无默认值，无默认实例 | 同步出现于 `ForceRecipe.potential`（`ForceSpec.lean:34`） |
| 读法 | `ForceSpec.reading : ReadingKind`（`ForceSpec.lean:28`，枚举 `endpointDiff \| posVar` 定义于 `ForceSpec.lean:13-15`） | 同左（`ForceSpec.lean:28`，`ForceSpec.lean:13-15`），字节一致 | 是，无默认值，无默认实例 | `StructImpulse.impulseFromRest`（`StructImpulse.lean:67-68`）同时返回末态速度与正变差两个字段，未替调用方择一 |
| 端点约定 | `ForceSpec.endpoint : EndpointConv`（`ForceSpec.lean:29`，枚举 `interiorOnly \| withPredecessor \| fromRest` 定义于 `ForceSpec.lean:19-21`） | 同左（`ForceSpec.lean:29`，`ForceSpec.lean:19-21`），字节一致 | 是，无默认值，无默认实例 | 同步出现于 `ForceRecipe.endpoint`（`ForceSpec.lean:36`） |

### 2.2 五条假设核查表

| 假设名（票面与裁定原文） | 交付分支 `decl/fm10e-dyn`（`d2d2fad1d0`）声明与位置 | 今天主干 `origin/main`（`55337a31d0`）声明与位置 | 是否无默认值显式假设（`Prop`） | 备注 |
|---|---|---|---|---|
| 活性 | `LivenessHyp`（`Chan/Hypotheses/Dynamics.lean:16-22`）及打包字段 `DynamicsHypBundle.liveness`（`:92`） | 同左（`Chan/Hypotheses/Dynamics.lean:16-22, 92`），字节一致 | 是，显式 `Prop` 定义及结构字段，无默认值，零 `axiom` | 裁定 `U-6` 选项 C：统一步数界内指定层深双向成段 |
| 惯性 | `InertiaHyp`（`Chan/Hypotheses/Dynamics.lean:26-27`）及打包字段 `DynamicsHypBundle.inertia`（`:93`） | 同左（`Chan/Hypotheses/Dynamics.lean:26-27, 93`），字节一致 | 是，显式 `Prop` 定义及结构字段，无默认值，零 `axiom` | 约束离散二阶差分绝对值上界 `cap` |
| 衰竭 | `ExhaustionHyp`（`Chan/Hypotheses/Dynamics.lean:32-35`）及打包字段 `DynamicsHypBundle.exhaustion`（`:94`） | 同左（`Chan/Hypotheses/Dynamics.lean:32-35, 94`），字节一致 | 是，显式 `Prop` 定义及结构字段，无默认值，零 `axiom` | 约束残余外推力同向正部总和预算 `budget` |
| 回复 | `PullbackHyp`（`Chan/Hypotheses/Dynamics.lean:40-42`）及打包字段 `DynamicsHypBundle.pullback`（`:95`）；对照 `LinearPullbackHyp`（`:47-50`） | 同左（`Chan/Hypotheses/Dynamics.lean:40-42, 47-50, 95`），字节一致 | 是，显式 `Prop` 定义及结构字段，无默认值，零 `axiom` | 裁定 `U-7` 选项 B：核外一致正下界 `strength > 0`；线性回复单列不入打包结构 |
| 柱组对称单峰 | `SymUnimodalBarGroupHyp`（`Chan/Hypotheses/Dynamics.lean:55-57`）及打包字段 `DynamicsHypBundle.bars`（`:96`） | 同左（`Chan/Hypotheses/Dynamics.lean:55-57, 96`），字节一致 | 是，显式 `Prop` 缩写及结构字段，无默认值，零 `axiom` | 奇偶兼容对称单峰柱组，配 `halfPeakArea` 修复 `[1,2,1]` 半峰面积 |

### 2.3 主干调用点默认值核查

对 `origin/main`（`55337a31d0`）的 `formal_math/{Chan,ChanDyn,ChanTest,ChanChallenge,ChanExplore}` 全量检索上述力度四参数与五条假设符号（共命中 8 个文件、182 行，范围覆盖全部 Lean 业务、证明、测试、挑战与探索源码）：
1. **声明层与证明层零默认值**：`Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`、`ChanDyn/`、`Chan/Proofs/` 中，没有任何调用点给力度四参数或五条假设填写默认值（`:=` 缺省形参或 `Inhabited`/`default` 实例均为 0 处）。
2. **仅在测试见证层存在一处缺省预算形参**：`formal_math/ChanTest/DynamicsCrossingWitnesses.lean:227` 的测试辅助构造器 `def marketC (low : ℚ) (field : ℚ → ℚ) (budget : ℚ := 1) : DynamicsInputs` 为形参 `budget` 设置了缺省值 `:= 1`（该文件 `:231`、`:234`、`:237` 三处实际调用均显式传入 `1`，未省略该参数）。此外该文件 `:203-205`（`specC`）与 `:560-562`（`specT`）为具体反模型见证显式实例化了 `ForceSpec`（价格势、`.endpointDiff`、`.interiorOnly`），属于具体测试见证输入而非接口默认值。

---

## 3. 与今天主干的对应（逐声明与逐分离见证）

### 3.1 比对方法

采用两层机械比对加人工语义复核：
1. **声明级精确比对**：从 `origin/decl/fm10e-dyn`（`d2d2fad1d01e67ed199ce3ae0590e4705145f8f0`）的 13 个目标文件提取全部 158 个顶层公开声明（`def`/`abbrev`/`structure`/`inductive`），按全限定声明名与完整陈述文本（含签名与定义体，单独核查文档串改动）逐一与 `origin/main`（`55337a31d0c7a8e8c32a77a78b2c1ce4126cf8df`）比对，并结合 `git log` 逐个提交定位变更票号与 PR 号。
2. **上游传播核查**：除 13 个文件自身变更外，另比对 `d2d2fad1d0` 与 `55337a31d0` 在上游导入模块（`Chan/Defs/Alt/Seg.lean`、`Chan/Defs/Signal/Phase.lean`、`Chan/Defs/Signal/Points.lean`、`Chan/Defs/Center/Center.lean`、`Chan/Defs/Level/Canonical.lean`）的变更，标明哪些声明自身文本未改但因上游定义改动而具有语义传播变化。
3. **分离见证追踪**：逐条提取 `origin/audit/fm10e-collision`（`02d6a4de7d`）的 `Chan/Audit/Separation/Fm10eSeparation.lean` 中 18 条 `sep_*` 定理，并在 `origin/main`（`55337a31d0`）全仓检索其去向。

### 3.2 `decl/fm10e-dyn`（`d2d2fad1d0`）全部 158 个公开声明在今天主干的去向

总体读数（统计范围为 `decl/fm10e-dyn` @ `d2d2fad1d0` 13 个文件的全部 158 个顶层公开声明）：
- **自身陈述体原样在主干**：152 个（其中 1 个 `DivFrame` 仅文档串追加限定说明；若干声明虽自身定义体未变，但经上游类型或同文件已改函数传播了语义变化，下表已逐项注明）。
- **在主干已改陈述体**：5 个（`DivGeometry.trendSide`、`DivGeometry.leaveAt`、`DivGeometry.consolWindowPair`、`DecompExistsSpec`、`CanonicalUniqueSpec`）。
- **已从主干删除并替换**：1 个（`DivReturnsToCenterStmt` 删去，替换为新声明 `DivReturnsToCenterHyp`）。
- **不在主干（未移植）**：0 个（13 个业务模块全部经 PR #2451 移植进主干，符合 `/Volumes/AgentStorage/fm/tmp/fable52-w2-handoff.md` 移植 39 个业务模块的安排）。

#### 3.2.1 发生直接变更或替换的声明（6 项）及文档串变更（1 项）

| 模块 | 交付声明名与位置（`d2d2fad1d0`） | 主干去向与位置（`55337a31d0`） | 变更票号与 PR | 语义变化一句话说明 |
|---|---|---|---|---|
| M17 | `DivFrame`（`Chan/Defs/Dynamics/Divergence.lean:46`） | 原样在，仅文档串追加限定（`Divergence.lean:47`） | #2500 / PR #2518（`69364358c2`） | 结构字段未变，文档串明示构出帧不保证使用规范切点或完成块账本；字段 `observed` 间接继承上游 `DirectedEndpoints` 的 `bound` 与 `priceDir?` 约束 |
| M17 | `DivGeometry.trendSide`（`Divergence.lean:100`） | **已改**（`Divergence.lean:101`） | #2296 P0-4 / PR #2451（`525dc7f3eb`） | 中枢严格分离外缘由全覆盖凸包 `a.zone.hull / b.zone.hull` 改为教义 Z 段外缘 `a.zZone.hull / b.zZone.hull`（B-38） |
| M17 | `DivGeometry.leaveAt`（`Divergence.lean:141`） | **已改**（`Divergence.lean:143`） | #2493, #2500 / PR #2518（`69364358c2`） | 离开段方向门由起笔方向 `s.dir == side` 改为净价格方向 `s.priceDir? == some side`（逆向段随净价翻转，平端不通过） |
| M17 | `DivGeometry.consolWindowPair`（`Divergence.lean:153`） | **已改**（`Divergence.lean:156`） | #2493, #2500 / PR #2518（`69364358c2`） | 入枢段同向门与再离窗反向触核回拉段门由 `dir ==` 改为 `priceDir? == some`（平端不充当有向入枢或反向回拉见证） |
| M18 | `DecompExistsSpec`（`Chan/Defs/Limits/Liveness.lean:41`） | **已改**（`Liveness.lean:41`） | #2296 P1-3 / PR #2451（`525dc7f3eb`） | 移除 `InterfaceLaws rule →` 前件并加强为有条件实质进展：零点存在合法块尾时，首层须从 0 切出合法首块且 `rank` 有值，挡住空塔平凡满足 |
| M18 | `CanonicalUniqueSpec`（`Liveness.lean:48`） | **已改**（`Liveness.lean:52`） | #2475, #2486 / PR #2488（`e309b4600e`） | 去掉自由规范谓词参数 `canonical`，固定为 `LocalCanonicalDecomp`（配合 `IsLocalCanonical` 顶层只查起点 0） |
| M19a | `DivReturnsToCenterStmt`（`Chan/Hypotheses/Dynamics.lean:101`） | **已删并替换**为 `DivReturnsToCenterHyp`（`Dynamics.lean:100`） | #2478, #2484 / PR #2537（`e1fa810862`） | 删除原带四项动力学前件的条件命题（因背驰在旧陈述中逻辑多余），改为纯经验假设 `DivReturnsToCenterHyp`；充分条件定理另落 `Chan/Proofs/DynamicsCrossing.lean`（PR #2541） |

#### 3.2.2 其余 151 个陈述体逐字原样在主干的声明（按模块逐项列明并标注上游传播影响）

| 模块 | 文件（相对 `formal_math/`） | 原样在主干的声明清单（括号内为当前主干起始行号） | 上游或同文件已改声明的语义传播说明 |
|---|---|---|---|
| M16a | `Chan/Proxy/Ema.lean`（17 项） | `EmaSeed`（13）、`EmaParams`（22）、`EmaParams.ofPeriod`（31）、`EmaParams.init`（41）、`emaSeq`（49）、`smaSeq`（55）、`emaDecay`（61）、`ZeroAxisBoundData`（68）、`ZeroAxisBoundData.q12`（80）、`ZeroAxisBoundData.q26`（84）、`ZeroAxisBoundData.coefA`（88）、`ZeroAxisBoundData.delta`（92）、`ZeroAxisBoundData.SeedWithinDelta`（99）、`ZeroAxisBoundData.bound`（109）、`ZeroAxisBoundData.dif`（114）、`ZeroAxisBoundData.difWithinSeedBound`（122）、`ZeroAxisBoundData.difWithinBound`（128） | 整文件与 `d2d2fad1d0` 逐字节一致，仅依赖 Mathlib，无上游语义传播 |
| M16a | `Chan/Proxy/Macd.lean`（12 项） | `MacdParams`（12）、`MacdParams.firstValue`（24）、`MacdPoint`（29）、`macdSeq`（38）、`signedSum`（56）、`posSum`（61）、`negSum`（66）、`absSum`（71）、`posVar`（76）、`negVar`（81）、`totalVar`（86）、`endpointDiff`（91） | 整文件与 `d2d2fad1d0` 逐字节一致，仅依赖 `Ema` 与 Mathlib，无上游语义传播 |
| M16a | `Chan/Proxy/MaArea.lean`（6 项） | `maSignedArea`（12）、`maPosArea`（17）、`maNegArea`（22）、`MaSameSide`（27）、`maAvgForce`（35）、`maSignedAvgForce`（41） | 整文件与 `d2d2fad1d0` 逐字节一致，仅依赖 Mathlib，无上游语义传播 |
| M16b | `Chan/Defs/Dynamics/StructImpulse.lean`（10 项） | `segSlope`（13）、`ImpulseLeg`（18）、`ImpulseLeg.followedBy`（25）、`ImpulseWindow`（31）、`ImpulseLeg.speedAlong`（38）、`impulseIn`（43）、`impulsePre`（48）、`impulseZero`（54）、`RestImpulseReadings`（59）、`impulseFromRest`（67） | 整文件与 `d2d2fad1d0` 逐字节一致；但因 PR #2518（#2500）为上游 `Seg` 新增 `entry`/`exit` 且将 `DirectedEndpoints` 改为绑定 `s.entry`/`s.exit` 并按 `s.priceDir?` 校验方向，依赖 `DirectedEndpoints` 的 `segSlope`/`ImpulseLeg` 等 10 项间接继承真实端价绑定约束 |
| M16c | `Chan/Defs/Dynamics/Potential.lean`（5 项） | `ForceWindow`（14）、`ForceWindow.ofDecomp?`（23）、`CausalPotential`（38）、`PosHomogeneous`（43）、`MirrorAntiSym`（48） | 整文件与 `d2d2fad1d0` 逐字节一致；`ForceWindow.ofDecomp?` 读取 `d.steps` 与 `d.ledger.centers`，间接随上游 `Seg` 携带真实端价字段，但自身只读 `dir`、`source` 与 `core` |
| M16c | `Chan/Defs/Dynamics/ForceSpec.lean`（14 项） | `ReadingKind`（13）、`EndpointConv`（19）、`ForceSpec`（25）、`ForceRecipe`（33）、`ForceRecipe.atWindow`（40）、`ForceLeg`（45）、`orientValue`（51）、`readSamples`（56）、`evalForce`（64）、`ReadingShiftInvariant`（83）、`PositiveAffineEquiv`（90）、`ReadingMirrorSymmetric`（97）、`ForceCompareMode`（103）、`forceWeaker`（110） | 整文件与 `d2d2fad1d0` 逐字节一致，只读历史价格序列与跨度，无上游语义传播 |
| M17 | `Chan/Defs/Dynamics/Divergence.lean`（43 项，不含上节 4 项） | `DivGeometry.samples`（15）、`DivGeometry.bounds?`（22）、`DivGeometry.extremum`（30）、`MakesNewExtreme`（37）、`DivAnalysis`（65）、`DivGeometry.span?`（71）、`DivGeometry.window?`（77）、`DivGeometry.progresses`（86）、`DivGeometry.sameScope`（94）、`DivGeometry.trendWindowOfDecomp?`（110）、`DivGeometry.trendWindow?`（121）、`DivGeometry.touches`（137）、`DivGeometry.consolWindows`（185）、`DivGeometry.matchesWindow`（193）、`DivGeometry.passes`（200）、`divJudge`（213）、`DivJudgeMirrorEquiv`（230）、`DivJudgeCausal`（245）、`DivJudgeIndepOfIndex`（254）、`TrendDiv`（265）、`ConsolDiv`（274）、`ConsolDivEntry`（281）、`ConsolDivRepeat`（288）、`DivOnline`（296）、`DivGeometry.confirmedBy`（305）、`DivCrossedCore`（318）、`DivTouchedCore`（326）、`DivConfirmed`（335）、`TrendEndCase`（344）、`DivGeometry.lastRaw?`（351）、`DivGeometry.confirmedCase?`（356）、`trendEndClassify`（390）、`DivSegment`（397）、`DivGeometry.observedSpan`（404）、`SpanWithin`（417）、`DivGeometry.checkedChain`（424）、`NestedDivChain`（436）、`StrictNestedDivChain`（444）、`DivGeometry.trendKind`（452）、`DivGeometry.oldTrend?`（460）、`DivGeometry.subBreak`（472）、`SmallDivTriggersBigTurn`（490）、`TurnWithoutSameLevelDiv`（506） | 自身定义体与 `d2d2fad1d0` 逐字一致，但下游调用链传播三处上游改动：(a) `trendWindow?`/`TrendDiv`/`DivOnline` 等通过 `trendSide` 继承 `Center.zZone`（PR #2451）；(b) `consolWindows`/`ConsolDiv`/`confirmedCase?`/`subBreak` 等通过 `leaveAt` 与 `consolWindowPair` 继承 `Seg.priceDir?`（PR #2518）；(c) `confirmedCase?`/`subBreak`/`SmallDivTriggersBigTurn`/`TurnWithoutSameLevelDiv` 调用的 `z.departureIndex?` 与 `classifyTrend` 分别继承上游五段下界 `Center.thirdAt` 与 `Center.zZone`（PR #2451） |
| M18 | `Chan/Defs/Limits/Liveness.lean`（8 项，不含上节 2 项） | `InfPath`（20）、`prefixOf`（24）、`PrefixObservable`（29）、`EventuallyStable`（34）、`StageReader`（59）、`BoundedTerminationSpec`（65）、`WeakSafetySpec`（77）、`UnboundedWeakSafetySpec`（88） | 自身定义体逐字一致；`StageReader` 等间接使用上游更新后的 `Decomposition`/`Seg` |
| M19a | `Chan/Hypotheses/Dynamics.lean`（16 项，不含已替换的 `DivReturnsToCenterStmt`） | `LivenessHyp`（16）、`InertiaHyp`（26）、`ExhaustionHyp`（32）、`PullbackHyp`（40）、`LinearPullbackHyp`（47）、`SymUnimodalBarGroupHyp`（55）、`halfPeakArea`（62）、`DynamicsInputs`（68）、`DynamicsInputs.residual`（84）、`DynamicsHypBundle`（91）、`MarketParticipant`（113）、`OrderEvent`（119）、`TaggedMarket`（129）、`tradePrice`（137）、`EfficientPriceMarket`（144）、`NonIdenticalTrading`（151） | 16 项定义体逐字一致；`LivenessHyp` 的 `s.dir = side` 仍读起笔方向（未改 `priceDir?`），同时显式要求 `x s.source.first < x s.source.last` 或反向严格不等 |
| M19b | `ChanDyn/Well.lean`（7 项） | `WellModel`（13）、`WellSymmetric`（26）、`WellTimeInvariant`（31）、`WellBoundedRange`（38）、`CoastingZeroThrust`（44）、`FallsFromRest`（49）、`WellInward`（57） | 整文件与 `d2d2fad1d0` 逐字节一致；仅依赖 `Chan.Defs.Order.Bar` 与 Mathlib，无上游语义传播 |
| M19b | `ChanDyn/Thrust.lean`（5 项） | `ThrustModel`（13）、`BudgetBound`（27）、`BoundedReturn`（32）、`BoundedCrossingReturn`（40）、`ReturnUnderBudgetStmt`（48） | 整文件与 `d2d2fad1d0` 逐字节一致，无上游语义传播 |
| M19b | `ChanDyn/Field.lean`（4 项） | `MultiCenterField`（15）、`residualThrust`（22）、`NearestCenterDominates`（29）、`FieldInward`（37） | 整文件与 `d2d2fad1d0` 逐字节一致，无上游语义传播 |
| M19b | `ChanDyn/Agents.lean`（4 项） | `AsyncAgentSystem`（16）、`AsymptoticStable`（34）、`aggregatePrice`（44）、`PriceAsymptoticStable`（50） | 整文件与 `d2d2fad1d0` 逐字节一致，无上游语义传播 |

注：受锁域检查（实核 `origin/main` 的 `formal_math/statement-lock.json`，共 3,562 键）：`Chan.Defs.Dynamics.*` 已锁 383 条、`Chan.Defs.Limits.*` 已锁 10 条、`Chan.Hypotheses.*` 已锁 122 条；按 R28 `EnvGates.lean` 锁域规则，`Chan.Proxy.*`（0 条）与 `ChanDyn.*`（0 条）不在语句锁域内，但已纳入 `lakefile.toml` 默认构建目标并由 `precheck.py` 放行。

### 3.3 分离见证（`audit/fm10e-collision`）18 条定理在今天主干的去向

经在 `origin/main`（`55337a31d0`）全仓检索 `Fm10eSeparation` 及全部 18 个 `sep_*` 标识符，结果均为 0 命中。`formal_math/Chan/Audit/Separation/` 在当前主干上仅有 `CenterChoice.lean`（由 PR #2455 移入）。

原因核实：`/Volumes/AgentStorage/fm/tmp/fable52-w2-handoff.md` 与 `#2296` PR-1（#2451）的移植范围仅涵盖四张声明包的 39 个业务模块（不含各包的 `audit/fm10*-collision` 分离定理分支）；`audit/fm10e-collision` 停留在远端分支 `origin/audit/fm10e-collision` @ `02d6a4de7dcb4dc4acbb4dba5ac3895854dc5fc5`，尚未移植进主干。

| 序 | 定理名（`Fm10eSeparation.lean` 行号） | 对应见证 | 主干去向 | 原因说明 |
|---:|---|---|---|---|
| 1 | `sep_ema_explicit_seed`（`:2589`） | `W1` | 不在主干 | 留在 `origin/audit/fm10e-collision`，不在 #2296 的 39 业务模块移植清单内 |
| 2 | `sep_zero_axis_explicit_seed`（`:2604`） | `W2` | 不在主干 | 同上 |
| 3 | `sep_endpoint_diff_reversed`（`:2615`） | `W4` | 不在主干 | 同上 |
| 4 | `sep_ma_avg_force_sign`（`:2623`） | `W5` | 不在主干 | 同上 |
| 5 | `sep_seg_slope_endpoints`（`:2640`） | `W6` | 不在主干 | 同上 |
| 6 | `sep_impulse_down_orientation`（`:2664`） | `W7` | 不在主干 | 同上 |
| 7 | `sep_impulse_vs_first_breakout`（`:2707`） | `W9a, W9b` | 不在主干 | 同上（FM-42 选型核心分离见证，亦未进主干 `Chan/Audit/`） |
| 8 | `sep_eval_force_orient_and_zero`（`:2744`） | `W11a, W11b` | 不在主干 | 同上 |
| 9 | `sep_prefix_observable_open_vs_clopen`（`:2755`） | `W19` | 不在主干 | 同上 |
| 10 | `sep_exhaustion_price_vs_thrust`（`:2778`） | `W25` | 不在主干 | 同上 |
| 11 | `sep_sym_unimodal_even_group`（`:2793`） | `W27` | 不在主干 | 同上 |
| 12 | `sep_non_identical_sync_pair`（`:2821`） | `W28b` | 不在主干 | 同上 |
| 13 | `sep_modelA_damping_and_budget`（`:2860`） | `W29, W32` | 不在主干 | 同上 |
| 14 | `sep_consol_div_disjoint`（`:3538`） | `W13a, W13b` | 不在主干 | 同上 |
| 15 | `sep_trend_div_composite_b`（`:3566`） | `W14` | 不在主干 | 同上 |
| 16 | `sep_div_confirmed_gap_through`（`:3602`） | `W15` | 不在主干 | 同上 |
| 17 | `sep_trend_end_non_exhaustive`（`:3622`） | `W16` | 不在主干 | 同上 |
| 18 | `sep_modelB_async_stability`（`:3919`） | `W34, W35` | 不在主干 | 同上 |

---

## 4. 留待项与清点出其余观察/待证项现状

本节覆盖票面评论 9 显式登记的 6 项留待项（`L1` 至 `L6`），以及从 `RULINGS.md`、评论 7/8/9、`REVIEW-R1.md`、`REVIEW-R2.md`、`dyn-acceptance.md` 与 `fable52-w2-handoff.md` 清点出的其余 10 项（`L7` 至 `L16`）。

针对 5 项仍未解决且可在今天主干（`55337a31d0c7a8e8c32a77a78b2c1ce4126cf8df`）真实定义上直接机检的问题，已编写独立核验文件 `CloseoutWitnesses.lean`（SHA-256：`5f80c72aa6ef3ee5cadfbf82cc27b71c1ce3edf13a3ac65b78db386a80344a67`），在只读 Mathlib 沙箱中以 `lake env lean -DautoImplicit=false -DwarningAsError=true` 跑通（退出码 0；6 条定理经 `#print axioms` 核实仅依赖 `[propext, Classical.choice, Quot.sound]`，零 `sorry`、零 `native_decide`、零自定义公理；Mathlib 共享缓存 mtime 维持 `2026-11-24 10:47:24` 未变）。

| 编号 | 留待项（出处） | 今天主干（`55337a31d0`）状态 | 确切陈述与核验/内核见证证据 |
|---|---|---|---|
| `L1` | `K-3`：`MakesNewExtreme` 参照集范围（票面评论 9；`RULINGS.md` §9.2） | **仍未解决** | 主干 `Divergence.lean:37-40, 200-203` 的 `MakesNewExtreme` 与 `DivGeometry.passes` 仍只拿后段 `w.later` 与前比较段 `w.earlier` 比极值，不含中枢覆盖段 `z.cover`。内核见证 `Closeout2322.wit_k3_reference_set_gap`：在 `hK3 = [15, 20, 15, 25, 18, 23]` 上，前段 `[0,1]` 高点 20、中枢覆盖高点 25、后段 `[4,5]` 高点 23，主干 `MakesNewExtreme hK3 .up [0,1] [4,5] = true`，而扩充参照集 `[0,4]` 下 `MakesNewExtreme hK3 .up [0,4] [4,5] = false`。 |
| `L2` | `Divergence.lean` 第二分支 `since = z.start`（票面评论 9；`RULINGS.md` §2.4） | **仍未解决** | 主干 `Divergence.lean:375` 在 `confirmedCase?` 的 `.internalReversal` 分支仍以 `since = z.start` 调用 `ConsolDiv`，而 `consolWindowPair`（`:168`）的入枢窗要求 `guard (since < z.start)`。全称内核定理 `Closeout2322.thm_second_branch_entry_always_none` 已证：对任意 `DivFrame`、`side` 与 `z`，只要 `sameScope f.stage z.start h.length = [z]`，必有 `(consolWindowPair f z.start side).1 = none`；即该分支入枢窗永远不可触发，只能经再离窗触发。 |
| `L3` | `checkedChain` 的右端点（票面评论 9；`RULINGS.md` §4.4） | **仍未解决** | 主干 `Divergence.lean:424-447` 的 `checkedChain`、`NestedDivChain`、`StrictNestedDivChain` 对下层项 `(k, s)` 只查 `s.last < h.length` 且在 `h` 或 `h.take (s.last+1)` 上 `observedSpan`，不要求下层跨度右端点等于当下 `h.length - 1`，亦无新增带右端点约束的派生定位谓词。内核见证 `Closeout2322.wit_checkedChain_early_right_end` 已证：历史长 7（当下为 6），链 `[(1, [4,6]), (0, [4,5])]` 下层末坐标 `5 < 6`，主干 `NestedDivChain` 与 `StrictNestedDivChain` 均返 `true`。 |
| `L4` | `BoundedTerminationSpec` 跨层同界（票面评论 9；`RULINGS.md` §6.3） | **仍未解决** | 主干 `Chan/Defs/Limits/Liveness.lean:65-71` 的 `BoundedTerminationSpec` 仍对所有 `depth : Nat` 共用单一标量 `bound : Nat`，未改为 `Nat → Nat` 亦未在类型层限定单层深；而 `LivenessHyp`（`Hypotheses/Dynamics.lean:16-22`）的 `bound` 绑定具体 `depth`。 |
| `L5` | `K-7` 小转大接线（票面评论 9；`RULINGS.md` §9.2） | **仍未解决** | 主干 `Chan/Defs/Signal/Points.lean:63-76` 的 `firstPoint` 仍只经 `judge : StrengthJudge P` 一条路径，未与 `SmallDivTriggersBigTurn`（`Divergence.lean:490`）或 `TurnWithoutSameLevelDiv`（`:506`）衔接。注：`#2479`（已关）已澄清原文未将块极值与小转大配成判据，并证在抽象分析器上 `SmallDivTriggersBigTurn` 与 `.reverseThird` 互不蕴含且相交，但未改变 M15 与 M17 之间未接线的现状。 |
| `L6` | 上游 `firstPoint` 连接段 `Seg.dir` 与离开段 `closingDir?` 对称性（票面评论 9；`REVIEW-R1.md` P3-5；`REVIEW-R2.md` §二） | **仍未解决** | 主干 `Chan/Defs/Signal/Points.lean:68-75` 对离开段读 `d.closingDir? (cut-1)`，对两枢间连接段 `connector` 仍读起笔方向 `connector.dir = closing`（L75），PR `#2518` 未改此处。内核见证 `Closeout2322.wit_firstPoint_connector_dir_asymmetry` 已证：在深度 1 合法下跌分解中，连接段 3 为起笔 `.up`、收笔 `closingDir? 3 = some .down` 且净价方向 `priceDir? = some .down` 的偶数块，离开段 7 满足 `divJudge = true`，主干 `isFirstBuy` 返 `false`；仅将连接段 3 的起笔字段改为 `.down`（价格、收笔与 `divJudge` 均不变）后 `isFirstBuy` 返 `true`。 |
| `L7` | 冻结前置：`ChanDyn/` 路径角色与 `lakefile.toml` 默认目标（评论 7；`dyn-acceptance.md`） | **已解决** | 已由 W1 PR `#2347`/`#2449` 落地主干：`formal_math/lakefile.toml:3` 已将 `ChanDyn` 列入 `defaultTargets`，`formal_math/verification/precheck/precheck.py:30,35` 已在 `decl` 与 `proof` 角色放行 `ChanDyn/`。 |
| `L8` | `K-1`：`FirstExitThreshold` 去 `hull` 档与修正轴号指针（`RULINGS.md` §9.2、§10） | **已解决** | 主干 `Chan/Defs/Signal/Points.lean:55-57` 已移除 `FirstExitThreshold` 及其 `hull` 档，改为 `firstExit` 只读 `z.core` 并标 `#2320 裁定四`（由 `#2320` 落地 `dd0266900f` 并经 PR `#2451` 合入主干）。 |
| `L9` | `DivReturnsToCenterStmt` 与 `crossing_of_pullback_exhaustion`（`RULINGS.md` §3.3、§7.4、§10） | **已被后续改动取代 / 已解决** | `#2478` 与 `#2484` 经 PR `#2537` 删除 `DivReturnsToCenterStmt`（因旧陈述中活性、惯性、`divNow`、最近枢配准四项逻辑多余），替换为纯经验假设 `DivReturnsToCenterHyp`（`Chan/Hypotheses/Dynamics.lean:100-109`）；经 PR `#2541` 将充分条件越沿定理落地 `Chan/Proofs/DynamicsCrossing.lean`（5 条定理）及 4 条见证落地 `ChanTest/DynamicsCrossingWitnesses.lean`。`#2478`/`#2484` 未改动 `Divergence.lean` 中的 `DivCrossedCore`、`DivTouchedCore`、`DivConfirmed`，仅在台账 B-17 明确区分单侧价格越沿后件与布尔确认函数。 |
| `L10` | `DivReachedHull` 波动区间沿对照谓词入审计层（`RULINGS.md` §3.1 建议） | **仍未解决** | 全仓检索确认主干 `formal_math/` 无 `DivReachedHull` 声明（0 命中）。 |
| `L11` | `ChanDyn/Thrust.lean` 的 `ReturnUnderBudgetStmt` 过冲反例待内核否证（`RULINGS.md` §7.3；`fable52-w2-handoff.md` P0-6/D2） | **仍未解决** | 主干 `ChanDyn/Thrust.lean:48-52` 保留原声明（并列有 `BoundedCrossingReturn`），主干尚无否证定理（原交接计划排入 W4 FM-52b）。本盘点已构造全称内核否证定理 `Closeout2322.thm_returnUnderBudget_refuted_all_deadlines`：取核 `[1,2]`、`rho = 0`、`x0 = v0 = 0`、`thrust = 0`、核下回复 `+3` 核上 `-3`，对任意 `deadline : ℕ` 证 `¬ ReturnUnderBudgetStmt overshootModel 0 deadline 0 0`；同时 `thm_overshoot_satisfies_crossing` 证对任意 `0 < deadline` 满足 `BoundedCrossingReturn`。 |
| `L12` | `PullbackHyp` 与 `WellBoundedRange` 互斥登记（`RULINGS.md` §7.3） | **部分解决（文档串已记，缺定理/门禁）** | `ChanDyn/Well.lean:35-36` 文档串已明文登记二者联立无解；但主干审计层与门禁层尚无对应不可满足性内核定理或自动检测。 |
| `L13` | `U-8`：`L_break`、`L_avg` 具名对照入审计层/探索库及 FM-42 默认内蕴力度（`RULINGS.md` §8.1、§8.4、§8.5） | **仍未解决** | 主干 `Chan/Audit/` 与 `ChanExplore/` 尚无 `L_break`/`L_avg` 具名定义（`sep_impulse_vs_first_breakout` 亦未进主干）；M16b 仍零默认值，待 FM-42。 |
| `L14` | `RULINGS.md` §10 其余 7 条待证引理与 `divJudge` 三条义务证明入主干（`RULINGS.md` §10；`Divergence.lean:230-256`） | **仍未解决** | `crossing_of_pullback_exhaustion` 已落地（见 `L9`）；其余 7 条引理（`maAvgForce_eq_abs_signed_of_sameSide`、`maSignedArea_eq_endpointDiff`、`divTouchedCore_imp_crossedCore`、`nestedDivChain_of_strict`、`nestedDivChain_erase`、`weakSafety_imp_unbounded`、`weakSafety_exit_in_third_leg`）及 `DivJudgeMirrorEquiv`/`DivJudgeCausal`/`DivJudgeIndepOfIndex` 的证明均未入主干 `Chan/Proofs/`（其中后两条义务仅在仓外回归脚本 `Fm10eRegression.lean` 证过）。按蓝图分工属后续证明票范围。 |
| `L15` | 深度 ≥ 1 的具体 `divJudge` 镜像实例（评论 9；`REVIEW-R2.md` §四观察 1） | **仍未解决** | 主干 `ChanTest/` 无深度 ≥ 1 的 `divJudge` 镜像实例测试。 |
| `L16` | 未入 `Fm10eSeparation.lean` 的 16 组见证，及已有的 18 条 `Fm10eSeparation.lean` 定理未入主干（`RULINGS.md` §十一；评论 8） | **仍未解决** | `W3, W8, W10, W12, W17, W18a/W18b, W20, W21, W22, W23, W24, W26, W28a, W30, W31, W33` 共 16 组见证没有盲写双稿内核分离定理；已有的 18 条定理仍停留在 `origin/audit/fm10e-collision`，未进主干。 |

注：关于 `dyn-acceptance.md` 中提到的「模型 B 双组初值在 `(5/2, 1/2)` 上因 `Nat` 时刻下 `seen 0 1 = 0` 无法以零步启动纯二周期而以衰减暂态趋向二周期」，属 `Nat` 索引双组延迟编码的既定数学事实（已在 `Fm10eRegression.lean` 核验），不构成签名缺陷。

---

## 5. 程序性条件核查

票 `#2322` 票面写明「分工与协议同声明包甲」。声明包甲（`#2320`）票面与过程手册 `FM-MASTER-PLAN-v2.md` 第 3.4 节规定的程序性条件包括：盲写简报只用手册 3.4 固定模板且原文贴进票里备查；封存双方 head SHA 之后才揭示推送。核查证据如下：

### 5.1 盲写简报是否用固定模板

结论：**未严格逐字沿用手册 3.4 原模板，且未将实际发送的逐字简报贴入票面**。

具体证据：
1. 手册 3.4 固定模板（`FM-MASTER-PLAN-v2.md:622-631`）要求「主控只填尖括号里的四项，不加别的内容」「简报原文贴进票里备查」，原模板限定产出在 `formal_math/Chan/Defs`、验收写「每个定义可判定或给出可判定实例」。
2. `origin/pack/fm10e`（`3c1fd5e022`）的 `pack/fm10e/README.md:11-20` 对该模板进行了包内适配改写：将产出范围扩为 13 个文件（含 `Chan/Proxy`、`Chan/Defs/Dynamics`、`Chan/Defs/Limits`、`Chan/Hypotheses`、`ChanDyn`），将验收改写为「力度四参数与假设五项齐备且不设默认值」。
3. `#2322` 评论 4（`2026-11-28T03:18:21Z`）贴出的是摘要式启动公告（分点列明上游基线、引文包、甲乙角色与统一约束），**未贴出实际发送给甲方和乙方的逐字简报正文**。
4. 角色分工亦与 `#2320` 票面（甲方 SafeCode Fable `high`、乙方 Mac Astra `xhigh`、对撞 Sol）不同：`#2322` 实际采用甲方 Anthropic `claude-opus-5-5-high`（本地独立 swarm 工位）、乙方 OpenAI `gpt-6.2-astra xhigh`（Mac 本机独立 `codex exec`）、对撞官为第三方 Google `gemini-4-neon-xhigh`（跨三大家族隔离）。

### 5.2 是否先封存双方 SHA 再揭示

时间线核查表（统一换算为 UTC；提交时间取自 `git log --format="%H %ai %ci"`，评论时间取自 GitHub API `createdAt`）：

| 步骤 | 对象 | UTC 时间戳 | 精确 SHA / 证据 |
|---|---|---|---|
| 1 | `pack/fm10e` 提交 | `2026-11-28T00:25:06Z` | `3c1fd5e022a34bfd9683e28a86569ad81f0b6cfa` |
| 2 | `#2322` 评论 3（封存引文包） | `2026-11-28T00:25:37Z` | 写入 `3c1fd5e022a34bfd9683e28a86569ad81f0b6cfa` |
| 3 | `#2322` 评论 4（启动盲写） | `2026-11-28T03:18:21Z` | 声明双 SHA 封存前不推送远端 |
| 4 | 乙方 Astra 盲写提交 | `2026-11-28T03:29:24Z` | `b2bfc504fcb2a6a29c664f46c8e3f89abce65c06` |
| 5 | 甲方 Opus 盲写提交 | `2026-11-28T03:40:29Z` | `d722b1703fecbdcd23458f671b6831f470049904` |
| 6 | `#2322` 评论 5（封存双方 SHA） | `2026-11-28T03:41:10Z` | 距甲方提交 41 秒，写入双方完整 40 位 SHA |
| 7 | 第三方对撞报告提交 | `2026-11-28T03:58:51Z` | `669f65cdb3d61e53528b421d6375777b6e68db5a` |
| 8 | `#2322` 评论 6（归档对撞报告） | `2026-11-28T04:00:09Z` | 绑定双方封存 SHA |

核查结论：
- 已知时间戳链条严格递增且自洽，远端 `origin/blind/fm10e-opus` 与 `origin/blind/fm10e-astra` 的当前头提交至今与评论 5 封存的 40 位 SHA 完全一致（无封存后改稿）。
- **核验边界（未核实项）**：查询 GitHub 仓库 Events API（`repos/Newchanlun/NewChanlun/events`）已无 `2026-11-28` 当日 `PushEvent` 记录，因此「两条盲写分支的实际 `git push` 时刻晚于 `2026-11-28T03:41:10Z`」仅由评论 5 自述与时间线顺序支持，缺乏服务端推送日志独立复核。

---

## 6. 关票还差什么（事实清单与补法建议）

以下仅逐条列清验收满足情况与缺口补法，不代主控下「是否可以关票」的裁决。

### 6.1 今天主干上已满足的验收条件

1. **定义对三分类覆盖**：接口约束页 13 文件 81 个点名公开定义逐对给出 `EQUIV`（31）、`SEPARATED`（43）或 `UNDECIDED`（7）结论，无遗漏；7 项 `UNDECIDED` 与外部候选轴 `U-8` 已由 Fable 5.2 出具正式裁定并落入融合声明。
2. **力度四参数与五条假设无默认值**：四参数（窗口、势函数、读法、端点约定）与五条假设（活性、惯性、衰竭、回复、柱组对称单峰）在今天主干上全部齐备，声明层与证明层零默认值、零 `Inhabited`/`default` 实例。
3. **业务模块入主干与门禁就位**：13 个 FM-10e 业务模块已由 PR `#2451` 合入 `origin/main`；受锁域（`Chan.Defs.Dynamics.*` 383 条、`Chan.Defs.Limits.*` 10 条、`Chan.Hypotheses.*` 122 条）已入 `statement-lock.json`；`ChanDyn` 已入 `lakefile.toml` 默认目标并在 `precheck.py` 放行。

### 6.2 尚未满足或存在缺口的项与补法建议

| 缺口编号 | 缺口事实 | 补法建议（交主控裁定，本盘点未执行） |
|---|---|---|
| `G1` | **分离见证未入主干**（继承 `#2320`「分离路径按手册 3.4 的分离裁定入库」）：`origin/audit/fm10e-collision` 的 18 条 `Fm10eSeparation.lean` 定理不在主干；另有 16 组对撞见证（含 `W17`/`W23`/`W24`/`W26` 四个未定轴见证）没有盲写双稿内核分离定理。 | 二选一：(a) 另开 `audit` 票将核心 B 类歧义分离见证（尤其 `W5`/`W9`/`W13`/`W15`/`W17`/`W23`/`W24`/`W26`）整理移入主干 `Chan/Audit/Separation/`（注意若直接移植旧 `Fm10eSeparation.lean`，需核对 `#2500` 对 `Seg`/`DirectedEndpoints` 改动的影响）；或 (b) 在台账 `HISTORY.md`/`formalization.yaml` 明文登记 18 条盲写双稿分离定理留存远端证据分支 `origin/audit/fm10e-collision` 不再整文件迁入，并对缺内核定理的 16 组见证登记边界。 |
| `G2` | **6 项核心留待项在主干仍未解决且缺少统一跟踪票**：`L1`（`K-3` 参照集）、`L2`（`Divergence.lean:375` 第二支 `since = z.start`）、`L3`（`checkedChain` 右端点）、`L4`（`BoundedTerminationSpec` 跨层同界）、`L5`（`K-7` 小转大接线）、`L6`（`firstPoint` 连接段 `Seg.dir` 与 `closingDir?` 不对称）均未解决，且除 `#2479` 涉及小转大部分归类外，主干台账与 tracker 未给这 6 项逐一挂票。 | 在 `#2293` 下为这 6 项开立（或归并到明确的）后续研究/声明票，并在 `formalization.yaml` 与 `HISTORY.md` 对应 B 条目（B-15、B-18、B-20、B-21、B-24 等）补记未决状态与票号指针。 |
| `G3` | **其余清点出的未决/待办项尚未挂账**：`L10`（`DivReachedHull` 审计对照）、`L11`（`ReturnUnderBudgetStmt` 内核否证）、`L12`（`PullbackHyp` 与 `WellBoundedRange` 互斥审计定理）、`L13`（`L_break`/`L_avg` 对照定义入审计/探索库）、`L14`（7 条待证引理与 3 条 `divJudge` 义务证明）、`L15`（深度 ≥ 1 具体镜像实例）。 | 写入后续 W4 对应节点（FM-40/41/42/50/52）的建票范围或 `#2296` 冻结台账的未决清单，确保关 `#2322` 后不丢失。 |
| `G4` | **程序性协议与手册 3.4 存在三处形式偏差**：(a) 盲写简报原文未逐字贴票且模板经适配改写；(b) 分工改用 Opus/Astra/Neon，且 31 个 `EQUIV` 对未在 `Chan/Proofs/` 产出双稿等价 Lean 证明；(c) 盲写分支远端推送时刻无服务端日志独立佐证。 | 由主控在关票记录中明文核准或登记上述偏差（说明跨三大家族隔离与时间线自洽已满足防泄题实质，以及声明期不产 `Chan/Proofs/` 等价证明的统一口径）。 |
| `G5` | **测试助手存在一处缺省预算形参**：`ChanTest/DynamicsCrossingWitnesses.lean:227` 的 `marketC` 形参写有 `(budget : ℚ := 1)`（三处调用均显式传 `1`，位于测试层非声明层）。 | 无需单独修改，关票记录注明「声明层与证明层零默认值；测试层仅 `marketC` 有一处未省略调用的缺省形参」即可。 |

---

## 7. 给 `#2296` 冻结用的清单（本包范围内主干仍未定、以参数或显式假设保留的声明）

下表列出本包（M16 至 M19a 与 M19b）范围内，今天主干（`55337a31d0`）上语义仍然未定、以显式参数、并列变体或显式 `Prop` 假设保留的声明及出处票号：

| 类别 | 主干声明名与位置（相对 `formal_math/`） | 保留形式与未定内容 | 出处票号 |
|---|---|---|---|
| 力度四参数与无默认接口 | `ForceWindow`（`Chan/Defs/Dynamics/Potential.lean:14`）、`CausalPotential`（`:38`）、`ReadingKind`（`ForceSpec.lean:13`）、`EndpointConv`（`:19`）、`ForceSpec`（`:25`）、`ForceRecipe`（`:33`） | 窗口、势函数、读法、端点约定四参数全显式传入、零默认值；不预选默认力度势或读法 | `#2295`（分叉 3）、`#2322`（`U-8`） |
| 力度比较等号开关 | `ForceCompareMode`（`Chan/Defs/Dynamics/ForceSpec.lean:103`） | `strict`（`<`）与 `nonStrict`（`≤`）并列，由调用方显式选择 | `#2322`（`051:246` 二级旁证） |
| 结构内蕴力度无默认实例 | `impulseIn`、`impulsePre`、`impulseZero`、`RestImpulseReadings`、`impulseFromRest`（`Chan/Defs/Dynamics/StructImpulse.lean:43-68`） | 不设默认实例，`impulseFromRest` 同时返回末态速度与正变差两读数；与外部 `L_break`/`L_avg` 的默认值裁定留 FM-42 | `#2295`（分叉 3）、`#2322`（`U-8`） |
| 均线平均力度并列口径 | `maAvgForce`、`maSignedAvgForce`、`MaSameSide`（`Chan/Proxy/MaArea.lean:27-42`） | 无向主口径与带号恒等式口径并列；跨吻窗仅为代数延拓，需调用方显式带 `MaSameSide` | `#2322`（`U-1`） |
| 盘整背驰双窗显式指名 | `ConsolDiv`、`ConsolDivEntry`、`ConsolDivRepeat`（`Chan/Defs/Dynamics/Divergence.lean:274-290`） | 入枢窗与再离窗由 `spec.window` 显式指名，互不兜底 | `#2322`（`U-2`） |
| 背驰确认越沿/落核并列 | `DivConfirmed`（取 `DivCrossedCore`）、`DivCrossedCore`、`DivTouchedCore`（`Chan/Defs/Dynamics/Divergence.lean:318-337`） | 越沿为主口径，落核保留为更严具名变体 | `#2322`（`U-3`） |
| 区间套宽松/严格并列 | `NestedDivChain`、`StrictNestedDivChain`（`Chan/Defs/Dynamics/Divergence.lean:436-447`） | 跳层非严格包含为主口径，相邻真包含保留为字面理想档；另右端点是否为当下未定 | `#2322`（`U-4`） |
| 弱安全性窗内/无界并列 | `WeakSafetySpec`、`UnboundedWeakSafetySpec`（`Chan/Defs/Limits/Liveness.lean:77-94`） | 成枢完成时刻内为主口径，无限未来保留为对照口径；另 `buyNow` 参数化 | `#2322`（`U-5`） |
| 有界终结参数化规格 | `BoundedTerminationSpec`（`Chan/Defs/Limits/Liveness.lean:65-71`） | 对 `live`、`bound`、`pending`、`complete`、`promoted` 显式参数化（跨层同界仍未定） | `#2322`（`U-6`） |
| 五项动力学命名假设与线性对照 | `LivenessHyp`（`:16`）、`InertiaHyp`（`:26`）、`ExhaustionHyp`（`:32`）、`PullbackHyp`（`:40`）、`LinearPullbackHyp`（`:47`）、`SymUnimodalBarGroupHyp`（`:55`）、`DynamicsHypBundle`（`:91`）（均在 `Chan/Hypotheses/Dynamics.lean`） | 全为显式 `Prop` 命名假设，无默认值；一致正下界回复为主假设，线性回复单列对照 | `#2295`（分叉 2）、`#2322`（`U-6`, `U-7`） |
| B-17 显式经验假设 | `DivReturnsToCenterHyp`（`Chan/Hypotheses/Dynamics.lean:100-109`） | 对背驰判据 `divNow` 参数化，不带推力/回复前件，不由主干定义推出（仅由推力衰竭加一致正回复提供充分条件，见 `Chan/Proofs/DynamicsCrossing.lean`） | `#2322`（`U-3`, `U-7`）、`#2478`、`#2484`（PR `#2537`） |
| 第 30 课两市场前提 | `EfficientPriceMarket`（`:144`）、`NonIdenticalTrading`（`:151`）（`Chan/Hypotheses/Dynamics.lean`） | 显式 `Prop` 假设，且 `EfficientPriceMarket` 对估值函数 `value` 参数化 | `#2322` |
| M19b 研究库模型类与未决命题 | `WellModel` / `WellSymmetric` / `WellTimeInvariant` / `WellBoundedRange` / `CoastingZeroThrust` / `FallsFromRest` / `WellInward`（`ChanDyn/Well.lean`）；`ThrustModel` / `BudgetBound` / `BoundedReturn` / `BoundedCrossingReturn` / `ReturnUnderBudgetStmt`（`ChanDyn/Thrust.lean`）；`MultiCenterField` / `NearestCenterDominates` / `FieldInward`（`ChanDyn/Field.lean`）；`AsyncAgentSystem` / `AsymptoticStable` / `PriceAsymptoticStable`（`ChanDyn/Agents.lean`） | 独立研究库（不在 `statement-lock.json` 锁域内）；其中 `ReturnUnderBudgetStmt` 已有过冲反例待 FM-52b 否证，模型 B 全状态与叠加价两种渐近稳定并列 | `#2295`（分叉 6）、`#2322`、`#2296`（P0-6） |

---

## 8. 发现的与票上评论所述不符的事实

1. **引文包 `pack/fm10e` 提交说明条数笔误**：`origin/pack/fm10e`（`3c1fd5e022`）的 git commit message 写「72 条准入表硬证据 + 8 条二级旁证」，而 `#2322` 评论 3 与实际文件 `pack/fm10e/citations.jsonl` 统计均为 `tier 1 = 73`、`tier 2 = 8`（共 81 条）。
2. **评论 4 未贴出手册 3.4 固定模板逐字简报**：评论 4 称按手册 3.4 节登记盲写简报，但仅贴出摘要式启动说明，未贴出逐字发送的简报正文；`pack/fm10e/README.md` 中的模板相对手册 3.4 原模板亦经过范围与验收适配改写；分工实际改为 Opus / Astra / Neon 而非声明包甲的 Fable / Astra / Sol。
3. **评论 7 与评论 9 对 `decl/fm10e-dyn` 公开声明总数变化未同步报数**：评论 7 报告 `5b20966444` 含 148 个公开声明，评论 9（`d2d2fad1d0`）未报新总数；实核 `d2d2fad1d0` 在 R1/R2 对齐期间净增 10 个公开声明，共 158 个顶层公开声明。
4. **评论 6 与评论 8 对缺失内核分离定理的见证范围披露不完整**：评论 8 仅提到 `W17`/`W23`/`W24`/`W26` 尚无对应分离定理；实际核查 `audit/fm10e-collision` 的 `Fm10eSeparation.lean` 共 18 条 `sep_*` 定理，除上述 4 组外，还有 12 组（`W3, W8, W10, W12, W18a/W18b, W20, W21, W22, W28a, W30, W31, W33`，合计 16 组）仅在对撞报告中纸面验算，无盲写双稿内核分离定理。
5. **评论 9 所记状态落后于当前主干**：评论 9（`2026-11-28`）仍记等待 `#2296` 冻结与合入、`ChanDyn/` 待放行、`DivReturnsToCenterStmt` 为条件命题；今天主干（`55337a31d0`）上 13 个业务模块已由 `#2451` 合入、`ChanDyn/` 已放行、`DivReturnsToCenterStmt` 已由 `#2484`（PR `#2537`）删去并替换为经验假设 `DivReturnsToCenterHyp`，而 `audit/fm10e-collision` 的 18 条分离定理尚未移植入主干。
6. **评论 6 对 `[061:26]` 在 `U-2` 中的归类偏差**：评论 6（沿用对撞报告）把 `[061:26]` 仅挂在选项 B（再离窗）名下；`RULINGS.md` §2.2 已实核 `[061:26]` 通则覆盖两窗且其自身示例 `55-60` 与 `65` 开始段实为入枢窗。

---

## 9. 未做完或未核实的事项清单

1. **盲写分支实际远端推送时间戳（未核实）**：GitHub Events API 中已查不到 `2026-11-28` 的 `PushEvent`，故「盲写分支 `git push` 严格晚于评论 5 封存时刻 `2026-11-28T03:41:10Z`」仅由时间线自洽与评论自述支持，未能由服务端推送日志独立复核。
2. **31 个 `EQUIV` 定义对的 Lean 内核等价证明（未做，属原交付缺口）**：本盘点仅核实了 31 对在对撞报告中的分类结论与融合去向，未为盲写双稿补写 31 条 Lean 等价证明。
3. **`Fm10eSeparation.lean` 在今天主干 `55337a31d0` 上的编译兼容性（未做）**：因该文件不在主干且上游 `Seg`/`DirectedEndpoints` 已由 `#2500` 变更，本盘点仅核实其停留在 `origin/audit/fm10e-collision` 并逐条核对 18 条定理名与行号，未尝试将其移植到今天主干重编。
4. **`BoundedTerminationSpec`（`L4`）与 `K-7` 小转大接线（`L5`）的内核见证（未构造）**：这两项属于接口形参设计选择与未接线功能缺口，无单点布尔反例可替代设计裁定，故按主干源码逐行取证未另造冗余见证。
5. **镜像分支 `wip/fm-pre-research-mirror` 未实际收入 `pre-research/fm-close-2322/`**：已按指示执行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-close-2322"`，脚本返回 `PUSHED branch=wip/fm-pre-research-mirror sha=61208ec383298baa6b535a2336c3a192b49afcc8`；但实核脚本第 65 行过滤条件为 `p.name.startswith("fm-pre-") or p.name.startswith("fm33-pre-")`，且核验提交树 `git ls-tree` 仅含 67 个 `fm-pre-*`/`fm33-pre-*` 目录，不含 `pre-research/fm-close-2322/`。因共享脚本有并发盘点任务使用，本盘点未擅自修改脚本，特此如实回报，并在回复正文提供全文。
