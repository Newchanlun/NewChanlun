# #2634 猜想第三批壬研究报告：期权 K 线与正股 K 线上的缠论结构何时一致

## 1. 任务元数据与环境记录

| 项目 | 记录值 |
| :--- | :--- |
| 关联议题 | `#2634`（猜想第三批壬） |
| 仓库与分支 | `Newchanlun/NewChanlun`，分支 `lab/conj3-kline`（仅推送分支，未开 PR） |
| 基线提交 | `be33c71054fd4473c18ef4f9968ebc760bcebbd5` |
| 分支头提交 | `43de74e473b2aff4e47a5337f2554c9e59a3325c` |
| Lean 工具链 | `v4.36.0`（`aarch64-unknown-linux-gnu`，`LEAN_NUM_THREADS=4`） |
| 台账状态 | `LAB GREEN OK 945`（基线 691 条，本批新增 254 条：143 条公开已证定理 + 104 条私有辅助引理 + 7 条已否证陈述，0 条未决） |
| 新增主题说明 | 新增主题 `Base`（`ChanLab/Proved/Base/OrderInvariance.lean`），承载主线 K 线包含、局部顶底分型、成笔与线段基底 `segmentBase` 的严格保序嵌入、对偶与同序型不变性；其余条目均归入已有主题 `Signal` |

### 磁盘余量记录（`df -h`）

任务启动前（Mac 宿主与 OrbStack）：
- `/` 与 `/System/Volumes/Data`：可用 25Gi
- `/Volumes/AgentStorage`：可用 19Gi
- `OrbStack:/OrbStack`（OrbStack `/dev/vdb1`）：总 112G，已用 89G，可用 24G

收尾提交后复查（`df -h / /Volumes/AgentStorage /Users/silencehan/OrbStack`）：
- `/`（`/dev/disk3s1s1`）：总 926Gi，已用 15Gi，可用 48Gi
- `/Volumes/AgentStorage`（`/dev/disk7s1`）：总 931Gi，已用 915Gi，可用 17Gi
- `OrbStack:/OrbStack`：总 111Gi，已用 66Gi，可用 46Gi

### 模型范围与边界声明

本批工作分两层建立期权定价模型，全部结论均只刻画**确定性定价模型与缠论结构算法在前提成立时的数学保证**，不评价交易策略盈亏，也不把序型空间上的比例解释为真实市场概率：
1. **模型无关希腊值层（`ℝ` + 拉格朗日中值定理）**：把期权定价面抽象为 $C(S, \tau, \sigma)$ 与 $P(S, \tau, \sigma)$，仅以偏导希腊值有界性（看涨 $\Delta \in [\delta_{\mathrm{lo}}, \delta_{\mathrm{hi}}] \subset (0, 1)$，看跌 $\Delta \in [\delta_{\mathrm{lo}}, \delta_{\mathrm{hi}}] \subset (-1, 0)$，$\Gamma > 0$，$|\Theta| \le \theta_{\mathrm{hi}}$，$|\text{Vega}| \le v_{\mathrm{hi}}$）作为前提。任何满足上述性质的连续模型（包括作为步数 $N \to \infty$ 连续时间参照的无股息 Black-Scholes 模型，以及二叉树连续极限）均适用该层全部定理。
2. **美式期权 CRR 二叉树实例层（`ℚ`）**：在 Lean 研究库内以有理数参数 $0 < d < R < u$、$K > 0$ 与风险中性概率 $p = (R - d)/(u - d)$ 完整定义美式 CRR（节点取立即行权与贴现继续持有之大者）及欧式 CRR 对照，并**无未决项地证出全部十组美式期权性质**（详见第 2 节）。Black-Scholes 仅在本报告中作为 $N \to \infty$ 连续极限参照提及，未在 Lean 中重复定义。
3. **不在本批范围内的现实因素**：真实期权盘口的买卖价差（bid-ask spread）、隐含波动率微笑/偏斜（IV smile/skew）随标的价格内生变化、深度价外与远月合约成交稀疏造成的跳价与无成交 K 线、分红与借券利率变化，均不在本批确定性模型范围内。

---

## 2. 交付文件与定理清单（含第三批癸 `lab/conj3-ratio` 对接表）

本批在 `formal_lab/ChanLab/` 下共新增 7 个文件，未改动任何已有 Lean 文件或 `formal_math/`：
1. `formal_lab/ChanLab/Proved/Base/OrderInvariance.lean`（主题 `Base`，22 条公开定理）：K 线包含规范化、局部顶底分型、成笔、线段特征序列状态机与 `segmentBase` 对严格保序嵌入（`mapBarEmb`）、对偶（`dualBar` + 翻转初始包含方向）与 `SameOrderType` 的完整不变性。
2. `formal_lab/ChanLab/Proved/Signal/OrderInvariance.lean`（主题 `Signal`，28 条公开定理）：任意满足 `InterfaceLaws` 块规则下的 `walkRow_dual`、`confirmedRow_dual`、贪心中枢、任意深度与起点的 `decompAtDepth?`、阶段 `phaseAt`、全部纯序买卖点（三类、类三类、震荡、确认震荡）、依赖保序力度判官的一类与二类买卖点，以及 K5 下单原始 K 线下标 `orderBarSpan?` / `orderBarLast?` 的全链路不变性与对偶镜像总定理。
3. `formal_lab/ChanLab/Proved/Signal/AmericanCRR.lean`（主题 `Signal`，68 条公开定理）：美式与欧式 CRR 二叉树定义与全部十组性质。
4. `formal_lab/ChanLab/Proved/Signal/OptionGreeksModel.lean`（主题 `Signal`，17 条公开定理）：模型无关希腊值层 K1/K2/K4 主定理、K3 到期内在价值截断 K 线与段列正面定理、与第三批庚 R1（`structural_stop_up_head`）对接定理，以及美式 CRR 实例层 K1/K2/K3 全链路推论。
5. `formal_lab/ChanLab/Proved/Signal/OptionCounterexampleCases.lean`（主题 `Signal`，8 条公开定理）：K3 与 K4 最小反例的 `decide +kernel` 内核见证与辅助构造。
6. `formal_lab/ChanLab/Refuted/Signal/IntrinsicTruncationPreservesStructure.lean`（主题 `Signal`，3 条已否证陈述）：K3 无条件保持中枢、切点、类三买的最小反例否证。
7. `formal_lab/ChanLab/Refuted/Signal/DriftPreservesStructure.lean`（主题 `Signal`，4 条已否证陈述）：K4 线性时间衰减与美式 CRR 衰减下中枢消失、类三买消失与类三买翻转类三卖的最小反例否证。

### 给第三批癸（`lab/conj3-ratio`）对接的美式 CRR 性质定理索引

命名空间统一为 `ChanLab.Signal.AmericanCRR`（模块 `ChanLab.Proved.Signal.AmericanCRR`），全部已证（0 条未决），核心定义包括 `CRRParams`、`crrEuro`、`crrAmer`、`euroCall`、`euroPut`、`amerCall`、`amerPut`、`callIntrinsic`、`putIntrinsic`、`secantDelta`、`nodeDelta`：

| 性质分组 | 精确 Lean 定理全名（`ChanLab.Signal.AmericanCRR.*`） | 数学陈述与前提 |
| :--- | :--- | :--- |
| 1. 单调性（弱单调） | `amerCall_mono`、`euroCall_mono`、`amerPut_anti`、`euroPut_anti` | 对任意 `P : CRRParams` 与步数 `n`，看涨对 `S` 单调不减，看跌对 `S` 单调不增 |
| 2. 严格单调充分条件 | `amerCall_strictMono_of_reachable`、`amerPut_strictAnti_of_reachable` | 看涨：`S₁ < S₂` 且 `P.K < P.u ^ n * S₂` 则 `amerCall P n S₁ < amerCall P n S₂`；看跌：`S₁ < S₂` 且 `P.d ^ n * S₁ < P.K` 则 `amerPut P n S₂ < amerPut P n S₁` |
| 3. 差分 `Δ` 界 | `amerCall_lipschitz`、`amerCall_secantDelta_mem`、`amerCall_nodeDelta_mem`、`amerPut_lipschitz`、`amerPut_secantDelta_mem`、`amerPut_nodeDelta_mem` | 看涨割线与节点 `Δ ∈ [0, 1]`；看跌割线与节点 `Δ ∈ [-1, 0]` |
| 4. 对 `S` 凸性与离散 `Γ ≥ 0` | `amerCall_convex`、`amerPut_convex`、`amerCall_secantDelta_mono`、`amerPut_secantDelta_mono`、`amerCall_secondDiff_nonneg`、`amerPut_secondDiff_nonneg` | `amerCall` 与 `amerPut` 关于 `S` 凸；割线 `Δ` 关于 `S` 单调不减；等距二阶差分非负（离散 `Γ ≥ 0`） |
| 5. 价值上下界 | `amerCall_ge_intrinsic`、`amerCall_le_spot`、`amerCall_bounds`、`amerPut_ge_intrinsic`、`amerPut_le_strike`、`amerPut_bounds` | `0 ≤ S` 时 `max(S - K, 0) ≤ amerCall ≤ S` 且 `max(K - S, 0) ≤ amerPut ≤ K` |
| 6. 无股息美式看涨不提前行权 | `amerCall_eq_euroCall` | `1 ≤ P.R` 且 `0 ≤ S` 时 `amerCall P n S = euroCall P n S` |
| 7. 正利率美式看跌提前行权区 | `amerPut_earlyExercise_eq`、`amerPut_earlyExercise_exists` | `1 < P.R`、`0 < S` 且 `S ≤ P.K * (1 - 1 / P.R)` 时，对任意步数 `n + 1` 有 `amerPut P (n + 1) S = P.K - S`（存在非空提前行权区） |
| 8. 欧式平价与美式平价不等式 | `euro_putCallParity`、`amer_putCallParity_bounds` | 欧式：`euroCall - euroPut = S - K / R^n`；美式（`1 ≤ P.R` 且 `0 ≤ S`）：`S - K ≤ amerCall - amerPut ≤ S - K / R^n` |
| 9. 剩余步数单调与时间价值非负 | `crrAmer_step_mono`、`crrAmer_step_mono_le`、`amerCall_step_mono`、`amerPut_step_mono`、`amerCall_timeValue_nonneg`、`amerPut_timeValue_nonneg` | `1 ≤ P.R` 且 `m ≤ n` 时 `amerCall P m S ≤ amerCall P n S`、`amerPut P m S ≤ amerPut P n S`；时间价值恒非负 |
| 10. 看涨有效杠杆 `Ω ≥ 1` | `amerCall_nodeLeverage_ge_one`、`amerCall_secantLeverage_ge_one`、`amerCall_at_zero` | `0 < S`、`0 < amerCall P n S`（节点版为 `n + 1` 与 `1 ≤ P.R`）时，节点与割线有效杠杆 `Ω = Δ * S / C ≥ 1` |
| 11. 到期退化 | `amerCall_zero_steps_eq_intrinsic`、`amerPut_zero_steps_eq_intrinsic` | `n = 0` 时分别退化为 `max(S - K, 0)` 与 `max(K - S, 0)` |

---

## 3. 五条猜想（K1 至 K5）的精确陈述、结论与核心定理

| 猜想 | 结论 | 是否到 K 线层 | 核心定理 / 否证条目 |
| :--- | :--- | :--- | :--- |
| K1 单调同构 | 已证（固定时刻与隐波前提下） | 是（完整到 K 线包含/分型/笔/线段/全塔/信号/下单下标） | `ChanLab.Signal.kline_orderEmb_full_invariance`、`ChanLab.Signal.OptionGreeks.k1_greeks_call_fixed_invariance`、`ChanLab.Signal.OptionGreeks.k1_amerCall_crr_fixed_step_invariance` |
| K2 看跌对偶 | 已证（固定时刻与隐波前提下；美式看跌提前行权区内跨步数亦成立） | 是（同上） | `ChanLab.Signal.kline_strictAnti_full_mirror`、`ChanLab.Signal.OptionGreeks.k2_greeks_put_fixed_mirror`、`ChanLab.Signal.OptionGreeks.k2_amerPut_crr_fixed_step_mirror`、`ChanLab.Signal.OptionGreeks.k2_amerPut_crr_earlyExercise_exact_mirror` |
| K3 内在价值截断 | 正面已证（低点 `≥ K` 与第三批庚 R1 保护窗口对接）；无条件保持已否证 | 是（正面到 K 线层，反例在段列层） | 正面：`ChanLab.Signal.OptionGreeks.k3_intrinsic_kline_invariance`、`k3_structural_stop_guard_window_invariance`、`k3_amerCall_crr_expiry_invariance`；否证：`ChanLab.Signal.IntrinsicTruncationPreservesCenters` / `Cuts` / `PseudoThirdBuy` |
| K4 时间与隐波漂移 | 正面给出模型无关 MVT 充分条件并已证；无条件保持已否证（含 4 步美式 CRR 直接反例） | 是（正面到 K 线层，反例在段列层） | 正面：`ChanLab.Signal.OptionGreeks.greeks_mvt_pair_strict`、`k4_greeks_mvt_kline_invariance`、`ChanLab.Signal.kline_sameOrderType_full_invariance`；否证：`ChanLab.Signal.TimeDriftPreservesCenters`、`AmerCRRTimeDriftPreservesCenters`、`TimeDriftPreservesPseudoThirdBuy`、`DriftNeverFlipsThirdBuyToThirdSell` |
| K5 下单位置 | 一致条件成立时已证同一根原始 K 线下单；条件不成立时按 K4 读数刻画先后与漏报规律 | 是（`orderBarLast?` 直接追踪到原始 K 线尾下标） | `ChanLab.Signal.orderBarLast?_mapEmb`、`orderBarLast?_dual` 及 K1/K2/K3/K4 主定理末分量 |

### 各猜想精确前提与细节说明

1. **K1（单调同构）**：
   - 模型无关层：给定 `M : CallGreeksSurface` 及**固定** `τ, σ : ℝ`，由 `greeks_call_strictMono_fixed` 知 `S ↦ M.price S τ σ` 严格递增。对任意 K 线列 `xs : List (Bar ℝ)`、任意初始包含策略 `policy`、笔规则 `pr`、起点 `start`、线段配置 `cfg`、中枢口径 `pol`、满足 `InterfaceLaws` 的块规则 `r`（包含默认九段规则 `carryNineRule CarryNineParams.default`）、粗粒化方向策略 `dir`、任意塔层深度 `depth` 与起点 `origin`，正股 K 线图与期权 K 线图的 K 线包含、分型、笔、线段（`segmentBase`）、全层规范切点 `canonicalCuts`、深度分解 `decompAtDepth?`、阶段 `phaseAt`、三买/三卖/类三买/类三卖/震荡买卖/确认震荡买卖，以及 K5 落单原始 K 线下标 `orderBarLast?` 逐项完全相同。
   - 美式 CRR 实例层：固定剩余步数 `n` 且所有正股 K 线满足可达实值条件 `P.K < P.u ^ n * b.lo`（使 `amerCall P n` 在涉及的价格域上严格递增），上述全链路一致性同样成立（`k1_amerCall_crr_fixed_step_invariance`）。
   - **前提边界**：该同构严格依赖「同一剩余期限 `τ`（或同一剩余步数 `n`）且同一隐含波动率 `σ`」。此外，一类买卖点（`firstPoint`）与二类力度判定（`secondStrength?`）额外依赖力度判官在嵌入下等价（`firstPoint_mapEmb`、`secondStrength?_mapEmb`）；若使用原始价格绝对差幅代理（`ampStrengthNat/Int`）而非纯序或保序归一化力度，则非线性凸函数 `C(S)` 仍可能改变两段幅度之比。
2. **K2（看跌对偶）**：
   - 模型无关层（`k2_greeks_put_fixed_mirror`）与美式 CRR 固定步数层（`k2_amerPut_crr_fixed_step_mirror`，前提 `P.d ^ n * b.hi < P.K`）：看跌 K 线高低互换，且初始包含方向取对偶翻转 `policy.initial.flip` 时，全层切点 `canonicalCuts`、阶段 `phaseAt` 与 K5 落单下标 `orderBarLast?` 完全不变，买点与卖点严格一一互换。
   - **美式看跌提前行权区跨步数精确对偶**（`k2_amerPut_crr_earlyExercise_exact_mirror`）：当 `1 < P.R` 且所有正股 K 线全程落入提前行权区 `0 < b.lo ∧ b.hi ≤ P.K * (1 - 1 / P.R)` 时，由 `amerPut_earlyExercise_eq` 可知 `amerPut P n S = P.K - S` 与剩余步数 `n` 无关；因此即使每根 K 线对应不同的剩余步数 `steps : List Nat`，看跌图与正股图依然全链路严格对偶。
3. **K3（内在价值截断与第三批庚 R1 对接）**：
   - 正面边界实际比「严格大于 `K`」略紧一步：只要所有正股 K 线低点满足 `K ≤ b.lo`（包括触及 `K`），`max (S - K) 0 = S - K` 即与严格保序平移一致，全链路结构与 K5 落单下标完全相同（`k3_intrinsic_kline_invariance`）；特别地，美式 CRR 在 `n = 0` 时退化为该定理（`k3_amerCall_crr_expiry_invariance`）。
   - 与第三批庚 R1（`structural_stop_up_head`）对接（`k3_structural_stop_guard_window_invariance`）：在默认九段规则下，若正股前缀 `xs` 的首块尾 `j` 确立向上离开且对应最大延伸中枢外缘顶 `GG = zMax.zZone.hull.hi` 满足 `K ≤ GG`，且延展列 `ys` 在 `j` 及其后每段低点均严格高于 `GG`，则不仅首块切点仍冻结于 `j`，而且整个保护窗口 `ys.drop j` 内的内在价值截断段列与正股段列具有完全相同的切点行与深度 0 全套纯序信号。
   - 否证：一旦存在正股低点严格低于 `K`（同时另一端点 `≤ K`），截断制造 `0` 处并列，3 段即破坏中枢、4 段即改变切点、5 段即令类三买消失。
4. **K4（时间价值与隐波漂移）**：
   - **模型无关中值定理充分条件**（`greeks_mvt_pair_strict`、`greeks_mvt_sameOrderType`、`k4_greeks_mvt_kline_invariance`）：对任意一对严格有序的端点 $p < q$（分别位于第 $i$ 根状态 $(\tau_i, \sigma_i)$ 与第 $j$ 根状态 $(\tau_j, \sigma_j)$），若满足
     $$\delta_{\mathrm{lo}} \cdot (q - p) > \theta_{\mathrm{hi}} \cdot |\tau_j - \tau_i| + v_{\mathrm{hi}} \cdot |\sigma_j - \sigma_i|$$
     且任意相等端点 $p = q$ 保持像相等（$C(p, \tau_i, \sigma_i) = C(q, \tau_j, \sigma_j)$），则两列 K 线同序型（`SameOrderType`），进而全链路从包含到全层切点、阶段、纯序买卖点与 K5 下单下标完全一致。看跌对称版 `put_greeks_mvt_pair_strict` 将 $\delta_{\mathrm{lo}}$ 换为 $-\delta_{\mathrm{hi}} > 0$。
   - 否证：即使固定时刻单调且全程实值 $S \ge K$，跨时刻衰减仍可颠倒端点次序（包括 4 步美式 CRR 核验反例 `AmerCRRTimeDriftPreservesCenters_refuted`）。
5. **K5（下单位置）**：
   - 在 K1、K2（对偶）、K3、K4 的一致前提成立时，对任意层深与切点 `cut`，正股图与期权图的 `orderBarLast? d cut` 逐位相等，因此「看正股 K 线出信号、在期权上下单」与「看期权 K 线出信号、在期权上下单」落在同一根原始 K 线上。
   - 一致条件不成立时，基于 K4 美式 CRR 200 步数值读数刻画先后、漏报与 $\Omega$ / $|\Delta|$ 分布（详见第 5 节）。

---

## 4. 证伪方法、范围、种子与最短反例

### 4.1 引擎一致性核对与正例证伪扫描

1. **C/Python 引擎与 Lean 内核对拍**：在 Mac 本地用 C 实现 200 步美式 CRR 定价器与 `carryNineRule CarryNineParams.default` 的 `walkRow` + `certifyStage .maxExt` 信号求值器，随机及边界抽取 202 条 4 至 9 段与 15 段序列，通过 Lean 核对脚本逐条比对切点列与 6 位纯序信号位图，结果 `CHECKED 202 MISMATCHES 0`。
2. **正例（K1/K2/K3 满足前提时）无反例验证范围**：
   - 3 至 9 段全量稠密交替折线（`zigzag` 序型空间）：
     - 3 段：22 条（0 差异）
     - 4 段：102 条（0 差异）
     - 5 段：562 条（0 差异）
     - 6 段：3,618 条（0 差异）
     - 7 段：26,586 条（0 差异）
     - 8 段：219,798 条（0 差异）
     - 9 段：2,018,686 条（0 差异）
     - 3 至 9 段全量合计 **2,269,374 条**，K1 固定步数美式看涨、K2 固定步数美式看跌对偶、K3 `K ≤ min` 均 **0 差异**。
   - 10 段前件过滤穷举（首段向下、前 4 点成中枢且向上离开后第 5 至 10 段全程严格高于 `GG` 的结构保护窗口延展，叠加 K1/K2 与保护窗口 K3 `K = GG`）：共 **3,930 条**，**0 差异**。
   - 12 至 17 段随机样本（每长度 5,000 条，独立固定种子 `263412`、`263413`、`263414`、`263415`、`263416`、`263417`）：合计 **30,000 条**，**0 差异**。

### 4.2 最短反例清单与缠论读法

以下反例中，K3 三条与 K4 四条已全部以 `decide +kernel` 形式化入 `ChanLab.Refuted.Signal`；另附 200 步美式 CRR 实际参数下的数值最短反例作对照：

| 编号与性质 | 段数 | 正股端点序列 | 映射参数与期权端点 | 结构差异 | 缠论读法与操盘含义 |
| :--- | :---: | :--- | :--- | :--- | :--- |
| K3-1 中枢凭空生成（Lean 已入库 `IntrinsicTruncationPreservesCenters`） | 3 | `[1, 0, 3, 2]` | `K = 2`，`max(S-2, 0)` 得 `[0, 0, 1, 0]` | 正股 0 中枢；期权 1 中枢（`[0, 0]`） | 正股第 0 段 `[0, 1]` 与第 2 段 `[2, 3]` 明显分离无重叠，是快速脱离的上涨走势；但因期权在 `S ≤ 2` 全被压成 `0`，原本分离的三段在 `0` 处强行相交，在期权图上凭空造出一个伪中枢。 |
| K3-2 切点消失（Lean 已入库 `IntrinsicTruncationPreservesCuts`） | 4 | `[0, 1, 0, 3, 2]` | `K = 2`，得 `[0, 0, 0, 1, 0]` | 正股切点 `[3]`；期权切点 `[]` | 正股前三段 `[0, 1]` 构成中枢并由第 3 段 `[0, 3]` 向上强脱离给出切点 3；期权前两段压扁成 `[0, 0]` 后第 3 段回落再触 `0`，拖入延伸而切点消失。 |
| K3-3 类三买消失（Lean 已入库 `IntrinsicTruncationPreservesPseudoThirdBuy`） | 5 | `[1, 0, 1, 0, 3, 2]` | `K = 2`，得 `[0, 0, 0, 0, 1, 0]` | 正股切点 `[4]`、类三买 `[5]`；期权切点 `[]`、类三买 `[]` | 正股在 `[0, 1]` 中枢震荡后突破至 `3` 再回踩 `2 > ZG = 1` 形成标准类三买；期权因行权价 `K = 2` 吞掉回踩价差，回踩点跌回 `0 = ZG`，把三买活生生抹成中枢延伸。 |
| K4-1 线性衰减中枢消失（Lean 已入库 `TimeDriftPreservesCenters`） | 3 | `[0, 1, 0, 1]` | `10S - 4t`，得 `[0, 6, -8, -2]` | 正股 1 中枢；期权 0 中枢 | 正股原地横盘震荡形成 `[0, 1]` 中枢；期权因每段扣减时间价值，第 2 段高点 `-2` 跌穿第 0 段低点 `0`，正股横盘在期权图上变成单边无中枢下跌。 |
| K4-2 美式 CRR 衰减中枢消失（Lean 已入库 `AmerCRRTimeDriftPreservesCenters`） | 3 | `[10, 11, 10, 11]`（全程 `S ≥ K`） | 4 步美式 CRR `u=3/2, d=1/2, R=1, K=10`，`n=4,3,2,1`，得 `[545/128, 137/32, 25/8, 13/4]` | 正股 1 中枢；期权 0 中枢（严格交替） | 即使标的始终处于平值/实值（从未触发 K3 截断），仅凭美式 CRR 步数从 4 减到 1 的时间价值耗损，期权第 2 段高点 `3.25` 就低于第 0 段低点 `4.258`，正股标准盘整中枢在期权图上彻底消失。 |
| K4-3 200 步美式 CRR 中枢消失（数值对照） | 3 | `[1, 2, 0, 1]`（`S = 100 + pts`） | 美式看涨 `K=110, T₀=30d, σ=40%, r=4%`，得 `[2.216, 2.428, 1.801, 1.970]` | 正股 1 中枢；期权 0 中枢 | 真实 200 步日线美式价外看涨，正股 3 段成中枢，仅过 3 个交易日时间损耗就使第 2 段顶 `1.970` 低于第 0 段底 `2.216`，中枢消失。 |
| K4-4 类三买消失（Lean 已入库 `TimeDriftPreservesPseudoThirdBuy`） | 5 | `[1, 0, 1, 0, 3, 2]` | `10S - 4t`，得 `[10, -4, 2, -12, 14, 0]` | 正股切点 `[4]`、类三买 `[5]`；期权切点 `[]`、类三买 `[]` | 正股突破中枢后回踩不破 `ZG` 给出类三买；期权受时间衰减拖累，回踩点 `0` 跌回前中枢核内 `[ -4, 2 ]`，结构退化为中枢延伸，类三买漏报（200 步 CRR 同型反例：`[1,0,2,0,3,2]`，`K=110, T₀=30d, σ=40%`）。 |
| K4-5 盘整变三卖（数值对照 `k4_osc_to_p3s`） | 5 | `[0, 1, 0, 1, 0, 1]` | `10S - 3t`，得 `[0, 7, -6, 1, -12, -5]` | 正股无切点无三类点（纯震荡）；期权切点 `[4]`、类三卖 `[5]` | 正股只是三上三下的水平箱体震荡；期权在持续时间衰减下被拉斜成下降通道，第 5 段反弹不及前中枢下沿，直接走出伪三卖。 |
| K4-6 隐波下行致三买翻三卖（200 步 CRR 数值对照） | 6 | `[0, 1, 0, 3, 0, 3, 2]`（`dS=2`） | 美式看涨 `K=100, T₀=90d, σ=60%-4%t, r=4%` | 正股切点 `[5]`、类三买 `[6]`；期权切点 `[4]`、类三卖 `[5]` | 正股走完标准向上类三买；但因隐波连续下杀（Vega 负向冲击），期权反弹高点逐级下移，不仅丢失切点 6 的类三买，反而在切点 5 给出相反方向的类三卖。 |
| K4-7 纯时间衰减三买翻三卖（Lean 已入库 `DriftNeverFlipsThirdBuyToThirdSell`） | 8 | `[0, 1, 0, 1, 0, 1, 0, 3, 2]` | `10S - 3t`（200 步 CRR 同序列 `K=110, T₀=30d, σ=40%, r=4%` 亦复现） | 正股切点 `[7]`、类三买 `[8]`、全程无类三卖；期权切点 `[7]`、2 中枢、丢失类三买且切点 `[5]` 出现类三卖 | 正股长盘整后向上突破并回踩确认类三买；期权在盘整耗时过程中持续失血，先在切点 5 走出向下类三卖，随后即使正股突破也不再满足类三买。 |

---

## 5. 美式 CRR 200 步数值读数（K4 与 K5）

### 5.1 实验设置

- **定价模型**：200 步美式 CRR 二叉树（`N = 200`），标的价格映射 $S(t) = S_0 + \Delta S \cdot p_t$（$S_0 = 100$，日线逐段推进 1 个交易日 $\Delta\tau = 1/365$ 年，$\Delta S = 2.0$，等价于相邻端点最小价差 2%）。
- **参数网格**：共 744 组配置。
  - 期权类型：美式看涨（`call`）、美式看跌（`put`）；
  - 隐含波动率：$\sigma \in \{20\%, 40\%, 60\%\}$；
  - 初始剩余期限：$T_0 \in \{30, 90, 180\}$ 天；
  - 无风险利率：$r \in \{0\%, 4\%\}$；
  - 行权价档位：平值（`ATM`，看涨/看跌 $K = 100$）、价内 10%（`ITM10`，看涨 $K = 90$、看跌 $K = 110$）、价外 10%（`OTM10`，看涨 $K = 110$、看跌 $K = 90$）；另增设看跌深度价内 30%（`DEEP_ITM30`，$K = 130$，$r = 4\%$）作为美式提前行权区专项对照；
  - 隐波模式：恒定隐波（`const`）与随机游走隐波（`rw`，每日步长 $\pm 2\%$，夹紧在 $[5\%, 150\%]$，基种子 `263499`）。
- **数据集**：
  - `len8_full`：8 段全量 219,798 条（全网格 228 组）；
  - `len9_full`：9 段全量 2,018,686 条（60 组代表网格，覆盖全部 $\sigma$、$T_0$、行权价档与恒定/随机游走隐波）；
  - `len15_rand`：15 段随机 5,000 条（种子 `263415`，全网格 228 组，附逐条 $\Omega$ 与 $|\Delta|$ 分布）；
  - `len17_rand`：17 段随机 5,000 条（种子 `263417`，全网格 228 组，附逐条 $\Omega$ 与 $|\Delta|$ 分布）。
- **口径说明**：看跌期权按 K2 对偶口径与正股比较（正股买点对应看跌卖点，正股卖点对应看跌买点）；统计指标均为路径级比例：`cut_diff`（切点列不同）、`sig_diff`（任意切点纯序信号位图不同）、`opt_miss`（期权漏掉至少一个正股信号）、`opt_extra`（期权多出至少一个正股无的信号）、`sig_shift`（存在信号发生切点错位或差异）、`dir_flip`（同切点正股与期权买卖极性直接反向）。

### 5.2 总表：按数据集、期权类型与隐波模式汇总（`ATM / ITM10 / OTM10` 均值）

| 数据集（路径数） | 期权 | 隐波模式 | 配置数 | 切点不一致 | 信号不一致 | 期权漏信号 | 期权多信号 | 信号错位 | 同位极性翻转 |
| :--- | :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `len8_full`（219,798） | 看涨 | 恒定 | 54 | 11.15% | 28.43% | 25.15% | 9.69% | 25.86% | 0.000% |
| `len8_full`（219,798） | 看涨 | 随机游走 | 54 | 23.23% | 47.06% | 38.34% | 25.68% | 43.17% | 0.000% |
| `len8_full`（219,798） | 看跌 | 恒定 | 54 | 11.57% | 28.90% | 25.16% | 10.54% | 26.32% | 0.000% |
| `len8_full`（219,798） | 看跌 | 随机游走 | 54 | 30.60% | 55.59% | 45.54% | 32.64% | 50.95% | 0.000% |
| `len9_full`（2,018,686） | 看涨 | 恒定 | 15 | 11.42% | 30.81% | 27.77% | 11.04% | 28.89% | 0.000% |
| `len9_full`（2,018,686） | 看涨 | 随机游走 | 15 | 21.56% | 49.44% | 40.91% | 27.93% | 46.66% | 0.000% |
| `len9_full`（2,018,686） | 看跌 | 恒定 | 15 | 11.62% | 31.34% | 27.93% | 11.68% | 29.39% | 0.000% |
| `len9_full`（2,018,686） | 看跌 | 随机游走 | 15 | 28.58% | 58.50% | 48.50% | 36.30% | 55.32% | 0.000% |
| `len15_rand`（5,000） | 看涨 | 恒定 | 54 | 17.67% | 47.70% | 44.99% | 18.04% | 47.64% | 0.000% |
| `len15_rand`（5,000） | 看涨 | 随机游走 | 54 | 31.82% | 65.85% | 59.07% | 39.24% | 65.64% | 0.000% |
| `len15_rand`（5,000） | 看跌 | 恒定 | 54 | 19.46% | 48.57% | 45.28% | 19.84% | 48.48% | 0.000% |
| `len15_rand`（5,000） | 看跌 | 随机游走 | 54 | 39.47% | 72.36% | 65.27% | 47.15% | 72.09% | 0.000% |
| `len17_rand`（5,000） | 看涨 | 恒定 | 54 | 18.97% | 49.59% | 46.99% | 20.02% | 49.57% | 0.000% |
| `len17_rand`（5,000） | 看涨 | 随机游走 | 54 | 33.80% | 68.06% | 61.49% | 42.62% | 67.94% | 0.000% |
| `len17_rand`（5,000） | 看跌 | 恒定 | 54 | 21.47% | 51.40% | 48.26% | 22.99% | 51.35% | 0.000% |
| `len17_rand`（5,000） | 看跌 | 随机游走 | 54 | 42.33% | 74.89% | 67.81% | 51.38% | 74.72% | 0.000% |

**关键机制解读（为何恒定隐波下存在约 10% 至 19% 切点与 27% 至 49% 信号基线差异）**：
在稠密序型空间里，存在大量**前后相等端点**（例如双底 $p_i = p_j$ 或水平箱体 `[0, 1, 0, 1]`），此时正股价差严格为 $S_j - S_i = 0$。任何微小的非零时间衰减（$\Theta < 0$）都会把等高/等低点打破为严格下降（$C(S, \tau_j) < C(S, \tau_i)$），触发中枢外缘、确认震荡买/卖点或延展条件的边界翻转。这正对应 K4 定理 `greeks_mvt_sameOrderType` 中的第二项前提「相等端点像亦须相等」。在此基线之上，严格不等端点是否翻转才由 $|\Theta|/|\Delta|$ 与 $\text{Vega}/|\Delta|$ 决定。

### 5.3 分档表：行权价档位 × 剩余期限 × 隐波模式（`len15_rand` 与 `len17_rand`，$r = 4\%$，三档 $\sigma$ 均值）

| 期权与隐波 | 档位 | $T_0$ | 15 段切点差异 | 15 段信号差异 | 15 段漏信号 / 多信号 | 17 段切点差异 | 17 段信号差异 | 15 段不一致均值 $\Omega$ | 15 段不一致均值 $|\Delta|$ |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 看涨 恒定 | ITM10 | 30d | 16.48% | 45.52% | 43.53% / 15.19% | 17.32% | 47.09% | 8.06 | 0.814 |
| 看涨 恒定 | ITM10 | 90d | 16.44% | 45.20% | 43.52% / 14.68% | 17.28% | 46.74% | 5.32 | 0.750 |
| 看涨 恒定 | ITM10 | 180d | 16.44% | 45.20% | 43.52% / 14.68% | 17.28% | 46.74% | 4.08 | 0.733 |
| 看涨 恒定 | ATM | 30d | 18.29% | 50.40% | 46.01% / 21.79% | 20.21% | 52.80% | 13.45 | 0.529 |
| 看涨 恒定 | ATM | 90d | 16.45% | 45.20% | 43.52% / 14.68% | 17.28% | 46.74% | 7.07 | 0.567 |
| 看涨 恒定 | ATM | 180d | 16.44% | 45.20% | 43.52% / 14.68% | 17.28% | 46.74% | 4.93 | 0.600 |
| 看涨 恒定 | **OTM10** | **30d** | **26.01%** | **62.94%** | **54.77% / 38.17%** | **30.06%** | **66.76%** | **20.76** | **0.257** |
| 看涨 恒定 | OTM10 | 90d | 16.47% | 45.26% | 43.52% / 14.81% | 17.29% | 46.82% | 9.07 | 0.384 |
| 看涨 恒定 | OTM10 | 180d | 16.44% | 45.20% | 43.52% / 14.68% | 17.28% | 46.74% | 5.86 | 0.467 |
| 看涨 随机游走 | ITM10 | 30d | 17.31% | 47.70% | 44.93% / 17.26% | 18.45% | 49.94% | 8.19 | 0.815 |
| 看涨 随机游走 | ITM10 | 90d | 20.76% | 50.64% | 47.11% / 22.02% | 22.02% | 52.73% | 5.32 | 0.748 |
| 看涨 随机游走 | ITM10 | 180d | 28.69% | 60.67% | 54.22% / 34.14% | 30.64% | 63.21% | 4.03 | 0.730 |
| 看涨 随机游走 | ATM | 30d | 23.93% | 58.46% | 51.10% / 31.79% | 26.52% | 61.51% | 15.54 | 0.526 |
| 看涨 随机游走 | ATM | 90d | 28.01% | 62.99% | 55.35% / 36.28% | 29.08% | 64.85% | 7.65 | 0.564 |
| 看涨 随机游走 | ATM | 180d | 34.89% | 72.85% | 64.93% / 45.49% | 36.81% | 74.97% | 5.22 | 0.599 |
| 看涨 随机游走 | **OTM10** | **30d** | **41.24%** | **76.38%** | **67.48% / 52.28%** | **44.67%** | **79.17%** | **26.22** | **0.243** |
| 看涨 随机游走 | OTM10 | 90d | 40.15% | 75.52% | 68.11% / 49.30% | 41.98% | 77.65% | 10.93 | 0.372 |
| 看涨 随机游走 | **OTM10** | **180d** | **45.64%** | **82.06%** | **73.87% / 57.55%** | **48.25%** | **83.85%** | **6.63** | **0.458** |
| 看跌 恒定 | ITM10 | 30d | 15.59% | 38.30% | 35.77% / 14.69% | 16.85% | 40.40% | 6.94 | 0.737 |
| 看跌 恒定 | ATM | 30d | 20.53% | 52.01% | 46.79% / 24.07% | 23.01% | 55.39% | 12.56 | 0.480 |
| 看跌 恒定 | **OTM10** | **30d** | **30.40%** | **67.01%** | **57.23% / 43.40%** | **35.01%** | **71.47%** | **20.87** | **0.197** |
| 看跌 随机游走 | ITM10 | 180d | 36.01% | 73.17% | 64.87% / 46.88% | 38.03% | 75.40% | 3.51 | 0.559 |
| 看跌 随机游走 | ATM | 180d | 50.13% | 86.00% | 77.87% / 61.65% | 53.65% | 87.90% | 4.85 | 0.420 |
| 看跌 随机游走 | **OTM10** | **180d** | **68.21%** | **94.45%** | **89.16% / 72.75%** | **71.34%** | **95.68%** | **6.43** | **0.273** |

补充效应（按 $\sigma$ 与 $r$ 分组，以 `len15_rand` 为例）：
- 波动率 $\sigma$ 升高显著抬高恒定隐波下的时间衰减分岔：看涨恒定 `sig=20%/40%/60%` 信号差异依次为 `46.18% / 47.48% / 49.46%`（看跌依次为 `45.12% / 48.61% / 51.98%`）；随机游走隐波下看跌 `sig=20%/40%/60%` 信号差异依次为 `69.65% / 72.05% / 75.37%`。
- 无风险利率 $r = 0\%$ vs $4\%$ 对看涨影响很小（恒定 `47.62%` vs `47.79%`）；对看跌在 `r = 4%` 时因提前行权边界左移扩大，价内看跌不一致率略降（恒定 `49.33%` 降至 `47.81%`，`ITM10 T=30d` 从 `45.2%` 降至 `38.30%`）。

### 5.4 美式看跌提前行权区内外专项对照（$r = 4\%$）

按每条路径各端点是否落在 CRR 提前行权边界内分为三类：`all_early`（全程处于提前行权区）、`partial`（跨过提前行权边界）、`no_early`（全程处于区外）：

| 数据集 | 档位与隐波 | `all_early` 路径数（切点差异 / 信号差异） | `partial` 路径数（切点差异 / 信号差异） | `no_early` 路径数（切点差异 / 信号差异） |
| :--- | :--- | :---: | :---: | :---: |
| `len8_full` | `DEEP_ITM30` 恒定 | 516,508（**0.00% / 0.00%**） | 362,684（3.00% / 4.18%） | 439,596（10.25% / 27.22%） |
| `len8_full` | `DEEP_ITM30` 随机游走 | 461,275（**0.00% / 0.00%**） | 446,071（4.86% / 11.93%） | 411,442（15.39% / 33.85%） |
| `len8_full` | `ITM10` 恒定 | 0（N/A） | 291,222（7.12% / 12.69%） | 1,686,960（10.51% / 27.93%） |
| `len8_full` | `ITM10` 随机游走 | 80（**0.00% / 0.00%**） | 395,036（9.25% / 21.72%） | 1,583,066（20.87% / 45.59%） |
| `len8_full` | `OTM10` 随机游走 | 0（N/A） | 0（N/A） | 1,978,182（45.59% / 71.56%） |
| `len15_rand` | `DEEP_ITM30` 恒定 | 8,541（**0.00% / 0.00%**） | 11,938（4.18% / 7.28%） | 9,521（18.03% / 46.56%） |
| `len15_rand` | `DEEP_ITM30` 随机游走 | 7,666（**0.00% / 0.00%**） | 15,293（8.36% / 21.30%） | 7,041（24.36% / 54.64%） |
| `len15_rand` | `ITM10` 恒定 | 0（N/A） | 11,801（13.61% / 29.46%） | 33,199（18.12% / 46.97%） |
| `len15_rand` | `ITM10` 随机游走 | 1（**0.00% / 0.00%**） | 13,865（16.47% / 39.20%） | 31,134（30.30% / 64.80%） |
| `len17_rand` | `DEEP_ITM30` 恒定 | 6,811（**0.00% / 0.00%**） | 15,188（4.87% / 10.01%） | 8,001（20.42% / 50.59%） |
| `len17_rand` | `DEEP_ITM30` 随机游走 | 6,763（**0.00% / 0.00%**） | 17,064（8.88% / 22.82%） | 6,173（26.05% / 58.12%） |

实测完美印证 Lean 定理 `k2_amerPut_crr_earlyExercise_exact_mirror`：只要美式看跌全程停留在提前行权区内，不仅时间衰减归零，连随机游走隐含波动率的 Vega 扰动也归零，切点与信号不一致率严格为 **0.00%**；跨边界路径差异居中，完全处于区外路径差异最高。

### 5.5 K5 下单先后时机与 $\Omega$ / $|\Delta|$ 分布结论

1. **哪种做法更早、哪种会漏信号**（`ATM / ITM10 / OTM10` 汇总）：
   - **恒定隐波下呈现强烈方向不对称**：
     - **看涨期权**：买点几乎同根或偶发期权略早（`len15_rand` 正股更早 0.02%，期权更早 0.20%），但**卖点高度偏向正股更早**（`len8_full` 正股更早 6.47% vs 期权更早 0.19%；`len9_full` 6.67% vs 0.45%；`len15_rand` 6.62% vs 1.07%；`len17_rand` 6.17% vs 0.69%）。原因是 $\Theta < 0$ 压低了后期反弹高点，使期权图在正股已达震荡卖点/突破条件时反而未能触及前高或推迟出卖点。
     - **看跌期权（对偶口径）**：与看涨严格镜像，**正股买点对应的看跌卖点高度偏向正股更早**（`len15_rand` 8.12% vs 1.22%；`len17_rand` 7.76% vs 1.51%），而另一方向几乎同步（0.01% vs 0.25%）。
   - **隐波随机游走下**：双向均出现明显错位，且**正股图出信号整体早于期权图**（`len15_rand` 看涨买点正股更早 4.43% vs 期权更早 2.87%、卖点 6.52% vs 1.57%；看跌买点 9.13% vs 2.40%、卖点 5.88% vs 3.08%）。
   - **漏信号 vs 多信号**：在全部 744 组配置中，**期权图漏报正股信号的比例始终远高于期权图多报信号的比例**（例如 `len15_rand` 看涨恒定漏报 44.99% vs 多报 18.04%；随机游走漏报 59.07% vs 多报 39.24%）。因此看期权 K 线出信号更容易漏掉正股结构买/卖点（尤其是中枢震荡高点卖点与回踩边界附近的类三买）。
2. **有效杠杆 $\Omega$ 与 $|\Delta|$ 在不一致样本中的分布**：
   - **全样本池化对比**（`len15_rand` / `len17_rand`，`ATM/ITM10/OTM10`）：
     - `len15_rand` 看涨恒定：不一致样本均值 $\Omega = 9.40, |\Delta| = 0.543$，一致样本 $\Omega = 8.87, |\Delta| = 0.561$；看涨随机游走：不一致样本 $\Omega = 10.43, |\Delta| = 0.525$，一致样本 $\Omega = 8.78, |\Delta| = 0.607$。
     - `len15_rand` 看跌随机游走：不一致样本 $\Omega = 9.54, |\Delta| = 0.419$，一致样本 $\Omega = 8.70, |\Delta| = 0.549$。
     - `len17_rand` 趋势完全一致（看涨随机游走不一致 $\Omega = 10.82, |\Delta| = 0.525$ vs 一致 $\Omega = 8.99, |\Delta| = 0.609$）。
   - **三类失真主因的精确分离**（结合 5.3 节分档与分位数 `[p10, median, p90]`）：
     1. **恒定隐波时，不一致最集中在「近到期 + 价外」（低 $|\Delta|$、高 $\Omega$）**：例如 `OTM10 T=30d`（$\sigma = 40\%$）看涨不一致样本中位数 $\Omega = 15.66$（p10=14.97, p90=16.42）、$|\Delta| = 0.259$，信号差异跃升至 63.02%（看跌 66.88%，$\Omega = 15.38, |\Delta| = 0.199$），而同期 `ITM10 T=30d`（$\Omega = 7.58, |\Delta| = 0.806$）保持在 45.20% 的等值破平基线。这是因为 $|\Theta|/|\Delta|$ 在近到期价外急剧膨胀。
     2. **隐波剧变（随机游走）时，不一致最集中在「远到期 + 价外」**：由于 $\text{Vega} \propto \sqrt{\tau}$，`T = 180d` 的 `OTM10` 尽管 $\Omega$ 仅 4.15 至 4.77（明显低于 30d），但 $|\Delta|$ 仍偏低（0.30 至 0.48）而 Vega 极大，导致看涨信号差异飙升至 **82.06%**（17 段 83.85%）、看跌飙升至 **94.45%**（17 段 **95.68%**）。
     3. **跨机制总规律**：同一参数档内，凡是 $|\Delta|$ 更小或 $\Omega$ 更高的路径，其信号与切点不一致风险系统性上升；在无显著隐波波动时主矛盾是**近到期价外的时间衰减**（高 $\Omega$、低 $|\Delta|$），在存在隐波波动时主矛盾转向**中远期价外/平值的 Vega 噪声**（大 $\text{Vega}/|\Delta|$）。

---

## 6. 对操盘意味着什么（仅算法与模型保证，不评价盈亏）

1. **K1（单调同构，覆盖 K 线至整座塔与 K5 落单下标的全链路）**：在**同一时刻、同一隐含波动率**的静态截面前提下（以及美式 CRR 固定剩余步数且满足可达实值 $K < u^n S_{\min}$ 时），算法保证看涨期权图与正股图从包含、分型、笔、线段到任意层切点、纯序买卖点和落单 K 线下标完全一致。一旦跨过多个时间步（例如日线多段走势），该静态前提不再自动成立，不能把固定截面同构直接当成跨日同构。
2. **K2（看跌对偶，覆盖 K 线至整座塔全链路）**：在固定时刻与隐波下，算法保证看跌期权图（高低互换且初始包含方向翻转）与正股图切点完全相同、买卖点严格镜像；更特别地，对正利率美式看跌期权，只要标的走势全程留在提前行权区 $0 < S \le K(1 - 1/R)$ 内，算法保证**即使跨任意多个时间步**仍维持精确对偶，既不受时间衰减影响也不受隐波变动影响。走出该区域或反复穿越提前行权边界时，对偶保证即失效。
3. **K3（到期内在价值截断，覆盖整列 K 线或第三批庚 R1 保护窗口整行）**：算法保证只要整段区间内正股 K 线低点不低于行权价 $K$（特别在第三批庚 R1 保护区满足 $K \le GG$ 且后续段低点严格高于 $GG$ 时），到期内在价值与正股图在保护窗口内结构完全一致。一旦有低点跌破 $K$，截断零底会把原本分离的走势压出伪重叠，或在正股类三买回踩处抹平价差导致漏报。
4. **K4（时间与隐波漂移，覆盖任意两比较端点及整列 K 线全链路）**：中值定理充分条件给出一个可核验的确定性门限：只有当每一对参与比较的价位之差乘以 $|\Delta|$ 下界都严格压过时间损耗 $|\Theta|\Delta\tau$ 与隐波变动 $\text{Vega}|\Delta\sigma|$ 之和（且等高/等低端点不被时间衰减打破并列）时，算法才保证两张图结构一致。在 200 步美式 CRR 序型空间上，价外近月合约容易被时间衰减把正股横盘中枢洗成单边下降甚至三卖，而远月价外合约在隐波变动下更容易被 Vega 主导结构；因此若交易意图是跟踪正股的缠论结构本身，算法层面不存在「看期权 K 线就能等价替代正股 K 线」的一般保证。
5. **K5（下单位置，覆盖任意层深单切点的原始 K 线下标 `orderBarLast?`）**：在 K1、K2、K3、K4 各自一致条件成立时，看正股出信号后去期权下单与看期权出信号直接下单保证落在同一根 K 线上。当一致条件不成立时，在 200 步美式 CRR 序型空间读数里，看期权 K 线更容易漏掉正股信号且卖点（看跌为对偶买点）往往晚于正股图；高有效杠杆 $\Omega$ 与低 $|\Delta|$ 虽放大标的价格弹性，但同时削弱 $|\Delta|\Delta S$ 对时间损耗与隐波噪声的压制力，放大两图结构分岔。上述读数为确定性序型空间特征，不代表真实市场频率，也不构成策略盈亏判断。

---

## 7. 自查命令、退出码与公理核验

全部自查均在提交 `43de74e473b2aff4e47a5337f2554c9e59a3325c` 后于 OrbStack 独立稀疏克隆内按序执行：

| 序号 | 命令 | 关键输出 | 退出码 |
| :---: | :--- | :--- | :---: |
| 1 | `cd formal_lab && LEAN_NUM_THREADS=4 lake build --wfail ChanLab ChanLabTools` | `Build completed successfully (4542 jobs).` | `0` |
| 2 | `LEAN_NUM_THREADS=4 python3 -I formal_lab/tools/lab.py admit --check` | `LAB GREEN OK 945` | `0` |
| 3 | `git cat-file blob HEAD:.github/workflows/formal-math.yml > /dev/null && python3 -I formal_math/verification/precheck/precheck.py "$PWD" be33c71054fd4473c18ef4f9968ebc760bcebbd5 43de74e473b2aff4e47a5337f2554c9e59a3325c lab/conj3-kline` | `PRECHECK GREEN OK 43de74e473b2aff4e47a5337f2554c9e59a3325c role=-` | `0` |
| 4 | `cd formal_math && LEAN_NUM_THREADS=4 lake build --wfail` | `Build completed successfully (4008 jobs).`（零重编，仅回放 `Chan.Smoke`） | `0` |
| 5 | `cd formal_lab && lake env lean /var/tmp/fm-pre-2634-conj3-kline/check_axioms.lean`（覆盖全部 150 条新公开已证与已否证定理） | `CHECKED=150, AXIOM_UNION=['Classical.choice', 'Quot.sound', 'propext'], BAD=0` | `0` |

另经 `git diff --numstat` 核验：仅新增 7 个 `formal_lab/ChanLab/` 文件，并在 `formal_lab/ledger.jsonl` 中按字典序纯新增 254 行（`254 0`），未修改任何已有文件、未触碰 `formal_math/`、`.github/`、`scripts/`、`formal_lab/tools/` 与 `formal_lab/README.md`。

---

## 8. 观察与技术记录

1. **K 线基底到信号全链路一次打通**：原本任务书允许在基底接线过重时先留 K 线层为未决条目，但实际核查主线 `formal_math/Chan/Defs/Base/` 与 `SymmetryBasics` 后发现包含、分型、成笔、线段特征序列状态机均具备清晰的归纳结构，因此在 `ChanLab/Proved/Base/OrderInvariance.lean` 中一次性证到 `segmentBase` 层，使 K1、K2、K3、K4 与 K5 全部无缺口贯通到原始 K 线层，无任何未决条目。
2. **美式 CRR 性质全部证闭**：十组美式 CRR 二叉树性质（含 `amerCall_eq_euroCall`、`amerPut_earlyExercise_eq`、`amer_putCallParity_bounds`、`amerCall_nodeLeverage_ge_one`、`amerCall_secantLeverage_ge_one`）均在纯有理数 `ℚ` 上无 `sorry` 证出，无未决条目；其公共定理名已汇总于第 2 节供第三批癸 `lab/conj3-ratio` 直接复用。
3. **研究库审计器机制观察**：`formal_lab/tools/Audit.lean` 以 `level := .private` 加载模块，因此 `Proved/` 模块中的 `private theorem` 也会被计入台账并经公理门审计；`Refuted/` 模块则只允许声明 `X : Prop` 与 `X_refuted : ¬ X`，因此将内核反例见证拆分到 `Proved/Signal/OptionCounterexampleCases.lean`，与现有 `StopLossCases.lean` + `StopLossWeakGG.lean` 范式保持完全一致。
4. **等值破平基线现象**：在稠密序型空间中，恒定隐波下即使在远月实值档（`ITM10 T=180d`）也存在约 16.4%（15 段）的切点差异与 45.2% 的信号差异，原因并非严格价差被时间损耗翻转，而是序型空间包含大量严格相等的端点（双顶、双底），任何非零 $\Theta < 0$ 都会打破并列。若在未来实盘数据研究中加入最小报价 tick 容差或只考察无重复端点的严格序型，该基线差异会显著下降，而近月价外 $\Theta$ 失真与远月价外 Vega 失真仍将作为主效应保留。
5. **推送路径说明**：OrbStack Linux 容器内无 GitHub HTTPS 凭据助手，最终自 Mac 宿主侧对同一独立克隆目录执行 `git push -u origin lab/conj3-kline` 完成推送，未触碰共享主检出 `/Users/silencehan/Projects/NewChanlun`。
