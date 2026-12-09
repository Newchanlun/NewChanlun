# FM-34（#2709）陈述起草报告

## 1. 基线与环境摘要

- 对应票号：[#2709](https://github.com/Newchanlun/NewChanlun/issues/2709)（FM-34，M14 `Chan/Defs/Base/Instance.lean` 基底实例四种）
- 任务书来源：孤立分支 `pack/w4-stmts` 提交 `1519ff8a3c821c529955f046b34b5f5628a6d80b`，路径 `pack/w4-stmts/briefs/DRAFT-FM-34.md`，SHA-256 核对一致：`2cb9ab1860e95072e9643ff122d45381b03006ed0a5da6f111b3eada79985668`
- 主干基线：`8852fec33e6a2750b45f803e6a93bb354efb75fe`
- 工具链：Lean `4.36.0`（`aarch64-unknown-linux-gnu`），Lake `5.0.0`，只读挂载金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`，未写共享主检出 `/Users/silencehan/Projects/NewChanlun`，未编译 Mathlib。

### 磁盘空间快照（`df -h`）

Mac 宿主机：

```text
Filesystem        Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1   926Gi    15Gi    57Gi    22%    459k  593M    0%   /
/dev/disk3s5     926Gi   825Gi    57Gi    94%     16M  593M    3%   /System/Volumes/Data
/dev/disk7s1     931Gi   911Gi    20Gi    98%    14M  209M    6%   /Volumes/AgentStorage
```

OrbStack Linux 虚拟机：

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       112G   59G   54G  53% /
```

## 2. 逐项对照主干表（基线 `8852fec33e6a2750b45f803e6a93bb354efb75fe`）

以下对 `#2709` 待证清单五项逐句核对主干定义与已有定理（逐条读取陈述本身，不按名字估算）。

| 票面项与子句 | 状态 | 主干已有定义 / 定理（全限定名与位置） | 覆盖度与缺口说明 | 本轮产出归属 |
|---|---|---|---|---|
| 1a. 四种基底产出方向交替区间序列（核心交替谓词 `AltSeq.alternating`） | 部分覆盖（类型层已内建，缺公开定理） | `Chan.Defs.Alt.AltSeq.alternating`（`Chan/Defs/Alt/Basic.lean:81`）；`Chan.Defs.Base.{segmentBase,fractalDirectBase,klineOverlapBase,tickBase}`（`Chan/Defs/Base/Instance.lean:54-138`）；`Chan.Proofs.SegLand.pipeline_main_wellformed_and_m4_exact`（`Chan/Proofs/SegLandPipeline.lean:155`）仅涵盖 `segmentBase .main` | 四基底返回值 `BaseOutput tag P` 均封装 `seq : AltSeq P`，因此 `items.IsChain (fun a b => a.dir ≠ b.dir)` 无额外前提成立；主干仅有 `segmentBase` 管线定理，缺面向任意 `BaseInterface` 及其余三基底的交替性质与强谓词（`priceDir?`、共端 `Zigzag`、真实端价相接）刻画。 | `Fm34Stmts.lean`（8 条一般陈述）；`Fm34Witnesses.lean`（5 条反例/边界/正例见证） |
| 1b. 四种基底输出强交替谓词（`HasStrictPriceDir`、`HasJoinedEndpoints`、`IsZigzagAlt`）与前提边界 | 缺 | `Chan.Defs.Alt.Zigzag`（`Chan/Defs/Alt/Zigzag.lean:24`）；`ChanTest.Closeout2321Regressions.{w13_segmentBase_end_to_end,w14_15_fractalDirect_and_klineOverlap,w16_tickBase_flat_span}`（`ChanTest/Closeout2321Regressions.lean:220-238`）及 `ChanTest.Fm10dBaseRegressions.*`（`ChanTest/Fm10dBaseRegressions.lean:295-335`）仅查个案回归 | 小模型穷举（12,611 组序列）与构造测试表明：`fractalDirectBase`、`klineOverlapBase`、`tickBase` 均无条件满足 `HasStrictPriceDir ∧ IsZigzagAlt ∧ HasJoinedEndpoints`（`tickBase` 另满足相邻 `source.last = source.first`）；`segmentBase` 满足 `HasStrictPriceDir ∧ HasJoinedEndpoints`，但在全部四种 `SegRuleConfig` 下均不一般满足 `IsZigzagAlt`；跳过 `klineNormalize` 的裸 `priceRuns` 亦不满足 `IsZigzagAlt`；`klineOverlapBase` 相邻来源跨度可重叠。 | `Fm34Stmts.lean`（`segmentBase_*`、`fractalDirectBase_*`、`klineOverlapBase_*`、`tickBase_*`、`priceDir_chain_*`、`directPivots_*`、`priceRuns_*`）；`Fm34Witnesses.lean`（`segmentBase_not_zigzag_all_configs`、`raw_priceRuns_without_normalize_not_zigzag`、`klineOverlapBase_adjacent_spans_overlap` 等） |
| 2. 四种基底都满足基底接口 `Chan.Defs.Base.BaseInterface` | 部分覆盖（构造即满足，缺行为与级别序定理） | `Chan.Defs.Base.BaseInterface`（`Chan/Defs/Base/Instance.lean:46-48`）；四基底定义 `segmentBase`（L54）、`fractalDirectBase`（L73）、`klineOverlapBase`（L128）、`tickBase`（L135）；`ChanTest.Fm10dBaseRegressions.baseLevel_atMost_segments`（`ChanTest/Fm10dBaseRegressions.lean:307`） | `BaseInterface tag P` 仅有 `Input : Type u` 与 `build : Input → BaseOutput tag P` 两项字段，不含接口律字段。四基底由定义即满足两字段（其中前三者 `Input = List (Bar P)`，`tickBase.Input = { ts : List (Tick P) // ts.IsChain (fun a b => a.time < b.time) }`），无不成立字段。主干缺四基底空输入行为统一陈述及 `BaseLevel.atMost` 预序一般陈述。 | `Fm34Stmts.lean`（`fourBases_empty_input_nil`、`baseLevel_atMost_preorder`）；`Fm34Witnesses.lean`（`fourBases_empty_on_flat_inputs`、`baseLevel_atMost_witness`） |
| 3a. 列出主干已以 `BaseInterface` 为前提的公开定理与写死单基底的核心定理 | 审计完成（主干 0 条以 `BaseInterface` 为前提） | 以 `BaseInterface` 为前提：0 条。写死 `segmentBase`：4 条（见第 3 节全清单）。泛化于 `AltSeq` / `History` 的主线核心定理：`Chan.Proofs.CanonicalTower.*`、`Chan.Proofs.LivenessBasics.*`、`Chan.Proofs.AltBasics.*` 等 | 主干没有任何公开定理直接以 `BaseInterface` 为参数，全仓核心定理全部参数化在 `base : AltSeq P` 或 `extract : History P → AltSeq P` 上；4 条绑在具体基底的公开定理全部绑在 `segmentBase`。 | 本报告第 3 节完整清单 |
| 3b. 对任意 `BaseInterface` 证一次核心定理桥接并由四个实例直接套用 | 缺 | 主干仅在 `AltSeq` 层有 `Chan.Proofs.CanonicalTower.{localCanonical_carry_param_eq,localCanonical_nocap_eq}`、`Chan.Proofs.LivenessBasics.three_pow_rows_le`、`Chan.Proofs.AltBasics.altSeq_dir_eq_iff_parity` | 缺面向 `{tag : BaseTag} (b : BaseInterface tag P)` 的统一桥接陈述与四基底逐一套用陈述及具体实例见证。 | `Fm34Stmts.lean`（4 条通用桥接 + 4 条四基底直接套用）；`Fm34Witnesses.lean`（`fourBases_core_instantiation_witnesses`） |
| 3c. 将主干全部绑定 `AltSeq` / `History` 或 `segmentBase` 的核心定理改写为 `BaseInterface` 前提 | 形状未定（本票范围外） | 见第 3 节与第 6 节 | 按票面与任务书明确不在本票范围，且缺 `History` 前缀流到 `b.Input` 的统一桥接抽象（详见第 6 节）。 | 登记为形状未定 |
| 4. 同一段走势在两种基底下级别名不同的见证 | 部分覆盖（已有一例退化空底见证，缺 `BaseLevel` 读数与非空/多基底见证） | `Chan.Audit.Separation.Fm84BasesAndRules.differentBasesDifferentDepth`（`Chan/Audit/Separation/Fm84BasesAndRules.lean:43-46`，#2630 B-26）；`Chan.Audit.Separation.Fm80Base.firstCentersFromOneFeed`（`Chan/Audit/Separation/Fm80Base.lean:32-37`，#2626，仅比 `firstCore` 不比级别名） | `differentBasesDifferentDepth` 已有 12 根点价 K 线上 `segmentBase` 深度 0 对 `fractalDirectBase` 深度 1 的合法局部规范塔，但存在三处覆盖缺口：(1) 只比较裸 `Nat`（`cuts.length`），未用 M14 的 `BaseLevel tag` 读数；(2) `segmentBase` 在该输入上产出 0 段（空底退化）；(3) 未涵盖 `klineOverlapBase` 与 `tickBase`。本轮在报告引用该已有定理，不重写该 12 根输入，另补非空双深度与同源逐笔三基底三深度（0/1/2）见证，明确级别名读数为 `baseLevelOfTower` / `levelOfTower`。 | `Fm34Stmts.lean`（辅助定义 `baseLevelOfTower`）；`Fm34Witnesses.lean`（`same_bars_nonempty_segment_vs_fractal_kline_levels`、`same_ticks_three_bases_three_levels`） |
| 5. 「把 1 分钟 MACD 参数调大等于大周期图」反例 | 部分覆盖（主干已有审计版全称否证与单 EMA/固定参数代理反例，缺主干 `Chan.Proxy.macdSeq` 全参数全倍数分离） | `Chan.Audit.Math.Fm84M14.refutePointwiseSignEquiv`（`Chan/Audit/Math/Fm84M14.lean:208-218`，#2630 B-25，审计 `ExactRat` 实现）；`Chan.Audit.Math.Fm84M14.proxyOnTwoPrices`（`Fm84M14.lean:25-30`，主干 `macdSeq` 固定 `(3,4,3)` 对 `(1,2,2)`）；`Chan.Proofs.ProxyKernel.{fine_paths_agree_on_coarse_samples,fine_ema_separates}`（`Chan/Proofs/ProxyKernel.lean:1082-1096`，#2624 FM-40a，单均线 `emaSeq` `k=2`）；`ChanTest.ProxyKernelWitnesses.fine_macd_hist_separates`（`ChanTest/ProxyKernelMacdWitnesses.lean:14-19`，固定 `smallMacd`） | 已有判例已覆盖审计 `ExactRat` 实现的全称符号不等价及主干代理的固定参数个案；剩余缺口是直接面向主干 `Chan.Proxy.macdSeq`、对任意周期倍数 `k ≥ 2` 与任意合法参数 `MacdParams.firstValue fast slow sig hOrder` 的同粗收盘分离陈述（大周期图读数定义为 `coarseClose k price := fun m => price (k * m + (k - 1))`）。本轮不重写上述已有定理，直接引用并补齐该主干全参数分离陈述与具体见证（含 `sig = 1` 边界与 `(2,5,2)` 抵消对比）。 | `Fm34Stmts.lean`（3 条一般陈述 + 3 个辅助定义）；`Fm34Witnesses.lean`（3 条见证） |

## 3. 第 3 项主干核查清单（`BaseInterface` vs 单基底 vs `AltSeq`/`History`）

对基线 `8852fec33e` 下 `formal_math/Chan/` 与 `formal_math/ChanTest/` 全量扫描（脚本 `scripts/scan_base_theorems.py`、`scripts/scan_core_theorems.py`，日志 `logs/scan_base_theorems.txt`、`logs/scan_core_theorems.txt`）：

### 3.1 主干以 `BaseInterface` 为前提的公开定理

- **0 条**。`BaseInterface` 在整个仓库中仅出现于 `formal_math/Chan/Defs/Base/Instance.lean:46-135` 的结构体定义及四个实例定义中，尚未被任何 `Chan/Proofs/` 定理作为参数引用。

### 3.2 主干写死单个基底的公开定理

全部 4 条均绑定在 `segmentBase` 上（`fractalDirectBase`、`klineOverlapBase`、`tickBase` 均无写死单基底的一般定理，仅有 `ChanTest/` 回归与 `Chan/Audit/` 个案）：

1. `Chan.Proofs.SegLand.segmentBase_eq_nil_of_le`（`Chan/Proofs/SegLandPipeline.lean:41`）：越界起点时 `segmentBase` 返回空。
2. `Chan.Proofs.SegLand.pipeline_main_wellformed_and_m4_exact`（`Chan/Proofs/SegLandPipeline.lean:155`）：主配置下 `segmentBase` 与 `segmentTrace .main` 全记录等式及良构性。
3. `Chan.Proofs.SegLand.pipeline_nonmain_m4_exact`（`Chan/Proofs/SegLandPipeline.lean:212`）：非主配置下 `segmentBase` 与 `segmentTrace cfg` 全记录等式。
4. `Chan.Proofs.SegmentBasics.fm33_raw_confirmed_seg_erased_after_delay`（`Chan/Proofs/SegmentBasics.lean:9252`）：原始已确认线段在任意延迟后被抹除的反例定理。

### 3.3 主干已泛化于 `AltSeq P` 或 `History P → AltSeq P` 的代表性核心定理

- 局部规范塔存在唯一：`Chan.Proofs.CanonicalTower.localCanonical_carry_param_eq`（`Chan/Proofs/CanonicalTowerExistence.lean:263`）、`localCanonical_nocap_eq`（L269）、`localCanonical_sameLevel_carry_param_eq`（L281）、`canonicalUniqueSpec_carry_param`（L293）、`closed_unique_carry`（L346）。
- 分解塔指数界与活性：`Chan.Proofs.LivenessBasics.three_pow_rows_le`（`Chan/Proofs/LivenessBasics.lean:553`）、`decompExistsSpec_all_rules`（`LivenessBasics.lean`）。
- 交替列基础性质：`Chan.Proofs.AltBasics.altSeq_dir_eq_iff_parity`（`Chan/Proofs/AltBasics.lean:182`）、`dualAltSeq_dualAltSeq`、`altSeq_mapEmb_dualAltSeq`（L151）。
- 中枢与走势类型：`Chan.Proofs.CenterBasics.*`、`Chan.Proofs.TrendTypeBasics.*`、`Chan.Proofs.CutChainBasics.*`。

## 4. 新一般陈述清单（`Fm34Stmts.lean`，命名空间 `Chan.Proofs.BaseInstanceBasics`）

共 **21 条一般陈述**（全部 `:= by sorry`）与 **7 个辅助定义**（`IsZigzagAlt`、`HasStrictPriceDir`、`HasJoinedEndpoints`、`baseLevelOfTower`、`coarseClose`、`fineZero`、`fineLeadPulse`）。均已通过 `lake env lean` 单文件类型检查（日志 `logs/typecheck_stmts.log`），与主干 6,493 个声明无任何重名，零禁用构造。

### 4.1 写之前的实算与穷举结果摘要

- `scripts/small_model_probe.lean`（日志 `logs/small_model_probe.log`）：共穷举 **12,611 组**小模型序列，包括全部 1,000 组长度 3 宽 K 线、100 组长度 4 宽 K 线、7,776 组长度 5 宽 K 线组合、455 组单点 K 线、3,280 组逐笔序列与裸 `priceRuns` 检查：
  - `fractalDirectBase`、`klineOverlapBase`、`tickBase` 对 `HasStrictPriceDir`、`IsZigzagAlt`、`HasJoinedEndpoints` 全部 0 失败；
  - `tickBase` 在全部 3,280 组逐笔序列上满足相邻 `p.1.source.last = p.2.source.first`（0 失败）；
  - `klineOverlapBase` 在 `[[0,0],[1,1],[0,1],[0,0]]` 上暴露相邻来源跨度重叠（`0..2` 与 `1..3`）；
  - 跳过 `klineNormalize` 的裸 `priceRuns` 在 `[[0,0],[1,1],[0,0],[0,2]]` 上违反 `IsZigzagAlt`（`zigEnd = 1 ≠ 2 = zigStart`），但仍保持 `HasStrictPriceDir`。
- `scripts/probe_segment_zigzag.lean`（日志 `logs/probe_segment_zigzag.log`）：测试 5 组多段点价折线与全部 4 种 `SegRuleConfig`，在 `pts4`（73 根 K 线）上全部 4 种配置产出 3 段且均满足 `priceDir? = some dir`、`exit = entry`，但均违反 `Zigzag`（`zigEnd = 100 ≠ 110 = zigStart`）。
- `scripts/probe_segment_item4_item5.lean`（日志 `logs/probe_segment_item4_item5.log`）：实算 `Feed2`（45 根 K 线，三基底非空，默认九段深度 0/1/1）、`Feed3`（40 笔成交聚合 10 根 K 线，三基底非空，默认九段深度 0/1/2）与主干 `macdSeq` 在 `k ∈ {2,3,5}` 及 `(1,2,2)`、`(12,26,9)`、`(2,5,2)` 上的 `fineZero` vs `fineLeadPulse k` 精确有理读数（`dif` 与 `hist` 均由 `0` 分离到严格负数）。

### 4.2 全部 21 条一般陈述与票面映射

1. **[第 1 项]** `baseInterface_output_alternating`
   - 签名：`theorem baseInterface_output_alternating {tag : BaseTag} (b : BaseInterface tag P) (x : b.Input) : ((b.build x).seq.items).IsChain (fun a c => a.dir ≠ c.dir)`
   - 说明：对任意 `BaseInterface` 输出给出主干核心交替谓词 `AltSeq.alternating`，无需额外输入前提。
2. **[第 1 项]** `priceDir_chain_of_strictPriceDir`
   - 签名：`theorem priceDir_chain_of_strictPriceDir (s : AltSeq P) (h : HasStrictPriceDir s) : s.items.IsChain (fun a b => a.priceDir? ≠ b.priceDir?)`
   - 前提满足实例：`fourBases_nonempty_alternating_witnesses`（四基底均满足 `HasStrictPriceDir`）。
3. **[第 1 项]** `directPivots_kind_alternating`
   - 签名：`theorem directPivots_kind_alternating (fs : List (LocalFractal P)) : (directPivots fs).IsChain (fun a b => a.kind ≠ b.kind)`
   - 说明：`fractalDirectBase` 上游核心引理，无额外前提。
4. **[第 1 项]** `priceRuns_strictPriceDir`
   - 签名：`theorem priceRuns_strictPriceDir (xs : List (Bar P × Span)) : HasStrictPriceDir (priceRuns xs)`
   - 说明：`klineOverlapBase` 与 `tickBase` 共用内核在无包含前提缺失时仍保持 `HasStrictPriceDir`（对比 `raw_priceRuns_without_normalize_not_zigzag` 显示 `IsZigzagAlt` 需要无包含前提）。
5. **[第 1 项]** `segmentBase_strictPriceDir_and_joined`
   - 签名：`theorem segmentBase_strictPriceDir_and_joined (policy : InitIncludePolicy) (r : PenRule) (start : Nat) (cfg : SegRuleConfig) (xs : List (Bar P)) : let s := ((segmentBase policy r start cfg).build xs).seq; HasStrictPriceDir s ∧ HasJoinedEndpoints s`
   - 说明：精确刻画 `segmentBase` 满足的两个强交替性质，刻意不声称 `IsZigzagAlt`（已由反例证伪）。
6. **[第 1 项]** `fractalDirectBase_strictPriceDir_zigzag_joined`
   - 签名：`theorem fractalDirectBase_strictPriceDir_zigzag_joined (policy : InitIncludePolicy) (xs : List (Bar P)) : let s := ((fractalDirectBase policy).build xs).seq; HasStrictPriceDir s ∧ IsZigzagAlt s ∧ HasJoinedEndpoints s`
7. **[第 1 项]** `klineOverlapBase_strictPriceDir_zigzag_joined`
   - 签名：`theorem klineOverlapBase_strictPriceDir_zigzag_joined (policy : InitIncludePolicy) (xs : List (Bar P)) : let s := ((klineOverlapBase policy).build xs).seq; HasStrictPriceDir s ∧ IsZigzagAlt s ∧ HasJoinedEndpoints s`
8. **[第 1 项]** `tickBase_strictPriceDir_zigzag_joined_spans`
   - 签名：`theorem tickBase_strictPriceDir_zigzag_joined_spans (ts : (tickBase (P := P)).Input) : let s := (tickBase.build ts).seq; HasStrictPriceDir s ∧ IsZigzagAlt s ∧ HasJoinedEndpoints s ∧ (∀ p ∈ s.items.zip s.items.tail, p.1.source.last = p.2.source.first)`
   - 说明：利用 `tickBase.Input` 的严格增时链字段，给出 `tickBase` 独有的来源跨度首尾相接性质。
9. **[第 2 项]** `fourBases_empty_input_nil`
   - 签名：`theorem fourBases_empty_input_nil (policy : InitIncludePolicy) (r : PenRule) (start : Nat) (cfg : SegRuleConfig) : ((segmentBase (P := P) policy r start cfg).build []).seq.items = [] ∧ ((fractalDirectBase (P := P) policy).build []).seq.items = [] ∧ ((klineOverlapBase (P := P) policy).build []).seq.items = [] ∧ ((tickBase (P := P)).build ⟨[], .nil⟩).seq.items = []`
10. **[第 2 项]** `baseLevel_atMost_preorder`
    - 签名：`theorem baseLevel_atMost_preorder {tag : BaseTag} (a b c : BaseLevel tag) : BaseLevel.atMost a a = true ∧ (BaseLevel.atMost a b = true → BaseLevel.atMost b c = true → BaseLevel.atMost a c = true) ∧ (BaseLevel.atMost a b = true → BaseLevel.atMost b a = true → a = b)`
    - 前提满足实例：`baseLevel_atMost_witness`。
11. **[第 3 项]** `baseInterface_localCanonical_carry_eq`
    - 签名：`theorem baseInterface_localCanonical_carry_eq {tag : BaseTag} (b : BaseInterface tag P) (p : CarryNineParams) (dir : CoarseDirPolicy) (x : b.Input) : ∃ a : LocalCanonicalDecomp (carryNineRule p) dir (b.build x).seq, ∀ c : LocalCanonicalDecomp (carryNineRule p) dir (b.build x).seq, a = c`
12. **[第 3 项]** `baseInterface_localCanonical_nocap_eq`
    - 签名：`theorem baseInterface_localCanonical_nocap_eq {A : Type} [LinearOrder A] {tag : BaseTag} (b : BaseInterface tag A) (dir : CoarseDirPolicy) (x : b.Input) : ∃ a : LocalCanonicalDecomp noCapRule dir (b.build x).seq, ∀ c : LocalCanonicalDecomp noCapRule dir (b.build x).seq, a = c`
13. **[第 3 项]** `baseInterface_three_pow_rows_le`
    - 签名：`theorem baseInterface_three_pow_rows_le {tag : BaseTag} (b : BaseInterface tag P) {rule : BlockRule.{u}} {dir : CoarseDirPolicy} (x : b.Input) (t : LevelTower rule dir (b.build x).seq) (hvalid : ValidDecomp t = true) (hmin : MinThree rule) (hne : 0 < t.partition.rows.length) : 3 ^ t.partition.rows.length ≤ (b.build x).seq.items.length`
    - 前提满足实例：`fourBases_core_instantiation_witnesses`（`fractalDirectBase`、`klineOverlapBase`、`tickBase` 均满足全部前提，搭配主干 `carry_minThree`）。
14. **[第 3 项]** `baseInterface_dir_eq_iff_parity`
    - 签名：`theorem baseInterface_dir_eq_iff_parity {tag : BaseTag} (b : BaseInterface tag P) (x : b.Input) {i j : Nat} {a c : Seg P} (ha : (b.build x).seq.items[i]? = some a) (hc : (b.build x).seq.items[j]? = some c) : a.dir = c.dir ↔ i % 2 = j % 2`
    - 前提满足实例：`fourBases_core_instantiation_witnesses`。
15. **[第 3 项，四实例套用一]** `segmentBase_localCanonical_carry_eq`
    - 签名：`theorem segmentBase_localCanonical_carry_eq (policy : InitIncludePolicy) (r : PenRule) (start : Nat) (cfg : SegRuleConfig) (p : CarryNineParams) (dir : CoarseDirPolicy) (xs : List (Bar P)) : ∃ a : LocalCanonicalDecomp (carryNineRule p) dir ((segmentBase policy r start cfg).build xs).seq, ∀ c : LocalCanonicalDecomp (carryNineRule p) dir ((segmentBase policy r start cfg).build xs).seq, a = c`
16. **[第 3 项，四实例套用二]** `fractalDirectBase_localCanonical_carry_eq`
    - 签名：`theorem fractalDirectBase_localCanonical_carry_eq (policy : InitIncludePolicy) (p : CarryNineParams) (dir : CoarseDirPolicy) (xs : List (Bar P)) : ∃ a : LocalCanonicalDecomp (carryNineRule p) dir ((fractalDirectBase policy).build xs).seq, ∀ c : LocalCanonicalDecomp (carryNineRule p) dir ((fractalDirectBase policy).build xs).seq, a = c`
17. **[第 3 项，四实例套用三]** `klineOverlapBase_localCanonical_carry_eq`
    - 签名：`theorem klineOverlapBase_localCanonical_carry_eq (policy : InitIncludePolicy) (p : CarryNineParams) (dir : CoarseDirPolicy) (xs : List (Bar P)) : ∃ a : LocalCanonicalDecomp (carryNineRule p) dir ((klineOverlapBase policy).build xs).seq, ∀ c : LocalCanonicalDecomp (carryNineRule p) dir ((klineOverlapBase policy).build xs).seq, a = c`
18. **[第 3 项，四实例套用四]** `tickBase_localCanonical_carry_eq`
    - 签名：`theorem tickBase_localCanonical_carry_eq (p : CarryNineParams) (dir : CoarseDirPolicy) (ts : (tickBase (P := P)).Input) : ∃ a : LocalCanonicalDecomp (carryNineRule p) dir (tickBase.build ts).seq, ∀ c : LocalCanonicalDecomp (carryNineRule p) dir (tickBase.build ts).seq, a = c`
19. **[第 5 项]** `coarseClose_fineZero_eq_fineLeadPulse`
    - 签名：`theorem coarseClose_fineZero_eq_fineLeadPulse (k : Nat) (hk : 2 ≤ k) (m : Nat) : coarseClose k fineZero m = coarseClose k (fineLeadPulse k) m`
    - 前提满足实例：`proxy_macdSeq_leadPulse_separates_k2_k5`（`k = 2, 5`）。
20. **[第 5 项]** `proxy_macdSeq_dif_separates_on_same_coarseClose`
    - 签名：`theorem proxy_macdSeq_dif_separates_on_same_coarseClose (k : Nat) (hk : 2 ≤ k) (fast slow sig : ℕ+) (hOrder : fast < slow) : let p := MacdParams.firstValue fast slow sig hOrder; (macdSeq p fineZero (k - 1)).dif = 0 ∧ (macdSeq p (fineLeadPulse k) (k - 1)).dif < 0`
    - 前提满足实例：`proxy_macdSeq_leadPulse_separates_k2_k5`、`proxy_macdSeq_sig1_hist_zero_boundary`。
21. **[第 5 项]** `proxy_macdSeq_hist_separates_on_same_coarseClose`
    - 签名：`theorem proxy_macdSeq_hist_separates_on_same_coarseClose (k : Nat) (hk : 2 ≤ k) (fast slow sig : ℕ+) (hOrder : fast < slow) (hsig : 1 < sig) : let p := MacdParams.firstValue fast slow sig hOrder; (macdSeq p fineZero (k - 1)).hist = 0 ∧ (macdSeq p (fineLeadPulse k) (k - 1)).hist < 0`
    - 前提满足实例：`proxy_macdSeq_leadPulse_separates_k2_k5`；`1 < sig` 必要性边界见 `proxy_macdSeq_sig1_hist_zero_boundary`。

## 5. 新具体见证清单（`Fm34Witnesses.lean`，命名空间 `ChanTest.BaseInstanceWitnesses`）

共 **12 条具体见证**，全部以 `decide` 或 `decide +kernel` 在默认心跳限额下一次通过 `lake env lean` 类型检查（日志 `logs/typecheck_witnesses.log`），无警告、无 `sorry`、无局部 `set_option`、不依赖 `Fm34Stmts.lean`。

| 序号 | 见证名 | 对应票面项 | 类型与作用 |
|---|---|---|---|
| 1 | `segmentBase_not_zigzag_all_configs` | 第 1 项 | 反例：全部 4 种 `SegRuleConfig` 下 `segmentBase` 满足 `priceDir? = some dir` 与 `exit = entry` 但违反 `Zigzag`（`100 ≠ 110`）。 |
| 2 | `raw_priceRuns_without_normalize_not_zigzag` | 第 1 项 | 反例：未做 `klineNormalize` 的 4 根宽 K 线直接进 `priceRuns` 时违反 `Zigzag` 与 `exit = entry`（`1 ≠ 2`），证明无包含前提必要。 |
| 3 | `klineOverlapBase_adjacent_spans_overlap` | 第 1 项 | 反例：`klineOverlapBase` 相邻两段满足 `source.last = 2 > 1 = source.first`，与 `tickBase` 来源跨度首尾相接分离。 |
| 4 | `fourBases_empty_on_flat_inputs` | 第 1、2 项 | 边界见证：空输入与持平输入上四种基底均输出空列表（方向交替空真）。 |
| 5 | `fourBases_nonempty_alternating_witnesses` | 第 1 项 | 正例与前提满足见证：四种基底在非空多段输入上均满足对应强交替性质（含 `tickBase` 拐点持平且非连续时间戳仍满足 `source.last = source.first`）。 |
| 6 | `same_bars_nonempty_segment_vs_fractal_kline_levels` | 第 4 项 | 跨基底级别分离一（非空对照）：同一 45 根 K 线在默认九段规则下，`segmentBase`（1 段，非空）得 `BaseLevel .segments` 深度 0，`fractalDirectBase`（9 段）与 `klineOverlapBase`（11 段）均得深度 1。 |
| 7 | `same_ticks_three_bases_three_levels` | 第 4 项 | 跨基底级别分离二（同源逐笔三基底三深度）：同一 40 笔成交与 4 笔聚合的 10 根 K 线，默认九段规则下 `fractalDirectBase`（7 段）、`klineOverlapBase`（9 段）、`tickBase`（29 段）均为非空输出，局部规范深度分别为 0、1、2。 |
| 8 | `baseLevel_atMost_witness` | 第 2 项 | 前提满足见证：同标签 `BaseLevel.atMost` 的自反、传递与反对称具体实例。 |
| 9 | `fourBases_core_instantiation_witnesses` | 第 3 项 | 四实例套用与前提满足见证：四基底各自具体 `LevelTower` 的合法性、局部规范性、非零层深塔的 `3 ^ rows.length ≤ items.length` 与奇偶方向读数。 |
| 10 | `proxy_macdSeq_leadPulse_separates_k2_k5` | 第 5 项 | 主干 `Chan.Proxy.macdSeq` 分离见证：`k = 2, 5` 与 `(1,2,2)`、`(12,26,9)` 下粗收盘序列逐点相等而细周期 `dif` 与 `hist` 严格分离（零对负）。 |
| 11 | `proxy_macdSeq_sig1_hist_zero_boundary` | 第 5 项 | 边界见证：`sig = 1` 时 `dif = -1/3 < 0` 但 `hist = 0`，证明 `proxy_macdSeq_hist_separates_on_same_coarseClose` 中 `1 < sig` 前提不可省去。 |
| 12 | `proxy_macdSeq_single_impulse_cancels_dif_at_2_5` | 第 5 项 | 对比见证：FM-40a 单点脉冲在 `(2, 5, 2)` 时刻 3 使 `dif` 抵消归零（`0 = 0`，仅 `hist = -4/27`），说明全参数 `dif`/`hist` 统一分离需用 `leadPulseFinePath`。 |

## 6. 形状未定的项

1. **第 3 项子句：将主干其余核心定理统一改写为以 `BaseInterface` 为前提**
   - 归属：按 `#2709` 票面与任务书明确不在本票范围，登记为形状未定。
   - 缺什么：
     - `BaseInterface` 目前只映射单次静态输入 `b.Input → BaseOutput tag P`，而主干 `Chan.Defs.Limits` 的 `CanonicalUniqueSpec`、`DecompExistsSpec`、`BoundedTerminationSpec` 均参数化在 `History P → AltSeq P`（按前缀时间演化）上。要把这类规格直接提升到 `BaseInterface`，缺一套把 `History` / 前缀流适配到异构 `b.Input`（尤其是 `tickBase.Input` 为带严格增时证明的子类型，而非裸 `List (Bar P)`）的受锁接口层。
     - `segmentBase` 独有的管线定理（`SegLandPipeline.lean` 与 `SegmentBasics.lean` 中的 4 条）涉及笔表与线段确认机制，语义上属于线段基底专有属性，不应强行泛化到不经笔段的其余三种基底。
2. **第 2 项延伸：为 `BaseInterface` 增加接口律字段**
   - `Chan/Defs/Base/Instance.lean` 已入声明锁，本票不改定义；现有 `BaseInterface` 仅含 `Input` 与 `build` 两字段，已由四基底构造即满足。若未来需要把 `HasStrictPriceDir` 或 `HasJoinedEndpoints` 收入接口律，需按八步流程另立 `decl` 票，当前形状未定。

## 7. 观察

1. **主干 `BaseInterface` 消费面为零**：主干已有全部层级塔与极限核心定理均绕过 `BaseInterface` 直接消费 `AltSeq P` 或 `History P → AltSeq P`，故本票第 3 项通过薄桥接定理 `baseInterface_*` 把 `AltSeq` 层核心定理接到 `BaseInterface` 上，再由四基底实例直接套用，既不改核心定理也不改受锁定义。
2. **`segmentBase` 与其余三基底的几何分界**：`segmentBase` 因允许段内出现高于出口或低于入口的内部极值，在全部四种 `SegRuleConfig` 下都不满足共端折线 `Zigzag`（`p.1.zigEnd = p.2.zigStart`），但始终满足更贴合真实端价的 `HasJoinedEndpoints`（`p.1.exit = p.2.entry`）与 `HasStrictPriceDir`（`priceDir? = some dir`）；相反，`fractalDirectBase`、`klineOverlapBase`、`tickBase` 由 `alternateRanges` 按包络端点代填端价，在无包含或单点输入下同时满足三者。
3. **`klineNormalize` 对 `klineOverlapBase` 的必要性与跨度代价**：实测表明，若跳过 `klineNormalize` 把原始含包含 K 线直接输入 `priceRuns`，`IsZigzagAlt` 即在 4 根 K 线上失效；但经过 `klineNormalize` 合并吸收后，`klineOverlapBase` 的相邻段来源跨度可能出现重叠（如 `0..2` 与 `1..3`），不能照搬 `tickBase` 的 `p.1.source.last = p.2.source.first`。
4. **FM-40a 单脉冲路径在 `(2, 5, 2)` 的 `dif` 抵消**：`ProxyKernel.fineA` / `fineB` 在时刻 3 的 EMA 差为 `(1 - α)α`，当 `fast = 2, slow = 5` 时 `α_f = 2/3` 与 `α_s = 1/3` 互为补数导致 `dif` 精确抵消为 `0`；改用首根粗周期前 `k - 1` 步恒 `1`、其后恒 `0` 的 `fineLeadPulse k` 后，在时刻 `k - 1` 精确给出 `dif = α_s - α_f < 0` 与 `hist = 2(1 - α_sig)(α_s - α_f) < 0`，对任意 `k ≥ 2` 与任意合法参数均无抵消，且 `1 < sig` 恰好是 `hist < 0` 的充要边界。
5. **跨基底级别分离的非空与同源提升**：主干已有 `Fm84BasesAndRules.differentBasesDifferentDepth` 中 `segmentBase` 为空底退化（0 段）；本轮补充了 `sharedBarsFeed`（三基底均非空，深度 0/1/1）与同源逐笔 `sharedTickPackets`（三基底均非空，深度 0/1/2）两组见证，且显式使用 `BaseLevel tag` 读数函数，避免把跨基底深度误混为同一类型。

## 8. 交付文件校验与 SHA-256

校验命令输出见 `logs/verify_deliverables.log`、`logs/typecheck_stmts.log`、`logs/typecheck_witnesses.log`。

| 文件 | 路径 | 行数 | 定理 / 见证数 | SHA-256 |
|---|---|---|---|---|
| `Fm34Stmts.lean` | `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm34/Fm34Stmts.lean` | 261 | 21 条一般陈述（7 个辅助定义） | `662757a38163ac820e17d69e8eda73adf009e53b8f30d9f1f885554dcfb0569c` |
| `Fm34Witnesses.lean` | `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm34/Fm34Witnesses.lean` | 371 | 12 条具体见证（全部写完，零警告） | `27af09e04ac5ba48106ef32a4b612c66c64961387918a1e5a9cfd9bdf8d339a4` |
