# FM-34（#2709）陈述草稿反例先行核验报告

核验工位：SafeCode 本机 Claude Opus 5.5（非作者；起草方 `gemini-4-neon`）。票键 `fm34`。

## 0. 输入、基线与环境

| 对象 | 来源 | SHA-256（本机实测） |
|---|---|---|
| 任务书 `CEX-FM-34.md` | `/home/workspace/fm/tmp-work/w4/briefs-b5/` | `9c80018377e9964f38683821a422fa5a7a888ea87100340a39c0df8f4edc0232`（与派发一致） |
| 本机环境覆盖 `LOCAL-ENV.md` | 同上 | `4d5fea478fd31b4aa4e6d2320d8872ff97d236d48262113aba379534dc2358fd`（与派发一致） |
| `Fm34Stmts.lean` | `e400f91cab…:pack/w4-stmts/draft/Fm34Stmts.lean` | `662757a38163ac820e17d69e8eda73adf009e53b8f30d9f1f885554dcfb0569c`（与票面一致） |
| `Fm34Witnesses.lean` | `e400f91cab…:pack/w4-stmts/draft/Fm34Witnesses.lean` | `27af09e04ac5ba48106ef32a4b612c66c64961387918a1e5a9cfd9bdf8d339a4`（与票面一致） |
| 起草报告 | `c6681b2dd9…:pre-research/fm-pre-w4-draft-fm34/REPORT.md` | `7d08e06bec7bb95edbcd67939b0e04ff92fac0636f285ac198aa2ce26082876a` |

- 基线：主干 `8852fec33e6a2750b45f803e6a93bb354efb75fe`，Lean 工作副本 `/home/workspace/fm/tmp-work/w4/rev-src/formal_math`（与该主干逐文件相同，已编好的 `.lake/build`）。只走 `lk.sh` 包装（断网、只读依赖、全机 Lean 锁），未编译 Mathlib，未跑 `cargo`/`rustc`。
- `df -h /`（开工与收尾一致）：`/dev/sda3 479G 452G 28G 95% /`。
- 只读读取了主控工作树里的对象（`git show`），未在其中写入、检出或 `fetch`。未评论任何 issue 与 PR。
- 草稿 Lean 文件放在 `rev-src/formal_math/Scratch/fm34/`，收尾已删除；该目录下的文件只用 `lake env lean` 单文件检查，`.lake/build` 里没有留下 `Scratch` 产物（`find` 核对为空）。

## 1. 结论一行

可冻结 17 条，须改 0 条，须删 4 条，建议追加 1 条。草稿 21 条中删 4 条、追加 1 条，修订件 `Fm34Stmts.r1.lean` 共 18 条，类型检查通过（只有 18 个 `sorry` 警告）。见证文件 12 条全部通过内核，`#print axioms` 无 `sorryAx`，不改。

## 2. 类型检查、公理与禁用构造

- 草稿 `Fm34Stmts.lean`：`lake env lean` 通过，21 个 `declaration uses sorry` 警告，无其他输出（`logs/typecheck_stmts.log`）。
- `Fm34Witnesses.lean` 加 12 行 `#print axioms`（`lean/WitAx.lean`）：内核全过，约 12 秒。9 条只依赖 `propext`、`Quot.sound`；三条 MACD 见证另依赖 `Classical.choice`（来自 `ℚ` 的序与 Mathlib）；`baseLevel_atMost_witness` 不依赖公理。无 `sorryAx`（`logs/typecheck_witnesses_axioms.log`）。
- 两份草稿与修订件 `grep` 均无 `native_decide`、`axiom `、`unsafe`、`implemented_by`、`set_option`。

## 3. 平凡战术探针

21 条陈述各自单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`（每个战术一个文件，避开 Lean 的错误条数上限；`scripts/gen_probes.py`、`scripts/parse_probes.py`、`lean/Probe_*.lean`、`logs/probe_*.log`）。

- 结果：126 次尝试全部失败，没有一条被六个平凡战术之一一步证完（`logs/probes_summary.txt` 为空）。
- 另做「单项 `exact`」探针（`lean/OneTerm.lean`、`logs/oneterm.log`），以下各条一个项即证完：
  - 陈述 1 `baseInterface_output_alternating`：`exact (b.build x).seq.alternating`，即类型字段投影。
  - 陈述 11 至 14（四条桥接）：分别是 `localCanonical_carry_param_eq p`、`localCanonical_nocap_eq`、`three_pow_rows_le t hvalid hmin hne`、`altSeq_dir_eq_iff_parity _ ha hc` 的直接特化。
  - 陈述 15 至 18（四条实例套用）：都是 `exact localCanonical_carry_param_eq p`，不经过桥接。
  - 陈述 19 `coarseClose_fineZero_eq_fineLeadPulse`：`simp only [coarseClose, fineZero, fineLeadPulse]; split <;> first | rfl | omega` 证完，且 Lean 报告前提 `hk` 未被使用。

## 4. 穷举与实算

| 编号 | 检查对象 | 穷举域 | 实例数 | 失败 | 日志 |
|---|---|---|---|---|---|
| E1 | `fractalDirectBase` 三谓词合取、`directPivots` 顶底交替、`klineOverlapBase` 三谓词合取，两种 `InitIncludePolicy` | 端点取 `0..3` 的全部 10 种 K 线（含单点、宽 K 线、包含、单端相等），长度 0 至 5 的全部列 111,111 条 | 222,222 输入次；分型直连与 `directPivots` 444,444 次检查，K 线重叠 222,222 次 | 0 | `logs/exhaust_bars_ticks.log` |
| E1′ | 同上 | 端点取 `0..5` 的 21 种 K 线，长度 0 至 3，共 9,724 条 | 19,448 输入次 | 0 | 同上 |
| E2 | 裸 `priceRuns` 的 `HasStrictPriceDir`（不经 `klineNormalize`） | E1 与 E1′ 的全部列，跨度取下标 | 111,111 + 9,724 | 0 | 同上 |
| E3 | `tickBase` 四项合取（含跨度首尾相接） | 价格 `0..3` 长度 0 至 8 共 87,381 条；价格 `0..2` 长度 0 至 10 共 88,573 条；时间戳两种（连续、`i²+i` 非均匀间隔） | 174,762 + 177,146 | 0 | 同上 |
| E4 | `segmentBase` 的 `HasStrictPriceDir ∧ HasJoinedEndpoints` | 随机折线 K 线（宽度 0 与 0 至 2，带噪声），2 种开头策略 × 8 种取笔规则（含乱填 `⟨0,0,false⟩`、`⟨1,0,true⟩`、`⟨2,7,true⟩`、`⟨0,12,false⟩`）× 起点 `{0,1,2,5}` × 4 种线段配置 | 20,480 次（至少两段的 5,786 次） | 0 | `lean/Exhaust.lean`（`runSeg`），首轮输出见第 4 节说明 |
| E5 | 同上，并核原始线段相邻接续与方向交替 | 随机交替折点列（值域 `0..2`、`0..4`、`0..3`，含大量等值折点，以触发主配置的起价并列与并笔），放大 8 倍后每腿 4 根单点 K 线；取笔规则 `oldPenRule` 或四种；起点 0 至 3 | 188,000 次（至少两段的 62,082 次；其中 `Zigzag` 不成立 9,583 次） | 0 | `logs/exhaust_pivots.log` |
| E6 | 陈述 19 至 21 的数值内容（精确有理数，照 `Chan.Proxy.macdSeq` 递推） | 陈述 19：`k = 0..12`、`m = 0..30`；陈述 20：`k = 2..8`、`1 ≤ fast < slow ≤ 20`、`sig = 1..10`；陈述 21：其中 `sig ≥ 2` | 403；13,300；11,970 | 0 | `scripts/macd_check.py`、`logs/macd_check.log` |
| E7 | 播种敏感性（同一对路径在其他播种下是否仍分离） | `k = 2..5`、`slow ≤ 10`、`sig ≤ 5`，`atZero` 与 `priorState` 播种 | 各 900 | `atZero` 下 226 组整点 `MacdPoint` 不分离；`priorState` 下 1 组 | 同上 |

E4 首轮（`runSeg`）的计数在开发过程中直接打印：`(checked=10240 fails=0, 非空 6912, 至少两段 2962, Zigzag 不成立 1010)` 与 `(checked=10240 fails=0, 6928, 2824, 828)`；该轮输出未单独存日志，脚本原样留在 `lean/Exhaust.lean`，可重跑。

穷举界的说明：E1 至 E3 是有界全量；`segmentBase` 需要几十根 K 线才出段，不能全量，E4、E5 是有界随机，种子固定可复现。主配置的接续性另有主干定理支撑（第 5 节陈述 5）。

## 5. 逐条表（草稿 21 条）

| # | 陈述 | 票面项 | 穷举／实算 | 探针 | 结论 | 说明 |
|---|---|---|---|---|---|---|
| 1 | `baseInterface_output_alternating` | 1 | 类型给出 | 六战术均未证；`exact (b.build x).seq.alternating` 一项证完 | 可冻结 | 第 1 项的自然读法就是 `AltSeq.alternating`（`BaseInterface` 文档串：「产出的 M4 交替区间」）。四个基底都由类型直接给出，无输入前提。本条是字段投影，作为第 1 项结论的记录保留。 |
| 2 | `priceDir_chain_of_strictPriceDir` | 1（附加） | 无反例（由定义可推） | 六战术均未证 | 可冻结 | 是真命题。属于票面之外的附加刻画。 |
| 3 | `directPivots_kind_alternating` | 1（附加） | E1：0 失败 | 六战术均未证 | 可冻结 | `fractalDirectBase` 的上游引理。 |
| 4 | `priceRuns_strictPriceDir` | 1（附加） | E2：0 失败 | 六战术均未证 | 可冻结 | 对代填端价而言，本条等价于「每一段包络 `lo < hi`」。草稿给 `HasStrictPriceDir` 写的文档串称「真实端价」，但 `Seg` 文档串明说区间代填基底的两价不是观测价；修订件已改文档串（不改签名）。 |
| 5 | `segmentBase_strictPriceDir_and_joined` | 1（附加） | E4、E5：208,480 次 0 失败；原始线段相邻接续 188,000 次 0 失败 | 六战术均未证 | 可冻结 | 主干 `pipeline_main_wellformed_and_m4_exact` 已给出 `.main` 下原始线段首笔下标接续、方向交替，且输出等于 `ss.map Segment.toSeg`（`parseSegments.go` 改向不生效）；`pipeline_nonmain_m4_exact` 给出非主配置的全记录等式。严格方向来自 `Segment.forward`，相接来自笔链共用分型。 |
| 6 | `fractalDirectBase_strictPriceDir_zigzag_joined` | 1（附加） | E1：0 失败 | 六战术均未证 | 可冻结 | 对 `alternateRanges` 产出的段，`entry`/`exit` 就是 `zigStart`/`zigEnd`，所以 `HasJoinedEndpoints` 与 `IsZigzagAlt` 逐项同义，第三个合取项与第二个重复。不算阻断，见观察 2。 |
| 7 | `klineOverlapBase_strictPriceDir_zigzag_joined` | 1（附加） | E1：0 失败 | 六战术均未证 | 可冻结 | 同第 6 条，合取项重复。 |
| 8 | `tickBase_strictPriceDir_zigzag_joined_spans` | 1（附加） | E3：351,908 次 0 失败 | 六战术均未证 | 可冻结 | 跨度首尾相接对非均匀时间戳与等价拐点都成立。 |
| 9 | `fourBases_empty_input_nil` | 2（起草方归属） | 平凡为真 | 六战术均未证（`P` 为自由变量，`decide` 不适用） | 可冻结 | `segmentBase` 那一项已由主干 `Chan.Proofs.SegLand.segmentBase_eq_nil_of_le`（取 `xs = []`）给出。与第 2 项「满足接口」的意思无关，只是空输入行为。 |
| 10 | `baseLevel_atMost_preorder` | 2（起草方归属） | 平凡为真（`Nat` 的 `≤`） | 六战术均未证 | 可冻结 | 与第 2 项无关；内容是 M14 声明 `BaseLevel.atMost` 的偏序性质，归第 4 项「级别名只在同标签下比较」更贴切。签名不改。 |
| 11 | `baseInterface_localCanonical_carry_eq` | 3 | 不适用 | 六战术均未证；一项 `exact` 证完 | **须删** | 是把 `AltSeq` 层主干定理改写成以 `BaseInterface` 为前提的版本，而票面第 3 项写明「把核心定理改写成对任意基底的版本不在本票」，与票面对应项的意思不符。内容上也只是把 `base := (b.build x).seq` 代入，没有新内容。 |
| 12 | `baseInterface_localCanonical_nocap_eq` | 3 | 同上 | 同上 | **须删** | 同第 11 条。 |
| 13 | `baseInterface_three_pow_rows_le` | 3 | 同上 | 同上 | **须删** | 同第 11 条。 |
| 14 | `baseInterface_dir_eq_iff_parity` | 3 | 同上 | 同上 | **须删** | 同第 11 条。 |
| 15 | `segmentBase_localCanonical_carry_eq` | 3（实例套用） | 不适用 | 六战术均未证；`exact localCanonical_carry_param_eq p` | 可冻结 | 票面要的就是「每个基底至少套用一条」，套用本来就是一项。原文档串称套用第 11 条，第 11 条删除后，修订件把文档串改指主干定理（签名不变）。 |
| 16 | `fractalDirectBase_localCanonical_carry_eq` | 3（实例套用） | 同上 | 同上 | 可冻结 | 同第 15 条。 |
| 17 | `klineOverlapBase_localCanonical_carry_eq` | 3（实例套用） | 同上 | 同上 | 可冻结 | 同第 15 条。 |
| 18 | `tickBase_localCanonical_carry_eq` | 3（实例套用） | 同上 | 同上 | 可冻结 | 同第 15 条。 |
| 19 | `coarseClose_fineZero_eq_fineLeadPulse` | 5 | E6：403 组 0 失败，`k = 0, 1` 也成立 | 六战术均未证；`simp only` 加 `split` 一步半证完 | 可冻结 | 前提 `hk : 2 ≤ k` 多余（不在封闭阻断清单内，可留可去）。 |
| 20 | `proxy_macdSeq_dif_separates_on_same_coarseClose` | 5 | E6：13,300 组 0 失败；闭式 `dif = α_slow − α_fast < 0` | 六战术均未证 | 可冻结 | 只覆盖 `MacdParams.firstValue` 播种，文档串已如实写明。E7 显示 `atZero` 播种下同一对路径会失效，所以这个限制是实质性的，见观察 5。 |
| 21 | `proxy_macdSeq_hist_separates_on_same_coarseClose` | 5 | E6：11,970 组 0 失败；闭式 `hist = 2(1 − α_sig)·dif`，`sig = 1` 时 `α_sig = 1` | 六战术均未证 | 可冻结 | `1 < sig` 正是这对路径下 `hist < 0` 的充要条件。 |

前提可满足性：第 2 条由 `fourBases_nonempty_alternating_witnesses` 满足；第 19 至 21 条前提是 `2 ≤ k`、`fast < slow`、`1 < sig`，见证 10 已实例化；其余各条没有命题前提。没有发现不可满足的前提。缺省与越界读数：草稿里的读数只有 `items[i]?`（第 14 条，删除）与 `coarseClose`（下标不越界）。没有结论只靠缺省值成立的情形。

## 6. 任务书第 1 至 6 点逐项核对

1. **「主干已有」与「部分覆盖」。** 逐条读了陈述本身。
   - 第 1 项：`pipeline_main_wellformed_and_m4_exact` 确实只管 `segmentBase … .main`，给出原始线段接续、方向交替与全记录等式。非主配置另有 `pipeline_nonmain_m4_exact`（全记录等式）。交替本身对四个基底都由 `AltSeq` 类型给出。
   - 第 4 项：`differentBasesDifferentDepth` 只比裸 `cuts.length`；`segmentBase` 在其 12 根输入上 0 段（同文件 `differentBasesDifferentFirstLayer` 写明）；不含 `klineOverlapBase`、`tickBase`。属实。
   - 第 5 项：`refutePointwiseSignEquiv` 在审计 `ExactRat` 实现上，对一切 `k ≥ 2` 与合法参数否证「逐点同号加强命题」。主干代理 `macdSeq` 上只有固定参数个案：`proxyOnTwoPrices`、`ProxyKernelWitnesses.fine_macd_hist_separates`，以及单均线的 `fine_ema_separates`。属实。
   - 第 3 项：全仓（除 `Instance.lean` 定义处）没有任何文件提到 `BaseInterface`，以它为前提的公开定理确为 0 条。`Chan/Proofs/` 里绑定具体基底的公开定理只绑 `segmentBase`，共 4 条（`SegLandPipeline.lean` 3 条、`SegmentBasics.lean` 1 条）。属实。
   - 起草方的「主干已有」没有不属实的行，不产生缺陈述。补充一点：第 9 条的 `segmentBase` 合取项主干已有（`segmentBase_eq_nil_of_le`），起草报告记为缺，属于少报，不影响冻结。
2. **第 1 项。** `AltSeq.alternating` 是票面「方向交替区间序列」的自然读法：`BaseInterface` 文档串写的是「产出的 M4 交替区间」，`AltSeq` 文档串写的是「只要求相邻段反向」。所以第 1 项对四个基底由类型直接给出，新造的 `HasStrictPriceDir`、`HasJoinedEndpoints` 对票面不是必需的。`Zigzag` 是 `Chan.Defs.Alt` 的另一个谓词，票面要求「先定按哪个谓词读，不成立的给反例」，因此 `IsZigzagAlt` 的正反结论在范围内。
   - `segmentBase` 不满足 `Zigzag` 的反例（见证 1）是真实输入上的现象：输入是 73 根合法单点 K 线，经完整的 `klineNormalize`、`parsePens`、`parseSegments` 管线，没有手造笔列。
   - 实质上它就是「端点标准化口径」的差异：`zigStart`/`zigEnd` 取包络的低高，等于 `standardizeSegment` 视图；真实端价仍然相接（`exit = entry`，本机复算首两段为 `(zigEnd, zigStart, exit, entry) = (100, 110, 100, 100)`）。这与 #2696 入库的 `fm33_standardizeSegment_not_polyline` 一致：主配置下存在真实端价相接而标准化端点不相接的已确认相邻段。见证 1 把这一点扩到四种配置。本机另核：开头策略取上或下、取笔规则取 `oldPenRule` 或 `newPenRule` 都同样不满足（`lean/W1Eval.lean`）。E5 中 `Zigzag` 不成立 9,583 次，属常见现象。
   - 跳过 `klineNormalize` 的裸 `priceRuns` 反例（见证 2）是对内核函数的反例，不是对基底的反例，其文档串如实写明。
   - `klineOverlapBase` 跨度重叠（见证 3）在本机复核成立。
3. **第 2 项。** 属实：`BaseInterface` 只有 `Input`、`build` 两个字段，没有接口律；四个基底的定义本身就是该类型的值。票面「满足基底接口」在现行声明下是空洞的，由类型检查直接满足，写不出有内容的定理。起草方补的两条都不是「满足接口」的意思：第 9 条是空输入行为，第 10 条是 `BaseLevel` 的偏序。两条都是真命题，保留，归属见第 5 节表。
4. **第 3 项。** 四条桥接（第 11 至 14 条）都是 `AltSeq` 层主干定理代入 `(b.build x).seq` 的一项特化。套用的核心定理（`localCanonical_carry_param_eq` 等）不是以 `BaseInterface` 为前提的定理，而是对任意 `AltSeq` 的定理，比「对任意基底」更一般。所以 M14 卡片「核心定理只证一次、四实例套用」在 `AltSeq` 层已经实现，凡输入是单个静态 `AltSeq` 的核心定理都能直接套用。四条实例套用（第 15 至 18 条）不经过桥接，直接一项套用主干定理。桥接属于票面明示不在本票的改写，判须删。
5. **第 4 项。**
   - `baseLevelOfTower`（陈述文件）与 `levelOfTower`（见证文件）是起草方新造的读数，内容就是 `⟨t.cuts.length⟩`，与主干审计用的 `cuts.length` 同义，只多包了基底标签。它不是为得到结论而造的。但陈述文件里没有任何陈述用到 `baseLevelOfTower`，修订件移出了它；见证文件里的 `levelOfTower` 照旧。
   - 读数接受任意塔，只有配合 `IsLocalCanonical = true` 与唯一性定理才是「级别名」，两条见证都检查了 `IsLocalCanonical`。
   - 输入都是手给的：`sharedBarsFeed = zigPointBars [0, 20, 4, …]`，`sharedTickPackets` 为 10 组手写价位。文档串说明了构造方式，没有用「手给」二字。
   - 「同一段走势」的意思：见证 6 是同一串 45 根 K 线喂给三个基底；见证 7 是同一串 40 笔成交，逐笔基底直接吃成交，两个 K 线基底吃按 4 笔聚合的 10 根 K 线。见证 7 的同源性更贴切。
   - 见证 6 与 7 都比较 `depth` 数值；不同基底的 `BaseLevel` 本来就是不同类型，比较数值是与主干审计一致的读法。
6. **第 5 项。**
   - 把「大周期图」读成 `coarseClose k price m = price (k*m + k − 1)`（每根粗 K 线收盘取其最后一个细周期价）是自然的。
   - 第 19 至 21 条在 E6 的穷举里成立，并有闭式解。
   - `sig = 1` 边界见证说明了第 21 条去掉 `1 < sig` 后为假（`hist = 0`），所称属实。
   - `(2, 5, 2)` 对比见证复算属实：`α_f(1 − α_f) = α_s(1 − α_s) = 2/9`，`dif` 抵消，`hist = −4/27`。但其文档串说「说明……须改用 `leadPulseFinePath`」比所证宽：它只说明 FM-40a 的单点脉冲在该参数、该时刻 `dif` 不分离（`hist` 仍分离），不证明必须换路径。见观察 4。
   - 草稿三条陈述合起来蕴含票面要的否证，但没有一条直接写出「细周期调参等于粗周期图」不成立。建议追加一条（第 7 节），本机已用第 19、20 条把它推出来并类型检查通过（`lean/R1Derive.lean`、`logs/r1_append_derivation.log`）。

## 7. 阻断与替换签名

- 无反例、无不可满足前提、无类型检查不过。
- 与票面意思不符，须删 4 条：`baseInterface_localCanonical_carry_eq`、`baseInterface_localCanonical_nocap_eq`、`baseInterface_three_pow_rows_le`、`baseInterface_dir_eq_iff_parity`。处置是删除，不给替换签名。
- 随删除做的非签名改动（修订件已做）：
  - 第 15 至 18 条文档串改指 `Chan.Proofs.CanonicalTower.localCanonical_carry_param_eq`。
  - 第 3 项节标题改为「四实例直接套用主干核心定理（核心定理改写为以 `BaseInterface` 为前提的版本不在本票）」。
  - `HasStrictPriceDir`、`HasJoinedEndpoints` 文档串去掉「真实端价」的说法。
  - 移出未被使用的 `baseLevelOfTower`。

### 建议追加的签名（第 5 项，放在 `Item5ProxyMacdSeparation` 节末）

```lean
/-- 对任意周期倍数 `k ≥ 2`、任意首值播种的细周期参数 `(fast, slow, sig)` 与任意粗周期参数 `q`（周期与播种方式均不限），
细周期 `macdSeq` 在各粗周期收盘时刻 `k * m + (k - 1)` 的读数不能对所有细周期价格序列都等于粗周期收盘序列
`coarseClose k price` 上的 `macdSeq q` 读数；即「把细周期 MACD 参数调大等于大周期图」在主干代理实现上不成立。 -/
theorem proxy_fine_macd_ne_coarse_macd (k : Nat) (hk : 2 ≤ k)
    (fast slow sig : ℕ+) (hOrder : fast < slow) (q : MacdParams) :
    ¬ ∀ price : ℕ → ℚ, ∀ m : ℕ,
      macdSeq (MacdParams.firstValue fast slow sig hOrder) price (k * m + (k - 1)) =
        macdSeq q (coarseClose k price) m := by
  sorry
```

`q` 不限周期与播种，所以「调大」的一切取法都包含在内。细周期一侧限首值播种，与第 20 条一致。

### 修订件

`Fm34Stmts.r1.lean`：草稿 21 条删 4 条、追加 1 条，共 18 条。`lake env lean` 通过，只有 18 个 `sorry` 警告（`logs/typecheck_stmts_r1.log`），禁用构造扫描为空。`Fm34Witnesses.lean` 不改。

## 8. 观察

1. **第 2 项是空洞的。** `BaseInterface` 没有接口律，「满足基底接口」只能在类型层成立。若要让第 2 项有内容，需另立 `decl` 票给接口加律字段，例如 `AltSeq` 之外的端价相接或共端要求。按本报告的穷举，共端律只对三个区间代填基底成立，`segmentBase` 不满足。
2. **强谓词在区间代填基底上是代填产物。** `fractalDirectBase`、`klineOverlapBase`、`tickBase` 都经 `alternateRanges` 代填两价，所以这三个基底上 `HasStrictPriceDir` 就是「每段包络非退化」，`HasJoinedEndpoints` 就是 `IsZigzagAlt`。第 6、7、8 条里这两个合取项重复，但不算错。只在 `segmentBase` 上，两个强谓词才说的是真实端价（第 5 条）。
3. **主配置的「原切片不成段时跳过该行」。** `walkMain` 文档串允许跳行。若真的跳行，下一段可能与上一段同向，`parseSegments.go` 的改向会让第 5 条失败。主干 `pipeline_main_wellformed_and_m4_exact` 的 `IsChain` 合取项已经排除了这种情况，E5 的 188,000 次接续检查也未见跳行。第 5 条证明时可直接引用该定理。
4. **见证文档串比所证宽的几处（不阻断，建议入库时措辞收紧）。**
   - 见证 1 文档串写了「首两段 `100 ≠ 110`」，陈述只检查 `checkStrictJoinedZig = (true, true, false)`，没有固定这两个数。本机复算数值属实。
   - 见证 9 文档串称「对全部四种基底给出……指数界／奇偶方向读数核验」：奇偶读数只核了 `segmentBase`，指数界只核了另外三个基底（`segmentBase` 用的是 0 层塔，不满足 `hne`）。它也没有调用任何陈述，只是具体算值。
   - 见证 12 的「须改用」见第 6 节第 6 点。
   - 手给输入（各 `zigPointBars`、`sharedTickPackets`、`tickFlatTurnInput`）文档串写了构造方式，没有写「手给」，入库时宜补上。
5. **播种限制。** 第 20、21 条与追加条只覆盖首值播种的细周期参数。E7 显示：`atZero` 播种忽略时刻 0 的价格，`k = 2` 时这对路径完全不分离。所以对任意播种的否证需要另换路径；票面说的是「参数调大」，按周期理解时首值播种的限制可以接受。
6. **主干审计与本条的关系。** `Fm84M14.refutePointwiseSignEquiv` 的文档串明说它否证的是项目提出的「逐点同号加强命题」，「不冒称用它否证原句本身」（原文 063:24 说的是「效果其实是一样的」）。追加条同样是加强读法下的否证（逐点相等），入库文档串宜照此口径，不写成否证原句。
7. **重复定义。** 见证文件的 `mkOneRow` 与主干 `Chan.Proofs.CanonicalTower.History.mkOneRowTower` 同功能（`Fm84BasesAndRules` 用的是后者）；`levelOfTower` 与已移出的 `baseLevelOfTower` 同义。入库时宜改用主干构造。
8. **陈述 19 的 `hk` 多余**（`k = 0, 1` 时结论也成立），可留可去，不影响冻结。

## 9. 文件清单

SHA-256 见回复正文与下方命令输出（`sha256sum` 于收尾时计算）。

- `REPORT.md`（本文件）
- `Fm34Stmts.r1.lean`（修订件）
- `in/`：三份输入的本地副本（用于核对摘要）
- `scripts/gen_probes.py`、`scripts/parse_probes.py`、`scripts/macd_check.py`
- `lean/`：`Exhaust.lean`（穷举）、`Probe_*.lean`（六种探针）、`OneTerm.lean`（单项探针）、`WitAx.lean`（见证加公理打印）、`W1Eval.lean`（见证 1 数值复算）、`R1Derive.lean`（追加条由第 19、20 条推出）
- `logs/`：各次运行日志（`probes.log` 是第一版生成器的错误运行，被错误条数上限截断，作废，以 `probe_*.log` 为准）
