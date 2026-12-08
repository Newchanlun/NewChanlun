# FM-31（#2650）分型陈述起草报告

价格至少有两个不同值时，按合并中心下标读取分型是否存在、种类和极值，候选最小确认延迟均为 **1 根**。改用分型输出序号读整个对象，或读全历史分型总数，则没有统一的有限上界。先归并原始 K 线再做这五种读取时，五种都没有统一的原始步数上界。无界结论有 `Fin 2` 上覆盖任意候选延迟的 Lean 见证；一般价格类型上的命题及合并历史的一步上界是待独审的陈述。

基线 `10cd29857b1805699638177e05324c6cf152c2e5`；任务书取自 `43588a51b1d36f714b5042de9632e2996a7955ab`，已核对指派给出的 SHA-256。下列源文件与行号均绑定该主干基线。票面为 [#2650](https://github.com/Newchanlun/NewChanlun/issues/2650)。

## 逐项对照主干

文件路径相对于基线的 `formal_math/`。声明标记为 `private` 时，列的是源码命名空间和名称，不能从其他模块直接调用。

| 票面小项 | 现有声明、位置及覆盖 | 起草判断 |
|---|---|---|
| 1a 分类互斥及返回值与四种几何形状对应 | `Chan.Defs.Base.classifyTriple`，`Chan/Defs/Base/Fractal.lean:20`，返回单个 `Option`，但返回类型不能证明四个几何条件互斥。`Chan.Proofs.PenInvariantsDual.classifyTriple_dual`，`Chan/Proofs/PenInvariantsDual.lean:78`，只证明对偶。 | 缺通用双向规格与几何唯一性；写 A1、A2。 |
| 1b 相邻两对无包含时穷尽 | `Chan.Proofs.KlineBasics.not_hasInclusion_iff_strict`，`Chan/Proofs/KlineBasics.lean:521`，只给单对的两种方向。W2 的 `ChanTest.Closeout2321Regressions.w2_classifyTriple_domain_and_dual`（`ChanTest/Closeout2321Regressions.lean:125`）及 `ChanTest.Fm10dBaseRegressions.w2_classifyTriple_none_cases`、`ChanTest.Fm10dBaseRegressions.w2_classifyTriple_rising_falling_dual`（`ChanTest/Fm10dBaseRegressions.lean:69,73`）覆盖若干具体输入。 | 缺三根定理。A1、A2 合起来给出唯一的分类返回值。 |
| 1c 三根两两无包含时互斥且穷尽 | `Chan.Defs.Base.IsInclusionFree`，`Chan/Defs/Base/Kline.lean:76`，检查相邻项，未禁止首尾包含。 | 两两口径也成立，两两前提蕴含 A2 的两个相邻前提，不重复列陈述。见证既给四类两两无包含实例，也给首尾相等仍为顶的严格分离。 |
| 2a 任意 `LocalFractal` 的极值落在值域内 | `Chan.Proofs.SegLand.hullInterval_extrema`，`Chan/Proofs/SegLandModel.lean:496`，给一般包络端点界。`Chan.Proofs.PenInvariantsUniqueness.top_range_hi_eq_extreme`、`Chan.Proofs.PenInvariantsUniqueness.bottom_range_lo_eq_extreme`（`Chan/Proofs/PenInvariantsUniqueness.lean:216,238`，私有）及 `Chan.Proofs.PenStateMachine.localFractal_range_hi_of_top`、`Chan.Proofs.PenStateMachine.localFractal_range_lo_of_bottom`（`Chan/Proofs/PenStateMachine.lean:734,726`，私有）分别给顶、底端点等式。 | 两个私有分支合用 `Bar.ordered` 已足以推出结论，缺可引用的统一接口；写 B1，不重复写端点定理。 |
| 2b 扫描结果的极值落在值域内 | `Chan.Proofs.PenInvariantsDual.dualLocalFractal_extreme`（`Chan/Proofs/PenInvariantsDual.lean:139`）只给对偶交换；`ChanTest.Fm10dBaseRegressions.w3_scanLocalFractals_and_mirror`（`ChanTest/Fm10dBaseRegressions.lean:82`）只核对样本上的中心、极值等字段。 | 缺直接通用结果。每个扫描元素已具有 `LocalFractal` 类型，直接实例化 B1，无需另加扫描成员前提。 |
| 3a 合并历史：中心是否存在 | `Chan.Proofs.PenInvariantsBase.scanFractalsFrom_spec`、`Chan.Proofs.PenInvariantsBase.scanLocalFractals_pairwise_first`、`Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem?`（`Chan/Proofs/PenInvariantsBase.lean:83,127,134`）给排序及三根读回，只是同一历史的结论。`Chan.Proofs.PenStateMachine.scanLocalFractals_append_cases`（`Chan/Proofs/PenStateMachine.lean:987`，私有）给单步追加分解，不给公开的延迟律。 | 缺针对该读数的延迟定理；写 C1，延迟 0 有见证。 |
| 3b 合并历史：中心种类 | `Chan.Proofs.PenInvariantsDual.scanLocalFractals_dual`（`Chan/Proofs/PenInvariantsDual.lean:216`）只给整体对偶等变，未比较截短历史。 | 缺；写 C2，延迟 0 有见证。 |
| 3c 合并历史：中心极值价格 | `Chan.Proofs.PenInvariantsDual.dualLocalFractal_extreme`（同 2b）不比较时间前缀。 | 缺；写 C3，延迟 0 有见证。 |
| 3d 合并历史：第 j 个分型对象 | `Chan.Proofs.PenStateMachine.scanFractalsFrom_append_prefix`（`Chan/Proofs/PenStateMachine.lean:74`，私有）给已有对象按序保留，未保证它在第 `j+k` 根时已出现。`Chan.Proofs.PenSublist.penPivots_subset_scanLocalFractals`（`Chan/Proofs/PenSublist.lean:213`）是笔端点成员关系。 | 缺；写 C4。无界家族让索引 0 在截前无值，完整历史有值。 |
| 3e 合并历史：分型总数 | `Chan.Proofs.HistoryBasics.delayedCausal_of_le`、`Chan.Proofs.HistoryBasics.delayedCausal_iff_confirmed`（`Chan/Proofs/HistoryBasics.lean:251,258`）给通则，后者不指定任何扫描。`Chan.Proofs.HistoryBasics.not_delayedCausal_length`（同文件第 288 行）读的是整个输入长度，不是分型数。 | 缺；写 C5。同一无界家族上总数从 0 到 1。 |
| 3f 原始历史：中心是否存在 | `Chan.Proofs.KlineBasics.fm30DelayOwnerAt_causal_zero`（`Chan/Proofs/KlineBasicsDelay.lean:110`）读原始根所属的合并项编号；不是合并中心处的分型存在读数。 | 缺；写 C6。 |
| 3g 原始历史：中心种类 | `Chan.Proofs.KlineBasics.fm30SettledRangeAtEnd_causal_one`（`Chan/Proofs/KlineBasicsSettled.lean:112`）按原始来源末端读已落定合并项的值域；不是按合并中心读种类。 | 缺；写 C7。 |
| 3h 原始历史：中心极值价格 | `Chan.Proofs.KlineBasics.fm30DelayRangeAt_unbounded`（`Chan/Proofs/KlineBasicsDelay.lean:181`）针对第 j 个合并项值域，不针对扫描后中心极值。 | 缺；写 C8。 |
| 3i 原始历史：第 j 个分型对象 | `Chan.Proofs.KlineBasics.fm30DelaySpanAt_unbounded`（`Chan/Proofs/KlineBasicsDelay.lean:229`）只读合并根跨度；`Chan.Proofs.KlineBasics.fm30Settled_getElem_append`、`Chan.Proofs.KlineBasics.fm30Settled_getElem_end_window`（`Chan/Proofs/KlineBasicsSettled.lean:161,173`）关于落定合并根。 | 缺；写 C9。单独见证还显示分型已经出现时右根字段也可能改写。 |
| 3j 原始历史：分型总数 | `Chan.Proofs.KlineBasics.fm30DelayOutputCount_unbounded`（`Chan/Proofs/KlineBasicsDelay.lean:250`）针对合并根数。 | 缺；写 C10。 |

1a 和 1b 的判定以 `Bar.strictUp`、`Bar.strictDown`（`Chan/Defs/Order/Bar.lean:23,27`）与 `hasInclusion`（`Chan/Defs/Base/Kline.lean:35`）为准，端点相等归包含，不归任何严格方向。2a 和 2b 的极值是 `LocalFractal.extreme`（`Chan/Defs/Base/Fractal.lean:60`）返回的价格，值域是 `LocalFractal.range`（同文件第 51 行）返回的三根价格包络。不是 `extremeAt` 的原始下标，也不是中心根来源跨度。下游 `Chan/Defs/Base/Pen.lean` 消费分型做笔，不另定义本票的局部分型判据。

额外检索范围为基线 `Chan/`、`ChanTest/`，按 `classifyTriple`、`hasInclusion`、`scanFractalsFrom`、`scanLocalFractals`、`LocalFractal.range/extreme`、`hullInterval`、`DelayedCausal` 与对应命名变体查找，核对有望覆盖的命题及其量词、输入和输出。未发现表内新增陈述的公开同题定理。

## 延迟读数与立项形状

`Chan.Defs.Path.DelayedCausal`（`Chan/Defs/Path/History.lean:49`）在零起算下标 `i` 且 `i+k<h.length` 时，比较 `f (h.take (i+k+1)) i` 与 `f h i`。原始历史的前缀按原始根截取；归并后查询中心，仍按合并序号寻址。输出序号也是零起算。计数始终是整段输入的总数，不把参数 `i` 解释为累计计数的截止点。

| 读数 | 合并历史 | 原始历史先归并 |
|---|---|---|
| 中心下标的存在布尔值 | 1 根；0 根有反例 | 无界 |
| 同一下标的分型种类 `Option FractalKind` | 1 根；0 根有反例 | 无界 |
| 同一下标的极值价格 `Option P` | 1 根；0 根有反例 | 无界 |
| 第 j 个扫描分型 `Option (LocalFractal P)` | 无界 | 无界 |
| 分型总数 `Nat` | 无界 | 无界 |

候选一步上界的理由：中心 0 从不出现。从中心 1 起，扫描只有一处窗口可能产出该中心，窗口只读 `i-1,i,i+1` 三根，追加合并根不改变这些输入字段。延迟 0 的内核见证读取合并序列 `[0,1,0]` 的中心 1：截到两根时三种读数均缺，全历史给出顶、极值 1。

无界见证用两个单点价格。对任意 `k`，合并历史前 `k+1` 根均为低，接高、低两根后才出现首个分型。原始历史前 `k+2` 根均为低，任一初始方向下都归为一根；接高、低后才出现中心 1 的顶。所用截短点均满足 `i+k<h.length`。这里的原始中心无界是「第一次读到」无界，不是已经出现的顶无限改种类。另一个内核见证在 `[0,2,0]` 后加区间 `[0,1]`，全输出对象的右根改写，已出现的中心种类和极值未改。

**形状未定：无。** 具体化了票面要求的五种读数。价格只有一个值时，严格方向不可能出现，所有这些分型读数恒为无值、假或零，因而延迟 0；无界草案已加 `Nontrivial P`。合并历史按裸 `History (MergedBar P)` 量化，无界见证的相邻等价区间是此类型允许的输入，但不是 `klineNormalize` 的输出。若之后要把历史限制为可达归并序列，或按原始下标寻址已落定的中心，需要另外指定读取函数和合法域，不能把此次读数直接移植过去。

## 起草前的实算

[enumerate.py](enumerate.py) 复刻固定基线定义，用包含单点和共端点的 6 个价格闭区间，价格取 0、1、2；日志见 [enumeration.log](enumeration.log)。四类方向条件单独计算，与分类器分支对拍。

| 对应新陈述 | 实算或穷举结果 |
|---|---|
| A1 | 全部 216 个三元组。30 个匹配唯一方向形状，186 个无形状；输出与独立方向判据逐例一致。 |
| A2 | 30 个相邻无包含三元组，分别为升 1、降 1、顶 14、底 14。更严的两两无包含只剩 6 个，升 1、降 1、顶 2、底 2；两者都未遇到缺类或重类。 |
| B1 | 30 个相邻无包含三元组中，28 个转向、2 个单调。28 个可构造裸分型各测两种 `first`，共 56 个乱填元数据值，闭区间检查全部通过。合并历史两个元数据口径各观察到 27,580 个扫描分型，同样全部通过。 |
| C1、C2、C3 | 合并历史每个元数据口径分别枚举长度 0 至 6 的 55,987 个输入。每个读数在延迟 0 各有 27,580 个不一致；延迟 1 的 268,740 次比较无不一致。 |
| C4、C5 | 两种合并字段口径均在延迟 0 至 4 发现反例；延迟 5 的样本截取全部输入，不能识别无界。参数族另实算 `k=0…64`，随后过任意 `k` 的 Lean 内核证明。 |
| C6、C7、C8 | 两种原始初始方向各枚举 55,987 个输入，延迟 0、1、2、3 的反例计数各是 48,172、36,386、19,938、6,154。另用任意 `k` 的跨过截止点家族证明无界，不能从短历史内延迟 4 未命中反推有界。 |
| C9、C10 | 原始两方向均在延迟 0 至 4 命中反例。参数族另实算 `k=0…64`，随后过任意 `k` 的 Lean 内核证明。 |

表里的五个反例计数对应五个独立观察函数。合并历史第二轮允许来源跨度和实际极值索引互不相容，但仍满足裸结构的类型；Lean 见证还直接构造了相关字段不来自扫描的顶和底。

## 新陈述的完整签名

都在 `Chan.Proofs.FractalBasics`，共同参数为 `{P : Type*} [LinearOrder P]`。原式见 [Fm31Stmts.lean](Fm31Stmts.lean)。编号对应上面的实算与票面小项。

```lean
-- A1，票 1a
theorem fm31_classifyTriple_eq_some_iff_shape (a b c : Bar P) (kind : TripleKind) :
    classifyTriple a b c = some kind ↔ tripleShape a b c kind

-- A2，票 1a 至 1c
theorem fm31_classifyTriple_adjacent_unique_shape (a b c : Bar P)
    (_hab : ¬ hasInclusion a b) (_hbc : ¬ hasInclusion b c) :
    ∃ kind, tripleShape a b c kind ∧
      ∀ other, tripleShape a b c other → other = kind

-- B1，票 2a、2b
theorem fm31_localFractal_extreme_in_range (f : LocalFractal P) :
    f.range.lo ≤ f.extreme ∧ f.extreme ≤ f.range.hi

-- C1，票 3a
theorem fm31_merged_hasCenter_causal_one :
    DelayedCausal (fm31MergedHasCenterAt (P := P)) 1

-- C2，票 3b
theorem fm31_merged_kind_causal_one :
    DelayedCausal (fm31MergedKindAt (P := P)) 1

-- C3，票 3c
theorem fm31_merged_extreme_causal_one :
    DelayedCausal (fm31MergedExtremeAt (P := P)) 1

-- C4，票 3d
theorem fm31_merged_output_unbounded [Nontrivial P] (k : Nat) :
    ¬ DelayedCausal (fm31MergedOutputAt (P := P)) k

-- C5，票 3e
theorem fm31_merged_count_unbounded [Nontrivial P] (k : Nat) :
    ¬ DelayedCausal (fm31MergedCount (P := P)) k

-- C6，票 3f
theorem fm31_raw_hasCenter_unbounded [Nontrivial P] (p : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm31RawHasCenterAt (P := P) p) k

-- C7，票 3g
theorem fm31_raw_kind_unbounded [Nontrivial P] (p : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm31RawKindAt (P := P) p) k

-- C8，票 3h
theorem fm31_raw_extreme_unbounded [Nontrivial P] (p : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm31RawExtremeAt (P := P) p) k

-- C9，票 3i
theorem fm31_raw_output_unbounded [Nontrivial P] (p : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm31RawOutputAt (P := P) p) k

-- C10，票 3j
theorem fm31_raw_count_unbounded [Nontrivial P] (p : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm31RawCount (P := P) p) k
```

## 见证、前提实例与检查

[Fm31Witnesses.lean](Fm31Witnesses.lean) 的 7 条公开定理都在 `ChanTest.FractalBasicsWitnesses`：

| 见证 | 覆盖和前提实例 |
|---|---|
| `fm31_four_shapes_pairwise_examples` | `Fin 3` 上每种几何形状各有一组两两无包含输入，同时满足 A2 的两个前提。 |
| `fm31_adjacent_not_pairwise` | `Fin 2` 上 `[0,1,0]` 满足 A2 的两个前提而不满足首尾无包含。 |
| `fm31_loose_fractal_extreme_examples` | B1 的顶、底合法实例；原始极值下标故意超出中心根跨度。 |
| `fm31_merged_center_zero_counterexample` | C1 至 C3 的再少一步反例，检查查询下标和前缀长度。 |
| `fm31_merged_output_count_counterexamples` | C4、C5 的具体价格类型与任意 `k`，检查有效查询及两种输出差异。 |
| `fm31_raw_counterexamples` | C6 至 C10 的具体价格类型、任一初始方向与任意 `k`，五种读数互不合并，逐种检查。 |
| `fm31_raw_output_rewrites_while_projections_stay` | 两种初始方向下区分整个分型对象、分型种类和极值价格。 |

A1、B1、C1 至 C3 没有悬空的额外假设。C4 至 C10 的 `[Nontrivial P]` 以 `Fin 2` 为实例；审计脚本实际检查了该类型类实例。

**环境与检查。** 首次 `df -h` 时 Mac 数据卷可用 61 GiB，AgentStorage 可用 28 GiB，OrbStack Linux 原生盘可用 58 GiB，原始输出见 [disk-before.log](disk-before.log)。基线在独立无 blob 稀疏克隆检出，仅设置 `formal_math`、`scripts`。按 runner 普通构建说明从只读金源复制独占 OrbStack 原生依赖，不挂载、不编译 Mathlib；使用基线 `scripts/fm_env.sh` 找到 aarch64 Linux 的 Lean 4.36.0。仅为两个入口编译 7 个主干定义模块。两份交付文件通过 `lake env lean`，陈述文件有 13 条预期的 `sorry` 警告。见 [构建日志](build-base.log)、[陈述日志](typecheck-stmts.log)、[见证日志](typecheck-witnesses.log) 和 [见证依赖审计](witness-axioms.log)。七条见证均仅依赖标准的 `propext`、`Classical.choice` 和 `Quot.sound`。

**交给下一工位。** 独审应按两个输入时间轴分别检查最小性，特别是无界家族中「尚无」到「出现」是否被观察函数的地址规则正确捕获。冻结时以实际 Lean 签名为准；这里的 13 条一般命题仍需证明。

## 交付摘要

| 文件 | SHA-256 |
|---|---|
| `Fm31Stmts.lean` | `8e018f10e550f3263ce87b7db1886ea254055c016ed07c4879d7d142ccf9fcc8` |
| `Fm31Witnesses.lean` | `773424703239ae01061bc4e471b24310ca01ac62f43b83b661a123a4042db730` |
