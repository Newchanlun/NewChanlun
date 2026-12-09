## `formal_math/Chan/Proofs/BaseInstanceBasics.lean`（核 29 条，改 20 处）

- 第 16 行 `module-doc`（过程叙述与过期说法 / 内容与文件不符）
  原句：# M14 四种基底实例的交替输出、接口套用与跨周期 MACD 分离陈述（FM-34，#2709；反例先行修订 r1）

本文件列出 `#2709` 待证清单中主干尚缺的一般陈述（均以 `sorry` 占位）及所需辅助定义，
覆盖四种基底的交替谓词刻画、基底接口字段与级别序、以 `BaseInterface` 为前提的核心定理桥接与四实例套用、
跨基底级别名读数定义，以及主干 `Chan.Proxy.macdSeq` 上的跨周期分离陈述。
  替换：# M14 四种基底实例的交替性质、特例套用与跨周期 MACD 分离\n\n本文件收录四种基底实例的辅助定义、输出交替与折线及端价性质、空输入行为与同标签级别序，以及四种基底输出分别代入局部规范分解塔定理的特例。同时收录 `Chan.Proxy.macdSeq` 在粗周期收盘采样下的跨周期分离结论。

- 第 42 行 `HasStrictPriceDir`（概括词过窄且与定义文档串不一致）
  原句：交替序列的每一段由 `entry`、`exit` 派生的净价格方向等于所标方向。仅当段来自 `Segment` 时两价是真实首尾价；
`alternateRanges` 产出的段两价是按方向代填的包络两端（见 `Chan.Defs.Alt.Seg` 文档串）。
  替换：交替序列的每一段由 `entry`、`exit` 派生的净价格方向 `priceDir?` 等于所标方向 `dir`。在四种基底中，仅 `segmentBase` 经 `Segment.toSeg` 保留真实首尾价；经 `alternateRanges` 产出的段两价是按方向代填的包络两端（见 `Chan.Defs.Alt.Seg` 文档串）。

- 第 52 行 `coarseClose`（辅助定义未写清零基下标与零倍边界）
  原句：以周期倍数 `k` 取每根粗周期 K 线收盘价（第 `k * m + (k - 1)` 个细周期采样点）的粗周期序列。
  替换：按周期倍数 `k` 对细周期价格序列 `price` 做粗周期收盘采样：对零基粗周期下标 `m` 返回 `price (k * m + (k - 1))`（自然数减法，当 `k = 0` 时恒返回 `price 0`）。

- 第 60 行 `fineLeadPulse`（辅助定义未写清零基时刻与退化边界）
  原句：在首根粗周期的前 `k - 1` 个细周期取 `1`、其余时刻取 `0` 的细周期价格序列。
  替换：细周期价格序列：零基时刻 `t < k - 1` 时取 `1`，其余时刻取 `0`（自然数减法，当 `k ≤ 1` 时恒为 `0`）。

- 第 1036 行 `section-doc`（含票面编号）
  原句：## 第 1 项：四种基底产出方向交替区间序列及各自强性质
  替换：## 四种基底产出方向交替区间序列及各自强性质

- 第 1042 行 `baseInterface_output_alternating`（未说明仅类型层投影 / 多余修饰词）
  原句：对任意基底实例 `b` 与任意合法输入 `x`，输出序列满足 `AltSeq.alternating`，即相邻段方向相反。
  替换：对任意基底实例 `b : BaseInterface tag P` 与输入 `x : b.Input`，由输出类型 `BaseOutput` 所含 `AltSeq` 的 `alternating` 字段直接得其相邻段方向 `dir` 相反（类型层投影，不依赖额外接口律）。

- 第 1047 行 `priceDir_chain_of_strictPriceDir`（混淆 `entry`/`exit` 与真实端价）
  原句：若交替序列满足 `HasStrictPriceDir`，则其相邻段的真实端价方向 `priceDir?` 也严格交替。
  替换：若交替序列满足 `HasStrictPriceDir`，则其相邻段由 `entry`、`exit` 派生的净价格方向 `priceDir?` 互不相等（两价是否为真实端价取决于该 `AltSeq` 的构造来源）。

- 第 1109 行 `priceRuns_strictPriceDir`（混淆代填端价与真实端价）
  原句：对任意带来源跨度的区间列 `xs`，`priceRuns xs` 的每一段均满足真实端价方向严格等于所标方向。
  替换：对任意带来源跨度的区间列 `xs`，`priceRuns xs` 满足 `HasStrictPriceDir`，即每一段由 `entry`、`exit` 派生的 `priceDir?` 等于所标方向 `dir`（`priceRuns` 经 `alternateRanges` 以包络两端代填 `entry` 与 `exit`，非观测真实端价）。

- 第 1285 行 `section-doc`（含票面编号 / 节标题过宽）
  原句：## 第 2 项：四种基底的 `BaseInterface` 字段核对与同标签级别序
  替换：## 四种基底的空输入行为与同标签级别序

- 第 1291 行 `fourBases_empty_input_nil`（表述不够精确）
  原句：四种基底在空输入上的 `build` 字段均返回空交替序列。
  替换：对任意参数 `policy`、`r`、`start`、`cfg`，四种基底在空输入上调用 `build` 得到的输出段列均为空（`seq.items = []`）。

- 第 1316 行 `section-doc`（含票面编号与过程叙述）
  原句：## 第 3 项：四实例直接套用主干核心定理（核心定理改写为以 `BaseInterface` 为前提的版本不在本票）
  替换：## 四种基底输出代入局部规范分解塔定理的特例

- 第 1322 行 `segmentBase_localCanonical_carry_eq`（含过程说法 / 省略规则与方向策略参数）
  原句：四实例套用一：`segmentBase` 直接套用主干 `Chan.Proofs.CanonicalTower.localCanonical_carry_param_eq`（该定理对任意 `AltSeq` 成立，基底输出 `(b.build x).seq` 是其特例），
在任意合法参数与原始 K 线列上得到对象唯一的局部规范分解塔。
  替换：将对任意 `AltSeq` 成立的 `Chan.Proofs.CanonicalTower.localCanonical_carry_param_eq` 直接代入 `segmentBase` 的输出段列：对任意 `policy`、`r`、`start`、`cfg`、`p : CarryNineParams`、`dir : CoarseDirPolicy` 与 K 线列 `xs`，`LocalCanonicalDecomp (carryNineRule p) dir ((segmentBase policy r start cfg).build xs).seq` 存在且对象唯一。

- 第 1332 行 `fractalDirectBase_localCanonical_carry_eq`（含过程说法 / 省略规则与方向策略参数）
  原句：四实例套用二：`fractalDirectBase` 直接套用主干 `Chan.Proofs.CanonicalTower.localCanonical_carry_param_eq`（该定理对任意 `AltSeq` 成立，基底输出 `(b.build x).seq` 是其特例），
在任意初始包含策略与原始 K 线列上得到对象唯一的局部规范分解塔。
  替换：将对任意 `AltSeq` 成立的 `Chan.Proofs.CanonicalTower.localCanonical_carry_param_eq` 直接代入 `fractalDirectBase` 的输出段列：对任意 `policy`、`p : CarryNineParams`、`dir : CoarseDirPolicy` 与 K 线列 `xs`，`LocalCanonicalDecomp (carryNineRule p) dir ((fractalDirectBase policy).build xs).seq` 存在且对象唯一。

- 第 1341 行 `klineOverlapBase_localCanonical_carry_eq`（含过程说法 / 省略规则与方向策略参数）
  原句：四实例套用三：`klineOverlapBase` 直接套用主干 `Chan.Proofs.CanonicalTower.localCanonical_carry_param_eq`（该定理对任意 `AltSeq` 成立，基底输出 `(b.build x).seq` 是其特例），
在任意初始包含策略与原始 K 线列上得到对象唯一的局部规范分解塔。
  替换：将对任意 `AltSeq` 成立的 `Chan.Proofs.CanonicalTower.localCanonical_carry_param_eq` 直接代入 `klineOverlapBase` 的输出段列：对任意 `policy`、`p : CarryNineParams`、`dir : CoarseDirPolicy` 与 K 线列 `xs`，`LocalCanonicalDecomp (carryNineRule p) dir ((klineOverlapBase policy).build xs).seq` 存在且对象唯一。

- 第 1350 行 `tickBase_localCanonical_carry_eq`（含过程说法 / 省略规则与方向策略参数）
  原句：四实例套用四：`tickBase` 直接套用主干 `Chan.Proofs.CanonicalTower.localCanonical_carry_param_eq`（该定理对任意 `AltSeq` 成立，基底输出 `(b.build x).seq` 是其特例），
在任意严格增时逐笔序列上得到对象唯一的局部规范分解塔。
  替换：将对任意 `AltSeq` 成立的 `Chan.Proofs.CanonicalTower.localCanonical_carry_param_eq` 直接代入 `tickBase` 的输出段列：对任意 `p : CarryNineParams`、`dir : CoarseDirPolicy` 与时间戳严格递增的逐笔成交序列 `ts`，`LocalCanonicalDecomp (carryNineRule p) dir (tickBase.build ts).seq` 存在且对象唯一。

- 第 1361 行 `section-doc`（含票面编号与过程词）
  原句：## 第 5 项：主干 `Chan.Proxy.macdSeq` 上的跨周期同粗收盘分离陈述
  替换：## `Chan.Proxy.macdSeq` 上的跨周期同粗收盘分离

- 第 1365 行 `coarseClose_fineZero_eq_fineLeadPulse`（未注明零基下标与本文件构造序列）
  原句：对任意周期倍数 `k ≥ 2` 与任意粗周期下标 `m`，`fineZero` 与 `fineLeadPulse k`
按 `coarseClose k` 采样得到的粗周期收盘序列逐点相等。
  替换：对任意周期倍数 `k ≥ 2` 与零基粗周期下标 `m`，本文件定义的细周期价格序列 `fineZero` 与 `fineLeadPulse k` 按 `coarseClose k` 采样的值相等。

- 第 1375 行 `proxy_macdSeq_dif_separates_on_same_coarseClose`（含过程词 / 结论夹带别条定理内容 / 未标零基时刻与参数序）
  原句：对任意周期倍数 `k ≥ 2` 与任意首值播种参数 `MacdParams.firstValue fast slow sig hOrder`，
在首根粗周期收盘时刻 `k - 1`，主干 `macdSeq` 对 `fineZero` 给出零 `dif`，对 `fineLeadPulse k`
给出严格为负的 `dif`，因而二者虽具相同粗周期收盘序列却在细周期 `dif` 上分离。
  替换：对任意 `k ≥ 2` 与满足 `fast < slow` 的正周期首值播种参数 `p := MacdParams.firstValue fast slow sig hOrder`（不覆盖非首值播种），在零基时刻 `k - 1`（即 `coarseClose k` 下首根粗周期收盘时刻），`Chan.Proxy.macdSeq` 对 `fineZero` 的 `dif` 为 `0`，对 `fineLeadPulse k` 的 `dif` 严格小于 `0`。

- 第 1388 行 `proxy_macdSeq_hist_separates_on_same_coarseClose`（含过程词与前文指代 / 未自包含列出前提）
  原句：在上条陈述的条件下若进一步满足 `1 < sig`，则在首根粗周期收盘时刻 `k - 1`，
主干 `macdSeq` 对 `fineZero` 给出零 `hist`，对 `fineLeadPulse k` 给出严格为负的 `hist`。
  替换：对任意 `k ≥ 2` 与满足 `fast < slow` 且 `1 < sig` 的正周期首值播种参数 `p := MacdParams.firstValue fast slow sig hOrder`（不覆盖非首值播种），在零基时刻 `k - 1`（即 `coarseClose k` 下首根粗周期收盘时刻），`Chan.Proxy.macdSeq` 对 `fineZero` 的 `hist` 为 `0`，对 `fineLeadPulse k` 的 `hist` 严格小于 `0`。

- 第 1411 行 `proxy_fine_macd_ne_coarse_macd`（含过程词 / 结语过宽）
  原句：对任意周期倍数 `k ≥ 2`、任意首值播种的细周期参数 `(fast, slow, sig)` 与任意粗周期参数 `q`（周期与播种方式均不限），
细周期 `macdSeq` 在各粗周期收盘时刻 `k * m + (k - 1)` 的读数不能对所有细周期价格序列都等于粗周期收盘序列
`coarseClose k price` 上的 `macdSeq q` 读数；即「把细周期 MACD 参数调大等于大周期图」在主干代理实现上不成立。
  替换：对任意周期倍数 `k ≥ 2`、满足 `fast < slow` 的首值播种细周期参数 `MacdParams.firstValue fast slow sig hOrder`（不覆盖细周期非首值播种）与任意粗周期参数 `q : MacdParams`（周期与播种方式均不限），不存在如下恒等关系：对所有细周期价格序列 `price` 与零基粗周期下标 `m`，`Chan.Proxy.macdSeq` 在细周期时刻 `k * m + (k - 1)` 的读数等于在粗周期收盘序列 `coarseClose k price` 上以 `q` 计算于零基下标 `m` 处的读数。本条仅在 `coarseClose` 粗周期读数、首值播种细周期参数与逐点相等口径下给出否定。

## `formal_math/ChanTest/BaseInstanceWitnesses.lean`（核 52 条，改 44 处）

- 第 9 行 `module-doc`（含票号与过程叙述 / 概括不实）
  原句：# M14 四种基底实例的反例、边界见证与跨基底级别分离（FM-34，#2709）

本文件给出 `#2709` 待证清单五项对应的具体内核见证（全部证明写完），
包括：`segmentBase` 不满足共端折线 `Zigzag` 的反例、未规范化 `priceRuns` 不满足共端折线的反例、
`klineOverlapBase` 相邻来源跨度重叠的反例、四种基底的空输出与非空交替见证、
四种基底各自套用局部规范塔与奇偶方向读数的具体实例、同源走势跨基底不同 `BaseLevel` 深度见证，
以及主干 `Chan.Proxy.macdSeq` 上的跨周期分离与 `sig = 1` 边界见证。
  替换：# M14 四种基底实例的反例、边界与数值见证\n\n本文件收录四种基底实例的构造辅助、反例与边界见证、非空交替见证，以及同源输入上跨基底局部规范塔深度和同标签级别序的具体实例。同时收录 `Chan.Proxy.macdSeq` 在粗周期收盘采样下的跨周期分离与边界数值见证。

- 第 32 行 `interpStep`（辅助定义与定义体不符）
  原句：在两个整数价位之间线性插值生成 `steps` 根中间点价。
  替换：在整数 `a` 到 `b` 之间按整数除法线性插值生成长度为 `steps` 的价格表（不含起点 `a`、末项为 `b`；当 `steps = 0` 时返回空表）。

- 第 38 行 `zigPointBars`（辅助定义未写清默认值与空表返回）
  原句：由折点列表线性插值生成单点区间 K 线列。
  替换：由折点列表按 `interpStep`（默认 `steps := 4`）逐段线性插值并转为单点区间 K 线列；输入为空表时返回空表。

- 第 48 行 `ticksFromPackets`（辅助定义未写清时间戳赋予方式与空表返回）
  原句：将按组切分的成交价列表展平为严格增时的 `Tick Int` 列表。
  替换：将按组切分的成交价列表展平，并按零基连续下标 `0, 1, ...` 赋予时间戳得到 `Tick Int` 列表（空输入返回空表）。

- 第 52 行 `barsFromPackets`（辅助定义遗漏空组丢弃行为）
  原句：将每组成交价聚合成一根高低区间 K 线。
  替换：将每组非空成交价聚合成一根取最小包络的高低区间 K 线；空分组会被 `filterMap` 丢弃。

- 第 62 行 `levelOfTower`（未注明为本文件定义的读数及定义体行为）
  原句：由给定基底与分解塔读出带标签的递归深度级别名。
  替换：本文件定义的级别名读数：对给定基底 `b`、输入 `x` 与任意分解塔 `t : LevelTower r dir (b.build x).seq`，直接将塔的切点行数 `t.cuts.length` 包装为 `BaseLevel tag`（不自动校验 `ValidDecomp` 或 `IsLocalCanonical`）。

- 第 69 行 `coarseCloseSample`（辅助定义未写清本文件定义、零基下标与零倍边界）
  原句：粗周期收盘采样（第 `k * m + (k - 1)` 个细周期时刻）。
  替换：本文件定义的粗周期收盘采样读数：按周期倍数 `k` 对零基粗周期下标 `m` 取 `price (k * m + (k - 1))`（自然数减法，当 `k = 0` 时恒返回 `price 0`）。

- 第 73 行 `zeroFinePath`（未注明手给价格路径）
  原句：恒零细周期价格路径。
  替换：手给的恒零细周期价格路径。

- 第 76 行 `leadPulseFinePath`（辅助定义未写清手给来源、零基时刻与退化边界）
  原句：在首根粗周期的前 `k - 1` 个细周期取 `1`、其余取 `0` 的细周期价格路径。
  替换：手给的细周期价格路径：零基时刻 `t < k - 1` 时取 `1`，其余时刻取 `0`（自然数减法，当 `k ≤ 1` 时恒为 `0`）。

- 第 80 行 `checkStrictJoinedZig`（辅助定义未写清返回值类型与短表边界）
  原句：检验段列满足每段 `priceDir? = some dir`、相邻 `exit = entry`、以及是否满足相邻 `zigEnd = zigStart`。
  替换：返回三元布尔元组，依次检验段列是否满足每段 `priceDir? = some dir`、相邻 `exit = entry`、相邻 `zigEnd = zigStart`（空表首分量为 `true`，长度小于 2 时后两分量均为 `true`）。

- 第 86 行 `section-doc`（含票面编号）
  原句：## 第 1 项：反例、边界与四种基底非空交替见证
  替换：## 反例、边界与四种基底非空交替见证

- 第 88 行 `segNotZigzagBars`（未注明手给输入）
  原句：用于构造 `segmentBase` 违反共端折线 `Zigzag` 的点价折线输入（73 根 K 线）。
  替换：手给的 73 根单点区间 K 线输入（由 19 个折点按 `steps = 4` 插值生成），用于构造 `segmentBase` 违反共端折线 `Zigzag` 的反例。

- 第 92 行 `segmentBase_not_zigzag_all_configs`（含票面编号 / 数值不在陈述中 / 未标明手给输入与端点差别）
  原句：反例（第 1 项）：在 `segNotZigzagBars` 上，全部四种 `SegRuleConfig` 配置下的 `segmentBase`
均产出 3 段且满足 `priceDir? = some dir` 与相邻 `exit = entry`，但首两段满足 `zigEnd = 100 ≠ 110 = zigStart`，
证明 `segmentBase` 输出不一般满足共端折线条件 `Zigzag`。
  替换：反例：在手给输入 `segNotZigzagBars` 上，固定 `policy := ⟨.up⟩`、`r := oldPenRule`、`start := 0`，全部四种 `SegRuleConfig` 配置下的 `segmentBase` 均产出 3 段且 `checkStrictJoinedZig = (true, true, false)`，即满足每段 `priceDir? = some dir` 与相邻真实端价相接 `exit = entry`，但按包络极值取出的标准化端点不满足相邻 `zigEnd = zigStart`，表明在该固定参数下不存在使 `segmentBase` 输出普遍满足 `Zigzag` 的 `SegRuleConfig`。

- 第 105 行 `rawPriceRunsNoNormInput`（描述与定义体不符 / 未注明手给输入）
  原句：未经包含处理的 4 根宽 K 线输入，带原始跨度。
  替换：手给的 4 根带原始单点跨度的 K 线输入（前 3 根为单点区间，第 4 根 `[0, 2]` 包含第 3 根 `[0, 0]`，未经包含处理）。

- 第 112 行 `raw_priceRuns_without_normalize_not_zigzag`（含票面编号 / 数值不在陈述中 / 结论过宽 / 未注明手给输入）
  原句：反例（第 1 项）：若跳过 `klineNormalize` 直接把含包含关系的 4 根 K 线喂给 `priceRuns`，
输出两段的 `zigEnd = 1 ≠ 2 = zigStart`，违反共端折线条件；说明无包含前提对 `klineOverlapBase` 满足 `Zigzag` 不可省略。
  替换：反例：将手给含包含关系的 4 根输入 `rawPriceRunsNoNormInput` 直接喂给 `priceRuns`（跳过 `klineNormalize`），输出长度为 2 且 `checkStrictJoinedZig = (true, false, false)`，即满足每段 `priceDir? = some dir` 但相邻 `exit = entry` 与 `zigEnd = zigStart` 均不成立，表明裸 `priceRuns` 不普遍满足共端折线条件。

- 第 119 行 `klineOverlapSpanOverlapBars`（未注明手给输入）
  原句：使 `klineOverlapBase` 产生相邻来源跨度重叠的 4 根 K 线输入。
  替换：手给的 4 根 K 线输入，用于在 `klineOverlapBase` 上构造相邻来源跨度重叠的反例。

- 第 123 行 `klineOverlapBase_adjacent_spans_overlap`（含票面编号 / 未注明手给输入与固定参数）
  原句：反例（第 1 项）：`klineOverlapBase` 在 `klineOverlapSpanOverlapBars` 上产出 2 段，
满足 `Zigzag` 与 `exit = entry`，但前段 `source.last = 2` 严格大于后段 `source.first = 1`，
证明 `klineOverlapBase` 不满足 `tickBase` 的相邻来源跨度首尾相接性质。
  替换：反例：在手给输入 `klineOverlapSpanOverlapBars` 与 `policy := ⟨.up⟩` 下，`klineOverlapBase` 产出 2 段且 `checkStrictJoinedZig = (true, true, true)`，但相邻两段满足前段 `source.last = 2`、后段 `source.first = 1`，表明该配置下 `klineOverlapBase` 不普遍满足相邻来源跨度首尾相接 `source.last = source.first`。

- 第 133 行 `fourBases_empty_on_flat_inputs`（含票面编号 / 具体判例写成一般规律 / 未注明手给输入）
  原句：边界见证（第 1、2 项）：在空输入或全等持平输入上，四种基底输出均为空列表（方向交替条件空真）。
  替换：边界见证：在空输入与手给持平输入（4 根单点 K 线 `pointBars [5, 5, 5, 5]` 与 3 笔成交 `[(0, 5), (1, 5), (2, 5)]`）上，取 `policy := ⟨.up⟩`（`segmentBase` 其余用默认参数）时，四种基底的输出段列 `seq.items` 均为空列表 `[]`。

- 第 148 行 `segTwoSegBars`（未注明手给输入 / 断言下游输出）
  原句：41 根点价 K 线输入，使 `segmentBase` 产生 2 段交替线段。
  替换：手给的 41 根单点区间 K 线输入（由 11 个折点按 `steps = 4` 插值生成），用于下文 `segmentBase` 见证。

- 第 152 行 `tickFlatTurnInput`（未注明手给输入）
  原句：含拐点持平价位的 4 笔成交输入（时间戳严格递增，拐点重复成交价 `10`）。
  替换：手给的 4 笔时间戳严格递增（`0, 2, 5, 9`）的成交输入，拐点处两笔成交价均为 `10`。

- 第 156 行 `fourBases_nonempty_alternating_witnesses`（含票面编号与过程词 / 未注明手给输入与固定参数）
  原句：正例见证（第 1 项，满足一般陈述前提）：四种基底在非空多段输入上各自满足对应强交替性质；
其中 `tickBase` 在含拐点持平且非连续时间戳的输入上仍满足相邻来源跨度 `last = first`。
  替换：正例见证：在四个手给输入（`segTwoSegBars`、`pointBars [0, 2, 0, 3, 1]`、`pointBars [0, 2, 0, 3]` 与 `tickFlatTurnInput`）及 `policy := ⟨.up⟩`（`segmentBase` 其余用默认参数）下，四种基底分别产出 2、2、3、2 段，四者均满足 `checkStrictJoinedZig = (true, true, true)`，且 `tickBase` 输出满足相邻来源跨度 `source.last = source.first`。

- 第 174 行 `section-doc`（含票面编号 / 节标题表述不精准）
  原句：## 第 2、3、4 项：四种基底套用局部规范塔与同源跨基底级别名不同见证
  替换：## 同源跨基底局部规范塔深度、同标签级别序与具体分解塔见证

- 第 176 行 `sharedBarsFeed`（未注明手给输入 / 断言下游输出）
  原句：45 根点价 K 线输入（同一段走势的 K 线流）：`segmentBase` 得 1 段非空输出，
`fractalDirectBase` 得 9 段，`klineOverlapBase` 得 11 段。
  替换：手给的 45 根单点区间 K 线输入（由 12 个折点按 `steps = 4` 插值生成），用于同一 K 线流上比较三种 K 线基底的输出与局部规范塔深度。

- 第 193 行 `sharedBarsSegTower`（未注明手给塔 / 定义体不携带局部规范性证明）
  原句：`sharedBarsFeed` 上 `segmentBase` 的 0 层局部规范塔。
  替换：在 `sharedBarsSegOut.seq` 上手给的 0 层分解塔（`emptyTower`，规则取 `fm34CarryDefault`、方向策略取 `.firstSegment`；其合法性与局部规范性由下文定理检验）。

- 第 197 行 `mkOneRow`（辅助定义未注明宇宙限制与所需前提）
  原句：由单行切点直接构造 1 层分解塔（适用于任意线序价格类型）。
  替换：由单行零点锚定切点 `row` 及其可还原证据构造 `Type 0` 线序价格类型上的 1 层 `LevelTower`（不校验 `ValidDecomp` 与 `IsLocalCanonical`）。

- 第 205 行 `sharedBarsFdTower`（未注明手给塔 / 定义体不携带局部规范性证明）
  原句：`sharedBarsFeed` 上 `fractalDirectBase` 的 1 层局部规范塔（切点 `[0, 9]`）。
  替换：在 `sharedBarsFdOut.seq` 上由手给切点 `[0, 9]` 构造的 1 层分解塔（规则取 `fm34CarryDefault`、方向策略取 `.firstSegment`；其合法性与局部规范性由下文定理检验）。

- 第 210 行 `sharedBarsKoTower`（未注明手给塔 / 定义体不携带局部规范性证明）
  原句：`sharedBarsFeed` 上 `klineOverlapBase` 的 1 层局部规范塔（切点 `[0, 9]`）。
  替换：在 `sharedBarsKoOut.seq` 上由手给切点 `[0, 9]` 构造的 1 层分解塔（规则取 `fm34CarryDefault`、方向策略取 `.firstSegment`；其合法性与局部规范性由下文定理检验）。

- 第 215 行 `same_bars_nonempty_segment_vs_fractal_kline_levels`（含票面编号与过程叙述 / 未注明手给对象与本文件读数）
  原句：第 4 项见证一（非空对照，补足 `Fm84BasesAndRules.differentBasesDifferentDepth` 中 `segmentBase` 为空的缺口）：
同一串 45 根 K 线 `sharedBarsFeed` 在默认九段规则下，`segmentBase` 产出 1 段非空段列并得局部规范深度
`BaseLevel .segments = ⟨0⟩`，而 `fractalDirectBase`（9 段）与 `klineOverlapBase`（11 段）均得深度 `⟨1⟩`。
  替换：同源 K 线跨基底深度见证：在手给的 45 根 K 线 `sharedBarsFeed` 上，取 `policy := ⟨.up⟩`（`segmentBase` 其余用默认参数）、`fm34CarryDefault` 与 `.firstSegment`，`segmentBase`、`fractalDirectBase` 与 `klineOverlapBase` 分别产出 1、9、11 段，三座手给分解塔均通过 `ValidDecomp` 与 `IsLocalCanonical` 检验，且经本文件定义的 `levelOfTower` 读出的 `.depth` 分别为 0、1、1。

- 第 233 行 `sharedTickPackets`（未注明手给输入）
  原句：同源逐笔分组（10 组、每组 4 笔，共 40 笔成交），用于同时喂给逐笔基底与聚合 K 线基底。
  替换：手给的同源逐笔分组（10 组、每组 4 笔，共 40 笔成交），用于同时构造逐笔基底与聚合 K 线基底的输入。

- 第 245 行 `sharedAggFdOut`（定义体不含所写段数 / 省略固定策略）
  原句：`sharedAggBars` 上 `fractalDirectBase` 的输出（7 段）。
  替换：在 `sharedAggBars` 上取 `policy := ⟨.up⟩` 调用 `fractalDirectBase` 得到的输出（段数见下文定理）。

- 第 249 行 `sharedAggKoOut`（定义体不含所写段数 / 省略固定策略）
  原句：`sharedAggBars` 上 `klineOverlapBase` 的输出（9 段）。
  替换：在 `sharedAggBars` 上取 `policy := ⟨.up⟩` 调用 `klineOverlapBase` 得到的输出（段数见下文定理）。

- 第 253 行 `sharedTicksOut`（定义体不含所写段数）
  原句：`sharedTicksInput` 上 `tickBase` 的输出（29 段）。
  替换：在 `sharedTicksInput` 上调用 `tickBase` 得到的输出（段数见下文定理）。

- 第 257 行 `sharedAggFdTower`（未注明手给塔 / 定义体不携带局部规范性证明）
  原句：`sharedAggBars` 上 `fractalDirectBase` 的 0 层局部规范塔。
  替换：在 `sharedAggFdOut.seq` 上手给的 0 层分解塔（`emptyTower`，规则取 `fm34CarryDefault`、方向策略取 `.firstSegment`；其合法性与局部规范性由下文定理检验）。

- 第 261 行 `sharedAggKoTower`（未注明手给塔 / 定义体不携带局部规范性证明）
  原句：`sharedAggBars` 上 `klineOverlapBase` 的 1 层局部规范塔（切点 `[0, 9]`）。
  替换：在 `sharedAggKoOut.seq` 上由手给切点 `[0, 9]` 构造的 1 层分解塔（规则取 `fm34CarryDefault`、方向策略取 `.firstSegment`；其合法性与局部规范性由下文定理检验）。

- 第 266 行 `sharedTicksTower`（未注明手给塔 / 定义体不携带局部规范性证明）
  原句：`sharedTicksInput` 上 `tickBase` 的 2 层局部规范塔（两行切点分别为 `[0,3,...,27]` 与 `[0,27]`）。
  替换：在 `sharedTicksOut.seq` 上由手给两行切点 `[0, 3, 6, 9, 12, 15, 18, 21, 24, 27]` 与 `[0, 27]` 构造的 2 层分解塔（规则取 `fm34CarryDefault`、方向策略取 `.firstSegment`；其合法性与局部规范性由下文定理检验）。

- 第 274 行 `same_ticks_three_bases_three_levels`（含票面编号 / 未注明手给对象、固定策略与本文件读数）
  原句：第 4 项见证二（同源逐笔到 K 线三基底三深度分离）：同一份 40 笔成交与按 4 笔聚合的 10 根 K 线，
在默认九段规则下，`fractalDirectBase`（7 段）、`klineOverlapBase`（9 段）与 `tickBase`（29 段）
均为非空输出且各自局部规范塔的 `BaseLevel` 深度分别为 0、1、2，两两不同。
  替换：同源逐笔与聚合 K 线三基底深度见证：由手给的 10 组共 40 笔成交 `sharedTickPackets` 派生的逐笔输入 `sharedTicksInput` 与 10 根聚合 K 线 `sharedAggBars`，在 `policy := ⟨.up⟩`、`fm34CarryDefault` 与 `.firstSegment` 下，`fractalDirectBase`、`klineOverlapBase` 与 `tickBase` 分别产出 7、9、29 段，三座手给分解塔均通过 `ValidDecomp` 与 `IsLocalCanonical` 检验，且经本文件定义的 `levelOfTower` 读出的 `.depth` 分别为 0、1、2。

- 第 292 行 `baseLevel_atMost_witness`（含票面编号与过程词 / 概括词与具体等式不完全对应）
  原句：第 2 项前提满足见证：同一基底标签下 `BaseLevel.atMost` 满足自反、传递与反对称的具体数值实例。
  替换：同标签级别序数值实例：在基底标签 `.ticks` 下，`BaseLevel.atMost` 对 `(⟨0⟩, ⟨0⟩)`、`(⟨0⟩, ⟨1⟩)`、`(⟨1⟩, ⟨2⟩)`、`(⟨0⟩, ⟨2⟩)` 返回 `true`，对 `(⟨2⟩, ⟨1⟩)` 返回 `false`。

- 第 301 行 `fourBases_core_instantiation_witnesses`（含票面编号 / 引用已删除陈述 / 概括过宽 / 未注明手给对象）
  原句：第 3 项四实例套用见证：对全部四种基底给出具体 `LevelTower` 与指数界 / 奇偶方向读数核验，
其中非零层深塔均满足 `3 ^ rows.length ≤ items.length`（满足 `baseInterface_three_pow_rows_le` 全部前提）。
  替换：四种基底的具体分解塔数值见证（不直接调用局部规范塔唯一性定理）：对手给输入 `segTwoSegBars` 上 `segmentBase`（`policy := ⟨.up⟩` 与默认参数）的手给 0 层塔检验 `ValidDecomp`、`IsLocalCanonical`、长度为 2 及零基下标 0 与 1 的方向不同；对 `fractalDirectBase`、`klineOverlapBase` 与 `tickBase` 的三座手给非零层塔 `sharedBarsFdTower`、`sharedBarsKoTower`、`sharedTicksTower` 分别检验 `ValidDecomp`、`0 < partition.rows.length` 与 `3 ^ partition.rows.length ≤ seq.items.length`。

- 第 321 行 `section-doc`（含票面编号与过程词）
  原句：## 第 5 项：主干 `Chan.Proxy.macdSeq` 跨周期分离与边界见证
  替换：## `Chan.Proxy.macdSeq` 跨周期分离与边界见证

- 第 323 行 `proxy_macdSeq_leadPulse_separates_k2_k5`（含票面编号与过程词 / 组合范围过宽 / 未写清播种方式与读数）
  原句：第 5 项见证一：在周期倍数 `k = 2` 与 `k = 5` 下，`zeroFinePath` 与 `leadPulseFinePath k`
在前 3 个粗周期收盘采样点逐点相等（均为 `0`），但主干 `macdSeq` 在 `(1, 2, 2)` 与 `(12, 26, 9)` 下
于首根粗周期收盘时刻 `k - 1` 的 `dif` 与 `hist` 均严格分离（零对严格负）。
  替换：跨周期分离数值见证：对手给细周期路径 `zeroFinePath` 与 `leadPulseFinePath k`，在 `k = 2` 与 `k = 5` 下按本文件 `coarseCloseSample` 读取零基前 3 个粗周期下标 `m ∈ {0, 1, 2}` 的值均相等；但在首值播种参数下，`Chan.Proxy.macdSeq` 于 `k = 2` 零基时刻 `1` 取 `MacdParams.firstValue 1 2 2` 得两路 `(dif, hist)` 为 `(0, 0)` 与 `(-1 / 3, -2 / 9)`，取 `MacdParams.firstValue 12 26 9` 于 `k = 2` 零基时刻 `1` 及 `k = 5` 零基时刻 `4` 均得两路 `(dif, hist)` 为 `(0, 0)` 与 `(-28 / 351, -224 / 1755)`。

- 第 346 行 `proxy_macdSeq_sig1_hist_zero_boundary`（含票面编号 / 省略具体参数与播种方式 / 概括偏宽）
  原句：第 5 项边界见证二（证明 `1 < sig` 前提不可省略）：当 `sig = 1` 时，`leadPulseFinePath 2`
在首根粗收盘时刻 `1` 的 `dif = -1 / 3 < 0`，但信号线系数为 `1` 使 `dea = dif`，因而 `hist = 0`。
  替换：边界见证：对手给路径 `leadPulseFinePath 2` 与首值播种参数 `MacdParams.firstValue 1 2 1`，在零基时刻 `1`（`k = 2` 时 `coarseCloseSample 2` 下首根粗周期收盘时刻），`Chan.Proxy.macdSeq` 给出 `dif = -1 / 3` 而 `hist = 0`，表明若去掉 `1 < sig` 条件，首值播种下在首根粗周期收盘时刻 `hist < 0` 不普遍成立。

- 第 354 行 `singleImpulseAt2`（未注明手给路径与零基时刻）
  原句：时刻 2 单点脉冲细周期价格路径（用于与 `zeroFinePath` 对照 `macdSeq` 参数抵消现象）。
  替换：手给的细周期价格路径：仅在零基时刻 `2` 取 `1`，其余时刻取 `0`。

- 第 357 行 `macd25`（未注明手给参数）
  原句：参数 `(2, 5, 2)` 的首值播种 MACD 配置。
  替换：手给的参数 `(2, 5, 2)` 首值播种 `MacdParams` 配置。

- 第 360 行 `proxy_macdSeq_single_impulse_cancels_dif_at_2_5`（含票面编号与代号 / 数值不在陈述中 / 结论过宽 / 未注明零基时刻与手给对象）
  原句：第 5 项对比见证三：FM-40a 单均线分离所用的两路细价（时刻 2 单点脉冲对恒零）
在 `macdSeq (firstValue 2 5 2)` 于时刻 3 因 `α_f(1 - α_f) = α_s(1 - α_s) = 2/9` 发生抵消，
导致两路的 `dif` 均为 `0`（仅 `hist` 因前步 `dea` 记忆而得 `-4 / 27`），
说明全参数 `dif` 与 `hist` 统一分离须改用 `leadPulseFinePath`。
  替换：对照见证：在手给首值播种参数 `macd25`（`MacdParams.firstValue 2 5 2`）下，手给细周期路径 `zeroFinePath` 与 `singleImpulseAt2` 在零基时刻 `3` 的 `Chan.Proxy.macdSeq` 读数中两路 `dif` 均为 `0`，而 `hist` 分别为 `0` 与 `-4 / 27`；这表明该对路径在零基时刻 `3` 不能对所有首值播种参数分离 `dif`。

## 观察

1. 课号与缠论原文检查：两个目标文件共 81 条文档串与注释中，均未发现新写的「课号:行号」形式引文或缠论原文句子，也未发现破折号或装饰性表情符号。
2. 声明名称与所证内容的轻微错位（均为冻结名，不建议改名，已在对应替换文档串中写清）：`BaseInstanceBasics.lean` 第 1304 行 `baseLevel_atMost_preorder` 名为预序，实际陈述同时证了自反、传递与反对称三性质（原文档串已如实写出）；`BaseInstanceWitnesses.lean` 第 303 行 `fourBases_core_instantiation_witnesses` 名称含核心套用，实际并未调用四条 `*_localCanonical_carry_eq` 定理，而是对 `segmentBase` 检验手给 0 层塔与相邻段向、对另三种基底检验手给非零层塔与 `3 ^ rows.length ≤ items.length`；`BaseInstanceWitnesses.lean` 第 293 行 `baseLevel_atMost_witness` 的最后一项 `BaseLevel.atMost (tag := .ticks) ⟨2⟩ ⟨1⟩ = false` 与前项共同展示的是不对称实例，而非反对称推理形式。
3. 代码层命名与重复定义（不改 Lean 代码，供主控参考）：`BaseInstanceBasics.lean` 中保留了 `Item1Alternating`、`Item2BaseInterface`、`Item3CoreBridgeAndInstances`、`Item5ProxyMacdSeparation` 四个带票面编号的 `section` 名（且缺 `Item4`），`BaseInstanceWitnesses.lean` 中保留了 `fm34CarryDefault` 声明名；此外 `BaseInstanceWitnesses.lean` 未导入 `BaseInstanceBasics`，另定义了与后者同构的 `coarseCloseSample`、`zeroFinePath`、`leadPulseFinePath` 以及与 `Chan.Proofs.CanonicalTower.History.mkOneRowTower` 同功能的 `mkOneRow`；`BaseInstanceBasics.lean` 中 `coarseClose_fineZero_eq_fineLeadPulse` 的前提 `hk : 2 ≤ k` 在结论上并非必需（自然数截断减法下 `k = 0, 1` 也成立）。
4. 私有声明注释：`BaseInstanceBasics.lean` 的 `PrivateHelpers` 节共 44 个 `private` 声明，均无文档串或注释。
