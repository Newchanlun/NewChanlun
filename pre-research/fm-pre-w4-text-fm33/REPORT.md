## `formal_math/Chan/Proofs/SegmentBasics.lean`（核 65 条，改 44 处）

- 第 17 行 `module-doc`（票号与过程叙述、模块说明作断言且缺非主限定）
  原句：# M13 线段基础性质（FM-33，#2696）

本文件证明票 #2696 清单中的线段基础性质定理：
- 第 1 项补齐：任意合法 `Segment` 与 `segmentTrace` 输出的奇数笔计数；
- 第 2 项：先越过转折点的候选不复活，以及无缺口起价并列正控；
- 第 3 项：离散价格格 `Fin (M + 1)` 上无反分型标准特征栈有界、`Fin 8` 整体未决无界与稠密序 `ℚ` 反例族；
- 第 4 项：不同起点永不重合否证族与端点标准化不恒为折线否证；
- 第 5 项补齐：非主配置燃料无关确定性、破坏与后继线段充要关系、笔层三笔重叠引理；
- 第 6 项：最高点或最低点严格不在端点的已确认线段；
- 第 7 项：累积确认时钟与笔级延迟 0、全相邻成笔子类延迟 1、一般历史强形式延迟撤销与无界定理。
  替换：# 线段基础性质\n\n本文件收录以下主题的辅助定义与定理：\n- 线段笔数奇偶性主题；\n- 候选分界越界不复活与无缺口起价并列正控主题；\n- 离散价格格与有理数序上第二种情况未决链与第二特征标准栈长度主题；\n- 同向不同起点切点分离与端点标准化视图不恒相连主题；\n- 非主配置燃料无关确定性、非主配置破坏与后继线段关系（主配置带正宽版见 `Chan.Proofs.SegmentBasicsMain`，无正宽版证否见 `ChanTest.SegmentBasicsMainRefutation`）与笔层三笔重叠主题；\n- 极值严格位于端价之外的已确认线段主题；\n- 累积确认时钟、笔列级与全相邻成笔子类有限延迟、一般历史延迟后撤销与回溯延迟无界主题。

- 第 42 行 `fm33HasThreeOrdered`（表述宽于定义体）
  原句：价格类型中存在三个严格递增的值，作为不同起点永不重合周期族的充分前提。
  替换：价格类型 `P` 中存在三个严格递增的值 `p₀ < p₁ < p₂`。

- 第 46 行 `fm33HasInfiniteAsc`（表述宽于定义体且范围不准）
  原句：价格类型中存在严格递增的无穷序列，作为任意笔规则下全管线见证族的充分前提。
  替换：价格类型 `P` 中存在严格递增的无穷序列 `f : Nat → P`（`StrictMono f`）。

- 第 59 行 `fm33Case2SecondStack`（辅助定义缺占位与空返回说明）
  原句：将一列笔中与段方向 `d` 相同的笔依次按反方向 `d.flip` 压入第二特征标准栈，返回从旧到新排列的标准列。
  替换：将一列笔中与段方向 `d` 相同的笔依次按反方向 `d.flip` 压入第二特征标准栈（入栈元素 `penSpan` 以 `0..0` 占位），返回从旧到新排列的标准列；无匹配笔时返回空表。

- 第 64 行 `fm33ConfirmedWithClock`（辅助定义缺空返回与跳过说明）
  原句：笔列级主配置追踪：沿 `segmentTrace.walkMain` 的相同步进递归，仅保留已确认段并附带累积确认笔全局下标
（在原笔列中的零基下标，取前段累积确认下标与本段首次确认前缀末笔全局下标的较大值）。
  替换：笔列级主配置追踪：沿 `segmentTrace.walkMain` 的相同步进递归，仅保留已确认段并附带累积确认笔全局下标（在原笔列中的零基下标，取前段累积确认下标与本段首次确认前缀末笔全局下标的较大值）；无已确认段时返回空表，映射回原笔列的切片不成段时跳过该项。

- 第 89 行 `fm33PenConfirmedAtClock`（辅助定义缺无匹配返回说明）
  原句：笔列级主配置读数：返回累积确认笔全局下标恰为 `i` 的已确认段列表。
  替换：笔列级主配置读数：返回累积确认笔全局下标恰为 `i` 的已确认段列表，无匹配时返回空表。

- 第 93 行 `fm33PenConfirmedCountUpToClock`（辅助定义缺无匹配返回说明）
  原句：笔列级主配置读数：统计累积确认笔全局下标不大于 `i` 的已确认段数。
  替换：笔列级主配置读数：统计累积确认笔全局下标不大于 `i` 的已确认段数，无匹配时返回 `0`。

- 第 97 行 `fm33MergedConfirmedAtClock`（辅助定义缺越界滤除与空返回说明）
  原句：合并 K 线级主配置读数：返回累积确认笔的终点中心合并下标恰为 `i` 的已确认段列表。
  替换：合并 K 线级主配置读数：经 `parsePens r h tie` 取笔后，返回累积确认笔终点中心合并下标恰为 `i` 的已确认段列表；`pens[cIdx]?` 越界项滤除，无匹配时返回空表。

- 第 106 行 `fm33MergedConfirmedCountUpToClock`（辅助定义缺越界不计与零返回说明）
  原句：合并 K 线级主配置读数：统计累积确认笔的终点中心合并下标不大于 `i` 的已确认段数。
  替换：合并 K 线级主配置读数：经 `parsePens r h tie` 取笔后，统计累积确认笔终点中心合并下标不大于 `i` 的已确认段数；`pens[cIdx]?` 越界项不计，无匹配时返回 `0`。

- 第 125 行 `fm33RawConfirmedAtClockEnd`（辅助定义缺越界滤除与空返回说明）
  原句：原始 K 线级主配置读数：归并取笔后，返回累积确认笔终点中心合并项原始来源末端恰为 `i` 的已确认段列表。
  替换：原始 K 线级主配置读数：归并取笔后，返回累积确认笔终点中心合并项原始来源末端恰为 `i` 的已确认段列表；`pens[cIdx]?` 越界项滤除，无匹配时返回空表。

- 第 134 行 `fm33RawConfirmedCountUpToClockEnd`（辅助定义缺越界不计与零返回说明）
  原句：原始 K 线级主配置读数：归并取笔后，统计累积确认笔终点中心合并项原始来源末端不大于 `i` 的已确认段数。
  替换：原始 K 线级主配置读数：归并取笔后，统计累积确认笔终点中心合并项原始来源末端不大于 `i` 的已确认段数；`pens[cIdx]?` 越界项不计，无匹配时返回 `0`。

- 第 153 行 `fm33RawSettledConfirmedAtRightEnd`（辅助定义缺越界滤除与空返回说明）
  原句：原始 K 线级归并去末项主配置读数：先对 `klineNormalize policy h` 去掉末项再取笔，
返回累积确认笔终点右翼合并项原始来源末端恰为 `i` 的已确认段列表。
  替换：原始 K 线级归并去末项主配置读数：先对 `klineNormalize policy h` 去掉末项再取笔，返回累积确认笔终点右翼合并项原始来源末端恰为 `i` 的已确认段列表；`pens[cIdx]?` 越界项滤除，无匹配时返回空表。

- 第 163 行 `fm33RawSettledConfirmedCountUpToRightEnd`（辅助定义缺越界不计与零返回说明）
  原句：原始 K 线级归并去末项主配置读数：先对 `klineNormalize policy h` 去掉末项再取笔，
统计累积确认笔终点右翼合并项原始来源末端不大于 `i` 的已确认段数。
  替换：原始 K 线级归并去末项主配置读数：先对 `klineNormalize policy h` 去掉末项再取笔，统计累积确认笔终点右翼合并项原始来源末端不大于 `i` 的已确认段数；`pens[cIdx]?` 越界项不计，无匹配时返回 `0`。

- 第 173 行 `fm33PenConfirmedEndingAt`（下标名称歧义且缺无匹配返回说明）
  原句：笔列级主配置读数：返回终点笔下标（`firstPen + 3 + more.length`）恰为 `i` 的已确认段列表。
  替换：笔列级主配置读数：返回半开右端笔下标（`firstPen + 3 + more.length`）恰为 `i` 的已确认段列表，无匹配时返回空表。

- 第 180 行 `section-doc`（票面编号与过程叙述）
  原句：## 第 1 项补齐：全配置无前提的每段笔数为奇数
  替换：## 全配置每段笔数为奇数

- 第 205 行 `section-doc`（票面编号）
  原句：## 第 2 项：先越过转折点的候选不复活，以及正控
  替换：## 先越过转折点的候选不复活与无缺口并列正控

- 第 358 行 `fm33_segmentBreak_noGap_prefix_no_revive`（遗漏前提）
  原句：在任意配置 `cfg` 与满足无缺口入口条件的候选分界上，若后侧前缀 `f :: pre` 尚未确认，
且紧接一笔 `p` 满足 `advances d f.start.pivot.extreme p.stop.pivot.extreme = true`，
则在 `p` 之后追加任意笔列 `ext` 后，`segmentBreak cfg d before (f :: (pre ++ p :: ext))` 仍返回 `none`。
  替换：对任意配置 `cfg`，若前段 `before` 标准特征列末项为 `l` 且与 `f` 无特征缺口、对应无缺口观察器（主配置为 `observeBreakMain`，非主配置为 `observeBreak`）在 `pre` 上返回 `none`、当 `cfg ≠ .main` 且 `cfg.breakConfirm = .anyThreePens` 时满足 `pre.length ≤ 1`，且笔 `p` 满足 `advances d f.start.pivot.extreme p.stop.pivot.extreme = true`，则对任意后继笔列 `ext` 有 `segmentBreak cfg d before (f :: (pre ++ p :: ext)) = none`。

- 第 421 行 `fm33_segmentBreak_no_revive`（票面编号）
  原句：第 2 项一般不复活（全配置、两种情况）：在候选分界 `before | f` 上，若后侧前缀 `f :: (pre ++ [p])`
仍未确认，且 `p` 的终点沿原段方向 `d` 严格越过转折点 `f.start.pivot.extreme`，则其后追加任意笔列 `ext`，
`segmentBreak` 仍返回 `none`。
  替换：全配置、涵盖有缺口与无缺口两种情况的一般不复活：在候选分界 `before` 与 `f` 上，若 `segmentBreak cfg d before (f :: (pre ++ [p])) = none`，且 `p` 的终点沿原段方向 `d` 严格越过 `f.start.pivot.extreme`，则对任意追加笔列 `ext` 仍有 `segmentBreak cfg d before (f :: (pre ++ p :: ext)) = none`。

- 第 535 行 `fm33_segmentBreak_all_cfg_noGap_tie_positive_control`（票面编号且共端表述略宽于前提）
  原句：第 2 项无缺口并列正控（全配置）：在满足无缺口入口条件的三笔后侧 `f :: s :: t :: rest` 上，
若第二笔 `s` 终点恰好与转折点 `tip` 并列（不严格越过 `tip`）、第三笔 `t` 共端起于 `tip`、
不沿 `d` 越过 `tip` 且沿反方向 `d.flip` 严格突破原始首笔终点 `base`，
则全部四种配置上 `segmentBreak cfg d before (f :: s :: t :: rest) = some .noGap`。
  替换：全配置无缺口并列正控：在满足无缺口入口条件（前段标准特征末项为 `l`、后侧前三笔 `f`、`s`、`t` 方向依次为非 `d`、`d`、非 `d` 且区间共交、左邻推进且 `l` 与 `f` 无特征缺口）的 `f :: s :: t :: rest` 上，若 `s.stop.pivot.extreme = f.start.pivot.extreme`、`t.start.pivot.extreme = f.start.pivot.extreme`、`t.stop.pivot.extreme` 不沿 `d` 严格越过 `f.start.pivot.extreme` 且沿 `d.flip` 严格越过 `f.stop.pivot.extreme`，则对任意配置 `cfg` 有 `segmentBreak cfg d before (f :: s :: t :: rest) = some .noGap`。

- 第 568 行 `section-doc`（票面编号且节标题宽于陈述）
  原句：## 第 3 项：离散价格格上第二种情况未决链长度有界
  替换：## 离散价格格 `Fin (M + 1)` 上无反分型特征栈有界与未决链无界族

- 第 868 行 `fm33_no_turn_inclusionFree_fin_len_le`（方向概括不准）
  原句：在有限离散价格格 `Fin (M + 1)` 上，任意无相邻包含且不含方向 `d` 分型的区间列（单峰区间列），
其长度不超过 `2 * M + 1`。
  替换：在有限离散价格格 `Fin (M + 1)` 上，任意无相邻包含（`fm33InclusionFreeBars`）且不含方向 `d` 分型（`fm33NoTurnInBars d`）的区间列 `bs`，其长度不超过 `2 * M + 1`。

- 第 905 行 `fm33_case2_pending_secondStack_bounded_fin`（前提误写为双向几何）
  原句：在有限离散价格格 `Fin (M + 1)`（`1 ≤ M`）上，对任意满足双向几何的笔列 `ps`，
若第二特征标准栈 `fm33Case2SecondStack d ps` 不含方向 `d.flip` 分型，则该栈长度不超过 `2 * M - 1`。
本条只约束「第二特征列尚未成分型」这一种未决；第二种情况候选整体未决（例如第二列已成分型而首特征列始终未成转折）
在有限格上可任意长，见 `fm33_fin_case2_pending_secondStack_unbounded`。
  替换：在有限离散价格格 `Fin (M + 1)`（`1 ≤ M`）上，对任意满足「凡与 `d` 同向的笔均严格正宽（`p.range.lo < p.range.hi`）」的笔列 `ps`，若第二特征标准栈 `fm33Case2SecondStack d ps` 的区间列不含方向 `d.flip` 分型，则该栈长度不超过 `2 * M - 1`。本条仅约束第二特征标准栈尚未出现 `d.flip` 分型这一种未决；第二种情况候选整体未决在有限格 `Fin 8` 上可任意长，见 `fm33_fin_case2_pending_secondStack_unbounded`。

- 第 955 行 `section-doc`（票面编号、过程叙述且覆盖范围与下文重名）
  原句：### 第 3 项补齐：`Fin 8` 整体未决无界族与 `ℚ` 稠密序未决族
  替换：### 有限格 `Fin 8` 上第二种情况整体未决无界族

- 第 1261 行 `fm33_fin_case2_pending_secondStack_unbounded`（表述宽于陈述）
  原句：有限格 `Fin 8` 上第二种情况候选整体未决的反例族：对任意 `N`，存在共端、双向几何且每笔严格正宽的笔列，
前三笔构成向上段，后侧至少三笔且满足三笔共交、左邻推进与特征缺口（真正进入第二种情况观察器）、
后侧无笔越过转折点、四种配置均未确认，而第二特征标准栈长度不小于 `N`
（栈内已有底分型，首特征列始终未成转折）。
  替换：有限格 `Fin 8` 上第二种情况候选整体未决的无界族：对任意 `N`，存在共端、双向几何且每笔严格正宽的笔列 `before ++ after`，满足 `before.length = 3`、`segmentOfPens 0 none before` 为 `some`、`before` 的 `.up` 方向标准特征末项为 `l`、后侧形如 `f :: s :: t :: rest` 且前三笔区间共交、`advances .up l.range.hi f.start.pivot.extreme = true`、`l` 与 `f` 有特征缺口、`s :: t :: rest` 中无笔沿 `.up` 越过 `f.start.pivot.extreme`，对全部配置 `cfg` 有 `segmentBreak cfg .up before after = none`，且 `N ≤ (fm33Case2SecondStack .up after).length`。

- 第 1388 行 `section-doc`（票面编号与过程叙述）
  原句：### 第 3 项补齐：`ℚ` 稠密序未决族
  替换：### 稠密序 `ℚ` 上第二种情况未决链无界族

- 第 1688 行 `fm33_rat_case2_pending_unbounded`（闭区间误写为严格且表述宽于陈述）
  原句：稠密线性序 `ℚ` 上的第二种情况未决链无界反例：对任意满足 `1 ≤ N` 的自然数 `N`，
存在全部端点与区间严格落在有界闭区间 `[0, 1] ⊂ ℚ` 内的共端双向几何笔列 `before ++ after`，
其中 `before` 为三笔向上段，后侧 `after` 至少三笔且满足三笔共交、左邻推进与特征缺口（真正进入第二种情况观察器），
`after` 中无笔沿 `.up` 越过转折点（未撤回），全部四种配置上 `segmentBreak cfg .up before after = none`（未确认），
且第二特征标准栈长度恰为 `N`。
  替换：稠密线性序 `ℚ` 上第二种情况未决链无界族：对任意满足 `1 ≤ N` 的自然数 `N`，存在共端且双向几何的笔列 `before ++ after`，其每笔区间落在闭区间 `[0, 1] ⊂ ℚ` 内（`0 ≤ p.range.lo ∧ p.range.hi ≤ 1`），满足 `before.length = 3`、`segmentOfPens 0 none before` 为 `some`、`before` 的 `.up` 方向标准特征末项为 `l`、后侧形如 `f :: s :: t :: rest` 且前三笔区间共交、`advances .up l.range.hi f.start.pivot.extreme = true`、`l` 与 `f` 有特征缺口、`s :: t :: rest` 中无笔沿 `.up` 越过 `f.start.pivot.extreme`，对全部配置 `cfg` 有 `segmentBreak cfg .up before after = none`，且 `(fm33Case2SecondStack .up after).length = N`。

- 第 1920 行 `section-doc`（票面编号、过程叙述且缺非主配置限定）
  原句：## 第 5 项补齐：非主配置燃料无关确定性、破坏与后继线段充要关系、带前提三笔重叠引理
  替换：## 非主配置燃料无关确定性、非主配置破坏与后继线段充要关系及笔层三笔重叠引理

- 第 2192 行 `fm33_segmentTrace_nonmain_confirmed_iff_has_successor`（票面编号且含陈述外说明）
  原句：第 5b 项（非主配置线段破坏当且仅当被后继反向线段接续）：
在共端链、双向几何与每笔严格正宽（`hpos`，排除零长笔；`parsePens` 的输出满足）前提下，对任意满足 `cfg ≠ .main` 的配置与 `ss := segmentTrace cfg pens start` 中任意第 `j` 段 `s`，
`s` 被确认破坏（`s.endedBy.isSome = true`）当且仅当 `ss` 中存在紧随其后的下一段 `s'`（原笔切片首尾相接且方向相反）。
  替换：非主配置下线段确认破坏与后继反向线段的充要关系：在共端链、双向几何与每笔严格正宽（`∀ p ∈ pens, p.range.lo < p.range.hi`）前提下，对任意满足 `cfg ≠ .main` 的配置、任意起点 `start` 与 `segmentTrace cfg pens start` 中任意第 `j` 段 `s`，`s.endedBy.isSome = true` 当且仅当存在第 `j + 1` 段 `s'`，满足 `s.firstPen + 3 + s.more.length = s'.firstPen` 且 `s.a.dir ≠ s'.a.dir`。

- 第 2256 行 `fm33_segmentTrace_nonmain_deterministic`（票面编号与过程叙述）
  原句：第 5a 项补齐（非主配置燃料无关确定性）：对任意满足 `cfg ≠ .main` 的配置、任意笔列 `pens`、
任意起点 `start` 与任意满足 `fuel ≥ (pens.drop start).length` 的燃料，
`segmentTrace.walk cfg start (pens.drop start) fuel = segmentTrace cfg pens start`。
  替换：非主配置燃料无关确定性：对任意满足 `cfg ≠ .main` 的配置、任意笔列 `pens`、任意起点 `start` 与任意满足 `fuel ≥ (pens.drop start).length` 的燃料，`segmentTrace.walk cfg start (pens.drop start) fuel = segmentTrace cfg pens start`。

- 第 2269 行 `fm33_pen_triple_overlaps_iff`（票面编号且含陈述外等价项）
  原句：第 5c 项（笔层三笔重叠充要引理）：
对共端交替且满足双向几何的连续三笔 `a`、`b`、`c`，三笔区间有公共交（`overlapsList a.range [b.range, c.range]`）
当且仅当首末两笔区间重叠（`overlaps a.range c.range`），
等价于：向上起头时 `a.start.pivot.extreme ≤ c.stop.pivot.extreme`，向下起头时 `c.stop.pivot.extreme ≤ a.start.pivot.extreme`。
  替换：笔层三笔重叠充要引理：对满足共端（`penLinks a b`、`penLinks b c`）与双向几何（`∀ d', penGeometry d' [a, b, c]`）的三笔 `a`、`b`、`c`，三笔区间有公共交（`overlapsList a.range [b.range, c.range]`）当且仅当向上起头时 `a.start.pivot.extreme ≤ c.stop.pivot.extreme`、向下起头时 `c.stop.pivot.extreme ≤ a.start.pivot.extreme`。

- 第 2327 行 `fm33_pen_triple_overlaps_of_no_break_start`（票面编号）
  原句：第 5c 项（「三笔必有重叠」带前提充分引理）：
对共端交替且满足双向几何的连续三笔 `a`、`b`、`c`，若第二笔终点不越过第一笔起点
（即向上起头时 `a.start.pivot.extreme ≤ b.stop.pivot.extreme`，向下起头时 `b.stop.pivot.extreme ≤ a.start.pivot.extreme`），
则三笔区间必有公共交 `overlapsList a.range [b.range, c.range]`。
  替换：笔层三笔重叠带前提充分引理：对满足共端（`penLinks a b`、`penLinks b c`）与双向几何（`∀ d', penGeometry d' [a, b, c]`）的三笔 `a`、`b`、`c`，若第二笔终点不越过第一笔起点（向上起头时 `a.start.pivot.extreme ≤ b.stop.pivot.extreme`，向下起头时 `b.stop.pivot.extreme ≤ a.start.pivot.extreme`），则三笔区间有公共交 `overlapsList a.range [b.range, c.range]`。

- 第 2361 行 `section-doc`（票面编号）
  原句：## 第 7 项：累积确认时钟与有限延迟读数
  替换：## 累积确认时钟与有限延迟读数

- 第 5073 行 `section-doc`（票面编号且节标题未涵盖下文其余主题）
  原句：### 第 4a 项与第 7 项笔层无界延迟
  替换：### 构造族定理：不同起点分离、端点标准化不相连、段内严格极值与各层延迟无界

- 第 6842 行 `fm33_different_starts_never_align`（票面编号、缺存在性否证与手给构造族限定）
  原句：第 4a 项否证（同向不同起点永不汇合，参数化确认段数下界）：
对任意至少含三个严格递增价位的价格类型与任意 `K`，存在满足 `IsChain penLinks` 与 `penGeometry`
的笔列 `pens` 及两个同向起点 `s₁`、`s₂`，使两个起点在 `.main` 下均至少产生 `K` 条已确认线段，
且两者所有已确认线段的右端点下标（`firstPen + 3 + more.length`）两两不相等。
  替换：主配置下「同向不同起点必汇合」的存在性否证：对任意满足 `fm33HasThreeOrdered P` 的价格类型与任意 `K`，存在满足共端链（`IsChain penLinks`）与双向几何（`∀ d', penGeometry d' pens`）的笔列 `pens`（证明中以手给三价周期笔列族构造）及两个同向起点 `s₁`、`s₂`，使 `segmentTrace .main pens s₁` 与 `segmentTrace .main pens s₂` 各至少产出 `K` 条已确认线段，且两者全部已确认线段的半开右端笔下标（`firstPen + 3 + more.length`）两两不相等。

- 第 6952 行 `fm33_pen_confirmedEndingAt_latency_unbounded`（票面编号、遗漏前提、笔列描述与前缀笔数不符）
  原句：第 7 项笔层回溯延迟无界：按段终点索引读取已确认段时，对任意延迟 `k` 存在严格递增笔列，
其首段终点在下标 `3`，但直到 `3 + k` 笔都未确认，扩展至全列才在终点 `3` 出现确认段。
  替换：笔列级主配置按段半开右端笔下标读取的确认等待无界：在价格类型存在严格递增无穷序列（`fm33HasInfiniteAsc P`）前提下，对任意延迟 `k`，存在满足共端链、双向几何与每笔严格正宽（`p.range.lo < p.range.hi`）的笔列历史 `h`，满足 `3 + k < h.length`，使 `fm33PenConfirmedEndingAt 0` 在观察下标 `3` 处于前缀 `h.take (3 + k + 1)` 上返回 `[]`，而在整列 `h` 上非空。

- 第 6990 行 `fm33_pen_confirmedEndingAt_unbounded`（遗漏前提且缺历史、配置与下标定位说明）
  原句：以段终点为轴读已确认段的 `fm33PenConfirmedEndingAt 0` 不满足任意延迟 `k` 的 `DelayedCausal`。
  替换：在价格类型存在严格递增无穷序列（`fm33HasInfiniteAsc P`）前提下，笔列历史上主配置（起点 `0`）按已确认段半开右端笔下标（`firstPen + 3 + more.length`）定位的读数 `fm33PenConfirmedEndingAt 0`，对任意自然数 `k` 均不满足 `DelayedCausal`。

- 第 8070 行 `fm33_standardizeSegment_not_polyline`（票面编号、缺起点 `0` 与手给构造族说明）
  原句：第 4b 项否证（端点标准化之后不恒为首尾相连折线）：
若价格类型存在严格递增的无穷序列，则对任意初始包含策略 `policy`、笔规则 `r` 与破平策略 `tie`，
存在原始 K 线列 `xs`，经 `klineNormalize policy xs` 与 `parsePens r _ tie` 后，
`segmentTrace .main` 输出中存在两条相邻且均已确认的线段 `s₁`、`s₂`，
二者真实端价相接（`s₁.toSeg.exit = s₂.toSeg.entry`），
而经 `standardizeSegment` 标准化后前段末值不等于后段初值（`(standardizeSegment s₁).2 ≠ (standardizeSegment s₂).1`）。
  替换：主配置下「端点标准化之后恒为首尾相连折线」的存在性否证：若价格类型存在严格递增无穷序列（`fm33HasInfiniteAsc P`），则对任意初始包含策略 `policy`、笔规则 `r` 与破平策略 `tie`，存在原始 K 线列 `xs`（证明中以手给点价折线族构造），使 `segmentTrace .main (parsePens r (klineNormalize policy xs) tie) 0` 中存在相邻第 `i`、第 `i + 1` 条均已确认的线段 `s₁`、`s₂`，满足真实端价相接（`s₁.toSeg.exit = s₂.toSeg.entry`）而 `(standardizeSegment s₁).2 ≠ (standardizeSegment s₂).1`。

- 第 8117 行 `fm33_exists_confirmed_segment_strict_internal_extreme`（票面编号且缺起点 `0`）
  原句：第 6 项（最高点或最低点严格不在端点的已确认线段）：
若价格类型存在严格递增的无穷序列，则对任意初始包含策略 `policy`、笔规则 `r` 与破平策略 `tie`，
存在原始 K 线列 `xs`，经 `klineNormalize policy xs` 与 `parsePens r _ tie` 后，
`segmentTrace .main` 输出中同时存在已确认向上段 `sUp`（实际高点严格大于首尾两端点）
与已确认向下段 `sDn`（实际低点严格小于首尾两端点）。
  替换：最高点或最低点严格不在端点的已确认线段存在性：若价格类型存在严格递增无穷序列（`fm33HasInfiniteAsc P`），则对任意初始包含策略 `policy`、笔规则 `r` 与破平策略 `tie`，存在原始 K 线列 `xs`，使 `segmentTrace .main (parsePens r (klineNormalize policy xs) tie) 0` 中同时存在已确认向上段 `sUp`（`sUp.toSeg.entry < sUp.toSeg.range.hi` 且 `sUp.toSeg.exit < sUp.toSeg.range.hi`）与已确认向下段 `sDn`（`sDn.toSeg.range.lo < sDn.toSeg.entry` 且 `sDn.toSeg.range.lo < sDn.toSeg.exit`）。

- 第 9169 行 `fm33_merged_confirmed_seg_erased_after_delay`（合取误作条件语气且缺序号 `0`）
  原句：合并 K 线级强形式延迟后撤销见证族：若价格类型存在严格递增的无穷序列，
则对任意笔规则 `r`、破平策略 `tie`、线段配置 `cfg` 与自然数 `k`，
存在无包含合并 K 线历史 `h`、合并下标 `i` 与满足 `k ≤ d` 且 `i + d < h.length` 的延迟 `d`，
使前缀 `h.take (i + d + 1)` 上已存在由 `segmentTrace cfg` 产出的已确认线段（在主配置下 `fm33MergedConfirmedAtClock r tie 0 _ i` 亦非空），
而整列 `h` 上 `parsePens r h tie = []` 且 `segmentTrace cfg (parsePens r h tie) 0 = []`。
  替换：合并 K 线级延迟后撤销族：若价格类型存在严格递增无穷序列（`fm33HasInfiniteAsc P`），则对任意线段配置 `cfg`、笔规则 `r`、破平策略 `tie` 与自然数 `k`，存在无包含合并 K 线历史 `h`、合并下标 `i` 与满足 `k ≤ d` 且 `i + d < h.length` 的延迟 `d`，使前缀 `h.take (i + d + 1)` 上通用配置读数 `fm33MergedConfirmedNth cfg r tie 0 _ 0` 为 `some` 且主配置时钟读数 `fm33MergedConfirmedAtClock r tie 0 _ i` 非空，而整列 `h` 上 `parsePens r h tie = []` 且 `segmentTrace cfg (parsePens r h tie) 0 = []`。

- 第 9190 行 `fm33_merged_confirmedAtClock_unbounded`（遗漏前提且缺主配置、起点与全称参数）
  原句：一般合并 K 线历史上，按确认笔终点中心下标读取已确认段的 `fm33MergedConfirmedAtClock r tie 0` 不满足任意延迟 `k` 的 `DelayedCausal`。
  替换：在价格类型存在严格递增无穷序列（`fm33HasInfiniteAsc P`）前提下，对任意笔规则 `r`、破平策略 `tie` 与自然数 `k`，合并 K 线历史上主配置（起点 `0`）按累积确认笔终点中心合并下标定位的已确认段列表读数 `fm33MergedConfirmedAtClock r tie 0` 不满足 `DelayedCausal`。

- 第 9202 行 `fm33_merged_confirmedCountUpToClock_unbounded`（遗漏前提且缺主配置、起点与全称参数）
  原句：一般合并 K 线历史上，按确认笔终点中心下标统计已确认段数的 `fm33MergedConfirmedCountUpToClock r tie 0` 不满足任意延迟 `k` 的 `DelayedCausal`。
  替换：在价格类型存在严格递增无穷序列（`fm33HasInfiniteAsc P`）前提下，对任意笔规则 `r`、破平策略 `tie` 与自然数 `k`，合并 K 线历史上主配置（起点 `0`）按累积确认笔终点中心合并下标定位的已确认段计数读数 `fm33MergedConfirmedCountUpToClock r tie 0` 不满足 `DelayedCausal`。

- 第 9241 行 `fm33_raw_confirmed_seg_erased_after_delay`（合取误作条件语气且缺序号 `0`）
  原句：原始 K 线级强形式延迟后撤销见证族：若价格类型存在严格递增的无穷序列，
则对任意初始包含策略 `policy`、笔规则 `r`、破平策略 `tie`、线段配置 `cfg` 与自然数 `k`，
存在原始 K 线历史 `h`、原始下标 `i` 与满足 `k ≤ d` 且 `i + d < h.length` 的延迟 `d`，
使前缀 `h.take (i + d + 1)` 上已存在由 `segmentTrace cfg` 产出的已确认线段（在主配置下 `fm33RawConfirmedAtClockEnd policy r tie 0 _ i` 亦非空），
而整列 `h` 上 `parsePens r (klineNormalize policy h) tie = []`、`segmentTrace cfg _ 0 = []`
且 `(segmentBase policy r 0 cfg).build h = ⟨⟨[], .nil⟩⟩`。
  替换：原始 K 线级延迟后撤销族：若价格类型存在严格递增无穷序列（`fm33HasInfiniteAsc P`），则对任意线段配置 `cfg`、初始包含策略 `policy`、笔规则 `r`、破平策略 `tie` 与自然数 `k`，存在原始 K 线历史 `h`、原始下标 `i` 与满足 `k ≤ d` 且 `i + d < h.length` 的延迟 `d`，使前缀 `h.take (i + d + 1)` 上通用配置读数 `fm33RawConfirmedNth cfg policy r tie 0 _ 0` 为 `some` 且主配置时钟读数 `fm33RawConfirmedAtClockEnd policy r tie 0 _ i` 非空，而整列 `h` 上 `parsePens r (klineNormalize policy h) tie = []`、`segmentTrace cfg (parsePens r (klineNormalize policy h) tie) 0 = []` 且 `(segmentBase policy r 0 cfg).build h = ⟨⟨[], .nil⟩⟩`。

- 第 9271 行 `fm33_raw_confirmedAtClockEnd_unbounded`（遗漏前提且缺主配置、起点与全称参数）
  原句：一般原始 K 线历史上，按确认笔终点中心原始来源末端读取已确认段的 `fm33RawConfirmedAtClockEnd policy r tie 0` 不满足任意延迟 `k` 的 `DelayedCausal`。
  替换：在价格类型存在严格递增无穷序列（`fm33HasInfiniteAsc P`）前提下，对任意初始包含策略 `policy`、笔规则 `r`、破平策略 `tie` 与自然数 `k`，原始 K 线历史上主配置（起点 `0`）按累积确认笔终点中心合并项原始来源末端定位的已确认段列表读数 `fm33RawConfirmedAtClockEnd policy r tie 0` 不满足 `DelayedCausal`。

- 第 9283 行 `fm33_raw_confirmedCountUpToClockEnd_unbounded`（遗漏前提且缺主配置、起点与全称参数）
  原句：一般原始 K 线历史上，按确认笔终点中心原始来源末端统计已确认段数的 `fm33RawConfirmedCountUpToClockEnd policy r tie 0` 不满足任意延迟 `k` 的 `DelayedCausal`。
  替换：在价格类型存在严格递增无穷序列（`fm33HasInfiniteAsc P`）前提下，对任意初始包含策略 `policy`、笔规则 `r`、破平策略 `tie` 与自然数 `k`，原始 K 线历史上主配置（起点 `0`）按累积确认笔终点中心合并项原始来源末端定位的已确认段计数读数 `fm33RawConfirmedCountUpToClockEnd policy r tie 0` 不满足 `DelayedCausal`。

## `formal_math/ChanTest/SegmentBasicsWitnesses.lean`（核 58 条，改 43 处）

- 第 5 行 `module-doc`（票号、过程叙述、草案文件名且模块说明作断言）
  原句：# M13 线段基础性质见证与反例（FM-33，#2696）

本文件为 `Fm33Stmts.lean`（命名空间 `Chan.Proofs.SegmentBasics`）中各陈述提供具体内核见证：
包含带前提陈述的前提可满足性实例、第 2 项越界不复活与正控配对见证、第 3 项离散格紧性与有理数稠密序反例、
第 4 项两条命题的否证见证（不借字面版六笔链）、第 5 项局部逆向与去前提反例、第 6 项已确认段内部极值见证，
以及第 7 项一般历史延拓撤销已确认线段与全相邻成笔子类延迟 0 失败（再少一步不行）见证。
全部证明体仅使用内核可验证归约与构造，全部证完。
  替换：# 线段基础性质见证与反例\n\n本文件收录 `Chan.Proofs.SegmentBasics` 相关主题的具体见证与反例构造：\n- 价格序前提可满足性与奇数笔计数、非主配置燃料一致实例；\n- 候选分界越界不复活与正控实例；\n- 离散价格格与有理数序上第二种情况未决链及包含合并分离实例；\n- 不同起点切点分离与端点标准化不相连实例；\n- 局部逆向反例、三笔重叠正反例与去正宽前提反例；\n- 极值严格不在端点的已确认线段实例；\n- 一般历史延迟撤销、全相邻成笔延迟对照、笔列级对照与以段半开右端为轴的确认等待实例。

- 第 53 行 `pensFromVertsInt`（辅助定义缺边界返回说明）
  原句：由起始方向与整数顶点表经 `connectPivots` 构造共端交替笔列。
  替换：由起始方向与整数顶点表经 `connectPivots` 构造共端交替笔列；顶点数不足 2 时返回空表。

- 第 59 行 `interpLegInt`（辅助定义缺缩放倍率与空返回说明）
  原句：以步数 `steps` 对两整数顶点做等距插值，生成原始点 K 线（不含右端）。
  替换：以步数 `steps` 对两整数顶点按缩放倍率 `steps` 做等距插值，生成单点原始 K 线列（不含右端，`steps = 0` 时返回空表）。

- 第 63 行 `polyBarsInt`（辅助定义缺缩放倍率与空返回说明）
  原句：将整数顶点折线展开为等距插值点 K 线列。
  替换：将整数顶点折线按缩放倍率 `steps` 展开为等距插值单点原始 K 线列；空表返回空表。

- 第 69 行 `wingedBarsInt`（表述宽于定义体且缺边界返回说明）
  原句：为整数顶点折线附加首尾单侧翼，使起止顶点均为局部分型。
  替换：为至少含两个顶点的整数折线附加首尾单点翼并经 `polyBarsInt steps` 展开；顶点数不足 2 时返回空表。

- 第 109 行 `pensFromVertsRat`（辅助定义缺边界返回说明）
  原句：由起始方向与有理数顶点表构造共端交替笔列。
  替换：由起始方向与有理数顶点表经 `connectPivots` 构造共端交替笔列；顶点数不足 2 时返回空表。

- 第 120 行 `ratCase2Verts`（未注明手给且缺边界说明）
  原句：构造 `ℚ` 上落在 `[0, 1]` 内的第二种情况未决链顶点表（参数 `N ≥ 1`）。
  替换：手给的 `ℚ` 上顶点表（取值落于 `[0, 1]`）：前缀 `[0, 1 / 4, 0, 1, 3 / 4]` 后接 `N` 组 `[1 / 2 + pow2InvRat (k + 1), 1 / 2 + pow2InvRat (k + 3)]`（`N = 0` 时仅返回前缀）。

- 第 130 行 `mkVertexFin`（辅助定义与参数条件不符）
  原句：在 `Fin (M + 1)`（要求 `x` 非端点或由调用方给出翼点）构造局部分型。
  替换：在 `Fin (M + 1)` 上由调用方给定极值 `x`、翼点 `wing` 与偏序见证 `hw`（`.up` 时 `x < wing` 构造底分型，`.down` 时 `wing < x` 构造顶分型）生成局部分型。

- 第 145 行 `pensFromFinVerts`（辅助定义与定义体不符且缺边界返回说明）
  原句：递归把带翼点见证的 `Fin (M + 1)` 交替顶点列打包为笔列。
  替换：经 `connectPivots` 将 `Fin (M + 1)` 局部分型列连接为笔列；分型数不足 2 或首对不满足成笔异性与间距条件时返回空表。

- 第 151 行 `section-doc`（票面编号）
  原句：## 一、价格序前提可满足性与第 1 / 5a 项非空真见证
  替换：## 一、价格序前提可满足性与奇数笔计数、非主配置燃料一致见证

- 第 162 行 `fm33_witness_item1_and_5a_nonvacuous`（票面编号、未注明手给且表述宽于陈述）
  原句：第 1 项与第 5a 项非空真见证：在 6 笔合成链 `[1, 4, 2, 5, 3, 4, 2]` 上，
全部四种线段配置均产出 2 段（首段已确认、末段开放），每段笔数均为奇数且至少 3 笔，
且三种非主配置在燃料 10 下与 `segmentTrace` 逐项相等。
  替换：在手给整数顶点表 `[1, 4, 2, 5, 3, 4, 2]`（向上起笔）生成的笔列 `ps` 上，起点 `0` 处全部四种配置 `allCfgs` 的 `segmentTrace` 均产出 `2` 段，且每段笔数均为至少 `3` 的奇数；三种非主配置在燃料 `10` 下的 `segmentTrace.walk` 与 `segmentTrace` 相等。

- 第 180 行 `section-doc`（票面编号）
  原句：## 二、第 2 项：先越过转折点的候选不复活，以及正控
  替换：## 二、先越过转折点的候选不复活与正控见证

- 第 182 行 `fm33_witness_item2_noGap_revocation_and_positive_control`（票面编号、未注明手给且表述宽于陈述）
  原句：第 2 项无缺口越界不复活与并列正控见证：
前缀三笔为 `0 → 4 → 0 → 8`（向上段，特征 `[0, 4]`，转折点 `tip = 8`）；
1. 越界组：后侧第二笔到 `12 > 8`，无论仅 3 笔还是再追加两笔 `0 → 6 → -2`，全部四种配置上 `segmentBreak` 均返回 `none`；
2. 并列正控组：后侧第二笔恰好到 `8 = tip`（不越过 `tip`）、第三笔 `8 → 0` 严格跌破 `base = 4`，全部四种配置上 `segmentBreak` 均返回 `some .noGap`。
  替换：无缺口越界不复活与并列正控见证：在三组手给整数顶点表（均向上起笔、按前 `3` 笔与余列切分）上，全部四种配置 `allCfgs` 的 `segmentBreak cfg .up` 在 `[0, 4, 0, 8, 4, 12, 0]` 与 `[0, 4, 0, 8, 4, 12, 0, 6, -2]` 上均返回 `none`，在 `[0, 4, 0, 8, 4, 8, 0]` 上返回 `some .noGap`。

- 第 196 行 `fm33_witness_item2_secondFractal_revocation_and_positive_control`（票面编号、未注明手给且表述宽于陈述）
  原句：第 2 项有缺口（第二种情况）未成双分型越界不复活与正控见证：
前缀三笔为 `0 → 2 → 0 → 10`（特征 `[0, 2]`，转折点 `tip = 10`），后侧首笔 `10 → 6`（与 `[0, 2]` 存在严格特征缺口）；
1. 越界组：第二笔 `6 → 12` 越过 `tip = 10` 时两列尚未形成分型，随后追加 `12 → 4 → 6 → 5 → 7`（其后包含底分型结构），
   但全部四种配置上 `segmentBreak` 仍全部返回 `none`（不复活）；
2. 正控组：第二笔 `6 → 8` 未越过 `10`，随后 `8 → 4 → 6 → 5 → 7` 完成第二特征列底分型，全部四种配置上 `segmentBreak` 均确认 `some .secondFractal`。
  替换：有缺口越界不复活与第二种情况正控见证：在两组手给整数顶点表（均向上起笔、按前 `3` 笔与余列切分）上，全部四种配置 `allCfgs` 的 `segmentBreak cfg .up` 在 `[0, 2, 0, 10, 6, 12, 4, 6, 5, 7]` 上返回 `none`，在 `[0, 2, 0, 10, 6, 8, 4, 6, 5, 7]` 上返回 `some .secondFractal`。

- 第 209 行 `section-doc`（票面编号且未限定无反分型特征栈）
  原句：## 三、第 3 项：离散价格格有界、原地包含分离与有理数稠密序反例
  替换：## 三、离散价格格无反分型特征栈有界、包含合并分离与有理数稠密序未决见证

- 第 211 行 `fin4Case2Pens`（未注明手给且含定义体外性质断言）
  原句：`Fin 4`（价位 `0, 1, 2, 3`）上真实进入第二种情况且第二特征标准栈长为 3 的未决笔列。
  替换：手给的 `Fin 4` 笔列定义，由 10 个交替分型顶点 `[0, 1, 0, 3, 2, 3, 1, 2, 0, 1]` 经 `pensFromFinVerts` 构造（共 9 笔）。

- 第 225 行 `fm33_witness_item3_fin4_pending_bounded`（票面编号、未注明手给、数值多于陈述且表述宽于陈述）
  原句：第 3 项离散价格格 `Fin 4`（`M = 3`）非空真见证：
`fin4Case2Pens` 前三笔为向上段，分界处有特征缺口，后续无笔越过转折点 `3`，
全部四种配置上 `segmentBreak = none`，第二特征标准栈无包含、每项严格正宽、不含底分型且长度为 `3 ≤ 2 * 3 - 1 = 5`。
  替换：离散价格格 `Fin 4`（`M = 3`）无反分型第二特征标准栈有界实例：在手给笔列 `fin4Case2Pens` 按前 `3` 笔与余列切分后，全部四种配置 `allCfgs` 的 `segmentBreak cfg .up` 均返回 `none`，且 `st := fm33Case2SecondStack .up after` 的区间列满足无相邻包含、每项严格正宽、不含 `.down` 方向分型（底分型），其长度满足 `st.length = 3` 与 `st.length ≤ 2 * 3 - 1`。

- 第 255 行 `fm33_witness_item3_raw_pens_unbounded_with_inclusion`（票面编号、未注明手给、数值写法不符、表述宽于陈述且须说明名字范围）
  原句：第 3 项分离见证（为何离散格有界针对标准第二特征栈而非允许原地包含震荡的原始笔数）：
仅用 4 个整数价位 `{0, 1, 2, 3}`，在进入第二种情况后反复在 `2 ↔ 3` 之间震荡，
后侧笔数依次取 5、9、13 时均未撤回、四种配置 `segmentBreak` 均为 `none`，而第二特征标准栈长度始终被包含合并压为 1。
  替换：包含合并分离的有限点实例（本见证名含 `unbounded`，实际仅在 `k = 2, 4, 6` 三个具体值上核验）：在手给整数顶点表 `[0, 1, 0, 3, 2] ++ (List.replicate k [3, 2]).flatten`（向上起笔、仅用价位 `{0, 1, 2, 3}`）按前 `3` 笔与余列切分后，`k = 2, 4, 6` 时均满足 `after.length = 1 + 2 * k`、`(fm33Case2SecondStack .up after).length = 1`，且全部四种配置 `allCfgs` 上 `segmentBreak cfg .up before after = none`。

- 第 270 行 `fm33_witness_item3_rat_dense_pending`（票面编号、未注明手给且表述略宽于陈述）
  原句：第 3 项稠密序 `ℚ` 反例具体见证：
在 `ratCase2Verts N`（`N = 1, 2, 3, 4`）上，全部区间落在 `[0, 1] ⊂ ℚ`，前三笔为合法向上段，
后侧至少 3 笔且满足三笔共交、左邻推进与特征缺口、无笔越过转折点 `1`，
全部四种配置上 `segmentBreak` 均返回 `none`，且第二特征标准栈长度依次为 `1, 2, 3, 4`。
  替换：稠密序 `ℚ` 上第二种情况未决的具体见证：在手给顶点表 `ratCase2Verts N`（向上起笔、`N = 1, 2, 3, 4`）生成的笔列按前 `3` 笔与余列切分后，全部笔区间落在闭区间 `[0, 1] ⊂ ℚ`，`segmentOfPens 0 none before` 为 `some`，后侧形如 `f :: s :: t :: rest` 且前三笔区间共交、`advances .up l.range.hi f.start.pivot.extreme`、`l` 与 `f` 有特征缺口、`s :: t :: rest` 中无笔沿 `.up` 越过 `f.start.pivot.extreme`，全部四种配置 `allCfgs` 上 `segmentBreak cfg .up before after = none`，且 `(fm33Case2SecondStack .up after).length = N`。

- 第 293 行 `section-doc`（票面编号与过程叙述）
  原句：## 四、第 4 项：两条可真可假命题的否证见证
  替换：## 四、不同起点切点分离与端点标准化不相连见证

- 第 295 行 `periodicWave4Verts`（未注明手给且缺末尾补零说明）
  原句：周期 6 笔的三价振荡波 `[0, 1, 0, 2, 1, 2]` 重复 4 次（24 笔，共 25 个顶点）。
  替换：手给的三价周期顶点表：将 `[0, 1, 0, 2, 1, 2]` 重复 4 次并末尾补 `0`（共 25 个顶点）。

- 第 299 行 `fm33_witness_item4a_different_starts_disjoint_cuts`（票面编号、未注明手给且表述宽于陈述）
  原句：第 4a 项否证具体见证（不同起点划分不重合）：
在仅含 3 个价位 `{0, 1, 2}` 的 24 笔周期波 `pensFromVertsInt .up periodicWave4Verts` 上，
起笔方向相同的起点 `0` 与起点 `6`（均从底 `0` 向上起笔）在主配置 `.main` 下各产出 3 条已确认线段，
切点半开下标分别为 `[3, 8, 15]` 与 `[9, 14, 21]`，完全不相交（周期倍增错半拍）；
异向起点 `1` 的已确认切点为 `[12]`，同样与起点 `0` 不相交。
  替换：主配置下不同起点切点分离的具体见证：在手给周期顶点表 `periodicWave4Verts`（向上起笔）生成的 `24` 笔链 `ps` 上，起点 `0` 与起点 `6` 对应笔方向均为 `.up`，主配置 `segmentTrace .main` 过滤出的已确认段半开右端笔下标（`firstPen + 3 + more.length`）在起点 `0` 为 `[3, 8, 15]`、起点 `6` 为 `[9, 14, 21]`、起点 `1` 为 `[12]`，且起点 `0` 与起点 `6` 的已确认段半开右端笔下标两两不相等。

- 第 319 行 `confirmedInternalExtVerts`（票面编号、过程叙述且未注明手给）
  原句：第 4b 项与第 6 项共用的 16 笔顶点表（非字面版六笔链）。
  替换：手给的 17 项整数顶点表（对应 16 笔），供端点标准化不相连与段内严格极值见证使用。

- 第 323 行 `fm33_witness_item4b_confirmed_standardize_not_polyline`（票面编号、过程叙述、未注明手给且表述略宽于陈述）
  原句：第 4b 项否证具体见证（端点标准化之后不恒为首尾相连折线，且不借字面版六笔链）：
在 16 笔合成链 `pensFromVertsInt .down confirmedInternalExtVerts` 上，
主配置 `.main` 输出 3 条已确认线段 `[0, 3)`、`[3, 8)`、`[8, 13)` 与 1 条开放段 `[13, 16)`；
相邻且均已确认的第 1、2 段（`[3, 8)` 向上、`[8, 13)` 向下）真实端价在 `11` 相接，
但经 `standardizeSegment` 后分别变为 `(4, 12)` 与 `(11, 1)`，前段末值 `12 ≠ 11`（不相连）。
  替换：主配置下端点标准化不相连的具体见证：在手给顶点表 `confirmedInternalExtVerts`（向下起笔）生成的 `16` 笔链 `ps` 上，主配置 `segmentTrace .main ps 0` 输出四段，其 `(firstPen, firstPen + 3 + more.length, endedBy)` 依次为 `[(0, 3, some .noGap), (3, 8, some .noGap), (8, 13, some .noGap), (13, 16, none)]`，真实端价 `(entry, exit)` 依次为 `[(9, 4), (4, 11), (11, 2), (2, 8)]`，而 `standardizeSegment` 依次为 `[(9, 4), (4, 12), (11, 1), (2, 8)]`（零基第 `1`、第 `2` 两段已确认段真实端价在 `11` 相接，标准化后前段末值 `12` 不等于后段初值 `11`）。

- 第 339 行 `section-doc`（票面编号）
  原句：## 五、第 5b 与 5c 项：局部逆向反例、三笔重叠正反例
  替换：## 五、局部逆向反例与笔层三笔重叠正反例见证

- 第 341 行 `fm33_witness_item5b_local_converse_counterexample`（票面编号、未注明手给且表述宽于陈述）
  原句：第 5b 项局部逆向反例见证：
在 6 笔链 `noGapNoBreak`（无缺口但第三笔 `3` 未跌破首笔终点 `2`）与 `gapNoSecondFrac`（有缺口但后三笔未成第二特征底分型）上，
后三笔自身均可经 `segmentOfPens` 构造出合法的反向 `Segment`，但主配置 `segmentBreak .main` 返回 `none` 且 `segmentTrace .main` 仅得 1 条开放段。
  替换：主配置下「后三笔可单独成段不足以触发前段破坏」的反例见证：在两组手给整数顶点表 `[0, 4, 1, 5, 2, 4, 3]` 与 `[0, 2, 1, 6, 4, 5, 3]`（均向上起笔）生成的笔列上，后三笔 `drop 3` 均满足 `(segmentOfPens 3 none _).isSome = true`，但主配置 `segmentBreak .main .up (take 3) (drop 3) = none`，且 `segmentTrace .main _ 0` 映射 `(firstPen, endedBy)` 均为 `[(0, none)]`。

- 第 355 行 `fm33_witness_item5c_triple_overlap_and_drop_premise`（票面编号、过程叙述、未注明手给、表述宽于陈述且下标口径不一）
  原句：第 5c 项三笔重叠带前提正例与去前提反例见证：
1. 满足不破起点前提的三笔 `[1, 4, 2, 3]` 有公共交；
2. 去掉不破起点前提的共端双向几何三笔 `[10, 20, 0, 5]` 无公共交且 `segmentOfPens` 拒收；
3. 主干合法 7 笔向上线段 `[0, 10, 4, 12, 1, 3, 2, 15]` 通过 `segmentOfPens`，但其第 3 笔（`4 → 12`）与第 5 笔（`1 → 3`）闭区间不重叠。
  替换：笔层三笔重叠正反例见证（均由手给整数顶点表向上起笔构造）：`[1, 4, 2, 3]` 生成的三笔满足 `a.start.pivot.extreme ≤ b.stop.pivot.extreme` 且 `overlapsList a.range [b.range, c.range]`；`[10, 20, 0, 5]` 生成的三笔满足 `b.stop.pivot.extreme < a.start.pivot.extreme`、`¬ overlapsList a.range [b.range, c.range]` 且 `(segmentOfPens 0 none bad3).isNone = true`；`[0, 10, 4, 12, 1, 3, 2, 15]` 生成的笔列满足 `(segmentOfPens 0 none seg7).isSome = true`，且零基下标 `2` 与 `4` 的两笔区间不重叠（`¬ overlaps`）。

- 第 376 行 `section-doc`（票面编号）
  原句：## 六、第 6 项：最高点与最低点严格不在端点的已确认线段见证
  替换：## 六、最高点与最低点严格不在端点的已确认线段见证

- 第 378 行 `fm33_witness_item6_confirmed_internal_extrema`（票面编号、未注明手给、缺起点且含陈述外笔数）
  原句：第 6 项具体见证：在 16 笔链 `pensFromVertsInt .down confirmedInternalExtVerts` 上，
主配置 `.main` 输出的已确认向上段（下标 1）端价为 `4 → 11`、实际高点为 `12 > 11`，
已确认向下段（下标 2）端价为 `11 → 2`、实际低点为 `1 < 2`。
  替换：极值严格不在端点的已确认线段具体见证：在手给顶点表 `confirmedInternalExtVerts`（向下起笔）生成的笔列 `ps` 上，主配置 `segmentTrace .main ps 0` 的零基下标 `1` 为已确认向上段（`endedBy = some .noGap`，端价 `4` 到 `11`，`range.hi = 12`，严格大于两端价），零基下标 `2` 为已确认向下段（`endedBy = some .noGap`，端价 `11` 到 `2`，`range.lo = 1`，严格小于两端价）。

- 第 395 行 `section-doc`（票面编号）
  原句：## 七、第 7 项：一般历史延拓撤销已确认段、全相邻成笔延迟 0 失败与非主改写见证
  替换：## 七、一般历史延拓撤销已确认段、全相邻成笔延迟 0 失败与非主改写见证

- 第 397 行 `compactConfirmedRaw27`（未注明手给且含定义体外性质断言）
  原句：紧凑 6 笔已确认向上段无包含点价序列（步长 4，27 根 K 线，取值落在 `[4, 20]`）：
前 6 笔顶点为 `4 → 16 → 8 → 20 → 12 → 16 → 8`，满足全相邻成笔（老笔规则）。
  替换：手给的 27 项整数点价序列（取值落在 `[4, 20]`，局部极值依次为 `4, 16, 8, 20, 12, 16, 8`），供延迟撤销与全相邻成笔延迟对照见证使用。

- 第 402 行 `compactEraseFull30`（未注明手给且含定义体外性质断言）
  原句：在 `compactConfirmedRaw27` 末尾接上 3 根全局极值 `[24, 0, 4]` 得到的 30 根无包含点价序列：
新顶 `24 > 20` 与新底 `0 < 4` 相距 1 步，触发 `parsePens` 清空全列笔表，撤销前缀上早已确认的线段。
  替换：在手给序列 `compactConfirmedRaw27` 末尾追加 `[24, 0, 4]` 得到的 30 项整数点价序列。

- 第 407 行 `fm33_witness_item7_confirmed_seg_erased`（票面编号、误列未测规则、未注明手给、表述宽于陈述且未区分配置范围）
  原句：第 7 项一般历史延拓撤销已确认段单点见证：
在无包含序列 `compactEraseFull30`（30 根）与其 27 根前缀（确认笔终点中心位于下标 25）上：
1. 在 `oldPenRule`、`newPenRule`、`sixBarPenRule` 与 `disjointFractalPenRule oldPenRule`、
   两种破平策略、两种初始包含策略以及全部四种线段配置下，前缀已产出已确认线段（`endedBy = some .noGap`），
   而整列上 `parsePens = []`、`segmentTrace = []`；
2. 合并列与原始列各读数（`fm33MergedConfirmedAtClock`、`fm33MergedConfirmedCountUpToClock`、
   `fm33MergedConfirmedNth`、`fm33MergedConfirmedCount`、`fm33RawConfirmedAtClockEnd`、
   `fm33RawConfirmedCountUpToClockEnd`、`fm33RawBaseSegAt`）均在前缀上非空或大于 0，在整列上归零或变为 `none`。
  替换：一般历史延拓撤销已确认段的单点见证：在手给序列 `compactEraseFull30` 构造的 `mFull`（满足 `IsInclusionFree` 且长 `30`）与 `rFull` 上，对手给笔规则表 `[oldPenRule, newPenRule, disjointFractalPenRule oldPenRule]` 与两种破平策略（起点 `0`）：合并列主配置读数 `fm33MergedConfirmedAtClock` 与 `fm33MergedConfirmedCountUpToClock` 在 `mFull.take 27`（下标 `25`）上分别非空与等于 `1`、在整列 `mFull` 上分别为空与等于 `0`；合并列通用配置读数 `fm33MergedConfirmedNth`（序号 `0`）与 `fm33MergedConfirmedCount`（下标 `25`）在全部四种配置 `allCfgs` 下前缀分别为 `some` 与 `1`、整列分别为 `none` 与 `0`；在两种初始包含策略下，原始列主配置读数 `fm33RawConfirmedAtClockEnd` 与 `fm33RawConfirmedCountUpToClockEnd` 在 `rFull.take 27`（下标 `25`）上分别非空与等于 `1`、在整列 `rFull` 上分别为空与等于 `0`，`fm33RawBaseSegAt`（序号 `0`）在全部四种配置 `allCfgs` 下前缀为 `some`、整列为 `none`。

- 第 443 行 `fm33_witness_item7_allAdj_delay_zero_counterexample`（票面编号、未注明手给、缺配置参数且表述略宽于陈述）
  原句：第 7 项全相邻成笔子类前提可满足性与「再少一步不行」（延迟 0 失败、延迟 1 相等）见证：
在 `compactConfirmedRaw27`（27 根无包含点价列）上，向末尾再补 1 根 `10` 得 `raw28`（确保去末项后 27 根仍保留第 6 笔右翼）：
1. `mkMergedPtsInt compactConfirmedRaw27` 满足 `fm32AllAdjValid oldPenRule`；
   在合并下标 `i = 25`（确认笔终点中心）处，`take 26`（`k = 0`）上 `fm33MergedConfirmedAtClock` 为空、计数为 `0`，
   而 `take 27`（`k = 1`）与整列均为非空且计数为 `1`；
2. `mkRawPtsInt (compactConfirmedRaw27 ++ [10])` 满足 `fm32RawSettledAllAdjValid ⟨.up⟩ oldPenRule`；
   在原始下标 `i = 26`（确认笔终点右翼来源末端）处，`take 27`（`k = 0`）上 `fm33RawSettledConfirmedAtRightEnd` 为空、计数为 `0`，
   而 `take 28`（`k = 1`）与整列均为非空且计数为 `1`。
  替换：全相邻成笔子类前提可满足性与延迟 0 失败、延迟 1 相等的单点见证（主配置、`oldPenRule`、`.preferEarlier`、起点 `0`）：手给序列 `compactConfirmedRaw27` 构造的 `mFull` 满足 `fm32AllAdjValid oldPenRule mFull` 且 `25 + 1 < mFull.length`，在合并下标 `25` 处，`mFull.take 26` 上 `fm33MergedConfirmedAtClock` 为空、`fm33MergedConfirmedCountUpToClock` 为 `0`，`mFull` 上非空且计数为 `1`，且 `mFull.take 27` 与 `mFull` 的 `fm33MergedConfirmedAtClock` 相等；手给序列 `compactConfirmedRaw27 ++ [10]` 构造的 `rFull` 满足 `fm32RawSettledAllAdjValid ⟨.up⟩ oldPenRule rFull` 且 `26 + 1 < rFull.length`，在原始下标 `26` 处，`rFull.take 27` 上 `fm33RawSettledConfirmedAtRightEnd` 为空、`fm33RawSettledConfirmedCountUpToRightEnd` 为 `0`，`rFull` 上非空且计数为 `1`，且 `rFull.take 28` 与 `rFull` 的 `fm33RawSettledConfirmedAtRightEnd` 相等。

- 第 472 行 `fm33_witness_item7_pen_level_and_nonmain_rewrite`（票面编号、未注明手给且表述宽于陈述）
  原句：第 7 项笔列级对照见证：
1. 在合法笔链 `pensFromVertsInt .up [1, 4, 2, 5, 3, 4, 2, 5, 1]`（8 笔）上，主配置累积确认笔全局下标 `i = 5` 处满足延迟 0：
   `take 6` 与整列上 `fm33PenConfirmedAtClock 0 _ 5` 及 `fm33PenConfirmedCountUpToClock 0 _ 5` 均相等且非空；
2. 而在非主配置 `⟨.anyThreePens, .eachTurningPoint⟩` 下，合法笔链 `[0, 3, 2, 6, 4, 5, 2, 6, 1, 3, 0, 6, 2, 4, 3]`
   在前 10 笔已确认 `(0, 7, some .noGap)`，延拓至 14 笔后被改写为 `[(0, 3, some .secondFractal), (3, 10, some .noGap)]`。
  替换：笔列级主配置延迟 0 与非主配置改写对照见证（起点 `0`）：在手给整数顶点表 `[1, 4, 2, 5, 3, 4, 2, 5, 1]`（向上起笔）生成的笔列 `ps` 上，主配置读数 `fm33PenConfirmedAtClock 0 _ 5` 在 `ps.take 6` 与 `ps` 上相等且非空，`fm33PenConfirmedCountUpToClock 0 _ 5` 在两者上均等于 `1`；在手给整数顶点表 `[0, 3, 2, 6, 4, 5, 2, 6, 1, 3, 0, 6, 2, 4, 3]`（向上起笔）生成的笔列 `rw` 上，非主配置 `⟨.anyThreePens, .eachTurningPoint⟩` 的已确认段 `(firstPen, firstPen + 3 + more.length, endedBy)` 在 `rw.take 10` 上为 `[(0, 7, some .noGap)]`，在整列 `rw` 上变为 `[(0, 3, some .secondFractal), (3, 10, some .noGap)]`。

- 第 492 行 `section-doc`（过程叙述）
  原句：## 八、反例先行核验补充见证
  替换：## 八、补充反例与对照见证

- 第 497 行 `cex_5b_nonmain_last_confirmed`（票面编号、过程叙述、漏写第二组非主配置且对现行定理指向过期）
  原句：第 5b 项非主陈述的反例：在 `zeroLenPens` 上，配置 `⟨.anyThreePens, .eachTurningPoint⟩`
输出的末段已确认（`endedBy.isSome = true`），却没有后继段，故草稿
`fm33_segmentTrace_nonmain_confirmed_iff_has_successor` 的正向在末段下标处不成立。
主配置在同一输入上末段未确认。
  替换：去严格正宽前提时的非主配置反例：手给含零长笔的笔列 `zeroLenPens` 满足共端链与双向几何，在起点 `0` 处，`⟨.anyThreePens, .eachTurningPoint⟩` 与 `⟨.anyThreePens, .extremeVertex⟩` 两种非主配置输出的末段均满足 `endedBy.isSome = true`（末段无后继段），说明 `fm33_segmentTrace_nonmain_confirmed_iff_has_successor` 的严格正宽前提不可省去；主配置 `.main` 在同一输入上的 `getLast?.map (·.endedBy.isSome)` 不等于 `some true`。

- 第 516 行 `latticeVerts`（缺参数 `j` 说明）
  原句：手给的有限格（价位 `0..7`）第二种情况未决顶点表：前段 `0 → 2 → 1 → 7`，
后侧 `7 → 3 → 7 → 1` 起每四笔重复 `5 → 3 → 7 → 1`。
  替换：手给的有限格（价位 `0..7`）整数顶点表：`[0, 2, 1, 7, 3]` 后接 `j` 次 `[7, 1, 5, 3]` 再接末尾 `[7, 1]`。

- 第 521 行 `cex_item3_lattice_pending_stack_grows`（未注明手给、表述宽于陈述且含陈述外数值）
  原句：有限格上第二种情况未决而第二特征标准栈不受 `2M - 1` 约束的实例（`j = 1, 4, 8`）：
全部笔端价落在 `[0, 7]`、分界有特征缺口、后侧无笔越过 `tip = 7`、四种配置 `segmentBreak` 均为 `none`，
第二特征标准栈长度依次为 3、9、17（`M = 7` 时 `2M - 1 = 13`）。栈内含底分型，首特征列始终未成转折。
  替换：有限格价位 `[0, 7]` 上第二种情况未决而第二特征标准栈增长的实例（`j = 1, 4, 8`）：在手给顶点表 `latticeVerts j`（向上起笔）生成的笔列按前 `3` 笔与余列切分后，全部笔区间满足 `0 ≤ p.range.lo ∧ p.range.hi ≤ 7`，`before` 的 `.up` 方向标准特征末项 `l` 与后侧首笔 `f` 有特征缺口，`rest` 中无笔沿 `.up` 越过 `f.start.pivot.extreme`，全部四种配置 `allCfgs` 上 `segmentBreak cfg .up before after = none`，且 `(fm33Case2SecondStack .up after).length` 依次等于 `3`、`9`、`17`。

- 第 540 行 `cex_item7_ordinal_and_count_artifacts`（票面编号、未注明手给且缺配置与参数说明）
  原句：第 7 项序号与总数读数在 `k = 0` 处的平凡否证：在 `compactConfirmedRaw27`（无删撤）上，
`take 1` 时读数为 0 或 `none`，整列为 1 或 `some`，仅凭「读数起初不存在、计数只增」即违反延迟 0。
  替换：序号与总数读数在 `i = 0`、`k = 0` 处前缀与整列不等的单点实例（主配置 `.main`、`oldPenRule`、`.preferEarlier`、起点 `0`）：在手给序列 `compactConfirmedRaw27` 构造的合并列 `m` 与原始列 `rw` 上，`fm33MergedConfirmedCount` 在 `m.take (0 + 0 + 1)` 上为 `0`、整列为 `1`，`fm33MergedConfirmedNth` 在 `m.take (0 + 0 + 1)` 上为 `none`、整列为 `some`，`fm33RawBaseSegAt`（初始包含策略 `⟨.up⟩`）在 `rw.take (0 + 0 + 1)` 上为 `none`、整列为 `some`。

- 第 553 行 `latencyVerts`（对象类型误写为笔链且含定义体外性质断言）
  原句：手给的严格合法笔链：向上段 `0 → 2 → 1 → 4` 后，无缺口候选 `4 → 2` 在 `2 ↔ 4` 之间并列往返 `j` 轮，
最后 `4 → 1` 跌破 `base = 2` 才确认。
  替换：手给的整数顶点表：`[0, 2, 1, 4]` 后接 `j` 次 `[2, 4]` 再接 `[2, 4, 1]`。

- 第 557 行 `cex_item7_end_indexed_latency`（过程叙述、未注明手给、表述宽于陈述且含陈述外数值）
  原句：以段终点笔下标为轴的已确认读数（建议追加的 `fm33PenConfirmedEndingAt`）在合法笔链上的确认等待：
终点下标为 3 的首段，在 `j = 0, 1, 3, 6` 时分别直到前缀长 6、8、12、18 才出现；累积确认时钟依次为 5、7、11、17。
  替换：主配置（起点 `0`）下按已确认段半开右端笔下标（`firstPen + 3 + more.length = 3`）计数读数在手给顶点表 `latencyVerts j`（向上起笔、`j = 0, 1, 3, 6`）上的确认等待实例：每笔均严格正宽（`p.range.lo < p.range.hi`），内联过滤计数 `readEnd` 在 `ps.take (ps.length - 1)` 上为 `0`、在整列 `ps` 上为 `1`，且 `(fm33ConfirmedWithClock ps 0).map Prod.snd = [ps.length - 1]`。

- 第 570 行 `cex_item4a_other_start_pairs`（票面编号、未注明手给、缺主配置且概括词偏宽）
  原句：第 4a 项周期族的补充读数：同一 8 周期波上，同向起点差 4 的一对（`0` 与 `4`）在切点 15 相遇并此后重合，
差 2 或 6 的一对（`0` 与 `2`、`0` 与 `6`）从不相遇。
  替换：主配置 `.main` 下手给 `8` 周期顶点表 `(List.replicate 8 [0, 1, 0, 2, 1, 2]).flatten ++ [0]`（向上起笔）的起点切点对照实例：记 `cuts st` 为起点 `st` 已确认段的半开右端笔下标列表，则 `cuts 0` 与 `cuts 4` 均含 `15` 且过滤 `· ≥ 15` 后相等，而 `cuts 0` 中的每一项均不在 `cuts 2` 与 `cuts 6` 中。

## `formal_math/Chan/Proofs/SegmentBasicsMain.lean`（核 1 条，改 0 处）

无

## `formal_math/ChanTest/SegmentBasicsMainRefutation.lean`（核 2 条，改 1 处）

- 第 14 行 `refute_fm33_segmentTrace_main_confirmed_iff_has_successor`（缺被否证全称陈述的前提与切片相接条件，且将证明内见证写成陈述内容）
  原句：在整数价格上，不带严格正宽前提时，主配置下「线段被确认破坏当且仅当存在反向后继段」不成立：
手给笔列 `cand5b` 满足共端链与双向几何，`segmentTrace .main cand5b 0` 只有一段且已被确认破坏，却没有后继段。
  替换：在整数价格上，仅凭共端链与双向几何而不带严格正宽前提时，主配置下「`segmentTrace .main pens start` 中任意第 `j` 段 `s` 被确认破坏（`s.endedBy.isSome = true`）当且仅当存在第 `j + 1` 段 `s2` 满足原笔切片首尾相接（`s.firstPen + 3 + s.more.length = s2.firstPen`）且方向相反（`s.a.dir ≠ s2.a.dir`）」不成立（证明中以手给笔列 `cand5b` 在起点 `0` 处给出反例）。

## 观察

1. 冻结的主配置无正宽版陈述（主配置无 `hpos` 版「破坏当且仅当有后继段」）在 `SegmentBasics.lean` 与 `SegmentBasicsWitnesses.lean` 正文及文档串中均无残留引用；`SegmentBasics.lean` 模块头第 25 行与节标题第 1920 行原写「破坏与后继线段充要关系」未标明「非主配置」，已在替换清单中收窄并在模块头补充指向 `Chan.Proofs.SegmentBasicsMain` 与 `ChanTest.SegmentBasicsMainRefutation`。
2. 见证名与实际所证范围有两处需要靠文档串补清（名字属冻结内容，不作改名建议）：其一，`fm33_witness_item3_raw_pens_unbounded_with_inclusion` 名字含 `unbounded`，但定理只在 `k = 2, 4, 6` 三个有限值上核验；其二，`cex_5b_nonmain_last_confirmed` 原针对不带 `hpos` 的旧版陈述，在现行 `SegmentBasics.lean` 已加 `hpos` 后实际承担「`anyThreePens` 两种非主配置不可去掉严格正宽前提」的必要性反例作用（且未涵盖第三种非主配置 `⟨.thirdPenBreaksFirst, .extremeVertex⟩`）。
3. `SegmentBasicsWitnesses.lean` 中 `interpLegInt`、`polyBarsInt` 与 `wingedBarsInt` 三个公共辅助定义在本文件及 `SegmentBasicsMainRefutation.lean` 中均未被任何定理引用，属于未使用的辅助函数；本轮按规则只修订其文档串使其如实反映定义体，未建议删改代码。
4. `Fm33MainSuppFrozen.lean`（入库为 `formal_math/Chan/Proofs/SegmentBasicsMain.lean`）与 `Fm33MainRefutation.lean`（入库为 `formal_math/ChanTest/SegmentBasicsMainRefutation.lean`）均未写 `/-!` 模块头说明，两处现有文档串本身不含票号、过程叙述、破折号、表情符号或缠论引文；其中 `SegmentBasicsMain.lean` 的唯一文档串与陈述完全吻合，无须改动。
5. 四份文件的全部文档串、节标题、模块头及行内注释中均未检出新写的「课号:行号」引文、缠论原文摘引、中文破折号或装饰性表情符号。`SegmentBasics.lean` 内 26 条 `--` 行内注释均为证明步骤说明（位于 `by` 块内），不含需要清理的文档性断言。
