# FM-32 文字预审替换清单

共核 127 条文档串与注释，须改 85 处

## `formal_math/Chan/Proofs/PenBasics.lean`（核 74 条，改 41 处）

- 第 23 行 `fm32HasFourOrdered`（充分条件表述不清晰）
  原句：价格类型中存在四个严格递增的值，用于构造满足分型区间不相交条件的笔见证。
  替换：价格类型中存在四个严格递增的值，在本文件中作为充分前提用于构造单根合并 K 线不可判定笔终点的见证（非必要条件）。

- 第 27 行 `fm32HasSixOrdered`（充分条件表述不清晰／术语未绑定读数）
  原句：价格类型中存在六个严格递增的值，用于构造任意规则下跨任意步数抹除已成笔的见证。
  替换：价格类型中存在六个严格递增的值，在本文件中作为充分前提用于构造任意笔规则下撤销去掉末一笔后已存在笔的见证（非必要条件）。

- 第 31 行 `fm32AllAdjValid`（未说明约束整条历史）
  原句：合并 K 线历史的全相邻成笔条件：整列无包含，且扫描得到的局部分型相邻两两满足 `ValidPenPair`。
  替换：合并 K 线历史的全相邻成笔条件：整列 `h` 满足 `IsInclusionFree h`，且 `scanLocalFractals h` 中相邻局部分型两两满足 `ValidPenPair r h`；该条件约束整条历史（事后已知整列无包含且无噪声分型），并非在线可判定条件。

- 第 35 行 `fm32RawAllAdjValid`（未说明约束整条历史）
  原句：原始 K 线历史经归并后的全相邻成笔条件：归并结果的局部分型相邻两两满足 `ValidPenPair`。
  替换：原始 K 线历史经 `klineNormalize policy h` 归并后的全相邻成笔条件：`scanLocalFractals (klineNormalize policy h)` 中相邻局部分型两两满足 `ValidPenPair r (klineNormalize policy h)`；该条件约束整条历史（事后已知整列归并后无噪声分型），并非在线可判定条件。

- 第 39 行 `fm32RawSettledAllAdjValid`（定义体描述不完整／未说明约束整条历史）
  原句：原始 K 线历史经归并并去掉末项后的全相邻成笔条件。
  替换：原始 K 线历史经 `klineNormalize policy h` 归并并去掉末项（`.dropLast`）后的全相邻成笔条件：`scanLocalFractals (klineNormalize policy h).dropLast` 中相邻局部分型两两满足 `ValidPenPair r (klineNormalize policy h).dropLast`；该条件约束整条历史（事后已知整列归并去末项后无噪声分型），并非在线可判定条件。

- 第 112 行 `fm32MergedHasPivotAt`（术语与返回值不完整）
  原句：合并 K 线历史上合并下标 `i` 是否为保留笔端点（`penPivots` 的中心）。
  替换：合并 K 线历史上 `penPivots r h tie` 中是否存在中心合并下标恰为 `i` 的保留分型（单个保留分型未成笔时亦返回 `true`），无匹配返回 `false`。

- 第 129 行 `fm32RawHasPivotAtEnd`（术语与返回值不完整）
  原句：原始 K 线历史经归并后，是否存在中心合并项的原始来源末端恰为 `i` 的保留笔端点。
  替换：原始 K 线历史经 `klineNormalize policy h` 归并后，`penPivots r (klineNormalize policy h) tie` 中是否存在中心合并项原始来源末端（`middle.source.last`）恰为 `i` 的保留分型（单个保留分型未成笔时亦返回 `true`），无匹配返回 `false`。

- 第 136 行 `section-doc`（含票面编号）
  原句：## 私有辅助引理：第 4、5 项
  替换：## 私有辅助引理：原始来源跨度与笔长度下界

- 第 261 行 `section-doc`（含票面编号）
  原句：## 第 4 项：分型边沿规则的必要性边界
  替换：## 分型边沿规则的必要性边界

- 第 263 行 `fm32_disjoint_validPenPair_crosses_fractalEdge`（宽于陈述／误写及自身）
  原句：当笔规则开启 `requireDisjointFractal = true` 且 `ValidPenPair r bars a b` 成立时，
两端的极值价格严格越过对方及自身的分型边沿：底到顶满足 `fractalEdge a < b.extreme` 且 `a.extreme < fractalEdge b`，
顶到底满足 `b.extreme < fractalEdge a` 且 `fractalEdge b < a.extreme`。
  替换：当笔规则满足 `r.requireDisjointFractal = true` 且 `ValidPenPair r bars a b` 成立时，两端的极值价格各自严格越过对方的分型边沿：底到顶（`a.kind = .bottom`）时有 `fractalEdge a < b.extreme` 且 `a.extreme < fractalEdge b`，顶到底（`a.kind = .top`）时有 `b.extreme < fractalEdge a` 且 `fractalEdge b < a.extreme`。

- 第 289 行 `fm32_validPenPair_crosses_right_wing`（宽于陈述／误写左翼不受约束）
  原句：不要求 `requireDisjointFractal = true`，只要 `a ∈ scanLocalFractals bars` 且 `ValidPenPair r bars a b`，
终点极值必严格越过起点中心对应侧边界且不弱于起点右翼对应侧边界（左翼不受约束）。
  替换：对任意笔规则 `r`（不要求 `r.requireDisjointFractal = true`），若 `a ∈ scanLocalFractals bars` 且 `ValidPenPair r bars a b`，则底出发（`a.kind = .bottom`）时有 `a.middle.range.hi < b.extreme` 且 `a.right.range.hi ≤ b.extreme`，顶出发（`a.kind = .top`）时有 `b.extreme < a.middle.range.lo` 且 `b.extreme ≤ a.right.range.lo`。

- 第 334 行 `section-doc`（含票面编号）
  原句：## 第 5 项：三条笔规则的单向包含与最小长度下界
  替换：## 三条笔规则的单向包含与最小长度下界

- 第 423 行 `section-doc`（含票面编号）
  原句：## 私有辅助引理：点价构造、扫描定位与第 6 项
  替换：## 私有辅助引理：点价构造、扫描定位与单根不可判定构造

- 第 808 行 `section-doc`（含票面编号／对象表述偏泛）
  原句：## 第 6 项：单根 K 线不可判定笔端点
  替换：## 单根 K 线不可判定保留分型与笔终点

- 第 1306 行 `section-doc`（含票面编号）
  原句：## 私有辅助引理：全相邻成笔子类（第 2 项正向与第 7 项第二组）
  替换：## 私有辅助引理：全相邻成笔子类上的前缀稳定性与延迟 1

- 第 2028 行 `section-doc`（含票面编号）
  原句：## 第 2 项（正向）：全相邻成笔子类上的前缀稳定性
  替换：## 全相邻成笔子类上的前缀稳定性

- 第 2030 行 `fm32_merged_allAdj_append_prefix`（全相邻成笔前提未写明事后条件）
  原句：若合并 K 线延拓整列满足 `fm32AllAdjValid r (xs ++ ys)`，则原历史的保留端点列与笔表
分别是延拓后保留端点列与笔表的前缀。
  替换：对任意笔规则 `r` 与破平策略 `tie`，若延拓后的合并 K 线整列 `xs ++ ys` 满足 `fm32AllAdjValid r (xs ++ ys)`（事后已知整列无包含且相邻局部分型两两成笔、无噪声分型），则 `penPivots r xs tie` 与 `parsePens r xs tie` 分别是 `penPivots r (xs ++ ys) tie` 与 `parsePens r (xs ++ ys) tie` 的前缀。

- 第 2050 行 `fm32_raw_allAdj_dropLast_append_prefix`（全相邻成笔前提未写明事后条件）
  原句：若原始 K 线延拓整列归并后满足 `fm32RawAllAdjValid policy r (xs ++ ys)`，
则原历史归并解析后去掉末一笔所得的笔表是延拓后笔表的前缀。
  替换：对任意初始包含策略 `policy`、笔规则 `r` 与破平策略 `tie`，若延拓后的原始 K 线整列 `xs ++ ys` 满足 `fm32RawAllAdjValid policy r (xs ++ ys)`（事后已知整列归并后相邻局部分型两两成笔、无噪声分型），则 `(parsePens r (klineNormalize policy xs) tie).dropLast` 是 `parsePens r (klineNormalize policy (xs ++ ys)) tie` 的前缀。

- 第 2104 行 `fm32_raw_settled_allAdj_append_prefix`（全相邻成笔前提未写明事后条件）
  原句：若原始 K 线延拓整列归并并去掉末项后满足 `fm32RawSettledAllAdjValid policy r (xs ++ ys)`，
则原历史归并去末项后解析出的笔表是延拓后对应笔表的前缀。
  替换：对任意初始包含策略 `policy`、笔规则 `r` 与破平策略 `tie`，若延拓后的原始 K 线整列 `xs ++ ys` 满足 `fm32RawSettledAllAdjValid policy r (xs ++ ys)`（事后已知整列归并去末项后相邻局部分型两两成笔、无噪声分型），则 `parsePens r (klineNormalize policy xs).dropLast tie` 是 `parsePens r (klineNormalize policy (xs ++ ys)).dropLast tie` 的前缀。

- 第 2122 行 `section-doc`（含票面编号）
  原句：## 第 7 项（第二组）：全相邻成笔子类上的有限确认延迟（延迟 1）
  替换：## 全相邻成笔子类上的确认延迟 1 与端窗边界

- 第 2124 行 `fm32_merged_allAdj_penEndingAt_causal_one`（全相邻成笔前提未写明事后条件）
  原句：在满足 `fm32AllAdjValid r h` 的合并 K 线历史上，只要存在下标 `i + 1`，
按终点中心下标 `i` 读取完整 `Pen` 的 `fm32MergedPenEndingAt` 在截到 `i + 1` 的前缀与全列上读数相同。
  替换：对任意笔规则 `r` 与破平策略 `tie`，若合并 K 线整列 `h` 满足 `fm32AllAdjValid r h`（事后已知整列无包含且无噪声分型）且 `i + 1 < h.length`，则按终点中心合并下标 `i` 读取首支笔的 `fm32MergedPenEndingAt r tie` 在前缀 `h.take (i + 1 + 1)` 与整列 `h` 上读数相同。

- 第 2144 行 `fm32_merged_allAdj_penCountUpTo_causal_one`（全相邻成笔前提未写明事后条件）
  原句：在满足 `fm32AllAdjValid r h` 的合并 K 线历史上，只要存在下标 `i + 1`，
终点中心不大于 `i` 的笔数 `fm32MergedPenCountUpTo` 在截到 `i + 1` 的前缀与全列上读数相同。
  替换：对任意笔规则 `r` 与破平策略 `tie`，若合并 K 线整列 `h` 满足 `fm32AllAdjValid r h`（事后已知整列无包含且无噪声分型）且 `i + 1 < h.length`，则统计终点中心合并下标不大于 `i` 的笔数 `fm32MergedPenCountUpTo r tie` 在前缀 `h.take (i + 1 + 1)` 与整列 `h` 上读数相同。

- 第 2165 行 `fm32_merged_allAdj_hasPivotAt_causal_one`（全相邻成笔前提未写明事后条件／术语不精确）
  原句：在满足 `fm32AllAdjValid r h` 的合并 K 线历史上，只要存在下标 `i + 1`，
下标 `i` 是否为笔端点的 `fm32MergedHasPivotAt` 在截到 `i + 1` 的前缀与全列上读数相同。
  替换：对任意笔规则 `r` 与破平策略 `tie`，若合并 K 线整列 `h` 满足 `fm32AllAdjValid r h`（事后已知整列无包含且无噪声分型）且 `i + 1 < h.length`，则判定合并下标 `i` 是否为 `penPivots` 保留分型中心的 `fm32MergedHasPivotAt r tie` 在前缀 `h.take (i + 1 + 1)` 与整列 `h` 上读数相同。

- 第 2186 行 `fm32_raw_allAdj_settledPenAtRightEnd_causal_one`（全相邻成笔前提未写明事后条件）
  原句：在满足 `fm32RawSettledAllAdjValid policy r h` 的原始 K 线历史上，只要存在原始下标 `i + 1`，
先归并去末项再解析并按终点右翼原始末端 `i` 读取完整 `Pen` 的 `fm32RawSettledPenAtRightEnd` 在截到 `i + 1` 的前缀与全历史上相同。
  替换：对任意初始包含策略 `policy`、笔规则 `r` 与破平策略 `tie`，若原始 K 线整列 `h` 满足 `fm32RawSettledAllAdjValid policy r h`（事后已知整列归并去末项后无噪声分型）且 `i + 1 < h.length`，则先归并去末项再解析并按终点右翼合并项原始来源末端 `i` 读取首支笔的 `fm32RawSettledPenAtRightEnd policy r tie` 在前缀 `h.take (i + 1 + 1)` 与整列 `h` 上读数相同。

- 第 2203 行 `fm32_raw_allAdj_penCountUpToEnd_causal_one`（全相邻成笔前提未写明事后条件）
  原句：在满足 `fm32RawAllAdjValid policy r h` 的原始 K 线历史上，只要存在原始下标 `i + 1`，
完整归并后统计终点中心原始末端不大于 `i` 的笔数 `fm32RawPenCountUpToEnd` 在截到 `i + 1` 的前缀与全历史上相同。
  替换：对任意初始包含策略 `policy`、笔规则 `r` 与破平策略 `tie`，若原始 K 线整列 `h` 满足 `fm32RawAllAdjValid policy r h`（事后已知整列归并后无噪声分型）且 `i + 1 < h.length`，则归并后统计终点中心合并项原始来源末端不大于 `i` 的笔数 `fm32RawPenCountUpToEnd policy r tie` 在前缀 `h.take (i + 1 + 1)` 与整列 `h` 上读数相同。

- 第 2300 行 `fm32_raw_allAdj_hasPivotAtEnd_causal_one`（全相邻成笔前提未写明事后条件／术语不精确）
  原句：在满足 `fm32RawAllAdjValid policy r h` 的原始 K 线历史上，只要存在原始下标 `i + 1`，
完整归并后按中心原始末端 `i` 读取是否为笔端点的 `fm32RawHasPivotAtEnd` 在截到 `i + 1` 的前缀与全历史上相同。
  替换：对任意初始包含策略 `policy`、笔规则 `r` 与破平策略 `tie`，若原始 K 线整列 `h` 满足 `fm32RawAllAdjValid policy r h`（事后已知整列归并后无噪声分型）且 `i + 1 < h.length`，则归并后判定是否存在中心合并项原始来源末端为 `i` 的 `penPivots` 保留分型的 `fm32RawHasPivotAtEnd policy r tie` 在前缀 `h.take (i + 1 + 1)` 与整列 `h` 上读数相同。

- 第 2323 行 `fm32_merged_allAdj_penAt_end_window`（全相邻成笔前提未写明事后条件／宽于陈述）
  原句：在满足 `fm32AllAdjValid r h` 的合并 K 线历史上，若第 `j` 笔为 `some q`，
则终点中心后一根在历史内，截到终点中心时尚未产出第 `j` 笔，再多一根后即固定为 `some q`。
  替换：对任意笔规则 `r` 与破平策略 `tie`，若合并 K 线整列 `h` 满足 `fm32AllAdjValid r h`（事后已知整列无包含且无噪声分型）且 `fm32MergedPenAt r tie h j = some q`，则 `q.stop.pivot.center + 1 < h.length`，在 `h.take (q.stop.pivot.center + 1)` 上第 `j` 笔为 `none`，在 `h.take (q.stop.pivot.center + 2)` 上第 `j` 笔为 `some q`。

- 第 2387 行 `fm32_raw_settled_allAdj_penAt_end_window`（全相邻成笔前提未写明事后条件／宽于陈述）
  原句：在满足 `fm32RawSettledAllAdjValid policy r h` 的原始 K 线历史上，若先归并去末项再解析的第 `j` 笔为 `some q`，
记终点右翼的原始来源末端为 `e`，则 `e + 1 < h.length`，截到 `e` 时第 `j` 笔为 `none`，截到 `e + 1` 时已固定为 `some q`。
  替换：对任意初始包含策略 `policy`、笔规则 `r` 与破平策略 `tie`，若原始 K 线整列 `h` 满足 `fm32RawSettledAllAdjValid policy r h`（事后已知整列归并去末项后无噪声分型）且 `(parsePens r (klineNormalize policy h).dropLast tie)[j]? = some q`，记终点右翼合并项原始来源末端 `e := q.stop.pivot.right.source.last`，则 `e + 1 < h.length`，在 `h.take (e + 1)` 上归并去末项后的第 `j` 笔为 `none`，在 `h.take (e + 2)` 上归并去末项后的第 `j` 笔为 `some q`。

- 第 2458 行 `section-doc`（含票面编号）
  原句：## 私有辅助引理：第 7 项强形式抹除见证族
  替换：## 私有辅助引理：强形式延迟后撤销见证族

- 第 3620 行 `section-doc`（含票面编号与过程叙述）
  原句：## 第 7 项（追加，核验工位建议、复核工位修订）：已报出且已去末的笔在至少 `k` 步延迟后被整体撤销（强形式）
  替换：## 去掉末一笔后已存在的笔在至少 `k` 步延迟后被撤销

- 第 3622 行 `fm32_merged_settled_pen_erased_after_delay`（读数未点名／含非陈述评述）
  原句：若价格类型存在六个严格递增的值，则对任意笔规则、破平策略与自然数 `k`，存在无包含合并 K 线历史 `h`、合并下标 `i` 与不小于 `k` 的延迟 `d`，
使下标 `i + d` 在历史内，截到 `i + d` 的前缀上去掉末一笔后已有终点中心为 `i` 的笔且 `i` 是保留端点，
而整列上 `i` 不再是保留端点、笔表为空：前缀上已有的读数在至少 `k` 步之后被延拓撤销，不是读数起初不存在或计数只增。
  替换：若价格类型存在六个严格递增的值，则对任意笔规则 `r`、破平策略 `tie` 与自然数 `k`，存在无包含合并 K 线历史 `h`、合并下标 `i` 与满足 `k ≤ d` 且 `i + d < h.length` 的延迟 `d`，使前缀 `h.take (i + d + 1)` 上 `(fm32MergedSettledPenEndingAt r tie (h.take (i + d + 1)) i).isSome` 与 `fm32MergedHasPivotAt r tie (h.take (i + d + 1)) i = true` 均成立，而整列 `h` 上 `fm32MergedHasPivotAt r tie h i = false` 且 `parsePens r h tie = []`。

- 第 3638 行 `fm32_raw_settled_pen_erased_after_delay`（读数未点名／指代不够明确）
  原句：若价格类型存在六个严格递增的值，则对任意初始包含策略、笔规则、破平策略与自然数 `k`，存在原始 K 线历史 `h`、原始下标 `i` 与不小于 `k` 的延迟 `d`，
使下标 `i + d` 在历史内，截到 `i + d` 的前缀归并解析并去掉末一笔后已有终点中心原始来源末端为 `i` 的笔且该处是保留端点，
而整列上该处不再是保留端点、归并解析的笔表为空。
  替换：若价格类型存在六个严格递增的值，则对任意初始包含策略 `policy`、笔规则 `r`、破平策略 `tie` 与自然数 `k`，存在原始 K 线历史 `h`、原始下标 `i` 与满足 `k ≤ d` 且 `i + d < h.length` 的延迟 `d`，使前缀 `h.take (i + d + 1)` 上 `(fm32RawSettledPenEndingAtEnd policy r tie (h.take (i + d + 1)) i).isSome` 与 `fm32RawHasPivotAtEnd policy r tie (h.take (i + d + 1)) i = true` 均成立，而整列 `h` 上 `fm32RawHasPivotAtEnd policy r tie h i = false` 且 `parsePens r (klineNormalize policy h) tie = []`。

- 第 3735 行 `section-doc`（含票面编号）
  原句：## 第 2 项（否定方向）：去掉末一笔不具前缀稳定性
  替换：## 去掉末一笔不具前缀稳定性

- 第 3776 行 `section-doc`（含票面编号／带前提写成无条件）
  原句：## 第 7 项（第一组）：无条件确认延迟无界（三类读数乘合并与原始两类历史）
  替换：## 一般历史上的确认延迟无界（以六价序链为充分前提）

- 第 3867 行 `fm32_merged_settledPenCountUpTo_unbounded`（下标轴与谓词表述偏简）
  原句：若价格类型存在六个严格递增的值，则对任意笔规则、破平策略与自然数 `k`，
合并列上去掉末一笔后统计终点中心不大于 `i` 的笔数 `fm32MergedSettledPenCountUpTo` 仍不满足延迟 `k`。
  替换：若价格类型存在六个严格递增的值，则对任意笔规则、破平策略与自然数 `k`，合并列上去掉末一笔后统计终点中心合并下标不大于 `i` 的笔数 `fm32MergedSettledPenCountUpTo` 不满足延迟 `k` 的 `DelayedCausal`。

- 第 3906 行 `fm32_raw_settledPenCountUpToEnd_unbounded`（下标定位表述不准确）
  原句：若价格类型存在六个严格递增的值，则对任意初始包含策略、笔规则、破平策略与自然数 `k`，
原始列上去掉末一笔后统计终点原始末端不大于 `i` 的笔数 `fm32RawSettledPenCountUpToEnd` 仍不满足延迟 `k`。
  替换：若价格类型存在六个严格递增的值，则对任意初始包含策略、笔规则、破平策略与自然数 `k`，原始列经归并解析并去掉末一笔后统计终点中心合并项原始来源末端不大于 `i` 的笔数 `fm32RawSettledPenCountUpToEnd` 不满足延迟 `k` 的 `DelayedCausal`。

- 第 3931 行 `fm32_merged_settledPenEndingAt_unbounded`（下标定位表述不完整）
  原句：若价格类型存在六个严格递增的值，则对任意笔规则、破平策略与自然数 `k`，
合并列上去掉末一笔后按终点合并下标 `i` 读取笔的 `fm32MergedSettledPenEndingAt` 不满足延迟 `k`。
  替换：若价格类型存在六个严格递增的值，则对任意笔规则、破平策略与自然数 `k`，合并列上去掉末一笔后按终点中心合并下标 `i` 读取首支笔的 `fm32MergedSettledPenEndingAt` 不满足延迟 `k` 的 `DelayedCausal`。

- 第 3945 行 `fm32_merged_settledPenStartingAt_unbounded`（下标定位表述不完整）
  原句：若价格类型存在六个严格递增的值，则对任意笔规则、破平策略与自然数 `k`，
合并列上去掉末一笔后按起点合并下标 `i` 读取笔的 `fm32MergedSettledPenStartingAt` 不满足延迟 `k`。
  替换：若价格类型存在六个严格递增的值，则对任意笔规则、破平策略与自然数 `k`，合并列上去掉末一笔后按起点中心合并下标 `i` 读取首支笔的 `fm32MergedSettledPenStartingAt` 不满足延迟 `k` 的 `DelayedCausal`。

- 第 3981 行 `fm32_merged_hasPivotAt_unbounded`（术语未绑定读数对象）
  原句：若价格类型存在六个严格递增的值，则对任意笔规则、破平策略与自然数 `k`，
合并列上按合并下标 `i` 读取是否为笔端点的 `fm32MergedHasPivotAt` 不满足延迟 `k`。
  替换：若价格类型存在六个严格递增的值，则对任意笔规则、破平策略与自然数 `k`，合并列上按合并下标 `i` 判定是否为 `penPivots` 保留分型中心的 `fm32MergedHasPivotAt` 不满足延迟 `k` 的 `DelayedCausal`。

- 第 3993 行 `fm32_raw_settledPenEndingAtEnd_unbounded`（下标定位与谓词表述偏简）
  原句：若价格类型存在六个严格递增的值，则对任意初始包含策略、笔规则、破平策略与自然数 `k`，
原始列上去掉末一笔后按终点中心原始来源末端 `i` 读取笔的 `fm32RawSettledPenEndingAtEnd` 不满足延迟 `k`。
  替换：若价格类型存在六个严格递增的值，则对任意初始包含策略、笔规则、破平策略与自然数 `k`，原始列经归并解析并去掉末一笔后按终点中心合并项原始来源末端 `i` 读取首支笔的 `fm32RawSettledPenEndingAtEnd` 不满足延迟 `k` 的 `DelayedCausal`。

- 第 4007 行 `fm32_raw_hasPivotAtEnd_unbounded`（术语未绑定读数对象）
  原句：若价格类型存在六个严格递增的值，则对任意初始包含策略、笔规则、破平策略与自然数 `k`，
原始列上按中心原始来源末端 `i` 读取是否为笔端点的 `fm32RawHasPivotAtEnd` 不满足延迟 `k`。
  替换：若价格类型存在六个严格递增的值，则对任意初始包含策略、笔规则、破平策略与自然数 `k`，原始列经归并后判定是否存在中心合并项原始来源末端为 `i` 的 `penPivots` 保留分型的 `fm32RawHasPivotAtEnd` 不满足延迟 `k` 的 `DelayedCausal`。

## `formal_math/ChanTest/PenBasicsWitnesses.lean`（核 53 条，改 44 处）

- 第 22 行 `mkMergedPoints`（与定义体输入类型不符）
  原句：将原始 K 线列按位置打包为单根合并 K 线列。
  替换：由自然数点价列构造零宽单根合并 K 线列，每项以从零起算的位置作为原始来源跨度与极值下标。

- 第 47 行 `section-doc`（含票面编号／术语未绑定读数）
  原句：## 第 2 项见证：已完成笔被延拓抹除、区间内改写与全相邻成笔前缀稳定
  替换：## 去掉末一笔后的笔表被延拓抹除、区间内改写与全相邻成笔前缀稳定见证

- 第 49 行 `waveUnit`（数值错误／六价实为四价／未注明手给）
  原句：六价循环单元 `[2, 1, 2, 3, 4, 3]`。
  替换：手给 6 根四价（取值 1 至 4）循环单元 `[2, 1, 2, 3, 4, 3]`。

- 第 52 行 `erasurePref25`（数值错误／六价实为四价／未注明手给）
  原句：25 根六价无包含前缀：在六种笔规则与两种破平下均至少产出 2 笔。
  替换：手给 25 根四价点价前缀（4 个 `waveUnit` 后接 `[2]`），用作延拓抹除见证的前缀输入。

- 第 56 行 `erasurePref23`（数值错误／六价实为四价／未注明手给与规则前提）
  原句：23 根六价无包含前缀：末尾创新高至 4，在线状态为向上延伸，在六种规则下仍至少产出 2 笔。
  替换：手给 23 根四价点价前缀（3 个 `waveUnit` 后接 `[2, 1, 2, 3, 4]`），用作延拓抹除见证的另一前缀输入。

- 第 60 行 `erasureFull28`（未注明手给／宽于定义体）
  原句：追加 3 根 `[5, 0, 1]` 构成 28 根无包含序列，抹除前缀的全部笔。
  替换：手给 28 根六价点价列，在 `erasurePref25` 后接 3 根 `[5, 0, 1]`（取值 0 至 5）。

- 第 63 行 `erasureFull26`（未注明手给／宽于定义体）
  原句：追加 3 根 `[5, 0, 1]` 到 23 根前缀构成 26 根无包含序列，同样抹除全部笔。
  替换：手给 26 根六价点价列，在 `erasurePref23` 后接 3 根 `[5, 0, 1]`（取值 0 至 5）。

- 第 66 行 `fm32_witness_dropLast_erased_all_rules`（宽于陈述／未注明手给）
  原句：核验六种笔规则、两种破平与两种初始包含策略下，25 根前缀（在线状态为向上构造）的 `dropLast` 非空且 28 根整列归零；
23 根前缀在线状态为向上延伸且 `dropLast` 非空，追加 3 根后整列同样归零。
  替换：在手给点价列 `erasurePref25` 与 `erasureFull28` 及 `erasurePref23` 与 `erasureFull26` 上：`mkMergedPoints erasureFull28` 与 `mkMergedPoints erasureFull26` 均无包含；在 `oldPenRule` 与 `.preferEarlier` 下，合并列 `mkMergedPoints erasurePref23` 与 `mkMergedPoints erasurePref25` 的 `penOnlineState` 分别为 `some ⟨.up, .extending⟩` 与 `some ⟨.up, .forming⟩`；在手给 `sixRules` 与 `bothTies` 下，两对合并列均满足前缀笔表的 `.dropLast` 非空而整列 `parsePens` 为空；在手给 `bothPolicies`、`sixRules` 与 `bothTies` 下，原始列 `erasurePref25` 与 `erasureFull28` 经 `klineNormalize` 后同样满足前缀笔表的 `.dropLast` 非空而整列 `parsePens` 为空。

- 第 85 行 `withinBoundsRaw`（未注明手给／宽于定义体）
  原句：18 根原始点价列：前 14 根合并项价格落在 `[0, 5]`，后续合并项价格全部落在 `[0, 4]` 内，
但老笔取早下前缀两笔 `[(2, 7), (7, 11)]` 的 `dropLast` 仍被改写为单笔 `[(2, 13)]`。
  替换：手给 18 根自然数点价列，用作区间内延拓改写 `dropLast` 见证的原始输入。

- 第 90 行 `fm32_witness_dropLast_rewritten_within_bounds`（具体判例写成一般规律／未注明手给）
  原句：延拓价格不突破前缀最高最低价时，`parsePens oldPenRule ... .preferEarlier` 的 `dropLast` 仍被改写。
  替换：在手给 18 根点价列 `withinBoundsRaw` 经 `klineNormalize ⟨.up⟩` 得到的合并列 `full` 上，前 14 根合并项 `pref` 的价格均落在 `[0, 5]`、剩余合并项 `tail` 的价格均落在 `[0, 4]`；在 `oldPenRule` 与 `.preferEarlier` 下，`pref` 解析出 2 笔（起终点中心为 `[(2, 7), (7, 11)]`），`full` 解析出 1 笔（`[(2, 13)]`），且 `pref` 笔表的 `dropLast` 不是 `full` 笔表的前缀。

- 第 105 行 `allAdjRaw18`（未注明手给／宽于定义体）
  原句：18 根三笔全相邻成笔序列，在六种笔规则下均满足 `fm32AllAdjValid`、`fm32RawAllAdjValid` 与
`fm32RawSettledAllAdjValid`。
  替换：手给 18 根自然数点价列，用作全相邻成笔子类前提可满足性与延迟 0 反例的输入。

- 第 110 行 `fm32_witness_allAdj_prefix_satisfiable`（宽于陈述／笔数范围过宽／未注明手给）
  原句：满足全相邻成笔前提的正例：六种规则与两种破平下，前 13 根（2 笔）均为整列 18 根（3 笔）的前缀，
同时核验 `fm32AllAdjValid`、`fm32RawAllAdjValid` 与 `fm32RawSettledAllAdjValid` 前提可满足。
  替换：在手给点价列 `allAdjRaw18`（18 根）及其前 13 根前缀上：对手给 `sixRules`、`bothPolicies` 与 `bothTies`，合并列满足 `fm32AllAdjValid`、原始列满足 `fm32RawAllAdjValid` 与 `fm32RawSettledAllAdjValid`，且合并列笔表、原始列归并解析后去掉末一笔的笔表、原始列归并去末项后解析的笔表均保持前缀关系；同时在 `oldPenRule` 与 `.preferEarlier` 下，合并列前 13 根产出 2 笔、整列 18 根产出 3 笔。

- 第 143 行 `section-doc`（含票面编号）
  原句：## 第 4 项见证：分型边沿规则的必要性边界与不充分性
  替换：## 分型边沿规则的必要性边界与不充分性见证

- 第 145 行 `edgeBypassRaw7`（未注明手给）
  原句：左翼高企的 7 根序列：底分型中心 1 的 `fractalEdge = 10`，顶分型中心 5 的 `extreme = 5 < 10`。
  替换：手给 7 根点价列 `[10, 0, 2, 3, 4, 5, 4]`：中心 1 处底分型的 `fractalEdge = 10`，中心 5 处顶分型的 `extreme = 5`（小于 10）。

- 第 148 行 `edgeBypassRaw8`（未注明手给）
  原句：左翼高企的 8 根序列：同上且满足 `sixBarPenRule` 原始跨度，顶极值 `6 < 10`。
  替换：手给 8 根点价列 `[10, 0, 2, 3, 4, 5, 6, 5]`：中心 1 处底分型的 `fractalEdge = 10`，中心 6 处顶分型的 `extreme = 6`（小于 10）。

- 第 151 行 `rightWingTightRaw`（未注明手给／宽于定义体）
  原句：证明右翼上界紧性的 7 根区间序列：`a.right.range.hi = 5 = b.extreme` 而 `fractalEdge a = 10`。
  替换：手给 7 根区间原始 K 线列，用于构造 `oldPenRule` 下 `a.right.range.hi = b.extreme = 5` 而 `fractalEdge a = 10` 的等号例。

- 第 155 行 `fm32_witness_fractalEdge_not_necessary_without_disjoint`（未注明手给与默认破平／指代不清）
  原句：未开启 `requireDisjointFractal` 时，越过 `fractalEdge` 甚至不是成笔的必要条件：
`oldPenRule`、`newPenRule` 在 7 根例上、`sixBarPenRule` 在 8 根例上均成笔，但终点极值严格低于起点 `fractalEdge`；
开启 `disjointFractalPenRule` 后两者均拒成笔；在 `rightWingTightRaw` 上 `a.right.range.hi = b.extreme` 给出右翼不等式的等号紧例；
同时在 `allAdjRaw18` 上核验 `fm32_disjoint_validPenPair_crosses_fractalEdge` 的正例前提可满足。
  替换：在手给输入上的具体见证（`parsePens` 取默认破平 `.preferEarlier`）：无包含合并列 `mkMergedPoints edgeBypassRaw7`（7 根，2 个局部分型 `(.bottom, 0, 10)` 与 `(.top, 5, 4)`）在 `oldPenRule` 与 `newPenRule` 下各成 1 笔、开启 `disjointFractalPenRule` 后均 0 笔；无包含合并列 `mkMergedPoints edgeBypassRaw8`（8 根，2 个局部分型 `(.bottom, 0, 10)` 与 `(.top, 6, 5)`）在 `sixBarPenRule` 下成 1 笔、开启 `disjointFractalPenRule` 后 0 笔；在 `klineNormalize ⟨.up⟩ rightWingTightRaw` 上首尾分型满足 `ValidPenPair oldPenRule`、`a.right.range.hi = b.extreme` 且 `b.extreme < fractalEdge a`；在 `mkMergedPoints allAdjRaw18` 上前两分型满足 `ValidPenPair (disjointFractalPenRule oldPenRule)` 且 `fractalEdge a < b.extreme`、`a.extreme < fractalEdge b`。

- 第 192 行 `standAboveMonotone`（未注明手给）
  原句：底分型 `[2, 0, 1]`（`fractalEdge = 2`）之后三根严格站住边沿之上 `[3, 4, 5]` 却一直单调上升未出顶分型。
  替换：手给 6 根点价列 `[2, 0, 1, 3, 4, 5]`：前 3 根构成底分型（`extreme = 0`，`fractalEdge = 2`），后 3 根严格高于 2 且单调上升。

- 第 195 行 `standAboveThenBreak`（数值错误／语句不通／未注明手给）
  原句：底分型 `[2, 0, 1]`（`fractalEdge = 2`）之后先严格站住边沿之上（`3 > 2`），随后直接破底（`0` 下破前须用 `Nat` 改取底 `1`、破底 `0`）。
  替换：手给 6 根点价列 `[3, 1, 2, 4, 0, 1]`：前 3 根构成底分型（`extreme = 1`，`fractalEdge = 3`），下标 3 处取值 `4 > 3`，下标 4 处取值 `0 < 1`。

- 第 198 行 `fm32_witness_fractalEdge_not_sufficient`（具体判例写成一般规律／未注明手给与默认破平）
  原句：严格站住分型边沿之上不构成成笔的充分条件：无论持续单调上升还是站上后回落破底，
在全部六种笔规则下均输出 0 笔。
  替换：在手给无包含合并列 `mkMergedPoints standAboveMonotone`（首分型为底 `0`、边沿 `2`，下标 3 起均满足 `2 < lo`）与 `mkMergedPoints standAboveThenBreak`（首分型为底 `1`、边沿 `3`，下标 3 满足 `3 < lo`、下标 4 满足 `lo < 1`）上，对手给 `sixRules` 与默认破平 `.preferEarlier`，`parsePens` 均为空，以此见证仅站上底分型 `fractalEdge` 不足以成笔。

- 第 215 行 `section-doc`（含票面编号／概括词最小超出本节证明）
  原句：## 第 5 项见证：三条笔规则两两分离与最小例
  替换：## 三条笔规则两两分离、非单调性与长度边界见证

- 第 217 行 `sepNewOnlyRaw7`（未注明手给／宽于定义体）
  原句：7 根原始序列（归并为 6 根）：新笔 1 笔，老笔与六单位均 0 笔；也是老笔与新笔分离的最小例。
  替换：手给 7 根原始点价列 `[2, 0, 2, 2, 3, 5, 4]`，用作新笔成 1 笔而老笔与六单位均为 0 笔的分离输入。

- 第 220 行 `sepOldNewNotSixRaw7`（未注明手给）
  原句：7 根原始无包含序列（归并为 7 根）：老笔与新笔均 1 笔，六单位 0 笔。
  替换：手给 7 根原始点价列 `[2, 0, 1, 2, 3, 4, 3]`，用作老笔与新笔各成 1 笔而六单位为 0 笔的分离输入。

- 第 223 行 `sepSixNewNotOldRaw8`（未注明手给／宽于定义体）
  原句：8 根原始序列（归并为 6 根）：新笔与六单位均 1 笔，老笔 0 笔；也是六单位成笔的最小原始长度例。
  替换：手给 8 根原始点价列 `[2, 0, 2, 2, 2, 3, 5, 4]`，用作新笔与六单位各成 1 笔而老笔为 0 笔的分离输入。

- 第 226 行 `fm32_witness_three_rules_pairwise_separation`（宽于陈述／误称给出最小例／未注明手给）
  原句：三条笔规则在归并输出上的两两全分离见证（两种初始包含策略与两种破平下均成立），
同时给出老笔与新笔在原始 7 根、合并 6 根上的最小分离例，以及六单位在原始 8 根上的最小成笔例。
  替换：在手给原始点价列 `sepNewOnlyRaw7`（原始 7 根，归并 6 根）、`sepOldNewNotSixRaw7`（原始 7 根，归并 7 根）与 `sepSixNewNotOldRaw8`（原始 8 根，归并 6 根）上，对手给 `bothPolicies` 与 `bothTies`：`parsePens` 在三例上的笔数（依次对应 `oldPenRule`、`newPenRule`、`sixBarPenRule`）分别为 `(0, 1, 0)`、`(1, 1, 0)` 与 `(0, 1, 1)`，由此在归并输出上将三条规则两两区分。

- 第 248 行 `fm32_witness_min_len_bounds_satisfiable`（宽于陈述／误称证紧性／具体判例写成一般规律）
  原句：在长度边界上直接核验下界定理的前提与紧性：合并长 5 在六种规则下全空，
原始长 6 在老笔与新笔下全空，原始长 7 在六单位下为空。
  替换：在手给边界长度前缀 `m5 := (mkMergedPoints allAdjRaw18).take 5`（合并长 5）、`r6 := (mkRawPoints sepNewOnlyRaw7).take 6`（原始长 6）与 `r7 := (mkRawPoints sepSixNewNotOldRaw8).take 7`（原始长 7）上，见证长度下界定理前提非空：对手给 `sixRules` 与 `bothTies`，`parsePens r m5 tie` 为空；对手给 `bothPolicies` 与 `bothTies`，`r6` 经归并后在 `oldPenRule` 与 `newPenRule` 下笔表为空，`r7` 经归并后在 `sixBarPenRule` 下笔表为空（本定理不证下界紧性）。

- 第 263 行 `unnormalizedOldNotNew`（未注明手给与 source 字段）
  原句：非归并合并列：7 根无包含点价，前两根极值下标设为 0、后五根设为 1，
使 `ValidPenPair oldPenRule` 成立而 `ValidPenPair newPenRule` 不成立。
  替换：手给 7 根非归并合并 K 线列：点价取 `[2, 0, 1, 2, 3, 4, 3]`，各根 `source` 均取 `⟨0, 0, le_rfl⟩`，前两根（下标 0 与 1）的 `lowAt` 与 `highAt` 取 `0`，后五根取 `1`。

- 第 270 行 `fm32_witness_old_not_imp_new_unnormalized`（具体判例写成一般规律／未注明手给）
  原句：脱离 `klineNormalize` 来源约束时，`ValidPenPair oldPenRule` 不蕴含 `ValidPenPair newPenRule`。
  替换：在手给非归并合并列 `unnormalizedOldNotNew` 上：`IsInclusionFree` 成立，`scanLocalFractals` 恰扫出 2 个局部分型，且首尾一对满足 `ValidPenPair oldPenRule` 而不满足 `ValidPenPair newPenRule`，以此见证脱离 `klineNormalize` 来源约束时 `ValidPenPair oldPenRule` 不蕴含 `ValidPenPair newPenRule`。

- 第 282 行 `oldMoreThanNewRaw`（未注明手给与策略前提）
  原句：14 根原始点价列：经归并后老笔输出 2 笔，新笔仅输出 1 笔。
  替换：手给 14 根原始点价列，用作 `oldPenRule` 笔数多于 `newPenRule` 的输入。

- 第 285 行 `sixMoreThanNewRaw`（未注明手给与策略前提）
  原句：15 根原始点价列：经归并后六单位输出 2 笔，新笔仅输出 1 笔。
  替换：手给 15 根原始点价列，用作 `sixBarPenRule` 笔数多于 `newPenRule` 的输入。

- 第 288 行 `fm32_witness_old_and_six_more_pens_than_new`（未注明手给与策略前提）
  原句：即使在归并序列上单边满足 `old -> new` 与 `sixBar -> new`，整列 `parsePens` 的总笔数也不单调：
老笔与六单位各自存在比新笔产出更多笔的归并序列。
  替换：在手给原始点价列 `oldMoreThanNewRaw`（14 根）与 `sixMoreThanNewRaw`（15 根）经 `klineNormalize ⟨.up⟩` 得到的归并列上，取破平 `.preferEarlier`：`oldPenRule` 在前者上输出 2 笔而 `newPenRule` 输出 1 笔，`sixBarPenRule` 在后者上输出 2 笔而 `newPenRule` 输出 1 笔，见证 `parsePens` 总笔数不随单笔规则包含关系单调。

- 第 299 行 `section-doc`（含票面编号）
  原句：## 第 6 项见证：同根单 K 线在两条历史中端点判定相反
  替换：## 单根合并 K 线在两条历史中保留分型与笔终点判定相反见证

- 第 301 行 `fm32_witness_single_bar_not_sufficient`（数值错误／真假方向说反／未注明手给）
  原句：合并列 `[1, 0]` 与 `[1, 0, 1]` 在下标 1 处拥有完全相同的 `MergedBar`；
7 根无包含序列 `allAdjRaw18.take 7` 与其 6 根前缀在下标 6 处拥有完全相同的 `MergedBar`（前者终点、后者非终点）。
  替换：在手给无包含合并列上：点价列 `[1, 0]` 与 `[1, 0, 1]` 打包的合并列在下标 1 处拥有相同的 `MergedBar`，但在手给 `sixRules` 与 `bothTies` 下 `fm32MergedHasPivotAt` 在下标 1 处分别取 `false` 与 `true`；`(mkMergedPoints allAdjRaw18).take 7`（7 根）与 `.take 8`（8 根）在下标 6 处拥有相同的 `MergedBar`，但在手给 `sixRules` 与 `bothTies` 下 `fm32MergedPenEndingAt` 在下标 6 处的 `.isSome` 分别取 `false` 与 `true`。

- 第 320 行 `section-doc`（含票面编号与过程用语／带前提写成无条件）
  原句：## 第 7 项见证：无条件延迟无界（排除三类假象）与全相邻成笔延迟 0 反例
  替换：## 延迟后撤销单点见证、全相邻成笔延迟 0 反例与右翼扩展见证

- 第 322 行 `fm32_witness_delay_unbounded_all_readouts`（宽于陈述／单点非无界族／未注明手给）
  原句：在 28 根六价序列 `erasureFull28` 上，取 `k = 14`，对 `j = 0` 与终点 `i = 10`（起点 `i = 1`）：
截断前缀已存在去末一笔后的第 0 笔、终点在 `10` 的笔、起点在 `1` 的笔且计数至少为 1，
而全列解析归零，三类读数在合并与原始两类历史上同时由非空/非零退回 `none`/`0`/`false`。
  替换：单点延迟撤销见证（非任意 `k` 的无界族）：在手给 28 根六价点价列 `erasureFull28` 及其前 25 根前缀（满足 `10 + 14 < 28` 与 `0 + 24 < 28`）上，对手给 `sixRules` 与 `bothTies`，合并列上 `fm32MergedSettledPenAt`（`j = 0`）、`fm32MergedSettledPenCountUpTo`（`i = 10`）、`fm32MergedSettledPenEndingAt`（终点中心 `10`）、`fm32MergedSettledPenStartingAt`（起点中心 `1`）与 `fm32MergedHasPivotAt`（`i = 10`）均由前缀的 `isSome`、大于 `0` 或 `true` 变为整列的 `isNone`、`0` 或 `false`；对手给 `bothPolicies`、`sixRules` 与 `bothTies`，原始列上 `fm32RawSettledPenAt`（`j = 0`）、`fm32RawSettledPenCountUpToEnd`（`i = 10`）、`fm32RawSettledPenEndingAtEnd`（`i = 10`）与 `fm32RawHasPivotAtEnd`（`i = 10`）同样由前缀的 `isSome`、大于 `0` 或 `true` 变为整列的 `isNone`、`0` 或 `false`。

- 第 352 行 `fm32_witness_allAdj_delay_zero_counterexample`（未注明手给与具体下标截断／宽于陈述）
  原句：在满足全相邻成笔前提的 `allAdjRaw18` 上，核验延迟 `k = 0` 在三类读数（合并列与原始列）上均失败，
同时核验 `k = 1` 读数相等以及 `fm32_merged_allAdj_penAt_end_window` 与
`fm32_raw_settled_allAdj_penAt_end_window` 的窗口边界。
  替换：在手给 18 根点价列 `allAdjRaw18` 上，对手给 `sixRules` 与 `bothTies`：合并列在 `i = 6` 处，`fm32MergedPenEndingAt`、`fm32MergedPenCountUpTo` 与 `fm32MergedHasPivotAt` 在 `take 7`（`k = 0`）均与整列不同、在 `take 8`（`k = 1`）均与整列相同，第 0 笔 `fm32MergedPenAt` 在 `take 7` 为 `none`、在 `take 8` 与整列相同；对手给 `bothPolicies`、`sixRules` 与 `bothTies`，原始列在 `i = 6` 处 `fm32RawPenCountUpToEnd` 与 `fm32RawHasPivotAtEnd` 在 `take 7` 与整列不同、在 `take 8` 与整列相同，在 `i = 7` 处 `fm32RawSettledPenAtRightEnd` 与归并去末项第 0 笔在 `take 8` 为 `none`、在 `take 9` 与整列相同。

- 第 393 行 `rightWingExtendPref`（文档串错挂在前缀定义而非下方定理）
  原句：全相邻成笔原始列追加包含于末笔右翼的 K 线：完整第 1 笔对象因 `stop.pivot.right` 扩展而改变，
但去掉末一笔后的第 0 笔、`fm32RawPenCountUpToEnd` 与 `fm32RawHasPivotAtEnd` 均不变。
  替换：手给 13 根原始点价 K 线前缀（取自 `allAdjRaw18.take 13`），用作末笔右翼包含延拓见证的前缀输入。

- 第 413 行 `section-doc`（含票面编号／含定理未断言内容）
  原句：## 第 8 项见证：同首尾、同长度、无等值平局且仅一处相邻失败的双合法分解
  替换：## 同首尾、同长度且分型极值两两相异的双合法分解见证

- 第 415 行 `uniqueSharpRaw20`（未注明手给／含未经定理断言内容）
  原句：20 根无包含点价序列：6 个局部分型极值两两严格相异（0, 10, 5, 12, 6, 20），
5 对相邻分型中仅第 3 对（中心 9 到 10）不成笔；在老笔与新笔下存在两条同首端、同尾端、同长度的合法分解。
  替换：手给 20 根自然数点价列，用作同首尾、同长度双合法分解见证的输入。

- 第 438 行 `fm32_witness_uniqueness_same_head_last_no_tie`（含票面编号与过程叙述／宽于陈述）
  原句：否证第 8 项两轮加强候选（无包含 + 无等值平局 + 同首端 + 同尾端 + 同长度 + 至多一处相邻失败）：
在 `uniqueSharpRaw20` 上，`[1, 5, 9, 18]` 与 `[1, 10, 14, 18]` 同时满足 `ValidPenDecomp oldPenRule`
与 `ValidPenDecomp newPenRule`。
  替换：在手给 20 根点价列 `uniqueSharpRaw20` 打包的无包含合并列上：`scanLocalFractals` 扫出 6 个极值两两相异的局部分型 `[(.bottom, 1, 0), (.top, 5, 10), (.bottom, 9, 5), (.top, 10, 12), (.bottom, 14, 6), (.top, 18, 20)]`；子列 `c1 = [fs[0], fs[1], fs[2], fs[5]]`（中心 `[1, 5, 9, 18]`）与 `c2 = [fs[0], fs[3], fs[4], fs[5]]`（中心 `[1, 10, 14, 18]`）不同但同首端、同尾端、同长度，且同时满足 `ValidPenDecomp oldPenRule` 与 `ValidPenDecomp newPenRule`；`penPivots oldPenRule` 在 `.preferEarlier` 与 `.preferLater` 下中心列均为 `[1, 10, 14, 18]`（本定理不额外断言相邻分型成笔失败的次数）。

- 第 472 行 `section-doc`（含票面编号与过程叙述）
  原句：## 第 7、8 项见证（追加，核验工位建议）：抹除不是声明式语义强制的
  替换：## 解析器清空笔表时声明式合法分解仍可保留前缀笔的见证

- 第 485 行 `fm32_witness_erasure_not_forced_by_validPenDecomp`（笔数错误／前缀两笔误写为三笔）
  原句：手给输入：28 根六价点价无包含列 `erasureFull28`（前 25 根是 `fm32_witness_dropLast_erased_all_rules` 的前缀）。
老笔规则下 `parsePens` 在整列上两种破平都输出空笔表（前缀已报出的笔全部撤销），而保留前缀三笔并续接到顶 `5` 的端点链
（中心 `1, 10, 19, 25`）仍满足 `ValidPenDecomp`：整列笔表被抹除是解析器的回溯取舍，不是声明式合法性所强制。
  替换：在手给 28 根六价点价列 `erasureFull28` 打包的无包含合并列 `bars` 上：在 `oldPenRule` 下，前缀 `mkMergedPoints erasurePref25` 取 `.preferEarlier` 时 `(parsePens oldPenRule (mkMergedPoints erasurePref25) .preferEarlier).dropLast` 非空，而整列 `bars` 在 `.preferEarlier` 与 `.preferLater` 下 `parsePens` 均为空；同时 4 个端点的子列 `keep`（中心 `[1, 10, 19, 25]`，共 3 笔，即前缀保留端点 `[1, 10, 19]` 构成的两笔再续一笔至中心 `25`）仍满足 `ValidPenDecomp oldPenRule bars keep`（本定理正文对前缀仅断言 `.dropLast ≠ []`）。

- 第 506 行 `section-doc`（含票面编号与过程叙述）
  原句：## 第 4 项见证（追加，合稿工位补强）：站上边沿并出现非共根反向顶分型仍不成笔
  替换：## 站上边沿且出现非共根反向顶分型仍不成笔见证

- 第 514 行 `fm32_witness_fractalEdge_not_sufficient_with_top`（未注明手给／含定理未断言原因）
  原句：在 `standAboveWithTopRaw6` 上，底分型之后已出现严格站上其 `fractalEdge` 且首根相距 3 的顶分型，
但在全部六种笔规则、两种破平与两种初始包含策略下仍产出 0 笔（跨度不足）。
  替换：在手给 6 根点价列 `standAboveWithTopRaw6` 上：合并列 `mkMergedPoints standAboveWithTopRaw6` 无包含且扫出 4 个局部分型，其中 `fs[0]` 为底分型（`first = 0`、`center = 1`、`extreme = 0`、`fractalEdge = 1`），`fs[3]` 为顶分型（`first = 3`、`center = 4`、`extreme = 2`），满足 `a.first + 3 ≤ b.first` 与 `fractalEdge a < b.extreme`；在手给 `sixRules` 与 `bothTies` 下合并列 `parsePens` 为空，且对手给 `bothPolicies`、`sixRules` 与 `bothTies` 原始列经 `klineNormalize` 后 `parsePens` 均为空。

## 观察

1. `formal_math/ChanTest/PenBasicsWitnesses.lean` 第 393 行至第 394 行的文档串本意描述第 398 行定理 `fm32_witness_raw_full_pen_rewrites_at_right_wing` 的结论，但实际挂在第 395 行 `def rightWingExtendPref` 上，导致 `rightWingExtendFull`（第 396 行）与 `fm32_witness_raw_full_pen_rewrites_at_right_wing`（第 398 行）均缺少文档串。替换清单已将第 393 行改回准确描述 `rightWingExtendPref`，另建议在第 398 行定理上方补写文档串，写明手给输入 `rightWingExtendPref`（13 根）与 `rightWingExtendFull`（末尾接 `⟨1, 2, by decide⟩`），在 `oldPenRule`、`bothPolicies` 与 `bothTies` 下满足 `fm32RawAllAdjValid`、两列均为 2 笔、`.dropLast` 相同而第 1 笔对象不同，且下标 11 处的 `fm32RawPenCountUpToEnd` 与 `fm32RawHasPivotAtEnd` 相同。
2. 两个待入库文件均无文件头模块说明（`module-doc`）。`PenBasics.lean` 第 1 行起为 `module` 与 `import`，首个注释为第 21 行节标题；`PenBasicsWitnesses.lean` 首个注释为第 12 行节标题。如需补文件头说明，只列本文件收录主题即可，不作额外断言。
3. 见证名与所证范围的落差已通过文档串补清（未提改名）：`fm32_witness_delay_unbounded_all_readouts` 仅在单条 28 根输入 `erasureFull28` 的单个截断前缀 `take 25` 上检验 9 项具体读数，不是任意延迟 `k` 的无界族；`fm32_witness_min_len_bounds_satisfiable` 仅检验三个手给边界前缀笔表为空，不检验下界紧性；`fm32_witness_uniqueness_same_head_last_no_tie` 未显式断言相邻分型成笔失败的次数；`fm32_witness_erasure_not_forced_by_validPenDecomp` 正文对前缀仅断言 `.dropLast ≠ []`，未显式断言前缀端点列恰为 `[1, 10, 19]`。
4. `PenBasicsWitnesses.lean` 第 301 行至第 302 行 `fm32_witness_single_bar_not_sufficient` 存在两处硬错：陈述中比较的是 `take 7`（7 根，下标 6 非终点）与 `take 8`（8 根，下标 6 为终点），原文档串误写为「7 根与其 6 根前缀」且把「前者终点、后者非终点」说反；第 49、52、56 行的 `waveUnit`、`erasurePref25`、`erasurePref23` 实际仅用 `{1, 2, 3, 4}` 四价（不是六价），仅在后接 `[5, 0, 1]` 构成 `erasureFull28` 与 `erasureFull26` 后才用到六价。
5. `PenBasics.lean` 第 263 行 `fm32_disjoint_validPenPair_crosses_fractalEdge` 原文档串误写「越过对方及自身的分型边沿」（陈述仅比较各自极值与对方分型边沿）；第 289 行 `fm32_validPenPair_crosses_right_wing` 原文档串括号内「左翼不受约束」既未在陈述中体现，且在 `r.requireDisjointFractal = true` 时不成立；第 3906 行 `fm32_raw_settledPenCountUpToEnd_unbounded` 原文档串把 `q.stop.pivot.middle.source.last` 简写成「终点原始末端」，易与分型右翼来源末端混淆。以上均已列入替换清单。
6. 两个文件均未检出新写的缠论原文引文或「课号:行号」格式引用，未检出破折号与装饰性表情符号，未检出票号；原文档串中所有「第 X 项」票面编号及「追加」「核验工位建议」「复核工位修订」「合稿工位补强」「两轮加强候选」等过程用语已全部列入替换清单清除。
7. `PenBasics.lean` 第 1864、1877、1881 行存在三条英文行内证明注释（`--`），其余证明注释为简体中文；均属证明体内部实现注释，未改动，记此备查。
