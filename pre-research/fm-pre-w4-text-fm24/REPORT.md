## `formal_math/Chan/Proofs/TrendTypeBasics.lean`（核 38 条，改 19 处）

- 第 11 行 `module-doc`（含票号与计划编号、模块说明含断言且主题表述偏混）
  原句：# M9 走势类型基础定理（FM-24 / #2695）

本文件为 `Chan.Defs.Level.TrendType` 收录辅助定义与定理，覆盖：
1. `classifyTrend` 各分支与有值/无值的充要条件，以及相邻教义外缘重叠、方向混杂时的无值结论；
2. 三类几何刻画条件的互斥性与有值时的唯一分类；
3. 完成趋势在一般段列与 `Zigzag` 共端折线上的段数下界，以及 `TrendFormingProspect` 的观测切点下界；
4. `TrendKind.dual`、`classifyTrend` 与 `TrendFormingProspect` 的多空对偶定理；
5. 有限段列上的分解定理一（存在性充要条件）、分解定理二（至少三段）、有限后继可成核条件下的下一完成块存在性，以及三个连续块在相邻重叠或 `Zigzag` 共端前提下构成高一级中枢的充要条件；
6. 相邻两枢核不交而教义外缘相交时不是趋势的一般定理。

说明：`classifyTrend` 只读中枢教义外缘 `Center.zZone.hull`，不检查成核三段方向与走势方向的关系。
  替换：# 走势类型基础定理\n\n本文件收录 `Chan.Defs.Level.TrendType` 相关的辅助定义与定理，涵盖以下主题：\n1. 盘整、上涨与下跌的几何谓词、`finishedDual` 对偶构造与有分类完成块链定义；\n2. `classifyTrend` 各分支及有值与无值的充要条件，以及相邻教义外缘重叠、方向混杂时的无值充分条件；\n3. 三类几何刻画条件的互斥性与 `classifyTrend` 有值时的分类唯一性；\n4. 完成块判为上涨或下跌时的跨度下界，以及 `TrendFormingProspect` 的观测切点下界；\n5. `TrendKind.dual`、`finishedDual`、`classifyTrend` 与 `TrendFormingProspect` 的多空对偶性质；\n6. 有限段列上的有分类完成块链存在性、`classifyTrend` 有值时的跨度下界、有限后继完成块存在性，以及三段或三连续块构成中枢窗口的充要条件；\n7. 相邻两枢满足 `expandsWith` 时的无值充分条件。

- 第 136 行 `section-doc`（含票面编号、节标题窄于节内全部定理）
  原句：## 一、`classifyTrend` 有值的充要条件（待证清单第 1 项）
  替换：## 一、`classifyTrend` 各分支与有值、无值的判定条件

- 第 151 行 `classifyTrend_eq_uptrend_iff`（措辞略不精确：除 `zZone.hull` 外还读中枢个数）
  原句：完成块被 `classifyTrend` 判为上涨，当且仅当它至少含两个中枢且相邻中枢教义外缘 `zZone.hull` 逐对满足 `gapUp`。
本条件只读 `zZone.hull`，不约束成核三段方向。
  替换：完成块被 `classifyTrend` 判为上涨，当且仅当它至少含两个中枢且相邻中枢教义外缘 `zZone.hull` 逐对满足 `gapUp`；该刻画只比较中枢个数与相邻中枢的 `zZone.hull`，不约束成核三段方向。

- 第 171 行 `classifyTrend_eq_downtrend_iff`（措辞略不精确：除 `zZone.hull` 外还读中枢个数）
  原句：完成块被 `classifyTrend` 判为下跌，当且仅当它至少含两个中枢且相邻中枢教义外缘 `zZone.hull` 逐对满足 `gapDown`。
本条件只读 `zZone.hull`，不约束成核三段方向。
  替换：完成块被 `classifyTrend` 判为下跌，当且仅当它至少含两个中枢且相邻中枢教义外缘 `zZone.hull` 逐对满足 `gapDown`；该刻画只比较中枢个数与相邻中枢的 `zZone.hull`，不约束成核三段方向。

- 第 280 行 `section-doc`（含票面编号、首条定理不依赖有值前提）
  原句：## 二、有值时三类互斥（待证清单第 2 项）
  替换：## 二、三类几何刻画互斥与有值时的唯一分类

- 第 331 行 `section-doc`（含票面编号、漏提 `TrendFormingProspect` 切点下界）
  原句：## 三、趋势的段数下界（待证清单第 3 项）
  替换：## 三、趋势跨度下界与 `TrendFormingProspect` 切点下界

- 第 337 行 `trend_len_ge_six`（数值与陈述不一致：陈述不含 5）
  原句：任意段列上被判为上涨或下跌的完成块，其跨度 `b.stop - b.first` 至少包含 6 个本层输入段（从而也至少 5 段）。
  替换：任意 `List (Seg P)` 段列上，若完成块 `b` 被 `classifyTrend` 判为上涨或下跌，则其跨度 `b.stop - b.first` 至少包含 6 个本层输入段。

- 第 433 行 `trendFormingProspect_atCut_ge_six`（未写明适用任意段列类型）
  原句：形成中趋势前瞻 `TrendFormingProspect xs [z] d atCut = true` 时，观测切点满足 `z.start + 6 ≤ atCut` 且 `atCut ≤ xs.length`。
  替换：在任意 `List (Seg P)` 段列 `xs` 上，当单枢形成中趋势前瞻 `TrendFormingProspect xs [z] d atCut = true` 时，观测切点满足 `z.start + 6 ≤ atCut` 且 `atCut ≤ xs.length`。

- 第 460 行 `section-doc`（含票面编号）
  原句：## 四、多空对偶（待证清单第 4 项）
  替换：## 四、多空对偶

- 第 532 行 `classifyTrend_finishedDual`（未写清 `finishedDual` 变换内容）
  原句：对任意完成块 `b`，其对偶完成块 `finishedDual b` 的分类等于 `(classifyTrend b).map TrendKind.dual`。
  替换：对任意完成块 `b`，将其段列经 `dualSeg` 取价格序与方向对偶、中枢列表经 `Center.dual` 逐项取对偶且保持起止边界不变所得的 `finishedDual b`，满足 `classifyTrend (finishedDual b) = (classifyTrend b).map TrendKind.dual`。

- 第 537 行 `classifyTrend_finishedDual_uptrend_iff`（未写清 `finishedDual` 变换内容）
  原句：`finishedDual b` 为上涨当且仅当 `b` 为下跌。
  替换：将完成块 `b` 经 `finishedDual`（保持起止边界不变，段列经 `dualSeg`、中枢经 `Center.dual` 取对偶）变换后，`classifyTrend (finishedDual b) = some .uptrend` 当且仅当 `classifyTrend b = some .downtrend`。

- 第 545 行 `classifyTrend_finishedDual_downtrend_iff`（未写清 `finishedDual` 变换内容）
  原句：`finishedDual b` 为下跌当且仅当 `b` 为上涨。
  替换：将完成块 `b` 经 `finishedDual`（保持起止边界不变，段列经 `dualSeg`、中枢经 `Center.dual` 取对偶）变换后，`classifyTrend (finishedDual b) = some .downtrend` 当且仅当 `classifyTrend b = some .uptrend`。

- 第 553 行 `trendFormingProspect_dual`（未写清各参数的具体对偶变换与切点不变）
  原句：`TrendFormingProspect` 在段列、中枢与方向同时取对偶后取值不变。
  替换：`TrendFormingProspect` 在观测切点 `atCut` 不变、段列经 `dualSeg`、中枢列表经 `Center.dual`、方向经 `Dir.flip` 同时取对偶后取值不变。

- 第 613 行 `section-doc`（含票面编号、节标题偏宽）
  原句：## 五、分解定理一、二、有限后继与高一级中枢（待证清单第 6 项）
  替换：## 五、有限段列分解、有限后继与三段成核高一级中枢

- 第 735 行 `finished_decomp_exists_iff`（措辞宽于陈述、含陈述外数值与教义定理简称）
  原句：有限段列上的分解定理一（存在性充要条件）：存在覆盖整条段列 `[0, xs.length)` 且每块 `classifyTrend` 有值的相邻完成块列，当且仅当 `xs` 中至少存在一处可成核三段窗口。
  替换：有限段列 `xs` 上存在满足 `IsClassifiedChain xs blocks` 的非空有分类完成块列，当且仅当存在位置 `i` 使 `CanSeedCenter xs i = true`。

- 第 755 行 `classifyTrend_isSome_imp_len_ge_three`（措辞宽于陈述、未写明适用段列类型）
  原句：分解定理二：任意 `classifyTrend` 有值的完成块，其跨度 `b.stop - b.first` 至少包含 3 个本层输入段。
  替换：任意 `List (Seg P)` 段列上，若完成块 `b` 的 `classifyTrend b` 有值，则其跨度 `b.stop - b.first` 至少包含 3 个本层输入段。

- 第 768 行 `next_classified_block_exists_of_canSeed`（含陈述外数值「三」）
  原句：有限后继可成核前提下的下一完成块存在性：若在完成块 `b` 之后存在不早于 `b.stop` 的可成核三段窗口，则存在紧接其后的完成块 `b'` 使 `b'.first = b.stop` 且 `classifyTrend b'` 有值。
  替换：有限后继可成核前提下的下一完成块存在性：若存在不早于 `b.stop` 的位置 `i` 使 `CanSeedCenter xs i = true`，则存在紧接其后的完成块 `b'` 使 `b'.first = b.stop` 且 `(classifyTrend b').isSome = true`。

- 第 783 行 `three_segs_canSeed_iff_of_adjacent_overlaps`（措辞宽于陈述：陈述未涉及高一级）
  原句：相邻段重叠前提下的高一级中枢成核充要条件：若 `s1` 与 `s2` 值域重叠且 `s2` 与 `s3` 值域重叠，则 `[s1, s2, s3]` 成核当且仅当 `s3` 与 `s1` 值域重叠。
  替换：相邻段值域重叠前提下的三段成核充要条件：若 `s1` 与 `s2` 值域重叠且 `s2` 与 `s3` 值域重叠，则 `CanSeedCenter [s1, s2, s3] 0 = true` 当且仅当 `s1` 与 `s3` 值域重叠。

- 第 879 行 `section-doc`（含票面编号、节标题与无值结论略有偏差）
  原句：## 六、核不交而教义外缘相交不是趋势（待证清单第 7 项）
  替换：## 六、相邻两枢核分离而教义外缘相交时分类无值

## `formal_math/ChanTest/TrendTypeWitnesses.lean`（核 47 条，改 44 处）

- 第 7 行 `module-doc`（含票号与计划编号、模块说明含断言、误标交替性无前提加强版）
  原句：# M9 走势类型具体见证、紧性例与反例（FM-24 / #2695）

本文件为票 #2695（M9 `Chan.Defs.Level.TrendType`）提供内核可核验的具体见证，覆盖：
1. `classifyTrend` 无值情形（零中枢、外缘端点相触、三枢方向混杂）与不检查成核方向的见证；
2. 趋势段数下界紧性见证（一般 `AltSeq` 6 段、`Zigzag` 7 段、`TrendFormingProspect` 6 段）；
3. 多空对偶互换与盘整不变的具体核验；
4. 分解定理一、二与三连续块构成高一级中枢的正例及去前提反例；
5. 核不交而教义外缘相交不是趋势的见证，以及交替性两类无前提加强版的反例。
  替换：# 走势类型具体见证、紧性例与反例\n\n本文件收录 `Chan.Defs.Level.TrendType` 相关的具体见证与反例，涵盖以下主题：\n1. `classifyTrend` 无值情形（零中枢、教义外缘端点相触、三枢方向混杂）以及全向下成核段列的分类见证；\n2. 趋势跨度下界紧性见证（`AltSeq` 6 段、`Zigzag` 7 段）与 `TrendFormingProspect` 切点下界 6 的紧性见证；\n3. 多空对偶在具体盘整、上涨、下跌与形成前景实例上的核验；\n4. 有分类完成块链正例与无成核段列实例、跨度下界 3 的紧性见证、有限后继完成块实例，以及三连续块与三段成核的正例和去前提反例；\n5. 相邻两枢满足 `expandsWith` 时的分类见证，以及有限段列上后继残余段不足成核与同类完成块相邻的具体反例。

- 第 41 行 `section-doc`（含票面编号）
  原句：## 一、`classifyTrend` 无值情形与不检查成核方向（待证清单第 1、2 项）
  替换：## 一、`classifyTrend` 无值情形与不检查成核方向

- 第 43 行 `twoSegs`（未标明手给对象、含定义体外性质与数值 3）
  原句：2 段交替段列，长度不足 3，无法成核。
  替换：手工给定的 2 段交替段列，两段值域均为 `[0, 1]`。

- 第 47 行 `threeDisjointSegs`（未标明手给对象、含定义体外结论）
  原句：3 段严格分离段列，无公共交，无法成核。
  替换：手工给定的 3 段交替段列，值域依次为 `[0, 1]`、`[2, 3]`、`[4, 5]`。

- 第 51 行 `finTwoZero`（未标明手给对象与所依段列）
  原句：2 段零中枢完成块。
  替换：手工给定在 `twoSegs` 上的 `[0, 2)` 零中枢完成块。

- 第 55 行 `finThreeZero`（未标明手给对象与所依段列）
  原句：3 段无重叠零中枢完成块。
  替换：手工给定在 `threeDisjointSegs` 上的 `[0, 3)` 零中枢完成块。

- 第 59 行 `wit_zero_center_classify_none`（把具体输入判例写成一般规律、未标明手给对象、含陈述外数值 2 与 3）
  原句：零中枢完成块（2 段与 3 段无重叠）均满足 `classifyTrend = none`，反驳无前提的「每个完成块恰属一类」。
  替换：在手工给定的零中枢完成块 `finTwoZero` 与 `finThreeZero` 上，两者均满足 `classifyTrend = none`，可作为无前提「每个完成块都有分类」的反例。

- 第 64 行 `touchHull6`（未标明手给对象、提前陈述后定义中枢外缘）
  原句：6 段两枢段列，两枢教义外缘分别为 `[0, 2]` 与 `[2, 4]`，在价位 `2` 恰相触。
  替换：手工给定的 6 段交替段列：前 3 段值域均为 `[0, 2]`，后 3 段值域均为 `[2, 4]`。

- 第 75 行 `wit_touching_zZone_classify_none`（把具体输入判例写成一般规律、未标明手给对象）
  原句：相邻两枢教义外缘恰相触（`hi = lo = 2`）时，`overlaps` 成立且 `classifyTrend = none`。
  替换：在手工给定的两枢完成块 `finTouchHull6`（中枢 `touchC1`、`touchC2`）上，`touchC1.zZone.hull.hi = 2` 且 `touchC2.zZone.hull.lo = 2`，两枢教义外缘满足 `overlaps` 且 `classifyTrend finTouchHull6 = none`。

- 第 83 行 `mixed9`（未标明手给对象、提前陈述后定义中枢外缘）
  原句：9 段三枢方向混杂段列：前两枢教义外缘上移（`[0, 1]` 到 `[3, 4]`），后两枢下移（`[3, 4]` 到 `[0, 1]`）。
  替换：手工给定的 9 段交替段列：三组连续 3 段的值域依次为 `[0, 1]`、`[3, 4]`、`[0, 1]`。

- 第 97 行 `wit_mixed_direction_classify_none`（把具体输入判例写成一般规律、未标明手给对象）
  原句：三枢方向混杂（前对 `gapUp`、后对 `gapDown`）时，`classifyTrend = none`。
  替换：在手工给定的三枢完成块 `finMixed9`（中枢 `mixedC1`、`mixedC2`、`mixedC3`）上，前对教义外缘满足 `gapUp`、后对满足 `gapDown`，且 `classifyTrend finMixed9 = none`。

- 第 104 行 `allDownSeedUp6`（未标明手给与非交替、提前陈述后定义中枢外缘）
  原句：6 段两枢段列，全部 6 段方向均为 `.down`，但两枢教义外缘从 `[0, 1]` 严格上移至 `[2, 3]`。
  替换：手工给定的 6 段非交替段列：全部 6 段方向均为 `.down`，前 3 段值域为 `[0, 1]`，后 3 段值域为 `[2, 3]`。

- 第 116 行 `wit_all_down_seed_still_uptrend`（把具体输入判例写成一般规律、未标明手给与非交替段列、陈述未出现 `gapUp`）
  原句：全部成核段方向均为 `.down` 时，只要教义外缘逐对 `gapUp`，`classifyTrend` 仍判为 `some .uptrend`；证实它不检查成核三段方向与走势方向的关系。
  替换：在手工给定的非交替段列 `allDownSeedUp6` 及其完成块 `finAllDownSeedUp6` 上，段列中每段方向均为 `.down`，而 `classifyTrend finAllDownSeedUp6 = some .uptrend`，具体见证 `classifyTrend` 不约束成核段方向。

- 第 122 行 `section-doc`（含票面编号、漏提 `TrendFormingProspect` 切点下界）
  原句：## 二、趋势段数下界紧性见证（待证清单第 3 项）
  替换：## 二、趋势跨度与 `TrendFormingProspect` 切点下界紧性见证

- 第 124 行 `altUp6`（未标明手给对象）
  原句：6 段严格交替段列（允许中枢间缺口），用于见证一般段列与 `AltSeq` 上趋势跨度下界 6 的紧性。
  替换：手工给定的 6 段 `AltSeq Nat`：前 3 段值域为 `[0, 1]`，后 3 段值域为 `[2, 3]`，前后两组间存在缺口。

- 第 137 行 `wit_altSeq_six_segs_uptrend_tight`（未标明手给对象、未点名 `finAltUp6`）
  原句：在严格交替段列 `altUp6` 上，跨度为 6 的完成块可达 `some .uptrend`，见证一般下界 6 的紧性。
  替换：在手工给定的交替段列 `altUp6` 及其完成块 `finAltUp6` 上，跨度 `finAltUp6.stop - finAltUp6.first = 6` 且 `classifyTrend finAltUp6 = some .uptrend`，见证一般段列与 `AltSeq` 上趋势跨度下界 6 的紧性。

- 第 143 行 `zigzagUp7`（未标明手给对象）
  原句：7 段无缺口共端交替折线 `[3, 0, 2, 1, 6, 4, 5, 4]` 对应的 `Zigzag Nat`。
  替换：由手工给定价位表 `[3, 0, 2, 1, 6, 4, 5, 4]` 构造的 7 段共端交替折线 `Zigzag Nat`。

- 第 159 行 `wit_zigzag_seven_segs_uptrend_tight`（把具体输入判例写成一般规律、未标明手给对象）
  原句：在 `Zigzag` 共端折线上，跨度为 7 的完成块可达 `some .uptrend`（带独立连接段与首枢延伸两划分均成立），见证 `Zigzag` 下界 7 的紧性。
  替换：在手工给定的 `Zigzag` 折线 `zigzagUp7` 上，手给的两个完成块 `finZigzagUp7WithGapSeg`（带独立连接段）与 `finZigzagUp7Ext`（首枢延伸）跨度均为 7 且 `classifyTrend` 均为 `some .uptrend`，见证 `Zigzag` 上趋势跨度下界 7 的紧性。

- 第 167 行 `prospect6`（未标明手给对象）
  原句：6 段 `Zigzag Nat` 折线 `[10, 6, 9, 7, 15, 11, 18]`，用于 `TrendFormingProspect` 下界 6 的紧性见证。
  替换：由手工给定价位表 `[10, 6, 9, 7, 15, 11, 18]` 构造的 6 段 `Zigzag Nat` 折线。

- 第 173 行 `wit_trendFormingProspect_six_segs_tight`（把具体输入判例写成一般规律、未标明手给对象）
  原句：在 6 段 `Zigzag` 折线上，`TrendFormingProspect` 在切点 5 为 `false`、在切点 6 为 `true`，见证下界 6 不可再少一步。
  替换：在手工给定的 `Zigzag` 折线 `prospect6` 与手给单枢 `prospect6C1` 上，方向 `.up` 的 `TrendFormingProspect` 在切点 5 为 `false`、在切点 6 为 `true`，见证切点下界 6 的紧性。

- 第 179 行 `section-doc`（含票面编号）
  原句：## 三、多空对偶具体核验（待证清单第 4 项）
  替换：## 三、多空对偶具体核验

- 第 181 行 `consol3`（未标明手给对象、含后定义完成块属性）
  原句：3 段单枢盘整段列。
  替换：手工给定的 3 段交替段列，三段值域均为 `[0, 2]`。

- 第 190 行 `altDown6`（未标明手给对象、提前陈述后定义中枢外缘）
  原句：6 段下跌段列，两枢教义外缘由 `[2, 3]` 严格下移至 `[0, 1]`。
  替换：手工给定的 6 段交替段列：前 3 段值域均为 `[2, 3]`，后 3 段值域均为 `[0, 1]`。

- 第 202 行 `finAltUp6Dual`（未标明手给对象与边界）
  原句：`altUp6` 经 `dualSeg` 与 `Center.dual` 映射后的对偶完成块。
  替换：手工给定在 `altUp6.items.map dualSeg` 上的 `[0, 6)` 对偶完成块，中枢取 `altUp6C1.dual` 与 `altUp6C2.dual`。

- 第 207 行 `finAltDown6Dual`（未标明手给对象与边界）
  原句：`altDown6` 经 `dualSeg` 与 `Center.dual` 映射后的对偶完成块。
  替换：手工给定在 `altDown6.map dualSeg` 上的 `[0, 6)` 对偶完成块，中枢取 `altDown6C1.dual` 与 `altDown6C2.dual`。

- 第 212 行 `finConsol3Dual`（未标明手给对象与边界）
  原句：`consol3` 经 `dualSeg` 与 `Center.dual` 映射后的对偶完成块。
  替换：手工给定在 `consol3.map dualSeg` 上的 `[0, 3)` 对偶完成块，中枢取 `consol3C.dual`。

- 第 217 行 `wit_dual_swaps_uptrend_downtrend_and_keeps_consolidation`（把具体输入判例写成一般规律、未标明手给对象、前景合取项表述不准）
  原句：具体对偶见证：对偶将盘整保持为盘整，将上涨与下跌互换，并在 6 段形成前景例上将 `.up` 换为 `.down`。
  替换：在手工给定的具体实例上核验对偶：`finConsol3` 与 `finConsol3Dual` 均判为 `some .consolidation`，`finAltUp6` 与 `finAltUp6Dual` 分别判为 `some .uptrend` 与 `some .downtrend`，`finAltDown6` 与 `finAltDown6Dual` 分别判为 `some .downtrend` 与 `some .uptrend`，且 `prospect6` 与 `prospect6C1` 取对偶后在方向 `.down`、切点 6 处 `TrendFormingProspect` 为 `true`。

- 第 228 行 `section-doc`（含票面编号、节标题偏宽）
  原句：## 四、分解定理一、二、有限后继与三块高一级中枢（待证清单第 6 项）
  替换：## 四、有限段列分解、有限后继与三块高一级中枢见证

- 第 230 行 `wit_decomp_three_segs_consolidation_tight`（把具体输入判例写成一般规律、未标明手给对象、漏述 `CanSeedCenter` 合取项）
  原句：3 段单枢盘整跨度为 3 且有分类，见证分解定理二下界 3 的紧性及分解定理一的正例。
  替换：在手工给定的段列 `consol3` 及其完成块 `finConsol3` 上，跨度 `finConsol3.stop - finConsol3.first = 3`、`classifyTrend finConsol3 = some .consolidation` 且 `CanSeedCenter consol3 0 = true`，见证有分类完成块跨度下界 3 的紧性及存在可成核窗口的正例。

- 第 237 行 `wit_no_seed_no_classified_block`（未证唯一性、未标明手给对象、含陈述外数值 3）
  原句：3 段无重叠段列在所有位置均不能成核，且其唯一覆盖全段的完成块分类为 `none`（分解定理一无成核侧实例）。
  替换：在手工给定的无重叠段列 `threeDisjointSegs` 上，对任意位置 `i` 均有 `CanSeedCenter threeDisjointSegs i = false`，且其手给完成块 `finThreeZero` 满足 `classifyTrend finThreeZero = none`（无成核段列的实例）。

- 第 250 行 `twoConsol6`（未标明手给对象、含后定义完成块切分）
  原句：6 段盘整连接段列 `[0, 3)` 与 `[3, 6)`。
  替换：手工给定的 6 段交替段列，全部 6 段值域均为 `[0, 2]`。

- 第 264 行 `wit_next_block_exists_instance`（含陈述外数值 3、未标明手给对象、未准确写明判为盘整）
  原句：有限后继可成核前提的满足实例：`finTC6First` 止于 3，位置 3 可成核，且存在紧接完成块 `finTC6Second` 有分类。
  替换：在手工给定的段列 `twoConsol6` 与手给完成块 `finTC6First`、`finTC6Second` 上，`CanSeedCenter twoConsol6 finTC6First.stop = true`，`finTC6Second.first = finTC6First.stop`，且 `classifyTrend finTC6Second = some .consolidation`，作为有限后继可成核前提的满足实例。

- 第 271 行 `zzNineOverlap`（未标明手给对象、含后定义完成块切分与重叠结论）
  原句：9 段无缺口 `Zigzag Nat` 折线，切成 `[0, 3)`、`[3, 6)`、`[6, 9)` 三个盘整块，第三块值域与第一块重叠。
  替换：由手工给定价位表 `[0, 3, 1, 3, 2, 4, 2, 5, 2, 4]` 构造的 9 段共端交替折线 `Zigzag Nat`。

- 第 287 行 `wit_three_blocks_zigzag_overlap_gives_higher_center`（把具体输入判例写成一般规律、未标明手给对象）
  原句：在 `Zigzag` 上三个紧接完成块满足第三块与第一块粗化值域重叠时，粗化后的三段构成高一级中枢窗口。
  替换：在手工给定的 `Zigzag` 折线 `zzNineOverlap` 及三个首尾相接的手给盘整完成块 `znoB1`、`znoB2`、`znoB3` 上，经 `.firstSegment` 粗化得到三段 `s1`、`s2`、`s3` 后，满足 `overlaps s1.range s3.range` 且 `(Center.window? [s1, s2, s3] 0 3).isSome = true`。

- 第 301 行 `zzNineDisjoint13`（未标明手给对象、含后定义完成块切分与重叠结论）
  原句：9 段阶梯上升无缺口 `Zigzag Nat` 折线，三个紧接盘整块相邻重叠，但第三块与第一块粗化值域不重叠。
  替换：由手工给定价位表 `[3, 0, 2, 1, 5, 4, 6, 4, 7, 5]` 构造的 9 段共端交替折线 `Zigzag Nat`。

- 第 317 行 `wit_three_blocks_zigzag_disjoint_no_higher_center`（未标明手给对象、陈述未证为盘整块、含陈述外数值 4 与 7）
  原句：去掉「第三块与第一块重叠」前提的反例：三个紧接盘整块在 `Zigzag` 上相邻重叠，但第一块 `[0, 3]` 与第三块 `[4, 7]` 分离，不构成高一级中枢。
  替换：在手工给定的 `Zigzag` 折线 `zzNineDisjoint13` 及三个首尾相接的手给完成块 `zndB1`、`zndB2`、`zndB3` 上，经 `.firstSegment` 粗化得到三段 `s1`、`s2`、`s3` 后，相邻两对均满足 `overlaps`，但 `s1.range` 与 `s3.range` 不重叠且 `(Center.window? [s1, s2, s3] 0 3).isSome = false`，作为去掉首尾重叠前提的反例。

- 第 331 行 `wit_three_segs_overlap13_without_adjacent_no_higher_center`（未标明手给对象、陈述仅断言第一与第二不重叠）
  原句：去掉相邻重叠前提的反例：三段值域 `[0, 0]`、`[1, 1]`、`[0, 0]` 满足第一与第三重叠，但与第二不相邻重叠，不能成核。
  替换：在手工给定的三段 `s1`（`[0, 0]`）、`s2`（`[1, 1]`）、`s3`（`[0, 0]`）上，满足 `overlaps s1.range s3.range` 与 `¬ overlaps s1.range s2.range`，且 `CanSeedCenter [s1, s2, s3] 0 = false`，作为去掉相邻重叠前提的反例。

- 第 341 行 `section-doc`（含票面编号、误标交替性加强版反例）
  原句：## 五、核不交而教义外缘相交与交替性加强版反例（待证清单第 7 项）
  替换：## 五、核分离而教义外缘相交见证与有限段列后继、同类相邻反例

- 第 343 行 `coreDisjointZZoneOverlap6`（未标明手给对象、提前陈述后定义中枢的核与外缘）
  原句：6 段两枢段列：前枢核 `[0, 1]`、教义外缘 `[0, 3]`，后枢核 `[3, 4]`、教义外缘 `[2, 4]`，核分离而教义外缘相交。
  替换：手工给定的 6 段交替段列：前 3 段值域依次为 `[0, 3]`、`[0, 1]`、`[0, 1]`，后 3 段值域依次为 `[2, 4]`、`[3, 4]`、`[3, 4]`。

- 第 355 行 `wit_core_disjoint_zZone_overlap_not_trend`（含票面编号、未标明手给对象）
  原句：项 7a 见证：两枢核严格分离（`gapUp cdzoC1.core cdzoC2.core`），教义外缘相交（`relPos = .expansionUp`、`expandsWith = true`），`classifyTrend = none` 而非趋势。
  替换：在手工给定的两枢完成块 `finCoreDisjointZZoneOverlap6`（中枢 `cdzoC1`、`cdzoC2`）上，满足 `gapUp cdzoC1.core cdzoC2.core`、`relPos cdzoC1.zZone cdzoC2.zZone = .expansionUp`、`expandsWith cdzoC1 cdzoC2 = true`，且 `classifyTrend finCoreDisjointZZoneOverlap6 = none`。

- 第 363 行 `fiveTailNoSeed`（未标明手给对象、含后定义完成块与未证性质）
  原句：5 段段列：前 3 段成盘整完成块 `[0, 3)`，后 2 段无法再成核。
  替换：手工给定的 5 段交替段列：前 3 段值域均为 `[0, 2]`，后 2 段值域依次为 `[3, 4]`、`[5, 6]`。

- 第 372 行 `wit_alternation_no_successor_counterexample`（含票面编号、误标无后续前提加强版、未标明手给对象、含陈述外数值 3 与 5）
  原句：项 7b 反例一（无后续前提加强版）：完成块 `finFivePrefix` 分类为盘整且后方尚有未分残余段（`3 < 5`），但不存在任何起于 `3` 且 `classifyTrend` 有值的下一个完成块。
  替换：有限段列上的后继反例（针对「有未分残余段即必有下一个有分类完成块」这一有限版加强，而非无活性前提的高级中枢命题）：在手工给定的段列 `fiveTailNoSeed` 与手给完成块 `finFivePrefix` 上，`classifyTrend finFivePrefix = some .consolidation` 且 `finFivePrefix.stop < fiveTailNoSeed.length`，但不存在起于 `finFivePrefix.stop` 且 `classifyTrend` 有值的完成块 `b'`。

- 第 391 行 `zzFifteenTwoUptrends`（未标明手给对象、含后定义完成块切分）
  原句：15 段无缺口 `Zigzag Nat` 折线，可切分为首尾相接的两个上涨完成块 `[0, 7)` 与 `[7, 15)`。
  替换：由手工给定价位表 `[3, 0, 2, 1, 6, 4, 5, 4, 10, 7, 9, 8, 15, 12, 14, 13]` 构造的 15 段共端交替折线 `Zigzag Nat`。

- 第 409 行 `wit_alternation_same_kind_adjacent_blocks`（含票面编号、误标无合并与转折前提加强版、未标明手给对象）
  原句：项 7b 反例二（无合并与转折前提加强版）：存在首尾相接的两个盘整完成块，也存在 `Zigzag` 上首尾相接的两个上涨完成块，否定现行 `Finished` 上「相邻完成块类别必不相同」的无前提加强版。
  替换：有限段列上的同类相邻反例（针对「现行 `Finished` 上相邻完成块类别必不相同」这一有限版加强，而非无活性前提的高级中枢命题）：在手工给定的完成块对 `finTC6First`、`finTC6Second` 上两者首尾相接且均判为 `some .consolidation`，在手给 `Zigzag` 折线 `zzFifteenTwoUptrends` 的完成块对 `finZ15First`、`finZ15Second` 上两者首尾相接且均判为 `some .uptrend`。

## 观察

1. 两文件共核 85 条文档串与注释（`TrendTypeBasics.lean` 38 条、`TrendTypeWitnesses.lean` 47 条），须改 63 处（分别为 19 处与 44 处）。两个文件中的全部 `private theorem` 均未附文档串或行内注释，亦无任何独立 `--` 注释。
2. 两文件中均未发现 `课号:行号` 引文、缠论原文摘句、破折号或装饰性表情符号。主要问题集中在五类：模块头、节标题与部分见证夹带票号或「待证清单第 X 项」「项 7a」「项 7b」等过程编号；`TrendTypeWitnesses.lean` 中手给段列与完成块未标明手工给定，多条见证定理将具体判例写成一般规律；两条有限版后继与同类相邻反例被误标为交替性无前提加强版反例（后者对应审计线 B-23 否证）；若干文档串出现陈述中未出现的数值（如 5、3、4、7）或未证的「唯一」「盘整块」；多空对偶与段数下界条款未充分写清变换内容或适用段列类型。
3. `wit_all_down_seed_still_uptrend` 使用的是非交替段列 `allDownSeedUp6`。交替段列上同样存在成核首段方向不约束趋势方向的现象，在同文件的 `altUp6` 与 `finAltUp6` 上已有体现（首枢 `altUp6C1` 为上下上三段成核，仍判为 `some .uptrend`）。按要求不新增见证，仅在替换句中标明 `allDownSeedUp6` 为非交替段列。
4. 全部 17 条见证名称均属冻结内容，不建议改名，其中三处名称字面偏宽，已在替换文档串中补清实际语义：`wit_alternation_no_successor_counterexample` 与 `wit_alternation_same_kind_adjacent_blocks` 实际针对有限段列上的两种加强版，而非无活性前提的高级中枢命题；`wit_three_segs_overlap13_without_adjacent_no_higher_center` 实际证的是三段 `CanSeedCenter [s1, s2, s3] 0 = false`，未经过完成块粗化。
5. `TrendTypeWitnesses.lean` 中 `touchC1`、`touchC2`、`finTouchHull6` 等 44 个中间中枢与完成块定义未附文档串，均已在对应见证定理的替换句中注明其为手工给定对象。
