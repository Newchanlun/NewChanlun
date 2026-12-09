## `formal_math/Chan/Proofs/DivergenceBasics.lean`（核 31 条，改 18 处）

- 第 10 行 `module-doc`（过程词、超两句且含断言）
  原句：# 背驰与区间套基础性质

本文件收录 `Chan/Defs/Dynamics/Divergence` 及其上游力度配置的基础性质，涵盖：
1. 力度读数的前缀因果性、在线背驰按 `Chan.Defs.Path.DelayedCausal` 延迟 0 的前缀决定性（按类型成立），以及 `divJudge` 的合窗与镜像规格；
2. 趋势背驰与盘整背驰的作用域互斥，趋势背驰后比较段不退化；
3. 趋势终结三标签（`TrendEndCase`）互斥（按定义成立），情形一与情形二的位置门两两矛盾；
4. `DivGeometry.trendSide` 与 `classifyTrend` 的对齐关系；
5. 一类买卖点与独立离开段及终结三分情形一的关系、趋势转折后继分类、小转大必要条件抽取、区间套逐级嵌套与长度上界、两可延拓定理；
6. `DivConfirmed` 与 `DivTouchedCore` 回拉结论的投影抽取。

注：基线已有同题已证定理的项（如 `divTouchedCore_imp_crossedCore`、`nestedDivChain_of_strict`、
`nestedDivChain_erase`、`divJudge` 因果规格（基线 `Chan.Proofs.SecondPointCandidatesCausality.divJudge_prefix_causal`）、
在线背驰后比较段右端即当下（基线 `Chan.Proofs.DivergenceLimitsNestedRightEnd.divSegment_last_eq_now`）
与参照集四读法单调性等）不在此重写。各条的前提与结论以签名为准。
  替换：# 背驰与区间套基础性质\n\n本文件收录 `Chan.Defs.Dynamics.Divergence` 及其上游力度配置的前缀因果、作用域互斥、终结标签互斥与位置门排斥、`trendSide` 与 `classifyTrend` 对齐、一类点离开段关系、转折后继分类、小转大条件抽取、区间套单元素与成对嵌套、价格层两可延拓，以及事后确认的合取投影定理。各条的具体前提与结论以各自签名为准。

- 第 32 行 `section-doc`（票面编号、节标题与所含内容不符）
  原句：### 一、在线背驰与力度读数的前缀决定性（对应第 1 项）
  替换：### 一、力度读数与 `DivOnline` 的前缀因果及 `divJudge` 合窗与镜像规格

- 第 165 行 `divJudge_indepOfIndex`（未照实注明按定义成立）
  原句：对任意力度配方与比较档，`divJudge` 满足合窗规格 `DivJudgeIndepOfIndex`：改变连接段下标参数不改变判定结果。
  替换：对任意力度配方与比较档，`divJudge` 按定义满足 `DivJudgeIndepOfIndex`：`divJudge` 定义体忽略连接段下标参数，改变该参数不改变返回值。

- 第 389 行 `divOnline_delayedCausal`（过程词、易误读为动力学结论）
  原句：在线背驰由前缀决定：把整条历史 `H` 截到下标 `i`（含）后交给 `DivOnline`，所得读数满足
`Chan.Defs.Path.DelayedCausal` 延迟 0。自由 `DivAnalysis` 下 `DivOnline` 的输入本来就是有限前缀，
本条按类型成立，不含动力学内容；「读到当下」见基线 `divSegment_last_eq_now`。
  替换：把整条历史 `H` 截到零基下标 `i`（含）再交给 `DivOnline`，所得函数满足 `Chan.Defs.Path.DelayedCausal` 延迟 0；在自由 `DivAnalysis` 下 `DivOnline` 只接收有限前缀，本条仅按类型与截断幂等成立，不含动力学内容（后比较段右端落在当下见 `Chan.Proofs.DivergenceLimitsNestedRightEnd.divSegment_last_eq_now`）。

- 第 400 行 `section-doc`（票面编号）
  原句：### 二、趋势背驰与盘整背驰的作用域互斥（对应第 5 项）
  替换：### 二、趋势背驰与盘整背驰的作用域互斥

- 第 437 行 `section-doc`（票面编号、节标题与所含内容不符）
  原句：### 三、趋势终结三标签互斥（对应第 6 项）
  替换：### 三、趋势终结三标签互斥与情形一、二位置门排斥

- 第 439 行 `trendEndClassify_disjoint`（未照实注明按定义成立）
  原句：在同一组参数下，`trendEndClassify` 对两个不同的终结标签 `l₁ ≠ l₂` 不能同时返回 `true`。
  替换：在同一组参数下，`trendEndClassify` 对两个不同标签 `l₁ ≠ l₂` 不能同时返回 `true`；本条由 `trendEndClassify` 将单值 `Option TrendEndCase`（`confirmedCase?`）与 `some label` 判等而按定义成立，不证明三种终结条件的动力学条件本身互斥。

- 第 567 行 `divergentExit_internalReversal_gates_disjoint`（票号与过程叙述、符号与签名不直接对应）
  原句：趋势终结情形一的位置门 `endZ ≤ w.first` 与情形二的位置门 `w.last ≤ endZ` 在趋势背驰成立时不能同时成立，
不依赖 `confirmedCase?` 的分派次序；情形三与前两者的条件重叠在 #2556 登记为未决，不在此陈述。
  替换：当 `TrendDiv` 成立时，对任意自然数 `endZ`，`endZ ≤ spec.window.later.first`（`confirmedCase?` 情形一的位置门）与 `spec.window.later.last ≤ endZ`（情形二的位置门）不能同时成立；该排斥不依赖 `confirmedCase?` 的分支次序，本条不涉及情形三与前两者的关系。

- 第 577 行 `section-doc`（票面编号）
  原句：### 四、`trendSide` 与 `classifyTrend` 对齐（对应第 7 项）
  替换：### 四、`trendSide` 与 `classifyTrend` 对齐

- 第 632 行 `trendSide_sameScope_eq_classifyTrend`（返回类型表述不精确）
  原句：当分解 `d` 在 `(since, n)` 上的作用域中枢列表 `sameScope d since n` 与完成块 `b` 的中枢列表 `b.centers` 相等时，`trendSide` 与 `classifyTrend` 同输出。
  替换：当分解 `d` 的作用域中枢列表 `sameScope d since n` 与完成块 `b` 的中枢列表 `b.centers` 相等时，`trendSide side (sameScope d since n)` 与 `decide (classifyTrend b = some (trendKind side))` 相等。

- 第 640 行 `section-doc`（票面编号、节标题偏宽）
  原句：### 五、一类点与终结三分、转折后继分类、小转大必要条件、区间套嵌套与两可延拓（对应第 8 项）
  替换：### 五、一类点与终结情形一、转折后继分类、小转大条件抽取、区间套嵌套与价格层两可延拓

- 第 783 行 `smallDivTriggersBigTurn_implies_sublevel_third`（位置边界表述与陈述不符）
  原句：若 `SmallDivTriggersBigTurn` 返回 `true`，则可由定义抽取出 `small < big`、小级事后确认背驰、大级 `oldTrend?` 转折跨度，以及该跨度内最后一个次级中枢上在转折起点之后的反向第三类事件（对应 `subBreak ... thirdOnly := true` 门）。
  替换：若 `SmallDivTriggersBigTurn` 返回 `true`，则按定义可展开得到 `small < big`、`h.length - 1 ≤ turn`、存在 `n < tail.length` 使 `tail.take (n + 1)` 满足小级 `DivConfirmed`，以及大级与次级延拓帧 `g`、`sub`、大级 `oldTrend? g.stage side turn = some span`（满足 `span.first ≤ spec.window.later.first`）和该跨度内最后一个次级中枢 `z` 上的反向离开下标 `i` 与回试段 `retest`（满足 `h.length - 1 ≤ retest.source.last`，对应 `subBreak` 在 `thirdOnly := true` 下的条件）。

- 第 841 行 `nestedDivChain_singleton_iff`（未照实注明按定义成立）
  原句：单元素链满足主口径区间套 `NestedDivChain`，当且仅当该项满足 `DivSegment`。
  替换：对单元素链 `[(k, s)]`，`NestedDivChain` 按定义与 `DivSegment` 的布尔返回值相等（无相邻对与尾项约束）。

- 第 849 行 `strictNestedDivChain_singleton_iff`（未照实注明按定义成立）
  原句：单元素链满足严格口径区间套 `StrictNestedDivChain`，当且仅当该项满足 `DivSegment`。
  替换：对单元素链 `[(k, s)]`，`StrictNestedDivChain` 按定义与 `DivSegment` 的布尔返回值相等（无相邻对与尾项约束）。

- 第 1140 行 `divOnline_two_way_extension`（函数名明确度与元话语收紧）
  原句：两可延拓（自由 `DivAnalysis` 下可陈述的价格层版本）：在线背驰成立时，同一分析帧的末枢 `z` 上，
既有全部样本落入闭核且使落核确认成立的非空延拓 `tail₁`；也对任意长度 `m` 有全部样本严格越过
离开侧核沿的延拓 `tail₂`，其每个前缀都不获事后确认。「延拓出下一个中枢」须固定分析器，此处不陈述。
  替换：同一分析帧末枢上的价格层两可延拓：当 `DivOnline` 成立时，存在 `analyse depth h = some f` 与其作用域末枢 `z`，使得既有非空尾段 `tail₁` 其全部样本满足 `touches z` 且 `DivTouchedCore` 为 `true`，又对任意长度 `m` 存在长度为 `m` 的尾段 `tail₂` 其全部样本严格越过离开侧核沿 `edge side z.core` 且对任意 `n` 有 `DivConfirmed` 在 `tail₂.take n` 上为 `false`；本条在自由 `DivAnalysis` 上只陈述价格层延拓，不陈述延拓出下一个中枢。

- 第 1189 行 `section-doc`（票面编号）
  原句：### 六、事后确认回拉结论的投影抽取（对应第 9 项循环性机检呈现）
  替换：### 六、事后确认定义的合取分量投影

- 第 1221 行 `divConfirmed_return_by_projection`（未明确注明仅为定义合取分量）
  原句：对任意输入，`DivConfirmed = true` 经定义投影即可直接得到在线背驰成立以及延拓 `tail` 存在样本不再严格越过末枢离开侧核沿。
  替换：按 `DivConfirmed`（经 `DivGeometry.confirmedBy`）定义直接展开合取分量可得：若 `DivConfirmed = true`，则 `DivOnline = true` 且存在分析帧 `f` 与其作用域末枢 `z`，使得 `tail` 存在样本不再严格越过离开侧核沿 `edge side z.core`；本条仅为定义分量投影，不是动力学推导。

- 第 1234 行 `divTouchedCore_return_by_projection`（未明确注明仅为定义合取分量）
  原句：对任意输入，`DivTouchedCore = true` 经定义投影即可直接得到在线背驰成立以及延拓 `tail` 存在样本落入末枢闭核。
  替换：按 `DivTouchedCore`（经 `DivGeometry.confirmedBy`）定义直接展开合取分量可得：若 `DivTouchedCore = true`，则 `DivOnline = true` 且存在分析帧 `f` 与其作用域末枢 `z`，使得 `tail` 存在样本满足 `touches z`（落入末枢闭核）；本条仅为定义分量投影，不是动力学推导。

## `formal_math/ChanTest/DivergenceWitnesses.lean`（核 46 条，改 46 处）

- 第 13 行 `module-doc`（票面编号、过程词、超两句且含断言）
  原句：# 背驰与区间套见证、反例与账本夹具

本文件收录 FM-41 对应的具体见证、边界反例、前提可满足实例与补充夹具，涵盖：
1. 卖侧（上涨趋势背驰）的 `DivFrame` 夹具、同前缀双延拓 `DivConfirmed` 分离见证与情形一终结见证（对应第 2、5、6、8a、11 项）；
2. 原始价格序列不等于段端点、正变差与速度斜率类力度均不退化的多点 `DivFrame` 夹具及跨级别区间套双层夹具（对应第 8d、11 项）；
3. 趋势终结三标签均不成立的非平凡不穷尽见证（对应第 6 项）；
4. `trendSide` 与 `classifyTrend` 在作用域未对齐时的两类反例见证（对应第 7 项）；
5. 无独立离开段排除一类点、以及一类点成立但不自动推出情形一的边界见证（对应第 8a 项）；
6. 小转大次级三类点非充分性见证，以及自由 `DivAnalysis` 下小级背驰加转折不自动蕴含次级三类点的见证（对应第 8c 项）；
7. 创新极值与力度减弱独立的全部四种布尔组合见证（对应第 8e 项）；
8. 下跌两枢在线趋势底背驰后未回拉第二中枢、在下方形成第三下跌中枢并续跌触发二次在线底背驰的判例见证（对应第 9a、9e 项）；
9. 创新极值四参照集读法补齐真值向量 `1101` 的分离见证（对应第 10 项）；
10. 目标陈述文件各带前提定理的前提可满足见证。

所有证明体均在内核中闭合，无未完证明或禁用构造。
  替换：# 背驰与区间套见证、反例与账本夹具\n\n本文件收录 `Chan.Proofs.DivergenceBasics` 相关主题的手给账本夹具、具体见证、边界反例与前提可满足实例，涵盖事后确认非前缀决定、卖侧情形一终结与一卖、多点力度与双层区间套、终结三标签不穷尽、无独立离开段与同历史一卖边界、`trendSide` 与 `classifyTrend` 对齐反例、小转大分离、创新极值与力度减弱四种组合、两枢底背驰后继第三中枢、参照集 `1101` 真值向量及前提可满足核验。各条所证的具体输入与函数读数以各自签名为准。

- 第 39 行 `singleFrameAnalysis`（辅助定义漏写条件与缺省返回值、未标手给）
  原句：辅助构造：在规则 `rule` 下按精确价格序列匹配返回单个 `DivFrame`。
  替换：手给分析器辅助构造：在规则 `rule` 下，仅当查询层深 `k = depth` 且价格序列 `h = h₀` 时返回 `some f`（经类型传递），其余输入均返回 `none`。

- 第 47 行 `pairFrameAnalysis`（辅助定义漏写条件、优先分支与缺省返回值、未标手给）
  原句：辅助构造：在规则 `rule` 下按两个不同价格序列返回对应 `DivFrame`。
  替换：手给分析器辅助构造：在规则 `rule` 下，仅当 `k = depth` 时依次匹配 `h = h₁`（返回 `some f₁`）与 `h = h₂`（返回 `some f₂`，若 `h₁ = h₂` 则优先返回 `f₁`），其余输入均返回 `none`。

- 第 58 行 `twoDepthAnalysis`（辅助定义漏写优先分支与缺省返回值、未标手给）
  原句：辅助构造：在同一历史前缀上按两个不同层深返回对应 `DivFrame`。
  替换：手给分析器辅助构造：仅当价格序列 `h = h₀` 时依次匹配层深 `k = d₁`（返回 `some f₁`）与 `k = d₂`（返回 `some f₂`，若 `d₁ = d₂` 则优先返回 `f₁`），其余输入均返回 `none`。

- 第 69 行 `mkMultiSeg`（辅助定义描述与定义体不符、未标手给）
  原句：辅助构造：构造跨多格的原始有理数价格段。
  替换：手给段辅助构造：经 `Seg.ofBounds` 按给定的方向 `d`、闭来源跨度 `[i, j]`（`i ≤ j`）、价格包络 `[lo, hi]` 与出入口端价 `en`、`ex` 构造 `Seg ℚ`。

- 第 74 行 `fm41AnyBlockRule`（辅助定义漏写不满足时的返回值）
  原句：通用手给规则：任意合法非空窗口 `[i, j)` 均返回级别 0 且已确认。
  替换：手给块规则：当且仅当 `i < j ∧ j ≤ xs.length` 时 `rank` 返回 `some 0`、`confirmed` 返回 `true`；否则 `rank` 返回 `none`、`confirmed` 返回 `false`。

- 第 79 行 `section-doc`（票面编号、未标手给）
  原句：### 一、卖侧（上涨趋势背驰）夹具、同前缀双延拓与情形一见证（第 2、5、6、8a、11 项）
  替换：### 一、手给卖侧上涨趋势夹具、同前缀双延拓与情形一见证

- 第 81 行 `sellTrendH`（未标手给、未注明零基）
  原句：卖侧（上涨趋势背驰）前缀价格序列（9 点）：段 0 至 2 成核 `[2, 4]`（外缘 `[1, 5]`），段 3 连接段 `2 → 12`（幅度 10），
段 4 至 6 成核 `[10, 12]`（外缘 `[9, 13]`），开放离开段 `[7, 8]` 为 `10 → 16`（幅度 6，创新高 16 且越过核上沿 12）。
  替换：手给 9 点价格序列 `[4, 1, 5, 2, 12, 9, 13, 10, 16]`（零基下标 0 至 8）：前 8 点经 `legs` 生成的零基段 0 至 2 成核 `[2, 4]`（外缘 `[1, 5]`）、段 3 为 `2 → 12`（端点差 10）、段 4 至 6 成核 `[10, 12]`（外缘 `[9, 13]`），末两采样（零基下标 7 至 8）为 `10 → 16`（端点差 6，高点 16 高于 12）。

- 第 92 行 `sellTrendDivFrame`（未标手给）
  原句：卖侧（上涨趋势背驰）`DivFrame` 夹具（深度 1、规则 `noCapRule`、`opened := some 7`）。
  替换：手给 `DivFrame` 夹具（规则 `noCapRule`、深度 1、价格列 `sellTrendH`、`opened := some 7`，底层分解 `sellTrendStage` 由 `openStage` 手工构造）。

- 第 123 行 `wit_divConfirmed_not_prefix_determined`（票面编号、未标手给、函数名明确度）
  原句：第 2 项具体见证（卖侧上涨趋势场景）：在同一前缀 `sellTrendH` 上在线背驰为真；
延拓 `[12]` 使落核确认 `DivTouchedCore` 与越沿确认 `DivConfirmed` 均为真；
延拓 `[17, 12]`（先刷新高点）与 `[14]`（未回核沿）均使 `DivConfirmed` 为假。
同时核验固定 `since = 0` 上 `TrendDiv = true` 而 `ConsolDiv = false`（满足第 5 项前提）。
  替换：手给输入见证（手给价格前缀 `sellTrendH`、手给单帧分析器 `sellTrendAnalysis`、手给端点差配置 `sellTrendSpec`，规则 `noCapRule`、深度 1、`since = 0`、方向 `.up`、严格档 `.strict`）：两手给中枢核为 `[2, 4]` 与 `[10, 12]`，`trendWindow?` 为 `some`，`TrendDiv = true`、`ConsolDiv = false`、`DivOnline = true`；同一前缀接尾段 `[12]` 时 `DivTouchedCore` 与 `DivConfirmed` 均为 `true`，接 `[17, 12]` 或 `[14]` 时 `DivConfirmed` 均为 `false`。

- 第 140 行 `sellTrendExtH`（文档串超出所注声明、未标手给）
  原句：卖侧上涨趋势加上回拉尾段 `[12]` 后的延拓价格列与完成块帧（用于情形一终结与一卖对齐核验）。
  替换：手给 10 点延拓价格序列 `sellTrendH ++ [12]`（供下方手给延拓分解 `sellTrendExtStage` 与帧 `sellTrendExtFrameAny` 使用）。

- 第 232 行 `wit_sellTrend_divergentExit_and_firstSell`（未标手给、表述过简）
  原句：卖侧情形一终结与一卖同位见证，同时满足 `confirmedCase_divergentExit_has_independent_exit`
与 `trendEndClassify_disjoint` 的全部前提。
  替换：手给输入见证（规则 `fm41AnyBlockRule`、手给双帧分析器 `sellTrendPairAnalysis`、深度 1、`since = 0`、手给前缀 `sellTrendH`、尾段 `[12]`、方向 `.up`、手给配置 `sellTrendSpec`、严格档 `.strict`）：`confirmedCase?` 返回 `some .divergentExit`，`trendEndClassify` 对 `.divergentExit` 为 `true` 且对 `.internalReversal` 与 `.reverseThird` 均为 `false`，手给完成块满足 `sellTrendExtC2.stop < sellTrendExtFinished.stop`，且手给延拓分解 `sellTrendExtStage` 在切点 8 处配端点差严格档 `divJudge` 满足 `isFirstSell = true`。

- 第 248 行 `section-doc`（票面编号、未标手给）
  原句：### 二、非退化多点原始价格 `DivFrame` 与跨级别区间套夹具（第 8d、11 项）
  替换：### 二、手给多点价格 `DivFrame` 与双层区间套夹具

- 第 250 行 `multiBarH`（未标手给、力度表述未指明配置、未注明零基）
  原句：21 点多格原始价格序列：每段跨 2 至 4 格，内部含折返采样点，段端点不等于全部原始价格采样。
段 0 至 2（下标 0 至 6）成核 `[2, 4]`（外缘 `[1, 5]`）；段 3（下标 6 至 10：`2, 7, 5, 10, 14`）为连接段 `b`；
段 4 至 6（下标 10 至 16）成核 `[12, 14]`（外缘 `[11, 16]`）；
开放离开段 `c`（下标 16 至 20：`12, 15, 13, 17, 18`）创新高 18 且力度弱于 `b`。
  替换：手给 21 点价格序列（零基下标 0 至 20）：供下方手给段表 `multiBarSteps` 使用，其中零基段 0 至 2（下标 0 至 6）成核 `[2, 4]`（外缘 `[1, 5]`），段 3（下标 6 至 10，采样 `2, 7, 5, 10, 14`）为前比较段，段 4 至 6（下标 10 至 16）成核 `[12, 14]`（外缘 `[11, 16]`），开放段（下标 16 至 20，采样 `12, 15, 13, 17, 18`）在下方三组手给力度配置下读数均严格小于前段。

- 第 273 行 `multiBarDivFrame`（未标手给）
  原句：非退化多点原始价格序列 `DivFrame` 夹具（深度 1、`opened := some 16`）。
  替换：手给 `DivFrame` 夹具（规则 `noCapRule`、深度 1、价格列 `multiBarH`、`opened := some 16`，底层分解 `multiBarStage` 由 `openStage` 手工构造）。

- 第 307 行 `multiBarSegC`（未标手给）
  原句：用于测斜率的完成离开段 `c`（下标 16 至 20，由 12 到 18，历时 4 格，斜率 `3 / 2`）。
  替换：手给向上段 `Seg ℚ`（零基跨度 `[16, 20]`，端价由 12 至 18，历时 4 格，`segSlope` 读数为 `3 / 2`）。

- 第 314 行 `multiBarLowSteps`（错称段表为分解帧、未标手给）
  原句：在 `multiBarH` 上的底层（深度 0）细粒度分解帧：包含真子跨度 `[18, 20]`（位于顶层背驰段 `[16, 20]` 内部且右端钉在当下 20）。
  替换：手给 3 段底层段表 `List (Seg ℚ)`（零基跨度依次为 `[16, 17]`、`[17, 18]`、`[18, 20]`，供下方手给深度 0 帧 `multiBarLowFrame` 在 `multiBarH` 上构造真子跨度 `[18, 20]`）。

- 第 336 行 `multiBarNestAnalysis`（未标手给、漏写缺省返回值）
  原句：跨级别双层分析器：深度 1 为 `multiBarDivFrame`，深度 0 为 `multiBarLowFrame`。
  替换：手给双层分析器（规则 `noCapRule`）：仅在价格列为 `multiBarH` 时于深度 1 返回 `some multiBarDivFrame`、于深度 0 返回 `some multiBarLowFrame`，其余输入返回 `none`。

- 第 340 行 `wit_fixture_multibar_nondegenerate_and_nested`（未标手给、区间套链所配配置未指明）
  原句：非退化多点夹具与跨级别区间套夹具见证：
端点差与正变差读数互不退化（`(12, 6)` 对 `(14, 8)`），单位速度正变差 `(14, 11)` 与段斜率 `(3, 3 / 2)` 均非退化，
三种配方均使 `TrendDiv` 为真；且深度 1 与深度 0 构成满足 `StrictNestedDivChain` 与 `NestedDivChain` 的双层区间套链。
  替换：手给多点夹具与双层区间套见证（手给价格列 `multiBarH`、手给双层分析器 `multiBarNestAnalysis`、规则 `noCapRule`、方向 `.up`、严格档 `.strict`）：`evalForce` 在端点差 `multiBarSpecEp` 上读得 `(some 12, some 6)`、在价格正变差 `multiBarSpecPv` 上读得 `(some 14, some 8)`、在单位速度正变差 `multiBarSpecSpd` 上读得 `(some 14, some 11)`，手给段 `multiBarSegB` 与 `multiBarSegC` 的 `segSlope` 为 `3` 与 `3 / 2`；三组配置在深度 1、`since = 0` 上均使 `TrendDiv = true`，且 `multiBarSpecPv` 在链 `[(1, [16, 20]), (0, [18, 20])]` 上使 `DivSegment`（深度 1 跨度 `[16, 20]`）、`NestedDivChain` 与 `StrictNestedDivChain` 均为 `true`。

- 第 362 行 `section-doc`（票面编号、节标题覆盖不全）
  原句：### 三、趋势终结三标签不穷尽见证（第 6 项）与无独立 c 段一类点边界见证（第 8a 项）
  替换：### 三、趋势终结三标签不穷尽与一类点边界手给见证

- 第 364 行 `nonExhPreH`（点数与声明体不符、文档串超出所注声明、未标手给）
  原句：非背驰上涨趋势接盘整完成块的价格序列（12 点）：
段 0 至 2 成核 `[2, 4]`；段 3 连接段 `2 → 10`（幅度 8）；段 4 至 6 成核 `[8, 10]`；
段 7 离开段 `8 → 19`（幅度 11 > 8，不背驰）；随后段 8 至 10（`19 → 13 → 16 → 14`）构成新盘整块（核 `[14, 16]`，位于 C2 之上故无向下三类点）。
  替换：手给 9 点前缀价格序列 `[4, 1, 5, 2, 10, 7, 11, 8, 19]`（零基下标 0 至 8）：前 8 点经 `legs` 生成的零基段 0 至 2 成核 `[2, 4]`、段 3 为 `2 → 10`（端点差 8）、段 4 至 6 成核 `[8, 10]`，末两采样（零基下标 7 至 8）为 `8 → 19`（端点差 11）；接手给尾段 `nonExhTail = [13, 16, 14]` 构成 12 点序列 `nonExhFullH`，其中零基段 8 至 10 成核 `[14, 16]`。

- 第 490 行 `wit_trendEndClassify_nonexhaustive`（票面编号、未标手给）
  原句：第 6 项不穷尽见证（并满足第 8b 项 `oldTrend?` 前提）：延拓后已形成相邻上涨完成块与盘整完成块、
`oldTrend?` 在转折点 8 非空，但 `trendEndClassify` 对三个终结标签均返回 `false`（`confirmedCase? = none`）。
  替换：手给输入不穷尽见证（规则 `fm41AnyBlockRule`、手给双帧分析器 `nonExhAnalysis`、手给前缀 `nonExhPreH` 与尾段 `nonExhTail`、手给配置 `nonExhSpec`，深度 1、`since = 0`、方向 `.up`、严格档 `.strict`）：手给延拓分解 `nonExhFullStage` 中相邻完成块 `nonExhFinA` 与 `nonExhFinB` 分别由 `classifyTrend` 判为 `some .uptrend` 与 `some .consolidation` 且 `nonExhFinA.stop = nonExhFinB.first`，`oldTrend? nonExhFullStage .up 8 = some [0, 8]`，而 `confirmedCase? = none` 且 `trendEndClassify` 对三个 `TrendEndCase` 标签均返回 `false`。

- 第 506 行 `noExitFin`（未标手给）
  原句：无独立离开段 `c` 的两枢上涨完成块（`stop = sellTrendC2.stop = 7`）。
  替换：手给两枢上涨完成块 `Finished sellTrendSteps`（`first = 0`、`stop = sellTrendC2.stop = 7`，末枢之后无独立离开段）。

- 第 539 行 `wit_firstPoint_and_confirmedCase_boundaries`（票面编号、见证名与所证范围不完全相符未说明）
  原句：第 8a 项边界见证（手给输入）：在无独立离开段（`noExitFin.stop = sellTrendC2.stop = 7`）的上涨趋势完成块上，
即使使用常真力度判定 `constTrueJudge`，`isFirstSell noExitStage constTrueJudge 7` 仍为 `false`。
  替换：手给输入边界见证（手给完成块 `noExitFin` 与分解 `noExitStage`、手给常真力度判定 `constTrueJudge`）：`classifyTrend noExitFin = some .uptrend`、末枢为 `sellTrendC2` 且 `noExitFin.stop ≤ sellTrendC2.stop`（二者皆为 7，无独立离开段），在切点 7 处 `isFirstSell noExitStage constTrueJudge 7 = false`；本条仅核验 `isFirstSell` 边界，不含 `confirmedCase?` 断言（同历史一卖与 `confirmedCase?` 边界见下方 `wit_sameHistory_firstSell_not_divergentExit`）。

- 第 611 行 `wit_sameHistory_firstSell_not_divergentExit`（混称 ForceSpec 与 ForceRecipe、未点明手给分析器）
  原句：同历史边界见证（手给输入）：在同一完整历史 `sellTrendH ++ [12, 17]`、同一延拓帧与同一端点差配方 `sellTrendSpec` 上，
切点 8 的 `isFirstSell` 为 `true`（前缀 `sellTrendH` 的 `TrendDiv` 亦为 `true`），
但因尾段刷新高点 17 破坏 `DivConfirmed`，`confirmedCase?` 为 `none`（不是情形一）。
  替换：手给输入同历史边界见证（规则 `fm41AnyBlockRule`、手给双帧分析器 `sellTrendBreakAnalysis`、手给前缀 `sellTrendH` 与尾段 `sellTrendBreakTail = [12, 17]`、深度 1、`since = 0`、方向 `.up`、严格档 `.strict`）：在延拓帧上以与 `sellTrendSpec` 同一端点差配方的 `divJudge` 判得切点 8 处 `isFirstSell`（经 `Option.map`）为 `some true`，前缀上 `TrendDiv = true`，但尾段含高于前高 16 的 17 使 `DivConfirmed = false` 且 `confirmedCase? = none`。

- 第 626 行 `section-doc`（票面编号）
  原句：### 四、`trendSide` 与 `classifyTrend` 对齐失败的反例见证（第 7 项）
  替换：### 四、`trendSide` 与 `classifyTrend` 对齐及未对齐手给反例

- 第 628 行 `singleCenterFin`（未标手给、段范围表述歧义）
  原句：单枢完成块（段 0 至 3 覆盖 `sellTrendC1`），用于构造「块为盘整但同作用域账本含两枢」的不对齐反例。
  替换：手给单枢完成块 `Finished sellTrendSteps`（`first = 0`、`stop = 4`，覆盖零基段 0 至 3，中枢表为 `[sellTrendC1]`），用于构造块为盘整而同作用域账本含两枢的未对齐反例。

- 第 638 行 `wit_trendSide_classifyTrend_alignment_and_counterexamples`（票面编号、未标手给、细节措辞不精确）
  原句：第 7 项对齐条件不成立时的两类反例：
1. `noExitStage` 在 `marks = [0, 7]` 下，当查询长度 `n = 9` 时（末段下标 6 的 `source.last = 7`，满足 `7 + 1 < 9`），
   `sameScope noExitStage 0 9 = []` 被切点清空，此时 `classifyTrend noExitFin = some .uptrend` 而 `trendSide .up (sameScope noExitStage 0 9) = false`；
2. `sellTrendStage` 在无切点作用域下含两枢 `[sellTrendC1, sellTrendC2]`，而子块 `singleCenterFin` 仅含单枢，
   此时 `classifyTrend singleCenterFin = some .consolidation` 而 `trendSide .up (sameScope sellTrendStage 0 9) = true`；
3. 对齐成立时（`sameScope sellTrendStage 0 9 = noExitFin.centers`）二者同输出为 `true`。
  替换：手给输入对齐与未对齐反例见证（手给分解 `noExitStage`、`sellTrendStage` 与手给完成块 `noExitFin`、`singleCenterFin`）：在 `noExitStage`（切点 `[0, 7]`）上取 `since = 0`、`n = 9`，因零基段 6 的 `source.last = 7` 满足 `7 + 1 < 9`，`sameScope noExitStage 0 9 = []` 且 `trendSide .up [] = false`，而 `classifyTrend noExitFin = some .uptrend`；在 `sellTrendStage`（切点 `[0]`）上 `sameScope sellTrendStage 0 9 = [sellTrendC1, sellTrendC2]` 且 `trendSide .up` 为 `true`，而单枢完成块 `singleCenterFin` 的 `classifyTrend = some .consolidation`；当 `sameScope sellTrendStage 0 9 = noExitFin.centers` 时，`trendSide .up (sameScope sellTrendStage 0 9) = decide (classifyTrend noExitFin = some (trendKind .up))`（二者皆为 `true`）。

- 第 655 行 `section-doc`（票面编号、过程词）
  原句：### 五、小转大非充分性与自由 `DivAnalysis` 强版分离见证（第 8c 项）
  替换：### 五、小转大条件分离与前提可满足手给见证

- 第 657 行 `sellTrendPreStage0`（错称分解为帧、描述不准确、未标手给）
  原句：把卖侧背驰帧放到深度 0（仅改层深字段）以充当小级别背驰帧。
  替换：手给深度 0 分解 `Decomposition ℚ`（规则 `fm41AnyBlockRule`、段表 `sellTrendSteps`、切点 `[0]`、两枢 `[sellTrendC1, sellTrendC2]`），供下方手给深度 0 帧 `sellTrendPreFrame0` 使用。

- 第 700 行 `smallTurnTail`（点数与声明体不符、未标手给）
  原句：复用 `sellTrendH` 配延拓 `[12, 16, 14]`：长度 12，前 9 点在线背驰并在第 1 步延拓 `[12]` 获 `DivConfirmed`。
  替换：手给 3 点延拓尾段 `[12, 16, 14]`：接在手给 9 点前缀 `sellTrendH` 后构成 12 点序列 `smallTurnFullH`，其首元素前缀 `smallTurnTail.take 1 = [12]` 供下方手给小转大分离见证使用。

- 第 825 行 `noBigTurnW3Analysis`（辅助定义描述比定义体窄、未标手给）
  原句：在 `Fm83Turn.analyseW3` 的大级延拓帧位置去掉大级转折（返回 `none`），保持小级确认背驰与次级反向三类点不变，
用于见证次级反向三类点加小级背驰不是大级转折的充分条件。
  替换：手给分析器（规则 `Chan.Audit.Separation.Fm83Turn.anySeededRule`）：当层深 `k = 1` 时恒返回 `none`，其余层深直接返回 `Chan.Audit.Separation.Fm83Turn.analyseW3 k h`。

- 第 832 行 `wit_smallToBig_separation_and_premise`（票面编号、过程词、未标手给、第 2 点断言超出合取项）
  原句：第 8c 项自由 `DivAnalysis` 强版分离见证、非充分性见证与前提可满足见证：
1. 在 `smallTurnNoSubThirdAnalysis` 上，深度 0 出现 `DivConfirmed = true` 且深度 1 出现 `oldTrend? = some [0, 8]`，
   但次级延拓帧无满足条件的反向三类点，`SmallDivTriggersBigTurn = false`；
2. 在 `noBigTurnW3Analysis` 上，小级 `DivConfirmed = true` 且次级最后中枢出现反向三类点（同 `analyseW3`），
   但大级无转折认证，`SmallDivTriggersBigTurn = false`；
3. 复用基线 `Chan.Audit.Separation.Fm83Turn.analyseW3` 确认 `SmallDivTriggersBigTurn = true` 的前提可满足实例。
  替换：手给输入小转大分离与前提可满足见证：其一，在手给分析器 `smallTurnNoSubThirdAnalysis`（规则 `fm41AnyBlockRule`、手给前缀 `sellTrendH`、尾段 `smallTurnTail`、配置 `sellTrendSpec`，方向 `.up`、严格档 `.strict`）上，深度 0 对 `smallTurnTail.take 1` 满足 `DivConfirmed = true` 且深度 1 的 `oldTrend? smallTurnBigFrame.stage .up 8 = some [0, 8]`，但深度 0 延拓帧 `smallTurnSubNoCenterFrame` 上 `subBreak ... [0, 8] 8 .down true = false` 且 `SmallDivTriggersBigTurn`（`small = 0, big = 1, since = 0, turn = 8`）为 `false`；其二，在手给分析器 `noBigTurnW3Analysis`（对深度 1 返回 `none`、其余层深沿用 `Chan.Audit.Separation.Fm83Turn.analyseW3`）上，深度 0 存在前缀延拓满足 `DivConfirmed = true`，但 `SmallDivTriggersBigTurn`（`small = 0, big = 1, since = 0, turn = 13`）为 `false`；其三，同一输入换用 `Chan.Audit.Separation.Fm83Turn.analyseW3` 时 `SmallDivTriggersBigTurn = true`。

- 第 858 行 `section-doc`（票面编号、未标手给）
  原句：### 六、创新极值与力度减弱独立的四种组合见证（第 8e 项）
  替换：### 六、创新极值与力度减弱四种布尔组合手给见证

- 第 871 行 `wit_extreme_force_four_combinations`（票面编号、未标手给、漏写方向）
  原句：第 8e 项见证：在同一比较窗 `[0, 1]` 与 `[2, 3]` 及同一端点差力度配置 `indepSpec` 上，
`(MakesNewExtreme, forceWeaker)` 的全部四种布尔组合 `(T, T)`、`(T, F)`、`(F, T)`、`(F, F)` 均各有具体价格序列实现，
且严格档与非严格档的结果一致。
  替换：手给输入见证（手给窗口 `indepWin` 含零基跨度 `[0, 1]` 与 `[2, 3]`、手给端点差配置 `indepSpec`、方向 `.up`）：四条手给价格序列 `indepHTT`、`indepHTF`、`indepHFT`、`indepHFF` 依次使 `(MakesNewExtreme, forceWeaker)` 取遍 `(true, true)`、`(true, false)`、`(false, true)`、`(false, false)`，且 `.strict` 与 `.nonStrict` 两档结果一致。

- 第 889 行 `section-doc`（票面编号、未标手给）
  原句：### 七、背了又背与两枢底背驰不回拉而形成第三下跌中枢判例（第 9a、9e 项）
  替换：### 七、下跌两枢在线底背驰后未确认并继以第三下跌中枢与二次底背驰的手给见证

- 第 891 行 `backH1`（未标手给、未注明零基）
  原句：下跌两枢在线底背驰前缀 `backH1`（9 点）：
段 0 至 2 成核 `[26, 28]`（外缘 `[25, 29]`）；段 3 连接段 `28 → 18`（幅度 10）；
段 4 至 6 成核 `[18, 20]`（外缘 `[17, 21]`，与第一枢严格下移分离）；
开放离开段 `[7, 8]` 为 `20 → 14`（幅度 6 < 10，创新低 14 且低于第二枢核下沿 18）。
  替换：手给 9 点下跌前缀价格序列 `[26, 29, 25, 28, 18, 21, 17, 20, 14]`（零基下标 0 至 8）：前 8 点经 `legs` 生成的零基段 0 至 2 成核 `[26, 28]`（外缘 `[25, 29]`）、段 3 为 `28 → 18`（向下端点差 10）、段 4 至 6 成核 `[18, 20]`（外缘 `[17, 21]`），末两采样（零基下标 7 至 8）为 `20 → 14`（向下端点差 6，低于 18）。

- 第 897 行 `backTail`（未标手给、归属表述不清）
  原句：延拓尾段 `backTail = [16, 13, 15, 11]`：全程最高点 16 < 18（第二枢核下沿），
从未回拉第二枢，反而在下方形成第三下跌中枢（核 `[14, 15]`、外缘 `[13, 16]`，与第二枢外缘 `[17, 21]` 严格分离），
并在开放段 `[11, 12]`（`15 → 11`，幅度 4 < 6）上再次触发在线趋势底背驰。
  替换：手给 4 点延拓尾段 `[16, 13, 15, 11]`：所有样本均严格小于 18（`back1C2.core.lo`）；拼在 `backH1` 后构成 13 点序列 `backH2`，供下方手给帧 `backFrame2` 构造核 `[14, 15]`（外缘 `[13, 16]`）的第三中枢 `back2C3` 与零基开放跨度 `[11, 12]`（`15 → 11`，向下端点差 4）。

- 第 975 行 `wit_double_divergence_and_third_center_case`（票面编号、未标手给、函数名明确度）
  原句：第 9a、9e 项判例见证：同一条下跌路径在两枢前缀 `backH1` 上触发在线趋势底背驰，
延拓 `backTail` 未回拉第二中枢核下沿 18（`DivConfirmed = false`），反而在下方走出严格下移的第三下跌中枢，
并在延拓前缀 `backH2` 上再次触发在线趋势底背驰（背了又背）。
  替换：手给输入见证（规则 `noCapRule`、手给双帧分析器 `backAnalysis`、手给前缀 `backH1` 与尾段 `backTail`、手给配置 `backSpec1` 与 `backSpec2`，深度 1、`since = 0`、方向 `.down`、严格档 `.strict`）：`back1C2.core.lo = 18`、`back2C3.core = [14, 15]`，前缀两枢满足 `trendSide .down = true` 且 `TrendDiv` 与 `DivOnline` 均为 `true`；`backTail` 全部样本小于 18 且 `DivConfirmed = false`；延拓序列 `backH2` 上三枢满足 `trendSide .down = true`，且配 `backSpec2` 时 `TrendDiv` 与 `DivOnline` 再次均为 `true`。

- 第 990 行 `section-doc`（票面编号、过程词）
  原句：### 八、创新极值参照集四读法补齐真值向量 `1101`（第 10 项）
  替换：### 八、创新极值参照集四读法真值向量 `1101` 手给见证

- 第 992 行 `extRef1101H`（文档串超出所注声明、未标手给）
  原句：与 `ChanTest.Fm2556ExtremeRefWitnesses` 互补的真值向量 `1101` 价格序列与窗口：
锚覆盖 `[0, 3]` 早于走势起点 `trendStart = 2` 且含高点 25，使 C1、C2、C4 为真而 C3 为假。
  替换：手给 6 点价格序列 `[18, 25, 18, 22, 19, 24]`（零基下标 0 至 5）：配下方手给抽象窗口 `extRef1101W`（锚覆盖 `[0, 3]` 含高点 25、前段 `[2, 3]`、后段 `[4, 5]`）与 `trendStart = 2`，用于见证真值向量 `1101`。

- 第 998 行 `wit_extremeRef_1101_c4_true_c3_false`（票面编号、过程词、未标明价格列手给与参数）
  原句：第 10 项补缺见证（真值向量 `1101`，分离 `C4 = true` 与 `C3 = false`）：窗口 `extRef1101W` 是手给的抽象窗，
锚覆盖早于前比较段起点。由分解生成的趋势窗上锚覆盖落在两比较段之间，`c2_imp_c3_of_cover_within` 给出 C2 蕴含 C3，
这一向量在那里不可达。
  替换：手给输入分离见证（手给价格列 `extRef1101H`、手给抽象窗口 `extRef1101W`、`trendStart = 2`、方向 `.up`）：`makesNewExtremeWith` 在 `.earlierOnly`（C1）、`.betweenSegments`（C2）、`.earlierAndCover`（C3）、`.sinceTrendStart`（C4）上依次返回 `true`、`true`、`false`、`true`（真值向量 `1101`）；`extRef1101W` 的锚覆盖 `[0, 3]` 早于前比较段起点 2，在锚覆盖落于 `[w.earlier.first, w.later.first]` 的窗口上，由 `c2_imp_c3_of_cover_within` 有 C2 蕴含 C3，该向量不可达。

- 第 1008 行 `section-doc`（票面编号、过程词）
  原句：### 九、第 1 项与各带前提目标陈述的前提可满足见证
  替换：### 九、前缀因果与镜像规格的前提可满足手给见证

- 第 1010 行 `pathA`（票面编号、文档串超出所注声明、未标手给）
  原句：两条在下标 8 及之前逐项相同、下标 9 不同的无限路径（用于第 1 项前提满足验证）。
  替换：手给无限路径 `Nat → ℚ`：取手给前缀 `sellTrendH` 在零基下标 `t` 处的值，越界（`t ≥ 9`）时返回 `0`；与下方手给路径 `pathB` 在下标 0 至 8 逐项相同、在下标 9 不同（`0` 对 `99`）。

- 第 1014 行 `mirrorExtH`（文档串与声明类型不符、错称分解为帧、未标手给）
  原句：卖侧趋势完成帧 `sellTrendExtStage` 逐点取负构造的镜像分解（用于验证 `DivJudgeMirrorEquiv` 内层前提可满足）。
  替换：手给镜像价格序列 `sellTrendExtH.map Neg.neg`（供下方手给镜像分解 `mirrorExtStage` 与 `DivJudgeMirrorEquiv` 前提核验使用）。

- 第 1052 行 `wit_prefix_and_mirror_premises_satisfiable`（引用已删定理与草案文件名、票面编号、未标手给、未区分有限检查与全称前提）
  原句：验证 `Fm41Stmts.lean` 第 1 项各带前提陈述的前提可满足性（含 `evalForce_causal`、`forceWeaker_causal`、
`passes_causal`、`divJudge_causal`、`divJudge_mirrorEquiv` 与 `divOnline_prefix_determined`），
并通过公开定理沿用 FM-25 夹具 `fixtureDivFrameConsol` 与 `fixtureDivFrameTrend`。
  替换：手给输入前提与读数核验见证：在手给价格列 `sellTrendH ++ [12]` 与 `sellTrendH ++ [99, 100]` 及手给配置 `sellTrendSpec` 上满足 `evalForce_causal`、`forceWeaker_causal` 与 `passes_causal` 的前缀相等前提，且 `evalForce ... .up .later = some 6`、`forceWeaker = true`、`passes = true`；手给路径 `pathA` 与 `pathB` 满足 `prefixOf pathA 9 = prefixOf pathB 9` 且 `DivOnline = true`；手给镜像分解 `mirrorExtStage` 与 `sellTrendExtStage` 满足段跨度与起笔方向镜像、`List.range 10` 上 `closingDir?` 镜像、中枢起止一致、`mirrorExtC2` 核取负换沿，且两侧在 `(3, 7)` 处 `divJudge = true`；另核验 `ChanTest.SignalWitnesses` 手给夹具 `fixtureDivFrameConsol` 的 `(consolWindowPair ... 0 .down).2 = none` 与 `fixtureDivFrameTrend` 在切点 8 的 `isFirstBuy = true`。

## 观察

1. 两个文件均无新写的「课号:行号」引文、缠论原文句子、破折号、装饰性表情符号或行注释；`DivergenceBasics.lean` 中的 24 个 `private` 辅助定义与引理（1 个 `def`、23 个 `theorem`）均无文档串。
2. `DivergenceWitnesses.lean` 中存在多处把整组夹具说明合写在首条价格列或段表上的写法（例如 `nonExhPreH` 实际 9 点却写 12 点、`smallTurnTail` 实际 3 点却写长度 12、`sellTrendExtH`、`extRef1101H`、`pathA`、`mirrorExtH`、`multiBarLowSteps`、`sellTrendPreStage0`），导致文档串的点数、类型或范围与所挂声明不符；本次替换已将每条文档串收窄至所注声明自身并补明手给属性。其余无文档串的中间辅助定义（如 `sellTrendAnalysis`、`sellTrendBreakAnalysis`、`nonExhAnalysis`、`backAnalysis`、`extRef1101W`、`pathB`、`mirrorExtStage` 等）未新增文档串。
3. `wit_firstPoint_and_confirmedCase_boundaries` 的冻结名称包含 `confirmedCase`，但陈述体仅核验 `isFirstSell` 边界、不含 `confirmedCase?` 断言（同历史一卖与 `confirmedCase?` 边界由紧随其后的 `wit_sameHistory_firstSell_not_divergentExit` 承担）；按冻结规则未建议改名，已在文档串中补清。
4. `wit_prefix_and_mirror_premises_satisfiable` 原文档串残留草案文件名 `Fm41Stmts.lean` 与已删定理名 `divJudge_causal`、`divOnline_prefix_determined`；同时其对 `closingDir?` 镜像的核验是针对 `List.range 10` 的有限检查而非对所有自然数的全称断言，对 `pathA` 与 `pathB` 核验的是长度 9 前缀相等与 `DivOnline = true`（而 `divOnline_delayedCausal` 本身无前提），替换句已如实收窄。
5. `wit_smallToBig_separation_and_premise` 原文档串第 2 点称在 `noBigTurnW3Analysis` 上次级最后中枢出现反向三类点，但该合取支仅断言小级存在延拓前缀满足 `DivConfirmed = true` 与大级 `SmallDivTriggersBigTurn = false`，并未单独断言次级 `subBreak = true`；同时 `noBigTurnW3Analysis` 定义体是对整个 `k = 1` 层返回 `none`，不只是在大级延拓帧位置返回 `none`，两处均已在替换句中改准。
6. `DivergenceWitnesses.lean` 中的 `fm41AnyBlockRule` 及导入路径 `Fm82ThirdPoints`、`Fm83Turn`、`Fm82SecondBuy` 为 Lean 标识符与既有模块名，不作修改。
