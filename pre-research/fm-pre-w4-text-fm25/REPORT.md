## `formal_math/Chan/Proofs/SignalBasics.lean`（核 40 条，改 26 处）

- 第 12 行 `module-doc`（票号与过程叙述、模块说明超两句且含断言）
  原句：# FM-25 买卖点谓词族基础陈述草案（#2708）
  
  本文件汇集主干 `Chan/Defs/Signal/` 谓词族在现有证明之外尚缺的一般性陈述，
  涵盖分解与阶段不变量、三类点与 `Center.thirdAt` 蕴含及深度分界、
  一类点与二类点的结构蕴含与下界、最强档离开段下标界线、
  同分解同切点互斥与同枢二三合一界线，以及三类点、确认震荡点与三阶段节奏的镜像等变性。
  主干已有同题定理不在此重写。
  替换：# 买卖点谓词族基础性质\n\n本文件收录 `Chan/Defs/Signal/` 谓词族的分解与阶段不变量、一类点与二类点及三类点的结构蕴含、同分解同切点互斥与同枢界线、单层买卖镜像等变性，以及结构完备性两种读法的否证与跨视角二三合一条件。

- 第 38 行 `StructuralCompletenessR1`（票面编号与过程叙述、缺 P : Type、谓词口径不具体）
  原句：第 7 项读法 R1（核验工位建议，最贴近票面的读法）：「走势类型」取同一分解 `d` 的完成块中
  `classifyTrend` 有值者（盘整或趋势）；「起点和终点」取块的 `first` 与 `stop`，去掉分解首切点
  （那是数据或分解的起点，不是前一走势类型的终点）；「落在谓词族之一」读成：在同一账本的某个观察起点下、
  对某个力度判定（结构版不看力度），该切点是某侧的一类点、二类点、三类点（正式或类三类）或中枢震荡点。
  替换：结构完备性读法 R1（价格类型 `P : Type`）：对分解 `d` 中每个 `classifyTrend b ≠ none` 的完成块 `b` 及其每个端点 `e ∈ {b.first, b.stop}`，只要 `d.marks.head? ≠ some e`，便存在某个观察起点 `o` 使 `d.reorigin? o = some d'`，以及某个力度判定 `judge` 与方向 `side`，使 `d'` 在切点 `e` 处满足 `firstPoint`、`secondStrength?` 有值、`thirdPoint` 或在线震荡点 `oscillationPoint` 之一。

- 第 49 行 `StructuralCompletenessR2`（票面编号、缺 P : Type、谓词口径不具体）
  原句：第 7 项读法 R2（放宽到多义分解）：同 R1，但「落在」允许换成同段表上的任一合法分解 `d'`
  （任取账本、深度、块规则、收笔与观察起点）读，只看完成块终点 `b.stop`。
  替换：结构完备性读法 R2（价格类型 `P : Type`）：对分解 `d` 中每个 `classifyTrend b ≠ none` 的完成块 `b`，存在与 `d` 同段表（`d'.steps = d.steps`）的分解 `d'`、力度判定 `judge` 与方向 `side`，使 `d'` 在完成块终点 `b.stop` 处满足 `firstPoint`、`secondStrength?` 有值、`thirdPoint` 或在线震荡点 `oscillationPoint` 之一。

- 第 91 行 `recent_mono`（漏前提、结论边界表述笼统）
  原句：固定观察起点 `since`，切点增大时 `d.recent` 所选中的中枢保持不变或在时间上不早于前者。
  替换：固定观察起点 `since`，当 `cut₁ ≤ cut₂` 且 `d.recent since cut₁ = some z₁`、`d.recent since cut₂ = some z₂` 时，必有 `z₁ = z₂` 或 `z₁.stop ≤ z₂.start`。

- 第 165 行 `cut_zero_no_signal`（缺 P : Type、未区分在线震荡点）
  原句：在切点 `0` 处，一类点、二类点、三类点与震荡点对任意分解、力度判定与方向均不成立。
  替换：对价格类型 `P : Type` 上的任意分解 `d`、力度判定 `judge` 与方向 `side`，在切点 `0` 处 `firstPoint`、`thirdPoint` 与在线震荡点 `oscillationPoint` 均为 `false`，且 `secondStrength?` 为 `none`。

- 第 192 行 `thirdPoint_implies_thirdAt`（表述比陈述宽）
  原句：`thirdPoint d side cut = true` 蕴含 `2 ≤ cut`、切点处于离开阶段、前两段处于震荡阶段，且最近中枢在 `cut - 2` 处满足 `thirdAt`。
  替换：`thirdPoint d side cut = true` 蕴含 `2 ≤ cut`、切点 `cut` 处于离开阶段（`some .departure`）、切点 `cut - 2` 处于震荡阶段（`some .oscillation`），且存在中枢 `z` 使 `d.recent d.origin cut = some z` 且 `z.thirdAt side d.steps (cut - 2) = true`。

- 第 326 行 `secondStrength_some_implies_firstPoint`（缺 P : Type、切点表述略歧义）
  原句：`secondStrength?` 有值蕴含切点满足 `3 ≤ cut`、`10 ≤ cut`、`10 ≤ d.steps.length`、`cut = d.origin + 2`、处于中阴，且前两段处同侧一类点为真。
  替换：对价格类型 `P : Type`，`secondStrength? d judge side cut = some st` 蕴含 `3 ≤ cut`、`10 ≤ cut`、`10 ≤ d.steps.length`、`cut = d.origin + 2`、切点 `cut` 处于中阴，且切点 `cut - 2` 处同侧 `firstPoint` 为真。

- 第 357 行 `isSecondBuy_implies_isFirstBuy`（缺 P : Type、含过程词且切点表述略歧义）
  原句：现行第二类买点为真蕴含 `3 ≤ cut` 且前两段处第一类买点为真。
  替换：对价格类型 `P : Type`，`isSecondBuy d judge cut = true` 蕴含 `3 ≤ cut` 且切点 `cut - 2` 处 `isFirstBuy` 为真。

- 第 366 行 `isSecondSell_implies_isFirstSell`（缺 P : Type、含过程词且切点表述略歧义）
  原句：现行第二类卖点为真蕴含 `3 ≤ cut` 且前两段处第一类卖点为真。
  替换：对价格类型 `P : Type`，`isSecondSell d judge cut = true` 蕴含 `3 ≤ cut` 且切点 `cut - 2` 处 `isFirstSell` 为真。

- 第 375 行 `secondStrength_strongest_implies_departure_ge_seed_add_three`（缺 P : Type、谓词返回值表述略泛）
  原句：最强档二类点为真蕴含存在先导中枢 `z` 及反弹与回试两段，回试全段严格越过 `z.core` 边界，且离开段下标 `cut - 2` 满足 `z.start + 3 ≤ cut - 2` 与 `z.stop < cut - 2`。
  替换：对价格类型 `P : Type`，`secondStrength? d judge side cut = some .strongest` 蕴含存在中枢 `z`（`d.recent 0 (cut - 2) = some z`）与段 `rebound`（下标 `cut - 2`，方向 `side`）、`test`（下标 `cut - 1`，方向 `side.flip`），满足 `ahead side (edge side.flip test.range) (edge side z.core) = true`（回试全段严格越过 `z.core` 对应边界），且 `z.start + 3 ≤ cut - 2` 与 `z.stop < cut - 2`。

- 第 472 行 `firstPoint_secondStrength_disjoint`（缺 P : Type）
  原句：同一分解同一切点上，一类点与二类点互斥，不依赖两侧方向或力度判定相同。
  替换：对价格类型 `P : Type`，同一分解 `d` 同一切点 `cut` 上，若 `firstPoint d judge₁ s₁ cut = true`，则对任意力度判定 `judge₂` 与方向 `s₂` 有 `secondStrength? d judge₂ s₂ cut = none`。

- 第 492 行 `secondStrength_thirdPoint_disjoint`（缺 P : Type）
  原句：同一分解同一切点上，二类点与三类点互斥。
  替换：对价格类型 `P : Type`，同一分解 `d` 同一切点 `cut` 上，若 `secondStrength? d judge s₁ cut = some st`，则对任意方向 `s₂` 有 `thirdPoint d s₂ cut = false`。

- 第 501 行 `secondStrength_oscillationPoint_disjoint`（缺 P : Type、未区分在线震荡点）
  原句：同一分解同一切点上，二类点与震荡点互斥。
  替换：对价格类型 `P : Type`，同一分解 `d` 同一切点 `cut` 上，若 `secondStrength? d judge s₁ cut = some st`，则对任意方向 `s₂` 有在线震荡点 `oscillationPoint d s₂ cut = false`。

- 第 510 行 `thirdPoint_oscillationPoint_disjoint`（未区分在线震荡点）
  原句：同一分解同一切点上，三类点与震荡点互斥。
  替换：同一分解 `d` 同一切点 `cut` 上，三类点 `thirdPoint` 与在线震荡点 `oscillationPoint` 互斥（不要求两侧方向相同）。

- 第 517 行 `secondStrength_buy_sell_disjoint`（缺 P : Type）
  原句：同一分解同一切点上，买侧二类点与卖侧二类点互斥，不依赖两个力度判定相同。
  替换：对价格类型 `P : Type`，同一分解 `d` 同一切点 `cut` 上，若买侧 `secondStrength? d judge₁ .up cut = some st`，则对任意力度判定 `judge₂` 有卖侧 `secondStrength? d judge₂ .down cut = none`。

- 第 565 行 `strongest_not_same_center_thirdAt`（缺 P : Type、未点明先导中枢来源）
  原句：最强档二类点成立时，针对同一分解账本中的原先导中枢 `z`，`z.thirdAt side d.steps (cut - 2)` 恒为 `false`。
  替换：对价格类型 `P : Type`，当 `secondStrength? d judge side cut = some .strongest` 时，对满足 `d.recent 0 (cut - 2) = some z` 的中枢 `z`，必有 `z.thirdAt side d.steps (cut - 2) = false`。

- 第 644 行 `thirdGeometry_mirror`（未明写单层镜像）
  原句：在成对镜像分解 `IsDualDecomp d d'` 下，`thirdGeometry` 满足买卖侧镜像等变。
  替换：在单层成对镜像分解 `IsDualDecomp d d'` 下，`thirdGeometry` 满足买卖侧镜像等变。

- 第 686 行 `thirdPoint_mirror`（未明写单层镜像）
  原句：在成对镜像分解 `IsDualDecomp d d'` 下，`thirdPoint` 满足买卖侧镜像等变。
  替换：在单层成对镜像分解 `IsDualDecomp d d'` 下，`thirdPoint` 满足买卖侧镜像等变。

- 第 693 行 `isThirdBuy_mirror`（未明写单层镜像、补明谓词名）
  原句：在成对镜像分解 `IsDualDecomp d d'` 下，正式第三类买点与正式第三类卖点互为镜像。
  替换：在单层成对镜像分解 `IsDualDecomp d d'` 下，正式第三类买点 `isThirdBuy` 与正式第三类卖点 `isThirdSell` 互为镜像。

- 第 701 行 `isPseudoThirdBuy_mirror`（未明写单层镜像、补明谓词名）
  原句：在成对镜像分解 `IsDualDecomp d d'` 下，类第三类买点与类第三类卖点互为镜像。
  替换：在单层成对镜像分解 `IsDualDecomp d d'` 下，类第三类买点 `isPseudoThirdBuy` 与类第三类卖点 `isPseudoThirdSell` 互为镜像。

- 第 710 行 `isConfirmedOscillation_mirror`（未明写单层镜像、补明谓词名）
  原句：在成对镜像分解 `IsDualDecomp d d'` 下，确认版震荡买点与确认版震荡卖点互为镜像。
  替换：在单层成对镜像分解 `IsDualDecomp d d'` 下，确认版震荡买点 `isConfirmedOscillationBuy` 与确认版震荡卖点 `isConfirmedOscillationSell` 互为镜像。

- 第 765 行 `constructionOutcome?_mirror`（未明写单层镜像）
  原句：在成对镜像分解 `IsDualDecomp d d'` 与对应力度回调 `hj` 下，`constructionOutcome?` 满足买卖侧镜像等变。
  替换：在单层成对镜像分解 `IsDualDecomp d d'` 与对应力度回调 `hj` 下，`constructionOutcome?` 满足买卖侧镜像等变。

- 第 808 行 `rhythmAt?_mirror`（未明写单层镜像、漏 none 分支）
  原句：在成对镜像分解 `IsDualDecomp d d'` 与对应力度回调 `hj` 下，`rhythmAt?` 经 `rhythmDual` 互换底与顶并保持中间阶段。
  替换：在单层成对镜像分解 `IsDualDecomp d d'` 与对应力度回调 `hj` 下，`rhythmAt?` 经 `Option.map rhythmDual` 映射（互换底与顶，保持中间阶段与 `none`）。

- 第 945 行 `structuralCompletenessR1_false`（票面编号、实例数值与证明代码矛盾且不在陈述中）
  原句：第 7 项在读法 R1 下为假：存在合法分解，其某个有类型完成块的非首切点端点在任何观察起点与力度判定下
  都不落在谓词族之一（实例：四段单枢盘整 `[10, 15, 11, 16, 13]` 的终点 4，末段收在核内）。
  替换：存在整数价格分解 `d : Decomposition ℤ` 使结构完备性读法 `StructuralCompletenessR1 d` 不成立（即在 `StructuralCompletenessR1` 所规定的「同账本任取观察起点、任取力度判定与方向，检查完成块非首切点端点是否落在 `firstPoint`、`secondStrength?`、`thirdPoint` 或在线震荡点 `oscillationPoint` 之一」读法下，并非对所有合法分解成立）。

- 第 960 行 `structuralCompletenessR2_false`（票面编号、含不在陈述中的私有证明数值）
  原句：第 7 项在读法 R2 下仍为假（实例：严格交替折线 `[0, 1, 0, 3, 2]` 上以 `[0, 3)` 为唯一中枢的盘整块 `[0, 4)`；
  终点 4 处段 2 向上离开、段 3 回试不回核，但离开段是成核第三段，过不了 `thirdAt` 的时序门，
  段表上也没有别的可成核窗口）。
  替换：存在整数价格分解 `d : Decomposition ℤ` 使结构完备性读法 `StructuralCompletenessR2 d` 不成立（即在 `StructuralCompletenessR2` 所规定的「允许换成同段表的任一合法分解 `d'`、任取力度判定与方向，检查有类型完成块终点 `b.stop` 是否落在 `firstPoint`、`secondStrength?`、`thirdPoint` 或在线震荡点 `oscillationPoint` 之一」读法下，并非对所有合法分解成立）。

- 第 976 行 `strongest_thirdPoint_on_extended_view`（票面编号、含课号引文与原文句、缺 P : Type、前提表述略泛）
  原句：第 5b 项一般形（二三合一，101:28「第二类买点刚好构成原来下跌的最后一个中枢开始的震荡走势的第三类买点」）：
  新视角 `d` 在切点 `cut` 报最强档二类点、原末枢为 `z`；同段表的旧枢延伸视角 `d'` 在切点 `cut` 的最近中枢 `z'`
  与 `z` 同起点、延伸到反弹段为止（`z'.stop + 1 = cut`），且末段、反弹段、回试段首尾相接，
  则 `d'` 在切点 `cut` 报同侧三类点。
  替换：对价格类型 `P : Type`，若分解 `d` 在切点 `cut` 处满足 `secondStrength? d judge side cut = some .strongest` 且 `d.recent 0 (cut - 2) = some z`，同段表分解 `d'`（`d'.steps = d.steps`）满足 `d'.recent d'.origin cut = some z'`、`z'.start = z.start`、`z'.stop + 1 = cut`，且 `d.steps` 下标 `cut - 3`、`cut - 2`、`cut - 1` 的段 `c`、`rebound`、`test` 满足 `c.exit = rebound.entry` 与 `rebound.exit = test.entry`，则 `thirdPoint d' side cut = true`。

## `formal_math/ChanTest/SignalWitnesses.lean`（核 39 条，改 39 处）

- 第 9 行 `module-doc`（票号与过程词、草稿文件名、事实错误、超两句且含断言）
  原句：# FM-25 买卖点谓词族见证、反例与账本夹具（#2708）
  
  本文件以可计算实例给出以下全部经内核核验（零未证占位）的见证与夹具：
  1. 阶段单向推进为假的反例（震荡到离开再回到震荡）；
  2. 二买最强档与旧枢正式三买在同段表双视角下的重合见证，以及同分解原末枢不重合见证；
  3. 完备性结构版的反例（盘整完成块与非背驰趋势完成块）；
  4. 同规则同深度同起点下两种合法分解在同切点第三类卖点结论相反的见证，以及 B-14 双视角显式对立补证；
  5. B-10 理论最小段数 10 段界线与实算端价分离复核；
  6. `Fm25Stmts.lean` 各类带前提陈述（含卖侧、类三类、确认震荡与 `IsDualDecomp` 成对镜像）的满足实例；
  7. 覆盖各阶段形状且可对接 `Chan.Defs.Dynamics.DivFrame` 的账本夹具族，供 FM-41 共用。
  替换：# 买卖点谓词族见证与账本夹具\n\n本文件收录 `Chan.Proofs.SignalBasics` 相关谓词的手工构造实例、反例与账本夹具，涵盖阶段回跳、双视角二买最强档与三买重合、结构完备性读法对照、同段表多分解对照、带前提定理的满足见证，以及可封装为 `DivFrame` 的示例账本。

- 第 33 行 `anySignalAt`（过程词、未明写价格类型与不含确认震荡点）
  原句：汇总检查切点 `cut` 处主干十个买卖点谓词是否至少有一个为真。
  替换：对有理数价格分解 `d`、力度判定 `j` 与切点 `cut`，检查 `isFirstBuy`、`isFirstSell`、`isSecondBuy`、`isSecondSell`、`isThirdBuy`、`isThirdSell`、`isPseudoThirdBuy`、`isPseudoThirdSell`、`isOscillationBuy`、`isOscillationSell` 这十个谓词是否至少有一个为 `true`（不含确认版震荡点）。

- 第 41 行 `constTrueJudge`（用途断言与文件实际用法矛盾）
  原句：常真力度判定，用于证明即便放宽力度条件，结构仍不触发任何一类或二类信号。
  替换：有理数价格上的手工常真力度判定，对任意输入参数恒返回 `true`。

- 第 44 行 `section-doc`（票面编号）
  原句：### 一、项 9：阶段单向推进为假（震荡 -> 离开 -> 震荡）
  替换：### 一、阶段非单调推进反例（震荡、离开再回到震荡）

- 第 46 行 `phaseReturnPrices`（未说明手工给定、声明类型仅为价格序列）
  原句：阶段回跳价格序列 `[0, 1, 0, 3, 2, 3, 0]`，生成 6 个严格交替的共端段。
  替换：手工给定的 7 点价格序列 `[0, 1, 0, 3, 2, 3, 0]`（经 `legs` 生成 6 个严格交替的共端段）。

- 第 52 行 `phase_non_monotone_osc_dep_osc`（票面编号、未说明手工构造、漏切点 7、含陈述外数值）
  原句：项 9 反例：在 `phaseReturnStage` 上，切点 0 至 2 为中阴，切点 3 为震荡，
  切点 4 与 5 为离开，切点 6 因末段 `[0, 3]` 重新与核 `[0, 1]` 重叠而退回震荡。
  替换：在手工构造的无完成块分解 `phaseReturnStage`（深度 1、观察起点 0、手给中枢覆盖段 0 至 2 且核为 `[0, 1]`）上，切点 0 至 2 阶段为 `some .transition`，切点 3 为 `some .oscillation`，切点 4 与 5 为 `some .departure`，切点 6 退回 `some .oscillation`，切点 7 越界为 `none`。

- 第 66 行 `section-doc`（票面编号）
  原句：### 二、项 4 与项 5：二买最强档与旧枢正式三买双视角重合、同枢不重合
  替换：### 二、二类买点最强档与旧枢正式三买双视角重合及原末枢不重合见证

- 第 68 行 `strongestPrices`（未说明手工给定、含过程词）
  原句：在底背驰 8 段后追加反弹至 23、回试至 20（严格高于旧末枢核上沿 19）。
  替换：手工给定的 11 点价格序列：在 `bottomPrices` 后拼接 `[23, 20]`，使末两段分别反弹至 23、回试至 20（高于 `strongestLastCenter` 核上沿 19）。

- 第 83 行 `strongestNewView`（未说明手工构造与手给字段）
  原句：新趋势视角分解：切点 8 结清下跌趋势并设为新观察起点。
  替换：手工构造的新趋势视角分解（非规范塔提取）：深度 1、规则 `sampleRule`、段表 `strongestSteps`、切点表 `[0, 8]`、完成块 `strongestFinished`（记入 `[0, 3)` 与 `[4, 7)` 两枢）、观察起点 8，收笔方向手给为各段起笔方向 `Seg.dir`。

- 第 111 行 `strongestOldCenter`（文档串与所挂声明类型不符）
  原句：同一段表的旧枢延伸视角：段 7 与段 8 均与核 `[18, 19]` 重叠，旧枢延伸至切点 9。
  替换：手工从 `strongestSteps` 窗口 `[4, 9)` 构造的延伸中枢（`Center ℚ`）：以段 4 至 6 成核 `[18, 19]`，段 7 与段 8 均与核重叠，止点为 9。

- 第 116 行 `strongest_dual_view_third_buy_coincide`（票面编号、未说明手工构造、漏切点 8 一买）
  原句：项 4 与项 5 见证：切点 10 在新视角下为真实力度二买最强档，先导枢起点 4、止点 7，
  离开段下标 8 满足 `4 + 3 ≤ 8` 且 `7 < 8`，且原末枢上 `thirdAt` 及换起点后的 `thirdPoint` 均为假；
  同一段表的旧枢延伸视角在切点 10 报正式第三类买点。
  替换：在手工构造的同段表双视角分解 `strongestNewView` 与 `strongestOldView` 及手给端点差力度 `strongestJudge` 上：新视角在切点 8 满足 `isFirstBuy`、切点 10 满足 `secondStrength? = some .strongest` 与 `isSecondBuy`，其 `recent 0 8` 为 `strongestLastCenter`（`start = 4`、`stop = 7`，满足 `4 + 3 ≤ 8` 与 `7 < 8`），但该枢在下标 8 的向上 `thirdAt` 为 `false`，且 `strongestNewView` 与换观察起点 0 的 `strongestNewOrigin0` 在切点 10 的向上 `thirdPoint` 均为 `false`；旧枢延伸视角 `strongestOldView` 保留同一核，在下标 8 满足向上 `thirdAt` 并在切点 10 满足正式第三类买点 `isThirdBuy`。

- 第 137 行 `section-doc`（票面编号、节标题与内容不符）
  原句：### 三、项 7：完备性结构版反例
  替换：### 三、结构完备性读法反例与读法敏感性见证

- 第 139 行 `consolCompletePrices`（未说明手工给定、声明类型仅为价格序列）
  原句：4 段单枢盘整，末段向下收在核 `[11, 15]` 内部 13。
  替换：手工给定的 5 点价格序列 `[10, 15, 11, 16, 13]`（经 `legs` 生成 4 段；若以段 0 至 3 建枢则核为 `[11, 15]`，末段向下收在 13）。

- 第 182 行 `completeness_structural_consolidation_counterexample`（票面编号、过程词、未写清固定手工账本与力度判定读法）
  原句：项 7 反例一（盘整完成块）：`consolCompleteFinished` 分类为盘整，起点 0 与终点 4
  在全部合法观察起点 `0..4` 与常真力度下均不满足主干十个买卖点谓词中的任何一个。
  替换：在手工构造的固定账本分解 `consolCompleteStage`（深度 1、自定义规则 `consolCompleteRule`、切点 `[0, 4]`、手给单枢覆盖段 0 至 3）与 `constTrueJudge` 上，完成块 `consolCompleteFinished` 分类为 `some .consolidation`（起点 0、终点 4），且对 `List.range 5` 中的每个观察起点 `o`（0 至 4），`reorigin? o` 所得分解在切点 0 与 4 处的 `anySignalAt`（十个谓词，不含确认震荡点）均为 `false`；本见证固定该账本与力度判定，换同段表另一账本时终点 4 可有信号（见 `consolidation_end_signal_in_alt_ledger`）。

- 第 194 行 `nonDivTrendPrices`（未说明手工给定、声明类型仅为价格序列、未注明非严格交替）
  原句：8 段非背驰上涨趋势，前连接段幅度 4，末离开段幅度 10。
  替换：手工给定的 9 点价格序列 `[10, 14, 11, 15, 19, 17, 21, 18, 28]`（经 `legs` 生成 8 段，段 2 与段 3 同向上故非严格交替；下标 3 连接段端点差 4，下标 7 离开段端点差 10）。

- 第 236 行 `nonDivTrendStage0`（未说明由手工分解更换观察起点所得）
  原句：非背驰上涨趋势块换观察起点 0 的同段表同账本分解。
  替换：将手工构造分解 `nonDivTrendStage` 经 `reorigin? 0` 把观察起点由 8 改为 0 得到的分解。

- 第 239 行 `nondiv_trend_end_reading_sensitive`（票面编号与过程词、未说明手工构造、未明写读法定义）
  原句：项 7 读法敏感性（替换原 `completeness_structural_nondiv_trend_counterexample`）：
  非背驰上涨趋势完成块的终点 8，在观察起点 8 与真实端点差力度下十谓词全假；
  但力度判定取常真（结构版只看结构，不看力度）时同一切点是一卖，
  同一账本换观察起点 0 时即使不看力度同一切点也是震荡卖点。
  故该块只在「固定观察起点 8 且固定真实力度」的读法下无信号，不构成结构版完备性的反例。
  替换：在手工构造分解 `nonDivTrendStage`（深度 1、规则 `sampleRule`、切点 `[0, 8]`、观察起点 8）及手给端点差力度 `nonDivTrendJudge` 上，完成块 `nonDivTrendFinished` 分类为 `some .uptrend` 且止点为 8，`nonDivTrendJudge` 对中枢 `nonDivTrendC2` 及段下标 3 与 7 返回 `false`，切点 8 处 `anySignalAt` 为 `false`；但改用 `constTrueJudge` 时同一切点满足 `isFirstSell`，且换观察起点 0 的 `nonDivTrendStage0` 在同一切点满足不依赖力度判定的在线震荡卖点 `isOscillationSell`。因此该实例仅在同时固定观察起点 8 与 `nonDivTrendJudge` 时无信号，不构成 `StructuralCompletenessR1` 或 `StructuralCompletenessR2` 的反例。

- 第 253 行 `consolAltCenter`（文档串与所挂声明类型不符）
  原句：同一盘整段表的另一账本：中枢取段 1 至 3（核 `[13, 15]`），完成块跨度仍为 `[0, 4)`。
  替换：手工从 `consolCompleteSteps` 窗口 `[1, 4)`（零基段 1 至 3）构造的另一中枢（`Center ℚ`），核为 `[13, 15]`。

- 第 290 行 `consolidation_end_signal_in_alt_ledger`（票面编号与过程词、未说明手工构造、未区分在线震荡点）
  原句：项 7 读法敏感性（追加）：反例一的盘整块终点 4 只在「固定账本」读法下无信号。
  同段表、同规则、同深度、同块跨度 `[0, 4)` 的另一合法账本（中枢取段 1 至 3，仍分类为盘整）
  在终点 4 报震荡买点。
  替换：手工构造分解 `consolAltStage` 与 `consolCompleteStage` 同段表、同规则、同深度、同切点表（`[0, 4]`），其完成块 `consolAltFinished` 改记段 1 至 3 构成的单枢 `consolAltCenter`（核 `[13, 15]`）且仍分类为 `some .consolidation`，在切点 4 处在线震荡买点 `isOscillationBuy` 为 `true`；由此表明 `consolCompleteStage` 在切点 4 无信号依赖于固定账本，不构成 `StructuralCompletenessR2` 反例。

- 第 304 行 `section-doc`（票面编号与过程词、节标题失实）
  原句：### 四、项 10：同规则双分解三卖结论相反、底部双视角补证与 B-10 最小段数
  替换：### 四、同段表多分解正式三卖对立与十段最小长度见证

- 第 306 行 `oppThirdSellPrices`（未说明手工给定与无完成块开放账本）
  原句：7 段折线，支持同一规则 `noCapRule`、同一深度 1 与同一观察起点 0 下的两套合法中枢账本。
  替换：手工给定的 8 点价格序列 `[12, 16, 12, 15, 8, 13, 6, 9]`（经 `legs` 生成 7 段，用于构造同段表、深度 1、观察起点 0、无完成块的多套开放账本）。

- 第 314 行 `same_rule_two_decomps_opposite_thirdSell`（票面编号、未说明手工构造与名义同规则、补齐核区间与阶段）
  原句：项 10a 见证：同段表、同深度 1、同观察起点 0 的两份 `StageLedger` 合法分解，
  在切点 7 上分别报正式三卖为真与为假。两份都经 `openStage` 构造，切点表为 `[0]`、无完成块，
  块规则 `noCapRule` 不参与合法性判定；第二份只记中枢 `[3, 6)`，漏记可成核的段 0 至 2，
  不漏记的加强版见 `same_rule_two_decomps_opposite_thirdSell_full`。
  替换：手工经 `openStage` 构造的两份同段表、深度 1、观察起点 0 的无完成块分解 `oppThirdSellD1` 与 `oppThirdSellD2`（切点表均为 `[0]`，仅名义上同填 `noCapRule`，块规则不参与 `legal` 校验）：前者单枢 `oppThirdSellZ1` 核为 `[12, 15]`，后者只记中枢 `oppThirdSellZ2`（核 `[8, 13]`，漏记可成核的段 0 至 2）；在切点 7 处，正式第三类卖点 `isThirdSell` 分别为 `true` 与 `false`，阶段 `phaseAt` 分别为 `some .departure` 与 `some .oscillation`（同时记入 `[0, 3)` 与 `[3, 6)` 的版本见 `same_rule_two_decomps_opposite_thirdSell_full`）。

- 第 330 行 `oppThirdSellZ0`（文档串与所挂声明类型不符）
  原句：第二账本的完整版：同时记入段 0 至 2 成的中枢，使段表上全部可成核三段都被中枢覆盖。
  替换：手工从 `oppThirdSellSteps` 窗口 `[0, 3)`（零基段 0 至 2）构造的中枢（`Center ℚ`），与 `oppThirdSellZ2` 一并构成 `oppThirdSellD2Full` 的中枢表。

- 第 336 行 `same_rule_two_decomps_opposite_thirdSell_full`（票面编号与过程词、与文件保留原定理实情矛盾、未说明手工构造与名义同规则）
  原句：项 10a 见证加强版（替换原 `same_rule_two_decomps_opposite_thirdSell`）：原第二账本只记中枢 `[3, 6)`，
  漏掉可成核的段 0 至 2；本版第二账本同时记 `[0, 3)` 与 `[3, 6)`。两份分解同段表、同深度 1、同观察起点 0，
  都无完成块（切点表 `[0]`，故块规则不参与合法性判定），在切点 7 上正式三卖一真一假。
  替换：手工经 `openStage` 构造的两份同段表、深度 1、观察起点 0、切点表 `[0]` 的无完成块分解 `oppThirdSellD1` 与 `oppThirdSellD2Full`（仅名义上同填 `noCapRule`，块规则不参与 `legal` 校验）：与 `oppThirdSellD2` 相比，`oppThirdSellD2Full` 同时记入 `[0, 3)`（`CanSeedCenter oppThirdSellSteps 0 = true`）与 `[3, 6)` 两枢；在切点 7 处，正式第三类卖点 `isThirdSell` 在前者为 `true`、在后者为 `false`，且后者阶段 `phaseAt` 为 `some .oscillation`。

- 第 350 行 `fm82_bottom_views_opposite_thirdSell_at_9`（票面编号与过程词、未说明手工构造与两视角块规则差异）
  原句：项 10a / 10c 补证：在 `Fm82BottomThirdSell` 的同一段表上显式断言切点 9 双视角三卖相反。
  替换：在 `Fm82BottomThirdSell` 手工构造的同段表双视角分解 `oldView`（无完成块、规则 `noCapRule`）与 `newView`（含完成块、规则 `sampleRule`）上，切点 9 处正式第三类卖点 `isThirdSell` 在 `oldView` 为 `true`、在 `newView` 为 `false`。

- 第 357 行 `v4_vs_v1_min_length_ten`（票面编号与过程词、引用不在陈述中的实体、表述比陈述宽）
  原句：项 10b 补证：验证 `Fm82SecondBuy.v4WeakButV1Rejects` 恰好采用理论最小段数 10，
  并在实算三价 `(14, 17, 13)` 下满足版本四弱二买且不满足版本一不破低价格门。
  替换：在 `Fm82SecondBuy` 手工构造的分解 `turnStage .lowerRetest` 与手给端点差力度 `judge .lowerRetest` 上：段表长度为 10，切点 10 处 `completedPairPrices?` 为 `some (14, 17, 13)`，买侧 `secondStrength?` 为 `some .weak`，且 `¬ ((14 : ℚ) ≤ 13)`（即回试末价 13 低于一买末价 14）。

- 第 366 行 `section-doc`（节标题与内容不符、本节不含确认震荡实例）
  原句：### 五、卖侧、类三类、确认震荡与 `IsDualDecomp` 前提满足实例
  替换：### 五、卖侧一二类点、三类与类三类点及单层镜像分解前提满足实例

- 第 368 行 `sellStrongestPrices`（文档串与所挂声明类型不符、未说明手工构造）
  原句：10 段顶背驰上涨趋势完成加二卖最强档（`strongestPrices` 整体取负构造卖侧实例）。
  替换：手工将 `strongestPrices` 逐点取负得到的 11 点价格序列（经 `legs` 生成 10 段，用于构造卖侧顶背驰与二卖最强档实例）。

- 第 410 行 `premise_witness_first_and_second_sell`（概括词越界、未说明手工构造）
  原句：满足卖侧一卖与二卖最强档陈述全部前提的实例。
  替换：手工构造分解 `sellStrongestView`（深度 1、规则 `sampleRule`、切点 `[0, 8]`、观察起点 8）与手给端点差力度 `sellStrongestJudge` 的卖侧见证：切点 8 满足 `isFirstSell`，切点 10 满足卖侧 `secondStrength? = some .strongest` 与 `isSecondSell`，且 `recent 0 8 = some sellLastCenter` 满足 `sellLastCenter.start + 3 ≤ 8` 与 `sellLastCenter.stop < 8`。

- 第 420 行 `thirdBuyBaseStage`（文档串与所挂声明不符、挂在单分解上却描述下方多合取定理）
  原句：深度 1 与深度 0 的向上、向下三类点与类三类点前提满足实例。
  替换：手工经 `oneStage` 构造的深度 0 无完成块分解（段表 `strongestSteps`、单枢 `strongestOldCenter`、规则 `noCapRule`、观察起点 0），用于 `premise_witness_third_and_pseudo_both_sides` 的类第三类买点实例。

- 第 433 行 `dualOldSteps`（文档串与所挂声明不符、挂在段表上却描述完整镜像分解）
  原句：成对镜像分解实例：将 `strongestOldView` 经 `dualSeg` 与 `Center.dual` 映射到 `OrderDual ℚ`。
  替换：将手工段表 `strongestSteps` 逐段经 `dualSeg` 映射到 `OrderDual ℚ` 得到的对偶段表，供下方 `dualOldView` 构造单层镜像分解使用。

- 第 475 行 `premise_witness_dual_decomp_mirror`（概括词越界、未说明单层镜像与手工构造）
  原句：满足 `IsDualDecomp` 与对应力度回调条件的具体实例，覆盖镜像类陈述的全部前提。
  替换：手工构造的单层成对镜像分解 `strongestOldView` 与 `dualOldView` 满足 `IsDualDecomp`，并配合手工常假力度判定满足镜像回调等式。

- 第 483 行 `section-doc`（票面编号与跨票代号）
  原句：### 六、项 12：账本夹具族（覆盖各阶段形状，供 FM-41 共用）
  替换：### 六、手工账本夹具与 `DivFrame` 示例

- 第 485 行 `fixtureTransitionPrices`（文档串挂在价格序列上、未写清手工夹具手给字段）
  原句：夹具 1（中阴无枢）：2 段严格交替折线 `[10, 12, 11]` 不足三段，不能成枢，全程处于中阴。
  替换：夹具 1 价格序列（手工给定 3 点序列 `[10, 12, 11]`）：经 `legs` 生成 2 个严格交替段，不足三段成枢；下方手工分解 `fixtureTransitionOnly` 经 `openStage` 手给深度 1、观察起点 0、切点表 `[0]`、空完成块、空中心表、规则 `noCapRule` 与起笔作收笔方向（非规范塔提取），在切点 0 至 2 均为 `some .transition`。

- 第 498 行 `fixtureOscPrices`（文档串挂在价格序列上、未写清手工夹具手给字段）
  原句：夹具 2（单枢震荡含买侧与卖侧在线及确认震荡点）：
  核 `[12, 16]`，切点 4 跌至 11 触核下沿后反弹（在线与确认震荡买），
  切点 5 升至 17 触核上沿后回落（在线与确认震荡卖）。
  替换：夹具 2 价格序列（手工给定 7 点序列 `[10, 16, 12, 18, 11, 17, 13]`）：经 `legs` 生成 6 段；下方手工分解 `fixtureOscillationBoth` 经 `oneStage` 手给深度 1、观察起点 0、切点表 `[0]`、无完成块、规则 `noCapRule`、覆盖 `[0, 6)` 的单枢（核 `[12, 16]`）与起笔作收笔方向（非规范塔提取），在切点 4 满足 `isOscillationBuy` 与 `isConfirmedOscillationBuy`，在切点 5 满足 `isOscillationSell` 与 `isConfirmedOscillationSell`。

- 第 517 行 `fixture_second_strength_three_tiers_ok`（未说明手工构造与手给字段、概括词略宽）
  原句：夹具 3（二类买点三档全覆盖）：分别在 `strongestNewView`、`turnStage .higherRetest`、
  `turnStage .lowerRetest` 切点 10 处取到 `.strongest`、`.intermediate`、`.weak`。
  替换：夹具 3 见证：在三组手工构造分解与手给端点差力度（`strongestNewView` 配 `strongestJudge`、`turnStage .higherRetest` 配 `judge .higherRetest`、`turnStage .lowerRetest` 配 `judge .lowerRetest`，均为深度 1、规则 `sampleRule`、切点 `[0, 8]`、观察起点 8 且非规范塔提取）上，切点 10 处买侧 `secondStrength?` 分别返回 `some .strongest`、`some .intermediate` 与 `some .weak`。

- 第 525 行 `fixtureDivFrameTrend`（跨票编号、引用不在本定义中的函数、未写清手给字段）
  原句：夹具 4（FM-41 趋势背驰帧）：将底背驰趋势完成账本封装为 `DivFrame`，
  绑定原始价格序列 `strongestPrices` 并核验 `observed`、`chronological` 与 `trendWindowOfDecomp?`。
  替换：夹具 4（手工趋势背驰 `DivFrame` 封装）：手给底层分解 `stage := strongestNewView`（深度 1、规则 `sampleRule`、切点 `[0, 8]`、观察起点 8、非规范塔提取）、原始价格序列 `strongestPrices` 与 `opened := none`（无开放尾段），并附上 `observed`、`chronological` 与 `boundary` 证据。

- 第 554 行 `fixtureConsolDivPrices`（跨票编号、文档串挂在价格序列上、下标闭开区间歧义、未写清手给字段）
  原句：夹具 5（FM-41 盘整背驰帧）：价格序列 `[20, 10, 14, 11, 15, 7]`，
  已完成段表含前 4 段（入枢段 20 到 10 幅度 10，中枢 `[11, 14]` 在下标 `1..4`），
  末段 15 到 7（幅度 8，创出新低 7）记为开放尾段 `opened = some 4`，
  封装为 `DivFrame` 供 `consolWindowPair` 构造入枢盘整背驰比较窗。
  替换：夹具 5 价格序列（手工给定 6 点序列 `[20, 10, 14, 11, 15, 7]`）：前 5 点经 `legs` 生成 4 个已完成段（零基段 0 为 20 至 10、幅度 10，段 `[1, 4)` 即零基段 1 至 3 成核 `[11, 14]`），下方 `fixtureConsolDivStage` 经 `oneStage` 手给深度 1、观察起点 0、切点表 `[0]`、无完成块、规则 `noCapRule` 与起笔作收笔方向（非规范塔提取），`fixtureDivFrameConsol` 在其上手给 `opened := some 4`（对应末段 15 至 7、幅度 8）封装为 `DivFrame`。

- 第 597 行 `premise_witness_recent_and_rhythm`（过程词、未说明手工构造）
  原句：补充前提满足实例：覆盖 `recent_mono`（双枢单调推进）、`prices?_eq_some_spec`、
  `constructionOutcome?` 与 `rhythmAt?`（买侧底构造与卖侧顶构造）。
  替换：在手工构造分解 `strongestNewView`、`sellStrongestView` 与手给力度 `strongestJudge`、`sellStrongestJudge` 上的实例：`strongestNewView` 的 `recent 0 3` 与 `recent 0 7` 依次为 `strongestFirstCenter` 与 `strongestLastCenter` 且满足 `stop ≤ start`，`prices? 7 = some (19, 14)`；切点 8 处买侧 `constructionOutcome?` 为 `some .forming`、`rhythmAt?` 为 `some .bottom`，卖侧 `constructionOutcome?` 为 `some .forming`、`rhythmAt?` 为 `some .top`。

## 观察

1. `SignalBasics.lean` 第 945 行 `structuralCompletenessR1_false` 的原文档串与证明代码实质矛盾：原文档串括号内写「实例：四段单枢盘整 `[10, 15, 11, 16, 13]` 的终点 4，末段收在核内」，但定理证明实际复用内部私有构造 `r2Stage`（四段折线 `[0, 1, 0, 3, 2]`，核 `[0, 1]`，末段 `[2, 3]` 不回核）。替换清单已将该文档串改回仅忠实陈述定理签名与 `StructuralCompletenessR1` 读法，移除与证明矛盾且不在陈述中的私有实例数值。
2. `SignalBasics.lean` 第 976 行 `strongest_thirdPoint_on_extended_view` 原文档串含有新写的课号行号引文与缠论原文句，原样标出供主控判断：`101:28「第二类买点刚好构成原来下跌的最后一个中枢开始的震荡走势的第三类买点」`。替换清单中已移除该引文，仅保留 Lean 陈述本身的条件与结论。
3. `SignalWitnesses.lean` 中有 5 条公开见证定理本身未挂独立文档串（第 424 行 `premise_witness_third_and_pseudo_both_sides`、第 491 行 `fixture_transition_only_ok`、第 507 行 `fixture_oscillation_both_ok`、第 547 行 `fixture_divframe_trend_ok`、第 588 行 `fixture_divframe_consol_ok`），另有 8 处已有文档串挂在上方辅助 `def`（第 111 行 `strongestOldCenter`、第 253 行 `consolAltCenter`、第 330 行 `oppThirdSellZ0`、第 420 行 `thirdBuyBaseStage`、第 433 行 `dualOldSteps`、第 485 行 `fixtureTransitionPrices`、第 498 行 `fixtureOscPrices`、第 554 行 `fixtureConsolDivPrices`）却描述了下方分解、夹具或定理，且第 525 行 `fixtureDivFrameTrend` 提及了下方定理才核验的 `trendWindowOfDecomp?`。本清单按只改已有文档串原则将各处改回与所挂声明相符；若主控需要为上述 5 条无文档串见证补充独立文档串，可在落稿时一并添加。
4. `SignalWitnesses.lean` 第 366 行第五节节标题写「卖侧、类三类、确认震荡与 `IsDualDecomp` 前提满足实例」，但该节内并无确认震荡实例（确认震荡见证 `fixture_oscillation_both_ok` 位于第六节第 507 行）；第 336 行 `same_rule_two_decomps_opposite_thirdSell_full` 原文档串写「替换原 `same_rule_two_decomps_opposite_thirdSell`」，而文件同时保留了两条定理；第 194 行 `nonDivTrendPrices` 经 `legs` 生成的 8 段中段 2（11 至 15）与段 3（15 至 19）连续向上，不满足严格交替；第 318 行 `same_rule_two_decomps_opposite_thirdSell` 与第 339 行 `same_rule_two_decomps_opposite_thirdSell_full` 名字带有 `same_rule`，实际两份分解均为切点表 `[0]` 的无完成块开放分解，仅名义上同填 `noCapRule`，块规则不参与 `legal` 校验；第 184 行 `completeness_structural_consolidation_counterexample` 仅固定手工账本与 `constTrueJudge`（同段表另一账本 `consolAltStage` 在终点 4 有在线震荡买点）。上述差异已在对应文档串中补清，未动任何冻结名称。
5. 经全文件扫描，两份 Lean 文件在本次检出提交上原有文档串与注释均未见破折号或装饰性表情符号；两份文件未核出 `Points.lean` 谓词命名错位（`isThirdBuy`、`isThirdSell` 对应正式第三类买卖点，`isPseudoThirdBuy`、`isPseudoThirdSell` 对应类第三类买卖点，`isConfirmedOscillationBuy`、`isConfirmedOscillationSell` 对应确认版震荡点），但 `SignalBasics.lean` 中 13 处带 `{P : Type}` 的公开声明原文档串均未标明价格类型 `P` 取在 `Type` 上，且 7 处镜像定理原文档串未明写「单层」，均已在替换清单中补齐。
