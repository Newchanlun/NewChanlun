# 同级别与不设上限对照实例两个待入库 Lean 文件文字预审替换清单

## `formal_math/Chan/Proofs/SameLevelNoCapBasics.lean`（核 38 条，改 25 处）

- 第 5 行 `module-doc`（票号与阶段编号）
  原句：# FM-23（#2668）M8 同级别与不设上限对照实例：基础性质\n\n本模块收同级别规则与不设上限规则的延伸界、永久震荡、三实例分块下界、负面结果与塔的移位相关定理。\n各条的前提与结论见各自的陈述。
  替换：# 同级别与不设上限规则基础性质\n\n本模块收同级别规则与不设上限规则的辅助定义、延伸界与块长界、同核持续延伸与震荡输入、三实例分块长度下界、空塔与无旧塔负面结果及规则深度移位相关定理。\n各条的前提与结论见各自的陈述。

- 第 21 行 `section-doc`（节标题过宽）
  原句：## 一、辅助定义（永久震荡条件与输入族）
  替换：## 一、辅助定义（同核持续延伸谓词 `AllExtendInitialCore` 与 `[0, 1]` 震荡输入族）

- 第 23 行 `AllExtendInitialCore`（前提边界未写清）
  原句：同核持续延伸条件：有限段列首三段成核，且序列中每一段均与该首核重叠。
  替换：同核持续延伸条件（仅覆盖首三段即成核、无前导段的情形）：存在中枢 `z` 满足 `Center.window? xs 0 3 = some z`，且有限段列 `xs` 中每一段均满足 `z.extendsWith s`（与该首核区间重叠）。

- 第 27 行 `oscSeg`（定义体描述不全与缺手构标注）
  原句：第 `i` 段固定区间 `[0, 1]` 的交替段：偶数下标向上、奇数下标向下。
  替换：手构自然数价位单段：价位区间固定为 `[0, 1]`、来源跨度为 `[i, i + 1]`；`i` 为偶数时方向向上且入口 0、出口 1，`i` 为奇数时方向向下且入口 1、出口 0。

- 第 34 行 `oscSegsFrom`（定义体描述不准与缺手构标注）
  原句：从索引 `start` 起连续生成 `n` 段 `[0, 1]` 交替段列。
  替换：从下标 `start` 起依次取 `n` 个 `oscSeg` 构成的手构 `[0, 1]` 方向交替 `List (Seg Nat)`（`n = 0` 时为空表）。

- 第 39 行 `oscAltSeq`（声称过宽与缺手构标注）
  原句：长度为 `n` 的 `[0, 1]` 严格共端永久震荡交替段列。
  替换：由 `oscSegsFrom 0 n` 包装成的手构长度 `n` 自然数价位交替段列（`AltSeq Nat`），各段价位区间均为 `[0, 1]` 且方向交替。

- 第 62 行 `oscZigzag`（声称过宽与缺手构标注）
  原句：长度为 `n` 的 `[0, 1]` 严格共端永久震荡折线（`Zigzag Nat`）。
  替换：为手构交替段列 `oscAltSeq n` 附带相邻共端证明所得的长度 `n` 共端折线（`Zigzag Nat`）。

- 第 93 行 `section-doc`（节标题与内容不符）
  原句：## 私有辅助引理
  替换：## 私有辅助定义与引理

- 第 1455 行 `section-doc`（票面编号）
  原句：## 二、第 1 项与第 3 项：延伸界（`CarryBoundedProp` 与 `BlockLengthBounded`）
  替换：## 二、延伸界与块长界（`CarryBoundedProp` 与 `BlockLengthBounded`）

- 第 1563 行 `section-doc`（票面编号与节标题过宽）
  原句：## 三、第 4 项：永久震荡在不设上限时永不升级
  替换：## 三、同核持续延伸输入（`AllExtendInitialCore`）与 `oscAltSeq` 在不设上限规则下不闭块

- 第 1586 行 `nocap_allExtendInitialCore_unique_empty_tower`（多余数值、唯一性表述过宽与规范口径未区分）
  原句：在任意满足 `AllExtendInitialCore base.items` 的交替段列与任意粗化方向策略下，
不设上限规则的任意合法塔切点皆为空，且唯一局部规范塔为空塔（既无深度 0 块也无深度 1 块）。
  替换：在任意满足 `AllExtendInitialCore base.items` 的交替段列 `base` 与任意粗化方向策略 `dir` 下，不设上限规则的任意合法塔（`ValidDecomp t = true`）切点均为 `[]`，且存在切点为 `[]` 的现行局部规范塔（`LocalCanonicalDecomp`），并且任一现行局部规范塔切点均为 `[]`（不涉及旧全起点规范塔）。

- 第 1596 行 `nocap_oscAltSeq_never_upgrades`（声称过宽、缺手构标注与多余数值）
  原句：在任意长度 `n` 的 `[0, 1]` 严格共端永久震荡输入 `oscAltSeq n` 与任意粗化方向策略下，
不设上限规则的局部规范塔与旧全起点规范塔均唯一存在且切点为空表 `[]`（永不升级）。
  替换：在任意长度 `n` 的手构交替段列 `oscAltSeq n` 与任意粗化方向策略 `dir` 下，不设上限规则在现行局部规范性（`LocalCanonicalDecomp`）与旧全起点规范性（`LegacyAllStartsDecomp`）下均存在切点为空表 `[]` 的塔，且各自任一规范塔的切点均为 `[]`（在此输入族上对任意 `n` 均不产生任何层块）。

- 第 1647 行 `section-doc`（票面编号与节标题过宽）
  原句：## 四、第 5 项：三实例分块分离的最小长度下界
  替换：## 四、三实例分块分离的长度下界（一般交替段列、共端折线、三者均非空）

- 第 1649 行 `three_rules_no_separation_len_le_four`（口径、策略与子规则未写全）
  原句：在任意长度不超过 4 的交替段列上，默认九段规则、不设上限规则与目标深度 0 同级别规则
三者的局部规范塔切点必有至少两者相等。
  替换：一般交替段列（`AltSeq`）口径下界：在任意长度不超过 4 的交替段列与任意粗化方向策略 `dir` 下，默认九段规则 `carryNineRule CarryNineParams.default`、不设上限规则 `noCapRule` 与目标深度 0 同级别规则 `sameLevelRule 0 noCapRule` 三者的现行局部规范塔（`LocalCanonicalDecomp`）切点必有至少两者相等。

- 第 1764 行 `three_rules_no_zigzag_separation_len_le_five`（口径、策略与子规则未写全）
  原句：在任意长度不超过 5 的共端折线 `Zigzag` 上，默认九段规则、不设上限规则与目标深度 0
同级别规则三者的局部规范塔切点必有至少两者相等。
  替换：共端折线（`Zigzag`）口径下界：在任意长度不超过 5 的共端折线与任意粗化方向策略 `dir` 下，默认九段规则 `carryNineRule CarryNineParams.default`、不设上限规则 `noCapRule` 与目标深度 0 同级别规则 `sameLevelRule 0 noCapRule` 三者的现行局部规范塔（`LocalCanonicalDecomp`）切点必有至少两者相等。

- 第 2080 行 `three_rules_no_all_nonempty_separation_len_le_six`（口径、策略与直接结论未分清）
  原句：在任意长度不超过 6 的交替段列上，只要不设上限规则的局部规范塔切点非空，
该切点表必与默认九段规则的局部规范塔切点表相等，从而三者不可能全部非空且两两不同。
  替换：三者均非空口径下界：在任意长度不超过 6 的交替段列与任意粗化方向策略 `dir` 下，若不设上限规则的现行局部规范塔（`LocalCanonicalDecomp`）切点非空（`tN.val.cuts ≠ []`），则其切点必与默认九段规则 `carryNineRule CarryNineParams.default` 的现行局部规范塔切点相等（`tC.val.cuts = tN.val.cuts`；本陈述直接给此等式，由此排除三者均非空且两两不同）。

- 第 2090 行 `section-doc`（票面编号）
  原句：## 五、第 6 项：两条负面结果的一般结构陈述
  替换：## 五、空塔与无旧塔负面结果的一般结构陈述

- 第 2092 行 `sameLevel_zero_unseeded_head_local_empty`（票面编号、缺策略参数与唯一性表述过宽）
  原句：第 6 项前件（现行局部规范性）：对任意首三段不成核的交替段列与任意委托子规则，
目标深度 0 同级别规则的任意合法塔切点均为空，且存在唯一的现行局部规范塔并为空塔。
  替换：对任意首三段不成核（`Center.window? base.items 0 3 = none`）的交替段列、任意委托子规则 `sub` 与任意粗化方向策略 `dir`，目标深度 0 同级别规则 `sameLevelRule 0 sub` 的任意合法塔（`ValidDecomp t = true`）切点均为 `[]`，且存在切点为 `[]` 的现行局部规范塔（`LocalCanonicalDecomp`），并且任一现行局部规范塔切点均为 `[]`。

- 第 2103 行 `sameLevel_zero_unseeded_head_with_later_seed_no_legacy`（票面编号与前提及无塔口径未写全）
  原句：第 6 项前件（旧全起点规范性）：若交替段列首三段不成核，且存在某有效位置 `i` 可三段成核，
则对任意委托子规则与方向策略，目标深度 0 同级别规则不存在旧全起点规范塔。
  替换：若交替段列首三段不成核（`Center.window? base.items 0 3 = none`），且存在位置 `i < base.items.length` 使 `(Center.window? base.items i (i + 3)).isSome = true`，则对任意委托子规则 `sub` 与任意粗化方向策略 `dir`，目标深度 0 同级别规则 `sameLevelRule 0 sub` 不存在旧全起点规范塔（`¬ Nonempty (LegacyAllStartsDecomp (sameLevelRule 0 sub) dir base)`，即无塔而非空塔）。

- 第 2133 行 `nocap_rank_none_of_len_le_four`（票面编号）
  原句：第 6 项后件（块级）：在任意长度不超过 4 的段列上，不设上限规则在任意层深、历史与起止下标处
评分恒为 `none`（不闭块）。
  替换：在任意长度不超过 4 的段列 `xs` 上，不设上限规则 `noCapRule` 在任意层深 `k`、历史 `past` 与起止下标 `i`、`j` 处的评分 `noCapRule.rank k xs past i j` 恒为 `none`。

- 第 2141 行 `nocap_empty_canonical_of_len_le_four`（票面编号与唯一性表述过宽）
  原句：第 6 项后件（塔级）：在任意长度不超过 4 的交替段列与任意方向策略下，不设上限规则的任意合法塔
切点为空，且在现行局部规范性与旧全起点规范性下均恰有一座空规范塔。
  替换：在任意长度不超过 4 的交替段列 `base` 与任意粗化方向策略 `dir` 下，不设上限规则 `noCapRule` 的任意合法塔（`ValidDecomp t = true`）切点均为 `[]`，且在现行局部规范性（`LocalCanonicalDecomp`）与旧全起点规范性（`LegacyAllStartsDecomp`）下均存在切点为 `[]` 的空塔，并且各自任一规范塔的切点均为 `[]`。

- 第 2156 行 `section-doc`（票面编号）
  原句：## 六、第 7 项：塔的移位（`DepthShiftRank` 与 `DepthShiftAgreement`）
  替换：## 六、塔的移位（`DepthShiftRank` 与 `DepthShiftAgreement`）

- 第 2197 行 `sameLevel_shifted_depthShiftRank_of_lt`（自由变量未绑定与结论对象未写全）
  原句：当 `k ≤ d` 且委托规则在所有严格低于 `d - k` 的局部深度上评分与原委托规则深度 `k + j` 一致时，
将目标深度平移为 `d - k` 后的同级别规则满足 `DepthShiftRank`。
  替换：当 `k ≤ d` 且重起委托子规则 `subRestart` 对任意严格低于 `d - k` 的局部深度 `j`（以及任意线序载体、段列、历史与起止下标）满足 `subRestart.rank j xs past i stop = sub.rank (k + j) xs past i stop` 时，平移目标深度后的同级别规则满足 `DepthShiftRank (sameLevelRule d sub) (sameLevelRule (d - k) subRestart) k`。

- 第 2227 行 `sameLevel_shifted_depthShiftAgreement`（结论目标深度与重起子规则未写全）
  原句：当 `k ≤ d` 且委托规则满足 `DepthShiftAgreement sub subRestart k` 时，
平移目标深度后的同级别规则同时保持评分与确认标志一致。
  替换：当 `k ≤ d` 且委托子规则满足 `DepthShiftAgreement sub subRestart k` 时，平移目标深度后的同级别规则满足 `DepthShiftAgreement (sameLevelRule d sub) (sameLevelRule (d - k) subRestart) k`。

- 第 2273 行 `sameLevel_past_target_depthShiftAgreement`（缺委托子规则量词、自由变量未绑定与结论表述偏窄）
  原句：当移位深度严格超过目标深度（`d < k`）时，同级别规则在深度 `k + j` 处恒不出块，
其匹配的移位重起规则为静默规则 `silentRule`。
  替换：当移位深度严格超过目标深度（`d < k`）时，对任意委托子规则 `sub`，同级别规则 `sameLevelRule d sub` 与静默规则 `silentRule` 满足 `DepthShiftAgreement (sameLevelRule d sub) silentRule k`（即对任意局部深度 `j`，在深度 `k + j` 处评分恒为 `none`、确认标志恒为 `false`）。

## `formal_math/ChanTest/SameLevelNoCapWitnesses.lean`（核 51 条，改 40 处）

- 第 5 行 `module-doc`（票号、阶段编号与过程断言）
  原句：# FM-23（#2668）M8 同级别与不设上限对照实例：具体见证与反例\n\n本文件包含票 #2668 对应的具体见证与反例，全部以内核可核验方式证完，不含 `sorry`。
  替换：# 同级别与不设上限规则具体见证与反例\n\n本文件收不设上限规则违反延伸界与块长界、震荡输入对照、三实例分块分离、空塔与无旧塔负面结果及同级别规则深度移位的手给输入具体见证与反例。\n各条的输入与结论见各自的陈述。

- 第 22 行 `rS0`（定义体委托子规则未写全）
  原句：目标深度 0 同级别规则缩写。
  替换：目标深度 0、委托 `noCapRule` 的同级别规则缩写（`sameLevelRule 0 noCapRule`）。

- 第 27 行 `mkSegNat`（定义体字段描述不全）
  原句：构造区间 `[lo, hi]`、索引 `[idx, idx + 1]` 的自然数价位段，用于非共端跳空见证。
  替换：构造方向为 `d`、价位区间为 `[lo, hi]`、来源跨度为 `[idx, idx + 1]` 的自然数价位段（向上时入口 `lo`、出口 `hi`，向下时入口 `hi`、出口 `lo`）。

- 第 34 行 `oscPts`（长度数值矛盾）
  原句：构造长度为 `n` 的 `[0, 1]` 交替价位表（`n + 1` 个端点）。
  替换：构造含 `n + 1` 个端点的 `0`/`1` 交替自然数价位表（偶数下标为 0、奇数下标为 1，经 `prices` 转为 `n` 段）。

- 第 38 行 `section-doc`（票面编号与节标题不全）
  原句：## 一、第 3 项：不设上限规则违反延伸界（界 9 与界 10）
  替换：## 一、不设上限规则违反延伸界（界 9 与界 10）与块长界（界 10）的手给见证

- 第 40 行 `nocapBreak12Base`（缺手给标注与类型不符）
  原句：12 段严格共端交替折线：前 10 段在 `[10, 20]` 交替震荡，第 11 段向上突破至 30，第 12 段回试至 25。
  替换：手给 12 段自然数价位交替段列（由 `prices [10, 20, 10, 20, 10, 20, 10, 20, 10, 20, 10, 30, 25]` 构造的 `AltSeq Nat`：前 10 段在 `[10, 20]` 交替，第 11 段由 10 升至 30，第 12 段由 30 回落至 25；共端证明见 `nocapBreak12Zig`）。

- 第 48 行 `nocap_violates_carryBounded_9_and_10`（缺手给标注与类型细节未写清）
  原句：在 12 段共端交替输入 `nocapBreak12Base` 上，`noCapRule` 自起点 0 闭合 11 段块 `[(11, 0)]`，
该块内单核延伸长度达到 11，从而同时违反 `CarryBounded`（界 9 与界 10）及 `BlockLengthBounded`（界 10）。
  替换：在手给 12 段交替输入 `nocapBreak12Base` 上，`noCapRule` 于深度 0、空历史、起点 0 给出候选块尾 `[(11, 0)]`，截出子段 `0` 至 `11` 的 `extRun` 为 11，且 `CarryBounded`（界 9 与界 10）与 `BlockLengthBounded`（界 10）均返回 `false`。

- 第 59 行 `section-doc`（票面编号与节标题过宽）
  原句：## 二、第 4 项：永久震荡在不设上限与九段进位规则下的对照
  替换：## 二、手给 9 段震荡输入在不设上限与默认九段规则下的对照

- 第 61 行 `osc9Base`（缺手给标注与类型不符）
  原句：9 段 `[0, 1]` 严格共端震荡输入。
  替换：手给 9 段 `0`/`1` 交替段列（由 `prices (oscPts 9)` 构造的 `AltSeq Nat`；共端证明见 `osc9Zig`）。

- 第 69 行 `osc9CarryTower`（缺手给标注）
  原句：默认九段规则在 `osc9Base` 上的单行塔 `[[0, 9]]`。
  替换：手给单行塔（切点 `[[0, 9]]`），用于默认九段规则 `rC`、首段方向策略 `pol` 与手给输入 `osc9Base`。

- 第 74 行 `osc9_nocap_empty_vs_carry_upgrade`（缺手给标注与策略条件未写全）
  原句：在 9 段震荡输入 `osc9Base` 上，`noCapRule` 自起点 0 无合法块尾，其空塔同时满足现行 `IsLocalCanonical`
与旧全起点 `IsLegacyAllStartsCanonical`；同一输入上默认九段规则已触达九段进位界（`ends = [(9, 2)]`、
`atCarryCap = true`）且切出局部规范塔 `[[0, 9]]`。
  替换：在手给 9 段交替输入 `osc9Base` 与首段方向策略 `pol` 下，`noCapRule` 于深度 0、空历史、起点 0 的候选块尾为 `[]`，其空塔同时满足现行 `IsLocalCanonical = true` 与旧全起点 `IsLegacyAllStartsCanonical = true`；同一输入上默认九段规则 `rC` 于深度 0、空历史、起点 0 给出 `[(9, 2)]` 且 `atCarryCap CarryNineParams.default osc9Base.items 0 9 = true`，手给单行塔 `osc9CarryTower` 满足 `ValidDecomp = true`、现行 `IsLocalCanonical = true` 且切点为 `[[0, 9]]`。

- 第 89 行 `section-doc`（票面编号与最小性表述过宽）
  原句：## 三、第 5 项：三实例在同一输入上分块不同的最小例（三种口径）
  替换：## 三、三实例在同一手给输入上分块分离的见证（一般交替段列 5 段、共端折线 6 段、三者均非空 7 段）

- 第 91 行 `sep5Items`（缺手给标注与定义体描述不全）
  原句：口径一（一般 `AltSeq` 允许空塔）：5 段非共端严格非退化交替输入。
  替换：手给 5 段非共端交替 `List (Seg Nat)`（用于一般 `AltSeq` 允许空塔口径）：前 4 段依次在 `[10, 20]` 上下交替，第 5 段向上跳空至 `[25, 30]`。

- 第 99 行 `sep5Base`（缺手给标注）
  原句：5 段一般交替段列 `sep5Base`。
  替换：由手给 5 段列表 `sep5Items` 包装成的 `AltSeq Nat`。

- 第 102 行 `sep5CarryTower`（缺手给标注）
  原句：默认九段规则在 `sep5Base` 上的单行塔 `[[0, 4]]`。
  替换：手给单行塔（切点 `[[0, 4]]`），用于默认九段规则 `rC`、首段方向策略 `pol` 与手给输入 `sep5Base`。

- 第 107 行 `sep5SameTower`（缺手给标注）
  原句：目标深度 0 同级别规则在 `sep5Base` 上的单行塔 `[[0, 3]]`。
  替换：手给单行塔（切点 `[[0, 3]]`），用于目标深度 0 同级别规则 `rS0`、首段方向策略 `pol` 与手给输入 `sep5Base`。

- 第 112 行 `sep5_general_altseq_minimal`（缺手给标注与最小性边界未分清）
  原句：5 段一般 `AltSeq` 最小分离见证（配下界 `three_rules_no_separation_len_le_four`）：
在 `sep5Base` 上，默认九段、不设上限、目标深度 0 同级别三者的局部规范塔切点分别为
`[[0, 4]]`、`[]`、`[[0, 3]]`，两两不同。
  替换：一般交替段列（`AltSeq`、允许空塔）口径的 5 段分离见证（本条只证 5 段可分离，长度不超过 4 不分离的最小性由 `SameLevelNoCapBasics.three_rules_no_separation_len_le_four` 给出）：在手给 5 段交替输入 `sep5Base` 与首段方向策略 `pol` 下，默认九段规则 `rC` 的手给塔 `sep5CarryTower`、不设上限规则 `rN` 的空塔与目标深度 0 同级别规则 `rS0` 的手给塔 `sep5SameTower` 均满足 `ValidDecomp = true` 与现行 `IsLocalCanonical = true`，切点依次为 `[[0, 4]]`、`[]`、`[[0, 3]]`。

- 第 126 行 `sep6Base`（缺手给标注与类型不符）
  原句：口径二（严格共端 `Zigzag` 允许空塔）：6 段共端交替折线 `[0, 1, 0, 3, 2, 3, 0]`。
  替换：手给 6 段自然数价位交替段列（由 `prices [0, 1, 0, 3, 2, 3, 0]` 构造的 `AltSeq Nat`，用于共端折线允许空塔口径；共端证明见 `sep6Zig`）。

- 第 134 行 `sep6CarryTower`（缺手给标注）
  原句：默认九段规则在 `sep6Base` 上的单行塔 `[[0, 3]]`。
  替换：手给单行塔（切点 `[[0, 3]]`），用于默认九段规则 `rC`、首段方向策略 `pol` 与手给输入 `sep6Base`。

- 第 139 行 `sep6SameTower`（缺手给标注）
  原句：目标深度 0 同级别规则在 `sep6Base` 上的单行塔 `[[0, 3, 6]]`。
  替换：手给单行塔（切点 `[[0, 3, 6]]`），用于目标深度 0 同级别规则 `rS0`、首段方向策略 `pol` 与手给输入 `sep6Base`。

- 第 144 行 `sep6_zigzag_minimal`（缺手给标注与最小性边界未分清）
  原句：6 段共端 `Zigzag` 最小分离见证（配下界 `three_rules_no_zigzag_separation_len_le_five`）：
在 `sep6Base` 上，默认九段、不设上限、目标深度 0 同级别三者的局部规范塔切点分别为
`[[0, 3]]`、`[]`、`[[0, 3, 6]]`，两两不同。
  替换：共端折线（`Zigzag`、允许空塔）口径的 6 段分离见证（本条只证在 `sep6Base` 上 6 段可分离，共端性见 `sep6Zig`，长度不超过 5 不分离的最小性由 `SameLevelNoCapBasics.three_rules_no_zigzag_separation_len_le_five` 给出）：在手给 6 段交替输入 `sep6Base` 与首段方向策略 `pol` 下，默认九段规则 `rC` 的手给塔 `sep6CarryTower`、不设上限规则 `rN` 的空塔与目标深度 0 同级别规则 `rS0` 的手给塔 `sep6SameTower` 均满足 `ValidDecomp = true` 与现行 `IsLocalCanonical = true`，切点依次为 `[[0, 3]]`、`[]`、`[[0, 3, 6]]`。

- 第 158 行 `sep7Base`（缺手给标注与声称过宽）
  原句：口径三（三者全部非空分块，全口径绝对最小）：7 段严格共端交替折线 `[0, 3, 2, 3, 0, 1, 0, 1]`。
  替换：手给 7 段自然数价位交替段列（由 `prices [0, 3, 2, 3, 0, 1, 0, 1]` 构造的 `AltSeq Nat`，用于三者均非空分离口径；共端证明见 `sep7Zig`）。

- 第 166 行 `sep7CarryTower`（缺手给标注与多余断言）
  原句：默认九段规则在 `sep7Base` 上的单行塔 `[[0, 7]]`（途径二扩展升级占优）。
  替换：手给单行塔（切点 `[[0, 7]]`），用于默认九段规则 `rC`、首段方向策略 `pol` 与手给输入 `sep7Base`。

- 第 171 行 `sep7NoCapTower`（缺手给标注）
  原句：不设上限规则在 `sep7Base` 上的单行塔 `[[0, 4]]`。
  替换：手给单行塔（切点 `[[0, 4]]`），用于不设上限规则 `rN`、首段方向策略 `pol` 与手给输入 `sep7Base`。

- 第 176 行 `sep7SameTower`（缺手给标注）
  原句：目标深度 0 同级别规则在 `sep7Base` 上的单行塔 `[[0, 3, 6]]`。
  替换：手给单行塔（切点 `[[0, 3, 6]]`），用于目标深度 0 同级别规则 `rS0`、首段方向策略 `pol` 与手给输入 `sep7Base`。

- 第 181 行 `sep7_all_nonempty_minimal`（缺手给标注与最小性边界未分清）
  原句：7 段全非空最小分离见证（配下界 `three_rules_no_all_nonempty_separation_len_le_six`）：
在 `sep7Base` 上，三者均在起点 0 闭合非空首块且占优首块尾两两不同（依次为 `7`、`4`、`3`），
对应的局部规范塔均非空且切点依次为 `[[0, 7]]`、`[[0, 4]]`、`[[0, 3, 6]]`。
  替换：三者均非空口径的 7 段分离见证（本条只证在 `sep7Base` 上 7 段可三者均非空分离，共端性见 `sep7Zig`，长度不超过 6 不分离的最小性由 `SameLevelNoCapBasics.three_rules_no_all_nonempty_separation_len_le_six` 给出）：在手给 7 段交替输入 `sep7Base` 与首段方向策略 `pol` 下，深度 0、空历史、起点 0 处 `rC` 的候选块尾为 `[(4, 0), (7, 2)]` 且 `7` 占优、`rN` 为 `[(4, 0)]`、`rS0` 为 `[(3, 0)]`，手给单行塔 `sep7CarryTower`、`sep7NoCapTower`、`sep7SameTower` 均满足 `ValidDecomp = true` 与现行 `IsLocalCanonical = true`，切点依次为 `[[0, 7]]`、`[[0, 4]]`、`[[0, 3, 6]]`。

- 第 198 行 `section-doc`（票面编号）
  原句：## 四、第 6 项：两条已知负面结果的现式与旧式对照见证
  替换：## 四、空塔与无旧塔负面结果的现行与旧全起点规范性对照见证

- 第 200 行 `sameLevel0_unseeded_head_legacy_vs_local`（票面编号、过期用语、下标歧义与声称过宽）
  原句：第 6 项前件对照见证（使用主干 4 段共端折线 `bS = [1, 0, 3, 2, 3]`）：
首三段不成核而第 1 至 3 段成核；目标深度 0 同级别规则在此输入上，现行 `IsLocalCanonical`
接受空塔（故恰有唯一空塔），旧全起点 `IsLegacyAllStartsCanonical` 拒绝空塔（对应主干无旧塔定理）。
  替换：在 4 段交替输入 `CanonicalTower.History.bS`、目标深度 0 同级别规则 `rS0` 与首段方向策略 `pol` 下：窗口 `[0, 3)` 不成核（`Center.window? bS.items 0 3 = none`），窗口 `[1, 4)` 成核（`(Center.window? bS.items 1 4).isSome = true`），深度 0、空历史处自起点 0 的候选块尾为 `[]`、自起点 1 为 `[(4, 0)]`；空塔满足现行 `IsLocalCanonical = true`，而旧全起点 `IsLegacyAllStartsCanonical = false`。

- 第 213 行 `break4Base`（票面编号、缺手给标注与类型不符）
  原句：第 6 项后件（连续突破）：4 段严格共端突破折线 `[20, 10, 20, 10, 35]`（前 3 段成核 `[10, 20]`，第 4 段突破至 35）。
  替换：手给 4 段自然数价位交替段列（由 `prices [20, 10, 20, 10, 35]` 构造的 `AltSeq Nat`：前 3 段在 `[10, 20]` 交替，第 4 段由 10 升至 35；共端证明见 `break4Zig`）。

- 第 221 行 `break5Base`（缺手给标注与价位表未写全）
  原句：在 `break4Base` 后追加第 5 段回试（35 回落至 25，严格高于核上沿 20）。
  替换：手给 5 段自然数价位交替段列（由 `prices [20, 10, 20, 10, 35, 25]` 构造的 `AltSeq Nat`，在 `break4Base` 后追加由 35 回落至 25 的第 5 段；共端证明见 `break5Zig`）。

- 第 229 行 `break5NoCapTower`（缺手给标注）
  原句：不设上限规则在 `break5Base` 上的单行塔 `[[0, 4]]`。
  替换：手给单行塔（切点 `[[0, 4]]`），用于不设上限规则 `rN`、首段方向策略 `pol` 与手给输入 `break5Base`。

- 第 234 行 `nocap_four_seg_continuous_breakout_no_block`（票面编号、缺手给标注与规范口径未写全）
  原句：第 6 项后件连续突破见证：在 4 段共端突破输入 `break4Base` 上，`noCapRule` 自起点 0 不闭块，
空塔在现行 `IsLocalCanonical` 与旧全起点 `IsLegacyAllStartsCanonical` 下均为真（同输入上
`sameLevelRule 0 noCapRule` 切出 `[(3, 0)]`）；追加第 5 段回试至 `break5Base` 后，
`noCapRule` 立即在 4 处闭块并得到规范塔 `[[0, 4]]`。
  替换：在手给 4 段交替输入 `break4Base` 与首段方向策略 `pol` 下，窗口 `[0, 3)` 成核，深度 0、空历史、起点 0 处不设上限规则 `rN` 的候选块尾为 `[]`（同输入上目标深度 0 同级别规则 `rS0` 给出 `[(3, 0)]`），`rN` 的空塔同时满足现行 `IsLocalCanonical = true` 与旧全起点 `IsLegacyAllStartsCanonical = true`；在手给 5 段交替输入 `break5Base` 上，`rN` 于深度 0、空历史、起点 0 给出 `[(4, 0)]`，且手给单行塔 `break5NoCapTower` 满足 `ValidDecomp = true`、现行 `IsLocalCanonical = true` 且切点为 `[[0, 4]]`。

- 第 252 行 `gapBreak4Base`（票面编号与缺手给标注）
  原句：第 6 项后件（跳空突破）：4 段非共端跳空突破输入（前 3 段成核 `[10, 20]`，第 4 段跳空至 `[25, 35]`）。
  替换：手给 4 段非共端交替段列（`AltSeq Nat`）：前 3 段在 `[10, 20]` 交替（向上、向下、向上），第 4 段向下跳空至 `[25, 35]`。

- 第 259 行 `nocap_four_seg_gap_breakout_no_block`（票面编号与缺手给标注）
  原句：第 6 项后件跳空突破见证：在 4 段跳空突破输入 `gapBreak4Base` 上，默认九段规则因第 4 段脱核
立即闭合 `[(3, 0)]`，而不设上限规则仍不闭块（`ends = []`），空塔在现行与旧式规范性下均为真。
  替换：在手给 4 段非共端交替输入 `gapBreak4Base` 与首段方向策略 `pol` 下，窗口 `[0, 3)` 成核，深度 0、空历史、起点 0 处默认九段规则 `rC` 的候选块尾为 `[(3, 0)]`，不设上限规则 `rN` 为 `[]`，且 `rN` 的空塔同时满足现行 `IsLocalCanonical = true` 与旧全起点 `IsLegacyAllStartsCanonical = true`。

- 第 270 行 `section-doc`（票面编号）
  原句：## 五、第 7 项：塔的移位对照见证（27 段移位、委托不匹配与越界截断反例）
  替换：## 五、塔的移位手给对照见证（27 段移位、委托不匹配与越界截断反例）

- 第 272 行 `osc27Base`（缺手给标注与类型不符）
  原句：27 段 `[0, 1]` 严格共端交替震荡输入。
  替换：手给 27 段 `0`/`1` 交替段列（由 `prices (oscPts 27)` 构造的 `AltSeq Nat`）。

- 第 282 行 `sameLevel1_carry_27_unshifted_vs_shifted`（缺手给标注与声称过宽）
  原句：在 27 段交替输入 `osc27Base` 上，先沿 `[0, 9, 18, 27]` 粗化至第 1 层阶段（3 个粗化段）：
`rSL1Carry` 在深度 1 给出唯一占优块尾 `[(3, 0)]`；若重起时保持绝对目标深度 1 不平移，
在深度 0 走九段规则返回 `[]`（丢失顶层块 `[0, 27]`）；若将目标深度平移为 0（`rSL0Carry`），
在深度 0 返回 `[(3, 0)]` 与原规则深度 1 完全一致。
  替换：在手给 27 段交替输入 `osc27Base` 与首段方向策略 `pol` 下，沿手给切点 `[0, 9, 18, 27]` 粗化成功得到 3 段阶段 `st1`（本条不另证 `[0, 9, 18, 27]` 为第 0 层规范切点，只核 `st1` 上的 `ends` 分歧）：空历史、起点 0 处，`rSL1Carry` 在深度 1 给出候选块尾 `[(3, 0)]`，不平移而在深度 0 给出 `[]`，目标深度平移为 0 的 `rSL0Carry` 在深度 0 给出 `[(3, 0)]`。

- 第 295 行 `osc3Items`（缺手给标注与定义体描述过宽）
  原句：3 段 `[0, 1]` 严格共端成核输入，用于移位规则的轻量级分歧见证。
  替换：手给 3 段自然数价位段列（由 `prices [0, 1, 0, 1]` 构造的 `List (Seg Nat)`）。

- 第 298 行 `sameLevel_shift_requires_subrule_match`（缺手给标注与具体检验点未写全）
  原句：委托规则匹配前提不可省见证（`d = 2, k = 1`）：原规则为 `sameLevelRule 2 (sameLevelRule 1 rC)`；
若仅把外层目标深度从 2 平移为 1 而不平移内层委托规则，深度 0 评分返回 `none`，与原规则深度 1 的
`some 0` 不相等；同时把内层委托规则平移为 `sameLevelRule 0 rC` 后，深度 0 与原规则深度 1 均为 `some 0`。
  替换：在手给段列 `osc3Items`、空历史、起止下标 `0` 与 `3` 处验证嵌套同级别规则平移需要委托规则匹配：原规则 `sameLevelRule 2 (sameLevelRule 1 rC)` 在深度 1 评分为 `some 0`；仅将外层目标深度由 2 平移为 1 而保留内层 `sameLevelRule 1 rC` 时，深度 0 评分为 `none`；同时将内层平移为 `sameLevelRule 0 rC` 后，深度 0 评分同为 `some 0`。

- 第 307 行 `sameLevel_shift_past_target_truncation_counterexample`（缺手给标注、具体检验点未写全与声称过宽）
  原句：`k ≤ d` 前提不可省见证（`d = 0, k = 1`）：自然数截断减法使 `sameLevelRule (0 - 1) noCapRule`
退化为 `sameLevelRule 0 noCapRule`，在深度 0 给 `some 0`，而原规则在深度 `1 + 0 = 1` 给 `none`；
超过目标深度时与之匹配的规则是 `silentRule`（恒返回 `none`）。
  替换：在手给段列 `osc3Items`、空历史、起止下标 `0` 与 `3` 处验证 `k ≤ d` 前提不可省（取 `d = 0`、`k = 1`）：`sameLevelRule 0 noCapRule` 在深度 `1 + 0` 评分为 `none`，而经自然数截断减法所得的 `sameLevelRule (0 - 1) noCapRule` 在深度 0 评分为 `some 0`；同一点上 `silentRule` 在深度 0 评分为 `none`（一般移位一致定理见 `SameLevelNoCapBasics.sameLevel_past_target_depthShiftAgreement`）。

## 观察

1. 冻结名字与陈述范围的边界（均已在替换句中补清，不提改名建议）：`SameLevelNoCapWitnesses.lean` 中的 `sep5_general_altseq_minimal`、`sep6_zigzag_minimal`、`sep7_all_nonempty_minimal` 各自只证 5 段、6 段、7 段上的具体分离见证，最小性需分别配对 `SameLevelNoCapBasics.lean` 中的 `three_rules_no_separation_len_le_four`、`three_rules_no_zigzag_separation_len_le_five`、`three_rules_no_all_nonempty_separation_len_le_six`；`sep6_zigzag_minimal` 的陈述体只读 `sep6Base : AltSeq Nat`，相邻共端性另在 `sep6Zig` 证出；`sameLevel1_carry_27_unshifted_vs_shifted` 只核沿手给切点 `[0, 9, 18, 27]` 粗化后第 1 层 3 段阶段 `st1` 上的 `ends` 分歧，不证 `[0, 9, 18, 27]` 是第 0 层规范切点行，也不证顶层块 `[0, 27]`；`SameLevelNoCapBasics.lean` 中的 `three_rules_no_all_nonempty_separation_len_le_six` 直接证 `tN.val.cuts ≠ [] → tC.val.cuts = tN.val.cuts`，未引入第三座塔 `tS`。
2. 同核持续延伸谓词 `AllExtendInitialCore` 的结构边界：`AllExtendInitialCore` 定义为 `∃ z : Center P, Center.window? xs 0 3 = some z ∧ ∀ s ∈ xs, z.extendsWith s`，仅覆盖首三段即成核且无前导段的情形（带前导段后才开始持续延伸的输入不在其内）；且 `nocap_allExtendInitialCore_unique_empty_tower` 仅断现行 `LocalCanonicalDecomp` 切点为 `[]`，不断旧全起点 `LegacyAllStartsDecomp`。
3. 辅助定义与陈述的结构性细节（不改 Lean 代码，仅作记录）：`SameLevelNoCapBasics.lean` 第 63 行公开定义 `oscZigzag` 在两文件全部定理中未被引用；第 2105 行 `sameLevel_zero_unseeded_head_with_later_seed_no_legacy` 中的前提 `hi : i < base.items.length` 可由 `hlater : (Center.window? base.items i (i + 3)).isSome = true` 推出；第 93 至 1452 行共有 4 个 `private def` 与多条 `private theorem`，均无独立文档串（仅有第 93 行节标题）。
4. 违规模式全量复核：两文件均无新增「课号:行号」引文、缠论原文句子、破折号或装饰性表情符号；原文件各处票号、阶段编号、票面项号、过期过程用语，以及 `oscPts` 长度数值矛盾（返回 `n + 1` 个端点却写成长度 `n`）、`sameLevel0_unseeded_head_legacy_vs_local` 下标混用（「首三段」与「第 1 至 3 段」）、10 条新构输入见证与全部手给输入/手给单行塔缺「手给」标注，均已全部收入替换清单。
