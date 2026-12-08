# FM-22（#2667）三个待入库 Lean 文件文字预审替换清单

## `formal_math/Chan/Proofs/CarryNineBasics.lean`（核 26 条，改 22 处）

- 第 13 行 `module-doc`（范围失准）
  原句：# 默认九段进位规则基础性质\n\n本模块收关于默认九段进位规则的块内连续延伸界、扫描器与离开下标一致、途径二第三类事件与外缘扩展、标准上涨折线与塔的移位的若干定理。\n各条的前提与结论见各自的陈述。
  替换：# 九段进位规则基础性质\n\n本模块收九段进位规则族 `carryNineRule p`（含默认参数档 `CarryNineParams.default`）的辅助构造与若干定理，涉及以下主题：块内单核连续延伸界、离线与在线扫描器及 `departureIndex?` 对照、途径二 `earlyTimingPullback` 与升级块分流、首段向下的七段 `StandardUpPrices` 上涨折线、以及规则层深移位与局部规范塔重起。\n各条的前提与结论见各自的陈述。

- 第 29 行 `segFromPair`（辅助定义不完整）
  原句：由相邻价位端点对构造单步段，方向按两端严格大小判定，值域与起止价均取该两端。
  替换：由价位 `a`、`b` 与下标 `i` 构造单个 `Seg P`：`a < b` 时方向取 `.up`，否则（含 `a = b`）取 `.down`，值域区间取 `[min a b, max a b]`，来源跨度取 `[i, i + 1]`，入口价取 `a`，出口价取 `b`。

- 第 37 行 `polySegs`（辅助定义不完整）
  原句：由有限价位表生成相邻端点相接的段列。
  替换：对价位表 `ps` 的相邻价位对 `(a, b)` 及 0 起下标 `i` 依次调用 `segFromPair a b i` 生成段列（表长不足 2 时返回空列），相邻两段的前段出口价等于后段入口价。

- 第 41 行 `StandardUpPrices`（辅助定义不完整）
  原句：七段标准两枢上涨折线的价位序条件：七段方向严格交替为下、上、下、上、下、上、下，
前后三段各自成核，且前枢教义外缘上沿严格低于后枢教义外缘下沿。
  替换：8 个价位 `p0` 至 `p7` 的序条件，用于经 `polySegs` 构造首段向下的七段折线：相邻 7 步严格交替为下、上、下、上、下、上、下（`p1 < p0 ∧ p1 < p2 ∧ p3 < p2 ∧ p3 < p4 ∧ p5 < p4 ∧ p5 < p6 ∧ p7 < p6`），满足 `p3 ≤ p0` 与 `p7 ≤ p4`（使前 3 段 `[0, 3)` 与后 3 段 `[4, 7)` 各自成核），且 `max p0 p2 < min p5 p7`（使对应前枢 `[0, 4)` 的 `zZone` 上沿严格低于后枢 `[4, 7)` 的 `zZone` 下沿）。

- 第 259 行 `section-doc`（过程编号残留）
  原句：## 第 2 项：块内连续延伸界
  替换：## 块内单核连续延伸界

- 第 261 行 `carryNine_carryBounded`（过程词残留与参数档覆盖未写清）
  原句：对任意参数档 `p : CarryNineParams`，`carryNineRule p` 满足主干进位有界律
`CarryBoundedProp (carryNineRule p) p.carryBound`（可含首段档界为 9，独立进入段档界为 10）。
  替换：对任意参数档 `p : CarryNineParams`（覆盖全部 8 组参数组合），`carryNineRule p` 满足进位有界律 `CarryBoundedProp (carryNineRule p) p.carryBound`（`p.entry = .mayIncludeFirst` 时界为 9，`p.entry = .requireEntry` 时界为 10）。

- 第 499 行 `section-doc`（过程编号残留且节标题宽于陈述）
  原句：## 第 3 项：扫描器与 `departureIndex?` 一致
  替换：## 扫描器 `requireThird = true` 档与 `departureIndex?` 对照及折线上的档位一致

- 第 501 行 `firstBreakOrExpand_true_eq_departureIndex`（表述宽泛且漏写第二分量）
  原句：对任意 `Type 0` 线性序价格载体、任意段列与任意起点 `seed`，离线扫描器 `firstBreakOrExpand?`
的 `requireThird = true` 档与从 `seed` 起最大延伸枢的 `departureIndex?`（上侧或下侧）同输入同输出，
且命中时的块尾切点恒等于最大延伸枢的 `stop`。
  替换：对任意 `Type 0` 线性序价格载体、任意段列 `xs` 与任意起点 `seed`，离线扫描器 `firstBreakOrExpand? xs seed true`（`requireThird = true` 档，要求正式第三类事件）等于从 `seed` 起最大延伸枢 `Center.window? xs seed (seed + extRun xs seed)` 经 `z.departureIndex? .up xs <|> z.departureIndex? .down xs` 映射为 `(z.stop, hasExpansionAfter xs z k)` 的结果。

- 第 941 行 `firstOnlineBreakOrExpand_true_eq_departureIndex`（省略存在条件与档位释义）
  原句：对任意 `Type 0` 线性序价格载体、任意段列与任意起点 `seed`，在线扫描器 `firstOnlineBreakOrExpand?`
的 `requireThird = true` 档命中当且仅当最大延伸枢存在 `departureIndex?`，
命中切点恒等于该枢的 `stop`，且第二分量扩展标志恒为 `false`。
  替换：对任意 `Type 0` 线性序价格载体、任意段列 `xs` 与任意起点 `seed`，在线扫描器 `firstOnlineBreakOrExpand? xs seed true`（`requireThird = true` 档，要求正式第三类事件）等于从 `seed` 起最大延伸枢 `Center.window? xs seed (seed + extRun xs seed)` 经 `z.departureIndex? .up xs <|> z.departureIndex? .down xs` 映射为 `(z.stop, false)` 的结果。

- 第 1123 行 `section-doc`（缩写未释义且未限定离线扫描器）
  原句：## 私有辅助引理：折线与 F/T 档一致
  替换：## 私有辅助引理：`Zigzag` 折线与离线扫描器 `false`、`true` 档一致

- 第 1235 行 `firstBreakOrExpand_false_eq_true_of_zigzag`（未释义两档含义且漏写参数 `seed`）
  原句：对任意 `Type 0` 线性序价格载体上严格交替且相邻端点相接的折线 `z : Zigzag P`，
离线扫描器 `firstBreakOrExpand?` 的 `requireThird = false` 档与 `requireThird = true` 档逐输入相等。
  替换：对任意 `Type 0` 线性序价格载体上的共端交替折线 `z : Zigzag P` 与任意起点 `seed`，离线扫描器 `firstBreakOrExpand? z.val.items seed false`（允许不经正式第三类事件而由越核扩展闭合）与 `firstBreakOrExpand? z.val.items seed true`（要求正式第三类事件）相等。

- 第 1280 行 `section-doc`（过程编号残留且漏涵盖本节第二条定理）
  原句：## 第 4 项：途径二蕴含正式第三类事件且两枢按 `zZone` 扩展
  替换：## 途径二 `earlyTimingPullback` 与升级块分流

- 第 1282 行 `earlyTimingPullback_implies_third_and_zZone_expansion`（漏写前后枢窗口范围与具体扩展分支）
  原句：当 `earlyTimingPullback xs seed j = true` 时，必有 `j ≤ xs.length`，
且存在不超过九段的前枢 `z`、在原段列 `xs` 上成立的正式第三类事件 `z.thirdAt d xs k = true`、
离开后首个成核点 `firstSeedFrom xs (k + 1) = some n` 以及不超过九段的后枢 `next`，
且两枢按教义外缘 `zZone` 构成向上或向下扩展关系。
  替换：当途径二判定 `earlyTimingPullback xs seed j = true` 时，必有 `j ≤ xs.length`，且存在方向 `d`、下标 `k` 与 `n`、原段列 `xs` 上窗口 `[seed, z.stop)` 内覆盖段数不超过 9 的前枢 `z`（`Center.window? xs seed z.stop = some z`）与窗口 `[n, j)` 内覆盖段数不超过 9 的后枢 `next`（`Center.window? xs n j = some next`），满足正式第三类事件 `z.thirdAt d xs k = true`、离开后首个成核点 `firstSeedFrom xs (k + 1) = some n`，以及按 `zZone` 的扩展关系 `relPos z.zZone next.zZone = .expansionUp ∨ relPos z.zZone next.zZone = .expansionDown`。

- 第 1361 行 `carryNine_upgrade_cases`（表述笼统且漏写两支具体谓词与 `blockExtWithin` 门）
  原句：任一参数档九段规则判为升级块（`carryClass p xs past i j = some 1`）时，
必由途径一九段进位或途径二波动回拉之一触发。
  替换：对任意参数档 `p : CarryNineParams`（覆盖全部 8 组参数组合），若 `carryClass p xs past i j = some 1`，则存在 `seed` 使 `carrySeed? p xs (carryStart p i) = some seed`，且至少满足以下两支之一：途径一九段进位（`j = seed + 9`、`(Center.window? xs seed (seed + 9)).isSome = true` 且 `nineAt xs seed = true`），或途径二回拉（`earlyTimingPullback xs seed j = true` 且块内延伸界 `blockExtWithin p.carryBound (xs.extract i j) = true`）。

- 第 1414 行 `section-doc`（节标题宽于陈述）
  原句：## 私有辅助引理：标准上涨折线
  替换：## 私有辅助引理：`StandardUpPrices` 首段向下七段上涨折线

- 第 1631 行 `section-doc`（过程编号残留且节标题宽于陈述）
  原句：## 第 5 项：标准上涨折线不判升级
  替换：## `StandardUpPrices` 首段向下七段上涨折线的不升级与普通块性质

- 第 1633 行 `standardUp_not_upgrade`（漏写途径二起点 0、任意历史与首段向下限定）
  原句：对任意线性序价格载体上满足 `StandardUpPrices` 的七段标准两枢上涨折线，
对全部 `j` 均有途径二为假，且全部参数档的九段规则在起点 0 均不判为升级块（`carryClass ≠ some 1`）。
  替换：对任意线性序价格载体上满足 `StandardUpPrices p0 p1 p2 p3 p4 p5 p6 p7` 的首段向下七段折线 `xs := polySegs [p0, p1, p2, p3, p4, p5, p6, p7]`，对任意参数档 `p : CarryNineParams`（全部 8 组）、任意历史 `past` 与任意 `j`，起点 0 的途径二判定 `earlyTimingPullback xs 0 j = false`，且 `carryClass p xs past 0 j ≠ some 1`。

- 第 1712 行 `standardUp_zZone_separated_and_default_ordinary`（漏写首段向下、默认参数名、任意历史与非 4 处为 `none`）
  原句：对满足 `StandardUpPrices` 的七段标准两枢上涨折线，前枢 `[0, 4)` 与后枢 `[4, 7)` 存在，
全包络 `zone` 判为向上扩展而教义外缘 `zZone` 判为向上分离（`expandsWith = false`），
且默认九段规则在起点 0 仅于 `j = 4` 给出普通块 `some 0`。
  替换：对任意线性序价格载体上满足 `StandardUpPrices p0 p1 p2 p3 p4 p5 p6 p7` 的首段向下七段折线 `xs := polySegs [p0, p1, p2, p3, p4, p5, p6, p7]` 与任意历史 `past`，存在前枢 `z1`（`Center.window? xs 0 4 = some z1`）与后枢 `z2`（`Center.window? xs 4 7 = some z2`），满足 `relPos z1.zone z2.zone = .expansionUp`、`relPos z1.zZone z2.zZone = .separatedUp` 与 `expandsWith z1 z2 = false`；且在默认参数档 `CarryNineParams.default` 下，对任意 `j`，`carryClass CarryNineParams.default xs past 0 j` 于 `j = 4` 返回 `some 0`，其余 `j` 返回 `none`。

- 第 1771 行 `section-doc`（过程编号残留）
  原句：## 第 8 项：塔的移位（层深一致与重起）
  替换：## 塔的移位（层深一致与重起）

- 第 1773 行 `carryNine_depthShiftAgreement`（参数档覆盖与谓词实参未写清）
  原句：对任意参数档 `p : CarryNineParams` 与任意层深平移量 `k`，
`carryNineRule p` 的评分与确认标志均不依赖层深，满足 `DepthShiftAgreement`。
  替换：对任意参数档 `p : CarryNineParams`（覆盖全部 8 组参数组合）与任意层深平移量 `k`，`carryNineRule p` 满足 `DepthShiftAgreement (carryNineRule p) (carryNineRule p) k`（`rank` 与 `confirmed` 在层深 `j` 与 `k + j` 处逐点相等）。

- 第 1780 行 `carryNine_depthShiftRank`（参数档覆盖与谓词实参未写清）
  原句：对任意参数档 `p : CarryNineParams` 与任意层深平移量 `k`，
`carryNineRule p` 满足 `DepthShiftRank`。
  替换：对任意参数档 `p : CarryNineParams`（覆盖全部 8 组参数组合）与任意层深平移量 `k`，`carryNineRule p` 满足 `DepthShiftRank (carryNineRule p) (carryNineRule p) k`。

- 第 1787 行 `carryNine_local_canonical_restart_cuts_iff`（漏写前提 `k ≤ t.cuts.length` 与全 8 组参数档说明）
  原句：对任意参数档 `p : CarryNineParams` 与满足 `IsLocalCanonical t = true` 的塔 `t`，
从前 `k` 行切点实现出的阶段 `st` 按深度 0 重起运行 `carryNineRule p` 恰好对应剩余切点行 `t.cuts.drop k`。
  替换：对任意参数档 `p : CarryNineParams`（覆盖全部 8 组参数组合）、任意粗化方向策略 `dir`、基底 `base : AltSeq P` 与满足 `IsLocalCanonical t = true` 的塔 `t : LevelTower (carryNineRule p) dir base`，若 `k ≤ t.cuts.length` 且 `realize dir (Stage.bottom base) (t.cuts.take k) = some (lower, st)`，则对任意 `rows`，`Run (carryNineRule p) dir 0 st rows` 当且仅当 `rows = t.cuts.drop k`。

## `formal_math/ChanTest/CarryNineWitnesses.lean`（核 18 条，改 18 处）

- 第 6 行 `module-doc`（未说明手给构造、含过程编号且模块说明含断言）
  原句：# FM-22 默认九段进位规则具体见证与分离反例\n\n本文件为票 #2667 提供内核可判定的具体见证，覆盖：\n1. 块内连续延伸界 9（默认档）与 10（独立进入段档）的紧性，以及总块长可超 9 的分离；\n2. 扫描器在线与离线 T 档在第二分量上的分离，以及非交替段列上 F 档与 T 档的分离；\n3. 途径二正例见证（正式第三类事件与按 `zZone` 扩展）；\n4. 标准上涨折线经典判例（全包络误判扩展而 `zZone` 判上涨、默认规则不判升级）；\n5. 默认规则多升级候选时由 `score = 2` 唯一占优打破多候选的见证。
  替换：# 九段进位规则具体见证与分离例\n\n本文件收基于手给构造的 `Nat` 价位段列与手给参数档的若干具体见证主题，包括：\n1. 块内单核连续延伸界（默认档 `CarryNineParams.default` 与独立进入段档 `reqEntryParams`）的紧性例及单核延伸界与总块长界的分离例；\n2. 离线与在线扫描器在 `requireThird = true` 档的分离例，以及离线扫描器在非交替段列上 `requireThird = false` 档与 `requireThird = true` 档的分离例；\n3. 途径二 `earlyTimingPullback` 的正例见证；\n4. 首段向下的 7 段手给上涨折线判例；\n5. 默认参数档 `CarryNineParams.default` 在多升级候选下的占优筛选例。\n各条结论与输入见各自声明。

- 第 23 行 `polyNat`（辅助定义不完整）
  原句：由自然数价位表构造相邻端点相接的段列。
  替换：由自然数价位表 `ps` 按相邻价位对 `(a, b)` 与 0 起下标 `i` 构造 `List (Seg Nat)`：`a < b` 时方向取 `.up`，否则（含 `a = b`）取 `.down`，值域区间取 `[min a b, max a b]`，来源跨度取 `[i, i + 1]`，入口价取 `a`，出口价取 `b`（表长不足 2 时返回空列）。

- 第 32 行 `reqEntryParams`（未说明手给构造且未写清参数字段）
  原句：独立进入段对照参数档（其余沿用默认）。
  替换：手给的独立进入段对照参数档：`{ CarryNineParams.default with entry := .requireEntry }`。

- 第 36 行 `flat9Segs`（未说明手给构造）
  原句：9 段平震严格交替折线，用于默认档延伸界 9 的紧性见证。
  替换：手给构造的 9 段平震严格交替折线（价位 `[0, 1, 0, 1, 0, 1, 0, 1, 0, 1]`），用于默认参数档 `CarryNineParams.default` 延伸界 9 的紧性见证。

- 第 39 行 `flat10Segs`（未说明手给构造）
  原句：10 段平震严格交替折线，用于独立进入段档延伸界 10 的紧性见证。
  替换：手给构造的 10 段平震严格交替折线（价位 `[0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]`），用于手给参数档 `reqEntryParams` 延伸界 10 的紧性见证。

- 第 42 行 `leadPlusNineSegs`（未说明手给构造且在定义上作下游断言）
  原句：10 段带 1 段前导的九段进位严格交替折线，总块长为 10 而单核连续延伸为 9。
  替换：手给构造的 10 段严格交替折线（价位 `[10, 20, 0, 1, 0, 1, 0, 1, 0, 1, 0]`），第 0 段 `[10, 20]` 为前导段、后 9 段围绕 `[0, 1]` 震荡，用于分离默认参数档 `CarryNineParams.default` 下的单核延伸界 9 与总块长界 9。

- 第 45 行 `pullback7Segs`（未说明手给构造且缩写未释义）
  原句：7 段严格交替折线，既见证途径二向下扩展升级，又分离离线与在线 T 档的第二分量。
  替换：手给构造的 7 段严格交替折线（价位 `[0, 3, 2, 3, 0, 1, 0, 1]`），用于途径二 `earlyTimingPullback` 正例见证以及离线与在线扫描器 `requireThird = true` 档第二分量的分离见证。

- 第 48 行 `nonAlt7Segs`（未说明手给构造且未限定离线扫描器）
  原句：7 段非交替共端路径，用于分离扫描器 `requireThird = false` 档与 `requireThird = true` 档。
  替换：手给构造的 7 段非交替共端段列（价位 `[0, 1, 0, 2, 3, 0, 2, 3]`），用于分离离线扫描器 `firstBreakOrExpand?` 的 `requireThird = false` 档与 `requireThird = true` 档。

- 第 51 行 `standardUp7Segs`（未说明手给构造与首段向下）
  原句：经典 7 段标准两枢上涨折线（10->6->9->7->20->16->19->17）。
  替换：手给构造的首段向下 7 段上涨折线（价位 `[10, 6, 9, 7, 20, 16, 19, 17]`，满足 `StandardUpPrices` 构型）。

- 第 54 行 `multiUpgrade8Segs`（未说明手给构造且在定义上作下游断言）
  原句：8 段严格交替折线，在默认规则下同时产生 `score = 2` 与 `score = 1` 两个升级候选。
  替换：手给构造的 8 段严格交替折线（价位 `[4, 5, 3, 4, 1, 3, 2, 3, 0]`），用于展示默认参数档 `CarryNineParams.default` 在起点 0 同时产生 `score = 2` 与 `score = 1` 两个升级候选时的占优筛选。

- 第 57 行 `default_carryBound_tight_at_9`（过程编号残留且未明写手给输入与固定参数）
  原句：第 2 项紧性见证（默认档）：在 9 段平震折线 `flat9Segs` 上，默认规则给出块尾 `[(9, 2)]`，
满足 `CarryBounded ... 9 = true` 但 `CarryBounded ... 8 = false`。
  替换：延伸界 9 的紧性见证：在手给 9 段折线 `flat9Segs`、层深 0、空历史 `[]`、起点 0 上，默认参数档 `carryNineRule CarryNineParams.default` 给出块尾列表 `[(9, 2)]`，且 `CarryBounded` 取界 9 为 `true`、取界 8 为 `false`。

- 第 65 行 `requireEntry_carryBound_tight_at_10`（过程编号残留且未明写手给输入、单档范围与固定参数）
  原句：第 2 项紧性见证（独立进入段档）：在 10 段平震折线 `flat10Segs` 上，独立进入段档给出块尾 `[(10, 2)]`，
满足 `CarryBounded ... 10 = true` 但 `CarryBounded ... 9 = false`。
  替换：延伸界 10 的紧性见证：在手给 10 段折线 `flat10Segs`、层深 0、空历史 `[]`、起点 0 上，手给参数档 `reqEntryParams`（即 `{ CarryNineParams.default with entry := .requireEntry }`）的 `carryNineRule reqEntryParams` 给出块尾列表 `[(10, 2)]`，且 `CarryBounded` 取界 10 为 `true`、取界 9 为 `false`。

- 第 73 行 `default_blockLength_exceeds_9_with_lead`（过程编号残留且未明写手给输入与固定参数）
  原句：第 2 项单核延伸界与总块长界分离见证：在 1 段前导加 9 段同核的 `leadPlusNineSegs` 上，
默认规则给出块尾 `[(10, 2)]`，满足 `CarryBounded ... 9 = true` 而 `BlockLengthBounded ... 9 = false`。
  替换：单核延伸界与总块长界分离见证：在手给 10 段折线 `leadPlusNineSegs`、层深 0、空历史 `[]`、起点 0 上，默认参数档 `carryNineRule CarryNineParams.default` 给出块尾列表 `[(10, 2)]`，且 `CarryBounded` 取界 9 为 `true` 而 `BlockLengthBounded` 取界 9 为 `false`。

- 第 81 行 `scanner_online_vs_offline_hasExp_sep`（宽于陈述、过程编号残留且缩写未释义）
  原句：第 3 项在线与离线 T 档分离见证：在 `pullback7Segs` 上，最大延伸枢 `[0, 4)` 的 `departureIndex? .down` 为 `some 3`，
离线 T 档返回 `some (4, true)`，在线 T 档返回 `some (4, false)`（切点均为 4，第二分量分离）。
  替换：在线与离线扫描器 `requireThird = true` 档分离见证：在手给 7 段折线 `pullback7Segs` 与起点 0 上，起点 0 的最大延伸枢 `z`（`Center.window? pullback7Segs 0 (0 + extRun pullback7Segs 0)`）满足 `(z.stop, z.departureIndex? .up pullback7Segs <|> z.departureIndex? .down pullback7Segs) = (4, some 3)`，离线扫描器 `firstBreakOrExpand? pullback7Segs 0 true = some (4, true)`，在线扫描器 `firstOnlineBreakOrExpand? pullback7Segs 0 true = some (4, false)`。

- 第 91 行 `scanner_nonAlt_false_vs_true_sep`（宽于陈述、过程编号残留且缩写未释义）
  原句：第 3 项非交替路径上 F 档与 T 档分离见证：在 `nonAlt7Segs` 上，
最大延伸枢的 `departureIndex?` 与离线 T 档均为 `none`，而 F 档返回 `some (3, true)`。
  替换：非交替段列上离线扫描器 `requireThird = false` 档与 `requireThird = true` 档分离见证：在手给 7 段非交替段列 `nonAlt7Segs` 与起点 0 上，`(Center.window? nonAlt7Segs 0 (0 + extRun nonAlt7Segs 0)).bind (fun z => z.departureIndex? .up nonAlt7Segs <|> z.departureIndex? .down nonAlt7Segs) = none`，离线 `requireThird = true` 档 `firstBreakOrExpand? nonAlt7Segs 0 true = none`，离线 `requireThird = false` 档 `firstBreakOrExpand? nonAlt7Segs 0 false = some (3, true)`。

- 第 100 行 `pullback_witness_third_and_zZone`（过程编号残留且漏写手给输入与陈述中其余两项）
  原句：第 4 项途径二正例见证：在 `pullback7Segs` 上，`earlyTimingPullback` 于 `j = 7` 为真，
默认规则评分 `some 2`，前枢 `[0, 4)` 在 `k = 3` 处满足正式向下第三类事件，
后枢 `[4, 7)` 与前枢按 `zZone` 为 `.expansionDown`。
  替换：途径二正例见证：在手给 7 段折线 `pullback7Segs` 上，起点 0、终点 `j = 7` 的途径二判定 `earlyTimingPullback pullback7Segs 0 7 = true`，默认参数档评分 `carryScore CarryNineParams.default pullback7Segs [] 0 7 = some 2`，前枢 `[0, 4)` 与后枢 `[4, 7)` 存在且满足 `z.thirdAt .down pullback7Segs 3 = true`、`firstSeedFrom pullback7Segs 4 = some 4`、`relPos z.zZone next.zZone = .expansionDown` 及 `expandsWith z next = true`。

- 第 113 行 `standardUp_example_not_upgrade_and_uptrend`（两处宽于陈述且过程编号残留）
  原句：第 5 项标准上涨折线经典判例见证：在 `standardUp7Segs`（10->6->9->7->20->16->19->17）上，
前枢 `[0, 4)` 与后枢 `[4, 7)` 存在，全包络判为 `.expansionUp` 而 `zZone` 判为 `.separatedUp`，
途径二为假，默认规则起点 0 合法块尾恰为 `[(4, 0)]`，且由该两枢构成的 `Finished` 分类为 `some .uptrend`。
  替换：首段向下 7 段上涨折线具体判例见证：在手给折线 `standardUp7Segs`（价位 `[10, 6, 9, 7, 20, 16, 19, 17]`）上，前枢 `[0, 4)` 与后枢 `[4, 7)` 存在且满足 `relPos z1.zone z2.zone = .expansionUp`、`relPos z1.zZone z2.zZone = .separatedUp`、`expandsWith z1 z2 = false`；`earlyTimingPullback standardUp7Segs 0 7 = false`；默认参数档 `carryNineRule CarryNineParams.default` 在层深 0、空历史 `[]`、起点 0 的块尾列表为 `[(4, 0)]`；且存在 `b : Finished standardUp7Segs` 满足 `b.first = 0`、`b.stop = 7`、`b.centers.length = 2` 及 `classifyTrend b = some .uptrend`。

- 第 131 行 `default_multiple_upgrades_ranked_uniquely`（过程编号残留、用词略失准且未明写手给输入与固定参数）
  原句：第 7 项多候选评分破并列见证：在 8 段折线 `multiUpgrade8Segs` 上，
默认规则起点 0 同时产生 `j = 7`（`score = 2`）与 `j = 8`（`score = 1`）两个升级候选及普通候选 `j = 4`，
经优先规则筛选后占优块尾唯一为 `[7]`。
  替换：多升级候选占优筛选见证：在手给 8 段折线 `multiUpgrade8Segs`、层深 0、空历史 `[]`、起点 0 上，默认参数档 `carryNineRule CarryNineParams.default` 给出合法块尾列表 `[(4, 0), (7, 2), (8, 1)]`，经 `preferred` 筛选并取首分量后唯一余 `[7]`。

## `formal_math/ChanTest/CarryNineBoundaryWitnesses.lean`（核 7 条，改 5 处）

- 第 12 行 `mkS`（辅助定义不完整）
  原句：手给的单段：方向 `d`，区间 `[lo, hi]`，来源跨度 `[i, i + 1]`。
  替换：构造单个 `Seg Nat`：方向取 `d`，值域区间取 `[lo, hi]`（须 `h : lo ≤ hi`），来源跨度取 `[i, i + 1]`，入口价固定取 `lo`，出口价固定取 `hi`。

- 第 32 行 `altNonJoined_separates_false_vs_true`（漏写起点 0 且未释义两档含义）
  原句：在这条手给的段列上，离线与在线扫描的 `true` 档都返回 `none`，`false` 档都返回 `some (4, true)`。
  替换：在手给严格交替但不共端的段列 `altNonJoined.items` 与起点 0 上，离线扫描器 `firstBreakOrExpand?` 与在线扫描器 `firstOnlineBreakOrExpand?` 的 `requireThird = true` 档（要求正式第三类事件）均返回 `none`，`requireThird = false` 档（允许越核扩展闭合）均返回 `some (4, true)`。

- 第 43 行 `standardUp8_with_up_entry_upgrades_under_default`（参数归属有误、漏写终点 8 且泛称参数档）
  原句：在这条手给折线上，默认参数档的 `earlyTimingPullback` 在起点 0、终点 8 为真，`carryClass` 返回 `some 1`，
起点 0 的尾为 `(5, 0)` 与 `(8, 2)`；起点 1 的 `earlyTimingPullback` 为假；`requireEntry` 档在起点 0 只有尾 `(5, 0)`。
  替换：在手给 8 段折线 `standardUpWithUpEntry8` 上，途径二判定 `earlyTimingPullback standardUpWithUpEntry8 0 8 = true` 且 `earlyTimingPullback standardUpWithUpEntry8 1 8 = false`；在默认参数档 `CarryNineParams.default`、空历史 `[]` 下，`carryClass CarryNineParams.default standardUpWithUpEntry8 [] 0 8 = some 1`，层深 0、起点 0 的块尾列表为 `[(5, 0), (8, 2)]`；而手给参数档 `{ CarryNineParams.default with entry := .requireEntry }` 在层深 0、空历史 `[]`、起点 0 的块尾列表为 `[(5, 0)]`。

- 第 54 行 `flat9`（文档串范围超出所注声明）
  原句：手给的 9 段与 10 段平摆折线，以及八组参数档。
  替换：手给构造的 9 段平摆严格交替折线（价位 `[0, 1, 0, 1, 0, 1, 0, 1, 0, 1]`）。

- 第 68 行 `all8Params_carryBound_tight`（漏写固定层深、历史、起点与折线对应规则）
  原句：对列出的八组参数档，在对应的手给平摆折线上，`CarryBounded` 取各档的 `carryBound` 为真、取它减一为假。
  替换：对 `all8Params` 列出的全部 8 组 `CarryNineParams` 参数档，在对应手给平摆折线（`p.entry = .mayIncludeFirst` 取 9 段 `flat9`，`p.entry = .requireEntry` 取 10 段 `flat10`）、层深 0、空历史 `[]`、起点 0 上，`CarryBounded (carryNineRule p)` 取界 `p.carryBound` 为 `true`、取界 `p.carryBound - 1` 为 `false`。

## 观察

1. 无文档串声明与缺失模块说明：`formal_math/ChanTest/CarryNineBoundaryWitnesses.lean` 没有文件级模块说明 `/-! ... -/`，且 `polyN`（第 17 行）、`altNonJoined`（第 30 行）、`flat10`（第 56 行）与 `all8Params`（第 58 行）无文档串；其中原第 54 行 `/--` 文档串意在统称 `flat9`、`flat10` 与 `all8Params`，但 Lean 语法仅将其绑定到 `flat9`，清单已将其收窄为仅描述 `flat9`。`formal_math/Chan/Proofs/CarryNineBasics.lean` 中的 28 条 `private theorem` 均无文档串，仅由 5 条 `/-! ## 私有辅助引理：... -/` 分节。
2. 冻结见证命名与陈述窄度对照（名字属冻结内容，不提改名建议，仅由文档串补清）：`CarryNineWitnesses.lean` 的 `requireEntry_carryBound_tight_at_10` 仅验证单个手给参数档 `reqEntryParams`（其余三字段沿用默认），而非全部 4 组 `.requireEntry` 参数档（全 8 组紧性另见 `CarryNineBoundaryWitnesses.lean` 的 `all8Params_carryBound_tight`）；`scanner_nonAlt_false_vs_true_sep` 仅检验离线扫描器 `firstBreakOrExpand?`，未检验在线扫描器 `firstOnlineBreakOrExpand?`；`standardUp_example_not_upgrade_and_uptrend` 仅验证 `earlyTimingPullback standardUp7Segs 0 7 = false` 与默认档起点 0 的块尾列表为 `[(4, 0)]`，且其存在断言在类型上仅约束 `b.first = 0 ∧ b.stop = 7 ∧ b.centers.length = 2 ∧ classifyTrend b = some .uptrend`，未暴露 `b.centers = [z1, z2]`。
3. 辅助构造函数细节：`CarryNineBoundaryWitnesses.lean` 的 `mkS` 对任意方向 `d` 均把 `entry` 固定为 `lo`、`exit` 固定为 `hi`（对 `.down` 段亦然）；`CarryNineBasics.lean` 的 `segFromPair` 与 `CarryNineWitnesses.lean` 的 `polyNat` 均在 `a < b` 时取 `.up`、否则（含 `a = b` 平端）取 `.down`，替换句均已按定义体写清。
4. 引文、禁用符号与过程叙述排查：三个文件均无新写的「课号:行号」引文或缠论原文句子，均无破折号与装饰性表情符号，亦无「待反例先行检验」「不是已证事实」「本 PR」「草案」「待证」等草稿遗留表述；但 `CarryNineBasics.lean` 含 5 处孤立的「第 X 项」节标题编号与 1 处「主干」过程词，`CarryNineWitnesses.lean` 模块头含「FM-22」「票 #2667」且 8 条见证均带「第 X 项」过程编号，均已列入替换清单清除。
5. 节标题替换说明：`CarryNineBasics.lean` 中 7 处待改的 `/-! ## ... -/` 节标题不挂在单个声明上，清单中声明名位置统一记为 `section-doc`，行号对应各条 `/-! ## ... -/` 所在行，原句与替换均省略首尾 `/-!` 与 `-/`，便于按行回写。
