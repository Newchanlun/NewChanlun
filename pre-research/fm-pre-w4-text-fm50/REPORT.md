## `formal_math/Chan/Proofs/LivenessBasics.lean`（核 33 条，改 13 处）

- 第 9 行 `module-doc`（方向表述不准）
  原句：# 无限走势、柱集可观测性、最终稳定与有界终结基础定理

本模块给出 `prefixOf`、`PrefixObservable`、`EventuallyStable`、`DecompExistsSpec`、
`WeakSafetySpec` 与 `UnboundedWeakSafetySpec`、`BoundedTerminationSpec` 与
`BoundedTerminationPerLayer` 以及 `MinThree` 塔深度下界的相关定理。
各条的前提与结论见各自的陈述。
  替换：# 无限走势、柱集可观测性、最终稳定与有界终结基础定理\n\n本模块收录 `prefixOf`、`PrefixObservable`、`EventuallyStable`、`DecompExistsSpec`、`WeakSafetySpec` 与 `UnboundedWeakSafetySpec`、`BoundedTerminationSpec` 与 `BoundedTerminationPerLayer` 以及 `MinThree` 合法塔指数界的相关定理。

- 第 29 行 `section-doc`（票面编号）
  原句：## 第 1 项（a）：`prefixOf` 与 `PrefixObservable` 基本引理
  替换：## `prefixOf` 与 `PrefixObservable` 基本引理

- 第 67 行 `prefixOf_eq_of_le`（边界措辞不严）
  原句：若两条无限路径在较长前缀 `n` 上相等且 `m ≤ n`，则它们在较短前缀 `m` 上也相等。
  替换：若 `m ≤ n` 且两条无限路径的前 `n` 项前缀相等，则它们的前 `m` 项前缀也相等。

- 第 149 行 `section-doc`（票面编号）
  原句：## 第 1 项（b）：`EventuallyStable` 基本引理与 `History` 桥接
  替换：## `EventuallyStable` 基本引理与 `History` 桥接

- 第 212 行 `section-doc`（票面编号、过程用语与未明规格宽松）
  原句：## 第 2 项：新式 `DecompExistsSpec` 对一切规则成立
  替换：## `DecompExistsSpec` 由空塔或单块塔无条件满足

- 第 233 行 `decompExistsSpec_all_rules`（过程用语与未明规格宽松）
  原句：新式存在规格 `DecompExistsSpec` 对任意线序载体、任意块规则、任意粗化方向策略与任意基底抽取器无条件成立，不要求接口律、确定性或三段下界。
  替换：`DecompExistsSpec` 对任意线序载体、任意块规则、任意粗化方向策略与任意基底抽取器均成立，不要求接口律、确定性或三段下界；这是因为该规格本身较宽，零点无合法块尾时取空塔、存在合法块尾时取单行单块塔即可满足，并非有内容的完整分解存在性。

- 第 295 行 `section-doc`（票面编号、过程用语与蕴含写成等价）
  原句：## 第 3 项（补充）：弱安全两读法在即时登记下的反方向等价
  替换：## 弱安全两读法在即时登记下的反方向蕴含

- 第 304 行 `weakSafety_of_unbounded_of_immediate_registration`（前提未写全与下标表述不一）
  原句：对任意价格线序（允许有最小元），若读层器保证任一在时刻 `t` 账本中出现且成枢末时刻不晚于 `t` 的中枢在成枢前缀 `z.c.source.last + 1` 上即已入账，则无期限弱安全 `UnboundedWeakSafetySpec` 推出有期限弱安全 `WeakSafetySpec`。
  替换：对任意线序价格 `P`（允许有最小元）、块规则 `rule`、读层器 `readStage` 与买点谓词 `buyNow`，若满足即时登记前提（对任意无限路径 `x`、层深 `depth`、时刻 `t` 与中枢 `z`，只要 `z` 出现在 `readStage depth (prefixOf x (t + 1))` 的账本中枢列表且 `z.c.source.last ≤ t`，则 `z` 已出现在 `readStage depth (prefixOf x (z.c.source.last + 1))` 的账本中枢列表），则无期限弱安全 `UnboundedWeakSafetySpec` 推出有期限弱安全 `WeakSafetySpec`。

- 第 337 行 `section-doc`（票面编号、过程用语与省略前提）
  原句：## 第 4 项（补充）：有界终结的界单调性、有界按层界刻画、零界不可行与 `MinThree` 塔支撑指数下界及共用界否证
  替换：## 有界终结（`BoundedTerminationSpec` 与 `BoundedTerminationPerLayer`）的界单调性、有界按层界刻画、带待决实例的零界否证与 `MinThree` 塔指数下界

- 第 339 行 `boundedTerminationSpec_mono_bound`（边界措辞不严）
  原句：若 `b₁ ≤ b₂` 且跨层共用界 `b₁` 的 `BoundedTerminationSpec` 成立，则更大共用界 `b₂` 的 `BoundedTerminationSpec` 也成立。
  替换：若 `b₁ ≤ b₂` 且跨层共用界 `b₁` 的 `BoundedTerminationSpec` 成立，则共用界 `b₂` 的 `BoundedTerminationSpec` 也成立。

- 第 351 行 `boundedTerminationPerLayer_mono_bound`（未明示规格符号）
  原句：若按层界函数逐层满足 `f d ≤ g d` 且 `f` 的按层有界终结成立，则 `g` 的按层有界终结也成立。
  替换：若按层界函数逐层满足 `f d ≤ g d` 且按层界 `f` 的 `BoundedTerminationPerLayer` 成立，则按层界 `g` 的 `BoundedTerminationPerLayer` 也成立。

- 第 488 行 `not_uniform_boundedTermination_of_minThree_tower`（行下标未写明）
  原句：若规则满足三段下界 `MinThree`，基底抽取段数不超过历史长度，合法塔族为读层器正层深的完成与升级提供对应行支撑，
且对任意深度阈值 `k` 存在活性路径在首项非空前缀 `prefixOf x 1` 上于某层深 `depth ≥ k` 具有待决对象，
则任意跨层共用常数界 `B` 的 `BoundedTerminationSpec` 均不成立。
  替换：若规则满足三段下界 `MinThree`，对任意有限历史 `h` 基底抽取段数不超过 `h.length` 且 `ValidDecomp (towerOf h) = true`，塔族对任意正层深 `depth`（`0 < depth`）的完成与升级均提供第 `depth - 1` 行支撑（`rows[depth - 1]? = some row`），且对任意深度阈值 `k` 存在满足 `live x` 的路径 `x` 与 `k ≤ depth`、对象 `id` 在 `prefixOf x 1` 上处于待决状态，则任意跨层共用常数界 `B` 的 `BoundedTerminationSpec` 均不成立。

- 第 521 行 `three_pow_le_add_perLayer_of_minThree_tower`（遗漏前提与行下标未写明）
  原句：定量逐层指数下界：若规则满足三段下界 `MinThree`，基底抽取段数不超过历史长度，
合法塔族为读层器正层深的完成与升级提供对应行支撑，且按层界 `boundFn` 满足 `BoundedTerminationPerLayer`，
则对任意起始前缀长度 `n` 与存在待决对象的正层深 `depth`，必有 `3 ^ depth ≤ n + boundFn depth`。
  替换：若规则满足三段下界 `MinThree`，对任意有限历史 `h` 基底抽取段数不超过 `h.length` 且 `ValidDecomp (towerOf h) = true`，塔族对任意正层深 `depth`（`0 < depth`）的完成与升级均提供第 `depth - 1` 行支撑（`rows[depth - 1]? = some row`），且按层界 `boundFn` 满足 `BoundedTerminationPerLayer`，则对任意起始前缀长度 `n` 与正层深 `depth`（`0 < depth`），只要存在满足 `live x` 的路径 `x` 与对象 `id` 在 `prefixOf x n` 上于层深 `depth` 处于待决状态，必有 `3 ^ depth ≤ n + boundFn depth`。

## `formal_math/ChanTest/LivenessWitnesses.lean`（核 51 条，改 38 处）

- 第 9 行 `module-doc`（票号与过程用语、过时文件名与夸大范围）
  原句：# FM-50（#2669）M18 无限走势与可观测性具体见证与反例

本文件给出 FM-50 各缺失项的反例见证、规格分离见证，以及 `Fm50Stmts.lean` 中所有带前提陈述的
前提可满足性实例。所有证明均在内核写完，不含未证占位。
文中的路径、基底、切点行、塔、读层器与时钟凡未注明由规则算得的，都是手给的具体对象；
读层器只在类型上绑定规则，其段表与中枢是手给常量，不是由该规则切分算得。
  替换：# 无限走势、柱集可观测性、最终稳定与有界终结具体见证与反例\n\n本文件收录 `Chan.Proofs.LivenessBasics` 相关的具体计算见证、反例见证、规格分离见证与前提可满足性实例，涵盖 `prefixOf`、`PrefixObservable`、`EventuallyStable`、`DecompExistsSpec`、`WeakSafetySpec` 与 `UnboundedWeakSafetySpec`、`BoundedTerminationSpec` 与 `BoundedTerminationPerLayer` 以及 `MinThree` 合法塔相关陈述；各条所用手给对象与具体范围见各声明说明。

- 第 27 行 `section-doc`（票面编号）
  原句：## 第 1 项见证：`prefixOf`、`PrefixObservable` 与 `EventuallyStable`
  替换：## `prefixOf`、`PrefixObservable` 与 `EventuallyStable` 见证

- 第 35 行 `lastBoolReadout`（未明手给）
  原句：读取历史末项的布尔读数器（空历史取 `false`）。
  替换：手给布尔读数器：读取历史末项，空历史取 `false`。

- 第 38 行 `headBoolReadout`（辅助定义描述不准与未明手给）
  原句：仅在首项处取值的布尔读数器（空历史取 `false`）。
  替换：手给布尔读数器：读取历史首项，空历史取 `false`。

- 第 41 行 `indexBoolReadout`（数值不在定义体中与辅助定义描述偏宽）
  原句：延迟 `0` 步因果读数器：直接读历史第 `i` 项（越界取 `false`）。
  替换：手给按位置布尔读数器：读取历史第 `i` 项，越界时取 `false`。

- 第 44 行 `wit_prefixOf_basic`（票面编号）
  原句：第 1 项（a）具体计算见证：验证 `prefixOf` 在手给路径 `altBoolPath` 上的长度、内容与前缀关系，
同时见证 `prefixOf_isPrefix_of_le` 与 `prefixOf_eq_of_le` 的前提可满足。
  替换：具体计算见证：在手给路径 `altBoolPath` 上核验 `prefixOf altBoolPath 4` 的长度为 `4`、内容为 `[false, true, false, true]`，以及 `prefixOf altBoolPath 2` 是其列表前缀，并给出 `prefixOf_isPrefix_of_le` 与 `prefixOf_eq_of_le` 的前提可满足实例（`2 ≤ 4` 与 `prefixOf altBoolPath 4 = prefixOf altBoolPath 4`）。

- 第 79 行 `wit_prefixObservable_open_and_complement_fails`（票面编号）
  原句：第 1 项（a）补集反例与前提见证：在 `InfPath Bool` 上，「存在时刻取 `true`」满足 `PrefixObservable`，
但其补集「一切时刻取 `false`」不满足 `PrefixObservable`；同时见证 `prefixObservable_and`、
`prefixObservable_or` 与 `prefixObservable_iExists` 的前提可满足。
  替换：补集反例与前提见证：在 `InfPath Bool` 上，「存在时刻 `t` 使 `x t = true`」满足 `PrefixObservable`，而其补性质「对任意时刻 `t` 均有 `x t = false`」不满足 `PrefixObservable`；首个合取项同时给出满足 `PrefixObservable` 的路径性质实例，可实例化 `prefixObservable_and`、`prefixObservable_or` 与 `prefixObservable_iExists` 的前提。

- 第 98 行 `wit_prefixObservable_countable_inter_fails`（票面编号与省略载体范围）
  原句：第 1 项（a）可数交反例：对每个 `k`，单点条件 `x k = false` 均满足 `PrefixObservable`，
但它们的可数交 `∀ k, x k = false` 不满足 `PrefixObservable`。
  替换：可数交反例：在 `InfPath Bool` 上，对每个 `k : Nat`，单点条件 `x k = false` 均满足 `PrefixObservable`，但它们的可数交 `∀ k, x k = false` 不满足 `PrefixObservable`。

- 第 111 行 `wit_eventuallyStable_not_prefixObservable_and_not_confirmed`（票面编号、未明手给与表述比陈述宽）
  原句：第 1 项（b）分离见证：对末项读数器 `lastBoolReadout`，沿恒假路径 `zeroBoolPath` 满足 `EventuallyStable`，
但 `EventuallyStable lastBoolReadout` 不满足 `PrefixObservable`，且在任意有限前缀上均未 `Confirmed`；
同时见证 `eventuallyStable_comp` 的前提可满足。
  替换：分离见证：对手给末项读数器 `lastBoolReadout` 与手给恒假路径 `zeroBoolPath`，`EventuallyStable lastBoolReadout zeroBoolPath` 成立，但 `EventuallyStable lastBoolReadout` 不满足 `PrefixObservable`，且对任意 `n`，`lastBoolReadout` 在前缀 `prefixOf zeroBoolPath n` 上均不满足 `Confirmed`；首个合取项同时见证 `eventuallyStable_comp` 的前提可满足。

- 第 161 行 `wit_confirmed_and_delayedCausal_premises`（票面编号、具体实例写成一般规律与未明手给）
  原句：第 1 项（b）前提见证：在非空前缀上 `headBoolReadout` 满足 `Confirmed`，
`indexBoolReadout` 满足延迟 `0` 的 `DelayedCausal`（分别见证 `eventuallyStable_of_confirmed_prefix`
与 `eventuallyStable_of_delayedCausal` 的前提可满足）。
  替换：前提见证：手给读数器 `headBoolReadout` 在手给路径 `zeroBoolPath` 的长度为 `1` 的前缀 `prefixOf zeroBoolPath 1` 上满足 `Confirmed`，手给按位置读数器 `indexBoolReadout` 满足延迟 `0` 的 `DelayedCausal`（分别见证 `eventuallyStable_of_confirmed_prefix` 与 `eventuallyStable_of_delayedCausal` 的前提可满足）。

- 第 175 行 `section-doc`（票面编号、过程用语与具体实例写成一般规律）
  原句：## 第 2 项见证：不满足接口律的规则仍满足新式 `DecompExistsSpec`
  替换：## 违反接口律规则 `badNoLawsRule` 在手给单段基底上的单行塔实例见证

- 第 184 行 `oneRowBadTower`（数值不在定义体中与辅助定义描述超出定义体）
  原句：在不满足接口律的 `badNoLawsRule` 下于 `oneSegBase` 手给的单行塔 `[0, 1]`。
  替换：基于 `badNoLawsRule`、粗化策略 `.firstSegment` 与手给基底 `oneSegBase` 构造的手给单行塔（切点行取 `oneSegRow`）。

- 第 188 行 `wit_decompExistsSpec_badNoLawsRule`（票面编号、过程用语与名实边界未明）
  原句：第 2 项具体见证：违反接口律的 `badNoLawsRule` 在手给 1 段基底上以手给单行塔 `[0, 1]` 满足
`ValidDecomp = true` 与新式 `DecompExistsSpec` 的首块进展子句。
  替换：具体实例见证：证 `badNoLawsRule` 不满足 `InterfaceLaws`，且在手给基底 `oneSegBase` 上，手给单行塔 `oneRowBadTower` 满足 `ValidDecomp oneRowBadTower = true`、`badNoLawsRule.ends 0 oneSegBase.items [] 0 ≠ []`、`oneRowBadTower.cuts.head? = some [0, 1]` 与 `(badNoLawsRule.rank 0 oneSegBase.items [] 0 1).isSome = true`（仅核该单个基底上的 `DecompExistsSpec` 存在体与首块进展子句，不直接证明对全部历史全称的 `DecompExistsSpec`）。

- 第 199 行 `section-doc`（票面编号与夸大措辞）
  原句：## 第 3 项见证：`UnboundedWeakSafetySpec` 与 `WeakSafetySpec` 的全局分离及反方向前提实例
  替换：## `UnboundedWeakSafetySpec` 与 `WeakSafetySpec` 的分离见证及反方向蕴含前提实例

- 第 201 行 `carryDefault`（过程用语）
  原句：主干默认九段规则记号。
  替换：默认参数九段规则 `carryNineRule CarryNineParams.default` 的简记。

- 第 210 行 `wsCenter`（数值不在定义体中与未绑定记号）
  原句：由手给段表 `wsSteps` 经 `Center.window?` 算得的中枢，核区间 `[6, 8]`，第三段末时刻 `z.c.source.last = 3`。
  替换：由手给段表 `wsSteps` 在窗口 `0` 至 `3` 上经 `Center.window?` 算得的中枢（核端点与第三段跨度见 `wit_wsCenter_props`）。

- 第 305 行 `wsBuyNow`（辅助定义描述偏宽与数值不在定义体中）
  原句：弱安全见证用买点谓词：分解段表为空（仅在长度为 `1` 的前缀成立）。
  替换：手给买点谓词：分解段表为空（`d.steps = []`）。

- 第 308 行 `delayedWsReader`（数值不在定义体中与未绑定记号）
  原句：手给延迟登记开关读层器（仅类型上绑定 `carryDefault`，输出手给常量分解，并非由该规则切分算得）：
长度 `1` 返回空段表；当 `h[0]?` 与 `h[4]?` 均存在且 `h[0] ≤ h[4]` 时才把
`z.c.source.last = 3` 的 `wsCenter` 记入账本；其余前缀返回非空段表但无中枢。
  替换：手给延迟登记开关读层器（仅类型上绑定 `carryDefault`，输出手给常量分解，并非由该规则切分算得）：当 `h.length = 1` 时返回 `emptyCarryDecomp depth`；否则当 `h[0]?` 与 `h[4]?` 均存在且前者不大于后者时返回含 `wsCenter` 的 `formedWsDecomp depth`，其余情况返回无中枢的 `stepsNoCenterDecomp depth`。

- 第 319 行 `delayedExitPath`（辅助定义描述引入定义外语境与数值）
  原句：手给弱安全反例路径：`[10, 6, 8, 5, 10, 10, ...]`，在 `(0, 3]` 内始终低于买价 `10`，而在时刻 `4` 回到 `10`。
  替换：手给整数无限路径：按列表 `[10, 6, 8, 5, 10]` 取值，越界时恒取 `10`。

- 第 323 行 `wit_unboundedWeakSafety_without_weakSafety`（票面编号、过程用语与夸大措辞）
  原句：第 3 项（c）全局分离见证：在手给延迟登记开关读层器 `delayedWsReader`（类型上绑定主干规则
`carryDefault`，段表与中枢为手给常量）上，全路径无期限弱安全 `UnboundedWeakSafetySpec` 成立，
而有期限弱安全 `WeakSafetySpec` 不成立；它同时说明第 20 条的即时登记前提不能删。
  替换：分离见证：在 `Int`、规则 `carryDefault`、手给延迟登记开关读层器 `delayedWsReader`（段表与中枢为手给常量）与手给买点谓词 `wsBuyNow` 上，`UnboundedWeakSafetySpec` 成立而 `WeakSafetySpec` 不成立；该反例表明 `weakSafety_of_unbounded_of_immediate_registration` 的即时登记前提不能删去。

- 第 394 行 `immediateWsReader`（未绑定记号与辅助定义描述不全）
  原句：手给即时登记开关读层器（仅类型上绑定 `carryDefault`，输出手给常量分解，并非由该规则切分算得）：
长度 `1` 返回空段表；当 `h[0]?` 与 `h[3]?` 均存在且 `h[0] ≤ h[3]` 时登记
`z.c.source.last = 3` 的 `wsCenter`；其余前缀无中枢。
  替换：手给即时登记开关读层器（仅类型上绑定 `carryDefault`，输出手给常量分解，并非由该规则切分算得）：当 `h.length = 1` 时返回 `emptyCarryDecomp depth`；否则当 `h[0]?` 与 `h[3]?` 均存在且前者不大于后者时返回含 `wsCenter` 的 `formedWsDecomp depth`，其余情况返回无中枢的 `stepsNoCenterDecomp depth`。

- 第 405 行 `wit_immediate_registration_premises`（票面编号与过程叙述）
  原句：第 3 项（c）反方向前提非空见证：在 `Int` 与手给即时登记开关读层器 `immediateWsReader` 上，
`weakSafety_of_unbounded_of_immediate_registration` 的全部前提（即时登记、`UnboundedWeakSafetySpec`）
及结论 `WeakSafetySpec` 同时成立。首个合取项（`Int` 无最小元）是起草稿前提 `hnoBot` 的遗留记录，
合稿第 20 条已不要求它。
  替换：前提可满足见证：在 `Int`、规则 `carryDefault`、手给即时登记开关读层器 `immediateWsReader` 与手给买点谓词 `wsBuyNow` 上，`Int` 无最小元（`∀ p : Int, ∃ q : Int, q < p`，定理 `weakSafety_of_unbounded_of_immediate_registration` 本身不要求此项）、即时登记前提（对任意 `x`、`depth`、`t`、`z`，若 `z` 在 `prefixOf x (t + 1)` 账本中出现且 `z.c.source.last ≤ t`，则 `z` 在 `prefixOf x (z.c.source.last + 1)` 账本中已出现）、`UnboundedWeakSafetySpec` 与 `WeakSafetySpec` 同时成立。

- 第 495 行 `section-doc`（票面编号、过程用语与未明手给范围）
  原句：## 第 4 项见证：真实主干规则 `carryDefault` 上的有界终结分离与前提实例
  替换：## 有界终结的抽象读层器分离见证与 `carryDefault` 塔支撑前提实例

- 第 500 行 `carryGeomClock`（过程用语与辅助定义描述不全）
  原句：手给抽象几何时钟读层器（仅类型上绑定主干规则 `carryDefault`，`3 ^ k` 由时钟手给，
并非由九段规则机制导出）：层 `k` 在 `3 ^ k ≤ h.length` 时返回手给非空段表。
  替换：手给抽象几何时钟读层器（仅类型上绑定规则 `carryDefault`，`3 ^ k` 阈值由时钟手给，并非由九段规则机制导出）：层 `k` 在 `3 ^ k ≤ h.length` 时返回手给非空段表分解 `stepsNoCenterDecomp k`，否则返回空段表分解 `emptyCarryDecomp k`。

- 第 505 行 `carryClockOne`（过程用语与辅助定义描述不全）
  原句：手给抽象单步时钟读层器（仅类型上绑定主干规则 `carryDefault`）：非空前缀即返回手给非空段表。
  替换：手给抽象单步时钟读层器（仅类型上绑定规则 `carryDefault`，并非由该规则切分算得）：空历史返回 `emptyCarryDecomp k`，非空历史返回手给非空段表分解 `stepsNoCenterDecomp k`。

- 第 525 行 `wit_carryNine_perLayer_true_uniform_false`（票面编号与过程用语）
  原句：第 4 项（b）抽象读数器规格见证：在手给几何时钟读层器 `carryGeomClock`（类型上绑定
`carryNineRule CarryNineParams.default`，此为抽象读数器规格见证，并非由九段规则导出）上，按层界 `fun k => 3 ^ k` 的 `BoundedTerminationPerLayer` 成立，而对任意跨层共用界
`B`，主干 `BoundedTerminationSpec` 均不成立；同时见证 `boundedTerminationPerLayer_mono_bound` 与
`not_boundedTerminationSpec_zero` 的前提可满足。
  替换：抽象读层器规格分离见证（虽名含 `carryNine`，但所用 `carryGeomClock` 仅在类型上绑定 `carryDefault`，并非由九段规则机制导出）：在手给几何时钟读层器 `carryGeomClock`、恒真活性、恒真待决、完成谓词 `completeNonEmptyInt` 与恒假升级谓词上，按层界 `fun k => 3 ^ k` 的 `BoundedTerminationPerLayer` 成立，而对任意跨层共用常数界 `B` 的 `BoundedTerminationSpec` 均不成立；同时给出存在待决实例的合取项，见证 `boundedTerminationPerLayer_mono_bound` 与 `not_boundedTerminationSpec_zero` 的前提可满足。

- 第 552 行 `wit_carryNine_uniform_bound_one`（票面编号与名实边界未明）
  原句：第 4 项（a）统一界正例见证：在手给单步时钟读层器 `carryClockOne`（类型上绑定 `carryDefault`）上共用界 `1` 的
`BoundedTerminationSpec` 成立（见证 `boundedTerminationSpec_mono_bound` 的前提可满足）。
  替换：跨层共用界正例见证（虽名含 `carryNine`，但所用 `carryClockOne` 为手给抽象单步时钟读层器，仅在类型上绑定 `carryDefault`，并非由九段规则机制导出）：在 `carryClockOne`、恒真活性、恒真待决、完成谓词 `completeNonEmptyInt` 与恒假升级谓词上，跨层共用界 `1` 的 `BoundedTerminationSpec` 成立（可实例化 `boundedTerminationSpec_mono_bound` 的前提）。

- 第 562 行 `emptyNatAlt`（数值不在定义体中与未明手给）
  原句：空交替基底（用于历史长度不足 6 时）。
  替换：手给自然数价位上的空交替基底（段列为空）。

- 第 565 行 `bPosCarryRow`（数值与规则不在定义体中）
  原句：在 `bPos`（6 段）上手给的默认九段规则切点行 `[0, 5]`（覆盖前 5 段）。
  替换：在 `bPos` 上手给的单块切点行 `[0, 5]`。

- 第 569 行 `bPosCarryTower`（辅助定义描述超出定义体）
  原句：在 `bPos` 上手给的、满足 `ValidDecomp = true` 的默认九段规则单行塔。
  替换：在规则 `carryDefault`、粗化策略 `.firstSegment` 与基底 `bPos` 上手给的单行塔（切点行取 `bPosCarryRow`）。

- 第 573 行 `bPosOrEmpty`（数值不在定义体中与未明手给）
  原句：布尔开关基底：`true` 取 `bPos`（6 段），`false` 取空段列。
  替换：手给布尔开关基底：`true` 取 `bPos`，`false` 取空基底 `emptyNatAlt`。

- 第 578 行 `towerBPosOrEmptyBool`（辅助定义描述超出定义体与未明手给）
  原句：对应 `bPosOrEmpty` 的合法塔：`true` 取单行非空塔 `bPosCarryTower`，`false` 取空塔。
  替换：对应 `bPosOrEmpty` 的手给开关塔：`true` 取单行塔 `bPosCarryTower`，`false` 取 `emptyTower carryDefault .firstSegment emptyNatAlt`。

- 第 583 行 `extractBPosOrEmpty`（辅助定义描述引入定义外信息）
  原句：手给的按历史长度切换基底的抽取器：长度不少于 6 时返回 `bPos`（6 段），否则返回空段列。
  替换：手给的按历史长度切换基底的抽取器：当 `6 ≤ h.length` 时返回 `bPos`，否则返回空基底 `emptyNatAlt`。

- 第 587 行 `towerBPosOrEmpty`（辅助定义描述超出定义体）
  原句：对应 `extractBPosOrEmpty` 的手给合法塔族：长度不少于 6 时交出单行非空塔 `bPosCarryTower`，否则空塔。
  替换：对应 `extractBPosOrEmpty` 的手给塔族：当 `6 ≤ h.length` 时取单行塔 `bPosCarryTower`，否则取空塔。

- 第 618 行 `bPosNatDecomp`（数值不在定义体中）
  原句：手给自然数价位上的 6 段分解（类型上绑定 `carryDefault`，以 `bPos.items` 的 6 段作段表）。
  替换：手给自然数价位上的非空段表分解（类型上绑定 `carryDefault`，以 `bPos.items` 作段表，中枢表为空）。

- 第 644 行 `towerBackedReader`（辅助定义描述不全）
  原句：手给开关读层器（类型上绑定 `carryDefault`），与 `towerBPosOrEmpty` 对齐：仅在层 `1` 且 `6 ≤ h.length` 时返回非空段表。
  替换：手给开关读层器（仅类型上绑定 `carryDefault`，输出手给常量分解，并非由该规则切分算得）：当 `depth = 1` 且 `6 ≤ h.length` 时返回 `bPosNatDecomp depth`，否则返回 `emptyNatDecomp depth`。

- 第 682 行 `wit_minThree_tower_premises`（票面编号、过程用语与未明具体谓词）
  原句：第 4 项（b）塔支撑否证定理前提非空见证：在真实主干规则 `carryDefault`（`carry_minThree`）、
手给抽取器 `extractBPosOrEmpty`、手给合法塔族 `towerBPosOrEmpty`（长度不少于 6 时为真实非空单行塔
`bPosCarryTower`）与手给开关读层器 `towerBackedReader` 上，同时满足合稿第 25 条
`not_uniform_boundedTermination_of_minThree_tower` 的全部前提（三段下界、抽取段数不超过历史长度、
塔族合法、完成与升级的行支撑、对每个深度阈值 `k` 在首项非空前缀 `prefixOf x 1` 上于层深 `k` 待决），
且在长度为 6 的历史上确实发生一次层 1 非空完成。
  替换：前提可满足见证：在规则 `carryDefault`、手给抽取器 `extractBPosOrEmpty`、手给塔族 `towerBPosOrEmpty`、手给开关读层器 `towerBackedReader` 以及恒真活性、恒真待决、完成谓词 `completeNonEmptyNat` 与恒假升级谓词上，同时满足 `not_uniform_boundedTermination_of_minThree_tower` 的全部前提（`MinThree carryDefault`、抽取段数不超过历史长度、`ValidDecomp = true`、正层深完成与升级的第 `depth - 1` 行支撑，以及对每个 `k` 存在路径 `x` 与 `k ≤ depth` 在 `prefixOf x 1` 上待决），并在具体历史 `[0, 0, 0, 0, 0, 0]` 的层 `1` 上满足 `completeNonEmptyNat`。

- 第 711 行 `wit_perLayer_tower_premises`（票面编号、过程用语与遗漏活性谓词）
  原句：第 4 项（b）定量逐层下界前提非空见证：在真实主干规则 `carryDefault`（`carry_minThree`）、
手给抽取器 `extractBPosOrEmpty`、手给合法塔族 `towerBPosOrEmpty` 与手给开关读层器 `towerBackedReader` 上，
取待决谓词 `pendDepthOneNat`、完成谓词 `completeNonEmptyNat`、恒假升级谓词与按层界 `fun _ => 6`，
同时满足合稿第 26 条 `three_pow_le_add_perLayer_of_minThree_tower` 的全部前提（含按层有界终结
`BoundedTerminationPerLayer`，以及起点 `n = 0`、正层深 `depth = 1` 的待决实例）；该实例的结论
`3 ^ 1 ≤ 0 + 6` 成立。
  替换：前提可满足见证：在规则 `carryDefault`、手给抽取器 `extractBPosOrEmpty`、手给塔族 `towerBPosOrEmpty` 与手给开关读层器 `towerBackedReader` 上，取恒真活性、待决谓词 `pendDepthOneNat`、完成谓词 `completeNonEmptyNat`、恒假升级谓词与常值按层界 `fun _ => 6`（此界仅用于构造本实例，不声称紧界），同时满足 `three_pow_le_add_perLayer_of_minThree_tower` 的全部前提（含 `BoundedTerminationPerLayer`、`0 < 1` 及起点 `n = 0`、层深 `1` 的待决实例），且该实例的结论 `3 ^ 1 ≤ 0 + (fun _ : Nat => 6) 1` 成立。

## 观察

1. `three_pow_le_add_perLayer_of_minThree_tower`（`formal_math/Chan/Proofs/LivenessBasics.lean` 第 524 行）的签名包含前提 `hdep : 0 < depth`。当 `depth = 0` 时，由 `BoundedTerminationPerLayer` 给出 `n < m ≤ n + boundFn 0`，直接可得 `3 ^ 0 = 1 ≤ n + boundFn 0`，因此 `hdep` 在证明上冗余（复核合稿报告已验证删去 `hdep` 仍可证）。因陈述已冻结，清单中的替换句照实保留 `0 < depth`，不建议改签名。
2. `wit_immediate_registration_premises`（`formal_math/ChanTest/LivenessWitnesses.lean` 第 409 行）只在无最小元价序 `Int` 上给出 `weakSafety_of_unbounded_of_immediate_registration` 的前提可满足实例，并保留首个合取项 `∀ p : Int, ∃ q : Int, q < p`（定理本身已不要求无最小元）。带最小元价序（如 `Nat`、`Fin 2`、`Fin 3`）上的前提可满足性尚未写成内核见证，目前只靠复核合稿报告中的小模型穷举支持。
3. `wit_perLayer_tower_premises`（`formal_math/ChanTest/LivenessWitnesses.lean` 第 717 行）取常值按层界 `fun _ => 6` 不是紧界（层深 `1` 的定理下界仅要求 `3 ^ 1 ≤ 0 + boundFn 1`，而手给开关读层器 `towerBackedReader` 在长度不少于 `6` 时才触发完成）。替换句已注明该界仅用于构造本实例，不声称紧界。
4. 若干见证的名字宽于或不同于其实际证明范围（名字已冻结，仅通过文档串补清，不提改名建议）：`wit_decompExistsSpec_badNoLawsRule` 只核单个手给基底 `oneSegBase` 上手给单行塔 `oneRowBadTower` 的 `ValidDecomp` 与首块进展子句，未直接证明全称历史的 `DecompExistsSpec`；`wit_carryNine_perLayer_true_uniform_false` 与 `wit_carryNine_uniform_bound_one` 名字含 `carryNine`，但所用 `carryGeomClock` 与 `carryClockOne` 均为仅在类型上绑定 `carryDefault` 的手给抽象时钟读层器，并非由九段规则切分机制导出；`wit_minThree_tower_premises` 与 `wit_perLayer_tower_premises` 的升级谓词均取恒假 `fun _ _ => False`，对应 `hprom` 分支空真。
5. 两个文件另有 17 条无文档串的 `private theorem` 辅助引理（`LivenessBasics.lean` 9 条、`LivenessWitnesses.lean` 8 条），均无行内注释，未计入本次核对的 84 条文档串与注释总数。
6. 两个文件均未检出「课号:行号」形式引文、缠论原文句子、破折号或装饰性表情符号。
