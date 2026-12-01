# 动力学包参数与模式台账（只读清点）

- 清点对象：`/home/workspace/fm/tmp/w2-2296/D/formal_math/`（任务称提交 `d2d2fad1d0`；本工位未运行 git 核对提交号，行号以磁盘文件实读为准）。
- 裁定文档：`/home/workspace/fm/tmp/w2-2296/rul/2322.md`（实读 639 行，末行为第 639 行）。
- 本台账只清点，不裁定。未读到或不确定的格子写「未核」。
- **行号错位总提示**：rul/2322.md 第 31 行写明「下文“现稿”一律指 `origin/decl/fm10e-dyn` @ `5b20966444`，行号是该提交下的文件行号」。该文档引用的源码行号全部是旧稿行号，与本包现行行号不一致（例如它说 `DivConfirmed` 在 `Divergence.lean:244-249`，现行在 `:332-334`）。下表「裁定位置」一栏给的是 rul/2322.md 自身的行号，「源码」一栏给的是现行文件行号。
- 全包所有 `structure` 字段均无 `:=` 默认值，`inductive` 无默认构造子，各 `def` 参数无默认实参（逐文件通读确认）。下表「默认值」一栏因此统一为「无」，裁定中的「主档／主口径」另列。

## 表一 参数与模式清点

路径简写：Div = `Chan/Defs/Dynamics/Divergence.lean`，FS = `Chan/Defs/Dynamics/ForceSpec.lean`，Pot = `Chan/Defs/Dynamics/Potential.lean`，SI = `Chan/Defs/Dynamics/StructImpulse.lean`，Live = `Chan/Defs/Limits/Liveness.lean`，Hyp = `Chan/Hypotheses/Dynamics.lean`，MA = `Chan/Proxy/MaArea.lean`，Ema = `Chan/Proxy/Ema.lean`，Macd = `Chan/Proxy/Macd.lean`，Thr = `ChanDyn/Thrust.lean`，Well = `ChanDyn/Well.lean`。

### 1A 力度规格（ForceSpec 族）

| 声明名 | 种类 | 文件:行 | 构造子或字段全表 | 默认值 | 文档串引课行号 | rul/2322.md 裁定位置与原句 |
|---|---|---|---|---|---|---|
| `ForceCompareMode`（比较模式，等号口径） | inductive | FS:103-105 | `strict \| nonStrict`；`deriving DecidableEq` | 无 | [033:26]；[二级旁证 051:246] | 401 行（契约表）：「力度相等是否算减弱由调用方选 \| `ForceCompareMode` 两档，M15 不涉及」。rul 全文未出现「B-3」字样；未见对两档的主档裁定 |
| `forceWeaker` | def | FS:110-115 | 参数 `(mode) (spec) (h) (side)`；`.strict => decide (b < a)`，`.nonStrict => decide (b ≤ a)`；任一读数缺失返回 `false` | 无 | [033:26]；[二级旁证 051:246] | 103 行提及「走通用的 `forceWeaker` 加调用方自选窗口」；无档位裁定 |
| `ReadingKind`（读法） | inductive | FS:13-15 | `endpointDiff \| posVar` | 无 | [033:34] | 第八节 371 行：「势取速度，读法取端点差或正变差，端点约定取自静止起算」（指主攻口径的表达方式，非默认） |
| `EndpointConv`（端点约定） | inductive | FS:19-21 | `interiorOnly \| withPredecessor \| fromRest` | 无 | [061:26] | 同上 371 行；459 行核验提及「冲量族三种端点约定的两种读法」 |
| `ForceSpec` | structure | FS:25-29 | `window : ForceWindow`，`potential : CausalPotential`，`reading : ReadingKind`，`endpoint : EndpointConv` | 无 | [033:26] | 325-328 行：「冻结期：M16b 的力度四参数与假设五项保持全无默认值」；328 行：「在此之前 M17 的全部陈述对 `ForceSpec` 保持抽象量化」 |
| `ForceRecipe` | structure | FS:33-36 | `potential`，`reading`，`endpoint`（无窗口） | 无 | [061:26] | 未见直接条目（409 行 K-2 提「以力度配方、比较档与原始历史为闭包参数」） |
| `ForceRecipe.atWindow` | def | FS:40-41 | `⟨window, recipe.potential, recipe.reading, recipe.endpoint⟩` | 无 | [061:26] | 未见 |
| `ForceLeg` | inductive | FS:45-47 | `earlier \| later` | 无 | [024:22] | 未见 |
| `ForceWindow`（窗口） | structure | Pot:14-19 | `earlier : Span`，`later : Span`，`anchor : Option (Span × Bar ℚ)`，`ordered : earlier.last ≤ later.first`；`deriving DecidableEq` | 无（`anchor` 为 Option，非默认值） | [061:26] | 417 行（K-4）：「要避免用 `ForceWindow.ofDecomp?`（`Potential.lean:23-33`）直接按两个段号取窗来写实例，那样得到的是单段语义」 |
| `ForceWindow.ofDecomp?` | def | Pot:23-33 | `(d) (i j : Nat) (center? : Option Nat)` | 无 | [033:26] | 417 行，同上 |
| `CausalPotential`（势函数分量） | structure | Pot:38-39 | `sample : List ℚ → ℚ → ℚ` | 无 | [二级旁证 105:442] | 未见对势的默认裁定；325 行「全无默认值」覆盖 |
| `orientValue` | def | FS:51-52 | `.up => x`，`.down => -x` | 无 | [024:24] | 未见 |
| `readSamples` | def | FS:56-59 | 按 `ReadingKind` 分支：端点差 `rest.getLastD first - first`；正变差逐对累加正部 | 无 | [033:34] | 371 行：「求值都走现稿的 `readSamples`」 |
| `evalForce` | def | FS:64-79 | 按 `EndpointConv` 三分支；窗尾越界或 `withPredecessor` 且 `w.first = 0` 返回 `none` | 无 | [061:26] | 409 行：「`evalForce` 在时刻 `t` 只把 `h.take t` 交给势函数」 |
| `ReadingShiftInvariant` | def（Prop，待检性质） | FS:83-86 | 对配方 | 无 | [072:34] | 378 行 G1：「读数对价格整体平移不变，对正仿射换价按比例等变，多空镜像对称」 |
| `PositiveAffineEquiv` | def（Prop） | FS:90-93 | 对配方 | 无 | [072:34] | 378 行 G1，同上 |
| `ReadingMirrorSymmetric` | def（Prop） | FS:97-98 | 对规格 | 无 | [033:26] | 378 行 G1，同上 |
| `PosHomogeneous` | def（Prop） | Pot:43-44 | 对势 | 无 | [072:34] | 未见 |
| `MirrorAntiSym` | def（Prop） | Pot:48-49 | 对势 | 无 | [033:26] | 未见直接条目 |
| `RestImpulseReadings` | structure | SI:59-62 | `terminalSpeed : ℚ`，`positiveVariation : ℚ`；`deriving DecidableEq` | 无 | [033:34] | 325 行：「`impulseFromRest` 继续同时返回末态速度与正变差两个读数，不替调用方选一个」；385 行：「不改」 |
| `impulseFromRest` | def | SI:67-68 | `⟨impulseZero .endpointDiff side 0 w, impulseZero .posVar side 0 w⟩` | 无 | [033:26] | 327 行：「指定主攻口径：选项 A。FM-42 先在速度冲量族上尝试建立比较定理，两个读数并行」；374 行：「主攻口径只是证明顺序上的安排，不是 Lean 里的默认值」 |
| `impulseIn` / `impulsePre` / `impulseZero` | def | SI:43-44 / 48-50 / 54-55 | L_in、L_pre、L_zero 三种端点读法 | 无（`impulseZero` 的 `v0` 为显式参数） | [104:26] / [104:26] / [033:34] | 未见逐项条目 |
| `ImpulseLeg` / `ImpulseWindow` | structure | SI:18-21 / 31-34 | `seg, prices, elapsed` / `first, rest, connected` | 无 | [104:18] / [061:26] | 未见 |

### 1B 背驰窗口与判定

| 声明名 | 种类 | 文件:行 | 构造子或字段全表 | 默认值 | 文档串引课行号 | rul/2322.md 裁定位置与原句 |
|---|---|---|---|---|---|---|
| `TrendDiv`（趋势背驰） | def | Div:262-264 | `(depth since) (h) (side) (spec) (mode)`；经 `trendWindow?` | 无 | [027:14]；[033:26] | 104 行：「`ConsolDiv` 只在作用域内恰有一个同级中枢时成立，仍与 `TrendDiv` 分立」 |
| `ConsolDiv`（盘整背驰） | def | Div:271-273 | 同参；经 `consolWindows`（入枢窗与再离窗之并） | 无 | [027:16]；[027:20] | 98 行：「取选项 C」；101 行：「两窗是两个各自独立的结构前提，不是一个判断的宽严两档」；102 行：「`ConsolDiv` 的真值是相对于窗的」 |
| `ConsolDivEntry` | def | Div:278-280 | 只取 `consolWindowPair` 第 1 分量（入枢窗） | 无 | [027:20] | 135 行：「建议（不阻断）：并列暴露两条单窗谓词（名称建议 `ConsolDivEntry`、`ConsolDivRepeat`），`ConsolDiv` 为二者之或」 |
| `ConsolDivRepeat` | def | Div:285-287 | 只取第 2 分量（再离窗） | 无 | [027:16] | 135 行，同上；103 行：「再离窗只取相邻的那一次（最近一次同侧离开）」 |
| `DivGeometry.consolWindowPair` / `consolWindows` | def | Div:153-176 / 182-185 | 返回 `(entry, departure)`；入枢窗守卫 `since < z.start`（:165） | 无 | [027:20]；[061:26] | 134 行（旧行号 142-170） |
| `DivOnline` | def | Div:293-295 | `TrendDiv … \|\| ConsolDiv …` | 无 | [043:40]；[079:52] | 未见直接条目 |
| `DivGeometry.confirmedBy` | def | Div:302-310 | 参数 `returned : Center ℚ → ℚ → Bool` 区分两种 U-3 口径 | 无 | [079:52]；[098:16] | 169 行：「`confirmedBy`（`:219-227`）不改」（旧行号） |
| `DivCrossedCore`（越沿变体） | def | Div:315-318 | `returned := fun z p => !ahead side p (edge side z.core)` | 无 | [098:16] | 142 行：「`DivConfirmed` 主口径取选项 A（越沿），即现稿的 `DivCrossedCore`」 |
| `DivTouchedCore`（落核变体） | def | Div:323-325 | `returned := touches`（闭核） | 无 | [098:16] | 143 行：「选项 B（落核）保留为具名变体 `DivTouchedCore`，定位是更严的事件」 |
| `DivConfirmed` | def | Div:332-334 | 定义体 `DivCrossedCore rule analyse …` | 无 | [098:16] | 169 行：「`DivConfirmed` 的定义体由 `DivTouchedCore …` 改为 `DivCrossedCore …`」；433 行（汇总表序 1，必须）。现行源码已是 `DivCrossedCore` |
| `DivReachedHull`（建议的最弱档） | 源码无此声明 | 未出现 | 未出现 | 未出现 | 未出现 | 144 行：「建议把它放进审计层作对照（名称建议 `DivReachedHull`），不进 `Chan/Defs`」 |
| `DivSegment` | def | Div:394-396 | `source == spec.window.later && DivOnline …` | 无 | [027:22] | 176 行：「顶层须是 `DivSegment`」 |
| `NestedDivChain`（主口径） | def | Div:433-436 | 相邻项 `decide (j < k ∧ SpanWithin v u)` | 无 | [027:38]；[056:66] | 180-181 行：「(a) 级别递增：允许跳层」「(b) 跨度嵌套：取非严格 `SpanWithin`」 |
| `StrictNestedDivChain`（字面档） | def | Div:441-444 | 相邻项 `decide (k = j+1 ∧ SpanWithin v u ∧ u ≠ v)` | 无 | [027:38] | 182 行：「保留为现稿的 `StrictNestedDivChain`，定位是 `[027:38]` 所述理想情形的字面档，不作主谓词」 |
| `SpanWithin` | abbrev | Div:414-415 | `outer.first ≤ inner.first ∧ inner.last ≤ outer.last` | 无 | [027:38] | 181 行 |
| `DivGeometry.checkedChain` | def | Div:421-426 | 顶层 `DivSegment`，下层 `observedSpan` | 无 | [027:22]；[027:38] | 209 行：「现稿 `checkedChain`（`:332-341`）允许下层跨度早于当下结束」（旧行号） |
| `TrendEndCase`（趋势终结三分） | inductive | Div:341-343 | `divergentExit \| internalReversal \| reverseThird`；`deriving DecidableEq` | 无 | [033:24]；[027:18]；[044:24] | 136 行（第二分支只认再离窗，登记不裁）；163 行（落核口径会把趋势背驰后跳穿再三卖标成第三分支）；441 行汇总表序 9「待确认（不属八轴）」 |
| `DivGeometry.confirmedCase?` | def | Div:353-379 | 依次返回 `.divergentExit`（:370）、`.internalReversal`（:375）、`.reverseThird`（:379） | 无 | [079:52] | 170 行：「`:285`（`confirmedCase?` 第一分支）」（旧行号） |
| `trendEndClassify` | def | Div:387-389 | `(label : TrendEndCase)`，`decide (confirmedCase? … = some label)` | 无 | [033:24]；[027:16]；[044:26] | 136 行：「这属于 `trendEndClassify`（对撞已定 `SEPARATED`），不在 `U-2` 之内」 |
| `MakesNewExtreme` | def | Div:37-40 | `bounds?` 两段，`ahead side (extremum side y) (extremum side x)` | 无 | [061:28]；[二级旁证 044:234] | 411-415 行 K-3：「本文不裁，只建议 `#2296` 把参照集改为从前段起点到后段起点的整个原始闭跨度」；438 行序 6「建议（不属八轴）」 |
| `divJudge`（StrengthJudge 实例） | def | Div:210-221 | `(recipe) (mode) (h) : StrengthJudge ℚ` | 无 | [033:26] | 409 行 K-2：「需要新增一个适配定义（名称建议 `divJudge`）」；436 行序 4「必须」 |
| `DivJudgeMirrorEquiv` | def（Prop，义务） | Div:227-237 | 以 `MirrorAntiSym recipe.potential` 为前件 | 无 | [033:26] | 436 行：「连同镜像等变、因果性、与 `i` 无关三条义务名」 |
| `DivJudgeCausal` | def（Prop，义务） | Div:242-246 | | 无 | [033:26] | 436 行，同上 |
| `DivJudgeIndepOfIndex` | def（Prop，义务） | Div:251-253 | | 无 | [033:26] | 417 行 K-4：「`judge d z i j` 的结果不依赖 `i`」 |
| `DivGeometry.trendWindowOfDecomp?` | def | Div:109-115 | `(d) (prev z) (c)` | 无 | [033:26] | 419 行 K-5：「建议把由（分解、最后两个中枢、离开段终点）构造比较窗的那一步抽成共用函数」 |
| `SmallDivTriggersBigTurn` | def | Div:487-496 | `(small big since turn) (h tail) (side) (spec) (mode)` | 无 | [043:24]；[044:24]；[044:26]；[044:30] | 170 行（`:405` 旧行号引用点）；423 行 K-7「登记为 FM-4x 的待办」 |
| `TurnWithoutSameLevelDiv` | def | Div:503-515 | `(big since) (h tail) (side) (spec) (mode)` | 无 | [056:66]；[102:38] | 423 行 K-7 |
| `DivFrame` | structure | Div:46-59 | `stage`，`atRule`，`atDepth`，`observed`，`chronological`，`opened : Option Nat`，`boundary` | 无 | [061:26] | 未见 |
| `DivAnalysis` | abbrev | Div:64-65 | `(depth) → (h) → Option (DivFrame rule depth h)` | 无 | [043:26] | 未见 |

### 1C 代理层参数（Proxy）

| 声明名 | 种类 | 文件:行 | 构造子或字段全表 | 默认值 | 文档串引课行号 | rul/2322.md 裁定位置与原句 |
|---|---|---|---|---|---|---|
| `EmaSeed` | inductive | Ema:13-17 | `firstValue \| atZero (v : ℚ) \| priorState (pre : ℚ)` | 无 | [025:16] | 未见 |
| `EmaParams` | structure | Ema:22-27 | `alpha`，`alpha_pos`，`alpha_le_one`，`seed` | 无 | [025:16] | 未见 |
| `EmaParams.ofPeriod` | def | Ema:31-37 | `alpha = 2/(period+1)` | 无 | [025:16] | 未见 |
| `MacdParams` | structure | Macd:12-20 | `fast slow signal : ℕ+`，`fast_lt_slow`，`fastSeed slowSeed sigSeed : EmaSeed` | 无（标准 12/26/9 只在文档串与 `MacdParams.firstValue` 构造器的说明中出现，不是默认值） | [025:16] | 未见 |
| `MacdParams.firstValue` | def | Macd:24-25 | 三线首值播种构造器 | 无 | [025:16] | 未见 |
| `maAvgForce` | def | MA:35-36 | `(fast slow) (s e) (_ : s ≤ e)`，无向面积除以 `e + 1 - s` | 无 | [015:42] | 57 行：「`maAvgForce` 取选项 B」 |
| `maSignedAvgForce` | def | MA:41-42 | 带号面积除以时长 | 无 | [015:42] | 57 行：「带号版 `maSignedAvgForce` 并列保留」 |
| `MaSameSide` | abbrev | MA:27-29 | 窗内差值全非负或全非正 | 无 | [015:42] | 91 行：「建议在冻结前新增一条谓词（名称建议 `MaSameSide`）」 |
| `ZeroAxisBoundData` | structure | Ema:68-76 | `price, oldCount, n, nine_le, lower, R, width_nonneg, recent_mem` | 无 | [024:24] | 未见 |

### 1D 命名假设与待证、待检命题

| 声明名 | 种类 | 文件:行 | 字段或参数 | 默认值 | 文档串引课行号 | rul/2322.md 裁定位置与原句 |
|---|---|---|---|---|---|---|
| `LivenessHyp` | def（Prop，假设） | Hyp:16-22 | `(rule) (readStage) (depth bound) (x)` | 无 | [017:60] | 248 行：「取选项 C」 |
| `InertiaHyp` | def（Prop，假设） | Hyp:26-27 | `(x) (cap)` | 无 | [033:34] | 未见专条 |
| `ExhaustionHyp` | def（Prop，假设） | Hyp:32-35 | `(thrust) (side) (onset) (budget)` | 无 | [033:26] | 288 行（7.2 命题中引用为「即现稿的 `ExhaustionHyp r .up s B`」） |
| `PullbackHyp` | def（Prop，假设） | Hyp:40-42 | `(zone : Bar Rat) (restore) (strength)` | 无 | [033:26] | 277 行：「取选项 B。区间之外，回复力指向区间，大小不小于一个正常数 `strength`」 |
| `LinearPullbackHyp` | def（Prop，对照假设） | Hyp:47-50 | `(zone) (restore) (κ slack)` | 无 | [033:26] | 278 行：「线性回复单列为现稿的 `LinearPullbackHyp`，不进五项假设的打包结构」 |
| `SymUnimodalBarGroupHyp` | abbrev（Prop，假设） | Hyp:55-57 | `(heights : List Rat)` | 无 | [024:28] | 未见 |
| `halfPeakArea` | def | Hyp:62-64 | | 无 | [024:28] | 未见 |
| `DynamicsInputs` | structure | Hyp:68-80 | `rule, readStage, depth, price, onset, side, anchor, restore, accelerationCap, thrustBudget, minRestoringForce, livenessBound` | 无 | [072:32] | 未见 |
| `DynamicsHypBundle` | structure（Prop） | Hyp:91-96 | `liveness, inertia, exhaustion, pullback, bars` | 无 | [072:32] | 未见直接条目（292 行提到五项中的逐项剥离） |
| `DivReturnsToCenterStmt`（B-17 待检命题） | def（Prop） | Hyp:101-114 | 结论按 `s.side` 分情形的单侧不等式 | 无 | [098:16] | 317 行：「结论由落核改为越沿」；434 行序 2「必须」。现行源码已是越沿形态 |
| `EfficientPriceMarket` | def（Prop） | Hyp:149-151 | `(m) (value)` | 无 | [030:32] | 未见 |
| `NonIdenticalTrading` | def（Prop） | Hyp:156-158 | `(m)` | 无 | [030:24] | 未见 |
| `DecompExistsSpec`（B-24 存在） | def（Prop） | Live:41-43 | | 无 | [101:52] | 未见 |
| `CanonicalUniqueSpec`（B-24 规范唯一） | def（Prop） | Live:48-52 | | 无 | [101:56] | 未见 |
| `BoundedTerminationSpec`（B-24 有界终结） | def（Prop） | Live:62-68 | `(bound : Nat)` 对所有 depth 共用 | 无 | [017:60] | 266 行：「`BoundedTerminationSpec` 却对所有 `depth` 共用一个 `bound`……本文只登记，不裁」；446 行序 14「待确认」 |
| `WeakSafetySpec`（B-24 弱安全） | def（Prop） | Live:74-80 | | 无 | [107:22] | 215 行：「取选项 A」 |
| `UnboundedWeakSafetySpec` | def（Prop，对照） | Live:85-91 | | 无 | [107:22] | 215 行：「选项 B 保留为现稿的对照口径 `UnboundedWeakSafetySpec`」 |
| `ReturnUnderBudgetStmt` | def（Prop，待检） | Thr:48-52 | 结论 `BoundedReturn`（落核） | 无 | [033:30] | 312 行：「研究库的落核型命题有显式反例……对任何期限 `BoundedReturn` 都不成立」 |
| `BoundedCrossingReturn` | abbrev | Thr:40-44 | 越沿版 | 无 | [033:30] | 318 行：「建议并列一条越沿版谓词」 |
| rul 登记的待证引理名（8 个） | 源码中均未出现（grep 无命中） | 无 | 无 | 无 | 无 | 451 行列出：`maAvgForce_eq_abs_signed_of_sameSide`、`maSignedArea_eq_endpointDiff`、`divTouchedCore_imp_crossedCore`、`nestedDivChain_of_strict`、`nestedDivChain_erase`、`weakSafety_imp_unbounded`、`weakSafety_exit_in_third_leg`、`crossing_of_pullback_exhaustion` |

## 表二 对核心包中枢区间的消费点

核心包定义位置（供对照）：`core` Center/Center.lean:48；`zone`（返回 `CoreHull`，含 `core`、`hull`）Center/Center.lean:60；`cover` :52；`thirdAt` :110；`thirdBuyAt` :126；`thirdSellAt` :132；`departureIndex?` :135-136（定义体 `[z.stop - 1, z.stop].find? (z.thirdAt d xs)`）；`destroyed` :143；`relPos` Order/IntervalAlg.lean:65；`gapUp` IntervalAlg:33；`gapDown` IntervalAlg:37；`overlaps` IntervalAlg:14；`ahead` Signal/Points.lean:20；`edge` Points.lean:25；`classifyTrend` Level/TrendType.lean:46（内部读 `zone.hull`，:54-55）；`TrendKind` TrendType.lean:15；`Finished` TrendType.lean:29；`firstBreakOrExpand?` Level/CarryNine.lean:85；`Decomposition.recent` Signal/Phase.lean:122。

| 文件:行 | 所在声明 | 读的量 | 用途 |
|---|---|---|---|
| Div:78-79 | `DivGeometry.window?` | `z.a.source`、`z.b/c/more` 的 `source`（覆盖跨度），`z.core` | 把中枢覆盖跨度与核写入 `ForceWindow.anchor` |
| Div:95 | `DivGeometry.sameScope` | `d.ledger.centers`，`z.start` | 取本走势起点以来的同级中枢列 |
| **Div:100-104** | `DivGeometry.trendSide` | 相邻中枢对的 `a.zone.hull` 与 `b.zone.hull`，经 `gapUp`（向上）或 `gapDown`（向下） | 判至少两个中枢且逐对**波动区间（hull，即 GG/DD）**严格同向分离；不读 `core` |
| Div:111-113 | `trendWindowOfDecomp?` | `prev.stop`，`z.start`（段号） | 取两枢之间全部连接段合成 b |
| Div:127 | `trendWindow?` | `z.stop` | 定 c 的起点 |
| Div:130 | `trendWindow?` | `edge side z.core` | 在线守卫：当下价严格越过离开侧核沿 |
| Div:136 | `DivGeometry.touches` | `z.core.lo`，`z.core.hi` | 闭核落入判定（落核口径） |
| Div:144-146 | `DivGeometry.leaveAt` | `edge side z.core`，`overlaps z.core s.range` / `prev.range` | 判某段从核出发向指定方向突破 |
| Div:155 | `consolWindowPair` | `sameScope` 恰一枢 | 盘整背驰的单枢作用域 |
| Div:161-163 | `consolWindowPair` | `edge side z.core`，`z.core.hi`，`z.core.lo`，`overlaps z.core prev.range` | 盘背在线守卫：越核沿且 c 或前段触核 |
| Div:165-168 | `consolWindowPair`（入枢窗） | `z.start`，`z.cover.getLast?` | 入枢段定位，c 须在末覆盖段之后 |
| Div:172-173 | `consolWindowPair`（再离窗） | `z.start`，`leaveAt … z …`，`overlaps s.range z.core` | 最近一次同侧离开且其后有反向触核 |
| Div:214-216 | `divJudge` | `z.stop`，`d.ledger.centers`，`p.start`，`z.start` | 取前一枢与 c 起点 |
| Div:233-236 | `DivJudgeMirrorEquiv` | `p.start`、`p.stop`，`z.core.lo/hi` | 镜像义务中核取负并交换上下沿 |
| Div:308 | `confirmedBy` | `sameScope … .getLast?`，再交给 `returned z` | 用末枢做确认 |
| Div:317 | `DivCrossedCore` | `edge side z.core` | 越沿确认口径 |
| Div:325 | `DivTouchedCore` | 经 `touches` 读 `z.core` | 落核确认口径 |
| Div:348 | `DivGeometry.lastRaw?` | `z.cover.getLast?` 的 `source.last` | 末枢末覆盖段的底层末坐标 |
| Div:358 | `confirmedCase?` | 经 `trendSide` 读 `zone.hull` | 终结三分前提：仍为趋势 |
| Div:361-362 | `confirmedCase?` | `g.stage.ledger.centers`，`v.start`、`v.a`、`v.b`、`v.c` | 延拓中找同一组三段成核的原枢 |
| Div:363 | `confirmedCase?` | `TrendKind.uptrend/downtrend` | 由方向映射趋势种类 |
| Div:364-365 | `confirmedCase?` | `ledger.completed`（`Finished` 块），`classifyTrend b`，`b.centers.getLast?` | 找起点为 `since`、分类为该趋势、末枢为 `z'` 的已完成块 |
| Div:368 | `confirmedCase?` | `finished.stop`，`endZ`（来自 `lastRaw?`） | 第一分支：c 独立于末枢 |
| Div:372-375 | `confirmedCase?` | `z.start`（作 `since` 传给 `ConsolDiv`），`z'.stop - 1`、`z'.stop`，`leaveAt g.stage z' opposite i` | 第二分支：末枢内部盘背后反向离开 |
| **Div:376** | `confirmedCase?` | `z'.departureIndex? opposite g.stage.steps` | 第三分支：在延拓分解上找原枢的**反向**第三类事件离开段下标（`departureIndex?` 内部走 `thirdAt`，即三类事件，候选位置 `z.stop-1` 或 `z.stop`）；:377-378 再要求紧接的回试段终点不早于当下 |
| Div:404-409 | `observedSpan` | `ledger.completed` 的 `b.first`、`b.stop`，`ledger.centers` 的 `z.stop` | 判跨度在该层可观测 |
| Div:449-451 | `DivGeometry.trendKind` | `TrendKind` | 方向到趋势种类 |
| Div:458-462 | `oldTrend?` | `ledger.completed`，`a.stop`、`b.first`，`classifyTrend a`、`classifyTrend b` | 找原趋势块后接异类块，在 `turn` 衔接 |
| Div:471-473 | `subBreak` | `ledger.centers`，`z.a.source.first`，`z.c.source.last` | 取落在大趋势跨度内的最后次级中枢 |
| **Div:474** | `subBreak` | `z.departureIndex? side d.steps` | 在次级分解上找该末枢沿 `side` 方向的第三类事件下标；:475 要求回试段终点不早于 `earliest`。调用方传入的 `side` 是 `side.flip`（:495、:515），即反向三类点 |
| Div:477-478 | `subBreak`（`thirdOnly = false` 时） | `z.stop-1`、`z.stop`，`leaveAt d z side i` | 退而检验反向离开 |
| Pot:30-32 | `ForceWindow.ofDecomp?` | `d.ledger.centers[k]?`，`z.cover`、`z.a.source`，`z.core` | 按中枢编号写锚 |
| Live:78-79 | `WeakSafetySpec` | `ledger.centers`，`z.c.source.last` | 成枢第三段完成时刻作卖点期限 |
| Live:89-90 | `UnboundedWeakSafetySpec` | `ledger.centers`，`z.c.source.last` | 买入后形成同级中枢的前件 |
| Hyp:110 | `DivReturnsToCenterStmt` | `d.recent 0 d.steps.length`，`z.core = s.anchor` | 把假设的锚定区间钉为离开时刻最近中枢的核 |

未直接消费的核心量（在上述 13 个文件中 grep 无命中）：`relPos`、`thirdAt`、`thirdBuyAt`、`thirdSellAt`、`destroyed`、`firstBreakOrExpand?`、`TrendType`（作为名字）、`CarryNine` 中任何声明。`thirdAt` 仅经 `departureIndex?` 间接消费（Div:376、:474）。ChanDyn 四文件与 `PullbackHyp` 的「中枢」是裸 `Bar ℚ`，不读 `Center` 结构。

## 表三 ChanDyn 与 Hypotheses 声明清点

### 3A ChanDyn/Thrust.lean（namespace `ChanDyn`，导入 `ChanDyn.Well`）

| 名字 | 种类 | 行 | 签名（原样） | 语义 |
|---|---|---|---|---|
| `ThrustModel` | structure | 13-22 | `structure ThrustModel where` 字段 `center : Chan.Defs.Order.Bar ℚ`、`position : ℕ → ℚ`、`velocity : ℕ → ℚ`、`restoring : ℚ → ℚ`、`thrust : ℕ → ℚ`、`rho : ℚ`、`rhoBounds : 0 ≤ rho ∧ rho ≤ 1`、`kick : ∀ t, velocity (t + 1) = rho * velocity t + restoring (position t) + thrust t`、`drift : ∀ t, position (t + 1) = position t + velocity (t + 1)` | **D2**：时不变位置场加逐步外推力的二阶模型 |
| `BudgetBound` | abbrev | 27-28 | `abbrev BudgetBound (m : ThrustModel) (start steps : ℕ) (budget critical : ℚ) : Prop :=` | 指定步数内推力绝对量之和不超预算，预算不超临界值 |
| `BoundedReturn` | abbrev | 32-35 | `abbrev BoundedReturn (m : ThrustModel) (start deadline : ℕ) : Prop :=` | **名含 Return、Deadline 参数**：从核外出发，期限内某步落入闭核（落核版） |
| `BoundedCrossingReturn` | abbrev | 40-44 | `abbrev BoundedCrossingReturn (m : ThrustModel) (start deadline : ℕ) : Prop :=` | **名含 Return、Deadline 参数**：期限内触及或越过出发侧核沿（越沿版，#2322 U-7） |
| `ReturnUnderBudgetStmt` | def（Prop，待检） | 48-52 | `def ReturnUnderBudgetStmt (m : ThrustModel) (start deadline : ℕ) (budget critical : ℚ) : Prop :=` | **名含 ReturnUnderBudget**：内向场、预算、离带出发三前提推出 `BoundedReturn`（落核结论） |

### 3B ChanDyn/Well.lean

| 名字 | 种类 | 行 | 签名（原样） | 语义 |
|---|---|---|---|---|
| `WellModel` | structure | 13-22 | `structure WellModel where` 字段 `center : Chan.Defs.Order.Bar ℚ`、`position`、`velocity`、`restoring : ℕ → ℚ → ℚ`、`externalForce : ℕ → ℚ`、`rho`、`rhoBounds`、`kick : ∀ t, velocity (t + 1) = rho * velocity t + restoring t (position t) + externalForce t`、`drift` | **D1**：单中枢二阶模型，场可随时间变 |
| `WellSymmetric` | def | 26-27 | `def WellSymmetric (m : WellModel) : Prop :=` | 上下边界外等距处回复力等大反号 |
| `WellTimeInvariant` | def | 31-32 | `def WellTimeInvariant (m : WellModel) : Prop :=` | 场不随时间变 |
| `WellBoundedRange` | def | 38-40 | `def WellBoundedRange (m : WellModel) (radius : ℚ) : Prop :=` | 超出半径场为零；文档串注明与 `PullbackHyp` 互斥 |
| `CoastingZeroThrust` | abbrev | 44-45 | `abbrev CoastingZeroThrust (m : WellModel) (start steps : ℕ) : Prop :=` | 指定步内外力为零 |
| `FallsFromRest` | abbrev | 49-53 | `abbrev FallsFromRest (m : WellModel) (start steps : ℕ) : Prop :=` | 核外静止出发，第 `steps` 步首次落入闭核 |
| `WellInward` | def | 57-59 | `def WellInward (center : Chan.Defs.Order.Bar ℚ) (restoring : ℕ → ℚ → ℚ) : Prop :=` | 核外回复力不朝外 |

### 3C ChanDyn/Field.lean

| 名字 | 种类 | 行 | 签名（原样） | 语义 |
|---|---|---|---|---|
| `MultiCenterField` | structure | 15-18 | `structure MultiCenterField (n : ℕ) where` 字段 `level : Fin n → ℕ`、`center : Fin n → Chan.Defs.Order.Bar ℚ`、`restoring : Fin n → ℚ → ℚ` | **D3**：有限个带级别中枢的叠加场 |
| `residualThrust` | def | 22-24 | `def residualThrust {n : ℕ} (m : MultiCenterField n) (price : ℕ → ℚ) (t : ℕ) : ℚ :=` | 二阶差分减全部中枢回复场 |
| `NearestCenterDominates` | abbrev | 29-33 | `abbrev NearestCenterDominates {n : ℕ} (m : MultiCenterField n) (x : ℚ) (nearest : Fin n) (tolerance : ℚ) : Prop :=` | 最近中枢的力在容差内代表总场 |
| `FieldInward` | def | 37-39 | `def FieldInward {n : ℕ} (m : MultiCenterField n) : Prop :=` | 各中枢回复项在核外不向外 |

### 3D ChanDyn/Agents.lean

| 名字 | 种类 | 行 | 签名（原样） | 语义 |
|---|---|---|---|---|
| `AsyncAgentSystem` | structure | 16-28 | `structure AsyncAgentSystem (groups dim : ℕ) where` 字段 `active`、`seen`、`causal : ∀ t i, seen t i ≤ t`、`contribute`、`respond`、`orbit`、`initial`、`update` | **D4**：异步多组参与者向量系统 |
| `AsymptoticStable` | def | 34-40 | `def AsymptoticStable {groups dim : ℕ} (m : AsyncAgentSystem groups dim) (domain : (Fin groups → Fin dim → ℚ) → Prop) (eq : Fin groups → Fin dim → ℚ) : Prop :=` | 个体状态的渐近稳定 |
| `aggregatePrice` | def | 44-46 | `def aggregatePrice {groups dim : ℕ} (m : AsyncAgentSystem groups dim) (x : Fin groups → Fin dim → ℚ) (d : Fin dim) : ℚ :=` | 各组贡献逐坐标相加 |
| `PriceAsymptoticStable` | def | 50-56 | `def PriceAsymptoticStable {groups dim : ℕ} (m : AsyncAgentSystem groups dim) (domain : (Fin groups → Fin dim → ℚ) → Prop) (eq : Fin groups → Fin dim → ℚ) : Prop :=` | 只对叠加价的渐近稳定 |

### 3E Chan/Hypotheses/Dynamics.lean（namespace `Chan.Hypotheses`）

| 名字 | 种类 | 行 | 签名（原样） | 语义 |
|---|---|---|---|---|
| `LivenessHyp` | def | 16-22 | `def LivenessHyp (rule : BlockRule.{0}) (readStage : StageReader Rat rule) (depth bound : Nat) (x : InfPath Rat) : Prop :=` | 统一步数界内指定级别双向严格成段 |
| `InertiaHyp` | def | 26-27 | `def InertiaHyp (x : InfPath Rat) (cap : Rat) : Prop :=` | 二阶差分绝对值有上界 |
| `ExhaustionHyp` | def | 32-35 | `def ExhaustionHyp (thrust : InfPath Rat) (side : Dir) (onset : Nat) (budget : Rat) : Prop :=` | 起算后推力同向正部总和有统一上界 |
| `PullbackHyp` | def | 40-42 | `def PullbackHyp (zone : Bar Rat) (restore : Rat → Rat) (strength : Rat) : Prop :=` | 核外回复力一致正下界 |
| `LinearPullbackHyp` | def | 47-50 | `def LinearPullbackHyp (zone : Bar Rat) (restore : Rat → Rat) (κ slack : Rat) : Prop :=` | 线性回复下界带误差（对照，不入包） |
| `SymUnimodalBarGroupHyp` | abbrev | 55-57 | `abbrev SymUnimodalBarGroupHyp (heights : List Rat) : Prop :=` | 柱组对称单峰非负 |
| `halfPeakArea` | def | 62-64 | `def halfPeakArea (heights : List Rat) : Rat :=` | 对称组半组面积 |
| `DynamicsInputs` | structure | 68-80 | `structure DynamicsInputs where`（12 字段见表一） | 一次动力学比较的观测与参数 |
| `DynamicsInputs.residual` | def | 84-86 | `def DynamicsInputs.residual (s : DynamicsInputs) (t : ℕ) : ℚ :=` | 二阶差分减中间时刻回复 |
| `DynamicsHypBundle` | structure | 91-96 | `structure DynamicsHypBundle (s : DynamicsInputs) (barHeights : List ℚ) : Prop where` | 五项假设打包 |
| `DivReturnsToCenterStmt` | def | 101-114 | 见下方原样摘录 | **B-17** 待检条件命题（名含 Return） |
| `MarketParticipant` | structure | 118-120 | `structure MarketParticipant where` `id : Nat` | 参与者标签 |
| `OrderEvent` | structure | 124-129 | `structure OrderEvent where` `participant`、`side : Dir`、`price : Rat`、`qty : ℚ` | 一笔已成交委托 |
| `TaggedMarket` | structure | 134-138 | `structure TaggedMarket where` `participants`、`tape`、`registered`、`openingPrice` | 带参与者标签的成交带 |
| `tradePrice` | def | 142-144 | `def tradePrice (m : TaggedMarket) : Nat → Rat` | 成交价投影 |
| `EfficientPriceMarket` | def | 149-151 | `def EfficientPriceMarket (m : TaggedMarket) (value : List (List OrderEvent) → Rat) : Prop :=` | 价格充分有效（相对估值口径） |
| `NonIdenticalTrading` | def | 156-158 | `def NonIdenticalTrading (m : TaggedMarket) : Prop :=` | 非完全绝对趋同交易 |

D1 至 D4 标记：`WellModel`（Well:10 文档串「D1 单中枢二阶模型」）、`ThrustModel`（Thr:10「D2 固定位置场与逐步外推力」）、`MultiCenterField`（Field:12「D3 有限个带级别的中枢」）、`AsyncAgentSystem`（Agents:11「D4 每组持有一个有理向量」）。名字含 `Deadline` 的声明：无；`deadline` 只作参数出现在 `BoundedReturn`、`BoundedCrossingReturn`、`ReturnUnderBudgetStmt`。名字含 `B-17`：无，B-17 只出现在 Hyp:98 文档串。

Hypotheses/Dynamics.lean:101-114 原样摘录：

```lean
def DivReturnsToCenterStmt (s : DynamicsInputs)
    (divNow : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) : Prop :=
  let h := prefixOf s.price (s.onset + 1)
  let d := (s.readStage s.depth h).val
  LivenessHyp s.rule s.readStage s.depth s.livenessBound s.price →
  InertiaHyp s.price s.accelerationCap →
  ExhaustionHyp s.residual s.side s.onset s.thrustBudget →
  PullbackHyp s.anchor s.restore s.minRestoringForce →
  divNow h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t
```

（98-100 行文档串：「B-17 的待检条件命题。在线判据在离开时刻读取同一前缀及其最后中枢；按 #2322 U-3/U-7，只要求后续一次越过或触及离开侧核沿，不要求样本落入闭核。」）

附注（事实对照，不裁）：该命题前件不含 `SymUnimodalBarGroupHyp`，也不经 `DynamicsHypBundle`，四项假设逐个以蕴含前件出现；`divNow` 是外部参数，未绑定到 `DivOnline` 或 `DivConfirmed`。rul/2322.md 312 行对 `ReturnUnderBudgetStmt` 的反例（核 `[−1, 1]`、`rho = 1`、区间外回复力恒为 4、外力恒零、`position 0 = 2`、`velocity 0 = 0`、`budget = critical = 0`）所针对的落核结论在现行 Thr:48-52 中未改。

## 表四 「M14 逐点同号代数反例」核对

| 位置 | 摘录或结果 |
|---|---|
| D 包 `Chan/Proxy/Ema.lean` | 无 pointwise、同号、下采样、粗细周期、`k` 倍参数相关声明。唯一相关文字是 `emaSeq`（:49-51）文档串所引 [050:18]（:48）：「必须明白一个道理，就是MACD的计算方法决定了，1分钟和30分钟MACD之间并没有实质的区别，只是计算的周期不同而已，而相应的计算是线性的，只是稍微灵敏与迟钝的区别，没有太大的区别。」 |
| D 包 `Chan/Proxy/Macd.lean` | 无相关声明。`MacdParams`（:12-20）只要求 `fast_lt_slow : fast < slow`，对 `signal` 无 `> 1` 约束 |
| D 包 `Chan/Proxy/MaArea.lean` | 无相关声明 |
| rul/2322.md | grep「pointwise、逐点、同号、M14、coarse、fine、scale、乘 k」均无命中；「周期」仅见于 258 行（`W24` 变周期路径）、341 行（信号周期为 9）、76 行（标准周期 12 与 26）等，与跨周期逐点同号无关。rul/2322.md 无此条裁定 |
| 同目录他处（越出指定范围，仅供定位） | `/home/workspace/fm/tmp/w2-2296/L/formal_math/Chan/Audit/Literal/DynamicsAndAudit.lean:322-336` 有 `m14_pointwiseSignEquivStrengthenedProposal (k fast slow sig : Nat) : Prop`，前提 `k ≥ 2 → 1 ≤ fast → fast < slow → sig > 1 →`，结论 `∃ fast' slow' sig' : Nat, fast < fast' ∧ slow < slow' ∧ fast' < slow' ∧ sig' > 1 ∧ sig ≤ sig' ∧ ∀ ps : List Int, m14_seriesSignAgree (m14_downsample k (m14_macdHistSeries fast' slow' sig' ps)) (m14_macdHistSeries fast slow sig (m14_downsample k ps))`。文档串（:318）称其为「M14 / B-25 项目提出的逐点同号加强检验命题」，:319 写「不冒称用它否证原句本身」。辅助定义在 :186-316（`m14_emaStep` :233，`m14_macdHistSeries` :267，`m14_downsample` :283，`m14_sameSign` :288，`m14_seriesSignAgree` :300） |
| rul/2321.md | 「M14」出现于 81、531、537 行及 729-735、850-874 行，指核心包 M14（`directPivots`、K 线基底），与 MACD 逐点同号无关 |

结论（照实）：

1. 旧结论所称反例的参数形态「k=2，粗 (1,2,2)，细满足 fast' < slow' 且 sig' > 1」与 L 包 `m14_pointwiseSignEquivStrengthenedProposal` 的参数位 `(k fast slow sig)` 及其存在量词约束 `fast' < slow' ∧ sig' > 1` 对得上，推断它针对的是这一声明（此为按参数形态对照所得，未见任何文件明写二者对应）。
2. 该声明位于 L 包审计层，**不在** D 动力学包内，D 包 Proxy 三文件没有对应声明。
3. 在 D 包 Proxy 三文件、rul/2322.md、L 包 DynamicsAndAudit.lean（grep `m14_pointwise` 仅命中定义本身）中，**均找不到该反例的完整数值**：没有具体价格序列 `ps`，没有给出细参数的取值或取值范围，没有对应的 theorem 或 `decide` 见证。也未找到「k=2」「(1,2,2)」字样。
4. 形式上的提示（不是裁定）：该命题的结论是对 `fast' slow' sig'` 的存在量词，其否定需对满足约束的每一组细参数各给出（或一致给出）一条使符号不一致的价格序列；旧结论的完整数值应包含这一部分，本次未找到。

## 不确定项与未核项

1. 提交号 `d2d2fad1d0` 未经 git 核对，仅按任务说明采信。
2. rul/2322.md 引用的源码行号全部基于旧稿 `5b20966444`，本台账未逐条换算其每个旧行号对应的现行行号，只在相关格子并列现行行号。
3. 「B-3 比较模式」：rul/2322.md 全文无「B-3」字样，本台账把 `ForceCompareMode` 认作该项，属对照推断。
4. `Finished` 块和 `ledger.completed` 的生成是否经 `CarryNine`（`firstBreakOrExpand?`）未核；动力学文件中无直接引用。
5. `departureIndex?` 内部所读核心量（`thirdBuyEvent`、`leavesUp` 等读 `core` 还是 `hull`）只读到 `thirdSellEvent`（Center.lean:106-107，读 `z.core.lo`）与 `thirdAt`，`thirdBuyEvent`、`leavesUp`、`leavesDown` 的定义体未核。
6. 表四第 1 条「反例针对 L 包 `m14_pointwiseSignEquivStrengthenedProposal`」是按参数形态推断，无文件明文佐证；反例完整数值未找到。
7. Thr、Well、Field、Agents 中 structure 字段签名在表三里按字段名列出，`kick`、`drift`、`update` 等长字段已原样摘录主要几条，`AsyncAgentSystem.update` 的完整表达式见 Agents:24-28，未在表内全文转录。
