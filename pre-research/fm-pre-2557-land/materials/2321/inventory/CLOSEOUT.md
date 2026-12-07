# 票 #2321（FM-10d 声明包乙：M10 至 M14）收口盘点报告

## 0. 盘点元信息与引用核实

- **盘点对象**：`Newchanlun/NewChanlun#2321`（FM-10d 声明包乙：M10 至 M14 盲写对撞）
- **任务目录**：`/Volumes/AgentStorage/fm/tmp/fm-close-2321/`
- **只读基线主干（开工实核）**：`origin/main` @ `f6012b17cb9b1f208b95c1fd444daa80a5776e47`（提交时间 `2026-12-06T16:05:24-08:00`；比任务提示中提及的 `55337a31d0c7a8e8c32a77a78b2c1ce4126cf8df` 更新）
- **历史交付引用实核（全部可取回，SHA 与票面评论逐位一致）**：
  - 计划正本（过程证据，非权威）：`origin/evidence/2310-fm09-register` @ `4b75e60e9ef92b78460a4bf017f7f9b43a0c7b9c`（`fm09-register/FM-MASTER-PLAN-v2.md`）
  - 引文包：`origin/pack/fm10d` @ `0bde991c1797e3d4baadaca235b2958578c0b4d4`
  - 盲写甲方（Anthropic `claude-opus-5-5-high`）：`origin/blind/fm10d-opus` @ `1fd3f0fe5e7910a66d63070ae82846245b2d5cca`
  - 盲写乙方（OpenAI `gpt-6.2-astra` `xhigh`）：`origin/blind/fm10d-astra` @ `ea71754a868c0867885b6c83d924e527f782933a`
  - 对撞报告：`origin/evidence/2321-fm10d-collision` @ `696659bd92a11d0fc57ba87d6775aec4db678251`（`formal_math/evidence/2321-fm10d-collision/COLLISION-REPORT.md`）
  - 分离见证：`origin/audit/fm10d-collision` @ `2a71ca89bf90657168dce0bc5268d437785ed829`（`formal_math/Chan/Audit/Separation/Fm10dSeparation.lean`）
  - Fable 5.2 数学裁定：`origin/evidence/2321-fable-rulings` @ `cafc9adeed14b7e9a11adc1fb861b322f60cf2df`（`formal_math/evidence/2321-fable-rulings/RULINGS.md`）
  - 最终融合声明：`origin/decl/fm10d-base` @ `34e0523776c42159280d4a9c04d96057b260e6a1`
- **票面验收原文**（`Newchanlun/NewChanlun#2321` 正文）：
  > 每对定义有等价、分离、未定之一的结论，分离路径入库。M10 须处理开头即包含时方向未定的情形；M11 须区分局部三根形成的分型与保留作笔端点的分型。

---

## 1. 验收对照表（M10 至 M14，共 41 对接口公开定义）

依据引文包 `pack/fm10d/04-interface-constraints.md` 清单，M10 至 M14 共列出 41 个接口公开定义（其中 M12 末项拆为 `PenOnlineState` 与 `penOnlineState`）。在甲乙双盲写稿（`1fd3f0fe5e` 与 `ea71754a86`）中，41 对定义均有对应实现，**无一对缺少结论**：对撞报告（`696659bd92`）给出 23 项 `EQUIV`、15 项 `SEPARATED`、3 项 `UNDECIDED`；经 `evidence/2321-fable-rulings`（`cafc9adeed`）正式裁定后，3 项 `UNDECIDED`（`U-1`、`U-2`、`U-3`）均已定案落地于 `decl/fm10d-base`（`34e0523776`）。

全部 15 项 `SEPARATED` 与 3 项 `UNDECIDED` 的分离见证（`W1` 至 `W16`）当时均落在远端分支 `origin/audit/fm10d-collision`（`2a71ca89bf`）的 `formal_math/Chan/Audit/Separation/Fm10dSeparation.lean` 中，共 15 条定理。需注明：对撞报告对 23 项 `EQUIV` 仅作静态语义推演，未在 Lean 内核中形式化等价证明（对比计划正本 `FM-MASTER-PLAN-v2.md` §3.4 对 `EQUIV` 要求在 Lean 证等价并留存 `Chan/Proofs` 的条款存在程序简化）。

| 序号 | 模块 | 公开定义 | 甲方（Opus `1fd3f0fe5e`）与乙方（Astra `ea71754a86`）对应定义 | 对撞结论 | 裁定结论（`cafc9adeed`） | 分离见证位置（`audit/fm10d-collision` @ `2a71ca89bf`，`Chan/Audit/Separation/Fm10dSeparation.lean`） | 融合稿（`decl/fm10d-base` @ `34e0523776`）处理方式 |
|---:|---|---|---|---|---|---|---|
| 1 | M10 | `InitIncludePolicy` | 甲 `inductive InitIncludePolicy`（三态含 `.pending`） vs 乙 `structure InitIncludePolicy`（二态 `initial : Dir`） | `SEPARATED` | 不重审 | `sep_klineNormalize_pending`（`W1`，L1646） | 采纳乙（二态 `initial : Dir`，显式参数化开头方向） |
| 2 | M10 | `MergedBar` | 甲 5 字段（独立 `rawCount`） vs 乙 4 字段（`rawCount` 派生） | `EQUIV` | 不重审 | 无 | 采纳乙（4 字段加派生 `MergedBar.rawCount`） |
| 3 | M10 | `hasInclusion` | 甲 `a.contains b ∨ b.contains a` vs 乙逐字一致 | `EQUIV` | 不重审 | 无 | 采纳乙（与甲等价） |
| 4 | M10 | `mergePair` | 甲 `Dir -> Bar P -> Bar P -> Bar P`（配 `mergeInto`） vs 乙直接作用于 `MergedBar P` | `EQUIV` | 不重审 | 无 | 采纳乙 |
| 5 | M10 | `klineNormalize` | 甲支持 `Option Dir`（含 `.pending` 外包吸收） vs 乙按 `policy.initial : Dir` 起步 | `SEPARATED` | 不重审 | `sep_klineNormalize_pending`（`W1`，L1646） | 采纳乙（接收二态 `InitIncludePolicy`） |
| 6 | M10 | `IsInclusionFree` | 甲 `zip/tail` 链谓词 vs 乙 `List.IsChain` | `EQUIV` | 不重审 | 无 | 采纳乙（`List.IsChain`） |
| 7 | M11 | `TripleKind` | 甲 `up\|down\|top\|bottom` vs 乙 `rising\|falling\|top\|bottom` | `EQUIV` | 不重审 | 无 | 采纳乙 |
| 8 | M11 | `classifyTriple` | 甲全函数末支落 `.down` vs 乙偏函数返回 `Option TripleKind` | `SEPARATED` | 不重审 | `sep_classifyTriple_domain_and_dual`（`W2`，L1659） | 采纳乙（返回 `Option TripleKind`，保持 `OrderDual` 对称） |
| 9 | M11 | `FractalKind` | 甲 `top\|bottom` vs 乙逐字一致 | `EQUIV` | 不重审 | 无 | 采纳乙 |
| 10 | M11 | `LocalFractal` | 甲记录 `center` 与 `IsTopTriple/IsBottomTriple` vs 乙记录 `first` 与 `classifyTriple` 证据 | `EQUIV` | 不重审 | 无 | 采纳乙（配派生 `center`/`range`/`source`/`extreme`/`extremeAt`） |
| 11 | M11 | `scanLocalFractals` | 甲 `scanLocalFractalsFrom` vs 乙 `scanFractalsFrom` | `EQUIV` | 不重审 | 无 | 采纳乙 |
| 12 | M11 | `RetainedFractal` | 甲单字段空壳包装 vs 乙带 `pivot`/`previous`/`separated` 证明 | `SEPARATED` | 不重审 | `sep_retainedFractal_shared_bar`（`W3`，L1675） | 采纳乙（类型层强制异性且 `p.first + 3 ≤ pivot.first`） |
| 13 | M11 | `fractalEdge` | 甲 `top => lo, bottom => hi` vs 乙一致 | `EQUIV` | 不重审 | 无 | 采纳乙 |
| 14 | M12 | `PenRule` | 甲乙同为 `{ minMergedSpan, minRawSpan, requireDisjointFractal }` | `EQUIV` | 确认不加字段 | 无 | 采纳乙（三字段不变） |
| 15 | M12 | `oldPenRule` | 甲乙同为 `⟨4, 0, false⟩` | `EQUIV` | 确认不改 | 无 | 采纳乙 |
| 16 | M12 | `newPenRule` | 甲乙同为 `⟨3, 3, false⟩` | `EQUIV` | 确认不改 | 无 | 采纳乙 |
| 17 | M12 | `sixBarPenRule` | 甲乙同为 `⟨3, 4, false⟩` | `EQUIV` | 确认不改 | 无 | 采纳乙 |
| 18 | M12 | `disjointFractalPenRule` | 甲常值 `⟨3, 0, true⟩` vs 乙修饰函数 `(rule := newPenRule)` 默认 `⟨3, 3, true⟩` | `SEPARATED` | 确认不改 | `sep_disjointFractalPenRule_default`（`W4`，L1688） | 采纳乙（高阶修饰函数，默认叠在 `newPenRule` 上） |
| 19 | M12 | `Pen` | 甲 5 字段无不变式 vs 乙 `start`/`stop`/`linked` 加派生 `dir`/`range`/`source` | `SEPARATED` | 不重审 | `sep_retainedFractal_shared_bar`（`W3`，L1675） | 采纳乙 |
| 20 | M12 | `ValidPenPair` | 甲不查 `bars` 且恒比 `mid.hi`（破 `OrderDual`） vs 乙查极值包络且对称比较 | `SEPARATED` | 不重审 | `sep_validPenPair_envelope_and_dual`（`W5a`/`W5b`，L1707） | 采纳乙并双边加严为 `strictUp`（兼顾 `OrderDual` 与包络） |
| 21 | M12 | `ValidPenDecomp` | 甲放行空分解与跳笔 vs 乙含非空性与 `penChoicesSaturated` 三检 | `SEPARATED` | `O-1` 必改强化为 `S⁺` | `sep_validPenDecomp_empty_and_skip`（`W6a`/`W6b`，L1736） | 采纳乙并按 `O-1` 强化：`canExtend` 纳入等值替身，新增第五合取项 `penChainUndominated` |
| 22 | M12 | `parsePens` | 甲在线栈加单步回溯（等值取晚） vs 乙全局最长链 DP（等值取早） | `UNDECIDED`（`U-1`） | 定案：在线保首极值加多步严格反证回溯；独立可选 `PenTiePolicy` 默认 `.preferEarlier` | `sep_parsePens_tie_break`（`W7a`，L1760）；`sep_parsePens_contradiction_backtrack`（`W7b`，L1766）；`sep_parsePens_nonunique_saturated`（`W7c`，L1772） | 综合重构为 `penPivots`（等值簇栈、多步回溯、修补循环 `saturatePivots`）加独立可选参数 `tie : PenTiePolicy := .preferEarlier`，并登记 `R-1` 至 `R-10` |
| 23 | M12 | `PenPhase` | 甲 `building\|extending` vs 乙 `forming\|extending` | `EQUIV` | 确认不改 | 无 | 采纳乙 |
| 24 | M12 | `PenOnlineState` | 甲乙同为 `{ dir : Dir, phase : PenPhase }`（甲附 `.code`） | `EQUIV` | 确认不改 | 无 | 采纳乙并补入甲的 `.code` |
| 25 | M12 | `penOnlineState` | 甲返回 `Option` 但滞留 `.building` vs 乙借 `InitIncludePolicy` 返回总函数 | `UNDECIDED`（`U-2`） | 定案：无保留分型返 `none`；尾端被突破时方向回 `back`，阶段按末根是否创尾端以来严格新极值判 | `sep_penOnlineState_empty_and_sticky`（`W8a`/`W8b`，L1786） | 按 `U-2` 裁定 §4.4 落地，返回 `Option PenOnlineState`，带可选 `tie` 参数，并在 `R-9` 登记突破后新分型被放弃时的约定 |
| 26 | M13 | `SegRuleConfig` | 甲 2x2 配置（`BreakConfirmRule × PivotRule`，默认 `.main`） vs 乙单点枚举 | `SEPARATED` | 不重审 | `sep_segment_forward_and_parse`（`W9`，L1841 前 4 合取项） | 采纳甲（保留 2x2 参数化，默认 `.main` 锁死正文） |
| 27 | M13 | `FeatureElem` | 甲乙同为 `{ range : Bar P, penSpan : Span }` | `EQUIV` | 不重审 | 无 | 采纳乙 |
| 28 | M13 | `featureSeq` | 甲 `featureSeq d i pens` vs 乙 `featureSeq d pens (offset := 0)` | `EQUIV` | 不重审 | 无 | 采纳乙 |
| 29 | M13 | `hasFeatureGap` | 甲乙同为 `gapUp a.range b.range ∨ gapDown a.range b.range` | `EQUIV` | 不重审 | 无 | 采纳乙 |
| 30 | M13 | `stdFeatureSeq` | 甲单步合并漏级联包含且无 `boundary` vs 乙递归栈 `pushFeature` 加 `boundary : Option Nat` | `SEPARATED` | 不重审 | `sep_stdFeatureSeq_cascade_inclusion`（`W10`，L1802） | 采纳乙 |
| 31 | M13 | `SegTermKind` | 甲 `firstCase\|secondCase` vs 乙 `noGap\|secondFractal` | `EQUIV` | 不重审 | 无 | 采纳乙 |
| 32 | M13 | `Segment` | 甲不证交替共端与端顶高于端底 vs 乙固定 `a,b,c,more` 并证 `common`/`evenTail`/`chain`/`forward` | `SEPARATED` | 不重审 | `sep_segment_forward_and_parse`（`W11`，L1846-L1847） | 采纳乙 |
| 33 | M13 | `parseSegments` | 甲自动后移起点且第二种未检第一特征分型 vs 乙严守起点、双分型检验加级联包含消除 | `SEPARATED` | 不重审 | `sep_segment_forward_and_parse`（`W12a`/`W12b`/`W12c`，L1848-L1853） | 采纳乙引擎并接入甲的 2x2 `SegRuleConfig`（注：主干后续已按 #2500、#2517 改写，见第 3 节） |
| 34 | M13 | `standardizeSegment` | 甲乙同为 `up => (lo, hi)`, `down => (hi, lo)` | `EQUIV` | 不重审 | 无 | 采纳乙 |
| 35 | M14 | `BaseTag` | 甲 `segment\|fractalDirect\|klineOverlap\|tick` vs 乙 `segments\|directFractals\|klineOverlap\|ticks` | `EQUIV` | 不重审 | 无 | 采纳乙 |
| 36 | M14 | `Tick` | 甲 `{ idx, price }` vs 乙 `{ time, price }` | `EQUIV` | 不重审 | 无 | 采纳乙 |
| 37 | M14 | `BaseInterface` | 甲返回 `BaseOutput tag P` vs 乙返回裸 `AltSeq P` 并配 `BaseLevel tag` | `EQUIV` | 不重审 | 无 | 综合甲乙：同时保留 `BaseLevel tag` 与 `BaseOutput tag P` |
| 38 | M14 | `segmentBase` | 甲 4 参含 `SegRuleConfig` vs 乙 3 参固定主线 | `SEPARATED` | 确认不改 | `sep_segmentBase_end_to_end`（`W13`，L1860） | 采纳乙并补齐 `cfg : SegRuleConfig := .main` 第 4 参数 |
| 39 | M14 | `fractalDirectBase` | 甲支持 `.pending` vs 乙仅二态 `InitIncludePolicy` | `SEPARATED` | 确认不改 | `sep_fractalDirect_and_klineOverlap`（`W14`，L1870 前 3 合取项） | 采纳乙（接收二态 `InitIncludePolicy`） |
| 40 | M14 | `klineOverlapBase` | 甲先经 `klineNormalize` vs 乙不做包含处理且单端相等判定向 | `UNDECIDED`（`U-3`） | 定案：先经 M10 `klineNormalize policy`；单端相等无方向吸收；`rangeStep` 改两端严格 | `sep_fractalDirect_and_klineOverlap`（`W15`，L1870 后 4 合取项） | 按 `U-3` 裁定落地：先调用 `klineNormalize policy`，并将 `rangeStep` 改为两端严格 |
| 41 | M14 | `tickBase` | 甲裸 `List (Tick P)` 丢弃平价跨度 vs 乙时间递增子类型并保留平价连续跨度 | `SEPARATED` | 确认不改 | `sep_tickBase_flat_span`（`W16`，L1887） | 采纳乙 |

---

## 2. 两条专项验收核查

### (a) M10 方向未定的初始包含

1. **交付分支处理方式**（`origin/decl/fm10d-base` @ `34e0523776`，`formal_math/Chan/Defs/Base/Kline.lean`）：
   - 声明为 `InitIncludePolicy`（L15-L17，结构含单字段 `initial : Dir`，可取 `⟨.up⟩` 或 `⟨.down⟩`）与 `klineNormalize (policy : InitIncludePolicy) : List (Bar P) → List (MergedBar P)`（L60-L72）。
   - 语义：当序列开头出现相邻包含（方向尚未由前驱非包含对决定）时，不由算法暗自猜测方向，也不采纳盲写甲方（Opus）的 `.pending` 外包吸收第三态（`W1` 表明 `.pending` 会撑大区间吞并后续独立 K 线），而是以调用者显式传入的 `policy.initial` 沿顺序原则执行包含合并，直至首个无包含的相邻对出现后，在 `klineNormalize.loop`（L72：`if a.range.hi < b.hi then .up else .down`）切换为实际运行方向。
2. **今天主干对应声明与语义比对**（`origin/main` @ `f6012b17cb`，`formal_math/Chan/Defs/Base/Kline.lean`）：
   - 对应声明为同名 `InitIncludePolicy`（L15-L17）与 `klineNormalize`（L60-L72）。
   - 逐字节 diff 确认整个 `Kline.lean` 文件（79 行）在 `decl/fm10d-base` 与今天 `origin/main` 之间零字节差异，语义完全相同。
3. **主干内核求值小例子**（Lean `v4.36.0` 内核验证文件 `logs/CloseoutKernelChecks.lean`，`rfl` / `decide` 退出码 0，零 `sorry` / `native_decide`）：
   - **例 1（开头 3 根互相包含，`m10Ex1 = [[10, 20], [12, 18], [11, 19]]`，下标 0, 1, 2）**：
     - `klineNormalize ⟨.up⟩ m10Ex1` 输出 2 根：`[⟨[12, 20], source=0..1, lowAt=1, highAt=0, rawCount=2⟩, ⟨[11, 19], source=2..2, lowAt=2, highAt=2, rawCount=1⟩]`（前两根向上合并后与第 3 根不再包含，方向转为下降），且内核证实 `IsInclusionFree`。
     - `klineNormalize ⟨.down⟩ m10Ex1` 输出 2 根：`[⟨[10, 18], source=0..1, lowAt=0, highAt=1, rawCount=2⟩, ⟨[11, 19], source=2..2, lowAt=2, highAt=2, rawCount=1⟩]`（前两根向下合并后与第 3 根不再包含，方向转为上升），且内核证实 `IsInclusionFree`。
   - **例 2（开头连续 3 根层层包含，至第 4 根才确定方向，`m10Ex2 = [[10, 20], [12, 18], [13, 17], [15, 22]]`）**：
     - `klineNormalize ⟨.up⟩ m10Ex2` 输出 2 根：`[⟨[13, 20], source=0..2, lowAt=2, highAt=0, rawCount=3⟩, ⟨[15, 22], source=3..3, lowAt=3, highAt=3, rawCount=1⟩]`。
     - `klineNormalize ⟨.down⟩ m10Ex2` 输出 2 根：`[⟨[10, 17], source=0..2, lowAt=0, highAt=2, rawCount=3⟩, ⟨[15, 22], source=3..3, lowAt=3, highAt=3, rawCount=1⟩]`。
     - 两条定理为 `m10_ex1_up`、`m10_ex1_down`、`m10_ex1_free`、`m10_ex2_up`、`m10_ex2_down`、`m10_ex2_free`，均在主干模块上内核通过。

### (b) M11 局部三根 K 线分型与保留作笔端点的分型

1. **交付分支与今天主干的对应声明**：
   - `formal_math/Chan/Defs/Base/Fractal.lean`（98 行）在 `decl/fm10d-base`（`34e0523776`）与今天 `origin/main`（`f6012b17cb`）之间零字节差异。两者均使用以下两个独立类型声明进行严格区分：
     1. **局部三根 K 线分型**：`LocalFractal`（`Fractal.lean:35-43`），字段为 `first : Nat`、`left`/`middle`/`right : MergedBar P`、`kind : FractalKind`、`shape : classifyTriple left.range middle.range right.range = some ...`。由 `scanLocalFractals`（`Fractal.lean:81`）按窗口右移 1 扫出，允许相邻候选共用 1 至 2 根合并 K 线。
     2. **保留作笔端点的分型**：`RetainedFractal`（`Fractal.lean:86-90`），字段为 `pivot : LocalFractal P`、`previous : Option (LocalFractal P)`、`separated : ∀ p ∈ previous, p.kind ≠ pivot.kind ∧ p.first + 3 ≤ pivot.first`。它在类型层强制携带前驱分型与结合律不共根证据（`077:34`），由 `Pen.lean:102-106` 的 `Pen` 结构直接作为 `start`/`stop` 载体。
2. **二者之间在主干上是否已有连接定理**：
   - **构造桥接函数**：`Pen.lean:264-270` 的 `connectPivots (a : RetainedFractal P) : List (LocalFractal P) → List (Pen P)` 在 `parsePens`（`Pen.lean:279-283`）中将 `penPivots` 产出的 `List (LocalFractal P)` 提升为携带 `RetainedFractal` 端点的 `List (Pen P)`。
   - **已有连接定理（部分）**：主干 `Chan/Proofs/PenBridge.lean`（PR #2519，#2517）已证以下连接性质：
     - `connectPivots_isChain_links`（L116）与 `parsePens_isChain_links`（L143）：`connectPivots` 产出的每相邻两笔满足 `p.stop.pivot = q.start.pivot` 且 `p.stop.previous = some p.start.pivot`；
     - `penPivots_isChain_validPenPair`（L505）：`penPivots r bars tie` 输出的 `List (LocalFractal P)` 是 `ValidPenPair r bars` 链；
     - `connectPivots_advances_and_length`（L561）与 `parsePens_length_eq`（L593）：经 `penPivots` 产出的局部分型列喂给 `connectPivots` 永不截断，成笔数等于保留分型数减 1，且每笔严格顺向推进。
   - **尚未入库的连接定理**：主干 `Chan/Proofs/` 中目前**没有**定理证明 `penPivots r bars tie`（以及由此提升到 `parsePens` 的每个 `RetainedFractal.pivot`）是 `scanLocalFractals bars` 的子列（`Sublist`）或成员子集（归入第 4 项 `R-6` 的 INV-1 未完成部分）。

---

## 3. 与今天主干的对应（`origin/decl/fm10d-base` @ `34e0523776` 与 `origin/audit/fm10d-collision` @ `2a71ca89bf` vs `origin/main` @ `f6012b17cb`）

### 3.1 比对方法

1. 从只读基线 `origin/decl/fm10d-base`（`34e0523776`）与今天 `origin/main`（`f6012b17cb`）分别提取 `formal_math/Chan/Defs/Base/` 全部 5 个文件，先作全文件逐字节 `diff -u`，确认 `Kline.lean`、`Fractal.lean`、`Pen.lean`、`Instance.lean` 四个文件零字节差异，仅 `Segment.lean` 存在 404 行 diff。
2. 随后使用 Python 解析脚本提取全部 80 个顶层声明（`structure`/`inductive`/`def`/`abbrev`/`theorem`）的名称、签名、定义体与文档串，逐声明比对代码体相等性与文档串相等性，并结合 `git log` 与 PR 提交记录（PR #2451 `525dc7f3eb`、PR #2518 `69364358c2`、PR #2522 `3f3b46c4e0`）核实每一处变更的来源票号、PR 与语义变化；对源码未变但调用了已改下游函数（`parseSegments`、`alternateRanges`）的 `Instance.lean` 声明，单独标明间接行为传导。
3. 对 `origin/audit/fm10d-collision`（`2a71ca89bf`）的 `formal_math/Chan/Audit/Separation/Fm10dSeparation.lean` 提取全部 15 条分离定理，逐条检索今天 `origin/main` 全目录树与 `statement-lock.json` 确认去向，并核查交接文档 `/Volumes/AgentStorage/fm/tmp/fable52-w2-handoff.md` 与 PR #2451/#2455 记录以确认原因。

### 3.2 `origin/decl/fm10d-base` 全部 80 个顶层声明去向表

全部 80 个原声明均由 #2296 PR #2451（`525dc7f3eb`）移植入 `origin/main` 并纳入 `formal_math/statement-lock.json`（`Chan.Defs.Base.*` 现有 775 条锁项），**无一缺失**。其中：74 个声明定义体逐字未变（内含 7 个仅文档串被 PR #2522 更新）；6 个声明定义体在 `Segment.lean` 中被后续票 #2500（PR #2518）或 #2517（PR #2522）修改；另有 7 个声明由 PR #2518/#2522 在主干 `Segment.lean` 新增。

| 模块与文件 | 声明名（`Chan.Defs.Base.*`） | 旧行号（`34e0523776`） | 主干位置（`f6012b17cb`） | 状态 | 来源票与 PR / 语义变化说明 |
|---|---|---|---|---|---|
| M10 `Kline.lean` | `InitIncludePolicy`、`MergedBar`、`MergedBar.rawCount`、`hasInclusion`、`mergePair`、`MergedBar.singleton`、`klineNormalize`、`IsInclusionFree`（共 8 项） | L15-L77 | `Chan/Defs/Base/Kline.lean:15-77` | 原样在 | PR #2451（#2296）原样移植，定义体与文档串均零差异 |
| M11 `Fractal.lean` | `TripleKind`、`classifyTriple`、`FractalKind`、`LocalFractal`、`LocalFractal.center`、`LocalFractal.range`、`LocalFractal.source`、`LocalFractal.extreme`、`LocalFractal.extremeAt`、`scanFractalsFrom`、`scanLocalFractals`、`RetainedFractal`、`fractalEdge`（共 13 项） | L14-L96 | `Chan/Defs/Base/Fractal.lean:14-96` | 原样在 | PR #2451（#2296）原样移植，定义体与文档串均零差异 |
| M12 `Pen.lean` | `PenRule`、`oldPenRule`、`newPenRule`、`sixBarPenRule`、`disjointFractalPenRule`、`ValidPenPair`、`penChoicesSaturated`、`penChainUndominated`、`ValidPenDecomp`、`Pen`、`Pen.dir`、`Pen.range`、`Pen.source`、`PenTiePolicy`、`PenPivotCluster`、`penPivots`、`connectPivots`、`parsePens`、`PenPhase`、`PenOnlineState`、`PenOnlineState.code`、`penOnlineState`（共 22 项） | L14-L330 | `Chan/Defs/Base/Pen.lean:14-330` | 原样在 | PR #2451（#2296）原样移植，定义体与文档串均零差异 |
| M13 `Segment.lean` | `BreakConfirmRule` | L18-L21 | `Segment.lean:20-23` | 定义体原样在，仅改文档串 | PR #2522（#2474/#2517）按 `SegLand` 语义更新文档串，枚举与构造子未变 |
| M13 `Segment.lean` | `PivotRule` | L28-L31 | `Segment.lean:32-35` | 定义体原样在，仅改文档串 | PR #2522（#2474/#2517）更新 `.eachTurningPoint` 在 `.main` 下按首次可确认前缀竞争的说明，枚举未变 |
| M13 `Segment.lean` | `SegRuleConfig` | L35-L38 | `Segment.lean:41-44` | 定义体原样在，仅改文档串 | PR #2522（#2474/#2517）明注按是否为 `.main` 整体分派而非独立开关，字段未变 |
| M13 `Segment.lean` | `SegRuleConfig.main` | L43 | `Segment.lean:51` | 定义体原样在，仅改文档串 | PR #2522（#2474/#2517）说明 `.main` 启用 `SegLand` 走法，值仍为 `⟨.thirdPenBreaksFirst, .eachTurningPoint⟩` |
| M13 `Segment.lean` | `FeatureElem` | L47-L50 | `Segment.lean:56-59` | 定义体原样在，仅改文档串 | PR #2522（#2474/#2517）说明 `penSpan` 为当前工作笔列坐标，字段未变 |
| M13 `Segment.lean` | `featureSeq` | L54-L56 | `Segment.lean:63-65` | 定义体原样在，仅改文档串 | PR #2522（#2474/#2517）微调 `offset` 说明，定义体未变 |
| M13 `Segment.lean` | `hasFeatureGap`、`pushFeature`、`stdFeatureSeq`、`SegTermKind`、`advances`、`recentFeatureTurn`（共 6 项） | L60-L103 | `Segment.lean:69-112` | 原样在 | PR #2451 移植后定义体与文档串均未改 |
| M13 `Segment.lean` | `observeBreak` | L112-L134 | `Segment.lean:121-143` | 定义体原样在，仅改文档串 | PR #2522（#2474/#2517）标明其现仅供非主配置使用（`.main` 改走新增 `observeBreakMain`），定义体未变 |
| M13 `Segment.lean` | `segmentBreak` | L141-L159 | `Segment.lean:181-201` | **已改** | PR #2522（#2474/#2517，`3f3b46c4e0`）：新增 `if cfg = .main` 分支分派至 `observeBreakMain`（无缺口先查新极值撤回，未撤回遇反向笔按同侧转折锁存或起价并列破 `base` 确认；有缺口同笔先判双列分型信号再查撤回），另三种配置保持原逻辑 |
| M13 `Segment.lean` | `Segment`、`Segment.penSpan`（共 2 项） | L167-L183 | `Segment.lean:209-225` | 原样在 | PR #2451 移植后定义体与文档串均未改 |
| M13 `Segment.lean` | `Segment.toSeg` | L188-L191 | `Segment.lean:268-274` | **已改** | PR #2518（#2493/#2500，`69364358c2`）：配合 7 字段 `Seg`，追加首笔起分型极值 `entry`、末笔止分型极值 `exit` 与 `segment_ends_inside` 界内证书 |
| M13 `Segment.lean` | `standardizeSegment`、`segmentOfPens`、`isExtremeVertex`（共 3 项） | L196-L219 | `Segment.lean:279-302` | 原样在 | PR #2451 移植后定义体与文档串均未改 |
| M13 `Segment.lean` | `nextSegment` | L225-L237 | `Segment.lean:388-406` | **已改** | PR #2522（#2474/#2517，`3f3b46c4e0`）：`.main` 改为遍历 `pens.inits.findSome? atTimeMain` 按首次可确认前缀、同前缀较短候选选段；其余三种配置保持原枚举逻辑 |
| M13 `Segment.lean` | `segmentTrace` | L242-L255 | `Segment.lean:414-461` | **已改** | PR #2522（#2474/#2517，`3f3b46c4e0`）：`.main` 改走工作列递归 `walkMain`（支持第一种确认后条件首笔并入与确认笔单次闭包含并入，再经 `pos` 投回原笔列构造 `Segment`）；其余三种配置保持原 `walk` |
| M13 `Segment.lean` | `alternateRanges` | L259-L274 | `Segment.lean:472-489` | **已改** | PR #2518（#2493/#2500，`69364358c2`）：构造 7 字段 `Seg`，在仅有区间输入时按方向代填包络两端（向上 `lo→hi`，向下 `hi→lo`）并附 `alternateRanges_ends_inside` 证书 |
| M13 `Segment.lean` | `parseSegments` | L280-L283 | `Segment.lean:495-511` | **已改** | PR #2518（#2493/#2500，`69364358c2`）：改为局部函数 `parseSegments.go` 保留 `Segment.toSeg` 产出的真实端价（不再经 `alternateRanges` 覆写为包络两端）；在 `.main` 配置下同时间接继承 PR #2522 的 `segmentTrace .main` 语义 |
| M14 `Instance.lean` | `BaseTag`、`BaseLevel`、`BaseLevel.atMost`、`Tick`、`BaseOutput`、`BaseInterface`、`directPivots`、`rangeStep`（共 8 项） | L15-L95 | `Chan/Defs/Base/Instance.lean:15-95` | 原样在 | PR #2451 移植后定义体与文档串均零差异，且不依赖已改的 `Seg` 或 `Segment` 函数 |
| M14 `Instance.lean` | `segmentBase` | L54-L57 | `Chan/Defs/Base/Instance.lean:54-57` | 源码原样在（行为受上游间接影响） | 源码零差异，但 `build` 调用 `parseSegments cfg ...`，因此默认 `.main` 产出承载 PR #2518（真实端价）与 PR #2522（`SegLand` 主配置）的新语义 |
| M14 `Instance.lean` | `fractalDirectBase`、`priceRuns`、`klineOverlapBase`、`tickBase`（共 4 项） | L73-L138 | `Chan/Defs/Base/Instance.lean:73-138` | 源码原样在（产出类型受上游间接影响） | 源码零差异，但均经 `alternateRanges` 构造 `AltSeq P`，故输出中的 `Seg` 现携带 PR #2518（#2500）新增的代填端价 `entry`/`exit` 与界内证书 |

**主干 `Segment.lean` 新增声明（原 `decl/fm10d-base` 不存在，共 7 项）**：
- PR #2518（#2500）：`segment_ends_inside`（L228）、`alternateRanges_ends_inside`（L464）。
- PR #2522（#2517）：`observeBreakMain`（L150）、`splicePen?`（L306）、`markFirstAbsorb`（L316）、`editConfirmOnce`（L331）、`atTimeMain`（L350）。

### 3.3 分离见证（`origin/audit/fm10d-collision` @ `2a71ca89bf`）15 条定理去向表

全部 15 条定理位于 `origin/audit/fm10d-collision:formal_math/Chan/Audit/Separation/Fm10dSeparation.lean`，在今天 `origin/main`（`f6012b17cb`）上**全部不在主干**（主干 `formal_math/Chan/Audit/Separation/` 下仅有 PR #2455 合入的 `CenterChoice.lean`）。

**不在主干的原因**：核实 `/Volumes/AgentStorage/fm/tmp/fable52-w2-handoff.md`（§1.3 第 3 条、§2.1 P0-1）与 PR #2451/#2455 的提交文件清单，#2296 W2 按交接说明有意只移植 4 个 `decl/` 分支中的 39 个业务模块（不含各前置包的 `audit/fm10*-collision` 分支）。另经实查源码，`Fm10dSeparation.lean` 内部嵌入的盲写副本直接按旧版 3 字段构造 `Chan.Defs.Alt.Seg`（如 L1469 `let s : Seg P := ⟨d, r, span⟩`），若要迁入当前已改为 7 字段 `Seg` 的 `origin/main`，须适配内嵌副本的 `Seg` 构造。

| 序号 | 定理名（`Chan.Audit.Separation.Fm10d.*`） | 旧分支位置（`2a71ca89bf`） | 对应见证与定义对 | 今天主干去向 |
|---:|---|---|---|---|
| 1 | `sep_klineNormalize_pending` | `Fm10dSeparation.lean:1646` | `W1`（M10 `InitIncludePolicy`, `klineNormalize`） | 不在主干（仍留在 `origin/audit/fm10d-collision`） |
| 2 | `sep_classifyTriple_domain_and_dual` | `Fm10dSeparation.lean:1659` | `W2`（M11 `classifyTriple`） | 不在主干 |
| 3 | `sep_retainedFractal_shared_bar` | `Fm10dSeparation.lean:1675` | `W3`（M11 `RetainedFractal`, M12 `Pen`） | 不在主干 |
| 4 | `sep_disjointFractalPenRule_default` | `Fm10dSeparation.lean:1688` | `W4`（M12 `disjointFractalPenRule`） | 不在主干 |
| 5 | `sep_validPenPair_envelope_and_dual` | `Fm10dSeparation.lean:1707` | `W5a`, `W5b`（M12 `ValidPenPair`） | 不在主干 |
| 6 | `sep_validPenDecomp_empty_and_skip` | `Fm10dSeparation.lean:1736` | `W6a`, `W6b`（M12 `ValidPenDecomp`） | 不在主干 |
| 7 | `sep_parsePens_tie_break` | `Fm10dSeparation.lean:1760` | `W7a`（M12 `parsePens`） | 不在主干 |
| 8 | `sep_parsePens_contradiction_backtrack` | `Fm10dSeparation.lean:1766` | `W7b`（M12 `parsePens`） | 不在主干 |
| 9 | `sep_parsePens_nonunique_saturated` | `Fm10dSeparation.lean:1772` | `W7c`（M12 `parsePens`） | 不在主干 |
| 10 | `sep_penOnlineState_empty_and_sticky` | `Fm10dSeparation.lean:1786` | `W8a`, `W8b`（M12 `penOnlineState`） | 不在主干 |
| 11 | `sep_stdFeatureSeq_cascade_inclusion` | `Fm10dSeparation.lean:1802` | `W10`（M13 `stdFeatureSeq`） | 不在主干 |
| 12 | `sep_segment_forward_and_parse` | `Fm10dSeparation.lean:1841` | `W9`, `W11`, `W12a`, `W12b`, `W12c`（M13 `SegRuleConfig`, `Segment`, `parseSegments`） | 不在主干 |
| 13 | `sep_segmentBase_end_to_end` | `Fm10dSeparation.lean:1860` | `W13`（M14 `segmentBase`） | 不在主干 |
| 14 | `sep_fractalDirect_and_klineOverlap` | `Fm10dSeparation.lean:1870` | `W14`, `W15`（M14 `fractalDirectBase`, `klineOverlapBase`） | 不在主干 |
| 15 | `sep_tickBase_flat_span` | `Fm10dSeparation.lean:1887` | `W16`（M14 `tickBase`） | 不在主干 |

---

## 4. 留待项现状（`R-1` 至 `R-10` 及其他清点项）

### 4.1 裁定 §6.3 `R-1` 至 `R-10` 逐项核查表

以下「裁定原文」照录自 `origin/evidence/2321-fable-rulings`（`cafc9adeed`）的 `RULINGS.md:627-638`；全部内核见证均已在今天 `origin/main`（`f6012b17cb`）的 `Chan/Defs/Base/` 源码上经 Lean `v4.36.0` 内核验证通过（`logs/CloseoutKernelChecks.lean`，退出码 0）。

| 编号 | 裁定原文（`RULINGS.md` §6.3） | 今天主干状态 | 实核证据与确切陈述 / 内核见证 |
|---|---|---|---|
| `R-1` | 首端滞留：首极性的全局极值接不上任何笔时，输出长期为零笔（见证 `F1`；建议写入冻结说明，在 `Chan/Audit` 设对照臂量化其发生频率） | **仍未解决** | `HISTORY.md` 与 `formalization.yaml`（含 B-7）均未写入首端滞留冻结说明；主干 `Chan/Audit/` 下无对照臂量化模块。内核见证 `witness_r1_head_stall` 已在主干 `Pen.lean` 复现：20 根 `exF1` 上 `penPivots oldPenRule exF1 .preferEarlier` 输出 `[(.bottom, 1, 0)]`（`parsePens` 为 0 笔），而其后 5 个局部分型 `fs.drop 1` 构成合法 4 笔链且满足 `penChoicesSaturated = true` 与 `penChainUndominated = true`。 |
| `R-2` | 尾端滞留：尾端被一个过近的反向极值遮住时，其后的合法笔都落在链外（见证 `F2`；建议写入冻结说明，在 `Chan/Audit` 设对照臂量化其发生频率） | **仍未解决** | `HISTORY.md` 与 `formalization.yaml` 未写入尾端滞留冻结说明；主干 `Chan/Audit/` 下无对照臂。内核见证 `witness_r2_tail_stall` 在主干复现：32 根 `exF2` 上 `penPivots` 输出 3 笔历史链 `[T@1(59), B@5(16), T@9(35), B@13(8)]`，尾端后 5 个局部分型 `fs.drop 4` 构成 4 笔 `ValidPenPair` 链落在链外（且被 `penChainUndominated` 判为 `false`）。 |
| `R-3` | 起点极性依赖：多给一段更早的历史可以翻转后段的取舍（见证 `F3a`、`F3b`；建议写入冻结说明，`parsePens` 文档串写明 INV-P1 至 INV-P3） | **部分解决（文档串已落，冻结说明台账未写）** | 主干 `Pen.lean:272-276` 文档串已逐条写明 `INV-P1`、`INV-P2`、`INV-P3`（由 `34e0523776` 落地、PR #2451 移植）；但 `HISTORY.md` 与 `formalization.yaml` 未登记起点极性依赖说明。内核见证 `witness_r3_start_polarity` 在主干证实：`exF3a` 输出 `[B@1(16), T@5(35), B@9(8)]`，前加 5 根前缀的 `exF3b` 输出 `[T@14(51), B@18(24)]`。 |
| `R-4` | 破平策略可以改变笔数（见证 `F4`；已并入 M-6 文档串，下游不得假设笔数与破平无关） | **已解决（代码文档串层）**，台账未另记 | 主干 `Pen.lean:126-128`（`PenTiePolicy` 文档串）已明确写明「替换可能打开新的链端延伸边，所以两种策略的笔数可以不同（#2321 裁定 F4：取早一笔，取晚两笔）」（PR #2451 移植）。内核见证 `witness_r4_tie_changes_count` 在主干证实 `exF4` 上 `.preferEarlier` 产出 1 笔（`[B@1(0), T@5(11)]`）、`.preferLater` 产出 2 笔（`[T@2(11), B@6(0), T@10(11)]`）。 |
| `R-5` | `saturatePivots` 的 `2n²+1` 预算只有数值证据（无反例；列为证明义务，若预算耗尽函数会静默返回未饱和的链，INV-1 随之失效） | **仍未解决** | 详见 4.2 专项核查：主干无任何终止或预算充分性定理（`PenBridge.lean:483` 的 `saturatePivots_preserves` 仅证保持 `IsChain`，`fuel = 0` 直接返回原链）；且评论 9 登记的“把 `Pen.lean:249-251` 注释改为待证义务”在主干上亦未落改（仍是肯定式势能论证语气）。 |
| `R-6` | 待证定理清单：INV-1、INV-2、INV-P1 至 INV-P3、T-U1-2、`penOnlineState` 的 `none` 判据（进入 `#2296` 之后的证明阶段） | **部分解决（极小部分已证，主体仍未解决）** | 主干 `Chan/Proofs/PenBridge.lean`（PR #2519，#2517）仅证出了 INV-1 中的两个子性质：`penPivots_isChain_validPenPair`（L505，输出满足 `IsChain (ValidPenPair r bars)`）与 `parsePens_length_eq`（L593，`connectPivots` 不截断）。以下**全部仍未在主干证明**：INV-1 其余合取项（`Sublist (scanLocalFractals bars)`、非空分型集非空输出、`penChoicesSaturated = true`、`penChainUndominated = true`，即完整的 `ValidPenDecomp`）、INV-2（`OrderDual` 等变）、INV-P1 至 INV-P3、条件唯一性 `T-U1-2`、`penOnlineState r bars tie = none ↔ scanLocalFractals bars = []`。 |
| `R-7` | 字面命题归档：`077:40` 的全称唯一性（`W7c`、`F6` 证伪）；`091:28` 的任何当下（首个分型之前不成立，`W8a`）；`077:44` 的笔误（归 `Chan/Audit/Literal`） | **部分解决（3 项中仅 1 项已入库，2 项仍未解决）** | `077:44` 的笔误已入主干 `Chan/Audit/Literal/PenAndSegment.lean:378-404`（`b42_penProofCase1Literal`、`b42_penProofCase2Literal`、`b42_penProofCasesPartitionLiteral`，由 #2323 经 PR #2451 移植，注：具体否证证明仍待下游 `Chan/Audit/Math`）。`077:40` 的全称唯一性与 `091:28` 的任何当下在主干 `Chan/Audit/Literal/` 全部 4 个文件中均**无声明**。已在主干源码上通过内核见证 `witness_r7_w7c_nonunique` 与 `witness_r7_f6_and_w8a` 核验：`W7c` 与 `F6` 各存在两条不同且均满足 `IsChain ∧ penChoicesSaturated ∧ penChainUndominated` 的分型链，`W8a` 上 `penOnlineState oldPenRule exW8a = none`。 |
| `R-8` | R1 至 R3 回归锁的原始数据本工位未能读取，本文星号案例是重构（主控用原脚本复核三点：`tieDropEarlier` 零笔孤点被 S⁺ 拒绝；`badRewind` 截断后缀按首端是否压过弃笔判定；M-3 后 `penOnlineState` 在尾端突破案上期望值会变） | **已在评论 9 报告完成复核，但回归脚本未入库主干或任何远端分支** | 票 #2321 评论 9（`2026-11-28T16:20:32Z`）记录主控在本地运行 599 行 `Fm10dRegression.lean`（报告 SHA-256 `a29a2ad8...`）对三点完成了核内复核。但经检索今天 `origin/main`（含 `ChanTest/`）及本票全部远端分支，**均不含 `Fm10dRegression.lean`**，原始 R1-R3 回归数据与脚本不可从仓库复现。 |
| `R-9` | `penOnlineState` 在尾端被突破且新分型被解析核放弃时的方向（约定已给出，备查） | **保持既有约定（文档与台账未单独登记）** | 主干 `Pen.lean:315-330` 实现未变，仍按裁定第 2 条返回 `back`。内核见证 `witness_r9_broken_tail_abandoned` 在主干核验：23 根定宽序列 `exR9` 在 `disjointFractalPenRule ⟨3, 0, false⟩` 下保留链尾端为 `B@13(4)`（`ahead = .up, back = .down`），后续 `B@17(0)` 严格突破尾端但被 K5 放弃，主干 `penOnlineState` 返回 `some ⟨.down, .forming⟩`。该边界情形未登记于 `Pen.lean` 文档串或台账。 |
| `R-10` | 带不相交开关的规则未纳入 T-U1-2（证明阶段另行处理） | **仍未解决** | 主干 `Chan/Proofs/` 中尚无不带不相交开关的 `T-U1-2` 证明，也无带 `requireDisjointFractal = true` 版本的定理或反例。确切待研陈述：设 `r.requireDisjointFractal = true`，当 `allPivots = scanLocalFractals bars` 满足相邻两两 `ValidPenPair r bars` 时，`ValidPenDecomp r bars xs` 是否仅由 `xs = allPivots` 满足（目前未经证明，亦未构造反例）。 |

### 4.2 `R-5` 专项核查：`saturatePivots` 预算 `2n²+1` 的待证陈述与小规模内核读数

1. **主干现状**：主干 `Chan/Defs/Base/Pen.lean:152` 调用 `saturatePivots tie edge allPivots (2 * allPivots.length ^ 2 + 1) (pivots.getD [])`，主干 `Chan/Proofs/` 中**不存在**任何关于 `saturatePivots` 终止性或 `2 * allPivots.length ^ 2 + 1` 预算充分性的定理（`PenBridge.lean:483` 的 `saturatePivots_preserves` 只证循环保持 `IsChain (EdgeRel edge)`，不证 `penRepair ... = none`）。并且主干 `Pen.lean:249-251` 仍保留肯定式势能注释，尚未按评论 9 登记改写为待证义务提示。
2. **确切待证陈述**：
   对任意线性序 `[LinearOrder P]`、任意 `r : PenRule`、`bars : List (MergedBar P)`、`tie : PenTiePolicy`，令 `allPivots := scanLocalFractals bars`、`edge := fun a b => decide (ValidPenPair r bars a b)`、`init := ((allPivots.foldl (penPivots.stepPivots edge) []).head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD []`、`out := penPivots.saturatePivots tie edge allPivots (2 * allPivots.length ^ 2 + 1) init`，须证明：
   `penPivots.penRepair tie edge allPivots none out = none`
   （从而进一步推出 `penChoicesSaturated r bars allPivots none out = true`）。
3. **小规模内核求值读数（有限范围：`n ≤ 6` 的 28 组 `(rule, tie, input)` 样本）**：
   在今天 `origin/main` 的 `Pen.lean` 上经 Lean `v4.36.0` 内核（`logs/CloseoutKernelChecks.lean` 中的 `r5_small_old_earlier_part1`、`r5_small_old_earlier_part2`、`r5_small_old_later`、`r5_small_other_rules`，全用 `rfl`/`decide` 核验）实测如下：
   - 覆盖分型数 `n = 0, 1, 2, 3, 4, 5, 6`（对应预算 `2n²+1 = 1, 3, 9, 19, 33, 51, 73`）：
     - `oldPenRule` + `.preferEarlier`（16 个样本：`exEmpty`、`exW6a`、`exN2`、`exTieDropEarlier`、`exTieDropLater`、`exW6b`、`exW7a`、`exW7b`、`exW7c`、`exF6`、`exF7`、`exF3a`、`exF9`、`exF1`、`exF3b`、`exF4`）：实际到达 `penRepair = none` 所需步数为 `0` 或 `1` 步（其中 `exTieDropEarlier` 用 `1` 步，其余 15 个样本用 `0` 步），且输出均满足 `penChoicesSaturated && penChainUndominated = true`。
     - `oldPenRule` + `.preferLater`（6 个样本：`exTieDropEarlier` 1 步、`exTieDropLater` 0 步、`exW7a` 1 步、`exF7` 1 步、`exF9` 0 步、`exF4` 2 步）：最大用 `2` 步（预算 `73`），全部达不动点且饱和。
     - 其余规则在 `exF4`（`n = 6`，预算 `73`）上：`newPenRule`（取早 0 步、取晚 2 步）、`sixBarPenRule`（取早 0 步、取晚 1 步）、`disjointFractalPenRule newPenRule`（取早 0 步、取晚 2 步），全部达不动点且饱和。
   - **范围声明**：以上仅为所测 28 组有限小样本（`n ≤ 6`）上的内核读数，未覆盖 `n ≤ 6` 的全部可能输入，更不构成任意 `n` 上预算充分性或终止性的证明。

### 4.3 裁定书与各轮独审评论中清点出的其余留待 / 非阻断 / 待证项

| 来源 | 事项内容 | 今天主干状态 | 实核依据 |
|---|---|---|---|
| 评论 6（R1 审阅）`O-1` | `ValidPenDecomp` 饱和条件漏等值替身与链外压过 | **已解决** | 裁定 M-1/M-2 在 `34e0523776` 落地，PR #2451 原样入主干 `Pen.lean:59-98` |
| 评论 7（R3 审阅）`O-2` | `Instance.lean` `BaseOutput` 派生 `DecidableEq` | **已解决** | 已入主干 `Instance.lean:41`（`deriving DecidableEq`） |
| `RULINGS.md` §2.6（L258）建议项 | `rewindPivots` 文档串补写「栈底异性帧不被连带弹出以保持栈底极性不变」 | **已解决** | 已入主干 `Pen.lean:181` |
| 评论 9 末行（R-5 附带动作） | `Pen.lean:249-251` 的 `2n²+1` 势能注释改为待证义务 | **仍未解决** | 主干 `Pen.lean:249-251` 仍是肯定式论证语气，未标注待证义务 |
| `RULINGS.md` §5.2（L543）隐含命题 | 规范形至少两根时，`klineOverlapBase` 段数等于局部分型数加 1，中间各段区间等于 `fractalDirectBase` 对应段 | **仍未解决** | 主干 `Chan/Proofs/` 无此定理（亦无反例） |
| `RULINGS.md` §6.3（L640）& §7.4 第 6 项 | 未核 `audit/fm10d-collision` 分离定理是否受 M-1 至 M-4 影响 | **已核实且部分被后续改动取代** | `Fm10dSeparation.lean` 绑定的是内嵌盲写双稿副本，不受 M-1 至 M-4 影响；但它未入主干，且因 #2500 将 `Seg` 由 3 字段扩为 7 字段，该旧文件现已无法不改源码直接编入主干 |
| `RULINGS.md` §7.4 第 7 项 | `Segment.lean` 与 `segmentBase` 在 M-1 至 M-4 后未作端到端验证 | **已被后续改动取代并覆盖** | 主干 `Segment.lean` `.main` 已被 #2474/#2517（PR #2522）改走 `SegLand`，并由 PR #2519（`PenBridge.lean`）与 PR #2526（`SegLandPipeline.lean`、`ChanTest/SegLandCases.lean` 26 组判例）完成主干证明与端到端回归 |

---

## 5. 程序性条件核实

依据 `FM-MASTER-PLAN-v2.md` §3.4（过程证据，物理隔离五条与固定模板）及票 #2321 的评论与 Git 时间线，逐项核实如下：

### 5.1 盲写简报是否使用固定模板

- **结论：未核实（票面未留存固定模板原文）**。
- **证据**：
  - `FM-MASTER-PLAN-v2.md` §3.4 第 2 条要求「主控给乙方的简报只由固定模板加引文包路径生成。简报原文贴进票里备查」，并给出了 6 行固定模板。
  - 票 #2321 评论 3（`2026-11-28T02:34:38Z`，`IC_kwDORJC4uM8AAAABrxaHSQ`）登记了统一上游基线（`8c5ad6a215`）、唯一引文包（`0bde991c17`）、目标 5 文件、禁读清单、构建与门禁标准，属于主控摘要式登记，**并未将固定模板逐字简报原文贴进票内**。另实操中甲方由 Anthropic `claude-opus-5-5-high` 独立 swarm 工位执笔、分支名为 `blind/fm10d-opus` 与 `blind/fm10d-astra`（不同于原模板预设的 SafeCode Fable 5.2 与 `blind/<批号>-f`/`-a`）。
  - 实际下发给甲乙两盲写工位的原始 prompt 文本未入票面也未入仓库分支，故无法独立核实下发文本是否逐字套用 3.4 固定模板。

### 5.2 是否先封存双方 SHA 再揭示

- **结论：时间线与远端提交完全吻合“先提交、先封存双 SHA、后揭示对撞”，封存后无改稿；但 2026-11-28 的服务端 push 时间戳无法从 GitHub Events API 独立复验（仅保留至 `2026-12-06T03:39:29Z`）**。
- **完整 UTC 时间线证据**（`-08:00` 换算为 UTC）：
  1. `2026-11-28T00:21:13Z`：引文包 `pack/fm10d`（`0bde991c1797e3d4baadaca235b2958578c0b4d4`）提交；`00:21:49Z` 评论 2 封存。
  2. `2026-11-28T02:34:38Z`：评论 3 登记启动物理隔离盲写，并声明双 SHA 封存于本票前任一方不推送远端。
  3. `2026-11-28T02:48:29Z`：乙方 `blind/fm10d-astra`（`ea71754a868c0867885b6c83d924e527f782933a`）本地提交（启动后 13 分 51 秒）。
  4. `2026-11-28T02:58:25Z`：甲方 `blind/fm10d-opus`（`1fd3f0fe5e7910a66d63070ae82846245b2d5cca`）本地提交（启动后 23 分 47 秒）。
  5. `2026-11-28T02:59:34Z`：**评论 4 在票内封存双方完整 40 位 SHA**（距甲方提交仅 1 分 9 秒）；今天远端 `origin/blind/fm10d-opus` 与 `origin/blind/fm10d-astra` 的 head 仍与这两枚 SHA 逐位一致，证明封存后零改稿。
  6. `2026-11-28T03:18:05Z`：第三方对撞报告 `evidence/2321-fm10d-collision`（`696659bd92`）提交；`03:18:17Z` 评论 5 报告已完成揭示推送与对撞。

---

## 6. 关票还差什么（逐条对照与补法建议）

以下仅列明每条验收条件与留待项的满足状态与补法建议，不下关票裁决。

### 6.1 票面验收条件核对

| 票面验收条件 | 当前状态 | 缺失点与补法建议 |
|---|---|---|
| 1. 每对定义有等价、分离、未定之一的结论 | **已满足（对撞报告与裁定均齐全）**；附注程序差异 | 41/41 项接口定义均有明确分类，3 项未定（`U-1`/`U-2`/`U-3`）已由 Fable 5.2 裁定落定。若主控要求严格对齐计划正本 §3.4 对 `EQUIV` 的 Lean 等价证明条款，需另开证明票或明文豁免记录；若仅按票面原文，则此项已满足。 |
| 2. 分离路径入库 | **未满足（停留在独立远端分支，不在 `origin/main`）** | 15 条分离定理（覆盖 `W1` 至 `W16`）仅在 `origin/audit/fm10d-collision`（`2a71ca89bf`），未随 #2296 合入 `origin/main`；且因 #2500 将 `Seg` 扩为 7 字段，旧 `Fm10dSeparation.lean` 已不能原样编译。**补法建议**：二选一：(a) 开一条审计 PR，适配 `Fm10dSeparation.lean` 内嵌盲写副本的 `Seg` 构造（改经 `Seg.ofBounds` 或 7 字段）并将其合入 `origin/main` 的 `Chan/Audit/Separation/`；或 (b) 由主控明确裁定“独立远端分支 `origin/audit/fm10d-collision` @ `2a71ca89bf` 视作过程归档、无需迁入 `main`”，并在 `HISTORY.md` / `formalization.yaml` 与票面登记留档坐标。 |
| 3. M10 须处理开头即包含时方向未定的情形 | **已满足** | 主干 `Chan/Defs/Base/Kline.lean` 的 `InitIncludePolicy` 与 `klineNormalize` 已显式处理并在本盘点内核求值通过。无需补做。 |
| 4. M11 须区分局部三根形成的分型与保留作笔端点的分型 | **已满足（定义层）**；连接定理尚缺子列性 | 主干 `Chan/Defs/Base/Fractal.lean` 以 `LocalFractal` 与 `RetainedFractal` 严格分离。若需补齐 `penPivots` 产出为 `scanLocalFractals` 子列的连接定理，归入下游证明票（FM-31/FM-32）。 |

### 6.2 留待项与程序性缺口补法建议

| 缺口类别 | 涉及条目 | 补法建议 |
|---|---|---|
| 冻结说明与台账未登记 | `R-1`（首端滞留 `F1`）、`R-2`（尾端滞留 `F2`）、`R-3`（起点极性依赖 `F3a`/`F3b`）、`R-4`（破平改笔数 `F4`）、`R-9`（尾端被突破且新分型被放弃） | 在 `formal_math/HISTORY.md` 与 `formal_math/formalization.yaml`（B-7 条目）补充一轮台账修订，集中登记上述五项已知边界现象及见证坐标，使下游使用者与冻结包知情。 |
| 注释口径失真 | `R-5` 附带项：`Pen.lean:249-251` 注释仍写肯定式势能论证 | 改写 `Pen.lean:249-251` 注释（注意不改声明语义与语句锁），明标为“待证义务，尚无形式化证明”，并给 `R-5` 单开证明票或挂入 FM-32。 |
| 证明义务未完成 | `R-5`（`saturatePivots` `2n²+1` 预算充分性）、`R-6`（INV-1 其余四项、INV-2、INV-P1 至 INV-P3、T-U1-2、`penOnlineState` `none` 判据）、`R-10`（带不相交开关的 T-U1-2）、`RULINGS.md` §5.2（`klineOverlapBase` 与 `fractalDirectBase` 关系） | 不阻断声明包本身，但关票前应逐项挂入下游证明票（对应计划中的 FM-30 至 FM-34，重点是 FM-32 `Pen` 与 FM-34 `Instance`）或在地图 #2293 追踪登记，避免随 #2321 关闭而丢失。 |
| 字面审计缺口 | `R-7` 中的 `077:40` 全称唯一性（`W7c`、`F6`）与 `091:28` 任何当下（`W8a`）未入 `Chan/Audit/Literal/` | 另开审计票（归入 FM-81 线）在 `Chan/Audit/Literal/PenAndSegment.lean` 补充这两条字面命题声明及对应否证证明（`W7c`/`F6`、`W8a`）。 |
| 回归脚本不可复现 | `R-8` 所依赖的 599 行 `Fm10dRegression.lean` 不在任何分支或主干 `ChanTest/` | 若希望长期锁住 R1-R3 与 Fable 裁定回归，可另开测试票把核心回归用例（含本次 `CloseoutKernelChecks.lean` 覆盖的 `F1` 至 `F9`、`W6` 至 `W8`、`tieDrop*` 等）合入 `ChanTest/`；若不迁入，应在关票记录中注明 `Fm10dRegression.lean` 仅留存过本地构建摘要。 |
| 程序记录缺口 | 第 5 节：评论 3 未贴固定模板原文、GitHub push 时间戳已滚动过期 | 历史既成事实无法补录，在关票总结中如实记录为过程审计备注即可。 |

---

## 7. 给 #2296 冻结用的清单（本包范围内主干仍以参数或并列实例保留的声明）

| 模块 | 文件与行号（`origin/main` @ `f6012b17cb`） | 声明名 | 保留方式（参数 / 并列实例）与未定语义 | 出处票号 |
|---|---|---|---|---|
| M10 | `Chan/Defs/Base/Kline.lean:15-17` | `InitIncludePolicy`（被 `klineNormalize`、`segmentBase`、`fractalDirectBase`、`klineOverlapBase` 接收） | **显式无默认参数**（`⟨.up⟩` / `⟨.down⟩`）：开头即包含、方向未定时的初始合并方向由调用者给定 | `#2321` |
| M12 | `Chan/Defs/Base/Pen.lean:14-37` | `PenRule` 及四组并列实例：`oldPenRule`、`newPenRule`、`sixBarPenRule`、`disjointFractalPenRule` | **参数加四组并列实例**：老笔（`segmentBase` 默认）、新笔（二级旁证）、第 106 课六根笔、第 99 课分型不重合修饰器并存 | `#2321`、`#2323`（B-7、B-36） |
| M12 | `Chan/Defs/Base/Pen.lean:131-133` | `PenTiePolicy`（被 `penPivots`、`parsePens`、`penOnlineState` 作为可选参数接收） | **可选参数（两档并列）**：`.preferEarlier`（主线默认）与 `.preferLater`（审计对照臂），针对 `077:54` 等值分型破平留白 | `#2321`（Fable 5.2 裁定 `U-1a`） |
| M13 | `Chan/Defs/Base/Segment.lean:20-51` | `BreakConfirmRule`、`PivotRule`、`SegRuleConfig`（含 `SegRuleConfig.main` 及另三种配置组合） | **参数化 2×2 四配置**：`.main` 走 `SegLand` 主线；另三种组合保留旧观察器与两处答疑对照口径（`[二级旁证 067:194]`、`[二级旁证 081:222]`）。另注：`#2474` 登记了未入主干的两处并列幸存读法（`SegMin` 与确认笔双端严格包含版） | `#2321`、`#2474`、`#2517`（PR #2522） |
| M13 | `Chan/Defs/Base/Segment.lean:414,495` 与 `Instance.lean:54` | `start : Nat` 参数（`segmentTrace`、`parseSegments`、`segmentBase`） | **起点参数**：线段划分依赖起点（`078:24`、`079:58`），默认 `0` 但对调用者开放 | `#2321`、`#2474`、`#2517` |
| M14 | `Chan/Defs/Base/Instance.lean:15-138` | `BaseTag`、`BaseLevel`、`BaseOutput`、`BaseInterface` 及四组并列基底实例：`segmentBase`、`fractalDirectBase`、`klineOverlapBase`、`tickBase` | **带标签参数化接口加四组并列实例**：线段（默认）、分型直连、K 线重叠、分笔成交四基底按类型级标签隔离并列保留 | `#2295`、`#2321`（含 `U-3`）、`#2323`（B-5、B-26、B-29）、`#2296` |

---

## 8. 与票上评论所述不符的事实

1. **评论 5 定理数与实际落地数不一致（评论 6 已更正）**：评论 5（`2026-11-28T03:18:17Z`）末尾称将合成 `audit/fm10d-collision`（14 条 `decide` 分离定理）；实查 `origin/audit/fm10d-collision`（`2a71ca89bf`）的 `Fm10dSeparation.lean` 实际包含 **15 条**定理（拆出 `sep_segmentBase_end_to_end` 覆盖 `W13`），且证明使用 `decide` 与 `cbv`/`rfl`/`simp` 混合，并非纯 `decide`。
2. **评论 7 对 `2n²+1` 势能界的断言过度**：评论 7（R3 终审总结）称「`2n^2 + 1` 势能界保证必终止且满足 `ValidPenDecomp`」；实际该势能论证在 `RULINGS.md` §2.6、§6.3 `R-5` 与 §7.4 均被定性为**未经证明**，截至今天主干 `f6012b17cb` 仍无任何终止或预算充分性定理。
3. **评论 9 末行所记 `Pen.lean:249-251` 注释修订未实际落地**：评论 9 末行写明“含 `Pen.lean:249-251` `saturatePivots` `2n²+1` 预算注释改为待证义务（R-5）”；实查 `origin/decl/fm10d-base`（`34e0523776`）与今天 `origin/main`（`f6012b17cb`）的 `Pen.lean:249-251`，仍是肯定式势能论证，未出现待证义务字样。
4. **评论 9 报告的 599 行回归文件 `Fm10dRegression.lean` 不在仓库中**：评论 9 汇报以 `Fm10dRegression.lean`（599 行，SHA-256 `a29a2ad8...`）完成 R-8 原数据核内复核，但该文件未提交至任何远端分支，也不在今天 `origin/main` 的 `ChanTest/` 中，无法从仓库独立复现原回归数据。
5. **票面验收“分离路径入库”与主干现状不符**：#2296 W2 按交接文档仅移植 39 个业务模块，`Fm10dSeparation.lean` 的 15 条定理至今停留在独立分支 `origin/audit/fm10d-collision`（`2a71ca89bf`），且因 #2500 修改 `Seg` 字段数，该旧文件现已无法原样编入今天主干。
6. **对撞阶段与计划正本 §3.4 的两处程序偏离**：评论 3 未按 §3.4 第 2 条将固定模板盲写简报原文贴入票内；对撞报告对 23 项 `EQUIV` 仅作静态推演，未按 §3.4 在 Lean 中形式化等价证明并留存落选稿于 `Chan/Proofs`。

---

## 9. 未做完或未核实的事项清单

1. **盲写派发简报原文**：因未贴入票面或仓库分支，无法核实甲乙两盲写工位收到的实际 prompt 是否逐字套用 `FM-MASTER-PLAN-v2.md` §3.4 固定模板。
2. **盲写分支 2026-11-28 的 GitHub 服务端推送时间戳**：GitHub Events API 仅保留最近 300 条（最老至 `2026-12-06T03:39:29Z`），无法从服务端事件日志直接复验 `blind/fm10d-opus` 与 `blind/fm10d-astra` 在评论 4 封存 SHA（`2026-11-28T02:59:34Z`）之前确未推送。
3. **原始 R1 至 R3 回归脚本（`Fm10dRegression.lean`）**：不在仓库中，未能读取原始 8 组回归数据（本次复核基于 `RULINGS.md` 给出的重构数据与主干源码内核求值）。
4. **`R-5` 的一般输入预算充分性与 `R-10` 带不相交开关的 `T-U1-2`**：本次仅对 `n ≤ 6` 的 28 组有限小样本做了内核求值读数，未对一般输入或 `n ≤ 6` 全体可能输入做穷举或定理证明；`R-10` 未做定理证明或反例搜索。
5. **`audit/fm10d-collision` 源码在今天主干上的实际编译试错**：仅通过静态源码检查确认其多处使用旧 3 字段 `Seg` 构造（如 `Fm10dSeparation.lean:1469`），未直接改动其源码在主干试编。

6. **镜像脚本前缀过滤导致 `fm-close-2321/` 未被收录**：已按指令运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-close-2321"`，脚本退出 0 并推送分支 `wip/fm-pre-research-mirror` 至新提交 `cabdce76965a63340d2540d7a9f3cf7848905ec5`；但实查该脚本第 65 行仅扫描 `fm-pre-*` 与 `fm33-pre-*` 前缀目录，未修改共享脚本以避免影响并行盘点任务，故 `pre-research/fm-close-2321/` 未出现在上述镜像提交树中，报告全文随回复正文同步交付主控。
