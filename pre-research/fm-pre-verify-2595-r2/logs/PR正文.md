Refs #2296

本 PR（角色 `decl`，分支 `decl/2296-wording-fixes`，基线提交 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4`，头提交 `479b57481a69ea784588d961b18328f45a7d0bcf`，相对基线 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4` 的稳定补丁哈希 `10c336947e4a63333055bd22b0292158a497fc6f`）订正 #2296 封闸审计（分支 `wip/fm-pre-research-mirror` 提交 `c0b5fc9289ed89dd1a59c8eb5ca220a1c1f244ae` 之 `pre-research/fm-pre-2296-seal-audit/审计.md` 丙4 第 1、2 项）核出的五处文档串与台账首句表述过强问题。本次改动只涉及两处 Lean 文档串与三组台账首句，不修改任何声明的陈述或定义体，`formal_math/statement-lock.json` 零差分。

## 一、改动文件清单

相对基线 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4` 在提交 `479b57481a69ea784588d961b18328f45a7d0bcf` 改动四个文件：

1. `formal_math/Chan/Defs/Path/History.lean`（`+1 / -1` 行，仅改 `Chan.Defs.Path.RevisionCount` 文档串）
2. `formal_math/Chan/Defs/Level/Canonical.lean`（`+2 / -1` 行，仅改 `Chan.Defs.Level.IsGlobalCanonical` 文档串）
3. `formal_math/formalization.yaml`（`+3 / -3` 行，仅改 `B-3`、`B-19`、`B-20` 三条的 `history_revision` 首句）
4. `formal_math/HISTORY.md`（`+3 / -3` 行，仅同步改 `B-3`、`B-19`、`B-20` 三条首句）

## 二、五处改前改后原文与反例（「改后」是作者提交 `479b57481a69ea784588d961b18328f45a7d0bcf` 上的文字；第一轮核验后再次改动的文字见第五节）

### 1. `formal_math/Chan/Defs/Path/History.lean`：`Chan.Defs.Path.RevisionCount` 文档串

改前（提交 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4` 第 89 至 90 行）：
```lean
/-- 用稳定的对象地址查旧输出，改写或撤销各计一次；新输出不算修订，零修订时没有最深层。
[099:22] 另外，根据结合律，连接中枢的走势，并不一定是完全的趋势类型，也就是说，一个线段类上涨后，可能第二类类中枢就消融在中阴状态的那个中枢里了。也就是说，a+b+c+d+e+f= a+b+c+（d+e+f），a+b+c+d+e是一个线段类上涨，c+d+e的重合部分构成最后的一个类中枢，f是类背驰后的回调，这时候，就可以马上构成一个1分钟的中枢，然后后面直接继续上涨，构成1分钟的上涨是完全合理的。因为，最终的划分，就必须把a+b+c+d+e给拆开了。 -/
```

改后（提交 `479b57481a69ea784588d961b18328f45a7d0bcf` 第 89 至 90 行）：
```lean
/-- 记录改写次数 `rewritten` 与最深改写层 `deepest`。用稳定的对象地址查旧输出、改写或撤销各计一次、新输出不算修订、零修订时 `deepest = none` 是 `Chan.Defs.Path.RevisionCount.measure` 输出满足的约定，不是类型保证；裸构造不受此约束。
[099:22] 另外，根据结合律，连接中枢的走势，并不一定是完全的趋势类型，也就是说，一个线段类上涨后，可能第二类类中枢就消融在中阴状态的那个中枢里了。也就是说，a+b+c+d+e+f= a+b+c+（d+e+f），a+b+c+d+e是一个线段类上涨，c+d+e的重合部分构成最后的一个类中枢，f是类背驰后的回调，这时候，就可以马上构成一个1分钟的中枢，然后后面直接继续上涨，构成1分钟的上涨是完全合理的。因为，最终的划分，就必须把a+b+c+d+e给拆开了。 -/
```

反例与核验（审计脚本 `pre-research/fm-pre-2296-seal-audit/scripts/contract-tests.lean` 第 26 至 27 行，以及作者材料 `pre-research/fm-pre-2296-wording/scripts/counterexamples.lean`（分支 `wip/fm-pre-research-mirror` 提交 `0184779d605e655eb3d3026083d635f85b8dbc92`） 的 `ce1_revisionCount_bare` 与 `ok1_revisionCount_measure`，在提交 `479b57481a69ea784588d961b18328f45a7d0bcf` 通过 Lean 4.36.0 核验）：
```lean
theorem ce1_revisionCount_bare :
    ∃ r : Chan.Defs.Path.RevisionCount, r.rewritten = 0 ∧ r.deepest = some 1 :=
  ⟨⟨0, some 1⟩, rfl, rfl⟩
```
裸构造允许 `rewritten = 0` 且 `deepest = some 1`；零修订时 `deepest = none` 由 `Chan.Defs.Path.RevisionCount.measure` 的输出满足（`ok1_revisionCount_measure` 已证）。

### 2. `formal_math/Chan/Defs/Level/Canonical.lean`：`Chan.Defs.Level.IsGlobalCanonical` 文档串

改前（提交 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4` 第 71 至 75 行）：
```lean
/-- 在合法分解中没有严格更优的切点表。调用方按 `GlobalPrefLaws` 提供偏好。
所得塔只作跨级结合律重组视图，不产生确认，也不修订已经确认的局部切点。

[099:26] 如果后面包括d+e+f延伸出9段，然后又直接上去了，划分中，必须首先保证5分钟中枢的成立。换言之，划分的原则很明确，就是必须保证中枢的确立，在这前提下，可以根据结合律，使得连接中枢的走势保持最完美的形态。
-/
```

改后（提交 `479b57481a69ea784588d961b18328f45a7d0bcf` 第 71 至 76 行）：
```lean
/-- 在合法分解中没有被 `pref` 判为更优的切点表。本谓词只接收二元关系 `pref : Chan.Defs.Level.GlobalPref`，
不检查所传关系是否满足 `Chan.Defs.Level.GlobalPrefLaws`，那是调用约定（传入如恒真关系亦可通过类型检查，并使本谓词对任意塔都不成立）；要由类型强制法则，用 `Chan.Defs.Level.IsGlobalCanonicalBy`。
所得塔只作跨级结合律重组视图，不产生确认，也不修订已经确认的局部切点。

[099:26] 如果后面包括d+e+f延伸出9段，然后又直接上去了，划分中，必须首先保证5分钟中枢的成立。换言之，划分的原则很明确，就是必须保证中枢的确立，在这前提下，可以根据结合律，使得连接中枢的走势保持最完美的形态。
-/
```

反例（审计脚本 `pre-research/fm-pre-2296-seal-audit/scripts/contract-tests.lean` 第 31 至 35 行，以及作者材料 `pre-research/fm-pre-2296-wording/scripts/counterexamples.lean`（分支 `wip/fm-pre-research-mirror` 提交 `0184779d605e655eb3d3026083d635f85b8dbc92`） 的 `ce2_isGlobalCanonical_constTrue`，在提交 `479b57481a69ea784588d961b18328f45a7d0bcf` 通过 Lean 4.36.0 核验）：
```lean
theorem ce2_isGlobalCanonical_constTrue {P : Type u} [LinearOrder P]
    {r : Chan.Defs.Level.BlockRule} {dir : Chan.Defs.Level.CoarseDirPolicy}
    {base : Chan.Defs.Alt.AltSeq P} (t : Chan.Defs.Level.LevelTower r dir base) :
    ¬ Chan.Defs.Level.IsGlobalCanonical (fun _ _ => True) t := by
  intro h
  exact h.2 t h.1 trivial
```
`Chan.Defs.Level.IsGlobalCanonical` 只接收 `pref : Chan.Defs.Level.GlobalPref`，传入恒真关系可通过类型检查并使谓词对任意塔不成立；由类型强制 `Chan.Defs.Level.GlobalPrefLaws` 的声明是 `Chan.Defs.Level.IsGlobalCanonicalBy`。

### 3. 台账 `B-3` 首句：`formal_math/formalization.yaml` 第 207 行与 `formal_math/HISTORY.md` 第 7 行

`formal_math/formalization.yaml` 第 207 行首句改前（提交 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4`）：
```text
统一写死五个谓词的等号边界口径——中枢重叠取闭区间（单点亦算）、第三类买卖点在同列表连续下标 (i, i + 1) 真实越界离开与首次回试前提下（依 020:60/078:42 不附加回试极值不越离开极值门）取严格不等（低点 > ZG / 高点 < ZD）、K 线包含取非严格（一端相等即包含）、背驰力度取“不大于”、价格取绝对精确比较。
```

`formal_math/formalization.yaml` 第 207 行首句改后（提交 `479b57481a69ea784588d961b18328f45a7d0bcf`）：
```text
固定四项等号边界并显式参数化背驰力度比较：中枢重叠取闭区间（单点亦算）、第三类买卖点在同列表连续下标 (i, i + 1) 真实越界离开与首次回试前提下（依 020:60/078:42 不附加回试极值不越离开极值门）取严格不等（低点 > ZG / 高点 < ZD）、K 线包含取非严格（一端相等即包含）、价格取绝对精确比较；背驰力度比较在 Chan.Defs.Dynamics.forceWeaker 中经 Chan.Defs.Dynamics.ForceCompareMode 显式分设严格小于（Chan.Defs.Dynamics.ForceCompareMode.strict）与非严格不大于（Chan.Defs.Dynamics.ForceCompareMode.nonStrict）两种模式，主线 Chan/Defs/Dynamics/Divergence.lean 中的 Chan.Defs.Dynamics.DivGeometry.passes、Chan.Defs.Dynamics.divJudge、Chan.Defs.Dynamics.DivJudgeMirrorEquiv、Chan.Defs.Dynamics.DivJudgeCausal、Chan.Defs.Dynamics.DivJudgeIndepOfIndex、Chan.Defs.Dynamics.TrendDiv、Chan.Defs.Dynamics.ConsolDiv、Chan.Defs.Dynamics.ConsolDivEntry、Chan.Defs.Dynamics.ConsolDivRepeat、Chan.Defs.Dynamics.DivOnline、Chan.Defs.Dynamics.DivGeometry.confirmedBy、Chan.Defs.Dynamics.DivCrossedCore、Chan.Defs.Dynamics.DivTouchedCore、Chan.Defs.Dynamics.DivConfirmed、Chan.Defs.Dynamics.DivGeometry.confirmedCase?、Chan.Defs.Dynamics.trendEndClassify、Chan.Defs.Dynamics.DivSegment、Chan.Defs.Dynamics.DivGeometry.checkedChain、Chan.Defs.Dynamics.NestedDivChain、Chan.Defs.Dynamics.StrictNestedDivChain、Chan.Defs.Dynamics.SmallDivTriggersBigTurn 与 Chan.Defs.Dynamics.TurnWithoutSameLevelDiv 这 22 条声明各自显式接收 mode 参数由调用方选定，主线不将其中一种固定为全局结论。
```

`formal_math/HISTORY.md` 第 7 行首句改前（提交 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4`）：
```text
统一写死五个谓词的等号边界口径——中枢重叠取闭区间（单点亦算）、第三类买卖点在同列表连续下标 `(i, i + 1)` 真实越界离开与首次回试前提下（依 `020:60`/`078:42` 不附加回试极值不越离开极值门）取严格不等（`低点 > ZG` / `高点 < ZD`）、K 线包含取非严格（一端相等即包含）、背驰力度取“不大于”、价格取绝对精确比较。
```

`formal_math/HISTORY.md` 第 7 行首句改后（提交 `479b57481a69ea784588d961b18328f45a7d0bcf`）：
```text
固定四项等号边界并显式参数化背驰力度比较：中枢重叠取闭区间（单点亦算）、第三类买卖点在同列表连续下标 `(i, i + 1)` 真实越界离开与首次回试前提下（依 `020:60`/`078:42` 不附加回试极值不越离开极值门）取严格不等（`低点 > ZG` / `高点 < ZD`）、K 线包含取非严格（一端相等即包含）、价格取绝对精确比较；背驰力度比较在 Chan.Defs.Dynamics.forceWeaker 中经 Chan.Defs.Dynamics.ForceCompareMode 显式分设严格小于（Chan.Defs.Dynamics.ForceCompareMode.strict）与非严格不大于（Chan.Defs.Dynamics.ForceCompareMode.nonStrict）两种模式，主线 Chan/Defs/Dynamics/Divergence.lean 中的 Chan.Defs.Dynamics.DivGeometry.passes、Chan.Defs.Dynamics.divJudge、Chan.Defs.Dynamics.DivJudgeMirrorEquiv、Chan.Defs.Dynamics.DivJudgeCausal、Chan.Defs.Dynamics.DivJudgeIndepOfIndex、Chan.Defs.Dynamics.TrendDiv、Chan.Defs.Dynamics.ConsolDiv、Chan.Defs.Dynamics.ConsolDivEntry、Chan.Defs.Dynamics.ConsolDivRepeat、Chan.Defs.Dynamics.DivOnline、Chan.Defs.Dynamics.DivGeometry.confirmedBy、Chan.Defs.Dynamics.DivCrossedCore、Chan.Defs.Dynamics.DivTouchedCore、Chan.Defs.Dynamics.DivConfirmed、Chan.Defs.Dynamics.DivGeometry.confirmedCase?、Chan.Defs.Dynamics.trendEndClassify、Chan.Defs.Dynamics.DivSegment、Chan.Defs.Dynamics.DivGeometry.checkedChain、Chan.Defs.Dynamics.NestedDivChain、Chan.Defs.Dynamics.StrictNestedDivChain、Chan.Defs.Dynamics.SmallDivTriggersBigTurn 与 Chan.Defs.Dynamics.TurnWithoutSameLevelDiv 这 22 条声明各自显式接收 mode 参数由调用方选定，主线不将其中一种固定为全局结论。
```

反例与声明核对（`formal_math/Chan/Defs/Dynamics/ForceSpec.lean` 第 103 行 `Chan.Defs.Dynamics.ForceCompareMode` 与第 110 行 `Chan.Defs.Dynamics.forceWeaker`，作者材料 `pre-research/fm-pre-2296-wording/scripts/counterexamples.lean`（分支 `wip/fm-pre-research-mirror` 提交 `0184779d605e655eb3d3026083d635f85b8dbc92`） 的 `ce3_forceWeaker_modes_separate`，在提交 `479b57481a69ea784588d961b18328f45a7d0bcf` 通过 Lean 4.36.0 核验）：
```lean
theorem ce3_forceWeaker_modes_separate :
    Chan.Defs.Dynamics.evalForce specEqForce ([0, 1, 2] : List ℚ) .up .earlier = some 1 ∧
    Chan.Defs.Dynamics.evalForce specEqForce ([0, 1, 2] : List ℚ) .up .later = some 1 ∧
    Chan.Defs.Dynamics.forceWeaker Chan.Defs.Dynamics.ForceCompareMode.nonStrict specEqForce ([0, 1, 2] : List ℚ) .up = true ∧
    Chan.Defs.Dynamics.forceWeaker Chan.Defs.Dynamics.ForceCompareMode.strict specEqForce ([0, 1, 2] : List ℚ) .up = false := by
  decide +kernel
```
两段力度读数相等时，`Chan.Defs.Dynamics.ForceCompareMode.nonStrict` 判真而 `Chan.Defs.Dynamics.ForceCompareMode.strict` 判假；`formal_math/Chan/Defs/Dynamics/Divergence.lean` 中上列 22 条声明各自显式接收 `mode` 参数，未固定其中一种模式。

### 4. 台账 `B-19` 首句：`formal_math/formalization.yaml` 第 1304 行与 `formal_math/HISTORY.md` 第 23 行

`formal_math/formalization.yaml` 第 1304 行首句改前（提交 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4`）：
```text
背驰比较段规定由规范分解 can(w) 唯一给出，并将力度函数抽象为独立接口（MACD 柱面积作为其具体实现之一）。
```

`formal_math/formalization.yaml` 第 1304 行首句改后（提交 `479b57481a69ea784588d961b18328f45a7d0bcf`）：
```text
趋势背驰比较窗由 Chan.Defs.Dynamics.DivGeometry.trendWindowOfDecomp? 对所给 Chan.Defs.Signal.Decomposition 取窗（由 Chan.Defs.Dynamics.DivGeometry.trendWindow? 与 Chan.Defs.Dynamics.divJudge 调用；按段号取窗另见 Chan.Defs.Dynamics.ForceWindow.ofDecomp?），窗的唯一性是相对所给分解而言，分解是否来自规范塔由调用方另行保证，并将力度函数抽象为独立接口（MACD 柱面积作为其具体实现之一）。
```

`formal_math/HISTORY.md` 第 23 行首句改前（提交 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4`）：
```text
背驰比较段规定由规范分解 `can(w)` 唯一给出，并将力度函数抽象为独立接口（MACD 柱面积作为其具体实现之一）。
```

`formal_math/HISTORY.md` 第 23 行首句改后（提交 `479b57481a69ea784588d961b18328f45a7d0bcf`）：
```text
趋势背驰比较窗由 Chan.Defs.Dynamics.DivGeometry.trendWindowOfDecomp? 对所给 Chan.Defs.Signal.Decomposition 取窗（由 Chan.Defs.Dynamics.DivGeometry.trendWindow? 与 Chan.Defs.Dynamics.divJudge 调用；按段号取窗另见 Chan.Defs.Dynamics.ForceWindow.ofDecomp?），窗的唯一性是相对所给分解而言，分解是否来自规范塔由调用方另行保证，并将力度函数抽象为独立接口（MACD 柱面积作为其具体实现之一）。
```

反例（`formal_math/Chan/Defs/Dynamics/Divergence.lean` 第 110 行 `Chan.Defs.Dynamics.DivGeometry.trendWindowOfDecomp?`，作者材料 `pre-research/fm-pre-2296-wording/scripts/counterexamples.lean`（分支 `wip/fm-pre-research-mirror` 提交 `0184779d605e655eb3d3026083d635f85b8dbc92`） 的 `ce4_trendWindowOfDecomp_direct`，在提交 `479b57481a69ea784588d961b18328f45a7d0bcf` 通过 Lean 4.36.0 核验）：
```lean
theorem ce4_trendWindowOfDecomp_direct :
    (Chan.Defs.Dynamics.DivGeometry.trendWindowOfDecomp? b19Decomp b19Prev b19Curr ⟨7, 8, by decide⟩).isSome = true ∧
    ∀ (dir : CoarseDirPolicy) (base : AltSeq ℚ) (t : LevelTower ruleAlwaysNone dir base)
      (certify : (xs : List (Seg ℚ)) → (marks : List Nat) → Option (StageLedger ruleAlwaysNone 1 xs marks)),
      ValidDecomp t = true → Decomposition.ofTowerStage? t 1 certify ≠ some b19Decomp
```
直接构造的 `b19Decomp`（`rule := ruleAlwaysNone`，`depth := 1`，`marks := [0]`）不能从任何合法塔经 `Chan.Defs.Signal.Decomposition.ofTowerStage?` 提取，但 `Chan.Defs.Dynamics.DivGeometry.trendWindowOfDecomp?` 仍对其成功返回窗口。

### 5. 台账 `B-20` 首句：`formal_math/formalization.yaml` 第 1348 行与 `formal_math/HISTORY.md` 第 24 行

`formal_math/formalization.yaml` 第 1348 行首句改前（提交 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4`）：
```text
区间套改写为绑定目标转折时刻、连续逐级降级至 0 级且区间严格收缩的纯结构嵌套时间区间引理，分列 027:44,46 存在性“可以通过”逐级收缩定位与强全称“每层必背驰”，显式容纳 056:66 小级别转大级别转折。
```

`formal_math/formalization.yaml` 第 1348 行首句改后（提交 `479b57481a69ea784588d961b18328f45a7d0bcf`）：
```text
主线 Chan/Defs/Dynamics/Divergence.lean 中的区间套分设两档，都经 Chan.Defs.Dynamics.DivGeometry.checkedChain 要求链非空、顶层满足 Chan.Defs.Dynamics.DivSegment、下层各项满足 s.last < h.length 并在相应层深于当下或截断前缀的分解中满足 Chan.Defs.Dynamics.DivGeometry.observedSpan（不要求下层背驰，显式容纳 056:66 小级别转大级别转折），且两档都不绑定目标转折时刻、都不要求末项降到 0 级：主链 Chan.Defs.Dynamics.NestedDivChain 要求相邻层深严格下降（j < k，允许跳层）且原始闭跨度按非严格 Chan.Defs.Dynamics.SpanWithin 嵌套（允许跨度相等，不要求严格收缩）；严格链 Chan.Defs.Dynamics.StrictNestedDivChain 要求相邻层深连续递降一级（k = j + 1，不许跳层）且跨度满足 Chan.Defs.Dynamics.SpanWithin 与 u ≠ v（真包含严格收缩），同样不要求降到 0 级；绑定目标转折时刻、连续逐级降级至 0 级且严格收缩并分列 027:44,46 存在性与强全称“每层必背驰”的陈述单列于审计字面层 Chan.Audit.Literal.b20_validMultiLevelNestChain、Chan.Audit.Literal.b20_existsAllDivNestChainForTurn 与 Chan.Audit.Literal.b20_everyValidNestChainHasAllSameLevelDivProposal。
```

`formal_math/HISTORY.md` 第 24 行首句改前（提交 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4`）：
```text
区间套改写为绑定目标转折时刻、连续逐级降级至 0 级且区间严格收缩的纯结构嵌套时间区间引理，分列 `027:44,46` 存在性“可以通过”逐级收缩定位与强全称“每层必背驰”，显式容纳 `056:66` 小级别转大级别转折。
```

`formal_math/HISTORY.md` 第 24 行首句改后（提交 `479b57481a69ea784588d961b18328f45a7d0bcf`）：
```text
主线 Chan/Defs/Dynamics/Divergence.lean 中的区间套分设两档，都经 Chan.Defs.Dynamics.DivGeometry.checkedChain 要求链非空、顶层满足 Chan.Defs.Dynamics.DivSegment、下层各项满足 s.last < h.length 并在相应层深于当下或截断前缀的分解中满足 Chan.Defs.Dynamics.DivGeometry.observedSpan（不要求下层背驰，显式容纳 `056:66` 小级别转大级别转折），且两档都不绑定目标转折时刻、都不要求末项降到 0 级：主链 Chan.Defs.Dynamics.NestedDivChain 要求相邻层深严格下降（j < k，允许跳层）且原始闭跨度按非严格 Chan.Defs.Dynamics.SpanWithin 嵌套（允许跨度相等，不要求严格收缩）；严格链 Chan.Defs.Dynamics.StrictNestedDivChain 要求相邻层深连续递降一级（k = j + 1，不许跳层）且跨度满足 Chan.Defs.Dynamics.SpanWithin 与 u ≠ v（真包含严格收缩），同样不要求降到 0 级；绑定目标转折时刻、连续逐级降级至 0 级且严格收缩并分列 `027:44,46` 存在性与强全称“每层必背驰”的陈述单列于审计字面层 Chan.Audit.Literal.b20_validMultiLevelNestChain、Chan.Audit.Literal.b20_existsAllDivNestChainForTurn 与 Chan.Audit.Literal.b20_everyValidNestChainHasAllSameLevelDivProposal。
```

反例（`formal_math/Chan/Defs/Dynamics/Divergence.lean` 第 466 行 `Chan.Defs.Dynamics.NestedDivChain` 与第 481 行 `Chan.Defs.Dynamics.StrictNestedDivChain`，作者材料 `pre-research/fm-pre-2296-wording/scripts/counterexamples.lean`（分支 `wip/fm-pre-research-mirror` 提交 `0184779d605e655eb3d3026083d635f85b8dbc92`） 的 `ce5a_nested_skips_equal_nonzero` 与 `ce5b_strict_nonzero_depth`，在提交 `479b57481a69ea784588d961b18328f45a7d0bcf` 通过 Lean 4.36.0 核验）：
```lean
theorem ce5a_nested_skips_equal_nonzero :
    Chan.Defs.Dynamics.NestedDivChain ruleAlwaysNone analyseNest20 0 hNest .up specNest20 .strict
      [(3, ⟨4, 6, by decide⟩), (1, ⟨4, 6, by decide⟩)] = true ∧
    Chan.Defs.Dynamics.StrictNestedDivChain ruleAlwaysNone analyseNest20 0 hNest .up specNest20 .strict
      [(3, ⟨4, 6, by decide⟩), (1, ⟨4, 6, by decide⟩)] = false

theorem ce5b_strict_nonzero_depth :
    Chan.Defs.Dynamics.StrictNestedDivChain ruleAlwaysNone analyseNest20Strict 0 hNest .up specNest20 .strict
      [(2, ⟨4, 6, by decide⟩), (1, ⟨4, 5, by decide⟩)] = true
```
`ce5a_nested_skips_equal_nonzero` 证主链 `Chan.Defs.Dynamics.NestedDivChain` 允许跳层（3 至 1）、允许跨度相等（`[4, 6]` 至 `[4, 6]`）且末层非 0；`Chan.Defs.Dynamics.StrictNestedDivChain` 的定义要求相邻层恰降一级且跨度真包含；`ce5b_strict_nonzero_depth` 证明从第 2 层到第 1 层、跨度从 [4,6] 收到 [4,5] 的这条链判真，因此末项不必到第 0 层。`B-20` 原后文关于 `w17a_rejects_unobserved_lower_span` 与右端点界限的内容保留不变。

## 三、核验读数（运行头 `479b57481a69ea784588d961b18328f45a7d0bcf`，基线 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4`）

1. **机械检查**（`scripts/mechanical_check.py`，运行头 `479b57481a69ea784588d961b18328f45a7d0bcf`，退出码 `0`）：
   - 改动路径精确匹配上列 4 个文件。
   - `formal_math/Chan/Defs/Path/History.lean`：仅剥除注释字节数基线 `4000` / 头 `4000`（相等）；剥除注释再删空行并规范化行尾空白字节数基线 `3959` / 头 `3959`（相等）；既有 `[NNN:LL]` 引文行保留 `14` 条未改。
   - `formal_math/Chan/Defs/Level/Canonical.lean`：仅剥除注释字节数基线 `2878` / 头 `2878`（相等）；剥除注释再删空行并规范化行尾空白字节数基线 `2851` / 头 `2851`（相等）；既有 `[NNN:LL]` 引文行保留 `9` 条未改。
   - `formal_math/statement-lock.json`：零差分。
   - `formal_math/formalization.yaml`：46 条目仅 `B-3`、`B-19`、`B-20` 三条的 `history_revision` 首句改动（原始差分 6 行），`disposition`、`delivery_state`、`audit_status`、`target_audit_status` 四个状态字段与其余 43 条目未改；35 条非空 `history_revision` 与 `formal_math/HISTORY.md` 去掉反引号与加粗后在基线 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4` 与提交 `479b57481a69ea784588d961b18328f45a7d0bcf` 上逐条一致（`35/35`）；`380/380` 条 YAML 博文引文匹配 `docs/chanlun/text/blog/`。
   - 新写与改动文字中零破折号。
2. **Lean 名称 `#check` 与反例检查**（`scripts/run_lean_checks.sh`，Lean 4.36.0，基于提交 `479b57481a69ea784588d961b18328f45a7d0bcf` 七步构建产物）：
   - `scripts/check_refs.lean`：退出码 `0`（输出 `146` 行，核验 `39` 个全限定声明名与 `7` 项简称及投影，0 失败）。
   - `scripts/counterexamples.lean`：退出码 `0`（输出 `0` 行，0 错误、0 告警，核验上列 `7` 条定理：`ce1_revisionCount_bare`、`ok1_revisionCount_measure`、`ce2_isGlobalCanonical_constTrue`、`ce3_forceWeaker_modes_separate`、`ce4_trendWindowOfDecomp_direct`、`ce5a_nested_skips_equal_nonzero`、`ce5b_strict_nonzero_depth`）。
3. **DevSkim**（`scripts/run_devskim.sh`，缓存镜像 `devskim-scanner:1.0.90`，工具版本 `1.0.90+fb2d676ce4`，运行头 `479b57481a69ea784588d961b18328f45a7d0bcf`）：
   - 扫描、误报校验与基线门退出码 `0`；SARIF 发现 `0`，经审误报剔除 `0`、剩余 `0`，相对 `.github/devskim-baseline.json` 零新增；未改动 `.github/devskim-reviewed-1488.json`。
4. **七步闸门**（`scripts/run_gates.sh`，`formal_math/verification/runner/run.py`，角色 `decl`，基线 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4`，运行头 `479b57481a69ea784588d961b18328f45a7d0bcf`，Orb 独占 ext4 卷 `/var/tmp/fm-pre-2296-wording-volume/packages`）：
   - 总退出码 `0`，结果 `FM RESULT GREEN 七步全绿`。
   - 第 1 步 `precheck`：GREEN `0.6s`（`role=decl`）。
   - 第 2 步 `fetch`：GREEN `1.4s`（受信 840 个文件，127 个模块，9 个依赖缓存，核验 1519 棵 Git 树）。
   - 第 3 步 `auditor`：GREEN `4.9s`（`sha256=f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369`）。
   - 第 4 步 `headers`：GREEN `0.1s`（127 个文件头）。
   - 第 5 步 `shape`：GREEN `129.6s`（127 个文件分 33 组，5195 条命令，122 个派生目标类节点，3426 个模块传递闭包，1762 个外部模块通过只读缓存核验）。
   - 第 6 步 `build`：GREEN `91.1s`（3798 作业，127 个模块产物合乎形状表）。
   - 第 7 步 `env`：GREEN `6.2s`（127 个模块，3564 条锁行，声明锁零差分）。

## 四、未做事项

- 未修改任何受锁声明的陈述或定义体，未修改 `formal_math/statement-lock.json`。
- 未修改上述五处之外的其他文档串、台账条目及四个状态字段（`disposition`、`delivery_state`、`audit_status`、`target_audit_status`）。
- 未修改 `.github/devskim-reviewed-1488.json` 与分支保护规则。
- 依赖从只读缓存复制到本次独占卷；未向原缓存写入，未修改 Mac 主检出或旧目录。
- 未在 macOS 本机运行 `cargo` 或 `rustc`。
- 上述七步与 DevSkim 读数来自作者本地运行；本提交的托管结果见 GitHub Checks，非作者裁定见独立核验记录。

## 五、第一轮核验与返修（主控 Claude Fable 5.2 补记）

- 第一轮非作者核验（`gpt-6.2-astra`）的对象：头 `479b57481a69ea784588d961b18328f45a7d0bcf`，基线 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4`，`patch_id` `10c336947e4a63333055bd22b0292158a497fc6f`。裁定 `BLOCK`，阻塞项六处，备注三条。记录：分支 `wip/fm-pre-research-mirror` 提交 `4820f4faa964a82fc05200147f4d14883d15c4f6` 的 `pre-research/fm-pre-verify-2595-r1/核验.md`。
- 返修提交 `1769b75b1d042ac740fbb2719f171053a1a0b338`（主控所作，改 4 个文件，9 行增、9 行删，只改文档串与台账文字）。返修后的文字如下，取自提交 `f12173c5a9f0aa27ffb5ec7b0b103cffc6950402`：
  1. `formal_math/Chan/Defs/Path/History.lean` 第 89 行（阻塞项 1）：
     ```lean
     /-- `rewritten` 记录修订次数，`deepest` 记录最深修订层。调用方提供无重复键，并负责同一键在延拓前后指向同一对象；`Chan.Defs.Path.RevisionCount.measure` 逐键比较旧值与新值，旧值存在且变更或撤销时计一次，新增不计。计数为零时其结果的 `deepest = none`；裸结构不强制这一关系。
     ```
  2. `formal_math/Chan/Defs/Level/Canonical.lean` 第 71 至 72 行（阻塞项 2）：
     ```lean
     /-- 本谓词要求塔合法，且不存在被 `pref` 判为比它更优的合法塔。它接收本输入上的二元关系，不要求提供偏好族或法则证明；
     传入恒真关系时，对任意塔都不成立。需要由类型要求偏好族 `onBase` 随附 `Chan.Defs.Level.GlobalPrefLaws onBase` 的证明时，使用 `Chan.Defs.Level.IsGlobalCanonicalBy`。
     ```
  3. 台账 B-19（阻塞项 3；`formal_math/formalization.yaml` 与 `formal_math/HISTORY.md` 同句）：第二节第 4 小节「改后」的整句换成：
     ```text
     Chan.Defs.Dynamics.DivGeometry.trendWindowOfDecomp? 接收分解、前后两个中枢和离开跨度；这些输入全部固定后，或者取不到窗，或者返回一个确定的窗，不检验分解是否来自规范塔。Chan.Defs.Dynamics.DivGeometry.trendWindow? 与 Chan.Defs.Dynamics.divJudge 调用此函数；按段号取窗见 Chan.Defs.Dynamics.ForceWindow.ofDecomp?。力度配方与取窗分开，MACD 柱面积的计算另见 Chan.Proxy.posSum、Chan.Proxy.negSum。
     ```
  4. 台账 B-3（备注 1；两份同句）：第二节第 3 小节「改后」里自「两种模式，主线 Chan/Defs/Dynamics/Divergence.lean 中的」起到「主线不将其中一种固定为全局结论。」止的一段换成：
     ```text
     两种模式；背驰判定由调用方显式选择 Chan.Defs.Dynamics.ForceCompareMode，例如 Chan.Defs.Dynamics.divJudge 与 Chan.Defs.Dynamics.TrendDiv 均传递该参数。
     ```
  5. 台账 B-20（备注 2；两份同句）：第二节第 5 小节「改后」里的「在相应层深于当下或截断前缀的分解中满足」换成「在相应层深于当下或取到该项右端（含）的前缀 h.take (s.last + 1) 的分解中满足」；「存在性与强全称“每层必背驰”的陈述」换成「原文的存在性读法与项目另列的加强全称命题“每层必背驰”的陈述」。
- 本正文的订正：第二节第 5 小节对 `ce5b_strict_nonzero_depth` 的说明（阻塞项 4）、第四节两条（阻塞项 5、6）、五处「本工作目录」改为作者材料在镜像分支上的固定位置（备注 3）。
- 追平：主干在作者提交之后前进一个提交到 `ee083f94e12b6bcba2e8b906810f1495d1c0f33d`，改 8 个路径，都在 `rust/src/` 下。主控以合并提交 `f12173c5a9f0aa27ffb5ec7b0b103cffc6950402`（父提交 `1769b75b1d042ac740fbb2719f171053a1a0b338` 与 `ee083f94e12b6bcba2e8b906810f1495d1c0f33d`）追平，无冲突。`git diff ee083f94e12b6bcba2e8b906810f1495d1c0f33d f12173c5a9f0aa27ffb5ec7b0b103cffc6950402 | git patch-id --stable`：`df389325198f1dd1f6f6d68b0c251cd6a352038e`；该差分是 4 个文件，9 行增、8 行删。
- 提交 `f12173c5a9f0aa27ffb5ec7b0b103cffc6950402` 上，`formal_math/formalization.yaml` 的 35 条非空 `history_revision` 与 `formal_math/HISTORY.md` 去掉反引号与加粗后逐条一致（主控在 SafeCode VPS 上用脚本核得 35 条、0 条不一致）。该提交的七步闸门、名称解析与 DevSkim 由第二轮非作者核验运行。

作者模型：gemini-4-neon。

