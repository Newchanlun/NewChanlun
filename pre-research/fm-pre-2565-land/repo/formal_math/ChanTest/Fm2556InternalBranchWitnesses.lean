module

public import Chan.Defs.Dynamics.Divergence
public import Chan.Proofs.RealEndpoints
public import Chan.Proofs.DivergenceLimitsExtremeRef
public import Chan.Proofs.DivergenceLimitsInternalBranch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# #2556 第 2 处（及第 1 处真实趋势窗与耦合）见证模块

本模块收录研究稿 `Part2InternalBranch.lean` 的 3 条分歧见证，以及独审补证 `AuditWindows.lean`
中的实验定义 `confirmedWholeEntry`（B6）与 4 条合法帧见证：
- `P25.realTrendSeparation`（第 1 处：经主干 `Chan.Defs.Dynamics.DivGeometry.trendWindow?`
  取出的真实趋势窗上的 C1 与 C2 分离）；
- `P25.multiConnection`（第 2 处：两枢之间存在三段连接时，取末段与取整段的窗口与力度分歧）；
- `P25.wholeEntryInternal`（第 2 处：实验定义 `confirmedWholeEntry` 取整段连接返回内部反转）；
- `P21.entryRefChanges`（第 1、2 处耦合：固定 B4 后同一入枢窗在 C1 下通过而在 C2、C3、C4 下不通过）。

## 口径说明（以 #2556 结论为准）

1. 所有 `DivFrame` 与 `StageLedger` 均通过类型检查（所用 `ruleW` 的 `rank` 常给 `some 0`），
   是显式构造的合法分解模型，未由主干规范塔自动生成，不是博文行情复现。
2. 主干现行 `Chan.Defs.Dynamics.DivGeometry.confirmedCase?` 保持不变，第 2 处登记为未决。
   `confirmedCase?` 同时读取前缀 `h` 与延拓 `h ++ tail`，按分支先后次序返回标签；
   B4 与实验定义 `confirmedWholeEntry` 均为未落地的候选/实验写法，现有证据不构成修改主干现行定义的依据，亦未选定单一改法。
-/

@[expose] public section

namespace ChanTest.Fm2556InternalBranchWitnesses

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
open Chan.Proofs.RealEndpoints
open Chan.Proofs.DivergenceLimitsExtremeRef
open Chan.Proofs.DivergenceLimitsInternalBranch

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

/-- 见证构造用块规则（`rank` 常返回 `some 0`，`confirmed` 常返回 `true`）。 -/
def ruleW : BlockRule.{0} where
  rank := fun _ _ _ _ _ => some 0
  confirmed := fun _ _ _ _ _ => true

/-- 构造有理数段 `Chan.Defs.Alt.Seg ℚ` 的局部辅助函数。 -/
def mkSeg2 (d : Dir) (lo hi en ex : ℚ) (f l : Nat)
    (hle : lo ≤ hi) (hfl : f ≤ l) (hen : lo ≤ en ∧ en ≤ hi) (hex : lo ≤ ex ∧ ex ≤ hi) : Seg ℚ :=
  Seg.ofBounds d ⟨lo, hi, hle⟩ ⟨f, l, hfl⟩ en ex hen hex

/-! ### 研究稿第 2 处分歧见证（B1/B2/B3/B4/B5） -/

/-- 单段连接场景前缀（长度 9）：前枢核 `[0, 3]`，连接段 `3 -> 20`（幅 17），
末枢核 `[16, 19]`，当下待定离开段 `16 -> 25`（幅 9）。 -/
def hEntryPre : List ℚ := [0, 3, 0, 3, 20, 15, 19, 16, 25]

/-- 延拓 1（追加 `[10]`）：末枢内部反向离开核 `[16, 19]`。 -/
def hEntryExt1 : List ℚ := [0, 3, 0, 3, 20, 15, 19, 16, 25, 10]

/-- 延拓 2（追加 `[10, 14]`）：反向离开后接不触核回试 `10 -> 14`。 -/
def hEntryExt2 : List ℚ := [0, 3, 0, 3, 20, 15, 19, 16, 25, 10, 14]

/-- 单段连接场景段 0：`0 -> 3`。 -/
def eS0 : Seg ℚ := mkSeg2 .up   0  3  0  3  0 1 (by decide) (by decide) (by decide) (by decide)
/-- 单段连接场景段 1：`3 -> 0`。 -/
def eS1 : Seg ℚ := mkSeg2 .down 0  3  3  0  1 2 (by decide) (by decide) (by decide) (by decide)
/-- 单段连接场景段 2：`0 -> 3`。 -/
def eS2 : Seg ℚ := mkSeg2 .up   0  3  0  3  2 3 (by decide) (by decide) (by decide) (by decide)
/-- 单段连接场景段 3（连接段）：`3 -> 20`。 -/
def eS3 : Seg ℚ := mkSeg2 .up   3  20 3  20 3 4 (by decide) (by decide) (by decide) (by decide)
/-- 单段连接场景段 4：`20 -> 15`。 -/
def eS4 : Seg ℚ := mkSeg2 .down 15 20 20 15 4 5 (by decide) (by decide) (by decide) (by decide)
/-- 单段连接场景段 5：`15 -> 19`。 -/
def eS5 : Seg ℚ := mkSeg2 .up   15 19 15 19 5 6 (by decide) (by decide) (by decide) (by decide)
/-- 单段连接场景段 6：`19 -> 16`。 -/
def eS6 : Seg ℚ := mkSeg2 .down 16 19 19 16 6 7 (by decide) (by decide) (by decide) (by decide)
/-- 单段连接场景段 7：`16 -> 25`。 -/
def eS7 : Seg ℚ := mkSeg2 .up   16 25 16 25 7 8 (by decide) (by decide) (by decide) (by decide)
/-- 单段连接场景段 8：`25 -> 10`。 -/
def eS8 : Seg ℚ := mkSeg2 .down 10 25 25 10 8 9 (by decide) (by decide) (by decide) (by decide)
/-- 单段连接场景段 9：`10 -> 14`。 -/
def eS9 : Seg ℚ := mkSeg2 .up   10 14 10 14 9 10 (by decide) (by decide) (by decide) (by decide)

/-- 单段连接场景前枢，核 `[0, 3]`。 -/
def ePrev : Center ℚ := ⟨0, eS0, eS1, eS2, [], by decide, by simp⟩
/-- 单段连接场景末枢（前缀状态），核 `[16, 19]`。 -/
def eZ    : Center ℚ := ⟨4, eS4, eS5, eS6, [], by decide, by simp⟩
/-- 单段连接场景末枢（延拓延伸状态）。 -/
def eZE   : Center ℚ := ⟨4, eS4, eS5, eS6, [eS7, eS8], by decide, by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide⟩

/-- 单段连接场景前缀段表。 -/
def ePreSteps : List (Seg ℚ) := [eS0, eS1, eS2, eS3, eS4, eS5, eS6]
/-- 单段连接场景延拓 1 段表。 -/
def eExt1Steps : List (Seg ℚ) := [eS0, eS1, eS2, eS3, eS4, eS5, eS6, eS7, eS8]
/-- 单段连接场景延拓 2 段表。 -/
def eExt2Steps : List (Seg ℚ) := [eS0, eS1, eS2, eS3, eS4, eS5, eS6, eS7, eS8, eS9]

/-- 单段连接场景前缀分解。 -/
def ePreStage : Decomposition ℚ where
  depth := 0
  rule := ruleW
  steps := ePreSteps
  marks := [0]
  closingDir? := fun i => ePreSteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg ePreSteps[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := [ePrev, eZ]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl <;> decide
    accounts := by simp
    origin := 0
    originBounded := by decide
  }

/-- 单段连接场景前缀合法帧。 -/
def ePreFrame : DivFrame ruleW 0 hEntryPre where
  stage := ePreStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 7 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 7
  boundary := by
    intro j hj
    obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl (by decide)⟩

/-- 单段连接场景延拓 1 完成块证书。 -/
def eFin1 : Finished eExt1Steps where
  first := 0
  stop := 9
  bounded := by decide
  centers := [ePrev, eZE]
  inside := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i _ _ hi seed
    change i + 3 ≤ 9 at hi
    have hh : i ≤ 6 := by omega
    interval_cases i <;> revert seed <;> decide +kernel

/-- 单段连接场景延拓 1 分解。 -/
def eExt1Stage : Decomposition ℚ where
  depth := 0
  rule := ruleW
  steps := eExt1Steps
  marks := [0, 9]
  closingDir? := fun i => eExt1Steps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg eExt1Steps[i.val]
    legal := by intro _ _; rfl
    completed := [eFin1]
    aligned := rfl
    centers := [ePrev, eZE]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
    accounts := by
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      rfl
    origin := 0
    originBounded := by decide
  }

/-- 单段连接场景延拓 1 合法帧。 -/
def eExt1Frame : DivFrame ruleW 0 hEntryExt1 where
  stage := eExt1Stage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 9 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; cases hj

/-- 单段连接场景延拓 2 完成块证书。 -/
def eFin2 : Finished eExt2Steps where
  first := 0
  stop := 10
  bounded := by decide
  centers := [ePrev, eZE]
  inside := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i _ _ hi seed
    change i + 3 ≤ 10 at hi
    have hh : i ≤ 7 := by omega
    interval_cases i <;> revert seed <;> decide +kernel

/-- 单段连接场景延拓 2 分解。 -/
def eExt2Stage : Decomposition ℚ where
  depth := 0
  rule := ruleW
  steps := eExt2Steps
  marks := [0, 10]
  closingDir? := fun i => eExt2Steps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg eExt2Steps[i.val]
    legal := by intro _ _; rfl
    completed := [eFin2]
    aligned := rfl
    centers := [ePrev, eZE]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
    accounts := by
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      rfl
    origin := 0
    originBounded := by decide
  }

/-- 单段连接场景延拓 2 合法帧。 -/
def eExt2Frame : DivFrame ruleW 0 hEntryExt2 where
  stage := eExt2Stage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 10 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; cases hj

/-- 单段连接场景分析器。 -/
def analyseEntry : DivAnalysis ruleW := fun k h =>
  if hk : k = 0 then
    if h1 : h = hEntryPre then some (hk ▸ h1 ▸ ePreFrame)
    else if h2 : h = hEntryExt1 then some (hk ▸ h2 ▸ eExt1Frame)
    else if h3 : h = hEntryExt2 then some (hk ▸ h3 ▸ eExt2Frame)
    else none
  else none

/-- 入枢窗指定力度规格（前段 `[3, 4]` 幅 17，后段 `[7, 8]` 幅 9）。 -/
def entrySpec : ForceSpec :=
  ⟨⟨⟨3, 4, by decide⟩, ⟨7, 8, by decide⟩, none, by decide⟩,
   ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

/-- 分歧见证 1（延拓 `[10]`，无反向三卖回试）：
在单段连接合法帧上，B4（`.prevStop`）打开入枢窗并返回 `some .internalReversal`，
其余四档（B1/B2/B3/B5）均返回 `none`。 -/
theorem wit_b4_entry_internal_b1235_none :
    sameScope ePreStage ePrev.stop hEntryPre.length = [eZ] ∧
    (consolWindowPair ePreFrame ePrev.stop .up).1.isSome = true ∧
    (consolWindowPair ePreFrame ePrev.stop .up).2 = none ∧
    (consolWindowPair ePreFrame eZ.start .up) = (none, none) ∧
    confirmedCaseWith .prevStop   ruleW analyseEntry 0 0 hEntryPre [10] .up entrySpec .strict = some .internalReversal ∧
    confirmedCaseWith .zStart     ruleW analyseEntry 0 0 hEntryPre [10] .up entrySpec .strict = none ∧
    confirmedCaseWith .trendSince ruleW analyseEntry 0 0 hEntryPre [10] .up entrySpec .strict = none ∧
    confirmedCaseWith .prevStart  ruleW analyseEntry 0 0 hEntryPre [10] .up entrySpec .strict = none ∧
    confirmedCaseWith .repeatOnly ruleW analyseEntry 0 0 hEntryPre [10] .up entrySpec .strict = none := by
  decide +kernel

/-- 分歧见证 2（延拓 `[10, 14]`，同时存在反向三卖回试）：
同一延拓上存在反向第三类事件；按不同第二支写法与固定分支次序，B4 返回 `some .internalReversal`，
其余四档（B1/B2/B3/B5）返回 `some .reverseThird`。原文未规定该重叠情形的标签优先次序。 -/
theorem wit_b4_internal_vs_b1235_reverseThird :
    confirmedCaseWith .prevStop   ruleW analyseEntry 0 0 hEntryPre [10, 14] .up entrySpec .strict = some .internalReversal ∧
    confirmedCaseWith .zStart     ruleW analyseEntry 0 0 hEntryPre [10, 14] .up entrySpec .strict = some .reverseThird ∧
    confirmedCaseWith .trendSince ruleW analyseEntry 0 0 hEntryPre [10, 14] .up entrySpec .strict = some .reverseThird ∧
    confirmedCaseWith .prevStart  ruleW analyseEntry 0 0 hEntryPre [10, 14] .up entrySpec .strict = some .reverseThird ∧
    confirmedCaseWith .repeatOnly ruleW analyseEntry 0 0 hEntryPre [10, 14] .up entrySpec .strict = some .reverseThird := by
  decide +kernel

/-- 再离窗正例前缀。 -/
def hRepPre : List ℚ := [0, 3, 0, 3, 16, 20, 14, 24, 16, 25]
/-- 再离窗正例延拓。 -/
def hRepExt : List ℚ := [0, 3, 0, 3, 16, 20, 14, 24, 16, 25, 12]

/-- 再离窗正例段 0。 -/
def rS0 : Seg ℚ := mkSeg2 .up   0  3  0  3  0 1 (by decide) (by decide) (by decide) (by decide)
/-- 再离窗正例段 1。 -/
def rS1 : Seg ℚ := mkSeg2 .down 0  3  3  0  1 2 (by decide) (by decide) (by decide) (by decide)
/-- 再离窗正例段 2。 -/
def rS2 : Seg ℚ := mkSeg2 .up   0  3  0  3  2 3 (by decide) (by decide) (by decide) (by decide)
/-- 再离窗正例段 3。 -/
def rS3 : Seg ℚ := mkSeg2 .up   3  16 3  16 3 4 (by decide) (by decide) (by decide) (by decide)
/-- 再离窗正例段 4。 -/
def rS4 : Seg ℚ := mkSeg2 .up   16 20 16 20 4 5 (by decide) (by decide) (by decide) (by decide)
/-- 再离窗正例段 5。 -/
def rS5 : Seg ℚ := mkSeg2 .down 14 20 20 14 5 6 (by decide) (by decide) (by decide) (by decide)
/-- 再离窗正例段 6。 -/
def rS6 : Seg ℚ := mkSeg2 .up   14 24 14 24 6 7 (by decide) (by decide) (by decide) (by decide)
/-- 再离窗正例段 7。 -/
def rS7 : Seg ℚ := mkSeg2 .down 16 24 24 16 7 8 (by decide) (by decide) (by decide) (by decide)
/-- 再离窗正例段 8。 -/
def rS8 : Seg ℚ := mkSeg2 .up   16 25 16 25 8 9 (by decide) (by decide) (by decide) (by decide)
/-- 再离窗正例段 9。 -/
def rS9 : Seg ℚ := mkSeg2 .down 12 25 25 12 9 10 (by decide) (by decide) (by decide) (by decide)

/-- 再离窗正例前枢。 -/
def rPrev : Center ℚ := ⟨0, rS0, rS1, rS2, [], by decide, by simp⟩
/-- 再离窗正例末枢（前缀）。 -/
def rZ    : Center ℚ := ⟨4, rS4, rS5, rS6, [], by decide, by simp⟩
/-- 再离窗正例末枢（延拓延伸）。 -/
def rZE   : Center ℚ := ⟨4, rS4, rS5, rS6, [rS7, rS8, rS9], by decide, by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> decide⟩

/-- 再离窗正例前缀段表。 -/
def rPreSteps : List (Seg ℚ) := [rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7]
/-- 再离窗正例延拓段表。 -/
def rExtSteps : List (Seg ℚ) := [rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9]

/-- 再离窗正例前缀分解。 -/
def rPreStage : Decomposition ℚ where
  depth := 0
  rule := ruleW
  steps := rPreSteps
  marks := [0]
  closingDir? := fun i => rPreSteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg rPreSteps[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := [rPrev, rZ]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl <;> decide
    accounts := by simp
    origin := 0
    originBounded := by decide
  }

/-- 再离窗正例前缀合法帧。 -/
def rPreFrame : DivFrame ruleW 0 hRepPre where
  stage := rPreStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 8 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 8
  boundary := by
    intro j hj
    obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl (by decide)⟩

/-- 再离窗正例完成块证书。 -/
def rFin : Finished rExtSteps where
  first := 0
  stop := 10
  bounded := by decide
  centers := [rPrev, rZE]
  inside := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i _ _ hi seed
    change i + 3 ≤ 10 at hi
    have hh : i ≤ 7 := by omega
    interval_cases i <;> revert seed <;> decide +kernel

/-- 再离窗正例延拓分解。 -/
def rExtStage : Decomposition ℚ where
  depth := 0
  rule := ruleW
  steps := rExtSteps
  marks := [0, 10]
  closingDir? := fun i => rExtSteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg rExtSteps[i.val]
    legal := by intro _ _; rfl
    completed := [rFin]
    aligned := rfl
    centers := [rPrev, rZE]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
    accounts := by
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      rfl
    origin := 0
    originBounded := by decide
  }

/-- 再离窗正例延拓合法帧。 -/
def rExtFrame : DivFrame ruleW 0 hRepExt where
  stage := rExtStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 10 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; cases hj

/-- 再离窗正例分析器。 -/
def analyseRep : DivAnalysis ruleW := fun k h =>
  if hk : k = 0 then
    if h1 : h = hRepPre then some (hk ▸ h1 ▸ rPreFrame)
    else if h2 : h = hRepExt then some (hk ▸ h2 ▸ rExtFrame)
    else none
  else none

/-- 再离窗指定力度规格（前段 `[6, 7]`，后段 `[8, 9]`）。 -/
def repSpec : ForceSpec :=
  ⟨⟨⟨6, 7, by decide⟩, ⟨8, 9, by decide⟩, none, by decide⟩,
   ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

/-- 分歧见证 3（再离窗正例）：B1、B4、B5 均经再离窗返回 `some .internalReversal`，
而 B2、B3 返回 `none`。 -/
theorem wit_repeat_b145_internal_b23_none :
    confirmedCaseWith .zStart     ruleW analyseRep 0 0 hRepPre [12] .up repSpec .strict = some .internalReversal ∧
    confirmedCaseWith .prevStop   ruleW analyseRep 0 0 hRepPre [12] .up repSpec .strict = some .internalReversal ∧
    confirmedCaseWith .repeatOnly ruleW analyseRep 0 0 hRepPre [12] .up repSpec .strict = some .internalReversal ∧
    confirmedCaseWith .trendSince ruleW analyseRep 0 0 hRepPre [12] .up repSpec .strict = none ∧
    confirmedCaseWith .prevStart  ruleW analyseRep 0 0 hRepPre [12] .up repSpec .strict = none := by
  decide +kernel

/-! ### 独审补证：实验定义 `confirmedWholeEntry`（B6）、真实趋势窗分离与多段连接/参照集耦合 -/

/-- #2556 独审用于区分「多段连接取末段 vs 取整段」含义的实验定义（B6，来源 `AuditWindows.lean`），
未落地为主干定义，亦非推荐替换。
主干现行的是 `Chan.Defs.Dynamics.DivGeometry.confirmedCase?`（与 `confirmedCaseWith .zStart`
逐定义相等，见 `Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith_zStart_eq`）。
本实验定义保留入枢几何守卫，在取得 B4 入枢窗后把进入段替换为 `trendWindowOfDecomp?` 合并的整段连接。 -/
def confirmedWholeEntry
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) : Option TrendEndCase := do
  let some f := analyse depth h | none
  let some g := analyse depth (h ++ tail) | none
  let zs := sameScope f.stage since h.length
  guard (trendSide side zs && !tail.isEmpty)
  let z ← zs.getLast?
  let z' ← g.stage.ledger.centers.find? fun v =>
    decide (v.start = z.start ∧ v.a = z.a ∧ v.b = z.b ∧ v.c = z.c)
  let kind := match side with | .up => TrendKind.uptrend | .down => TrendKind.downtrend
  let finished ← g.stage.ledger.completed.find? fun b =>
    decide (b.first = since ∧ classifyTrend b = some kind ∧ b.centers.getLast? = some z')
  let endZ ← lastRaw? z'
  let w := spec.window.later
  if endZ ≤ w.first && g.stage.steps[finished.stop-1]?.any (fun s => s.source.last == w.last) &&
      TrendDiv rule analyse depth since h side spec mode &&
      DivConfirmed rule analyse depth since h tail side spec mode then return .divergentExit
  let opposite := side.flip
  let internalDiv := match zs.reverse with
    | _ :: prev :: _ =>
      let (entry, depart) := consolWindowPair f prev.stop side
      let merged := entry.bind fun ew => trendWindowOfDecomp? f.stage prev z ew.later
      (merged.toList ++ depart.toList).any (passes mode spec h side)
    | _ => false
  if w.last ≤ endZ && internalDiv &&
      [z'.stop - 1, z'.stop].any (fun i =>
        g.stage.steps[i]?.any fun s => h.length ≤ s.source.last &&
          leaveAt g.stage z' opposite i) then return .internalReversal
  let i ← z'.departureIndex? opposite g.stage.steps
  let retest ← g.stage.steps[i+1]?
  guard (h.length ≤ retest.source.last)
  return .reverseThird

namespace P25

/-- 三段连接合法帧前缀（末价 25）：两枢之间三段连接 `3 -> 8`、`15 -> 14`、`14 -> 20`（中间含跳空），
末枢内高 28，待定段 `16 -> 25`（幅 9）。 -/
def hEntryPre : List ℚ := [0, 3, 0, 3, 8, 15, 14, 20, 15, 28, 16, 25]
/-- 三段连接合法帧延拓（追加 `[10]`）。 -/
def hEntryExt1 : List ℚ := [0, 3, 0, 3, 8, 15, 14, 20, 15, 28, 16, 25, 10]

/-- 段 0：`0 -> 3`。 -/
def s0 : Seg ℚ := mkSeg2 .up 0 3 0 3 0 1 (by decide) (by decide) (by decide) (by decide)
/-- 段 1：`3 -> 0`。 -/
def s1 : Seg ℚ := mkSeg2 .down 0 3 3 0 1 2 (by decide) (by decide) (by decide) (by decide)
/-- 段 2：`0 -> 3`。 -/
def s2 : Seg ℚ := mkSeg2 .up 0 3 0 3 2 3 (by decide) (by decide) (by decide) (by decide)
/-- 段 3（连接首段）：`3 -> 8`。 -/
def s3 : Seg ℚ := mkSeg2 .up 3 8 3 8 3 4 (by decide) (by decide) (by decide) (by decide)
/-- 段 4（连接中段，跳空后回落）：`15 -> 14`。 -/
def s4 : Seg ℚ := mkSeg2 .down 14 15 15 14 5 6 (by decide) (by decide) (by decide) (by decide)
/-- 段 5（连接末段）：`14 -> 20`。 -/
def s5 : Seg ℚ := mkSeg2 .up 14 20 14 20 6 7 (by decide) (by decide) (by decide) (by decide)
/-- 段 6：`20 -> 15`。 -/
def s6 : Seg ℚ := mkSeg2 .down 15 20 20 15 7 8 (by decide) (by decide) (by decide) (by decide)
/-- 段 7：`15 -> 28`。 -/
def s7 : Seg ℚ := mkSeg2 .up 15 28 15 28 8 9 (by decide) (by decide) (by decide) (by decide)
/-- 段 8：`28 -> 16`。 -/
def s8 : Seg ℚ := mkSeg2 .down 16 28 28 16 9 10 (by decide) (by decide) (by decide) (by decide)
/-- 段 9：`16 -> 25`。 -/
def s9 : Seg ℚ := mkSeg2 .up 16 25 16 25 10 11 (by decide) (by decide) (by decide) (by decide)
/-- 段 10：`25 -> 10`。 -/
def s10 : Seg ℚ := mkSeg2 .down 10 25 25 10 11 12 (by decide) (by decide) (by decide) (by decide)

/-- 前枢 `ePrev`。 -/
def ePrev : Center ℚ := ⟨0, s0, s1, s2, [], by decide, by simp⟩
/-- 末枢 `eZ`（前缀）。 -/
def eZ    : Center ℚ := ⟨6, s6, s7, s8, [], by decide, by simp⟩
/-- 末枢 `eZE`（延拓延伸）。 -/
def eZE   : Center ℚ := ⟨6, s6, s7, s8, [s9, s10], by decide, by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide⟩

/-- 前缀段表。 -/
def ePreSteps : List (Seg ℚ) := [s0, s1, s2, s3, s4, s5, s6, s7, s8]
/-- 延拓段表。 -/
def eExt1Steps : List (Seg ℚ) := [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]

/-- 前缀分解。 -/
def ePreStage : Decomposition ℚ where
  depth := 0
  rule := ruleW
  steps := ePreSteps
  marks := [0]
  closingDir? := fun i => ePreSteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg ePreSteps[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := [ePrev, eZ]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl <;> decide
    accounts := by simp
    origin := 0
    originBounded := by decide
  }

/-- 前缀合法帧。 -/
def ePreFrame : DivFrame ruleW 0 hEntryPre where
  stage := ePreStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 9 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 10
  boundary := by
    intro j hj
    obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl (by decide)⟩

/-- 延拓完成块证书。 -/
def eFin1 : Finished eExt1Steps where
  first := 0
  stop := 11
  bounded := by decide
  centers := [ePrev, eZE]
  inside := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i _ _ hi seed
    change i + 3 ≤ 11 at hi
    have hh : i ≤ 8 := by omega
    interval_cases i <;> revert seed <;> decide +kernel

/-- 延拓分解。 -/
def eExt1Stage : Decomposition ℚ where
  depth := 0
  rule := ruleW
  steps := eExt1Steps
  marks := [0, 11]
  closingDir? := fun i => eExt1Steps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg eExt1Steps[i.val]
    legal := by intro _ _; rfl
    completed := [eFin1]
    aligned := rfl
    centers := [ePrev, eZE]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
    accounts := by
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      rfl
    origin := 0
    originBounded := by decide
  }

/-- 延拓合法帧。 -/
def eExt1Frame : DivFrame ruleW 0 hEntryExt1 where
  stage := eExt1Stage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 11 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; cases hj

/-- 三段连接场景分析器。 -/
def ana : DivAnalysis ruleW := fun k h =>
  if hk : k = 0 then
    if h1 : h = hEntryPre then some (hk ▸ h1 ▸ ePreFrame)
    else if h2 : h = hEntryExt1 then some (hk ▸ h2 ▸ eExt1Frame) else none
  else none

/-- 按指定前段跨度构造严格端点差力度规格。 -/
def spec (a : Span) (ha : a.last ≤ 10) : ForceSpec :=
  ⟨⟨a, ⟨10, 11, by decide⟩, none, ha⟩, ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

/-- 整段连接规格（`[3, 7]`，幅 17）。 -/
def entire : ForceSpec := spec ⟨3, 7, by decide⟩ (by decide)
/-- 末段连接规格（`[6, 7]`，幅 6）。 -/
def single : ForceSpec := spec ⟨6, 7, by decide⟩ (by decide)

/-- 独审补证（第 1 处真实趋势窗分离，来源 `AuditWindows.lean`）：
在合法 `DivFrame` 上经主干 `Chan.Defs.Dynamics.DivGeometry.trendWindow?` 取出的趋势窗
（未由规范塔自动生成）上，三段连接全跨度 `[3, 7]` 高 20、末枢内高 28、后段 `[10, 11]` 收 25，
同一通过结构与力度门的窗上 C1 的 `passesWith` 为真而 C2 为假。 -/
theorem realTrendSeparation :
    (trendWindow? ePreFrame 0 .up).any (fun w =>
      w.earlier == entire.window.earlier && w.later == entire.window.later &&
      passesWith .earlierOnly 0 .strict entire hEntryPre .up w &&
      !passesWith .betweenSegments 0 .strict entire hEntryPre .up w) = true := by
  decide +kernel

/-- 独审补证（第 2 处三段连接窗分离，来源 `AuditWindows.lean`）：
两枢之间存在三段连接时，B4 入枢窗取紧邻末枢的末段 `14 -> 20`（幅 6 小于后段幅 9），
`passes` 为假且无论传 `single` 还是 `entire` 规格 B4 均返回 `none`；
而经 `trendWindowOfDecomp?` 合并整段连接 `3 -> 20`（幅 17 大于 9）时 `passes` 为真。 -/
theorem multiConnection :
    (consolWindowPair ePreFrame ePrev.stop .up).1.any (fun w =>
      w.earlier == single.window.earlier && !passes .strict single hEntryPre .up w &&
      (trendWindowOfDecomp? ePreStage ePrev eZ w.later).any
       (fun whole => passes .strict entire hEntryPre .up whole)) = true ∧
    confirmedCaseWith .prevStop ruleW ana 0 0 hEntryPre [10] .up single .strict = none ∧
    confirmedCaseWith .prevStop ruleW ana 0 0 hEntryPre [10] .up entire .strict = none := by
  decide +kernel

/-- 独审补证（第 2 处整段连接返回内部反转，来源 `AuditWindows.lean`）：
保持其余分类守卫不变，在已取到的入枢窗上将进入段替换为整段连接的实验定义 `confirmedWholeEntry`
在三段连接例上返回 `some .internalReversal`，与 `multiConnection` 中 B4 返回 `none` 相反。 -/
theorem wholeEntryInternal :
    confirmedWholeEntry ruleW ana 0 0 hEntryPre [10] .up entire .strict = some .internalReversal := by
  decide +kernel

end P25

namespace P21

/-- 三段连接耦合场景前缀（末价改为 21，末枢内仍高 28）。 -/
def hEntryPre : List ℚ := [0, 3, 0, 3, 8, 15, 14, 20, 15, 28, 16, 21]
/-- 三段连接耦合场景延拓（追加 `[10]`）。 -/
def hEntryExt1 : List ℚ := [0, 3, 0, 3, 8, 15, 14, 20, 15, 28, 16, 21, 10]

/-- 段 0。 -/
def s0 : Seg ℚ := mkSeg2 .up 0 3 0 3 0 1 (by decide) (by decide) (by decide) (by decide)
/-- 段 1。 -/
def s1 : Seg ℚ := mkSeg2 .down 0 3 3 0 1 2 (by decide) (by decide) (by decide) (by decide)
/-- 段 2。 -/
def s2 : Seg ℚ := mkSeg2 .up 0 3 0 3 2 3 (by decide) (by decide) (by decide) (by decide)
/-- 段 3。 -/
def s3 : Seg ℚ := mkSeg2 .up 3 8 3 8 3 4 (by decide) (by decide) (by decide) (by decide)
/-- 段 4。 -/
def s4 : Seg ℚ := mkSeg2 .down 14 15 15 14 5 6 (by decide) (by decide) (by decide) (by decide)
/-- 段 5。 -/
def s5 : Seg ℚ := mkSeg2 .up 14 20 14 20 6 7 (by decide) (by decide) (by decide) (by decide)
/-- 段 6。 -/
def s6 : Seg ℚ := mkSeg2 .down 15 20 20 15 7 8 (by decide) (by decide) (by decide) (by decide)
/-- 段 7。 -/
def s7 : Seg ℚ := mkSeg2 .up 15 28 15 28 8 9 (by decide) (by decide) (by decide) (by decide)
/-- 段 8。 -/
def s8 : Seg ℚ := mkSeg2 .down 16 28 28 16 9 10 (by decide) (by decide) (by decide) (by decide)
/-- 段 9：`16 -> 21`（幅 5 小于末段连接 `14 -> 20` 的幅 6）。 -/
def s9 : Seg ℚ := mkSeg2 .up 16 21 16 21 10 11 (by decide) (by decide) (by decide) (by decide)
/-- 段 10：`21 -> 10`。 -/
def s10 : Seg ℚ := mkSeg2 .down 10 21 21 10 11 12 (by decide) (by decide) (by decide) (by decide)

/-- 前枢 `ePrev`。 -/
def ePrev : Center ℚ := ⟨0, s0, s1, s2, [], by decide, by simp⟩
/-- 末枢 `eZ`。 -/
def eZ    : Center ℚ := ⟨6, s6, s7, s8, [], by decide, by simp⟩
/-- 延拓延伸末枢 `eZE`。 -/
def eZE   : Center ℚ := ⟨6, s6, s7, s8, [s9, s10], by decide, by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide⟩

/-- 前缀段表。 -/
def ePreSteps : List (Seg ℚ) := [s0, s1, s2, s3, s4, s5, s6, s7, s8]
/-- 延拓段表。 -/
def eExt1Steps : List (Seg ℚ) := [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]

/-- 前缀分解。 -/
def ePreStage : Decomposition ℚ where
  depth := 0
  rule := ruleW
  steps := ePreSteps
  marks := [0]
  closingDir? := fun i => ePreSteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg ePreSteps[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := [ePrev, eZ]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl <;> decide
    accounts := by simp
    origin := 0
    originBounded := by decide
  }

/-- 前缀合法帧。 -/
def ePreFrame : DivFrame ruleW 0 hEntryPre where
  stage := ePreStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 9 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 10
  boundary := by
    intro j hj
    obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl (by decide)⟩

/-- 延拓完成块证书。 -/
def eFin1 : Finished eExt1Steps where
  first := 0
  stop := 11
  bounded := by decide
  centers := [ePrev, eZE]
  inside := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i _ _ hi seed
    change i + 3 ≤ 11 at hi
    have hh : i ≤ 8 := by omega
    interval_cases i <;> revert seed <;> decide +kernel

/-- 延拓分解。 -/
def eExt1Stage : Decomposition ℚ where
  depth := 0
  rule := ruleW
  steps := eExt1Steps
  marks := [0, 11]
  closingDir? := fun i => eExt1Steps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg eExt1Steps[i.val]
    legal := by intro _ _; rfl
    completed := [eFin1]
    aligned := rfl
    centers := [ePrev, eZE]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
    accounts := by
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      rfl
    origin := 0
    originBounded := by decide
  }

/-- 延拓合法帧。 -/
def eExt1Frame : DivFrame ruleW 0 hEntryExt1 where
  stage := eExt1Stage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 11 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; cases hj

/-- 耦合场景分析器。 -/
def ana : DivAnalysis ruleW := fun k h =>
  if hk : k = 0 then
    if h1 : h = hEntryPre then some (hk ▸ h1 ▸ ePreFrame)
    else if h2 : h = hEntryExt1 then some (hk ▸ h2 ▸ eExt1Frame) else none
  else none

/-- 按指定前段跨度构造严格端点差力度规格。 -/
def spec (a : Span) (ha : a.last ≤ 10) : ForceSpec :=
  ⟨⟨a, ⟨10, 11, by decide⟩, none, ha⟩, ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

/-- 整段连接规格。 -/
def entire : ForceSpec := spec ⟨3, 7, by decide⟩ (by decide)
/-- 末段连接规格。 -/
def single : ForceSpec := spec ⟨6, 7, by decide⟩ (by decide)

/-- 独审补证（第 1、2 处耦合见证，来源 `AuditWindows.lean`）：
固定 B4（`.prevStop`）后，同一入枢窗在 C1 下通过并返回 `some .internalReversal`，
但在 C2、C3、C4 下均不通过 `passesWith`（且再离窗对 `single` 亦不通过）。 -/
theorem entryRefChanges :
    confirmedCaseWith .prevStop ruleW ana 0 0 hEntryPre [10] .up single .strict = some .internalReversal ∧
    (consolWindowPair ePreFrame ePrev.stop .up).1.any (fun w =>
      passesWith .earlierOnly 0 .strict single hEntryPre .up w &&
      !passesWith .betweenSegments 0 .strict single hEntryPre .up w &&
      !passesWith .earlierAndCover 0 .strict single hEntryPre .up w &&
      !passesWith .sinceTrendStart 0 .strict single hEntryPre .up w) = true ∧
    (consolWindowPair ePreFrame ePrev.stop .up).2.any (passes .strict single hEntryPre .up) = false := by
  decide +kernel

end P21

end ChanTest.Fm2556InternalBranchWitnesses
