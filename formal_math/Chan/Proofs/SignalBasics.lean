module

public import Chan.Defs.Signal.RhythmTimeline
public import Chan.Proofs.DirectionReadersStructure
import Chan.Proofs.CenterBasics
import Chan.Proofs.DirectionReadersDefs
import Chan.Proofs.SecondPointCandidatesMirror
import Chan.Proofs.OrderIntervals
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.RhythmTimelineBasics

/-!
# FM-25 买卖点谓词族基础陈述草案（#2708）

本文件汇集主干 `Chan/Defs/Signal/` 谓词族在现有证明之外尚缺的一般性陈述，
涵盖分解与阶段不变量、三类点与 `Center.thirdAt` 蕴含及深度分界、
一类点与二类点的结构蕴含与下界、最强档离开段下标界线、
同分解同切点互斥与同枢二三合一界线，以及三类点、确认震荡点与三阶段节奏的镜像等变性。
主干已有同题定理不在此重写。
-/

namespace Chan.Proofs.SignalBasics

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal
open Chan.Proofs.DirectionReadersStructure

universe u

@[expose] public section

/-- 三阶段节奏的镜像映射：底与顶互换，中间保持不变。 -/
def rhythmDual : Rhythm → Rhythm
  | .bottom => .top
  | .middle => .middle
  | .top => .bottom

/-- 第 7 项读法 R1（核验工位建议，最贴近票面的读法）：「走势类型」取同一分解 `d` 的完成块中
`classifyTrend` 有值者（盘整或趋势）；「起点和终点」取块的 `first` 与 `stop`，去掉分解首切点
（那是数据或分解的起点，不是前一走势类型的终点）；「落在谓词族之一」读成：在同一账本的某个观察起点下、
对某个力度判定（结构版不看力度），该切点是某侧的一类点、二类点、三类点（正式或类三类）或中枢震荡点。 -/
def StructuralCompletenessR1 {P : Type} [LinearOrder P] (d : Decomposition P) : Prop :=
  ∀ b ∈ d.ledger.completed, classifyTrend b ≠ none →
    ∀ e, (e = b.first ∨ e = b.stop) → d.marks.head? ≠ some e →
      ∃ o d', d.reorigin? o = some d' ∧ ∃ (judge : StrengthJudge P) (side : Dir),
        firstPoint d' judge side e = true ∨ (secondStrength? d' judge side e).isSome = true ∨
        thirdPoint d' side e = true ∨ oscillationPoint d' side e = true

/-- 第 7 项读法 R2（放宽到多义分解）：同 R1，但「落在」允许换成同段表上的任一合法分解 `d'`
（任取账本、深度、块规则、收笔与观察起点）读，只看完成块终点 `b.stop`。 -/
def StructuralCompletenessR2 {P : Type} [LinearOrder P] (d : Decomposition P) : Prop :=
  ∀ b ∈ d.ledger.completed, classifyTrend b ≠ none →
    ∃ d' : Decomposition P, d'.steps = d.steps ∧ ∃ (judge : StrengthJudge P) (side : Dir),
      firstPoint d' judge side b.stop = true ∨ (secondStrength? d' judge side b.stop).isSome = true ∨
      thirdPoint d' side b.stop = true ∨ oscillationPoint d' side b.stop = true

end

public section

section Invariants

variable {P : Type u} [LinearOrder P]

/-- 若 `d.recent since cut = some z`，则 `z` 在账本中枢表内，满足起点与三段成核边界，且与 `d.steps` 切片一致。 -/
theorem recent_spec (d : Decomposition P) (since cut : Nat) (z : Center P)
    (h : d.recent since cut = some z) :
    z ∈ d.ledger.centers ∧
    since ≤ z.start ∧
    z.start + 3 ≤ cut ∧
    z.stop ≤ d.steps.length ∧
    d.steps.extract z.start z.stop = z.cover := by
  unfold Decomposition.recent at h
  have hmem := List.mem_of_getLast? h
  rw [List.mem_filter] at hmem
  obtain ⟨hcz, hpred⟩ := hmem
  simp only [decide_eq_true_eq] at hpred
  obtain ⟨hstop, hex⟩ := d.ledger.actual z hcz
  exact ⟨hcz, hpred.1, hpred.2, hstop, hex⟩

end Invariants

end

end Chan.Proofs.SignalBasics
