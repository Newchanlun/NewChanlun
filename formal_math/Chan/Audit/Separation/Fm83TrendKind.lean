module

public import Chan.Defs.Level.TrendType
import Mathlib.Tactic.IntervalCases

/-!
# FM-83 形成前景与完成走势类型

#2320 W14a 的连续离开表再接两段。用主干中枢取窗、完成块与形态分类接口计算。
-/

@[expose] public section

namespace Chan.Audit.Separation.Fm83TrendKind

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level

def step (d : Dir) (lo hi : Int) (i : Nat) (ordered : lo ≤ hi) : Seg Int :=
  let r : Bar Int := ⟨lo, hi, ordered⟩
  let source : Span := ⟨i,i+1,Nat.le_succ i⟩
  match d with
  | .up => Seg.ofBounds .up r source lo hi ⟨le_rfl, ordered⟩ ⟨ordered, le_rfl⟩
  | .down => Seg.ofBounds .down r source hi lo ⟨ordered, le_rfl⟩ ⟨le_rfl, ordered⟩

def steps : List (Seg Int) :=
  [step .down 10 20 0 (by decide), step .up 10 20 1 (by decide),
   step .down 10 20 2 (by decide), step .up 10 30 3 (by decide),
   step .down 22 30 4 (by decide), step .up 22 40 5 (by decide),
   step .down 35 40 6 (by decide), step .up 35 43 7 (by decide)]

def firstCenter : Center Int := (Center.window? steps 0 4).get (by decide)
def secondCenter : Center Int := (Center.window? steps 5 8).get (by decide)

def earlyBlock : Finished steps :=
  ⟨0, 6, by decide, [firstCenter], by decide, by decide, by decide⟩

def lateBlock : Finished steps :=
  ⟨0, 8, by decide, [firstCenter, secondCenter], by decide, by decide, by decide⟩

/-- B-22。同一段表在第 6 段观察边界上，上涨形成前景为真，但此处构造的单枢完成块
分类为盘整；覆盖两枢的完成块分类为上涨，但不再满足单枢前景接口。
本例不给出由早期前景预测后继行情的保证。 -/
theorem b22_formingAndFinishedSeparate :
    TrendFormingProspect steps earlyBlock.centers .up earlyBlock.stop = true ∧
    classifyTrend earlyBlock = some .consolidation ∧
    classifyTrend lateBlock = some .uptrend ∧
    TrendFormingProspect steps lateBlock.centers .up lateBlock.stop = false := by
  decide +kernel

end Chan.Audit.Separation.Fm83TrendKind
