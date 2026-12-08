module

public import Chan.Audit.Literal.DynamicsAndAudit
public import Chan.Defs.Base.Instance
public import Chan.Defs.Center.Center

/-!
# #2630 B-37：重复整数折线与边界模型
-/

@[expose] public section

namespace Chan.Audit.Math.Fm84B37

open Chan.Audit.Literal Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order

def price (t : Nat) : Int := if t % 2 = 0 then 2 else 8

def leg (t : Nat) : Seg Int :=
  let a := price t
  let b := price (t+1)
  Seg.ofBounds (if a < b then .up else .down)
    ⟨min a b, max a b, (min_le_left _ _).trans (le_max_left _ _)⟩
    ⟨t, t+1, Nat.le_succ _⟩ a b
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩

def seed := Center.window? [leg 0, leg 1, leg 2] 0 3
def lo : Int := (seed.map fun z => z.core.lo).getD 0
def hi : Int := (seed.map fun z => z.core.hi).getD 0
def osc (n : Nat) : SubOscillation :=
  let s := leg (n+3)
  ⟨s.range.lo, s.range.hi⟩

/-- B-37：首三段确实成核；核下沿为 2，上沿为 8。 -/
theorem seedCore : seed.isSome = true ∧ lo = 2 ∧ hi = 8 := by decide +kernel

/-- B-37：按字面的计数分类器，第 9 次仍在窗口内，第 10 次归入升级档。 -/
theorem countBoundary :
    b37_classifyOscillationCount 9 = .withinNineCount 9 ∧
    b37_classifyOscillationCount 10 = .upgradedBeyondNine 10 := by decide +kernel

private theorem oscInside (n : Nat) :
    b37_validSubOscillation lo hi (osc n) ∧ ¬ b37_midpointExitsBand lo hi (osc n) := by
  have h := seedCore
  rw [h.2.1, h.2.2]
  by_cases hp : (n+3) % 2 = 0
  · have hq : (n+3+1) % 2 ≠ 0 := by omega
    simpa [osc, leg, price, hp, hq, Seg.ofBounds] using
      (show b37_validSubOscillation 2 8 ⟨2,8⟩ ∧
        ¬ b37_midpointExitsBand 2 8 ⟨2,8⟩ by decide)
  · have hq : (n+3+1) % 2 = 0 := by omega
    simpa [osc, leg, price, hp, hq, Seg.ofBounds] using
      (show b37_validSubOscillation 2 8 ⟨2,8⟩ ∧
        ¬ b37_midpointExitsBand 2 8 ⟨2,8⟩ by decide)

/-- B-37：这条交替整数折线在头九段延伸中每个中点都在初始核内。 -/
theorem withinNineWindow : b37_withinNineWindowMayStayInside :=
  ⟨lo, hi, osc, by decide +kernel, fun n _ => oscInside n⟩

/-- B-37：同一无限折线否定剥离升级与活性的边界模型；没有断言同级震荡实际终结。 -/
theorem refuteNoUpgradeBoundary : ¬ b37_noUpgradeBoundaryModelExitProposal := by
  intro h
  obtain ⟨n, hn⟩ := h lo hi osc (by decide +kernel) (fun n => (oscInside n).1)
  exact (oscInside n).2 hn

def geometrySteps (ps : List Int) : List (Seg Int) :=
  ((klineOverlapBase (P := Int) ⟨.up⟩).build
    (ps.map fun p => ⟨p,p,le_rfl⟩)).seq.items

def geometryRead (ps : List Int) :
    Option (Bool × Bool × Bool × Bool × Bool) := do
  let xs := geometrySteps ps
  let z ← Center.window? xs 0 5
  let leave ← xs[4]?
  let back ← xs[5]?
  let read := fun (s : Seg Int) => (⟨s.range.lo,s.range.hi⟩ : SubOscillation)
  let valid := fun s => decide (b37_validSubOscillation z.core.lo z.core.hi (read s))
  let exits := fun s => decide (b37_midpointExitsBand z.core.lo z.core.hi (read s))
  return (z.thirdAt .up xs 4, valid leave, exits leave, valid back, exits back)

/-- B-37：核 [2,8]。离开段 [2,12] 仍相交且中点未越界；回试 [10,12] 已脱核且中点越界。
该读取验证正式第三类事件以及两个几何候选各自的性质，不指定终结的次级震荡是哪一个。 -/
theorem endingGeometryDoesNotSupplyMonitor :
    geometryRead [2,8,2,8,2,12,10] = some (true, true, false, false, true) :=
  by decide +kernel

/-- B-37：核 [2,8]。回试 [8,16] 触核且中点越界，正式第三类事件不成立。 -/
theorem midpointExitWithoutThird :
    geometryRead [2,8,2,8,2,16,8] = some (false, true, true, true, true) :=
  by decide +kernel

end Chan.Audit.Math.Fm84B37
