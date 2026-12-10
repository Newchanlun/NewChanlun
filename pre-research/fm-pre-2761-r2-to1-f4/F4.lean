import Signals

namespace FinF4
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center ChanLab.Option.Ratio ChanLab.Signal
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- 三段核的两个边界，以及紧随其后第四段的最低点。 -/
def bands (v : List ℚ) : Option (ℚ × ℚ × ℚ) := do
  let z ← Center.window? (segs v) 0 3
  let s ← (segs v)[3]?
  pure (z.core.lo, z.core.hi, s.range.lo)

theorem fourBands : bands Sa = some (201/20,11,12) ∧ bands Oa = some (3/2,12/5,31/10) ∧
    bands Sb = some (101,120,130) ∧ bands Ob = some (15,34,41) := by decide +kernel

/-- 不依赖待拆的 P0：在五个编号顶点上直接检验一切 ≤ 比较是否由逐点定价保持。 -/
def keepsOrder (v : Nat → ℚ → ℚ) (e : Fin 5 → ℚ) : Prop :=
  ∀ u w : Fin 5, e u ≤ e w ↔ v u.val (e u) ≤ v w.val (e w)
theorem flipA : ¬ keepsOrder Va (fun i => Sa[i.val]'(by have h := i.isLt; exact h)) := by
  intro h; exact (by decide +kernel : ¬Va 0 Sa[0] ≤ Va 2 Sa[2]) ((h 0 2).mp (by decide +kernel))
theorem flipB : ¬ keepsOrder Vb (fun i => Sb[i.val]'(by have h := i.isLt; exact h)) := by
  intro h; exact (by decide +kernel : ¬Vb 0 Sb[0] ≤ Vb 2 Sb[2]) ((h 0 2).mp (by decide +kernel))

theorem witnessA : prices Va Sa = Oa ∧ StructIso RRule.{0} (segs Sa) (segs Oa) ∧
    ¬ SameSegOrderType (segs Sa) (segs Oa) :=
  ⟨pricingA, fullIso .sa .oa, notSamea⟩
theorem witnessB : prices Vb Sb = Ob ∧ StructIso RRule.{0} (segs Sb) (segs Ob) ∧
    ¬ SameSegOrderType (segs Sb) (segs Ob) :=
  ⟨pricingB, fullIso .sb .ob, notSameb⟩
/-- 首选定价已经足以否证逆向蕴涵；不用把两组样本的相等视为一般定理。 -/
theorem converseFalse : ¬ ∀ ss : List ℚ,
    StructIso RRule.{0} (segs ss) (segs (prices Va ss)) →
    SameSegOrderType (segs ss) (segs (prices Va ss)) := by
  intro hall
  have h := hall Sa
  rw [pricingA] at h
  exact notSamea (h witnessA.2.1)

#print axioms witnessA
#print axioms witnessB
#print axioms converseFalse
#print axioms flipA
#print axioms flipB
end FinF4
