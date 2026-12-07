module
import Chan.Defs.Order.IntervalAlg
import Chan.Defs.Path.Symmetry
open Chan.Defs.Order
namespace FM12.Witnesses

abbrev P := Fin 4
def point (p : P) : Bar P := ⟨p, p, le_rfl⟩
def flat : Quantizer P P := ⟨fun _ => 0, fun _ => le_rfl⟩
def seg (x y : P) : Bar P := ⟨min x y, max x y, le_trans (min_le_left x y) (le_max_left x y)⟩

/- 第 5 项，原有严格缺口，而量化后没有。 -/
example : gapUp (point 0) (point 2) ∧
    ¬ gapUp (flat.mapBar (point 0)) (flat.mapBar (point 2)) := by decide
example : gapDown (point 2) (point 0) ∧
    ¬ gapDown (flat.mapBar (point 2)) (flat.mapBar (point 0)) := by decide

/- 第 7 项，折线 2 → 3 → 0 → 1，上下交替，两个接点各为同一个价格。 -/
example : (2 : P) < 3 ∧ (0 : P) < 3 ∧ (0 : P) < 1 ∧
    (seg 2 3).hi = (seg 3 0).hi ∧ (seg 3 0).lo = (seg 0 1).lo ∧
    overlaps (seg 2 3) (seg 3 0) ∧ overlaps (seg 3 0) (seg 0 1) ∧
    ¬ overlapsList (seg 2 3) [seg 3 0, seg 0 1] := by decide

/- 两个非退化闭区间只在 1 相触；给出唯一公共价，而非仅证明非空。 -/
example : (seg 0 1).hi = (seg 1 2).lo ∧ overlaps (seg 0 1) (seg 1 2) ∧
    (∀ p : P, ((seg 0 1).lo ≤ p ∧ p ≤ (seg 0 1).hi ∧
      (seg 1 2).lo ≤ p ∧ p ≤ (seg 1 2).hi) ↔ p = 1) := by decide

/- 三段口径也有单点例：上一折线的终点从 1 改为 2。 -/
example : overlapsList (seg 2 3) [seg 3 0, seg 0 2] ∧
    (∀ p : P, (∀ b ∈ [seg 2 3, seg 3 0, seg 0 2], b.lo ≤ p ∧ p ≤ b.hi) ↔ p = 2) := by decide

end FM12.Witnesses

