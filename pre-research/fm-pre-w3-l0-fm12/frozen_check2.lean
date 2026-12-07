module

public import Chan.Defs.Order.IntervalAlg
public import Mathlib.Order.Fin.Basic

@[expose] public section

namespace ChanTest.OrderIntervalsWitnesses

open Chan.Defs.Order

/-- 价格取 `Fin 4`。 -/
abbrev Price := Fin 4

/-- 单价区间。 -/
def point (p : Price) : Bar Price := ⟨p, p, le_rfl⟩

/-- 把每个价格都映到 0 的预处理映射。 -/
def flat : Quantizer Price Price := ⟨fun _ => 0, fun _ => le_rfl⟩

/-- 以两个端价为端点的闭区间。 -/
def seg (x y : Price) : Bar Price :=
  ⟨min x y, max x y, le_trans (min_le_left x y) (le_max_left x y)⟩

theorem flat_loses_gapUp : gapUp (point 0) (point 2) ∧
    ¬ gapUp (flat.mapBar (point 0)) (flat.mapBar (point 2)) := by sorry

theorem flat_loses_gapDown : gapDown (point 2) (point 0) ∧
    ¬ gapDown (flat.mapBar (point 2)) (flat.mapBar (point 0)) := by sorry

theorem joined_three_no_common : (2 : Price) < 3 ∧ (0 : Price) < 3 ∧ (0 : Price) < 1 ∧
    (seg 2 3).hi = (seg 3 0).hi ∧ (seg 3 0).lo = (seg 0 1).lo ∧
    overlaps (seg 2 3) (seg 3 0) ∧ overlaps (seg 3 0) (seg 0 1) ∧
    ¬ overlapsList (seg 2 3) [seg 3 0, seg 0 1] := by sorry

theorem touch_single_price : (seg 0 1).hi = (seg 1 2).lo ∧ overlaps (seg 0 1) (seg 1 2) ∧
    (∀ p : Price, ((seg 0 1).lo ≤ p ∧ p ≤ (seg 0 1).hi ∧
      (seg 1 2).lo ≤ p ∧ p ≤ (seg 1 2).hi) ↔ p = 1) := by sorry

theorem joined_three_single_price : overlapsList (seg 2 3) [seg 3 0, seg 0 2] ∧
    (∀ p : Price, (∀ b ∈ [seg 2 3, seg 3 0, seg 0 2], b.lo ≤ p ∧ p ≤ b.hi) ↔ p = 2) := by sorry

end ChanTest.OrderIntervalsWitnesses

#check @ChanTest.OrderIntervalsWitnesses.Price
#check @ChanTest.OrderIntervalsWitnesses.point
#check @ChanTest.OrderIntervalsWitnesses.flat
#check @ChanTest.OrderIntervalsWitnesses.seg
#check @ChanTest.OrderIntervalsWitnesses.flat_loses_gapUp
#check @ChanTest.OrderIntervalsWitnesses.flat_loses_gapDown
#check @ChanTest.OrderIntervalsWitnesses.joined_three_no_common
#check @ChanTest.OrderIntervalsWitnesses.touch_single_price
#check @ChanTest.OrderIntervalsWitnesses.joined_three_single_price
