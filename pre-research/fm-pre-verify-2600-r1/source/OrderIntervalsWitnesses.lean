module

public import Chan.Defs.Order.IntervalAlg
public import Mathlib.Order.Fin.Basic

/-!
# 区间重叠与单调预处理映射的有限见证

本模块在 `Fin 4` 上给出五个具体见证：`flat` 映平后丧失向上缺口与向下缺口、三段首尾相接但无公共价位、
两段在单个价位 1 相触且公共价位唯一为 1，以及三段首尾相接且公共价位唯一为 2。
-/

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

/-- `point 0` 到 `point 2` 满足 `gapUp`，经 `flat.mapBar` 映射后不再满足 `gapUp`。 -/
theorem flat_loses_gapUp : gapUp (point 0) (point 2) ∧
    ¬ gapUp (flat.mapBar (point 0)) (flat.mapBar (point 2)) := by
  decide

/-- `point 2` 到 `point 0` 满足 `gapDown`，经 `flat.mapBar` 映射后不再满足 `gapDown`。 -/
theorem flat_loses_gapDown : gapDown (point 2) (point 0) ∧
    ¬ gapDown (flat.mapBar (point 2)) (flat.mapBar (point 0)) := by
  decide

/-- 区间 `seg 2 3`、`seg 3 0` 与 `seg 0 1` 首尾相接且相邻两对满足 `overlaps`，但 `overlapsList (seg 2 3) [seg 3 0, seg 0 1]` 不成立。 -/
theorem joined_three_no_common : (2 : Price) < 3 ∧ (0 : Price) < 3 ∧ (0 : Price) < 1 ∧
    (seg 2 3).hi = (seg 3 0).hi ∧ (seg 3 0).lo = (seg 0 1).lo ∧
    overlaps (seg 2 3) (seg 3 0) ∧ overlaps (seg 3 0) (seg 0 1) ∧
    ¬ overlapsList (seg 2 3) [seg 3 0, seg 0 1] := by
  decide

/-- `seg 0 1` 与 `seg 1 2` 在价位 `1` 相触且满足 `overlaps`，价位 `p : Price` 同时落在两区间内等价于 `p = 1`。 -/
theorem touch_single_price : (seg 0 1).hi = (seg 1 2).lo ∧ overlaps (seg 0 1) (seg 1 2) ∧
    (∀ p : Price, ((seg 0 1).lo ≤ p ∧ p ≤ (seg 0 1).hi ∧
      (seg 1 2).lo ≤ p ∧ p ≤ (seg 1 2).hi) ↔ p = 1) := by
  decide

/-- `overlapsList (seg 2 3) [seg 3 0, seg 0 2]` 成立，价位 `p : Price` 同时落在这三段内等价于 `p = 2`。 -/
theorem joined_three_single_price : overlapsList (seg 2 3) [seg 3 0, seg 0 2] ∧
    (∀ p : Price, (∀ b ∈ [seg 2 3, seg 3 0, seg 0 2], b.lo ≤ p ∧ p ≤ b.hi) ↔ p = 2) := by
  decide

end ChanTest.OrderIntervalsWitnesses
