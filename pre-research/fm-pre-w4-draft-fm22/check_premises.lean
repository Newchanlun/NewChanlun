module

public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Level.TrendType
public import Chan.Proofs.LevelTowerBasics

@[expose] public section

namespace Fm22PremiseCheck

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.LevelTowerBasics

def polyNat (ps : List Nat) : List (Seg Nat) :=
  (ps.zip ps.tail).zipIdx.map fun ((a, b), i) =>
    Seg.ofBounds (if a < b then .up else .down)
      ⟨min a b, max a b, le_trans (min_le_left a b) (le_max_left a b)⟩
      ⟨i, i + 1, Nat.le_succ i⟩ a b
      ⟨min_le_left a b, le_max_left a b⟩
      ⟨min_le_right a b, le_max_right a b⟩

/-- 前提实例 1：第 3 项 `firstBreakOrExpand_false_eq_true_of_zigzag` 的 `Zigzag Nat` 非空实例。 -/
def zigzagInstance : Zigzag Nat :=
  ⟨⟨polyNat [0, 3, 2, 3, 0, 1, 0, 1], by decide +kernel⟩, by decide +kernel⟩

/-- 前提实例 2：第 4 项 `earlyTimingPullback_implies_third_and_zZone_expansion` 的前提满足实例。 -/
theorem premise_earlyTimingPullback :
    earlyTimingPullback (polyNat [0, 3, 2, 3, 0, 1, 0, 1]) 0 7 = true := by
  decide +kernel

/-- 前提实例 3：第 4 项 `carryNine_upgrade_cases` 的两条途径前提满足实例。 -/
theorem premise_carryNine_upgrade_nine :
    carryClass CarryNineParams.default (polyNat [0, 1, 0, 1, 0, 1, 0, 1, 0, 1]) [] 0 9 = some 1 := by
  decide +kernel

theorem premise_carryNine_upgrade_pullback :
    carryClass CarryNineParams.default (polyNat [0, 3, 2, 3, 0, 1, 0, 1]) [] 0 7 = some 1 := by
  decide +kernel

/-- 前提实例 4：第 5 项 `StandardUpPrices` 的前提满足实例（10->6->9->7->20->16->19->17）。 -/
theorem premise_standardUpPrices :
    (6 : Nat) < 10 ∧ 6 < 9 ∧ 7 < 9 ∧ 7 < 20 ∧ 16 < 20 ∧ 16 < 19 ∧ 17 < 19 ∧
    7 ≤ 10 ∧ 17 ≤ 20 ∧ max 10 9 < min 16 17 := by
  decide

/-- 前提实例 5：第 8 项 `carryNine_local_canonical_restart_cuts_iff` 的非空局部规范塔实例（k = 1）。 -/
def flat9Base : AltSeq Nat := ⟨polyNat [0, 1, 0, 1, 0, 1, 0, 1, 0, 1], by decide +kernel⟩

def flat9Row : CutChain flat9Base.items.length :=
  ⟨[0, 9], by decide, by decide, by decide⟩

def flat9Tower : LevelTower (carryNineRule.{0} CarryNineParams.default) .firstSegment flat9Base :=
  ⟨⟨[flat9Row], by decide⟩, by decide, by decide +kernel⟩

theorem premise_carryNine_restart :
    IsLocalCanonical flat9Tower = true ∧
    (realize .firstSegment (Stage.bottom flat9Base) (flat9Tower.cuts.take 1)).isSome = true ∧
    1 ≤ flat9Tower.cuts.length := by
  decide +kernel

end Fm22PremiseCheck
