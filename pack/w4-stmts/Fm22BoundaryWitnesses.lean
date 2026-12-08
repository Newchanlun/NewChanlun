module

public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Level.CarryNine

@[expose] public section

namespace ChanTest.CarryNineBoundaryWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level

/-- 手给的单段：方向 `d`，区间 `[lo, hi]`，来源跨度 `[i, i + 1]`。 -/
def mkS (d : Dir) (lo hi : Nat) (i : Nat) (h : lo ≤ hi := by decide) : Seg Nat :=
  Seg.ofBounds d ⟨lo, hi, h⟩ ⟨i, i + 1, Nat.le_succ i⟩ lo hi
    ⟨le_rfl, h⟩ ⟨h, le_rfl⟩

def polyN (ps : List Nat) : List (Seg Nat) :=
  (ps.zip ps.tail).zipIdx.map fun ((a, b), i) =>
    Seg.ofBounds (if a < b then .up else .down)
      ⟨min a b, max a b, le_trans (min_le_left a b) (le_max_left a b)⟩
      ⟨i, i + 1, Nat.le_succ i⟩ a b
      ⟨min_le_left a b, le_max_left a b⟩
      ⟨min_le_right a b, le_max_right a b⟩

/-- 手给的严格交替但不共端的 8 段列。 -/
def altNonJoinedList : List (Seg Nat) :=
  [mkS .up 2 4 0, mkS .down 2 3 1, mkS .up 2 3 2, mkS .down 2 3 3,
   mkS .up 4 5 4, mkS .down 3 5 5, mkS .up 4 5 6, mkS .down 4 5 7]

def altNonJoined : AltSeq Nat := ⟨altNonJoinedList, by decide⟩

/-- 在这条手给的段列上，离线与在线扫描的 `true` 档都返回 `none`，`false` 档都返回 `some (4, true)`。 -/
theorem altNonJoined_separates_false_vs_true :
    firstBreakOrExpand? altNonJoined.items 0 true = none ∧
    firstBreakOrExpand? altNonJoined.items 0 false = some (4, true) ∧
    firstOnlineBreakOrExpand? altNonJoined.items 0 true = none ∧
    firstOnlineBreakOrExpand? altNonJoined.items 0 false = some (4, true) := by
  decide +kernel

/-- 手给的 8 段折线，价位 `[0, 10, 6, 9, 7, 20, 16, 19, 17]`，首段向上。 -/
def standardUpWithUpEntry8 : List (Seg Nat) := polyN [0, 10, 6, 9, 7, 20, 16, 19, 17]

/-- 在这条手给折线上，默认参数档的 `earlyTimingPullback` 在起点 0、终点 8 为真，`carryClass` 返回 `some 1`，
起点 0 的尾为 `(5, 0)` 与 `(8, 2)`；起点 1 的 `earlyTimingPullback` 为假；`requireEntry` 档在起点 0 只有尾 `(5, 0)`。 -/
theorem standardUp8_with_up_entry_upgrades_under_default :
    earlyTimingPullback standardUpWithUpEntry8 0 8 = true ∧
    carryClass CarryNineParams.default standardUpWithUpEntry8 [] 0 8 = some 1 ∧
    (carryNineRule.{0} CarryNineParams.default).ends 0 standardUpWithUpEntry8 [] 0 = [(5, 0), (8, 2)] ∧
    earlyTimingPullback standardUpWithUpEntry8 1 8 = false ∧
    (carryNineRule.{0} { CarryNineParams.default with entry := .requireEntry }).ends 0
      standardUpWithUpEntry8 [] 0 = [(5, 0)] := by
  decide +kernel

/-- 手给的 9 段与 10 段平摆折线，以及八组参数档。 -/
def flat9 : List (Seg Nat) := polyN [0, 1, 0, 1, 0, 1, 0, 1, 0, 1]
def flat10 : List (Seg Nat) := polyN [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]

def all8Params : List CarryNineParams :=
  [ ⟨.seeded, .afterNine, .mayIncludeFirst, false⟩,
    ⟨.seeded, .afterNine, .mayIncludeFirst, true⟩,
    ⟨.coreBroken, .afterNine, .mayIncludeFirst, false⟩,
    ⟨.coreBroken, .afterNine, .mayIncludeFirst, true⟩,
    ⟨.seeded, .afterNine, .requireEntry, false⟩,
    ⟨.seeded, .afterNine, .requireEntry, true⟩,
    ⟨.coreBroken, .afterNine, .requireEntry, false⟩,
    ⟨.coreBroken, .afterNine, .requireEntry, true⟩ ]

/-- 对列出的八组参数档，在对应的手给平摆折线上，`CarryBounded` 取各档的 `carryBound` 为真、取它减一为假。 -/
theorem all8Params_carryBound_tight :
    all8Params.all (fun p =>
      let xs := if p.entry == .mayIncludeFirst then flat9 else flat10
      CarryBounded (carryNineRule.{0} p) p.carryBound 0 xs [] 0 &&
      !(CarryBounded (carryNineRule.{0} p) (p.carryBound - 1) 0 xs [] 0)) = true := by
  decide +kernel

end ChanTest.CarryNineBoundaryWitnesses
end
