module

public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Level.TrendType
public import Chan.Proofs.LevelTowerBasics

@[expose] public section

namespace Fm22CexAudit

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.LevelTowerBasics

-- 1. Universe level checks on main scanner & CarryBounded declarations
#check @Chan.Defs.Level.firstBreakOrExpand?
#check @Chan.Defs.Level.firstOnlineBreakOrExpand?
#check @Chan.Defs.Level.CarryBounded
#check @Chan.Defs.Level.CarryBoundedProp
#check @Chan.Defs.Level.CarryNineParams.carryBound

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

-- 2. Strictly alternating NON-joined AltSeq separating F vs T (proves Joined in Zigzag is necessary)
def altNonJoinedList : List (Seg Nat) :=
  [mkS .up 2 4 0, mkS .down 2 3 1, mkS .up 2 3 2, mkS .down 2 3 3,
   mkS .up 4 5 4, mkS .down 3 5 5, mkS .up 4 5 6, mkS .down 4 5 7]

def altNonJoined : AltSeq Nat := ⟨altNonJoinedList, by decide⟩

theorem altNonJoined_separates_false_vs_true :
    firstBreakOrExpand? altNonJoined.items 0 true = none ∧
    firstBreakOrExpand? altNonJoined.items 0 false = some (4, true) ∧
    firstOnlineBreakOrExpand? altNonJoined.items 0 true = none ∧
    firstOnlineBreakOrExpand? altNonJoined.items 0 false = some (4, true) := by
  decide +kernel

-- 3. 8-segment uptrend [0, 10, 6, 9, 7, 20, 16, 19, 17] (prepended UP entry leg)
def standardUpWithUpEntry8 : List (Seg Nat) := polyN [0, 10, 6, 9, 7, 20, 16, 19, 17]

theorem standardUp8_with_up_entry_upgrades_under_default :
    earlyTimingPullback standardUpWithUpEntry8 0 8 = true ∧
    carryClass CarryNineParams.default standardUpWithUpEntry8 [] 0 8 = some 1 ∧
    (carryNineRule.{0} CarryNineParams.default).ends 0 standardUpWithUpEntry8 [] 0 = [(5, 0), (8, 2)] ∧
    earlyTimingPullback standardUpWithUpEntry8 1 8 = false ∧
    (carryNineRule.{0} { CarryNineParams.default with entry := .requireEntry }).ends 0
      standardUpWithUpEntry8 [] 0 = [(5, 0)] := by
  decide +kernel

-- 4. Tightness of CarryBounded for ALL 8 CarryNineParams profiles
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

theorem all8Params_carryBound_tight :
    all8Params.all (fun p =>
      let xs := if p.entry == .mayIncludeFirst then flat9 else flat10
      CarryBounded (carryNineRule.{0} p) p.carryBound 0 xs [] 0 &&
      !(CarryBounded (carryNineRule.{0} p) (p.carryBound - 1) 0 xs [] 0)) = true := by
  decide +kernel

-- 5. Independent premise satisfiability witnesses for Fm22Stmts.lean
-- (a) Zigzag with degenerate point segment [1,1]
def degZigList : List (Seg Nat) :=
  [mkS .up 1 1 0, mkS .down 0 1 1, mkS .up 0 1 2, mkS .down 0 1 3, mkS .up 0 2 4, mkS .down 2 2 5]
def degZig : Zigzag Nat := ⟨⟨degZigList, by decide⟩, by decide⟩

theorem degZig_scanner_agree :
    firstBreakOrExpand? degZig.val.items 0 false = firstBreakOrExpand? degZig.val.items 0 true ∧
    firstBreakOrExpand? degZig.val.items 0 true = some (5, false) := by
  decide +kernel

-- (b) Edge cases: empty list, single segment, out-of-bounds seed, j > xs.length
theorem edge_cases_check :
    firstBreakOrExpand? ([] : List (Seg Nat)) 0 true = none ∧
    firstOnlineBreakOrExpand? ([] : List (Seg Nat)) 0 true = none ∧
    firstBreakOrExpand? [mkS .up 0 1 0] 0 true = none ∧
    firstBreakOrExpand? flat9 99 true = none ∧
    earlyTimingPullback ([] : List (Seg Nat)) 0 7 = false ∧
    earlyTimingPullback (polyN [0, 3, 2, 3, 0, 1, 0, 1]) 0 8 = false ∧
    CarryBounded (carryNineRule.{0} CarryNineParams.default) 9 0 ([] : List (Seg Nat)) [] 0 = true ∧
    CarryBounded (carryNineRule.{0} CarryNineParams.default) 9 0 [mkS .up 0 1 0] [] 0 = true := by
  decide +kernel

-- (c) StandardUpPrices equality boundary (p3 = p0 = 1, p7 = p4 = 4, p1 = 0, p2 = 2, p5 = 3, p6 = 5)
def stdUpBoundary : List (Seg Nat) := polyN [1, 0, 2, 1, 4, 3, 5, 4]

theorem stdUpBoundary_check :
    ((Center.window? stdUpBoundary 0 4).bind fun z1 =>
      (Center.window? stdUpBoundary 4 7).map fun z2 =>
        (relPos z1.zone z2.zone, relPos z1.zZone z2.zZone, expandsWith z1 z2)) =
      some (.expansionUp, .separatedUp, false) ∧
    (List.range 10).all (fun j =>
      !earlyTimingPullback stdUpBoundary 0 j &&
      all8Params.all (fun p => carryClass p stdUpBoundary [] 0 j != some 1)) = true ∧
    (List.range 10).all (fun j =>
      carryClass CarryNineParams.default stdUpBoundary [] 0 j == (if j == 4 then some 0 else none)) = true := by
  decide +kernel

-- (d) Non-empty LevelTower premise satisfiability for carryNine_local_canonical_restart_cuts_iff
def flat9Alt : AltSeq Nat := ⟨flat9, by decide⟩
def flat9Row : CutChain flat9Alt.items.length := ⟨[0, 9], by decide, by decide, by decide⟩
def flat9Tower : LevelTower (carryNineRule.{0} CarryNineParams.default) .firstSegment flat9Alt :=
  ⟨⟨[flat9Row], by decide⟩, by decide, by decide⟩

theorem flat9Tower_restart_premise_sat :
    IsLocalCanonical flat9Tower = true ∧
    (realize .firstSegment (Stage.bottom flat9Alt) (flat9Tower.cuts.take 1)).isSome = true ∧
    1 ≤ flat9Tower.cuts.length := by
  decide +kernel

-- (e) Detailed witness checks matching Fm22Witnesses.lean docstrings
def pullback7 : List (Seg Nat) := polyN [0, 3, 2, 3, 0, 1, 0, 1]
def nonAlt7 : List (Seg Nat) := polyN [0, 1, 0, 2, 3, 0, 2, 3]
def stdUp7 : List (Seg Nat) := polyN [10, 6, 9, 7, 20, 16, 19, 17]

theorem witness_extra_details :
    ((Center.window? pullback7 0 (0 + extRun pullback7 0)).map fun z =>
      (z.stop, z.departureIndex? .up pullback7, z.departureIndex? .down pullback7)) =
      some (4, none, some 3) ∧
    ((Center.window? nonAlt7 0 (0 + extRun nonAlt7 0)).map fun z =>
      (z.stop, z.departureIndex? .up nonAlt7, z.departureIndex? .down nonAlt7)) =
      some (3, none, none) ∧
    (List.range 12).all (fun j => !earlyTimingPullback stdUp7 0 j) = true := by
  decide +kernel

end Fm22CexAudit
