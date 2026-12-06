import ChanExplore.ParityAlt
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level
open ChanExplore.Nine PreTower.TopZero
open ChanExplore.Regroup ChanExplore.DropNine ChanExplore.SplitNine
namespace AuditCandidates
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
def b : Zigzag Nat := ⟨⟨segsOfPrices [20,14,18,12,13,10,11,2,5,3,7,6], by decide⟩, by decide⟩
def tower (r : BlockRule.{0}) : LevelTower r .firstSegment b.val :=
  ⟨⟨[⟨[0,3,7,10], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
def level1Of {r : BlockRule.{0}} (t : LevelTower r .firstSegment b.val) := t.stages?.map fun x => x.2.items
example : ValidDecomp (tower (carryNineRule CarryNineParams.default)) = true ∧ IsLocalCanonical (tower (carryNineRule CarryNineParams.default)) = true ∧ IsTopZeroCanonical (tower (carryNineRule CarryNineParams.default)) = true ∧ ((level1Of (tower (carryNineRule CarryNineParams.default))).map fun ys => ys.map fun s => (s.zigStart,s.zigEnd)) = some [(20,12),(2,13),(2,7)] := by decide +kernel
example : ValidDecomp (tower splitNineRule) = true ∧ IsLocalCanonical (tower splitNineRule) = true ∧ IsTopZeroCanonical (tower splitNineRule) = true ∧ ((level1Of (tower splitNineRule)).map fun ys => ys.map fun s => (s.zigStart,s.zigEnd)) = some [(20,12),(2,13),(2,7)] := by decide +kernel
example : ValidDecomp (tower regroupRule) = true ∧ IsLocalCanonical (tower regroupRule) = true ∧ IsTopZeroCanonical (tower regroupRule) = true ∧ ((level1Of (tower regroupRule)).map fun ys => ys.map fun s => (s.zigStart,s.zigEnd)) = some [(20,12),(2,13),(2,7)] := by decide +kernel
example : ValidDecomp (tower dropRule) = true ∧ IsLocalCanonical (tower dropRule) = true ∧ IsTopZeroCanonical (tower dropRule) = true ∧ ((level1Of (tower dropRule)).map fun ys => ys.map fun s => (s.zigStart,s.zigEnd)) = some [(20,12),(2,13),(2,7)] := by decide +kernel
end AuditCandidates
