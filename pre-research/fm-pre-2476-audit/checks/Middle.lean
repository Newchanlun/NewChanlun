import ChanExplore.ParityAlt
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Path Chan.Defs.Level Chan.Defs.Center
open ChanExplore.Nine ChanExplore.NineK6 ChanExplore.SplitNine ChanExplore.DropNine PreTower.TopZero
namespace IndependentMid
def seg (d : Dir) (lo hi t : Nat) (h : lo ≤ hi) : Seg Nat := ⟨d,⟨lo,hi,h⟩,⟨t,t,le_refl t⟩⟩
def xs : AltSeq Nat :=
  ⟨[seg .up 0 4 0 (by decide), seg .down 0 4 1 (by decide), seg .up 0 4 2 (by decide),
    seg .down 0 1 3 (by decide), seg .up 1 2 4 (by decide), seg .down 3 4 5 (by decide),
    seg .up 1 3 6 (by decide), seg .down 1 3 7 (by decide), seg .up 1 3 8 (by decide)], by decide⟩
example : nineAt xs.items 0 = true ∧ CanSeedCenter xs.items 3 = false ∧ CanSeedCenter xs.items 6 = true ∧
    (evalTower splitNineRule xs).1 = [[0,3,6,9]] ∧
    splitNineRule.rank 0 xs.items [0] 3 6 = some 2 ∧
    (evalTower dropRule xs).1 = [[0,3,9]] := by decide +kernel
end IndependentMid
