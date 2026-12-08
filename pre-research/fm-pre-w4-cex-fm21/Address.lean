import Fm21Witnesses
open Chan.Defs.Alt ChanTest.LevelTowerWitnesses
namespace FM21Review
example : MultiAddress rightmostTower.partition ⟨10,by decide⟩ = [some 3,none] ∧
    MultiAddress rightmostTower.partition ⟨0,by decide⟩ = [some 0,some 0] ∧
    MultiAddress rightmostTower.partition ⟨1,by decide⟩ = [some 0,some 0] := by decide +kernel
end FM21Review
