import ChanExplore.CleanSplit2476.Witnesses
open Chan.Defs Chan.Defs.Level ChanExplore.CleanSplit2476
private def x := segsOfSpecs [(true,0,10),(false,0,10),(true,0,10),(false,0,1),(true,0,1),(false,0,1),(true,9,10)]
example : extRun x 0 = 7 ∧ evalCleanSplitState x [0] 3 = .invalid ∧
    isCleanNineUpgradeAt x 3 = false ∧ cleanSplitRule.rank 0 x [0] 3 6 = none ∧
    (carryNineRule CarryNineParams.default).rank 0 x [0] 3 6 = some 0 := ⟨rfl,rfl,rfl,rfl,rfl⟩
example : let y := wC2NonClean9.val.items
    isCleanNineUpgradeAt y 0 = false ∧
    cleanSplitRule.confirmed 0 y [0] 0 9 = false ∧
    (carryNineRule CarryNineParams.default).confirmed 0 y [0] 0 9 = true := ⟨rfl,rfl,rfl⟩
example : let y := wC1Zigzag9.val.items
    isCleanNineUpgradeAt y 3 = false ∧ evalCleanSplitState y [0] 3 = .mid 6 9 ∧
    cleanSplitRule.rank 0 y [0] 3 6 = some 2 ∧
    (carryNineRule CarryNineParams.default).rank 0 y [0] 3 6 = none := ⟨rfl,rfl,rfl,rfl⟩
