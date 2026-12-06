import ChanExplore.UpperStageShape
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open ChanExplore.BlockExtreme ChanExplore.UpperStage
namespace Audit2479
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def a01 := mkZigzag [0,2,1,3,2,4,3] (by decide +kernel) (by decide +kernel)
def ta01 (r : BlockRule.{0}) := mkTower1 r a01.val (mkCutChain _ [0,5] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a01.val.items; let b := xs.extract 0 5; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.odd, .up, .finish, .start, .aligned⟩ := by decide +kernel
example : ValidDecomp (ta01 rCarryNine) = true ∧ IsLocalCanonical (ta01 rCarryNine) = true ∧ (ta01 rCarryNine).cuts = [[0,5]] ∧ level1Of (ta01 rCarryNine) = ((BlockRule.coarsen a01.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta01 rNoCap) = true ∧ IsLocalCanonical (ta01 rNoCap) = true ∧ (ta01 rNoCap).cuts = [[0,5]] ∧ level1Of (ta01 rNoCap) = ((BlockRule.coarsen a01.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
def a02 := mkZigzag [1,2,0,1,0,3,2] (by decide +kernel) (by decide +kernel)
def ta02 (r : BlockRule.{0}) := mkTower1 r a02.val (mkCutChain _ [0,5] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a02.val.items; let b := xs.extract 0 5; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.odd, .up, .finish, .interior, .aligned⟩ := by decide +kernel
example : ValidDecomp (ta02 rCarryNine) = true ∧ IsLocalCanonical (ta02 rCarryNine) = true ∧ (ta02 rCarryNine).cuts = [[0,5]] ∧ level1Of (ta02 rCarryNine) = ((BlockRule.coarsen a02.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta02 rNoCap) = true ∧ IsLocalCanonical (ta02 rNoCap) = true ∧ (ta02 rNoCap).cuts = [[0,5]] ∧ level1Of (ta02 rNoCap) = ((BlockRule.coarsen a02.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
def a03 := mkZigzag [0,2,1,5,1,4,3] (by decide +kernel) (by decide +kernel)
def ta03 (r : BlockRule.{0}) := mkTower1 r a03.val (mkCutChain _ [0,5] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a03.val.items; let b := xs.extract 0 5; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.odd, .up, .interior, .start, .aligned⟩ := by decide +kernel
example : ValidDecomp (ta03 rCarryNine) = true ∧ IsLocalCanonical (ta03 rCarryNine) = true ∧ (ta03 rCarryNine).cuts = [[0,5]] ∧ level1Of (ta03 rCarryNine) = ((BlockRule.coarsen a03.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta03 rNoCap) = true ∧ IsLocalCanonical (ta03 rNoCap) = true ∧ (ta03 rNoCap).cuts = [[0,5]] ∧ level1Of (ta03 rNoCap) = ((BlockRule.coarsen a03.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
def a04 := mkZigzag [2,4,0,1,0,3,2] (by decide +kernel) (by decide +kernel)
def ta04 (r : BlockRule.{0}) := mkTower1 r a04.val (mkCutChain _ [0,5] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a04.val.items; let b := xs.extract 0 5; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.odd, .up, .interior, .interior, .aligned⟩ := by decide +kernel
example : ValidDecomp (ta04 rCarryNine) = true ∧ IsLocalCanonical (ta04 rCarryNine) = true ∧ (ta04 rCarryNine).cuts = [[0,5]] ∧ level1Of (ta04 rCarryNine) = ((BlockRule.coarsen a04.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta04 rNoCap) = true ∧ IsLocalCanonical (ta04 rNoCap) = true ∧ (ta04 rNoCap).cuts = [[0,5]] ∧ level1Of (ta04 rNoCap) = ((BlockRule.coarsen a04.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
def a05 := mkZigzag [3,4,0,1,0,3,2] (by decide +kernel) (by decide +kernel)
def ta05 (r : BlockRule.{0}) := mkTower1 r a05.val (mkCutChain _ [0,5] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a05.val.items; let b := xs.extract 0 5; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.odd, .up, .interior, .interior, .flat⟩ := by decide +kernel
example : ValidDecomp (ta05 rCarryNine) = true ∧ IsLocalCanonical (ta05 rCarryNine) = true ∧ (ta05 rCarryNine).cuts = [[0,5]] ∧ level1Of (ta05 rCarryNine) = ((BlockRule.coarsen a05.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta05 rNoCap) = true ∧ IsLocalCanonical (ta05 rNoCap) = true ∧ (ta05 rNoCap).cuts = [[0,5]] ∧ level1Of (ta05 rNoCap) = ((BlockRule.coarsen a05.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
def a06 := mkZigzag [4,5,0,1,0,3,2] (by decide +kernel) (by decide +kernel)
def ta06 (r : BlockRule.{0}) := mkTower1 r a06.val (mkCutChain _ [0,5] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a06.val.items; let b := xs.extract 0 5; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.odd, .up, .interior, .interior, .reversed⟩ := by decide +kernel
example : ValidDecomp (ta06 rCarryNine) = true ∧ IsLocalCanonical (ta06 rCarryNine) = true ∧ (ta06 rCarryNine).cuts = [[0,5]] ∧ level1Of (ta06 rCarryNine) = ((BlockRule.coarsen a06.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta06 rNoCap) = true ∧ IsLocalCanonical (ta06 rNoCap) = true ∧ (ta06 rNoCap).cuts = [[0,5]] ∧ level1Of (ta06 rNoCap) = ((BlockRule.coarsen a06.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
def a07 := mkZigzag [4,2,3,2,3,0,1] (by decide +kernel) (by decide +kernel)
def ta07 (r : BlockRule.{0}) := mkTower1 r a07.val (mkCutChain _ [0,5] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a07.val.items; let b := xs.extract 0 5; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.odd, .down, .start, .finish, .aligned⟩ := by decide +kernel
example : ValidDecomp (ta07 rCarryNine) = true ∧ IsLocalCanonical (ta07 rCarryNine) = true ∧ (ta07 rCarryNine).cuts = [[0,5]] ∧ level1Of (ta07 rCarryNine) = ((BlockRule.coarsen a07.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta07 rNoCap) = true ∧ IsLocalCanonical (ta07 rNoCap) = true ∧ (ta07 rNoCap).cuts = [[0,5]] ∧ level1Of (ta07 rNoCap) = ((BlockRule.coarsen a07.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
def a08 := mkZigzag [6,3,5,0,3,1,2] (by decide +kernel) (by decide +kernel)
def ta08 (r : BlockRule.{0}) := mkTower1 r a08.val (mkCutChain _ [0,5] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a08.val.items; let b := xs.extract 0 5; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.odd, .down, .start, .interior, .aligned⟩ := by decide +kernel
example : ValidDecomp (ta08 rCarryNine) = true ∧ IsLocalCanonical (ta08 rCarryNine) = true ∧ (ta08 rCarryNine).cuts = [[0,5]] ∧ level1Of (ta08 rCarryNine) = ((BlockRule.coarsen a08.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta08 rNoCap) = true ∧ IsLocalCanonical (ta08 rNoCap) = true ∧ (ta08 rNoCap).cuts = [[0,5]] ∧ level1Of (ta08 rNoCap) = ((BlockRule.coarsen a08.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
def a09 := mkZigzag [2,1,3,2,3,0,1] (by decide +kernel) (by decide +kernel)
def ta09 (r : BlockRule.{0}) := mkTower1 r a09.val (mkCutChain _ [0,5] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a09.val.items; let b := xs.extract 0 5; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.odd, .down, .interior, .finish, .aligned⟩ := by decide +kernel
example : ValidDecomp (ta09 rCarryNine) = true ∧ IsLocalCanonical (ta09 rCarryNine) = true ∧ (ta09 rCarryNine).cuts = [[0,5]] ∧ level1Of (ta09 rCarryNine) = ((BlockRule.coarsen a09.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta09 rNoCap) = true ∧ IsLocalCanonical (ta09 rNoCap) = true ∧ (ta09 rNoCap).cuts = [[0,5]] ∧ level1Of (ta09 rNoCap) = ((BlockRule.coarsen a09.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
def a10 := mkZigzag [2,0,4,3,4,1,2] (by decide +kernel) (by decide +kernel)
def ta10 (r : BlockRule.{0}) := mkTower1 r a10.val (mkCutChain _ [0,5] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a10.val.items; let b := xs.extract 0 5; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.odd, .down, .interior, .interior, .aligned⟩ := by decide +kernel
example : ValidDecomp (ta10 rCarryNine) = true ∧ IsLocalCanonical (ta10 rCarryNine) = true ∧ (ta10 rCarryNine).cuts = [[0,5]] ∧ level1Of (ta10 rCarryNine) = ((BlockRule.coarsen a10.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta10 rNoCap) = true ∧ IsLocalCanonical (ta10 rNoCap) = true ∧ (ta10 rNoCap).cuts = [[0,5]] ∧ level1Of (ta10 rNoCap) = ((BlockRule.coarsen a10.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
def a11 := mkZigzag [1,0,4,3,4,1,2] (by decide +kernel) (by decide +kernel)
def ta11 (r : BlockRule.{0}) := mkTower1 r a11.val (mkCutChain _ [0,5] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a11.val.items; let b := xs.extract 0 5; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.odd, .down, .interior, .interior, .flat⟩ := by decide +kernel
example : ValidDecomp (ta11 rCarryNine) = true ∧ IsLocalCanonical (ta11 rCarryNine) = true ∧ (ta11 rCarryNine).cuts = [[0,5]] ∧ level1Of (ta11 rCarryNine) = ((BlockRule.coarsen a11.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta11 rNoCap) = true ∧ IsLocalCanonical (ta11 rNoCap) = true ∧ (ta11 rNoCap).cuts = [[0,5]] ∧ level1Of (ta11 rNoCap) = ((BlockRule.coarsen a11.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
def a12 := mkZigzag [1,0,5,4,5,2,3] (by decide +kernel) (by decide +kernel)
def ta12 (r : BlockRule.{0}) := mkTower1 r a12.val (mkCutChain _ [0,5] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a12.val.items; let b := xs.extract 0 5; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.odd, .down, .interior, .interior, .reversed⟩ := by decide +kernel
example : ValidDecomp (ta12 rCarryNine) = true ∧ IsLocalCanonical (ta12 rCarryNine) = true ∧ (ta12 rCarryNine).cuts = [[0,5]] ∧ level1Of (ta12 rCarryNine) = ((BlockRule.coarsen a12.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta12 rNoCap) = true ∧ IsLocalCanonical (ta12 rNoCap) = true ∧ (ta12 rNoCap).cuts = [[0,5]] ∧ level1Of (ta12 rNoCap) = ((BlockRule.coarsen a12.val.items 0 5 .firstSegment).map fun x => [x]) := by decide +kernel
def a13 := mkZigzag [0,4,3,4,1,2] (by decide +kernel) (by decide +kernel)
def ta13 (r : BlockRule.{0}) := mkTower1 r a13.val (mkCutChain _ [0,4] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a13.val.items; let b := xs.extract 0 4; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.even, .up, .interior, .start, .aligned⟩ := by decide +kernel
example : ValidDecomp (ta13 rCarryNine) = true ∧ IsLocalCanonical (ta13 rCarryNine) = true ∧ (ta13 rCarryNine).cuts = [[0,4]] ∧ level1Of (ta13 rCarryNine) = ((BlockRule.coarsen a13.val.items 0 4 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta13 rNoCap) = true ∧ IsLocalCanonical (ta13 rNoCap) = true ∧ (ta13 rNoCap).cuts = [[0,4]] ∧ level1Of (ta13 rNoCap) = ((BlockRule.coarsen a13.val.items 0 4 .firstSegment).map fun x => [x]) := by decide +kernel
def a14 := mkZigzag [2,3,2,3,0,1] (by decide +kernel) (by decide +kernel)
def ta14 (r : BlockRule.{0}) := mkTower1 r a14.val (mkCutChain _ [0,4] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a14.val.items; let b := xs.extract 0 4; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.even, .up, .interior, .finish, .reversed⟩ := by decide +kernel
example : ValidDecomp (ta14 rCarryNine) = true ∧ IsLocalCanonical (ta14 rCarryNine) = true ∧ (ta14 rCarryNine).cuts = [[0,4]] ∧ level1Of (ta14 rCarryNine) = ((BlockRule.coarsen a14.val.items 0 4 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta14 rNoCap) = true ∧ IsLocalCanonical (ta14 rNoCap) = true ∧ (ta14 rNoCap).cuts = [[0,4]] ∧ level1Of (ta14 rNoCap) = ((BlockRule.coarsen a14.val.items 0 4 .firstSegment).map fun x => [x]) := by decide +kernel
def a15 := mkZigzag [0,3,2,3,0,1] (by decide +kernel) (by decide +kernel)
def ta15 (r : BlockRule.{0}) := mkTower1 r a15.val (mkCutChain _ [0,4] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a15.val.items; let b := xs.extract 0 4; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.even, .up, .interior, .bothEnds, .flat⟩ := by decide +kernel
example : ValidDecomp (ta15 rCarryNine) = true ∧ IsLocalCanonical (ta15 rCarryNine) = true ∧ (ta15 rCarryNine).cuts = [[0,4]] ∧ level1Of (ta15 rCarryNine) = ((BlockRule.coarsen a15.val.items 0 4 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta15 rNoCap) = true ∧ IsLocalCanonical (ta15 rNoCap) = true ∧ (ta15 rNoCap).cuts = [[0,4]] ∧ level1Of (ta15 rNoCap) = ((BlockRule.coarsen a15.val.items 0 4 .firstSegment).map fun x => [x]) := by decide +kernel
def a16 := mkZigzag [1,7,4,7,0,5,2,3] (by decide +kernel) (by decide +kernel)
def ta16 (r : BlockRule.{0}) := mkTower1 r a16.val (mkCutChain _ [0,6] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a16.val.items; let b := xs.extract 0 6; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.even, .up, .interior, .interior, .aligned⟩ := by decide +kernel
example : ValidDecomp (ta16 rCarryNine) = true ∧ IsLocalCanonical (ta16 rCarryNine) = true ∧ (ta16 rCarryNine).cuts = [[0,6]] ∧ level1Of (ta16 rCarryNine) = ((BlockRule.coarsen a16.val.items 0 6 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta16 rNoCap) = true ∧ IsLocalCanonical (ta16 rNoCap) = true ∧ (ta16 rNoCap).cuts = [[0,6]] ∧ level1Of (ta16 rNoCap) = ((BlockRule.coarsen a16.val.items 0 6 .firstSegment).map fun x => [x]) := by decide +kernel
def a17 := mkZigzag [1,4,3,4,0,4,1,2] (by decide +kernel) (by decide +kernel)
def ta17 (r : BlockRule.{0}) := mkTower1 r a17.val (mkCutChain _ [0,6] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a17.val.items; let b := xs.extract 0 6; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.even, .up, .interior, .interior, .flat⟩ := by decide +kernel
example : ValidDecomp (ta17 rCarryNine) = true ∧ IsLocalCanonical (ta17 rCarryNine) = true ∧ (ta17 rCarryNine).cuts = [[0,6]] ∧ level1Of (ta17 rCarryNine) = ((BlockRule.coarsen a17.val.items 0 6 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta17 rNoCap) = true ∧ IsLocalCanonical (ta17 rNoCap) = true ∧ (ta17 rNoCap).cuts = [[0,6]] ∧ level1Of (ta17 rNoCap) = ((BlockRule.coarsen a17.val.items 0 6 .firstSegment).map fun x => [x]) := by decide +kernel
def a18 := mkZigzag [3,4,0,3,1,2] (by decide +kernel) (by decide +kernel)
def ta18 (r : BlockRule.{0}) := mkTower1 r a18.val (mkCutChain _ [0,4] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a18.val.items; let b := xs.extract 0 4; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.even, .up, .interior, .interior, .reversed⟩ := by decide +kernel
example : ValidDecomp (ta18 rCarryNine) = true ∧ IsLocalCanonical (ta18 rCarryNine) = true ∧ (ta18 rCarryNine).cuts = [[0,4]] ∧ level1Of (ta18 rCarryNine) = ((BlockRule.coarsen a18.val.items 0 4 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta18 rNoCap) = true ∧ IsLocalCanonical (ta18 rNoCap) = true ∧ (ta18 rNoCap).cuts = [[0,4]] ∧ level1Of (ta18 rNoCap) = ((BlockRule.coarsen a18.val.items 0 4 .firstSegment).map fun x => [x]) := by decide +kernel
def a19 := mkZigzag [4,0,1,0,3,2] (by decide +kernel) (by decide +kernel)
def ta19 (r : BlockRule.{0}) := mkTower1 r a19.val (mkCutChain _ [0,4] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a19.val.items; let b := xs.extract 0 4; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.even, .down, .start, .interior, .aligned⟩ := by decide +kernel
example : ValidDecomp (ta19 rCarryNine) = true ∧ IsLocalCanonical (ta19 rCarryNine) = true ∧ (ta19 rCarryNine).cuts = [[0,4]] ∧ level1Of (ta19 rCarryNine) = ((BlockRule.coarsen a19.val.items 0 4 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta19 rNoCap) = true ∧ IsLocalCanonical (ta19 rNoCap) = true ∧ (ta19 rNoCap).cuts = [[0,4]] ∧ level1Of (ta19 rNoCap) = ((BlockRule.coarsen a19.val.items 0 4 .firstSegment).map fun x => [x]) := by decide +kernel
def a20 := mkZigzag [2,0,1,0,3,2] (by decide +kernel) (by decide +kernel)
def ta20 (r : BlockRule.{0}) := mkTower1 r a20.val (mkCutChain _ [0,4] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a20.val.items; let b := xs.extract 0 4; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.even, .down, .finish, .interior, .reversed⟩ := by decide +kernel
example : ValidDecomp (ta20 rCarryNine) = true ∧ IsLocalCanonical (ta20 rCarryNine) = true ∧ (ta20 rCarryNine).cuts = [[0,4]] ∧ level1Of (ta20 rCarryNine) = ((BlockRule.coarsen a20.val.items 0 4 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta20 rNoCap) = true ∧ IsLocalCanonical (ta20 rNoCap) = true ∧ (ta20 rNoCap).cuts = [[0,4]] ∧ level1Of (ta20 rNoCap) = ((BlockRule.coarsen a20.val.items 0 4 .firstSegment).map fun x => [x]) := by decide +kernel
def a21 := mkZigzag [3,0,1,0,3,2] (by decide +kernel) (by decide +kernel)
def ta21 (r : BlockRule.{0}) := mkTower1 r a21.val (mkCutChain _ [0,4] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a21.val.items; let b := xs.extract 0 4; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.even, .down, .bothEnds, .interior, .flat⟩ := by decide +kernel
example : ValidDecomp (ta21 rCarryNine) = true ∧ IsLocalCanonical (ta21 rCarryNine) = true ∧ (ta21 rCarryNine).cuts = [[0,4]] ∧ level1Of (ta21 rCarryNine) = ((BlockRule.coarsen a21.val.items 0 4 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta21 rNoCap) = true ∧ IsLocalCanonical (ta21 rNoCap) = true ∧ (ta21 rNoCap).cuts = [[0,4]] ∧ level1Of (ta21 rNoCap) = ((BlockRule.coarsen a21.val.items 0 4 .firstSegment).map fun x => [x]) := by decide +kernel
def a22 := mkZigzag [4,0,1,0,5,1,3,2] (by decide +kernel) (by decide +kernel)
def ta22 (r : BlockRule.{0}) := mkTower1 r a22.val (mkCutChain _ [0,6] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a22.val.items; let b := xs.extract 0 6; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.even, .down, .interior, .interior, .aligned⟩ := by decide +kernel
example : ValidDecomp (ta22 rCarryNine) = true ∧ IsLocalCanonical (ta22 rCarryNine) = true ∧ (ta22 rCarryNine).cuts = [[0,6]] ∧ level1Of (ta22 rCarryNine) = ((BlockRule.coarsen a22.val.items 0 6 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta22 rNoCap) = true ∧ IsLocalCanonical (ta22 rNoCap) = true ∧ (ta22 rNoCap).cuts = [[0,6]] ∧ level1Of (ta22 rNoCap) = ((BlockRule.coarsen a22.val.items 0 6 .firstSegment).map fun x => [x]) := by decide +kernel
def a23 := mkZigzag [3,0,1,0,4,0,3,2] (by decide +kernel) (by decide +kernel)
def ta23 (r : BlockRule.{0}) := mkTower1 r a23.val (mkCutChain _ [0,6] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a23.val.items; let b := xs.extract 0 6; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.even, .down, .interior, .interior, .flat⟩ := by decide +kernel
example : ValidDecomp (ta23 rCarryNine) = true ∧ IsLocalCanonical (ta23 rCarryNine) = true ∧ (ta23 rCarryNine).cuts = [[0,6]] ∧ level1Of (ta23 rCarryNine) = ((BlockRule.coarsen a23.val.items 0 6 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta23 rNoCap) = true ∧ IsLocalCanonical (ta23 rNoCap) = true ∧ (ta23 rNoCap).cuts = [[0,6]] ∧ level1Of (ta23 rNoCap) = ((BlockRule.coarsen a23.val.items 0 6 .firstSegment).map fun x => [x]) := by decide +kernel
def a24 := mkZigzag [1,0,4,0,3,2] (by decide +kernel) (by decide +kernel)
def ta24 (r : BlockRule.{0}) := mkTower1 r a24.val (mkCutChain _ [0,4] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : let xs := a24.val.items; let b := xs.extract 0 4; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨.even, .down, .interior, .interior, .reversed⟩ := by decide +kernel
example : ValidDecomp (ta24 rCarryNine) = true ∧ IsLocalCanonical (ta24 rCarryNine) = true ∧ (ta24 rCarryNine).cuts = [[0,4]] ∧ level1Of (ta24 rCarryNine) = ((BlockRule.coarsen a24.val.items 0 4 .firstSegment).map fun x => [x]) := by decide +kernel
example : ValidDecomp (ta24 rNoCap) = true ∧ IsLocalCanonical (ta24 rNoCap) = true ∧ (ta24 rNoCap).cuts = [[0,4]] ∧ level1Of (ta24 rNoCap) = ((BlockRule.coarsen a24.val.items 0 4 .firstSegment).map fun x => [x]) := by decide +kernel
end Audit2479
