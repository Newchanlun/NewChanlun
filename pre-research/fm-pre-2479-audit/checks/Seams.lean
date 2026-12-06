import ChanExplore.UpperStageShape
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level
open ChanExplore.BlockExtreme ChanExplore.UpperStage
namespace Audit2479
local instance : Inhabited (Seg Int) := ⟨mkSegI .up 0 0 0⟩
theorem both {P : Type} [LinearOrder P] {xs : List (Seg P)} {m : Nat} (r : CutRow xs m)
    (a : Alternating xs) (j : Joined xs) (o : OddNonfinal r) (n : NoReversed r) :
    Alternating r.items ∧ SeamMonotone r.items :=
  ⟨(coarsen_alternating_iff_oddNonfinal r a).2 o,coarsen_seamMonotone_of_noReversed r j n⟩
def b := mkZigzag [0,3,1,2,1,3,0] (by decide) (by decide)
def t := mkTower1 rSameLevel0 b.val (mkCutChain _ [0,3,6] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : ValidDecomp t = true ∧ IsLocalCanonical t = true ∧
   ((level1Of t).map fun ys => ys.map fun u => (u.zigStart,u.zigEnd)) = some [(0,3),(3,0)] ∧
   b.val.items[2]!.zigEnd = 2 := by decide +kernel
def b2 := mkZigzag [0,4,2,4,2,6,5,14,10,12,8,9] (by decide) (by decide)
def t2 := mkTower1 rNoCap b2.val (mkCutChain _ [0,5,10] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : ValidDecomp t2 = true ∧ IsLocalCanonical t2 = true ∧
   ((level1Of t2).map fun ys => ys.map fun u => (u.zigStart,u.zigEnd)) = some [(0,6),(14,5)] := by decide +kernel
example :
   ((level1Of tower_B1_depth1_allOdd_breaks_d2_alt).map fun ys =>
     [(ys[0]!.dir,ys[0]!.zigStart,ys[2]!.zigEnd),(ys[3]!.dir,ys[3]!.zigStart,ys[5]!.zigEnd)]) =
   some [(.up,10,10),(.up,10,16)] := by decide +kernel
example : ¬ SeamMonotone (rowM1a row_B3_allOdd_netDir) := by
  apply not_seamMonotone_of_mid_down_jump (s0 := (rowM1a row_B3_allOdd_netDir)[0]!)
    (s1 := (rowM1a row_B3_allOdd_netDir)[1]!) (s2 := (rowM1a row_B3_allOdd_netDir)[2]!)
  all_goals decide +kernel
end Audit2479
