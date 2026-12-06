import ChanExplore.UpperStageShape
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level
open ChanExplore.BlockExtreme ChanExplore.UpperStage
namespace AuditNoCap
def b := mkZigzag [6,7,4,6,2,3,0,2,-2,-1,-4,-2,-6,-5] (by decide) (by decide)
def t := mkTower1 rNoCap b.val (mkCutChain _ [0,4,8,12] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
example : ValidDecomp t = true ∧ IsLocalCanonical t = true ∧
   ((level1Of t).map fun ys => ys.map fun s => (s.dir,s.range.lo,s.range.hi)) =
     some [(.up,2,7),(.up,-2,3),(.up,-6,-1)] := by decide +kernel
theorem threeBreaks : ∃ ys, level1Of t = some ys ∧ ¬ Alternating ys ∧ ¬ Joined ys ∧ ¬ SeamMonotone ys := by
  let ys := (level1Of t).getD []
  refine ⟨ys,rfl,?_,?_,?_⟩
  · intro a; exact a (n:=0) rfl rfl rfl
  · intro j; have h := j (n:=0) rfl rfl
    change (7 : Int) = -2 at h
    omega
  · apply not_seamMonotone_of_mid_up_drop (s0:=ys[0]) (s1:=ys[1]) (s2:=ys[2])
    all_goals decide +kernel
def b14 := mkZigzag [6,7,4,6,2,3,0,2,-2,-1,-4,-2,-6,-5,-6] (by decide) (by decide)
def t14 := mkTower1 rNoCap b14.val (mkCutChain _ [0,4,8,12] (by decide) (by decide) (by decide)) rfl (by decide +kernel)
theorem fourteen : ValidDecomp t14 = true ∧ IsLocalCanonical t14 = true ∧
    level1Of t14 = level1Of t := by decide +kernel
#print axioms threeBreaks
#print axioms fourteen
end AuditNoCap
