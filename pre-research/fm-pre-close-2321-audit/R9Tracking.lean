import Chan.Defs.Base.Instance
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
namespace R9Tracking
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
def bs : List (MergedBar Int) :=
  (([28,16,8,24,0,16,0,8,12,20,8,4,8,4,16,4,20,0,16,20,8,16,24] : List Int).zipIdx).map
    fun (v,i) => MergedBar.singleton ⟨v,v+3,by omega⟩ i
def rule := disjointFractalPenRule ⟨3,0,false⟩
def fs := scanLocalFractals bs
def st (n : Nat) := (fs.take n).foldl (penPivots.stepPivots fun a b => decide (ValidPenPair rule bs a b)) []
theorem rejected : fs[12].center = 17 ∧ st 13 = st 12 ∧
    ((st 12).map fun c => (c.first.1.center, c.laterRev.map (·.1.center))) = [(13,[]),(9,[]),(4,[6])] ∧
    ¬ ValidPenPair rule bs fs[5] fs[12] ∧ ValidPenPair ⟨3,0,false⟩ bs fs[5] fs[12] :=
  ⟨rfl,rfl,rfl,by decide,by decide⟩
end R9Tracking
