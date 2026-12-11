module

public import ChanLab.Proved.Base.MixedEntry.Bank

/-! 沿唯一路径找到两段真实前史答案相反的第一条共同后缀。 -/

@[expose] public section

namespace ChanLab.Base.TernaryResidual

open Chan.Defs.Order
namespace Bank
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem score : ∀ i : Fin 135, tag i = i.val := by decide +kernel

/-- 在树上遇到第一次原生读数不同，即返回当次同一条原始后缀。 -/
def firstDiff (f g:List B→Bool):Tree→Option (List B)
 | .leaf _=>none
 | .ask u yes no=>if f u=g u then if f u then firstDiff f g yes else firstDiff f g no else some u
theorem found (f g:List B→Bool) (t:Tree) (ne:observe f t≠observe g t):
    ∃z,firstDiff f g t=some z ∧ f z≠g z:=by
  have firstOK (f g:List B→Bool) (t:Tree):
      match firstDiff f g t with
      | none=>observe f t=observe g t
      | some z=>f z≠g z :=by
    induction t with
    | leaf _=>rfl
    | ask u y n iy ino=>
      by_cases eq:f u=g u
      · cases v:g u
        · simpa only [firstDiff,eq,v,ite_true,Bool.false_eq_true,ite_false,observe] using ino
        · simpa only [firstDiff,eq,v,ite_true,observe] using iy
      · simpa only [firstDiff,ite_eq_right eq] using eq
  have chk:=firstOK f g t
  cases v:firstDiff f g t with
  | none=>rw [v] at chk;exact False.elim (ne chk)
  | some z=>rw [v] at chk;exact ⟨z,rfl,chk⟩

def witness (i j:Fin 135):Option (List B):=firstDiff (fun z=>TernaryResidual.observe (prefixAt i++z)) (fun z=>TernaryResidual.observe (prefixAt j++z)) tree
theorem witnesses (i j:Fin 135) (ne:i≠j):∃z,witness i j=some z ∧ TernaryResidual.observe (prefixAt i++z)≠TernaryResidual.observe (prefixAt j++z):=by
  apply found (fun z=>TernaryResidual.observe (prefixAt i++z)) (fun z=>TernaryResidual.observe (prefixAt j++z)) tree
  exact fun bad=>ne (Fin.ext ((score i).symm.trans (bad.trans (score j))))

end Bank

end ChanLab.Base.TernaryResidual
