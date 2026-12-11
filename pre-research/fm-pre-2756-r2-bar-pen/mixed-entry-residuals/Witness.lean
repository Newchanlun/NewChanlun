import Lower
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace MixedLower

/-- 在树上遇到第一次原生读数不同，即返回当次同一条原始后缀。 -/
def firstDiff (f g:List B→Bool):Tree→Option (List B)
 | .leaf _=>none
 | .ask u yes no=>if f u=g u then if f u then firstDiff f g yes else firstDiff f g no else some u
theorem firstOK (f g:List B→Bool) (t:Tree):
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

theorem found (f g:List B→Bool) (t:Tree) (ne:observe f t≠observe g t):
    ∃z,firstDiff f g t=some z ∧ f z≠g z:=by
  have chk:=firstOK f g t
  cases v:firstDiff f g t with
  | none=>rw [v] at chk;exact False.elim (ne chk)
  | some z=>rw [v] at chk;exact ⟨z,rfl,chk⟩

def witness (i j:Fin 135):Option (List B):=firstDiff (fun z=>native (prefixAt i++z)) (fun z=>native (prefixAt j++z)) tree
theorem witnesses (i j:Fin 135) (ne:i≠j):∃z,witness i j=some z ∧ native (prefixAt i++z)≠native (prefixAt j++z):=by
  apply found (fun z=>native (prefixAt i++z)) (fun z=>native (prefixAt j++z)) tree
  exact fun bad=>ne (Fin.ext ((score i).symm.trans (bad.trans (score j))))

theorem injects {S:Type} (initial:S) (step:S→B→S) (read:S→Bool)
    (aligned:∀w:List B,native w=read (w.foldl step initial)):
    Function.Injective (fun i:Fin 135=>(prefixAt i).foldl step initial):=by
  intro i j eq;by_contra bad
  obtain ⟨u,no⟩:=lower i j bad
  apply no
  change (prefixAt i).foldl step initial=(prefixAt j).foldl step initial at eq
  rw [aligned,aligned,List.foldl_append,List.foldl_append,eq]
#print axioms witnesses
#print axioms injects
end MixedLower
