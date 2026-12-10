import Original
open Chan.Defs Chan.Defs.Order Chan.Defs.Base
namespace Chan.Exec
universe u
variable {P:Type u} [LinearOrder P]
theorem validPenPair_congr_take (r : PenRule) (bars₁ bars₂ : List (MergedBar P)) (n : Nat)
    (a b : LocalFractal P) (hpre : bars₁.take n = bars₂.take n) (hb : b.center < n) :
    ValidPenPair r bars₁ a b ↔ ValidPenPair r bars₂ a b := by
 by_cases hi:a.first+3≤b.first
 · have LE:a.center≤b.center:=by dsimp [LocalFractal.center];omega
   have len:a.center+(b.center-a.center+1)≤n:=by omega
   have pre (m:Nat) (hm:m≤n):bars₁.take m=bars₂.take m:=by
     simpa [List.take_take,Nat.min_eq_left hm] using congrArg (List.take m) hpre
   unfold ValidPenPair;rw [List.take_drop,List.take_drop,pre _ len]
 · simp [ValidPenPair,hi]
abbrev Edge (P:Type u) [LinearOrder P] := LocalFractal P→LocalFractal P→Bool
theorem linkRight {e₁ e₂:Edge P} {x:LocalFractal P} (he:∀a,e₁ a x=e₂ a x) (p:Option (PenPivotCluster P)):
 penPivots.linkPivot e₁ p x=penPivots.linkPivot e₂ p x:=by
 cases p <;> simp [penPivots.linkPivot,he]
theorem rewindRight {e₁ e₂:Edge P} {x:LocalFractal P} (he:∀a,e₁ a x=e₂ a x) (s:List (PenPivotCluster P)):
 penPivots.rewindPivots e₁ x s=penPivots.rewindPivots e₂ x s:=by
 match s with
 | []=>rfl
 | [p]=>simp [penPivots.rewindPivots,linkRight he]
 | p::q::t=>simp only [penPivots.rewindPivots,linkRight he,rewindRight he t]
termination_by s.length
theorem foldRight {e₁ e₂:Edge P} (l:List (LocalFractal P)) (s:List (PenPivotCluster P))
 (he:∀x∈l,∀a,e₁ a x=e₂ a x):
 l.foldl (penPivots.stepPivots e₁) s=l.foldl (penPivots.stepPivots e₂) s:=by
 induction l generalizing s with
 | nil=>rfl
 | cons x t ih=>
   have hx:=he x (by simp)
   have eq:penPivots.stepPivots e₁ s x=penPivots.stepPivots e₂ s x:=by
     cases s with
     | nil=>rfl
     | cons a st=>simp only [penPivots.stepPivots,linkRight hx,rewindRight hx]
   simp only [List.foldl_cons,eq]
   exact ih _ (fun y hy=>he y (List.mem_cons_of_mem _ hy))
#print axioms validPenPair_congr_take
end Chan.Exec
