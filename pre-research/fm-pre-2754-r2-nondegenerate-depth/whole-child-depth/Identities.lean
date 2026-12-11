import WholeDepth
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open R2.CanonDeep R2.StreamDepth R2.UniversalStream
namespace R2.WholeDeep
def counts (i:Nat) : List Nat→List Nat
| []=>[]
| j::rest=>(j-i)::counts j rest
theorem oneEach (i N:Nat) : counts i (allEnd i N)=List.replicate N 1 := by
  induction N generalizing i with
  | zero=>rfl
  | succ N ih=>simp [counts,allEnd,ih,List.replicate_succ]
/-- 同一价格历史、同一读法、每层里程碑的无界数量、每块在原始段表上的身份及子块数。 -/
theorem identities (k N:Nat) (hn:0<N) :
 let b:=Stage.bottom (base (clock k N))
 let s:=st (edge k) (9*N) (9^k)
 go k 0 b=some s ∧ ∃ ix fs,result k s=some (ix,fs) ∧ fs.length=N ∧
   counts 0 ix=List.replicate N 1 ∧
   ∀ j (hj:j<fs.length),
     s.raw[fs[j].first]?=some (j*width k) ∧ s.raw[fs[j].stop]?=some ((j+1)*width k) ∧
     classifyTrend fs[j]=some (flag j) := by
 intro b s
 obtain ⟨ge,_,fs,res,len,ms,_,al,_,kinds⟩:=oneMarket k N hn
 refine ⟨ge,_,fs,res,len,oneEach 0 _,?_⟩
 intro j hj
 have l:=al.start j hj
 have r:=al.stop j hj
 rw [ms] at l r
 rw [List.getElem?_eq_getElem (by simp [marks];omega),Option.some.injEq] at l
 rw [List.getElem?_eq_getElem (by simp [marks];omega),Option.some.injEq] at r
 simp only [marks,vl_get] at l r
 have wid:width k=9*9^k:=by simp [width,pow_succ,Nat.mul_comm]
 refine ⟨?_,?_,kinds j hj⟩
 · rw [←l];change (marks (9*N) (9^k))[j*9]?=_
   rw [List.getElem?_eq_getElem (by simp [marks];omega)]
   simp [marks,wid,Nat.mul_assoc]
 · rw [←r];change (marks (9*N) (9^k))[(j+1)*9]?=_
   rw [List.getElem?_eq_getElem (by simp [marks];omega)]
   simp [marks,wid,Nat.mul_assoc]
#print axioms identities
end R2.WholeDeep
