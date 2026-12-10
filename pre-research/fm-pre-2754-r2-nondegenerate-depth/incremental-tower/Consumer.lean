import OnlineEvents
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Proofs.CanonicalTower
open ChanLab.Tower R2.CanonDeep R2.StreamDepth
namespace R2.IncTower
theorem sharedRows (d e k:Nat) (hd:k<d) (he:k<e) (h:List ℚ):
 line (observe d h).cells k=line (observe e h).cells k:=by rw [everyRow _ _ _ hd,everyRow _ _ _ he]
theorem reachableHit {P:Type} [LinearOrder P] {K:Option Nat} (s:Cell P) (x:Token P)
 (xs:List (Seg P)) (fit:R2.RowOne.Fit xs s.cur)
 (hit:s.cur.off<(R2.RowZero.feed K s.cur x.1).off):
 ∃c:Seg P, (pass K s x).2=some (c,x.2) ∧
   BlockRule.coarsen (xs++[x.1]) s.cur.off (xs++[x.1]).length .firstSegment=some c := by
 rcases (R2.RowOne.stepFit K fit x.1).2 with ⟨same,_⟩|⟨_,j,_,c,f,b⟩
 · omega
 · exact ⟨c,by simp [pass,hit,f],j ▸ b⟩
/-- 复用已证明的行情生成器；只消费其结果，不对通用算法添加活性假设。 -/
theorem consumeMilestone (d k N:Nat) (hk:k<d) (hn:0<N):
 ids (observe d (prefixOf (pathAt k) (R2.StreamDepth.clock k N))).cells k =
 vlist N (fun j=>(j*width k,j*width k+width k)) := by
 unfold ids;rw [everyRow d _ k hk];exact readersMilestone k N hn
def threeBefore:=prefixOf (pathAt 2) 730
def threeEvent :=
 let s:=observe 3 threeBefore
 let next:=push s ((pathAt 2) 730)
 (delta s.cells next.cells 0,delta s.cells next.cells 1,delta s.cells next.cells 2)
theorem thirdAt731 :
 ids (observe 3 (prefixOf (pathAt 2) 731)).cells 2=[(0,729)] := by
 exact consumeMilestone 3 2 1 (by decide) (by decide)
#eval threeEvent
#print axioms consumeMilestone
end R2.IncTower
