import CaseRead
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level
open R2.WholeDeep R2.CanonDeep R2.StreamDepth R2.Nested R2.Directional R2.ND
namespace R2.FinitePair.Case92
set_option maxHeartbeats 8000000
set_option maxRecDepth 64000
private theorem stages (s t u:Stage ℚ) (h:rise 0 s=some t) (h':rise 1 t=some u):stageAt s 1=some t ∧ stageAt s 2=some u:=by
 have e:stageAt s 1=some t:=h
 exact ⟨e,by rw [stageAt,e];exact h'⟩
private theorem combine2 (s t u:Stage ℚ) (l:PairStep s t) (r:PairStep t u):PairTower 2 s u:=
 PairTower.succ l (PairTower.succ r (PairTower.zero _))
private theorem embeds {N M:Nat} (h:N≤M) (raw:List ℚ)
 (q:∀v∈raw,∃i:Fin N,v=100+(i.val:ℚ)):∀v∈raw,∃i:Fin M,v=100+(i.val:ℚ):=by
 intro v hv;obtain ⟨i,eq⟩:=q v hv;exact ⟨⟨i.val,lt_of_lt_of_le i.isLt h⟩,eq⟩
theorem exactTwo :
 (∀v∈history,∃i:Fin 101,v=100+(i.val:ℚ)) ∧
 history.length=443 ∧ base.items.length=441 ∧ SignedRow 0 21 base ∧ SignedRow 1 1 s1 ∧
 stageAt base 1=some s1 ∧ stageAt base 2=some s2 ∧ PairTower 2 base s2:=by
 have one:PairStep base s1:=@actualStep base s1 0 21 _ read0 grow0
 have two:PairStep s1 s2:=@actualStep s1 s2 1 1 _ read1 grow1
 have eq:=stages base s1 s2 go0 go1
 exact ⟨embeds (by decide : 92≤101) history grid,by decide +kernel,nBottom,read0,read1,eq.1,eq.2,combine2 base s1 s2 one two⟩
#print axioms exactTwo
end R2.FinitePair.Case92
