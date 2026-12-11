import CaseTower
import FiniteRank
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level
open R2.FinitePair R2.StreamDepth
namespace R2.FinitePair.Client
/-- 确认的是给定等距 101 档上的最深值，不将仅有上界的深度冒充可达。 -/
def deck (i:Fin 101):ℚ:=100+(i.val:ℚ)
theorem exactOn101 :
 (∃hs:List ℚ, (∀q∈hs,∃i:Fin 101,q=deck i) ∧ ∃s:Stage ℚ,
     PairTower 2 (Stage.bottom (closedTicks hs)) s ∧ s.items≠[]) ∧
 (∀(hs:List ℚ), (∀q∈hs,∃i:Fin 101,q=deck i) → ∀(d:Nat)(top:Stage ℚ),
 PairTower d (Stage.bottom (closedTicks hs)) top→top.items≠[]→d≤2):=by
 obtain ⟨onDeck,_,_,_,_,_,_,tw⟩:=Case92.exactTwo
 refine ⟨⟨Case92.history,onDeck,Case92.s2,tw,by simp [Case92.s2]⟩,?_⟩
 intro hs hg d top tw ne
 apply atMostTwo
 have hm:StrictMono deck:=by
   intro i j ij
   unfold deck
   have h:i.val<j.val:=ij
   exact add_lt_add_right (by exact_mod_cast h : (i.val:ℚ)<j.val) _
 exact tickBound hm hs (fun v hv=>by obtain ⟨i,h⟩:=hg v hv;exact ⟨i,h.symm⟩) tw ne
#print axioms exactOn101
#print axioms Img.realize
#print axioms Case92.exactTwo
end R2.FinitePair.Client
