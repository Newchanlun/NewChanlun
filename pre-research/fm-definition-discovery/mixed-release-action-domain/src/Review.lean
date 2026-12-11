import BoundConsumer
import BoundCover
import BoundSnapshot

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Base Chan.Defs.Limits
open Chan.Proofs.CanonicalTower R2.CanonDeep R2.StreamDepth R2.Nested R2.ND
open R2.Delayed R2.Whole R2.WholeDeep R2.LivePair R2.AllDepth R2.Bounded

namespace GPTBound

theorem firstSnapshot {d : Nat} (A : R2.Bounded.System d) (k i q : Nat) (hk : k<d) :
    (∃ r≤q, ∃ s, current A.tape r k=some s ∧ OnBooks s k i) ↔
      deadline k (21*(i+1))≤q := by
  constructor
  · rintro ⟨r,le,s,here,B⟩
    have last := B.cuts 2 (by decide)
    rw [show 2*i+2=2*(i+1) by omega,evenCut] at last
    obtain ⟨j,eq⟩ := List.getElem_of_getElem? last
    have member := List.getElem_mem (l:=R2.Whole.marks rule k s.items) j
    rw [eq] at member
    have room := (true_bounds rule k s.items).2 _ member
    rw [A.identify (by omega) here] at room
    simp only [st,items,vl_len] at room
    exact ((threshold k _ r (by omega)).1 room).trans le
  · intro le
    let n:=i+1
    let r:=deadline k (21*n)
    have pos : 0<21*n := by dsimp [n];omega
    obtain ⟨s,here,H,_⟩ := A.full r k n hk (by omega) (exactCount k _ pos)
    obtain ⟨b,ps,hb,hr,_,_,_,cells⟩ := H.ledger
    obtain ⟨u,hl,hright,hg,hf⟩ := cells i (by omega)
    refine ⟨r,le,s,here,?_,?_⟩
    · intro a ha
      rw [H.confirmed,List.getElem?_eq_getElem (by simp [bounds,n];omega)]
      simp only [bounds,vl_get]
    · rw [H.confirmed]
      exact ⟨b,ps,evens 0 n,u,hb,hr,hl,hright,hg,hf,(fixed_hit u.pg).2.2.1⟩

def savedCount (q k : Nat) := (readHistory (prefixOf Case92.two.tape q) k).length

theorem oneLap (q : Nat) (warm : 222≤q) :
    savedCount (q+882) 0 = savedCount q 0+42 ∧
    savedCount (q+882) 1 = savedCount q 1+2 := by
  have counts (r : Nat) (k : Nat) (hk : k<2) :
      savedCount r k=(r-((21^(k+1)-1)/2+2))/21^(k+1) := by
    rw [savedCount,Case92.two.actual r k hk]
    simpa only [R2.LivePair.ids,vl_len] using closedCount r (k+1)
  rw [counts _ 0 (by decide),counts _ 0 (by decide),counts _ 1 (by decide),counts _ 1 (by decide)]
  change (q+882-12)/21=(q-12)/21+42 ∧ (q+882-222)/441=(q-222)/441+2
  omega

-- 按实际已发身份重建事件。公式仅用于取样；被重建的是原 ascend 的返回值。
theorem fromRaw (q : Nat) :
    liftPrefix (Stage.bottom (closedTicks (prefixOf Case92.two.tape q)))
      (R2.LivePair.ids (R2.AllDepth.count q 1)) = current Case92.two.tape q 1 := by
  have e:=Case92.two.recalc q 0 (by decide)
  rw [Case92.two.actual q 0 (by decide),Case92.two.latestInput q 0 (by decide)] at e
  simp only [true_or,ite_true,Option.bind_some,pow_zero,R2.AllDepth.count] at e
  rw [Case92.two.geo]
  exact e

#print axioms firstSnapshot
#print axioms oneLap
#print axioms fromRaw
#print axioms R2.Bounded.fixed101
#print axioms R2.Bounded.anyFixedDepth
#print axioms R2.Bounded.System.firstProposal
#print axioms R2.Bounded.System.rereads
#print axioms R2.Bounded.Case92.alignedSnapshot
end GPTBound
