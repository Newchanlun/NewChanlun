import Delivery
namespace Joint
open FundFills

private theorem onePaid (c : ℚ) (hc : 0≤c) :
    fill venue (fresh (100+c)) ⟨.buy,1,100⟩ 100 1=1 := by
  apply (full_iff venue _ ⟨.buy,1,100⟩ 100 1).2
  exact ⟨by decide,by simpa [legal,venue,lot,crosses,fresh,cashMove,charge] using hc⟩

private theorem paid (b : Book) (s : Side) (p : ℚ) (d : Nat)
    (f : fill venue b ⟨s,1,p⟩ p d=1) : settle venue (ticket b s p) p d =
    ⟨post venue b s p 1,s,true,1,0,none⟩ := by
  cases s <;> simp [settle,ticket,command,beginRound,f]

private theorem seedFacts (c : ℚ) (hc : 0≤c) : (seed c 100).slow.cash=c ∧ (seed c 100).slow.shares=1 := by
  have dep : available (ticket (fresh (100+c)) .buy 100)
    (unused 100 (ticket (fresh 250) .buy 100) (cap 2 0))=1 := by
    change 2-fill venue (fresh 250) ⟨.buy,1,100⟩ 100 2=1;decide +kernel
  change (settle venue (ticket (fresh (100+c)) .buy 100) 100 _).book.cash=c ∧
    (settle venue (ticket (fresh (100+c)) .buy 100) 100 _).book.shares=1
  rw [dep]
  rw [paid _ _ _ _ (onePaid c hc)];simp [post,cashMove,charge,venue,fresh]

theorem actualDebit (c : ℚ) (hc : 0≤c) :
    let s:=(carried .addFast c).state.slow
    s.live=none ∧ s.first=.sell ∧ s.opened=1 ∧ s.returned=0 ∧ s.book.cash=c+142 := by
  have seedOk:=seedFacts c hc
  let b:=(seed c 100).slow
  have hh : fill venue b ⟨.sell,1,142⟩ 142 1=1 := by
    apply (full_iff venue b ⟨.sell,1,142⟩ 142 1).2
    refine ⟨by decide,?_⟩
    simpa [legal,crosses,venue,lot,cashMove,charge,b,seedOk] using (show 0≤c+142 by linarith)
  let s:=ticket b .sell 142
  have dep : available s (unused 142 (ticket (seed c 100).fast .buy 142) (cap 1 1))=1 := by rfl
  let a:=settle venue s 142 1
  change (settle venue s 142 _).live=none ∧ _
  have eq : (carried .addFast c).state.slow=a := by
    exact congrArg (settle venue s 142) dep
  change (carried .addFast c).state.slow.live=none ∧ _
  rw [eq]
  unfold a s;rw [paid b .sell 142 1 hh];simp [post,cashMove,charge,venue,b,seedOk]

def slowCanClose (π : Rule) (z : Bool) (c : ℚ) :=
  ∃ x, finalAt π z c=some x ∧ closed x.state.slow
theorem policyBuffer (c : ℚ) (hc : 0≤c) :
    (∀ z, slowCanClose rhythm z c) ↔ 3≤c := by
  let y:=(carried .addFast c).state
  have f:=actualDebit c hc
  change y.slow.live=none ∧ y.slow.first=.sell ∧ y.slow.opened=1 ∧ y.slow.returned=0 ∧ y.slow.book.cash=c+142 at f
  obtain ⟨live,side,n,r,money⟩:=f
  have U (z : Bool) : slowCanClose rhythm z c ↔
      closed (settle venue (command y.slow (.reverse (forkPrice z))) (forkPrice z) 1) := by
    have eq : finalAt rhythm z c=some ⟨.a,unwind y (forkPrice z)⟩ := by
      rw [finalActual,score];rfl
    unfold slowCanClose;rw [eq]
    simp only [Option.some.injEq,exists_eq_left']
    have fastSell : (command y.fast (.reverse (forkPrice z))).live=
        some ⟨.sell,1,forkPrice z⟩ := by
      change (command (settle venue (ticket (seed c 100).fast .buy 142) 142 1) _).live=_
      have fastEq : (seed c 100).fast=(seed 142 100).fast := by rfl
      rw [fastEq]
      cases z <;> decide +kernel
    have slowBuy : (command y.slow (.reverse (forkPrice z))).live=
        some ⟨.buy,1,forkPrice z⟩ := by
      simp [command,live,side,n,r,Side.flip]
    have dep : available (command y.slow (.reverse (forkPrice z)))
        (unused (forkPrice z) (command y.fast (.reverse (forkPrice z))) (cap 1 1))=1 := by
      simp [available,unused,fastSell,slowBuy,StockVoices.debit,cap]
    dsimp only [unwind,matchBook]
    rw [dep]
  simp_rw [U]
  exact buffer_iff y.slow live side n r money

#print axioms policyBuffer
end Joint
