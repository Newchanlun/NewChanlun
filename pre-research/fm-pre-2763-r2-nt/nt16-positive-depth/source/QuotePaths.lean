import Clock
import DepthClock
import Execution
open Chan.Defs Chan.Defs.Alt Chan.Defs.Limits Chan.Defs.Signal
namespace NT16Depth
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4096

/-- t=74 起，两条路径都逐拍交替在 11.40、11.45，绝不以停牌或平价作反例。 -/
def extend (ps : List ℚ) : InfPath ℚ :=
  fun i => ps[i]?.getD (if i % 2 = 0 then 57/5 else 229/20)
abbrev bad := extend counter
abbrev good := extend calibration

theorem sharedClock :
    prefixOf bad 74 = counter ∧ prefixOf good 74 = calibration ∧
    bad 72 = 58/5 ∧ good 72 = 58/5 ∧ bad 73 = 23/2 ∧ good 73 = 13 := by decide +kernel

theorem tailQuotes (ps : List ℚ) (hl : ps.length = 74) {i : Nat} (hi : 74 ≤ i) :
    0 < extend ps i ∧ extend ps i < 23/2 ∧ extend ps i ≠ extend ps (i+1) := by
  have a : ps.length ≤ i := by omega
  have b : ps.length ≤ i+1 := by omega
  simp only [extend,List.getElem?_eq_none a,List.getElem?_eq_none b,Option.getD_none]
  rcases Nat.mod_two_eq_zero_or_one i with h|h <;> simp [h,Nat.add_mod] <;> norm_num

theorem strictlyBelowSamePoint {i : Nat} (hi : 72 < i) :
    0 < bad i ∧ bad i < bad 72 ∧ bad i ≠ bad (i+1) := by
  by_cases eq : i = 73
  · subst i; decide +kernel
  · obtain ⟨pos,lt,ne⟩ := tailQuotes counter timestamps.2.1 (i:=i) (by omega)
    have low : (23/2 : ℚ) < bad 72 := by decide +kernel
    exact ⟨pos,lt.trans low,ne⟩

/-- 两张同一报价端点、同一确认拍的真实三买账，给相反的模态价格结论。 -/
theorem split :
    ((Fund7a.read 1 (prefixOf bad 74)).any (fun d => isThirdBuy d 8) = true) ∧
    ((Fund7a.read 1 (prefixOf good 74)).any (fun d => isThirdBuy d 8) = true) ∧
    (¬ NT16Clock.ForcedHigher bad 74 72) ∧ NT16Clock.ForcedHigher good 74 72 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [sharedClock.1]; decide +kernel
  · rw [sharedClock.2.1]; decide +kernel
  · rw [NT16Clock.forced_iff_seen _ (by decide)]
    rintro ⟨e,he,_,higher⟩
    exact (not_lt_of_ge (strictlyBelowSamePoint he).2.1.le) higher
  · apply (NT16Clock.forced_iff_seen _ (by decide)).2
    exact ⟨73,by decide,by decide,by decide +kernel⟩

/-- 反例一次性把首次读取、真实正层、同一 raw 的原报价及无限坏路径接在一起。 -/
theorem refutation :
    ∃ (x : InfPath ℚ) (n p r : Nat),
      hits (prefixOf x n) = [(1,8,r,p)] ∧
      (earlier (prefixOf x n) p n = true ∧ ∀ m < n, earlier (prefixOf x n) p m = false) ∧
      (Fund7a.read 1 (prefixOf x n)).any (fun d => isThirdBuy d 8) = true ∧
      ¬ (∃ e, p < e ∧ e < n ∧ x p < x e) ∧
      (∀ e > p, 0 < x e ∧ x e < x p ∧ x e ≠ x (e+1)) := by
  refine ⟨bad,74,72,71,?_,?_,?_,?_,fun _ h => strictlyBelowSamePoint h⟩
  · rw [sharedClock.1]; exact candidateRows.2.1
  · rw [sharedClock.1]; exact firstRead _ (Or.inr rfl)
  · exact split.1
  · exact fun h => split.2.2.1 ((NT16Clock.forced_iff_seen _ (by decide)).2 h)

/-- 对照：在已公布的第74笔，用其现价从新资金买，不把几何点的过去价格当委托价。
    Fund 的真实 step 先问策略，后揭示本笔可分量。信号与掩码只依赖已见历史及当下价。 -/
def atConfirmation : FundFills.Policy := fun t q _ =>
  if t.seen.length = 73 && visible (Fund7a.inHand t q) 72 then .start 100 q else .wait
def cashStart : FundFills.Tape := ⟨FundFills.beginRound (FundFills.fresh 2000) .buy,[]⟩
def execute (ps : List ℚ) := FundFills.run Fund7a.venue atConfirmation cashStart (Fund7a.ticks ps)
def fillRow (t : FundFills.Tape) :=
  (t.seen.length,t.state.opened,t.state.book.shares,t.state.book.bought,t.state.book.fees,t.state.book.cash)

theorem fillsAndFuture :
    fillRow (execute (calibration.take 73)) = (73,0,0,0,0,2000) ∧
    fillRow (execute calibration) = (74,100,100,1300,5,695) ∧
    fillRow (execute (counter.take 73)) = (73,0,0,0,0,2000) ∧
    fillRow (execute counter) = (74,100,100,1150,5,845) ∧
    (∀ e > 73, bad e < bad 73 ∧ good e < good 73) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro e he
  have b := (tailQuotes counter timestamps.2.1 (i:=e) (by omega)).2.1
  have g := (tailQuotes calibration timestamps.1 (i:=e) (by omega)).2.1
  exact ⟨by simpa only [sharedClock.2.2.2.2.1] using b,
    g.trans (by decide +kernel : (23/2 : ℚ) < good 73)⟩

#print axioms sharedClock
#print axioms strictlyBelowSamePoint
#print axioms split
#print axioms refutation
#print axioms fillsAndFuture
end
end NT16Depth
