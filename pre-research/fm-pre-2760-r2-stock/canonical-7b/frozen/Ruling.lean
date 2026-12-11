import Coupling
open Chan.Defs.Signal FundFills
namespace Fund7b
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- 从本轮卖出起取完整实际回报。方向、执行拍、成交价和实量均来自
    realRun 对外生报价／分配量的撮合，而非委托或终态差推测。 -/
def since (s : Spot) (n : Nat) := (logBrief s).filter (fun r=>decide (n≤r.1))
def ActualPair (v : Venue) (terms : Terms) (xs : List Offer) (s b t : Nat)
    (ps pb pT : ℚ) (qB nA nB : Nat) : Prop :=
  let q := terms.baseQty
  let state := fun a n => realRun v terms a (xs.take n)
  let a₀ := state .keepCash (s-1)
  let b₀ := state .reinvest (s-1)
  let aT := state .keepCash t
  let bT := state .reinvest t
  0<terms.capital ∧ 0<q ∧ 0<pT ∧ 0<pb ∧ pb<ps ∧ q<qB ∧
  a₀=b₀ ∧ cf a₀.book≤0 ∧ q≤a₀.book.shares ∧
  since aT s = [(s,.sell,ps,q),(b,.rebuy,pb,q),(t,.exit,pT,nA)] ∧
  since bT s = [(s,.sell,ps,q),(b,.rebuy,pb,qB),(t,.exit,pT,nB)] ∧
  0<nA ∧ 0<nB ∧ aT.book.shares=0 ∧ bT.book.shares=0 ∧
  aT.live=none ∧ bT.live=none

/-- 零费、一轮全额再投资的实际退出特例；任意价格、深度、切点、初资、基础股数和双边手数。
    若对一般多轮、可分股全称断言成立，必也适用于这里买得完完整整若干手的一轮。 -/
def SharesDominateAtSellPointR : Prop :=
  ∀ (v : Venue) (terms : Terms) (xs : List Offer) (k s b t cs cb ct : Nat)
      (ps pb pT : ℚ) (qB nA nB : Nat),
    (∀ sd x, v.fee sd x=0) → StructuralExit (xs.map Offer.price) k s b t cs cb ct →
    ActualPair v terms xs s b t ps pb pT qB nA nB → (qB:ℚ)*pb=terms.baseQty*ps →
    wealth (realRun v terms .keepCash (xs.take t)).book pT ≤
      wealth (realRun v terms .reinvest (xs.take t)).book pT

theorem realPairFree : ActualPair zeroVenue (termsFor .free) market 48 75 134 24 15 9 800 600 900 := by
  unfold ActualPair; dsimp only; repeat' apply And.intro <;> decide +kernel

theorem realPairStandard : ActualPair feeVenue (termsFor .standard) market 48 75 134 24 15 9 700 600 800 := by
  unfold ActualPair; dsimp only; repeat' apply And.intro <;> decide +kernel

theorem refuteOfScan (absent : ∀ n, 76≤n → n<134 → cutsFor 1 (pre n)=[]) :
    ¬ SharesDominateAtSellPointR := by
  intro h
  have gen := commonTape absent
  have same : (trace prices).map Offer.price = prices := by
    rw [gen]
    decide +kernel
  have geom : StructuralExit ((trace prices).map Offer.price) 1 48 75 134 5 8 15 := by
    rw [same]; exact concreteGeometry absent
  have real : ActualPair zeroVenue (termsFor .free) (trace prices) 48 75 134 24 15 9 800 600 900 := by
    rw [gen]; exact realPairFree
  have H := h zeroVenue (termsFor .free) (trace prices) 1 48 75 134 5 8 15 24 15 9 800 600 900
    (fun _ _ => rfl) geom real (by decide +kernel)
  rw [gen] at H
  exact (by decide +kernel : ¬ wealth (account .free .keepCash 134).book 9 ≤
    wealth (account .free .reinvest 134).book 9) H

end Fund7b
