module
import TO4.TwoLoss

open TO4 TO4.Paths
open ChanLab.Fin.Portfolio

/- 单重上界与可达性直接消费正式模块，只做特化，不重证。 -/
example (A V : ℚ) (hv : 0 ≤ V) : paidLoss A V ≤ A ∧ (paidLoss A V = A ↔ V = 0) := by
  simpa [paidLoss,loss] using
    lossBound {()} (fun _ => A) (fun _ (_ : Unit) => V) () (by simpa using hv)

example {Ω : Type*} (A : ℚ) (V : Ω → ℚ) (hV : ∀ w, 0 ≤ V w) :
    (∃ w, paidLoss A (V w) = A) ↔ ∃ w, V w = 0 := by
  calc
    _ ↔ ∃ w, loss {()} (fun _ => A) (fun _ z => V z) w = ∑ _ ∈ ({()} : Finset Unit), A := by
      simp only [paidLoss,loss,Finset.sum_singleton]
    _ ↔ ∃ w, ∀ j ∈ ({()} : Finset Unit), (fun (_ : Unit) z => V z) j w = 0 :=
      attainable {()} (fun _ => A) (fun _ w => V w) (by intro w _ _; exact hV w)
    _ ↔ _ := by simp

example (n : Nat) (α : ℚ) (N : Nat) (p X : ℚ) :
    (∀ V : ℚ, 0 ≤ V → paidLoss (n*α) V < N*(p-X)) ↔ n*α < N*(p-X) := allNet_iff ..

/- 逐行价格阈值与真状态相接；不在 tactic 里重新实现成交。 -/
example (u v : Bool) : let w := Exit.terminal u v
    optionLoss w < shareLoss w ↔ w.spot < 8 ∨ 77/3 < w.spot := terminal_iff ..

example : (∀ w ∈ ({dd,uu} : Finset Exit), paidLoss paid (optionNet w) < shareLoss w) := by
  apply (paired_iff _ (by simp) ..).mpr
  decide +kernel

#print axioms TO4.OptionClose.actualReceipt
#print axioms TO4.Stock.bothFull
#print axioms TO4.allNet_iff
#print axioms TO4.paired_iff
#print axioms TO4.Paths.original
#print axioms TO4.Paths.terminal_iff
#print axioms TO4.TwoLoss.crossed
