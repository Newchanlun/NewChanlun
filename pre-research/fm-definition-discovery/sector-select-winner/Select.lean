import Choose
set_option linter.unusedSectionVars false
namespace Pick
open Regroup
variable {I K : Type} [LinearOrder I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (m : Market I K)
def chooseOne (b : Mode) {S : Finset I} (t : Regroup.Tree S) : Option I :=
  let w := wins m b t
  if h : w.Nonempty then some (w.min' h) else none
theorem chosen (b : Mode) {S : Finset I} (t : Regroup.Tree S) {i : I} (h : chooseOne m b t=some i) :
    i∈S ∧ path m b t i := by
  unfold chooseOne at h; dsimp only at h
  split at h
  · rename_i ne; obtain rfl := Option.some.inj h
    exact (winSpec m b t _).mp (Finset.min'_mem _ ne)
  · contradiction
theorem emptyChoice (b : Mode) {S : Finset I} (t : Regroup.Tree S) : chooseOne m b t=none ↔ ¬live m b t := by
  rw [←nonemptyWins]; unfold chooseOne; dsimp only; split <;> rename_i h <;> simp [h]
theorem weakReturns {S : Finset I} (t : Regroup.Tree S) : ∃ i∈S, chooseOne m .weak t=some i ∧ path m .weak t i := by
  cases e : chooseOne m .weak t with
  | none => exact ((emptyChoice m _ t).mp e (weakWinner m t)).elim
  | some i => have h := chosen m _ t e; exact ⟨i,h.1,rfl,h.2⟩
end Pick
