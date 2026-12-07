import ChanTest.Closeout2322Regressions
open Chan.Defs.Limits ChanTest.Closeout2322Regressions.Paper
example (rs : StageReader ℚ rule) (B : Nat) :
    BoundedTerminationSpec rule rs (fun _ => True) B
      (fun (_ : Unit) _ => False) (fun _ _ => True) (fun _ _ => False) := by
  intro x hx n depth id hp
  exact False.elim hp
