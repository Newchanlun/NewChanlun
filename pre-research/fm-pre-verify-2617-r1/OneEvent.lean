import Chan.Proofs.PenStateMachine
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt
open Chan.Proofs.PenStateMachine
private def b (v i : Nat) : MergedBar Nat := .singleton ⟨v,v,Nat.le_refl v⟩ i
private def xs := [b 2 0, b 1 1]
private def y := b 2 2
example : (penPivots oldPenRule xs .preferEarlier).getLast? = none := by decide
example : ((penPivots oldPenRule (xs ++ [y]) .preferEarlier).getLast?.map
    fun g => g.center + 1) = some xs.length := by decide
example : oneEvent091 oldPenRule .preferEarlier xs y ⟨.up,.forming⟩ = false := by decide

