import Relation
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order Chan.Proofs.PenStateMachine

def jump (ps : List Nat) (p : Nat) (s t : PenOnlineState) : Bool :=
  let bar : Nat → Nat → MergedBar Nat := fun v i => MergedBar.singleton ⟨v,v,Nat.le_refl v⟩ i
  let xs : List (MergedBar Nat) := ps.zipIdx.map fun (v,i) => bar v i
  let ys : List (MergedBar Nat) := xs ++ [bar p ps.length]
  decide (IsInclusionFree ys) &&
    penOnlineState oldPenRule xs .preferEarlier == some s &&
    penOnlineState oldPenRule ys .preferEarlier == some t

abbrev ue : PenOnlineState := ⟨.up,.extending⟩
abbrev de : PenOnlineState := ⟨.down,.extending⟩

example : jump [2,1,2] 0 ue de = true ∧ allowed091 ue de = false ∧ de.dir ≠ .up := by decide
example : jump [0,1,0] 2 de ue = true ∧ allowed091 de ue = false ∧ ue.dir ≠ .down := by decide
