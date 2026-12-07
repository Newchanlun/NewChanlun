namespace Collision
open Chan.Defs.Signal Chan.Defs.Alt
universe u
variable {P : Type u} [LinearOrder P]
theorem insideEq (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (k : Nat) :
    F.inConstruction d j s k = N.inConstruction d j s k := by
  unfold F.inConstruction N.inConstruction
  rw [← outcomeEq]
  cases F.constructionOutcome? d j s k with
  | none => rfl
  | some a => cases a <;> rfl
end Collision
