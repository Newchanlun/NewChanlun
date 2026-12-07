namespace Collision
open Chan.Defs.Signal Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
universe u
variable {P : Type u} [LinearOrder P]
def outF : F.ConstructionOutcome → N.ConstructionOutcome
  | .constructing => .forming | .failed => .failed | .completed => .completed
def outN : N.ConstructionOutcome → F.ConstructionOutcome
  | .forming => .constructing | .failed => .failed | .completed => .completed
theorem outLeft (x) : outN (outF x) = x := by cases x <;> rfl
theorem outRight (x) : outF (outN x) = x := by cases x <;> rfl
def rhF : F.Rhythm → N.Rhythm
  | .bottom => .bottom | .middle => .middle | .top => .top
def rhN : N.Rhythm → F.Rhythm
  | .bottom => .bottom | .middle => .middle | .top => .top
theorem rhLeft (x) : rhN (rhF x) = x := by cases x <;> rfl
theorem rhRight (x) : rhF (rhN x) = x := by cases x <;> rfl
end Collision
