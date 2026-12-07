module
public import Chan.Defs.Signal.RhythmTimeline
namespace SealReplacement
open Chan.Defs.Alt Chan.Defs.Signal
universe u
variable {P : Type u} [LinearOrder P]
public section
theorem reorigin?_fields (d : Decomposition P) (o : Nat) {e : Decomposition P}
    (h : d.reorigin? o = some e) :
    e.origin = o ∧ e.steps = d.steps ∧ e.depth = d.depth ∧ e.rule = d.rule ∧
    e.marks = d.marks ∧ e.closingDir? = d.closingDir? ∧
    e.ledger.centers = d.ledger.centers := by
  unfold Decomposition.reorigin? at h
  split at h <;> cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end
end SealReplacement
