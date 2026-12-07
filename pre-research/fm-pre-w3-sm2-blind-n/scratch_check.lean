import Chan.Defs.Signal.RhythmTimeline

open Chan.Defs.Alt Chan.Defs.Signal

#check @Decomposition.reorigin?
#check @firstPointAt
#check @rhythmAnchor?
#check @rhythmTimeline?

section Sanity
universe u
variable {P : Type u} [LinearOrder P]

example (d : Decomposition P) (o : Nat) (h : d.steps.length < o) :
    d.reorigin? o = none := by
  simp [Decomposition.reorigin?, Nat.not_le.mpr h]

example (d : Decomposition P) (o : Nat) (h : o ≤ d.steps.length) :
    ((d.reorigin? o).map Decomposition.origin) = some o := by
  simp [Decomposition.reorigin?, Decomposition.origin, h]

example (d : Decomposition P) (o : Nat) (h : o ≤ d.steps.length)
    (d' : Decomposition P) (hd' : d.reorigin? o = some d') :
    d'.reorigin? o = some d' ∧ d'.steps = d.steps ∧ d'.depth = d.depth ∧ d'.marks = d.marks := by
  simp [Decomposition.reorigin?, h] at hd'
  subst hd'
  simp [Decomposition.reorigin?, h]

example (d : Decomposition P) (o₁ o₂ : Nat) (h₁ : o₁ ≤ d.steps.length) (d₁ : Decomposition P)
    (hd₁ : d.reorigin? o₁ = some d₁) :
    d₁.reorigin? o₂ = d.reorigin? o₂ := by
  simp [Decomposition.reorigin?, h₁] at hd₁
  subst hd₁
  simp [Decomposition.reorigin?]

example (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (h : d.steps.length < cut) :
    firstPointAt d judge side cut = false := by
  simp [firstPointAt, Decomposition.reorigin?, Nat.not_le.mpr h]

example (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (h : d.steps.length < cut) :
    rhythmAnchor? d judge cut = none ∧ rhythmTimeline? d judge cut = none := by
  simp [rhythmAnchor?, rhythmTimeline?, h]

example (d : Decomposition P) (o : Nat) (h : o ≤ d.steps.length) (d' : Decomposition P)
    (hd' : d.reorigin? o = some d') (judge : StrengthJudge P) (cut : Nat) :
    rhythmAnchor? d' judge cut = rhythmAnchor? d judge cut ∧
      rhythmTimeline? d' judge cut = rhythmTimeline? d judge cut := by
  simp [Decomposition.reorigin?, h] at hd'
  subst hd'
  simp [rhythmTimeline?, rhythmAnchor?, firstPointAt, Decomposition.reorigin?]

end Sanity
