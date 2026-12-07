module
public import SealAux
public import SealProperties
@[expose] public section
namespace Seal
open Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Signal.Collide Chan.Proofs.RhythmBasics Chan.Proofs.RhythmTimelineBasics
universe u
variable {P : Type u} [LinearOrder P]
abbrev pt (d : Decomposition P) (j : StrengthJudge P) (k : Nat) :=
  firstPointAt d j .up k = true ∨ firstPointAt d j .down k = true
theorem ri (d : Decomposition P) (o : Nat) : (d.reorigin? o).isSome = true ↔ o ≤ d.steps.length := by
  by_cases h : o ≤ d.steps.length <;> simp [Decomposition.reorigin?, h]
theorem fields (d : Decomposition P) (o : Nat) {e : Decomposition P} (h : d.reorigin? o = some e) :
    e.origin = o ∧ e.steps = d.steps ∧ e.depth = d.depth ∧ e.rule = d.rule ∧ e.marks = d.marks ∧
      e.closingDir? = d.closingDir? ∧ e.ledger.centers = d.ledger.centers := by
  unfold Decomposition.reorigin? at h
  split at h <;> cases h
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem absorb (d : Decomposition P) (o k : Nat) {e : Decomposition P} (h : d.reorigin? o = some e) :
    e.reorigin? k = d.reorigin? k := by
  unfold Decomposition.reorigin? at h
  split at h <;> cases h
  rfl
theorem selfRestore (d : Decomposition P) : d.reorigin? d.origin = some d := by
  simp [Decomposition.reorigin?, d.ledger.originBounded]
theorem firstReset (d : Decomposition P) (j : StrengthJudge P) (o : Nat)
    {e : Decomposition P} (h : d.reorigin? o = some e) (s : Dir) (k : Nat) :
    firstPointAt e j s k = firstPointAt d j s k := by simp only [firstPointAt, absorb d o k h]
theorem atOrigin (d : Decomposition P) (j : StrengthJudge P) (s : Dir) :
    firstPointAt d j s d.origin = firstPoint d j s d.origin := by simp [firstPointAt,selfRestore]
theorem exclusive (d : Decomposition P) (j : StrengthJudge P) (k : Nat) :
    ¬ (firstPointAt d j .up k = true ∧ firstPointAt d j .down k = true) := by
  cases h : d.reorigin? k with
  | none => simp [firstPointAt,h]
  | some e => simpa [firstPointAt,h] using (fun h => side_exclusive e j k h.1 h.2 :
      ¬ (firstPoint e j .up k = true ∧ firstPoint e j .down k = true))
theorem bounded (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (k : Nat)
    (h : firstPointAt d j s k = true) : k ≤ d.steps.length := by
  by_contra hn
  simp [firstPointAt, Decomposition.reorigin?,hn] at h
theorem findLast (p : Nat → Bool) (c o : Nat) :
    (List.range (c+1)).reverse.find? p = some o ↔ o ≤ c ∧ p o = true ∧ ∀ k, o < k → k ≤ c → p k = false := by
  induction c with
  | zero =>
    cases h : p 0 <;> simp [List.find?_cons,h] <;> grind
  | succ c ih =>
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append, List.find?_cons]
    cases h : p (c+1) <;> simp [h,ih] <;> grind
theorem anchor (d : Decomposition P) (j : StrengthJudge P) (c o : Nat) :
    rhythmAnchor? d j c = some o ↔ c ≤ d.steps.length ∧ o ≤ c ∧ pt d j o ∧
      ∀ k, o < k → k ≤ c → firstPointAt d j .up k = false ∧ firstPointAt d j .down k = false := by
  unfold rhythmAnchor?
  split
  next hh => simp [show ¬ c ≤ d.steps.length by omega]
  next hh => simp [findLast, pt, show c ≤ d.steps.length by omega]
theorem noAnchor (d : Decomposition P) (j : StrengthJudge P) (c : Nat) :
    rhythmAnchor? d j c = none ↔ d.steps.length < c ∨
      ∀ k, k ≤ c → firstPointAt d j .up k = false ∧ firstPointAt d j .down k = false := by
  by_cases hh : d.steps.length < c
  · simp [rhythmAnchor?,hh]
  · simp [rhythmAnchor?,hh,List.find?_eq_none, Nat.lt_succ_iff]
theorem selfAnchor (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (k : Nat)
    (h : firstPointAt d j s k = true) : rhythmAnchor? d j k = some k := by
  apply (anchor _ _ _ _).mpr
  refine ⟨bounded _ _ _ _ h,le_rfl,?_,by intros; omega⟩
  cases s <;> simp_all [pt]
theorem monoAnchor (d : Decomposition P) (j : StrengthJudge P) {c c' o o' : Nat}
    (hc : c ≤ c') (h : rhythmAnchor? d j c = some o) (h' : rhythmAnchor? d j c' = some o') :
    o ≤ o' := by
  obtain ⟨_,h1,h2,_⟩ := (anchor _ _ _ _).mp h
  obtain ⟨_,_,_,hn⟩ := (anchor _ _ _ _).mp h'
  by_contra! hf
  obtain ⟨hu,hd⟩ := hn o hf (by omega)
  simp [pt,hu,hd] at h2
theorem resetAnchor (d : Decomposition P) (j : StrengthJudge P) (o : Nat)
    {e : Decomposition P} (h : d.reorigin? o = some e) (c : Nat) : rhythmAnchor? e j c = rhythmAnchor? d j c := by
  unfold Decomposition.reorigin? at h
  split at h <;> cases h
  rfl
theorem resetLine (d : Decomposition P) (j : StrengthJudge P) (o : Nat)
    {e : Decomposition P} (h : d.reorigin? o = some e) (c : Nat) : rhythmTimeline? e j c = rhythmTimeline? d j c := by
  unfold Decomposition.reorigin? at h
  split at h <;> cases h
  rfl
theorem lineFixed (d : Decomposition P) (j : StrengthJudge P) (c o : Nat) {e : Decomposition P}
    (ha : rhythmAnchor? d j c = some o) (he : d.reorigin? o = some e) :
    rhythmTimeline? d j c = rhythmAt? e j c := by simp [rhythmTimeline?,ha,he]
theorem some_iff (d : Decomposition P) (j : StrengthJudge P) (c : Nat) :
    (rhythmTimeline? d j c).isSome = true ↔ (rhythmAnchor? d j c).isSome = true := by
  cases h : rhythmAnchor? d j c with
  | none => simp [rhythmTimeline?,h]
  | some o =>
    obtain ⟨ho,hc,hev⟩ := anchor_bounds _ _ _ _ h
    simp [covered d j o c hev ho hc]
theorem atHit (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (k : Nat)
    (h : firstPointAt d j s k = true) :
    rhythmTimeline? d j k = some (if s = .up then .bottom else .top) := by
  have ha := selfAnchor _ _ _ _ h
  cases he : d.reorigin? k with
  | none => simp [firstPointAt,he] at h
  | some e =>
    have hf := (fields _ _ he).1
    rw [lineFixed _ _ _ _ ha he, ← hf]
    simp [firstPointAt,he] at h
    cases s
    · exact (rhythmAt?_origin_bottom_iff _ _).mpr (hf ▸ h)
    · exact (rhythmAt?_origin_top_iff _ _).mpr (hf ▸ h)
end Seal
