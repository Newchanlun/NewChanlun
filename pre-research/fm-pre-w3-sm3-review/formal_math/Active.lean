module
public import DomainProof
@[expose] public section
namespace R
open Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Signal.Collide Chan.Proofs.RhythmBasics Chan.Proofs.RhythmTimelineBasics
variable {P : Type _} [LinearOrder P]
variable (d : Decomposition P) (j : StrengthJudge P)
abbrev hit (o : Nat) := firstPointAt d j .up o = true ∨ firstPointAt d j .down o = true
abbrev live (c : Nat) := ((List.range (c+1)).reverse.find? (fun k => originActive d j k c))
theorem liveInfo {o c : Nat} (h : originActive d j o c = true) :
    o ≤ c ∧ c ≤ d.steps.length ∧ ∃ s e, firstPointAt d j s o = true ∧ d.reorigin? o = some e ∧ inConstruction e j s c = true := by
  cases he : d.reorigin? o with
  | none => simp [originActive,he] at h
  | some e =>
    have f := Seal.fields _ _ he
    have aux (s : Dir) (hv : inConstruction e j s c = true) :
        o ≤ c ∧ c ≤ d.steps.length ∧ firstPointAt d j s o = true := by
      have hh := (inConstruction_iff _ _ _ _).mp hv
      have hnot := mt (constructionOutcome?_eq_none_iff e j s c).mpr (show constructionOutcome? e j s c ≠ none by simp [hh])
      have hf := (Seal.sideOfIn _ _ _ _ hv).1
      rw [f.1] at hf
      simp [firstPointAt,he,hf]
      grind
    simp [originActive,he] at h
    rcases h with h|h
    · obtain ⟨a,b,g⟩ := aux .up h; exact ⟨a,b,.up,e,g,rfl,h⟩
    · obtain ⟨a,b,g⟩ := aux .down h; exact ⟨a,b,.down,e,g,rfl,h⟩
theorem liveHit {o c : Nat} (h : originActive d j o c = true) : hit d j o := by
  obtain ⟨_,_,s,e,h,_,_⟩ := liveInfo _ _ h
  cases s <;> simp_all [hit]
theorem liveNone (c : Nat) : live d j c = none ↔ ∀ k ≤ c, originActive d j k c = false := by
  simp [live,List.find?_eq_none,Nat.lt_succ_iff]
theorem formula (c : Nat) (hc : c ≤ d.steps.length) :
    rhythmAnchor? .latestActive d j c = (live d j c).or (rhythmAnchor? .latestPoint d j c) := by
  simp [rhythmAnchor?,Nat.not_lt.mpr hc,live,originActive]
theorem noneAcross (c : Nat) (p : RhythmPolicy) :
    rhythmAnchor? p d j c = none ↔ rhythmAnchor? .latestPoint d j c = none := by
  cases p
  · rfl
  by_cases hc : c ≤ d.steps.length
  · rw [formula _ _ _ hc]
    cases hl : live d j c with
    | none => simp
    | some o =>
      have hk := (Seal.findLast _ _ _).mp hl
      have hp := liveHit _ _ hk.2.1
      change _ ↔ oldAnchor? d j c = none
      rw [Seal.noAnchor]
      simp_all [hit]
      grind
  · simp [rhythmAnchor?,show d.steps.length < c by omega]
theorem spec (p : RhythmPolicy) {c o : Nat} (h : rhythmAnchor? p d j c = some o) :
    o ≤ c ∧ c ≤ d.steps.length ∧ hit d j o := by
  have point {o} (h : oldAnchor? d j c = some o) := (Seal.anchor _ _ _ _).mp h
  cases p
  · have a := point h; exact ⟨a.2.1,a.1,a.2.2.1⟩
  by_cases hc : c ≤ d.steps.length
  · rw [formula _ _ _ hc] at h
    cases hl : live d j c with
    | none => rw [hl] at h; have a := point h; exact ⟨a.2.1,a.1,a.2.2.1⟩
    | some a =>
      rw [hl] at h
      have hao : a = o := Option.some.inj h
      subst a
      have ha := (Seal.findLast _ _ _).mp hl
      exact ⟨ha.1,hc,liveHit _ _ ha.2.1⟩
  · simp [rhythmAnchor?,show d.steps.length < c by omega] at h
theorem atStart (s : Dir) (o : Nat) (h : firstPointAt d j s o = true) : originActive d j o o = true := by
  cases he : d.reorigin? o with
  | none => simp [firstPointAt,he] at h
  | some e =>
    have ho := (Seal.fields _ _ he).1
    have hp : firstPoint e j s e.origin = true := by simpa [firstPointAt,he,ho] using h
    simp only [originActive,he,Option.any_some,Bool.or_eq_true]
    cases s
    · left; rw [← ho]; exact (rhythmAt?_eq_bottom_iff _ _ _).mp ((rhythmAt?_origin_bottom_iff _ _).mpr hp)
    · right; rw [← ho]; exact (rhythmAt?_eq_top_iff _ _ _).mp ((rhythmAt?_origin_top_iff _ _).mpr hp)
theorem self (p : RhythmPolicy) (s : Dir) (o : Nat) (h : firstPointAt d j s o = true) :
    rhythmAnchor? p d j o = some o := by
  cases p
  · exact Seal.selfAnchor _ _ _ _ h
  rw [formula _ _ _ (Seal.bounded _ _ _ _ h)]
  have hl : live d j o = some o := (Seal.findLast _ _ _).mpr ⟨le_rfl,atStart _ _ _ _ h,by intros; omega⟩
  rw [hl]; rfl
end R
