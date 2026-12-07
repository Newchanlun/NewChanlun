module
public import ExactReview
@[expose] public section
namespace T
open Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Signal.Collide Chan.Proofs.RhythmBasics Chan.Proofs.RhythmTimelineBasics
variable {P : Type _} [LinearOrder P]
abbrev Fn (P : Type _) [LinearOrder P] := Decomposition P → StrengthJudge P → Nat → Option Nat
variable (d : Decomposition P) (j : StrengthJudge P)
abbrev zero := reset d 0 (Nat.zero_le _)
abbrev pointList (c : Nat) := (List.range (c+1)).reverse.find? (fun k => firstPointAt d j .up k || firstPointAt d j .down k)
theorem asOld (c) (hc : c ≤ d.steps.length) : pointList d j c = old3Anchor? .latestPoint d j c := by
  simp [pointList,old3Anchor?,Nat.not_lt.mpr hc]
theorem form (f : Fn P) (c) (hc : c ≤ d.steps.length) (hn : ¬ R.hit d j c) :
    rhythmAnchor? (.active f) d j c =
      (match R.live d j c with
       | none => old3Anchor? .latestPoint d j c
       | some a =>
         match f (zero d) j c with
         | some k => if decide (k ≤ c) && originActive d j k c then some k else some a
         | none => some a) := by
  rw [← asOld d j c hc]
  have h0 : d.reorigin? 0 = some (zero d) := by simp [Decomposition.reorigin?,zero,reset]
  simp only [rhythmAnchor?, Nat.not_lt.mpr hc,ite_false,Bool.or_eq_true,
    show ¬ R.hit d j c from hn,h0,Option.bind_some]
  rfl
theorem pass (f : Fn P) (c o : Nat) (hn : ¬ R.hit d j c)
    (hf : f (zero d) j c = some o) (hv : originActive d j o c = true) :
    rhythmAnchor? (.active f) d j c = some o := by
  obtain ⟨ho,hc,_⟩ := R.liveInfo _ _ hv
  have ne : R.live d j c ≠ none := fun h => by have := (R.liveNone _ _ _).mp h o ho; simp_all
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp ne
  rw [form d j f c hc hn,ha,hf]
  simp [ho,hv]
theorem self (p : RhythmPolicy P) (s : Dir) (c : Nat) (h : firstPointAt d j s c = true) :
    rhythmAnchor? p d j c = some c := by
  cases p
  · exact Seal.selfAnchor _ _ _ _ h
  · have hc := Seal.bounded _ _ _ _ h
    cases s <;> simp [rhythmAnchor?,Nat.not_lt.mpr hc,h]
theorem choiceCases (f : Fn P) (c : Nat) :
    rhythmAnchor? (.active f) d j c = old3Anchor? .latestActive d j c ∨
    ∃ o, rhythmAnchor? (.active f) d j c = some o ∧ originActive d j o c = true := by
  by_cases hc : c ≤ d.steps.length
  · by_cases hn : R.hit d j c
    · left
      rcases hn with h | h
      all_goals exact (self _ _ _ _ _ h).trans (R.self _ _ _ _ _ h).symm
    · rw [R.formula _ _ _ hc]
      rw [form d j f c hc hn]
      cases h : R.live d j c with
      | none => left; rfl
      | some a =>
        cases v : f (zero d) j c with
        | none => left; simp [v]
        | some k =>
          by_cases ok : k ≤ c ∧ originActive d j k c = true
          · right; exact ⟨k,by simp [v,ok],ok.2⟩
          · left; simp [v,ok]
  · left; simp [rhythmAnchor?,old3Anchor?,show d.steps.length < c by omega]
theorem defaultEq (c : Nat) : rhythmAnchor? .latestActive d j c = old3Anchor? .latestActive d j c := by
  by_cases hc : c ≤ d.steps.length
  · by_cases hn : R.hit d j c
    · rcases hn with h|h
      all_goals exact (self _ _ _ _ _ h).trans (R.self _ _ _ _ _ h).symm
    · rw [R.formula _ _ _ hc]
      change rhythmAnchor? (.active _) d j c = _
      rw [form _ _ _ _ hc hn]
      cases R.live d j c <;> rfl
  · simp [rhythmAnchor?,old3Anchor?,show d.steps.length < c by omega]
theorem lineDefault (c) : rhythmTimeline? .latestActive d j c = old3Line? .latestActive d j c := by
  simp only [rhythmTimeline?,old3Line?,defaultEq]
theorem spec (p : RhythmPolicy P) {c o} (h : rhythmAnchor? p d j c = some o) :
    o ≤ c ∧ c ≤ d.steps.length ∧ R.hit d j o := by
  cases p with
  | latestPoint => exact R.spec d j .latestPoint h
  | active f =>
    rcases choiceCases d j f c with he|⟨k,hk,hv⟩
    · exact R.spec d j .latestActive (he ▸ h)
    · have hk' := Option.some.inj (hk.symm.trans h); subst k
      exact ⟨(R.liveInfo _ _ hv).1,(R.liveInfo _ _ hv).2.1,R.liveHit _ _ hv⟩
theorem noneAcross (p : RhythmPolicy P) (c) :
    rhythmAnchor? p d j c = none ↔ oldAnchor? d j c = none := by
  cases p with
  | latestPoint => rfl
  | active f =>
    rcases choiceCases d j f c with h | ⟨o,ha,hv⟩
    · rw [h]; exact R.noneAcross d j c .latestActive
    · obtain ⟨ho,hc,hp⟩ := spec d j _ ha
      rw [ha,Seal.noAnchor]
      simp [R.hit] at hp
      grind
end T
