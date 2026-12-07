module
public import Active
public import LivePolicy
@[expose] public section
namespace R
open Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Signal.Collide Chan.Proofs.RhythmBasics Chan.Proofs.RhythmTimelineBasics
variable {P : Type _} [LinearOrder P]
variable (d : Decomposition P) (j : StrengthJudge P)
theorem fixed (p : RhythmPolicy) {c o : Nat} {e} (ha : rhythmAnchor? p d j c = some o)
    (he : d.reorigin? o = some e) : rhythmTimeline? p d j c = rhythmAt? e j c := by simp [rhythmTimeline?,ha,he]
theorem has (p : RhythmPolicy) (c : Nat) :
    (rhythmTimeline? p d j c).isSome = (rhythmAnchor? p d j c).isSome := by
  cases ha : rhythmAnchor? p d j c with
  | none => simp [rhythmTimeline?,ha]
  | some o =>
    obtain ⟨ho,hc,hp⟩ := spec _ _ _ ha
    have hb : o ≤ d.steps.length := by omega
    let e := reset d o hb
    have he : d.reorigin? o = some e := by simp [Decomposition.reorigin?,hb,e]
    rw [fixed _ _ _ ha he]
    rw [Option.isSome_some,Option.isSome_iff_ne_none]
    intro hn
    have g := (rhythmAt?_eq_none_iff _ _ _).mp hn
    have a := (constructionOutcome?_eq_none_iff _ _ _ _).mp g.1
    have b := (constructionOutcome?_eq_none_iff _ _ _ _).mp g.2
    change c < o ∨ d.steps.length < c ∨ firstPoint e j .up o = false at a
    change c < o ∨ d.steps.length < c ∨ firstPoint e j .down o = false at b
    simp [hit,firstPointAt,he] at hp
    grind
theorem supported (p : RhythmPolicy) (s : Dir) (c : Nat)
    (h : rhythmTimeline? p d j c = some (if s = .up then .bottom else .top)) : constructionActive d j s c = true := by
  cases ha : rhythmAnchor? p d j c with
  | none => simp [rhythmTimeline?,ha] at h
  | some o =>
    cases he : d.reorigin? o with
    | none => simp [rhythmTimeline?,ha,he] at h
    | some e =>
      rw [fixed _ _ _ ha he] at h
      have hi : inConstruction e j s c = true := by
        cases s
        · exact (rhythmAt?_eq_bottom_iff _ _ _).mp h
        · exact (rhythmAt?_eq_top_iff _ _ _).mp h
      have hf := (Seal.sideOfIn _ _ _ _ hi).1
      rw [(Seal.fields _ _ he).1] at hf
      exact (Seal.memberAct _ _ _ _).mpr ⟨o,(spec _ _ _ ha).1,by simpa [firstPointAt,he] using hf,e,he,hi⟩
theorem forcedEnd (s : Dir) (c : Nat) (hs : constructionActive d j s c = true) :
    ∃ t, constructionActive d j t c = true ∧ rhythmTimeline? .latestActive d j c = some (if t = .up then .bottom else .top) := by
  obtain ⟨o,ho,hp,e,he,hi⟩ := (Seal.memberAct _ _ _ _).mp hs
  have hv : originActive d j o c = true := by cases s <;> simp_all [originActive]
  obtain ⟨_,hc,_⟩ := liveInfo _ _ hv
  cases hl : live d j c with
  | none => have hh := (liveNone _ _ _).mp hl o ho; simp_all
  | some a =>
    have ha : rhythmAnchor? .latestActive d j c = some a := by rw [formula _ _ _ hc,hl]; rfl
    have h := (Seal.findLast _ _ _).mp hl
    obtain ⟨_,_,t,z,hz,hr,ht⟩ := liveInfo _ _ h.2.1
    refine ⟨t,(Seal.memberAct _ _ _ _).mpr ⟨a,h.1,hz,z,hr,ht⟩,?_⟩
    rw [fixed _ _ _ ha hr]
    cases t
    · exact (rhythmAt?_eq_bottom_iff _ _ _).mpr ht
    · exact (rhythmAt?_eq_top_iff _ _ _).mpr ht
theorem mid (c : Nat) :
    rhythmTimeline? .latestActive d j c = some .middle ↔
    (rhythmAnchor? .latestPoint d j c).isSome = true ∧ constructionActive d j .up c = false ∧ constructionActive d j .down c = false := by
  have hh := has d j .latestActive c
  have hn := noneAcross d j c .latestActive
  constructor
  · intro hr
    have notlive (s : Dir) : constructionActive d j s c = false := by
      cases h : constructionActive d j s c with
      | false => rfl
      | true =>
        obtain ⟨t,_,ht⟩ := forcedEnd _ _ _ _ h
        rw [hr] at ht; cases t <;> contradiction
    refine ⟨?_,notlive _,notlive _⟩
    cases h : rhythmAnchor? .latestPoint d j c with
    | none => rw [hn.mpr h, hr] at hh; contradiction
    | some _ => rfl
  · rintro ⟨hl,hu,hd⟩
    cases hr : rhythmTimeline? .latestActive d j c with
    | none =>
      have hna : rhythmAnchor? .latestActive d j c = none := by
        cases ha : rhythmAnchor? .latestActive d j c <;> simp_all
      rw [hn.mp hna] at hl; contradiction
    | some r =>
      cases r
      · have := supported d j .latestActive .up c hr; simp_all
      · rfl
      · have := supported d j .latestActive .down c hr; simp_all
theorem faithful (c : Nat) : FaithfulAt d j c (rhythmTimeline? .latestActive d j c) := by
  refine ⟨?_,?_,fun hu hd hl => (mid _ _ _).mpr ⟨hl,hu,hd⟩,?_⟩
  · intro hu hd
    obtain ⟨s,hs,h⟩ := forcedEnd _ _ _ _ hu
    cases s <;> simp_all
  · intro hd hu
    obtain ⟨s,hs,h⟩ := forcedEnd _ _ _ _ hd
    cases s <;> simp_all
  · intro hn; simp [rhythmTimeline?,(noneAcross _ _ _ _).mpr hn]
theorem unique (c : Nat) (h : ¬ (constructionActive d j .up c = true ∧ constructionActive d j .down c = true))
    {r} (hr : FaithfulAt d j c r) : r = rhythmTimeline? .latestActive d j c := by
  obtain ⟨a,b,e,f⟩ := hr
  obtain ⟨a',b',e',f'⟩ := faithful d j c
  cases hu : constructionActive d j .up c <;> cases hd : constructionActive d j .down c <;>
    cases ha : rhythmAnchor? .latestPoint d j c <;> simp_all
theorem agree (c : Nat) (hn : NoOverlap d j c) :
    rhythmAnchor? .latestPoint d j c = rhythmAnchor? .latestActive d j c := by
  by_cases hc : c ≤ d.steps.length
  · rw [formula _ _ _ hc]
    cases hl : live d j c with
    | none => rfl
    | some a =>
      obtain ⟨h1,hi,h2⟩ := (Seal.findLast _ _ _).mp hl
      obtain ⟨_,_,s,e,hp,he,hv⟩ := liveInfo _ _ hi
      apply (Seal.anchor _ _ _ _).mpr
      refine ⟨hc,h1,liveHit _ _ hi,?_⟩
      intro k hak hkc
      have mid := inConstruction_of_le e j s (show e.origin ≤ k by rw [(Seal.fields _ _ he).1];omega) hkc hv
      have no (t : Dir) : firstPointAt d j t k = false := by
        cases h : firstPointAt d j t k with
        | false => rfl
        | true => have h' := hn a k s t hak hkc hp h e he; simp_all
      exact ⟨no _,no _⟩
  · simp [rhythmAnchor?,show d.steps.length < c by omega]
theorem lineAgree (c : Nat) (h : NoOverlap d j c) :
    rhythmTimeline? .latestPoint d j c = rhythmTimeline? .latestActive d j c := by
  simp only [rhythmTimeline?,agree _ _ _ h]
end R
