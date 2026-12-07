module
public import NewCore
@[expose] public section
namespace T
open Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Signal.Collide Chan.Proofs.RhythmBasics Chan.Proofs.RhythmTimelineBasics
variable {P : Type _} [LinearOrder P]
variable (d : Decomposition P) (j : StrengthJudge P)
theorem fixed (p : RhythmPolicy P) {c o : Nat} {e} (ha : rhythmAnchor? p d j c = some o)
    (he : d.reorigin? o = some e) : rhythmTimeline? p d j c = rhythmAt? e j c := by simp [rhythmTimeline?,ha,he]
theorem has (p : RhythmPolicy P) (c : Nat) :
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
    simp [R.hit,firstPointAt,he] at hp
    grind
theorem supported (p : RhythmPolicy P) (s : Dir) (c : Nat)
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
theorem liveIsLatest (c a : Nat) (hi : originActive d j a c = true) (hn : NoOverlap d j c) :
    oldAnchor? d j c = some a := by
  obtain ⟨h1,hc,_⟩ := R.liveInfo _ _ hi
  obtain ⟨_,_,s,e,hp,he,hv⟩ := R.liveInfo _ _ hi
  apply (Seal.anchor _ _ _ _).mpr
  refine ⟨hc,h1,R.liveHit _ _ hi,?_⟩
  intro k hak hkc
  have mid := inConstruction_of_le e j s (show e.origin ≤ k by rw [(Seal.fields _ _ he).1];omega) hkc hv
  have no (t : Dir) : firstPointAt d j t k = false := by
    cases h : firstPointAt d j t k with
    | false => rfl
    | true => have h' := hn a k s t hak hkc hp h e he; simp_all
  exact ⟨no _,no _⟩
theorem agree (f : Fn P) (c) (h : NoOverlap d j c) :
    rhythmAnchor? .latestPoint d j c = rhythmAnchor? (.active f) d j c := by
  rcases choiceCases d j f c with eq | ⟨a,ha,hv⟩
  · rw [eq]; exact R.agree d j c h
  · rw [ha]; exact liveIsLatest d j c a hv h
theorem lineAgree (f : Fn P) (c) (h : NoOverlap d j c) :
    rhythmTimeline? .latestPoint d j c = rhythmTimeline? (.active f) d j c := by
  simp only [rhythmTimeline?,agree d j f c h]
theorem valid (f : Fn P) {c o k} (ha : rhythmAnchor? (.active f) d j c = some o)
    (hk : k ≤ c) (hv : originActive d j k c = true) : originActive d j o c = true := by
  rcases choiceCases d j f c with eq | ⟨a,h,hv'⟩
  · rw [eq] at ha
    obtain ⟨_,_,⟨h,_⟩|⟨h,_⟩⟩ := (ExactReview.old3Anchor?_latestActive_eq_some_iff _ _ _ _).mp ha
    · exact h
    · have hh := h k hk; simp_all
  · have h' := Option.some.inj (h.symm.trans ha); simpa [h'] using hv'
theorem endLive (f : Fn P) (c) (s : Dir) (hs : constructionActive d j s c = true) :
    ∃ t, constructionActive d j t c = true ∧
    rhythmTimeline? (.active f) d j c = some (if t = .up then .bottom else .top) := by
  obtain ⟨k,hk,_,e,he,hi⟩ := (Seal.memberAct _ _ _ _).mp hs
  have hv : originActive d j k c = true := by cases s <;> simp_all [originActive]
  have hem := R.liveInfo _ _ hv
  cases ha : rhythmAnchor? (.active f) d j c with
  | none =>
    have hl := (Seal.noAnchor _ _ _).mp ((noneAcross _ _ _ _).mp ha)
    have hhit := R.liveHit _ _ hv
    simp [R.hit] at hhit
    grind
  | some o =>
    obtain ⟨ho,_,t,z,hp,hz,ht⟩ := R.liveInfo _ _ (valid _ _ f ha hk hv)
    refine ⟨t,(Seal.memberAct _ _ _ _).mpr ⟨o,ho,hp,z,hz,ht⟩,?_⟩
    rw [fixed _ _ _ ha hz]
    cases t
    · exact (rhythmAt?_eq_bottom_iff _ _ _).mpr ht
    · exact (rhythmAt?_eq_top_iff _ _ _).mpr ht
end T
