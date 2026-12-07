module
public import NewRead
@[expose] public section
namespace T
open Chan.Defs.Alt Chan.Defs.Signal Chan.Proofs.RhythmBasics Chan.Proofs.RhythmTimelineBasics
variable {P : Type _} [LinearOrder P]
variable (d : Decomposition P) (j : StrengthJudge P)
def findSide (s : Dir) (c : Nat) := (List.range (c+1)).find? fun k =>
  (d.reorigin? k).any fun e => inConstruction e j s c
theorem selectSide (s : Dir) (c : Nat) (ha : constructionActive d j s c = true) :
    ∃ o e, findSide d j s c = some o ∧ d.reorigin? o = some e ∧ inConstruction e j s c = true := by
  obtain ⟨k,hk,_,e,he,hi⟩ := (Seal.memberAct _ _ _ _).mp ha
  cases h : findSide d j s c with
  | none =>
    unfold findSide at h
    have hn := List.find?_eq_none.mp h k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
    simp [he,hi] at hn
  | some o =>
    have hp := List.find?_some h
    change (d.reorigin? o).any (fun e => inConstruction e j s c) = true at hp
    cases hz : d.reorigin? o with
    | none => simp [hz] at hp
    | some z => exact ⟨o,z,rfl,hz,by simpa [hz] using hp⟩
theorem repr (r : Nat → Option Rhythm)
    (hf : ∀ c, FaithfulAt d j c (r c))
    (hb : ∀ c, firstPointAt d j .up c = true → r c = some .bottom)
    (ht : ∀ c, firstPointAt d j .down c = true → r c = some .top)
    (hboth : ∀ c, constructionActive d j .up c = true → constructionActive d j .down c = true →
       r c = some .bottom ∨ r c = some .top) :
    ∃ f : Fn P, ∀ c, rhythmTimeline? (.active f) d j c = r c := by
  let f : Fn P := fun _ _ c =>
    if r c = some .bottom then findSide d j .up c else findSide d j .down c
  refine ⟨f, fun c => ?_⟩
  by_cases both : constructionActive d j .up c = true ∧ constructionActive d j .down c = true
  · by_cases hit : R.hit d j c
    · rcases hit with h | h
      · rw [hb _ h]
        have a := self d j (.active f) .up c h
        have l := self d j .latestPoint .up c h
        have eq : rhythmTimeline? (.active f) d j c = rhythmTimeline? .latestPoint d j c := by simp [rhythmTimeline?,a,l]
        exact eq.trans (Seal.atHit d j .up c h)
      · rw [ht _ h]
        have a := self d j (.active f) .down c h
        have l := self d j .latestPoint .down c h
        have eq : rhythmTimeline? (.active f) d j c = rhythmTimeline? .latestPoint d j c := by simp [rhythmTimeline?,a,l]
        exact eq.trans (Seal.atHit d j .down c h)
    · have side (s : Dir) (hs : constructionActive d j s c = true)
          (hh : f (zero d) j c = findSide d j s c) :
          rhythmTimeline? (.active f) d j c = some (if s = .up then .bottom else .top) := by
        obtain ⟨o,e,ho,he,hi⟩ := selectSide d j s c hs
        have hv : originActive d j o c = true := by cases s <;> simp_all [originActive]
        rw [fixed _ _ _ (pass d j f c o hit (hh.trans ho) hv) he]
        cases s
        · exact (rhythmAt?_eq_bottom_iff _ _ _).mpr hi
        · exact (rhythmAt?_eq_top_iff _ _ _).mpr hi
      rcases hboth c both.1 both.2 with h | h
      · rw [h]; exact side .up both.1 (by simp [f,h])
      · rw [h]; exact side .down both.2 (by simp [f,h])
  · exact (unique _ _ f c both (hf c)).symm
end T
