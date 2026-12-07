module
public import CoreProof
@[expose] public section
namespace Seal
open Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Signal.Collide Chan.Proofs.RhythmBasics Chan.Proofs.RhythmTimelineBasics
universe u
variable {P : Type u} [LinearOrder P]
theorem memberAct (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat) :
    constructionActive d j s c = true ↔ ∃ o ≤ c, firstPointAt d j s o = true ∧
      ∃ e, d.reorigin? o = some e ∧ inConstruction e j s c = true := by
  simp [constructionActive,List.any_eq_true,Nat.lt_succ_iff,Option.any_eq_true]
theorem sideOfIn (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat)
    (h : inConstruction d j s c = true) : firstPoint d j s d.origin = true ∧ c ≤ d.steps.length := by
  rw [inConstruction_iff] at h
  have hcond := mt (constructionOutcome?_eq_none_iff d j s c).mpr (show constructionOutcome? d j s c ≠ none by simp [h])
  grind
theorem globalEnd (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat)
    (h : oldLine? d j c = some (if s = .up then .bottom else .top)) :
    constructionActive d j s c = true := by
  cases ha : oldAnchor? d j c with
  | none => simp [oldLine?,ha] at h
  | some o =>
    obtain ⟨ho,_,_⟩ := anchor_bounds _ _ _ _ ha
    cases he : d.reorigin? o with
    | none => simp [oldLine?,ha,he] at h
    | some e =>
      rw [lineFixed _ _ _ _ ha he] at h
      have hi : inConstruction e j s c = true := by
        cases s
        · exact (rhythmAt?_eq_bottom_iff _ _ _).mp h
        · exact (rhythmAt?_eq_top_iff _ _ _).mp h
      have hf := (sideOfIn _ _ _ _ hi).1
      rw [(fields _ _ he).1] at hf
      exact (memberAct _ _ _ _).mpr ⟨o,ho,by simpa [firstPointAt,he] using hf,e,he,hi⟩
theorem onlyAnchor (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat)
    (hn : NoOverlap d j c) (h : constructionActive d j s c = true) :
    ∃ o e, oldAnchor? d j c = some o ∧ d.reorigin? o = some e ∧
      firstPointAt d j s o = true ∧ inConstruction e j s c = true := by
  obtain ⟨o,hoc,hit,e,he,hi⟩ := (memberAct _ _ _ _).mp h
  have hf := fields _ _ he
  have hc := (sideOfIn _ _ _ _ hi).2
  rw [hf.2.1] at hc
  refine ⟨o,e,(anchor _ _ _ _).mpr ⟨hc,hoc,?_,?_⟩,he,hit,hi⟩
  · cases s <;> simp_all [pt]
  · intro k hok hkc
    have old : inConstruction e j s k = true := inConstruction_of_le e j s (by rw [hf.1]; omega) hkc hi
    constructor
    · cases hu : firstPointAt d j .up k
      · rfl
      · have := hn o k s .up hok hkc hit hu e he
        simp_all
    · cases hd : firstPointAt d j .down k
      · rfl
      · have := hn o k s .down hok hkc hit hd e he
        simp_all
theorem notBoth (d : Decomposition P) (j : StrengthJudge P) (c : Nat)
    (hn : NoOverlap d j c) : ¬ (constructionActive d j .up c = true ∧ constructionActive d j .down c = true) := by
  intro ⟨hu,hd⟩
  obtain ⟨a,_,ha,_,h1,_⟩ := onlyAnchor _ _ _ _ hn hu
  obtain ⟨b,_,hb,_,h2,_⟩ := onlyAnchor _ _ _ _ hn hd
  have := Option.some.inj (ha.symm.trans hb)
  subst b
  exact exclusive _ _ _ ⟨h1,h2⟩
theorem completeEnd (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat)
    (hn : NoOverlap d j c) (h : constructionActive d j s c = true) :
    oldLine? d j c = some (if s = .up then .bottom else .top) := by
  obtain ⟨o,e,ha,he,_,hi⟩ := onlyAnchor _ _ _ _ hn h
  rw [lineFixed _ _ _ _ ha he]
  cases s
  · exact (rhythmAt?_eq_bottom_iff _ _ _).mpr hi
  · exact (rhythmAt?_eq_top_iff _ _ _).mpr hi
theorem faithful (d : Decomposition P) (j : StrengthJudge P) (c : Nat)
    (hn : NoOverlap d j c) : FaithfulAt d j c (oldLine? d j c) := by
  refine ⟨fun h _ => completeEnd _ _ .up _ hn h,fun h _ => completeEnd _ _ .down _ hn h,?_,?_⟩
  · intro hu hd ha
    have has := (some_iff _ _ _).mpr ha
    cases hr : oldLine? d j c with
    | none => simp [hr] at has
    | some r =>
      cases r
      · have := globalEnd _ _ .up _ hr
        simp_all
      · rfl
      · have := globalEnd _ _ .down _ hr
        simp_all
  · intro ha; change oldAnchor? d j c = none at ha; simp [oldLine?,ha]
theorem uniqueRead (d : Decomposition P) (j : StrengthJudge P) (c : Nat)
    (hn : NoOverlap d j c) {r : Option Rhythm} (hr : FaithfulAt d j c r) :
    r = oldLine? d j c := by
  have hf := faithful _ _ _ hn
  obtain ⟨h1,h2,h3,h4⟩ := hr
  obtain ⟨t1,t2,t3,t4⟩ := hf
  change _ → _ → (oldAnchor? d j c).isSome = true → _ at h3 t3
  change oldAnchor? d j c = none → _ at h4 t4
  have h := notBoth _ _ _ hn
  cases hu : constructionActive d j .up c <;> cases hd : constructionActive d j .down c <;>
    cases ha : oldAnchor? d j c <;> simp_all
theorem nextAnchor (d : Decomposition P) (j : StrengthJudge P) {c o : Nat}
    (hc : c+1 ≤ d.steps.length)
    (hnew : firstPointAt d j .up (c+1) = false ∧ firstPointAt d j .down (c+1) = false)
    (ha : oldAnchor? d j c = some o) : oldAnchor? d j (c+1) = some o := by
  obtain ⟨_,ho,hp,hs⟩ := (anchor _ _ _ _).mp ha
  apply (anchor _ _ _ _).mpr
  exact ⟨hc,by omega,hp,fun k hok hk => by
    by_cases he : k = c+1
    · simpa [he] using hnew
    · exact hs k hok (by omega)⟩
theorem step (d : Decomposition P) (j : StrengthJudge P) {c : Nat}
    (hc : c+1 ≤ d.steps.length)
    (hnew : firstPointAt d j .up (c+1) = false ∧ firstPointAt d j .down (c+1) = false)
    {a b : Rhythm} (ha : oldLine? d j c = some a)
    (hb : oldLine? d j (c+1) = some b) : rhythmStep a b = true := by
  cases ho : oldAnchor? d j c with
  | none => simp [oldLine?,ho] at ha
  | some o =>
    cases he : d.reorigin? o with
    | none => simp [oldLine?,ho,he] at ha
    | some e =>
      rw [lineFixed _ _ _ _ ho he] at ha
      rw [lineFixed _ _ _ _ (nextAnchor _ _ hc hnew ho) he] at hb
      exact rhythm_step _ _ ha hb
end Seal
