module
public import PolicyLaws
public import SealCausal
@[expose] public section
namespace AuditPolicy
open Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Signal.Collide Chan.Proofs.RhythmBasics Chan.Proofs.RhythmTimelineBasics
variable {P : Type _} [LinearOrder P]
theorem policyCoverage (p : Pol) (d : Decomposition P) (j : StrengthJudge P) (k c : Nat)
    (hit : event d j k = true) (hle : k ≤ c) (hc : c ≤ d.steps.length) :
    (readP p d j c).isSome = true := by
  obtain ⟨_,ha⟩ := anchor_exists _ _ _ _ hc hle hit
  have has := hasChoice p d j c
  cases hq : choose p d j c with
  | none => simp_all
  | some q =>
    have hm := (memEvents _ _ _ q.1 q.2).mp (chosenMem _ _ _ _ hq).1
    have hb := Seal.bounded _ _ _ _ hm.2
    let e := reset d q.1 hb
    have he : d.reorigin? q.1 = some e := by simp [Decomposition.reorigin?,e,hb]
    rw [fixedAgree _ _ _ _ hq he]
    have hf : firstPoint e j q.2 e.origin = true := by
      simpa [firstPointAt,he,e,reset,Decomposition.origin] using hm.2
    have hr : (rhythmAt? e j e.origin).isSome := by
      cases hs : q.2 <;> rw [hs] at hf
      · simp [(rhythmAt?_origin_bottom_iff _ _).mpr hf]
      · simp [(rhythmAt?_origin_top_iff _ _).mpr hf]
    exact rhythmAt?_isSome_of_le e j hm.1 hc hr
theorem policySingle (p : Pol) (d : Decomposition P) (j : StrengthJudge P) (o : Nat)
    (ho : o ≤ d.steps.length) (hit : event d j o = true) (unique : ∀ k, event d j k = true → k = o) (c : Nat) :
    readP p d j c = rhythmAt? (reset d o ho) j c := by
  rw [agreeDomain, single d j o ho hit unique c]
  intro a b s t hab _ ha hb
  have h1 : event d j a = true := by cases s <;> simp_all [event]
  have h2 : event d j b = true := by cases t <;> simp_all [event]
  have := unique _ h1
  have := unique _ h2
  omega
end AuditPolicy
