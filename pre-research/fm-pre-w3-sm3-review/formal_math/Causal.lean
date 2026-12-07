module
public import ReadLaws
@[expose] public section
namespace R
open Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Signal.Collide Chan.Proofs.RhythmBasics Chan.Proofs.RhythmTimelineBasics
variable {P : Type _} [LinearOrder P]
theorem causal (po : RhythmPolicy) (a b : Decomposition P) (j v : StrengthJudge P)
    (t : a.steps = b.steps) (z : a.ledger.centers = b.ledger.centers)
    (n : a.depth = b.depth) (pr : ∀ i, a.prices? i = b.prices? i) (c : Nat)
    (hp : ∀ k ≤ c, ∀ s, firstPointAt a j s k = firstPointAt b v s k) :
    rhythmTimeline? po a j c = rhythmTimeline? po b v c := by
  by_cases hc : c ≤ a.steps.length
  · have hc' : c ≤ b.steps.length := t ▸ hc
    have fe (o : Nat) (ho : o ≤ c) :
        ((a.reorigin? o).bind fun e => rhythmAt? e j c) = ((b.reorigin? o).bind fun e => rhythmAt? e v c) := by
      have ea : o ≤ a.steps.length := by omega
      have eb : o ≤ b.steps.length := by omega
      simp only [Decomposition.reorigin?,dite_eq_left ea,dite_eq_left eb,Option.bind_some]
      apply fixed_geometry (reset a o ea) (reset b o eb) j v t z n pr rfl
      intro s; simpa [firstPointAt,Decomposition.reorigin?,ea,eb,reset] using hp o ho s
    have reflect (d : Decomposition P) (w : StrengthJudge P) (o : Nat) :
        originActive d w o c = true ↔
        ((d.reorigin? o).bind fun e => rhythmAt? e w c) = some .bottom ∨
        ((d.reorigin? o).bind fun e => rhythmAt? e w c) = some .top := by
      cases he : d.reorigin? o with
      | none => simp [originActive,he]
      | some e => simp [originActive,he,rhythmAt?_eq_bottom_iff,rhythmAt?_eq_top_iff]
    have pickL : rhythmAnchor? .latestPoint a j c = rhythmAnchor? .latestPoint b v c := by
      change oldAnchor? a j c = oldAnchor? b v c
      simp only [oldAnchor?,Nat.not_lt.mpr hc,Nat.not_lt.mpr hc',ite_false]
      apply find_prefix; intro k hk
      simp only [List.mem_reverse,List.mem_range] at hk
      simp only [hp k (by omega)]
    have pick : rhythmAnchor? po a j c = rhythmAnchor? po b v c := by
      cases po
      · exact pickL
      rw [formula _ _ _ hc,formula _ _ _ hc',pickL]
      congr 1
      apply find_prefix; intro k hk
      simp only [List.mem_reverse,List.mem_range] at hk
      exact Bool.eq_iff_iff.mpr (by rw [reflect,reflect,fe k (by omega)])
    unfold rhythmTimeline?; rw [pick]
    cases h : rhythmAnchor? po b v c with
    | none => rfl
    | some o => exact fe o (spec _ _ _ h).1
  · have ha : a.steps.length < c := by omega
    have hb : b.steps.length < c := t ▸ ha
    simp [rhythmTimeline?,rhythmAnchor?,ha,hb]
theorem oldFaith (p : AuditPolicy.Pol) (h : p ≠ .earliest) (d : Decomposition P) (j : StrengthJudge P) (c : Nat) :
    FaithfulAt d j c (AuditPolicy.readP p d j c) := by
  refine ⟨fun hu hd => AuditPolicy.unionOnly p d j .up c h hu hd,
    fun hd hu => AuditPolicy.unionOnly p d j .down c h hd hu,?_,?_⟩
  · intro hu hd has
    cases ha : rhythmAnchor? .latestPoint d j c with
    | none => simp [ha] at has
    | some o =>
      obtain ⟨ho,hc,hp⟩ := spec _ _ _ ha
      have present := AuditPolicy.policyCoverage p d j o c (by simpa [hit,event] using hp) ho hc
      cases hr : AuditPolicy.readP p d j c with
      | none => simp_all
      | some s =>
        cases s
        · have := AuditPolicy.supported p d j .up c hr; simp_all
        · rfl
        · have := AuditPolicy.supported p d j .down c hr; simp_all
  · intro ha
    have hh := AuditPolicy.hasChoice p d j c
    change oldAnchor? d j c = none at ha
    rw [ha] at hh
    cases hq : AuditPolicy.choose p d j c <;> simp_all [AuditPolicy.readP]
theorem oldUnique (p : AuditPolicy.Pol) (h : p ≠ .earliest) (d : Decomposition P) (j : StrengthJudge P) (c : Nat)
    (hn : ¬ (constructionActive d j .up c = true ∧ constructionActive d j .down c = true)) :
    AuditPolicy.readP p d j c = rhythmTimeline? .latestActive d j c :=
  unique d j c hn (oldFaith p h d j c)
end R
