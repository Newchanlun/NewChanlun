module
public import LivePolicy
@[expose] public section
namespace AuditPolicy
open Chan.Defs.Signal Chan.Defs.Alt Chan.Proofs.RhythmBasics Chan.Proofs.RhythmTimelineBasics Chan.Defs.Signal.Collide
variable {P : Type _} [LinearOrder P]
theorem earliestFromLive (d : Decomposition P) (j : StrengthJudge P) (c : Nat) (s : Dir)
    (ha : constructionActive d j s c = true) :
    ∃ q ∈ liveList d j c, readP .earliest d j c = some (if q.2 = .up then .bottom else .top) := by
  obtain ⟨hc,last,hl⟩ := anyLiveLast _ _ _ _ ha
  obtain ⟨a,ham,_⟩ := List.any_eq_true.mp ((liveSide _ _ _ _).trans ha)
  cases hh : (liveList d j c).head? with
  | none => rw [List.head?_eq_none_iff.mp hh] at ham; contradiction
  | some q =>
    have hm := List.mem_of_head? hh
    have hq : choose .earliest d j c = some q := by
      simp only [choose,Nat.not_lt.mpr hc,ite_false,hl]
      change some ((liveList d j c).head?.getD last) = some q
      rw [hh]; rfl
    exact ⟨q,hm,by simpa [readP,hq] using fixedLive d j c hm⟩
theorem earliestOnly (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat)
    (ha : constructionActive d j s c = true) (hb : constructionActive d j s.flip c = false) :
    readP .earliest d j c = some (if s = .up then .bottom else .top) := by
  obtain ⟨q,hm,hq⟩ := earliestFromLive _ _ _ _ ha
  have hx : ((liveList d j c).any fun a => a.2 == q.2) = true :=
    List.any_eq_true.mpr ⟨q,hm,by simp⟩
  rw [liveSide] at hx
  cases s <;> cases hs : q.2 <;> simp_all [Dir.flip]
theorem earliestMiddle (d : Decomposition P) (j : StrengthJudge P) (c : Nat)
    (hr : readP .earliest d j c = some .middle) :
    constructionActive d j .up c = false ∧ constructionActive d j .down c = false := by
  have hf (s : Dir) : constructionActive d j s c = false := by
    cases h : constructionActive d j s c
    · rfl
    · obtain ⟨q,_,hq⟩ := earliestFromLive _ _ _ _ h
      rw [hr] at hq
      split at hq <;> contradiction
  exact ⟨hf _,hf _⟩
theorem fixedReflect (d : Decomposition P) (j : StrengthJudge P) (c : Nat) (q : Nat × Dir) :
    active d j c q = true ↔ fixed d j c q = some (if q.2 = .up then .bottom else .top) := by
  cases he : d.reorigin? q.1 with
  | none => simp [active,fixed,he]
  | some e =>
    simp only [active,fixed,he,Option.any_some,Option.bind_some]
    cases q.2
    · exact (rhythmAt?_eq_bottom_iff _ _ _).symm
    · exact (rhythmAt?_eq_top_iff _ _ _).symm
theorem causal (po : Pol) (a b : Decomposition P) (j v : StrengthJudge P)
    (t : a.steps = b.steps) (z : a.ledger.centers = b.ledger.centers)
    (n : a.depth = b.depth) (pr : ∀ i, a.prices? i = b.prices? i) (c : Nat)
    (hp : ∀ k ≤ c, ∀ s, firstPointAt a j s k = firstPointAt b v s k) :
    readP po a j c = readP po b v c := by
  by_cases hc : c ≤ a.steps.length
  · have fe (q : Nat × Dir) (hq : q.1 ≤ c) : fixed a j c q = fixed b v c q := by
      have h1 : q.1 ≤ a.steps.length := by omega
      have h2 : q.1 ≤ b.steps.length := t ▸ h1
      simp only [fixed,Decomposition.reorigin?,dite_eq_left h1,dite_eq_left h2,Option.bind_some]
      apply fixed_geometry (reset a q.1 h1) (reset b q.1 h2) j v t z n pr rfl
      intro s
      simpa [firstPointAt,Decomposition.reorigin?,h1,h2,reset] using hp _ hq s
    have ea : events a j c = events b v c := by
      unfold events
      generalize he : List.range (c+1) = ks
      have bound : ∀ k ∈ ks, k ≤ c := by intro k hk; rw [← he,List.mem_range] at hk; omega
      clear he
      induction ks with
      | nil => rfl
      | cons x xs ih =>
        have h := hp x (bound _ List.mem_cons_self)
        simp only [List.flatMap_cons, h, ih (fun y hy => bound _ (List.mem_cons_of_mem _ hy))]
    have hl : (events b v c).filter (active a j c) = (events b v c).filter (active b v c) := by
      apply List.filter_congr
      intro q hq
      apply Bool.eq_iff_iff.mpr
      rw [fixedReflect,fixedReflect,fe q ((memEvents b v c q.1 q.2).mp hq).1]
    have recent (i : Nat) : a.recent i c = b.recent i c := by simp only [Decomposition.recent,z]
    have pick : choose po a j c = choose po b v c := by
      simp only [choose,t,ea,hl,recent]
    unfold readP
    rw [pick]
    cases hq : choose po b v c with
    | none => rfl
    | some q =>
      exact fe q ((memEvents _ _ _ q.1 q.2).mp (chosenMem _ _ _ _ hq).1).1
  · have ha : a.steps.length < c := by omega
    have hb : b.steps.length < c := t ▸ ha
    simp [readP,choose,ha,hb]
end AuditPolicy
