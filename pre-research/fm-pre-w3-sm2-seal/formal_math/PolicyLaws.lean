module
public import Policy
public import DomainProof
@[expose] public section
namespace AuditPolicy
open Chan.Defs.Signal Chan.Defs.Alt Chan.Proofs.RhythmTimelineBasics Chan.Proofs.RhythmBasics
variable {P : Type _} [LinearOrder P]
theorem originIndependent (p : Pol) (d : Decomposition P) (j : StrengthJudge P) (o c : Nat)
    {e : Decomposition P} (h : d.reorigin? o = some e) : readP p e j c = readP p d j c := by
  unfold Decomposition.reorigin? at h
  split at h <;> cases h
  rfl
theorem fixedAgree (p : Pol) (d : Decomposition P) (j : StrengthJudge P) (c : Nat)
    {q : Nat × Dir} {e : Decomposition P} (h : choose p d j c = some q) (he : d.reorigin? q.1 = some e) :
    readP p d j c = rhythmAt? e j c := by simp [readP,h,fixed,he]
theorem memEvents (d : Decomposition P) (j : StrengthJudge P) (c k : Nat) (s : Dir) :
    (k,s) ∈ events d j c ↔ k ≤ c ∧ firstPointAt d j s k = true := by
  cases s <;> simp [events,List.mem_flatMap,List.mem_filterMap,Nat.lt_succ_iff]
theorem chosenSpec (p : Pol) (d : Decomposition P) (j : StrengthJudge P) (c : Nat) {q : Nat × Dir}
    (h : choose p d j c = some q) : c ≤ d.steps.length ∧ ∃ last,
    (events d j c).getLast? = some last ∧ (q = last ∨ q ∈ (events d j c).filter (active d j c)) := by
  generalize hs : events d j c = es at *
  unfold choose at h
  rw [hs] at h
  split at h
  · contradiction
  next hc =>
    cases hl : es.getLast? with
    | none => simp [hl] at h
    | some last =>
      refine ⟨by omega,last,rfl,?_⟩
      simp only [hl] at h
      cases p
      · change some ((es.filter (active d j c)).head?.getD last) = some q at h
        cases hh : (es.filter (active d j c)).head? with
        | none => simp [hh] at h; exact Or.inl h.symm
        | some a => simp [hh] at h; exact Or.inr (h ▸ List.mem_of_head? hh)
      all_goals
        change some (Option.getD ((es.filter (active d j c)).reverse.find? _) last) = some q at h
        generalize hpred : (fun x : Nat × Dir => _) = pred at h
        cases hh : ((es.filter (active d j c)).reverse.find? pred) with
        | none => simp [hh] at h; exact Or.inl h.symm
        | some a => simp [hh] at h; exact Or.inr (h ▸ List.mem_reverse.mp (List.mem_of_find?_eq_some hh))
theorem chosenMem (p : Pol) (d : Decomposition P) (j : StrengthJudge P) (c : Nat) {q : Nat × Dir}
    (h : choose p d j c = some q) : q ∈ events d j c ∧ c ≤ d.steps.length := by
  obtain ⟨hc,la,hl,hq⟩ := chosenSpec _ _ _ _ h
  refine ⟨?_,hc⟩
  rcases hq with rfl | hm
  · exact List.mem_of_getLast? hl
  · exact (List.mem_filter.mp hm).1
theorem supported (p : Pol) (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat)
    (h : readP p d j c = some (if s = .up then .bottom else .top)) :
    constructionActive d j s c = true := by
  cases hq : choose p d j c with
  | none => simp [readP,hq] at h
  | some q =>
    have hx := (memEvents _ _ _ q.1 q.2).mp (chosenMem _ _ _ _ hq).1
    cases he : d.reorigin? q.1 with
    | none => simp [readP,hq,fixed,he] at h
    | some e =>
      rw [fixedAgree _ _ _ _ hq he] at h
      have hi : inConstruction e j s c = true := by
        cases s
        · exact (rhythmAt?_eq_bottom_iff _ _ _).mp h
        · exact (rhythmAt?_eq_top_iff _ _ _).mp h
      have hf := (Seal.sideOfIn _ _ _ _ hi).1
      rw [(Seal.fields _ _ he).1] at hf
      exact (Seal.memberAct _ _ _ _).mpr ⟨q.1,hx.1,by simpa [firstPointAt,he] using hf,e,he,hi⟩
theorem lastAnchor (d : Decomposition P) (j : StrengthJudge P) (c : Nat) (hc : c ≤ d.steps.length) :
    ((events d j c).getLast?.map Prod.fst) = rhythmAnchor? d j c := by
  simp only [rhythmAnchor?,Nat.not_lt.mpr hc,if_false]
  clear hc
  induction c with
  | zero =>
    cases hu : firstPointAt d j .up 0 <;> cases hd : firstPointAt d j .down 0 <;>
      simp [events,List.filterMap_cons,hu,hd]
  | succ c ih =>
    unfold events at *
    rw [List.range_succ,List.flatMap_append,List.reverse_append]
    cases hu : firstPointAt d j .up (c+1) <;> cases hd : firstPointAt d j .down (c+1) <;>
      simp_all [List.filterMap_cons,List.find?_cons,List.getLast?_append]
theorem hasChoice (p : Pol) (d : Decomposition P) (j : StrengthJudge P) (c : Nat) :
    (choose p d j c).isSome = (rhythmAnchor? d j c).isSome := by
  by_cases hc : c ≤ d.steps.length
  · rw [← lastAnchor _ _ _ hc]
    unfold choose
    simp only [Nat.not_lt.mpr hc,if_false]
    cases hl : (events d j c).getLast? with
    | none => rfl
    | some a => cases p <;> rfl
  · simp [choose,rhythmAnchor?,show d.steps.length < c by omega]
theorem agreeDomain (p : Pol) (d : Decomposition P) (j : StrengthJudge P) (c : Nat)
    (hn : NoOverlap d j c) : readP p d j c = rhythmTimeline? d j c := by
  cases hq : choose p d j c with
  | none =>
    have h := hasChoice p d j c
    rw [hq] at h
    cases ha : rhythmAnchor? d j c with
    | none => simp [readP,hq,rhythmTimeline?,ha]
    | some a => simp_all
  | some q =>
    obtain ⟨hc,last,hl,hs⟩ := chosenSpec _ _ _ _ hq
    have ha := lastAnchor _ j c hc
    rw [hl] at ha
    change some last.1 = rhythmAnchor? d j c at ha
    have heq : q.1 = last.1 := by
      rcases hs with rfl | hm
      · rfl
      · obtain ⟨hm,hi⟩ := List.mem_filter.mp hm
        obtain ⟨hb,hp⟩ := (memEvents _ _ _ q.1 q.2).mp hm
        have act : constructionActive d j q.2 c = true := by
          apply (Seal.memberAct _ _ _ _).mpr
          refine ⟨q.1,hb,hp,?_⟩
          simpa [active,Option.any_eq_true] using hi
        obtain ⟨o,e,ho,_,_,_⟩ := Seal.onlyAnchor _ _ _ _ hn act
        have hh := Option.some.inj (ha.trans ho)
        have hle := (Seal.anchor _ _ _ _).mp ha.symm
        by_contra! hne
        by_cases hlt : q.1 < last.1
        · have ofp := (memEvents _ _ _ last.1 last.2).mp (List.mem_of_getLast? hl)
          cases he : d.reorigin? q.1 with
          | none => simp [active,he] at hi
          | some e =>
            have hor := (Seal.fields _ _ he).1
            simp [active,he] at hi
            have mid := inConstruction_of_le e j q.2 (show e.origin ≤ last.1 by omega) ofp.1 hi
            have nh := hn _ _ _ _ hlt ofp.1 hp ofp.2 e he
            simp_all
        · have hx := hle.2.2.2 q.1 (by omega) hb
          cases hside : q.2 <;> simp_all
    simp [readP,hq,fixed,rhythmTimeline?,← ha,heq]
end AuditPolicy
