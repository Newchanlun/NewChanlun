import ChanExplore.Position
namespace FM33.Stable
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

theorem inits_clock {A B : Type _} (xs : List A) (f : List A → Option B) (b : B) :
    xs.inits.findSome? f = some b ↔
    ∃ t ≤ xs.length, f (xs.take t) = some b ∧ ∀ j < t, f (xs.take j) = none := by
  have h : xs.inits = (List.range (xs.length+1)).map (fun t => xs.take t) := by
    apply List.ext_getElem <;> simp [List.length_inits,List.getElem_inits]
  rw [h,List.findSome?_map,range_winner]
  simp [Nat.lt_succ_iff]
#print axioms inits_clock

theorem idx_first_iff (cfg : SegRuleConfig) (d : Dir) (before after : List (Pen P))
    (t : Nat) (r : SegTermKind) :
    segmentBreakIdx cfg d before after = some (t,r) ↔
    t ≤ after.length ∧ segmentBreak cfg d before (after.take t) = some r ∧
      ∀ j < t, segmentBreak cfg d before (after.take j) = none := by
  unfold segmentBreakIdx
  rw [inits_clock]
  constructor
  · rintro ⟨a,ha,hh,hn⟩
    have hl : (after.take a).length = a := by simpa
    cases he : segmentBreak cfg d before (after.take a) with
    | none => simp [he] at hh
    | some k =>
      simp [he,hl] at hh
      obtain ⟨rfl,rfl⟩ := hh
      exact ⟨ha,he,fun j hj => by simpa using hn j hj⟩
  · rintro ⟨ht,hh,hn⟩
    exact ⟨t,ht,by simp [hh,Nat.min_eq_left ht],fun j hj => by simp [hn j hj]⟩
#print axioms idx_first_iff

theorem time_winner_iff (cfg : SegRuleConfig) (i : Nat) (xs : List (Pen P))
    (s : Segment P) (hs : s.endedBy.isSome) :
    nextSegmentByTime cfg i xs = some s ↔
    ∃ t ≤ xs.length, atTime cfg i (xs.take t) = some s ∧
      ∀ j < t, atTime cfg i (xs.take j) = none := by
  rw [← inits_clock]
  unfold nextSegmentByTime
  cases h : xs.inits.findSome? (atTime cfg i) with
  | some r => rfl
  | none => cases he : s.endedBy <;> simp_all [Option.filter_eq_some_iff]
#print axioms time_winner_iff
theorem pos_at_time (cfg : SegRuleConfig) (i : Nat) (p : Pen P) (ps : List (Pen P))
    (s : Segment P) :
    atTime cfg i (p::ps) = some s ↔ ∃ j < ((p::ps).length-1)/2,
      cand cfg i p.dir (p::ps) (width j) = some s ∧
      ∀ l < j, cand cfg i p.dir (p::ps) (width l) = none := by
  unfold atTime
  rw [Option.filter_eq_some_iff]
  constructor
  · rintro ⟨hit,hs⟩
    exact (range_winner _ _ _).mp (find_of_next _ _ _ _ _ hs hit)
  · intro e
    have winner := (range_winner _ _ _).mpr e
    obtain ⟨j,_,h,_⟩ := e
    refine ⟨by rw [next_display,winner]; rfl,?_⟩
    unfold cand at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rw [(seg_facts _ _ _ _ h).2]
    rfl
#print axioms pos_at_time
end FM33.Stable
