module
public import Comparison
@[expose] public section
namespace Chan.Defs.Signal.Collide
open Chan.Defs.Alt
universe u
variable {P : Type u} [LinearOrder P]

abbrev reset (d : Decomposition P) (k : Nat) (h : k ≤ d.steps.length) : Decomposition P :=
  {d with ledger := {d.ledger with origin := k, originBounded := h}}

theorem reset_absorb (d : Decomposition P) (o : Nat) (h : o ≤ d.steps.length) (k : Nat) :
    F.Decomposition.reorigin? (reset d o h) k = F.Decomposition.reorigin? d k := rfl

theorem origin_independent (d : Decomposition P) (o : Nat) (h : o ≤ d.steps.length)
    (j : StrengthJudge P) (c : Nat) :
    F.rhythmTimeline? (reset d o h) j c = F.rhythmTimeline? d j c := rfl

theorem fixed_read (d : Decomposition P) (j : StrengthJudge P) (c o : Nat)
    (ha : F.rhythmAnchor? d j c = some o) :
    F.rhythmTimeline? d j c = (F.Decomposition.reorigin? d o).bind (fun e => rhythmAt? e j c) := by
  simp [F.rhythmTimeline?, ha]

abbrev event (d : Decomposition P) (j : StrengthJudge P) (k : Nat) :=
  F.firstPointAt d j .up k || F.firstPointAt d j .down k

theorem anchor_bounds (d : Decomposition P) (j : StrengthJudge P) (c o : Nat)
    (ha : F.rhythmAnchor? d j c = some o) :
    o ≤ c ∧ c ≤ d.steps.length ∧ event d j o = true := by
  unfold F.rhythmAnchor? at ha
  split at ha
  · contradiction
  next h =>
    have hm := List.mem_of_find?_eq_some ha
    simp only [List.mem_reverse, List.mem_range] at hm
    exact ⟨by omega, by omega, List.find?_some ha⟩

theorem anchor_exists (d : Decomposition P) (j : StrengthJudge P) (c k : Nat)
    (hc : c ≤ d.steps.length) (hk : k ≤ c) (he : event d j k = true) :
    ∃ o, F.rhythmAnchor? d j c = some o := by
  rw [← Option.isSome_iff_exists]
  simp only [F.rhythmAnchor?, ite_eq_right (Nat.not_lt.mpr hc), List.find?_isSome]
  exact ⟨k, List.mem_reverse.mpr (List.mem_range.mpr (by omega)), he⟩

theorem find_prefix {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.find?_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem anchor_prefix (d : Decomposition P) (j v : StrengthJudge P) (c : Nat)
    (h : ∀ k ≤ c, ∀ s, F.firstPointAt d j s k = F.firstPointAt d v s k) :
    F.rhythmAnchor? d j c = F.rhythmAnchor? d v c := by
  unfold F.rhythmAnchor?
  split
  · rfl
  · apply find_prefix
    intro k hk
    simp only [List.mem_reverse, List.mem_range] at hk
    simp only [h k (by omega)]

theorem timeline_prefix (d : Decomposition P) (j v : StrengthJudge P) (c : Nat)
    (h : ∀ k ≤ c, ∀ s, F.firstPointAt d j s k = F.firstPointAt d v s k) :
    F.rhythmTimeline? d j c = F.rhythmTimeline? d v c := by
  unfold F.rhythmTimeline?
  rw [anchor_prefix d j v c h]
  cases ha : F.rhythmAnchor? d v c with
  | none => rfl
  | some o =>
    obtain ⟨ho, hc, _⟩ := anchor_bounds _ _ _ _ ha
    have he : o ≤ d.steps.length := by omega
    let e := reset d o he
    have hh : ∀ s, firstPoint e j s e.origin = firstPoint e v s e.origin := by
      intro s
      simpa [F.firstPointAt, F.Decomposition.reorigin?, he, e, reset] using h o ho s
    have hout (s : Dir) : constructionOutcome? e j s c = constructionOutcome? e v s c := by
      unfold constructionOutcome?
      rw [hh]
    simp only [Option.bind_some, F.Decomposition.reorigin?, dite_eq_left he]
    change rhythmAt? e j c = rhythmAt? e v c
    unfold rhythmAt?
    rw [hout, hout]

theorem side_close (d : Decomposition P) (j : StrengthJudge P) (c : Nat) (s : Dir)
    (h : firstPoint d j s c = true) : d.closingDir? (c-1) = some s.flip := by
  simp only [firstPoint, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨_, b, _, _, hb⟩ := h
  split at hb
  next z prev tail close pr lp hzs hh hp =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hh.trans (congrArg some hb.1.1.2.2)
  next => contradiction

theorem side_exclusive (d : Decomposition P) (j : StrengthJudge P) (c : Nat)
    (hu : firstPoint d j .up c = true) (hd : firstPoint d j .down c = true) : False := by
  have := (side_close d j c .up hu).symm.trans (side_close d j c .down hd)
  contradiction

theorem outcome_has (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat)
    (h1 : d.origin ≤ c) (h2 : c ≤ d.steps.length) :
    (constructionOutcome? d j s c).isSome = firstPoint d j s d.origin := by
  unfold constructionOutcome?
  cases h : firstPoint d j s d.origin <;> simp [Nat.not_lt.mpr h1, Nat.not_lt.mpr h2]
  split <;> rfl

theorem covered (d : Decomposition P) (j : StrengthJudge P) (k c : Nat)
    (hk : event d j k = true) (hkc : k ≤ c) (hc : c ≤ d.steps.length) :
    (F.rhythmTimeline? d j c).isSome = true := by
  obtain ⟨o, ha⟩ := anchor_exists _ _ _ _ hc hkc hk
  obtain ⟨ho, _, hev⟩ := anchor_bounds _ _ _ _ ha
  have he : o ≤ d.steps.length := by omega
  let e := reset d o he
  have hor : e.origin = o := rfl
  have hlen : e.steps.length = d.steps.length := rfl
  have hu := outcome_has e j .up c (hor ▸ ho) (hlen ▸ hc)
  have hd := outcome_has e j .down c (hor ▸ ho) (hlen ▸ hc)
  simp only [event, F.firstPointAt, F.Decomposition.reorigin?, dite_eq_left he, Option.any_some] at hev
  change (firstPoint e j .up e.origin || firstPoint e j .down e.origin) = true at hev
  rw [fixed_read _ _ _ _ ha]
  simp only [F.Decomposition.reorigin?, dite_eq_left he, Option.bind_some]
  change (rhythmAt? e j c).isSome = true
  unfold rhythmAt?
  have hex := side_exclusive e j e.origin
  cases h1 : constructionOutcome? e j .up c <;> cases h2 : constructionOutcome? e j .down c <;>
    simp_all <;> cases ‹ConstructionOutcome› <;> rfl

theorem single (d : Decomposition P) (j : StrengthJudge P) (o : Nat) (ho : o ≤ d.steps.length)
    (hit : event d j o = true) (uniq : ∀ k, event d j k = true → k = o) (c : Nat) :
    F.rhythmTimeline? d j c = rhythmAt? (reset d o ho) j c := by
  by_cases hc : c ≤ d.steps.length
  · by_cases h : o ≤ c
    · obtain ⟨a,ha⟩ := anchor_exists _ _ _ _ hc h hit
      obtain ⟨_,_,he⟩ := anchor_bounds _ _ _ _ ha
      have hae := uniq a he
      subst a
      rw [fixed_read _ _ _ _ ha]
      simp [F.Decomposition.reorigin?, ho]
    · have ha : F.rhythmAnchor? d j c = none := by
        cases hh : F.rhythmAnchor? d j c with
        | none => rfl
        | some a =>
          obtain ⟨ha,_,he⟩ := anchor_bounds _ _ _ _ hh
          have := uniq a he
          omega
      simp [F.rhythmTimeline?, ha, rhythmAt?, constructionOutcome?, reset, Decomposition.origin,
        show c < o by omega]
  · simp [F.rhythmTimeline?, F.rhythmAnchor?, show d.steps.length < c by omega,
      rhythmAt?, constructionOutcome?, reset, Decomposition.origin]

end Chan.Defs.Signal.Collide
