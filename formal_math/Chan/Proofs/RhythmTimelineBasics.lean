module

public import Chan.Defs.Signal.RhythmTimeline
public import Chan.Proofs.RhythmBasics

namespace Chan.Proofs.RhythmTimelineBasics

open Chan.Defs.Alt Chan.Defs.Signal Chan.Proofs.RhythmBasics

universe u
variable {P : Type u} [LinearOrder P]

@[expose] public section

/-- 观察切点 `cut` 处，是否有某个不晚于 `cut` 的该侧第一类买卖点，它开启的构造在 `cut` 处仍在构造过程之内。 -/
def constructionActive (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat) : Bool :=
  (List.range (cut + 1)).any fun o =>
    firstPointAt d judge side o &&
      (d.reorigin? o).any fun e => inConstruction e judge side cut

/-- 切点 `o` 开启的构造（买侧或卖侧）在观察切点 `cut` 处是否仍在构造过程之内；`o` 超出段表长度时为 `false`。 -/
def originActive (d : Decomposition P) (judge : StrengthJudge P) (o cut : Nat) : Bool :=
  (d.reorigin? o).any fun e => inConstruction e judge .up cut || inConstruction e judge .down cut

/-- 到观察切点 `cut` 为止没有重叠的构造：任意两个先后出现的第一类买卖点，较早那个开启的构造在较晚那个出现的切点上已经不在构造过程之内。 -/
def NoOverlap (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) : Prop :=
  ∀ o o' : Nat, ∀ s s' : Dir, o < o' → o' ≤ cut →
    firstPointAt d judge s o = true → firstPointAt d judge s' o' = true →
    ∀ e, d.reorigin? o = some e → inConstruction e judge s o' = false

/-- 一个读数 `r` 在观察切点 `cut` 处忠实于按构造过程的划分。
越界时 `r` 必须无值。界内仅买侧活动时读底，仅卖侧活动时读顶；两侧都不活动时，已有第一类买卖点读中间，否则无值。两侧都活动时不限制 `r`。 -/
def FaithfulAt (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) (r : Option Rhythm) : Prop :=
  (constructionActive d judge .up cut = true → constructionActive d judge .down cut = false →
      r = some .bottom) ∧
  (constructionActive d judge .down cut = true → constructionActive d judge .up cut = false →
      r = some .top) ∧
  (constructionActive d judge .up cut = false → constructionActive d judge .down cut = false →
      (rhythmAnchor? .latestPoint d judge cut).isSome = true → r = some .middle) ∧
  (rhythmAnchor? .latestPoint d judge cut = none → r = none)

end

private abbrev reset (d : Decomposition P) (k : Nat) (h : k ≤ d.steps.length) : Decomposition P :=
  { d with ledger := { d.ledger with origin := k, originBounded := h } }

private abbrev zeroOrigin (d : Decomposition P) : Decomposition P :=
  reset d 0 (Nat.zero_le _)

private abbrev hasFirstPoint (d : Decomposition P) (judge : StrengthJudge P) (k : Nat) : Prop :=
  firstPointAt d judge .up k = true ∨ firstPointAt d judge .down k = true

private abbrev liveAnchor (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) : Option Nat :=
  (List.range (cut + 1)).reverse.find? fun k => originActive d judge k cut

private def findSide (d : Decomposition P) (judge : StrengthJudge P) (s : Dir) (cut : Nat) :
    Option Nat :=
  (List.range (cut + 1)).find? fun k =>
    (d.reorigin? k).any fun e => inConstruction e judge s cut

private theorem side_close (d : Decomposition P) (judge : StrengthJudge P) (c : Nat) (s : Dir)
    (h : firstPoint d judge s c = true) : d.closingDir? (c - 1) = some s.flip := by
  simp only [firstPoint, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨_, b, _, _, hb⟩ := h
  split at hb
  next z prev tail close pr lp hzs hh hp =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hh.trans (congrArg some hb.1.1.2.2)
  next => contradiction

private theorem side_exclusive (d : Decomposition P) (judge : StrengthJudge P) (c : Nat)
    (hu : firstPoint d judge .up c = true) (hd : firstPoint d judge .down c = true) : False := by
  have := (side_close d judge c .up hu).symm.trans (side_close d judge c .down hd)
  contradiction

private theorem find_prefix {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.find?_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem findLast (p : Nat → Bool) (c o : Nat) :
    (List.range (c + 1)).reverse.find? p = some o ↔
      o ≤ c ∧ p o = true ∧ ∀ k, o < k → k ≤ c → p k = false := by
  induction c with
  | zero =>
    cases h : p 0 <;> simp [h] <;> grind
  | succ c ih =>
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append, List.find?_cons]
    cases h : p (c + 1) <;> simp [ih] <;> grind

private theorem reorigin?_fields_aux (d : Decomposition P) (o : Nat) {e : Decomposition P}
    (h : d.reorigin? o = some e) :
    e.origin = o ∧ e.steps = d.steps ∧ e.depth = d.depth ∧ e.rule = d.rule ∧
      e.marks = d.marks ∧ e.closingDir? = d.closingDir? ∧
      e.ledger.centers = d.ledger.centers := by
  unfold Decomposition.reorigin? at h
  split at h <;> cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem firstPointAt_le_length_aux (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (k : Nat) (h : firstPointAt d judge side k = true) : k ≤ d.steps.length := by
  by_contra hn
  simp [firstPointAt, Decomposition.reorigin?, hn] at h

private theorem sideOfIn (d : Decomposition P) (judge : StrengthJudge P) (s : Dir) (c : Nat)
    (h : inConstruction d judge s c = true) :
    firstPoint d judge s d.origin = true ∧ c ≤ d.steps.length := by
  rw [inConstruction_iff] at h
  have hcond := mt (constructionOutcome?_eq_none_iff d judge s c).mpr
    (show constructionOutcome? d judge s c ≠ none by simp [h])
  grind

private theorem memberAct (d : Decomposition P) (judge : StrengthJudge P) (s : Dir) (c : Nat) :
    constructionActive d judge s c = true ↔
      ∃ o ≤ c, firstPointAt d judge s o = true ∧
        ∃ e, d.reorigin? o = some e ∧ inConstruction e judge s c = true := by
  simp [constructionActive, List.any_eq_true, Nat.lt_succ_iff, Option.any_eq_true]

private theorem liveInfo (d : Decomposition P) (judge : StrengthJudge P) {o c : Nat}
    (h : originActive d judge o c = true) :
    o ≤ c ∧ c ≤ d.steps.length ∧
      ∃ s e, firstPointAt d judge s o = true ∧ d.reorigin? o = some e ∧
        inConstruction e judge s c = true := by
  cases he : d.reorigin? o with
  | none => simp [originActive, he] at h
  | some e =>
    have f := reorigin?_fields_aux d o he
    have aux (s : Dir) (hv : inConstruction e judge s c = true) :
        o ≤ c ∧ c ≤ d.steps.length ∧ firstPointAt d judge s o = true := by
      have hh := (inConstruction_iff e judge s c).mp hv
      have hnot := mt (constructionOutcome?_eq_none_iff e judge s c).mpr
        (show constructionOutcome? e judge s c ≠ none by simp [hh])
      have hf := (sideOfIn e judge s c hv).1
      rw [f.1] at hf
      simp [firstPointAt, he, hf]
      grind
    simp [originActive, he] at h
    rcases h with h | h
    · obtain ⟨a, b, g⟩ := aux .up h
      exact ⟨a, b, .up, e, g, rfl, h⟩
    · obtain ⟨a, b, g⟩ := aux .down h
      exact ⟨a, b, .down, e, g, rfl, h⟩

private theorem liveHit (d : Decomposition P) (judge : StrengthJudge P) {o c : Nat}
    (h : originActive d judge o c = true) : hasFirstPoint d judge o := by
  obtain ⟨_, _, s, _, hs, _, _⟩ := liveInfo d judge h
  cases s <;> simp_all [hasFirstPoint]

private theorem liveNone (d : Decomposition P) (judge : StrengthJudge P) (c : Nat) :
    liveAnchor d judge c = none ↔ ∀ k ≤ c, originActive d judge k c = false := by
  simp [liveAnchor, List.find?_eq_none, Nat.lt_succ_iff]

private theorem originActive_at_start (d : Decomposition P) (judge : StrengthJudge P)
    (s : Dir) (o : Nat) (h : firstPointAt d judge s o = true) :
    originActive d judge o o = true := by
  cases he : d.reorigin? o with
  | none => simp [firstPointAt, he] at h
  | some e =>
    have ho := (reorigin?_fields_aux d o he).1
    have hp : firstPoint e judge s e.origin = true := by simpa [firstPointAt, he, ho] using h
    simp only [originActive, he, Option.any_some, Bool.or_eq_true]
    cases s
    · left
      rw [← ho]
      exact (rhythmAt?_eq_bottom_iff e judge e.origin).mp ((rhythmAt?_origin_bottom_iff e judge).mpr hp)
    · right
      rw [← ho]
      exact (rhythmAt?_eq_top_iff e judge e.origin).mp ((rhythmAt?_origin_top_iff e judge).mpr hp)

private theorem latestPoint_eq_some_iff_aux (d : Decomposition P) (judge : StrengthJudge P)
    (cut o : Nat) :
    rhythmAnchor? .latestPoint d judge cut = some o ↔
      cut ≤ d.steps.length ∧ o ≤ cut ∧ hasFirstPoint d judge o ∧
      ∀ k, o < k → k ≤ cut →
        firstPointAt d judge .up k = false ∧ firstPointAt d judge .down k = false := by
  unfold rhythmAnchor?
  split
  next hh => simp [show ¬ cut ≤ d.steps.length by omega]
  next hh => simp [findLast, hasFirstPoint, show cut ≤ d.steps.length by omega]

private theorem latestPoint_eq_none_iff_aux (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) :
    rhythmAnchor? .latestPoint d judge cut = none ↔
      d.steps.length < cut ∨
      ∀ k, k ≤ cut →
        firstPointAt d judge .up k = false ∧ firstPointAt d judge .down k = false := by
  by_cases hh : d.steps.length < cut
  · simp [rhythmAnchor?, hh]
  · simp [rhythmAnchor?, hh, List.find?_eq_none, Nat.lt_succ_iff]

private theorem latestPoint_self_aux (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (k : Nat) (h : firstPointAt d judge side k = true) :
    rhythmAnchor? .latestPoint d judge k = some k := by
  apply (latestPoint_eq_some_iff_aux d judge k k).mpr
  refine ⟨firstPointAt_le_length_aux d judge side k h, le_rfl, ?_, by intros; omega⟩
  cases side <;> simp_all [hasFirstPoint]

private theorem anchor_self_aux (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (side : Dir) (k : Nat) (h : firstPointAt d judge side k = true) :
    rhythmAnchor? policy d judge k = some k := by
  cases policy
  · exact latestPoint_self_aux d judge side k h
  · have hc := firstPointAt_le_length_aux d judge side k h
    cases side <;> simp [rhythmAnchor?, Nat.not_lt.mpr hc, h]

private theorem active_form (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (hc : cut ≤ d.steps.length) (hn : ¬ hasFirstPoint d judge cut) :
    rhythmAnchor? (.active choose) d judge cut =
      (match liveAnchor d judge cut with
       | none => rhythmAnchor? .latestPoint d judge cut
       | some a =>
         match choose (zeroOrigin d) judge cut with
         | some k => if decide (k ≤ cut) && originActive d judge k cut then some k else some a
         | none => some a) := by
  have h0 : d.reorigin? 0 = some (zeroOrigin d) := by
    simp [Decomposition.reorigin?, zeroOrigin, reset]
  simp only [rhythmAnchor?, Nat.not_lt.mpr hc, ite_false, Bool.or_eq_true,
    show ¬ hasFirstPoint d judge cut from hn, h0, Option.bind_some]
  rfl

private theorem latestActive_formula (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (hc : cut ≤ d.steps.length) :
    rhythmAnchor? .latestActive d judge cut =
      (liveAnchor d judge cut).or (rhythmAnchor? .latestPoint d judge cut) := by
  by_cases hn : hasFirstPoint d judge cut
  · rcases hn with h | h
    · rw [anchor_self_aux .latestActive d judge .up cut h]
      have hl : liveAnchor d judge cut = some cut :=
        (findLast _ _ _).mpr ⟨le_rfl, originActive_at_start d judge .up cut h, by intros; omega⟩
      rw [hl]
      rfl
    · rw [anchor_self_aux .latestActive d judge .down cut h]
      have hl : liveAnchor d judge cut = some cut :=
        (findLast _ _ _).mpr ⟨le_rfl, originActive_at_start d judge .down cut h, by intros; omega⟩
      rw [hl]
      rfl
  · change rhythmAnchor? (.active fun _ _ _ => none) d judge cut = _
    rw [active_form _ d judge cut hc hn]
    cases liveAnchor d judge cut <;> rfl

private theorem latestActive_eq_some_iff_aux (d : Decomposition P) (judge : StrengthJudge P)
    (cut o : Nat) :
    rhythmAnchor? .latestActive d judge cut = some o ↔
      cut ≤ d.steps.length ∧ o ≤ cut ∧
      ((originActive d judge o cut = true ∧
          ∀ k, o < k → k ≤ cut → originActive d judge k cut = false) ∨
        ((∀ k, k ≤ cut → originActive d judge k cut = false) ∧
          rhythmAnchor? .latestPoint d judge cut = some o)) := by
  by_cases hc : cut ≤ d.steps.length
  · rw [latestActive_formula d judge cut hc]
    cases hl : liveAnchor d judge cut with
    | none =>
      have h := (liveNone d judge cut).mp hl
      simp only [Option.none_or, hc, true_and]
      constructor
      · intro ha
        exact ⟨((latestPoint_eq_some_iff_aux d judge cut o).mp ha).2.1, Or.inr ⟨h, ha⟩⟩
      · rintro ⟨ho, ⟨hv, _⟩ | ⟨_, ha⟩⟩
        · have hh := h o ho; simp_all
        · exact ha
    | some k =>
      have hh := (findLast _ _ _).mp hl
      simp only [Option.some_or, Option.some.injEq, hc, true_and]
      constructor
      · rintro rfl; exact ⟨hh.1, Or.inl hh.2⟩
      · rintro ⟨ho, ⟨hv, hn⟩ | ⟨hf, _⟩⟩
        · have h' := (findLast _ _ _).mpr ⟨ho, hv, hn⟩
          exact Option.some.inj (hl.symm.trans h')
        · have := hf k hh.1; simp_all
  · simp [rhythmAnchor?, show d.steps.length < cut by omega, hc]

private theorem active_choiceCases (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmAnchor? (.active choose) d judge cut = rhythmAnchor? .latestActive d judge cut ∨
    ∃ o, rhythmAnchor? (.active choose) d judge cut = some o ∧ originActive d judge o cut = true := by
  by_cases hc : cut ≤ d.steps.length
  · by_cases hn : hasFirstPoint d judge cut
    · left
      rcases hn with h | h
      all_goals exact (anchor_self_aux _ d judge _ _ h).trans (anchor_self_aux _ d judge _ _ h).symm
    · rw [latestActive_formula d judge cut hc, active_form choose d judge cut hc hn]
      cases h : liveAnchor d judge cut with
      | none => left; rfl
      | some a =>
        cases v : choose (zeroOrigin d) judge cut with
        | none => left; simp
        | some k =>
          by_cases ok : k ≤ cut ∧ originActive d judge k cut = true
          · right; exact ⟨k, by simp [ok], ok.2⟩
          · left; simp [ok]
  · left; simp [rhythmAnchor?, show d.steps.length < cut by omega]

private theorem anchor_spec_aux (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) {cut o : Nat} (h : rhythmAnchor? policy d judge cut = some o) :
    o ≤ cut ∧ cut ≤ d.steps.length ∧ hasFirstPoint d judge o := by
  have hlp : ∀ {x}, rhythmAnchor? .latestPoint d judge cut = some x →
      x ≤ cut ∧ cut ≤ d.steps.length ∧ hasFirstPoint d judge x := by
    intro x hx
    have a := (latestPoint_eq_some_iff_aux d judge cut x).mp hx
    exact ⟨a.2.1, a.1, a.2.2.1⟩
  have hla : ∀ {x}, rhythmAnchor? .latestActive d judge cut = some x →
      x ≤ cut ∧ cut ≤ d.steps.length ∧ hasFirstPoint d judge x := by
    intro x hx
    obtain ⟨hc, hle, ⟨hv, _⟩ | ⟨_, hl⟩⟩ := (latestActive_eq_some_iff_aux d judge cut x).mp hx
    · exact ⟨hle, hc, liveHit d judge hv⟩
    · exact hlp hl
  cases policy with
  | latestPoint => exact hlp h
  | active choose =>
    rcases active_choiceCases choose d judge cut with he | ⟨k, hk, hv⟩
    · exact hla (he ▸ h)
    · have hk' := Option.some.inj (hk.symm.trans h)
      subst k
      exact ⟨(liveInfo d judge hv).1, (liveInfo d judge hv).2.1, liveHit d judge hv⟩

private theorem anchor_eq_none_iff_latestPoint (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (cut : Nat) :
    rhythmAnchor? policy d judge cut = none ↔ rhythmAnchor? .latestPoint d judge cut = none := by
  have hla : rhythmAnchor? .latestActive d judge cut = none ↔
      rhythmAnchor? .latestPoint d judge cut = none := by
    by_cases hc : cut ≤ d.steps.length
    · rw [latestActive_formula d judge cut hc]
      cases hl : liveAnchor d judge cut with
      | none => simp
      | some o =>
        have hk := (findLast _ _ _).mp hl
        have hp := liveHit d judge hk.2.1
        rw [latestPoint_eq_none_iff_aux]
        simp_all [hasFirstPoint]
        grind
    · simp [rhythmAnchor?, show d.steps.length < cut by omega]
  cases policy with
  | latestPoint => rfl
  | active choose =>
    rcases active_choiceCases choose d judge cut with h | ⟨o, ha, _⟩
    · rw [h]; exact hla
    · obtain ⟨ho, hc, hp⟩ := anchor_spec_aux (.active choose) d judge ha
      rw [ha, latestPoint_eq_none_iff_aux]
      simp [hasFirstPoint] at hp
      grind

private theorem active_valid_aux (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) {cut o k : Nat}
    (ha : rhythmAnchor? (.active choose) d judge cut = some o)
    (hk : k ≤ cut) (hv : originActive d judge k cut = true) :
    originActive d judge o cut = true := by
  rcases active_choiceCases choose d judge cut with eq | ⟨a, h, hv'⟩
  · rw [eq] at ha
    obtain ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩⟩ := (latestActive_eq_some_iff_aux d judge cut o).mp ha
    · exact h
    · have hh := h k hk; simp_all
  · have h' := Option.some.inj (h.symm.trans ha)
    simpa [h'] using hv'

private theorem active_pass_aux (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut o : Nat)
    (hn : ¬ hasFirstPoint d judge cut) (hf : choose (zeroOrigin d) judge cut = some o)
    (hv : originActive d judge o cut = true) :
    rhythmAnchor? (.active choose) d judge cut = some o := by
  obtain ⟨ho, hc, _⟩ := liveInfo d judge hv
  have ne : liveAnchor d judge cut ≠ none := fun h => by
    have := (liveNone d judge cut).mp h o ho; simp_all
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp ne
  rw [active_form choose d judge cut hc hn, ha, hf]
  simp [ho, hv]

private theorem timeline_fixed_aux (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) {cut o : Nat} {e : Decomposition P}
    (ha : rhythmAnchor? policy d judge cut = some o) (he : d.reorigin? o = some e) :
    rhythmTimeline? policy d judge cut = rhythmAt? e judge cut := by
  simp [rhythmTimeline?, ha, he]

private theorem timeline_supported_aux (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (s : Dir) (cut : Nat)
    (h : rhythmTimeline? policy d judge cut = some (if s = .up then .bottom else .top)) :
    constructionActive d judge s cut = true := by
  cases ha : rhythmAnchor? policy d judge cut with
  | none => simp [rhythmTimeline?, ha] at h
  | some o =>
    cases he : d.reorigin? o with
    | none => simp [rhythmTimeline?, ha, he] at h
    | some e =>
      rw [timeline_fixed_aux policy d judge ha he] at h
      have hi : inConstruction e judge s cut = true := by
        cases s
        · exact (rhythmAt?_eq_bottom_iff e judge cut).mp h
        · exact (rhythmAt?_eq_top_iff e judge cut).mp h
      have hf := (sideOfIn e judge s cut hi).1
      rw [(reorigin?_fields_aux d o he).1] at hf
      exact (memberAct d judge s cut).mpr
        ⟨o, (anchor_spec_aux policy d judge ha).1, by simpa [firstPointAt, he] using hf, e, he, hi⟩

private theorem active_endLive (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) (s : Dir)
    (hs : constructionActive d judge s cut = true) :
    ∃ t, constructionActive d judge t cut = true ∧
      rhythmTimeline? (.active choose) d judge cut = some (if t = .up then .bottom else .top) := by
  obtain ⟨k, hk, _, e, he, hi⟩ := (memberAct d judge s cut).mp hs
  have hv : originActive d judge k cut = true := by cases s <;> simp_all [originActive]
  have hem := liveInfo d judge hv
  cases ha : rhythmAnchor? (.active choose) d judge cut with
  | none =>
    have hl := (latestPoint_eq_none_iff_aux d judge cut).mp
      ((anchor_eq_none_iff_latestPoint (.active choose) d judge cut).mp ha)
    have hhit := liveHit d judge hv
    simp [hasFirstPoint] at hhit
    grind
  | some o =>
    obtain ⟨ho, _, t, z, hp, hz, ht⟩ := liveInfo d judge (active_valid_aux choose d judge ha hk hv)
    refine ⟨t, (memberAct d judge t cut).mpr ⟨o, ho, hp, z, hz, ht⟩, ?_⟩
    rw [timeline_fixed_aux (.active choose) d judge ha hz]
    cases t
    · exact (rhythmAt?_eq_bottom_iff z judge cut).mpr ht
    · exact (rhythmAt?_eq_top_iff z judge cut).mpr ht

private theorem liveIsLatest (d : Decomposition P) (judge : StrengthJudge P) (cut a : Nat)
    (hi : originActive d judge a cut = true) (hn : NoOverlap d judge cut) :
    rhythmAnchor? .latestPoint d judge cut = some a := by
  obtain ⟨h1, hc, s, e, hp, he, hv⟩ := liveInfo d judge hi
  apply (latestPoint_eq_some_iff_aux d judge cut a).mpr
  refine ⟨hc, h1, liveHit d judge hi, ?_⟩
  intro k hak hkc
  have mid := inConstruction_of_le e judge s
    (show e.origin ≤ k by rw [(reorigin?_fields_aux d a he).1]; omega) hkc hv
  have no (t : Dir) : firstPointAt d judge t k = false := by
    cases h : firstPointAt d judge t k with
    | false => rfl
    | true =>
      have h' := hn a k s t hak hkc hp h e he
      simp_all
  exact ⟨no .up, no .down⟩

private theorem policy_anchor_eq_of_noOverlap_aux
    (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) (hn : NoOverlap d judge cut) :
    rhythmAnchor? .latestPoint d judge cut = rhythmAnchor? (.active choose) d judge cut := by
  have hla : rhythmAnchor? .latestPoint d judge cut = rhythmAnchor? .latestActive d judge cut := by
    by_cases hc : cut ≤ d.steps.length
    · rw [latestActive_formula d judge cut hc]
      cases hl : liveAnchor d judge cut with
      | none => rfl
      | some a =>
        obtain ⟨_, hi, _⟩ := (findLast _ _ _).mp hl
        exact liveIsLatest d judge cut a hi hn
    · simp [rhythmAnchor?, show d.steps.length < cut by omega]
  rcases active_choiceCases choose d judge cut with eq | ⟨a, ha, hv⟩
  · rw [eq]; exact hla
  · rw [ha]; exact liveIsLatest d judge cut a hv hn

private theorem fixed_geometry (a b : Decomposition P) (j v : StrengthJudge P)
    (t : a.steps = b.steps) (z : a.ledger.centers = b.ledger.centers)
    (n : a.depth = b.depth) (p : ∀ i, a.prices? i = b.prices? i)
    (o : a.origin = b.origin)
    (f : ∀ s, firstPoint a j s a.origin = firstPoint b v s b.origin) (c : Nat) :
    rhythmAt? a j c = rhythmAt? b v c := by
  have recent (i k : Nat) : a.recent i k = b.recent i k := by simp only [Decomposition.recent, z]
  have phase (k : Nat) : phaseAt a k = phaseAt b k := by simp only [phaseAt, t, recent, o]
  have geom (s : Dir) (k : Nat) : thirdGeometry a s k = thirdGeometry b s k := by
    simp only [thirdGeometry, recent, o, p, t]
    split <;> first | rfl | (split <;> simp_all)
  have third (s : Dir) (k : Nat) : thirdPoint a s k = thirdPoint b s k := by
    simp only [thirdPoint, geom, phase]
  have outcomes (s : Dir) : constructionOutcome? a j s c = constructionOutcome? b v s c := by
    unfold constructionOutcome?
    rw [f]
    simp only [t, n, o, z, recent, isThirdBuy, isThirdSell, isPseudoThirdBuy, isPseudoThirdSell, third]
  simp only [rhythmAt?, outcomes]

private theorem selectSide (d : Decomposition P) (judge : StrengthJudge P) (s : Dir) (cut : Nat)
    (ha : constructionActive d judge s cut = true) :
    ∃ o e, findSide d judge s cut = some o ∧ d.reorigin? o = some e ∧
      inConstruction e judge s cut = true := by
  obtain ⟨k, hk, _, e, he, hi⟩ := (memberAct d judge s cut).mp ha
  cases h : findSide d judge s cut with
  | none =>
    unfold findSide at h
    have hn := List.find?_eq_none.mp h k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
    simp [he, hi] at hn
  | some o =>
    have hp := List.find?_some h
    change (d.reorigin? o).any (fun e => inConstruction e judge s cut) = true at hp
    cases hz : d.reorigin? o with
    | none => simp [hz] at hp
    | some z => exact ⟨o, z, rfl, hz, by simpa [hz] using hp⟩

public section

/-! ## 换观察起点 -/

/-- 换起点有值当且仅当切点不超过段表长度。 -/
theorem reorigin?_isSome_iff (d : Decomposition P) (o : Nat) :
    (d.reorigin? o).isSome = true ↔ o ≤ d.steps.length := by
  by_cases h : o ≤ d.steps.length <;> simp [Decomposition.reorigin?, h]

/-- 换起点之后观察起点就是所给切点，段表、深度、规则、切点表、收笔方向读取与中枢表不变。 -/
theorem reorigin?_fields (d : Decomposition P) (o : Nat) {e : Decomposition P}
    (h : d.reorigin? o = some e) :
    e.origin = o ∧ e.steps = d.steps ∧ e.depth = d.depth ∧ e.rule = d.rule ∧
      e.marks = d.marks ∧ e.closingDir? = d.closingDir? ∧
      e.ledger.centers = d.ledger.centers := by
  exact reorigin?_fields_aux d o h

/-- 若把观察起点换到 `o` 得到分解 `e`，则从 `e` 换到 `k` 与从原分解直接换到 `k` 的返回值相同。 -/
theorem reorigin?_reorigin? (d : Decomposition P) (o k : Nat) {e : Decomposition P}
    (h : d.reorigin? o = some e) : e.reorigin? k = d.reorigin? k := by
  unfold Decomposition.reorigin? at h
  split at h <;> cases h
  rfl

/-- 换到分解自己的观察起点，得到分解本身。 -/
theorem reorigin?_origin (d : Decomposition P) : d.reorigin? d.origin = some d := by
  simp [Decomposition.reorigin?, d.ledger.originBounded]

/-! ## 第一类买卖点的读取 -/

/-- 第一类买卖点的读取不依赖分解上预设的观察起点。 -/
theorem firstPointAt_reorigin (d : Decomposition P) (judge : StrengthJudge P) (o : Nat)
    {e : Decomposition P} (h : d.reorigin? o = some e) (side : Dir) (k : Nat) :
    firstPointAt e judge side k = firstPointAt d judge side k := by
  simp only [firstPointAt, reorigin?_reorigin? d o k h]

/-- 在分解自己的观察起点上，`firstPointAt` 与主干 `firstPoint` 相同。 -/
theorem firstPointAt_origin (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) :
    firstPointAt d judge side d.origin = firstPoint d judge side d.origin := by
  simp [firstPointAt, reorigin?_origin]

/-- 同一个切点不会同时是第一类买点和第一类卖点。 -/
theorem firstPointAt_sides_exclusive (d : Decomposition P) (judge : StrengthJudge P) (k : Nat) :
    ¬ (firstPointAt d judge .up k = true ∧ firstPointAt d judge .down k = true) := by
  cases h : d.reorigin? k with
  | none => simp [firstPointAt, h]
  | some e =>
    simpa [firstPointAt, h] using
      (fun hx => side_exclusive e judge k hx.1 hx.2 :
        ¬ (firstPoint e judge .up k = true ∧ firstPoint e judge .down k = true))

/-- 是第一类买卖点的切点不超过段表长度。 -/
theorem firstPointAt_le_length (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (k : Nat)
    (h : firstPointAt d judge side k = true) : k ≤ d.steps.length := by
  exact firstPointAt_le_length_aux d judge side k h

/-! ## 决定阶段的起点 -/

/-- 任一策略选出的起点都不晚于观察切点，观察切点不越界，且选出的起点是某一侧的第一类买卖点。 -/
theorem rhythmAnchor?_spec (policy : RhythmPolicy P) (d : Decomposition P) (judge : StrengthJudge P)
    (cut o : Nat) (h : rhythmAnchor? policy d judge cut = some o) :
    o ≤ cut ∧ cut ≤ d.steps.length ∧
      (firstPointAt d judge .up o = true ∨ firstPointAt d judge .down o = true) := by
  exact anchor_spec_aux policy d judge h

/-- 最近点策略给出 `o` 当且仅当：观察切点不越界，`o` 不晚于观察切点，`o` 是某一侧的第一类买卖点，
且 `o` 之后到观察切点为止没有别的第一类买卖点。 -/
theorem rhythmAnchor?_latestPoint_eq_some_iff (d : Decomposition P) (judge : StrengthJudge P)
    (cut o : Nat) :
    rhythmAnchor? .latestPoint d judge cut = some o ↔
      cut ≤ d.steps.length ∧ o ≤ cut ∧
      (firstPointAt d judge .up o = true ∨ firstPointAt d judge .down o = true) ∧
      ∀ k, o < k → k ≤ cut →
        firstPointAt d judge .up k = false ∧ firstPointAt d judge .down k = false := by
  exact latestPoint_eq_some_iff_aux d judge cut o

/-- 最近活动策略给出 `o` 当且仅当观察切点不越界、`o` 不晚于观察切点，并且下列两种情形之一成立：
`o` 开启的构造在观察切点仍在进行，且 `o` 之后到观察切点为止没有别的切点开启的构造仍在进行；
或者不晚于观察切点没有任何切点开启的构造仍在进行，而最近点策略给出 `o`。 -/
theorem rhythmAnchor?_latestActive_eq_some_iff (d : Decomposition P) (judge : StrengthJudge P)
    (cut o : Nat) :
    rhythmAnchor? .latestActive d judge cut = some o ↔
      cut ≤ d.steps.length ∧ o ≤ cut ∧
      ((originActive d judge o cut = true ∧
          ∀ k, o < k → k ≤ cut → originActive d judge k cut = false) ∨
        ((∀ k, k ≤ cut → originActive d judge k cut = false) ∧
          rhythmAnchor? .latestPoint d judge cut = some o)) := by
  exact latestActive_eq_some_iff_aux d judge cut o

/-- 开启的构造仍在进行的切点是第一类买卖点，且不晚于观察切点。 -/
theorem originActive_imp_firstPointAt (d : Decomposition P) (judge : StrengthJudge P) (o cut : Nat)
    (h : originActive d judge o cut = true) :
    o ≤ cut ∧ (firstPointAt d judge .up o = true ∨ firstPointAt d judge .down o = true) := by
  exact ⟨(liveInfo d judge h).1, liveHit d judge h⟩

/-- 活动策略下，有仍在进行的切点时，选出的起点仍在进行。 -/
theorem rhythmAnchor?_active_originActive (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut o k : Nat)
    (h : rhythmAnchor? (.active choose) d judge cut = some o)
    (hk : k ≤ cut) (hact : originActive d judge k cut = true) :
    originActive d judge o cut = true := by
  exact active_valid_aux choose d judge h hk hact

/-- 活动策略下，观察切点不是第一类买卖点、且选择函数在归零的分解上给出的切点不晚于观察切点并仍在进行时，
选出的起点就是选择函数给出的切点。 -/
theorem rhythmAnchor?_active_of_choose (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut o : Nat) {e : Decomposition P}
    (hcut : cut ≤ d.steps.length)
    (hnew : firstPointAt d judge .up cut = false ∧ firstPointAt d judge .down cut = false)
    (he : d.reorigin? 0 = some e) (hc : choose e judge cut = some o)
    (ho : o ≤ cut) (hact : originActive d judge o cut = true) :
    rhythmAnchor? (.active choose) d judge cut = some o := by
  have eq : e = zeroOrigin d := by simpa [Decomposition.reorigin?, zeroOrigin, reset] using he.symm
  subst e
  have hn : ¬ hasFirstPoint d judge cut := by simp [hasFirstPoint, hnew.1, hnew.2]
  have ne : liveAnchor d judge cut ≠ none := fun h => by
    have := (liveNone d judge cut).mp h o ho; simp_all
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp ne
  rw [active_form choose d judge cut hcut hn, ha, hc]
  simp [ho, hact]

/-- 活动策略下，选择函数在归零的分解上给出的切点晚于观察切点或不在进行时（无值时前提空真），
选出的起点与最近活动策略选出的相同。 -/
theorem rhythmAnchor?_active_fallback (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) {e : Decomposition P}
    (he : d.reorigin? 0 = some e)
    (bad : ∀ o, choose e judge cut = some o → cut < o ∨ originActive d judge o cut = false) :
    rhythmAnchor? (.active choose) d judge cut = rhythmAnchor? .latestActive d judge cut := by
  have h0 : d.reorigin? 0 = some (zeroOrigin d) := by
    simp [Decomposition.reorigin?, zeroOrigin, reset]
  have eq : zeroOrigin d = e := Option.some.inj (h0.symm.trans he)
  have bad' : ∀ o, choose (zeroOrigin d) judge cut = some o →
      cut < o ∨ originActive d judge o cut = false := eq ▸ bad
  by_cases hc : cut ≤ d.steps.length
  · by_cases h : hasFirstPoint d judge cut
    · rcases h with h | h
      all_goals exact (anchor_self_aux _ d judge _ _ h).trans (anchor_self_aux _ d judge _ _ h).symm
    · change rhythmAnchor? (.active choose) d judge cut =
        rhythmAnchor? (.active fun _ _ _ => none) d judge cut
      rw [active_form choose d judge cut hc h, active_form _ d judge cut hc h]
      cases liveAnchor d judge cut with
      | none => rfl
      | some a =>
        cases v : choose (zeroOrigin d) judge cut with
        | none => rfl
        | some k =>
          rcases bad' k v with hlt | hact
          · simp [Nat.not_le.mpr hlt]
          · simp [hact]
  · simp [rhythmAnchor?, show d.steps.length < cut by omega]

/-- 任一策略下，选起点无值当且仅当：观察切点越界，或不晚于观察切点没有任何第一类买卖点。 -/
theorem rhythmAnchor?_eq_none_iff (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (cut : Nat) :
    rhythmAnchor? policy d judge cut = none ↔
      d.steps.length < cut ∨
      ∀ k, k ≤ cut →
        firstPointAt d judge .up k = false ∧ firstPointAt d judge .down k = false := by
  rw [anchor_eq_none_iff_latestPoint]
  exact latestPoint_eq_none_iff_aux d judge cut

/-- 任一策略下，在一个第一类买卖点上，决定阶段的起点就是它自己。 -/
theorem rhythmAnchor?_self (policy : RhythmPolicy P) (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (k : Nat) (h : firstPointAt d judge side k = true) :
    rhythmAnchor? policy d judge k = some k := by
  exact anchor_self_aux policy d judge side k h

/-- 最近点策略选出的起点随观察切点前进不后退。 -/
theorem rhythmAnchor?_latestPoint_mono (d : Decomposition P) (judge : StrengthJudge P)
    {c c' o o' : Nat} (hc : c ≤ c') (h : rhythmAnchor? .latestPoint d judge c = some o)
    (h' : rhythmAnchor? .latestPoint d judge c' = some o') : o ≤ o' := by
  obtain ⟨_, h1, h2, _⟩ := (rhythmAnchor?_latestPoint_eq_some_iff d judge c o).mp h
  obtain ⟨_, _, _, hn⟩ := (rhythmAnchor?_latestPoint_eq_some_iff d judge c' o').mp h'
  by_contra! hf
  obtain ⟨hu, hd⟩ := hn o hf (by omega)
  simp [hu, hd] at h2

/-- 任一策略下，选出的起点不依赖分解上预设的观察起点。 -/
theorem rhythmAnchor?_reorigin (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (o : Nat) {e : Decomposition P} (h : d.reorigin? o = some e)
    (cut : Nat) : rhythmAnchor? policy e judge cut = rhythmAnchor? policy d judge cut := by
  unfold Decomposition.reorigin? at h
  split at h <;> cases h
  rfl

/-! ## 整段走势上的阶段 -/

/-- 任一策略下，整段读数不依赖分解上预设的观察起点。 -/
theorem rhythmTimeline?_reorigin (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (o : Nat) {e : Decomposition P} (h : d.reorigin? o = some e)
    (cut : Nat) : rhythmTimeline? policy e judge cut = rhythmTimeline? policy d judge cut := by
  unfold Decomposition.reorigin? at h
  split at h <;> cases h
  rfl

/-- 与固定起点读取器一致：策略选出 `o` 时，整段读数等于把观察起点换到 `o` 后主干 `rhythmAt?` 的读数。 -/
theorem rhythmTimeline?_eq_rhythmAt? (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (cut o : Nat) {e : Decomposition P}
    (ha : rhythmAnchor? policy d judge cut = some o) (he : d.reorigin? o = some e) :
    rhythmTimeline? policy d judge cut = rhythmAt? e judge cut := by
  exact timeline_fixed_aux policy d judge ha he

/-- 任一策略下，整段读数有值当且仅当选出的起点有值。 -/
theorem rhythmTimeline?_isSome_iff (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (cut : Nat) :
    (rhythmTimeline? policy d judge cut).isSome = true ↔
      (rhythmAnchor? policy d judge cut).isSome = true := by
  cases ha : rhythmAnchor? policy d judge cut with
  | none => simp [rhythmTimeline?, ha]
  | some o =>
    obtain ⟨ho, hc, hp⟩ := rhythmAnchor?_spec policy d judge cut o ha
    have hb : o ≤ d.steps.length := by omega
    let e := reset d o hb
    have he : d.reorigin? o = some e := by simp [Decomposition.reorigin?, hb, e]
    rw [rhythmTimeline?_eq_rhythmAt? policy d judge cut o ha he]
    simp only [Option.isSome_some, iff_true, Option.isSome_iff_ne_none]
    intro hn
    have g := (rhythmAt?_eq_none_iff e judge cut).mp hn
    have a := (constructionOutcome?_eq_none_iff e judge .up cut).mp g.1
    have b := (constructionOutcome?_eq_none_iff e judge .down cut).mp g.2
    change cut < o ∨ d.steps.length < cut ∨ firstPoint e judge .up o = false at a
    change cut < o ∨ d.steps.length < cut ∨ firstPoint e judge .down o = false at b
    simp [firstPointAt, he] at hp
    grind

/-- 覆盖：任一策略下，从任何一个第一类买卖点起到段表末尾，每个切点都有阶段。 -/
theorem rhythmTimeline?_isSome_of_le (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (side : Dir) {k cut : Nat}
    (hk : firstPointAt d judge side k = true) (hkc : k ≤ cut) (hc : cut ≤ d.steps.length) :
    (rhythmTimeline? policy d judge cut).isSome = true := by
  rw [rhythmTimeline?_isSome_iff, Option.isSome_iff_ne_none]
  intro hn
  rcases (rhythmAnchor?_eq_none_iff policy d judge cut).mp hn with hn | hn
  · omega
  · have hh := hn k hkc
    cases side <;> simp_all

/-- 任一策略下，在第一类买点上读底。 -/
theorem rhythmTimeline?_at_firstBuy (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (k : Nat) (h : firstPointAt d judge .up k = true) :
    rhythmTimeline? policy d judge k = some .bottom := by
  have sa := rhythmAnchor?_self policy d judge .up k h
  cases he : d.reorigin? k with
  | none => simp [firstPointAt, he] at h
  | some e =>
    have hf := (reorigin?_fields d k he).1
    rw [rhythmTimeline?_eq_rhythmAt? policy d judge k k sa he, ← hf]
    simp [firstPointAt, he] at h
    exact (rhythmAt?_origin_bottom_iff e judge).mpr (hf ▸ h)

/-- 任一策略下，在第一类卖点上读顶。 -/
theorem rhythmTimeline?_at_firstSell (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (k : Nat) (h : firstPointAt d judge .down k = true) :
    rhythmTimeline? policy d judge k = some .top := by
  have sa := rhythmAnchor?_self policy d judge .down k h
  cases he : d.reorigin? k with
  | none => simp [firstPointAt, he] at h
  | some e =>
    have hf := (reorigin?_fields d k he).1
    rw [rhythmTimeline?_eq_rhythmAt? policy d judge k k sa he, ← hf]
    simp [firstPointAt, he] at h
    exact (rhythmAt?_origin_top_iff e judge).mpr (hf ▸ h)

/-- 段表里只有一个第一类买卖点时，任一策略的整段读数都与把观察起点设在它上面的主干 `rhythmAt?` 逐点相同。 -/
theorem rhythmTimeline?_single (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (o : Nat) {e : Decomposition P} (he : d.reorigin? o = some e)
    (hit : firstPointAt d judge .up o = true ∨ firstPointAt d judge .down o = true)
    (uniq : ∀ k, firstPointAt d judge .up k = true ∨ firstPointAt d judge .down k = true → k = o)
    (cut : Nat) : rhythmTimeline? policy d judge cut = rhythmAt? e judge cut := by
  have hn : NoOverlap d judge cut := by
    intro a b s t hab _ ha hb
    have f (k : Nat) (u : Dir) (h : firstPointAt d judge u k = true) : k = o := by
      apply uniq; cases u <;> simp_all
    have := f a s ha
    have := f b t hb
    omega
  have hl := (reorigin?_isSome_iff d o).mp (by simp [he])
  have hf := reorigin?_fields d o he
  have hL : rhythmTimeline? .latestPoint d judge cut = rhythmAt? e judge cut := by
    by_cases hc : cut ≤ d.steps.length
    · by_cases h : o ≤ cut
      · have ha : rhythmAnchor? .latestPoint d judge cut = some o := by
          apply (rhythmAnchor?_latestPoint_eq_some_iff d judge cut o).mpr
          refine ⟨hc, h, hit, ?_⟩
          intro k hok _
          constructor
          · cases hu : firstPointAt d judge .up k with
            | false => rfl
            | true => have := uniq k (Or.inl hu); omega
          · cases hd : firstPointAt d judge .down k with
            | false => rfl
            | true => have := uniq k (Or.inr hd); omega
        exact rhythmTimeline?_eq_rhythmAt? .latestPoint d judge cut o ha he
      · have ha : rhythmAnchor? .latestPoint d judge cut = none := by
          cases hh : rhythmAnchor? .latestPoint d judge cut with
          | none => rfl
          | some a =>
            obtain ⟨ha', _, hp⟩ := rhythmAnchor?_spec .latestPoint d judge cut a hh
            have := uniq a hp
            omega
        simp [rhythmTimeline?, ha, rhythmAt?, constructionOutcome?, hf.1, show cut < o by omega]
    · have ha : rhythmAnchor? .latestPoint d judge cut = none := by
        simp [rhythmAnchor?, show d.steps.length < cut by omega]
      simp [rhythmTimeline?, ha, rhythmAt?, constructionOutcome?, hf.2.1,
        show d.steps.length < cut by omega]
  cases policy with
  | latestPoint => exact hL
  | active choose =>
    have hEq : rhythmTimeline? .latestPoint d judge cut =
        rhythmTimeline? (.active choose) d judge cut := by
      simp only [rhythmTimeline?, policy_anchor_eq_of_noOverlap_aux choose d judge cut hn]
    exact hEq.symm.trans hL

/-- 只依赖不晚于观察切点的第一类买卖点（最近点策略）：两份分解的段表、中枢表、深度与端点价格读取相同时，
只要到观察切点为止两侧的第一类买卖点相同（力度判定可以不同），最近点策略的整段读数就相同。 -/
theorem rhythmTimeline?_latestPoint_congr_prefix (a b : Decomposition P)
    (judge judge' : StrengthJudge P) (hs : a.steps = b.steps)
    (hz : a.ledger.centers = b.ledger.centers) (hn : a.depth = b.depth)
    (hp : ∀ i, a.prices? i = b.prices? i) (cut : Nat)
    (h : ∀ k, k ≤ cut → ∀ s, firstPointAt a judge s k = firstPointAt b judge' s k) :
    rhythmTimeline? .latestPoint a judge cut = rhythmTimeline? .latestPoint b judge' cut := by
  by_cases hc : cut ≤ a.steps.length
  · have hc' : cut ≤ b.steps.length := hs ▸ hc
    have pickL : rhythmAnchor? .latestPoint a judge cut =
        rhythmAnchor? .latestPoint b judge' cut := by
      simp only [rhythmAnchor?, Nat.not_lt.mpr hc, Nat.not_lt.mpr hc', ite_false]
      apply find_prefix
      intro k hk
      simp only [List.mem_reverse, List.mem_range] at hk
      simp only [h k (by omega)]
    unfold rhythmTimeline?
    rw [pickL]
    cases hb : rhythmAnchor? .latestPoint b judge' cut with
    | none => rfl
    | some o =>
      have ho := (rhythmAnchor?_spec .latestPoint b judge' cut o hb).1
      have ea : o ≤ a.steps.length := by omega
      have eb : o ≤ b.steps.length := by omega
      simp only [Decomposition.reorigin?, dite_eq_left ea, dite_eq_left eb, Option.bind_some]
      apply fixed_geometry (reset a o ea) (reset b o eb) judge judge' hs hz hn hp rfl
      intro s
      simpa [firstPointAt, Decomposition.reorigin?, ea, eb, reset] using h o ho s
  · have ha : a.steps.length < cut := by omega
    have hb : b.steps.length < cut := hs ▸ ha
    simp [rhythmTimeline?, rhythmAnchor?, ha, hb]

/-- 只依赖不晚于观察切点的第一类买卖点（最近活动策略）：前提同上，最近活动策略的整段读数相同。 -/
theorem rhythmTimeline?_latestActive_congr_prefix (a b : Decomposition P)
    (judge judge' : StrengthJudge P) (hs : a.steps = b.steps)
    (hz : a.ledger.centers = b.ledger.centers) (hn : a.depth = b.depth)
    (hp : ∀ i, a.prices? i = b.prices? i) (cut : Nat)
    (h : ∀ k, k ≤ cut → ∀ s, firstPointAt a judge s k = firstPointAt b judge' s k) :
    rhythmTimeline? .latestActive a judge cut = rhythmTimeline? .latestActive b judge' cut := by
  by_cases hc : cut ≤ a.steps.length
  · have hc' : cut ≤ b.steps.length := hs ▸ hc
    have fe (o : Nat) (ho : o ≤ cut) :
        ((a.reorigin? o).bind fun e => rhythmAt? e judge cut) =
        ((b.reorigin? o).bind fun e => rhythmAt? e judge' cut) := by
      have ea : o ≤ a.steps.length := by omega
      have eb : o ≤ b.steps.length := by omega
      simp only [Decomposition.reorigin?, dite_eq_left ea, dite_eq_left eb, Option.bind_some]
      apply fixed_geometry (reset a o ea) (reset b o eb) judge judge' hs hz hn hp rfl
      intro s
      simpa [firstPointAt, Decomposition.reorigin?, ea, eb, reset] using h o ho s
    have reflect (d : Decomposition P) (w : StrengthJudge P) (o : Nat) :
        originActive d w o cut = true ↔
        ((d.reorigin? o).bind fun e => rhythmAt? e w cut) = some .bottom ∨
        ((d.reorigin? o).bind fun e => rhythmAt? e w cut) = some .top := by
      cases he : d.reorigin? o with
      | none => simp [originActive, he]
      | some e => simp [originActive, he, rhythmAt?_eq_bottom_iff, rhythmAt?_eq_top_iff]
    have pickL : rhythmAnchor? .latestPoint a judge cut =
        rhythmAnchor? .latestPoint b judge' cut := by
      simp only [rhythmAnchor?, Nat.not_lt.mpr hc, Nat.not_lt.mpr hc', ite_false]
      apply find_prefix
      intro k hk
      simp only [List.mem_reverse, List.mem_range] at hk
      simp only [h k (by omega)]
    have pick : rhythmAnchor? .latestActive a judge cut =
        rhythmAnchor? .latestActive b judge' cut := by
      rw [latestActive_formula a judge cut hc, latestActive_formula b judge' cut hc', pickL]
      congr 1
      apply find_prefix
      intro k hk
      simp only [List.mem_reverse, List.mem_range] at hk
      exact Bool.eq_iff_iff.mpr (by rw [reflect, reflect, fe k (by omega)])
    unfold rhythmTimeline?
    rw [pick]
    cases hb : rhythmAnchor? .latestActive b judge' cut with
    | none => rfl
    | some o => exact fe o (rhythmAnchor?_spec .latestActive b judge' cut o hb).1
  · have ha : a.steps.length < cut := by omega
    have hb : b.steps.length < cut := hs ▸ ha
    simp [rhythmTimeline?, rhythmAnchor?, ha, hb]

/-- 任一策略下，相邻两个切点选出同一个起点且都有阶段时，阶段的变化落在 `rhythmStep` 内：
底可以保持或转入中间，顶可以保持或转入中间，中间只能保持。 -/
theorem rhythmTimeline_step_of_anchor_eq (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) {c o : Nat} (hc : c + 1 ≤ d.steps.length)
    (h0 : rhythmAnchor? policy d judge c = some o)
    (h1 : rhythmAnchor? policy d judge (c + 1) = some o)
    {a b : Rhythm} (ha : rhythmTimeline? policy d judge c = some a)
    (hb : rhythmTimeline? policy d judge (c + 1) = some b) : rhythmStep a b = true := by
  have _ := hc
  cases he : d.reorigin? o with
  | none => simp [rhythmTimeline?, h0, he] at ha
  | some e =>
    rw [rhythmTimeline?_eq_rhythmAt? policy d judge c o h0 he] at ha
    rw [rhythmTimeline?_eq_rhythmAt? policy d judge (c + 1) o h1 he] at hb
    exact rhythm_step e judge ha hb

/-- 最近点策略下，观察切点前进一格而没有遇到新的第一类买卖点、且前后都有阶段时，阶段的变化落在 `rhythmStep` 内。 -/
theorem rhythmTimeline_latestPoint_step (d : Decomposition P) (judge : StrengthJudge P) {c : Nat}
    (hc : c + 1 ≤ d.steps.length)
    (hnew : firstPointAt d judge .up (c + 1) = false ∧ firstPointAt d judge .down (c + 1) = false)
    {a b : Rhythm} (ha : rhythmTimeline? .latestPoint d judge c = some a)
    (hb : rhythmTimeline? .latestPoint d judge (c + 1) = some b) : rhythmStep a b = true := by
  cases ho : rhythmAnchor? .latestPoint d judge c with
  | none => simp [rhythmTimeline?, ho] at ha
  | some o =>
    obtain ⟨_, hle, hp, hs⟩ := (rhythmAnchor?_latestPoint_eq_some_iff d judge c o).mp ho
    have h1 : rhythmAnchor? .latestPoint d judge (c + 1) = some o := by
      apply (rhythmAnchor?_latestPoint_eq_some_iff d judge (c + 1) o).mpr
      refine ⟨hc, by omega, hp, fun k hok hk => ?_⟩
      by_cases he : k = c + 1
      · simpa [he] using hnew
      · exact hs k hok (by omega)
    exact rhythmTimeline_step_of_anchor_eq .latestPoint d judge hc ho h1 ha hb

/-! ## 与按构造过程的划分的关系 -/

/-- 任一策略下，读底时确有一次底部构造在进行。 -/
theorem bottom_imp_active (policy : RhythmPolicy P) (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) (h : rhythmTimeline? policy d judge cut = some .bottom) :
    constructionActive d judge .up cut = true := by
  exact timeline_supported_aux policy d judge .up cut h

/-- 任一策略下，读顶时确有一次顶部构造在进行。 -/
theorem top_imp_active (policy : RhythmPolicy P) (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) (h : rhythmTimeline? policy d judge cut = some .top) :
    constructionActive d judge .down cut = true := by
  exact timeline_supported_aux policy d judge .down cut h

/-- 活动策略读中间，当且仅当观察切点不越界、不晚于观察切点已有第一类买卖点、且两侧都没有构造在进行。 -/
theorem active_eq_middle_iff (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmTimeline? (.active choose) d judge cut = some .middle ↔
      (rhythmAnchor? .latestPoint d judge cut).isSome = true ∧
      constructionActive d judge .up cut = false ∧
      constructionActive d judge .down cut = false := by
  have hh := rhythmTimeline?_isSome_iff (.active choose) d judge cut
  have hn := anchor_eq_none_iff_latestPoint (.active choose) d judge cut
  constructor
  · intro hr
    have notlive (s : Dir) : constructionActive d judge s cut = false := by
      cases h : constructionActive d judge s cut with
      | false => rfl
      | true =>
        obtain ⟨t, _, ht⟩ := active_endLive choose d judge cut s h
        rw [hr] at ht
        cases t <;> contradiction
    refine ⟨?_, notlive .up, notlive .down⟩
    cases h : rhythmAnchor? .latestPoint d judge cut with
    | none =>
      have hna := hn.mpr h
      rw [hr, hna] at hh
      simp at hh
    | some _ => rfl
  · rintro ⟨hl, hu, hd⟩
    cases hr : rhythmTimeline? (.active choose) d judge cut with
    | none =>
      have hna : rhythmAnchor? (.active choose) d judge cut = none := by
        cases ha : rhythmAnchor? (.active choose) d judge cut <;> simp_all
      rw [hn.mp hna] at hl
      contradiction
    | some r =>
      cases r
      · have := bottom_imp_active (.active choose) d judge cut hr; simp_all
      · rfl
      · have := top_imp_active (.active choose) d judge cut hr; simp_all

/-- 活动策略的读数在每个观察切点都忠实于按构造过程的划分，不论选择函数是什么。 -/
theorem faithful_active (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    FaithfulAt d judge cut (rhythmTimeline? (.active choose) d judge cut) := by
  refine ⟨?_, ?_, fun hu hd hl => (active_eq_middle_iff choose d judge cut).mpr ⟨hl, hu, hd⟩, ?_⟩
  · intro hu hd
    obtain ⟨s, hs, h⟩ := active_endLive choose d judge cut .up hu
    cases s <;> simp_all
  · intro hd hu
    obtain ⟨s, hs, h⟩ := active_endLive choose d judge cut .down hd
    cases s <;> simp_all
  · intro hn
    simp [rhythmTimeline?, (anchor_eq_none_iff_latestPoint (.active choose) d judge cut).mpr hn]

/-- 两侧都有构造在进行时，活动策略读底或读顶。 -/
theorem active_bottom_or_top_of_both_active
    (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (hu : constructionActive d judge .up cut = true)
    (hd : constructionActive d judge .down cut = true) :
    rhythmTimeline? (.active choose) d judge cut = some .bottom ∨
      rhythmTimeline? (.active choose) d judge cut = some .top := by
  have _ := hd
  obtain ⟨s, _, hs⟩ := active_endLive choose d judge cut .up hu
  cases s <;> simp_all

/-- 两侧都有构造在进行时，`FaithfulAt` 对读数不作任何限制。 -/
theorem faithfulAt_of_both_active (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (hu : constructionActive d judge .up cut = true)
    (hd : constructionActive d judge .down cut = true) (r : Option Rhythm) :
    FaithfulAt d judge cut r := by
  obtain ⟨k, hk, hp, e, he, hi⟩ := (memberAct d judge .up cut).mp hu
  have hv : originActive d judge k cut = true := by simp [originActive, he, hi]
  have hc := (liveInfo d judge hv).2.1
  have hn : rhythmAnchor? .latestPoint d judge cut ≠ none := by
    intro hh
    rcases (latestPoint_eq_none_iff_aux d judge cut).mp hh with h | h
    · omega
    · have := (h k hk).1; simp_all
  simp [FaithfulAt, hu, hd, hn]

/-- 一致域之一：两侧不同时有构造在进行时，任何忠实于按构造过程的划分的读数都等于活动策略的读数，不论选择函数是什么。 -/
theorem faithful_unique_of_not_both_active
    (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (h : ¬ (constructionActive d judge .up cut = true ∧ constructionActive d judge .down cut = true))
    {r : Option Rhythm} (hr : FaithfulAt d judge cut r) :
    r = rhythmTimeline? (.active choose) d judge cut := by
  obtain ⟨a, b, e, hf⟩ := hr
  obtain ⟨a', b', e', f'⟩ := faithful_active choose d judge cut
  cases hu : constructionActive d judge .up cut <;>
    cases hd : constructionActive d judge .down cut <;>
    cases ha : rhythmAnchor? .latestPoint d judge cut <;> simp_all

/-- 表示定理：固定分解与力度判定。一列读数若在每个切点都忠实于按构造过程的划分，在第一类买点上读底、
在第一类卖点上读顶，且两侧都有构造在进行时读底或读顶，那么它就是某个选择函数下活动策略的读数。 -/
theorem active_representation (d : Decomposition P) (judge : StrengthJudge P)
    (r : Nat → Option Rhythm)
    (hf : ∀ cut, FaithfulAt d judge cut (r cut))
    (hbuy : ∀ k, firstPointAt d judge .up k = true → r k = some .bottom)
    (hsell : ∀ k, firstPointAt d judge .down k = true → r k = some .top)
    (hboth : ∀ cut, constructionActive d judge .up cut = true →
      constructionActive d judge .down cut = true → r cut = some .bottom ∨ r cut = some .top) :
    ∃ choose : Decomposition P → StrengthJudge P → Nat → Option Nat,
      ∀ cut, rhythmTimeline? (.active choose) d judge cut = r cut := by
  let choose : Decomposition P → StrengthJudge P → Nat → Option Nat := fun _ _ c =>
    if r c = some .bottom then findSide d judge .up c else findSide d judge .down c
  refine ⟨choose, fun cut => ?_⟩
  by_cases both : constructionActive d judge .up cut = true ∧
      constructionActive d judge .down cut = true
  · by_cases hit : hasFirstPoint d judge cut
    · rcases hit with h | h
      · rw [hbuy cut h]
        exact rhythmTimeline?_at_firstBuy (.active choose) d judge cut h
      · rw [hsell cut h]
        exact rhythmTimeline?_at_firstSell (.active choose) d judge cut h
    · have side (s : Dir) (hs : constructionActive d judge s cut = true)
          (hh : choose (zeroOrigin d) judge cut = findSide d judge s cut) :
          rhythmTimeline? (.active choose) d judge cut = some (if s = .up then .bottom else .top) := by
        obtain ⟨o, e, ho, he, hi⟩ := selectSide d judge s cut hs
        have hv : originActive d judge o cut = true := by cases s <;> simp_all [originActive]
        rw [rhythmTimeline?_eq_rhythmAt? (.active choose) d judge cut o
          (active_pass_aux choose d judge cut o hit (hh.trans ho) hv) he]
        cases s
        · exact (rhythmAt?_eq_bottom_iff e judge cut).mpr hi
        · exact (rhythmAt?_eq_top_iff e judge cut).mpr hi
      rcases hboth cut both.1 both.2 with h | h
      · rw [h]; exact side .up both.1 (by simp [choose, h])
      · rw [h]; exact side .down both.2 (by simp [choose, h])
  · exact (faithful_unique_of_not_both_active choose d judge cut both (hf cut)).symm

/-- 表示范围：固定分解与力度判定，一列读数是某个选择函数下活动策略的读数，当且仅当它在每个切点都忠实于
按构造过程的划分，在第一类买点上读底、在第一类卖点上读顶，且两侧都有构造在进行时读底或读顶。 -/
theorem active_representation_iff (d : Decomposition P) (judge : StrengthJudge P)
    (r : Nat → Option Rhythm) :
    (∃ choose : Decomposition P → StrengthJudge P → Nat → Option Nat,
        ∀ cut, rhythmTimeline? (.active choose) d judge cut = r cut) ↔
      (∀ cut, FaithfulAt d judge cut (r cut)) ∧
      (∀ k, firstPointAt d judge .up k = true → r k = some .bottom) ∧
      (∀ k, firstPointAt d judge .down k = true → r k = some .top) ∧
      (∀ cut, constructionActive d judge .up cut = true →
        constructionActive d judge .down cut = true →
        r cut = some .bottom ∨ r cut = some .top) := by
  constructor
  · rintro ⟨choose, h⟩
    exact ⟨fun cut => h cut ▸ faithful_active choose d judge cut,
      fun k hk => h k ▸ rhythmTimeline?_at_firstBuy (.active choose) d judge k hk,
      fun k hk => h k ▸ rhythmTimeline?_at_firstSell (.active choose) d judge k hk,
      fun cut hu hd => h cut ▸ active_bottom_or_top_of_both_active choose d judge cut hu hd⟩
  · rintro ⟨hf, hb, ht, hboth⟩
    exact active_representation d judge r hf hb ht hboth

/-- 没有重叠的构造时，底部构造与顶部构造不同时在进行。 -/
theorem not_both_active_of_noOverlap (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (h : NoOverlap d judge cut) :
    ¬ (constructionActive d judge .up cut = true ∧ constructionActive d judge .down cut = true) := by
  intro ⟨hu, hd⟩
  obtain ⟨ou, _, hpu, eu, heu, hiu⟩ := (memberAct d judge .up cut).mp hu
  obtain ⟨od, _, hpd, ed, hed, hid⟩ := (memberAct d judge .down cut).mp hd
  have hvu : originActive d judge ou cut = true := by simp [originActive, heu, hiu]
  have hvd : originActive d judge od cut = true := by simp [originActive, hed, hid]
  have hau := liveIsLatest d judge cut ou hvu h
  have had := liveIsLatest d judge cut od hvd h
  have heq := Option.some.inj (hau.symm.trans had)
  subst od
  exact firstPointAt_sides_exclusive d judge ou ⟨hpu, hpd⟩

/-- 一致域之二：到观察切点为止没有重叠的构造时，最近点策略与任意选择函数下的活动策略返回相同的可选起点，也可能都没有起点。 -/
theorem rhythmAnchor?_policy_eq_of_noOverlap
    (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) (h : NoOverlap d judge cut) :
    rhythmAnchor? .latestPoint d judge cut = rhythmAnchor? (.active choose) d judge cut := by
  exact policy_anchor_eq_of_noOverlap_aux choose d judge cut h

/-- 一致域之二：没有重叠的构造时，最近点策略与活动策略的整段读数相同，不论选择函数是什么。 -/
theorem rhythmTimeline?_policy_eq_of_noOverlap
    (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) (h : NoOverlap d judge cut) :
    rhythmTimeline? .latestPoint d judge cut = rhythmTimeline? (.active choose) d judge cut := by
  simp only [rhythmTimeline?, rhythmAnchor?_policy_eq_of_noOverlap choose d judge cut h]

/-- 没有重叠的构造时，最近点策略的读数也忠实于按构造过程的划分。 -/
theorem faithful_latestPoint_of_noOverlap (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) (h : NoOverlap d judge cut) :
    FaithfulAt d judge cut (rhythmTimeline? .latestPoint d judge cut) := by
  rw [rhythmTimeline?_policy_eq_of_noOverlap (fun _ _ _ => none) d judge cut h]
  exact faithful_active (fun _ _ _ => none) d judge cut

end

end Chan.Proofs.RhythmTimelineBasics
