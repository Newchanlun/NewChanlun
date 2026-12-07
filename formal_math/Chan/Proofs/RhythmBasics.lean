module

public import Chan.Defs.Signal.Rhythm
import Chan.Proofs.DirectionReadersCoupling

namespace Chan.Proofs.RhythmBasics

open Chan.Defs.Signal Chan.Defs.Alt

universe u
variable {P : Type u} [LinearOrder P]

@[expose] public section

/-! ## 辅助定义 -/

/-- 固定分解与力度判定、观察切点前进一格时允许的阶段变化：
底可以保持或转入中间，顶可以保持或转入中间，中间只能保持。 -/
def rhythmStep : Rhythm → Rhythm → Bool
  | .bottom, .bottom => true
  | .bottom, .middle => true
  | .top, .top => true
  | .top, .middle => true
  | .middle, .middle => true
  | _, _ => false

/-- 该侧的第三类买卖点判定：上侧读第三类买点或类第三类买点，下侧读第三类卖点或类第三类卖点。 -/
def thirdOn (d : Decomposition P) (side : Dir) (k : Nat) : Bool :=
  match side with
  | .up => isThirdBuy d k || isPseudoThirdBuy d k
  | .down => isThirdSell d k || isPseudoThirdSell d k

end

private def outcomeEvent (d : Decomposition P) (z : Chan.Defs.Center P)
    (side : Dir) (offset : Nat) : Option ConstructionOutcome :=
  let hasThird (s : Dir) (k : Nat) : Bool :=
    if 0 < d.depth then
      match s with
      | .up => isThirdBuy d k
      | .down => isThirdSell d k
    else
      match s with
      | .up => isPseudoThirdBuy d k
      | .down => isPseudoThirdSell d k
  let k := d.origin + offset
  if decide (d.recent d.origin k = some z) then
    match hasThird side k, hasThird side.flip k with
    | true, false => some ConstructionOutcome.completed
    | false, true => some ConstructionOutcome.failed
    | _, _ => none
  else none

private theorem recent_origin (d : Decomposition P) :
    d.recent d.origin d.origin = none := by
  unfold Decomposition.recent
  have hnil : (d.ledger.centers.filter fun z =>
      decide (d.origin ≤ z.start ∧ z.start + 3 ≤ d.origin)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z _
    simp only [decide_eq_true_eq]
    omega
  rw [hnil]
  rfl

private theorem outcomeEvent_ne_forming (d : Decomposition P) (z : Chan.Defs.Center P)
    (side : Dir) (offset : Nat) :
    outcomeEvent d z side offset ≠ some .forming := by
  unfold outcomeEvent
  dsimp only
  split
  · split <;> simp
  · simp

private theorem findSome?_outcomeEvent_ne_forming (d : Decomposition P)
    (z : Chan.Defs.Center P) (side : Dir) (xs : List Nat) :
    xs.findSome? (outcomeEvent d z side) ≠ some .forming := by
  intro h
  obtain ⟨off, _, hoff⟩ := List.exists_of_findSome?_eq_some h
  exact outcomeEvent_ne_forming d z side off hoff

private theorem findSome?_range_prefix {α : Type _} (f : Nat → Option α)
    {m n : Nat} (hmn : m ≤ n) {a : α}
    (h : (List.range m).findSome? f = some a) :
    (List.range n).findSome? f = some a := by
  have hn : n = m + (n - m) := by omega
  rw [hn, List.range_add, List.findSome?_append, h]
  rfl

private theorem findSome?_range_none_of_le {α : Type _} (f : Nat → Option α)
    {m n : Nat} (hmn : m ≤ n)
    (h : (List.range n).findSome? f = none) :
    (List.range m).findSome? f = none := by
  cases hm : (List.range m).findSome? f with
  | none => rfl
  | some a =>
    have h' := findSome?_range_prefix f hmn hm
    rw [h] at h'
    cases h'

private theorem hasThird_eq_thirdOn (d : Decomposition P) (s : Dir) (k : Nat) :
    (if 0 < d.depth then
      match s with
      | .up => isThirdBuy d k
      | .down => isThirdSell d k
    else
      match s with
      | .up => isPseudoThirdBuy d k
      | .down => isPseudoThirdSell d k) = thirdOn d s k := by
  cases s <;> cases h : d.depth <;>
    simp [thirdOn, isThirdBuy, isThirdSell, isPseudoThirdBuy, isPseudoThirdSell, h]

private theorem firstPoint_exclusive (d : Decomposition P) (judge : StrengthJudge P) (o : Nat)
    (h : firstPoint d judge .up o = true) :
    firstPoint d judge .down o = false := by
  rw [← Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq] at h ⊢
  exact Chan.Proofs.DirectionReadersCoupling.firstPoint_buy_sell_disjoint _ _ d judge o h

public section

/-! ## 构造的结局 -/

/-- 构造结局为 `none` 等价于观察切点早于起点、超出段表长度或起点不是该侧第一类买卖点。 -/
theorem constructionOutcome?_eq_none_iff (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) :
    constructionOutcome? d judge side cut = none ↔
      cut < d.origin ∨ d.steps.length < cut ∨ firstPoint d judge side d.origin = false := by
  unfold constructionOutcome?
  by_cases hcond : (cut < d.origin || d.steps.length < cut || !firstPoint d judge side d.origin) = true
  · simp only [hcond, ite_true, true_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
    rcases hcond with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · simp only [hcond]
    have hne :
        (match (d.ledger.centers.filter fun z => decide (d.origin ≤ z.start)).head? with
        | none => some .forming
        | some z => some (((List.range (cut + 1 - d.origin)).findSome?
            (outcomeEvent d z side)).getD .forming)) ≠ none := by
      cases (d.ledger.centers.filter fun z => decide (d.origin ≤ z.start)).head? <;> simp
    constructor
    · intro h
      exact absurd h hne
    · intro hdisj
      exfalso
      apply hcond
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      rcases hdisj with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3

/-- 若起点是该侧第一类买卖点，则观察起点处的构造结局为 `some .forming`。 -/
theorem constructionOutcome?_origin (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (h : firstPoint d judge side d.origin = true) :
    constructionOutcome? d judge side d.origin = some .forming := by
  unfold constructionOutcome?
  have hle : d.origin ≤ d.steps.length := d.ledger.originBounded
  have hcond : (d.origin < d.origin || d.steps.length < d.origin || !firstPoint d judge side d.origin) = false := by
    simp only [h, Bool.not_true, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp only [hcond, Bool.false_eq_true, ite_false]
  cases (d.ledger.centers.filter fun z => decide (d.origin ≤ z.start)).head? with
  | none => rfl
  | some z =>
    have hsub : d.origin + 1 - d.origin = 1 := by omega
    rw [hsub]
    simp [recent_origin]

/-- 若当前结局为 `some .completed` 或 `some .failed`，则同侧读数在其后直到段表末尾都不变。 -/
theorem constructionOutcome?_settled (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) {c c' : Nat} (hcc : c ≤ c') (hc' : c' ≤ d.steps.length)
    {o : ConstructionOutcome} (ho : o ≠ .forming)
    (h : constructionOutcome? d judge side c = some o) :
    constructionOutcome? d judge side c' = some o := by
  have hne_c : constructionOutcome? d judge side c ≠ none := by rw [h]; simp
  have hguard_c : ¬ (c < d.origin ∨ d.steps.length < c ∨ firstPoint d judge side d.origin = false) :=
    mt (constructionOutcome?_eq_none_iff d judge side c).mpr hne_c
  have hoc : d.origin ≤ c := by omega
  have hfp : firstPoint d judge side d.origin = true := by
    cases hfp' : firstPoint d judge side d.origin
    · exact absurd (Or.inr (Or.inr hfp')) hguard_c
    · rfl
  have hcond_c : (c < d.origin || d.steps.length < c || !firstPoint d judge side d.origin) = false := by
    simp only [hfp, Bool.not_true, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hcond_c' : (c' < d.origin || d.steps.length < c' || !firstPoint d judge side d.origin) = false := by
    simp only [hfp, Bool.not_true, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  unfold constructionOutcome? at h ⊢
  simp only [hcond_c, Bool.false_eq_true, ite_false] at h
  simp only [hcond_c', Bool.false_eq_true, ite_false]
  cases hhead : (d.ledger.centers.filter fun z => decide (d.origin ≤ z.start)).head? with
  | none =>
    rw [hhead] at h
    cases h
    exact absurd rfl ho
  | some z =>
    rw [hhead] at h
    dsimp only at h ⊢
    change some (((List.range (c + 1 - d.origin)).findSome? (outcomeEvent d z side)).getD .forming) = some o at h
    change some (((List.range (c' + 1 - d.origin)).findSome? (outcomeEvent d z side)).getD .forming) = some o
    cases hhit : (List.range (c + 1 - d.origin)).findSome? (outcomeEvent d z side) with
    | none =>
      rw [hhit] at h
      simp at h
      exact absurd h.symm ho
    | some x =>
      rw [hhit] at h
      simp at h
      subst h
      have hpref : (List.range (c' + 1 - d.origin)).findSome? (outcomeEvent d z side) = some x :=
        findSome?_range_prefix (outcomeEvent d z side) (by omega) hhit
      rw [hpref]
      rfl

/-- `inConstruction d judge side cut = true` 等价于 `constructionOutcome? d judge side cut = some .forming`。 -/
theorem inConstruction_iff (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) :
    inConstruction d judge side cut = true ↔
      constructionOutcome? d judge side cut = some .forming := by
  simp [inConstruction]

/-- 观察切点在构造过程之内时，起点与它之间的每个切点也在构造过程之内。 -/
theorem inConstruction_of_le (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) {c c' : Nat} (hoc : d.origin ≤ c) (hcc : c ≤ c')
    (h : inConstruction d judge side c' = true) :
    inConstruction d judge side c = true := by
  rw [inConstruction_iff] at h ⊢
  have hne_c' : constructionOutcome? d judge side c' ≠ none := by rw [h]; simp
  have hguard_c' : ¬ (c' < d.origin ∨ d.steps.length < c' ∨ firstPoint d judge side d.origin = false) :=
    mt (constructionOutcome?_eq_none_iff d judge side c').mpr hne_c'
  have hc'le : c' ≤ d.steps.length := by omega
  have hfp : firstPoint d judge side d.origin = true := by
    cases hfp' : firstPoint d judge side d.origin
    · exact absurd (Or.inr (Or.inr hfp')) hguard_c'
    · rfl
  have hcond_c : (c < d.origin || d.steps.length < c || !firstPoint d judge side d.origin) = false := by
    simp only [hfp, Bool.not_true, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hcond_c' : (c' < d.origin || d.steps.length < c' || !firstPoint d judge side d.origin) = false := by
    simp only [hfp, Bool.not_true, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  unfold constructionOutcome? at h ⊢
  simp only [hcond_c', Bool.false_eq_true, ite_false] at h
  simp only [hcond_c, Bool.false_eq_true, ite_false]
  cases hhead : (d.ledger.centers.filter fun z => decide (d.origin ≤ z.start)).head? with
  | none => rfl
  | some z =>
    rw [hhead] at h
    dsimp only at h ⊢
    change some (((List.range (c' + 1 - d.origin)).findSome? (outcomeEvent d z side)).getD .forming) = some .forming at h
    change some (((List.range (c + 1 - d.origin)).findSome? (outcomeEvent d z side)).getD .forming) = some .forming
    have hnone' : (List.range (c' + 1 - d.origin)).findSome? (outcomeEvent d z side) = none := by
      cases hhit : (List.range (c' + 1 - d.origin)).findSome? (outcomeEvent d z side) with
      | none => rfl
      | some x =>
        rw [hhit] at h
        simp at h
        subst h
        exact absurd hhit (findSome?_outcomeEvent_ne_forming d z side _)
    have hnone : (List.range (c + 1 - d.origin)).findSome? (outcomeEvent d z side) = none :=
      findSome?_range_none_of_le (outcomeEvent d z side) (by omega) hnone'
    rw [hnone]
    rfl

/-- 结局为完成时，从起点到观察切点之间至少有一个切点满足同侧 `thirdOn`：正深度为第三类点，深度零为类第三类点。 -/
theorem completed_imp_third (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat)
    (h : constructionOutcome? d judge side cut = some .completed) :
    ∃ k, d.origin ≤ k ∧ k ≤ cut ∧ thirdOn d side k = true := by
  have hne : constructionOutcome? d judge side cut ≠ none := by rw [h]; simp
  have hguard : ¬ (cut < d.origin ∨ d.steps.length < cut ∨ firstPoint d judge side d.origin = false) :=
    mt (constructionOutcome?_eq_none_iff d judge side cut).mpr hne
  have hoc : d.origin ≤ cut := by omega
  have hfp : firstPoint d judge side d.origin = true := by
    cases hfp' : firstPoint d judge side d.origin
    · exact absurd (Or.inr (Or.inr hfp')) hguard
    · rfl
  have hcond : (cut < d.origin || d.steps.length < cut || !firstPoint d judge side d.origin) = false := by
    simp only [hfp, Bool.not_true, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  unfold constructionOutcome? at h
  simp only [hcond, Bool.false_eq_true, ite_false] at h
  cases hhead : (d.ledger.centers.filter fun z => decide (d.origin ≤ z.start)).head? with
  | none =>
    rw [hhead] at h
    cases h
  | some z =>
    rw [hhead] at h
    dsimp only at h
    change some (((List.range (cut + 1 - d.origin)).findSome? (outcomeEvent d z side)).getD .forming) = some .completed at h
    cases hhit : (List.range (cut + 1 - d.origin)).findSome? (outcomeEvent d z side) with
    | none =>
      rw [hhit] at h
      simp at h
    | some x =>
      rw [hhit] at h
      simp at h
      subst h
      obtain ⟨off, hoff_mem, hoff_eq⟩ := List.exists_of_findSome?_eq_some hhit
      have hoff_lt : off < cut + 1 - d.origin := List.mem_range.mp hoff_mem
      refine ⟨d.origin + off, by omega, by omega, ?_⟩
      unfold outcomeEvent at hoff_eq
      dsimp only at hoff_eq
      split at hoff_eq
      · simp only [hasThird_eq_thirdOn] at hoff_eq
        cases ht1 : thirdOn d side (d.origin + off) <;>
          cases ht2 : thirdOn d side.flip (d.origin + off) <;>
          simp [ht1, ht2] at hoff_eq
        rfl
      · cases hoff_eq

/-- 结局为失败时，从起点到观察切点之间至少有一个切点满足反侧 `thirdOn`：正深度为第三类点，深度零为类第三类点。 -/
theorem failed_imp_third (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat)
    (h : constructionOutcome? d judge side cut = some .failed) :
    ∃ k, d.origin ≤ k ∧ k ≤ cut ∧ thirdOn d side.flip k = true := by
  have hne : constructionOutcome? d judge side cut ≠ none := by rw [h]; simp
  have hguard : ¬ (cut < d.origin ∨ d.steps.length < cut ∨ firstPoint d judge side d.origin = false) :=
    mt (constructionOutcome?_eq_none_iff d judge side cut).mpr hne
  have hoc : d.origin ≤ cut := by omega
  have hfp : firstPoint d judge side d.origin = true := by
    cases hfp' : firstPoint d judge side d.origin
    · exact absurd (Or.inr (Or.inr hfp')) hguard
    · rfl
  have hcond : (cut < d.origin || d.steps.length < cut || !firstPoint d judge side d.origin) = false := by
    simp only [hfp, Bool.not_true, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  unfold constructionOutcome? at h
  simp only [hcond, Bool.false_eq_true, ite_false] at h
  cases hhead : (d.ledger.centers.filter fun z => decide (d.origin ≤ z.start)).head? with
  | none =>
    rw [hhead] at h
    cases h
  | some z =>
    rw [hhead] at h
    dsimp only at h
    change some (((List.range (cut + 1 - d.origin)).findSome? (outcomeEvent d z side)).getD .forming) = some .failed at h
    cases hhit : (List.range (cut + 1 - d.origin)).findSome? (outcomeEvent d z side) with
    | none =>
      rw [hhit] at h
      simp at h
    | some x =>
      rw [hhit] at h
      simp at h
      subst h
      obtain ⟨off, hoff_mem, hoff_eq⟩ := List.exists_of_findSome?_eq_some hhit
      have hoff_lt : off < cut + 1 - d.origin := List.mem_range.mp hoff_mem
      refine ⟨d.origin + off, by omega, by omega, ?_⟩
      unfold outcomeEvent at hoff_eq
      dsimp only at hoff_eq
      split at hoff_eq
      · simp only [hasThird_eq_thirdOn] at hoff_eq
        cases ht1 : thirdOn d side (d.origin + off) <;>
          cases ht2 : thirdOn d side.flip (d.origin + off) <;>
          simp [ht1, ht2] at hoff_eq
        rfl
      · cases hoff_eq

/-- 同一分解、同一力度判定、同一观察切点上，底部构造与顶部构造不同时有值。 -/
theorem constructionOutcome?_sides_exclusive (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) :
    ¬ ((constructionOutcome? d judge .up cut).isSome ∧
        (constructionOutcome? d judge .down cut).isSome) := by
  intro ⟨hu, hd⟩
  have hu_ne : constructionOutcome? d judge .up cut ≠ none := Option.isSome_iff_ne_none.mp hu
  have hd_ne : constructionOutcome? d judge .down cut ≠ none := Option.isSome_iff_ne_none.mp hd
  have hgu := mt (constructionOutcome?_eq_none_iff d judge .up cut).mpr hu_ne
  have hgd := mt (constructionOutcome?_eq_none_iff d judge .down cut).mpr hd_ne
  have hfu : firstPoint d judge .up d.origin = true := by
    cases h : firstPoint d judge .up d.origin
    · exact absurd (Or.inr (Or.inr h)) hgu
    · rfl
  have hfd : firstPoint d judge .down d.origin = false := firstPoint_exclusive d judge d.origin hfu
  exact hgd (Or.inr (Or.inr hfd))

/-! ## 三阶段 -/

/-- `rhythmAt? d judge cut = some .bottom` 等价于 `inConstruction d judge .up cut = true`。 -/
theorem rhythmAt?_eq_bottom_iff (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmAt? d judge cut = some .bottom ↔ inConstruction d judge .up cut = true := by
  rw [inConstruction_iff]
  unfold rhythmAt?
  have hex := constructionOutcome?_sides_exclusive d judge cut
  cases hu : constructionOutcome? d judge .up cut <;>
    cases hd : constructionOutcome? d judge .down cut
  · simp
  · cases ‹ConstructionOutcome› <;> simp
  · cases ‹ConstructionOutcome› <;> simp
  · exfalso
    exact hex ⟨by simp [hu], by simp [hd]⟩

/-- `rhythmAt? d judge cut = some .top` 等价于 `inConstruction d judge .down cut = true`。 -/
theorem rhythmAt?_eq_top_iff (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmAt? d judge cut = some .top ↔ inConstruction d judge .down cut = true := by
  rw [inConstruction_iff]
  unfold rhythmAt?
  have hex := constructionOutcome?_sides_exclusive d judge cut
  cases hu : constructionOutcome? d judge .up cut <;>
    cases hd : constructionOutcome? d judge .down cut
  · simp
  · cases ‹ConstructionOutcome› <;> simp
  · cases ‹ConstructionOutcome› <;> simp
  · exfalso
    exact hex ⟨by simp [hu], by simp [hd]⟩

/-- `rhythmAt? d judge cut = some .middle` 等价于存在某一侧的构造结局为非 `forming` 的有值结果。 -/
theorem rhythmAt?_eq_middle_iff (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmAt? d judge cut = some .middle ↔
      ∃ (side : Dir) (o : ConstructionOutcome),
        constructionOutcome? d judge side cut = some o ∧ o ≠ .forming := by
  unfold rhythmAt?
  have hex := constructionOutcome?_sides_exclusive d judge cut
  cases hu : constructionOutcome? d judge .up cut <;>
    cases hd : constructionOutcome? d judge .down cut
  · constructor
    · intro h; cases h
    · intro ⟨side, o, ho, _⟩
      cases side <;> simp [hu, hd] at ho
  · rename_i od
    cases od with
    | forming =>
      constructor
      · intro h; cases h
      · intro ⟨side, o, ho, hne⟩
        cases side
        · simp [hu] at ho
        · rw [hd] at ho
          cases ho
          exact False.elim (hne rfl)
    | failed =>
      constructor
      · intro _; exact ⟨.down, .failed, hd, by decide⟩
      · intro _; rfl
    | completed =>
      constructor
      · intro _; exact ⟨.down, .completed, hd, by decide⟩
      · intro _; rfl
  · rename_i ou
    cases ou with
    | forming =>
      constructor
      · intro h; cases h
      · intro ⟨side, o, ho, hne⟩
        cases side
        · rw [hu] at ho
          cases ho
          exact False.elim (hne rfl)
        · simp [hd] at ho
    | failed =>
      constructor
      · intro _; exact ⟨.up, .failed, hu, by decide⟩
      · intro _; rfl
    | completed =>
      constructor
      · intro _; exact ⟨.up, .completed, hu, by decide⟩
      · intro _; rfl
  · exfalso
    exact hex ⟨by simp [hu], by simp [hd]⟩

/-- `rhythmAt? d judge cut = none` 等价于买侧与卖侧构造结局同为 `none`。 -/
theorem rhythmAt?_eq_none_iff (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmAt? d judge cut = none ↔
      constructionOutcome? d judge .up cut = none ∧
        constructionOutcome? d judge .down cut = none := by
  unfold rhythmAt?
  have hex := constructionOutcome?_sides_exclusive d judge cut
  cases hu : constructionOutcome? d judge .up cut <;>
    cases hd : constructionOutcome? d judge .down cut
  · simp
  · cases ‹ConstructionOutcome› <;> simp
  · cases ‹ConstructionOutcome› <;> simp
  · exfalso
    exact hex ⟨by simp [hu], by simp [hd]⟩

/-- 观察起点处的阶段为 `some .bottom` 等价于起点是第一类买点。 -/
theorem rhythmAt?_origin_bottom_iff (d : Decomposition P) (judge : StrengthJudge P) :
    rhythmAt? d judge d.origin = some .bottom ↔ firstPoint d judge .up d.origin = true := by
  rw [rhythmAt?_eq_bottom_iff, inConstruction_iff]
  constructor
  · intro h
    cases hfp : firstPoint d judge .up d.origin
    · have hnone : constructionOutcome? d judge .up d.origin = none :=
        (constructionOutcome?_eq_none_iff d judge .up d.origin).mpr (Or.inr (Or.inr hfp))
      rw [hnone] at h
      cases h
    · rfl
  · exact constructionOutcome?_origin d judge .up

/-- 观察起点处的阶段为 `some .top` 等价于起点是第一类卖点。 -/
theorem rhythmAt?_origin_top_iff (d : Decomposition P) (judge : StrengthJudge P) :
    rhythmAt? d judge d.origin = some .top ↔ firstPoint d judge .down d.origin = true := by
  rw [rhythmAt?_eq_top_iff, inConstruction_iff]
  constructor
  · intro h
    cases hfp : firstPoint d judge .down d.origin
    · have hnone : constructionOutcome? d judge .down d.origin = none :=
        (constructionOutcome?_eq_none_iff d judge .down d.origin).mpr (Or.inr (Or.inr hfp))
      rw [hnone] at h
      cases h
    · rfl
  · exact constructionOutcome?_origin d judge .down

/-- 观察切点处有阶段时，往后直到段表末尾的每个切点也有阶段。 -/
theorem rhythmAt?_isSome_of_le (d : Decomposition P) (judge : StrengthJudge P)
    {c c' : Nat} (hcc : c ≤ c') (hc' : c' ≤ d.steps.length)
    (h : (rhythmAt? d judge c).isSome) : (rhythmAt? d judge c').isSome := by
  rw [Option.isSome_iff_ne_none] at h ⊢
  intro hnone'
  have ⟨hu', hd'⟩ := (rhythmAt?_eq_none_iff d judge c').mp hnone'
  apply h
  rw [rhythmAt?_eq_none_iff]
  constructor
  · have hgu' := (constructionOutcome?_eq_none_iff d judge .up c').mp hu'
    rw [constructionOutcome?_eq_none_iff]
    rcases hgu' with h1 | h2 | h3
    · exact Or.inl (by omega)
    · omega
    · exact Or.inr (Or.inr h3)
  · have hgd' := (constructionOutcome?_eq_none_iff d judge .down c').mp hd'
    rw [constructionOutcome?_eq_none_iff]
    rcases hgd' with h1 | h2 | h3
    · exact Or.inl (by omega)
    · omega
    · exact Or.inr (Or.inr h3)

/-- 固定分解与力度判定，若相邻切点分别读出 `some a` 和 `some b`，则 `rhythmStep a b = true`。 -/
theorem rhythm_step (d : Decomposition P) (judge : StrengthJudge P) {c : Nat}
    {a b : Rhythm} (ha : rhythmAt? d judge c = some a)
    (hb : rhythmAt? d judge (c + 1) = some b) : rhythmStep a b = true := by
  have hb_ne : rhythmAt? d judge (c + 1) ≠ none := by rw [hb]; simp
  have hle : c + 1 ≤ d.steps.length := by
    by_contra hgt
    have hlt : d.steps.length < c + 1 := by omega
    have hnone : rhythmAt? d judge (c + 1) = none := by
      rw [rhythmAt?_eq_none_iff]
      exact ⟨(constructionOutcome?_eq_none_iff d judge .up (c + 1)).mpr (Or.inr (Or.inl hlt)),
             (constructionOutcome?_eq_none_iff d judge .down (c + 1)).mpr (Or.inr (Or.inl hlt))⟩
    exact hb_ne hnone
  cases a with
  | bottom =>
    have hu : constructionOutcome? d judge .up c = some .forming :=
      (inConstruction_iff d judge .up c).mp ((rhythmAt?_eq_bottom_iff d judge c).mp ha)
    have hu_ne : constructionOutcome? d judge .up c ≠ none := by rw [hu]; simp
    have hgu := mt (constructionOutcome?_eq_none_iff d judge .up c).mpr hu_ne
    have hfu : firstPoint d judge .up d.origin = true := by
      cases h : firstPoint d judge .up d.origin
      · exact absurd (Or.inr (Or.inr h)) hgu
      · rfl
    have hfd : firstPoint d judge .down d.origin = false := firstPoint_exclusive d judge d.origin hfu
    have hd1 : constructionOutcome? d judge .down (c + 1) = none :=
      (constructionOutcome?_eq_none_iff d judge .down (c + 1)).mpr (Or.inr (Or.inr hfd))
    cases b with
    | bottom => rfl
    | middle => rfl
    | top =>
      have ht := (inConstruction_iff d judge .down (c + 1)).mp ((rhythmAt?_eq_top_iff d judge (c + 1)).mp hb)
      rw [hd1] at ht
      cases ht
  | top =>
    have hd : constructionOutcome? d judge .down c = some .forming :=
      (inConstruction_iff d judge .down c).mp ((rhythmAt?_eq_top_iff d judge c).mp ha)
    have hd_ne : constructionOutcome? d judge .down c ≠ none := by rw [hd]; simp
    have hgd := mt (constructionOutcome?_eq_none_iff d judge .down c).mpr hd_ne
    have hfd : firstPoint d judge .down d.origin = true := by
      cases h : firstPoint d judge .down d.origin
      · exact absurd (Or.inr (Or.inr h)) hgd
      · rfl
    have hfu : firstPoint d judge .up d.origin = false := by
      cases h : firstPoint d judge .up d.origin
      · rfl
      · have hcontra := firstPoint_exclusive d judge d.origin h
        rw [hfd] at hcontra
        cases hcontra
    have hu1 : constructionOutcome? d judge .up (c + 1) = none :=
      (constructionOutcome?_eq_none_iff d judge .up (c + 1)).mpr (Or.inr (Or.inr hfu))
    cases b with
    | top => rfl
    | middle => rfl
    | bottom =>
      have hbot := (inConstruction_iff d judge .up (c + 1)).mp ((rhythmAt?_eq_bottom_iff d judge (c + 1)).mp hb)
      rw [hu1] at hbot
      cases hbot
  | middle =>
    obtain ⟨side, o, ho, hne⟩ := (rhythmAt?_eq_middle_iff d judge c).mp ha
    have ho1 : constructionOutcome? d judge side (c + 1) = some o :=
      constructionOutcome?_settled d judge side (Nat.le_succ c) hle hne ho
    have hm1 : rhythmAt? d judge (c + 1) = some .middle :=
      (rhythmAt?_eq_middle_iff d judge (c + 1)).mpr ⟨side, o, ho1, hne⟩
    rw [hb] at hm1
    cases hm1
    rfl

/-- 进入中间之后，往后直到段表末尾的每个切点都是中间。 -/
theorem rhythm_middle_absorbing (d : Decomposition P) (judge : StrengthJudge P)
    {c c' : Nat} (hcc : c ≤ c') (hc' : c' ≤ d.steps.length)
    (h : rhythmAt? d judge c = some .middle) : rhythmAt? d judge c' = some .middle := by
  obtain ⟨side, o, ho, hne⟩ := (rhythmAt?_eq_middle_iff d judge c).mp h
  have ho' : constructionOutcome? d judge side c' = some o :=
    constructionOutcome?_settled d judge side hcc hc' hne ho
  exact (rhythmAt?_eq_middle_iff d judge c').mpr ⟨side, o, ho', hne⟩

end

end Chan.Proofs.RhythmBasics
