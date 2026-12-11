import Chan.Defs.Dynamics.Divergence
import Chan.Defs.Signal.Points
import Chan.Proofs.SignalBasics
import Chan.Proofs.ForceSpecBasics

/-! fm42-recipe 路由调查（WF3R 工位，不入库）：`divJudge recipe mode` 族的退化端点与单调性。 -/

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry

namespace WF3RFm42Recipe

/-- 零势：任何历史、任何现价都读 0。 -/
def zeroPot : CausalPotential := ⟨fun _ _ => 0⟩

/-- 零势满足主干已定义的两条势性质（正齐次、镜像反号）。 -/
theorem zeroPot_posHom : PosHomogeneous zeroPot := by
  intro a _ past x; simp [zeroPot]

theorem zeroPot_mirror : MirrorAntiSym zeroPot := by
  intro past x; simp [zeroPot]

theorem orientValue_zero (side : Dir) : orientValue side 0 = 0 := by
  cases side <;> simp [orientValue]

theorem readSamples_zero (k : ReadingKind) (xs : List ℚ) (hxs : ∀ x ∈ xs, x = 0) :
    readSamples k 0 xs = 0 := by
  cases k with
  | endpointDiff =>
    simp only [readSamples]
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx : x = 0 := hxs x (by simp)
      cases xs with
      | nil => simp [hx]
      | cons y ys =>
        have := ih (fun z hz => hxs z (by simp [hz]))
        simpa [List.getLastD_cons] using this
  | posVar =>
    simp only [readSamples]
    suffices h : ∀ (ys : List ℚ), (∀ y ∈ ys, y = 0) →
        (ys.foldl (fun (st : ℚ × ℚ) x => (x, st.2 + max (x - st.1) 0)) ((0 : ℚ), (0 : ℚ))) = (0, 0) by
      rw [h xs hxs]
    intro ys hys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have hy : y = 0 := hys y (by simp)
      subst hy
      simp only [List.foldl_cons, sub_self, max_self, add_zero]
      exact ih (fun z hz => hys z (by simp [hz]))

/-- 主干 `DivergenceBasics.evalSpan`（private）的逐字副本。 -/
def evalSpanX (pot : CausalPotential) (k : ReadingKind) (e : EndpointConv)
    (w : Span) (h : List ℚ) (side : Dir) : Option ℚ :=
  if w.last ≥ h.length then none else
    let value := fun t x => orientValue side (pot.sample (h.take t) x)
    let points := (h.extract w.first (w.last + 1)).mapIdx (fun i x => value (w.first + i) x)
    match points with
    | [] => none
    | first :: rest =>
      match e with
      | .interiorOnly => some (readSamples k first rest)
      | .fromRest => some (readSamples k 0 points)
      | .withPredecessor =>
        if w.first = 0 then none else
          let prev := w.first - 1
          do
            let x ← h[prev]?
            some (readSamples k (value prev x) points)

theorem evalForce_eq_evalSpanX (spec : ForceSpec) (h : List ℚ) (side : Dir)
    (leg : ForceLeg) :
    evalForce spec h side leg =
      evalSpanX spec.potential spec.reading spec.endpoint
        (match leg with | .earlier => spec.window.earlier | .later => spec.window.later) h side := by
  cases leg <;> rfl

theorem evalSpanX_isSome_potential (pot pot' : CausalPotential) (k : ReadingKind)
    (e : EndpointConv) (w : Span) (h : List ℚ) (side : Dir) :
    (evalSpanX pot k e w h side).isSome = (evalSpanX pot' k e w h side).isSome := by
  unfold evalSpanX
  split
  · rfl
  · try simp only
    cases hx : h.extract w.first (w.last + 1) with
    | nil => simp
    | cons x xs =>
      simp only [List.mapIdx_cons]
      cases e with
      | interiorOnly => rfl
      | fromRest => rfl
      | withPredecessor =>
        try simp only
        split
        · rfl
        · cases h[w.first - 1]? <;> rfl

theorem evalSpanX_zeroPot (k : ReadingKind) (e : EndpointConv) (w : Span) (h : List ℚ)
    (side : Dir) :
    evalSpanX zeroPot k e w h side = none ∨ evalSpanX zeroPot k e w h side = some 0 := by
  unfold evalSpanX
  simp only [zeroPot, orientValue_zero]
  split
  · left; rfl
  · cases hx : h.extract w.first (w.last + 1) with
    | nil => left; simp
    | cons x xs =>
      simp only [List.mapIdx_cons]
      have hall : ∀ y ∈ List.mapIdx (fun i _ => (0 : ℚ)) xs, y = 0 := by
        intro y hy
        rw [List.mem_iff_getElem] at hy
        obtain ⟨n, hn, rfl⟩ := hy
        simp
      have hall' : ∀ y ∈ (0 : ℚ) :: List.mapIdx (fun i _ => (0 : ℚ)) xs, y = 0 := by
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · rfl
        · exact hall y hy
      cases e with
      | interiorOnly =>
        right; try simp only
        first | rw [readSamples_zero _ _ hall] | simp [readSamples_zero _ _ hall]
      | fromRest =>
        right; try simp only
        first | rw [readSamples_zero _ _ hall'] | simp [readSamples_zero _ _ hall']
      | withPredecessor =>
        try simp only
        split
        · left; rfl
        · cases h[w.first - 1]? with
          | none => left; rfl
          | some _ =>
            right
            simp only [Option.bind_eq_bind, Option.bind_some]
            first | rw [readSamples_zero _ _ hall'] | simp [readSamples_zero _ _ hall']

/-- 定义域与势无关：换势不改变 `evalForce` 是否有值。 -/
theorem evalForce_isSome_potential (spec : ForceSpec) (pot : CausalPotential)
    (h : List ℚ) (side : Dir) (leg : ForceLeg) :
    (evalForce spec h side leg).isSome = (evalForce {spec with potential := pot} h side leg).isSome := by
  rw [evalForce_eq_evalSpanX, evalForce_eq_evalSpanX]
  exact evalSpanX_isSome_potential _ _ _ _ _ _ _

/-- 零势读数要么无值，要么为 0。 -/
theorem evalForce_zeroPot (spec : ForceSpec) (hp : spec.potential = zeroPot)
    (h : List ℚ) (side : Dir) (leg : ForceLeg) :
    evalForce spec h side leg = none ∨ evalForce spec h side leg = some 0 := by
  rw [evalForce_eq_evalSpanX, hp]
  exact evalSpanX_zeroPot _ _ _ _ _

/-- 零势严格档：力度减弱恒不成立。 -/
theorem forceWeaker_strict_zeroPot (spec : ForceSpec) (hp : spec.potential = zeroPot)
    (h : List ℚ) (side : Dir) : forceWeaker .strict spec h side = false := by
  unfold forceWeaker
  rcases evalForce_zeroPot spec hp h side .earlier with he | he <;>
  rcases evalForce_zeroPot spec hp h side .later with hl | hl <;>
  simp [he, hl]

/-- 任一档、任一势下的减弱，都被同窗同读法同端点的零势非严格档覆盖（零势非严格档 = 两读数皆有定义）。 -/
theorem forceWeaker_le_zero_nonStrict (m : ForceCompareMode) (spec : ForceSpec)
    (h : List ℚ) (side : Dir) (hw : forceWeaker m spec h side = true) :
    forceWeaker .nonStrict {spec with potential := zeroPot} h side = true := by
  have he := evalForce_isSome_potential spec zeroPot h side .earlier
  have hl := evalForce_isSome_potential spec zeroPot h side .later
  have hz1 := evalForce_zeroPot {spec with potential := zeroPot} rfl h side .earlier
  have hz2 := evalForce_zeroPot {spec with potential := zeroPot} rfl h side .later
  unfold forceWeaker at hw ⊢
  cases ha : evalForce spec h side .earlier with
  | none => simp [ha] at hw
  | some a =>
    cases hb : evalForce spec h side .later with
    | none => simp [ha, hb] at hw
    | some b =>
      rw [ha] at he
      rw [hb] at hl
      rcases hz1 with hz1 | hz1 <;> rcases hz2 with hz2 | hz2
      · rw [hz1] at he; simp at he
      · rw [hz1] at he; simp at he
      · rw [hz2] at hl; simp at hl
      · rw [hz1, hz2]; simp

/-- `divJudge` 对 `forceWeaker` 单调：其余合取项与配方、档位无关。 -/
theorem divJudge_mono (r₁ r₂ : ForceRecipe) (m₁ m₂ : ForceCompareMode)
    (hfw : ∀ w past side, forceWeaker m₁ (r₁.atWindow w) past side = true →
      forceWeaker m₂ (r₂.atWindow w) past side = true)
    (h : List ℚ) (d : Decomposition ℚ) (z : Center ℚ) (i j : Nat)
    (hj : divJudge r₁ m₁ h d z i j = true) : divJudge r₂ m₂ h d z i j = true := by
  unfold divJudge at hj ⊢
  simp only [Id.run, pure] at hj ⊢
  cases hc : d.steps[j]? with
  | none => simp [hc] at hj
  | some cSeg =>
    simp only [hc] at hj ⊢
    cases hcl : d.closingDir? j with
    | none => simp [hcl] at hj
    | some side =>
      simp only [hcl] at hj ⊢
      by_cases hlt : j < z.stop
      · simp [hlt] at hj
      · simp only [hlt, ↓reduceIte] at hj ⊢
        cases hp : (d.ledger.centers.takeWhile (fun p => decide (p.start < z.start))).getLast? with
        | none => simp [hp] at hj
        | some prev =>
          simp only [hp] at hj ⊢
          cases hcs0 : d.steps[z.stop]?.map (·.source.first) with
          | none => simp [hcs0] at hj
          | some cStart =>
            simp only [hcs0] at hj ⊢
            cases hsp : span? cStart cSeg.source.last with
            | none => simp [hsp] at hj
            | some c =>
              simp only [hsp] at hj ⊢
              cases hw : trendWindowOfDecomp? d prev z c with
              | none => simp [hw] at hj
              | some w =>
                simp only [hw, Bool.and_eq_true] at hj ⊢
                exact ⟨hj.1, hfw _ _ _ hj.2⟩

/-- `divJudge` 为真则末合取项的 `forceWeaker` 在某窗、某前缀、某方向上为真。 -/
theorem divJudge_true_imp_fw (r : ForceRecipe) (m : ForceCompareMode)
    (h : List ℚ) (d : Decomposition ℚ) (z : Center ℚ) (i j : Nat)
    (hj : divJudge r m h d z i j = true) :
    ∃ w past side, forceWeaker m (r.atWindow w) past side = true := by
  unfold divJudge at hj
  simp only [Id.run, pure] at hj
  cases hc : d.steps[j]? with
  | none => simp [hc] at hj
  | some cSeg =>
    simp only [hc] at hj
    cases hcl : d.closingDir? j with
    | none => simp [hcl] at hj
    | some side =>
      simp only [hcl] at hj
      by_cases hlt : j < z.stop
      · simp [hlt] at hj
      · simp only [hlt, ↓reduceIte] at hj
        cases hp : (d.ledger.centers.takeWhile (fun p => decide (p.start < z.start))).getLast? with
        | none => simp [hp] at hj
        | some prev =>
          simp only [hp] at hj
          cases hcs0 : d.steps[z.stop]?.map (·.source.first) with
          | none => simp [hcs0] at hj
          | some cStart =>
            simp only [hcs0] at hj
            cases hsp : span? cStart cSeg.source.last with
            | none => simp [hsp] at hj
            | some c =>
              simp only [hsp] at hj
              cases hw : trendWindowOfDecomp? d prev z c with
              | none => simp [hw] at hj
              | some w =>
                simp only [hw, Bool.and_eq_true] at hj
                exact ⟨w, _, side, hj.2⟩

/-- 下端 J⊥：零势严格档的 `divJudge` 恒假（任意读法、端点约定、历史）。 -/
theorem divJudge_zero_strict (k : ReadingKind) (e : EndpointConv) (h : List ℚ)
    (d : Decomposition ℚ) (z : Center ℚ) (i j : Nat) :
    divJudge ⟨zeroPot, k, e⟩ .strict h d z i j = false := by
  cases hj : divJudge ⟨zeroPot, k, e⟩ .strict h d z i j with
  | false => rfl
  | true =>
    obtain ⟨w, past, side, hw⟩ := divJudge_true_imp_fw _ _ h d z i j hj
    rw [forceWeaker_strict_zeroPot _ rfl past side] at hw
    cases hw

/-- 上端 J⊤：任一配方任一档的 `divJudge` 为真，则同读法同端点的零势非严格档也为真。 -/
theorem divJudge_le_zero_nonStrict (r : ForceRecipe) (m : ForceCompareMode) (h : List ℚ)
    (d : Decomposition ℚ) (z : Center ℚ) (i j : Nat)
    (hj : divJudge r m h d z i j = true) :
    divJudge {r with potential := zeroPot} .nonStrict h d z i j = true :=
  divJudge_mono r {r with potential := zeroPot} m .nonStrict
    (fun w past side hw => forceWeaker_le_zero_nonStrict m (r.atWindow w) past side hw) h d z i j hj

/-- `firstPoint` 对判定单调。 -/
theorem firstPoint_mono {P : Type _} [LinearOrder P] (d : Decomposition P) (j₁ j₂ : StrengthJudge P)
    (hj : ∀ d z i k, j₁ d z i k = true → j₂ d z i k = true) (side : Dir) (cut : Nat)
    (h : firstPoint d j₁ side cut = true) : firstPoint d j₂ side cut = true := by
  unfold firstPoint at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h ⊢
  obtain ⟨h0, b, hb, h1, hbody⟩ := h
  refine ⟨h0, b, hb, h1, ?_⟩
  cases hrev : b.centers.reverse with
  | nil => simp [hrev] at hbody
  | cons z tail =>
    cases tail with
    | nil => simp [hrev] at hbody
    | cons prev rest =>
      cases hcl : d.closingDir? (cut - 1) with
      | none => simp [hrev, hcl] at hbody
      | some closing =>
        cases hp : d.prices? (cut - 1) with
        | none => simp [hrev, hcl, hp] at hbody
        | some pr =>
          rcases pr with ⟨entry, lastPrice⟩
          simp only [hrev, hcl, hp, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hbody ⊢
          obtain ⟨hA, n, hn, hconn⟩ := hbody
          refine ⟨hA, n, hn, ?_⟩
          cases hget : d.steps[prev.stop + n]? with
          | none => simp [hget] at hconn
          | some connector =>
            simp only [hget, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hconn ⊢
            exact ⟨hconn.1, hj _ _ _ _ hconn.2⟩

/-- 恒假判定下 `firstPoint` 恒假。 -/
theorem firstPoint_false_judge {P : Type} [LinearOrder P] (d : Decomposition P) (side : Dir) (cut : Nat) :
    firstPoint d (fun _ _ _ _ => false) side cut = false := by
  cases hf : firstPoint d (fun _ _ _ _ => false) side cut with
  | false => rfl
  | true =>
    have := Chan.Proofs.SignalBasics.firstPoint_implies_structure_and_judge d _ side cut hf
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hjf⟩ := this
    simp at hjf

/-- `secondStrength?` 对判定单调（取值不变）。 -/
theorem secondStrength_mono {P : Type _} [LinearOrder P] (d : Decomposition P) (j₁ j₂ : StrengthJudge P)
    (hj : ∀ d z i k, j₁ d z i k = true → j₂ d z i k = true) (side : Dir) (cut : Nat)
    (st : SecondStrength) (h : secondStrength? d j₁ side cut = some st) :
    secondStrength? d j₂ side cut = some st := by
  have hfp1 : firstPoint d j₁ side (cut - 2) = true := by
    cases hf : firstPoint d j₁ side (cut - 2) with
    | true => rfl
    | false =>
      unfold secondStrength? at h
      simp [hf] at h
  have hfp2 := firstPoint_mono d j₁ j₂ hj side (cut - 2) hfp1
  unfold secondStrength? at h ⊢
  simp only [hfp1, hfp2] at h ⊢
  exact h

/-- 推论：零势严格档下一类、二类买卖点处处为假。 -/
theorem firstPoint_zero_strict (k : ReadingKind) (e : EndpointConv) (h : List ℚ)
    (d : Decomposition ℚ) (side : Dir) (cut : Nat) :
    firstPoint d (divJudge ⟨zeroPot, k, e⟩ .strict h) side cut = false := by
  have hfun : divJudge ⟨zeroPot, k, e⟩ .strict h = fun _ _ _ _ => false := by
    funext d z i j; exact divJudge_zero_strict k e h d z i j
  rw [hfun]; exact firstPoint_false_judge d side cut

theorem secondStrength_zero_strict (k : ReadingKind) (e : EndpointConv) (h : List ℚ)
    (d : Decomposition ℚ) (side : Dir) (cut : Nat) :
    secondStrength? d (divJudge ⟨zeroPot, k, e⟩ .strict h) side cut = none := by
  cases hs : secondStrength? d (divJudge ⟨zeroPot, k, e⟩ .strict h) side cut with
  | none => rfl
  | some st =>
    have := Chan.Proofs.SignalBasics.secondStrength_some_implies_firstPoint d _ side cut st hs
    rw [firstPoint_zero_strict] at this
    simp at this

/-- 零势就是主干结构速度势族 `scheduledSpeedPotential` 取空时刻表的成员。 -/
theorem zeroPot_eq_emptySchedule :
    zeroPot = Chan.Proofs.ForceSpecBasics.scheduledSpeedPotential (fun _ => none) := rfl

/-- 因而零势配方满足主干已证的三条配方性质（平移不变、正仿射等变、镜像对称），任意读法与端点约定。 -/
theorem zeroRecipe_shift (k : ReadingKind) (e : EndpointConv) :
    ReadingShiftInvariant ⟨zeroPot, k, e⟩ := by
  rw [zeroPot_eq_emptySchedule]; exact Chan.Proofs.ForceSpecBasics.scheduledSpeed_shift _ k e

theorem zeroRecipe_posAffine (k : ReadingKind) (e : EndpointConv) :
    PositiveAffineEquiv ⟨zeroPot, k, e⟩ := by
  rw [zeroPot_eq_emptySchedule]; exact Chan.Proofs.ForceSpecBasics.scheduledSpeed_posAffine _ k e

theorem zeroRecipe_mirror (k : ReadingKind) (e : EndpointConv) (w : ForceWindow) :
    ReadingMirrorSymmetric (ForceRecipe.atWindow ⟨zeroPot, k, e⟩ w) := by
  rw [zeroPot_eq_emptySchedule]; exact Chan.Proofs.ForceSpecBasics.scheduledSpeed_mirror _ k e w

/-- 比较档：同一配方下严格档判定蕴含非严格档判定（主干 `forceWeaker_strict_implies_nonStrict` 经 `divJudge_mono` 上提）。 -/
theorem divJudge_strict_le_nonStrict (r : ForceRecipe) (h : List ℚ) (d : Decomposition ℚ)
    (z : Center ℚ) (i j : Nat) (hj : divJudge r .strict h d z i j = true) :
    divJudge r .nonStrict h d z i j = true :=
  divJudge_mono r r .strict .nonStrict
    (fun w past side hw =>
      Chan.Proofs.ForceSpecBasics.forceWeaker_strict_implies_nonStrict (r.atWindow w) past side hw)
    h d z i j hj

/-- J⊤ 的末合取项只剩"两读数皆有定义"：零势非严格档的 `forceWeaker` 等价于前后两窗读数都有值。 -/
theorem forceWeaker_zero_nonStrict_iff (spec : ForceSpec) (hp : spec.potential = zeroPot)
    (h : List ℚ) (side : Dir) :
    forceWeaker .nonStrict spec h side = true ↔
      ((evalForce spec h side .earlier).isSome ∧ (evalForce spec h side .later).isSome) := by
  unfold forceWeaker
  rcases evalForce_zeroPot spec hp h side .earlier with he | he <;>
  rcases evalForce_zeroPot spec hp h side .later with hl | hl <;>
  simp [he, hl]

end WF3RFm42Recipe

#print axioms WF3RFm42Recipe.divJudge_zero_strict
#print axioms WF3RFm42Recipe.divJudge_le_zero_nonStrict
#print axioms WF3RFm42Recipe.firstPoint_mono
#print axioms WF3RFm42Recipe.secondStrength_mono
#print axioms WF3RFm42Recipe.firstPoint_zero_strict
#print axioms WF3RFm42Recipe.secondStrength_zero_strict
#print axioms WF3RFm42Recipe.zeroRecipe_shift
#print axioms WF3RFm42Recipe.zeroRecipe_posAffine
#print axioms WF3RFm42Recipe.zeroRecipe_mirror
#print axioms WF3RFm42Recipe.zeroPot_posHom
#print axioms WF3RFm42Recipe.zeroPot_mirror
#print axioms WF3RFm42Recipe.divJudge_strict_le_nonStrict
#print axioms WF3RFm42Recipe.forceWeaker_zero_nonStrict_iff
