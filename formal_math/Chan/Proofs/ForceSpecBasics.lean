module

public import Chan.Defs.Dynamics.Divergence
public import Chan.Proofs.StructImpulseBasics
public import Chan.Proofs.InterfaceLaws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace Chan.Proofs.ForceSpecBasics

open Chan.Defs.Alt Chan.Defs.Dynamics Chan.Defs.Order Chan.Defs.Signal
open Chan.Defs.Path
open Chan.Proofs.StructImpulseBasics Chan.Proofs.InterfaceLaws

/-- 恒等势，直接读取当前价格。 -/
def pricePotential : CausalPotential := ⟨fun _ x => x⟩

/-- 用过去样本数查询外给时刻表。若所得 `i < j`、`j` 不晚于当前样本且两个端价均可读取，则取末价减首价再除以 `j - i`；否则取零。 -/
def scheduledSpeedPotential (atTime : Nat → Option (Nat × Nat)) : CausalPotential :=
  ⟨fun past x =>
    match atTime past.length with
    | none => 0
    | some (i, j) =>
      if i < j ∧ j ≤ past.length then
        let seen := past ++ [x]
        match seen[i]?, seen[j]? with
        | some p, some q => (q - p) / ((j - i : Nat) : ℚ)
        | _, _ => 0
      else 0⟩

/-- 首个样本的势值取零；此后固定取上一样本到当前样本的一格价差。 -/
def unitSpeedPotential : CausalPotential :=
  scheduledSpeedPotential fun t => if t = 0 then none else some (t - 1, t)

/-- 取当前价格与零的较大者，不读取过去样本。 -/
def clippedPotential : CausalPotential := ⟨fun _ x => max x 0⟩

/-- 窗跨度不变；有锚时把锚的价格核两端换价。 -/
def mapWindowPrices (f : OrderEmb ℚ ℚ) (w : ForceWindow) : ForceWindow :=
  {w with anchor := w.anchor.map (fun (s, core) => (s, mapBarEmb f core))}

/-- 只检查两列能配对的位置。对每一对增量，要求两者均非负或均非正；允许零，不要求两列等长。 -/
def CommonSpeedBranch (xs ys : List ℚ) : Prop :=
  (xs.zip ys).all (fun p => decide ((0 ≤ p.1 ∧ 0 ≤ p.2) ∨ (p.1 ≤ 0 ∧ p.2 ≤ 0))) = true

def pricedLeg (i j : Nat) (hij : i < j) (p q : ℚ) : ImpulseLeg :=
  let s := Seg.ofBounds (if p ≤ q then .up else .down) ⟨min p q, max p q, min_le_max⟩
    ⟨i, j, Nat.le_of_lt hij⟩ p q
    ⟨min_le_left .., le_max_left ..⟩ ⟨min_le_right .., le_max_right ..⟩
  ⟨s, DirectedEndpoints.fromSeg s, hij⟩

/-- 给定正回吐量 `e`，用手给端价依次构造三段：0 到 5，5 到 `5 - e`，再到 6。每段历时一格。 -/
def dipWindow (e : ℚ) (he : 0 < e) : ImpulseWindow :=
  ⟨pricedLeg 0 1 (by decide) 0 5,
    [pricedLeg 1 2 (by decide) 5 (5 - e), pricedLeg 2 3 (by decide) (5 - e) 6], by
      have hd : ¬ (5 : ℚ) ≤ 5 - e := by linarith
      have hu : (5 : ℚ) - e ≤ 6 := by linarith
      simp [ImpulseLeg.followedBy, pricedLeg, Seg.ofBounds, hd, hu, List.isChain_cons_cons]⟩

/-- 手给的对照窗只有一段，入口价为 0，出口价为 6，历时三格。 -/
def mergedDipWindow : ImpulseWindow :=
  ⟨pricedLeg 0 3 (by decide) 0 6, [], List.IsChain.singleton _⟩

end Chan.Proofs.ForceSpecBasics

end

public section

namespace Chan.Proofs.ForceSpecBasics

open Chan.Defs.Alt Chan.Defs.Dynamics Chan.Defs.Order Chan.Defs.Signal
open Chan.Defs.Path
open Chan.Proofs.StructImpulseBasics Chan.Proofs.InterfaceLaws

private theorem orientValue_add (side : Dir) (x y : ℚ) :
    orientValue side (x + y) = orientValue side x + orientValue side y := by
  cases side with
  | up => rfl
  | down =>
    simp only [orientValue]
    ring

private theorem orientValue_mul (side : Dir) (a x : ℚ) :
    orientValue side (a * x) = a * orientValue side x := by
  cases side <;> simp [orientValue]

private theorem orientValue_flip_neg (side : Dir) (x : ℚ) :
    orientValue side.flip (-x) = orientValue side x := by
  cases side <;> simp [Dir.flip, orientValue]

private theorem mapIdx_map_eq {α β γ δ : Type _} (xs : List α) (g : α → β)
    (f₁ : Nat → α → γ) (f₂ : Nat → β → δ) (φ : γ → δ)
    (h : ∀ i x, f₂ i (g x) = φ (f₁ i x)) :
    (xs.map g).mapIdx f₂ = (xs.mapIdx f₁).map φ := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.length_mapIdx, List.length_map] at hi
    simp only [List.getElem_mapIdx, List.getElem_map]
    exact h i xs[i]

private theorem readSamples_affine (kind : ReadingKind) (first a c : ℚ) (rest : List ℚ)
    (ha : 0 ≤ a) :
    readSamples kind (a * first + c) (rest.map (fun x => a * x + c)) =
      a * readSamples kind first rest := by
  have hmap : rest.map (fun x => a * x + c) = (rest.map (a * ·)).map (· + c) := by
    simp [List.map_map, Function.comp_def]
  rw [hmap, readSamples_shift, readSamples_scale kind first a rest ha]

private def evalSpan (pot : CausalPotential) (k : ReadingKind) (e : EndpointConv)
    (s : Span) (h : List ℚ) (side : Dir) : Option ℚ :=
  if s.last ≥ h.length then none else
    let value := fun t x => orientValue side (pot.sample (h.take t) x)
    let points := (h.extract s.first (s.last + 1)).mapIdx (fun i x => value (s.first + i) x)
    match points with
    | [] => none
    | first :: rest =>
      match e with
      | .interiorOnly => some (readSamples k first rest)
      | .fromRest => some (readSamples k 0 points)
      | .withPredecessor =>
        if s.first = 0 then none else
          let prev := s.first - 1
          do
            let x ← h[prev]?
            some (readSamples k (value prev x) points)

private theorem evalForce_eq_evalSpan (pot : CausalPotential) (k : ReadingKind)
    (e : EndpointConv) (w : ForceWindow) (h : List ℚ) (side : Dir) (leg : ForceLeg) :
    evalForce (ForceRecipe.atWindow ⟨pot, k, e⟩ w) h side leg =
      evalSpan pot k e (match leg with | .earlier => w.earlier | .later => w.later) h side := by
  cases leg <;> rfl

private theorem evalSpan_map_affine_nonrest (pot : CausalPotential) (k : ReadingKind)
    (e : EndpointConv) (he : e ≠ .fromRest) (s : Span) (h : List ℚ)
    (side : Dir) (g : ℚ → ℚ) (a b : ℚ) (ha : 0 ≤ a)
    (hpot : ∀ past x, pot.sample (past.map g) (g x) = a * pot.sample past x + b) :
    evalSpan pot k e s (h.map g) side = (evalSpan pot k e s h side).map (a * ·) := by
  unfold evalSpan
  rw [List.length_map]
  by_cases hlen : s.last ≥ h.length
  · simp [hlen]
  · simp only [hlen, ↓reduceIte, extract_map]
    set c := orientValue side b
    have hval : ∀ t x,
        orientValue side (pot.sample ((h.map g).take t) (g x)) =
          a * orientValue side (pot.sample (h.take t) x) + c := by
      intro t x
      rw [take_map, hpot (h.take t) x, orientValue_add, orientValue_mul]
    have hpts :
        ((h.extract s.first (s.last + 1)).map g).mapIdx
            (fun i x => orientValue side (pot.sample ((h.map g).take (s.first + i)) x)) =
          ((h.extract s.first (s.last + 1)).mapIdx
            (fun i x => orientValue side (pot.sample (h.take (s.first + i)) x))).map
            (fun y => a * y + c) :=
      mapIdx_map_eq _ g _ _ (fun y => a * y + c) (fun i x => hval (s.first + i) x)
    rw [hpts]
    generalize
      ((h.extract s.first (s.last + 1)).mapIdx
        (fun i x => orientValue side (pot.sample (h.take (s.first + i)) x))) = pts
    cases pts with
    | nil => rfl
    | cons first rest =>
      cases e with
      | fromRest => exact absurd rfl he
      | interiorOnly =>
        simp only [List.map_cons, Option.map_some]
        exact congrArg some (readSamples_affine k first a c rest ha)
      | withPredecessor =>
        simp only [List.map_cons]
        by_cases hf0 : s.first = 0
        · simp [hf0]
        · simp only [hf0, ↓reduceIte, List.getElem?_map]
          cases h[s.first - 1]? with
          | none => rfl
          | some x =>
            simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
            rw [hval (s.first - 1) x]
            exact congrArg some (by
              simpa [List.map_cons] using readSamples_affine k
                (orientValue side (pot.sample (h.take (s.first - 1)) x)) a c (first :: rest) ha)

/-- 恒等势在窗内起算或以前驱起算时，两种读法均不受整体平移影响。 -/
theorem price_shift_nonrest (k : ReadingKind) (e : EndpointConv)
    (he : e ≠ .fromRest) : ReadingShiftInvariant ⟨pricePotential, k, e⟩ := by
  intro w h side leg b
  rw [evalForce_eq_evalSpan, evalForce_eq_evalSpan]
  have h1 := evalSpan_map_affine_nonrest pricePotential k e he
    (match leg with | .earlier => w.earlier | .later => w.later) h side (· + b) 1 b
    (by norm_num) (fun _ x => by simp [pricePotential])
  simpa using h1

private theorem evalSpan_map_eq (pot : CausalPotential) (k : ReadingKind) (e : EndpointConv)
    (s : Span) (h : List ℚ) (side side' : Dir) (g : ℚ → ℚ)
    (hval : ∀ past x,
      orientValue side' (pot.sample (past.map g) (g x)) = orientValue side (pot.sample past x)) :
    evalSpan pot k e s (h.map g) side' = evalSpan pot k e s h side := by
  unfold evalSpan
  rw [List.length_map]
  by_cases hlen : s.last ≥ h.length
  · simp [hlen]
  · simp only [hlen, ↓reduceIte, extract_map]
    have hpts :
        ((h.extract s.first (s.last + 1)).map g).mapIdx
            (fun i x => orientValue side' (pot.sample ((h.map g).take (s.first + i)) x)) =
          (h.extract s.first (s.last + 1)).mapIdx
            (fun i x => orientValue side (pot.sample (h.take (s.first + i)) x)) := by
      simpa using mapIdx_map_eq (h.extract s.first (s.last + 1)) g
        (fun i x => orientValue side (pot.sample (h.take (s.first + i)) x))
        (fun i x => orientValue side' (pot.sample ((h.map g).take (s.first + i)) x))
        id (fun i x => by rw [take_map]; exact hval (h.take (s.first + i)) x)
    rw [hpts]
    generalize
      ((h.extract s.first (s.last + 1)).mapIdx
        (fun i x => orientValue side (pot.sample (h.take (s.first + i)) x))) = pts
    cases pts with
    | nil => rfl
    | cons first rest =>
      cases e with
      | interiorOnly => rfl
      | fromRest => rfl
      | withPredecessor =>
        by_cases hf0 : s.first = 0
        · simp [hf0]
        · simp only [hf0, ↓reduceIte, List.getElem?_map]
          cases h[s.first - 1]? with
          | none => rfl
          | some x =>
            simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
            rw [take_map, hval (h.take (s.first - 1)) x]

/-- 恒等势在窗内起算或以前驱起算时，正仿射换价使有值读数同比缩放，且保留无值。 -/
theorem price_posAffine_nonrest (k : ReadingKind) (e : EndpointConv)
    (he : e ≠ .fromRest) : PositiveAffineEquiv ⟨pricePotential, k, e⟩ := by
  intro w a b ha h side leg
  rw [evalForce_eq_evalSpan, evalForce_eq_evalSpan]
  exact evalSpan_map_affine_nonrest pricePotential k e he
    (match leg with | .earlier => w.earlier | .later => w.later) h side
    (fun x => a * x + b) a b (le_of_lt ha) (fun _ _ => rfl)

/-- 恒等势的三种起算和两种读法均在价格反号、方向翻转后保持读数。 -/
theorem price_mirror (k : ReadingKind) (e : EndpointConv) (w : ForceWindow) :
    ReadingMirrorSymmetric (ForceRecipe.atWindow ⟨pricePotential, k, e⟩ w) := by
  intro h side leg
  rw [evalForce_eq_evalSpan, evalForce_eq_evalSpan]
  exact evalSpan_map_eq pricePotential k e
    (match leg with | .earlier => w.earlier | .later => w.later) h side side.flip Neg.neg
    (fun _ x => orientValue_flip_neg side x)

private theorem scheduledSpeedPotential_sample_affine (atTime : Nat → Option (Nat × Nat))
    (a b : ℚ) (past : List ℚ) (x : ℚ) :
    (scheduledSpeedPotential atTime).sample (past.map (fun y => a * y + b)) (a * x + b) =
      a * (scheduledSpeedPotential atTime).sample past x := by
  unfold scheduledSpeedPotential
  dsimp only
  rw [List.length_map]
  cases atTime past.length with
  | none => ring
  | some ij =>
    rcases ij with ⟨i, j⟩
    by_cases h : i < j ∧ j ≤ past.length
    · simp only [h, and_self, ↓reduceIte]
      have hseen : past.map (fun y => a * y + b) ++ [a * x + b] =
          (past ++ [x]).map (fun y => a * y + b) := by simp
      rw [hseen, List.getElem?_map, List.getElem?_map]
      cases (past ++ [x])[i]? with
      | none => simp
      | some p =>
        cases (past ++ [x])[j]? with
        | none => simp
        | some q =>
          simp only [Option.map_some]
          ring
    · simp [h]

/-- 固定时刻表的结构速度势不受整体平移影响，三种起算和两种读法均成立。 -/
theorem scheduledSpeed_shift (atTime : Nat → Option (Nat × Nat)) (k : ReadingKind)
    (e : EndpointConv) : ReadingShiftInvariant ⟨scheduledSpeedPotential atTime, k, e⟩ := by
  intro w h side leg b
  rw [evalForce_eq_evalSpan, evalForce_eq_evalSpan]
  exact evalSpan_map_eq (scheduledSpeedPotential atTime) k e
    (match leg with | .earlier => w.earlier | .later => w.later) h side side (· + b)
    (fun past x => by
      have h1 := scheduledSpeedPotential_sample_affine atTime 1 b past x
      have h2 : past.map (· + b) = past.map (fun y => 1 * y + b) := by
        apply List.map_congr_left
        intro y _
        ring
      rw [h2, show x + b = 1 * x + b by ring, h1, one_mul])

private theorem evalSpan_map_scale (pot : CausalPotential) (k : ReadingKind) (e : EndpointConv)
    (s : Span) (h : List ℚ) (side : Dir) (g : ℚ → ℚ) (a : ℚ) (ha : 0 ≤ a)
    (hpot : ∀ past x, pot.sample (past.map g) (g x) = a * pot.sample past x) :
    evalSpan pot k e s (h.map g) side = (evalSpan pot k e s h side).map (a * ·) := by
  unfold evalSpan
  rw [List.length_map]
  by_cases hlen : s.last ≥ h.length
  · simp [hlen]
  · simp only [hlen, ↓reduceIte, extract_map]
    have hval : ∀ t x,
        orientValue side (pot.sample ((h.map g).take t) (g x)) =
          a * orientValue side (pot.sample (h.take t) x) := by
      intro t x
      rw [take_map, hpot (h.take t) x, orientValue_mul]
    have hpts :
        ((h.extract s.first (s.last + 1)).map g).mapIdx
            (fun i x => orientValue side (pot.sample ((h.map g).take (s.first + i)) x)) =
          ((h.extract s.first (s.last + 1)).mapIdx
            (fun i x => orientValue side (pot.sample (h.take (s.first + i)) x))).map (a * ·) :=
      mapIdx_map_eq _ g _ _ (a * ·) (fun i x => hval (s.first + i) x)
    rw [hpts]
    generalize
      ((h.extract s.first (s.last + 1)).mapIdx
        (fun i x => orientValue side (pot.sample (h.take (s.first + i)) x))) = pts
    cases pts with
    | nil => rfl
    | cons first rest =>
      cases e with
      | interiorOnly =>
        simp only [List.map_cons, Option.map_some]
        exact congrArg some (readSamples_scale k first a rest ha)
      | fromRest =>
        simp only [List.map_cons, Option.map_some]
        have h0 : (0 : ℚ) = a * 0 := by ring
        conv_lhs => rw [h0]
        exact congrArg some (by
          simpa [List.map_cons] using readSamples_scale k 0 a (first :: rest) ha)
      | withPredecessor =>
        simp only [List.map_cons]
        by_cases hf0 : s.first = 0
        · simp [hf0]
        · simp only [hf0, ↓reduceIte, List.getElem?_map]
          cases h[s.first - 1]? with
          | none => rfl
          | some x =>
            simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
            rw [hval (s.first - 1) x]
            exact congrArg some (by
              simpa [List.map_cons] using readSamples_scale k
                (orientValue side (pot.sample (h.take (s.first - 1)) x)) a (first :: rest) ha)

/-- 对同一固定时刻表，正仿射换价只缩放读数并保留无值，三种起算和两种读法均成立。 -/
theorem scheduledSpeed_posAffine (atTime : Nat → Option (Nat × Nat)) (k : ReadingKind)
    (e : EndpointConv) : PositiveAffineEquiv ⟨scheduledSpeedPotential atTime, k, e⟩ := by
  intro w a b ha h side leg
  rw [evalForce_eq_evalSpan, evalForce_eq_evalSpan]
  exact evalSpan_map_scale (scheduledSpeedPotential atTime) k e
    (match leg with | .earlier => w.earlier | .later => w.later) h side
    (fun x => a * x + b) a (le_of_lt ha)
    (scheduledSpeedPotential_sample_affine atTime a b)

/-- 对同一固定时刻表，价格反号并翻转方向后，所有起算与读法的读数不变。 -/
theorem scheduledSpeed_mirror (atTime : Nat → Option (Nat × Nat)) (k : ReadingKind)
    (e : EndpointConv) (w : ForceWindow) :
    ReadingMirrorSymmetric (ForceRecipe.atWindow ⟨scheduledSpeedPotential atTime, k, e⟩ w) := by
  intro h side leg
  rw [evalForce_eq_evalSpan, evalForce_eq_evalSpan]
  exact evalSpan_map_eq (scheduledSpeedPotential atTime) k e
    (match leg with | .earlier => w.earlier | .later => w.later) h side side.flip Neg.neg
    (fun past x => by
      have h1 := scheduledSpeedPotential_sample_affine atTime (-1) 0 past x
      have h2 : past.map Neg.neg = past.map (fun y => (-1) * y + 0) := by
        apply List.map_congr_left
        intro y _
        ring
      rw [h2, show -x = (-1) * x + 0 by ring, h1, neg_one_mul, orientValue_flip_neg])

/-- 用同一力度配置、价格历史与比较方向，若严格档判为减弱，则非严格档也判为减弱。 -/
theorem forceWeaker_strict_implies_nonStrict (spec : ForceSpec) (h : List ℚ) (side : Dir)
    (hs : forceWeaker .strict spec h side = true) :
    forceWeaker .nonStrict spec h side = true := by
  unfold forceWeaker at hs ⊢
  cases he : evalForce spec h side .earlier with
  | none => simp [he] at hs
  | some a =>
    cases hl : evalForce spec h side .later with
    | none => simp [he, hl] at hs
    | some b =>
      simp only [he, hl, decide_eq_true_eq] at hs ⊢
      exact le_of_lt hs

private theorem list_min?_map (f : ℚ → ℚ) (hf : StrictMono f) (xs : List ℚ) :
    (xs.map f).min? = xs.min?.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.min?_cons, ih]
    cases xs.min? with
    | none => rfl
    | some m =>
      simp only [Option.map_some, Option.elim_some, ← hf.monotone.map_min]

private theorem list_max?_map (f : ℚ → ℚ) (hf : StrictMono f) (xs : List ℚ) :
    (xs.map f).max? = xs.max?.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.max?_cons, ih]
    cases xs.max? with
    | none => rfl
    | some m =>
      simp only [Option.map_some, Option.elim_some, ← hf.monotone.map_max]

private theorem bounds?_map_strictMono (f : ℚ → ℚ) (hf : StrictMono f) (h : List ℚ) (w : Span) :
    DivGeometry.bounds? (h.map f) w = (DivGeometry.bounds? h w).map (fun (x, y) => (f x, f y)) := by
  unfold DivGeometry.bounds? DivGeometry.samples
  rw [List.length_map]
  by_cases hlen : w.last ≥ h.length
  · simp [hlen]
  · simp only [hlen, ↓reduceIte, extract_map, list_min?_map f hf, list_max?_map f hf]
    cases (h.extract w.first (w.last + 1)).min? with
    | none => rfl
    | some lo =>
      cases (h.extract w.first (w.last + 1)).max? with
      | none => rfl
      | some hi => rfl

/-- 固定闭跨度和方向，对历史逐点严格保序换价，创新极值的判定不变。 -/
theorem makesNewExtreme_strictMono (f : ℚ → ℚ) (hf : StrictMono f) (h : List ℚ)
    (side : Dir) (a c : Span) : MakesNewExtreme (h.map f) side a c = MakesNewExtreme h side a c := by
  unfold MakesNewExtreme
  rw [bounds?_map_strictMono f hf h a, bounds?_map_strictMono f hf h c]
  cases DivGeometry.bounds? h a with
  | none => rfl
  | some x =>
    cases DivGeometry.bounds? h c with
    | none => rfl
    | some y =>
      cases side <;>
        exact decide_eq_decide.mpr hf.lt_iff_lt

/-- 固定闭跨度与方向，严格保序换价不改变端价是否沿该方向推进。 -/
theorem progresses_strictMono (f : ℚ → ℚ) (hf : StrictMono f) (h : List ℚ)
    (side : Dir) (w : Span) : DivGeometry.progresses (h.map f) w side = DivGeometry.progresses h w side := by
  unfold DivGeometry.progresses
  rw [List.getElem?_map, List.getElem?_map]
  cases h[w.first]? with
  | none => rfl
  | some p =>
    cases h[w.last]? with
    | none => rfl
    | some q =>
      cases side <;>
        exact decide_eq_decide.mpr hf.lt_iff_lt

/-- 固定闭跨度，严格保序换价逐项映射存在的最低和最高价，并保留无值。 -/
theorem bounds_strictMono (f : ℚ → ℚ) (hf : StrictMono f) (h : List ℚ) (w : Span) :
    DivGeometry.bounds? (h.map f) w = (DivGeometry.bounds? h w).map (fun (x, y) => (f x, f y)) :=
  bounds?_map_strictMono f hf h w

/-- 同时保序换价中枢和探测价，闭核触及判定不变。 -/
theorem touches_mapEmb (f : OrderEmb ℚ ℚ) (z : Chan.Defs.Center ℚ) (x : ℚ) :
    DivGeometry.touches (centerMapEmb f z) (f.apply x) = DivGeometry.touches z x := by
  unfold DivGeometry.touches
  rw [centerMapEmb_core]
  exact decide_eq_decide.mpr (by simp only [mapBarEmb, f.le_iff])

/-- 逐项用序嵌入给中枢换价，同一方向的 `trendSide` 返回值不变。该判定要求至少有两个中枢，且每对相邻中枢的外缘沿指定方向严格分离。 -/
theorem trendSide_mapEmb (f : OrderEmb ℚ ℚ) (side : Dir) (zs : List (Chan.Defs.Center ℚ)) :
    DivGeometry.trendSide side (zs.map (centerMapEmb f)) = DivGeometry.trendSide side zs := by
  unfold DivGeometry.trendSide
  rw [List.length_map, ← List.map_tail, List.zip_map, List.all_map]
  congr 1
  congr 1
  funext p
  rcases p with ⟨a, b⟩
  simp only [Function.comp_apply, Prod.map_apply, zZone_mapEmb, coreHullMapEmb]
  cases side with
  | up =>
    exact decide_eq_decide.mpr (by simp only [gapUp, mapBarEmb, emb_lt_iff])
  | down =>
    exact decide_eq_decide.mpr (by simp only [gapDown, gapUp, mapBarEmb, emb_lt_iff])

private theorem emb_injective (f : OrderEmb ℚ ℚ) : Function.Injective f.apply := by
  intro a b h
  exact le_antisymm ((f.le_iff a b).1 (le_of_eq h)) ((f.le_iff b a).1 (le_of_eq h.symm))

private theorem mapBarEmb_injective (f : OrderEmb ℚ ℚ) : Function.Injective (mapBarEmb f) := by
  intro a b h
  have hlo : f.apply a.lo = f.apply b.lo := congrArg Bar.lo h
  have hhi : f.apply a.hi = f.apply b.hi := congrArg Bar.hi h
  exact bar_ext (emb_injective f hlo) (emb_injective f hhi)

/-- 用同一序嵌入换价两个窗的锚核后，`matchesWindow` 的结果不变。它比对前后跨度；第一个窗有锚时，还要求两个可选锚相等。 -/
theorem matchesWindow_mapEmb (f : OrderEmb ℚ ℚ) (w v : ForceWindow) :
    DivGeometry.matchesWindow (mapWindowPrices f w) (mapWindowPrices f v) =
      DivGeometry.matchesWindow w v := by
  unfold DivGeometry.matchesWindow mapWindowPrices
  dsimp only
  rw [Option.isNone_map]
  congr 1
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · intro h
    cases hw : w.anchor <;> cases hv : v.anchor <;> simp [hw, hv] at h ⊢
    rcases h with ⟨hs, hb⟩
    exact Prod.ext hs (mapBarEmb_injective f hb)
  · intro h
    exact congrArg (Option.map (fun (s, core) => (s, mapBarEmb f core))) h

private theorem pricedLeg_speedAlong_up (i j : Nat) (hij : i < j) (p q : ℚ) :
    (pricedLeg i j hij p q).speedAlong .up = (q - p) / ((j - i : Nat) : ℚ) := by
  unfold ImpulseLeg.speedAlong orientValue
  rw [segSlope_eq_seg_prices]
  rfl

/-- 对每个正回吐量 `e`，以向上为比较方向，从静止起算，`dipWindow e he` 的末速为 `1 + e`，正变差为 `6 + 2 * e`；
`mergedDipWindow` 的两项读数均为 2。 -/
theorem dip_readings_all (e : ℚ) (he : 0 < e) :
    impulseFromRest .up (dipWindow e he) = ⟨1 + e, 6 + 2 * e⟩ ∧
    impulseFromRest .up mergedDipWindow = ⟨2, 2⟩ := by
  refine ⟨?_, by decide +kernel⟩
  have hsp : speeds .up (dipWindow e he) = [5, -e, 1 + e] := by
    simp only [speeds, dipWindow, List.map_cons, List.map_nil, pricedLeg_speedAlong_up]
    have ha : ((5 : ℚ) - 0) / ((1 - 0 : Nat) : ℚ) = 5 := by norm_num
    have hb : (5 - e - 5) / ((2 - 1 : Nat) : ℚ) = -e := by
      have : ((2 - 1 : Nat) : ℚ) = 1 := by norm_num
      rw [this]
      ring
    have hc : (6 - (5 - e)) / ((3 - 2 : Nat) : ℚ) = 1 + e := by
      have : ((3 - 2 : Nat) : ℚ) = 1 := by norm_num
      rw [this]
      ring
    rw [ha, hb, hc]
  unfold impulseFromRest
  congr 1
  · rw [impulseZero_eq_readSamples, hsp, readSamples_endpointDiff_eq]
    simp only [List.getLastD_cons, List.getLastD_nil]
    ring
  · rw [impulseZero_eq_readSamples, hsp, readSamples_posVar_cons, readSamples_posVar_cons,
      readSamples_posVar_cons, readSamples_nil]
    have h1 : (0 : ℚ) ≤ 5 - 0 := by norm_num
    have h2 : -e - 5 ≤ 0 := by linarith
    have h3 : (0 : ℚ) ≤ 1 + e - -e := by linarith
    rw [max_eq_left h1, max_eq_right h2, max_eq_left h3]
    ring

/-- 对每个正回吐量，以向上为比较方向，从静止起算，`dipWindow` 的正变差比 `mergedDipWindow` 大逾 4。 -/
theorem dip_positiveVariation_gap (e : ℚ) (he : 0 < e) :
    4 < (impulseFromRest .up (dipWindow e he)).positiveVariation -
      (impulseFromRest .up mergedDipWindow).positiveVariation := by
  obtain ⟨h1, h2⟩ := dip_readings_all e he
  rw [h1, h2]
  dsimp only
  linarith

/-- 对每个正半径 `δ`，存在 `0 < e < δ`。以向上为比较方向，从静止起算，此时 `dipWindow` 的末速比 `mergedDipWindow` 低逾半单位，正变差高逾四单位。 -/
theorem dip_jump_in_every_neighborhood (δ : ℚ) (hδ : 0 < δ) :
    ∃ (e : ℚ) (he : 0 < e), e < δ ∧
      (1 / 2 : ℚ) < (impulseFromRest .up mergedDipWindow).terminalSpeed -
        (impulseFromRest .up (dipWindow e he)).terminalSpeed ∧
      4 < (impulseFromRest .up (dipWindow e he)).positiveVariation -
        (impulseFromRest .up mergedDipWindow).positiveVariation := by
  let e : ℚ := min (δ / 2) (1 / 4)
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have hed : e ≤ δ / 2 := min_le_left _ _
  have heq : e ≤ 1 / 4 := min_le_right _ _
  refine ⟨e, he, by linarith, ?_, dip_positiveVariation_gap e he⟩
  obtain ⟨h1, h2⟩ := dip_readings_all e he
  rw [h1, h2]
  dsimp only
  linarith

private theorem commonSpeedBranch_mem {xs ys : List ℚ} (h : CommonSpeedBranch xs ys) :
    ∀ t ∈ xs.zip ys, (0 ≤ t.1 ∧ 0 ≤ t.2) ∨ (t.1 ≤ 0 ∧ t.2 ≤ 0) := by
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp h t ht)

private theorem impulseZero_posVar_self (side : Dir) (w : ImpulseWindow) :
    impulseZero .posVar side (w.first.speedAlong side) w = impulseIn .posVar side w := by
  rw [impulseZero_posVar_eq_in_add, sub_self, max_self, zero_add]

/-- 固定比较方向。若三个窗段数相同，对应段的结构方向与来源跨度相同，且组合窗的端价按非负权重组合，两输入窗的对应窗内速度增量又同支，则组合窗的窗内正变差也按同一权重组合。 -/
theorem impulseIn_posVar_linear_on_common_branch (side : Dir) (a b : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (w w₁ w₂ : ImpulseWindow)
    (hmix : WindowPriceMix a b w w₁ w₂)
    (hbranch : CommonSpeedBranch (speedIncrements (w₁.first.speedAlong side) (speeds side w₁).tail)
      (speedIncrements (w₂.first.speedAlong side) (speeds side w₂).tail)) :
    impulseIn .posVar side w = a * impulseIn .posVar side w₁ + b * impulseIn .posVar side w₂ := by
  rw [← impulseZero_posVar_self side w, ← impulseZero_posVar_self side w₁,
    ← impulseZero_posVar_self side w₂]
  have hfirst : LegPriceMix a b w.first w₁.first w₂.first :=
    hmix.2.2 (w.first, w₁.first, w₂.first) (by simp)
  have hv : w.first.speedAlong side =
      a * w₁.first.speedAlong side + b * w₂.first.speedAlong side :=
    speedAlong_linear side w.first w₁.first w₂.first a b
      hfirst.2.2.1 hfirst.2.2.2.1 hfirst.2.2.2.2.1 hfirst.2.2.2.2.2
  apply impulseZero_posVar_linear_on_common_branch side a b
    (w.first.speedAlong side) (w₁.first.speedAlong side) (w₂.first.speedAlong side)
    ha hb w w₁ w₂ hv hmix
  intro t ht
  have hinc₁ : speedIncrements (w₁.first.speedAlong side) (speeds side w₁) =
      0 :: speedIncrements (w₁.first.speedAlong side) (speeds side w₁).tail := by
    simp only [speedIncrements, speeds, List.map_cons, List.tail_cons, List.zipWith_cons_cons,
      sub_self]
  have hinc₂ : speedIncrements (w₂.first.speedAlong side) (speeds side w₂) =
      0 :: speedIncrements (w₂.first.speedAlong side) (speeds side w₂).tail := by
    simp only [speedIncrements, speeds, List.map_cons, List.tail_cons, List.zipWith_cons_cons,
      sub_self]
  rw [hinc₁, hinc₂, List.zip_cons_cons, List.mem_cons] at ht
  rcases ht with rfl | hmem
  · exact Or.inl ⟨le_rfl, le_rfl⟩
  · exact commonSpeedBranch_mem hbranch t hmem

/-- 固定比较方向。
若三个窗段数相同，对应段的结构方向与来源跨度相同，三个前驱段的结构方向与来源跨度也分别相同且各自与所配窗首相邻，组合窗和组合前驱的端价均按同一组非负权重组合，并且两输入窗的对应速度增量同支，则带前驱正变差按同一组权重组合。
同支检查包括前驱到窗首的增量。 -/
theorem impulsePre_posVar_linear_on_common_branch (side : Dir) (a b : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (w w₁ w₂ : ImpulseWindow)
    (p p₁ p₂ : ImpulseLeg) (hp : LegPriceMix a b p p₁ p₂)
    (adj : p.followedBy w.first) (adj₁ : p₁.followedBy w₁.first) (adj₂ : p₂.followedBy w₂.first)
    (hmix : WindowPriceMix a b w w₁ w₂)
    (hbranch : CommonSpeedBranch (speedIncrements (p₁.speedAlong side) (speeds side w₁))
      (speedIncrements (p₂.speedAlong side) (speeds side w₂))) :
    impulsePre .posVar side p w adj =
      a * impulsePre .posVar side p₁ w₁ adj₁ + b * impulsePre .posVar side p₂ w₂ adj₂ := by
  rw [impulsePre_eq_impulseZero, impulsePre_eq_impulseZero, impulsePre_eq_impulseZero]
  have hpv : p.speedAlong side = a * p₁.speedAlong side + b * p₂.speedAlong side :=
    speedAlong_linear side p p₁ p₂ a b
      hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2
  exact impulseZero_posVar_linear_on_common_branch side a b
    (p.speedAlong side) (p₁.speedAlong side) (p₂.speedAlong side)
    ha hb w w₁ w₂ hpv hmix (commonSpeedBranch_mem hbranch)

end Chan.Proofs.ForceSpecBasics
end
