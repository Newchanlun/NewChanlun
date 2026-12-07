module

public import Chan.Defs.Path.Symmetry
public import Chan.Defs.Base.Pen
public import Chan.Proofs.PenInvariantsOldDecomp

/-!
# 笔解析器序对偶不变式（#2560 第 3 项，INV-2）

本模块形式化证明 #2560 第 3 项（INV-2 对偶性），仅依赖 `Chan.Defs.Path.Symmetry`、
`Chan.Defs.Base.Pen` 与 `Chan.Proofs.PenInvariantsOldDecomp`，不依赖第 1 项预算证明：
价格类型替换为 `OrderDual P`、合并 K 线取 `dualMergedBar`（基于 `Chan.Defs.Path.dualBar` 并交换
`MergedBar.lowAt` 与 `MergedBar.highAt`）、时间序与破平策略 `tie` 保持不变时，`Chan.Defs.Base.penPivots`、
`Chan.Defs.Base.parsePens`、`Chan.Defs.Base.penOnlineState`、`Chan.Defs.Base.ValidPenDecomp`
及 `Chan.Proofs.PenInvariantsOldDecomp.ValidPenDecompOld` 均严格等变或等价；配合
`Chan.Defs.Base.klineNormalize` 翻转初始包含方向后，端到端取笔同样严格等变。
-/

@[expose] public section

namespace Chan.Proofs.PenInvariantsDual

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenInvariantsOldDecomp


universe u
variable {P : Type u} [LinearOrder P]

/-! ## 第一部分：对偶映射定义 -/

/-- `TripleKind` 在序对偶下的翻转。 -/
def flipTriple : TripleKind → TripleKind
  | .rising => .falling
  | .falling => .rising
  | .top => .bottom
  | .bottom => .top

/-- `FractalKind` 在序对偶下的翻转。 -/
def flipKind : FractalKind → FractalKind
  | .top => .bottom
  | .bottom => .top

/-- `MergedBar` 在序对偶下的像：区间取 `dualBar`，并交换实现高、低极值的原始下标 `MergedBar.lowAt` 与 `MergedBar.highAt`。 -/
def dualMergedBar (b : MergedBar P) : MergedBar (OrderDual P) :=
  ⟨dualBar b.range, b.source, b.highAt, b.lowAt⟩

private theorem dualBar_strictUp_iff (a b : Bar P) :
    (dualBar a).strictUp (dualBar b) ↔ b.strictUp a := by
  simp only [dualBar, Bar.strictUp, OrderDual.toDual_lt_toDual]
  exact and_comm

private theorem dualBar_contains_iff (a b : Bar P) :
    (dualBar a).contains (dualBar b) ↔ a.contains b := by
  simp only [dualBar, Bar.contains, OrderDual.toDual_le_toDual]
  exact and_comm

private theorem hasInclusion_dualBar_iff (a b : Bar P) :
    hasInclusion (dualBar a) (dualBar b) ↔ hasInclusion a b := by
  simp [hasInclusion, dualBar_contains_iff]

/-- 回答 #2560 第 3 项（INV-2）并为第 5、6 项提供对偶桥梁：无额外前提，
`Chan.Defs.Base.IsInclusionFree` 在 `dualMergedBar` 下双向等价。 -/
theorem isInclusionFree_dualMergedBar_iff (bars : List (MergedBar P)) :
    IsInclusionFree (bars.map dualMergedBar) ↔ IsInclusionFree bars := by
  unfold IsInclusionFree
  induction bars with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b bs =>
      simp only [List.map_cons, List.isChain_cons_cons, dualMergedBar, hasInclusion_dualBar_iff]
      exact and_congr_right fun _ => ih

/-- 回答 #2560 第 3 项（INV-2 辅助）：无额外前提，主干 `Chan.Defs.Base.classifyTriple` 在
`Chan.Defs.Path.dualBar` 价格对偶下与 `flipTriple` 交换。 -/
theorem classifyTriple_dual (a b c : Bar P) :
    classifyTriple (dualBar a) (dualBar b) (dualBar c) =
      (classifyTriple a b c).map flipTriple := by
  unfold classifyTriple
  simp only [Bar.strictDown, dualBar_strictUp_iff]
  by_cases h1 : a.strictUp b
  · have h1' : ¬ b.strictUp a := fun hc => lt_asymm h1.1 hc.1
    by_cases h2 : b.strictUp c
    · have h2' : ¬ c.strictUp b := fun hc => lt_asymm h2.1 hc.1
      simp only [ite_eq_left h1, ite_eq_right h1', ite_eq_left h2, ite_eq_right h2', Option.map_some, flipTriple]
    · by_cases h2' : c.strictUp b
      · simp only [ite_eq_left h1, ite_eq_right h1', ite_eq_right h2, ite_eq_left h2', Option.map_some, flipTriple]
      · simp only [ite_eq_left h1, ite_eq_right h1', ite_eq_right h2, ite_eq_right h2', Option.map_none]
  · by_cases h1' : b.strictUp a
    · by_cases h2 : b.strictUp c
      · have h2' : ¬ c.strictUp b := fun hc => lt_asymm h2.1 hc.1
        simp only [ite_eq_right h1, ite_eq_left h1', ite_eq_left h2, ite_eq_right h2', Option.map_some, flipTriple]
      · by_cases h2' : c.strictUp b
        · simp only [ite_eq_right h1, ite_eq_left h1', ite_eq_right h2, ite_eq_left h2', Option.map_some, flipTriple]
        · simp only [ite_eq_right h1, ite_eq_left h1', ite_eq_right h2, ite_eq_right h2', Option.map_none]
    · simp only [ite_eq_right h1, ite_eq_right h1', Option.map_none]

/-- `LocalFractal` 在序对偶下的像。 -/
def dualLocalFractal (f : LocalFractal P) : LocalFractal (OrderDual P) :=
  ⟨f.first, dualMergedBar f.left, dualMergedBar f.middle, dualMergedBar f.right, flipKind f.kind, by
    change classifyTriple (dualBar f.left.range) (dualBar f.middle.range) (dualBar f.right.range) = _
    rw [classifyTriple_dual, f.shape]
    cases f.kind <;> rfl⟩

/-- `RetainedFractal` 在序对偶下的像。 -/
def dualRetainedFractal (rf : RetainedFractal P) : RetainedFractal (OrderDual P) :=
  ⟨dualLocalFractal rf.pivot, rf.previous.map dualLocalFractal, by
    intro p hp
    simp only [Option.mem_def, Option.map_eq_some_iff] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hsep := rf.separated q hq
    refine ⟨?_, hsep.2⟩
    intro hk
    have : q.kind = rf.pivot.kind := by
      cases h1 : q.kind <;> cases h2 : rf.pivot.kind <;>
        simp [dualLocalFractal, flipKind, h1, h2] at hk ⊢
    exact hsep.1 this⟩

/-- `Pen` 在序对偶下的像。 -/
def dualPen (p : Pen P) : Pen (OrderDual P) :=
  ⟨dualRetainedFractal p.start, dualRetainedFractal p.stop, by
    simp [dualRetainedFractal, p.linked]⟩

/-- `PenOnlineState` 在序对偶下的像：方向翻转、阶段保持不变。 -/
def dualOnlineState (s : PenOnlineState) : PenOnlineState :=
  ⟨s.dir.flip, s.phase⟩

/-- `PenPivotCluster` 在序对偶下的像。 -/
private def dualCluster (c : PenPivotCluster P) : PenPivotCluster (OrderDual P) :=
  ⟨(dualLocalFractal c.first.1, c.first.2.map dualLocalFractal),
   c.laterRev.map fun (u, pref) => (dualLocalFractal u, pref.map dualLocalFractal)⟩

/-! ## 第二部分：基础字段与扫描、`ValidPenPair` 对偶 -/

/-- 回答 #2560 第 3 项（INV-2）并为第 5、6 项提供对偶桥梁：无额外前提，
`dualLocalFractal` 对应的 `Chan.Defs.Base.LocalFractal.extreme` 恰为原极值的 `OrderDual.toDual`。 -/
theorem dualLocalFractal_extreme (f : LocalFractal P) :
    (dualLocalFractal f).extreme = OrderDual.toDual f.extreme := by
  unfold LocalFractal.extreme
  cases h : f.kind <;> simp [dualLocalFractal, flipKind, dualMergedBar, dualBar, h]

private theorem dualLocalFractal_extremeAt (f : LocalFractal P) :
    (dualLocalFractal f).extremeAt = f.extremeAt := by
  unfold LocalFractal.extremeAt
  cases h : f.kind <;> simp [dualLocalFractal, flipKind, dualMergedBar, h]

private theorem dualLocalFractal_center (f : LocalFractal P) :
    (dualLocalFractal f).center = f.center := rfl

private theorem hullInterval_dual (a : Bar P) (bs : List (Bar P)) :
    hullInterval (dualBar a) (bs.map dualBar) = dualBar (hullInterval a bs) := by
  unfold hullInterval
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hstep :
        (⟨min (dualBar a).lo (dualBar b).lo, max (dualBar a).hi (dualBar b).hi,
          le_trans (min_le_left _ _) (le_trans (dualBar a).ordered (le_max_left _ _))⟩ : Bar (OrderDual P)) =
        dualBar ⟨min a.lo b.lo, max a.hi b.hi,
          le_trans (min_le_left _ _) (le_trans a.ordered (le_max_left _ _))⟩ := by
      cases a; cases b; rfl
    rw [hstep]
    exact ih _

private theorem dualLocalFractal_range (f : LocalFractal P) :
    (dualLocalFractal f).range = dualBar f.range := by
  unfold LocalFractal.range
  simpa [dualLocalFractal, dualMergedBar] using
    hullInterval_dual f.middle.range [f.left.range, f.right.range]

private theorem scanFractalsFrom_dual (i : Nat) (bs : List (MergedBar P)) :
    scanFractalsFrom i (bs.map dualMergedBar) = (scanFractalsFrom i bs).map dualLocalFractal := by
  match bs with
  | a :: b :: c :: rest =>
    have ih := scanFractalsFrom_dual (i + 1) (b :: c :: rest)
    simp only [List.map_cons, scanFractalsFrom]
    have hct : classifyTriple (dualMergedBar a).range (dualMergedBar b).range (dualMergedBar c).range =
        (classifyTriple a.range b.range c.range).map flipTriple :=
      classifyTriple_dual a.range b.range c.range
    split
    · rename_i hd
      split
      · rename_i hc; rw [hc] at hct; simp [flipTriple] at hct; rw [hct] at hd; contradiction
      · rename_i hc; simp only [List.map_cons, dualLocalFractal, flipKind]; exact congrArg (List.cons _) (by simpa [List.map_cons] using ih)
      · rename_i hc1 hc2
        rw [hct] at hd
        cases hc : classifyTriple a.range b.range c.range with
        | none => simp [hc] at hd
        | some k =>
          cases k <;> simp [hc, flipTriple] at hd
          exact absurd hc hc2
    · rename_i hd
      split
      · rename_i hc; simp only [List.map_cons, dualLocalFractal, flipKind]; exact congrArg (List.cons _) (by simpa [List.map_cons] using ih)
      · rename_i hc; rw [hc] at hct; simp [flipTriple] at hct; rw [hct] at hd; contradiction
      · rename_i hc1 hc2
        rw [hct] at hd
        cases hc : classifyTriple a.range b.range c.range with
        | none => simp [hc] at hd
        | some k =>
          cases k <;> simp [hc, flipTriple] at hd
          exact absurd hc hc1
    · rename_i hd1 hd2
      split
      · rename_i hc; exact absurd (by rw [hct, hc]; rfl) hd2
      · rename_i hc; exact absurd (by rw [hct, hc]; rfl) hd1
      · exact ih
  | [] | [_] | [_, _] => simp [scanFractalsFrom]
termination_by bs.length

/-- 回答 #2560 第 3 项（INV-2）并为第 5、6 项提供对偶桥梁：无额外前提，
`Chan.Defs.Base.scanLocalFractals` 在 `dualMergedBar` 与 `dualLocalFractal` 下严格等变。 -/
theorem scanLocalFractals_dual (bars : List (MergedBar P)) :
    scanLocalFractals (bars.map dualMergedBar) = (scanLocalFractals bars).map dualLocalFractal :=
  scanFractalsFrom_dual 0 bars

/-- 回答 #2560 第 3 项（INV-2）并为第 5、6 项提供对偶桥梁：无额外前提，
`Chan.Defs.Base.ValidPenPair` 在 `dualMergedBar` 与 `dualLocalFractal` 下双向等价。 -/
theorem validPenPair_dual (r : PenRule) (bars : List (MergedBar P)) (a b : LocalFractal P) :
    ValidPenPair r (bars.map dualMergedBar) (dualLocalFractal a) (dualLocalFractal b) ↔
      ValidPenPair r bars a b := by
  unfold ValidPenPair
  have hk_ne : (dualLocalFractal a).kind ≠ (dualLocalFractal b).kind ↔ a.kind ≠ b.kind := by
    cases ha : a.kind <;> cases hb : b.kind <;> simp [dualLocalFractal, flipKind, ha, hb]
  have hmid :
      (if (dualLocalFractal a).kind = .bottom
        then (dualLocalFractal a).middle.range.strictUp (dualLocalFractal b).middle.range
        else (dualLocalFractal b).middle.range.strictUp (dualLocalFractal a).middle.range) ↔
      (if a.kind = .bottom then a.middle.range.strictUp b.middle.range
        else b.middle.range.strictUp a.middle.range) := by
    cases ha : a.kind <;>
      simp [dualLocalFractal, flipKind, dualMergedBar, dualBar_strictUp_iff, ha]
  have hdisj :
      (if (dualLocalFractal a).kind = .bottom
        then (dualLocalFractal a).range.strictUp (dualLocalFractal b).range
        else (dualLocalFractal b).range.strictUp (dualLocalFractal a).range) ↔
      (if a.kind = .bottom then a.range.strictUp b.range else b.range.strictUp a.range) := by
    rw [dualLocalFractal_range, dualLocalFractal_range]
    cases ha : a.kind <;>
      simp [dualLocalFractal, flipKind, dualBar_strictUp_iff, ha]
  have henv :
      (((bars.map dualMergedBar).drop (dualLocalFractal a).center).take
          ((dualLocalFractal b).center - (dualLocalFractal a).center + 1)).all
        (fun k => min (dualLocalFractal a).extreme (dualLocalFractal b).extreme ≤ k.range.lo &&
          k.range.hi ≤ max (dualLocalFractal a).extreme (dualLocalFractal b).extreme) = true ↔
      ((bars.drop a.center).take (b.center - a.center + 1)).all
        (fun k => min a.extreme b.extreme ≤ k.range.lo && k.range.hi ≤ max a.extreme b.extreme) = true := by
    rw [dualLocalFractal_center, dualLocalFractal_center,
      dualLocalFractal_extreme, dualLocalFractal_extreme,
      ← List.map_drop, ← List.map_take, List.all_map]
    have hfun :
        ((fun k : MergedBar (OrderDual P) =>
          decide (min (OrderDual.toDual a.extreme) (OrderDual.toDual b.extreme) ≤ k.range.lo) &&
          decide (k.range.hi ≤ max (OrderDual.toDual a.extreme) (OrderDual.toDual b.extreme))) ∘
          dualMergedBar) =
        (fun k : MergedBar P =>
          decide (min a.extreme b.extreme ≤ k.range.lo) &&
          decide (k.range.hi ≤ max a.extreme b.extreme)) := by
      funext k
      simp only [Function.comp_apply, dualMergedBar, dualBar]
      rw [Bool.and_comm]
      have h1 : (min (OrderDual.toDual a.extreme) (OrderDual.toDual b.extreme) ≤ OrderDual.toDual k.range.hi) ↔
          (k.range.hi ≤ max a.extreme b.extreme) := by
        simp only [le_max_iff, min_le_iff, OrderDual.toDual_le_toDual]
      have h2 : (OrderDual.toDual k.range.lo ≤ max (OrderDual.toDual a.extreme) (OrderDual.toDual b.extreme)) ↔
          (min a.extreme b.extreme ≤ k.range.lo) := by
        simp only [le_max_iff, min_le_iff, OrderDual.toDual_le_toDual]
      simp [h1, h2]
    rw [hfun]
  have hf_eq : (dualLocalFractal a).first + 3 ≤ (dualLocalFractal b).first ↔ a.first + 3 ≤ b.first := Iff.rfl
  rw [hk_ne, hf_eq, henv, dualLocalFractal_center, dualLocalFractal_center,
    dualLocalFractal_extremeAt, dualLocalFractal_extremeAt, hmid, hdisj]

private theorem decide_validPenPair_dual (r : PenRule) (bars : List (MergedBar P)) (a b : LocalFractal P) :
    decide (ValidPenPair r (bars.map dualMergedBar) (dualLocalFractal a) (dualLocalFractal b)) =
      decide (ValidPenPair r bars a b) := by
  simp only [decide_eq_decide]
  exact validPenPair_dual r bars a b

private theorem betterExtreme_dual (x a : LocalFractal P) :
    penPivots.betterExtreme (dualLocalFractal x) (dualLocalFractal a) =
      penPivots.betterExtreme x a := by
  unfold penPivots.betterExtreme
  rw [dualLocalFractal_extreme, dualLocalFractal_extreme]
  cases hx : x.kind <;> cases ha : a.kind <;>
    simp [dualLocalFractal, flipKind, hx, ha]

private theorem equalExtreme_dual (x a : LocalFractal P) :
    penPivots.equalExtreme (dualLocalFractal x) (dualLocalFractal a) =
      penPivots.equalExtreme x a := by
  unfold penPivots.equalExtreme
  rw [dualLocalFractal_extreme, dualLocalFractal_extreme]
  cases hx : x.kind <;> cases ha : a.kind <;>
    simp [dualLocalFractal, flipKind, hx, ha]

private theorem preferPivot_dual (tie : PenTiePolicy) (x a : LocalFractal P) :
    penPivots.preferPivot tie (dualLocalFractal x) (dualLocalFractal a) =
      penPivots.preferPivot tie x a := by
  unfold penPivots.preferPivot
  rw [betterExtreme_dual, equalExtreme_dual]
  rfl

/-! ## 第三部分：折栈、修补与 `penPivots`、`parsePens`、`ValidPenDecomp`、`penOnlineState` 对偶 -/

section DualHelpers

variable (edge : LocalFractal P → LocalFractal P → Bool)
variable (edgeD : LocalFractal (OrderDual P) → LocalFractal (OrderDual P) → Bool)
variable (hedge : ∀ a b, edgeD (dualLocalFractal a) (dualLocalFractal b) = edge a b)

include hedge in
private theorem linkPivot_dual (pr : Option (PenPivotCluster P)) (x : LocalFractal P) :
    penPivots.linkPivot edgeD (pr.map dualCluster) (dualLocalFractal x) =
      (penPivots.linkPivot edge pr x).map (fun (u, pref) => (dualLocalFractal u, pref.map dualLocalFractal)) := by
  cases pr with
  | none => simp [penPivots.linkPivot]
  | some c =>
    simp only [Option.map_some, penPivots.linkPivot, dualCluster]
    have hmap :
        ((dualLocalFractal c.first.1, c.first.2.map dualLocalFractal) ::
          c.laterRev.map fun (u, pref) => (dualLocalFractal u, pref.map dualLocalFractal)) =
        (c.first :: c.laterRev).map fun (u, pref) => (dualLocalFractal u, pref.map dualLocalFractal) := rfl
    rw [hmap, List.filter_map]
    have hpred : ((fun p : LocalFractal (OrderDual P) × List (LocalFractal (OrderDual P)) =>
        edgeD p.1 (dualLocalFractal x)) ∘
        fun (p : LocalFractal P × List (LocalFractal P)) => (dualLocalFractal p.1, p.2.map dualLocalFractal)) =
        (fun p => edge p.1 x) := by
      funext ⟨u, pref⟩
      exact hedge u x
    rw [hpred, List.head?_map]
    cases ((c.first :: c.laterRev).filter fun p => edge p.1 x).head? <;> simp

include hedge in
private theorem rewindPivots_dual (x : LocalFractal P) (st : List (PenPivotCluster P)) :
    penPivots.rewindPivots edgeD (dualLocalFractal x) (st.map dualCluster) =
      (penPivots.rewindPivots edge x st).map (List.map dualCluster) := by
  match st with
  | [] => simp [penPivots.rewindPivots]
  | p :: rest =>
    simp only [List.map_cons]
    conv_lhs => rw [penPivots.rewindPivots.eq_def]
    conv_rhs => rw [penPivots.rewindPivots.eq_def]
    dsimp only
    have hbet : penPivots.betterExtreme (dualLocalFractal x) (dualCluster p).first.1 =
        penPivots.betterExtreme x p.first.1 := betterExtreme_dual x p.first.1
    rw [hbet]
    by_cases hb : penPivots.betterExtreme x p.first.1 = true
    · simp only [hb, ↓reduceIte]
      rw [List.head?_map, linkPivot_dual edge edgeD hedge rest.head? x]
      cases hlink : penPivots.linkPivot edge rest.head? x with
      | some m => simp [dualCluster]
      | none =>
        cases rest with
        | nil => simp
        | cons q earlier =>
          simp only [Option.map_none, List.map_cons]
          exact rewindPivots_dual x earlier
    · simp [hb]
termination_by st.length

include hedge in
private theorem stepPivots_dual (st : List (PenPivotCluster P)) (x : LocalFractal P) :
    penPivots.stepPivots edgeD (st.map dualCluster) (dualLocalFractal x) =
      (penPivots.stepPivots edge st x).map dualCluster := by
  cases st with
  | nil => simp [penPivots.stepPivots, dualCluster]
  | cons a rest =>
    simp only [List.map_cons, penPivots.stepPivots]
    have heq : penPivots.equalExtreme (dualLocalFractal x) (dualCluster a).first.1 =
        penPivots.equalExtreme x a.first.1 := equalExtreme_dual x a.first.1
    rw [heq]
    by_cases h1 : penPivots.equalExtreme x a.first.1 = true
    · simp only [h1, ↓reduceIte, List.head?_map]
      rw [linkPivot_dual edge edgeD hedge rest.head? x]
      cases penPivots.linkPivot edge rest.head? x <;> simp [dualCluster]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hk : ((dualLocalFractal x).kind = (dualCluster a).first.1.kind) ↔ x.kind = a.first.1.kind := by
        cases hx : x.kind <;> cases ha : a.first.1.kind <;>
          simp [dualLocalFractal, dualCluster, flipKind, hx, ha]
      by_cases h2 : x.kind = a.first.1.kind
      · have h2' : (dualLocalFractal x).kind = (dualCluster a).first.1.kind := hk.mpr h2
        simp only [h2, h2', ↓reduceIte]
        have hrw := rewindPivots_dual edge edgeD hedge x (a :: rest)
        simp only [List.map_cons] at hrw
        rw [hrw]
        cases penPivots.rewindPivots edge x (a :: rest) <;> simp
      · have h2' : ¬ (dualLocalFractal x).kind = (dualCluster a).first.1.kind := fun hc => h2 (hk.mp hc)
        simp only [h2, h2', ↓reduceIte]
        have hlink := linkPivot_dual edge edgeD hedge (some a) x
        simp only [Option.map_some] at hlink
        rw [hlink]
        cases penPivots.linkPivot edge (some a) x with
        | some m => simp [dualCluster]
        | none =>
          simp only [Option.map_none]
          rw [rewindPivots_dual edge edgeD hedge x rest]
          cases penPivots.rewindPivots edge x rest <;> simp

include hedge in
private theorem foldl_stepPivots_dual (xs : List (LocalFractal P)) (st : List (PenPivotCluster P)) :
    (xs.map dualLocalFractal).foldl (penPivots.stepPivots edgeD) (st.map dualCluster) =
      (xs.foldl (penPivots.stepPivots edge) st).map dualCluster := by
  induction xs generalizing st with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.foldl_cons, stepPivots_dual edge edgeD hedge]
    exact ih (penPivots.stepPivots edge st x)

private theorem option_all_map_dual {α β : Type _} (f : α → β) (p : β → Bool) (o : Option α) :
    (o.map f).all p = o.all (fun x => p (f x)) := by
  cases o <;> rfl

private theorem list_find?_map_dual {α β : Type _} (f : α → β) (p : β → Bool) (l : List α) :
    (l.map f).find? p = (l.find? (fun x => p (f x))).map f := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.find?_cons]
    cases p (f a) <;> simp [ih]

private theorem list_findSome?_map_dual {α β γ : Type _} (f : α → β) (g : β → Option γ) (l : List α) :
    (l.map f).findSome? g = l.findSome? (fun x => g (f x)) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.findSome?_cons]
    cases g (f a) <;> simp [ih]

private theorem list_findSome?_map_out {α β γ : Type _} (h : β → γ) (g : α → Option β) (l : List α) :
    l.findSome? (fun x => (g x).map h) = (l.findSome? g).map h := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.findSome?_cons]
    cases g a <;> simp [ih]

include hedge in
private theorem penRepair_dual (tie : PenTiePolicy) (allPivots : List (LocalFractal P))
    (xs : List (LocalFractal P)) (prior : Option (LocalFractal P)) :
    penPivots.penRepair tie edgeD (allPivots.map dualLocalFractal)
        (prior.map dualLocalFractal) (xs.map dualLocalFractal) =
      (penPivots.penRepair tie edge allPivots prior xs).map (List.map dualLocalFractal) := by
  induction xs generalizing prior with
  | nil => simp [penPivots.penRepair]
  | cons a rest ih =>
    simp only [List.map_cons]
    unfold penPivots.penRepair
    dsimp only
    have hprep :
        (if (prior.map dualLocalFractal).isNone then
          (dualLocalFractal a :: allPivots.map dualLocalFractal).findSome? (fun x =>
            if penPivots.equalExtreme x (dualLocalFractal a) &&
                (rest.map dualLocalFractal).head?.all (edgeD x ·) then
              ((allPivots.map dualLocalFractal).find? (edgeD · x)).map (·, x)
            else none)
        else none) =
        (if prior.isNone then
          (a :: allPivots).findSome? (fun x =>
            if penPivots.equalExtreme x a && rest.head?.all (edge x ·) then
              (allPivots.find? (edge · x)).map (·, x)
            else none)
        else none).map (fun (u, v) => (dualLocalFractal u, dualLocalFractal v)) := by
      cases prior with
      | some _ => simp
      | none =>
        simp only [Option.map_none, Option.isNone_none, ↓reduceIte]
        rw [← List.map_cons, list_findSome?_map_dual, ← list_findSome?_map_out]
        congr 1
        funext x
        rw [equalExtreme_dual, List.head?_map, option_all_map_dual]
        have hnext : rest.head?.all (fun y => edgeD (dualLocalFractal x) (dualLocalFractal y)) =
            rest.head?.all (edge x ·) := by
          cases rest.head? <;> simp [hedge]
        rw [hnext]
        by_cases hc : (penPivots.equalExtreme x a && rest.head?.all (edge x ·)) = true
        · simp only [hc, ↓reduceIte, list_find?_map_dual, hedge, Option.map_map]
          cases allPivots.find? (edge · x) <;> rfl
        · simp [hc]
    have happ :
        (if (rest.map dualLocalFractal).head?.isNone then
          (dualLocalFractal a :: allPivots.map dualLocalFractal).findSome? (fun x =>
            if penPivots.equalExtreme x (dualLocalFractal a) &&
                (prior.map dualLocalFractal).all (edgeD · x) then
              ((allPivots.map dualLocalFractal).find? (edgeD x ·)).map (x, ·)
            else none)
        else none) =
        (if rest.head?.isNone then
          (a :: allPivots).findSome? (fun x =>
            if penPivots.equalExtreme x a && prior.all (edge · x) then
              (allPivots.find? (edge x ·)).map (x, ·)
            else none)
        else none).map (fun (u, v) => (dualLocalFractal u, dualLocalFractal v)) := by
      cases rest with
      | cons _ _ => simp
      | nil =>
        simp only [List.map_nil, List.head?_nil, Option.isNone_none, ↓reduceIte]
        rw [← List.map_cons, list_findSome?_map_dual, ← list_findSome?_map_out]
        congr 1
        funext x
        rw [equalExtreme_dual, option_all_map_dual]
        have hpr : prior.all (fun y => edgeD (dualLocalFractal y) (dualLocalFractal x)) =
            prior.all (edge · x) := by
          cases prior <;> simp [hedge]
        rw [hpr]
        by_cases hc : (penPivots.equalExtreme x a && prior.all (edge · x)) = true
        · simp only [hc, ↓reduceIte, list_find?_map_dual, hedge, Option.map_map]
          cases allPivots.find? (edge x ·) <;> rfl
        · simp [hc]
    rw [hprep, happ]
    cases (if prior.isNone then
        (a :: allPivots).findSome? (fun x =>
          if penPivots.equalExtreme x a && rest.head?.all (edge x ·) then
            (allPivots.find? (edge · x)).map (·, x)
          else none)
      else none) with
    | some xy =>
      rcases xy with ⟨u, v⟩; simp
    | none =>
      cases (if rest.head?.isNone then
          (a :: allPivots).findSome? (fun x =>
            if penPivots.equalExtreme x a && prior.all (edge · x) then
              (allPivots.find? (edge x ·)).map (x, ·)
            else none)
        else none) with
      | some xy =>
        rcases xy with ⟨u, v⟩; simp
      | none =>
        simp only [Option.map_none]
        have hfind :
            (allPivots.map dualLocalFractal).find? (fun x =>
              penPivots.preferPivot tie x (dualLocalFractal a) &&
              (prior.map dualLocalFractal).all (edgeD · x) &&
              (rest.map dualLocalFractal).head?.all (edgeD x ·)) =
            (allPivots.find? (fun x =>
              penPivots.preferPivot tie x a && prior.all (edge · x) && rest.head?.all (edge x ·))).map
              dualLocalFractal := by
          rw [list_find?_map_dual]
          have hfn : (fun x => penPivots.preferPivot tie (dualLocalFractal x) (dualLocalFractal a) &&
                (prior.map dualLocalFractal).all (edgeD · (dualLocalFractal x)) &&
                (rest.map dualLocalFractal).head?.all (edgeD (dualLocalFractal x) ·)) =
              (fun x => penPivots.preferPivot tie x a && prior.all (edge · x) && rest.head?.all (edge x ·)) := by
            funext x
            rw [preferPivot_dual, option_all_map_dual, List.head?_map, option_all_map_dual]
            have h1 : prior.all (fun y => edgeD (dualLocalFractal y) (dualLocalFractal x)) =
                prior.all (edge · x) := by cases prior <;> simp [hedge]
            have h2 : rest.head?.all (fun y => edgeD (dualLocalFractal x) (dualLocalFractal y)) =
                rest.head?.all (edge x ·) := by cases rest.head? <;> simp [hedge]
            rw [h1, h2]
          rw [hfn]
        rw [hfind]
        cases allPivots.find? (fun x =>
            penPivots.preferPivot tie x a && prior.all (edge · x) && rest.head?.all (edge x ·)) with
        | some x => simp
        | none =>
          simp only [Option.map_none]
          have hins :
              ((rest.map dualLocalFractal).head?.bind fun b =>
                let interior := (allPivots.map dualLocalFractal).filter (fun x =>
                  (dualLocalFractal a).first < x.first && x.first < b.first)
                interior.findSome? fun x =>
                  if edgeD (dualLocalFractal a) x then
                    (interior.find? (fun y => edgeD x y && edgeD y b)).map (x, ·)
                  else none) =
              (rest.head?.bind fun b =>
                let interior := allPivots.filter (fun x => a.first < x.first && x.first < b.first)
                interior.findSome? fun x =>
                  if edge a x then
                    (interior.find? (fun y => edge x y && edge y b)).map (x, ·)
                  else none).map (fun (u, v) => (dualLocalFractal u, dualLocalFractal v)) := by
            cases rest with
            | nil => simp
            | cons b bs =>
              simp only [List.map_cons, List.head?_cons, Option.bind_some]
              have hint : (allPivots.map dualLocalFractal).filter (fun x =>
                  (dualLocalFractal a).first < x.first && x.first < (dualLocalFractal b).first) =
                  (allPivots.filter (fun x => a.first < x.first && x.first < b.first)).map
                    dualLocalFractal := by
                rw [List.filter_map]
                rfl
              rw [hint, list_findSome?_map_dual, ← list_findSome?_map_out]
              congr 1
              funext x
              rw [hedge]
              by_cases hax : edge a x = true
              · simp only [hax, ↓reduceIte, list_find?_map_dual, hedge, Option.map_map]
                cases (allPivots.filter (fun x => decide (a.first < x.first) && decide (x.first < b.first))).find?
                    (fun y => edge x y && edge y b) <;> rfl
              · simp [hax]
          rw [hins]
          cases (rest.head?.bind fun b =>
              let interior := allPivots.filter (fun x => a.first < x.first && x.first < b.first)
              interior.findSome? fun x =>
                if edge a x then
                  (interior.find? (fun y => edge x y && edge y b)).map (x, ·)
                else none) with
          | some xy =>
            rcases xy with ⟨u, v⟩; simp
          | none =>
            simp only [Option.map_none]
            have hrec := ih (some a)
            simp only [Option.map_some] at hrec
            rw [hrec]
            cases penPivots.penRepair tie edge allPivots (some a) rest <;> simp

include hedge in
private theorem saturatePivots_dual (tie : PenTiePolicy) (allPivots : List (LocalFractal P))
    (fuel : Nat) (xs : List (LocalFractal P)) :
    penPivots.saturatePivots tie edgeD (allPivots.map dualLocalFractal) fuel (xs.map dualLocalFractal) =
      (penPivots.saturatePivots tie edge allPivots fuel xs).map dualLocalFractal := by
  induction fuel generalizing xs with
  | zero => simp [penPivots.saturatePivots]
  | succ f ih =>
    simp only [penPivots.saturatePivots]
    have hrep := penRepair_dual edge edgeD hedge tie allPivots xs none
    simp only [Option.map_none] at hrep
    rw [hrep]
    cases penPivots.penRepair tie edge allPivots none xs with
    | none => simp
    | some ys => exact ih ys

end DualHelpers

/-- 回答 #2560 第 3 项（INV-2 之保留分型对偶，不依赖第 1 项 R-5）：
对任意线性序价格类型、笔规则、合并 K 线列与破平策略，无额外输入前提，价格取 `OrderDual` 后
`Chan.Defs.Base.penPivots` 的输出等于原输出经 `dualLocalFractal` 逐项对偶（破平策略 `tie` 不变）。
引用主干声明 `Chan.Defs.Base.penPivots` 与 `Chan.Defs.Path.dualBar`。 -/
theorem inv2_penPivots_dual (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    penPivots r (bars.map dualMergedBar) tie = (penPivots r bars tie).map dualLocalFractal := by
  unfold penPivots
  dsimp only
  let edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
  let edgeD : LocalFractal (OrderDual P) → LocalFractal (OrderDual P) → Bool :=
    fun a b => decide (ValidPenPair r (bars.map dualMergedBar) a b)
  have hedge : ∀ a b, edgeD (dualLocalFractal a) (dualLocalFractal b) = edge a b :=
    fun a b => decide_validPenPair_dual r bars a b
  rw [scanLocalFractals_dual]
  have hfold := foldl_stepPivots_dual edge edgeD hedge (scanLocalFractals bars) []
  simp only [List.map_nil] at hfold
  change penPivots.saturatePivots tie edgeD ((scanLocalFractals bars).map dualLocalFractal)
      (2 * ((scanLocalFractals bars).map dualLocalFractal).length ^ 2 + 1)
      ((((scanLocalFractals bars).map dualLocalFractal).foldl (penPivots.stepPivots edgeD) []).head?.map
        (fun c => (c.first.1 :: c.first.2).reverse) |>.getD []) = _
  rw [hfold, List.length_map, List.head?_map]
  have hinit_eq :
      ((((scanLocalFractals bars).foldl (penPivots.stepPivots edge) []).head?.map dualCluster).map
        (fun c => (c.first.1 :: c.first.2).reverse)).getD [] =
      ((((scanLocalFractals bars).foldl (penPivots.stepPivots edge) []).head?.map
        (fun c => (c.first.1 :: c.first.2).reverse)).getD []).map dualLocalFractal := by
    cases ((scanLocalFractals bars).foldl (penPivots.stepPivots edge) []).head? with
    | none => rfl
    | some c => simp [dualCluster, List.map_reverse]
  rw [hinit_eq]
  exact saturatePivots_dual edge edgeD hedge tie (scanLocalFractals bars) _ _

private theorem connectPivots_dual (a : RetainedFractal P) (xs : List (LocalFractal P)) :
    connectPivots (dualRetainedFractal a) (xs.map dualLocalFractal) =
      (connectPivots a xs).map dualPen := by
  induction xs generalizing a with
  | nil => simp [connectPivots]
  | cons b bs ih =>
    simp only [List.map_cons, connectPivots]
    have hiff : ((dualRetainedFractal a).pivot.kind ≠ (dualLocalFractal b).kind ∧
        (dualRetainedFractal a).pivot.first + 3 ≤ (dualLocalFractal b).first) ↔
        (a.pivot.kind ≠ b.kind ∧ a.pivot.first + 3 ≤ b.first) := by
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        intro heq; apply h1
        simp [dualRetainedFractal, dualLocalFractal, heq]
      · intro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        intro heq; apply h1
        cases hka : a.pivot.kind <;> cases hkb : b.kind <;>
          simp [dualRetainedFractal, dualLocalFractal, flipKind, hka, hkb] at heq ⊢
    by_cases h : a.pivot.kind ≠ b.kind ∧ a.pivot.first + 3 ≤ b.first
    · have h' : (dualRetainedFractal a).pivot.kind ≠ (dualLocalFractal b).kind ∧
          (dualRetainedFractal a).pivot.first + 3 ≤ (dualLocalFractal b).first := hiff.mpr h
      simp only [dite_eq_left h, dite_eq_left h', List.map_cons]
      have htail := ih ⟨b, some a.pivot, by simpa using h⟩
      exact congrArg (List.cons _) htail
    · have h' : ¬ ((dualRetainedFractal a).pivot.kind ≠ (dualLocalFractal b).kind ∧
          (dualRetainedFractal a).pivot.first + 3 ≤ (dualLocalFractal b).first) := fun hc => h (hiff.mp hc)
      simp [dite_eq_right h, dite_eq_right h']

/-- 回答 #2560 第 3 项（INV-2 之笔序列对偶，不依赖第 1 项 R-5）：
对任意线性序价格类型、笔规则、合并 K 线列与破平策略，无额外输入前提，价格取 `OrderDual` 后
`Chan.Defs.Base.parsePens` 的输出等于原输出经 `dualPen` 逐项对偶（破平策略 `tie` 不变）。
引用主干声明 `Chan.Defs.Base.parsePens`。 -/
theorem inv2_parsePens_dual (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    parsePens r (bars.map dualMergedBar) tie = (parsePens r bars tie).map dualPen := by
  unfold parsePens
  rw [inv2_penPivots_dual r bars tie]
  cases penPivots r bars tie with
  | nil => simp
  | cons f fs =>
    simp only [List.map_cons]
    exact connectPivots_dual ⟨f, none, by simp⟩ fs

/-- 回答 #2560 第 3 项（INV-2 之在线状态对偶，不依赖第 1 项 R-5）：
对任意线性序价格类型、笔规则、合并 K 线列与破平策略，无额外输入前提，价格取 `OrderDual` 后
`Chan.Defs.Base.penOnlineState` 的输出等于原状态经 `dualOnlineState` 翻转方向、保持阶段。
引用主干声明 `Chan.Defs.Base.penOnlineState`。 -/
theorem inv2_penOnlineState_dual (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    penOnlineState r (bars.map dualMergedBar) tie =
      (penOnlineState r bars tie).map dualOnlineState := by
  unfold penOnlineState
  rw [inv2_penPivots_dual r bars tie, List.getLast?_map]
  cases (penPivots r bars tie).getLast? with
  | none => rfl
  | some f =>
    simp only [Option.map_some, dualLocalFractal_center, dualLocalFractal_extreme, ← List.map_drop]
    have hahead : (if (dualLocalFractal f).kind = .bottom then Dir.up else Dir.down) =
        (if f.kind = .bottom then Dir.up else Dir.down).flip := by
      cases hf : f.kind <;> simp [dualLocalFractal, flipKind, Dir.flip, hf]
    have hflip_flip : ∀ d : Dir, d.flip.flip = d := by intro d; cases d <;> rfl
    have hbey : ∀ (d : Dir) (p : P) (b : MergedBar P),
        (if d.flip = .up then decide (OrderDual.toDual p < (dualMergedBar b).range.hi)
         else decide ((dualMergedBar b).range.lo < OrderDual.toDual p)) =
        (if d = .up then decide (p < b.range.hi) else decide (b.range.lo < p)) := by
      intro d p b
      cases d <;> simp [Dir.flip, dualMergedBar, dualBar]
    have htip : ∀ (d : Dir) (b : MergedBar P),
        (if d.flip = .up then (dualMergedBar b).range.hi else (dualMergedBar b).range.lo) =
        OrderDual.toDual (if d = .up then b.range.hi else b.range.lo) := by
      intro d b
      cases d <;> rfl
    have hany :
        ((bars.drop (f.center + 1)).map dualMergedBar).any (fun b =>
          if (if (dualLocalFractal f).kind = .bottom then Dir.up else Dir.down).flip = .up then
            decide (OrderDual.toDual f.extreme < b.range.hi)
          else decide (b.range.lo < OrderDual.toDual f.extreme)) =
        (bars.drop (f.center + 1)).any (fun b =>
          if (if f.kind = .bottom then Dir.up else Dir.down).flip = .up then
            decide (f.extreme < b.range.hi)
          else decide (b.range.lo < f.extreme)) := by
      rw [List.any_map]
      congr 1
      funext b
      simp only [Function.comp_apply, hahead]
      exact hbey (if f.kind = .bottom then Dir.up else Dir.down).flip f.extreme b
    rw [hany, hahead, hflip_flip]
    set d : Dir := if (bars.drop (f.center + 1)).any (fun b =>
        if (if f.kind = .bottom then Dir.up else Dir.down).flip = .up then
          decide (f.extreme < b.range.hi)
        else decide (b.range.lo < f.extreme)) then
        (if f.kind = .bottom then Dir.up else Dir.down).flip
      else (if f.kind = .bottom then Dir.up else Dir.down)
    have hd_dual :
        (if (bars.drop (f.center + 1)).any (fun b =>
            if (if f.kind = .bottom then Dir.up else Dir.down).flip = .up then
              decide (f.extreme < b.range.hi)
            else decide (b.range.lo < f.extreme)) then
            (if f.kind = .bottom then Dir.up else Dir.down)
          else (if f.kind = .bottom then Dir.up else Dir.down).flip) = d.flip := by
      dsimp only [d]
      cases ((bars.drop (f.center + 1)).any (fun b =>
            if (if f.kind = .bottom then Dir.up else Dir.down).flip = .up then
              decide (f.extreme < b.range.hi)
            else decide (b.range.lo < f.extreme))) <;> simp [hflip_flip]
    rw [hd_dual, ← List.map_reverse]
    cases (bars.drop (f.center + 1)).reverse with
    | nil => simp [dualOnlineState]
    | cons last earlierRev =>
      simp only [List.map_cons, List.all_map]
      congr 2
      have hall :
          earlierRev.all ((fun b =>
            if d.flip = .up then
              decide ((if d.flip = .up then b.range.hi else b.range.lo) < (dualMergedBar last).range.hi)
            else
              decide ((dualMergedBar last).range.lo < (if d.flip = .up then b.range.hi else b.range.lo))) ∘
            dualMergedBar) =
          earlierRev.all (fun b =>
            if d = .up then
              decide ((if d = .up then b.range.hi else b.range.lo) < last.range.hi)
            else
              decide (last.range.lo < (if d = .up then b.range.hi else b.range.lo))) := by
        congr 1
        funext b
        simp only [Function.comp_apply]
        rw [htip d b]
        exact hbey d (if d = .up then b.range.hi else b.range.lo) last
      rw [hall]

/-- 附加引理：旧版饱和条件 `penChoicesSaturatedOld` 在序对偶下不变。 -/
private theorem penChoicesSaturatedOld_dual (r : PenRule) (bars : List (MergedBar P))
    (allPivots xs : List (LocalFractal P)) (prior : Option (LocalFractal P)) :
    penChoicesSaturatedOld r (bars.map dualMergedBar) (allPivots.map dualLocalFractal)
        (prior.map dualLocalFractal) (xs.map dualLocalFractal) =
      penChoicesSaturatedOld r bars allPivots prior xs := by
  induction xs generalizing prior with
  | nil => simp [penChoicesSaturatedOld]
  | cons a rest ih =>
    simp only [List.map_cons]
    unfold penChoicesSaturatedOld
    dsimp only
    have hce1 :
        ((prior.map dualLocalFractal).isNone &&
          (allPivots.map dualLocalFractal).any (fun x => decide (ValidPenPair r (bars.map dualMergedBar) x (dualLocalFractal a)))) =
        (prior.isNone && allPivots.any (fun x => decide (ValidPenPair r bars x a))) := by
      cases prior with
      | some _ => simp
      | none =>
        simp only [Option.map_none, Option.isNone_none, Bool.true_and, List.any_map]
        congr 1; funext x; exact decide_validPenPair_dual r bars x a
    have hce2 :
        ((rest.map dualLocalFractal).head?.isNone &&
          (allPivots.map dualLocalFractal).any (fun x => decide (ValidPenPair r (bars.map dualMergedBar) (dualLocalFractal a) x))) =
        (rest.head?.isNone && allPivots.any (fun x => decide (ValidPenPair r bars a x))) := by
      cases rest with
      | cons _ _ => simp
      | nil =>
        simp only [List.map_nil, List.head?_nil, Option.isNone_none, Bool.true_and, List.any_map]
        congr 1; funext x; exact decide_validPenPair_dual r bars a x
    have hdom :
        ((allPivots.map dualLocalFractal).any fun x =>
          x.kind = (dualLocalFractal a).kind &&
          (if (dualLocalFractal a).kind = .top then (dualLocalFractal a).extreme < x.extreme
           else x.extreme < (dualLocalFractal a).extreme) &&
          (prior.map dualLocalFractal).all (fun p => decide (ValidPenPair r (bars.map dualMergedBar) p x)) &&
          (rest.map dualLocalFractal).head?.all (fun n => decide (ValidPenPair r (bars.map dualMergedBar) x n))) =
        (allPivots.any fun x =>
          x.kind = a.kind &&
          (if a.kind = .top then a.extreme < x.extreme else x.extreme < a.extreme) &&
          prior.all (fun p => decide (ValidPenPair r bars p x)) &&
          rest.head?.all (fun n => decide (ValidPenPair r bars x n))) := by
      rw [List.any_map]
      congr 1; funext x
      have hbet : (decide ((dualLocalFractal x).kind = (dualLocalFractal a).kind) &&
            if (dualLocalFractal a).kind = .top
              then decide ((dualLocalFractal a).extreme < (dualLocalFractal x).extreme)
              else decide ((dualLocalFractal x).extreme < (dualLocalFractal a).extreme)) =
          (decide (x.kind = a.kind) &&
            if a.kind = .top then decide (a.extreme < x.extreme) else decide (x.extreme < a.extreme)) :=
        betterExtreme_dual x a
      have hp : (prior.map dualLocalFractal).all (fun p => decide (ValidPenPair r (bars.map dualMergedBar) p (dualLocalFractal x))) =
          prior.all (fun p => decide (ValidPenPair r bars p x)) := by
        cases prior with
        | none => rfl
        | some p => exact decide_validPenPair_dual r bars p x
      have hn : (rest.map dualLocalFractal).head?.all (fun n => decide (ValidPenPair r (bars.map dualMergedBar) (dualLocalFractal x) n)) =
          rest.head?.all (fun n => decide (ValidPenPair r bars x n)) := by
        cases rest with
        | nil => rfl
        | cons n _ => exact decide_validPenPair_dual r bars x n
      change (_ && _ && _) = _
      rw [hbet, hp, hn]
    have hsubdiv :
        ((rest.map dualLocalFractal).head?.any fun b =>
          let interior := (allPivots.map dualLocalFractal).filter (fun x =>
            (dualLocalFractal a).first < x.first && x.first < b.first)
          interior.any fun x => decide (ValidPenPair r (bars.map dualMergedBar) (dualLocalFractal a) x) &&
            interior.any (fun y => decide (ValidPenPair r (bars.map dualMergedBar) x y) &&
              decide (ValidPenPair r (bars.map dualMergedBar) y b))) =
        (rest.head?.any fun b =>
          let interior := allPivots.filter (fun x => a.first < x.first && x.first < b.first)
          interior.any fun x => decide (ValidPenPair r bars a x) &&
            interior.any (fun y => decide (ValidPenPair r bars x y) && decide (ValidPenPair r bars y b))) := by
      cases rest with
      | nil => simp
      | cons b bs =>
        simp only [List.map_cons, List.head?_cons, Option.any_some]
        have hint : (allPivots.map dualLocalFractal).filter (fun x =>
            (dualLocalFractal a).first < x.first && x.first < (dualLocalFractal b).first) =
            (allPivots.filter (fun x => a.first < x.first && x.first < b.first)).map dualLocalFractal := by
          rw [List.filter_map]; rfl
        rw [hint, List.any_map]
        congr 1; funext x
        simp only [Function.comp_apply, List.any_map]
        rw [decide_validPenPair_dual r bars a x]
        congr 2; funext y
        simp only [Function.comp_apply, decide_validPenPair_dual]
    have hrec := ih (some a)
    simp only [Option.map_some] at hrec
    rw [hce1, hce2, hdom, hsubdiv, hrec]

private theorem sublist_of_map_sublist_of_inj {α β : Type _} {f : α → β} (hinj : Function.Injective f) :
    ∀ {xs ys : List α}, (xs.map f).Sublist (ys.map f) → xs.Sublist ys := by
  intro xs ys h
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact List.Sublist.slnil
    | cons _ _ => simp at h
  | cons y ys ih =>
    cases xs with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      simp only [List.map_cons] at h
      have hcases : (f x :: xs.map f).Sublist (ys.map f) ∨ (f x = f y ∧ (xs.map f).Sublist (ys.map f)) := by
        generalize hl1 : f x :: xs.map f = l1 at h
        generalize hl2 : f y :: ys.map f = l2 at h
        cases h with
        | slnil => simp at hl2
        | cons a htail =>
          cases hl2
          exact Or.inl (hl1 ▸ htail)
        | cons_cons a htail =>
          have h1 := List.cons.inj hl1
          have h2 := List.cons.inj hl2
          exact Or.inr ⟨h1.1.trans h2.1.symm, h1.2 ▸ h2.2 ▸ htail⟩
      rcases hcases with h1 | ⟨hxy, h2⟩
      · exact List.Sublist.cons y (ih (xs := x :: xs) h1)
      · have h' : x = y := hinj hxy
        subst h'
        exact List.Sublist.cons_cons x (ih h2)

private theorem dualLocalFractal_injective : Function.Injective (dualLocalFractal (P := P)) := by
  intro a b hab
  have hbar_inj : Function.Injective (dualMergedBar (P := P)) := by
    intro u v huv
    rcases u with ⟨⟨ulo, uhi, uord⟩, usrc, ul, uh⟩
    rcases v with ⟨⟨vlo, vhi, vord⟩, vsrc, vl, vh⟩
    simp only [dualMergedBar, dualBar, MergedBar.mk.injEq] at huv
    obtain ⟨hrange, hs, hh, hl⟩ := huv
    have hhi' : uhi = vhi := OrderDual.toDual.injective (congrArg Bar.lo hrange)
    have hlo' : ulo = vlo := OrderDual.toDual.injective (congrArg Bar.hi hrange)
    subst hhi'; subst hlo'; subst hs; subst hh; subst hl
    rfl
  have hkind_inj : Function.Injective flipKind := by
    intro x y hxy; cases x <;> cases y <;> simp [flipKind] at hxy ⊢
  rcases a with ⟨af, al, am, ar, ak, ash⟩
  rcases b with ⟨bf, bl, bm, br, bk, bsh⟩
  simp only [dualLocalFractal, LocalFractal.mk.injEq] at hab
  obtain ⟨hf, hl, hm, hr, hk⟩ := hab
  have hl' := hbar_inj hl
  have hm' := hbar_inj hm
  have hr' := hbar_inj hr
  have hk' := hkind_inj hk
  subst hf; subst hl'; subst hm'; subst hr'; subst hk'
  rfl

private theorem isChain_dual_iff (r : PenRule) (bars : List (MergedBar P)) (xs : List (LocalFractal P)) :
    (xs.map dualLocalFractal).IsChain (ValidPenPair r (bars.map dualMergedBar)) ↔
      xs.IsChain (ValidPenPair r bars) := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b bs =>
      simp only [List.map_cons, List.isChain_cons_cons, validPenPair_dual]
      exact and_congr_right fun _ => ih

/-- 回答 #2560 第 3 项（INV-2 之旧版分解谓词对偶，不依赖第 1 项 R-5）：
对任意线性序价格类型、笔规则、合并 K 线列与分型列，无额外输入前提，旧版合法分解谓词
`Chan.Proofs.PenInvariantsOldDecomp.ValidPenDecompOld` 在序对偶下双向等价。 -/
theorem validPenDecompOld_dual (r : PenRule) (bars : List (MergedBar P)) (xs : List (LocalFractal P)) :
    ValidPenDecompOld r (bars.map dualMergedBar) (xs.map dualLocalFractal) ↔ ValidPenDecompOld r bars xs := by
  unfold ValidPenDecompOld
  rw [scanLocalFractals_dual]
  have hsub : (xs.map dualLocalFractal).Sublist ((scanLocalFractals bars).map dualLocalFractal) ↔
      xs.Sublist (scanLocalFractals bars) :=
    ⟨sublist_of_map_sublist_of_inj dualLocalFractal_injective, List.Sublist.map dualLocalFractal⟩
  have hch := isChain_dual_iff r bars xs
  have hsat := penChoicesSaturatedOld_dual r bars (scanLocalFractals bars) xs none
  simp only [Option.map_none] at hsat
  simp [hsub, hch, hsat]

/-- `penChoicesSaturated`（强化 S⁺ 饱和项）在序对偶下不变。 -/
private theorem penChoicesSaturated_dual (r : PenRule) (bars : List (MergedBar P))
    (allPivots xs : List (LocalFractal P)) (prior : Option (LocalFractal P)) :
    penChoicesSaturated r (bars.map dualMergedBar) (allPivots.map dualLocalFractal)
        (prior.map dualLocalFractal) (xs.map dualLocalFractal) =
      penChoicesSaturated r bars allPivots prior xs := by
  induction xs generalizing prior with
  | nil => simp [penChoicesSaturated]
  | cons a rest ih =>
    simp only [List.map_cons]
    unfold penChoicesSaturated
    dsimp only
    have hce1 :
        ((prior.map dualLocalFractal).isNone &&
          (allPivots.map dualLocalFractal).any (fun x =>
            (x.kind = (dualLocalFractal a).kind && x.extreme = (dualLocalFractal a).extreme) &&
            (rest.map dualLocalFractal).head?.all (fun n => decide (ValidPenPair r (bars.map dualMergedBar) x n)) &&
            (allPivots.map dualLocalFractal).any (fun u => decide (ValidPenPair r (bars.map dualMergedBar) u x)))) =
        (prior.isNone &&
          allPivots.any (fun x =>
            (x.kind = a.kind && x.extreme = a.extreme) &&
            rest.head?.all (fun n => decide (ValidPenPair r bars x n)) &&
            allPivots.any (fun u => decide (ValidPenPair r bars u x)))) := by
      cases prior with
      | some _ => simp
      | none =>
        simp only [Option.map_none, Option.isNone_none, Bool.true_and, List.any_map]
        congr 1; funext x
        have heq : (decide ((dualLocalFractal x).kind = (dualLocalFractal a).kind) &&
              decide ((dualLocalFractal x).extreme = (dualLocalFractal a).extreme)) =
            (decide (x.kind = a.kind) && decide (x.extreme = a.extreme)) := equalExtreme_dual x a
        have hn : (rest.map dualLocalFractal).head?.all
              (fun n => decide (ValidPenPair r (bars.map dualMergedBar) (dualLocalFractal x) n)) =
            rest.head?.all (fun n => decide (ValidPenPair r bars x n)) := by
          cases rest with
          | nil => rfl
          | cons n _ => exact decide_validPenPair_dual r bars x n
        have hu : allPivots.any ((fun u => decide (ValidPenPair r (bars.map dualMergedBar) u (dualLocalFractal x))) ∘ dualLocalFractal) =
            allPivots.any (fun u => decide (ValidPenPair r bars u x)) := by
          congr 1; funext u; exact decide_validPenPair_dual r bars u x
        change (_ && _ && _) = _
        rw [heq, hn, hu]
    have hce2 :
        ((rest.map dualLocalFractal).head?.isNone &&
          (allPivots.map dualLocalFractal).any (fun x =>
            (x.kind = (dualLocalFractal a).kind && x.extreme = (dualLocalFractal a).extreme) &&
            (prior.map dualLocalFractal).all (fun p => decide (ValidPenPair r (bars.map dualMergedBar) p x)) &&
            (allPivots.map dualLocalFractal).any (fun v => decide (ValidPenPair r (bars.map dualMergedBar) x v)))) =
        (rest.head?.isNone &&
          allPivots.any (fun x =>
            (x.kind = a.kind && x.extreme = a.extreme) &&
            prior.all (fun p => decide (ValidPenPair r bars p x)) &&
            allPivots.any (fun v => decide (ValidPenPair r bars x v)))) := by
      cases rest with
      | cons _ _ => simp
      | nil =>
        simp only [List.map_nil, List.head?_nil, Option.isNone_none, Bool.true_and, List.any_map]
        congr 1; funext x
        have heq : (decide ((dualLocalFractal x).kind = (dualLocalFractal a).kind) &&
              decide ((dualLocalFractal x).extreme = (dualLocalFractal a).extreme)) =
            (decide (x.kind = a.kind) && decide (x.extreme = a.extreme)) := equalExtreme_dual x a
        have hp : (prior.map dualLocalFractal).all
              (fun p => decide (ValidPenPair r (bars.map dualMergedBar) p (dualLocalFractal x))) =
            prior.all (fun p => decide (ValidPenPair r bars p x)) := by
          cases prior with
          | none => rfl
          | some p => exact decide_validPenPair_dual r bars p x
        have hv : allPivots.any ((fun v => decide (ValidPenPair r (bars.map dualMergedBar) (dualLocalFractal x) v)) ∘ dualLocalFractal) =
            allPivots.any (fun v => decide (ValidPenPair r bars x v)) := by
          congr 1; funext v; exact decide_validPenPair_dual r bars x v
        change (_ && _ && _) = _
        rw [heq, hp, hv]
    have hdom :
        ((allPivots.map dualLocalFractal).any fun x =>
          x.kind = (dualLocalFractal a).kind &&
          (if (dualLocalFractal a).kind = .top then (dualLocalFractal a).extreme < x.extreme
           else x.extreme < (dualLocalFractal a).extreme) &&
          (prior.map dualLocalFractal).all (fun p => decide (ValidPenPair r (bars.map dualMergedBar) p x)) &&
          (rest.map dualLocalFractal).head?.all (fun n => decide (ValidPenPair r (bars.map dualMergedBar) x n))) =
        (allPivots.any fun x =>
          x.kind = a.kind &&
          (if a.kind = .top then a.extreme < x.extreme else x.extreme < a.extreme) &&
          prior.all (fun p => decide (ValidPenPair r bars p x)) &&
          rest.head?.all (fun n => decide (ValidPenPair r bars x n))) := by
      rw [List.any_map]
      congr 1; funext x
      have hbet : (decide ((dualLocalFractal x).kind = (dualLocalFractal a).kind) &&
            if (dualLocalFractal a).kind = .top
              then decide ((dualLocalFractal a).extreme < (dualLocalFractal x).extreme)
              else decide ((dualLocalFractal x).extreme < (dualLocalFractal a).extreme)) =
          (decide (x.kind = a.kind) &&
            if a.kind = .top then decide (a.extreme < x.extreme) else decide (x.extreme < a.extreme)) :=
        betterExtreme_dual x a
      have hp : (prior.map dualLocalFractal).all (fun p => decide (ValidPenPair r (bars.map dualMergedBar) p (dualLocalFractal x))) =
          prior.all (fun p => decide (ValidPenPair r bars p x)) := by
        cases prior with
        | none => rfl
        | some p => exact decide_validPenPair_dual r bars p x
      have hn : (rest.map dualLocalFractal).head?.all (fun n => decide (ValidPenPair r (bars.map dualMergedBar) (dualLocalFractal x) n)) =
          rest.head?.all (fun n => decide (ValidPenPair r bars x n)) := by
        cases rest with
        | nil => rfl
        | cons n _ => exact decide_validPenPair_dual r bars x n
      change (_ && _ && _) = _
      rw [hbet, hp, hn]
    have hsubdiv :
        ((rest.map dualLocalFractal).head?.any fun b =>
          let interior := (allPivots.map dualLocalFractal).filter (fun x =>
            (dualLocalFractal a).first < x.first && x.first < b.first)
          interior.any fun x => decide (ValidPenPair r (bars.map dualMergedBar) (dualLocalFractal a) x) &&
            interior.any (fun y => decide (ValidPenPair r (bars.map dualMergedBar) x y) &&
              decide (ValidPenPair r (bars.map dualMergedBar) y b))) =
        (rest.head?.any fun b =>
          let interior := allPivots.filter (fun x => a.first < x.first && x.first < b.first)
          interior.any fun x => decide (ValidPenPair r bars a x) &&
            interior.any (fun y => decide (ValidPenPair r bars x y) && decide (ValidPenPair r bars y b))) := by
      cases rest with
      | nil => simp
      | cons b bs =>
        simp only [List.map_cons, List.head?_cons, Option.any_some]
        have hint : (allPivots.map dualLocalFractal).filter (fun x =>
            (dualLocalFractal a).first < x.first && x.first < (dualLocalFractal b).first) =
            (allPivots.filter (fun x => a.first < x.first && x.first < b.first)).map dualLocalFractal := by
          rw [List.filter_map]; rfl
        rw [hint, List.any_map]
        congr 1; funext x
        simp only [Function.comp_apply, List.any_map]
        rw [decide_validPenPair_dual r bars a x]
        congr 2; funext y
        simp only [Function.comp_apply, decide_validPenPair_dual]
    have hrec := ih (some a)
    simp only [Option.map_some] at hrec
    rw [hce1, hce2, hdom, hsubdiv, hrec]

/-- `penChainUndominated` 在序对偶下不变。 -/
private theorem penChainUndominated_dual (r : PenRule) (bars : List (MergedBar P))
    (allPivots xs : List (LocalFractal P)) :
    penChainUndominated r (bars.map dualMergedBar) (allPivots.map dualLocalFractal)
        (xs.map dualLocalFractal) =
      penChainUndominated r bars allPivots xs := by
  unfold penChainUndominated
  dsimp only
  congr 1
  rw [List.any_map]
  congr 1; funext u
  simp only [Function.comp_apply, List.any_map]
  congr 1; funext v
  simp only [Function.comp_apply, decide_validPenPair_dual, List.all_map]
  have hbeat : ∀ w : LocalFractal P,
      xs.all ((fun c : LocalFractal (OrderDual P) =>
        decide (c.kind ≠ (dualLocalFractal w).kind) ||
        if c.kind = .top then decide (c.extreme < (dualLocalFractal w).extreme)
        else decide ((dualLocalFractal w).extreme < c.extreme)) ∘ dualLocalFractal) =
      xs.all (fun c : LocalFractal P =>
        decide (c.kind ≠ w.kind) ||
        if c.kind = .top then decide (c.extreme < w.extreme) else decide (w.extreme < c.extreme)) := by
    intro w
    congr 1; funext c
    simp only [Function.comp_apply, dualLocalFractal_extreme]
    cases hc : c.kind <;> cases hw : w.kind <;> simp [dualLocalFractal, flipKind, hc, hw]
  rw [hbeat u, hbeat v]

/-- 回答 #2560 第 3 项（INV-2 之强化分解谓词对偶，不依赖第 1 项 R-5）：
对任意线性序价格类型、笔规则、合并 K 线列与分型列，无额外输入前提，主干强化分解谓词
`Chan.Defs.Base.ValidPenDecomp`（S⁺）在序对偶下双向等价。
引用主干声明 `Chan.Defs.Base.ValidPenDecomp`。 -/
theorem inv2_validPenDecomp_dual (r : PenRule) (bars : List (MergedBar P)) (xs : List (LocalFractal P)) :
    ValidPenDecomp r (bars.map dualMergedBar) (xs.map dualLocalFractal) ↔ ValidPenDecomp r bars xs := by
  unfold ValidPenDecomp
  rw [scanLocalFractals_dual]
  have hsub : (xs.map dualLocalFractal).Sublist ((scanLocalFractals bars).map dualLocalFractal) ↔
      xs.Sublist (scanLocalFractals bars) :=
    ⟨sublist_of_map_sublist_of_inj dualLocalFractal_injective, List.Sublist.map dualLocalFractal⟩
  have hch := isChain_dual_iff r bars xs
  have hsat := penChoicesSaturated_dual r bars (scanLocalFractals bars) xs none
  simp only [Option.map_none] at hsat
  have hundom := penChainUndominated_dual r bars (scanLocalFractals bars) xs
  simp [hsub, hch, hsat, hundom]

private theorem mergePair_dual (d : Dir) (a b : MergedBar P) :
    mergePair d.flip (dualMergedBar a) (dualMergedBar b) = dualMergedBar (mergePair d a b) := by
  cases d <;> simp [Dir.flip, mergePair, dualMergedBar, dualBar]

private theorem klineNormalize_loop_dual (i : Nat) (d : Dir) (doneRev : List (MergedBar P))
    (a : MergedBar P) (xs : List (Bar P)) :
    klineNormalize.loop i d.flip (doneRev.map dualMergedBar) (dualMergedBar a) (xs.map dualBar) =
      (klineNormalize.loop i d doneRev a xs).map dualMergedBar := by
  induction xs generalizing i d doneRev a with
  | nil => simp [klineNormalize.loop, List.map_reverse]
  | cons b bs ih =>
    simp only [List.map_cons, klineNormalize.loop]
    have hinc : hasInclusion (dualMergedBar a).range (dualBar b) ↔ hasInclusion a.range b :=
      hasInclusion_dualBar_iff a.range b
    have hsing : MergedBar.singleton (dualBar b) i = dualMergedBar (MergedBar.singleton b i) := rfl
    by_cases h : hasInclusion a.range b
    · have h' : hasInclusion (dualMergedBar a).range (dualBar b) := hinc.mpr h
      simp only [ite_eq_left h, ite_eq_left h', hsing, mergePair_dual]
      exact ih (i + 1) d doneRev (mergePair d a (MergedBar.singleton b i))
    · have h' : ¬ hasInclusion (dualMergedBar a).range (dualBar b) := fun hc => h (hinc.mp hc)
      simp only [ite_eq_right h, ite_eq_right h', hsing]
      have hdir : (if (dualMergedBar a).range.hi < (dualBar b).hi then Dir.up else Dir.down) =
          (if a.range.hi < b.hi then Dir.up else Dir.down).flip := by
        have hne : a.range.lo ≠ b.lo ∧ a.range.hi ≠ b.hi := by
          unfold hasInclusion Bar.contains at h
          push Not at h
          constructor
          · intro heq
            rcases le_total a.range.hi b.hi with hle | hle
            · exact not_lt_of_ge hle (h.2 (le_of_eq heq.symm))
            · exact not_lt_of_ge hle (h.1 (le_of_eq heq))
          · intro heq
            rcases le_total a.range.lo b.lo with hle | hle
            · exact not_lt_of_ge (le_of_eq heq.symm) (h.1 hle)
            · exact not_lt_of_ge (le_of_eq heq) (h.2 hle)
        have hlt_iff : (b.lo < a.range.lo) ↔ ¬ (a.range.hi < b.hi) := by
          unfold hasInclusion Bar.contains at h
          push Not at h
          constructor
          · intro hblt hahi
            exact not_lt_of_ge (le_of_lt hahi) (h.2 (le_of_lt hblt))
          · intro hnahi
            have hle : b.hi ≤ a.range.hi := le_of_not_gt hnahi
            by_contra hnot
            exact not_lt_of_ge hle (h.1 (le_of_not_gt hnot))
        change (if b.lo < a.range.lo then Dir.up else Dir.down) = _
        by_cases hlt : a.range.hi < b.hi
        · have hnb : ¬ (b.lo < a.range.lo) := fun hc => (hlt_iff.mp hc) hlt
          simp only [ite_eq_left hlt, ite_eq_right hnb, Dir.flip]
        · have hb : b.lo < a.range.lo := hlt_iff.mpr hlt
          simp only [ite_eq_right hlt, ite_eq_left hb, Dir.flip]
      rw [hdir]
      have hcons : dualMergedBar a :: doneRev.map dualMergedBar = (a :: doneRev).map dualMergedBar := rfl
      rw [hcons]
      exact ih (i + 1) (if a.range.hi < b.hi then Dir.up else Dir.down) (a :: doneRev) (MergedBar.singleton b i)

/-- 回答 #2560 第 3 项（INV-2 之包含处理对偶，不依赖第 1 项 R-5）：
对任意线性序价格类型、初始包含方向策略与原始 K 线列，无额外输入前提，翻转初始方向并对每根 K 线
取 `Chan.Defs.Path.dualBar` 后，`Chan.Defs.Base.klineNormalize` 等于原结果逐根取 `dualMergedBar`。
引用主干声明 `Chan.Defs.Base.klineNormalize` 与 `Chan.Defs.Path.dualBar`。 -/
theorem klineNormalize_dual (policy : InitIncludePolicy) (xs : List (Bar P)) :
    klineNormalize ⟨policy.initial.flip⟩ (xs.map dualBar) =
      (klineNormalize policy xs).map dualMergedBar := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    simpa [klineNormalize, MergedBar.singleton, dualMergedBar] using
      klineNormalize_loop_dual 1 policy.initial [] (MergedBar.singleton x 0) rest

/-- 回答 #2560 第 3 项（INV-2 端到端对偶，不依赖第 1 项 R-5）：
对任意线性序价格类型、初始包含方向策略、笔规则、原始 K 线列与破平策略，无额外输入前提，
价格取 `OrderDual` 并翻转初始包含方向后，经 `Chan.Defs.Base.klineNormalize` 与
`Chan.Defs.Base.parsePens` 所得笔列等于原笔列经 `dualPen` 逐项对偶（破平策略 `tie` 不变）。
引用主干声明 `Chan.Defs.Base.parsePens`、`Chan.Defs.Base.klineNormalize` 与
`Chan.Defs.Path.dualBar`。 -/
theorem inv2_parsePens_klineNormalize_dual (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (tie : PenTiePolicy := .preferEarlier) :
    parsePens r (klineNormalize ⟨policy.initial.flip⟩ (xs.map dualBar)) tie =
      (parsePens r (klineNormalize policy xs) tie).map dualPen := by
  rw [klineNormalize_dual, inv2_parsePens_dual r _ tie]


end Chan.Proofs.PenInvariantsDual
