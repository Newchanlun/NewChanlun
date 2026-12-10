module

public import Chan.Defs.Base.Instance
public import Chan.Defs.Path.Symmetry
public import Chan.Proofs.KlineBasics
public import Chan.Proofs.PenInvariantsDual
public import Chan.Proofs.SymmetryBasics
public import Chan.Proofs.InterfaceLaws
import Chan.Proofs.AltBasics

/-!
# K 线基底全链路序嵌入不变性与序对偶等变性（#2634 猜想第三批壬，主题 `Base`）

本模块补齐主线 K 线基底层（`klineNormalize` → `scanLocalFractals` → `penPivots` / `parsePens`
→ `segmentTrace` / `parseSegments` → `segmentBase`）的端到端序不变性：

1. **严格保序嵌入 `OrderEmb`（K1 基底支撑）**：
   复用主线 `Chan.Proofs.KlineBasics.klineNormalize_mapEmb`，依次证明：
   - 局部分型扫描 `scanLocalFractals_mapEmb`；
   - 笔端点选取 `penPivots_mapEmb` 与成笔解析 `parsePens_mapEmb`；
   - 特征序列、线段破坏、工作列并笔与线段划分 `segmentTrace_mapEmb`、`parseSegments_mapEmb`；
   - 端到端线段基底 `segmentBase_mapEmb`：输出交替段列恰好为原段列经 `AltSeq.mapEmb f` 映射，
     每段的 `dir` 与原始 K 线下标跨度 `source` 逐位不变。
2. **序对偶 `dualBar`（K2 基底支撑）**：
   复用主线 `Chan.Proofs.PenInvariantsDual.klineNormalize_dual` 与 `inv2_parsePens_klineNormalize_dual`，
   补齐线段层 `segmentTrace_dual`、`parseSegments_dual` 与端到端 `segmentBase_dual`：
   翻转初始包含方向后，对偶 K 线列经 `segmentBase` 恰好输出 `dualAltSeq`（方向逐段翻转，原始 K 线跨度 `source` 不变）。
3. **端点序型相同 `SameOrderType`（K4 基底支撑）**：
   结合主线 `Chan.Proofs.SymmetryBasics.common_bar_model`，两张 K 线表只要端点序型相同，
   经 `segmentBase` 得到的两张线段序列必为同一张 `Fin m` 线段表在两个严格保序嵌入下的像，
   保留全部合并、分型、笔与线段的原始 K 线下标跨度。
-/

namespace ChanLab.Base

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.KlineBasics Chan.Proofs.PenInvariantsDual Chan.Proofs.SymmetryBasics
open Chan.Proofs.InterfaceLaws

universe u v

@[expose] public section

/-! ## 一、严格保序嵌入下的基底映射 -/

/-- `classifyTriple` 在严格保序嵌入 `mapBarEmb f` 下不变。 -/
theorem classifyTriple_mapBarEmb {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (a b c : Bar P) :
    classifyTriple (mapBarEmb f a) (mapBarEmb f b) (mapBarEmb f c) = classifyTriple a b c := by
  unfold classifyTriple
  simp only [mapBarEmb_strictUp, Bar.strictDown]

/-- 局部分型在严格保序嵌入 `f` 下的像，保持位置、极性与原始 K 线下标不变。 -/
def mapLocalFractal {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (lf : LocalFractal P) : LocalFractal Q :=
  ⟨lf.first, mapMergedBar f lf.left, mapMergedBar f lf.middle, mapMergedBar f lf.right, lf.kind, by
    simpa only [mapMergedBar, classifyTriple_mapBarEmb f] using lf.shape⟩

/-- 保留分型在严格保序嵌入 `f` 下的像。 -/
def mapRetainedFractal {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (rf : RetainedFractal P) : RetainedFractal Q :=
  ⟨mapLocalFractal f rf.pivot, rf.previous.map (mapLocalFractal f), by
    intro p hp
    simp only [Option.mem_def, Option.map_eq_some_iff] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact rf.separated q hq⟩

/-- 笔在严格保序嵌入 `f` 下的像，保持方向与原始 K 线跨度 `source` 不变。 -/
def mapPen {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (p : Pen P) : Pen Q :=
  ⟨mapRetainedFractal f p.start, mapRetainedFractal f p.stop, by
    simp [mapRetainedFractal, p.linked]⟩

/-- 特征序列元素在严格保序嵌入 `f` 下的像。 -/
def mapFeatureElem {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (e : FeatureElem P) : FeatureElem Q :=
  ⟨mapBarEmb f e.range, e.penSpan⟩

/-- 特征序列元素在序对偶 `dualBar` 下的像。 -/
def dualFeatureElem {P : Type u} [LinearOrder P] (e : FeatureElem P) : FeatureElem (OrderDual P) :=
  ⟨dualBar e.range, e.penSpan⟩

end

public section

variable {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q]

/-! ## 二、分型与笔的严格保序嵌入等变性 -/

private theorem getLast_map_cons {α β : Type _} (g : α → β) (c : α) (more : List α) :
    (g c :: more.map g).getLast (List.cons_ne_nil _ _) = g ((c :: more).getLast (List.cons_ne_nil _ _)) := by
  induction more generalizing c with
  | nil => rfl
  | cons x xs ih => exact ih x

private theorem altSeq_eq {s t : AltSeq P} (h : s.items = t.items) : s = t := by
  cases s; cases t; cases h; rfl

private theorem emb_min (f : OrderEmb P Q) (a b : P) :
    min (f.apply a) (f.apply b) = f.apply (min a b) := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, min_eq_left ((f.le_iff _ _).2 h)]
  · have hba : b ≤ a := le_of_not_ge h
    rw [min_eq_right hba, min_eq_right ((f.le_iff _ _).2 hba)]

private theorem emb_max (f : OrderEmb P Q) (a b : P) :
    max (f.apply a) (f.apply b) = f.apply (max a b) := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, max_eq_right ((f.le_iff _ _).2 h)]
  · have hba : b ≤ a := le_of_not_ge h
    rw [max_eq_left hba, max_eq_left ((f.le_iff _ _).2 hba)]

private theorem mapBarEmb_hullInterval (f : OrderEmb P Q) (a : Bar P) (bs : List (Bar P)) :
    hullInterval (mapBarEmb f a) (bs.map (mapBarEmb f)) = mapBarEmb f (hullInterval a bs) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, hullInterval, List.foldl_cons]
    have hstep :
        (⟨min (mapBarEmb f a).lo (mapBarEmb f b).lo, max (mapBarEmb f a).hi (mapBarEmb f b).hi,
          le_trans (min_le_left _ _) (le_trans (mapBarEmb f a).ordered (le_max_left _ _))⟩ : Bar Q) =
        mapBarEmb f ⟨min a.lo b.lo, max a.hi b.hi,
          le_trans (min_le_left _ _) (le_trans a.ordered (le_max_left _ _))⟩ := by
      exact Chan.Proofs.InterfaceLaws.bar_ext (emb_min f a.lo b.lo) (emb_max f a.hi b.hi)
    rw [hstep]
    exact ih _

private theorem mapMergedBar_injective (f : OrderEmb P Q) : Function.Injective (mapMergedBar f) := by
  intro a b h
  cases a; cases b
  simp only [mapMergedBar, MergedBar.mk.injEq] at h
  rcases h with ⟨hr, hs, hl, hh⟩
  have := mapBarEmb_injective f hr
  subst this; subst hs; subst hl; subst hh; rfl

theorem mapLocalFractal_injective (f : OrderEmb P Q) : Function.Injective (mapLocalFractal f) := by
  intro a b h
  cases a; cases b
  simp only [mapLocalFractal, LocalFractal.mk.injEq] at h
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  have := mapMergedBar_injective f h2
  have := mapMergedBar_injective f h3
  have := mapMergedBar_injective f h4
  subst h1; subst h5; subst_vars; rfl

theorem mapLocalFractal_extreme (f : OrderEmb P Q) (lf : LocalFractal P) :
    (mapLocalFractal f lf).extreme = f.apply lf.extreme := by
  cases hk : lf.kind <;> simp [LocalFractal.extreme, mapLocalFractal, mapMergedBar, mapBarEmb, hk]

theorem mapLocalFractal_extremeAt (f : OrderEmb P Q) (lf : LocalFractal P) :
    (mapLocalFractal f lf).extremeAt = lf.extremeAt := by
  cases hk : lf.kind <;> simp [LocalFractal.extremeAt, mapLocalFractal, mapMergedBar, hk]

theorem mapLocalFractal_range (f : OrderEmb P Q) (lf : LocalFractal P) :
    (mapLocalFractal f lf).range = mapBarEmb f lf.range := by
  unfold LocalFractal.range
  simpa [mapLocalFractal, mapMergedBar] using
    mapBarEmb_hullInterval f lf.middle.range [lf.left.range, lf.right.range]

private theorem scanFractalsFrom_mapEmb (f : OrderEmb P Q) (i : Nat) (bs : List (MergedBar P)) :
    scanFractalsFrom i (bs.map (mapMergedBar f)) = (scanFractalsFrom i bs).map (mapLocalFractal f) := by
  match bs with
  | [] | [_] | [_, _] => simp [scanFractalsFrom]
  | a :: b :: c :: rest =>
    have ih := scanFractalsFrom_mapEmb f (i + 1) (b :: c :: rest)
    simp only [List.map_cons, scanFractalsFrom]
    have hct : classifyTriple (mapMergedBar f a).range (mapMergedBar f b).range (mapMergedBar f c).range =
        classifyTriple a.range b.range c.range := classifyTriple_mapBarEmb f a.range b.range c.range
    split
    · rename_i h1
      split
      · simp only [List.map_cons, mapLocalFractal]
        exact congrArg (List.cons _) (by simpa [List.map_cons] using ih)
      · rename_i h2; rw [hct] at h1; rw [h1] at h2; contradiction
      · rename_i h2 _; exact absurd (hct.symm.trans h1) h2
    · rename_i h1
      split
      · rename_i h2; rw [hct] at h1; rw [h1] at h2; contradiction
      · simp only [List.map_cons, mapLocalFractal]
        exact congrArg (List.cons _) (by simpa [List.map_cons] using ih)
      · rename_i _ h2; exact absurd (hct.symm.trans h1) h2
    · rename_i h1 h2
      split
      · rename_i h3; exact absurd (hct.trans h3) h1
      · rename_i h3; exact absurd (hct.trans h3) h2
      · simpa [List.map_cons] using ih
termination_by bs.length

/-- 局部分型扫描在严格保序嵌入下严格等变。 -/
theorem scanLocalFractals_mapEmb (f : OrderEmb P Q) (bars : List (MergedBar P)) :
    scanLocalFractals (bars.map (mapMergedBar f)) =
      (scanLocalFractals bars).map (mapLocalFractal f) :=
  scanFractalsFrom_mapEmb f 0 bars

/-- `ValidPenPair` 在严格保序嵌入下双向等价。 -/
theorem validPenPair_mapEmb (f : OrderEmb P Q) (r : PenRule) (bars : List (MergedBar P))
    (a b : LocalFractal P) :
    ValidPenPair r (bars.map (mapMergedBar f)) (mapLocalFractal f a) (mapLocalFractal f b) ↔
      ValidPenPair r bars a b := by
  unfold ValidPenPair
  have hdrop : ((bars.map (mapMergedBar f)).drop a.center).take (b.center - a.center + 1) =
      ((bars.drop a.center).take (b.center - a.center + 1)).map (mapMergedBar f) := by
    rw [← List.map_drop, ← List.map_take]
  have hcenterA : (mapLocalFractal f a).center = a.center := rfl
  have hcenterB : (mapLocalFractal f b).center = b.center := rfl
  have hfirstA : (mapLocalFractal f a).first = a.first := rfl
  have hfirstB : (mapLocalFractal f b).first = b.first := rfl
  have hkindA : (mapLocalFractal f a).kind = a.kind := rfl
  have hkindB : (mapLocalFractal f b).kind = b.kind := rfl
  have hmidA : (mapLocalFractal f a).middle.range = mapBarEmb f a.middle.range := rfl
  have hmidB : (mapLocalFractal f b).middle.range = mapBarEmb f b.middle.range := rfl
  rw [hcenterA, hcenterB, hfirstA, hfirstB, hkindA, hkindB, hmidA, hmidB,
    mapLocalFractal_extremeAt f a, mapLocalFractal_extremeAt f b,
    mapLocalFractal_range f a, mapLocalFractal_range f b, hdrop, List.all_map]
  have hsu1 : (if a.kind = .bottom then (mapBarEmb f a.middle.range).strictUp (mapBarEmb f b.middle.range)
      else (mapBarEmb f b.middle.range).strictUp (mapBarEmb f a.middle.range)) ↔
      (if a.kind = .bottom then a.middle.range.strictUp b.middle.range
      else b.middle.range.strictUp a.middle.range) := by
    cases a.kind <;> simp [mapBarEmb_strictUp]
  have hsu2 : (if a.kind = .bottom then (mapBarEmb f a.range).strictUp (mapBarEmb f b.range)
      else (mapBarEmb f b.range).strictUp (mapBarEmb f a.range)) ↔
      (if a.kind = .bottom then a.range.strictUp b.range
      else b.range.strictUp a.range) := by
    cases a.kind <;> simp [mapBarEmb_strictUp]
  have hfn :
      ((fun k : MergedBar Q =>
        decide (min (mapLocalFractal f a).extreme (mapLocalFractal f b).extreme ≤ k.range.lo) &&
        decide (k.range.hi ≤ max (mapLocalFractal f a).extreme (mapLocalFractal f b).extreme)) ∘
        mapMergedBar f) =
      (fun k : MergedBar P =>
        decide (min a.extreme b.extreme ≤ k.range.lo) &&
        decide (k.range.hi ≤ max a.extreme b.extreme)) := by
    funext k
    simp only [Function.comp_apply, mapLocalFractal_extreme, mapMergedBar, mapBarEmb,
      emb_min f, emb_max f, f.le_iff]
  rw [hsu1, hsu2, hfn]

private def mapCluster (f : OrderEmb P Q) (c : PenPivotCluster P) : PenPivotCluster Q :=
  ⟨(mapLocalFractal f c.first.1, c.first.2.map (mapLocalFractal f)),
    c.laterRev.map (fun m => (mapLocalFractal f m.1, m.2.map (mapLocalFractal f)))⟩

private theorem betterExtreme_mapEmb (f : OrderEmb P Q) (x a : LocalFractal P) :
    penPivots.betterExtreme (mapLocalFractal f x) (mapLocalFractal f a) =
      penPivots.betterExtreme x a := by
  unfold penPivots.betterExtreme
  have hkx : (mapLocalFractal f x).kind = x.kind := rfl
  have hka : (mapLocalFractal f a).kind = a.kind := rfl
  rw [hkx, hka, mapLocalFractal_extreme f x, mapLocalFractal_extreme f a]
  cases ha : a.kind <;> simp [emb_lt_iff f]

private theorem equalExtreme_mapEmb (f : OrderEmb P Q) (x a : LocalFractal P) :
    penPivots.equalExtreme (mapLocalFractal f x) (mapLocalFractal f a) =
      penPivots.equalExtreme x a := by
  unfold penPivots.equalExtreme
  have hkx : (mapLocalFractal f x).kind = x.kind := rfl
  have hka : (mapLocalFractal f a).kind = a.kind := rfl
  rw [hkx, hka, mapLocalFractal_extreme f x, mapLocalFractal_extreme f a]
  have heq : decide (f.apply x.extreme = f.apply a.extreme) = decide (x.extreme = a.extreme) :=
    decide_eq_decide.mpr ⟨fun h => emb_injective f h, fun h => congrArg f.apply h⟩
  rw [heq]

private theorem preferPivot_mapEmb (f : OrderEmb P Q) (tie : PenTiePolicy) (x a : LocalFractal P) :
    penPivots.preferPivot tie (mapLocalFractal f x) (mapLocalFractal f a) =
      penPivots.preferPivot tie x a := by
  unfold penPivots.preferPivot
  rw [betterExtreme_mapEmb f, equalExtreme_mapEmb f]
  rfl

private theorem linkPivot_mapEmb (f : OrderEmb P Q)
    (eP : LocalFractal P → LocalFractal P → Bool)
    (eQ : LocalFractal Q → LocalFractal Q → Bool)
    (he : ∀ u v, eQ (mapLocalFractal f u) (mapLocalFractal f v) = eP u v)
    (prior : Option (PenPivotCluster P)) (x : LocalFractal P) :
    penPivots.linkPivot eQ (prior.map (mapCluster f)) (mapLocalFractal f x) =
      (penPivots.linkPivot eP prior x).map
        (fun m => (mapLocalFractal f m.1, m.2.map (mapLocalFractal f))) := by
  cases prior with
  | none => rfl
  | some a =>
    unfold penPivots.linkPivot
    simp only [Option.map_some, mapCluster]
    have hflt :
        ((mapLocalFractal f a.first.1, a.first.2.map (mapLocalFractal f)) ::
          a.laterRev.map (fun m => (mapLocalFractal f m.1, m.2.map (mapLocalFractal f)))).filter
            (fun m => eQ m.1 (mapLocalFractal f x)) =
        ((a.first :: a.laterRev).filter (fun m => eP m.1 x)).map
          (fun m => (mapLocalFractal f m.1, m.2.map (mapLocalFractal f))) := by
      have hcons :
          (mapLocalFractal f a.first.1, a.first.2.map (mapLocalFractal f)) ::
            a.laterRev.map (fun m => (mapLocalFractal f m.1, m.2.map (mapLocalFractal f))) =
          (a.first :: a.laterRev).map (fun m => (mapLocalFractal f m.1, m.2.map (mapLocalFractal f))) := rfl
      rw [hcons, List.filter_map]
      congr 1
      have hfn : ((fun m : LocalFractal Q × List (LocalFractal Q) => eQ m.1 (mapLocalFractal f x)) ∘
          fun m : LocalFractal P × List (LocalFractal P) =>
            (mapLocalFractal f m.1, m.2.map (mapLocalFractal f))) =
          (fun m => eP m.1 x) := by
        funext m; exact he m.1 x
      rw [hfn]
    rw [hflt, List.head?_map]
    cases ((a.first :: a.laterRev).filter (fun m => eP m.1 x)).head? <;> rfl

private theorem rewindPivots_mapEmb (f : OrderEmb P Q)
    (eP : LocalFractal P → LocalFractal P → Bool)
    (eQ : LocalFractal Q → LocalFractal Q → Bool)
    (he : ∀ u v, eQ (mapLocalFractal f u) (mapLocalFractal f v) = eP u v)
    (x : LocalFractal P) :
    ∀ stack : List (PenPivotCluster P),
      penPivots.rewindPivots eQ (mapLocalFractal f x) (stack.map (mapCluster f)) =
        (penPivots.rewindPivots eP x stack).map (List.map (mapCluster f))
  | [] => rfl
  | p :: rest => by
    unfold penPivots.rewindPivots
    simp only [List.map_cons]
    have hfst : (mapCluster f p).first.1 = mapLocalFractal f p.first.1 := rfl
    rw [hfst, betterExtreme_mapEmb f]
    split
    · rw [List.head?_map, linkPivot_mapEmb f eP eQ he rest.head? x]
      cases hlk : penPivots.linkPivot eP rest.head? x with
      | some m => rfl
      | none =>
        cases rest with
        | nil => rfl
        | cons _ earlier =>
          exact rewindPivots_mapEmb f eP eQ he x earlier
    · rfl

private theorem stepPivots_mapEmb (f : OrderEmb P Q)
    (eP : LocalFractal P → LocalFractal P → Bool)
    (eQ : LocalFractal Q → LocalFractal Q → Bool)
    (he : ∀ u v, eQ (mapLocalFractal f u) (mapLocalFractal f v) = eP u v)
    (stack : List (PenPivotCluster P)) (x : LocalFractal P) :
    penPivots.stepPivots eQ (stack.map (mapCluster f)) (mapLocalFractal f x) =
      (penPivots.stepPivots eP stack x).map (mapCluster f) := by
  cases stack with
  | nil => rfl
  | cons a rest =>
    unfold penPivots.stepPivots
    simp only [List.map_cons]
    have hfst : (mapCluster f a).first.1 = mapLocalFractal f a.first.1 := rfl
    rw [hfst, equalExtreme_mapEmb f]
    split
    · rw [List.head?_map, linkPivot_mapEmb f eP eQ he rest.head? x]
      cases penPivots.linkPivot eP rest.head? x <;> rfl
    · have hkx : (mapLocalFractal f x).kind = x.kind := rfl
      have hka : (mapLocalFractal f a.first.1).kind = a.first.1.kind := rfl
      rw [hkx, hka]
      split
      · have hrw := rewindPivots_mapEmb f eP eQ he x (a :: rest)
        simp only [List.map_cons] at hrw
        rw [hrw]
        cases penPivots.rewindPivots eP x (a :: rest) <;> rfl
      · have hlk := linkPivot_mapEmb f eP eQ he (some a) x
        simp only [Option.map_some] at hlk
        rw [hlk]
        cases penPivots.linkPivot eP (some a) x with
        | some m => rfl
        | none =>
          rw [rewindPivots_mapEmb f eP eQ he x rest]
          cases penPivots.rewindPivots eP x rest <;> rfl

private theorem findSome?_map_comm {α β γ δ : Type _} (l : List α) (g : α → β)
    (h1 : β → Option γ) (h2 : α → Option δ) (k : δ → γ)
    (h : ∀ x, h1 (g x) = (h2 x).map k) :
    (l.map g).findSome? h1 = (l.findSome? h2).map k := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.findSome?_cons, h a]
    cases h2 a <;> simp [ih]

private theorem find?_map_comm {α β : Type _} (l : List α) (g : α → β)
    (p1 : β → Bool) (p2 : α → Bool) (h : ∀ x, p1 (g x) = p2 x) :
    (l.map g).find? p1 = (l.find? p2).map g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.find?_cons, h a]
    cases p2 a <;> simp [ih]

private theorem penRepair_mapEmb (f : OrderEmb P Q) (tie : PenTiePolicy)
    (eP : LocalFractal P → LocalFractal P → Bool)
    (eQ : LocalFractal Q → LocalFractal Q → Bool)
    (he : ∀ u v, eQ (mapLocalFractal f u) (mapLocalFractal f v) = eP u v)
    (allPivots : List (LocalFractal P))
    (prior : Option (LocalFractal P)) (xs : List (LocalFractal P)) :
    penPivots.penRepair tie eQ (allPivots.map (mapLocalFractal f))
      (prior.map (mapLocalFractal f)) (xs.map (mapLocalFractal f)) =
      (penPivots.penRepair tie eP allPivots prior xs).map (List.map (mapLocalFractal f)) := by
  induction xs generalizing prior with
  | nil => rfl
  | cons a rest ih =>
    unfold penPivots.penRepair
    simp only [List.map_cons, List.head?_map]
    have hpriorNone : (prior.map (mapLocalFractal f)).isNone = prior.isNone := by
      cases prior <;> rfl
    have hnextNone : (rest.head?.map (mapLocalFractal f)).isNone = rest.head?.isNone := by
      cases rest.head? <;> rfl
    have hprep :
        (if (prior.map (mapLocalFractal f)).isNone then
          (mapLocalFractal f a :: allPivots.map (mapLocalFractal f)).findSome? (fun x =>
            if penPivots.equalExtreme x (mapLocalFractal f a) &&
                (rest.head?.map (mapLocalFractal f)).all (eQ x ·) then
              ((allPivots.map (mapLocalFractal f)).find? (eQ · x)).map (·, x)
            else none)
        else none) =
        (if prior.isNone then
          (a :: allPivots).findSome? (fun x =>
            if penPivots.equalExtreme x a && rest.head?.all (eP x ·) then
              (allPivots.find? (eP · x)).map (·, x)
            else none)
        else none).map (fun p => (mapLocalFractal f p.1, mapLocalFractal f p.2)) := by
      rw [hpriorNone]
      split
      · have hcons : mapLocalFractal f a :: allPivots.map (mapLocalFractal f) =
            (a :: allPivots).map (mapLocalFractal f) := rfl
        rw [hcons]
        apply findSome?_map_comm
        intro x
        have hall : (rest.head?.map (mapLocalFractal f)).all (eQ (mapLocalFractal f x) ·) =
            rest.head?.all (eP x ·) := by
          cases rest.head? with
          | none => rfl
          | some b => simp [he]
        rw [equalExtreme_mapEmb f, hall]
        split
        · rw [find?_map_comm allPivots (mapLocalFractal f) (eQ · (mapLocalFractal f x)) (eP · x)
            (fun y => he y x)]
          cases allPivots.find? (eP · x) <;> rfl
        · rfl
      · rfl
    have happ :
        (if (rest.head?.map (mapLocalFractal f)).isNone then
          (mapLocalFractal f a :: allPivots.map (mapLocalFractal f)).findSome? (fun x =>
            if penPivots.equalExtreme x (mapLocalFractal f a) &&
                (prior.map (mapLocalFractal f)).all (eQ · x) then
              ((allPivots.map (mapLocalFractal f)).find? (eQ x ·)).map (x, ·)
            else none)
        else none) =
        (if rest.head?.isNone then
          (a :: allPivots).findSome? (fun x =>
            if penPivots.equalExtreme x a && prior.all (eP · x) then
              (allPivots.find? (eP x ·)).map (x, ·)
            else none)
        else none).map (fun p => (mapLocalFractal f p.1, mapLocalFractal f p.2)) := by
      rw [hnextNone]
      split
      · have hcons : mapLocalFractal f a :: allPivots.map (mapLocalFractal f) =
            (a :: allPivots).map (mapLocalFractal f) := rfl
        rw [hcons]
        apply findSome?_map_comm
        intro x
        have hall : (prior.map (mapLocalFractal f)).all (eQ · (mapLocalFractal f x)) =
            prior.all (eP · x) := by
          cases prior with
          | none => rfl
          | some b => simp [he]
        rw [equalExtreme_mapEmb f, hall]
        split
        · rw [find?_map_comm allPivots (mapLocalFractal f) (eQ (mapLocalFractal f x) ·) (eP x ·)
            (fun y => he x y)]
          cases allPivots.find? (eP x ·) <;> rfl
        · rfl
      · rfl
    rw [hprep, happ]
    cases hp1 : (if prior.isNone then
          (a :: allPivots).findSome? (fun x =>
            if penPivots.equalExtreme x a && rest.head?.all (eP x ·) then
              (allPivots.find? (eP · x)).map (·, x)
            else none)
        else none) with
    | some xy => rfl
    | none =>
      cases hp2 : (if rest.head?.isNone then
            (a :: allPivots).findSome? (fun x =>
              if penPivots.equalExtreme x a && prior.all (eP · x) then
                (allPivots.find? (eP x ·)).map (x, ·)
              else none)
          else none) with
      | some xy => rfl
      | none =>
        simp only [Option.map_none]
        have hfind :
            (allPivots.map (mapLocalFractal f)).find? (fun x =>
              penPivots.preferPivot tie x (mapLocalFractal f a) &&
              (prior.map (mapLocalFractal f)).all (eQ · x) &&
              (rest.head?.map (mapLocalFractal f)).all (eQ x ·)) =
            (allPivots.find? (fun x =>
              penPivots.preferPivot tie x a && prior.all (eP · x) &&
              rest.head?.all (eP x ·))).map (mapLocalFractal f) := by
          apply find?_map_comm
          intro x
          have h1 : (prior.map (mapLocalFractal f)).all (eQ · (mapLocalFractal f x)) =
              prior.all (eP · x) := by cases prior <;> simp [he]
          have h2 : (rest.head?.map (mapLocalFractal f)).all (eQ (mapLocalFractal f x) ·) =
              rest.head?.all (eP x ·) := by cases rest.head? <;> simp [he]
          rw [preferPivot_mapEmb f, h1, h2]
        rw [hfind]
        cases allPivots.find? (fun x =>
            penPivots.preferPivot tie x a && prior.all (eP · x) && rest.head?.all (eP x ·)) with
        | some x => rfl
        | none =>
          simp only [Option.map_none]
          have hins :
              ((rest.head?.map (mapLocalFractal f)).bind fun b =>
                let interior := (allPivots.map (mapLocalFractal f)).filter
                  (fun x => (mapLocalFractal f a).first < x.first && x.first < b.first)
                interior.findSome? fun x =>
                  if eQ (mapLocalFractal f a) x then
                    (interior.find? (fun y => eQ x y && eQ y b)).map (x, ·)
                  else none) =
              (rest.head?.bind fun b =>
                let interior := allPivots.filter (fun x => a.first < x.first && x.first < b.first)
                interior.findSome? fun x =>
                  if eP a x then (interior.find? (fun y => eP x y && eP y b)).map (x, ·)
                  else none).map (fun p => (mapLocalFractal f p.1, mapLocalFractal f p.2)) := by
            cases rest.head? with
            | none => rfl
            | some b =>
              simp only [Option.map_some, Option.bind_some]
              have hint :
                  (allPivots.map (mapLocalFractal f)).filter
                    (fun x => (mapLocalFractal f a).first < x.first && x.first < (mapLocalFractal f b).first) =
                  (allPivots.filter (fun x => a.first < x.first && x.first < b.first)).map
                    (mapLocalFractal f) := by
                rw [List.filter_map]; rfl
              rw [hint]
              apply findSome?_map_comm
              intro x
              rw [he a x]
              split
              · rw [find?_map_comm _ (mapLocalFractal f)
                  (fun y => eQ (mapLocalFractal f x) y && eQ y (mapLocalFractal f b))
                  (fun y => eP x y && eP y b)
                  (fun y => by rw [he x y, he y b])]
                cases (allPivots.filter (fun x => a.first < x.first && x.first < b.first)).find?
                    (fun y => eP x y && eP y b) <;> rfl
              · rfl
          rw [hins]
          cases (rest.head?.bind fun b =>
              let interior := allPivots.filter (fun x => a.first < x.first && x.first < b.first)
              interior.findSome? fun x =>
                if eP a x then (interior.find? (fun y => eP x y && eP y b)).map (x, ·)
                else none) with
          | some xy => rfl
          | none =>
            simp only [Option.map_none]
            have hrec := ih (some a)
            simp only [Option.map_some] at hrec
            rw [hrec]
            cases penPivots.penRepair tie eP allPivots (some a) rest <;> rfl

private theorem saturatePivots_mapEmb (f : OrderEmb P Q) (tie : PenTiePolicy)
    (eP : LocalFractal P → LocalFractal P → Bool)
    (eQ : LocalFractal Q → LocalFractal Q → Bool)
    (he : ∀ u v, eQ (mapLocalFractal f u) (mapLocalFractal f v) = eP u v)
    (allPivots : List (LocalFractal P)) (fuel : Nat) (xs : List (LocalFractal P)) :
    penPivots.saturatePivots tie eQ (allPivots.map (mapLocalFractal f)) fuel
      (xs.map (mapLocalFractal f)) =
      (penPivots.saturatePivots tie eP allPivots fuel xs).map (mapLocalFractal f) := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
    unfold penPivots.saturatePivots
    have hrep := penRepair_mapEmb f tie eP eQ he allPivots none xs
    simp only [Option.map_none] at hrep
    rw [hrep]
    cases penPivots.penRepair tie eP allPivots none xs with
    | none => rfl
    | some ys => exact ih ys

/-- 笔端点选取 `penPivots` 在严格保序嵌入下严格等变。 -/
theorem penPivots_mapEmb (f : OrderEmb P Q) (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    penPivots r (bars.map (mapMergedBar f)) tie =
      (penPivots r bars tie).map (mapLocalFractal f) := by
  unfold penPivots
  rw [scanLocalFractals_mapEmb f bars]
  set allP := scanLocalFractals bars
  let eP : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
  let eQ : LocalFractal Q → LocalFractal Q → Bool :=
    fun a b => decide (ValidPenPair r (bars.map (mapMergedBar f)) a b)
  have he : ∀ u v, eQ (mapLocalFractal f u) (mapLocalFractal f v) = eP u v := fun u v =>
    decide_eq_decide.mpr (validPenPair_mapEmb f r bars u v)
  have hfold : ∀ (l : List (LocalFractal P)) (st : List (PenPivotCluster P)),
      (l.map (mapLocalFractal f)).foldl (penPivots.stepPivots eQ) (st.map (mapCluster f)) =
        (l.foldl (penPivots.stepPivots eP) st).map (mapCluster f) := by
    intro l
    induction l with
    | nil => intro st; rfl
    | cons x xs ih =>
      intro st
      simp only [List.map_cons, List.foldl_cons]
      rw [stepPivots_mapEmb f eP eQ he st x]
      exact ih _
  have hst : (allP.map (mapLocalFractal f)).foldl (penPivots.stepPivots eQ) [] =
      (allP.foldl (penPivots.stepPivots eP) []).map (mapCluster f) := hfold allP []
  change penPivots.saturatePivots tie eQ (allP.map (mapLocalFractal f))
      (2 * (allP.map (mapLocalFractal f)).length ^ 2 + 1)
      ((((allP.map (mapLocalFractal f)).foldl (penPivots.stepPivots eQ) []).head?.map
        (fun c => (c.first.1 :: c.first.2).reverse)).getD []) =
    (penPivots.saturatePivots tie eP allP (2 * allP.length ^ 2 + 1)
      (((allP.foldl (penPivots.stepPivots eP) []).head?.map
        (fun c => (c.first.1 :: c.first.2).reverse)).getD [])).map (mapLocalFractal f)
  simp only [List.length_map]
  rw [hst, List.head?_map]
  have hpiv :
      ((((allP.foldl (penPivots.stepPivots eP) []).head?.map (mapCluster f)).map
          (fun c => (c.first.1 :: c.first.2).reverse)).getD []) =
      ((((allP.foldl (penPivots.stepPivots eP) []).head?.map
          (fun c => (c.first.1 :: c.first.2).reverse)).getD []).map (mapLocalFractal f)) := by
    cases (allP.foldl (penPivots.stepPivots eP) []).head? with
    | none => rfl
    | some c =>
      simp only [Option.map_some, Option.getD_some, mapCluster, List.map_reverse, List.map_cons]
  rw [hpiv]
  exact saturatePivots_mapEmb f tie eP eQ he allP _ _

private theorem connectPivots_mapEmb (f : OrderEmb P Q) (a : RetainedFractal P)
    (bs : List (LocalFractal P)) :
    connectPivots (mapRetainedFractal f a) (bs.map (mapLocalFractal f)) =
      (connectPivots a bs).map (mapPen f) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    unfold connectPivots
    simp only [List.map_cons]
    have hk : (mapRetainedFractal f a).pivot.kind = a.pivot.kind := rfl
    have hf : (mapRetainedFractal f a).pivot.first = a.pivot.first := rfl
    have hkb : (mapLocalFractal f b).kind = b.kind := rfl
    have hfb : (mapLocalFractal f b).first = b.first := rfl
    by_cases h : a.pivot.kind ≠ b.kind ∧ a.pivot.first + 3 ≤ b.first
    · have h' : (mapRetainedFractal f a).pivot.kind ≠ (mapLocalFractal f b).kind ∧
          (mapRetainedFractal f a).pivot.first + 3 ≤ (mapLocalFractal f b).first := by
        simpa [hk, hf, hkb, hfb] using h
      rw [dite_eq_left h', dite_eq_left h]
      simp only [List.map_cons]
      congr 1
      exact ih ⟨b, some a.pivot, by simpa using h⟩
    · have h' : ¬ ((mapRetainedFractal f a).pivot.kind ≠ (mapLocalFractal f b).kind ∧
          (mapRetainedFractal f a).pivot.first + 3 ≤ (mapLocalFractal f b).first) := by
        simpa [hk, hf, hkb, hfb] using h
      rw [dite_eq_right h', dite_eq_right h]
      rfl

/-- 成笔解析 `parsePens` 在严格保序嵌入下严格等变。 -/
theorem parsePens_mapEmb (f : OrderEmb P Q) (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    parsePens r (bars.map (mapMergedBar f)) tie = (parsePens r bars tie).map (mapPen f) := by
  unfold parsePens
  rw [penPivots_mapEmb f r bars tie]
  cases penPivots r bars tie with
  | nil => rfl
  | cons a rest =>
    simpa [mapRetainedFractal] using connectPivots_mapEmb f ⟨a, none, by simp⟩ rest

/-- 端到端 K 线规范化加取笔在严格保序嵌入下严格等变。 -/
theorem parsePens_klineNormalize_mapEmb (f : OrderEmb P Q) (policy : InitIncludePolicy)
    (r : PenRule) (xs : List (Bar P)) (tie : PenTiePolicy := .preferEarlier) :
    parsePens r (klineNormalize policy (xs.map (mapBarEmb f))) tie =
      (parsePens r (klineNormalize policy xs) tie).map (mapPen f) := by
  rw [klineNormalize_mapEmb f policy xs, parsePens_mapEmb f r _ tie]

/-! ## 三、线段层的严格保序嵌入等变性 -/

theorem mapPen_dir (f : OrderEmb P Q) (p : Pen P) : (mapPen f p).dir = p.dir := rfl

theorem mapPen_range (f : OrderEmb P Q) (p : Pen P) : (mapPen f p).range = mapBarEmb f p.range := by
  unfold Pen.range mapPen mapRetainedFractal
  exact Chan.Proofs.InterfaceLaws.bar_ext
    (by simp only [mapLocalFractal_extreme, mapBarEmb, emb_min f])
    (by simp only [mapLocalFractal_extreme, mapBarEmb, emb_max f])

theorem mapPen_source (f : OrderEmb P Q) (p : Pen P) : (mapPen f p).source = p.source := by
  unfold Pen.source mapPen mapRetainedFractal
  simp only [mapLocalFractal_extremeAt]

private theorem featureSeq_mapEmb (f : OrderEmb P Q) (d : Dir) (pens : List (Pen P)) (offset : Nat) :
    featureSeq d (pens.map (mapPen f)) offset = (featureSeq d pens offset).map (mapFeatureElem f) := by
  unfold featureSeq
  have hzip : (pens.map (mapPen f)).zipIdx offset =
      (pens.zipIdx offset).map (fun p => (mapPen f p.1, p.2)) := by
    induction pens generalizing offset with
    | nil => rfl
    | cons a as ih => simp [List.zipIdx_cons, ih]
  rw [hzip, List.filterMap_map]
  induction pens.zipIdx offset with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨p, idx⟩
    simp only [List.filterMap_cons, Function.comp_apply]
    by_cases hd : p.dir = d
    · have hd' : (mapPen f p).dir = d := hd
      simp only [hd, hd', ne_eq, not_true_eq_false, ↓reduceIte]
      exact ih
    · have hd' : (mapPen f p).dir ≠ d := hd
      simp only [hd, hd', ne_eq, not_false_eq_true, ↓reduceIte, List.map_cons]
      refine congrArg₂ List.cons ?_ ih
      simp only [mapFeatureElem, mapPen_range]

private theorem pushFeature_mapEmb (f : OrderEmb P Q) (d : Dir) (e : FeatureElem P)
    (stack : List (FeatureElem P)) :
    pushFeature d (mapFeatureElem f e) (stack.map (mapFeatureElem f)) =
      (pushFeature d e stack).map (mapFeatureElem f) := by
  induction stack generalizing e with
  | nil => rfl
  | cons a rest ih =>
    unfold pushFeature
    simp only [List.map_cons, mapFeatureElem]
    by_cases hinc : hasInclusion a.range e.range
    · have hinc' : hasInclusion (mapBarEmb f a.range) (mapBarEmb f e.range) :=
        (hasInclusion_mapBarEmb f a.range e.range).mpr hinc
      simp only [hinc, hinc', ↓reduceIte]
      have hm :
          mergePair d (MergedBar.mk (mapBarEmb f a.range) a.penSpan a.penSpan.first a.penSpan.first)
            (MergedBar.mk (mapBarEmb f e.range) e.penSpan e.penSpan.first e.penSpan.first) =
          mapMergedBar f
            (mergePair d (MergedBar.mk a.range a.penSpan a.penSpan.first a.penSpan.first)
              (MergedBar.mk e.range e.penSpan e.penSpan.first e.penSpan.first)) :=
        mergePair_mapEmb f d
          (MergedBar.mk a.range a.penSpan a.penSpan.first a.penSpan.first)
          (MergedBar.mk e.range e.penSpan e.penSpan.first e.penSpan.first)
      rw [hm]
      exact ih ⟨(mergePair d (MergedBar.mk a.range a.penSpan a.penSpan.first a.penSpan.first)
        (MergedBar.mk e.range e.penSpan e.penSpan.first e.penSpan.first)).range,
        (mergePair d (MergedBar.mk a.range a.penSpan a.penSpan.first a.penSpan.first)
        (MergedBar.mk e.range e.penSpan e.penSpan.first e.penSpan.first)).source⟩
    · have hinc' : ¬ hasInclusion (mapBarEmb f a.range) (mapBarEmb f e.range) :=
        fun hc => hinc ((hasInclusion_mapBarEmb f a.range e.range).mp hc)
      simp only [hinc, hinc', ↓reduceIte]
      rfl

private theorem stdFeatureSeq_mapEmb (f : OrderEmb P Q) (d : Dir) (xs : List (FeatureElem P))
    (boundary : Option Nat) :
    stdFeatureSeq d (xs.map (mapFeatureElem f)) boundary =
      (stdFeatureSeq d xs boundary).map (mapFeatureElem f) := by
  have hnorm : ∀ (ys : List (FeatureElem P)),
      ((ys.map (mapFeatureElem f)).foldl (fun st e => pushFeature d e st) []).reverse =
        ((ys.foldl (fun st e => pushFeature d e st) []).reverse).map (mapFeatureElem f) := by
    intro ys
    have hfold : ∀ (zs : List (FeatureElem P)) (st : List (FeatureElem P)),
        (zs.map (mapFeatureElem f)).foldl (fun s e => pushFeature d e s) (st.map (mapFeatureElem f)) =
          (zs.foldl (fun s e => pushFeature d e s) st).map (mapFeatureElem f) := by
      intro zs
      induction zs with
      | nil => intro st; rfl
      | cons z zs ih =>
        intro st
        simp only [List.map_cons, List.foldl_cons]
        rw [pushFeature_mapEmb f d z st]
        exact ih _
    rw [List.map_reverse]
    exact congrArg List.reverse (hfold ys [])
  unfold stdFeatureSeq
  cases boundary with
  | none => exact hnorm xs
  | some i =>
    have htw : ∀ ys : List (FeatureElem P), (ys.map (mapFeatureElem f)).takeWhile (·.penSpan.first < i) =
        (ys.takeWhile (·.penSpan.first < i)).map (mapFeatureElem f) := by
      intro ys
      induction ys with
      | nil => rfl
      | cons a as ih =>
        have hpen : (mapFeatureElem f a).penSpan = a.penSpan := rfl
        simp only [List.map_cons, List.takeWhile_cons, hpen]
        by_cases h : a.penSpan.first < i <;> simp [h, ih]
    have hdw : ∀ ys : List (FeatureElem P), (ys.map (mapFeatureElem f)).dropWhile (·.penSpan.first < i) =
        (ys.dropWhile (·.penSpan.first < i)).map (mapFeatureElem f) := by
      intro ys
      induction ys with
      | nil => rfl
      | cons a as ih =>
        have hpen : (mapFeatureElem f a).penSpan = a.penSpan := rfl
        simp only [List.map_cons, List.dropWhile_cons, hpen]
        by_cases h : a.penSpan.first < i <;> simp [h, ih]
    dsimp only
    rw [htw xs, hdw xs, hnorm, hnorm, List.map_append]

private theorem advances_mapEmb (f : OrderEmb P Q) (d : Dir) (a b : P) :
    advances d (f.apply a) (f.apply b) = advances d a b := by
  unfold advances
  cases d <;> simp [emb_lt_iff f]

private theorem recentFeatureTurn_mapEmb (f : OrderEmb P Q) (d : Dir) (st : List (FeatureElem P)) :
    recentFeatureTurn d (st.map (mapFeatureElem f)) = recentFeatureTurn d st := by
  cases st with
  | nil => rfl
  | cons c t1 =>
    cases t1 with
    | nil => rfl
    | cons b t2 =>
      cases t2 with
      | nil => rfl
      | cons a rest =>
        simp only [List.map_cons, recentFeatureTurn, mapFeatureElem, classifyTriple_mapBarEmb f]

private theorem overlapsList_mapBarEmb (f : OrderEmb P Q) (a : Bar P) (bs : List (Bar P)) :
    overlapsList (mapBarEmb f a) (bs.map (mapBarEmb f)) ↔ overlapsList a bs := by
  have h1 : SameOrderType (a :: bs) ((a :: bs).map (mapBarEmb f)) :=
    sameOrderType_map_emb f (a :: bs)
  have h2 := sameOrderType_overlapsList? h1
  simpa only [overlapsList?, List.map_cons] using h2.symm

private theorem observeBreak_mapEmb (f : OrderEmb P Q) (d : Dir) (kind : SegTermKind)
    (tip base : P) (i : Nat) (sameSide second : List (FeatureElem P))
    (firstTurn secondTurn : Bool) (ps : List (Pen P)) :
    observeBreak d kind (f.apply tip) (f.apply base) i
      (sameSide.map (mapFeatureElem f)) (second.map (mapFeatureElem f))
      firstTurn secondTurn (ps.map (mapPen f)) =
    observeBreak d kind tip base i sameSide second firstTurn secondTurn ps := by
  induction ps generalizing i sameSide second firstTurn secondTurn with
  | nil => rfl
  | cons p ps ih =>
    unfold observeBreak
    have hst : (mapPen f p).start.pivot.extreme = f.apply p.start.pivot.extreme :=
      mapLocalFractal_extreme f p.start.pivot
    have hend : (mapPen f p).stop.pivot.extreme = f.apply p.stop.pivot.extreme :=
      mapLocalFractal_extreme f p.stop.pivot
    simp only [List.map_cons, hst, hend, advances_mapEmb f]
    refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
    have hu :
        (if (mapPen f p).dir ≠ d then
          pushFeature d ⟨(mapPen f p).range, ⟨i, i, Nat.le_refl _⟩⟩ (sameSide.map (mapFeatureElem f))
        else sameSide.map (mapFeatureElem f)) =
        (if p.dir ≠ d then pushFeature d ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ sameSide else sameSide).map
          (mapFeatureElem f) := by
      by_cases hd : p.dir = d
      · have hd' : (mapPen f p).dir = d := hd
        simp only [hd, hd', ne_eq, not_true_eq_false, ↓reduceIte]
      · have hd' : (mapPen f p).dir ≠ d := hd
        simp only [hd, hd', ne_eq, not_false_eq_true, ↓reduceIte]
        have h1 : (⟨(mapPen f p).range, ⟨i, i, Nat.le_refl _⟩⟩ : FeatureElem Q) =
            mapFeatureElem f ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ := by simp [mapFeatureElem, mapPen_range]
        rw [h1]
        exact pushFeature_mapEmb f d ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ sameSide
    have hv :
        (if (mapPen f p).dir = d then
          pushFeature d.flip ⟨(mapPen f p).range, ⟨i, i, Nat.le_refl _⟩⟩ (second.map (mapFeatureElem f))
        else second.map (mapFeatureElem f)) =
        (if p.dir = d then pushFeature d.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ second else second).map
          (mapFeatureElem f) := by
      by_cases hd : p.dir = d
      · have hd' : (mapPen f p).dir = d := hd
        simp only [hd, hd', ↓reduceIte]
        have h1 : (⟨(mapPen f p).range, ⟨i, i, Nat.le_refl _⟩⟩ : FeatureElem Q) =
            mapFeatureElem f ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ := by simp [mapFeatureElem, mapPen_range]
        rw [h1]
        exact pushFeature_mapEmb f d.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ second
      · have hd' : ¬ ((mapPen f p).dir = d) := hd
        simp only [hd, hd', ↓reduceIte]
    have heq_tip : decide (f.apply p.start.pivot.extreme = f.apply tip) =
        decide (p.start.pivot.extreme = tip) :=
      decide_eq_decide.mpr ⟨fun h => emb_injective f h, fun h => congrArg f.apply h⟩
    set u0 := if p.dir ≠ d then pushFeature d ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ sameSide else sameSide
    rw [hu, hv, recentFeatureTurn_mapEmb f, mapPen_dir, heq_tip]
    have hrev : (u0.map (mapFeatureElem f)).reverse = u0.reverse.map (mapFeatureElem f) :=
      (List.map_reverse).symm
    rw [hrev]
    cases u0.reverse with
    | nil =>
      cases kind with
      | noGap => exact ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _)
      | secondFractal => exact ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _)
    | cons m t =>
      cases t with
      | nil =>
        cases kind with
        | noGap => exact ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _)
        | secondFractal => exact ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _)
      | cons r _ =>
        have hsd : (if d = Dir.up then decide ((mapFeatureElem f m).range.strictDown (mapFeatureElem f r).range)
            else decide ((mapFeatureElem f m).range.strictUp (mapFeatureElem f r).range)) =
            (if d = Dir.up then decide (m.range.strictDown r.range) else decide (m.range.strictUp r.range)) := by
          cases d with
          | up => simp [mapFeatureElem, mapBarEmb_strictDown]
          | down => simp [mapFeatureElem, mapBarEmb_strictUp]
        simp only [List.map_cons, hsd]
        cases kind with
        | noGap => exact ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _)
        | secondFractal => exact ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _)

private theorem observeBreakMain_mapEmb (f : OrderEmb P Q) (d : Dir) (kind : SegTermKind)
    (tip base : P) (i : Nat) (sameSide second : List (FeatureElem P))
    (firstTurn secondTurn : Bool) (ps : List (Pen P)) :
    observeBreakMain d kind (f.apply tip) (f.apply base) i
      (sameSide.map (mapFeatureElem f)) (second.map (mapFeatureElem f))
      firstTurn secondTurn (ps.map (mapPen f)) =
    observeBreakMain d kind tip base i sameSide second firstTurn secondTurn ps := by
  induction ps generalizing i sameSide second firstTurn secondTurn with
  | nil => rfl
  | cons p ps ih =>
    unfold observeBreakMain
    have hst : (mapPen f p).start.pivot.extreme = f.apply p.start.pivot.extreme :=
      mapLocalFractal_extreme f p.start.pivot
    have hend : (mapPen f p).stop.pivot.extreme = f.apply p.stop.pivot.extreme :=
      mapLocalFractal_extreme f p.stop.pivot
    simp only [List.map_cons, hst, hend, advances_mapEmb f]
    refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
    have hu :
        (if (mapPen f p).dir ≠ d then
          pushFeature d ⟨(mapPen f p).range, ⟨i, i, Nat.le_refl _⟩⟩ (sameSide.map (mapFeatureElem f))
        else sameSide.map (mapFeatureElem f)) =
        (if p.dir ≠ d then pushFeature d ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ sameSide else sameSide).map
          (mapFeatureElem f) := by
      by_cases hd : p.dir = d
      · have hd' : (mapPen f p).dir = d := hd
        simp only [hd, hd', ne_eq, not_true_eq_false, ↓reduceIte]
      · have hd' : (mapPen f p).dir ≠ d := hd
        simp only [hd, hd', ne_eq, not_false_eq_true, ↓reduceIte]
        have h1 : (⟨(mapPen f p).range, ⟨i, i, Nat.le_refl _⟩⟩ : FeatureElem Q) =
            mapFeatureElem f ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ := by simp [mapFeatureElem, mapPen_range]
        rw [h1]
        exact pushFeature_mapEmb f d ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ sameSide
    have hv :
        (if (mapPen f p).dir = d then
          pushFeature d.flip ⟨(mapPen f p).range, ⟨i, i, Nat.le_refl _⟩⟩ (second.map (mapFeatureElem f))
        else second.map (mapFeatureElem f)) =
        (if p.dir = d then pushFeature d.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ second else second).map
          (mapFeatureElem f) := by
      by_cases hd : p.dir = d
      · have hd' : (mapPen f p).dir = d := hd
        simp only [hd, hd', ↓reduceIte]
        have h1 : (⟨(mapPen f p).range, ⟨i, i, Nat.le_refl _⟩⟩ : FeatureElem Q) =
            mapFeatureElem f ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ := by simp [mapFeatureElem, mapPen_range]
        rw [h1]
        exact pushFeature_mapEmb f d.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ second
      · have hd' : ¬ ((mapPen f p).dir = d) := hd
        simp only [hd, hd', ↓reduceIte]
    have heq_tip : decide (f.apply p.start.pivot.extreme = f.apply tip) =
        decide (p.start.pivot.extreme = tip) :=
      decide_eq_decide.mpr ⟨fun h => emb_injective f h, fun h => congrArg f.apply h⟩
    set u0 := if p.dir ≠ d then pushFeature d ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ sameSide else sameSide
    rw [hu, hv, recentFeatureTurn_mapEmb f, mapPen_dir, heq_tip]
    have hrev : (u0.map (mapFeatureElem f)).reverse = u0.reverse.map (mapFeatureElem f) :=
      (List.map_reverse).symm
    rw [hrev]
    cases u0.reverse with
    | nil =>
      cases kind with
      | noGap => exact ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _)
      | secondFractal => exact ite_congr rfl (fun _ => rfl) (fun _ => ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _))
    | cons m t =>
      cases t with
      | nil =>
        cases kind with
        | noGap => exact ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _)
        | secondFractal => exact ite_congr rfl (fun _ => rfl) (fun _ => ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _))
      | cons r _ =>
        have hsd : (if d = Dir.up then decide ((mapFeatureElem f m).range.strictDown (mapFeatureElem f r).range)
            else decide ((mapFeatureElem f m).range.strictUp (mapFeatureElem f r).range)) =
            (if d = Dir.up then decide (m.range.strictDown r.range) else decide (m.range.strictUp r.range)) := by
          cases d with
          | up => simp [mapFeatureElem, mapBarEmb_strictDown]
          | down => simp [mapFeatureElem, mapBarEmb_strictUp]
        simp only [List.map_cons, hsd]
        cases kind with
        | noGap => exact ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _)
        | secondFractal => exact ite_congr rfl (fun _ => rfl) (fun _ => ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _))

private theorem segmentBreak_mapEmb (f : OrderEmb P Q) (cfg : SegRuleConfig) (d : Dir)
    (before after : List (Pen P)) :
    segmentBreak cfg d (before.map (mapPen f)) (after.map (mapPen f)) =
      segmentBreak cfg d before after := by
  unfold segmentBreak
  rw [featureSeq_mapEmb f d before 0, stdFeatureSeq_mapEmb f d _ none, List.getLast?_map]
  cases (stdFeatureSeq d (featureSeq d before)).getLast? with
  | none => rfl
  | some l =>
    cases after with
    | nil => rfl
    | cons fp t1 =>
      cases t1 with
      | nil => rfl
      | cons sp t2 =>
        cases t2 with
        | nil => rfl
        | cons tp rest =>
          simp only [Option.map_some, List.map_cons, mapPen_dir, mapPen_range]
          have hov : decide (overlapsList (mapBarEmb f fp.range) [mapBarEmb f sp.range, mapBarEmb f tp.range]) =
              decide (overlapsList fp.range [sp.range, tp.range]) :=
            decide_eq_decide.mpr (by simpa using overlapsList_mapBarEmb f fp.range [sp.range, tp.range])
          rw [hov]
          refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
          have hltip :
              (if d = .up then (mapFeatureElem f l).range.hi else (mapFeatureElem f l).range.lo) =
              f.apply (if d = .up then l.range.hi else l.range.lo) := by
            cases d <;> rfl
          have htip : (mapPen f fp).start.pivot.extreme = f.apply fp.start.pivot.extreme :=
            mapLocalFractal_extreme f fp.start.pivot
          have hbase : (mapPen f fp).stop.pivot.extreme = f.apply fp.stop.pivot.extreme :=
            mapLocalFractal_extreme f fp.stop.pivot
          rw [hltip, htip, hbase, advances_mapEmb f]
          refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
          have hmode :
              (if hasFeatureGap (mapFeatureElem f l)
                ⟨mapBarEmb f fp.range, ⟨(before.map (mapPen f)).length, (before.map (mapPen f)).length, Nat.le_refl _⟩⟩
               then SegTermKind.secondFractal else SegTermKind.noGap) =
              (if hasFeatureGap l ⟨fp.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩
               then SegTermKind.secondFractal else SegTermKind.noGap) := by
            have hgap :
                hasFeatureGap (mapFeatureElem f l)
                  ⟨mapBarEmb f fp.range, ⟨(before.map (mapPen f)).length, (before.map (mapPen f)).length, Nat.le_refl _⟩⟩ ↔
                hasFeatureGap l ⟨fp.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩ := by
              simp only [hasFeatureGap, mapFeatureElem, mapBarEmb_gapUp]
            exact ite_congr (propext hgap) (fun _ => rfl) (fun _ => rfl)
          rw [hmode, List.length_map]
          have hm1 :
              [⟨mapBarEmb f fp.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩] =
              ([⟨fp.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩] : List (FeatureElem P)).map
                (mapFeatureElem f) := rfl
          have hst : mapPen f sp :: mapPen f tp :: rest.map (mapPen f) =
              (sp :: tp :: rest).map (mapPen f) := rfl
          refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
          · rw [hm1, hst]
            exact observeBreakMain_mapEmb f d _ _ _ _ _ [] false false _
          · refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
            · have hs2 : (mapPen f sp).stop.pivot.extreme = f.apply sp.stop.pivot.extreme :=
                mapLocalFractal_extreme f sp.stop.pivot
              have ht2 : (mapPen f tp).stop.pivot.extreme = f.apply tp.stop.pivot.extreme :=
                mapLocalFractal_extreme f tp.stop.pivot
              rw [hs2, ht2, advances_mapEmb f, advances_mapEmb f]
            · rw [hm1, hst]
              exact observeBreak_mapEmb f d _ _ _ _ _ [] false false _

/-- 线段在严格保序嵌入 `f` 下的像，保持首笔下标、笔数、终结方式与每笔的原始 K 线跨度。 -/
def mapSegment (f : OrderEmb P Q) (s : Segment P) : Segment Q :=
  ⟨s.firstPen, mapPen f s.a, mapPen f s.b, mapPen f s.c, s.more.map (mapPen f),
    by simpa [mapPen_range] using (overlapsList_mapBarEmb f s.a.range [s.b.range, s.c.range]).mpr s.common,
    by simpa using s.evenTail,
    by
      have hcons : mapPen f s.a :: mapPen f s.b :: mapPen f s.c :: s.more.map (mapPen f) =
          (s.a :: s.b :: s.c :: s.more).map (mapPen f) := rfl
      rw [hcons, List.isChain_map]
      exact s.chain.imp fun x y h => ⟨h.1, by simp [mapPen, mapRetainedFractal, h.2]⟩,
    by
      have hlast :
          ((mapPen f s.c :: s.more.map (mapPen f)).getLast (List.cons_ne_nil _ _)).stop.pivot.extreme =
          f.apply ((s.c :: s.more).getLast (List.cons_ne_nil _ _)).stop.pivot.extreme := by
        rw [getLast_map_cons (mapPen f) s.c s.more]
        exact mapLocalFractal_extreme f _
      have hstart : (mapPen f s.a).start.pivot.extreme = f.apply s.a.start.pivot.extreme :=
        mapLocalFractal_extreme f s.a.start.pivot
      rw [mapPen_dir, hstart, hlast, advances_mapEmb f]
      exact s.forward,
    s.endedBy⟩

theorem mapSegment_toSeg (f : OrderEmb P Q) (s : Segment P) :
    (mapSegment f s).toSeg = Seg.mapEmb f s.toSeg := by
  unfold Segment.toSeg Seg.mapEmb mapSegment
  have hmapR : (mapPen f s.b :: mapPen f s.c :: s.more.map (mapPen f)).map Pen.range =
      ((s.b :: s.c :: s.more).map Pen.range).map (mapBarEmb f) := by
    have hcons : mapPen f s.b :: mapPen f s.c :: s.more.map (mapPen f) =
        (s.b :: s.c :: s.more).map (mapPen f) := rfl
    rw [hcons, List.map_map, List.map_map]
    congr 1
    funext p; exact mapPen_range f p
  have hfold : ∀ (l : List (Pen P)) (acc : Span),
      (l.map (mapPen f)).foldl (fun sp p => sp.join p.source) acc =
        l.foldl (fun sp p => sp.join p.source) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, mapPen_source]
      exact ih _
  have hsrc : (mapPen f s.b :: mapPen f s.c :: s.more.map (mapPen f)).foldl
      (fun sp p => sp.join p.source) (mapPen f s.a).source =
      (s.b :: s.c :: s.more).foldl (fun sp p => sp.join p.source) s.a.source := by
    have hcons : mapPen f s.b :: mapPen f s.c :: s.more.map (mapPen f) =
        (s.b :: s.c :: s.more).map (mapPen f) := rfl
    rw [hcons, mapPen_source]
    exact hfold _ _
  have hlast :
      ((mapPen f s.c :: s.more.map (mapPen f)).getLast (List.cons_ne_nil _ _)).stop.pivot.extreme =
      f.apply ((s.c :: s.more).getLast (List.cons_ne_nil _ _)).stop.pivot.extreme := by
    rw [getLast_map_cons (mapPen f) s.c s.more]
    exact mapLocalFractal_extreme f _
  have hrange : hullInterval (mapPen f s.a).range ((mapPen f s.b :: mapPen f s.c :: s.more.map (mapPen f)).map Pen.range) =
      mapBarEmb f (hullInterval s.a.range ((s.b :: s.c :: s.more).map Pen.range)) := by
    rw [mapPen_range, hmapR, mapBarEmb_hullInterval f]
  have hstart : (mapPen f s.a).start.pivot.extreme = f.apply s.a.start.pivot.extreme :=
    mapLocalFractal_extreme f s.a.start.pivot
  simp only [mapPen_dir, hrange, hsrc, hstart, hlast]

private theorem segmentOfPens_mapEmb (f : OrderEmb P Q) (i : Nat) (reason : Option SegTermKind)
    (ps : List (Pen P)) :
    segmentOfPens i reason (ps.map (mapPen f)) = (segmentOfPens i reason ps).map (mapSegment f) := by
  match ps with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: more =>
    simp only [List.map_cons, segmentOfPens]
    have hcond :
        (overlapsList (mapPen f a).range [(mapPen f b).range, (mapPen f c).range] ∧
          (more.map (mapPen f)).length % 2 = 0 ∧
          (mapPen f a :: mapPen f b :: mapPen f c :: more.map (mapPen f)).IsChain
            (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
          advances (mapPen f a).dir (mapPen f a).start.pivot.extreme
            ((mapPen f c :: more.map (mapPen f)).getLast (List.cons_ne_nil _ _)).stop.pivot.extreme = true) ↔
        (overlapsList a.range [b.range, c.range] ∧ more.length % 2 = 0 ∧
          (a :: b :: c :: more).IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
          advances a.dir a.start.pivot.extreme
            ((c :: more).getLast (List.cons_ne_nil _ _)).stop.pivot.extreme = true) := by
      have h1 : overlapsList (mapPen f a).range [(mapPen f b).range, (mapPen f c).range] ↔
          overlapsList a.range [b.range, c.range] := by
        simpa [mapPen_range] using overlapsList_mapBarEmb f a.range [b.range, c.range]
      have h2 : (more.map (mapPen f)).length % 2 = 0 ↔ more.length % 2 = 0 := by simp
      have h3 : (mapPen f a :: mapPen f b :: mapPen f c :: more.map (mapPen f)).IsChain
            (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ↔
          (a :: b :: c :: more).IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) := by
        have hcons : mapPen f a :: mapPen f b :: mapPen f c :: more.map (mapPen f) =
            (a :: b :: c :: more).map (mapPen f) := rfl
        rw [hcons, List.isChain_map]
        constructor
        · intro hc
          exact hc.imp fun x y h => ⟨h.1, mapLocalFractal_injective f h.2⟩
        · intro hc
          exact hc.imp fun x y h => ⟨h.1, congrArg (mapLocalFractal f) h.2⟩
      have h4 : advances (mapPen f a).dir (mapPen f a).start.pivot.extreme
            ((mapPen f c :: more.map (mapPen f)).getLast (List.cons_ne_nil _ _)).stop.pivot.extreme =
          advances a.dir a.start.pivot.extreme ((c :: more).getLast (List.cons_ne_nil _ _)).stop.pivot.extreme := by
        rw [getLast_map_cons (mapPen f) c more, mapPen_dir]
        have hst : (mapPen f a).start.pivot.extreme = f.apply a.start.pivot.extreme :=
          mapLocalFractal_extreme f a.start.pivot
        have hend : (mapPen f ((c :: more).getLast (List.cons_ne_nil _ _))).stop.pivot.extreme =
            f.apply ((c :: more).getLast (List.cons_ne_nil _ _)).stop.pivot.extreme :=
          mapLocalFractal_extreme f _
        rw [hst, hend, advances_mapEmb f]
      rw [h1, h2, h3, h4]
    by_cases h : overlapsList a.range [b.range, c.range] ∧ more.length % 2 = 0 ∧
        (a :: b :: c :: more).IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
        advances a.dir a.start.pivot.extreme ((c :: more).getLast (List.cons_ne_nil _ _)).stop.pivot.extreme = true
    · rw [dite_eq_left (hcond.mpr h), dite_eq_left h]; rfl
    · rw [dite_eq_right (fun hc => h (hcond.mp hc)), dite_eq_right h]; rfl

private theorem isExtremeVertex_mapEmb (f : OrderEmb P Q) (d : Dir) (chunk : List (Pen P)) :
    isExtremeVertex d (chunk.map (mapPen f)) = isExtremeVertex d chunk := by
  unfold isExtremeVertex
  rw [← List.map_reverse]
  cases chunk.reverse with
  | nil => rfl
  | cons p prior =>
    simp only [List.map_cons, List.all_map]
    congr 1
    funext q
    simp only [Function.comp_apply, mapPen_dir]
    have hq : (mapPen f q).stop.pivot.extreme = f.apply q.stop.pivot.extreme :=
      mapLocalFractal_extreme f q.stop.pivot
    have hp : (mapPen f p).stop.pivot.extreme = f.apply p.stop.pivot.extreme :=
      mapLocalFractal_extreme f p.stop.pivot
    rw [hq, hp, advances_mapEmb f]
    rfl

private theorem splicePen?_mapEmb (f : OrderEmb P Q) (fp p : Pen P) :
    splicePen? (mapPen f fp) (mapPen f p) = (splicePen? fp p).map (mapPen f) := by
  unfold splicePen?
  have hk1 : (mapPen f fp).start.pivot.kind = fp.start.pivot.kind := rfl
  have hk2 : (mapPen f p).stop.pivot.kind = p.stop.pivot.kind := rfl
  have hf1 : (mapPen f fp).start.pivot.first = fp.start.pivot.first := rfl
  have hf2 : (mapPen f p).stop.pivot.first = p.stop.pivot.first := rfl
  by_cases h : fp.start.pivot.kind ≠ p.stop.pivot.kind ∧ fp.start.pivot.first + 3 ≤ p.stop.pivot.first
  · have h' : (mapPen f fp).start.pivot.kind ≠ (mapPen f p).stop.pivot.kind ∧
        (mapPen f fp).start.pivot.first + 3 ≤ (mapPen f p).stop.pivot.first := by
      simpa [hk1, hk2, hf1, hf2] using h
    rw [dite_eq_left h', dite_eq_left h]; rfl
  · have h' : ¬ ((mapPen f fp).start.pivot.kind ≠ (mapPen f p).stop.pivot.kind ∧
        (mapPen f fp).start.pivot.first + 3 ≤ (mapPen f p).stop.pivot.first) := by
      simpa [hk1, hk2, hf1, hf2] using h
    rw [dite_eq_right h', dite_eq_right h]; rfl

private theorem markFirstAbsorb_mapEmb (f : OrderEmb P Q) (d : Dir) (tip base L : P)
    (i last : Nat) (ps : List (Pen P)) :
    markFirstAbsorb d (f.apply tip) (f.apply base) (f.apply L) i last (ps.map (mapPen f)) =
      markFirstAbsorb d tip base L i last ps := by
  induction ps generalizing L i last with
  | nil => rfl
  | cons p ps ih =>
    unfold markFirstAbsorb
    have hst : (mapPen f p).start.pivot.extreme = f.apply p.start.pivot.extreme :=
      mapLocalFractal_extreme f p.start.pivot
    have hend : (mapPen f p).stop.pivot.extreme = f.apply p.stop.pivot.extreme :=
      mapLocalFractal_extreme f p.stop.pivot
    simp only [List.map_cons, hst, hend, advances_mapEmb f]
    by_cases hdir : p.dir = d
    · have hdir' : (mapPen f p).dir = d := hdir
      simp only [hdir, hdir', ne_eq, not_true_eq_false, ↓reduceIte]
      exact ih L (i + 1) last
    · have hdir' : (mapPen f p).dir ≠ d := hdir
      simp only [hdir, hdir', ne_eq, not_false_eq_true, ↓reduceIte]
      have h1 : f.apply p.start.pivot.extreme ≠ f.apply tip ↔ p.start.pivot.extreme ≠ tip :=
        ⟨fun h he => h (congrArg f.apply he), fun h he => h (emb_injective f he)⟩
      have h2 : f.apply p.start.pivot.extreme = f.apply tip ↔ p.start.pivot.extreme = tip :=
        ⟨fun h => emb_injective f h, fun h => congrArg f.apply h⟩
      have h3 : f.apply p.stop.pivot.extreme = f.apply L ↔ p.stop.pivot.extreme = L :=
        ⟨fun h => emb_injective f h, fun h => congrArg f.apply h⟩
      have hstop_iff :
          ((f.apply p.start.pivot.extreme ≠ f.apply tip ∧ advances d.flip L p.stop.pivot.extreme = true) ∨
            (f.apply p.start.pivot.extreme = f.apply tip ∧ advances d.flip base p.stop.pivot.extreme = true)) ↔
          ((p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme = true) ∨
            (p.start.pivot.extreme = tip ∧ advances d.flip base p.stop.pivot.extreme = true)) := by
        simp only [h1, h2]
      have hupd_iff :
          (advances d L p.stop.pivot.extreme = true ∨ f.apply p.stop.pivot.extreme = f.apply L) ↔
          (advances d L p.stop.pivot.extreme = true ∨ p.stop.pivot.extreme = L) := by
        simp only [h3]
      refine ite_congr (propext hstop_iff) (fun _ => rfl) (fun _ => ?_)
      exact ite_congr (propext hupd_iff) (fun _ => ih p.stop.pivot.extreme (i + 1) i) (fun _ => ih L (i + 1) last)

private theorem editConfirmOnce_mapEmb (f : OrderEmb P Q) (j : Nat) (ps : List (Pen P)) :
    editConfirmOnce j (ps.map (mapPen f)) =
      let r := editConfirmOnce j ps
      (r.1.map (mapPen f), r.2) := by
  induction j generalizing ps with
  | zero =>
    cases ps with
    | nil => rfl
    | cons a as =>
      cases as with
      | nil => rfl
      | cons m t =>
        cases t with
        | nil => rfl
        | cons b rest =>
          unfold editConfirmOnce
          simp only [List.map_cons, mapPen_range, mapBarEmb_contains f]
          split
          · rw [splicePen?_mapEmb f a b]
            cases splicePen? a b <;> rfl
          · rfl
  | succ j ih =>
    cases ps with
    | nil => rfl
    | cons a as =>
      simp only [List.map_cons, editConfirmOnce, ih as]

private theorem atTimeMain_mapEmb (f : OrderEmb P Q) (ps : List (Pen P)) :
    atTimeMain (ps.map (mapPen f)) =
      (atTimeMain ps).map (fun t => (t.1, t.2.1, t.2.2.1, mapPen f t.2.2.2.1, t.2.2.2.2)) := by
  cases ps with
  | nil => rfl
  | cons a rest =>
    unfold atTimeMain
    have hlen : (mapPen f a :: rest.map (mapPen f)).length = (a :: rest).length := by simp
    simp only [List.map_cons, hlen, mapPen_dir]
    have hfind : ∀ (l : List Nat) (g1 : Nat → Option (Nat × SegTermKind × Nat × Pen Q × Nat))
        (g2 : Nat → Option (Nat × SegTermKind × Nat × Pen P × Nat)),
        (∀ n, g1 n = (g2 n).map (fun t => (t.1, t.2.1, t.2.2.1, mapPen f t.2.2.2.1, t.2.2.2.2))) →
        l.findSome? g1 = (l.findSome? g2).map (fun t => (t.1, t.2.1, t.2.2.1, mapPen f t.2.2.2.1, t.2.2.2.2)) := by
      intro l g1 g2 hg
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.findSome?_cons, hg x]
        cases g2 x <;> simp [ih]
    apply hfind
    intro n
    have hcons : mapPen f a :: rest.map (mapPen f) = (a :: rest).map (mapPen f) := rfl
    rw [hcons, ← List.map_take, ← List.map_drop, segmentBreak_mapEmb f]
    cases segmentBreak .main a.dir ((a :: rest).take n) ((a :: rest).drop n) with
    | none => rfl
    | some r =>
      dsimp only
      rw [segmentOfPens_mapEmb f]
      cases segmentOfPens 0 (some r) ((a :: rest).take n) with
      | none => rfl
      | some s =>
        cases hdrop : (a :: rest).drop n with
        | nil => rfl
        | cons fp rs =>
          simp only [Option.map_some, List.map_cons, List.length_map]
          by_cases hr : r = SegTermKind.noGap
          · have hst : (mapPen f fp).start.pivot.extreme = f.apply fp.start.pivot.extreme :=
              mapLocalFractal_extreme f fp.start.pivot
            have hend : (mapPen f fp).stop.pivot.extreme = f.apply fp.stop.pivot.extreme :=
              mapLocalFractal_extreme f fp.stop.pivot
            simp only [hr, ↓reduceIte, ← List.map_take, hst, hend, markFirstAbsorb_mapEmb f]
            set j := markFirstAbsorb a.dir fp.start.pivot.extreme fp.stop.pivot.extreme
              fp.stop.pivot.extreme 1 0 (rs.take rs.length)
            by_cases hj : j = 0
            · simp [hj]
            · simp only [hj, ↓reduceIte]
              have hget : (mapPen f fp :: rs.map (mapPen f))[j]? =
                  ((fp :: rs)[j]?).map (mapPen f) := by
                have hc : mapPen f fp :: rs.map (mapPen f) = (fp :: rs).map (mapPen f) := rfl
                rw [hc, List.getElem?_map]
              rw [hget]
              cases (fp :: rs)[j]? with
              | none => rfl
              | some p =>
                simp only [Option.map_some, splicePen?_mapEmb f]
                cases splicePen? fp p <;> rfl
          · simp [hr]

private theorem inits_map {α β : Type _} (g : α → β) (l : List α) :
    (l.map g).inits = l.inits.map (List.map g) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.inits_cons, ih, List.map_map]
    rfl

private theorem nextSegment_mapEmb (f : OrderEmb P Q) (cfg : SegRuleConfig) (i : Nat)
    (pens : List (Pen P)) :
    nextSegment cfg i (pens.map (mapPen f)) = (nextSegment cfg i pens).map (mapSegment f) := by
  cases pens with
  | nil => rfl
  | cons p ps =>
    unfold nextSegment
    have hlen : (mapPen f p :: ps.map (mapPen f)).length = (p :: ps).length := by simp
    simp only [List.map_cons, hlen, mapPen_dir]
    have hor : ∀ (a1 b1 : Option (Segment Q)) (a2 b2 : Option (Segment P)),
        a1 = a2.map (mapSegment f) → b1 = b2.map (mapSegment f) →
        a1.orElse (fun _ => b1) = (a2.orElse (fun _ => b2)).map (mapSegment f) := by
      intro a1 b1 a2 b2 ha hb
      rw [ha, hb]; cases a2 <;> rfl
    apply hor
    · have hcons : mapPen f p :: ps.map (mapPen f) = (p :: ps).map (mapPen f) := rfl
      rw [hcons]
      by_cases hcfg : cfg = SegRuleConfig.main
      · simp only [hcfg, ↓reduceIte]
        rw [inits_map (mapPen f) (p :: ps),
          findSome?_map_comm _ _ atTimeMain atTimeMain _ (fun l => atTimeMain_mapEmb f l)]
        cases (p :: ps).inits.findSome? atTimeMain with
        | none => rfl
        | some t =>
          rcases t with ⟨n, r, k, hd, ex⟩
          simp only [Option.map_some, ← List.map_take, segmentOfPens_mapEmb f]
      · simp only [hcfg, ↓reduceIte]
        have hfind : ∀ (l : List Nat) (g1 : Nat → Option (Segment Q)) (g2 : Nat → Option (Segment P)),
            (∀ n, g1 n = (g2 n).map (mapSegment f)) →
            l.findSome? g1 = (l.findSome? g2).map (mapSegment f) := by
          intro l g1 g2 hg
          induction l with
          | nil => rfl
          | cons x xs ih => simp only [List.findSome?_cons, hg x]; cases g2 x <;> simp [ih]
        apply hfind
        intro n
        simp only [← List.map_take, ← List.map_drop, isExtremeVertex_mapEmb f, segmentBreak_mapEmb f]
        by_cases hc : (cfg.pivot = .extremeVertex && !isExtremeVertex p.dir ((p :: ps).take n)) = true
        · simp only [hc, ↓reduceIte, Option.map_none]
        · have hcf : (cfg.pivot = .extremeVertex && !isExtremeVertex p.dir ((p :: ps).take n)) = false :=
            Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          cases segmentBreak cfg p.dir ((p :: ps).take n) ((p :: ps).drop n) with
          | none => rfl
          | some r => exact segmentOfPens_mapEmb f i (some r) ((p :: ps).take n)
    · have hcons : mapPen f p :: ps.map (mapPen f) = (p :: ps).map (mapPen f) := rfl
      rw [hcons]
      have hfind : ∀ (l : List Nat) (g1 : Nat → Option (Segment Q)) (g2 : Nat → Option (Segment P)),
          (∀ n, g1 n = (g2 n).map (mapSegment f)) →
          l.findSome? g1 = (l.findSome? g2).map (mapSegment f) := by
        intro l g1 g2 hg
        induction l with
        | nil => rfl
        | cons x xs ih => simp only [List.findSome?_cons, hg x]; cases g2 x <;> simp [ih]
      apply hfind
      intro n
      rw [← List.map_take, segmentOfPens_mapEmb f]

private theorem segmentTrace_walk_mapEmb (f : OrderEmb P Q) (rule : SegRuleConfig) (i : Nat)
    (rest : List (Pen P)) (fuel : Nat) :
    segmentTrace.walk rule i (rest.map (mapPen f)) fuel =
      (segmentTrace.walk rule i rest fuel).map (mapSegment f) := by
  induction fuel generalizing i rest with
  | zero => rfl
  | succ fuel ih =>
    unfold segmentTrace.walk
    rw [nextSegment_mapEmb f rule i rest]
    cases nextSegment rule i rest with
    | none => rfl
    | some s =>
      have hlen : (mapSegment f s).more.length = s.more.length := List.length_map _
      have hend : (mapSegment f s).endedBy = s.endedBy := rfl
      simp only [Option.map_some, hlen, hend, ← List.map_drop]
      split
      · simp only [List.map_cons, ih]
      · rfl

private theorem segmentTrace_walkMain_mapEmb (f : OrderEmb P Q) (orig : List (Pen P))
    (pos : Nat → Nat) (rest : List (Pen P)) (fuel : Nat) :
    segmentTrace.walkMain (orig.map (mapPen f)) pos (rest.map (mapPen f)) fuel =
      (segmentTrace.walkMain orig pos rest fuel).map (mapSegment f) := by
  induction fuel generalizing pos rest with
  | zero => rfl
  | succ fuel ih =>
    unfold segmentTrace.walkMain
    rw [inits_map (mapPen f) rest,
      findSome?_map_comm _ _ atTimeMain atTimeMain _ (fun l => atTimeMain_mapEmb f l)]
    cases rest.inits.findSome? atTimeMain with
    | none =>
      simp only [Option.map_none, List.length_map]
      have hstep : ∀ (o1 o2 : Option Nat), o1 = o2 →
          (match o1 with
           | none => []
           | some n => match segmentOfPens (pos 0) none (((orig.map (mapPen f)).drop (pos 0)).take (pos n - pos 0)) with
             | some s => [s] | none => []) =
          (match o2 with
           | none => []
           | some n => match segmentOfPens (pos 0) none ((orig.drop (pos 0)).take (pos n - pos 0)) with
             | some s => [s] | none => []).map (mapSegment f) := by
        intro o1 o2 ho; subst ho
        cases o1 with
        | none => rfl
        | some n =>
          simp only [← List.map_drop, ← List.map_take, segmentOfPens_mapEmb f]
          cases segmentOfPens (pos 0) none ((orig.drop (pos 0)).take (pos n - pos 0)) <;> simp
      apply hstep
      congr 1; funext n
      rw [← List.map_take, segmentOfPens_mapEmb f]
      cases segmentOfPens 0 none (rest.take n) <;> rfl
    | some t =>
      rcases t with ⟨n, r, k, head, extra⟩
      simp only [Option.map_some, ← List.map_drop, ← List.map_take]
      have htail : mapPen f head :: ((rest.drop (n + 1)).drop extra).map (mapPen f) =
          (head :: (rest.drop (n + 1)).drop extra).map (mapPen f) := rfl
      rw [htail]
      have hed :
          (if r = .noGap then editConfirmOnce (k - extra) ((head :: (rest.drop (n + 1)).drop extra).map (mapPen f))
           else ((head :: (rest.drop (n + 1)).drop extra).map (mapPen f), 0)) =
          let p := if r = .noGap then editConfirmOnce (k - extra) (head :: (rest.drop (n + 1)).drop extra)
                   else (head :: (rest.drop (n + 1)).drop extra, 0)
          (p.1.map (mapPen f), p.2) := by
        split
        · exact editConfirmOnce_mapEmb f _ _
        · rfl
      rw [hed]
      set p := if r = .noGap then editConfirmOnce (k - extra) (head :: (rest.drop (n + 1)).drop extra)
               else (head :: (rest.drop (n + 1)).drop extra, 0)
      rw [ih _ p.1, segmentOfPens_mapEmb f]
      cases segmentOfPens (pos 0) (some r) ((orig.drop (pos 0)).take (pos n - pos 0)) <;> rfl

/-- 线段追踪 `segmentTrace` 在严格保序嵌入下严格等变。 -/
theorem segmentTrace_mapEmb (f : OrderEmb P Q) (cfg : SegRuleConfig) (pens : List (Pen P))
    (start : Nat) :
    segmentTrace cfg (pens.map (mapPen f)) start =
      (segmentTrace cfg pens start).map (mapSegment f) := by
  unfold segmentTrace
  simp only [← List.map_drop, List.length_map]
  split
  · exact segmentTrace_walkMain_mapEmb f pens (start + ·) (pens.drop start) (pens.drop start).length
  · exact segmentTrace_walk_mapEmb f cfg start (pens.drop start) (pens.drop start).length

private theorem parseSegments_go_mapEmb (f : OrderEmb P Q) (d : Dir) (ss : List (Seg P)) :
    (parseSegments.go d (ss.map (Seg.mapEmb f))).1 = (parseSegments.go d ss).1.mapEmb f := by
  induction ss generalizing d with
  | nil => rfl
  | cons x xs ih =>
    unfold parseSegments.go
    have hrec := ih d.flip
    apply altSeq_eq
    change ({ Seg.mapEmb f x with dir := d } :: (parseSegments.go d.flip (xs.map (Seg.mapEmb f))).1.items) =
      ({ x with dir := d } :: (parseSegments.go d.flip xs).1.items).map (Seg.mapEmb f)
    rw [hrec]
    rfl

/-- 线段解析 `parseSegments` 在严格保序嵌入下严格等变。 -/
theorem parseSegments_mapEmb (f : OrderEmb P Q) (cfg : SegRuleConfig) (pens : List (Pen P))
    (start : Nat) :
    parseSegments cfg (pens.map (mapPen f)) start = (parseSegments cfg pens start).mapEmb f := by
  unfold parseSegments
  rw [segmentTrace_mapEmb f cfg pens start, List.map_map]
  have hcomp : Segment.toSeg ∘ mapSegment f = Seg.mapEmb f ∘ Segment.toSeg := by
    funext s; exact mapSegment_toSeg f s
  rw [hcomp, ← List.map_map]
  cases h : (segmentTrace cfg pens start).map Segment.toSeg with
  | nil => rfl
  | cons s ss =>
    simp only [List.map_cons]
    exact parseSegments_go_mapEmb f s.dir (s :: ss)

/-- **K1 基底主定理（端到端严格保序嵌入）**：
对任意严格保序嵌入 `f : OrderEmb P Q`、任意初始包含策略、笔规则、起笔下标与线段规则配置，
原始 K 线列经 `mapBarEmb f` 映射后再过 `segmentBase`（包含处理 → 分型 → 笔 → 线段），
等于先过 `segmentBase` 再逐段经 `AltSeq.mapEmb f` 映射（方向与原始 K 线下标跨度 `source` 逐段不变）。 -/
theorem segmentBase_mapEmb (f : OrderEmb P Q) (policy : InitIncludePolicy)
    (r : PenRule) (start : Nat) (cfg : SegRuleConfig) (xs : List (Bar P)) :
    ((segmentBase policy r start cfg).build (xs.map (mapBarEmb f))).seq =
      (((segmentBase policy r start cfg).build xs).seq).mapEmb f := by
  unfold segmentBase
  dsimp only
  rw [parsePens_klineNormalize_mapEmb f policy r xs .preferEarlier]
  exact parseSegments_mapEmb f cfg _ start

/-! ## 四、线段层的序对偶等变性（K2 基底支撑） -/

private theorem dualPen_dir (p : Pen P) : (dualPen p).dir = p.dir.flip := by
  rcases p with ⟨⟨⟨_, _, _, _, k1, _⟩, _, _⟩, ⟨⟨_, _, _, _, k2, _⟩, _, _⟩, _, _⟩
  cases k1 <;> rfl

private theorem dualPen_range (p : Pen P) : (dualPen p).range = dualBar p.range := by
  unfold Pen.range dualPen dualRetainedFractal
  simp only [dualLocalFractal_extreme]
  exact Chan.Proofs.InterfaceLaws.bar_ext
    (by simp [dualBar])
    (by simp [dualBar])

private theorem dualPen_source (p : Pen P) : (dualPen p).source = p.source := by
  rcases p with ⟨⟨⟨_, _, _, _, k1, _⟩, _, _⟩, ⟨⟨_, _, _, _, k2, _⟩, _, _⟩, _, _⟩
  cases k1 <;> cases k2 <;> rfl

private theorem dualLocalFractal_injective : Function.Injective (dualLocalFractal (P := P)) := by
  intro a b h
  cases a; cases b
  simp only [dualLocalFractal, LocalFractal.mk.injEq] at h
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  have hmb : Function.Injective (dualMergedBar (P := P)) := by
    intro x y hxy
    cases x; cases y
    simp only [dualMergedBar, MergedBar.mk.injEq] at hxy
    rcases hxy with ⟨hr, hs, hhi, hlo⟩
    have := dualBar_injective hr
    subst this; subst hs; subst hhi; subst hlo; rfl
  have hfk : Function.Injective flipKind := by
    intro x y hxy; cases x <;> cases y <;> simp [flipKind] at hxy ⊢
  have := hmb h2; have := hmb h3; have := hmb h4; have := hfk h5
  subst h1; subst_vars; rfl

private theorem dir_flip_flip' (d : Dir) : d.flip.flip = d := by cases d <;> rfl

private theorem dir_flip_eq_iff (a b : Dir) : a.flip = b.flip ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem featureSeq_dual (d : Dir) (pens : List (Pen P)) (offset : Nat) :
    featureSeq d.flip (pens.map dualPen) offset = (featureSeq d pens offset).map dualFeatureElem := by
  unfold featureSeq
  have hzip : (pens.map dualPen).zipIdx offset =
      (pens.zipIdx offset).map (fun p => (dualPen p.1, p.2)) := by
    induction pens generalizing offset with
    | nil => rfl
    | cons a as ih => simp [List.zipIdx_cons, ih]
  rw [hzip, List.filterMap_map]
  induction pens.zipIdx offset with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨p, idx⟩
    simp only [List.filterMap_cons, Function.comp_apply]
    by_cases hd : p.dir = d
    · have hd' : (dualPen p).dir = d.flip := by simp [dualPen_dir, hd]
      simp only [hd, hd', ne_eq, not_true_eq_false, ↓reduceIte]
      exact ih
    · have hd' : (dualPen p).dir ≠ d.flip := by simpa [dualPen_dir, ne_eq, dir_flip_eq_iff] using hd
      simp only [hd, hd', ne_eq, not_false_eq_true, ↓reduceIte, List.map_cons]
      refine congrArg₂ List.cons ?_ ih
      simp only [dualFeatureElem, dualPen_range]

private theorem mergePair_dual_range (d : Dir) (a b : MergedBar P) :
    (mergePair d.flip (dualMergedBar a) (dualMergedBar b)).range = dualBar (mergePair d a b).range := by
  cases d with
  | up =>
    exact Chan.Proofs.InterfaceLaws.bar_ext
      (by simp [mergePair, Dir.flip, dualMergedBar, dualBar])
      (by simp [mergePair, Dir.flip, dualMergedBar, dualBar])
  | down =>
    exact Chan.Proofs.InterfaceLaws.bar_ext
      (by simp [mergePair, Dir.flip, dualMergedBar, dualBar])
      (by simp [mergePair, Dir.flip, dualMergedBar, dualBar])

private theorem pushFeature_dual (d : Dir) (e : FeatureElem P) (stack : List (FeatureElem P)) :
    pushFeature d.flip (dualFeatureElem e) (stack.map dualFeatureElem) =
      (pushFeature d e stack).map dualFeatureElem := by
  induction stack generalizing e with
  | nil => rfl
  | cons a rest ih =>
    unfold pushFeature
    simp only [List.map_cons, dualFeatureElem]
    by_cases hinc : hasInclusion a.range e.range
    · have hinc' : hasInclusion (dualBar a.range) (dualBar e.range) := by
        simpa [hasInclusion, dualBar_contains] using hinc
      simp only [hinc, hinc', ↓reduceIte]
      have hr :
          (mergePair d.flip
            (MergedBar.mk (dualBar a.range) a.penSpan a.penSpan.first a.penSpan.first)
            (MergedBar.mk (dualBar e.range) e.penSpan e.penSpan.first e.penSpan.first)).range =
          dualBar (mergePair d
            (MergedBar.mk a.range a.penSpan a.penSpan.first a.penSpan.first)
            (MergedBar.mk e.range e.penSpan e.penSpan.first e.penSpan.first)).range :=
        mergePair_dual_range d
          (MergedBar.mk a.range a.penSpan a.penSpan.first a.penSpan.first)
          (MergedBar.mk e.range e.penSpan e.penSpan.first e.penSpan.first)
      have hs :
          (mergePair d.flip
            (MergedBar.mk (dualBar a.range) a.penSpan a.penSpan.first a.penSpan.first)
            (MergedBar.mk (dualBar e.range) e.penSpan e.penSpan.first e.penSpan.first)).source =
          (mergePair d
            (MergedBar.mk a.range a.penSpan a.penSpan.first a.penSpan.first)
            (MergedBar.mk e.range e.penSpan e.penSpan.first e.penSpan.first)).source := by
        cases d <;> rfl
      have hmk :
          (⟨(mergePair d.flip
              (MergedBar.mk (dualBar a.range) a.penSpan a.penSpan.first a.penSpan.first)
              (MergedBar.mk (dualBar e.range) e.penSpan e.penSpan.first e.penSpan.first)).range,
            (mergePair d.flip
              (MergedBar.mk (dualBar a.range) a.penSpan a.penSpan.first a.penSpan.first)
              (MergedBar.mk (dualBar e.range) e.penSpan e.penSpan.first e.penSpan.first)).source⟩ :
            FeatureElem (OrderDual P)) =
          dualFeatureElem
            ⟨(mergePair d
              (MergedBar.mk a.range a.penSpan a.penSpan.first a.penSpan.first)
              (MergedBar.mk e.range e.penSpan e.penSpan.first e.penSpan.first)).range,
             (mergePair d
              (MergedBar.mk a.range a.penSpan a.penSpan.first a.penSpan.first)
              (MergedBar.mk e.range e.penSpan e.penSpan.first e.penSpan.first)).source⟩ := by
        simp only [dualFeatureElem, hr, hs]
      rw [hmk]
      exact ih _
    · have hinc' : ¬ hasInclusion (dualBar a.range) (dualBar e.range) := by
        simpa [hasInclusion, dualBar_contains] using hinc
      simp only [hinc, hinc', ↓reduceIte]
      rfl

private theorem stdFeatureSeq_dual (d : Dir) (xs : List (FeatureElem P)) (boundary : Option Nat) :
    stdFeatureSeq d.flip (xs.map dualFeatureElem) boundary =
      (stdFeatureSeq d xs boundary).map dualFeatureElem := by
  have hnorm : ∀ (ys : List (FeatureElem P)),
      ((ys.map dualFeatureElem).foldl (fun st e => pushFeature d.flip e st) []).reverse =
        ((ys.foldl (fun st e => pushFeature d e st) []).reverse).map dualFeatureElem := by
    intro ys
    have hfold : ∀ (zs : List (FeatureElem P)) (st : List (FeatureElem P)),
        (zs.map dualFeatureElem).foldl (fun s e => pushFeature d.flip e s) (st.map dualFeatureElem) =
          (zs.foldl (fun s e => pushFeature d e s) st).map dualFeatureElem := by
      intro zs
      induction zs with
      | nil => intro st; rfl
      | cons z zs ih =>
        intro st
        simp only [List.map_cons, List.foldl_cons]
        rw [pushFeature_dual d z st]
        exact ih _
    rw [List.map_reverse]
    exact congrArg List.reverse (hfold ys [])
  unfold stdFeatureSeq
  cases boundary with
  | none => exact hnorm xs
  | some i =>
    have htw : ∀ ys : List (FeatureElem P), (ys.map dualFeatureElem).takeWhile (·.penSpan.first < i) =
        (ys.takeWhile (·.penSpan.first < i)).map dualFeatureElem := by
      intro ys
      induction ys with
      | nil => rfl
      | cons a as ih =>
        have hpen : (dualFeatureElem a).penSpan = a.penSpan := rfl
        simp only [List.map_cons, List.takeWhile_cons, hpen]
        by_cases h : a.penSpan.first < i <;> simp [h, ih]
    have hdw : ∀ ys : List (FeatureElem P), (ys.map dualFeatureElem).dropWhile (·.penSpan.first < i) =
        (ys.dropWhile (·.penSpan.first < i)).map dualFeatureElem := by
      intro ys
      induction ys with
      | nil => rfl
      | cons a as ih =>
        have hpen : (dualFeatureElem a).penSpan = a.penSpan := rfl
        simp only [List.map_cons, List.dropWhile_cons, hpen]
        by_cases h : a.penSpan.first < i <;> simp [h, ih]
    dsimp only
    rw [htw xs, hdw xs, hnorm, hnorm, List.map_append]

private theorem advances_dual (d : Dir) (a b : P) :
    advances d.flip (OrderDual.toDual a) (OrderDual.toDual b) = advances d a b := by
  cases d <;> simp [advances, Dir.flip, OrderDual.toDual_lt_toDual]

private theorem recentFeatureTurn_dual (d : Dir) (st : List (FeatureElem P)) :
    recentFeatureTurn d.flip (st.map dualFeatureElem) = recentFeatureTurn d st := by
  cases st with
  | nil => rfl
  | cons c t1 =>
    cases t1 with
    | nil => rfl
    | cons b t2 =>
      cases t2 with
      | nil => rfl
      | cons a rest =>
        simp only [List.map_cons, recentFeatureTurn, dualFeatureElem, classifyTriple_dual]
        cases h : classifyTriple a.range b.range c.range with
        | none => cases d <;> rfl
        | some k => cases k <;> cases d <;> rfl

private theorem overlapsList_dualBar (a : Bar P) (bs : List (Bar P)) :
    overlapsList (dualBar a) (bs.map dualBar) ↔ overlapsList a bs := by
  unfold overlapsList
  have h1 : ∀ (acc : Bar P) (l : List (Bar P)),
      (l.map dualBar).foldl (fun x b => max x b.lo) (dualBar acc).lo =
        OrderDual.toDual (l.foldl (fun x b => min x b.hi) acc.hi) := by
    intro acc l
    induction l generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons, dualBar]
      have hm : max (OrderDual.toDual acc.hi) (OrderDual.toDual x.hi) =
          OrderDual.toDual (min acc.hi x.hi) := (toDual_min acc.hi x.hi).symm
      rw [hm]
      have hfold : ∀ (m : P) (zs : List (Bar P)),
          (zs.map dualBar).foldl (fun y b => max y b.lo) (OrderDual.toDual m) =
            OrderDual.toDual (zs.foldl (fun y b => min y b.hi) m) := by
        intro m zs
        induction zs generalizing m with
        | nil => rfl
        | cons z zs ih2 =>
          simp only [List.map_cons, List.foldl_cons, dualBar]
          rw [← toDual_min]
          exact ih2 _
      exact hfold (min acc.hi x.hi) xs
  have h2 : ∀ (acc : Bar P) (l : List (Bar P)),
      (l.map dualBar).foldl (fun x b => min x b.hi) (dualBar acc).hi =
        OrderDual.toDual (l.foldl (fun x b => max x b.lo) acc.lo) := by
    intro acc l
    have hfold : ∀ (m : P) (zs : List (Bar P)),
        (zs.map dualBar).foldl (fun y b => min y b.hi) (OrderDual.toDual m) =
          OrderDual.toDual (zs.foldl (fun y b => max y b.lo) m) := by
      intro m zs
      induction zs generalizing m with
      | nil => rfl
      | cons z zs ih2 =>
        simp only [List.map_cons, List.foldl_cons, dualBar]
        rw [← toDual_max]
        exact ih2 _
    exact hfold acc.lo l
  rw [h1 a bs, h2 a bs]
  exact OrderDual.toDual_le_toDual

private theorem observeBreak_dual (d : Dir) (kind : SegTermKind)
    (tip base : P) (i : Nat) (sameSide second : List (FeatureElem P))
    (firstTurn secondTurn : Bool) (ps : List (Pen P)) :
    observeBreak d.flip kind (OrderDual.toDual tip) (OrderDual.toDual base) i
      (sameSide.map dualFeatureElem) (second.map dualFeatureElem)
      firstTurn secondTurn (ps.map dualPen) =
    observeBreak d kind tip base i sameSide second firstTurn secondTurn ps := by
  induction ps generalizing i sameSide second firstTurn secondTurn with
  | nil => rfl
  | cons p ps ih =>
    unfold observeBreak
    have hst : (dualPen p).start.pivot.extreme = OrderDual.toDual p.start.pivot.extreme :=
      dualLocalFractal_extreme p.start.pivot
    have hend : (dualPen p).stop.pivot.extreme = OrderDual.toDual p.stop.pivot.extreme :=
      dualLocalFractal_extreme p.stop.pivot
    simp only [List.map_cons, hst, hend, advances_dual]
    refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
    have hu :
        (if (dualPen p).dir ≠ d.flip then
          pushFeature d.flip ⟨(dualPen p).range, ⟨i, i, Nat.le_refl _⟩⟩ (sameSide.map dualFeatureElem)
        else sameSide.map dualFeatureElem) =
        (if p.dir ≠ d then pushFeature d ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ sameSide else sameSide).map
          dualFeatureElem := by
      by_cases hd : p.dir = d
      · have hd' : (dualPen p).dir = d.flip := by simp [dualPen_dir, hd]
        simp only [hd, hd', ne_eq, not_true_eq_false, ↓reduceIte]
      · have hd' : (dualPen p).dir ≠ d.flip := by simpa [dualPen_dir, ne_eq, dir_flip_eq_iff] using hd
        simp only [hd, hd', ne_eq, not_false_eq_true, ↓reduceIte]
        have h1 : (⟨(dualPen p).range, ⟨i, i, Nat.le_refl _⟩⟩ : FeatureElem (OrderDual P)) =
            dualFeatureElem ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ := by simp [dualFeatureElem, dualPen_range]
        rw [h1]
        exact pushFeature_dual d ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ sameSide
    have hv :
        (if (dualPen p).dir = d.flip then
          pushFeature d.flip.flip ⟨(dualPen p).range, ⟨i, i, Nat.le_refl _⟩⟩ (second.map dualFeatureElem)
        else second.map dualFeatureElem) =
        (if p.dir = d then pushFeature d.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ second else second).map
          dualFeatureElem := by
      by_cases hd : p.dir = d
      · have hd' : (dualPen p).dir = d.flip := by simpa [dualPen_dir, dir_flip_eq_iff] using hd
        simp only [hd, hd', ↓reduceIte]
        have h1 : (⟨(dualPen p).range, ⟨i, i, Nat.le_refl _⟩⟩ : FeatureElem (OrderDual P)) =
            dualFeatureElem ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ := by simp [dualFeatureElem, dualPen_range]
        rw [h1]
        exact pushFeature_dual d.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ second
      · have hd' : ¬ ((dualPen p).dir = d.flip) := by simpa [dualPen_dir, dir_flip_eq_iff] using hd
        simp only [hd, hd', ↓reduceIte]
    have hcnt : ∀ v : List (FeatureElem P),
        recentFeatureTurn d.flip.flip (v.map dualFeatureElem) = recentFeatureTurn d.flip v :=
      fun v => recentFeatureTurn_dual d.flip v
    have heq_tip : decide (OrderDual.toDual p.start.pivot.extreme = OrderDual.toDual tip) =
        decide (p.start.pivot.extreme = tip) := rfl
    have hdir_ne : decide ((dualPen p).dir ≠ d.flip) = decide (p.dir ≠ d) :=
      decide_eq_decide.mpr (by simp only [dualPen_dir, ne_eq, dir_flip_eq_iff])
    set u0 := if p.dir ≠ d then pushFeature d ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ sameSide else sameSide
    rw [hu, hv, hcnt, hdir_ne, heq_tip]
    have hrev : (u0.map dualFeatureElem).reverse = u0.reverse.map dualFeatureElem :=
      (List.map_reverse).symm
    rw [hrev]
    cases u0.reverse with
    | nil =>
      cases kind with
      | noGap => exact ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _)
      | secondFractal => exact ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _)
    | cons m t =>
      cases t with
      | nil =>
        cases kind with
        | noGap => exact ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _)
        | secondFractal => exact ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _)
      | cons r _ =>
        have hsd : (if d.flip = Dir.up then decide ((dualFeatureElem m).range.strictDown (dualFeatureElem r).range)
            else decide ((dualFeatureElem m).range.strictUp (dualFeatureElem r).range)) =
            (if d = Dir.up then decide (m.range.strictDown r.range) else decide (m.range.strictUp r.range)) := by
          cases d with
          | up => simp [dualFeatureElem, Dir.flip, dualBar_strictUp]
          | down => simp [dualFeatureElem, Dir.flip, dualBar_strictDown]
        simp only [List.map_cons, hsd]
        cases kind with
        | noGap => exact ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _)
        | secondFractal => exact ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _)

private theorem observeBreakMain_dual (d : Dir) (kind : SegTermKind)
    (tip base : P) (i : Nat) (sameSide second : List (FeatureElem P))
    (firstTurn secondTurn : Bool) (ps : List (Pen P)) :
    observeBreakMain d.flip kind (OrderDual.toDual tip) (OrderDual.toDual base) i
      (sameSide.map dualFeatureElem) (second.map dualFeatureElem)
      firstTurn secondTurn (ps.map dualPen) =
    observeBreakMain d kind tip base i sameSide second firstTurn secondTurn ps := by
  induction ps generalizing i sameSide second firstTurn secondTurn with
  | nil => rfl
  | cons p ps ih =>
    unfold observeBreakMain
    have hst : (dualPen p).start.pivot.extreme = OrderDual.toDual p.start.pivot.extreme :=
      dualLocalFractal_extreme p.start.pivot
    have hend : (dualPen p).stop.pivot.extreme = OrderDual.toDual p.stop.pivot.extreme :=
      dualLocalFractal_extreme p.stop.pivot
    simp only [List.map_cons, hst, hend, advances_dual]
    refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
    have hu :
        (if (dualPen p).dir ≠ d.flip then
          pushFeature d.flip ⟨(dualPen p).range, ⟨i, i, Nat.le_refl _⟩⟩ (sameSide.map dualFeatureElem)
        else sameSide.map dualFeatureElem) =
        (if p.dir ≠ d then pushFeature d ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ sameSide else sameSide).map
          dualFeatureElem := by
      by_cases hd : p.dir = d
      · have hd' : (dualPen p).dir = d.flip := by simp [dualPen_dir, hd]
        simp only [hd, hd', ne_eq, not_true_eq_false, ↓reduceIte]
      · have hd' : (dualPen p).dir ≠ d.flip := by simpa [dualPen_dir, ne_eq, dir_flip_eq_iff] using hd
        simp only [hd, hd', ne_eq, not_false_eq_true, ↓reduceIte]
        have h1 : (⟨(dualPen p).range, ⟨i, i, Nat.le_refl _⟩⟩ : FeatureElem (OrderDual P)) =
            dualFeatureElem ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ := by simp [dualFeatureElem, dualPen_range]
        rw [h1]
        exact pushFeature_dual d ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ sameSide
    have hv :
        (if (dualPen p).dir = d.flip then
          pushFeature d.flip.flip ⟨(dualPen p).range, ⟨i, i, Nat.le_refl _⟩⟩ (second.map dualFeatureElem)
        else second.map dualFeatureElem) =
        (if p.dir = d then pushFeature d.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ second else second).map
          dualFeatureElem := by
      by_cases hd : p.dir = d
      · have hd' : (dualPen p).dir = d.flip := by simpa [dualPen_dir, dir_flip_eq_iff] using hd
        simp only [hd, hd', ↓reduceIte]
        have h1 : (⟨(dualPen p).range, ⟨i, i, Nat.le_refl _⟩⟩ : FeatureElem (OrderDual P)) =
            dualFeatureElem ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ := by simp [dualFeatureElem, dualPen_range]
        rw [h1]
        exact pushFeature_dual d.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ second
      · have hd' : ¬ ((dualPen p).dir = d.flip) := by simpa [dualPen_dir, dir_flip_eq_iff] using hd
        simp only [hd, hd', ↓reduceIte]
    have hcnt : ∀ v : List (FeatureElem P),
        recentFeatureTurn d.flip.flip (v.map dualFeatureElem) = recentFeatureTurn d.flip v :=
      fun v => recentFeatureTurn_dual d.flip v
    have heq_tip : decide (OrderDual.toDual p.start.pivot.extreme = OrderDual.toDual tip) =
        decide (p.start.pivot.extreme = tip) := rfl
    have hdir_ne : decide ((dualPen p).dir ≠ d.flip) = decide (p.dir ≠ d) :=
      decide_eq_decide.mpr (by simp only [dualPen_dir, ne_eq, dir_flip_eq_iff])
    set u0 := if p.dir ≠ d then pushFeature d ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ sameSide else sameSide
    rw [hu, hv, hcnt, hdir_ne, heq_tip]
    have hrev : (u0.map dualFeatureElem).reverse = u0.reverse.map dualFeatureElem :=
      (List.map_reverse).symm
    rw [hrev]
    cases u0.reverse with
    | nil =>
      cases kind with
      | noGap => exact ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _)
      | secondFractal => exact ite_congr rfl (fun _ => rfl) (fun _ => ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _))
    | cons m t =>
      cases t with
      | nil =>
        cases kind with
        | noGap => exact ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _)
        | secondFractal => exact ite_congr rfl (fun _ => rfl) (fun _ => ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _))
      | cons r _ =>
        have hsd : (if d.flip = Dir.up then decide ((dualFeatureElem m).range.strictDown (dualFeatureElem r).range)
            else decide ((dualFeatureElem m).range.strictUp (dualFeatureElem r).range)) =
            (if d = Dir.up then decide (m.range.strictDown r.range) else decide (m.range.strictUp r.range)) := by
          cases d with
          | up => simp [dualFeatureElem, Dir.flip, dualBar_strictUp]
          | down => simp [dualFeatureElem, Dir.flip, dualBar_strictDown]
        simp only [List.map_cons, hsd]
        cases kind with
        | noGap => exact ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _)
        | secondFractal => exact ite_congr rfl (fun _ => rfl) (fun _ => ite_congr rfl (fun _ => rfl) (fun _ => ih _ _ _ _ _))

private theorem segmentBreak_dual (cfg : SegRuleConfig) (d : Dir) (before after : List (Pen P)) :
    segmentBreak cfg d.flip (before.map dualPen) (after.map dualPen) =
      segmentBreak cfg d before after := by
  unfold segmentBreak
  rw [featureSeq_dual d before 0, stdFeatureSeq_dual d _ none, List.getLast?_map]
  cases (stdFeatureSeq d (featureSeq d before)).getLast? with
  | none => rfl
  | some l =>
    cases after with
    | nil => rfl
    | cons fp t1 =>
      cases t1 with
      | nil => rfl
      | cons sp t2 =>
        cases t2 with
        | nil => rfl
        | cons tp rest =>
          simp only [Option.map_some, List.map_cons, dualPen_dir, dualPen_range,
            ne_eq, dir_flip_eq_iff]
          have hov : decide (overlapsList (dualBar fp.range) [dualBar sp.range, dualBar tp.range]) =
              decide (overlapsList fp.range [sp.range, tp.range]) :=
            decide_eq_decide.mpr (by simpa using overlapsList_dualBar fp.range [sp.range, tp.range])
          rw [hov]
          refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
          have hltip :
              (if d.flip = .up then (dualFeatureElem l).range.hi else (dualFeatureElem l).range.lo) =
              OrderDual.toDual (if d = .up then l.range.hi else l.range.lo) := by
            cases d <;> rfl
          have htip : (dualPen fp).start.pivot.extreme = OrderDual.toDual fp.start.pivot.extreme :=
            dualLocalFractal_extreme fp.start.pivot
          have hbase : (dualPen fp).stop.pivot.extreme = OrderDual.toDual fp.stop.pivot.extreme :=
            dualLocalFractal_extreme fp.stop.pivot
          rw [hltip, htip, hbase, advances_dual]
          refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
          have hmode :
              (if hasFeatureGap (dualFeatureElem l)
                ⟨dualBar fp.range, ⟨(before.map dualPen).length, (before.map dualPen).length, Nat.le_refl _⟩⟩
               then SegTermKind.secondFractal else SegTermKind.noGap) =
              (if hasFeatureGap l ⟨fp.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩
               then SegTermKind.secondFractal else SegTermKind.noGap) := by
            have hgap :
                hasFeatureGap (dualFeatureElem l)
                  ⟨dualBar fp.range, ⟨(before.map dualPen).length, (before.map dualPen).length, Nat.le_refl _⟩⟩ ↔
                hasFeatureGap l ⟨fp.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩ := by
              simp only [hasFeatureGap, dualFeatureElem, dualBar_gapUp, or_comm]
            exact ite_congr (propext hgap) (fun _ => rfl) (fun _ => rfl)
          rw [hmode, List.length_map]
          have hm1 :
              [⟨dualBar fp.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩] =
              ([⟨fp.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩] : List (FeatureElem P)).map
                dualFeatureElem := rfl
          have hst : dualPen sp :: dualPen tp :: rest.map dualPen =
              (sp :: tp :: rest).map dualPen := rfl
          refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
          · rw [hm1, hst]
            exact observeBreakMain_dual d _ _ _ _ _ [] false false _
          · refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
            · have hs2 : (dualPen sp).stop.pivot.extreme = OrderDual.toDual sp.stop.pivot.extreme :=
                dualLocalFractal_extreme sp.stop.pivot
              have ht2 : (dualPen tp).stop.pivot.extreme = OrderDual.toDual tp.stop.pivot.extreme :=
                dualLocalFractal_extreme tp.stop.pivot
              rw [hs2, ht2, advances_dual, advances_dual]
            · rw [hm1, hst]
              exact observeBreak_dual d _ _ _ _ _ [] false false _

/-- 线段在序对偶下的像。 -/
def dualSegment (s : Segment P) : Segment (OrderDual P) :=
  ⟨s.firstPen, dualPen s.a, dualPen s.b, dualPen s.c, s.more.map dualPen,
    by simpa [dualPen_range] using (overlapsList_dualBar s.a.range [s.b.range, s.c.range]).mpr s.common,
    by simpa using s.evenTail,
    by
      have hcons : dualPen s.a :: dualPen s.b :: dualPen s.c :: s.more.map dualPen =
          (s.a :: s.b :: s.c :: s.more).map dualPen := rfl
      rw [hcons, List.isChain_map]
      exact s.chain.imp fun x y h => ⟨by simp [dualPen_dir, dir_flip_eq_iff, h.1],
        by simp [dualPen, dualRetainedFractal, h.2]⟩,
    by
      have hlast :
          ((dualPen s.c :: s.more.map dualPen).getLast (List.cons_ne_nil _ _)).stop.pivot.extreme =
          OrderDual.toDual ((s.c :: s.more).getLast (List.cons_ne_nil _ _)).stop.pivot.extreme := by
        rw [getLast_map_cons dualPen s.c s.more]
        exact dualLocalFractal_extreme _
      have hst : (dualPen s.a).start.pivot.extreme = OrderDual.toDual s.a.start.pivot.extreme :=
        dualLocalFractal_extreme s.a.start.pivot
      rw [dualPen_dir, hst, hlast, advances_dual]
      exact s.forward,
    s.endedBy⟩

theorem dualSegment_toSeg (s : Segment P) :
    (dualSegment s).toSeg = dualSeg s.toSeg := by
  unfold Segment.toSeg dualSeg dualSegment
  have hmapR : (dualPen s.b :: dualPen s.c :: s.more.map dualPen).map Pen.range =
      ((s.b :: s.c :: s.more).map Pen.range).map dualBar := by
    simp only [List.map_cons, List.map_map, dualPen_range]
    congr 1; congr 1
    exact List.map_congr_left (fun p _ => dualPen_range p)
  have hfold : ∀ (l : List (Pen P)) (acc : Span),
      (l.map dualPen).foldl (fun sp p => sp.join p.source) acc =
        l.foldl (fun sp p => sp.join p.source) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, dualPen_source]
      exact ih _
  have hsrc : (dualPen s.b :: dualPen s.c :: s.more.map dualPen).foldl
      (fun sp p => sp.join p.source) (dualPen s.a).source =
      (s.b :: s.c :: s.more).foldl (fun sp p => sp.join p.source) s.a.source := by
    have hcons : dualPen s.b :: dualPen s.c :: s.more.map dualPen =
        (s.b :: s.c :: s.more).map dualPen := rfl
    rw [hcons, dualPen_source]
    exact hfold _ _
  have hlast :
      ((dualPen s.c :: s.more.map dualPen).getLast (List.cons_ne_nil _ _)).stop.pivot.extreme =
      OrderDual.toDual ((s.c :: s.more).getLast (List.cons_ne_nil _ _)).stop.pivot.extreme := by
    rw [getLast_map_cons dualPen s.c s.more]
    exact dualLocalFractal_extreme _
  have hdir : (dualPen s.a).dir = s.a.dir.flip := dualPen_dir s.a
  have hrange : hullInterval (dualPen s.a).range ((dualPen s.b :: dualPen s.c :: s.more.map dualPen).map Pen.range) =
      dualBar (hullInterval s.a.range ((s.b :: s.c :: s.more).map Pen.range)) := by
    rw [dualPen_range, hmapR, dualBar_hullInterval]
  have hst : (dualPen s.a).start.pivot.extreme = OrderDual.toDual s.a.start.pivot.extreme :=
    dualLocalFractal_extreme s.a.start.pivot
  exact Seg.mk.injEq .. |>.mpr ⟨hdir, hrange, hsrc, hst, hlast⟩

private theorem segmentOfPens_dual (i : Nat) (reason : Option SegTermKind) (ps : List (Pen P)) :
    segmentOfPens i reason (ps.map dualPen) = (segmentOfPens i reason ps).map dualSegment := by
  match ps with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: more =>
    simp only [List.map_cons, segmentOfPens]
    have hcond :
        (overlapsList (dualPen a).range [(dualPen b).range, (dualPen c).range] ∧
          (more.map dualPen).length % 2 = 0 ∧
          (dualPen a :: dualPen b :: dualPen c :: more.map dualPen).IsChain
            (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
          advances (dualPen a).dir (dualPen a).start.pivot.extreme
            ((dualPen c :: more.map dualPen).getLast (by simp)).stop.pivot.extreme = true) ↔
        (overlapsList a.range [b.range, c.range] ∧ more.length % 2 = 0 ∧
          (a :: b :: c :: more).IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
          advances a.dir a.start.pivot.extreme
            ((c :: more).getLast (by simp)).stop.pivot.extreme = true) := by
      have h1 : overlapsList (dualPen a).range [(dualPen b).range, (dualPen c).range] ↔
          overlapsList a.range [b.range, c.range] := by
        simpa [dualPen_range] using overlapsList_dualBar a.range [b.range, c.range]
      have h2 : (more.map dualPen).length % 2 = 0 ↔ more.length % 2 = 0 := by simp
      have h3 : (dualPen a :: dualPen b :: dualPen c :: more.map dualPen).IsChain
            (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ↔
          (a :: b :: c :: more).IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) := by
        have hcons : dualPen a :: dualPen b :: dualPen c :: more.map dualPen =
            (a :: b :: c :: more).map dualPen := rfl
        rw [hcons, List.isChain_map]
        constructor
        · intro hc
          exact hc.imp fun x y h => ⟨by simpa [dualPen_dir, dir_flip_eq_iff] using h.1,
            dualLocalFractal_injective h.2⟩
        · intro hc
          exact hc.imp fun x y h => ⟨by simp [dualPen_dir, dir_flip_eq_iff, h.1],
            congrArg dualLocalFractal h.2⟩
      have h4 : advances (dualPen a).dir (dualPen a).start.pivot.extreme
            ((dualPen c :: more.map dualPen).getLast (List.cons_ne_nil _ _)).stop.pivot.extreme =
          advances a.dir a.start.pivot.extreme ((c :: more).getLast (List.cons_ne_nil _ _)).stop.pivot.extreme := by
        rw [getLast_map_cons dualPen c more, dualPen_dir]
        have hst : (dualPen a).start.pivot.extreme = OrderDual.toDual a.start.pivot.extreme :=
          dualLocalFractal_extreme a.start.pivot
        have hend : (dualPen ((c :: more).getLast (List.cons_ne_nil _ _))).stop.pivot.extreme =
            OrderDual.toDual ((c :: more).getLast (List.cons_ne_nil _ _)).stop.pivot.extreme :=
          dualLocalFractal_extreme _
        rw [hst, hend, advances_dual]
      rw [h1, h2, h3, h4]
    by_cases h : overlapsList a.range [b.range, c.range] ∧ more.length % 2 = 0 ∧
        (a :: b :: c :: more).IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
        advances a.dir a.start.pivot.extreme ((c :: more).getLast (List.cons_ne_nil _ _)).stop.pivot.extreme = true
    · rw [dite_eq_left (hcond.mpr h), dite_eq_left h]; rfl
    · rw [dite_eq_right (fun hc => h (hcond.mp hc)), dite_eq_right h]; rfl

private theorem isExtremeVertex_dual (d : Dir) (chunk : List (Pen P)) :
    isExtremeVertex d.flip (chunk.map dualPen) = isExtremeVertex d chunk := by
  unfold isExtremeVertex
  rw [← List.map_reverse]
  cases chunk.reverse with
  | nil => rfl
  | cons p prior =>
    simp only [List.map_cons, List.all_map]
    congr 1
    funext q
    simp only [Function.comp_apply, dualPen_dir, ne_eq, dir_flip_eq_iff]
    have hq : (dualPen q).stop.pivot.extreme = OrderDual.toDual q.stop.pivot.extreme :=
      dualLocalFractal_extreme q.stop.pivot
    have hp : (dualPen p).stop.pivot.extreme = OrderDual.toDual p.stop.pivot.extreme :=
      dualLocalFractal_extreme p.stop.pivot
    rw [hq, hp, advances_dual]

private theorem splicePen?_dual (fp p : Pen P) :
    splicePen? (dualPen fp) (dualPen p) = (splicePen? fp p).map dualPen := by
  unfold splicePen?
  have hk1 : (dualPen fp).start.pivot.kind = flipKind fp.start.pivot.kind := rfl
  have hk2 : (dualPen p).stop.pivot.kind = flipKind p.stop.pivot.kind := rfl
  have hf1 : (dualPen fp).start.pivot.first = fp.start.pivot.first := rfl
  have hf2 : (dualPen p).stop.pivot.first = p.stop.pivot.first := rfl
  have hkind : flipKind fp.start.pivot.kind ≠ flipKind p.stop.pivot.kind ↔
      fp.start.pivot.kind ≠ p.stop.pivot.kind := by
    cases fp.start.pivot.kind <;> cases p.stop.pivot.kind <;> simp [flipKind]
  by_cases h : fp.start.pivot.kind ≠ p.stop.pivot.kind ∧
      fp.start.pivot.first + 3 ≤ p.stop.pivot.first
  · have h' : (dualPen fp).start.pivot.kind ≠ (dualPen p).stop.pivot.kind ∧
        (dualPen fp).start.pivot.first + 3 ≤ (dualPen p).stop.pivot.first := by
      simpa [hk1, hk2, hf1, hf2, hkind] using h
    rw [dite_eq_left h', dite_eq_left h]; rfl
  · have h' : ¬ ((dualPen fp).start.pivot.kind ≠ (dualPen p).stop.pivot.kind ∧
        (dualPen fp).start.pivot.first + 3 ≤ (dualPen p).stop.pivot.first) := by
      simpa [hk1, hk2, hf1, hf2, hkind] using h
    rw [dite_eq_right h', dite_eq_right h]; rfl

private theorem markFirstAbsorb_dual (d : Dir) (tip base L : P) (i last : Nat) (ps : List (Pen P)) :
    markFirstAbsorb d.flip (OrderDual.toDual tip) (OrderDual.toDual base) (OrderDual.toDual L)
      i last (ps.map dualPen) =
    markFirstAbsorb d tip base L i last ps := by
  induction ps generalizing L i last with
  | nil => rfl
  | cons p ps ih =>
    unfold markFirstAbsorb
    have hst : (dualPen p).start.pivot.extreme = OrderDual.toDual p.start.pivot.extreme :=
      dualLocalFractal_extreme p.start.pivot
    have hend : (dualPen p).stop.pivot.extreme = OrderDual.toDual p.stop.pivot.extreme :=
      dualLocalFractal_extreme p.stop.pivot
    have hadv1 : advances d.flip (OrderDual.toDual L) (OrderDual.toDual p.stop.pivot.extreme) =
        advances d L p.stop.pivot.extreme := advances_dual d L _
    have hadv2 : advances d.flip.flip (OrderDual.toDual L) (OrderDual.toDual p.stop.pivot.extreme) =
        advances d.flip L p.stop.pivot.extreme := advances_dual d.flip L _
    have hadv3 : advances d.flip.flip (OrderDual.toDual base) (OrderDual.toDual p.stop.pivot.extreme) =
        advances d.flip base p.stop.pivot.extreme := advances_dual d.flip base _
    simp only [List.map_cons, hst, hend, hadv1, hadv2, hadv3]
    by_cases hdir : p.dir = d
    · have hdir' : (dualPen p).dir = d.flip := by simp [dualPen_dir, hdir]
      simp only [hdir, hdir', ne_eq, not_true_eq_false, ↓reduceIte]
      exact ih L (i + 1) last
    · have hdir' : (dualPen p).dir ≠ d.flip := by simpa [dualPen_dir, ne_eq, dir_flip_eq_iff] using hdir
      simp only [hdir, hdir', ne_eq, not_false_eq_true, ↓reduceIte]
      have h1 : OrderDual.toDual p.start.pivot.extreme ≠ OrderDual.toDual tip ↔ p.start.pivot.extreme ≠ tip :=
        ⟨fun h he => h (congrArg OrderDual.toDual he), fun h he => h (OrderDual.toDual.injective he)⟩
      have h2 : OrderDual.toDual p.start.pivot.extreme = OrderDual.toDual tip ↔ p.start.pivot.extreme = tip :=
        ⟨fun h => OrderDual.toDual.injective h, fun h => congrArg OrderDual.toDual h⟩
      have h3 : OrderDual.toDual p.stop.pivot.extreme = OrderDual.toDual L ↔ p.stop.pivot.extreme = L :=
        ⟨fun h => OrderDual.toDual.injective h, fun h => congrArg OrderDual.toDual h⟩
      have hstop_iff :
          ((OrderDual.toDual p.start.pivot.extreme ≠ OrderDual.toDual tip ∧
              advances d.flip L p.stop.pivot.extreme = true) ∨
            (OrderDual.toDual p.start.pivot.extreme = OrderDual.toDual tip ∧
              advances d.flip base p.stop.pivot.extreme = true)) ↔
          ((p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme = true) ∨
            (p.start.pivot.extreme = tip ∧ advances d.flip base p.stop.pivot.extreme = true)) := by
        simp only [h1, h2]
      have hupd_iff :
          (advances d L p.stop.pivot.extreme = true ∨
            OrderDual.toDual p.stop.pivot.extreme = OrderDual.toDual L) ↔
          (advances d L p.stop.pivot.extreme = true ∨ p.stop.pivot.extreme = L) := by
        simp only [h3]
      refine ite_congr (propext hstop_iff) (fun _ => rfl) (fun _ => ?_)
      exact ite_congr (propext hupd_iff) (fun _ => ih p.stop.pivot.extreme (i + 1) i) (fun _ => ih L (i + 1) last)

private theorem editConfirmOnce_dual (j : Nat) (ps : List (Pen P)) :
    editConfirmOnce j (ps.map dualPen) =
      let r := editConfirmOnce j ps
      (r.1.map dualPen, r.2) := by
  induction j generalizing ps with
  | zero =>
    cases ps with
    | nil => rfl
    | cons a as =>
      cases as with
      | nil => rfl
      | cons m t =>
        cases t with
        | nil => rfl
        | cons b rest =>
          unfold editConfirmOnce
          simp only [List.map_cons, dualPen_range, dualBar_contains]
          split
          · rw [splicePen?_dual a b]
            cases splicePen? a b <;> rfl
          · rfl
  | succ j ih =>
    cases ps with
    | nil => rfl
    | cons a as =>
      simp only [List.map_cons, editConfirmOnce, ih as]

private theorem atTimeMain_dual (ps : List (Pen P)) :
    atTimeMain (ps.map dualPen) =
      (atTimeMain ps).map (fun t => (t.1, t.2.1, t.2.2.1, dualPen t.2.2.2.1, t.2.2.2.2)) := by
  cases ps with
  | nil => rfl
  | cons a rest =>
    unfold atTimeMain
    have hlen : (dualPen a :: rest.map dualPen).length = (a :: rest).length := by simp
    simp only [List.map_cons, hlen, dualPen_dir]
    have hfind : ∀ (l : List Nat) (g1 : Nat → Option (Nat × SegTermKind × Nat × Pen (OrderDual P) × Nat))
        (g2 : Nat → Option (Nat × SegTermKind × Nat × Pen P × Nat)),
        (∀ n, g1 n = (g2 n).map (fun t => (t.1, t.2.1, t.2.2.1, dualPen t.2.2.2.1, t.2.2.2.2))) →
        l.findSome? g1 = (l.findSome? g2).map (fun t => (t.1, t.2.1, t.2.2.1, dualPen t.2.2.2.1, t.2.2.2.2)) := by
      intro l g1 g2 hg
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.findSome?_cons, hg x]
        cases g2 x <;> simp [ih]
    apply hfind
    intro n
    have hcons : dualPen a :: rest.map dualPen = (a :: rest).map dualPen := rfl
    rw [hcons, ← List.map_take, ← List.map_drop, segmentBreak_dual]
    cases segmentBreak .main a.dir ((a :: rest).take n) ((a :: rest).drop n) with
    | none => rfl
    | some r =>
      dsimp only
      rw [segmentOfPens_dual]
      cases segmentOfPens 0 (some r) ((a :: rest).take n) with
      | none => rfl
      | some s =>
        cases hdrop : (a :: rest).drop n with
        | nil => rfl
        | cons fp rs =>
          simp only [Option.map_some, List.map_cons, List.length_map]
          by_cases hr : r = SegTermKind.noGap
          · have hst : (dualPen fp).start.pivot.extreme = OrderDual.toDual fp.start.pivot.extreme :=
              dualLocalFractal_extreme fp.start.pivot
            have hend : (dualPen fp).stop.pivot.extreme = OrderDual.toDual fp.stop.pivot.extreme :=
              dualLocalFractal_extreme fp.stop.pivot
            simp only [hr, ↓reduceIte, ← List.map_take, hst, hend, markFirstAbsorb_dual]
            set j := markFirstAbsorb a.dir fp.start.pivot.extreme fp.stop.pivot.extreme
              fp.stop.pivot.extreme 1 0 (rs.take rs.length)
            by_cases hj : j = 0
            · simp [hj]
            · simp only [hj, ↓reduceIte]
              have hget : (dualPen fp :: rs.map dualPen)[j]? = ((fp :: rs)[j]?).map dualPen := by
                have hc : dualPen fp :: rs.map dualPen = (fp :: rs).map dualPen := rfl
                rw [hc, List.getElem?_map]
              rw [hget]
              cases (fp :: rs)[j]? with
              | none => rfl
              | some p =>
                simp only [Option.map_some, splicePen?_dual]
                cases splicePen? fp p <;> rfl
          · simp [hr]

private theorem nextSegment_dual (cfg : SegRuleConfig) (i : Nat) (pens : List (Pen P)) :
    nextSegment cfg i (pens.map dualPen) = (nextSegment cfg i pens).map dualSegment := by
  cases pens with
  | nil => rfl
  | cons p ps =>
    unfold nextSegment
    have hlen : (dualPen p :: ps.map dualPen).length = (p :: ps).length := by simp
    simp only [List.map_cons, hlen, dualPen_dir]
    have hor : ∀ (a1 b1 : Option (Segment (OrderDual P))) (a2 b2 : Option (Segment P)),
        a1 = a2.map dualSegment → b1 = b2.map dualSegment →
        a1.orElse (fun _ => b1) = (a2.orElse (fun _ => b2)).map dualSegment := by
      intro a1 b1 a2 b2 ha hb
      rw [ha, hb]; cases a2 <;> rfl
    apply hor
    · have hcons : dualPen p :: ps.map dualPen = (p :: ps).map dualPen := rfl
      rw [hcons]
      by_cases hcfg : cfg = SegRuleConfig.main
      · simp only [hcfg, ↓reduceIte]
        rw [inits_map dualPen (p :: ps),
          findSome?_map_comm _ _ atTimeMain atTimeMain _ (fun l => atTimeMain_dual l)]
        cases (p :: ps).inits.findSome? atTimeMain with
        | none => rfl
        | some t =>
          rcases t with ⟨n, r, k, hd, ex⟩
          simp only [Option.map_some, ← List.map_take, segmentOfPens_dual]
      · simp only [hcfg, ↓reduceIte]
        have hfind : ∀ (l : List Nat) (g1 : Nat → Option (Segment (OrderDual P))) (g2 : Nat → Option (Segment P)),
            (∀ n, g1 n = (g2 n).map dualSegment) →
            l.findSome? g1 = (l.findSome? g2).map dualSegment := by
          intro l g1 g2 hg
          induction l with
          | nil => rfl
          | cons x xs ih => simp only [List.findSome?_cons, hg x]; cases g2 x <;> simp [ih]
        apply hfind
        intro n
        simp only [← List.map_take, ← List.map_drop, isExtremeVertex_dual, segmentBreak_dual]
        by_cases hc : (cfg.pivot = .extremeVertex && !isExtremeVertex p.dir ((p :: ps).take n)) = true
        · simp only [hc, ↓reduceIte, Option.map_none]
        · have hcf : (cfg.pivot = .extremeVertex && !isExtremeVertex p.dir ((p :: ps).take n)) = false :=
            Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          cases segmentBreak cfg p.dir ((p :: ps).take n) ((p :: ps).drop n) with
          | none => rfl
          | some r => exact segmentOfPens_dual i (some r) ((p :: ps).take n)
    · have hcons : dualPen p :: ps.map dualPen = (p :: ps).map dualPen := rfl
      rw [hcons]
      have hfind : ∀ (l : List Nat) (g1 : Nat → Option (Segment (OrderDual P))) (g2 : Nat → Option (Segment P)),
          (∀ n, g1 n = (g2 n).map dualSegment) →
          l.findSome? g1 = (l.findSome? g2).map dualSegment := by
        intro l g1 g2 hg
        induction l with
        | nil => rfl
        | cons x xs ih => simp only [List.findSome?_cons, hg x]; cases g2 x <;> simp [ih]
      apply hfind
      intro n
      rw [← List.map_take, segmentOfPens_dual]

private theorem segmentTrace_walk_dual (rule : SegRuleConfig) (i : Nat) (rest : List (Pen P))
    (fuel : Nat) :
    segmentTrace.walk rule i (rest.map dualPen) fuel =
      (segmentTrace.walk rule i rest fuel).map dualSegment := by
  induction fuel generalizing i rest with
  | zero => rfl
  | succ fuel ih =>
    unfold segmentTrace.walk
    rw [nextSegment_dual rule i rest]
    cases nextSegment rule i rest with
    | none => rfl
    | some s =>
      have hlen : (dualSegment s).more.length = s.more.length := List.length_map _
      have hend : (dualSegment s).endedBy = s.endedBy := rfl
      simp only [Option.map_some, hlen, hend, ← List.map_drop]
      split
      · simp only [List.map_cons, ih]
      · rfl

private theorem segmentTrace_walkMain_dual (orig : List (Pen P)) (pos : Nat → Nat)
    (rest : List (Pen P)) (fuel : Nat) :
    segmentTrace.walkMain (orig.map dualPen) pos (rest.map dualPen) fuel =
      (segmentTrace.walkMain orig pos rest fuel).map dualSegment := by
  induction fuel generalizing pos rest with
  | zero => rfl
  | succ fuel ih =>
    unfold segmentTrace.walkMain
    rw [inits_map dualPen rest,
      findSome?_map_comm _ _ atTimeMain atTimeMain _ (fun l => atTimeMain_dual l)]
    cases rest.inits.findSome? atTimeMain with
    | none =>
      simp only [Option.map_none, List.length_map]
      split
      · rename_i h1
        split
        · rfl
        · rename_i n h2
          have heq : (none : Option Nat) = some n := by
            rw [← h1, ← h2]
            congr 1; funext m
            rw [← List.map_take, segmentOfPens_dual]
            cases segmentOfPens 0 none (rest.take m) <;> rfl
          cases heq
      · rename_i n1 h1
        simp only [← List.map_drop, ← List.map_take, segmentOfPens_dual]
        cases hs : segmentOfPens (pos 0) none ((orig.drop (pos 0)).take (pos n1 - pos 0)) with
        | none =>
          simp only [Option.map_none]
          split
          · rfl
          · rename_i n2 h2
            have heq : some n1 = some n2 := by
              rw [← h1, ← h2]
              congr 1; funext m
              rw [← List.map_take, segmentOfPens_dual]
              cases segmentOfPens 0 none (rest.take m) <;> rfl
            cases heq
            simp [hs]
        | some s =>
          simp only [Option.map_some]
          split
          · rename_i h2
            have heq : some n1 = (none : Option Nat) := by
              refine h1.symm.trans (Eq.trans ?_ h2)
              congr 1; funext m
              rw [← List.map_take, segmentOfPens_dual]
              cases segmentOfPens 0 none (rest.take m) <;> rfl
            cases heq
          · rename_i n2 h2
            have heq : some n1 = some n2 := by
              rw [← h1, ← h2]
              congr 1; funext m
              rw [← List.map_take, segmentOfPens_dual]
              cases segmentOfPens 0 none (rest.take m) <;> rfl
            cases heq
            simp [hs]
    | some t =>
      rcases t with ⟨n, r, k, head, extra⟩
      simp only [Option.map_some, ← List.map_drop, ← List.map_take]
      have htail : dualPen head :: ((rest.drop (n + 1)).drop extra).map dualPen =
          (head :: (rest.drop (n + 1)).drop extra).map dualPen := rfl
      rw [htail]
      have hed :
          (if r = .noGap then editConfirmOnce (k - extra) ((head :: (rest.drop (n + 1)).drop extra).map dualPen)
           else ((head :: (rest.drop (n + 1)).drop extra).map dualPen, 0)) =
          let p := if r = .noGap then editConfirmOnce (k - extra) (head :: (rest.drop (n + 1)).drop extra)
                   else (head :: (rest.drop (n + 1)).drop extra, 0)
          (p.1.map dualPen, p.2) := by
        split
        · exact editConfirmOnce_dual _ _
        · rfl
      rw [hed]
      set p := if r = .noGap then editConfirmOnce (k - extra) (head :: (rest.drop (n + 1)).drop extra)
               else (head :: (rest.drop (n + 1)).drop extra, 0)
      rw [ih _ p.1, segmentOfPens_dual]
      cases segmentOfPens (pos 0) (some r) ((orig.drop (pos 0)).take (pos n - pos 0)) <;> rfl

/-- 线段追踪 `segmentTrace` 在序对偶下严格等变。 -/
theorem segmentTrace_dual (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat) :
    segmentTrace cfg (pens.map dualPen) start = (segmentTrace cfg pens start).map dualSegment := by
  unfold segmentTrace
  simp only [← List.map_drop, List.length_map]
  split
  · exact segmentTrace_walkMain_dual pens (start + ·) (pens.drop start) (pens.drop start).length
  · exact segmentTrace_walk_dual cfg start (pens.drop start) (pens.drop start).length

private theorem parseSegments_go_dual (d : Dir) (ss : List (Seg P)) :
    (parseSegments.go d.flip (ss.map dualSeg)).1 = dualAltSeq (parseSegments.go d ss).1 := by
  induction ss generalizing d with
  | nil => rfl
  | cons x xs ih =>
    unfold parseSegments.go
    have hrec := ih d.flip
    apply altSeq_eq
    change ({ dualSeg x with dir := d.flip } :: (parseSegments.go d.flip.flip (xs.map dualSeg)).1.items) =
      ({ x with dir := d } :: (parseSegments.go d.flip xs).1.items).map dualSeg
    rw [hrec]
    rfl

/-- 线段解析 `parseSegments` 在序对偶下严格等变。 -/
theorem parseSegments_dual (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat) :
    parseSegments cfg (pens.map dualPen) start = dualAltSeq (parseSegments cfg pens start) := by
  unfold parseSegments
  rw [segmentTrace_dual cfg pens start, List.map_map]
  have hcomp : Segment.toSeg (P := OrderDual P) ∘ dualSegment = dualSeg ∘ Segment.toSeg (P := P) := by
    funext s; exact dualSegment_toSeg s
  rw [hcomp, ← List.map_map]
  cases h : (segmentTrace cfg pens start).map Segment.toSeg with
  | nil => rfl
  | cons s ss =>
    simp only [List.map_cons]
    exact parseSegments_go_dual s.dir (s :: ss)

/-- **K2 基底主定理（端到端序对偶）**：
对任意初始包含策略、笔规则、起笔下标与线段规则配置，翻转初始包含方向并对原始 K 线列逐根取 `dualBar` 后，
经 `segmentBase`（包含处理 → 分型 → 笔 → 线段）所得交替段列等于原段列经 `dualAltSeq` 取对偶
（方向逐段翻转，每段原始 K 线跨度 `source` 逐位不变）。 -/
theorem segmentBase_dual (policy : InitIncludePolicy) (r : PenRule) (start : Nat)
    (cfg : SegRuleConfig) (xs : List (Bar P)) :
    ((segmentBase ⟨policy.initial.flip⟩ r start cfg).build (xs.map dualBar)).seq =
      dualAltSeq (((segmentBase policy r start cfg).build xs).seq) := by
  unfold segmentBase
  dsimp only
  rw [inv2_parsePens_klineNormalize_dual policy r xs .preferEarlier]
  exact parseSegments_dual cfg _ start

/-- **端点序型相同推公共线段基底小模型（K4 基底支撑）**：
若两张 K 线表 `xs : List (Bar P)` 与 `ys : List (Bar Q)` 端点序型相同（`SameOrderType xs ys`），
则存在公共 `Fin m` 交替段列 `cs` 与两个严格保序嵌入 `f, g`，使得两张表经 `segmentBase` 的输出
分别是 `cs.mapEmb f` 与 `cs.mapEmb g`。 -/
theorem segmentBase_sameOrderType (policy : InitIncludePolicy) (r : PenRule) (start : Nat)
    (cfg : SegRuleConfig) {xs : List (Bar P)} {ys : List (Bar Q)}
    (h : SameOrderType xs ys) :
    ∃ (m : Nat) (cs : AltSeq (Fin m)) (f : OrderEmb (Fin m) P) (g : OrderEmb (Fin m) Q),
      ((segmentBase policy r start cfg).build xs).seq = cs.mapEmb f ∧
      ((segmentBase policy r start cfg).build ys).seq = cs.mapEmb g := by
  obtain ⟨m, _, bars, ⟨f, rfl⟩, ⟨g, rfl⟩⟩ := common_bar_model.mp h
  refine ⟨m, ((segmentBase policy r start cfg).build bars).seq, f, g, ?_, ?_⟩
  · exact segmentBase_mapEmb f policy r start cfg bars
  · exact segmentBase_mapEmb g policy r start cfg bars

end

end ChanLab.Base
