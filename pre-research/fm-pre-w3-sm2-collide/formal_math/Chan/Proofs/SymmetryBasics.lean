module

public import Chan.Defs.Path.Symmetry
public import Chan.Defs.Order.IntervalAlg
public import Chan.Proofs.InterfaceLaws
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod

/-!
# 对偶、换价与区间表小模型

本模块给出 `Chan.Defs.Path.dualBar`、`Chan.Defs.Path.OrderEmb`、`Chan.Defs.Path.mapBarEmb`
与 `Chan.Defs.Path.SmallModel.compress` 的基本性质，定义恒等换价、换价复合、对偶换价、
二次对偶嵌入、嵌入诱导的单调预处理器、区间表端点序型等价 `SameOrderType`、
小表像谓词 `BarImage` 与存在更低价格谓词 `HasBelow`，并证明对应的对偶定理、换价定理、
端点序型性质、压缩保序型定理、公共小表模型定理、自然性不变定理、小模型归约定理
与不自然性质见证。
-/

namespace Chan.Proofs.SymmetryBasics

open Chan.Defs.Order Chan.Defs.Path

universe u v w

variable {P : Type u} {Q : Type v} {R : Type w} [LinearOrder P] [LinearOrder Q] [LinearOrder R]

@[expose] public section

/-! ## 辅助定义 -/

/-- 恒等换价。 -/
def embId : OrderEmb P P := ⟨fun x => x, fun _ _ => Iff.rfl⟩

/-- 换价的复合。 -/
def embComp (g : OrderEmb Q R) (f : OrderEmb P Q) : OrderEmb P R :=
  ⟨fun x => g.apply (f.apply x), fun a b => (g.le_iff _ _).trans (f.le_iff a b)⟩

/-- 换价在两侧同时取对偶。 -/
def embDual (f : OrderEmb P Q) : OrderEmb (OrderDual P) (OrderDual Q) :=
  ⟨fun x => OrderDual.toDual (f.apply (OrderDual.ofDual x)),
    fun a b => f.le_iff (OrderDual.ofDual b) (OrderDual.ofDual a)⟩

/-- 两次对偶回到原序。 -/
def embUndual : OrderEmb (OrderDual (OrderDual P)) P :=
  ⟨fun x => OrderDual.ofDual (OrderDual.ofDual x), fun _ _ => Iff.rfl⟩

/-- 严格保序嵌入是一个单调预处理映射。 -/
def embQuantizer (f : OrderEmb P Q) : Quantizer P Q :=
  ⟨f.apply, fun h => (f.le_iff _ _).2 h⟩

/-- 两张区间表的端点序型相同：等长，且任取两个下标，四种端点比较的结果逐一相同。
两张表的价格类型可以在不同的宇宙层。 -/
def SameOrderType {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    (xs : List (Bar S)) (ys : List (Bar T)) : Prop :=
  xs.length = ys.length ∧
    ∀ (i j : Nat) (x x' : Bar S) (y y' : Bar T),
      xs[i]? = some x → xs[j]? = some x' → ys[i]? = some y → ys[j]? = some y' →
        (x.lo ≤ x'.lo ↔ y.lo ≤ y'.lo) ∧ (x.lo ≤ x'.hi ↔ y.lo ≤ y'.hi) ∧
        (x.hi ≤ x'.lo ↔ y.hi ≤ y'.lo) ∧ (x.hi ≤ x'.hi ↔ y.hi ≤ y'.hi)

/-- 小表经一个严格保序嵌入逐项取像得到原表。 -/
def BarImage {m : Nat} (cs : List (Bar (Fin m))) (xs : List (Bar P)) : Prop :=
  ∃ f : OrderEmb (Fin m) P, cs.map (mapBarEmb f) = xs

/-- 域中存在一个价格严格低于表中每个低点。它对严格保序嵌入不自然。 -/
abbrev HasBelow (xs : List (Bar P)) : Prop :=
  ∃ p : P, ∀ b ∈ xs, p < b.lo

end

public section

/-! ## 对偶 -/

/-- `dualBar` 是单射。 -/
theorem dualBar_injective : Function.Injective (dualBar (P := P)) := by
  intro a b h
  exact Chan.Proofs.InterfaceLaws.bar_ext
    (congrArg (fun x : Bar (OrderDual P) => OrderDual.ofDual x.hi) h)
    (congrArg (fun x : Bar (OrderDual P) => OrderDual.ofDual x.lo) h)

/-- 对任意区间 `b`，两次取 `dualBar` 再经 `embUndual` 换价后等于 `b`。 -/
theorem dualBar_dualBar (b : Bar P) : mapBarEmb embUndual (dualBar (dualBar b)) = b := by
  cases b
  rfl

/-- `dualBar a` 包含 `dualBar b` 等价于 `a` 包含 `b`。 -/
theorem dualBar_contains (a b : Bar P) :
    (dualBar a).contains (dualBar b) ↔ a.contains b := by
  simp only [Bar.contains, dualBar, OrderDual.toDual_le_toDual]
  exact and_comm

/-- `dualBar a` 与 `dualBar b` 满足 `gapUp` 等价于 `a` 与 `b` 满足 `gapDown`。 -/
theorem dualBar_gapUp (a b : Bar P) : gapUp (dualBar a) (dualBar b) ↔ gapDown a b :=
  OrderDual.toDual_lt_toDual

/-- `dualBar a` 与 `dualBar b` 满足 `gapDown` 等价于 `a` 与 `b` 满足 `gapUp`。 -/
theorem dualBar_gapDown (a b : Bar P) : gapDown (dualBar a) (dualBar b) ↔ gapUp a b :=
  OrderDual.toDual_lt_toDual

/-- `dualBar a` 与 `dualBar b` 满足 `strictUp` 等价于 `a` 与 `b` 满足 `strictDown`。 -/
theorem dualBar_strictUp (a b : Bar P) :
    (dualBar a).strictUp (dualBar b) ↔ a.strictDown b := by
  simp only [Bar.strictUp, Bar.strictDown, dualBar, OrderDual.toDual_lt_toDual]
  exact and_comm

/-- `dualBar a` 与 `dualBar b` 满足 `strictDown` 等价于 `a` 与 `b` 满足 `strictUp`。 -/
theorem dualBar_strictDown (a b : Bar P) :
    (dualBar a).strictDown (dualBar b) ↔ a.strictUp b := by
  simp only [Bar.strictUp, Bar.strictDown, dualBar, OrderDual.toDual_lt_toDual]
  exact and_comm

/-! ## 换价 -/

/-- 对任意严格保序嵌入 `f`，底层映射 `f.apply` 是单射。 -/
theorem emb_injective (f : OrderEmb P Q) : Function.Injective f.apply := by
  intro a b h
  exact le_antisymm ((f.le_iff a b).1 (le_of_eq h)) ((f.le_iff b a).1 (le_of_eq h.symm))

/-- 对任意严格保序嵌入 `f`，底层映射 `f.apply` 严格单调递增。 -/
theorem emb_strictMono (f : OrderEmb P Q) : StrictMono f.apply := by
  intro a b h
  exact (Chan.Proofs.InterfaceLaws.emb_lt_iff f a b).2 h

/-- 对任意严格保序嵌入 `f`，区间映射 `mapBarEmb f` 是单射。 -/
theorem mapBarEmb_injective (f : OrderEmb P Q) : Function.Injective (mapBarEmb f) := by
  intro a b h
  exact Chan.Proofs.InterfaceLaws.bar_ext
    (emb_injective f (congrArg Bar.lo h))
    (emb_injective f (congrArg Bar.hi h))

/-- 对任意区间 `b`，经恒等换价 `embId` 映射后等于 `b`。 -/
theorem mapBarEmb_id (b : Bar P) : mapBarEmb embId b = b := by
  cases b
  rfl

/-- 对任意区间 `b`，经复合换价 `embComp g f` 映射等于先经 `f` 再经 `g` 映射。 -/
theorem mapBarEmb_comp (g : OrderEmb Q R) (f : OrderEmb P Q) (b : Bar P) :
    mapBarEmb (embComp g f) b = mapBarEmb g (mapBarEmb f b) := rfl

/-- 对任意严格保序嵌入 `f` 与区间 `b`，先 `mapBarEmb f` 再 `dualBar` 等于先 `dualBar` 再 `mapBarEmb (embDual f)`。 -/
theorem mapBarEmb_dualBar (f : OrderEmb P Q) (b : Bar P) :
    dualBar (mapBarEmb f b) = mapBarEmb (embDual f) (dualBar b) := rfl

/-- 对任意严格保序嵌入 `f` 与区间 `b`，`mapBarEmb f b` 等于 `(embQuantizer f).mapBar b`。 -/
theorem mapBarEmb_eq_mapBar (f : OrderEmb P Q) (b : Bar P) :
    mapBarEmb f b = (embQuantizer f).mapBar b := rfl

/-- `mapBarEmb f a` 包含 `mapBarEmb f b` 等价于 `a` 包含 `b`。 -/
theorem mapBarEmb_contains (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).contains (mapBarEmb f b) ↔ a.contains b := by
  simp only [Bar.contains, mapBarEmb, f.le_iff]

/-- `mapBarEmb f a` 与 `mapBarEmb f b` 满足 `gapUp` 等价于 `a` 与 `b` 满足 `gapUp`。 -/
theorem mapBarEmb_gapUp (f : OrderEmb P Q) (a b : Bar P) :
    gapUp (mapBarEmb f a) (mapBarEmb f b) ↔ gapUp a b :=
  Chan.Proofs.InterfaceLaws.emb_lt_iff f a.hi b.lo

/-- `mapBarEmb f a` 与 `mapBarEmb f b` 满足 `gapDown` 等价于 `a` 与 `b` 满足 `gapDown`。 -/
theorem mapBarEmb_gapDown (f : OrderEmb P Q) (a b : Bar P) :
    gapDown (mapBarEmb f a) (mapBarEmb f b) ↔ gapDown a b :=
  Chan.Proofs.InterfaceLaws.emb_lt_iff f b.hi a.lo

/-- `mapBarEmb f a` 与 `mapBarEmb f b` 满足 `strictUp` 等价于 `a` 与 `b` 满足 `strictUp`。 -/
theorem mapBarEmb_strictUp (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictUp (mapBarEmb f b) ↔ a.strictUp b := by
  simp only [Bar.strictUp, mapBarEmb, Chan.Proofs.InterfaceLaws.emb_lt_iff]

/-- `mapBarEmb f a` 与 `mapBarEmb f b` 满足 `strictDown` 等价于 `a` 与 `b` 满足 `strictDown`。 -/
theorem mapBarEmb_strictDown (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictDown (mapBarEmb f b) ↔ a.strictDown b := by
  simp only [Bar.strictDown, Bar.strictUp, mapBarEmb, Chan.Proofs.InterfaceLaws.emb_lt_iff]

/-- `mapBarEmb f a` 与 `f.apply p` 满足 `strictAbove` 等价于 `a` 与 `p` 满足 `strictAbove`。 -/
theorem mapBarEmb_strictAbove (f : OrderEmb P Q) (a : Bar P) (p : P) :
    strictAbove (mapBarEmb f a) (f.apply p) ↔ strictAbove a p :=
  Chan.Proofs.InterfaceLaws.emb_lt_iff f p a.lo

/-- `mapBarEmb f a` 与 `f.apply p` 满足 `strictBelow` 等价于 `a` 与 `p` 满足 `strictBelow`。 -/
theorem mapBarEmb_strictBelow (f : OrderEmb P Q) (a : Bar P) (p : P) :
    strictBelow (mapBarEmb f a) (f.apply p) ↔ strictBelow a p :=
  Chan.Proofs.InterfaceLaws.emb_lt_iff f a.hi p

/-! ## 端点序型与压缩 -/

/-- 任意区间表 `xs` 与自身满足 `SameOrderType`。 -/
theorem sameOrderType_refl {S : Type v} [LinearOrder S] (xs : List (Bar S)) :
    SameOrderType xs xs := by
  refine ⟨rfl, ?_⟩
  intro i j x x' y y' hx hx' hy hy'
  rw [hx] at hy
  rw [hx'] at hy'
  cases hy
  cases hy'
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- 若 `SameOrderType xs ys`，则 `SameOrderType ys xs`。 -/
theorem sameOrderType_symm {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {xs : List (Bar S)} {ys : List (Bar T)} (h : SameOrderType xs ys) :
    SameOrderType ys xs := by
  refine ⟨h.1.symm, ?_⟩
  intro i j y y' x x' hy hy' hx hx'
  obtain ⟨h1, h2, h3, h4⟩ := h.2 i j x x' y y' hx hx' hy hy'
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩

/-- 若 `SameOrderType xs ys` 且 `SameOrderType ys zs`，则 `SameOrderType xs zs`。 -/
theorem sameOrderType_trans {S : Type u} {T : Type v} {U : Type w}
    [LinearOrder S] [LinearOrder T] [LinearOrder U]
    {xs : List (Bar S)} {ys : List (Bar T)} {zs : List (Bar U)}
    (h1 : SameOrderType xs ys) (h2 : SameOrderType ys zs) : SameOrderType xs zs := by
  refine ⟨h1.1.trans h2.1, ?_⟩
  intro i j x x' z z' hx hx' hz hz'
  have hi : i < ys.length := h1.1 ▸ (List.getElem?_eq_some_iff.mp hx).1
  have hj : j < ys.length := h1.1 ▸ (List.getElem?_eq_some_iff.mp hx').1
  have hy : ys[i]? = some ys[i] := List.getElem?_eq_getElem hi
  have hy' : ys[j]? = some ys[j] := List.getElem?_eq_getElem hj
  obtain ⟨a1, a2, a3, a4⟩ := h1.2 i j x x' ys[i] ys[j] hx hx' hy hy'
  obtain ⟨b1, b2, b3, b4⟩ := h2.2 i j ys[i] ys[j] z z' hy hy' hz hz'
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4⟩

/-- 任意区间表 `xs` 与 `xs.map (mapBarEmb f)` 满足 `SameOrderType`。 -/
theorem sameOrderType_map_emb (f : OrderEmb P Q) (xs : List (Bar P)) :
    SameOrderType xs (xs.map (mapBarEmb f)) := by
  refine ⟨by simp, ?_⟩
  intro i j x x' y y' hx hx' hy hy'
  simp only [List.getElem?_map, hx, hx', Option.map_some, Option.some.injEq] at hy hy'
  subst hy
  subst hy'
  exact ⟨(f.le_iff _ _).symm, (f.le_iff _ _).symm, (f.le_iff _ _).symm, (f.le_iff _ _).symm⟩

private abbrev rank (l : List P) (a : P) := l.countP (fun p => decide (p < a))

private theorem rankMono (l : List P) {a b : P} (h : a ≤ b) : rank l a ≤ rank l b :=
  List.countP_mono_left fun _ _ hp => decide_eq_true (lt_of_lt_of_le (of_decide_eq_true hp) h)

private theorem rankLt {l : List P} {a b : P} (hab : a < b) (ha : a ∈ l) :
    rank l a < rank l b := by
  induction l with
  | nil => simp at ha
  | cons p l ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst p
      have hm := rankMono l hab.le
      simpa [rank, List.countP_cons, hab] using Nat.lt_succ_of_le hm
    · have hh := ih h
      by_cases h1 : p < a
      · have h2 := h1.trans hab
        simpa [rank, List.countP_cons, h1, h2] using hh
      · by_cases h2 : p < b
        · simpa [rank, List.countP_cons, h1, h2] using Nat.lt_succ_of_lt hh
        · simpa [rank, List.countP_cons, h1, h2] using hh

private theorem rankIff {l : List P} (a b : P) (hb : b ∈ l) :
    rank l a ≤ rank l b ↔ a ≤ b := by
  refine ⟨fun h => le_of_not_gt fun hlt => (not_lt_of_ge h) (rankLt hlt hb), rankMono l⟩

/-- 任意区间表 `bars` 与 `(SmallModel.compress bars).cells` 满足 `SameOrderType`。 -/
theorem compress_sameOrderType (bars : List (Bar P)) :
    SameOrderType bars (SmallModel.compress bars).cells := by
  refine ⟨(SmallModel.compress bars).length_eq.symm, ?_⟩
  intro i j a b c d ha hb hc hd
  simp only [SmallModel.compress, List.getElem?_map, ha, Option.map_some, Option.some.injEq] at hc
  simp only [SmallModel.compress, List.getElem?_map, hb, Option.map_some, Option.some.injEq] at hd
  subst c
  subst d
  let ends := (bars.map Bar.lo ++ bars.map Bar.hi).dedup
  have hmem : b ∈ bars := List.mem_of_getElem? hb
  have lo : b.lo ∈ ends :=
    List.mem_dedup.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨b, hmem, rfl⟩))
  have hi : b.hi ∈ ends :=
    List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨b, hmem, rfl⟩))
  exact ⟨(rankIff _ _ lo).symm, (rankIff _ _ hi).symm,
    (rankIff _ _ lo).symm, (rankIff _ _ hi).symm⟩

/-- 若 `SameOrderType [a, b] [c, d]`，则 `overlaps a b` 等价于 `overlaps c d`。 -/
theorem sameOrderType_overlaps {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {a b : Bar S} {c d : Bar T} (h : SameOrderType [a, b] [c, d]) :
    overlaps a b ↔ overlaps c d := by
  have h01 := h.2 0 1 a b c d rfl rfl rfl rfl
  have h10 := h.2 1 0 b a d c rfl rfl rfl rfl
  simp only [overlaps, max_le_iff, le_min_iff, a.ordered, b.ordered, c.ordered, d.ordered,
    true_and, and_true]
  exact and_congr h10.2.1 h01.2.1

private theorem foldl_max_lo_le {S : Type _} [LinearOrder S]
    (m k : S) (bs : List (Bar S)) :
    bs.foldl (fun x b => max x b.lo) m ≤ k ↔ m ≤ k ∧ ∀ b ∈ bs, b.lo ≤ k := by
  induction bs generalizing m with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp, and_assoc]

private theorem le_foldl_min_hi {S : Type _} [LinearOrder S]
    (k m : S) (bs : List (Bar S)) :
    k ≤ bs.foldl (fun x b => min x b.hi) m ↔ k ≤ m ∧ ∀ b ∈ bs, k ≤ b.hi := by
  induction bs generalizing m with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, ih, le_min_iff, List.mem_cons, forall_eq_or_imp, and_assoc]

private theorem overlapsList_iff_forall_getElem? {S : Type _} [LinearOrder S]
    (a : Bar S) (bs : List (Bar S)) :
    overlapsList a bs ↔
      ∀ (i j : Nat) (x x' : Bar S),
        (a :: bs)[i]? = some x → (a :: bs)[j]? = some x' → x.lo ≤ x'.hi := by
  have h1 : overlapsList a bs ↔ ∀ x ∈ a :: bs, ∀ x' ∈ a :: bs, x.lo ≤ x'.hi := by
    simp only [overlapsList, foldl_max_lo_le, le_foldl_min_hi, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨ha1, ha2⟩, hb⟩
      exact ⟨⟨ha1, fun x hx => (hb x hx).1⟩, fun x hx => ⟨ha2 x hx, fun y hy => (hb y hy).2 x hx⟩⟩
    · rintro ⟨⟨ha1, ha2⟩, hb⟩
      exact ⟨⟨ha1, fun x hx => (hb x hx).1⟩, fun x hx => ⟨ha2 x hx, fun y hy => (hb y hy).2 x hx⟩⟩
  rw [h1]
  constructor
  · intro hall i j x x' hx hx'
    exact hall x (List.mem_of_getElem? hx) x' (List.mem_of_getElem? hx')
  · intro hall x hx x' hx'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx'
    exact hall i j _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)

/-- 若 `SameOrderType xs ys`，则 `overlapsList? xs` 等价于 `overlapsList? ys`。 -/
theorem sameOrderType_overlapsList? {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {xs : List (Bar S)} {ys : List (Bar T)} (h : SameOrderType xs ys) :
    overlapsList? xs ↔ overlapsList? ys := by
  cases xs with
  | nil =>
    cases ys with
    | nil => exact Iff.rfl
    | cons _ _ => cases h.1
  | cons a as =>
    cases ys with
    | nil => cases h.1
    | cons c cs =>
      simp only [overlapsList?, overlapsList_iff_forall_getElem?]
      constructor
      · intro hx i j y y' hy hy'
        have hi : i < (a :: as).length := h.1.symm ▸ (List.getElem?_eq_some_iff.mp hy).1
        have hj : j < (a :: as).length := h.1.symm ▸ (List.getElem?_eq_some_iff.mp hy').1
        have hxi : (a :: as)[i]? = some (a :: as)[i] := List.getElem?_eq_getElem hi
        have hxj : (a :: as)[j]? = some (a :: as)[j] := List.getElem?_eq_getElem hj
        exact (h.2 i j _ _ y y' hxi hxj hy hy').2.1.mp (hx i j _ _ hxi hxj)
      · intro hy i j x x' hx hx'
        have hi : i < (c :: cs).length := h.1 ▸ (List.getElem?_eq_some_iff.mp hx).1
        have hj : j < (c :: cs).length := h.1 ▸ (List.getElem?_eq_some_iff.mp hx').1
        have hyi : (c :: cs)[i]? = some (c :: cs)[i] := List.getElem?_eq_getElem hi
        have hyj : (c :: cs)[j]? = some (c :: cs)[j] := List.getElem?_eq_getElem hj
        exact (h.2 i j x x' _ _ hx hx' hyi hyj).2.1.mpr (hy i j _ _ hyi hyj)

private theorem charts {I : Type} [Fintype I] (x : I → P) (y : I → Q)
    (h : ∀ i j, x i ≤ x j ↔ y i ≤ y j) :
    ∃ m ≤ Fintype.card I, ∃ (r : I → Fin m) (f : OrderEmb (Fin m) P)
      (g : OrderEmb (Fin m) Q), (∀ i, f.apply (r i) = x i) ∧
      (∀ i, g.apply (r i) = y i) := by
  classical
  let s := Finset.univ.image x
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  have origin (a : s) : ∃ i, x i = a.val := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp a.property
    exact ⟨i, hi⟩
  let pick (a : s) := (origin a).choose
  have atPick (a : s) : x (pick a) = a.val := (origin a).choose_spec
  let src (i : I) : s := ⟨x i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let r (i : I) := e.symm (src i)
  let f : OrderEmb (Fin s.card) P := ⟨fun j => (e j).val, fun _ _ => e.le_iff_le⟩
  let g : OrderEmb (Fin s.card) Q := ⟨fun j => y (pick (e j)), fun a b => by
    rw [← h, atPick, atPick]
    exact e.le_iff_le⟩
  refine ⟨s.card, (Finset.card_image_le.trans (le_of_eq (Finset.card_univ))), r, f, g, ?_, ?_⟩
  · intro i
    simp [f, r, src]
  · intro i
    change y (pick (e (e.symm (src i)))) = y i
    rw [e.apply_symm_apply]
    exact le_antisymm ((h _ _).mp (le_of_eq (atPick (src i))))
      ((h _ _).mp (le_of_eq (atPick (src i)).symm))

/-- 两张表端点序型相同，当且仅当它们是同一张 `Fin m` 小表在两个严格保序嵌入下的像，
其中 `m` 不超过表长的两倍。 -/
theorem common_bar_model {xs : List (Bar P)} {ys : List (Bar Q)} :
    SameOrderType xs ys ↔
      ∃ m ≤ 2 * xs.length, ∃ cs : List (Bar (Fin m)),
        BarImage cs xs ∧ BarImage cs ys := by
  constructor
  swap
  · rintro ⟨_, _, cs, ⟨f, rfl⟩, ⟨g, rfl⟩⟩
    refine ⟨by simp, ?_⟩
    intro i j a b c d ha hb hc hd
    simp only [List.getElem?_map] at ha hb hc hd
    cases h1 : cs[i]? <;> simp [h1] at ha hc
    cases h2 : cs[j]? <;> simp [h2] at hb hd
    subst a
    subst b
    subst c
    subst d
    simp [mapBarEmb, f.le_iff, g.le_iff]
  intro h
  let I := Fin xs.length × Bool
  let X (i : Fin xs.length) := xs[i.val]
  let Y (i : Fin xs.length) := ys[i.val]'(h.1 ▸ i.isLt)
  let x (t : I) := if t.2 then (X t.1).hi else (X t.1).lo
  let y (t : I) := if t.2 then (Y t.1).hi else (Y t.1).lo
  have ord (a b : I) : x a ≤ x b ↔ y a ≤ y b := by
    obtain ⟨i, bi⟩ := a
    obtain ⟨j, bj⟩ := b
    have c := h.2 i.val j.val (X i) (X j) (Y i) (Y j)
      (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
      (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
    cases bi <;> cases bj
    · exact c.1
    · exact c.2.1
    · exact c.2.2.1
    · exact c.2.2.2
  obtain ⟨m, hm, r, f, g, hf, hg⟩ := charts x y ord
  let cell (i : Fin xs.length) : Bar (Fin m) := ⟨r (i, false), r (i, true), by
    apply (f.le_iff _ _).mp
    rw [hf, hf]
    exact (X i).ordered⟩
  refine ⟨m, ?_, List.ofFn cell, ⟨f, ?_⟩, ⟨g, ?_⟩⟩
  · simpa [I, Nat.mul_comm] using hm
  · apply List.ext_getElem
    · simp
    · intro i _ hx
      simp only [List.getElem_map, List.getElem_ofFn]
      exact Chan.Proofs.InterfaceLaws.bar_ext (hf (⟨i, hx⟩, false)) (hf (⟨i, hx⟩, true))
  · apply List.ext_getElem
    · simpa using h.1
    · intro i _ hy
      simp only [List.getElem_map, List.getElem_ofFn]
      exact Chan.Proofs.InterfaceLaws.bar_ext
        (hg (⟨i, h.1.symm ▸ hy⟩, false)) (hg (⟨i, h.1.symm ▸ hy⟩, true))

/-- 两个判定在 `Fin m` 小表的像上都等于同一个小表判定 `test` 时，
它们在端点序型相同的两张表上真假相同。 -/
theorem bar_natural_invariant (Φ : List (Bar P) → Prop) (Ψ : List (Bar Q) → Prop)
    (test : ∀ m, List (Bar (Fin m)) → Prop)
    (hP : ∀ m (cs : List (Bar (Fin m))) (f : OrderEmb (Fin m) P),
      Φ (cs.map (mapBarEmb f)) ↔ test m cs)
    (hQ : ∀ m (cs : List (Bar (Fin m))) (g : OrderEmb (Fin m) Q),
      Ψ (cs.map (mapBarEmb g)) ↔ test m cs)
    {xs : List (Bar P)} {ys : List (Bar Q)} (h : SameOrderType xs ys) :
    Φ xs ↔ Ψ ys := by
  obtain ⟨m, _, cs, ⟨f, rfl⟩, ⟨g, rfl⟩⟩ := common_bar_model.mp h
  exact (hP m cs f).trans (hQ m cs g).symm

/-- 固定 `n`。若对原域中每张长度为 `n` 的表 `xs` 和小格上每张同端点序型的表 `ys`，都有 `Φ xs ↔ φ ys`，且 `φ` 对 `Fin (2 * n + 1)` 上每张长度为 `n` 的表都成立，则 `Φ` 对原域中每张长度为 `n` 的表都成立。 -/
theorem small_model_reduction {n : Nat}
    (Φ : List (Bar P) → Prop) (φ : List (Bar (Fin (2 * n + 1))) → Prop)
    (hΦ : ∀ xs ys, xs.length = n → SameOrderType xs ys → (Φ xs ↔ φ ys))
    (hsmall : ∀ ys, ys.length = n → φ ys) :
    ∀ xs, xs.length = n → Φ xs := by
  intro xs hn
  subst n
  exact (hΦ _ _ rfl (compress_sameOrderType xs)).mpr
    (hsmall _ (SmallModel.compress xs).length_eq)

/-- 适用边界的见证：`Fin 4` 上的单点区间表 `[[2,2]]` 满足 `HasBelow`，它的压缩表不满足。 -/
theorem nonnatural_witness :
    let xs : List (Bar (Fin 4)) := [⟨2, 2, by decide⟩]
    HasBelow xs ∧ ¬HasBelow (SmallModel.compress xs).cells := by decide

end

end Chan.Proofs.SymmetryBasics
