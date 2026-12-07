module

public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Order.IntervalAlg
public import Chan.Proofs.SymmetryBasics
public import Chan.Proofs.RealEndpoints

/-!
# 段、方向交替序列与折线的基础定理

本模块定义来源跨度改写函数 `Chan.Proofs.AltBasics.Seg.withSource`，并给出方向翻转、
来源跨度合并、段的序对偶与严格保序换价、方向交替序列、来源跨度改写、共端折线、
折线上的成核与局部第三类事件以及来源下标保序重标的基础性质。
-/

namespace Chan.Proofs.AltBasics

open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Proofs.SymmetryBasics

universe u v w
variable {P : Type u} {Q : Type v} {R : Type w} [LinearOrder P] [LinearOrder Q] [LinearOrder R]

@[expose] public section

/-! ## 辅助定义 -/

/-- 只改来源跨度，其余字段不动。 -/
def Seg.withSource (s : Seg P) (sp : Span) : Seg P :=
  ⟨s.dir, s.range, sp, s.entry, s.exit, s.entryInside, s.exitInside⟩

end

public section

/-! ## 方向与来源跨度 -/

/-- 对任意方向 `d`，连续两次取 `Dir.flip` 等于 `d`。 -/
theorem dir_flip_flip (d : Dir) : d.flip.flip = d := by
  cases d <;> rfl

/-- 对任意方向 `d`，`d.flip` 不等于 `d`。 -/
theorem dir_flip_ne (d : Dir) : d.flip ≠ d := by
  cases d <;> decide

/-- 对任意两个方向 `a` 与 `b`，`a ≠ b` 等价于 `a = b.flip`。 -/
theorem dir_ne_iff_eq_flip (a b : Dir) : a ≠ b ↔ a = b.flip := by
  cases a <;> cases b <;> decide

/-- 对任意两个来源跨度 `a` 与 `b`，`a.join b` 等于 `b.join a`。 -/
theorem span_join_comm (a b : Span) : a.join b = b.join a := by
  cases a
  cases b
  simp [Span.join, Nat.min_comm, Nat.max_comm]

/-- 对任意来源跨度 `a`，`a.join a` 等于 `a`。 -/
theorem span_join_self (a : Span) : a.join a = a := by
  cases a
  simp [Span.join]

/-- 对任意两个来源跨度 `a` 与 `b`，`a.join b` 的 `first` 不大于 `a.first` 与 `b.first`，
其 `last` 不小于 `a.last` 与 `b.last`。 -/
theorem span_join_covers (a b : Span) :
    (a.join b).first ≤ a.first ∧ a.last ≤ (a.join b).last ∧
      (a.join b).first ≤ b.first ∧ b.last ≤ (a.join b).last :=
  ⟨Nat.min_le_left _ _, Nat.le_max_left _ _, Nat.min_le_right _ _, Nat.le_max_right _ _⟩

/-! ## 段的对偶与换价 -/

/-- 对任意段 `s`，连续两次取 `dualSeg` 再经 `embUndual` 换价后等于 `s`。 -/
theorem dualSeg_dualSeg (s : Seg P) : Seg.mapEmb embUndual (dualSeg (dualSeg s)) = s := by
  cases s with
  | mk d r sp en ex hei hxi =>
    cases r
    cases d <;> rfl

/-- 对任意段 `s`，`(dualSeg s).priceDir?` 等于 `s.priceDir?.map Dir.flip`。 -/
theorem dualSeg_priceDir? (s : Seg P) :
    (dualSeg s).priceDir? = s.priceDir?.map Dir.flip :=
  Chan.Proofs.RealEndpoints.priceDir?_dualSeg s

/-- 对任意严格保序嵌入 `f` 与段 `s`，`(Seg.mapEmb f s).priceDir?` 等于 `s.priceDir?`。 -/
theorem seg_mapEmb_priceDir? (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).priceDir? = s.priceDir? := by
  have hlt : ∀ a b : P, f.apply a < f.apply b ↔ a < b := fun a b => by
    simp only [lt_iff_le_not_ge, f.le_iff]
  unfold Seg.priceDir?
  simp only [Seg.mapEmb, hlt]

/-- 对任意段 `s`，经恒等嵌入 `embId` 换价后等于 `s`。 -/
theorem seg_mapEmb_id (s : Seg P) : Seg.mapEmb embId s = s := by
  cases s with
  | mk d r sp en ex hei hxi =>
    cases r
    rfl

/-- 对任意两个严格保序嵌入 `g`、`f` 与段 `s`，经复合嵌入 `embComp g f` 换价等于先经 `f` 再经 `g` 换价。 -/
theorem seg_mapEmb_comp (g : OrderEmb Q R) (f : OrderEmb P Q) (s : Seg P) :
    Seg.mapEmb (embComp g f) s = Seg.mapEmb g (Seg.mapEmb f s) := rfl

/-- 对任意严格保序嵌入 `f` 与段 `s`，先经 `f` 换价再取 `dualSeg`，等于先取 `dualSeg` 再经 `embDual f` 换价。 -/
theorem seg_mapEmb_dualSeg (f : OrderEmb P Q) (s : Seg P) :
    dualSeg (Seg.mapEmb f s) = Seg.mapEmb (embDual f) (dualSeg s) := rfl

/-- 对任意段 `s`，`(dualSeg s).zigStart` 等于 `OrderDual.toDual s.zigStart`。 -/
theorem dualSeg_zigStart (s : Seg P) :
    (dualSeg s).zigStart = OrderDual.toDual s.zigStart := by
  cases h : s.dir <;> simp [Seg.zigStart, dualSeg, dualBar, Dir.flip, h]

/-- 对任意段 `s`，`(dualSeg s).zigEnd` 等于 `OrderDual.toDual s.zigEnd`。 -/
theorem dualSeg_zigEnd (s : Seg P) :
    (dualSeg s).zigEnd = OrderDual.toDual s.zigEnd := by
  cases h : s.dir <;> simp [Seg.zigEnd, dualSeg, dualBar, Dir.flip, h]

/-- 对任意严格保序嵌入 `f` 与段 `s`，`(Seg.mapEmb f s).zigStart` 等于 `f.apply s.zigStart`。 -/
theorem seg_mapEmb_zigStart (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigStart = f.apply s.zigStart := by
  cases h : s.dir <;> simp [Seg.zigStart, Seg.mapEmb, mapBarEmb, h]

/-- 对任意严格保序嵌入 `f` 与段 `s`，`(Seg.mapEmb f s).zigEnd` 等于 `f.apply s.zigEnd`。 -/
theorem seg_mapEmb_zigEnd (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigEnd = f.apply s.zigEnd := by
  cases h : s.dir <;> simp [Seg.zigEnd, Seg.mapEmb, mapBarEmb, h]

/-! ## 方向交替区间序列 -/

/-- 若两条方向交替序列 `a` 与 `b` 的 `items` 相等，则 `a = b`。 -/
theorem altSeq_ext {a b : AltSeq P} (h : a.items = b.items) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- 对任意方向交替序列 `s`，`(dualAltSeq s).items.length` 等于 `s.items.length`。 -/
theorem dualAltSeq_length (s : AltSeq P) :
    (dualAltSeq s).items.length = s.items.length := by
  simp [dualAltSeq]

/-- 对任意严格保序嵌入 `f` 与方向交替序列 `s`，`(AltSeq.mapEmb f s).items.length` 等于 `s.items.length`。 -/
theorem altSeq_mapEmb_length (f : OrderEmb P Q) (s : AltSeq P) :
    (AltSeq.mapEmb f s).items.length = s.items.length := by
  simp [AltSeq.mapEmb]

/-- 对任意方向交替序列 `s`，连续两次取 `dualAltSeq` 再经 `embUndual` 换价后等于 `s`。 -/
theorem dualAltSeq_dualAltSeq (s : AltSeq P) :
    AltSeq.mapEmb embUndual (dualAltSeq (dualAltSeq s)) = s := by
  apply altSeq_ext
  simp [AltSeq.mapEmb, dualAltSeq, List.map_map, Function.comp_def, dualSeg_dualSeg]

/-- 对任意严格保序嵌入 `f` 与方向交替序列 `s`，先经 `f` 换价再取 `dualAltSeq`，
等于先取 `dualAltSeq` 再经 `embDual f` 换价。 -/
theorem altSeq_mapEmb_dualAltSeq (f : OrderEmb P Q) (s : AltSeq P) :
    dualAltSeq (AltSeq.mapEmb f s) = AltSeq.mapEmb (embDual f) (dualAltSeq s) := by
  apply altSeq_ext
  simp [AltSeq.mapEmb, dualAltSeq, List.map_map, Function.comp_def, seg_mapEmb_dualSeg]

/-- 相邻两段方向相反。 -/
theorem altSeq_adjacent_dir (s : AltSeq P) {i : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[i + 1]? = some b) : b.dir = a.dir.flip := by
  obtain ⟨hi, ha'⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hi1, hb'⟩ := List.getElem?_eq_some_iff.mp hb
  have hne : s.items[i].dir ≠ s.items[i + 1].dir :=
    List.isChain_iff_getElem.mp s.alternating i hi1
  rw [ha', hb'] at hne
  exact (dir_ne_iff_eq_flip b.dir a.dir).mp hne.symm

private theorem altSeq_dir_from_head (s : AltSeq P) {k : Nat} (hk : k < s.items.length) :
    s.items[k].dir = if k % 2 = 0 then (s.items[0]'(Nat.zero_lt_of_lt hk)).dir
      else (s.items[0]'(Nat.zero_lt_of_lt hk)).dir.flip := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < s.items.length := Nat.lt_of_succ_lt hk
    have hadj := altSeq_adjacent_dir s (List.getElem?_eq_getElem hk') (List.getElem?_eq_getElem hk)
    rw [hadj, ih hk']
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · have hs : (k + 1) % 2 = 1 := by omega
      simp [h0, hs]
    · have hs : (k + 1) % 2 = 0 := by omega
      simp [h1, hs, dir_flip_flip]

/-- 两个位置上的段同向，当且仅当两个下标的奇偶相同。 -/
theorem altSeq_dir_eq_iff_parity (s : AltSeq P) {i j : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[j]? = some b) :
    a.dir = b.dir ↔ i % 2 = j % 2 := by
  obtain ⟨hi, ha'⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, hb'⟩ := List.getElem?_eq_some_iff.mp hb
  rw [← ha', ← hb', altSeq_dir_from_head s hi, altSeq_dir_from_head s hj]
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one j with h' | h' <;>
    simp [h, h', dir_flip_ne, (dir_flip_ne _).symm]

end

end Chan.Proofs.AltBasics
