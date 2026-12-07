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
private theorem dir_flip_flip (d : Dir) : d.flip.flip = d := by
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

/-! ## 来源跨度不影响形态 -/

/-- 对任意段 `s` 与来源跨度 `sp`，`(Seg.withSource s sp).dir` 等于 `s.dir`。 -/
theorem withSource_dir (s : Seg P) (sp : Span) : (Seg.withSource s sp).dir = s.dir := rfl

/-- 对任意段 `s` 与来源跨度 `sp`，`(Seg.withSource s sp).range` 等于 `s.range`。 -/
theorem withSource_range (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).range = s.range := rfl

/-- 对任意段 `s` 与来源跨度 `sp`，`(Seg.withSource s sp).priceDir?` 等于 `s.priceDir?`。 -/
theorem withSource_priceDir? (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).priceDir? = s.priceDir? := rfl

/-- 对任意段 `s` 与来源跨度 `sp`，`Seg.withSource s sp` 的 `zigStart` 与 `zigEnd`
分别等于 `s.zigStart` 与 `s.zigEnd`。 -/
theorem withSource_zig (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).zigStart = s.zigStart ∧ (Seg.withSource s sp).zigEnd = s.zigEnd :=
  ⟨rfl, rfl⟩

/-- 逐段改写来源跨度之后，相邻反向关系不变。 -/
theorem withSource_alternating (xs : List (Seg P)) (f : Seg P → Span)
    (h : xs.IsChain (fun a b => a.dir ≠ b.dir)) :
    (xs.map fun s => Seg.withSource s (f s)).IsChain (fun a b => a.dir ≠ b.dir) :=
  List.isChain_map_of_isChain (fun s => Seg.withSource s (f s)) (fun _ _ hab => hab) h

/-- 逐段改写来源跨度之后，相邻两段的共端关系不变。 -/
theorem withSource_joined (xs : List (Seg P)) (f : Seg P → Span)
    (h : ∀ p ∈ xs.zip xs.tail, p.1.zigEnd = p.2.zigStart) :
    ∀ p ∈ (xs.map fun s => Seg.withSource s (f s)).zip
        (xs.map fun s => Seg.withSource s (f s)).tail, p.1.zigEnd = p.2.zigStart := by
  intro p hp
  rw [← List.map_tail, List.zip_map] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact h q hq

/-! ## 折线 -/

/-- 对任意段 `s`，`s.zigStart` 落入闭区间 `[s.range.lo, s.range.hi]` 内。 -/
theorem zigStart_mem_range (s : Seg P) :
    s.range.lo ≤ s.zigStart ∧ s.zigStart ≤ s.range.hi := by
  cases h : s.dir <;> simp [Seg.zigStart, h, s.range.ordered]

/-- 对任意段 `s`，`s.zigEnd` 落入闭区间 `[s.range.lo, s.range.hi]` 内。 -/
theorem zigEnd_mem_range (s : Seg P) :
    s.range.lo ≤ s.zigEnd ∧ s.zigEnd ≤ s.range.hi := by
  cases h : s.dir <;> simp [Seg.zigEnd, h, s.range.ordered]

private theorem zigzag_adjacent_eq (z : Zigzag P) {i : Nat} {a b : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b) :
    a.zigEnd = b.zigStart := by
  obtain ⟨hi, ha'⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hi1, hb'⟩ := List.getElem?_eq_some_iff.mp hb
  have hlen : i < (z.val.items.zip z.val.items.tail).length := by
    simp [List.length_zip, List.length_tail]
    omega
  have hmem : (z.val.items.zip z.val.items.tail)[i]'hlen ∈ z.val.items.zip z.val.items.tail :=
    List.getElem_mem hlen
  have heq := z.property _ hmem
  simpa [List.getElem_zip, List.getElem_tail, ha', hb'] using heq

/-- 折线上相邻两段的值域重叠。 -/
theorem zigzag_adjacent_overlaps (z : Zigzag P) {i : Nat} {a b : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b) :
    overlaps a.range b.range := by
  have heq := zigzag_adjacent_eq z ha hb
  have hae := zigEnd_mem_range a
  have hbs := zigStart_mem_range b
  rw [← heq] at hbs
  exact max_le hae.1 hbs.1 |>.trans (le_min hae.2 hbs.2)

/-- 折线上连续三段值域下端点的最大值，等于首末两段下端点的最大值；三段值域上端点的最小值，等于首末两段上端点的最小值。这两个等式不要求三段有公共点。 -/
theorem zigzag_triple_bounds (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    max (max a.range.lo b.range.lo) c.range.lo = max a.range.lo c.range.lo ∧
      min (min a.range.hi b.range.hi) c.range.hi = min a.range.hi c.range.hi := by
  have hab_dir := altSeq_adjacent_dir z.val ha hb
  have hbc_dir := altSeq_adjacent_dir z.val hb hc
  have hab_eq := zigzag_adjacent_eq z ha hb
  have hbc_eq := zigzag_adjacent_eq z hb hc
  cases hdir : a.dir
  · have hb_dir : b.dir = .down := by simp [hdir, Dir.flip] at hab_dir; exact hab_dir
    have hc_dir : c.dir = .up := by simp [hb_dir, Dir.flip] at hbc_dir; exact hbc_dir
    have hhi : a.range.hi = b.range.hi := by
      simpa [Seg.zigEnd, Seg.zigStart, hdir, hb_dir] using hab_eq
    have hlo : b.range.lo = c.range.lo := by
      simpa [Seg.zigEnd, Seg.zigStart, hb_dir, hc_dir] using hbc_eq
    rw [hlo, ← hhi]
    exact ⟨by rw [max_assoc, max_self], by rw [min_self]⟩
  · have hb_dir : b.dir = .up := by simp [hdir, Dir.flip] at hab_dir; exact hab_dir
    have hc_dir : c.dir = .down := by simp [hb_dir, Dir.flip] at hbc_dir; exact hbc_dir
    have hlo : a.range.lo = b.range.lo := by
      simpa [Seg.zigEnd, Seg.zigStart, hdir, hb_dir] using hab_eq
    have hhi : b.range.hi = c.range.hi := by
      simpa [Seg.zigEnd, Seg.zigStart, hb_dir, hc_dir] using hbc_eq
    rw [← hlo, hhi]
    exact ⟨by rw [max_self], by rw [min_assoc, min_self]⟩

/-- 折线上连续三段有公共交，当且仅当首末两段重叠。 -/
theorem zigzag_triple_overlaps_iff (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    overlapsList a.range [b.range, c.range] ↔ overlaps a.range c.range := by
  obtain ⟨hlo, hhi⟩ := zigzag_triple_bounds z ha hb hc
  change max (max a.range.lo b.range.lo) c.range.lo ≤ min (min a.range.hi b.range.hi) c.range.hi ↔ _
  rw [hlo, hhi]

/-- 折线上以向上段起头的连续三段有公共交，当且仅当第三段的高点不低于第一段的低点。 -/
theorem zigzag_triple_overlaps_iff_up (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hup : a.dir = .up) :
    overlapsList a.range [b.range, c.range] ↔ a.range.lo ≤ c.range.hi := by
  rw [zigzag_triple_overlaps_iff z ha hb hc]
  have hab_dir := altSeq_adjacent_dir z.val ha hb
  have hbc_dir := altSeq_adjacent_dir z.val hb hc
  have hb_dir : b.dir = .down := by simp [hup, Dir.flip] at hab_dir; exact hab_dir
  have hc_dir : c.dir = .up := by simp [hb_dir, Dir.flip] at hbc_dir; exact hbc_dir
  have hhi : a.range.hi = b.range.hi := by
    simpa [Seg.zigEnd, Seg.zigStart, hup, hb_dir] using zigzag_adjacent_eq z ha hb
  have hlo : b.range.lo = c.range.lo := by
    simpa [Seg.zigEnd, Seg.zigStart, hb_dir, hc_dir] using zigzag_adjacent_eq z hb hc
  have hca : c.range.lo ≤ a.range.hi := by
    rw [← hlo, hhi]
    exact b.range.ordered
  simp only [overlaps, max_le_iff, le_min_iff, a.range.ordered, c.range.ordered, hca,
    true_and, and_true]

/-- 折线上以向下段起头的连续三段有公共交，当且仅当第三段的低点不高于第一段的高点。 -/
theorem zigzag_triple_overlaps_iff_down (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hdown : a.dir = .down) :
    overlapsList a.range [b.range, c.range] ↔ c.range.lo ≤ a.range.hi := by
  rw [zigzag_triple_overlaps_iff z ha hb hc]
  have hab_dir := altSeq_adjacent_dir z.val ha hb
  have hbc_dir := altSeq_adjacent_dir z.val hb hc
  have hb_dir : b.dir = .up := by simp [hdown, Dir.flip] at hab_dir; exact hab_dir
  have hc_dir : c.dir = .down := by simp [hb_dir, Dir.flip] at hbc_dir; exact hbc_dir
  have hlo : a.range.lo = b.range.lo := by
    simpa [Seg.zigEnd, Seg.zigStart, hdown, hb_dir] using zigzag_adjacent_eq z ha hb
  have hhi : b.range.hi = c.range.hi := by
    simpa [Seg.zigEnd, Seg.zigStart, hb_dir, hc_dir] using zigzag_adjacent_eq z hb hc
  have hac : a.range.lo ≤ c.range.hi := by
    rw [hlo, ← hhi]
    exact b.range.ordered
  simp only [overlaps, max_le_iff, le_min_iff, a.range.ordered, c.range.ordered, hac,
    true_and, and_true]

/-- 造一个自然数价格的段：方向 `d`，值域 `[l, h]`，入口价 `x`，出口价 `y`，来源跨度 `[0, 0]`。 -/
private def step (d : Dir) (l h x y : Nat)
    (hx : l ≤ x ∧ x ≤ h := by decide)
    (hy : l ≤ y ∧ y ≤ h := by decide) : Seg Nat :=
  ⟨d, ⟨l, h, hx.1.trans hx.2⟩, ⟨0, 0, by decide⟩, x, y, hx, hy⟩

/-- 端价不是值域极值的方向交替序列上，按端价读的判据会漏报：存在以向上段起头的三段，
入口价与出口价首尾相接，第一段的入口价严格落在它的值域内部，按 `zigStart`、`zigEnd` 读的两个接缝至少有一个不相接，
三段有公共交，而第三段的出口价低于第一段的入口价。 -/
theorem nonzigzag_endpoint_criterion_fails :
    ∃ (s : AltSeq Nat) (a b c : Seg Nat),
      s.items = [a,b,c] ∧ a.dir = .up ∧
      a.exit = b.entry ∧ b.exit = c.entry ∧
      a.entry < a.exit ∧ b.exit < b.entry ∧ c.entry < c.exit ∧
      a.range.lo < a.entry ∧ a.entry < a.range.hi ∧
      (a.zigEnd ≠ b.zigStart ∨ b.zigEnd ≠ c.zigStart) ∧
      overlapsList a.range [b.range,c.range] ∧ c.exit < a.entry := by
  let a := step .up 1 3 2 3
  let b := step .down 0 4 3 0
  let c := step .up 0 1 0 1
  exact ⟨⟨[a,b,c], by decide⟩, a, b, c, by decide⟩

/-! ## 折线上的成核与局部第三类事件 -/

/-- 折线上第 `i` 段起的三段可以成核，当且仅当第 `i` 段与第 `i + 2` 段存在，
且向上起头时第一段的起点不高于第三段的终点，向下起头时第三段的终点不高于第一段的起点。 -/
theorem zigzag_canSeed_iff (z : Zigzag P) (i : Nat) :
    Chan.Defs.Center.CanSeedCenter z.toAltSeq.items i = true ↔
      ∃ a c : Seg P, z.val.items[i]? = some a ∧ z.val.items[i+2]? = some c ∧
        (if a.dir = .up then a.zigStart ≤ c.zigEnd
         else c.zigEnd ≤ a.zigStart) := by
  unfold Chan.Defs.Center.CanSeedCenter Zigzag.toAltSeq
  constructor
  · intro h
    cases ha : z.val.items[i]? with
    | none => simp [ha] at h
    | some a =>
      cases hb : z.val.items[i + 1]? with
      | none => simp [ha, hb] at h
      | some b =>
        cases hc : z.val.items[i + 2]? with
        | none => simp [ha, hb, hc] at h
        | some c =>
          simp only [ha, hb, hc, decide_eq_true_eq] at h
          have hov : overlapsList a.range [b.range, c.range] := h
          have hab_dir := altSeq_adjacent_dir z.val ha hb
          have hbc_dir := altSeq_adjacent_dir z.val hb hc
          refine ⟨a, c, rfl, rfl, ?_⟩
          cases hdir : a.dir
          · have hb_dir : b.dir = .down := by simp [hdir, Dir.flip] at hab_dir; exact hab_dir
            have hc_dir : c.dir = .up := by simp [hb_dir, Dir.flip] at hbc_dir; exact hbc_dir
            simpa [Seg.zigStart, Seg.zigEnd, hdir, hc_dir] using
              (zigzag_triple_overlaps_iff_up z ha hb hc hdir).mp hov
          · have hb_dir : b.dir = .up := by simp [hdir, Dir.flip] at hab_dir; exact hab_dir
            have hc_dir : c.dir = .down := by simp [hb_dir, Dir.flip] at hbc_dir; exact hbc_dir
            simpa [Seg.zigStart, Seg.zigEnd, hdir, hc_dir] using
              (zigzag_triple_overlaps_iff_down z ha hb hc hdir).mp hov
  · rintro ⟨a, c, ha, hc, hcond⟩
    have hi2 : i + 2 < z.val.items.length := (List.getElem?_eq_some_iff.mp hc).1
    have hi1 : i + 1 < z.val.items.length := by omega
    let b := z.val.items[i + 1]'hi1
    have hb : z.val.items[i + 1]? = some b := List.getElem?_eq_getElem hi1
    have hab_dir := altSeq_adjacent_dir z.val ha hb
    have hbc_dir := altSeq_adjacent_dir z.val hb hc
    simp only [ha, hb, hc, decide_eq_true_eq]
    change overlapsList a.range [b.range, c.range]
    cases hdir : a.dir
    · have hb_dir : b.dir = .down := by simp [hdir, Dir.flip] at hab_dir; exact hab_dir
      have hc_dir : c.dir = .up := by simp [hb_dir, Dir.flip] at hbc_dir; exact hbc_dir
      exact (zigzag_triple_overlaps_iff_up z ha hb hc hdir).mpr (by
        simpa [Seg.zigStart, Seg.zigEnd, hdir, hc_dir] using hcond)
    · have hb_dir : b.dir = .up := by simp [hdir, Dir.flip] at hab_dir; exact hab_dir
      have hc_dir : c.dir = .down := by simp [hb_dir, Dir.flip] at hbc_dir; exact hbc_dir
      exact (zigzag_triple_overlaps_iff_down z ha hb hc hdir).mpr (by
        simpa [Seg.zigStart, Seg.zigEnd, hdir, hc_dir] using hcond)

/-- 折线上相邻两段 `a`、`b` 相对中枢 `w` 的局部第三类事件：
买侧当且仅当 `b` 向下且 `b` 的终点严格高于核的上沿；卖侧当且仅当 `b` 向上且 `b` 的终点严格低于核的下沿。 -/
theorem zigzag_thirdEvent_iff (z : Zigzag P) (w : Chan.Defs.Center P)
    {i : Nat} {a b : Seg P}
    (ha : z.toAltSeq.items[i]? = some a)
    (hb : z.toAltSeq.items[i+1]? = some b) :
    (w.thirdBuyEvent a b ↔ b.dir = .down ∧ w.core.hi < b.zigEnd) ∧
    (w.thirdSellEvent a b ↔ b.dir = .up ∧ b.zigEnd < w.core.lo) := by
  have ha' : z.val.items[i]? = some a := ha
  have hb' : z.val.items[i + 1]? = some b := hb
  have hab_dir := altSeq_adjacent_dir z.val ha' hb'
  have hab_eq := zigzag_adjacent_eq z ha' hb'
  constructor
  · constructor
    · rintro ⟨_, hbd, hup⟩
      refine ⟨hbd, ?_⟩
      simpa [Seg.zigEnd, hbd] using hup
    · rintro ⟨hbd, hlt⟩
      have had : a.dir = .up := by
        cases h : a.dir <;> simp [h, Dir.flip] at hab_dir <;> simp_all
      have hhi : a.range.hi = b.range.hi := by
        simpa [Seg.zigEnd, Seg.zigStart, had, hbd] using hab_eq
      have hlo : w.core.hi < b.range.lo := by
        simpa [Seg.zigEnd, hbd] using hlt
      exact ⟨lt_of_lt_of_le hlo (hhi ▸ b.range.ordered), hbd, hlo⟩
  · constructor
    · rintro ⟨_, hbu, hdn⟩
      refine ⟨hbu, ?_⟩
      simpa [Seg.zigEnd, hbu] using hdn
    · rintro ⟨hbu, hlt⟩
      have had : a.dir = .down := by
        cases h : a.dir <;> simp [h, Dir.flip] at hab_dir <;> simp_all
      have hlo : a.range.lo = b.range.lo := by
        simpa [Seg.zigEnd, Seg.zigStart, had, hbu] using hab_eq
      have hhi : b.range.hi < w.core.lo := by
        simpa [Seg.zigEnd, hbu] using hlt
      exact ⟨lt_of_le_of_lt (hlo ▸ b.range.ordered) hhi, hbu, hhi⟩

/-! ## 来源下标的保序重标 -/

/-- 用同一个严格保序映射重标各段来源跨度的两端：来源的先后关系不变，
且重标后的段表与原段表满足 `Chan.Proofs.RealEndpoints.SameDirRange`。 -/
theorem reindex_source_chronology_and_shape
    (xs : List (Seg P)) (ρ : Nat ↪o Nat) :
    let ys := xs.map (fun s => Seg.withSource s
      ⟨ρ s.source.first, ρ s.source.last, ρ.monotone s.source.ordered⟩)
    (ys.Pairwise (fun a b => a.source.last ≤ b.source.first) ↔
     xs.Pairwise (fun a b => a.source.last ≤ b.source.first)) ∧
    Chan.Proofs.RealEndpoints.SameDirRange ys xs := by
  dsimp only
  constructor
  · rw [List.pairwise_map]
    simp [Seg.withSource, ρ.le_iff_le]
  · simp [Chan.Proofs.RealEndpoints.SameDirRange, List.map_map, Function.comp_def, Seg.withSource]

end

end Chan.Proofs.AltBasics
