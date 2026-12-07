module

public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Order.IntervalAlg
public import Chan.Proofs.SymmetryBasics
public import Chan.Proofs.RealEndpoints

@[expose] public section

namespace Chan.Proofs.AltBasics

open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Proofs.SymmetryBasics

universe u v w
variable {P : Type u} {Q : Type v} {R : Type w} [LinearOrder P] [LinearOrder Q] [LinearOrder R]

/-! ## 辅助定义 -/

/-- 只改来源跨度，其余字段不动。 -/
def Seg.withSource (s : Seg P) (sp : Span) : Seg P :=
  ⟨s.dir, s.range, sp, s.entry, s.exit, s.entryInside, s.exitInside⟩

/-! ## 方向与来源跨度 -/

theorem dir_flip_flip (d : Dir) : d.flip.flip = d := by sorry

theorem dir_flip_ne (d : Dir) : d.flip ≠ d := by sorry

theorem dir_ne_iff_eq_flip (a b : Dir) : a ≠ b ↔ a = b.flip := by sorry

theorem span_join_comm (a b : Span) : a.join b = b.join a := by sorry

theorem span_join_self (a : Span) : a.join a = a := by sorry

theorem span_join_covers (a b : Span) :
    (a.join b).first ≤ a.first ∧ a.last ≤ (a.join b).last ∧
      (a.join b).first ≤ b.first ∧ b.last ≤ (a.join b).last := by sorry

/-! ## 段的对偶与换价 -/

theorem dualSeg_dualSeg (s : Seg P) : Seg.mapEmb embUndual (dualSeg (dualSeg s)) = s := by sorry

theorem dualSeg_priceDir? (s : Seg P) :
    (dualSeg s).priceDir? = s.priceDir?.map Dir.flip := by sorry

theorem seg_mapEmb_priceDir? (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).priceDir? = s.priceDir? := by sorry

theorem seg_mapEmb_id (s : Seg P) : Seg.mapEmb embId s = s := by sorry

theorem seg_mapEmb_comp (g : OrderEmb Q R) (f : OrderEmb P Q) (s : Seg P) :
    Seg.mapEmb (embComp g f) s = Seg.mapEmb g (Seg.mapEmb f s) := by sorry

theorem seg_mapEmb_dualSeg (f : OrderEmb P Q) (s : Seg P) :
    dualSeg (Seg.mapEmb f s) = Seg.mapEmb (embDual f) (dualSeg s) := by sorry

theorem dualSeg_zigStart (s : Seg P) :
    (dualSeg s).zigStart = OrderDual.toDual s.zigStart := by sorry

theorem dualSeg_zigEnd (s : Seg P) :
    (dualSeg s).zigEnd = OrderDual.toDual s.zigEnd := by sorry

theorem seg_mapEmb_zigStart (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigStart = f.apply s.zigStart := by sorry

theorem seg_mapEmb_zigEnd (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigEnd = f.apply s.zigEnd := by sorry

/-! ## 方向交替区间序列 -/

theorem altSeq_ext {a b : AltSeq P} (h : a.items = b.items) : a = b := by sorry

theorem dualAltSeq_length (s : AltSeq P) :
    (dualAltSeq s).items.length = s.items.length := by sorry

theorem altSeq_mapEmb_length (f : OrderEmb P Q) (s : AltSeq P) :
    (AltSeq.mapEmb f s).items.length = s.items.length := by sorry

theorem dualAltSeq_dualAltSeq (s : AltSeq P) :
    AltSeq.mapEmb embUndual (dualAltSeq (dualAltSeq s)) = s := by sorry

theorem altSeq_mapEmb_dualAltSeq (f : OrderEmb P Q) (s : AltSeq P) :
    dualAltSeq (AltSeq.mapEmb f s) = AltSeq.mapEmb (embDual f) (dualAltSeq s) := by sorry

/-- 相邻两段方向相反。 -/
theorem altSeq_adjacent_dir (s : AltSeq P) {i : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[i + 1]? = some b) : b.dir = a.dir.flip := by
  sorry

/-- 两个位置上的段同向，当且仅当两个下标的奇偶相同。 -/
theorem altSeq_dir_eq_iff_parity (s : AltSeq P) {i j : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[j]? = some b) :
    a.dir = b.dir ↔ i % 2 = j % 2 := by sorry

/-! ## 来源跨度不影响形态 -/

theorem withSource_dir (s : Seg P) (sp : Span) : (Seg.withSource s sp).dir = s.dir := by sorry

theorem withSource_range (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).range = s.range := by sorry

theorem withSource_priceDir? (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).priceDir? = s.priceDir? := by sorry

theorem withSource_zig (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).zigStart = s.zigStart ∧ (Seg.withSource s sp).zigEnd = s.zigEnd := by
  sorry

/-- 逐段改写来源跨度之后，相邻反向关系不变。 -/
theorem withSource_alternating (xs : List (Seg P)) (f : Seg P → Span)
    (h : xs.IsChain (fun a b => a.dir ≠ b.dir)) :
    (xs.map fun s => Seg.withSource s (f s)).IsChain (fun a b => a.dir ≠ b.dir) := by sorry

/-- 逐段改写来源跨度之后，相邻两段的共端关系不变。 -/
theorem withSource_joined (xs : List (Seg P)) (f : Seg P → Span)
    (h : ∀ p ∈ xs.zip xs.tail, p.1.zigEnd = p.2.zigStart) :
    ∀ p ∈ (xs.map fun s => Seg.withSource s (f s)).zip
        (xs.map fun s => Seg.withSource s (f s)).tail, p.1.zigEnd = p.2.zigStart := by sorry

/-! ## 折线 -/

theorem zigStart_mem_range (s : Seg P) :
    s.range.lo ≤ s.zigStart ∧ s.zigStart ≤ s.range.hi := by sorry

theorem zigEnd_mem_range (s : Seg P) :
    s.range.lo ≤ s.zigEnd ∧ s.zigEnd ≤ s.range.hi := by sorry

/-- 折线上相邻两段的值域重叠。 -/
theorem zigzag_adjacent_overlaps (z : Zigzag P) {i : Nat} {a b : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b) :
    overlaps a.range b.range := by sorry

/-- 折线上连续三段的公共交的两端，等于首末两段之交的两端。 -/
theorem zigzag_triple_bounds (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    max (max a.range.lo b.range.lo) c.range.lo = max a.range.lo c.range.lo ∧
      min (min a.range.hi b.range.hi) c.range.hi = min a.range.hi c.range.hi := by sorry

/-- 折线上连续三段有公共交，当且仅当首末两段重叠。 -/
theorem zigzag_triple_overlaps_iff (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    overlapsList a.range [b.range, c.range] ↔ overlaps a.range c.range := by sorry

/-- 折线上以向上段起头的连续三段有公共交，当且仅当第三段的高点不低于第一段的低点。 -/
theorem zigzag_triple_overlaps_iff_up (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hup : a.dir = .up) :
    overlapsList a.range [b.range, c.range] ↔ a.range.lo ≤ c.range.hi := by sorry

/-- 折线上以向下段起头的连续三段有公共交，当且仅当第三段的低点不高于第一段的高点。 -/
theorem zigzag_triple_overlaps_iff_down (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hdown : a.dir = .down) :
    overlapsList a.range [b.range, c.range] ↔ c.range.lo ≤ a.range.hi := by sorry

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
         else c.zigEnd ≤ a.zigStart) := by sorry

/-- 折线上相邻两段 `a`、`b` 相对中枢 `w` 的局部第三类事件：
买侧当且仅当 `b` 向下且 `b` 的终点严格高于核的上沿；卖侧当且仅当 `b` 向上且 `b` 的终点严格低于核的下沿。 -/
theorem zigzag_thirdEvent_iff (z : Zigzag P) (w : Chan.Defs.Center P)
    {i : Nat} {a b : Seg P}
    (ha : z.toAltSeq.items[i]? = some a)
    (hb : z.toAltSeq.items[i+1]? = some b) :
    (w.thirdBuyEvent a b ↔ b.dir = .down ∧ w.core.hi < b.zigEnd) ∧
    (w.thirdSellEvent a b ↔ b.dir = .up ∧ b.zigEnd < w.core.lo) := by sorry

/-! ## 来源下标的保序重标 -/

/-- 用同一个严格保序映射重标各段来源跨度的两端：来源的先后关系不变，
且重标后的段表与原段表满足 `Chan.Proofs.RealEndpoints.SameDirRange`。 -/
theorem reindex_source_chronology_and_shape
    (xs : List (Seg P)) (ρ : Nat ↪o Nat) :
    let ys := xs.map (fun s => Seg.withSource s
      ⟨ρ s.source.first, ρ s.source.last, ρ.monotone s.source.ordered⟩)
    (ys.Pairwise (fun a b => a.source.last ≤ b.source.first) ↔
     xs.Pairwise (fun a b => a.source.last ≤ b.source.first)) ∧
    Chan.Proofs.RealEndpoints.SameDirRange ys xs := by sorry

end Chan.Proofs.AltBasics
