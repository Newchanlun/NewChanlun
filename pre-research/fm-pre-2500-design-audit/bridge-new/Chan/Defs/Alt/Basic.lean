module

public import Chan.Defs.Path.Symmetry
public import Mathlib.Data.List.Chain

@[expose] public section

namespace Chan.Defs.Alt

open Chan.Defs.Order Chan.Defs.Path
variable {P Q : Type _} [LinearOrder P] [LinearOrder Q]

/-- 段的方向只有上和下两种。
[067:16] 以向上笔开始的线段，可以用笔的序列表示：S1X1S2X2S3X3…SnXn。容易证明，任何Si与Si+1之间，一定有重合区间。而考察序列X1X2…Xn，该序列中， Xi与Xi+1之间并不一定有重合区间，因此，这序列更能代表线段的性质。 -/
inductive Dir where
  | up | down
  deriving DecidableEq

/-- 多空互换。 -/
def Dir.flip : Dir → Dir
  | .up => .down
  | .down => .up

/-- 来源跨度使用闭索引，保留原始位置。
[070:48] 没有人规定分段的结束位置一定是最高、最低的，关键要有至少三笔，因为从37开始到最高的位置，没有三笔，所以不能认为线段已经完成。 -/
structure Span where
  first : Nat
  last : Nat
  ordered : first ≤ last
  deriving DecidableEq

/-- 两个来源跨度的最小共同包络。 -/
def Span.join (a b : Span) : Span :=
  ⟨min a.first b.first, max a.last b.last,
    Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans a.ordered (Nat.le_max_left _ _))⟩

/-- 走势方向不决定内部极值出现在哪个时刻。
`dir` 保持起笔方向（#2320 裁定一）；`entry` 与 `exit` 记录该段真实入口价与出口价，
并由 `entryInside` 与 `exitInside` 保证两者均落入全段区间 `range` 内。
真实端点的共端以基底真实共端为前提。
[070:48] 没有人规定分段的结束位置一定是最高、最低的，关键要有至少三笔，因为从37开始到最高的位置，没有三笔，所以不能认为线段已经完成。 -/
structure Seg (P : Type _) [LinearOrder P] where
  dir : Dir
  range : Bar P
  source : Span
  entry : P
  exit : P
  entryInside : range.lo ≤ entry ∧ entry ≤ range.hi
  exitInside : range.lo ≤ exit ∧ exit ≤ range.hi
  deriving DecidableEq

/-- 由真实入口价与出口价派生的净价格方向：严格升取 `some .up`，严格降取 `some .down`，平端（`entry = exit`）取 `none`。
该方向完全由真实端价决定，不回退读取起笔方向 `Seg.dir`。 -/
def Seg.priceDir? (s : Seg P) : Option Dir :=
  if s.entry < s.exit then some .up
  else if s.exit < s.entry then some .down
  else none

/-- 反序改变方向、价格区间与真实端价，不改变来源。 -/
def dualSeg (s : Seg P) : Seg (OrderDual P) :=
  ⟨s.dir.flip, dualBar s.range, s.source,
    OrderDual.toDual s.entry, OrderDual.toDual s.exit,
    ⟨OrderDual.toDual_le_toDual.mpr s.entryInside.2,
     OrderDual.toDual_le_toDual.mpr s.entryInside.1⟩,
    ⟨OrderDual.toDual_le_toDual.mpr s.exitInside.2,
     OrderDual.toDual_le_toDual.mpr s.exitInside.1⟩⟩

/-- 换价保持段方向、跨度与真实端价序关系。 -/
def Seg.mapEmb (f : OrderEmb P Q) (s : Seg P) : Seg Q :=
  ⟨s.dir, mapBarEmb f s.range, s.source, f.apply s.entry, f.apply s.exit,
    ⟨(f.le_iff _ _).mpr s.entryInside.1, (f.le_iff _ _).mpr s.entryInside.2⟩,
    ⟨(f.le_iff _ _).mpr s.exitInside.1, (f.le_iff _ _).mpr s.exitInside.2⟩⟩

/-- 只要求相邻段反向，不预设端点相接或三段公共交。
[067:16] 以向上笔开始的线段，可以用笔的序列表示：S1X1S2X2S3X3…SnXn。容易证明，任何Si与Si+1之间，一定有重合区间。而考察序列X1X2…Xn，该序列中， Xi与Xi+1之间并不一定有重合区间，因此，这序列更能代表线段的性质。
[070:48] 没有人规定分段的结束位置一定是最高、最低的，关键要有至少三笔，因为从37开始到最高的位置，没有三笔，所以不能认为线段已经完成。 -/
structure AltSeq (P : Type _) [LinearOrder P] where
  items : List (Seg P)
  alternating : items.IsChain (fun a b => a.dir ≠ b.dir)
  deriving DecidableEq

/-- 整条序列同时取对偶，顺序不变。 -/
def dualAltSeq (s : AltSeq P) : AltSeq (OrderDual P) :=
  ⟨s.items.map dualSeg, List.isChain_map_of_isChain dualSeg (by
    intro a b h
    change a.dir.flip ≠ b.dir.flip
    cases ha : a.dir <;> cases hb : b.dir <;> simp_all [Dir.flip]) s.alternating⟩

/-- 逐段严格换价保留交替关系。
[067:16] 以向上笔开始的线段，可以用笔的序列表示：S1X1S2X2S3X3…SnXn。容易证明，任何Si与Si+1之间，一定有重合区间。而考察序列X1X2…Xn，该序列中， Xi与Xi+1之间并不一定有重合区间，因此，这序列更能代表线段的性质。 -/
def AltSeq.mapEmb (f : OrderEmb P Q) (s : AltSeq P) : AltSeq Q :=
  ⟨s.items.map (Seg.mapEmb f), List.isChain_map_of_isChain (Seg.mapEmb f) (fun _ _ h => h) s.alternating⟩


/-- 从显式段首尾价、包络及来源构造段。旧表示只保留方向、包络与来源。 -/
def Seg.ofBounds (d : Dir) (r : Bar P) (sp : Span) (_en _ex : P)
    (_he : r.lo ≤ _en ∧ _en ≤ r.hi) (_hx : r.lo ≤ _ex ∧ _ex ≤ r.hi) : Seg P :=
  ⟨d,r,sp,_en,_ex,_he,_hx⟩

end Chan.Defs.Alt
