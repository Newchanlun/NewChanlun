module

public import Chan.Defs.Base.Fractal
public import Chan.Defs.Path.History

namespace Chan.Proofs.FractalBasics

open Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path

variable {P : Type*} [LinearOrder P]

@[expose] public section

/-- 四个方向形状由相邻两步的高、低端点严格升降给出，不约束首尾两根。 -/
abbrev tripleShape (a b c : Bar P) : TripleKind → Prop
  | .rising => a.strictUp b ∧ b.strictUp c
  | .falling => a.strictDown b ∧ b.strictDown c
  | .top => a.strictUp b ∧ b.strictDown c
  | .bottom => a.strictDown b ∧ b.strictUp c

/-- 分类器返回某种形状，当且仅当满足该形状的两步严格方向判据。 -/
theorem fm31_classifyTriple_eq_some_iff_shape (a b c : Bar P) (kind : TripleKind) :
    classifyTriple a b c = some kind ↔ tripleShape a b c kind := by sorry

/-- 相邻两对均无包含时，四种方向形状恰有一种成立。首尾无包含不是前提。 -/
theorem fm31_classifyTriple_adjacent_unique_shape (a b c : Bar P)
    (_hab : ¬ hasInclusion a b) (_hbc : ¬ hasInclusion b c) :
    ∃ kind, tripleShape a b c kind ∧
      ∀ other, tripleShape a b c other → other = kind := by sorry

/-- 任意合法局部分型的极值价格位于三根价格包络的闭区间内，包括扫描输出。 -/
theorem fm31_localFractal_extreme_in_range (f : LocalFractal P) :
    f.range.lo ≤ f.extreme ∧ f.extreme ≤ f.range.hi := by sorry

/-- 按合并 K 线下标找以该位置为中心的首个分型。未出现时返回无值。 -/
def fm31MergedCenterAt (h : History (MergedBar P)) (i : Nat) : Option (LocalFractal P) :=
  (scanLocalFractals h).find? fun f => f.center == i

/-- 是否有分型以指定合并 K 线下标为中心。 -/
def fm31MergedHasCenterAt (h : History (MergedBar P)) (i : Nat) : Bool :=
  (fm31MergedCenterAt h i).isSome

/-- 指定合并中心下标处的分型种类。 -/
def fm31MergedKindAt (h : History (MergedBar P)) (i : Nat) : Option FractalKind :=
  (fm31MergedCenterAt h i).map LocalFractal.kind

/-- 指定合并中心下标处的极值价格，不读取极值的原始下标。 -/
def fm31MergedExtremeAt (h : History (MergedBar P)) (i : Nat) : Option P :=
  (fm31MergedCenterAt h i).map LocalFractal.extreme

/-- 按分型输出序号读取整个分型，未出现时返回无值。 -/
def fm31MergedOutputAt (h : History (MergedBar P)) (j : Nat) : Option (LocalFractal P) :=
  (scanLocalFractals h)[j]?

/-- 读取整段输入的分型总数。时间参数只用于选择比较前缀，不截断查询结果。 -/
def fm31MergedCount (h : History (MergedBar P)) (_ : Nat) : Nat :=
  (scanLocalFractals h).length

/-- 输入是原始 K 线，归并后仍按合并中心下标查是否存在，不按原始下标找中心。 -/
def fm31RawHasCenterAt (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) : Bool :=
  fm31MergedHasCenterAt (klineNormalize p h) i

/-- 输入是原始 K 线，归并后按合并中心下标读分型种类。 -/
def fm31RawKindAt (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option FractalKind :=
  fm31MergedKindAt (klineNormalize p h) i

/-- 输入是原始 K 线，归并后按合并中心下标读极值价格。 -/
def fm31RawExtremeAt (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) : Option P :=
  fm31MergedExtremeAt (klineNormalize p h) i

/-- 输入是原始 K 线，归并后按分型输出序号读整个分型。 -/
def fm31RawOutputAt (p : InitIncludePolicy) (h : History (Bar P)) (j : Nat) :
    Option (LocalFractal P) :=
  fm31MergedOutputAt (klineNormalize p h) j

/-- 输入是原始 K 线，读取归并并扫描之后得到的分型总数。 -/
def fm31RawCount (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) : Nat :=
  fm31MergedCount (klineNormalize p h) i

/-- 合并历史到达位置 i 的后一根后，截短与完整历史对中心是否存在的读数相同。 -/
theorem fm31_merged_hasCenter_causal_one :
    DelayedCausal (fm31MergedHasCenterAt (P := P)) 1 := by sorry

/-- 合并历史到达位置 i 的后一根后，截短与完整历史对分型种类的读数相同。 -/
theorem fm31_merged_kind_causal_one :
    DelayedCausal (fm31MergedKindAt (P := P)) 1 := by sorry

/-- 合并历史到达位置 i 的后一根后，截短与完整历史对极值价格的读数相同。 -/
theorem fm31_merged_extreme_causal_one :
    DelayedCausal (fm31MergedExtremeAt (P := P)) 1 := by sorry

/-- 价格至少有两个不同值时，按分型输出序号读整个分型不存在统一的有限延迟。 -/
theorem fm31_merged_output_unbounded [Nontrivial P] (k : Nat) :
    ¬ DelayedCausal (fm31MergedOutputAt (P := P)) k := by sorry

/-- 价格至少有两个不同值时，整段合并历史的分型总数不存在统一的有限延迟。 -/
theorem fm31_merged_count_unbounded [Nontrivial P] (k : Nat) :
    ¬ DelayedCausal (fm31MergedCount (P := P)) k := by sorry

/-- 价格至少有两个不同值时，任一初始方向下，按合并中心读是否存在不满足任何固定的原始步延迟。 -/
theorem fm31_raw_hasCenter_unbounded [Nontrivial P] (p : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm31RawHasCenterAt (P := P) p) k := by sorry

/-- 价格至少有两个不同值时，任一初始方向下，按合并中心读种类不满足任何固定的原始步延迟。 -/
theorem fm31_raw_kind_unbounded [Nontrivial P] (p : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm31RawKindAt (P := P) p) k := by sorry

/-- 价格至少有两个不同值时，任一初始方向下，按合并中心读极值不满足任何固定的原始步延迟。 -/
theorem fm31_raw_extreme_unbounded [Nontrivial P] (p : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm31RawExtremeAt (P := P) p) k := by sorry

/-- 价格至少有两个不同值时，任一初始方向下，按输出序号读整个分型不满足任何固定的原始步延迟。 -/
theorem fm31_raw_output_unbounded [Nontrivial P] (p : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm31RawOutputAt (P := P) p) k := by sorry

/-- 价格至少有两个不同值时，任一初始方向下，整段分型总数不满足任何固定的原始步延迟。 -/
theorem fm31_raw_count_unbounded [Nontrivial P] (p : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm31RawCount (P := P) p) k := by sorry

end

end Chan.Proofs.FractalBasics
