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

/-- 统计合并中心下标不晚于 `i` 的局部分型总数。 -/
def fm31MergedCountUpTo (h : History (MergedBar P)) (i : Nat) : Nat :=
  ((scanLocalFractals h).filter fun f => decide (f.center ≤ i)).length

/-- 输入是原始 K 线，归并并扫描后按中心合并项的原始来源末端 `i` 查找局部分型。 -/
def fm31RawSettledCenterAtEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option (LocalFractal P) :=
  (scanLocalFractals (klineNormalize p h)).find? fun f => f.middle.source.last == i

/-- 原始 K 线历史上，是否存在中心合并项恰在原始下标 `i` 结束的局部分型。 -/
def fm31RawSettledHasCenterAtEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) : Bool :=
  (fm31RawSettledCenterAtEnd p h i).isSome

/-- 原始 K 线历史上，中心合并项恰在原始下标 `i` 结束的局部分型种类。 -/
def fm31RawSettledKindAtEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option FractalKind :=
  (fm31RawSettledCenterAtEnd p h i).map LocalFractal.kind

/-- 原始 K 线历史上，中心合并项恰在原始下标 `i` 结束的局部分型极值价格。 -/
def fm31RawSettledExtremeAtEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option P :=
  (fm31RawSettledCenterAtEnd p h i).map LocalFractal.extreme

/-- 按分型输出序号读取整个分型，未出现时返回无值。 -/
def fm31MergedOutputAt (h : History (MergedBar P)) (j : Nat) : Option (LocalFractal P) :=
  (scanLocalFractals h)[j]?

/-- 输入是原始 K 线，归并后按分型输出序号读整个分型。 -/
def fm31RawOutputAt (p : InitIncludePolicy) (h : History (Bar P)) (j : Nat) :
    Option (LocalFractal P) :=
  fm31MergedOutputAt (klineNormalize p h) j

/-- 原始 K 线历史上，统计中心合并项原始来源末端不晚于 `i` 的局部分型总数。 -/
def fm31RawSettledCountUpToEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) : Nat :=
  ((scanLocalFractals (klineNormalize p h)).filter fun f =>
    decide (f.middle.source.last ≤ i)).length

/-- 合并历史到达位置 i 的后一根后，截短与完整历史对中心是否存在的读数相同。 -/
theorem fm31_merged_hasCenter_causal_one :
    DelayedCausal (fm31MergedHasCenterAt (P := P)) 1 := by sorry

/-- 合并历史到达位置 i 的后一根后，截短与完整历史对分型种类的读数相同。 -/
theorem fm31_merged_kind_causal_one :
    DelayedCausal (fm31MergedKindAt (P := P)) 1 := by sorry

/-- 合并历史到达位置 i 的后一根后，截短与完整历史对极值价格的读数相同。 -/
theorem fm31_merged_extreme_causal_one :
    DelayedCausal (fm31MergedExtremeAt (P := P)) 1 := by sorry

/-- 合并 K 线历史上，已产出的第 `j` 个局部分型在任意延拓中保持同一输出下标与全部字段。 -/
theorem fm31_merged_output_append (xs ys : History (MergedBar P))
    (j : Nat) (f : LocalFractal P)
    (_hf : (scanLocalFractals xs)[j]? = some f) :
    (scanLocalFractals (xs ++ ys))[j]? = some f := by sorry

/-- 合并历史到达位置 `i` 的后一根后，中心不晚于 `i` 的累计分型数与完整历史相同。 -/
theorem fm31_merged_countUpTo_causal_one :
    DelayedCausal (fm31MergedCountUpTo (P := P)) 1 := by sorry

/-- 任一初始方向下，原始下标 `i` 后已有一根时，中心恰在 `i` 结束的分型是否存在与全历史相同。 -/
theorem fm31_raw_settled_hasCenter_causal_one (p : InitIncludePolicy) :
    DelayedCausal (fm31RawSettledHasCenterAtEnd (P := P) p) 1 := by sorry

/-- 任一初始方向下，原始下标 `i` 后已有一根时，中心恰在 `i` 结束的分型种类与全历史相同。 -/
theorem fm31_raw_settled_kind_causal_one (p : InitIncludePolicy) :
    DelayedCausal (fm31RawSettledKindAtEnd (P := P) p) 1 := by sorry

/-- 任一初始方向下，原始下标 `i` 后已有一根时，中心恰在 `i` 结束的分型极值价格与全历史相同。 -/
theorem fm31_raw_settled_extreme_causal_one (p : InitIncludePolicy) :
    DelayedCausal (fm31RawSettledExtremeAtEnd (P := P) p) 1 := by sorry

/-- 价格至少有两个不同值时，任一初始方向下，按输出序号读整个分型不满足任何固定的原始步延迟。 -/
theorem fm31_raw_output_unbounded [Nontrivial P] (p : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm31RawOutputAt (P := P) p) k := by sorry

/-- 任一初始方向下，原始下标 `i` 后已有一根时，中心来源末端不晚于 `i` 的累计分型数与全历史相同。 -/
theorem fm31_raw_settled_countUpToEnd_causal_one (p : InitIncludePolicy) :
    DelayedCausal (fm31RawSettledCountUpToEnd (P := P) p) 1 := by sorry

/-- 去掉当前归并输出的末项再扫描，按右根合并项的原始来源末端 `i` 读取完整局部分型。 -/
def fm31RawSettledFractalAtRightEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option (LocalFractal P) :=
  (scanLocalFractals (klineNormalize p h).dropLast).find? fun f => f.right.source.last == i

/-- 合并历史到达位置 `i` 的后一根后，以 `i` 为中心的完整分型对象与完整历史相同。 -/
theorem fm31_merged_center_causal_one :
    DelayedCausal (fm31MergedCenterAt (P := P)) 1 := by sorry

/-- 合并 K 线历史上，已有分型列表是任意延拓后分型列表的前缀。 -/
theorem fm31_merged_scan_append_prefix (xs ys : History (MergedBar P)) :
    scanLocalFractals xs <+: scanLocalFractals (xs ++ ys) := by sorry

/-- 任一初始方向下，右根来源末端 `i` 后已有一根时，已落定完整分型对象与全历史相同。 -/
theorem fm31_raw_settled_fractal_at_rightEnd_causal_one (p : InitIncludePolicy) :
    DelayedCausal (fm31RawSettledFractalAtRightEnd (P := P) p) 1 := by sorry

/-- 任一初始方向下，去掉未落定末项后扫描得到的已落定分型列表在任意延拓中作为前缀保持不变。 -/
theorem fm31_raw_settled_scan_append_prefix (p : InitIncludePolicy)
    (xs ys : History (Bar P)) :
    scanLocalFractals (klineNormalize p xs).dropLast <+:
      scanLocalFractals (klineNormalize p (xs ++ ys)).dropLast := by sorry

/-- 顶分型的极值价格是三根价格包络的上端，底分型的极值价格是下端。 -/
theorem fm31_localFractal_extreme_eq_endpoint (f : LocalFractal P) :
    f.extreme = (match f.kind with | .top => f.range.hi | .bottom => f.range.lo) := by sorry

end

end Chan.Proofs.FractalBasics
