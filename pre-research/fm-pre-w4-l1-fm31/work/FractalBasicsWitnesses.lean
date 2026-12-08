module

public import Chan.Proofs.FractalBasics

namespace ChanTest.FractalBasicsWitnesses

open Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path Chan.Defs.Alt
open Chan.Proofs.FractalBasics

@[expose] public section

def low : Bar (Fin 2) := ⟨0, 0, by decide⟩
def high : Bar (Fin 2) := ⟨1, 1, by decide⟩
def mlow : MergedBar (Fin 2) := MergedBar.singleton low 0
def mhigh : MergedBar (Fin 2) := MergedBar.singleton high 1
def topHistory : History (MergedBar (Fin 2)) := [mlow, mhigh, mlow]

def p0 : Bar (Fin 3) := ⟨0, 0, by decide⟩
def p1 : Bar (Fin 3) := ⟨1, 1, by decide⟩
def p2 : Bar (Fin 3) := ⟨2, 2, by decide⟩

abbrev allThreeFree (a b c : Bar (Fin 3)) : Prop :=
  ¬ hasInclusion a b ∧ ¬ hasInclusion b c ∧ ¬ hasInclusion a c

/-- 两两无包含的定义域中，四种返回值均可出现。 -/
theorem fm31_four_shapes_pairwise_examples :
    (allThreeFree p0 p1 p2 ∧ classifyTriple p0 p1 p2 = some .rising) ∧
    (allThreeFree p2 p1 p0 ∧ classifyTriple p2 p1 p0 = some .falling) ∧
    (allThreeFree p0 p2 p1 ∧ classifyTriple p0 p2 p1 = some .top) ∧
    (allThreeFree p2 p0 p1 ∧ classifyTriple p2 p0 p1 = some .bottom) := by
  decide +kernel

/-- 相邻两对均无包含，首尾却可互相包含，仍可分类为顶。 -/
theorem fm31_adjacent_not_pairwise :
    ¬ hasInclusion low high ∧ ¬ hasInclusion high low ∧ hasInclusion low low ∧
      classifyTriple low high low = some .top := by
  decide +kernel

def looseTop : LocalFractal (Fin 2) :=
  ⟨19, mlow, ⟨high, ⟨7, 7, by decide⟩, 88, 91⟩, mlow, .top, by decide⟩

def looseBottom : LocalFractal (Fin 2) :=
  ⟨21, mhigh, ⟨low, ⟨9, 9, by decide⟩, 55, 57⟩, mhigh, .bottom, by decide⟩

/-- 手填顶、底分型的极值下标可超出中心跨度；极值价格仍等于包络的对应端点。 -/
theorem fm31_loose_fractal_extreme_examples :
    looseTop.middle.source.last < looseTop.extremeAt ∧
    looseTop.range.lo ≤ looseTop.extreme ∧ looseTop.extreme = looseTop.range.hi ∧
    looseBottom.middle.source.last < looseBottom.extremeAt ∧
    looseBottom.extreme = looseBottom.range.lo ∧ looseBottom.extreme ≤ looseBottom.range.hi := by
  decide +kernel

/-- 手填的合并序列截到下标 1 时没有顶分型；补上第 3 根后才有相应的三个中心读数。 -/
theorem fm31_merged_center_zero_counterexample :
    1 + 0 < topHistory.length ∧
    fm31MergedHasCenterAt (topHistory.take (1 + 0 + 1)) 1 = false ∧
    fm31MergedHasCenterAt topHistory 1 = true ∧
    fm31MergedKindAt (topHistory.take (1 + 0 + 1)) 1 = none ∧
    fm31MergedKindAt topHistory 1 = some .top ∧
    fm31MergedExtremeAt (topHistory.take (1 + 0 + 1)) 1 = none ∧
    fm31MergedExtremeAt topHistory 1 = some 1 := by
  decide +kernel

/-- 手填的合并序列只有在补上第 3 根后，中心 1 才能读到完整顶分型，累计数才由 0 变成 1。 -/
theorem fm31_merged_full_count_zero_counterexample :
    1 + 0 < topHistory.length ∧
    fm31MergedCenterAt (topHistory.take (1 + 0 + 1)) 1 = none ∧
    (fm31MergedCenterAt topHistory 1).map LocalFractal.kind = some .top ∧
    fm31MergedCountUpTo (topHistory.take (1 + 0 + 1)) 1 = 0 ∧
    fm31MergedCountUpTo topHistory 1 = 1 := by
  decide +kernel

def rawTopHistory : History (Bar (Fin 2)) := [low, high, low]
def rawFour : History (Bar (Fin 2)) := [low, high, low, high]

/-- 手给三根原始 K 线，两种初始方向下，中心来源末端 1 的四个读数都要等第 3 根。 -/
theorem fm31_raw_center_count_zero_counterexample :
    ∀ p ∈ ([⟨.up⟩, ⟨.down⟩] : List InitIncludePolicy),
      1 + 0 < rawTopHistory.length ∧
      fm31RawSettledHasCenterAtEnd p (rawTopHistory.take (1 + 0 + 1)) 1 = false ∧
      fm31RawSettledHasCenterAtEnd p rawTopHistory 1 = true ∧
      fm31RawSettledKindAtEnd p (rawTopHistory.take (1 + 0 + 1)) 1 = none ∧
      fm31RawSettledKindAtEnd p rawTopHistory 1 = some .top ∧
      fm31RawSettledExtremeAtEnd p (rawTopHistory.take (1 + 0 + 1)) 1 = none ∧
      fm31RawSettledExtremeAtEnd p rawTopHistory 1 = some 1 ∧
      fm31RawSettledCountUpToEnd p (rawTopHistory.take (1 + 0 + 1)) 1 = 0 ∧
      fm31RawSettledCountUpToEnd p rawTopHistory 1 = 1 := by
  decide +kernel

/-- 手给四根原始 K 线；读到右根末端 2 时尚无落定对象，再读一根才得到顶分型。 -/
theorem fm31_raw_rightEnd_zero_counterexample :
    ∀ p ∈ ([⟨.up⟩, ⟨.down⟩] : List InitIncludePolicy),
      2 + 0 < rawFour.length ∧
      fm31RawSettledFractalAtRightEnd p (rawFour.take (2 + 0 + 1)) 2 = none ∧
      (fm31RawSettledFractalAtRightEnd p rawFour 2).map LocalFractal.kind = some .top := by
  decide +kernel

/-- 对手填的合并序列，追加一根保留原先输出 0 处的顶并产生一个底，反向前缀不成立。 -/
theorem fm31_merged_append_prefix_example :
    (scanLocalFractals topHistory).length = 1 ∧
    (scanLocalFractals (topHistory ++ [mhigh])).length = 2 ∧
    (scanLocalFractals topHistory)[0]? = (scanLocalFractals (topHistory ++ [mhigh]))[0]? ∧
    scanLocalFractals topHistory <+: scanLocalFractals (topHistory ++ [mhigh]) ∧
    ¬ (scanLocalFractals (topHistory ++ [mhigh]) <+: scanLocalFractals topHistory) ∧
    scanLocalFractals topHistory.dropLast = [] := by
  decide +kernel

def rewriteFamily (k : Nat) : History (Bar (Fin 2)) := [low, high] ++ List.replicate k low

/-- 手给同价右根连续出现的原始历史。延迟 0 和 1 有首次出现的反例；延迟 2 时已报出的输出 0 的右根来源末端由 2 改为 3。 -/
theorem fm31_raw_output_span_rewrite_example :
    ∀ p ∈ ([⟨.up⟩, ⟨.down⟩] : List InitIncludePolicy),
      fm31RawOutputAt p ((rewriteFamily 0).take 1) 0 = none ∧
      fm31RawOutputAt p (rewriteFamily 0) 0 = none ∧
      0 + 0 < (rewriteFamily 1).length ∧
      fm31RawOutputAt p ((rewriteFamily 1).take (0 + 0 + 1)) 0 = none ∧
      0 + 1 < (rewriteFamily 1).length ∧
      fm31RawOutputAt p ((rewriteFamily 1).take (0 + 1 + 1)) 0 = none ∧
      (fm31RawOutputAt p (rewriteFamily 1) 0).map LocalFractal.kind = some .top ∧
      0 + 2 < (rewriteFamily 2).length ∧
      (fm31RawOutputAt p ((rewriteFamily 2).take (0 + 2 + 1)) 0).map
        (fun f => (f.right.source.first, f.right.source.last)) = some (2, 2) ∧
      (fm31RawOutputAt p (rewriteFamily 2) 0).map
        (fun f => (f.right.source.first, f.right.source.last)) = some (2, 3) ∧
      fm31RawOutputAt p ((rewriteFamily 2).take (0 + 2 + 1)) 0 ≠
        fm31RawOutputAt p (rewriteFamily 2) 0 := by
  decide +kernel

def rawBeforeDrop (p : InitIncludePolicy) (h : History (Bar (Fin 2))) :=
  scanLocalFractals (klineNormalize p h)
def rawSettledScan (p : InitIncludePolicy) (h : History (Bar (Fin 2))) :=
  scanLocalFractals (klineNormalize p h).dropLast

/-- 手给的原始历史延拓可改写未落定右根；先去末根再扫描则保序，反向在新增落定分型时失败。 -/
theorem fm31_raw_settled_prefix_dropLast_example :
    ∀ p ∈ ([⟨.up⟩, ⟨.down⟩] : List InitIncludePolicy),
      ¬ (rawBeforeDrop p (rewriteFamily 1) <+: rawBeforeDrop p (rewriteFamily 2)) ∧
      rawSettledScan p (rewriteFamily 1) <+: rawSettledScan p (rewriteFamily 2) ∧
      rawSettledScan p rawFour <+: rawSettledScan p (rawFour ++ [low]) ∧
      ¬ (rawSettledScan p (rawFour ++ [low]) <+: rawSettledScan p rawFour) := by
  decide +kernel

def settledPlacementInput : History (Bar (Fin 3)) := [p1, p2, p0, p1, p2]

/-- 手给五根原始 K 线，末根所在窗口单调。去合并末根不丢分型，去分型列表末项却会丢一个。 -/
theorem fm31_raw_settled_dropLast_before_scan_example :
    ∀ p ∈ ([⟨.up⟩, ⟨.down⟩] : List InitIncludePolicy),
      (scanLocalFractals (klineNormalize p settledPlacementInput).dropLast).length = 2 ∧
      ((scanLocalFractals (klineNormalize p settledPlacementInput)).dropLast).length = 1 := by
  decide +kernel

def rewriteRaw : History (Bar (Fin 3)) := [p1, p2, p1]
def rewriteRawNext : History (Bar (Fin 3)) := rewriteRaw ++ [⟨0, 1, by decide⟩]

/-- 手给的原始延拓改写末右根的低价，分型包络下端也随之改变；中心末端 1 的种类和极值不变。 -/
theorem fm31_raw_output_rewrites_while_projections_stay :
    ∀ p ∈ ([⟨.up⟩, ⟨.down⟩] : List InitIncludePolicy),
      fm31RawSettledKindAtEnd p rewriteRaw 1 = some .top ∧
      fm31RawSettledKindAtEnd p rewriteRawNext 1 = some .top ∧
      fm31RawSettledExtremeAtEnd p rewriteRaw 1 = some 2 ∧
      fm31RawSettledExtremeAtEnd p rewriteRawNext 1 = some 2 ∧
      (fm31RawOutputAt p rewriteRaw 0).map (fun f => f.right.range.lo) = some 1 ∧
      (fm31RawOutputAt p rewriteRawNext 0).map (fun f => f.right.range.lo) = some 0 ∧
      (fm31RawOutputAt p rewriteRaw 0).map (fun f => f.range.lo) = some 1 ∧
      (fm31RawOutputAt p rewriteRawNext 0).map (fun f => f.range.lo) = some 0 ∧
      fm31RawOutputAt p rewriteRaw 0 ≠ fm31RawOutputAt p rewriteRawNext 0 := by
  decide +kernel

end

end ChanTest.FractalBasicsWitnesses
