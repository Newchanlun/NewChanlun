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

/-- 手给的四组三元组各自两两无包含，分类器分别返回上升、下降、顶和底。 -/
theorem fm31_four_shapes_pairwise_examples :
    (allThreeFree p0 p1 p2 ∧ classifyTriple p0 p1 p2 = some .rising) ∧
    (allThreeFree p2 p1 p0 ∧ classifyTriple p2 p1 p0 = some .falling) ∧
    (allThreeFree p0 p2 p1 ∧ classifyTriple p0 p2 p1 = some .top) ∧
    (allThreeFree p2 p0 p1 ∧ classifyTriple p2 p0 p1 = some .bottom) := by
  decide +kernel

/-- 对手给的三根 K 线 `low`、`high`、`low`，两对相邻 K 线均无包含，首尾满足 `hasInclusion`，分类器返回顶。 -/
theorem fm31_adjacent_not_pairwise :
    ¬ hasInclusion low high ∧ ¬ hasInclusion high low ∧ hasInclusion low low ∧
      classifyTriple low high low = some .top := by
  decide +kernel

def looseTop : LocalFractal (Fin 2) :=
  ⟨19, mlow, ⟨high, ⟨7, 7, by decide⟩, 88, 91⟩, mlow, .top, by decide⟩

def looseBottom : LocalFractal (Fin 2) :=
  ⟨21, mhigh, ⟨low, ⟨9, 9, by decide⟩, 55, 57⟩, mhigh, .bottom, by decide⟩

/-- 手填的 `looseTop` 和 `looseBottom` 的极值下标字段均大于各自中心合并项的原始来源末端；顶的极值价格等于包络上端且不低于下端，底的极值价格等于包络下端且不高于上端。 -/
theorem fm31_loose_fractal_extreme_examples :
    looseTop.middle.source.last < looseTop.extremeAt ∧
    looseTop.range.lo ≤ looseTop.extreme ∧ looseTop.extreme = looseTop.range.hi ∧
    looseBottom.middle.source.last < looseBottom.extremeAt ∧
    looseBottom.extreme = looseBottom.range.lo ∧ looseBottom.extreme ≤ looseBottom.range.hi := by
  decide +kernel

/-- 对手给的合并 K 线历史 `topHistory`，以合并中心下标 `1` 比较截至该下标的前缀与全列：`fm31MergedHasCenterAt` 由 `false` 变为 `true`，
`fm31MergedKindAt` 由 `none` 变为 `some .top`，`fm31MergedExtremeAt` 由 `none` 变为 `some 1`，
这三项各自给出延迟 `0` 的反例。 -/
theorem fm31_merged_center_zero_counterexample :
    1 + 0 < topHistory.length ∧
    fm31MergedHasCenterAt (topHistory.take (1 + 0 + 1)) 1 = false ∧
    fm31MergedHasCenterAt topHistory 1 = true ∧
    fm31MergedKindAt (topHistory.take (1 + 0 + 1)) 1 = none ∧
    fm31MergedKindAt topHistory 1 = some .top ∧
    fm31MergedExtremeAt (topHistory.take (1 + 0 + 1)) 1 = none ∧
    fm31MergedExtremeAt topHistory 1 = some 1 := by
  decide +kernel

/-- 对手给的合并 K 线历史 `topHistory`，以合并中心下标 `1` 比较截至该下标的前缀与全列：`fm31MergedCenterAt` 在前缀返回 `none`，
在全列返回的对象的种类为顶；`fm31MergedCountUpTo` 对中心下标不大于 `1` 的分型计数由 `0` 变为 `1`，两项读数各自给出延迟 `0` 的反例。 -/
theorem fm31_merged_full_count_zero_counterexample :
    1 + 0 < topHistory.length ∧
    fm31MergedCenterAt (topHistory.take (1 + 0 + 1)) 1 = none ∧
    (fm31MergedCenterAt topHistory 1).map LocalFractal.kind = some .top ∧
    fm31MergedCountUpTo (topHistory.take (1 + 0 + 1)) 1 = 0 ∧
    fm31MergedCountUpTo topHistory 1 = 1 := by
  decide +kernel

def rawTopHistory : History (Bar (Fin 2)) := [low, high, low]
def rawFour : History (Bar (Fin 2)) := [low, high, low, high]

/-- 对手给的原始 K 线历史 `rawTopHistory` 和手列的向上、向下两种初始包含策略，比较截至原始下标 `1` 的前缀与全历史：对中心合并项的原始来源末端为 `1` 的分型，
`fm31RawSettledHasCenterAtEnd` 由 `false` 变为 `true`，
`fm31RawSettledKindAtEnd` 由 `none` 变为 `some .top`，
`fm31RawSettledExtremeAtEnd` 由 `none` 变为 `some 1`；
`fm31RawSettledCountUpToEnd` 对中心合并项的原始来源末端不大于 `1` 的局部分型计数由 `0` 变为 `1`，这四项各自给出延迟 `0` 的反例。 -/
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

/-- 对手给的原始 K 线历史 `rawFour` 和手列的向上、向下两种初始包含策略，`fm31RawSettledFractalAtRightEnd` 先归并、去掉归并末项并扫描，
再按右根合并项的原始来源末端 `2` 读取分型；截至原始下标 `2` 的前缀返回 `none`，全历史返回的分型种类为顶，构成延迟 `0` 的反例。 -/
theorem fm31_raw_rightEnd_zero_counterexample :
    ∀ p ∈ ([⟨.up⟩, ⟨.down⟩] : List InitIncludePolicy),
      2 + 0 < rawFour.length ∧
      fm31RawSettledFractalAtRightEnd p (rawFour.take (2 + 0 + 1)) 2 = none ∧
      (fm31RawSettledFractalAtRightEnd p rawFour 2).map LocalFractal.kind = some .top := by
  decide +kernel

/-- 对手给的合并 K 线历史 `topHistory`，追加手给的 `mhigh` 后，扫描结果长度由 `1` 变为 `2`，输出下标 `0` 的读数不变，追加前的扫描结果是追加后的前缀，
反向前缀不成立；`topHistory` 去掉末项后扫描结果为空。 -/
theorem fm31_merged_append_prefix_example :
    (scanLocalFractals topHistory).length = 1 ∧
    (scanLocalFractals (topHistory ++ [mhigh])).length = 2 ∧
    (scanLocalFractals topHistory)[0]? = (scanLocalFractals (topHistory ++ [mhigh]))[0]? ∧
    scanLocalFractals topHistory <+: scanLocalFractals (topHistory ++ [mhigh]) ∧
    ¬ (scanLocalFractals (topHistory ++ [mhigh]) <+: scanLocalFractals topHistory) ∧
    scanLocalFractals topHistory.dropLast = [] := by
  decide +kernel

def rewriteFamily (k : Nat) : History (Bar (Fin 2)) := [low, high] ++ List.replicate k low

/-- 对手给的原始 K 线历史族 `rewriteFamily` 和手列的向上、向下两种初始包含策略，
`fm31RawOutputAt` 按输出序号 `0` 读取：`rewriteFamily 0` 的一根前缀与全历史均返回 `none`；
`rewriteFamily 1` 的延迟 `0` 和 `1` 分别截到原始下标 `0` 和 `1`，均返回 `none`，全历史读出的种类为顶；
`rewriteFamily 2` 的延迟 `2` 截到原始下标 `2`，此时与全历史读出的对象不同，右根原始来源跨度分别为 `(2, 2)` 和 `(2, 3)`。 -/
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

/-- 对手给的原始 K 线历史和手列的向上、向下两种初始包含策略，`rewriteFamily 1` 延到 `rewriteFamily 2` 时，直接归并扫描的原结果不是新结果的前缀，
归并去末项后再扫描则是；`rawFour` 追加 `low` 时，归并去末项后的扫描结果仅从追加前到追加后满足前缀关系。 -/
theorem fm31_raw_settled_prefix_dropLast_example :
    ∀ p ∈ ([⟨.up⟩, ⟨.down⟩] : List InitIncludePolicy),
      ¬ (rawBeforeDrop p (rewriteFamily 1) <+: rawBeforeDrop p (rewriteFamily 2)) ∧
      rawSettledScan p (rewriteFamily 1) <+: rawSettledScan p (rewriteFamily 2) ∧
      rawSettledScan p rawFour <+: rawSettledScan p (rawFour ++ [low]) ∧
      ¬ (rawSettledScan p (rawFour ++ [low]) <+: rawSettledScan p rawFour) := by
  decide +kernel

def settledPlacementInput : History (Bar (Fin 3)) := [p1, p2, p0, p1, p2]

/-- 对手给的原始 K 线历史 `settledPlacementInput` 和手列的向上、向下两种初始包含策略，归并后先去末项再扫描得到 `2` 个局部分型，
归并后先扫描再去掉扫描结果末项则剩 `1` 个。 -/
theorem fm31_raw_settled_dropLast_before_scan_example :
    ∀ p ∈ ([⟨.up⟩, ⟨.down⟩] : List InitIncludePolicy),
      (scanLocalFractals (klineNormalize p settledPlacementInput).dropLast).length = 2 ∧
      ((scanLocalFractals (klineNormalize p settledPlacementInput)).dropLast).length = 1 := by
  decide +kernel

def rewriteRaw : History (Bar (Fin 3)) := [p1, p2, p1]
def rewriteRawNext : History (Bar (Fin 3)) := rewriteRaw ++ [⟨0, 1, by decide⟩]

/-- 对手给的原始 K 线历史 `rewriteRaw`、其延拓 `rewriteRawNext` 和手列的向上、向下两种初始包含策略，
`fm31RawOutputAt` 在输出序号 `0` 的读数不同，右根低价和包络下端均由 `1` 变为 `0`；
按中心合并项的原始来源末端 `1` 读取，分型种类仍为顶，极值价格仍为 `2`。 -/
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
