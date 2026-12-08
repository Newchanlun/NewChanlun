import Chan.Proofs.FractalBasics
import ChanTest.FractalBasicsWitnesses

open Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path Chan.Defs.Alt
open Chan.Proofs.FractalBasics ChanTest.FractalBasicsWitnesses

def pu : InitIncludePolicy := ⟨.up⟩
def pd : InitIncludePolicy := ⟨.down⟩
def emptyM : History (MergedBar (Fin 2)) := []
def emptyR : History (Bar (Fin 2)) := []
-- 中心合并项跨两根原始 K 线：low, high, high, low
def wideMid : History (Bar (Fin 2)) := [low, high, high, low]
-- 末根并入右根：low, high, low, low
def tailMerge : History (Bar (Fin 2)) := [low, high, low, low]

-- fm31MergedCenterAt 边界
#eval ((fm31MergedCenterAt emptyM 0).map (·.first), (fm31MergedCenterAt topHistory 0).map (·.first),
  (fm31MergedCenterAt topHistory 1).map (·.first), (fm31MergedCenterAt topHistory 2).map (·.first),
  (fm31MergedCenterAt topHistory 9).map (·.first), (fm31MergedCenterAt [mlow, mhigh] 1).map (·.first))
-- fm31MergedHasCenterAt 边界
#eval (fm31MergedHasCenterAt emptyM 0, fm31MergedHasCenterAt topHistory 0,
  fm31MergedHasCenterAt topHistory 1, fm31MergedHasCenterAt topHistory 2, fm31MergedHasCenterAt topHistory 9)
-- fm31MergedKindAt / ExtremeAt 边界
example : fm31MergedKindAt topHistory 0 = none ∧ fm31MergedKindAt topHistory 1 = some .top ∧
  fm31MergedKindAt topHistory 2 = none ∧ fm31MergedKindAt emptyM 1 = none := by decide +kernel
#eval (fm31MergedExtremeAt emptyM 0, fm31MergedExtremeAt topHistory 0, fm31MergedExtremeAt topHistory 1,
  fm31MergedExtremeAt topHistory 2, fm31MergedExtremeAt (topHistory ++ [mhigh]) 2)
-- fm31MergedCountUpTo 边界
#eval (fm31MergedCountUpTo emptyM 5, fm31MergedCountUpTo topHistory 0, fm31MergedCountUpTo topHistory 1,
  fm31MergedCountUpTo topHistory 100, fm31MergedCountUpTo (topHistory ++ [mhigh]) 1,
  fm31MergedCountUpTo (topHistory ++ [mhigh]) 2)
-- fm31MergedOutputAt 边界
#eval ((fm31MergedOutputAt emptyM 0).map (·.first), (fm31MergedOutputAt topHistory 0).map (·.first),
  (fm31MergedOutputAt topHistory 1).map (·.first), ((fm31MergedOutputAt (topHistory ++ [mhigh]) 1).map (·.first)))

-- 原始侧：归并结果长度与来源
#eval ((klineNormalize pu wideMid).map (fun m => (m.source.first, m.source.last)),
  (klineNormalize pd wideMid).map (fun m => (m.source.first, m.source.last)),
  (klineNormalize pu tailMerge).map (fun m => (m.source.first, m.source.last)))
-- fm31RawSettledCenterAtEnd 边界（up/down）
#eval [pu, pd].map fun p =>
  ((fm31RawSettledCenterAtEnd p emptyR 0).map (·.first), (fm31RawSettledCenterAtEnd p rawTopHistory 0).map (·.first),
   (fm31RawSettledCenterAtEnd p rawTopHistory 1).map (·.first), (fm31RawSettledCenterAtEnd p rawTopHistory 2).map (·.first),
   (fm31RawSettledCenterAtEnd p rawTopHistory 99).map (·.first),
   (fm31RawSettledCenterAtEnd p wideMid 1).map (·.first), (fm31RawSettledCenterAtEnd p wideMid 2).map (·.first),
   (fm31RawSettledCenterAtEnd p [low, high] 1).map (·.first))
#eval [pu, pd].map fun p =>
  (fm31RawSettledHasCenterAtEnd p emptyR 0, fm31RawSettledHasCenterAtEnd p rawTopHistory 1,
   fm31RawSettledHasCenterAtEnd p wideMid 1, fm31RawSettledHasCenterAtEnd p wideMid 2,
   fm31RawSettledExtremeAtEnd p wideMid 2, fm31RawSettledExtremeAtEnd p rawTopHistory 0,
   fm31RawSettledExtremeAtEnd p tailMerge 1)
example : ∀ p ∈ [pu, pd], fm31RawSettledKindAtEnd p wideMid 2 = some .top ∧
  fm31RawSettledKindAtEnd p wideMid 1 = none ∧ fm31RawSettledKindAtEnd p emptyR 0 = none ∧
  fm31RawSettledKindAtEnd p tailMerge 1 = some .top := by decide +kernel
-- fm31RawOutputAt 边界
#eval [pu, pd].map fun p =>
  ((fm31RawOutputAt p emptyR 0).map (·.first), (fm31RawOutputAt p [low] 0).map (·.first),
   (fm31RawOutputAt p [low, high] 0).map (·.first), (fm31RawOutputAt p rawTopHistory 0).map (·.first),
   (fm31RawOutputAt p rawTopHistory 1).map (·.first),
   (fm31RawOutputAt p tailMerge 0).map (fun f => (f.right.source.first, f.right.source.last)))
-- fm31RawSettledCountUpToEnd 边界
#eval [pu, pd].map fun p =>
  (fm31RawSettledCountUpToEnd p emptyR 0, fm31RawSettledCountUpToEnd p rawTopHistory 0,
   fm31RawSettledCountUpToEnd p rawTopHistory 1, fm31RawSettledCountUpToEnd p rawTopHistory 50,
   fm31RawSettledCountUpToEnd p rawFour 1, fm31RawSettledCountUpToEnd p rawFour 2,
   fm31RawSettledCountUpToEnd p wideMid 1, fm31RawSettledCountUpToEnd p wideMid 2)
-- fm31RawSettledFractalAtRightEnd 边界
#eval [pu, pd].map fun p =>
  ((fm31RawSettledFractalAtRightEnd p emptyR 0).map (·.first),
   (fm31RawSettledFractalAtRightEnd p rawTopHistory 2).map (·.first),
   (fm31RawSettledFractalAtRightEnd p rawFour 1).map (·.first),
   (fm31RawSettledFractalAtRightEnd p rawFour 2).map (·.first),
   (fm31RawSettledFractalAtRightEnd p rawFour 3).map (·.first),
   (fm31RawSettledFractalAtRightEnd p tailMerge 2).map (·.first),
   (fm31RawSettledFractalAtRightEnd p tailMerge 3).map (·.first),
   (fm31RawSettledFractalAtRightEnd p (tailMerge ++ [high]) 3).map (·.first))

-- 见证数据复核
#eval (looseTop.extremeAt, looseTop.middle.source.last, looseBottom.extremeAt, looseBottom.middle.source.last,
  looseTop.extreme, looseTop.range.lo, looseTop.range.hi, looseBottom.extreme, looseBottom.range.lo, looseBottom.range.hi)
#eval ((scanLocalFractals topHistory).length, (scanLocalFractals (topHistory ++ [mhigh])).length,
  (scanLocalFractals topHistory.dropLast).length)
#eval [pu, pd].map fun p =>
  ((rawBeforeDrop p (rewriteFamily 1)).length, (rawBeforeDrop p (rewriteFamily 2)).length,
   (rawSettledScan p (rewriteFamily 1)).length, (rawSettledScan p (rewriteFamily 2)).length,
   (rawSettledScan p rawFour).length, (rawSettledScan p (rawFour ++ [low])).length)
#eval [pu, pd].map fun p =>
  ((klineNormalize p settledPlacementInput).length,
   (scanLocalFractals (klineNormalize p settledPlacementInput)).map (·.first),
   (scanLocalFractals (klineNormalize p settledPlacementInput).dropLast).map (·.first))
#eval [pu, pd].map fun p =>
  ((fm31RawOutputAt p rewriteRaw 0).map (fun f => (f.right.range.lo, f.right.range.hi, f.range.lo, f.range.hi)),
   (fm31RawOutputAt p rewriteRawNext 0).map (fun f => (f.right.range.lo, f.right.range.hi, f.range.lo, f.range.hi)),
   fm31RawSettledExtremeAtEnd p rewriteRaw 1, fm31RawSettledExtremeAtEnd p rewriteRawNext 1)
#eval [pu, pd].map fun p =>
  ((fm31RawOutputAt p ((rewriteFamily 2).take 3) 0).map (fun f => (f.right.source.first, f.right.source.last)),
   (fm31RawOutputAt p (rewriteFamily 2) 0).map (fun f => (f.right.source.first, f.right.source.last)),
   (fm31RawSettledFractalAtRightEnd p (rawFour.take 3) 2).map (·.first),
   (fm31RawSettledFractalAtRightEnd p rawFour 2).map (·.first))
