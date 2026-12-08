module

public import Fm31Stmts

namespace Chan.Proofs.FractalBasics

open Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path

variable {P : Type*} [LinearOrder P]

@[expose] public section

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

end

end Chan.Proofs.FractalBasics
