module

public import Chan.Defs.Base.Kline

@[expose] public section

namespace Chan.Proofs.KlineBasics

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path

variable {P Q : Type _} [LinearOrder P] [LinearOrder Q]

/-! ## 辅助定义 -/

/-- 合并 K 线在严格换价下的像：只换值域，来源跨度与极值下标不变。 -/
def mapMergedBar (f : OrderEmb P Q) (b : MergedBar P) : MergedBar Q :=
  ⟨mapBarEmb f b.range, b.source, b.lowAt, b.highAt⟩

/-- 从规范化输出读出下一次包含合并要用的方向：输出不足两项时取初始方向，
否则比较末两项的高点。 -/
def lastDir (policy : InitIncludePolicy) (out : List (MergedBar P)) : Dir :=
  match out.reverse with
  | a :: prev :: _ => if prev.range.hi < a.range.hi then .up else .down
  | _ => policy.initial

end Chan.Proofs.KlineBasics
