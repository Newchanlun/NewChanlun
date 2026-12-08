module

public import Chan.Proofs.KlineBasicsDelay

@[expose] public section

namespace ChanTest.KlineBasicsWitnesses

open Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.KlineBasics

/-- 相同的双价 K 线之后，按初始方向追加能改变首项端点的单价线。 -/
def fm30DelayRewriteHistory (d : Dir) (k : Nat) : History (Bar (Fin 2)) :=
  List.replicate (k + 1) ⟨0, 1, by decide +kernel⟩ ++
    [if d = .up then ⟨1, 1, by decide +kernel⟩ else ⟨0, 0, by decide +kernel⟩]

/-- 只有一个价格也能构造任意长度的包含链。 -/
def fm30DelaySpanHistory (k : Nat) : History (Bar (Fin 1)) :=
  List.replicate (k + 2) ⟨0, 0, by decide +kernel⟩

/-- 相同的单价线之后追加严格在上方的单价线。 -/
def fm30DelayGrowHistory (k : Nat) : History (Bar (Fin 2)) :=
  List.replicate (k + 1) ⟨0, 0, by decide +kernel⟩ ++ [⟨1, 1, by decide +kernel⟩]

/-- 两种初始方向下，给定的四种延迟都允许未来改写已存在的首项值域。 -/
theorem fm30Delay_range_rewrite_witness :
    ∀ d ∈ [Dir.up, Dir.down], ∀ k ∈ [0, 1, 4, 16],
      let h := fm30DelayRewriteHistory d k
      0 + k < h.length ∧
      fm30DelayRangeAt ⟨d⟩ (h.take (0 + k + 1)) 0 = some (0, 1) ∧
      fm30DelayRangeAt ⟨d⟩ h 0 = (if d = .up then some (1, 1) else some (0, 0)) ∧
      ¬ DelayedCausalOn [h] (fm30DelayRangeAt ⟨d⟩) k := by
  decide +kernel

/-- 两种初始方向下，给定的四种延迟都允许未来延长已存在的首项来源跨度。 -/
theorem fm30Delay_span_rewrite_witness :
    ∀ d ∈ [Dir.up, Dir.down], ∀ k ∈ [0, 1, 4, 16],
      let h := fm30DelaySpanHistory k
      0 + k < h.length ∧
      fm30DelaySpanAt ⟨d⟩ (h.take (0 + k + 1)) 0 = some (0, k) ∧
      fm30DelaySpanAt ⟨d⟩ h 0 = some (0, k + 1) ∧
      ¬ DelayedCausalOn [h] (fm30DelaySpanAt ⟨d⟩) k := by
  decide +kernel

/-- 两种初始方向下，给定的四种延迟都允许未来新增一根合并 K 线。 -/
theorem fm30Delay_count_growth_witness :
    ∀ d ∈ [Dir.up, Dir.down], ∀ k ∈ [0, 1, 4, 16],
      let h := fm30DelayGrowHistory k
      0 + k < h.length ∧
      fm30DelayOutputCount ⟨d⟩ (h.take (0 + k + 1)) 0 = 1 ∧
      fm30DelayOutputCount ⟨d⟩ h 0 = 2 ∧
      ¬ DelayedCausalOn [h] (fm30DelayOutputCount ⟨d⟩) k := by
  decide +kernel

/-- 两种初始方向下，样本内的原始归属零延迟，且确实有两个不同归属下标。 -/
theorem fm30Delay_owner_zero_witness :
    ∀ d ∈ [Dir.up, Dir.down],
      let h := fm30DelayGrowHistory 1 ++ [⟨1, 1, by decide +kernel⟩]
      DelayedCausalOn [h] (fm30DelayOwnerAt ⟨d⟩) 0 ∧
      (List.range h.length).map (fm30DelayOwnerAt ⟨d⟩ h) =
        [some 0, some 0, some 1, some 1] := by
  decide +kernel

end ChanTest.KlineBasicsWitnesses
