module

public import Chan.Proofs.SegmentBasics

@[expose] public section

namespace Chan.Proofs.SegmentBasics

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenBridge Chan.Proofs.PenBasics Chan.Proofs.SegLand

universe u

variable {P : Type u} [LinearOrder P]

/-- 主配置下，在共端链、双向几何与每笔严格正宽（`hpos`）的前提下，对 `segmentTrace .main pens start` 的任意第 `j` 段 `s`，
`s` 被确认破坏当且仅当存在紧随其后的下一段 `s'`，二者原笔切片首尾相接且方向相反。 -/
theorem fm33_segmentTrace_main_confirmed_iff_has_successor_of_pos (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens)
    (hpos : ∀ p ∈ pens, p.range.lo < p.range.hi)
    (j : Nat) (s : Segment P)
    (hs : (segmentTrace .main pens start)[j]? = some s) :
    s.endedBy.isSome = true ↔
      ∃ s' : Segment P,
        (segmentTrace .main pens start)[j + 1]? = some s' ∧
        s.firstPen + 3 + s.more.length = s'.firstPen ∧
        s.a.dir ≠ s'.a.dir := by
  sorry

end Chan.Proofs.SegmentBasics
end
