module

public import Chan.Proofs.KlineBasics
public import Chan.Proofs.HistoryBasics

@[expose] public section

namespace Chan.Proofs.KlineBasics

open Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path

variable {P : Type*} [LinearOrder P]

/-- 按原始下标读覆盖该根的首个合并项下标，找不到时返回无值。 -/
def fm30DelayOwnerAt (policy : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option Nat :=
  (klineNormalize policy h).findIdx? fun a =>
    decide (a.source.first ≤ i ∧ i ≤ a.source.last)

/-- 按合并输出下标读值域端点，尚无该项时返回无值。 -/
def fm30DelayRangeAt (policy : InitIncludePolicy) (h : History (Bar P)) (j : Nat) :
    Option (P × P) :=
  ((klineNormalize policy h)[j]?).map fun a => (a.range.lo, a.range.hi)

/-- 按合并输出下标读闭来源跨度，尚无该项时返回无值。 -/
def fm30DelaySpanAt (policy : InitIncludePolicy) (h : History (Bar P)) (j : Nat) :
    Option (Nat × Nat) :=
  ((klineNormalize policy h)[j]?).map fun a => (a.source.first, a.source.last)

/-- 读所给历史的整列合并项根数，观察下标不参与计数。 -/
def fm30DelayOutputCount (policy : InitIncludePolicy) (h : History (Bar P)) (_i : Nat) : Nat :=
  (klineNormalize policy h).length

/-- 任一初始方向下，原始 K 线一到达，其所属合并项的下标即固定。 -/
theorem fm30DelayOwnerAt_causal_zero (policy : InitIncludePolicy) :
    DelayedCausal (fm30DelayOwnerAt (P := P) policy) 0 := by sorry

/-- 价格至少有两个不同值时，任一初始方向的输出值域都没有统一的有限确认延迟。 -/
theorem fm30DelayRangeAt_unbounded [Nontrivial P] (policy : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm30DelayRangeAt (P := P) policy) k := by sorry

/-- 价格类型非空时，任一初始方向的闭来源跨度都没有统一的有限确认延迟。 -/
theorem fm30DelaySpanAt_unbounded [Nonempty P] (policy : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm30DelaySpanAt (P := P) policy) k := by sorry

/-- 价格至少有两个不同值时，任一初始方向的整列输出根数都没有统一的有限确认延迟。 -/
theorem fm30DelayOutputCount_unbounded [Nontrivial P]
    (policy : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm30DelayOutputCount (P := P) policy) k := by sorry

end Chan.Proofs.KlineBasics
