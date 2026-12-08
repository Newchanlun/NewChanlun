module

public import Chan.Proofs.KlineBasics
public import Chan.Proofs.HistoryBasics

@[expose] public section

namespace Chan.Proofs.KlineBasics

open Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path

variable {P : Type*} [LinearOrder P]

/-- 按原始下标读取恰在该处结束的已落定合并项的低、高价，没有则返回无值。 -/
def fm30SettledRangeAtEnd (policy : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option (P × P) :=
  (((klineNormalize policy h).dropLast).find? fun a => a.source.last == i).map
    fun a => (a.range.lo, a.range.hi)

/-- 读过来源末端后的第一根，就固定该下标的落定值域读数。 -/
theorem fm30SettledRangeAtEnd_causal_one (policy : InitIncludePolicy) :
    DelayedCausal (fm30SettledRangeAtEnd (P := P) policy) 1 := by sorry

/-- 价格至少有两个不同值时，只读到来源末端不足以固定落定值域读数。 -/
theorem fm30SettledRangeAtEnd_not_causal_zero [Nontrivial P] (policy : InitIncludePolicy) :
    ¬ DelayedCausal (fm30SettledRangeAtEnd (P := P) policy) 0 := by sorry

/-- 已落定项在任意延拓中保持同一输出下标与全部字段。 -/
theorem fm30Settled_getElem_append (policy : InitIncludePolicy) (xs ys : History (Bar P))
    (j : Nat) (a : MergedBar P)
    (ha : (klineNormalize policy xs).dropLast[j]? = some a) :
    (klineNormalize policy (xs ++ ys)).dropLast[j]? = some a := by sorry

/-- 已落定项在读到来源末端时尚未落定，下一根到来时在同一输出下标落定。 -/
theorem fm30Settled_getElem_end_window (policy : InitIncludePolicy) (h : History (Bar P))
    (j : Nat) (a : MergedBar P)
    (ha : (klineNormalize policy h).dropLast[j]? = some a) :
    a.source.last + 1 < h.length ∧
      (klineNormalize policy (h.take (a.source.last + 1))).dropLast[j]? = none ∧
      (klineNormalize policy (h.take (a.source.last + 2))).dropLast[j]? = some a := by sorry

end Chan.Proofs.KlineBasics
