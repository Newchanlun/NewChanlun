module

public import Chan.Defs.Base.Pen
public import Chan.Defs.Path.History

namespace Chan.Proofs.PenBasics

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path

variable {P : Type*} [LinearOrder P]

@[expose] public section

/-! ## 辅助定义：价格序链与笔读数 -/

/-- 价格类型中存在四个严格递增的值，用于构造满足分型区间不相交条件的笔见证。 -/
def fm32HasFourOrdered (P : Type*) [LinearOrder P] : Prop :=
  ∃ p₀ p₁ p₂ p₃ : P, p₀ < p₁ ∧ p₁ < p₂ ∧ p₂ < p₃

/-- 价格类型中存在六个严格递增的值，用于构造任意规则下跨任意步数抹除已成笔的见证。 -/
def fm32HasSixOrdered (P : Type*) [LinearOrder P] : Prop :=
  ∃ p₀ p₁ p₂ p₃ p₄ p₅ : P, p₀ < p₁ ∧ p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < p₄ ∧ p₄ < p₅

/-- 合并 K 线历史的全相邻成笔条件：整列无包含，且扫描得到的局部分型相邻两两满足 `ValidPenPair`。 -/
abbrev fm32AllAdjValid (r : PenRule) (h : History (MergedBar P)) : Prop :=
  IsInclusionFree h ∧ (scanLocalFractals h).IsChain (ValidPenPair r h)

/-- 原始 K 线历史经归并后的全相邻成笔条件：归并结果的局部分型相邻两两满足 `ValidPenPair`。 -/
abbrev fm32RawAllAdjValid (policy : InitIncludePolicy) (r : PenRule) (h : History (Bar P)) : Prop :=
  (scanLocalFractals (klineNormalize policy h)).IsChain (ValidPenPair r (klineNormalize policy h))

/-- 原始 K 线历史经归并并去掉末项后的全相邻成笔条件。 -/
abbrev fm32RawSettledAllAdjValid (policy : InitIncludePolicy) (r : PenRule)
    (h : History (Bar P)) : Prop :=
  (scanLocalFractals (klineNormalize policy h).dropLast).IsChain
    (ValidPenPair r (klineNormalize policy h).dropLast)

/-- 合并 K 线历史上的第 `j` 笔（从零起算），越界返回 `none`。 -/
def fm32MergedPenAt (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P)) (j : Nat) :
    Option (Pen P) :=
  (parsePens r h tie)[j]?

/-- 合并 K 线历史上去掉末一笔后的第 `j` 笔（从零起算），越界返回 `none`。 -/
def fm32MergedSettledPenAt (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P))
    (j : Nat) : Option (Pen P) :=
  (parsePens r h tie).dropLast[j]?

/-- 原始 K 线历史经归并解析后的第 `j` 笔（从零起算），越界返回 `none`。 -/
def fm32RawPenAt (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (h : History (Bar P)) (j : Nat) : Option (Pen P) :=
  fm32MergedPenAt r tie (klineNormalize policy h) j

/-- 原始 K 线历史经归并解析并去掉末一笔后的第 `j` 笔（从零起算），越界返回 `none`。 -/
def fm32RawSettledPenAt (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (h : History (Bar P)) (j : Nat) : Option (Pen P) :=
  fm32MergedSettledPenAt r tie (klineNormalize policy h) j

/-- 合并 K 线历史上的总笔数，观察下标不参与计数。 -/
def fm32MergedPenCount (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P))
    (_i : Nat) : Nat :=
  (parsePens r h tie).length

/-- 合并 K 线历史上终点中心合并下标不大于 `i` 的笔数。 -/
def fm32MergedPenCountUpTo (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P))
    (i : Nat) : Nat :=
  ((parsePens r h tie).filter fun q => decide (q.stop.pivot.center ≤ i)).length

/-- 合并 K 线历史上去掉末一笔后，终点中心合并下标不大于 `i` 的笔数。 -/
def fm32MergedSettledPenCountUpTo (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P))
    (i : Nat) : Nat :=
  ((parsePens r h tie).dropLast.filter fun q => decide (q.stop.pivot.center ≤ i)).length

/-- 原始 K 线历史经归并解析后的总笔数，观察下标不参与计数。 -/
def fm32RawPenCount (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (h : History (Bar P)) (_i : Nat) : Nat :=
  (parsePens r (klineNormalize policy h) tie).length

/-- 原始 K 线历史经归并解析后，终点中心合并项的原始来源末端不大于 `i` 的笔数。 -/
def fm32RawPenCountUpToEnd (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (h : History (Bar P)) (i : Nat) : Nat :=
  ((parsePens r (klineNormalize policy h) tie).filter fun q =>
    decide (q.stop.pivot.middle.source.last ≤ i)).length

/-- 原始 K 线历史经归并解析并去掉末一笔后，终点中心合并项的原始来源末端不大于 `i` 的笔数。 -/
def fm32RawSettledPenCountUpToEnd (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (h : History (Bar P)) (i : Nat) : Nat :=
  ((parsePens r (klineNormalize policy h) tie).dropLast.filter fun q =>
    decide (q.stop.pivot.middle.source.last ≤ i)).length

/-- 合并 K 线历史上终点中心合并下标恰为 `i` 的首支笔，无匹配返回 `none`。 -/
def fm32MergedPenEndingAt (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P))
    (i : Nat) : Option (Pen P) :=
  (parsePens r h tie).find? fun q => q.stop.pivot.center == i

/-- 合并 K 线历史上去掉末一笔后，终点中心合并下标恰为 `i` 的首支笔，无匹配返回 `none`。 -/
def fm32MergedSettledPenEndingAt (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P))
    (i : Nat) : Option (Pen P) :=
  (parsePens r h tie).dropLast.find? fun q => q.stop.pivot.center == i

/-- 合并 K 线历史上去掉末一笔后，起点中心合并下标恰为 `i` 的首支笔，无匹配返回 `none`。 -/
def fm32MergedSettledPenStartingAt (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P))
    (i : Nat) : Option (Pen P) :=
  (parsePens r h tie).dropLast.find? fun q => q.start.pivot.center == i

/-- 合并 K 线历史上合并下标 `i` 是否为保留笔端点（`penPivots` 的中心）。 -/
def fm32MergedHasPivotAt (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P))
    (i : Nat) : Bool :=
  (penPivots r h tie).any fun f => f.center == i

/-- 原始 K 线历史经归并解析并去掉末一笔后，终点中心合并项的原始来源末端恰为 `i` 的首支笔，无匹配返回 `none`。 -/
def fm32RawSettledPenEndingAtEnd (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (h : History (Bar P)) (i : Nat) : Option (Pen P) :=
  (parsePens r (klineNormalize policy h) tie).dropLast.find? fun q =>
    q.stop.pivot.middle.source.last == i

/-- 原始 K 线历史经归并后去掉归并末项再解析，终点右翼合并项的原始来源末端恰为 `i` 的首支笔，无匹配返回 `none`。 -/
def fm32RawSettledPenAtRightEnd (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (h : History (Bar P)) (i : Nat) : Option (Pen P) :=
  (parsePens r (klineNormalize policy h).dropLast tie).find? fun q =>
    q.stop.pivot.right.source.last == i

/-- 原始 K 线历史经归并后，是否存在中心合并项的原始来源末端恰为 `i` 的保留笔端点。 -/
def fm32RawHasPivotAtEnd (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (h : History (Bar P)) (i : Nat) : Bool :=
  (penPivots r (klineNormalize policy h) tie).any fun f => f.middle.source.last == i

/-! ## 第 2 项：已完成的笔与前缀稳定性 -/

/-- 若价格类型存在六个严格递增的值，则对任意笔规则与破平策略，存在无包含合并 K 线历史及其无包含延拓，
使原历史去掉末一笔后非空，而延拓后的整列笔表为空，从而去掉末一笔不是延拓后笔表的前缀。 -/
theorem fm32_merged_dropLast_not_prefix_stable (h6 : fm32HasSixOrdered P)
    (r : PenRule) (tie : PenTiePolicy) :
    ∃ h tail : History (MergedBar P),
      IsInclusionFree (h ++ tail) ∧
      (parsePens r h tie).dropLast ≠ [] ∧
      parsePens r (h ++ tail) tie = [] ∧
      ¬ ((parsePens r h tie).dropLast <+: parsePens r (h ++ tail) tie) := by
  sorry

/-- 若价格类型存在六个严格递增的值，则对任意初始包含策略、笔规则与破平策略，存在原始 K 线历史与延拓，
使原历史归并解析后去掉末一笔非空，而延拓后归并解析的笔表为空，从而去掉末一笔不具前缀稳定性。 -/
theorem fm32_raw_dropLast_not_prefix_stable (h6 : fm32HasSixOrdered P)
    (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) :
    ∃ h tail : History (Bar P),
      (parsePens r (klineNormalize policy h) tie).dropLast ≠ [] ∧
      parsePens r (klineNormalize policy (h ++ tail)) tie = [] ∧
      ¬ ((parsePens r (klineNormalize policy h) tie).dropLast <+:
          parsePens r (klineNormalize policy (h ++ tail)) tie) := by
  sorry

/-- 若合并 K 线延拓整列满足 `fm32AllAdjValid r (xs ++ ys)`，则原历史的保留端点列与笔表
分别是延拓后保留端点列与笔表的前缀。 -/
theorem fm32_merged_allAdj_append_prefix (r : PenRule) (tie : PenTiePolicy)
    (xs ys : History (MergedBar P))
    (hvalid : fm32AllAdjValid r (xs ++ ys)) :
    penPivots r xs tie <+: penPivots r (xs ++ ys) tie ∧
    parsePens r xs tie <+: parsePens r (xs ++ ys) tie := by
  sorry

/-- 若原始 K 线延拓整列归并后满足 `fm32RawAllAdjValid policy r (xs ++ ys)`，
则原历史归并解析后去掉末一笔所得的笔表是延拓后笔表的前缀。 -/
theorem fm32_raw_allAdj_dropLast_append_prefix (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (xs ys : History (Bar P))
    (hvalid : fm32RawAllAdjValid policy r (xs ++ ys)) :
    (parsePens r (klineNormalize policy xs) tie).dropLast <+:
      parsePens r (klineNormalize policy (xs ++ ys)) tie := by
  sorry

/-- 若原始 K 线延拓整列归并并去掉末项后满足 `fm32RawSettledAllAdjValid policy r (xs ++ ys)`，
则原历史归并去末项后解析出的笔表是延拓后对应笔表的前缀。 -/
theorem fm32_raw_settled_allAdj_append_prefix (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (xs ys : History (Bar P))
    (hvalid : fm32RawSettledAllAdjValid policy r (xs ++ ys)) :
    parsePens r (klineNormalize policy xs).dropLast tie <+:
      parsePens r (klineNormalize policy (xs ++ ys)).dropLast tie := by
  sorry

/-! ## 第 4 项：分型边沿规则的必要性边界 -/

/-- 当笔规则开启 `requireDisjointFractal = true` 且 `ValidPenPair r bars a b` 成立时，
两端的极值价格严格越过对方及自身的分型边沿：底到顶满足 `fractalEdge a < b.extreme` 且 `a.extreme < fractalEdge b`，
顶到底满足 `b.extreme < fractalEdge a` 且 `fractalEdge b < a.extreme`。 -/
theorem fm32_disjoint_validPenPair_crosses_fractalEdge (r : PenRule) (bars : List (MergedBar P))
    (a b : LocalFractal P) (hdisj : r.requireDisjointFractal = true)
    (hvp : ValidPenPair r bars a b) :
    (a.kind = .bottom → fractalEdge a < b.extreme ∧ a.extreme < fractalEdge b) ∧
    (a.kind = .top → b.extreme < fractalEdge a ∧ fractalEdge b < a.extreme) := by
  sorry

/-- 不要求 `requireDisjointFractal = true`，只要 `a ∈ scanLocalFractals bars` 且 `ValidPenPair r bars a b`，
终点极值必严格越过起点中心对应侧边界且不弱于起点右翼对应侧边界（左翼不受约束）。 -/
theorem fm32_validPenPair_crosses_right_wing (r : PenRule) (bars : List (MergedBar P))
    (a b : LocalFractal P) (ha : a ∈ scanLocalFractals bars)
    (hvp : ValidPenPair r bars a b) :
    (a.kind = .bottom → a.middle.range.hi < b.extreme ∧ a.right.range.hi ≤ b.extreme) ∧
    (a.kind = .top → b.extreme < a.middle.range.lo ∧ b.extreme ≤ a.right.range.lo) := by
  sorry

/-! ## 第 5 项：三条笔规则的单向包含与最小长度下界 -/

/-- 对任意合并 K 线列与分型对，满足 `sixBarPenRule` 的合法笔对必然满足 `newPenRule`。 -/
theorem fm32_validPenPair_sixBar_imp_new (bars : List (MergedBar P)) (a b : LocalFractal P)
    (h : ValidPenPair sixBarPenRule bars a b) :
    ValidPenPair newPenRule bars a b := by
  sorry

/-- 在由 `klineNormalize policy raw` 得到的归并 K 线列上，扫描出的任意一对分型若满足 `oldPenRule`，
则必然满足 `newPenRule`。 -/
theorem fm32_validPenPair_old_imp_new_normalized (policy : InitIncludePolicy) (raw : List (Bar P))
    (a b : LocalFractal P)
    (ha : a ∈ scanLocalFractals (klineNormalize policy raw))
    (hb : b ∈ scanLocalFractals (klineNormalize policy raw))
    (h : ValidPenPair oldPenRule (klineNormalize policy raw) a b) :
    ValidPenPair newPenRule (klineNormalize policy raw) a b := by
  sorry

/-- 对任意笔规则与破平策略，长度不超过 5 的合并 K 线列上 `parsePens` 恒返回空表。 -/
theorem fm32_parsePens_eq_nil_of_merged_len_le_five (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (hlen : bars.length ≤ 5) :
    parsePens r bars tie = [] := by
  sorry

/-- 对任意初始包含策略与破平策略，长度不超过 6 的原始 K 线列经归并后在 `oldPenRule` 与 `newPenRule`
下均输出空笔表，从而二者输出相等。 -/
theorem fm32_old_new_eq_of_raw_len_le_six (policy : InitIncludePolicy) (tie : PenTiePolicy)
    (raw : List (Bar P)) (hlen : raw.length ≤ 6) :
    parsePens oldPenRule (klineNormalize policy raw) tie = [] ∧
    parsePens newPenRule (klineNormalize policy raw) tie = [] := by
  sorry

/-- 对任意初始包含策略与破平策略，长度不超过 7 的原始 K 线列经归并后在 `sixBarPenRule`
下恒输出空笔表。 -/
theorem fm32_sixBar_eq_nil_of_raw_len_le_seven (policy : InitIncludePolicy) (tie : PenTiePolicy)
    (raw : List (Bar P)) (hlen : raw.length ≤ 7) :
    parsePens sixBarPenRule (klineNormalize policy raw) tie = [] := by
  sorry

/-! ## 第 6 项：单根 K 线不可判定笔端点 -/

/-- 若价格类型至少有两个不同值，则对任意笔规则与破平策略，不存在只读当前单根合并 K 线的函数
`g : MergedBar P → Bool`，能在全部无包含合并列上准确判定下标 `i` 是否为 `penPivots` 的中心。 -/
theorem fm32_no_single_merged_bar_pivot_decider [Nontrivial P] (r : PenRule) (tie : PenTiePolicy) :
    ¬ ∃ g : MergedBar P → Bool,
      ∀ (h : History (MergedBar P)) (i : Nat) (hi : i < h.length),
        IsInclusionFree h → g h[i] = fm32MergedHasPivotAt r tie h i := by
  sorry

/-- 若价格类型至少有两个不同值，则对任意初始包含策略、笔规则与破平策略，不存在只读当前单根原始 K 线的函数
`g : Bar P → Bool`，能在全部原始 K 线历史上准确判定下标 `i` 是否为归并后 `penPivots` 中心的原始来源末端。 -/
theorem fm32_no_single_raw_bar_pivot_decider [Nontrivial P] (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) :
    ¬ ∃ g : Bar P → Bool,
      ∀ (h : History (Bar P)) (i : Nat) (hi : i < h.length),
        g h[i] = fm32RawHasPivotAtEnd policy r tie h i := by
  sorry

/-- 若价格类型存在四个严格递增的值，则对任意笔规则与破平策略，不存在只读当前单根合并 K 线的函数
`g : MergedBar P → Bool`，能在全部无包含合并列上准确判定下标 `i` 是否为 `parsePens` 某支笔的终点中心。 -/
theorem fm32_no_single_merged_bar_pen_endpoint_decider (h4 : fm32HasFourOrdered P)
    (r : PenRule) (tie : PenTiePolicy) :
    ¬ ∃ g : MergedBar P → Bool,
      ∀ (h : History (MergedBar P)) (i : Nat) (hi : i < h.length),
        IsInclusionFree h → g h[i] = (fm32MergedPenEndingAt r tie h i).isSome := by
  sorry

/-! ## 第 7 项（第一组）：无条件确认延迟无界（三类读数乘合并与原始两类历史） -/

/-- 若价格类型存在六个严格递增的值，则对任意笔规则、破平策略与自然数 `k`，
合并列上按序号读第 `j` 笔的 `fm32MergedPenAt` 不满足延迟 `k` 的 `DelayedCausal`。 -/
theorem fm32_merged_penAt_unbounded (h6 : fm32HasSixOrdered P) (r : PenRule)
    (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm32MergedPenAt (P := P) r tie) k := by
  sorry

/-- 若价格类型存在六个严格递增的值，则对任意笔规则、破平策略与自然数 `k`，
合并列上去掉末一笔后按序号读第 `j` 笔的 `fm32MergedSettledPenAt` 仍不满足延迟 `k` 的 `DelayedCausal`。 -/
theorem fm32_merged_settledPenAt_unbounded (h6 : fm32HasSixOrdered P) (r : PenRule)
    (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm32MergedSettledPenAt (P := P) r tie) k := by
  sorry

/-- 若价格类型存在六个严格递增的值，则对任意初始包含策略、笔规则、破平策略与自然数 `k`，
原始列上按序号读第 `j` 笔的 `fm32RawPenAt` 不满足延迟 `k` 的 `DelayedCausal`。 -/
theorem fm32_raw_penAt_unbounded (h6 : fm32HasSixOrdered P) (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm32RawPenAt (P := P) policy r tie) k := by
  sorry

/-- 若价格类型存在六个严格递增的值，则对任意初始包含策略、笔规则、破平策略与自然数 `k`，
原始列上去掉末一笔后按序号读第 `j` 笔的 `fm32RawSettledPenAt` 仍不满足延迟 `k` 的 `DelayedCausal`。 -/
theorem fm32_raw_settledPenAt_unbounded (h6 : fm32HasSixOrdered P) (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm32RawSettledPenAt (P := P) policy r tie) k := by
  sorry

/-- 若价格类型存在六个严格递增的值，则对任意笔规则、破平策略与自然数 `k`，
合并列上读总笔数的 `fm32MergedPenCount` 不满足延迟 `k` 的 `DelayedCausal`。 -/
theorem fm32_merged_penCount_unbounded (h6 : fm32HasSixOrdered P) (r : PenRule)
    (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm32MergedPenCount (P := P) r tie) k := by
  sorry

/-- 若价格类型存在六个严格递增的值，则对任意笔规则、破平策略与自然数 `k`，
合并列上去掉末一笔后统计终点中心不大于 `i` 的笔数 `fm32MergedSettledPenCountUpTo` 仍不满足延迟 `k`。 -/
theorem fm32_merged_settledPenCountUpTo_unbounded (h6 : fm32HasSixOrdered P) (r : PenRule)
    (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm32MergedSettledPenCountUpTo (P := P) r tie) k := by
  sorry

/-- 若价格类型存在六个严格递增的值，则对任意初始包含策略、笔规则、破平策略与自然数 `k`，
原始列上读总笔数的 `fm32RawPenCount` 不满足延迟 `k` 的 `DelayedCausal`。 -/
theorem fm32_raw_penCount_unbounded (h6 : fm32HasSixOrdered P) (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm32RawPenCount (P := P) policy r tie) k := by
  sorry

/-- 若价格类型存在六个严格递增的值，则对任意初始包含策略、笔规则、破平策略与自然数 `k`，
原始列上去掉末一笔后统计终点原始末端不大于 `i` 的笔数 `fm32RawSettledPenCountUpToEnd` 仍不满足延迟 `k`。 -/
theorem fm32_raw_settledPenCountUpToEnd_unbounded (h6 : fm32HasSixOrdered P)
    (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm32RawSettledPenCountUpToEnd (P := P) policy r tie) k := by
  sorry

/-- 若价格类型存在六个严格递增的值，则对任意笔规则、破平策略与自然数 `k`，
合并列上去掉末一笔后按终点合并下标 `i` 读取笔的 `fm32MergedSettledPenEndingAt` 不满足延迟 `k`。 -/
theorem fm32_merged_settledPenEndingAt_unbounded (h6 : fm32HasSixOrdered P) (r : PenRule)
    (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm32MergedSettledPenEndingAt (P := P) r tie) k := by
  sorry

/-- 若价格类型存在六个严格递增的值，则对任意笔规则、破平策略与自然数 `k`，
合并列上去掉末一笔后按起点合并下标 `i` 读取笔的 `fm32MergedSettledPenStartingAt` 不满足延迟 `k`。 -/
theorem fm32_merged_settledPenStartingAt_unbounded (h6 : fm32HasSixOrdered P) (r : PenRule)
    (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm32MergedSettledPenStartingAt (P := P) r tie) k := by
  sorry

/-- 若价格类型存在六个严格递增的值，则对任意笔规则、破平策略与自然数 `k`，
合并列上按合并下标 `i` 读取是否为笔端点的 `fm32MergedHasPivotAt` 不满足延迟 `k`。 -/
theorem fm32_merged_hasPivotAt_unbounded (h6 : fm32HasSixOrdered P) (r : PenRule)
    (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm32MergedHasPivotAt (P := P) r tie) k := by
  sorry

/-- 若价格类型存在六个严格递增的值，则对任意初始包含策略、笔规则、破平策略与自然数 `k`，
原始列上去掉末一笔后按终点中心原始来源末端 `i` 读取笔的 `fm32RawSettledPenEndingAtEnd` 不满足延迟 `k`。 -/
theorem fm32_raw_settledPenEndingAtEnd_unbounded (h6 : fm32HasSixOrdered P)
    (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm32RawSettledPenEndingAtEnd (P := P) policy r tie) k := by
  sorry

/-- 若价格类型存在六个严格递增的值，则对任意初始包含策略、笔规则、破平策略与自然数 `k`，
原始列上按中心原始来源末端 `i` 读取是否为笔端点的 `fm32RawHasPivotAtEnd` 不满足延迟 `k`。 -/
theorem fm32_raw_hasPivotAtEnd_unbounded (h6 : fm32HasSixOrdered P)
    (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm32RawHasPivotAtEnd (P := P) policy r tie) k := by
  sorry

/-! ## 第 7 项（第二组）：全相邻成笔子类上的有限确认延迟（延迟 1） -/

/-- 在满足 `fm32AllAdjValid r h` 的合并 K 线历史上，只要存在下标 `i + 1`，
按终点中心下标 `i` 读取完整 `Pen` 的 `fm32MergedPenEndingAt` 在截到 `i + 1` 的前缀与全列上读数相同。 -/
theorem fm32_merged_allAdj_penEndingAt_causal_one (r : PenRule) (tie : PenTiePolicy)
    (h : History (MergedBar P)) (i : Nat)
    (hvalid : fm32AllAdjValid r h) (hi : i + 1 < h.length) :
    fm32MergedPenEndingAt r tie (h.take (i + 1 + 1)) i = fm32MergedPenEndingAt r tie h i := by
  sorry

/-- 在满足 `fm32AllAdjValid r h` 的合并 K 线历史上，只要存在下标 `i + 1`，
终点中心不大于 `i` 的笔数 `fm32MergedPenCountUpTo` 在截到 `i + 1` 的前缀与全列上读数相同。 -/
theorem fm32_merged_allAdj_penCountUpTo_causal_one (r : PenRule) (tie : PenTiePolicy)
    (h : History (MergedBar P)) (i : Nat)
    (hvalid : fm32AllAdjValid r h) (hi : i + 1 < h.length) :
    fm32MergedPenCountUpTo r tie (h.take (i + 1 + 1)) i = fm32MergedPenCountUpTo r tie h i := by
  sorry

/-- 在满足 `fm32AllAdjValid r h` 的合并 K 线历史上，只要存在下标 `i + 1`，
下标 `i` 是否为笔端点的 `fm32MergedHasPivotAt` 在截到 `i + 1` 的前缀与全列上读数相同。 -/
theorem fm32_merged_allAdj_hasPivotAt_causal_one (r : PenRule) (tie : PenTiePolicy)
    (h : History (MergedBar P)) (i : Nat)
    (hvalid : fm32AllAdjValid r h) (hi : i + 1 < h.length) :
    fm32MergedHasPivotAt r tie (h.take (i + 1 + 1)) i = fm32MergedHasPivotAt r tie h i := by
  sorry

/-- 在满足 `fm32RawSettledAllAdjValid policy r h` 的原始 K 线历史上，只要存在原始下标 `i + 1`，
先归并去末项再解析并按终点右翼原始末端 `i` 读取完整 `Pen` 的 `fm32RawSettledPenAtRightEnd` 在截到 `i + 1` 的前缀与全历史上相同。 -/
theorem fm32_raw_allAdj_settledPenAtRightEnd_causal_one (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (h : History (Bar P)) (i : Nat)
    (hvalid : fm32RawSettledAllAdjValid policy r h) (hi : i + 1 < h.length) :
    fm32RawSettledPenAtRightEnd policy r tie (h.take (i + 1 + 1)) i =
      fm32RawSettledPenAtRightEnd policy r tie h i := by
  sorry

/-- 在满足 `fm32RawAllAdjValid policy r h` 的原始 K 线历史上，只要存在原始下标 `i + 1`，
完整归并后统计终点中心原始末端不大于 `i` 的笔数 `fm32RawPenCountUpToEnd` 在截到 `i + 1` 的前缀与全历史上相同。 -/
theorem fm32_raw_allAdj_penCountUpToEnd_causal_one (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (h : History (Bar P)) (i : Nat)
    (hvalid : fm32RawAllAdjValid policy r h) (hi : i + 1 < h.length) :
    fm32RawPenCountUpToEnd policy r tie (h.take (i + 1 + 1)) i =
      fm32RawPenCountUpToEnd policy r tie h i := by
  sorry

/-- 在满足 `fm32RawAllAdjValid policy r h` 的原始 K 线历史上，只要存在原始下标 `i + 1`，
完整归并后按中心原始末端 `i` 读取是否为笔端点的 `fm32RawHasPivotAtEnd` 在截到 `i + 1` 的前缀与全历史上相同。 -/
theorem fm32_raw_allAdj_hasPivotAtEnd_causal_one (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (h : History (Bar P)) (i : Nat)
    (hvalid : fm32RawAllAdjValid policy r h) (hi : i + 1 < h.length) :
    fm32RawHasPivotAtEnd policy r tie (h.take (i + 1 + 1)) i =
      fm32RawHasPivotAtEnd policy r tie h i := by
  sorry

/-- 在满足 `fm32AllAdjValid r h` 的合并 K 线历史上，若第 `j` 笔为 `some q`，
则终点中心后一根在历史内，截到终点中心时尚未产出第 `j` 笔，再多一根后即固定为 `some q`。 -/
theorem fm32_merged_allAdj_penAt_end_window (r : PenRule) (tie : PenTiePolicy)
    (h : History (MergedBar P)) (j : Nat) (q : Pen P)
    (hvalid : fm32AllAdjValid r h)
    (hq : fm32MergedPenAt r tie h j = some q) :
    q.stop.pivot.center + 1 < h.length ∧
      fm32MergedPenAt r tie (h.take (q.stop.pivot.center + 1)) j = none ∧
      fm32MergedPenAt r tie (h.take (q.stop.pivot.center + 2)) j = some q := by
  sorry

/-- 在满足 `fm32RawSettledAllAdjValid policy r h` 的原始 K 线历史上，若先归并去末项再解析的第 `j` 笔为 `some q`，
记终点右翼的原始来源末端为 `e`，则 `e + 1 < h.length`，截到 `e` 时第 `j` 笔为 `none`，截到 `e + 1` 时已固定为 `some q`。 -/
theorem fm32_raw_settled_allAdj_penAt_end_window (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (h : History (Bar P)) (j : Nat) (q : Pen P)
    (hvalid : fm32RawSettledAllAdjValid policy r h)
    (hq : (parsePens r (klineNormalize policy h).dropLast tie)[j]? = some q) :
    q.stop.pivot.right.source.last + 1 < h.length ∧
      (parsePens r (klineNormalize policy (h.take (q.stop.pivot.right.source.last + 1))).dropLast tie)[j]? = none ∧
      (parsePens r (klineNormalize policy (h.take (q.stop.pivot.right.source.last + 2))).dropLast tie)[j]? = some q := by
  sorry


/-! ## 第 7 项（追加，核验工位建议、复核工位修订）：已报出且已去末的笔在至少 `k` 步延迟后被整体撤销（强形式） -/

/-- 若价格类型存在六个严格递增的值，则对任意笔规则、破平策略与自然数 `k`，存在无包含合并 K 线历史 `h`、合并下标 `i` 与不小于 `k` 的延迟 `d`，
使下标 `i + d` 在历史内，截到 `i + d` 的前缀上去掉末一笔后已有终点中心为 `i` 的笔且 `i` 是保留端点，
而整列上 `i` 不再是保留端点、笔表为空：前缀上已有的读数在至少 `k` 步之后被延拓撤销，不是读数起初不存在或计数只增。 -/
theorem fm32_merged_settled_pen_erased_after_delay (h6 : fm32HasSixOrdered P) (r : PenRule)
    (tie : PenTiePolicy) (k : Nat) :
    ∃ (h : History (MergedBar P)) (i d : Nat),
      IsInclusionFree h ∧ k ≤ d ∧ i + d < h.length ∧
      (fm32MergedSettledPenEndingAt r tie (h.take (i + d + 1)) i).isSome ∧
      fm32MergedHasPivotAt r tie (h.take (i + d + 1)) i = true ∧
      fm32MergedHasPivotAt r tie h i = false ∧
      parsePens r h tie = [] := by
  sorry

/-- 若价格类型存在六个严格递增的值，则对任意初始包含策略、笔规则、破平策略与自然数 `k`，存在原始 K 线历史 `h`、原始下标 `i` 与不小于 `k` 的延迟 `d`，
使下标 `i + d` 在历史内，截到 `i + d` 的前缀归并解析并去掉末一笔后已有终点中心原始来源末端为 `i` 的笔且该处是保留端点，
而整列上该处不再是保留端点、归并解析的笔表为空。 -/
theorem fm32_raw_settled_pen_erased_after_delay (h6 : fm32HasSixOrdered P)
    (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ∃ (h : History (Bar P)) (i d : Nat),
      k ≤ d ∧ i + d < h.length ∧
      (fm32RawSettledPenEndingAtEnd policy r tie (h.take (i + d + 1)) i).isSome ∧
      fm32RawHasPivotAtEnd policy r tie (h.take (i + d + 1)) i = true ∧
      fm32RawHasPivotAtEnd policy r tie h i = false ∧
      parsePens r (klineNormalize policy h) tie = [] := by
  sorry

end

end Chan.Proofs.PenBasics
