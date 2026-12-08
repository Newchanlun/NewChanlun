/-! ## 第 7 项（追加，核验工位建议）：已报出且已去末的笔在任意延迟后被整体撤销（强形式） -/

/-- 若价格类型存在六个严格递增的值，则对任意笔规则、破平策略与自然数 `k`，存在无包含合并 K 线历史 `h` 与合并下标 `i`，
使下标 `i + k` 在历史内，截到 `i + k` 的前缀上去掉末一笔后已有终点中心为 `i` 的笔且 `i` 是保留端点，
而整列上 `i` 不再是保留端点、笔表为空：前缀上已有的读数在延拓后被撤销，不是读数起初不存在或计数只增。 -/
theorem fm32_merged_settled_pen_erased_after_delay (h6 : fm32HasSixOrdered P) (r : PenRule)
    (tie : PenTiePolicy) (k : Nat) :
    ∃ (h : History (MergedBar P)) (i : Nat),
      IsInclusionFree h ∧ i + k < h.length ∧
      (fm32MergedSettledPenEndingAt r tie (h.take (i + k + 1)) i).isSome ∧
      fm32MergedHasPivotAt r tie (h.take (i + k + 1)) i = true ∧
      fm32MergedHasPivotAt r tie h i = false ∧
      parsePens r h tie = [] := by
  sorry

/-- 若价格类型存在六个严格递增的值，则对任意初始包含策略、笔规则、破平策略与自然数 `k`，存在原始 K 线历史 `h` 与原始下标 `i`，
使下标 `i + k` 在历史内，截到 `i + k` 的前缀归并解析并去掉末一笔后已有终点中心原始来源末端为 `i` 的笔且该处是保留端点，
而整列上该处不再是保留端点、归并解析的笔表为空。 -/
theorem fm32_raw_settled_pen_erased_after_delay (h6 : fm32HasSixOrdered P)
    (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ∃ (h : History (Bar P)) (i : Nat),
      i + k < h.length ∧
      (fm32RawSettledPenEndingAtEnd policy r tie (h.take (i + k + 1)) i).isSome ∧
      fm32RawHasPivotAtEnd policy r tie (h.take (i + k + 1)) i = true ∧
      fm32RawHasPivotAtEnd policy r tie h i = false ∧
      parsePens r (klineNormalize policy h) tie = [] := by
  sorry
