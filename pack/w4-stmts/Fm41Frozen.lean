module

public import Chan.Defs.Dynamics.Divergence
public import Chan.Defs.Path.History
public import Chan.Defs.Limits.Liveness

/-! # 背驰与区间套基础性质（目标陈述）

本文件收录 `Chan/Defs/Dynamics/Divergence` 及其上游力度配置的目标陈述，涵盖：
1. 力度读数的前缀因果性、在线背驰按 `Chan.Defs.Path.DelayedCausal` 延迟 0 的前缀决定性（按类型成立），以及 `divJudge` 的合窗与镜像规格；
2. 趋势背驰与盘整背驰的作用域互斥，趋势背驰后比较段不退化；
3. 趋势终结三标签（`TrendEndCase`）互斥（按定义成立），情形一与情形二的位置门两两矛盾；
4. `DivGeometry.trendSide` 与 `classifyTrend` 的对齐关系；
5. 一类买卖点与独立离开段及终结三分情形一的关系、趋势转折后继分类、小转大必要条件抽取、区间套逐级嵌套与长度上界、两可延拓定理；
6. `DivConfirmed` 与 `DivTouchedCore` 回拉结论的投影抽取。

注：基线已有同题已证定理的项（如 `divTouchedCore_imp_crossedCore`、`nestedDivChain_of_strict`、
`nestedDivChain_erase`、`divJudge` 因果规格（基线 `Chan.Proofs.SecondPointCandidatesCausality.divJudge_prefix_causal`）、
在线背驰后比较段右端即当下（基线 `Chan.Proofs.DivergenceLimitsNestedRightEnd.divSegment_last_eq_now`）
与参照集四读法单调性等）不在此重写。本文件所有定理均为待证目标陈述，
各条的前提与结论以签名为准。 -/

namespace Chan.Proofs.DivergenceBasics

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry Chan.Defs.Limits

@[expose] public section

/-! ### 一、在线背驰与力度读数的前缀决定性（对应第 1 项） -/

/-- 若两条价格历史在后比较窗终点及之前逐项相同，则同一力度配置在同一方向和同一比较段上的 `evalForce` 读数相同。 -/
theorem evalForce_causal (spec : ForceSpec) (h₁ h₂ : List ℚ) (side : Dir) (leg : ForceLeg)
    (hpre : h₁.take (spec.window.later.last + 1) = h₂.take (spec.window.later.last + 1)) :
    evalForce spec h₁ side leg = evalForce spec h₂ side leg := by
  sorry

/-- 若两条价格历史在后比较窗终点及之前逐项相同，则同一比较档、力度配置和方向上的 `forceWeaker` 结果相同。 -/
theorem forceWeaker_causal (mode : ForceCompareMode) (spec : ForceSpec)
    (h₁ h₂ : List ℚ) (side : Dir)
    (hpre : h₁.take (spec.window.later.last + 1) = h₂.take (spec.window.later.last + 1)) :
    forceWeaker mode spec h₁ side = forceWeaker mode spec h₂ side := by
  sorry

/-- 若两条价格历史在 `spec.window.later.last` 及之前逐项相同，则对任意候选窗口 `w`，`DivGeometry.passes` 的结果相同。 -/
theorem passes_causal (mode : ForceCompareMode) (spec : ForceSpec)
    (h₁ h₂ : List ℚ) (side : Dir) (w : ForceWindow)
    (hpre : h₁.take (spec.window.later.last + 1) = h₂.take (spec.window.later.last + 1)) :
    passes mode spec h₁ side w = passes mode spec h₂ side w := by
  sorry

/-- 对任意力度配方与比较档，`divJudge` 满足合窗规格 `DivJudgeIndepOfIndex`：改变连接段下标参数不改变判定结果。 -/
theorem divJudge_indepOfIndex (recipe : ForceRecipe) (mode : ForceCompareMode) :
    DivJudgeIndepOfIndex recipe mode := by
  sorry

/-- 对任意力度配方与比较档，`divJudge` 满足镜像规格 `DivJudgeMirrorEquiv`：当势满足反号等变且分解与中枢按规格镜像时，取反价格后的判定与原判定相等。 -/
theorem divJudge_mirrorEquiv (recipe : ForceRecipe) (mode : ForceCompareMode) :
    DivJudgeMirrorEquiv recipe mode := by
  sorry

/-- 在线背驰由前缀决定：把整条历史 `H` 截到下标 `i`（含）后交给 `DivOnline`，所得读数满足
`Chan.Defs.Path.DelayedCausal` 延迟 0。自由 `DivAnalysis` 下 `DivOnline` 的输入本来就是有限前缀，
本条按类型成立，不含动力学内容；「读到当下」见基线 `divSegment_last_eq_now`。 -/
theorem divOnline_delayedCausal (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
    Chan.Defs.Path.DelayedCausal
      (fun (H : List ℚ) (i : Nat) =>
        DivOnline rule analyse depth since (H.take (i + 1)) side spec mode) 0 := by
  sorry

/-! ### 二、趋势背驰与盘整背驰的作用域互斥（对应第 5 项） -/

/-- 在同一帧 `f` 与同一走势起点 `since` 上，若 `trendWindow?` 返回非空比较窗（作用域至少两枢），则对任意方向 `side₂`，盘整比较窗列表 `consolWindows` 必为空。 -/
theorem trendWindow_consolWindows_disjoint {rule : BlockRule.{0}} {depth : Nat} {h : List ℚ}
    (f : DivFrame rule depth h) (since : Nat) (side₁ side₂ : Dir) (w : ForceWindow)
    (ht : trendWindow? f since side₁ = some w) :
    consolWindows f since side₂ = [] := by
  sorry

/-- 在同一规则、分析器、层深、走势起点 `since` 与历史前缀 `h` 上，趋势背驰 `TrendDiv` 与盘整背驰 `ConsolDiv` 作用域互斥（即使两侧方向、力度配置与比较档不同）。 -/
theorem trendDiv_consolDiv_disjoint (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ)
    (side₁ side₂ : Dir) (spec₁ spec₂ : ForceSpec) (mode₁ mode₂ : ForceCompareMode)
    (ht : TrendDiv rule analyse depth since h side₁ spec₁ mode₁ = true) :
    ConsolDiv rule analyse depth since h side₂ spec₂ mode₂ = false := by
  sorry

/-! ### 三、趋势终结三标签互斥（对应第 6 项） -/

/-- 在同一组参数下，`trendEndClassify` 对两个不同的终结标签 `l₁ ≠ l₂` 不能同时返回 `true`。 -/
theorem trendEndClassify_disjoint (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) (l₁ l₂ : TrendEndCase)
    (hne : l₁ ≠ l₂)
    (h₁ : trendEndClassify rule analyse depth since h tail side spec mode l₁ = true) :
    trendEndClassify rule analyse depth since h tail side spec mode l₂ = false := by
  sorry

/-- 趋势背驰成立时，`spec` 指名的后比较段不退化：起点严格早于终点（由 `trendWindow?` 的推进门得出）。 -/
theorem trendDiv_later_first_lt_last (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode)
    (ht : TrendDiv rule analyse depth since h side spec mode = true) :
    spec.window.later.first < spec.window.later.last := by
  sorry

/-- 趋势终结情形一的位置门 `endZ ≤ w.first` 与情形二的位置门 `w.last ≤ endZ` 在趋势背驰成立时不能同时成立，
不依赖 `confirmedCase?` 的分派次序；情形三与前两者的条件重叠在 #2556 登记为未决，不在此陈述。 -/
theorem divergentExit_internalReversal_gates_disjoint (rule : BlockRule.{0})
    (analyse : DivAnalysis rule) (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) (endZ : Nat)
    (ht : TrendDiv rule analyse depth since h side spec mode = true) :
    ¬ (endZ ≤ spec.window.later.first ∧ spec.window.later.last ≤ endZ) := by
  sorry

/-! ### 四、`trendSide` 与 `classifyTrend` 对齐（对应第 7 项） -/

/-- 当 `DivGeometry.trendSide` 的中枢列表输入取为完成块 `b` 的中枢列表 `b.centers` 时，其布尔输出与 `classifyTrend b = some (trendKind side)` 一致。 -/
theorem trendSide_eq_classifyTrend (xs : List (Seg ℚ)) (b : Finished xs) (side : Dir) :
    trendSide side b.centers = decide (classifyTrend b = some (trendKind side)) := by
  sorry

/-- 当分解 `d` 在 `(since, n)` 上的作用域中枢列表 `sameScope d since n` 与完成块 `b` 的中枢列表 `b.centers` 相等时，`trendSide` 与 `classifyTrend` 同输出。 -/
theorem trendSide_sameScope_eq_classifyTrend (d : Decomposition ℚ) (since n : Nat)
    (b : Finished d.steps) (side : Dir)
    (halign : sameScope d since n = b.centers) :
    trendSide side (sameScope d since n) = decide (classifyTrend b = some (trendKind side)) := by
  sorry

/-! ### 五、一类点与终结三分、转折后继分类、小转大必要条件、区间套嵌套与两可延拓（对应第 8 项） -/

/-- 若分解 `d` 中每个结束于切点 `cut` 且分类为 `trendKind side` 的完成块均没有位于末枢之后的独立离开段（即 `b.stop ≤ z.stop`），则反向一类点 `firstPoint d judge side.flip cut` 必为 `false`。 -/
theorem no_firstPoint_without_independent_exit (d : Decomposition ℚ)
    (judge : StrengthJudge ℚ) (side : Dir) (cut : Nat)
    (hno : ∀ b ∈ d.ledger.completed,
      b.stop = cut → classifyTrend b = some (trendKind side) →
      ∀ z, b.centers.getLast? = some z → b.stop ≤ z.stop) :
    firstPoint d judge side.flip cut = false := by
  sorry

/-- 若 `confirmedCase?` 给出情形一标签 `some .divergentExit`，则在线趋势背驰 `TrendDiv` 与事后确认 `DivConfirmed` 均成立，且存在延拓帧 `g`、同向趋势完成块 `finished` 与其末枢 `z'` 满足 `z'.stop < finished.stop`（即存在位于末枢之后的独立离开段）。 -/
theorem confirmedCase_divergentExit_has_independent_exit
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hcase : confirmedCase? rule analyse depth since h tail side spec mode = some .divergentExit) :
    TrendDiv rule analyse depth since h side spec mode = true ∧
    DivConfirmed rule analyse depth since h tail side spec mode = true ∧
    ∃ (g : DivFrame rule depth (h ++ tail)) (finished : Finished g.stage.steps) (z' : Center ℚ),
      analyse depth (h ++ tail) = some g ∧
      finished ∈ g.stage.ledger.completed ∧
      finished.first = since ∧
      classifyTrend finished = some (trendKind side) ∧
      finished.centers.getLast? = some z' ∧
      z'.stop < finished.stop := by
  sorry

/-- 若 `DivGeometry.oldTrend? d side turn = some span`，则账本中存在相邻完成块 `(a, b)` 满足 `a.stop = b.first`、`a` 分类为原方向趋势，且异类后继 `b` 恰分类为盘整或反向趋势二者之一。 -/
theorem oldTrend?_implies_post_turn_classification (d : Decomposition ℚ)
    (side : Dir) (turn : Nat) (span : Span)
    (hold : oldTrend? d side turn = some span) :
    ∃ a b,
      (a, b) ∈ d.ledger.completed.zip d.ledger.completed.tail ∧
      a.stop = b.first ∧
      classifyTrend a = some (trendKind side) ∧
      (classifyTrend b = some .consolidation ∨ classifyTrend b = some (trendKind side.flip)) := by
  sorry

/-- 若 `SmallDivTriggersBigTurn` 返回 `true`，则可由定义抽取出 `small < big`、小级事后确认背驰、大级 `oldTrend?` 转折跨度，以及该跨度内最后一个次级中枢上在转折起点之后的反向第三类事件（对应 `subBreak ... thirdOnly := true` 门）。 -/
theorem smallDivTriggersBigTurn_implies_sublevel_third
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (small big since turn : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (htrig : SmallDivTriggersBigTurn rule analyse small big since turn h tail side spec mode = true) :
    small < big ∧
    h.length - 1 ≤ turn ∧
    (∃ n < tail.length,
      DivConfirmed rule analyse small since h (tail.take (n + 1)) side spec mode = true) ∧
    ∃ (g : DivFrame rule big (h ++ tail)) (sub : DivFrame rule (big - 1) (h ++ tail))
      (span : Span) (z : Center ℚ) (i : Nat) (retest : Seg ℚ),
      analyse big (h ++ tail) = some g ∧
      analyse (big - 1) (h ++ tail) = some sub ∧
      oldTrend? g.stage side turn = some span ∧
      span.first ≤ spec.window.later.first ∧
      (sub.stage.ledger.centers.filter fun v =>
        decide (span.first ≤ v.a.source.first ∧ v.c.source.last ≤ span.last)).getLast? = some z ∧
      z.departureIndex? side.flip sub.stage.steps = some i ∧
      sub.stage.steps[i + 1]? = some retest ∧
      h.length - 1 ≤ retest.source.last := by
  sorry

/-- 单元素链满足主口径区间套 `NestedDivChain`，当且仅当该项满足 `DivSegment`。 -/
theorem nestedDivChain_singleton_iff (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (k : Nat) (s : Span) :
    NestedDivChain rule analyse since h side spec mode [(k, s)] =
      DivSegment rule analyse k since h side spec mode s := by
  sorry

/-- 单元素链满足严格口径区间套 `StrictNestedDivChain`，当且仅当该项满足 `DivSegment`。 -/
theorem strictNestedDivChain_singleton_iff (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (k : Nat) (s : Span) :
    StrictNestedDivChain rule analyse since h side spec mode [(k, s)] =
      DivSegment rule analyse k since h side spec mode s := by
  sorry

/-- 若 `NestedDivChain` 在 `chain` 上成立，则 `chain` 非空，首项 `(k₀, s₀)` 满足 `DivSegment`，链上任意前后两项均层深严格下降且跨度非严格嵌套，并且链长不超过 `k₀ + 1`。 -/
theorem nestedDivChain_pairwise_nested (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span))
    (hnest : NestedDivChain rule analyse since h side spec mode chain = true) :
    ∃ k₀ s₀ tl,
      chain = (k₀, s₀) :: tl ∧
      DivSegment rule analyse k₀ since h side spec mode s₀ = true ∧
      chain.Pairwise (fun x y => y.1 < x.1 ∧ SpanWithin y.2 x.2) ∧
      chain.length ≤ k₀ + 1 := by
  sorry

/-- 若 `StrictNestedDivChain` 在 `chain` 上成立，则链上任意前后两项均层深严格下降且跨度真包含（`SpanWithin y.2 x.2 ∧ x.2 ≠ y.2`）。 -/
theorem strictNestedDivChain_pairwise_strict (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span))
    (hstrict : StrictNestedDivChain rule analyse since h side spec mode chain = true) :
    chain.Pairwise (fun x y => y.1 < x.1 ∧ SpanWithin y.2 x.2 ∧ x.2 ≠ y.2) := by
  sorry

/-- 两可延拓（自由 `DivAnalysis` 下可陈述的价格层版本）：在线背驰成立时，同一分析帧的末枢 `z` 上，
既有全部样本落入闭核且使落核确认成立的非空延拓 `tail₁`；也对任意长度 `m` 有全部样本严格越过
离开侧核沿的延拓 `tail₂`，其每个前缀都不获事后确认。「延拓出下一个中枢」须固定分析器，此处不陈述。 -/
theorem divOnline_two_way_extension (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hon : DivOnline rule analyse depth since h side spec mode = true) :
    ∃ (f : DivFrame rule depth h) (z : Center ℚ),
      analyse depth h = some f ∧
      (sameScope f.stage since h.length).getLast? = some z ∧
      (∃ tail₁ : List ℚ, tail₁ ≠ [] ∧ tail₁.all (touches z) = true ∧
        DivTouchedCore rule analyse depth since h tail₁ side spec mode = true) ∧
      (∀ m : Nat, ∃ tail₂ : List ℚ, tail₂.length = m ∧
        tail₂.all (fun p => ahead side p (edge side z.core)) = true ∧
        ∀ n, DivConfirmed rule analyse depth since h (tail₂.take n) side spec mode = false) := by
  sorry

/-! ### 六、事后确认回拉结论的投影抽取（对应第 9 项循环性机检呈现） -/

/-- 对任意输入，`DivConfirmed = true` 经定义投影即可直接得到在线背驰成立以及延拓 `tail` 存在样本不再严格越过末枢离开侧核沿。 -/
theorem divConfirmed_return_by_projection (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hconf : DivConfirmed rule analyse depth since h tail side spec mode = true) :
    DivOnline rule analyse depth since h side spec mode = true ∧
    ∃ (f : DivFrame rule depth h) (z : Center ℚ),
      analyse depth h = some f ∧
      (sameScope f.stage since h.length).getLast? = some z ∧
      tail.any (fun p => !ahead side p (edge side z.core)) = true := by
  sorry

/-- 对任意输入，`DivTouchedCore = true` 经定义投影即可直接得到在线背驰成立以及延拓 `tail` 存在样本落入末枢闭核。 -/
theorem divTouchedCore_return_by_projection (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (htouch : DivTouchedCore rule analyse depth since h tail side spec mode = true) :
    DivOnline rule analyse depth since h side spec mode = true ∧
    ∃ (f : DivFrame rule depth h) (z : Center ℚ),
      analyse depth h = some f ∧
      (sameScope f.stage since h.length).getLast? = some z ∧
      tail.any (touches z) = true := by
  sorry

end

end Chan.Proofs.DivergenceBasics
