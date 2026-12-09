module

public import Chan.Defs.Signal.RhythmTimeline
public import Chan.Proofs.DirectionReadersStructure

/-!
# FM-25 买卖点谓词族基础陈述草案（#2708）

本文件汇集主干 `Chan/Defs/Signal/` 谓词族在现有证明之外尚缺的一般性陈述，
涵盖分解与阶段不变量、三类点与 `Center.thirdAt` 蕴含及深度分界、
一类点与二类点的结构蕴含与下界、最强档离开段下标界线、
同分解同切点互斥与同枢二三合一界线，以及三类点、确认震荡点与三阶段节奏的镜像等变性。
主干已有同题定理不在此重写。
-/

public section

namespace Chan.Proofs.SignalBasics

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal
open Chan.Proofs.DirectionReadersStructure

universe u

section Invariants

variable {P : Type u} [LinearOrder P]

/-- 若 `d.recent since cut = some z`，则 `z` 在账本中枢表内，满足起点与三段成核边界，且与 `d.steps` 切片一致。 -/
theorem recent_spec (d : Decomposition P) (since cut : Nat) (z : Center P)
    (h : d.recent since cut = some z) :
    z ∈ d.ledger.centers ∧
    since ≤ z.start ∧
    z.start + 3 ≤ cut ∧
    z.stop ≤ d.steps.length ∧
    d.steps.extract z.start z.stop = z.cover := by
  sorry

/-- 固定观察起点 `since`，切点增大时 `d.recent` 所选中的中枢保持不变或在时间上不早于前者。 -/
theorem recent_mono (d : Decomposition P) (since cut₁ cut₂ : Nat) (z₁ z₂ : Center P)
    (hle : cut₁ ≤ cut₂)
    (h₁ : d.recent since cut₁ = some z₁)
    (h₂ : d.recent since cut₂ = some z₂) :
    z₁ = z₂ ∨ z₁.stop ≤ z₂.start := by
  sorry

/-- `d.prices? i` 有值当且仅当下标 `i` 严格小于 `d.steps.length`。 -/
theorem prices?_isSome_iff (d : Decomposition P) (i : Nat) :
    (d.prices? i).isSome = true ↔ i < d.steps.length := by
  sorry

/-- 若 `d.prices? i = some (en, ex)`，则存在对应段 `s`，使 `(en, ex)` 等于 `(s.entry, s.exit)` 且落在 `s.range` 内。 -/
theorem prices?_eq_some_spec (d : Decomposition P) (i : Nat) (en ex : P)
    (h : d.prices? i = some (en, ex)) :
    ∃ s, d.steps[i]? = some s ∧
      en = s.entry ∧ ex = s.exit ∧
      s.range.lo ≤ en ∧ en ≤ s.range.hi ∧
      s.range.lo ≤ ex ∧ ex ≤ s.range.hi := by
  sorry

/-- `phaseAt d cut` 有值当且仅当切点 `cut` 落在 `[d.origin, d.steps.length]` 内。 -/
theorem phaseAt_isSome_iff (d : Decomposition P) (cut : Nat) :
    (phaseAt d cut).isSome = true ↔ d.origin ≤ cut ∧ cut ≤ d.steps.length := by
  sorry

/-- 在分解的观察起点 `d.origin` 处，`phaseAt` 恒返回 `some .transition`。 -/
theorem phaseAt_origin (d : Decomposition P) :
    phaseAt d d.origin = some .transition := by
  sorry

/-- 在切点 `0` 处，一类点、二类点、三类点与震荡点对任意分解、力度判定与方向均不成立。 -/
theorem cut_zero_no_signal {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) :
    firstPoint d judge side 0 = false ∧
    secondStrength? d judge side 0 = none ∧
    thirdPoint d side 0 = false ∧
    oscillationPoint d side 0 = false := by
  sorry

end Invariants

section ThirdPointImplications

variable {P : Type u} [LinearOrder P]

/-- `thirdPoint d side cut = true` 蕴含 `2 ≤ cut`、切点处于离开阶段、前两段处于震荡阶段，且最近中枢在 `cut - 2` 处满足 `thirdAt`。 -/
theorem thirdPoint_implies_thirdAt (d : Decomposition P) (side : Dir) (cut : Nat)
    (h : thirdPoint d side cut = true) :
    2 ≤ cut ∧
    phaseAt d cut = some .departure ∧
    phaseAt d (cut - 2) = some .oscillation ∧
    ∃ z, d.recent d.origin cut = some z ∧ z.thirdAt side d.steps (cut - 2) = true := by
  sorry

/-- 正式第三类买点为真蕴含正深度、`2 ≤ cut`，且最近中枢在 `cut - 2` 处满足向上 `thirdAt`。 -/
theorem isThirdBuy_implies_thirdAt (d : Decomposition P) (cut : Nat)
    (h : isThirdBuy d cut = true) :
    0 < d.depth ∧ 2 ≤ cut ∧
    ∃ z, d.recent d.origin cut = some z ∧ z.thirdAt .up d.steps (cut - 2) = true := by
  sorry

/-- 正式第三类卖点为真蕴含正深度、`2 ≤ cut`，且最近中枢在 `cut - 2` 处满足向下 `thirdAt`。 -/
theorem isThirdSell_implies_thirdAt (d : Decomposition P) (cut : Nat)
    (h : isThirdSell d cut = true) :
    0 < d.depth ∧ 2 ≤ cut ∧
    ∃ z, d.recent d.origin cut = some z ∧ z.thirdAt .down d.steps (cut - 2) = true := by
  sorry

/-- 类第三类买点为真蕴含零深度、`2 ≤ cut`，且最近中枢在 `cut - 2` 处满足向上 `thirdAt`。 -/
theorem isPseudoThirdBuy_implies_thirdAt (d : Decomposition P) (cut : Nat)
    (h : isPseudoThirdBuy d cut = true) :
    d.depth = 0 ∧ 2 ≤ cut ∧
    ∃ z, d.recent d.origin cut = some z ∧ z.thirdAt .up d.steps (cut - 2) = true := by
  sorry

/-- 类第三类卖点为真蕴含零深度、`2 ≤ cut`，且最近中枢在 `cut - 2` 处满足向下 `thirdAt`。 -/
theorem isPseudoThirdSell_implies_thirdAt (d : Decomposition P) (cut : Nat)
    (h : isPseudoThirdSell d cut = true) :
    d.depth = 0 ∧ 2 ≤ cut ∧
    ∃ z, d.recent d.origin cut = some z ∧ z.thirdAt .down d.steps (cut - 2) = true := by
  sorry

/-- 在同侧与同切点上，正式三类点与类三类点按深度互斥，且两者之并恰等于 `thirdPoint`。 -/
theorem thirdPoint_depth_partition (d : Decomposition P) (cut : Nat) :
    (isThirdBuy d cut = true ∨ isPseudoThirdBuy d cut = true ↔ thirdPoint d .up cut = true) ∧
    ¬ (isThirdBuy d cut = true ∧ isPseudoThirdBuy d cut = true) ∧
    (isThirdSell d cut = true ∨ isPseudoThirdSell d cut = true ↔ thirdPoint d .down cut = true) ∧
    ¬ (isThirdSell d cut = true ∧ isPseudoThirdSell d cut = true) := by
  sorry

end ThirdPointImplications

section FirstAndSecondImplications

variable {P : Type u} [LinearOrder P]

/-- 一类点为真蕴含切点等于观察起点、处于中阴且不少于 `8`，并存在完成的反向趋势块、最后两枢、收笔与出核条件以及使 `judge` 为真的连接段。 -/
theorem firstPoint_implies_structure_and_judge (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) (h : firstPoint d judge side cut = true) :
    cut = d.origin ∧
    phaseAt d cut = some .transition ∧
    8 ≤ cut ∧
    ∃ b ∈ d.ledger.completed,
      b.stop = cut ∧
      classifyTrend b = some (match side with | .up => .downtrend | .down => .uptrend) ∧
      ∃ z prev rest entry lastPrice,
        b.centers.reverse = z :: prev :: rest ∧
        d.closingDir? (cut - 1) = some side.flip ∧
        d.prices? (cut - 1) = some (entry, lastPrice) ∧
        z.stop < cut ∧ prev.stop < z.start ∧
        firstExit z side.flip lastPrice = true ∧
        ∃ i connector,
          prev.stop ≤ i ∧ i < z.start ∧
          d.steps[i]? = some connector ∧
          connector.dir = side.flip ∧
          judge d z i (cut - 1) = true := by
  sorry

/-- `secondStrength?` 有值蕴含切点满足 `3 ≤ cut`、`10 ≤ cut`、`10 ≤ d.steps.length`、`cut = d.origin + 2`、处于中阴，且前两段处同侧一类点为真。 -/
theorem secondStrength_some_implies_firstPoint {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) (st : SecondStrength)
    (h : secondStrength? d judge side cut = some st) :
    3 ≤ cut ∧
    10 ≤ cut ∧
    10 ≤ d.steps.length ∧
    cut = d.origin + 2 ∧
    firstPoint d judge side (cut - 2) = true ∧
    phaseAt d cut = some .transition := by
  sorry

/-- 现行第二类买点为真蕴含 `3 ≤ cut` 且前两段处第一类买点为真。 -/
theorem isSecondBuy_implies_isFirstBuy {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (h : isSecondBuy d judge cut = true) :
    3 ≤ cut ∧ isFirstBuy d judge (cut - 2) = true := by
  sorry

/-- 现行第二类卖点为真蕴含 `3 ≤ cut` 且前两段处第一类卖点为真。 -/
theorem isSecondSell_implies_isFirstSell {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (h : isSecondSell d judge cut = true) :
    3 ≤ cut ∧ isFirstSell d judge (cut - 2) = true := by
  sorry

/-- 最强档二类点为真蕴含存在先导中枢 `z` 及反弹与回试两段，回试全段严格越过 `z.core` 边界，且离开段下标 `cut - 2` 满足 `z.start + 3 ≤ cut - 2` 与 `z.stop < cut - 2`。 -/
theorem secondStrength_strongest_implies_departure_ge_seed_add_three {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (h : secondStrength? d judge side cut = some .strongest) :
    ∃ z rebound test,
      d.recent 0 (cut - 2) = some z ∧
      d.steps[cut - 2]? = some rebound ∧
      d.steps[cut - 1]? = some test ∧
      rebound.dir = side ∧
      test.dir = side.flip ∧
      ahead side (edge side.flip test.range) (edge side z.core) = true ∧
      z.start + 3 ≤ cut - 2 ∧
      z.stop < cut - 2 := by
  sorry

end FirstAndSecondImplications

section OverlapAndDisjointness

variable {P : Type u} [LinearOrder P]

/-- 同一分解同一切点上，一类点与二类点互斥，不依赖两侧方向或力度判定相同。 -/
theorem firstPoint_secondStrength_disjoint {P : Type} [LinearOrder P] (d : Decomposition P)
    (judge₁ judge₂ : StrengthJudge P) (s₁ s₂ : Dir) (cut : Nat)
    (h : firstPoint d judge₁ s₁ cut = true) :
    secondStrength? d judge₂ s₂ cut = none := by
  sorry

/-- 同一分解同一切点上，一类点与三类点互斥。 -/
theorem firstPoint_thirdPoint_disjoint (d : Decomposition P) (judge : StrengthJudge P)
    (s₁ s₂ : Dir) (cut : Nat) (h : firstPoint d judge s₁ cut = true) :
    thirdPoint d s₂ cut = false := by
  sorry

/-- 同一分解同一切点上，二类点与三类点互斥。 -/
theorem secondStrength_thirdPoint_disjoint {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P)
    (s₁ s₂ : Dir) (cut : Nat) (st : SecondStrength)
    (h : secondStrength? d judge s₁ cut = some st) :
    thirdPoint d s₂ cut = false := by
  sorry

/-- 同一分解同一切点上，二类点与震荡点互斥。 -/
theorem secondStrength_oscillationPoint_disjoint {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P)
    (s₁ s₂ : Dir) (cut : Nat) (st : SecondStrength)
    (h : secondStrength? d judge s₁ cut = some st) :
    oscillationPoint d s₂ cut = false := by
  sorry

/-- 同一分解同一切点上，三类点与震荡点互斥。 -/
theorem thirdPoint_oscillationPoint_disjoint (d : Decomposition P)
    (s₁ s₂ : Dir) (cut : Nat) (h : thirdPoint d s₁ cut = true) :
    oscillationPoint d s₂ cut = false := by
  sorry

/-- 同一分解同一切点上，买侧二类点与卖侧二类点互斥，不依赖两个力度判定相同。 -/
theorem secondStrength_buy_sell_disjoint {P : Type} [LinearOrder P] (d : Decomposition P)
    (judge₁ judge₂ : StrengthJudge P) (cut : Nat) (st : SecondStrength)
    (h : secondStrength? d judge₁ .up cut = some st) :
    secondStrength? d judge₂ .down cut = none := by
  sorry

/-- 同一分解同一切点上，向上第三类点与向下第三类点互斥。 -/
theorem thirdPoint_buy_sell_disjoint (d : Decomposition P) (cut : Nat)
    (h : thirdPoint d .up cut = true) :
    thirdPoint d .down cut = false := by
  sorry

/-- 最强档二类点成立时，针对同一分解账本中的原先导中枢 `z`，`z.thirdAt side d.steps (cut - 2)` 恒为 `false`。 -/
theorem strongest_not_same_center_thirdAt {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat)
    (h : secondStrength? d judge side cut = some .strongest) :
    ∀ z, d.recent 0 (cut - 2) = some z → z.thirdAt side d.steps (cut - 2) = false := by
  sorry

end OverlapAndDisjointness

section MirrorSymmetry

variable {P : Type u} [LinearOrder P]

/-- 三阶段节奏的镜像映射：底与顶互换，中间保持不变。 -/
def rhythmDual : Rhythm → Rhythm
  | .bottom => .top
  | .middle => .middle
  | .top => .bottom

/-- 在成对镜像分解 `IsDualDecomp d d'` 下，`thirdGeometry` 满足买卖侧镜像等变。 -/
theorem thirdGeometry_mirror {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (side : Dir) (cut : Nat) :
    thirdGeometry d' side.flip cut = thirdGeometry d side cut := by
  sorry

/-- 在成对镜像分解 `IsDualDecomp d d'` 下，`thirdPoint` 满足买卖侧镜像等变。 -/
theorem thirdPoint_mirror {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (side : Dir) (cut : Nat) :
    thirdPoint d' side.flip cut = thirdPoint d side cut := by
  sorry

/-- 在成对镜像分解 `IsDualDecomp d d'` 下，正式第三类买点与正式第三类卖点互为镜像。 -/
theorem isThirdBuy_mirror {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (cut : Nat) :
    isThirdSell d' cut = isThirdBuy d cut ∧ isThirdBuy d' cut = isThirdSell d cut := by
  sorry

/-- 在成对镜像分解 `IsDualDecomp d d'` 下，类第三类买点与类第三类卖点互为镜像。 -/
theorem isPseudoThirdBuy_mirror {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (cut : Nat) :
    isPseudoThirdSell d' cut = isPseudoThirdBuy d cut ∧
    isPseudoThirdBuy d' cut = isPseudoThirdSell d cut := by
  sorry

/-- 在成对镜像分解 `IsDualDecomp d d'` 下，确认版震荡买点与确认版震荡卖点互为镜像。 -/
theorem isConfirmedOscillation_mirror {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (cut : Nat) :
    isConfirmedOscillationSell d' cut = isConfirmedOscillationBuy d cut ∧
    isConfirmedOscillationBuy d' cut = isConfirmedOscillationSell d cut := by
  sorry

/-- 在成对镜像分解 `IsDualDecomp d d'` 与对应力度回调 `hj` 下，`constructionOutcome?` 满足买卖侧镜像等变。 -/
theorem constructionOutcome?_mirror {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') {jP : StrengthJudge P} {jD : StrengthJudge (OrderDual P)}
    (hj : ∀ z i k, jD d' z.dual i k = jP d z i k) (side : Dir) (cut : Nat) :
    constructionOutcome? d' jD side.flip cut = constructionOutcome? d jP side cut := by
  sorry

/-- 在成对镜像分解 `IsDualDecomp d d'` 与对应力度回调 `hj` 下，`rhythmAt?` 经 `rhythmDual` 互换底与顶并保持中间阶段。 -/
theorem rhythmAt?_mirror {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') {jP : StrengthJudge P} {jD : StrengthJudge (OrderDual P)}
    (hj : ∀ z i k, jD d' z.dual i k = jP d z i k) (cut : Nat) :
    rhythmAt? d' jD cut = (rhythmAt? d jP cut).map rhythmDual := by
  sorry

end MirrorSymmetry


section ReviewAdditions

/-- 第 7 项读法 R1（核验工位建议，最贴近票面的读法）：「走势类型」取同一分解 `d` 的完成块中
`classifyTrend` 有值者（盘整或趋势）；「起点和终点」取块的 `first` 与 `stop`，去掉分解首切点
（那是数据或分解的起点，不是前一走势类型的终点）；「落在谓词族之一」读成：在同一账本的某个观察起点下、
对某个力度判定（结构版不看力度），该切点是某侧的一类点、二类点、三类点（正式或类三类）或中枢震荡点。 -/
def StructuralCompletenessR1 {P : Type} [LinearOrder P] (d : Decomposition P) : Prop :=
  ∀ b ∈ d.ledger.completed, classifyTrend b ≠ none →
    ∀ e, (e = b.first ∨ e = b.stop) → d.marks.head? ≠ some e →
      ∃ o d', d.reorigin? o = some d' ∧ ∃ (judge : StrengthJudge P) (side : Dir),
        firstPoint d' judge side e = true ∨ (secondStrength? d' judge side e).isSome = true ∨
        thirdPoint d' side e = true ∨ oscillationPoint d' side e = true

/-- 第 7 项在读法 R1 下为假：存在合法分解，其某个有类型完成块的非首切点端点在任何观察起点与力度判定下
都不落在谓词族之一（实例：四段单枢盘整 `[10, 15, 11, 16, 13]` 的终点 4，末段收在核内）。 -/
theorem structuralCompletenessR1_false :
    ∃ d : Decomposition ℤ, ¬ StructuralCompletenessR1 d := by
  sorry

/-- 第 7 项读法 R2（放宽到多义分解）：同 R1，但「落在」允许换成同段表上的任一合法分解 `d'`
（任取账本、深度、块规则、收笔与观察起点）读，只看完成块终点 `b.stop`。 -/
def StructuralCompletenessR2 {P : Type} [LinearOrder P] (d : Decomposition P) : Prop :=
  ∀ b ∈ d.ledger.completed, classifyTrend b ≠ none →
    ∃ d' : Decomposition P, d'.steps = d.steps ∧ ∃ (judge : StrengthJudge P) (side : Dir),
      firstPoint d' judge side b.stop = true ∨ (secondStrength? d' judge side b.stop).isSome = true ∨
      thirdPoint d' side b.stop = true ∨ oscillationPoint d' side b.stop = true

/-- 第 7 项在读法 R2 下仍为假（实例：严格交替折线 `[0, 1, 0, 3, 2]` 上以 `[0, 3)` 为唯一中枢的盘整块 `[0, 4)`；
终点 4 处段 2 向上离开、段 3 回试不回核，但离开段是成核第三段，过不了 `thirdAt` 的时序门，
段表上也没有别的可成核窗口）。 -/
theorem structuralCompletenessR2_false :
    ∃ d : Decomposition ℤ, ¬ StructuralCompletenessR2 d := by
  sorry

/-- 第 5b 项一般形（二三合一，101:28「第二类买点刚好构成原来下跌的最后一个中枢开始的震荡走势的第三类买点」）：
新视角 `d` 在切点 `cut` 报最强档二类点、原末枢为 `z`；同段表的旧枢延伸视角 `d'` 在切点 `cut` 的最近中枢 `z'`
与 `z` 同起点、延伸到反弹段为止（`z'.stop + 1 = cut`），且末段、反弹段、回试段首尾相接，
则 `d'` 在切点 `cut` 报同侧三类点。 -/
theorem strongest_thirdPoint_on_extended_view {P : Type} [LinearOrder P]
    (d d' : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (z z' : Center P) (c rebound test : Seg P)
    (h : secondStrength? d judge side cut = some .strongest)
    (hz : d.recent 0 (cut - 2) = some z)
    (hsteps : d'.steps = d.steps)
    (hz' : d'.recent d'.origin cut = some z')
    (hstart : z'.start = z.start) (hstop : z'.stop + 1 = cut)
    (hc : d.steps[cut - 3]? = some c) (hr : d.steps[cut - 2]? = some rebound)
    (ht : d.steps[cut - 1]? = some test)
    (hcr : c.exit = rebound.entry) (hrt : rebound.exit = test.entry) :
    thirdPoint d' side cut = true := by
  sorry

end ReviewAdditions

end Chan.Proofs.SignalBasics
