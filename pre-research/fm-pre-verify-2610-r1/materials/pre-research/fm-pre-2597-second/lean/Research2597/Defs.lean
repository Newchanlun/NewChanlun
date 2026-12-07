import Chan.Defs.Signal.Points
import Chan.Defs.Dynamics.Divergence
import Chan.Proofs.DirectionReadersStructure
import Chan.Proofs.DirectionReadersReachability
import Chan.Proofs.DivergenceLimitsSmallToBig

/-!
# #2597 研究：无本级一类点时的二类买卖点候选定义族

本文件仅位于仓外研究命名空间 `Research2597`，不修改主干 `Chan/Defs/`。
定义一套按四个正交维度参数化的二类买卖点入口族 `secondStrengthCore`（纯序多态核）与
`secondStrengthWith`（含 `ℚ` 动力学上下文的完整入口族），并将全部具名候选
`C0`、`C1a`、`C1b`、`C2a`、`C2aPos`、`C2b`、`C3`、`C4a`、`C4b`、`C5a`、`C5b`、`C6`
实例化为该族的特化。
-/

namespace Research2597

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry

universe u

/-- 回试段盘整背驰回调：由调用方比较同一分解上转折前段 `prevIdx` 与回试段 `testIdx`
在目标方向 `side`（买侧比较下跌段，卖侧比较上涨段）上是否构成盘整背驰。 -/
abbrev RetestConsolJudge (P : Type u) [LinearOrder P] :=
  Decomposition P → Dir → Nat → Nat → Bool

/-- 次级或更小级别一类点锚的显式上下文。 -/
structure SubFirstCtx (P : Type u) [LinearOrder P] where
  dSub : Decomposition P
  subJudge : StrengthJudge P
  subCut : Nat

/-- 动力学小转大上下文（固定在 `ℚ` 上以复用主干 `DivAnalysis` 与 `ForceSpec`）。 -/
structure DynamicsCtx where
  rule : BlockRule.{0}
  analyse : DivAnalysis rule
  small : Nat
  subSince : Nat
  bigSince : Nat
  h : List ℚ
  tail : List ℚ
  subSpec : ForceSpec
  bigSpec : ForceSpec
  mode : ForceCompareMode

/-- 纯序核锚点策略（不依赖 `ℚ` 动力学分析器）。 -/
inductive CoreAnchorPolicy where
  /-- C0：要求本级 `firstPoint d judge side (cut - 2) = true`。 -/
  | sameLevelFirst
  /-- C2a：要求更小级别 `dSub` 上存在与 `cut - 2` 原始右端对齐的 `firstPoint`。 -/
  | subLevelFirst
  /-- C3：要求本级完成反向趋势块终止于 `cut - 2` 并通过 `firstExit`，去掉本级 `judge`。 -/
  | completedTurnNoDiv
  /-- C4：对应 `072:42`，要求存在前枢 `z`、锚前段出核且首段回拉进入或越过核边。 -/
  | morphPullbackCenter
  /-- C5/C6：对应 `053:28`，仅要求锚前段 `cut - 3` 收笔方向为 `side.flip`。 -/
  | localTurnExtreme
  deriving DecidableEq

/-- 完整锚点策略（在纯序核基础上补充 `DivOnline` 与两个事后小转大谓词）。 -/
inductive FullAnchorPolicy where
  | core (p : CoreAnchorPolicy)
  /-- C2b：要求更小级别 `small < d.depth` 在截至锚点的前缀上 `DivOnline = true`。 -/
  | subLevelDivOnline
  /-- C1a：事后锚，使用主干 `SmallDivTriggersBigTurn`。 -/
  | smallDivTurnExPost
  /-- C1b：事后锚，使用主干 `TurnWithoutSameLevelDiv`。 -/
  | turnNoSameDivExPost
  deriving DecidableEq

/-- 回试段准入策略。 -/
inductive RetestPolicy where
  /-- `101:22, 32` 版本四纯位置：不附加不破极值或盘整背驰门槛。 -/
  | positionOnly
  /-- `072:42` / `086:80` / 答疑 `052:516`：回试终点不得严格刷新锚点极值。 -/
  | noNewExtreme
  /-- `053:28` / `056:56` / `057:40`：不创新极值，或回试段构成盘整背驰。 -/
  | noNewExtremeOrConsolDiv
  deriving DecidableEq

/-- 阶段门槛策略。 -/
inductive PhasePolicy where
  /-- `101:42`：要求 `phaseAt d cut = some .transition`。 -/
  | requireTransition
  /-- 不设中阴阶段门槛。 -/
  | anyPhase
  deriving DecidableEq

/-- 原最后中枢策略（决定无前枢时返回 `none` 还是降格分级）。 -/
inductive CenterPolicy where
  /-- 同现行 `secondStrength?`：要求 `d.recent 0 (cut - 2) = some z`。 -/
  | requirePriorCenter
  /-- 有前枢按三档分级；无前枢时跳过 `.strongest`，按与锚点极值关系分 `.intermediate` / `.weak`。 -/
  | optionalPriorCenter
  deriving DecidableEq

/-- 组合配置。 -/
structure SecondConfig where
  anchor : FullAnchorPolicy
  retest : RetestPolicy
  phase : PhasePolicy
  center : CenterPolicy
  deriving DecidableEq

/-- 纯序核组合配置。 -/
structure CoreSecondConfig where
  anchor : CoreAnchorPolicy
  retest : RetestPolicy
  phase : PhasePolicy
  center : CenterPolicy
  deriving DecidableEq

section CoreDefs

variable {P : Type u} [LinearOrder P]

/-- C3 锚：保留 `firstPoint` 的全部结构与阶段门，仅去掉本级力度回调 `judge` 与连接段遍历。 -/
def completedTurnNoDiv (d : Decomposition P) (side : Dir) (cut : Nat) : Bool :=
  let trend := match side with | .up => TrendKind.downtrend | .down => TrendKind.uptrend
  decide (cut = d.origin ∧ phaseAt d cut = some .transition) &&
    d.ledger.completed.any fun b => decide (b.stop = cut ∧ classifyTrend b = some trend) &&
      match b.centers.reverse, d.closingDir? (cut - 1), d.prices? (cut - 1) with
      | z :: prev :: _, some closing, some (_, lastPrice) =>
        decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
          firstExit z side.flip lastPrice
      | _, _, _ => false

/-- C2a 锚：更小级别 `dSub` 上存在与 `cut - 2` 的前段右端对齐的 `firstPoint`。 -/
def subFirstAnchor (d : Decomposition P) (ctx : SubFirstCtx P) (side : Dir) (cut : Nat) : Bool :=
  if cut < 3 then false else
    decide (ctx.dSub.depth < d.depth ∧ 0 < ctx.subCut) &&
      firstPoint ctx.dSub ctx.subJudge side ctx.subCut &&
      decide (ctx.dSub.steps[ctx.subCut - 1]?.map (fun s => s.source.last) =
              d.steps[cut - 3]?.map (fun s => s.source.last))

/-- C4 锚（`072:42`）：存在最近前枢 `z`，锚前段实际终点严格出核，且首段回拉终点回到或越过该侧核边。 -/
def morphPullbackAnchor (d : Decomposition P) (side : Dir) (cut : Nat) : Bool :=
  if cut < 3 then false else
    match d.recent 0 (cut - 2), d.prices? (cut - 3), d.prices? (cut - 2) with
    | some z, some (_, firstPrice), some (_, reboundExit) =>
      firstExit z side.flip firstPrice &&
        !ahead side.flip reboundExit (edge side.flip z.core)
    | _, _, _ => false

/-- C5/C6 锚（`053:28`）：仅要求锚前段 `cut - 3` 的收笔方向与目标反向（买侧向下，卖侧向上）。 -/
def localTurnAnchor (d : Decomposition P) (side : Dir) (cut : Nat) : Bool :=
  if cut < 3 then false else
    d.closingDir? (cut - 3) == some side.flip

/-- 纯序核锚点分派。 -/
def evalCoreAnchor (ap : CoreAnchorPolicy) (d : Decomposition P) (judge : StrengthJudge P)
    (subCtx? : Option (SubFirstCtx P)) (side : Dir) (cut : Nat) : Bool :=
  match ap with
  | .sameLevelFirst => firstPoint d judge side (cut - 2)
  | .subLevelFirst =>
    match subCtx? with
    | some ctx => subFirstAnchor d ctx side cut
    | none => false
  | .completedTurnNoDiv => completedTurnNoDiv d side (cut - 2)
  | .morphPullbackCenter => morphPullbackAnchor d side cut
  | .localTurnExtreme => localTurnAnchor d side cut

/-- 回试门求值。 -/
def evalRetest (rp : RetestPolicy) (d : Decomposition P) (consol : RetestConsolJudge P)
    (side : Dir) (cut : Nat) (firstPrice secondPrice : P) : Bool :=
  match rp with
  | .positionOnly => true
  | .noNewExtreme => !ahead side.flip secondPrice firstPrice
  | .noNewExtremeOrConsolDiv =>
    !ahead side.flip secondPrice firstPrice || consol d side (cut - 3) (cut - 1)

/-- 阶段门求值。 -/
def evalPhase (pp : PhasePolicy) (d : Decomposition P) (cut : Nat) : Bool :=
  match pp with
  | .requireTransition => phaseAt d cut == some .transition
  | .anyPhase => true

/-- 强弱分级辅助（纯序多态，不依赖 `P : Type` 的 `do` 单子限制）。 -/
def classifySecondStrength (cp : CenterPolicy) (d : Decomposition P) (side : Dir)
    (cut : Nat) (test : Seg P) (firstPrice secondPrice : P) : Option SecondStrength :=
  match d.recent 0 (cut - 2) with
  | some z =>
    if ahead side (edge side.flip test.range) (edge side z.core) then some .strongest
    else if ahead side secondPrice firstPrice then some .intermediate
    else some .weak
  | none =>
    match cp with
    | .requirePriorCenter => none
    | .optionalPriorCenter =>
      if ahead side secondPrice firstPrice then some .intermediate
      else some .weak

/-- 纯序多态二类买卖点参数化入口核。 -/
def secondStrengthCore (cfg : CoreSecondConfig) (d : Decomposition P) (judge : StrengthJudge P)
    (consol : RetestConsolJudge P) (subCtx? : Option (SubFirstCtx P))
    (side : Dir) (cut : Nat) : Option SecondStrength :=
  if cut < 3 || !evalCoreAnchor cfg.anchor d judge subCtx? side cut ||
      !evalPhase cfg.phase d cut then none
  else
    match d.steps[cut - 2]?, d.steps[cut - 1]?, d.prices? (cut - 3), d.prices? (cut - 1) with
    | some rebound, some test, some (_, firstPrice), some (_, secondPrice) =>
      if rebound.dir != side || test.dir != side.flip then none
      else if !evalRetest cfg.retest d consol side cut firstPrice secondPrice then none
      else classifySecondStrength cfg.center d side cut test firstPrice secondPrice
    | _, _, _, _ => none

/-- 布尔投影。 -/
def secondPointCore (cfg : CoreSecondConfig) (d : Decomposition P) (judge : StrengthJudge P)
    (consol : RetestConsolJudge P) (subCtx? : Option (SubFirstCtx P))
    (side : Dir) (cut : Nat) : Bool :=
  (secondStrengthCore cfg d judge consol subCtx? side cut).isSome

end CoreDefs

section FullDefs

/-- 动力学锚点求值（在 `ℚ` 上接入 `DivOnline`、`SmallDivTriggersBigTurn`、`TurnWithoutSameLevelDiv`）。 -/
def evalFullAnchor (ap : FullAnchorPolicy) (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (subCtx? : Option (SubFirstCtx ℚ)) (dynCtx? : Option DynamicsCtx)
    (side : Dir) (cut : Nat) : Bool :=
  match ap with
  | .core cp => evalCoreAnchor cp d judge subCtx? side cut
  | .subLevelDivOnline =>
    if cut < 3 then false else
      match dynCtx?, d.steps[cut - 3]? with
      | some ctx, some prev =>
        let turn := prev.source.last
        decide (ctx.small < d.depth) &&
          DivOnline ctx.rule ctx.analyse ctx.small ctx.subSince
            (ctx.h.take (turn + 1)) side.flip ctx.subSpec ctx.mode
      | _, _ => false
  | .smallDivTurnExPost =>
    if cut < 3 then false else
      match dynCtx?, d.steps[cut - 3]? with
      | some ctx, some prev =>
        let turn := prev.source.last
        let hTurn := ctx.h.take (turn + 1)
        let tailFromTurn := ctx.h.drop (turn + 1) ++ ctx.tail
        SmallDivTriggersBigTurn ctx.rule ctx.analyse ctx.small d.depth ctx.subSince
          turn hTurn tailFromTurn side.flip ctx.subSpec ctx.mode
      | _, _ => false
  | .turnNoSameDivExPost =>
    if cut < 3 then false else
      match dynCtx?, d.steps[cut - 3]? with
      | some ctx, some prev =>
        let turn := prev.source.last
        let hTurn := ctx.h.take (turn + 1)
        let tailFromTurn := ctx.h.drop (turn + 1) ++ ctx.tail
        TurnWithoutSameLevelDiv ctx.rule ctx.analyse d.depth ctx.bigSince
          hTurn tailFromTurn side.flip ctx.bigSpec ctx.mode
      | _, _ => false

/-- 完整参数化二类买卖点入口族（C7）。 -/
def secondStrengthWith (cfg : SecondConfig) (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (consol : RetestConsolJudge ℚ) (subCtx? : Option (SubFirstCtx ℚ))
    (dynCtx? : Option DynamicsCtx) (side : Dir) (cut : Nat) : Option SecondStrength :=
  if cut < 3 || !evalFullAnchor cfg.anchor d judge subCtx? dynCtx? side cut ||
      !evalPhase cfg.phase d cut then none
  else
    match d.steps[cut - 2]?, d.steps[cut - 1]?, d.prices? (cut - 3), d.prices? (cut - 1) with
    | some rebound, some test, some (_, firstPrice), some (_, secondPrice) =>
      if rebound.dir != side || test.dir != side.flip then none
      else if !evalRetest cfg.retest d consol side cut firstPrice secondPrice then none
      else classifySecondStrength cfg.center d side cut test firstPrice secondPrice
    | _, _, _, _ => none

/-- 完整参数化布尔投影。 -/
def secondPointWith (cfg : SecondConfig) (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (consol : RetestConsolJudge ℚ) (subCtx? : Option (SubFirstCtx ℚ))
    (dynCtx? : Option DynamicsCtx) (side : Dir) (cut : Nat) : Bool :=
  (secondStrengthWith cfg d judge consol subCtx? dynCtx? side cut).isSome

/-- 组合入口辅助：先查现行 `secondStrength?`，为 `none` 时才回退到指定的无本级一类点候选（用于对比「保留现行子入口 + 另立独立入口」的组合模式）。 -/
def secondStrengthCombined (altCfg : SecondConfig) (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (consol : RetestConsolJudge ℚ) (subCtx? : Option (SubFirstCtx ℚ))
    (dynCtx? : Option DynamicsCtx) (side : Dir) (cut : Nat) : Option SecondStrength :=
  match secondStrength? d judge side cut with
  | some s => some s
  | none => secondStrengthWith altCfg d judge consol subCtx? dynCtx? side cut

end FullDefs

/-! ### 具名候选配置清单 -/

/-- C0：主干现行 `Chan.Defs.Signal.secondStrength?`（本级一类点之后，版本四纯位置，中阴门，需前枢）。 -/
def cfgC0 : CoreSecondConfig :=
  ⟨.sameLevelFirst, .positionOnly, .requireTransition, .requirePriorCenter⟩

/-- C1a：事后小转大谓词 `SmallDivTriggersBigTurn` 作锚 + `053:28` 回试门 + 中阴门。 -/
def cfgC1a : SecondConfig :=
  ⟨.smallDivTurnExPost, .noNewExtremeOrConsolDiv, .requireTransition, .optionalPriorCenter⟩

/-- C1b：事后小转大谓词 `TurnWithoutSameLevelDiv` 作锚 + `053:28` 回试门 + 中阴门。 -/
def cfgC1b : SecondConfig :=
  ⟨.turnNoSameDivExPost, .noNewExtremeOrConsolDiv, .requireTransition, .optionalPriorCenter⟩

/-- C2a：在线次级/小级一类点作锚 + `053:28` 回试门 + 中阴门。 -/
def cfgC2a : CoreSecondConfig :=
  ⟨.subLevelFirst, .noNewExtremeOrConsolDiv, .requireTransition, .optionalPriorCenter⟩

/-- C2aPos：在线次级/小级一类点作锚 + `101:22` 纯位置版 + 中阴门。 -/
def cfgC2aPos : CoreSecondConfig :=
  ⟨.subLevelFirst, .positionOnly, .requireTransition, .optionalPriorCenter⟩

/-- C2b：在线小级背驰 `DivOnline`（仅读截至锚点前缀）作锚 + `053:28` 回试门 + 中阴门。 -/
def cfgC2b : SecondConfig :=
  ⟨.subLevelDivOnline, .noNewExtremeOrConsolDiv, .requireTransition, .optionalPriorCenter⟩

/-- C3：本级完成趋势块去背驰门作锚 + `053:28` 回试门 + 中阴门 + 需前枢。 -/
def cfgC3 : CoreSecondConfig :=
  ⟨.completedTurnNoDiv, .noNewExtremeOrConsolDiv, .requireTransition, .requirePriorCenter⟩

/-- C4a：`072:42` 纯形态学回拉中枢 + 不创新极值 + 中阴门 + 需前枢。 -/
def cfgC4a : CoreSecondConfig :=
  ⟨.morphPullbackCenter, .noNewExtreme, .requireTransition, .requirePriorCenter⟩

/-- C4b：`072:42` 纯形态学回拉中枢 + 不创新极值，不设中阴门。 -/
def cfgC4b : CoreSecondConfig :=
  ⟨.morphPullbackCenter, .noNewExtreme, .anyPhase, .requirePriorCenter⟩

/-- C5a：`053:28` 局部高低点两段结构 + 不创新极值或盘整背驰 + 中阴门。 -/
def cfgC5a : CoreSecondConfig :=
  ⟨.localTurnExtreme, .noNewExtremeOrConsolDiv, .requireTransition, .optionalPriorCenter⟩

/-- C5b：`053:28` 局部高低点两段结构 + 不创新极值或盘整背驰，不设中阴门。 -/
def cfgC5b : CoreSecondConfig :=
  ⟨.localTurnExtreme, .noNewExtremeOrConsolDiv, .anyPhase, .optionalPriorCenter⟩

/-- C6：局部高低点两段结构 + `101:22` 纯位置版 + 中阴门。 -/
def cfgC6 : CoreSecondConfig :=
  ⟨.localTurnExtreme, .positionOnly, .requireTransition, .optionalPriorCenter⟩

/-- 将纯序核配置提升到完整配置。 -/
def CoreSecondConfig.toFull (c : CoreSecondConfig) : SecondConfig :=
  ⟨.core c.anchor, c.retest, c.phase, c.center⟩

/-- `secondStrengthWith c.toFull` 与 `secondStrengthCore c` 在 `ℚ` 上逐点相等。 -/
theorem secondStrengthWith_core_eq (c : CoreSecondConfig) (d : Decomposition ℚ)
    (judge : StrengthJudge ℚ) (consol : RetestConsolJudge ℚ)
    (subCtx? : Option (SubFirstCtx ℚ)) (dynCtx? : Option DynamicsCtx)
    (side : Dir) (cut : Nat) :
    secondStrengthWith c.toFull d judge consol subCtx? dynCtx? side cut =
    secondStrengthCore c d judge consol subCtx? side cut := by
  simp only [secondStrengthWith, secondStrengthCore, CoreSecondConfig.toFull, evalFullAnchor]
  by_cases hcond : (decide (cut < 3) || !evalCoreAnchor c.anchor d judge subCtx? side cut || !evalPhase c.phase d cut) = true
  · simp [hcond]
  · simp only [hcond]
    cases d.steps[cut - 2]? <;> cases d.steps[cut - 1]? <;>
      cases d.prices? (cut - 3) <;> cases d.prices? (cut - 1) <;> rfl

/-- C0 与主干现行 `Chan.Defs.Signal.secondStrength?` 逐点相等（宇宙 0 上）。 -/
theorem c0_eq_main {P : Type} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P)
    (consol : RetestConsolJudge P) (subCtx? : Option (SubFirstCtx P))
    (side : Dir) (cut : Nat) :
    secondStrengthCore cfgC0 d judge consol subCtx? side cut =
    secondStrength? d judge side cut := by
  unfold secondStrengthCore secondStrength? cfgC0 evalCoreAnchor evalPhase evalRetest
    classifySecondStrength
  by_cases hcut : cut < 3
  · simp [hcut]
  · by_cases hfp : firstPoint d judge side (cut - 2) = true
    · by_cases hph : phaseAt d cut = some .transition
      · simp only [hcut, hfp, hph, Bool.not_true, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
        cases h1 : d.steps[cut - 2]? with
        | none => simp
        | some rebound =>
          cases h2 : d.steps[cut - 1]? with
          | none => simp
          | some test =>
            cases h3 : d.prices? (cut - 3) with
            | none => simp
            | some p1 =>
              rcases p1 with ⟨e1, firstPrice⟩
              cases h4 : d.prices? (cut - 1) with
              | none => simp
              | some p2 =>
                rcases p2 with ⟨e2, secondPrice⟩
                cases hz : d.recent 0 (cut - 2) with
                | none =>
                  by_cases hdir1 : rebound.dir = side <;>
                    by_cases hdir2 : test.dir = side.flip <;> simp [hdir1, hdir2]
                | some z =>
                  by_cases hdir1 : rebound.dir = side <;>
                    by_cases hdir2 : test.dir = side.flip <;> simp [hdir1, hdir2]
      · simp [hcut, hfp, hph]
    · simp [hcut, hfp]

/-- #2296 审计乙 9 核验：当本级 `firstPoint d judge side (cut - 2) = false` 时，
主干 `secondStrength?`（及 C0）必返回 `none`。 -/
theorem main_none_of_not_firstPoint {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (h : firstPoint d judge side (cut - 2) = false) :
    secondStrength? d judge side cut = none := by
  simp [secondStrength?, h]

/-- 构造由主干 `DivGeometry.passes` 驱动的真实回试盘整背驰判定器（仅读截至回试段终点的价格前缀）。 -/
def realConsolRetestJudge (recipe : ForceRecipe) (mode : ForceCompareMode) (h : List ℚ) :
    RetestConsolJudge ℚ :=
  fun d side prevIdx testIdx =>
    match d.steps[prevIdx]?, d.steps[testIdx]? with
    | some prevSeg, some testSeg =>
      if hord : prevSeg.source.last ≤ testSeg.source.first then
        let w : ForceWindow := ⟨prevSeg.source, testSeg.source, none, hord⟩
        let past := h.take (testSeg.source.last + 1)
        MakesNewExtreme past side.flip w.earlier w.later &&
          forceWeaker mode (recipe.atWindow w) past side.flip
      else false
    | _, _ => false

end Research2597
