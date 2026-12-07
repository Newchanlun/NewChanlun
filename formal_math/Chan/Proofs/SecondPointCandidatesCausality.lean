module

public import Chan.Proofs.SecondPointCandidatesDefs
public import Chan.Proofs.DivergenceLimitsSmallToBig

/-!
# #2597 二类买卖点候选入口的前缀因果性与事后谓词退化定理（Refs #2604）

本模块收纳票 #2597 研究稿 `Structure.lean` 第二节的 8 条定理
（`realConsolRetestJudge_causal`、`divJudge_prefix_causal`、`secondStrengthWith_core_causal`、
`c2b_prefix_causal`、`smallDivTriggersBigTurn_false_of_oldTrend_none`、
`turnWithoutSameLevelDiv_false_of_oldTrend_none`、`c1a_empty_tail_at_turn_none`、
`c1a_c1b_no_post_turn_block_none`）：

固定分解、相应配方与比较模式，并满足对应段查表及两处前缀相等时，每个纯序配置在两条历史上的结果分别相等；次级一类锚另需锚值相等。C2b 另固定规则、分析器、小层参数、规格、力度及回试配方，在两份历史和任意两尾上比较 C2b 自身。锚前段存在且拼接延拓为空时 C1a 返回空。两种事后谓词分别在其大级帧旧趋势全空前提下为假；锚前段存在、其右端已观测且拼接历史大级帧均无对应旧趋势时，C1a、C1b 均为空。

上述定理不量化从两条历史各自重新重建的分解、中枢账或分析器，不主张整条塔构造链前缀不变。
其中 `c1a_empty_tail_at_turn_none` 的证明复用主干
`Chan.Proofs.DivergenceLimitsSmallToBig.smallDivTriggersBigTurn_empty_tail_false`。
-/

public section

namespace Chan.Proofs.SecondPointCandidatesCausality

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
open Chan.Proofs.DivergenceLimitsSmallToBig
open Chan.Proofs.SecondPointCandidatesDefs

/-- 来源研究稿 `Research2597/Structure.lean`（`realConsolRetestJudge_causal`）。
固定分解 `d`、配方与比较模式时，若 `d.steps[testIdx]? = some testSeg` 且两条历史截至
`testSeg.source.last` 的前缀相等，则 `realConsolRetestJudge` 返回值相等。 -/
theorem realConsolRetestJudge_causal (recipe : ForceRecipe) (mode : ForceCompareMode)
    (d : Decomposition ℚ) (side : Dir) (prevIdx testIdx : Nat) (h₁ h₂ : List ℚ)
    (testSeg : Seg ℚ) (ht : d.steps[testIdx]? = some testSeg)
    (hpre : h₁.take (testSeg.source.last + 1) = h₂.take (testSeg.source.last + 1)) :
    realConsolRetestJudge recipe mode h₁ d side prevIdx testIdx =
    realConsolRetestJudge recipe mode h₂ d side prevIdx testIdx := by
  unfold realConsolRetestJudge
  rw [ht]
  cases d.steps[prevIdx]? with
  | none => rfl
  | some prevSeg =>
    by_cases hord : prevSeg.source.last ≤ testSeg.source.first
    · simp only [hord, ↓reduceDIte, hpre]
    · simp only [hord, ↓reduceDIte]

/-- 来源研究稿 `Research2597/Structure.lean`（`divJudge_prefix_causal`）。
固定分解 `d`、中枢 `z`、下标 `i, j` 与配方及比较模式时，若 `d.steps[j]? = some cSeg` 且两条历史截至
`cSeg.source.last` 的前缀相等，则主干 `Chan.Defs.Dynamics.divJudge` 返回值相等。 -/
theorem divJudge_prefix_causal (recipe : ForceRecipe) (mode : ForceCompareMode)
    (d : Decomposition ℚ) (z : Center ℚ) (i j : Nat) (h₁ h₂ : List ℚ)
    (cSeg : Seg ℚ) (hc : d.steps[j]? = some cSeg)
    (hpre : h₁.take (cSeg.source.last + 1) = h₂.take (cSeg.source.last + 1)) :
    divJudge recipe mode h₁ d z i j = divJudge recipe mode h₂ d z i j := by
  unfold divJudge
  rw [hc]
  simp only [Id.run, pure, hpre]

/-- 来源研究稿 `Research2597/Structure.lean`（`secondStrengthWith_core_causal`）。
在固定同一个分解 `d`、使用 `divJudge` 与 `realConsolRetestJudge` 并固定两者各自的配方与比较模式、锚前段与回试段查表成功、
`h₁` 与 `h₂` 在两处原始右端前缀相等、且在 `subLevelFirst` 分支次级锚值相等的前提下，
同一纯序配置 `cfg` 在两条历史与任意动力学上下文 `dyn1`、`dyn2` 上输出相等。
本定理不量化从两条历史分别重新构建的分解或分析器。 -/
theorem secondStrengthWith_core_causal (cfg : CoreSecondConfig)
    (recipe cRecipe : ForceRecipe) (mode cMode : ForceCompareMode)
    (d : Decomposition ℚ) (subCtx1 subCtx2 : Option (SubFirstCtx ℚ))
    (dyn1 dyn2 : Option DynamicsCtx) (side : Dir) (cut : Nat)
    (h₁ h₂ : List ℚ) (prevSeg testSeg : Seg ℚ)
    (hprev : d.steps[cut - 3]? = some prevSeg)
    (htest : d.steps[cut - 1]? = some testSeg)
    (hprePrev : h₁.take (prevSeg.source.last + 1) = h₂.take (prevSeg.source.last + 1))
    (hpreTest : h₁.take (testSeg.source.last + 1) = h₂.take (testSeg.source.last + 1))
    (hsubEq : cfg.anchor = .subLevelFirst →
      evalCoreAnchor .subLevelFirst d (divJudge recipe mode h₁) subCtx1 side cut =
      evalCoreAnchor .subLevelFirst d (divJudge recipe mode h₂) subCtx2 side cut) :
    secondStrengthWith cfg.toFull d (divJudge recipe mode h₁)
      (realConsolRetestJudge cRecipe cMode h₁) subCtx1 dyn1 side cut =
    secondStrengthWith cfg.toFull d (divJudge recipe mode h₂)
      (realConsolRetestJudge cRecipe cMode h₂) subCtx2 dyn2 side cut := by
  rw [secondStrengthWith_core_eq, secondStrengthWith_core_eq]
  unfold secondStrengthCore
  have hAnchor : evalCoreAnchor cfg.anchor d (divJudge recipe mode h₁) subCtx1 side cut =
      evalCoreAnchor cfg.anchor d (divJudge recipe mode h₂) subCtx2 side cut := by
    cases ha : cfg.anchor with
    | sameLevelFirst =>
      unfold evalCoreAnchor firstPoint
      have hsub : cut - 2 - 1 = cut - 3 := by omega
      have hEq : ∀ z i, divJudge recipe mode h₁ d z i (cut - 2 - 1) =
          divJudge recipe mode h₂ d z i (cut - 2 - 1) := by
        intro z i; rw [hsub]; exact divJudge_prefix_causal recipe mode d z i (cut - 3) h₁ h₂ prevSeg hprev hprePrev
      simp only [hEq]
    | subLevelFirst => exact hsubEq ha
    | completedTurnNoDiv => rfl
    | morphPullbackCenter => rfl
    | localTurnExtreme => rfl
  rw [hAnchor]
  split
  · rfl
  · cases d.steps[cut - 2]? with
    | none => rfl
    | some rebound =>
      rw [htest]
      cases d.prices? (cut - 3) with
      | none => rfl
      | some p1 =>
        rcases p1 with ⟨_, firstPrice⟩
        cases d.prices? (cut - 1) with
        | none => rfl
        | some p2 =>
          rcases p2 with ⟨_, secondPrice⟩
          by_cases hdir : (rebound.dir != side || testSeg.dir != side.flip) = true
          · simp [hdir]
          · simp only [hdir, Bool.false_eq_true, ↓reduceIte]
            have hRet : evalRetest cfg.retest d (realConsolRetestJudge cRecipe cMode h₁) side cut firstPrice secondPrice =
                evalRetest cfg.retest d (realConsolRetestJudge cRecipe cMode h₂) side cut firstPrice secondPrice := by
              cases cfg.retest with
              | positionOnly => rfl
              | noNewExtreme => rfl
              | noNewExtremeOrConsolDiv =>
                simp only [evalRetest]
                rw [realConsolRetestJudge_causal cRecipe cMode d side (cut - 3) (cut - 1) h₁ h₂ testSeg htest hpreTest]
            rw [hRet]

/-- 来源研究稿 `Research2597/Structure.lean`（`c2b_prefix_causal`）。
固定同一分解 `d`、规则 `rule`、分析器 `analyse`、小层参数、规格、比较模式及同一回试配方与比较模式，
使用各自历史的 `realConsolRetestJudge`，若锚前段与回试段查表成功且 `h₁` 与 `h₂` 在两处原始右端前缀相等，
则 `cfgC2b` 在两条历史与任意 `tail₁`、`tail₂` 上返回值相等。
本定理不量化从两条历史分别重新构建的分解或分析器。 -/
theorem c2b_prefix_causal (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (small subSince bigSince : Nat) (subSpec bigSpec : ForceSpec) (mode : ForceCompareMode)
    (cRecipe : ForceRecipe) (cMode : ForceCompareMode)
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ) (subCtx? : Option (SubFirstCtx ℚ))
    (side : Dir) (cut : Nat) (h₁ h₂ tail₁ tail₂ : List ℚ)
    (prevSeg testSeg : Seg ℚ)
    (hprev : d.steps[cut - 3]? = some prevSeg)
    (htest : d.steps[cut - 1]? = some testSeg)
    (hprePrev : h₁.take (prevSeg.source.last + 1) = h₂.take (prevSeg.source.last + 1))
    (hpreTest : h₁.take (testSeg.source.last + 1) = h₂.take (testSeg.source.last + 1)) :
    let ctx1 : DynamicsCtx := ⟨rule, analyse, small, subSince, bigSince, h₁, tail₁, subSpec, bigSpec, mode⟩
    let ctx2 : DynamicsCtx := ⟨rule, analyse, small, subSince, bigSince, h₂, tail₂, subSpec, bigSpec, mode⟩
    secondStrengthWith cfgC2b d judge (realConsolRetestJudge cRecipe cMode h₁) subCtx? (some ctx1) side cut =
    secondStrengthWith cfgC2b d judge (realConsolRetestJudge cRecipe cMode h₂) subCtx? (some ctx2) side cut := by
  dsimp only
  unfold secondStrengthWith cfgC2b evalFullAnchor
  have hAnc : (if cut < 3 then false
      else decide (small < d.depth) &&
        DivOnline rule analyse small subSince (h₁.take (prevSeg.source.last + 1)) side.flip subSpec mode) =
      (if cut < 3 then false
      else decide (small < d.depth) &&
        DivOnline rule analyse small subSince (h₂.take (prevSeg.source.last + 1)) side.flip subSpec mode) := by
    rw [hprePrev]
  simp only [hprev, hAnc]
  by_cases htop : (decide (cut < 3) ||
      !(if cut < 3 then false
        else decide (small < d.depth) &&
          DivOnline rule analyse small subSince (h₂.take (prevSeg.source.last + 1)) side.flip subSpec mode) ||
      !evalPhase .requireTransition d cut) = true
  · simp only [htop, ↓reduceIte]
  · simp only [htop, Bool.false_eq_true, ↓reduceIte]
    cases d.steps[cut - 2]? with
    | none => rfl
    | some rebound =>
      rw [htest]
      cases d.prices? (cut - 3) with
      | none => rfl
      | some p1 =>
        rcases p1 with ⟨_, firstPrice⟩
        cases d.prices? (cut - 1) with
        | none => rfl
        | some p2 =>
          rcases p2 with ⟨_, secondPrice⟩
          have hrc := realConsolRetestJudge_causal cRecipe cMode d side (cut - 3) (cut - 1) h₁ h₂ testSeg htest hpreTest
          simp only [evalRetest, hrc]
          rfl

/-- 来源研究稿 `Research2597/Structure.lean`（`smallDivTriggersBigTurn_false_of_oldTrend_none`）。
若 `analyse big (hTurn ++ tailFromTurn)` 返回的每一张大级帧上 `oldTrend? g.stage side turn = none`，
则 `Chan.Defs.Dynamics.SmallDivTriggersBigTurn` 返回 `false`。 -/
theorem smallDivTriggersBigTurn_false_of_oldTrend_none (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (small big since turn : Nat) (hTurn tailFromTurn : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hnoOld : ∀ g, analyse big (hTurn ++ tailFromTurn) = some g → oldTrend? g.stage side turn = none) :
    SmallDivTriggersBigTurn rule analyse small big since turn hTurn tailFromTurn side spec mode = false := by
  unfold SmallDivTriggersBigTurn
  cases hg : analyse big (hTurn ++ tailFromTurn) with
  | none => simp
  | some g =>
    cases analyse (big - 1) (hTurn ++ tailFromTurn) with
    | none => simp
    | some sub => simp [hnoOld g hg]

/-- 来源研究稿 `Research2597/Structure.lean`（`turnWithoutSameLevelDiv_false_of_oldTrend_none`）。
若 `analyse big (hTurn ++ tailFromTurn)` 返回的每一张大级帧上 `oldTrend? g.stage side (hTurn.length - 1) = none`，
则 `Chan.Defs.Dynamics.TurnWithoutSameLevelDiv` 返回 `false`。 -/
theorem turnWithoutSameLevelDiv_false_of_oldTrend_none (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (big since : Nat) (hTurn tailFromTurn : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hnoOld : ∀ g, analyse big (hTurn ++ tailFromTurn) = some g → oldTrend? g.stage side (hTurn.length - 1) = none) :
    TurnWithoutSameLevelDiv rule analyse big since hTurn tailFromTurn side spec mode = false := by
  unfold TurnWithoutSameLevelDiv
  dsimp only [Id.run, pure]
  cases analyse big hTurn with
  | none => rfl
  | some f =>
    cases hg : analyse big (hTurn ++ tailFromTurn) with
    | none => rfl
    | some g =>
      cases analyse (big - 1) (hTurn ++ tailFromTurn) with
      | none => rfl
      | some sub => simp [hnoOld g hg]

/-- 来源研究稿 `Research2597/Structure.lean`（`c1a_empty_tail_at_turn_none`）。
当锚前段 `prevSeg` 存在且从锚前段右端起的拼接延拓 `ctx.h.drop (prevSeg.source.last + 1) ++ ctx.tail` 为空时，
`cfgC1a` 返回 `none`（证明直接复用主干 `Chan.Proofs.DivergenceLimitsSmallToBig.smallDivTriggersBigTurn_empty_tail_false`）。 -/
theorem c1a_empty_tail_at_turn_none (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (consol : RetestConsolJudge ℚ) (subCtx? : Option (SubFirstCtx ℚ))
    (ctx : DynamicsCtx) (side : Dir) (cut : Nat) (prevSeg : Seg ℚ)
    (hprev : d.steps[cut - 3]? = some prevSeg)
    (hempty : ctx.h.drop (prevSeg.source.last + 1) ++ ctx.tail = []) :
    secondStrengthWith cfgC1a d judge consol subCtx? (some ctx) side cut = none := by
  unfold secondStrengthWith cfgC1a evalFullAnchor
  by_cases hcut : cut < 3
  · simp [hcut]
  · simp only [hcut, ↓reduceIte, hprev, hempty]
    have hsf := smallDivTriggersBigTurn_empty_tail_false ctx.rule ctx.analyse ctx.small d.depth ctx.subSince
      prevSeg.source.last (ctx.h.take (prevSeg.source.last + 1)) side.flip ctx.subSpec ctx.mode
    simp [hsf]

/-- 来源研究稿 `Research2597/Structure.lean`（`c1a_c1b_no_post_turn_block_none`）。
若锚前段 `prevSeg` 存在、`prevSeg.source.last < ctx.h.length`，且分析器在拼接历史 `ctx.h ++ ctx.tail`
上返回的每张本级帧 `g` 都满足 `oldTrend? g.stage side.flip prevSeg.source.last = none`，
则 `cfgC1a` 与 `cfgC1b` 均返回 `none`。 -/
theorem c1a_c1b_no_post_turn_block_none (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (consol : RetestConsolJudge ℚ) (subCtx? : Option (SubFirstCtx ℚ))
    (ctx : DynamicsCtx) (side : Dir) (cut : Nat) (prevSeg : Seg ℚ)
    (hprev : d.steps[cut - 3]? = some prevSeg)
    (hobs : prevSeg.source.last < ctx.h.length)
    (hnoOld : ∀ g, ctx.analyse d.depth (ctx.h ++ ctx.tail) = some g →
      oldTrend? g.stage side.flip prevSeg.source.last = none) :
    secondStrengthWith cfgC1a d judge consol subCtx? (some ctx) side cut = none ∧
    secondStrengthWith cfgC1b d judge consol subCtx? (some ctx) side cut = none := by
  have hcat : ctx.h.take (prevSeg.source.last + 1) ++
      (ctx.h.drop (prevSeg.source.last + 1) ++ ctx.tail) = ctx.h ++ ctx.tail := by
    rw [← List.append_assoc, List.take_append_drop]
  have hnoOld' : ∀ g, ctx.analyse d.depth (ctx.h.take (prevSeg.source.last + 1) ++
      (ctx.h.drop (prevSeg.source.last + 1) ++ ctx.tail)) = some g →
      oldTrend? g.stage side.flip prevSeg.source.last = none := by
    generalize hEq : ctx.h.take (prevSeg.source.last + 1) ++
      (ctx.h.drop (prevSeg.source.last + 1) ++ ctx.tail) = hAll
    have hEq2 : hAll = ctx.h ++ ctx.tail := hEq.symm.trans hcat
    subst hEq2
    exact hnoOld
  constructor
  · unfold secondStrengthWith cfgC1a evalFullAnchor
    by_cases hcut : cut < 3
    · simp [hcut]
    · simp only [hcut, ↓reduceIte, hprev]
      have hsf := smallDivTriggersBigTurn_false_of_oldTrend_none ctx.rule ctx.analyse
        ctx.small d.depth ctx.subSince prevSeg.source.last
        (ctx.h.take (prevSeg.source.last + 1)) (ctx.h.drop (prevSeg.source.last + 1) ++ ctx.tail)
        side.flip ctx.subSpec ctx.mode hnoOld'
      simp [hsf]
  · unfold secondStrengthWith cfgC1b evalFullAnchor
    by_cases hcut : cut < 3
    · simp [hcut]
    · simp only [hcut, ↓reduceIte, hprev]
      have heq : (ctx.h.take (prevSeg.source.last + 1)).length - 1 = prevSeg.source.last := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
        omega
      have htn := turnWithoutSameLevelDiv_false_of_oldTrend_none ctx.rule ctx.analyse
        d.depth ctx.bigSince
        (ctx.h.take (prevSeg.source.last + 1)) (ctx.h.drop (prevSeg.source.last + 1) ++ ctx.tail)
        side.flip ctx.bigSpec ctx.mode (by intro g hg; rw [heq]; exact hnoOld' g hg)
      simp [htn]

end Chan.Proofs.SecondPointCandidatesCausality
