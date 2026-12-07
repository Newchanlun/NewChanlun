module

public import Chan.Defs.Dynamics.Divergence
public import Chan.Proofs.RealEndpoints

/-!
# #2556 第 5 处：小转大接线候选读法与一般性定理

本模块承载票 #2556 第 5 处（一类买卖点是否接入小转大路径，对应 #2322 K-7）
的带参数候选定义与一般性定理。

## 候选定义的放置说明

按 `formal_math/verification/runner/run.py` 的导入道规则，`Chan.Proofs.*` 不得导入 `ChanTest.*`。
因此，被一般性定理陈述直接引用的接线候选定义
（`Chan.Proofs.DivergenceLimitsSmallToBig.SmallToBigWire` 与
`Chan.Proofs.DivergenceLimitsSmallToBig.firstPointWith`）放置在本证明命名空间内，
不放进 `Chan/Defs/`，不属于主干受锁声明。

## 教义口径（以 #2556 结论为准）

1. 在所比较的三种方案（S1 不接主干现行 `Chan.Defs.Signal.firstPoint`、
   S2a 以布尔或接 `Chan.Defs.Dynamics.SmallDivTriggersBigTurn`、
   S2b 以布尔或接 `Chan.Defs.Dynamics.TurnWithoutSameLevelDiv`）里，
   后两种在同一当下前缀上随后缀翻转且在无本级背驰的小转大上判真，
   与博文 `053:28` 正文（「没有该级别的第一类买卖点」）不合；不接（S1）与之相合，维持现行 `firstPoint`。
2. 一般性性质：S1 无条件蕴含 S2a 与 S2b；空尾时 `SmallDivTriggersBigTurn` 恒为 `false`，
   故空尾上 S2a 与 S1 相等；当两个小转大谓词均为 `false` 时，三种方案一致；
   在固定分解 `d`、采用主干 `Chan.Defs.Dynamics.divJudge` 且末段 `d.steps[cut - 1]? = some cSeg`
   存在的前提下，S1 只依赖截至 `cSeg.source.last` 的价格前缀，与未来后缀无关。
3. 对应两层分歧与非因果见证见 `ChanTest.Fm2556SmallToBigWitnesses`。
-/

@[expose] public section

namespace Chan.Proofs.DivergenceLimitsSmallToBig

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry

/-- #2556 研究的一类买卖点接线方案候选读法枚举，未落地为主干定义。
主干现行的是 `Chan.Defs.Signal.firstPoint`（对应 `.unwired`，逐定义相等见
`Chan.Proofs.DivergenceLimitsSmallToBig.firstPointWith_unwired_eq`）。
在所比较的三种方案里，`.wireSmallDiv` 与 `.wireTurnNoSameDiv` 与博文 `053:28` 正文
（「没有该级别的第一类买卖点」）不合，`.unwired` 与之相合。 -/
inductive SmallToBigWire where
  /-- S1：不接小转大（对应主干现行 `Chan.Defs.Signal.firstPoint`）。 -/
  | unwired
  /-- S2a：以布尔或接入 `Chan.Defs.Dynamics.SmallDivTriggersBigTurn`。 -/
  | wireSmallDiv
  /-- S2b：以布尔或接入 `Chan.Defs.Dynamics.TurnWithoutSameLevelDiv`。 -/
  | wireTurnNoSameDiv
  deriving DecidableEq

/-- #2556 研究的参数化一类买卖点候选读法，未落地为主干定义。
主干现行的是 `Chan.Defs.Signal.firstPoint`；其与 `.unwired` 分支逐定义相等，
见 `Chan.Proofs.DivergenceLimitsSmallToBig.firstPointWith_unwired_eq`。 -/
def firstPointWith (wire : SmallToBigWire)
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (side : Dir) (cut : Nat)
    (small big since turn : Nat) (h tail : List ℚ)
    (spec : ForceSpec) (mode : ForceCompareMode) : Bool :=
  match wire with
  | .unwired =>
    firstPoint d judge side cut
  | .wireSmallDiv =>
    firstPoint d judge side cut ||
      SmallDivTriggersBigTurn rule analyse small big since turn h tail side.flip spec mode
  | .wireTurnNoSameDiv =>
    firstPoint d judge side cut ||
      TurnWithoutSameLevelDiv rule analyse big since h tail side.flip spec mode

/-- S1（`.unwired`）与主干现行 `Chan.Defs.Signal.firstPoint` 逐定义相等。 -/
theorem firstPointWith_unwired_eq (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (side : Dir) (cut small big since turn : Nat) (h tail : List ℚ)
    (spec : ForceSpec) (mode : ForceCompareMode) :
    firstPointWith .unwired rule analyse d judge side cut small big since turn h tail spec mode =
    firstPoint d judge side cut :=
  rfl

/-! ### 蕴含、空尾退化、充分一致域与前缀因果定理 -/

/-- S1（`.unwired`）无条件蕴含 S2a（`.wireSmallDiv`）。 -/
theorem s1_implies_s2a (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (side : Dir) (cut small big since turn : Nat) (h tail : List ℚ)
    (spec : ForceSpec) (mode : ForceCompareMode) :
    firstPointWith .unwired rule analyse d judge side cut small big since turn h tail spec mode = true →
    firstPointWith .wireSmallDiv rule analyse d judge side cut small big since turn h tail spec mode = true := by
  intro h1
  simp [firstPointWith] at h1 ⊢
  exact Or.inl h1

/-- S1（`.unwired`）无条件蕴含 S2b（`.wireTurnNoSameDiv`）。 -/
theorem s1_implies_s2b (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (side : Dir) (cut small big since turn : Nat) (h tail : List ℚ)
    (spec : ForceSpec) (mode : ForceCompareMode) :
    firstPointWith .unwired rule analyse d judge side cut small big since turn h tail spec mode = true →
    firstPointWith .wireTurnNoSameDiv rule analyse d judge side cut small big since turn h tail spec mode = true := by
  intro h1
  simp [firstPointWith] at h1 ⊢
  exact Or.inl h1

/-- 当延拓后缀为空（`tail = []`）时，`Chan.Defs.Dynamics.SmallDivTriggersBigTurn` 恒为 `false`。 -/
theorem smallDivTriggersBigTurn_empty_tail_false (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (small big since turn : Nat) (h : List ℚ)
    (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
    SmallDivTriggersBigTurn rule analyse small big since turn h [] side spec mode = false := by
  unfold SmallDivTriggersBigTurn
  simp

/-- 空尾一致域：当 `tail = []` 时，S2a（`.wireSmallDiv`）与 S1（`.unwired`）逐点相等。 -/
theorem s1_eq_s2a_on_empty_tail (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (side : Dir) (cut small big since turn : Nat) (h : List ℚ)
    (spec : ForceSpec) (mode : ForceCompareMode) :
    firstPointWith .wireSmallDiv rule analyse d judge side cut small big since turn h [] spec mode =
    firstPointWith .unwired rule analyse d judge side cut small big since turn h [] spec mode := by
  simp [firstPointWith, smallDivTriggersBigTurn_empty_tail_false]

/-- 充分一致域：当 `SmallDivTriggersBigTurn` 与 `TurnWithoutSameLevelDiv` 均为 `false` 时，
S2a、S2b 均与 S1 相等。 -/
theorem s1_eq_s2_when_no_smallToBig (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (side : Dir) (cut small big since turn : Nat) (h tail : List ℚ)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hno1 : SmallDivTriggersBigTurn rule analyse small big since turn h tail side.flip spec mode = false)
    (hno2 : TurnWithoutSameLevelDiv rule analyse big since h tail side.flip spec mode = false) :
    firstPointWith .wireSmallDiv rule analyse d judge side cut small big since turn h tail spec mode =
      firstPointWith .unwired rule analyse d judge side cut small big since turn h tail spec mode ∧
    firstPointWith .wireTurnNoSameDiv rule analyse d judge side cut small big since turn h tail spec mode =
      firstPointWith .unwired rule analyse d judge side cut small big since turn h tail spec mode := by
  simp [firstPointWith, hno1, hno2]

/-- 前缀因果性（带前提）：固定分解 `d`、采用主干 `Chan.Defs.Dynamics.divJudge` 且末段索引
`d.steps[cut - 1]? = some cSeg` 存在时，若 `h₁` 与 `h₂` 截至 `cSeg.source.last` 的价格前缀相等，
则 S1（`.unwired`）对任意 `tail₁`、`tail₂` 返回结果相同。
本定理不推广至任意注入的 `judge` 或随历史重分解的 `d`。 -/
theorem s1_with_divJudge_causal (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (recipe : ForceRecipe) (mode : ForceCompareMode)
    (d : Decomposition ℚ) (side : Dir) (cut small big since turn : Nat)
    (h₁ h₂ tail₁ tail₂ : List ℚ) (spec : ForceSpec) (cSeg : Seg ℚ)
    (hc : d.steps[cut - 1]? = some cSeg)
    (hpre : h₁.take (cSeg.source.last + 1) = h₂.take (cSeg.source.last + 1)) :
    firstPointWith .unwired rule analyse d (divJudge recipe mode h₁) side cut small big since turn h₁ tail₁ spec mode =
    firstPointWith .unwired rule analyse d (divJudge recipe mode h₂) side cut small big since turn h₂ tail₂ spec mode := by
  simp only [firstPointWith]
  unfold firstPoint
  have hjudge : ∀ z i, divJudge recipe mode h₁ d z i (cut - 1) = divJudge recipe mode h₂ d z i (cut - 1) := by
    intro z i
    unfold divJudge
    rw [hc]
    simp only [Id.run, pure, hpre]
  simp only [hjudge]

end Chan.Proofs.DivergenceLimitsSmallToBig
