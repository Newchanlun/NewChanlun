module

public import Chan.Proofs.SecondPointCandidatesDefs
public import Chan.Proofs.SecondPointCandidatesMirror
public import Chan.Proofs.SecondPointCandidatesRules
public import ChanTest.Fm2597SmallToBigWitnesses
public import ChanTest.Fm2597CasesAndReachWitnesses

/-!
# #2597 独审补出的三类候选入口、完整求值矩阵与边界反例见证（Refs #2604）

本模块收纳票 #2597 独审补证中仅供见证使用的三个只报有无的未落地候选入口（`fromLeave`、`fromEvent`、
`firstAtEnd`；另含供 `fromEvent` 选择旧账事件的三值枚举 `Event`）与 14 条见证定理：

1. 来自 `Audit2597.lean`（8 条）：
   - `startTwo`：在只给两段（20 跌到 12，再回到 18）的输入 `gTwo` 上，`fromLeave 0` 报卖而 `fromLeave 1`
     不报，研究稿 `cfgC5a`/`cfgC6` 均返回 `none`（与研究稿多给一段前史的 `dT7` 分开对照）。
   - `independentAnchors`：在给定同层且锚切点前段前缀相同的构造账对上，区分 `fromEvent` 的三种独立配置
     （`.thirdSame`、`.thirdOpposite`、`.oscill`）。
   - `gapAnchorChoice`：在 gapD 的卖侧切点 3，前收 20、离开起价 16、回试收 18，fromLeave 为假，C5a 在两个常假回调下报中档。
   - `originIsNotEnough`：仅将 dT6New 的 origin 改为 0，切点 10 的三买仍为假。同段表的 dT6OldWithExt 报三买；该账还改了标记、完成块和末枢延伸。
   - `hdynMatters`：在 `dSL1Big` 上混用 `ruleS` 事后分析器帧时，`cfgC1a` 与 `cfgC1b` 均返回 `some .intermediate`
     （至少在 `searchLead 1` 这项不能删除该前提）。
   - `localNotAtOrigin`：仅将 dT7 的 origin 改为 0，C5a 在卖侧切点 3 仍报中档，所以 origin = cut − 2 不是报点的必要条件。
   - `firstTrueWeak`：在 dT5 用恒真力度，切点 8 的一买为真，主干在 10 报弱档。C5a 使用 realConsolRetestJudge recipe2597 .strict hT5、C4a 使用常假回试回调时均为空。
   - `badSeams`：十个指定构造分解均满足 `seamBad = true`，配合 `Chan.Proofs.SecondPointCandidatesRules.cannotExtract`
     排除它们是任意正深度 `firstSegment` 塔的提取值。
2. 来自 `Matrix2597.lean`（5 条）：
   - `allRows`：核验 10 组观察输入乘 12 个具体配置的全部 120 格输出。
   - `smallerAtEnd`：分离把直接次级一类点对齐到回试末端的 `firstAtEnd` 与把较小级别一类点对齐到前转折的 `cfgC2a`。
   - `contextsAreIndependent`：在 `dT1a` 买侧切点 10 上，仅提供 `structuralSub` 而动力学上下文取 `none` 时，`cfgC2a` 返回 `some .intermediate`，`cfgC2b` 返回 `none`。
   - `noneEvenAfterFirst`：在反弹与回试两段均取向上 `b8T2`、力度回调恒真的构造上，本级一买为真而主干 `secondStrength?` 返回 `none`。
   - `t1aPriceAndT4Phases`：核验 `dT1a` 回试末价 `8` 位于 `bgZ2` 核 `[13, 14]` 下方，以及 `dT4` 在切点 2、3、6 的阶段。
3. 来自 `Gates2597.lean`（1 条）：
   - `nonemptyMirror`：在 `dT7` 及其取负买例 `t7Dual` 上逐项交付 `secondStrengthWith_mirror_of_anchor` 的前提，
     证该条件镜像定理有非空实例且两端均返回 `some .intermediate`。

## 口径说明（以 #2597 结论为准）

fromLeave、fromEvent、firstAtEnd 是三个只报有无的未落地候选入口；Event 是 fromEvent 选择旧账事件的三值枚举。三个入口与研究稿六个候选并列，完整性未定。主干现行入口为 Chan.Defs.Signal.secondStrength?。
-/

@[expose] public section

namespace ChanTest.Fm2597AuditCandidatesWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
open Chan.Proofs.SecondPointCandidatesDefs
open Chan.Proofs.SecondPointCandidatesMirror
open Chan.Proofs.SecondPointCandidatesRules
open ChanTest.Fm2556SmallToBigWitnesses
open ChanTest.Fm2597SmallToBigWitnesses
open ChanTest.Fm2597CasesAndReachWitnesses

/-- 独审构造辅助：只承诺给定段表、观察起点与空枢账，不声称来自规范塔。 -/
def blank (xs : List (Seg ℚ)) (n start : Nat) (hs : start ≤ xs.length) : Decomposition ℚ where
  depth := n
  rule := ruleS
  steps := xs
  marks := [0]
  closingDir? := fun i => xs[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by simp
    price := fun i => DirectedEndpoints.fromSeg xs[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := []
    chronological := by simp
    actual := by simp
    respectsCuts := by simp
    accounts := by simp
    origin := start
    originBounded := hs }

/-- #2597 独审补出的未落地并列候选（仅供见证，只报有无不分强弱，完整性未定）：
在指定操作层 `level`，从观察起点只用离开段与回试段两段，以离开段起价为不破标尺（平价放行），
不要求看到起点前的段。主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def fromLeave (level : Nat) (d : Decomposition ℚ) (side : Dir) (cut : Nat) : Bool :=
  if d.depth != level || cut != d.origin + 2 || phaseAt d cut != some .transition then false
  else match d.steps[cut - 2]?, d.steps[cut - 1]? with
    | some a, some b => a.dir == side && b.dir == side.flip && !ahead side.flip b.exit a.entry
    | _, _ => false

/-- 两段构造输入（20 跌到 12，再回到 18，无前史段，对应 `054:24` 两段观察视角，非原图行情）。 -/
def gTwo : Decomposition ℚ := blank [gReb, gTest] 0 0 (by decide)

/-- 来源独审补证 `Audit2597.lean`（`startTwo`）。
在只给两段的构造输入 `gTwo` 上，`fromLeave 0` 报卖而 `fromLeave 1` 不报，
研究稿 `cfgC5a` 与 `cfgC6` 均返回 `none`（与多给一段前史的 `dT7` 分开对照）。 -/
theorem startTwo :
    fromLeave 0 gTwo .down 2 = true ∧ fromLeave 1 gTwo .down 2 = false ∧
    secondStrengthCore cfgC5a gTwo alwaysFalseJudge alwaysFalseConsol none .down 2 = none ∧
    secondStrengthCore cfgC6 gTwo alwaysFalseJudge alwaysFalseConsol none .down 2 = none := by
  decide +kernel

/-- 供 `fromEvent` 选择旧账事件的三值枚举（三种独立配置，不是取或总阀，仅供见证）。
主干现行入口为 `Chan.Defs.Signal.secondStrength?`。 -/
inductive Event where
  | thirdSame
  | thirdOpposite
  | oscill
  deriving DecidableEq

/-- #2597 独审补出的未落地并列候选（仅供见证，只报有无不分强弱，完整性未定）：
在同层且锚切点前段前缀相同的两本账 `old`、`now` 上，以旧账在 `cut - 2` 处的选定事件
（同向三类、反向三类或同向震荡点）为锚，再在新账认随后两段。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def fromEvent (tag : Event) (level : Nat) (old now : Decomposition ℚ)
    (side : Dir) (cut : Nat) : Bool :=
  let j := cut - 2
  fromLeave level now side cut && decide (old.depth = level ∧
    old.steps.take j = now.steps.take j) &&
    match tag with
    | .thirdSame => thirdPoint old side j
    | .thirdOpposite => thirdPoint old side.flip j
    | .oscill => oscillationPoint old side j

def nextUp : Seg ℚ := mkSegQ .up 16 21 16 21 17 18 (by decide) (by decide) (by decide) (by decide)
def nextDown : Seg ℚ := mkSegQ .down 18 21 21 18 18 19 (by decide) (by decide) (by decide) (by decide)
def nextSellA : Seg ℚ := mkSegQ .down 12 16 16 12 17 18 (by decide) (by decide) (by decide) (by decide)
def nextSellB : Seg ℚ := mkSegQ .up 12 15 12 15 18 19 (by decide) (by decide) (by decide) (by decide)
def afterThird : Decomposition ℚ := blank (dT6OldSteps ++ [nextUp, nextDown]) 1 10 (by decide)
def afterThirdRev : Decomposition ℚ := blank (dT6OldSteps ++ [nextSellA, nextSellB]) 1 10 (by decide)
def afterOsc : Decomposition ℚ := blank (oSteps ++ [
  mkSegQ .up 10 13 10 13 6 7 (by decide) (by decide) (by decide) (by decide),
  mkSegQ .down 11 13 13 11 7 8 (by decide) (by decide) (by decide) (by decide)]) 1 6 (by decide)

/-- 来源独审补证 `Audit2597.lean`（`independentAnchors`）。
在给定构造账对上区分 `fromEvent` 的三种独立事件锚配置：在 `(dT6OldWithExt, afterThird)` 买侧切点 12 上
`.thirdSame` 为真而 `.oscill` 为假；在 `(dT6OldWithExt, afterThirdRev)` 卖侧切点 12 上 `.thirdOpposite` 为真；
在 `(dT4, afterOsc)` 买侧切点 8 上 `.oscill` 为真而 `.thirdSame` 为假。 -/
theorem independentAnchors :
    fromEvent .thirdSame 1 dT6OldWithExt afterThird .up 12 = true ∧
    fromEvent .oscill 1 dT6OldWithExt afterThird .up 12 = false ∧
    fromEvent .thirdOpposite 1 dT6OldWithExt afterThirdRev .down 12 = true ∧
    fromEvent .oscill 1 dT4 afterOsc .up 8 = true ∧
    fromEvent .thirdSame 1 dT4 afterOsc .up 8 = false := by
  decide +kernel

/-- 离开段跳开于 `16`（与前段收价 `20` 不共端）的构造输入。 -/
def gapReb : Seg ℚ := mkSegQ .down 12 16 16 12 1 2 (by decide) (by decide) (by decide) (by decide)
def gapD : Decomposition ℚ := blank [gPrev, gapReb, gTest] 0 1 (by decide)

/-- 来源独审补证 `Audit2597.lean`（`gapAnchorChoice`）。
在 gapD 的卖侧切点 3，前收 20、离开起价 16、回试收 18，fromLeave 为假，C5a 在两个常假回调下报中档。 -/
theorem gapAnchorChoice :
    fromLeave 0 gapD .down 3 = false ∧
    secondStrengthCore cfgC5a gapD alwaysFalseJudge alwaysFalseConsol none .down 3 = some .intermediate := by
  decide +kernel

/-- 仅修改分解 `d` 的观察起点 `origin`，保持其余字段不变。 -/
def justOrigin (d : Decomposition ℚ) (k : Nat) (h : k ≤ d.steps.length) : Decomposition ℚ :=
  { d with ledger := { d.ledger with origin := k, originBounded := h } }

/-- 来源独审补证 `Audit2597.lean`（`originIsNotEnough`）。
仅将 dT6New 的 origin 改为 0，切点 10 的三买仍为假。同段表的 dT6OldWithExt 报三买；该账还改了标记、完成块和末枢延伸。 -/
theorem originIsNotEnough :
    thirdPoint (justOrigin dT6New 0 (by decide)) .up 10 = false ∧
    thirdPoint dT6OldWithExt .up 10 = true ∧
    dT6New.steps = dT6OldWithExt.steps := by
  decide +kernel

def foreignRule : Option SecondStrength :=
  secondStrengthWith cfgC1a dSL1Big alwaysFalseJudge alwaysFalseConsol none (some dynCtxT1aExt) .up 10

/-- 来源独审补证 `Audit2597.lean`（`hdynMatters`）。
在 `sameLevelSearchLeadRule 1 ruleS` 深度 1 主分解 `dSL1Big` 上混用 `ruleS` 动力学上下文 `dynCtxT1aExt` 时，
`cfgC1a` 与 `cfgC1b` 均返回 `some .intermediate`（至少在 `searchLead 1` 这项不能删除该前提）。 -/
theorem hdynMatters :
    foreignRule = some .intermediate ∧
    secondStrengthWith cfgC1b dSL1Big alwaysFalseJudge alwaysFalseConsol none
      (some dynCtxT1aExt) .up 10 = some .intermediate := by
  decide +kernel

/-- 来源独审补证 `Audit2597.lean`（`localNotAtOrigin`）。
仅将 dT7 的 origin 改为 0，C5a 在卖侧切点 3 仍报中档，所以 origin = cut − 2 不是报点的必要条件。 -/
theorem localNotAtOrigin :
    let d := justOrigin dT7 0 (by decide)
    d.origin ≠ 3 - 2 ∧
    secondStrengthCore cfgC5a d alwaysFalseJudge alwaysFalseConsol none .down 3 = some .intermediate := by
  decide +kernel

/-- 来源独审补证 `Audit2597.lean`（`firstTrueWeak`）。
在 dT5 用恒真力度，切点 8 的一买为真，主干在 10 报弱档。C5a 使用 realConsolRetestJudge recipe2597 .strict hT5、C4a 使用常假回试回调时均为空。 -/
theorem firstTrueWeak :
    let j : StrengthJudge ℚ := fun _ _ _ _ => true
    firstPoint dT5 j .up 8 = true ∧ secondStrength? dT5 j .up 10 = some .weak ∧
    secondStrengthCore cfgC5a dT5 j (realConsolRetestJudge recipe2597 .strict hT5) none .up 10 = none ∧
    secondStrengthCore cfgC4a dT5 j alwaysFalseConsol none .up 10 = none := by
  decide +kernel

/-- 来源独审补证 `Audit2597.lean`（`badSeams`）。
十个指定构造分解全部满足 `seamBad = true`，结合 `Chan.Proofs.SecondPointCandidatesRules.cannotExtract`
直接排除它们为任意正深度 `firstSegment` 塔的提取值。 -/
theorem badSeams :
    [dT1a, dT1b, dT2, dT3, dT4, dT5, dT6New, dT6OldWithExt, dSL1Big,
     mkRuleReachD1 noCapRule].all seamBad = true := by
  decide +kernel

/-! ### 完整 10 组输入乘 12 配置矩阵与回试末端对齐候选 -/

/-- 每行依次求值 C0、C1a、C1b、C2a、C2aPos、C2b、C3、C4a、C4b、C5a、C5b、C6。 -/
def row (d : Decomposition ℚ) (j : StrengthJudge ℚ) (c : RetestConsolJudge ℚ)
    (s : Option (SubFirstCtx ℚ)) (x : Option DynamicsCtx) (side : Dir) (k : Nat) :
    List (Option SecondStrength) :=
  [cfgC0.toFull, cfgC1a, cfgC1b, cfgC2a.toFull, cfgC2aPos.toFull, cfgC2b, cfgC3.toFull,
   cfgC4a.toFull, cfgC4b.toFull, cfgC5a.toFull, cfgC5b.toFull, cfgC6.toFull].map
    (fun cfg => secondStrengthWith cfg d j c s x side k)

def bigRow (d : Decomposition ℚ) (h : List ℚ) (s : SubFirstCtx ℚ) (x : DynamicsCtx) :
    List (Option SecondStrength) :=
  row d (divJudge recipe2597 .strict h) (realConsolRetestJudge recipe2597 .strict h)
    (some s) (some x) .up 10

/-- 来源独审补证 `Matrix2597.lean`（`allRows`）。
一次核验 10 组观察输入乘 12 个具体配置的全部 120 格输出（只记录函数求值结果，不作语义评分）。 -/
theorem allRows :
    let I : Option SecondStrength := some .intermediate
    let W : Option SecondStrength := some .weak
    let S : Option SecondStrength := some .strongest
    let N : Option SecondStrength := none
    bigRow dT1a hT1a subCtxT1a dynCtxT1aNow = [N, N, N, I, I, I, I, I, I, I, I, I] ∧
    bigRow dT1a hT1a subCtxT1a dynCtxT1aExt = [N, I, I, I, I, I, I, I, I, I, I, I] ∧
    bigRow dT1b hT1b subCtxT1b dynCtxT1b = [N, N, N, I, I, I, I, N, N, I, I, I] ∧
    bigRow dT2 hT2 subCtxT2 dynCtxT2 = [N, N, N, W, W, W, W, N, N, W, W, W] ∧
    row dT3 alwaysFalseJudge alwaysFalseConsol none (some dynCtxT3) .down 6 = [N, N, N, N, N, N, N, I, I, I, I, I] ∧
    row dT4 alwaysFalseJudge alwaysFalseConsol none none .up 6 = [N, N, N, N, N, N, N, N, I, N, I, N] ∧
    bigRow dT5 hT5 subCtxT5 dynCtxT5 = [N, N, N, N, W, N, N, N, N, N, N, W] ∧
    bigRow dT6New hT6 subCtxT6 dynCtxT6 = [N, N, N, S, S, S, S, S, S, S, S, S] ∧
    bigRow dT6OldWithExt hT6 subCtxT6 dynCtxT6 = [N, N, N, N, N, N, N, N, S, N, S, N] ∧
    row dT7 alwaysFalseJudge alwaysFalseConsol none none .down 3 = [N, N, N, N, N, N, N, N, N, I, I, I] := by
  decide +kernel

/-- #2597 独审补出的未落地并列候选（仅供见证，只报有无不分强弱，完整性未定）：
要求直接次级（`s.dSub.depth + 1 = level`）的一类点与本级回试结束点具有相同原始右端索引与相同末价，
而非对齐到回试前两段的转折。主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def firstAtEnd (level : Nat) (d : Decomposition ℚ) (s : SubFirstCtx ℚ) (side : Dir) (k : Nat) : Bool :=
  decide (level = d.depth ∧ s.dSub.depth + 1 = level ∧ k = d.origin + 2 ∧ 0 < s.subCut) &&
    decide (phaseAt d k = some .transition) &&
    firstPoint s.dSub s.subJudge side s.subCut &&
    match d.steps[k - 2]?, d.steps[k - 1]?, s.dSub.steps[s.subCut - 1]? with
    | some a, some b, some t => decide (a.dir = side ∧ b.dir = side.flip ∧
        b.source.last = t.source.last ∧ b.exit = t.exit)
    | _, _, _ => false

def structuralSub : SubFirstCtx ℚ := { subCtxT1a with subJudge := fun _ _ _ _ => true }

/-- 来源独审补证 `Matrix2597.lean`（`smallerAtEnd`）。
分离回试末端对齐的 `firstAtEnd` 与前转折对齐的 `cfgC2a`：在回试末端对齐构造上 `firstAtEnd = true`；
在同一小级上下文放到 `dT1a` 上时，`firstAtEnd = false` 而 `cfgC2a` 返回 `some .intermediate`。 -/
theorem smallerAtEnd :
    let d := blank [sb5, mkSegQ .down 4 7 7 4 13 15 (by decide) (by decide) (by decide) (by decide)] 1 0 (by decide)
    firstAtEnd 1 d structuralSub .up 2 = true ∧
    firstAtEnd 1 dT1a structuralSub .up 10 = false ∧
    secondStrengthCore cfgC2a dT1a alwaysFalseJudge alwaysFalseConsol (some structuralSub) .up 10 = some .intermediate := by
  decide +kernel

/-- 来源独审补证 `Matrix2597.lean`（`contextsAreIndependent`）。
在 `dT1a` 买侧切点 10 上，仅提供次级上下文 `structuralSub` 而动力学上下文为 `none` 时，
`cfgC2a` 返回 `some .intermediate`，`cfgC2b` 返回 `none`。 -/
theorem contextsAreIndependent :
    secondStrengthCore cfgC2a dT1a alwaysFalseJudge alwaysFalseConsol (some structuralSub) .up 10 = some .intermediate ∧
    secondStrengthWith cfgC2b dT1a alwaysFalseJudge alwaysFalseConsol (some structuralSub) none .up 10 = none := by
  decide +kernel

/-- 来源独审补证 `Matrix2597.lean`（`noneEvenAfterFirst`）。
在反弹与回试两段均取向上 `b8T2`（`mkBigDecomp10 b8T2 b8T2 8`）且力度回调恒真的构造上，
切点 8 的本级一买 `firstPoint` 为真，而切点 10 的主干 `secondStrength?` 返回 `none`。 -/
theorem noneEvenAfterFirst :
    let d := mkBigDecomp10 b8T2 b8T2 8 (by decide)
    let j : StrengthJudge ℚ := fun _ _ _ _ => true
    firstPoint d j .up 8 = true ∧ secondStrength? d j .up 10 = none := by
  decide +kernel

/-- 来源独审补证 `Matrix2597.lean`（`t1aPriceAndT4Phases`）。
核验 `dT1a` 回试段末价为 `8`（低于 `bgZ2.core = [13, 14]`），以及 `dT4` 在切点 `2` 为 `.transition`、
在切点 `3` 与 `6` 均为 `.oscillation`。 -/
theorem t1aPriceAndT4Phases :
    dT1a.prices? 9 = some (14, 8) ∧ bgZ2.core.lo = 13 ∧ bgZ2.core.hi = 14 ∧
    phaseAt dT4 2 = some .transition ∧ phaseAt dT4 3 = some .oscillation ∧
    phaseAt dT4 6 = some .oscillation := by
  decide +kernel

/-! ### 条件镜像定理的非空实例（来自 `Gates2597.lean`） -/

/-- `dT7` 的价格取负买侧镜像构造。 -/
def t7Dual : Decomposition ℚ := blank [
  mkSegQ .down (-20) (-10) (-10) (-20) 0 1 (by decide) (by decide) (by decide) (by decide),
  mkSegQ .up (-20) (-12) (-20) (-12) 1 2 (by decide) (by decide) (by decide) (by decide),
  mkSegQ .down (-18) (-12) (-12) (-18) 2 3 (by decide) (by decide) (by decide) (by decide)] 0 1 (by decide)

/-- 来源独审补证 `Gates2597.lean`（`nonemptyMirror`）。
逐项交付 `Chan.Proofs.SecondPointCandidatesMirror.secondStrengthWith_mirror_of_anchor` 的前提，
在 `dT7` 与其取负买例 `t7Dual` 上证 `cfgC5a.toFull` 两侧相等且均为 `some .intermediate`。 -/
theorem nonemptyMirror :
    secondStrengthWith cfgC5a.toFull t7Dual alwaysFalseJudge alwaysFalseConsol none none Dir.down.flip 3 =
      secondStrengthWith cfgC5a.toFull dT7 alwaysFalseJudge alwaysFalseConsol none none .down 3 ∧
    secondStrengthWith cfgC5a.toFull dT7 alwaysFalseJudge alwaysFalseConsol none none .down 3 = some .intermediate := by
  constructor
  · apply secondStrengthWith_mirror_of_anchor
    · intro i
      by_cases hi : i < 3
      · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with h | h | h <;> subst i <;> decide +kernel
      · have h : t7Dual.steps.length ≤ i := Nat.le_of_not_gt hi
        have k : dT7.steps.length ≤ i := Nat.le_of_not_gt hi
        simp [List.getElem?_eq_none h, List.getElem?_eq_none k]
    · decide +kernel
    · decide +kernel
    · intro i
      by_cases hi : i < 3
      · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with h | h | h <;> subst i <;> decide +kernel
      · have h : ¬ i < t7Dual.steps.length := hi
        have k : ¬ i < dT7.steps.length := hi
        simp [Decomposition.prices?, h, k]
    · decide +kernel
    · intro i
      by_cases hi : i < 3
      · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with h | h | h <;> subst i <;> decide +kernel
      · have h : t7Dual.steps.length ≤ i := Nat.le_of_not_gt hi
        have k : dT7.steps.length ≤ i := Nat.le_of_not_gt hi
        simp [List.getElem?_eq_none h, List.getElem?_eq_none k]
    · intros; rfl
  · decide +kernel

end ChanTest.Fm2597AuditCandidatesWitnesses
