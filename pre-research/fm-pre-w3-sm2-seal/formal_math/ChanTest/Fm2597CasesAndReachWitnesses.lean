module

public import Chan.Proofs.SecondPointCandidatesDefs
public import Chan.Proofs.SecondPointCandidatesRules
public import ChanTest.Fm2597SmallToBigWitnesses
import Mathlib.Tactic.FinCases

/-!
# #2597 候选入口在 T3、T4、T7、四规则可达及并列分歧上的求值见证（Refs #2604）

本模块收纳票 #2597 研究稿 `CasesAndWitnesses.lean` 第二至六节的 10 条内核求值与分歧见证定理。

## 口径说明（以 #2597 结论与独审订正为准）

1. 所有输入均为保留相应价格次序的构造，不是原图行情复算。
2. `eval_T3_072_pure_morphology`：在空次级上下文与常假力度回调下分离各配置的输出。
   博文 `072:42` 说明形态学不用背驰也能找到买卖段，不作为没有本级一类点的直接证据，T3 不作淘汰判例。
3. `eval_T4_101_oscillation_eliminates_noPhase`：构造满足 `phaseAt dT4 6 = some .oscillation` 与
   `oscillationPoint dT4 .up 6 = true` 的输入，复现无中阴门配置 `cfgC4b`、`cfgC5b` 报出 `.intermediate`
   （淘汰依据为 `101:42` 同一观察级别、中阴结束后的阶段排除；合法零行塔上的复现见
   `ChanTest.Fm2597AuditPhaseAndCompatWitnesses.extractedPhase`）。
4. `eval_T7_054_depth0_no_prior_center`：构造三段输入（多给了一段前史 `gPrev`），与 `054:24` 从 `g0`
   起步只走两段的输入不同（两段输入上的结果见 `ChanTest.Fm2597AuditCandidatesWitnesses.startTwo`）。
5. `wit_shortest_3seg_c5a_vs_c6` 给出三段输入上 `cfgC5a` 与 `cfgC6` 的具体分歧（在本接口 `cut < 3`
   恒空的前提下达段数下界，不是市场最短路径，也不含本级一类为真的前提）。
6. `wit_reach_four_rules_c2b_c4a_c5a_c6` 与 `wit_reach_sameLevelSearchLead1_c2a_sameRule` 为层深 1、
   具体持证分解与特定子规则上的存在见证，不声称任意深度或任意规范塔上可达。
7. 并列分歧见证仅区分给定输入上的函数行为，不含逐对最短性或充要一致域证明。
-/

@[expose] public section

namespace ChanTest.Fm2597CasesAndReachWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
open Chan.Proofs.SecondPointCandidatesDefs
open ChanTest.Fm2556SmallToBigWitnesses
open ChanTest.Fm2597SmallToBigWitnesses

/-! ### 一、构造输入 T3（单枢、空次级上下文、常假回调与空分析器） -/

section MorphCaseT3

def m0 : Seg ℚ := mkSegQ .up   12 15 12 15 0 1 (by decide) (by decide) (by decide) (by decide)
def m1 : Seg ℚ := mkSegQ .down 12 15 15 12 1 2 (by decide) (by decide) (by decide) (by decide)
def m2 : Seg ℚ := mkSegQ .up   12 15 12 15 2 3 (by decide) (by decide) (by decide) (by decide)
def m3 : Seg ℚ := mkSegQ .up   15 20 15 20 3 4 (by decide) (by decide) (by decide) (by decide)
def m4 : Seg ℚ := mkSegQ .down 13 20 20 13 4 5 (by decide) (by decide) (by decide) (by decide)
def m5 : Seg ℚ := mkSegQ .up   13 18 13 18 5 6 (by decide) (by decide) (by decide) (by decide)

def mZ0 : Center ℚ := ⟨0, m0, m1, m2, [], by decide, by simp⟩
def mSteps : List (Seg ℚ) := [m0, m1, m2, m3, m4, m5]

def dT3 : Decomposition ℚ where
  depth := 1
  rule := ruleS
  steps := mSteps
  marks := [0]
  closingDir? := fun i => mSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg mSteps[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := [mZ0]
    chronological := by decide
    actual := by
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      decide
    respectsCuts := by
      intro z hz j hj
      obtain rfl := List.mem_singleton.mp hz
      obtain rfl := List.mem_singleton.mp hj
      decide
    accounts := by simp
    origin := 4
    originBounded := by decide
  }

/-- 恒返回 `none` 的空分析器（用于 T3 构造输入）。 -/
def emptyAnalyse : DivAnalysis ruleS := fun _ _ => none

def dynCtxT3 : DynamicsCtx :=
  ⟨ruleS, emptyAnalyse, 0, 0, 0, [12, 15, 12, 15, 20, 13, 18], [], subSpecBase, bigSpecBase, .strict⟩

/-- 来源研究稿 `Research2597/CasesAndWitnesses.lean`（`eval_T3_072_pure_morphology`）。
在单枢、空次级上下文、空分析器与常假回调的构造输入 T3 上：
`secondStrength?`、`cfgC1a`、`cfgC1b`、`cfgC2a`、`cfgC2aPos`、`cfgC2b`、`cfgC3` 返回 `none`，
`cfgC4a`、`cfgC4b`、`cfgC5a`、`cfgC5b`、`cfgC6` 返回 `some .intermediate`。
注：博文 `072:42` 不作为没有本级一类点的直接证据，T3 不作淘汰判例，亦不证明对应行情无背驰。 -/
theorem eval_T3_072_pure_morphology :
    secondStrength? dT3 alwaysFalseJudge .down 6 = none ∧
    secondStrengthWith cfgC1a dT3 alwaysFalseJudge alwaysFalseConsol none (some dynCtxT3) .down 6 = none ∧
    secondStrengthWith cfgC1b dT3 alwaysFalseJudge alwaysFalseConsol none (some dynCtxT3) .down 6 = none ∧
    secondStrengthCore cfgC2a dT3 alwaysFalseJudge alwaysFalseConsol none .down 6 = none ∧
    secondStrengthCore cfgC2aPos dT3 alwaysFalseJudge alwaysFalseConsol none .down 6 = none ∧
    secondStrengthWith cfgC2b dT3 alwaysFalseJudge alwaysFalseConsol none (some dynCtxT3) .down 6 = none ∧
    secondStrengthCore cfgC3 dT3 alwaysFalseJudge alwaysFalseConsol none .down 6 = none ∧
    secondStrengthCore cfgC4a dT3 alwaysFalseJudge alwaysFalseConsol none .down 6 = some .intermediate ∧
    secondStrengthCore cfgC4b dT3 alwaysFalseJudge alwaysFalseConsol none .down 6 = some .intermediate ∧
    secondStrengthCore cfgC5a dT3 alwaysFalseJudge alwaysFalseConsol none .down 6 = some .intermediate ∧
    secondStrengthCore cfgC5b dT3 alwaysFalseJudge alwaysFalseConsol none .down 6 = some .intermediate ∧
    secondStrengthCore cfgC6 dT3 alwaysFalseJudge alwaysFalseConsol none .down 6 = some .intermediate := by
  decide +kernel

end MorphCaseT3

/-! ### 二、构造输入 T4（中阴结束后处于 `.oscillation` 阶段） -/

section OscPhaseCaseT4

def o0 : Seg ℚ := mkSegQ .down 10 14 14 10 0 1 (by decide) (by decide) (by decide) (by decide)
def o1 : Seg ℚ := mkSegQ .up   10 14 10 14 1 2 (by decide) (by decide) (by decide) (by decide)
def o2 : Seg ℚ := mkSegQ .down 10 14 14 10 2 3 (by decide) (by decide) (by decide) (by decide)
def o3 : Seg ℚ := mkSegQ .down 8  10 10 8  3 4 (by decide) (by decide) (by decide) (by decide)
def o4 : Seg ℚ := mkSegQ .up   8  13 8  13 4 5 (by decide) (by decide) (by decide) (by decide)
def o5 : Seg ℚ := mkSegQ .down 10 13 13 10 5 6 (by decide) (by decide) (by decide) (by decide)

def oZ0 : Center ℚ := ⟨0, o0, o1, o2, [], by decide, by simp⟩
def oSteps : List (Seg ℚ) := [o0, o1, o2, o3, o4, o5]

def dT4 : Decomposition ℚ where
  depth := 1
  rule := ruleS
  steps := oSteps
  marks := [0]
  closingDir? := fun i => oSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg oSteps[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := [oZ0]
    chronological := by decide
    actual := by
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      decide
    respectsCuts := by
      intro z hz j hj
      obtain rfl := List.mem_singleton.mp hz
      obtain rfl := List.mem_singleton.mp hj
      decide
    accounts := by simp
    origin := 0
    originBounded := by decide
  }

/-- 来源研究稿 `Research2597/CasesAndWitnesses.lean`（`eval_T4_101_oscillation_eliminates_noPhase`）。
在处于 `.oscillation` 阶段的构造输入 T4（非原图行情）上：`phaseAt dT4 6 = some .oscillation` 且
`oscillationPoint dT4 .up 6 = true`；无中阴门配置 `cfgC4b` 与 `cfgC5b` 返回 `some .intermediate`，
所列带中阴门配置均返回 `none`。依据 `101:42` 中阴结束后不再有同一观察级别严格第一、二类买卖点，
淘汰把 `cfgC4b`、`cfgC5b` 用作同一观察级别、同一阶段严格二类标签的用途。 -/
theorem eval_T4_101_oscillation_eliminates_noPhase :
    phaseAt dT4 6 = some .oscillation ∧
    oscillationPoint dT4 .up 6 = true ∧
    secondStrengthCore cfgC4b dT4 alwaysFalseJudge alwaysFalseConsol none .up 6 = some .intermediate ∧
    secondStrengthCore cfgC5b dT4 alwaysFalseJudge alwaysFalseConsol none .up 6 = some .intermediate ∧
    secondStrength? dT4 alwaysFalseJudge .up 6 = none ∧
    secondStrengthCore cfgC2a dT4 alwaysFalseJudge alwaysFalseConsol none .up 6 = none ∧
    secondStrengthCore cfgC2aPos dT4 alwaysFalseJudge alwaysFalseConsol none .up 6 = none ∧
    secondStrengthWith cfgC2b dT4 alwaysFalseJudge alwaysFalseConsol none none .up 6 = none ∧
    secondStrengthCore cfgC3 dT4 alwaysFalseJudge alwaysFalseConsol none .up 6 = none ∧
    secondStrengthCore cfgC4a dT4 alwaysFalseJudge alwaysFalseConsol none .up 6 = none ∧
    secondStrengthCore cfgC5a dT4 alwaysFalseJudge alwaysFalseConsol none .up 6 = none ∧
    secondStrengthCore cfgC6 dT4 alwaysFalseJudge alwaysFalseConsol none .up 6 = none := by
  decide +kernel

end OscPhaseCaseT4

/-! ### 三、多给一段前史的三段深度 0 输入 T7 与三段 `C5a` / `C6` 分歧见证 -/

section BaseDepthCaseT7

def gPrev : Seg ℚ := mkSegQ .up   10 20 10 20 0 1 (by decide) (by decide) (by decide) (by decide)
def gReb  : Seg ℚ := mkSegQ .down 12 20 20 12 1 2 (by decide) (by decide) (by decide) (by decide)
def gTest : Seg ℚ := mkSegQ .up   12 18 12 18 2 3 (by decide) (by decide) (by decide) (by decide)
def gSteps : List (Seg ℚ) := [gPrev, gReb, gTest]

def dT7 : Decomposition ℚ where
  depth := 0
  rule := ruleS
  steps := gSteps
  marks := [0]
  closingDir? := fun i => gSteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg gSteps[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := []
    chronological := by decide
    actual := by intro z hz; cases hz
    respectsCuts := by intro z hz; cases hz
    accounts := by simp
    origin := 1
    originBounded := by decide
  }

/-- 来源研究稿 `Research2597/CasesAndWitnesses.lean`（`eval_T7_054_depth0_no_prior_center`）。
在深度 0、无前枢、且多给了一段前史 `gPrev` 的三段构造输入 `dT7`（`origin = 1`、`cut = 3`，非原图行情）上：
`cfgC5a` 与 `cfgC6` 返回 `some .intermediate`，所列其余候选返回 `none`。
注：博文 `054:24` 从 `g0` 起只走两段，未指定层号或强弱档；只给两段时研究稿参数族全配置均返回 `none`
（见 `Chan.Proofs.SecondPointCandidatesDefs.allWith_needPrior` 与
`ChanTest.Fm2597AuditCandidatesWitnesses.startTwo`），不可据此称 `cfgC5a`/`cfgC6` 覆盖了两段冷启动输入。 -/
theorem eval_T7_054_depth0_no_prior_center :
    secondStrength? dT7 alwaysFalseJudge .down 3 = none ∧
    secondStrengthCore cfgC2a dT7 alwaysFalseJudge alwaysFalseConsol none .down 3 = none ∧
    secondStrengthCore cfgC2aPos dT7 alwaysFalseJudge alwaysFalseConsol none .down 3 = none ∧
    secondStrengthWith cfgC2b dT7 alwaysFalseJudge alwaysFalseConsol none none .down 3 = none ∧
    secondStrengthCore cfgC3 dT7 alwaysFalseJudge alwaysFalseConsol none .down 3 = none ∧
    secondStrengthCore cfgC4a dT7 alwaysFalseJudge alwaysFalseConsol none .down 3 = none ∧
    secondStrengthCore cfgC5a dT7 alwaysFalseJudge alwaysFalseConsol none .down 3 = some .intermediate ∧
    secondStrengthCore cfgC6 dT7 alwaysFalseJudge alwaysFalseConsol none .down 3 = some .intermediate := by
  decide +kernel

def gTestBreak : Seg ℚ := mkSegQ .up 12 22 12 22 2 3 (by decide) (by decide) (by decide) (by decide)
def gStepsBreak : List (Seg ℚ) := [gPrev, gReb, gTestBreak]

def dShortC5aVsC6 : Decomposition ℚ where
  depth := 0
  rule := ruleS
  steps := gStepsBreak
  marks := [0]
  closingDir? := fun i => gStepsBreak[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg gStepsBreak[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := []
    chronological := by decide
    actual := by intro z hz; cases hz
    respectsCuts := by intro z hz; cases hz
    accounts := by simp
    origin := 1
    originBounded := by decide
  }

/-- 来源研究稿 `Research2597/CasesAndWitnesses.lean`（`wit_shortest_3seg_c5a_vs_c6`）。
三段构造输入上 `cfgC5a`（`none`）与 `cfgC6`（`some .weak`）的分歧见证（不含本级一类为真的前提）。
因 `secondStrengthCore` 在 `cut < 3` 时恒空，此输入按当前接口输入段数已达下界，不代表市场最短路径。 -/
theorem wit_shortest_3seg_c5a_vs_c6 :
    secondStrengthCore cfgC5a dShortC5aVsC6 alwaysFalseJudge alwaysFalseConsol none .down 3 = none ∧
    secondStrengthCore cfgC6 dShortC5aVsC6 alwaysFalseJudge alwaysFalseConsol none .down 3 = some .weak := by
  decide +kernel

end BaseDepthCaseT7

/-! ### 四、四条规则上的存在性可达见证（主深 1、具体持证输入） -/

section FourRulesReachability

def hRuleReach : List ℚ := [12, 15, 12, 15, 19, 17, 18, 17, 20, 13, 18]
def hRuleTurn : List ℚ := hRuleReach.take 9

def rm0 : Seg ℚ := mkSegQ .up   12 15 12 15 0 1 (by decide) (by decide) (by decide) (by decide)
def rm1 : Seg ℚ := mkSegQ .down 12 15 15 12 1 2 (by decide) (by decide) (by decide) (by decide)
def rm2 : Seg ℚ := mkSegQ .up   12 15 12 15 2 3 (by decide) (by decide) (by decide) (by decide)
def rm3 : Seg ℚ := mkSegQ .up   15 20 15 20 3 8 (by decide) (by decide) (by decide) (by decide)
def rm4 : Seg ℚ := mkSegQ .down 13 20 20 13 8 9 (by decide) (by decide) (by decide) (by decide)
def rm5 : Seg ℚ := mkSegQ .up   13 18 13 18 9 10 (by decide) (by decide) (by decide) (by decide)
def rmZ0 : Center ℚ := ⟨0, rm0, rm1, rm2, [], by decide, by simp⟩
def rmSteps : List (Seg ℚ) := [rm0, rm1, rm2, rm3, rm4, rm5]

def mkRuleReachD1 (r : BlockRule.{0}) : Decomposition ℚ where
  depth := 1
  rule := r
  steps := rmSteps
  marks := [0]
  closingDir? := fun i => rmSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg rmSteps[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := [rmZ0]
    chronological := by decide
    actual := by
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      decide
    respectsCuts := by
      intro z hz j hj
      obtain rfl := List.mem_singleton.mp hz
      obtain rfl := List.mem_singleton.mp hj
      decide
    accounts := by simp
    origin := 4
    originBounded := by decide
  }

def rs0 : Seg ℚ := mkSegQ .up   15 19 15 19 3 4 (by decide) (by decide) (by decide) (by decide)
def rs1 : Seg ℚ := mkSegQ .down 17 19 19 17 4 5 (by decide) (by decide) (by decide) (by decide)
def rs2 : Seg ℚ := mkSegQ .up   17 18 17 18 5 6 (by decide) (by decide) (by decide) (by decide)
def rs3 : Seg ℚ := mkSegQ .down 17 18 18 17 6 7 (by decide) (by decide) (by decide) (by decide)
def rsZ : Center ℚ := ⟨1, rs1, rs2, rs3, [], by decide, by simp⟩
def rsSteps : List (Seg ℚ) := [rs0, rs1, rs2, rs3]

def mkSubConsolStage (r : BlockRule.{0}) : Decomposition ℚ where
  depth := 0
  rule := r
  steps := rsSteps
  marks := [0]
  closingDir? := fun i => rsSteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg rsSteps[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := [rsZ]
    chronological := by decide
    actual := by
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      decide
    respectsCuts := by
      intro z hz j hj
      obtain rfl := List.mem_singleton.mp hz
      obtain rfl := List.mem_singleton.mp hj
      decide
    accounts := by simp
    origin := 0
    originBounded := by decide
  }

def mkSubConsolFrame (r : BlockRule.{0}) : DivFrame r 0 hRuleTurn where
  stage := mkSubConsolStage r
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 4 at i
    change let s := rsSteps[i.val]
      s.source.last < hRuleTurn.length ∧
      bounds? hRuleTurn s.source = some (s.range.lo, s.range.hi) ∧
      hRuleTurn[s.source.first]? = some (DirectedEndpoints.fromSeg s).entry ∧
      hRuleTurn[s.source.last]? = some (DirectedEndpoints.fromSeg s).exit
    clear r
    fin_cases i <;> decide +kernel
  chronological := by
    change rsSteps.Pairwise (fun a b => a.source.last ≤ b.source.first)
    decide +kernel
  opened := some 7
  boundary := by
    intro j hj; obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl (by decide)⟩

def mkRuleAnalyse (r : BlockRule.{0}) : DivAnalysis r := fun k h =>
  if hk0 : k = 0 then
    if hh : h = hRuleTurn then some (hk0 ▸ hh ▸ mkSubConsolFrame r) else none
  else none

def ruleSubSpec : ForceSpec :=
  ⟨⟨⟨3, 4, by decide⟩, ⟨7, 8, by decide⟩, none, by decide⟩,
   ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

def mkRuleDynCtx (r : BlockRule.{0}) : DynamicsCtx :=
  ⟨r, mkRuleAnalyse r, 0, 0, 0, hRuleReach, [], ruleSubSpec, bigSpecBase, .strict⟩

/-- 来源研究稿 `Research2597/CasesAndWitnesses.lean`（`wit_reach_four_rules_c2b_c4a_c5a_c6`）。
存在性见证：在 `ℚ`、主深 1、小深 0、卖侧 `cut = 6` 的具体持证构造输入 `mkRuleReachD1 r`
（`marks = [0]`、无完成块）上，对列表中的四条具体规则（前三者子规则取默认参数的 `carryNineRule`，
第四者为 `noCapRule`），`secondStrength?` 返回 `none`，而 `cfgC2b`、`cfgC4a`、`cfgC5a`、`cfgC6`
均返回 `some .intermediate`。本定理为四个存在见证，不声称任意子规则、任意深度或规范塔上可达。 -/
theorem wit_reach_four_rules_c2b_c4a_c5a_c6 :
    let rules : List BlockRule.{0} :=
      [sameLevelRule 0 (carryNineRule CarryNineParams.default),
       sameLevelSearchLeadRule 0 (carryNineRule CarryNineParams.default),
       sameLevelSearchLeadRule 1 (carryNineRule CarryNineParams.default),
       noCapRule]
    rules.all (fun r =>
      let d := mkRuleReachD1 r
      let dyn := some (mkRuleDynCtx r)
      secondStrength? d alwaysFalseJudge .down 6 == none &&
      secondStrengthWith cfgC2b d alwaysFalseJudge alwaysFalseConsol none dyn .down 6 == some .intermediate &&
      secondStrengthCore cfgC4a d alwaysFalseJudge alwaysFalseConsol none .down 6 == some .intermediate &&
      secondStrengthCore cfgC5a d alwaysFalseJudge alwaysFalseConsol none .down 6 == some .intermediate &&
      secondStrengthCore cfgC6 d alwaysFalseJudge alwaysFalseConsol none .down 6 == some .intermediate) = true := by
  decide +kernel

def dSL1BigSteps : List (Seg ℚ) := [bg0, bg1, bg2, bg3, bg4, bg5, bg6, bg7, b8T1a, b9T1a]

/-- `sameLevelSearchLeadRule 1 ruleS` 深度 1 上的具体构造分解（`marks = [0]`）。 -/
def dSL1Big : Decomposition ℚ where
  depth := 1
  rule := sameLevelSearchLeadRule 1 ruleS
  steps := dSL1BigSteps
  marks := [0]
  closingDir? := fun i => dSL1BigSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg dSL1BigSteps[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := [bgZ1, bgZ2]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl <;> decide
    accounts := by simp
    origin := 8
    originBounded := by decide
  }

def dSL1Sub : Decomposition ℚ where
  depth := 0
  rule := sameLevelSearchLeadRule 1 ruleS
  steps := sbSteps8
  marks := [0, 8]
  closingDir? := fun i => sbSteps8[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg sbSteps8[i.val]
    legal := by
      intro p hp
      simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
        List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton] at hp
      subst hp
      rfl
    completed := [sbFin]
    aligned := rfl
    centers := [sbZ1, sbZ2]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
    accounts := by
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      rfl
    origin := 8
    originBounded := by decide
  }

/-- 来源研究稿 `Research2597/CasesAndWitnesses.lean`（`wit_reach_sameLevelSearchLead1_c2a_sameRule`）。
存在性见证：在 `sameLevelSearchLeadRule 1 ruleS`、主深 1 小深 0 的具体持证构造输入上，
`secondStrength?` 返回 `none`，而同规则 `cfgC2a` 与 `cfgC2aPos` 返回 `some .intermediate`。
本定理针对特定子规则 `ruleS`，不声称任意子规则皆有正例。 -/
theorem wit_reach_sameLevelSearchLead1_c2a_sameRule :
    let subCtx : SubFirstCtx ℚ := ⟨dSL1Sub, divJudge recipe2597 .strict hT1a, 8⟩
    secondStrength? dSL1Big alwaysFalseJudge .up 10 = none ∧
    secondStrengthCore cfgC2a dSL1Big alwaysFalseJudge alwaysFalseConsol (some subCtx) .up 10 = some .intermediate ∧
    secondStrengthCore cfgC2aPos dSL1Big alwaysFalseJudge alwaysFalseConsol (some subCtx) .up 10 = some .intermediate := by
  decide +kernel

end FourRulesReachability

/-! ### 五、并列候选之间的补充函数分歧见证与组合入口见证 -/

section PairwiseDivergences

/-- 来源研究稿 `Research2597/CasesAndWitnesses.lean`（`wit_div_c2b_vs_c2a_single_center_sub`）。
函数分歧见证：给定单枢小级分析器上下文、次级上下文取 `none` 时，
`cfgC2b` 返回 `some .intermediate` 而 `cfgC2a`、`cfgC2aPos` 返回 `none`。
相反方向（`cfgC2a` 非空而 `cfgC2b` 缺动力学上下文为空）见
`ChanTest.Fm2597AuditCandidatesWitnesses.contextsAreIndependent`，二者无无条件包含关系。 -/
theorem wit_div_c2b_vs_c2a_single_center_sub :
    let d := mkRuleReachD1 ruleS
    let dyn := some (mkRuleDynCtx ruleS)
    secondStrengthWith cfgC2b d alwaysFalseJudge alwaysFalseConsol none dyn .down 6 = some .intermediate ∧
    secondStrengthCore cfgC2a d alwaysFalseJudge alwaysFalseConsol none .down 6 = none ∧
    secondStrengthCore cfgC2aPos d alwaysFalseJudge alwaysFalseConsol none .down 6 = none := by
  decide +kernel

/-- 来源研究稿 `Research2597/CasesAndWitnesses.lean`（`wit_div_c3_vs_c2a_c5a`）。
函数分歧见证：在无上层完成块但提供小级一买上下文的 `dSL1Big` 上，
`cfgC3` 返回 `none`，而 `cfgC2a`、`cfgC5a`、`cfgC6` 返回 `some .intermediate`。 -/
theorem wit_div_c3_vs_c2a_c5a :
    let subCtx : SubFirstCtx ℚ := ⟨dSL1Sub, divJudge recipe2597 .strict hT1a, 8⟩
    secondStrengthCore cfgC3 dSL1Big alwaysFalseJudge alwaysFalseConsol (some subCtx) .up 10 = none ∧
    secondStrengthCore cfgC2a dSL1Big alwaysFalseJudge alwaysFalseConsol (some subCtx) .up 10 = some .intermediate ∧
    secondStrengthCore cfgC5a dSL1Big alwaysFalseJudge alwaysFalseConsol (some subCtx) .up 10 = some .intermediate ∧
    secondStrengthCore cfgC6 dSL1Big alwaysFalseJudge alwaysFalseConsol (some subCtx) .up 10 = some .intermediate := by
  decide +kernel

/-- 来源研究稿 `Research2597/CasesAndWitnesses.lean`（`wit_div_c3_vs_c2_no_sub`）。
函数分歧见证：在提供本级完成块 `dT1a` 但未提供次级或动力学上下文（`none`）时，
`cfgC3` 返回 `some .intermediate`，而 `cfgC2a`、`cfgC2b` 返回 `none`。
未提供上下文不代表次级事件不存在。 -/
theorem wit_div_c3_vs_c2_no_sub :
    let j := divJudge recipe2597 .strict hT1a
    let c := realConsolRetestJudge recipe2597 .strict hT1a
    secondStrengthCore cfgC3 dT1a j c none .up 10 = some .intermediate ∧
    secondStrengthCore cfgC2a dT1a j c none .up 10 = none ∧
    secondStrengthWith cfgC2b dT1a j c none none .up 10 = none := by
  decide +kernel

/-- 来源研究稿 `Research2597/CasesAndWitnesses.lean`（`wit_combined_c0_plus_c5a`）。
组合入口见证：在构造输入 `dT1a` 上，主干 `secondStrength?` 返回 `none`，
`secondStrengthCombined cfgC5a.toFull` 返回 `some .intermediate`。 -/
theorem wit_combined_c0_plus_c5a :
    let j := divJudge recipe2597 .strict hT1a
    let c := realConsolRetestJudge recipe2597 .strict hT1a
    secondStrength? dT1a j .up 10 = none ∧
    secondStrengthCombined cfgC5a.toFull dT1a j c (some subCtxT1a) (some dynCtxT1aNow) .up 10 = some .intermediate := by
  decide +kernel

end PairwiseDivergences

end ChanTest.Fm2597CasesAndReachWitnesses
