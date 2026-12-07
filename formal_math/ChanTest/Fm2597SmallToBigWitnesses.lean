module

public import Chan.Proofs.SecondPointCandidatesDefs
public import ChanTest.Fm2556SmallToBigWitnesses
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# #2597 候选入口在小转大骨架构造输入（T1a、T1b、T2、T5、T6）上的求值见证（Refs #2604）

本模块收纳票 #2597 研究稿 `Defs.lean` 中仅供见证使用的无中阴门配置（`cfgC4b`、`cfgC5b`），
以及研究稿 `CasesAndWitnesses.lean` 第一节的共享构造输入与 5 条内核求值见证定理。

## 口径说明（以 #2597 结论与独审订正为准）

1. `cfgC4b` 与 `cfgC5b` 是 #2597 未落地的候选配置，仅供见证使用；把去掉中阴门的两个变体当作同一观察级别、
   同一阶段的严格二类标签已按用途淘汰（依据 `101:42` 阶段排除）。主干现行声明为
   `Chan.Defs.Signal.secondStrength?`。
2. 本模块各组判例数字均为保留相应价格次序的构造，层深、力度窗、配方与账本另有设定，不是原图行情复算。
   内核求值定理只证给定函数在给定输入上的输出，不替输入证明其等价于原文原图。
3. T1a 回试终价 `8` 位于原末枢核 `[13, 14]` 下方（非核内）；T1b 的反弹停留在核下（`10 < 13`），
   `021:44` 讲一买后二买位置，单引 `021:44` 不足以给 T1b 判买或淘汰回拉锚。
4. T2 的力度配方与 `.weak` 档位属于构造选择；T5 不是裁决判例，仅作候选分歧见证；
   T6 两本账除 `origin` 外同时改变了切点标记、完成块与末枢延伸（见 `Fm2597AuditCandidatesWitnesses.originIsNotEnough`）。
-/

@[expose] public section

namespace ChanTest.Fm2597SmallToBigWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
open Chan.Proofs.SecondPointCandidatesDefs
open ChanTest.Fm2556SmallToBigWitnesses

/-- #2597 仅供见证使用的未落地候选配置 C4b：回拉末枢、不创新极值、不设中阴门、需前枢。
把去掉中阴门的变体当作同一观察级别、同一阶段的严格二类标签已按用途淘汰。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def cfgC4b : CoreSecondConfig :=
  ⟨.morphPullbackCenter, .noNewExtreme, .anyPhase, .requirePriorCenter⟩

/-- #2597 仅供见证使用的未落地候选配置 C5b：局部锚、带回试门、不设中阴门、先导枢可选。
把去掉中阴门的变体当作同一观察级别、同一阶段的严格二类标签已按用途淘汰。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def cfgC5b : CoreSecondConfig :=
  ⟨.localTurnExtreme, .noNewExtremeOrConsolDiv, .anyPhase, .optionalPriorCenter⟩

/-- 构造有理数段 `Chan.Defs.Alt.Seg ℚ` 的局部辅助函数。 -/
def mkSegQ (d : Dir) (lo hi en ex : ℚ) (f l : Nat)
    (hle : lo ≤ hi) (hfl : f ≤ l) (hen : lo ≤ en ∧ en ≤ hi) (hex : lo ≤ ex ∧ ex ≤ hi) : Seg ℚ :=
  Seg.ofBounds d ⟨lo, hi, hle⟩ ⟨f, l, hfl⟩ en ex hen hex

/-- 端点差力度配方，使用恒等势和 interiorOnly 端点约定；严格比较由调用方传入 .strict。 -/
def recipe2597 : ForceRecipe := ⟨⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

/-- 恒返回 false 的力度回调，用于让构造输入不通过相应力度门。 -/
def alwaysFalseJudge : StrengthJudge ℚ := fun _ _ _ _ => false

/-- 常假回试盘整背驰回调。 -/
def alwaysFalseConsol : RetestConsolJudge ℚ := fun _ _ _ _ => false

/-! ### 共享小转大双枢下跌骨架与 T1a / T1b / T2 / T5 / T6 构造输入 -/

section SmallToBigFamily

/-- 公共前 16 个价格点（索引 `0..15`，止于 `4`）：保留价格次序的构造，非原图行情。 -/
def hTurnBase : List ℚ := [22, 20, 21, 20, 15, 13, 14, 13, 10, 11, 10, 7, 6, 7, 6, 4]

def bg0 : Seg ℚ := mkSegQ .down 20 22 22 20 0 1 (by decide) (by decide) (by decide) (by decide)
def bg1 : Seg ℚ := mkSegQ .up   20 21 20 21 1 2 (by decide) (by decide) (by decide) (by decide)
def bg2 : Seg ℚ := mkSegQ .down 20 21 21 20 2 3 (by decide) (by decide) (by decide) (by decide)
def bg3 : Seg ℚ := mkSegQ .down 15 20 20 15 3 4 (by decide) (by decide) (by decide) (by decide)
def bg4 : Seg ℚ := mkSegQ .down 13 15 15 13 4 5 (by decide) (by decide) (by decide) (by decide)
def bg5 : Seg ℚ := mkSegQ .up   13 14 13 14 5 6 (by decide) (by decide) (by decide) (by decide)
def bg6 : Seg ℚ := mkSegQ .down 13 14 14 13 6 7 (by decide) (by decide) (by decide) (by decide)
def bg7 : Seg ℚ := mkSegQ .down 4  13 13 4  7 15 (by decide) (by decide) (by decide) (by decide)

def bgZ1 : Center ℚ := ⟨0, bg0, bg1, bg2, [], by decide, by simp⟩
def bgZ2 : Center ℚ := ⟨4, bg4, bg5, bg6, [], by decide, by simp⟩

def sb0 : Seg ℚ := mkSegQ .down 10 13 13 10 7  8  (by decide) (by decide) (by decide) (by decide)
def sb1 : Seg ℚ := mkSegQ .up   10 11 10 11 8  9  (by decide) (by decide) (by decide) (by decide)
def sb2 : Seg ℚ := mkSegQ .down 10 11 11 10 9  10 (by decide) (by decide) (by decide) (by decide)
def sb3 : Seg ℚ := mkSegQ .down 7  10 10 7  10 11 (by decide) (by decide) (by decide) (by decide)
def sb4 : Seg ℚ := mkSegQ .down 6  7  7  6  11 12 (by decide) (by decide) (by decide) (by decide)
def sb5 : Seg ℚ := mkSegQ .up   6  7  6  7  12 13 (by decide) (by decide) (by decide) (by decide)
def sb6 : Seg ℚ := mkSegQ .down 6  7  7  6  13 14 (by decide) (by decide) (by decide) (by decide)
def sb7 : Seg ℚ := mkSegQ .down 4  6  6  4  14 15 (by decide) (by decide) (by decide) (by decide)

def sbZ1 : Center ℚ := ⟨0, sb0, sb1, sb2, [], by decide, by simp⟩
def sbZ2 : Center ℚ := ⟨4, sb4, sb5, sb6, [], by decide, by simp⟩
def sbSteps8 : List (Seg ℚ) := [sb0, sb1, sb2, sb3, sb4, sb5, sb6, sb7]

def sbFin : Finished sbSteps8 where
  first := 0
  stop := 8
  bounded := by decide
  centers := [sbZ1, sbZ2]
  inside := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i _ _ hi seed
    change i + 3 ≤ 8 at hi
    have hh : i ≤ 5 := by omega
    interval_cases i <;> revert seed <;> decide +kernel

/-- 次级深度 0 八段完成分解（切点 `8` 对应原始索引 `15`）。 -/
def subDecompBase : Decomposition ℚ where
  depth := 0
  rule := ruleS
  steps := sbSteps8
  marks := [0, 8]
  closingDir? := fun i => sbSteps8[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg sbSteps8[i.val]
    legal := by intro _ _; rfl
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

/-- 次级深度 0 在 `hTurnBase` 上的在线帧段表。 -/
def sbStepsOnline : List (Seg ℚ) := [sb0, sb1, sb2, sb3, sb4, sb5, sb6]

def subStageOnline : Decomposition ℚ where
  depth := 0
  rule := ruleS
  steps := sbStepsOnline
  marks := [0]
  closingDir? := fun i => sbStepsOnline[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg sbStepsOnline[i.val]
    legal := by simp
    completed := []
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
      rcases hz with rfl | rfl <;> rcases hj with rfl <;> decide
    accounts := by simp
    origin := 0
    originBounded := by decide
  }

def subFrameTurn : DivFrame ruleS 0 hTurnBase where
  stage := subStageOnline
  atRule := rfl
  atDepth := rfl
  observed := by intro i; change Fin 7 at i; fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 14
  boundary := by
    intro j hj; obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl (by decide)⟩

/-- 次级趋势底背驰构造规格（`[10, 11]` 幅 3 对比 `[14, 15]` 幅 2）。 -/
def subSpecBase : ForceSpec :=
  ⟨⟨⟨10, 11, by decide⟩, ⟨14, 15, by decide⟩, none, by decide⟩,
   ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

/-- 大级趋势背驰构造规格（`[3, 4]` 幅 5 对比 `[7, 15]` 幅 9）。 -/
def bigSpecBase : ForceSpec :=
  ⟨⟨⟨3, 4, by decide⟩, ⟨7, 15, by decide⟩, none, by decide⟩,
   ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

/-- 构造 10 段层 1 分解（前 8 段固定为 `bg0..bg7`，第 8、9 段为 `rebound`、`test`，`origin = orig`）。 -/
def mkBigDecomp10 (rebound test : Seg ℚ) (orig : Nat) (horig : orig ≤ 10) : Decomposition ℚ :=
  let steps : List (Seg ℚ) := [bg0, bg1, bg2, bg3, bg4, bg5, bg6, bg7, rebound, test]
  let fin1 : Finished steps := {
    first := 0
    stop := 8
    bounded := by simp [steps]
    centers := [bgZ1, bgZ2]
    inside := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨by decide, by decide, by rfl⟩
      · exact ⟨by decide, by decide, by rfl⟩
    ordered := by decide
    accounted := by
      intro i _ _ hi seed
      change i + 3 ≤ 8 at hi
      have hh : i ≤ 5 := by omega
      interval_cases i
      · exact by decide
      · exact by decide
      · exact by decide
      · exact by decide
      · exact by decide
      · exact by decide
  }
  {
    depth := 1
    rule := ruleS
    steps := steps
    marks := [0, 8]
    closingDir? := fun i => steps[i]?.map Seg.dir
    closingAtBase := fun h => by cases h
    ledger := {
      validMarks := by
        refine ⟨by decide, by decide, ?_⟩
        intro j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> simp [steps]
      price := fun i => DirectedEndpoints.fromSeg steps[i.val]
      legal := by intro _ _; rfl
      completed := [fin1]
      aligned := rfl
      centers := [bgZ1, bgZ2]
      chronological := by decide
      actual := by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact ⟨by simp [steps, bgZ1, Center.stop, Center.cover], rfl⟩
        · exact ⟨by simp [steps, bgZ2, Center.stop, Center.cover], rfl⟩
      respectsCuts := by
        intro z hz j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
        rcases hz with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
      accounts := by
        intro b hb
        obtain rfl := List.mem_singleton.mp hb
        rfl
      origin := orig
      originBounded := by simpa [steps] using horig
    }
  }

/-! #### 构造输入 T1a（无本级一买，反弹触及末枢核边 14，回试收 8 位于核下且不创新低；含 C1a/C1b 后缀翻转） -/

def hT1a : List ℚ := hTurnBase ++ [14, 8]
def tailT1a : List ℚ := [12, 9, 11]
def hT1aExt : List ℚ := hT1a ++ tailT1a

def b8T1a  : Seg ℚ := mkSegQ .up   4  14 4  14 15 16 (by decide) (by decide) (by decide) (by decide)
def b9T1a  : Seg ℚ := mkSegQ .down 8  14 14 8  16 17 (by decide) (by decide) (by decide) (by decide)
def b10T1a : Seg ℚ := mkSegQ .up   8  12 8  12 17 18 (by decide) (by decide) (by decide) (by decide)
def b11T1a : Seg ℚ := mkSegQ .down 9  12 12 9  18 19 (by decide) (by decide) (by decide) (by decide)
def b12T1a : Seg ℚ := mkSegQ .up   9  11 9  11 19 20 (by decide) (by decide) (by decide) (by decide)

def dT1a : Decomposition ℚ := mkBigDecomp10 b8T1a b9T1a 8 (by decide)

def bigStepsTurn7 : List (Seg ℚ) := [bg0, bg1, bg2, bg3, bg4, bg5, bg6]
def bigStageTurn7 : Decomposition ℚ where
  depth := 1
  rule := ruleS
  steps := bigStepsTurn7
  marks := [0]
  closingDir? := fun i => bigStepsTurn7[i]?.map Seg.dir
  closingAtBase := fun h => by cases h
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg bigStepsTurn7[i.val]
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
    origin := 0
    originBounded := by decide
  }

def bigFrameTurn : DivFrame ruleS 1 hTurnBase where
  stage := bigStageTurn7
  atRule := rfl
  atDepth := rfl
  observed := by intro i; change Fin 7 at i; fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 7
  boundary := by
    intro j hj; obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl (by decide)⟩

def bigFrameT1aNow : DivFrame ruleS 1 hT1a where
  stage := dT1a
  atRule := rfl
  atDepth := rfl
  observed := by intro i; change Fin 10 at i; fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; cases hj

def bgZ3T1a : Center ℚ := ⟨8, b8T1a, b9T1a, b10T1a, [b11T1a, b12T1a], by decide, by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide⟩

def bigStepsT1aExt : List (Seg ℚ) :=
  [bg0, bg1, bg2, bg3, bg4, bg5, bg6, bg7, b8T1a, b9T1a, b10T1a, b11T1a, b12T1a]

def bigFin1T1aExt : Finished bigStepsT1aExt where
  first := 0
  stop := 8
  bounded := by decide
  centers := [bgZ1, bgZ2]
  inside := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i _ _ hi seed
    change i + 3 ≤ 8 at hi
    have hh : i ≤ 5 := by omega
    interval_cases i <;> revert seed <;> decide +kernel

def bigFin2T1aExt : Finished bigStepsT1aExt where
  first := 8
  stop := 13
  bounded := by decide
  centers := [bgZ3T1a]
  inside := by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    decide
  ordered := by decide
  accounted := by
    intro i _ hlo hi seed
    change 8 ≤ i at hlo
    change i + 3 ≤ 13 at hi
    have hh : i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases hh with rfl | rfl | rfl <;> revert seed <;> decide +kernel

def bigStageT1aExt : Decomposition ℚ where
  depth := 1
  rule := ruleS
  steps := bigStepsT1aExt
  marks := [0, 8, 13]
  closingDir? := fun i => bigStepsT1aExt[i]?.map Seg.dir
  closingAtBase := fun h => by cases h
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg bigStepsT1aExt[i.val]
    legal := by intro _ _; rfl
    completed := [bigFin1T1aExt, bigFin2T1aExt]
    aligned := rfl
    centers := [bgZ1, bgZ2, bgZ3T1a]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> decide
    accounts := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> rfl
    origin := 8
    originBounded := by decide
  }

def bigFrameT1aExt : DivFrame ruleS 1 hT1aExt where
  stage := bigStageT1aExt
  atRule := rfl
  atDepth := rfl
  observed := by intro i; change Fin 13 at i; fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; cases hj

def sbZ2Ext : Center ℚ := ⟨4, sb4, sb5, sb6, [sb7, b8T1a], by decide, by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide⟩

def sbStepsT1aExt : List (Seg ℚ) := [sb0, sb1, sb2, sb3, sb4, sb5, sb6, sb7, b8T1a, b9T1a]

def subStageT1aExt : Decomposition ℚ where
  depth := 0
  rule := ruleS
  steps := sbStepsT1aExt
  marks := [0]
  closingDir? := fun i => sbStepsT1aExt[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg sbStepsT1aExt[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := [sbZ1, sbZ2Ext]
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
    origin := 0
    originBounded := by decide
  }

def subFrameT1aNow : DivFrame ruleS 0 hT1a where
  stage := subStageT1aExt
  atRule := rfl
  atDepth := rfl
  observed := by intro i; change Fin 10 at i; fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; cases hj

def subFrameT1aExt : DivFrame ruleS 0 hT1aExt where
  stage := subStageT1aExt
  atRule := rfl
  atDepth := rfl
  observed := by intro i; change Fin 10 at i; fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; cases hj

/-- T1a 双层分析器（仅认识指定构造历史）。 -/
def analyseT1a : DivAnalysis ruleS := fun k h =>
  if hk1 : k = 1 then
    if h0 : h = hTurnBase then some (hk1 ▸ h0 ▸ bigFrameTurn)
    else if h1 : h = hT1a then some (hk1 ▸ h1 ▸ bigFrameT1aNow)
    else if h2 : h = hT1aExt then some (hk1 ▸ h2 ▸ bigFrameT1aExt)
    else none
  else if hk0 : k = 0 then
    if h0 : h = hTurnBase then some (hk0 ▸ h0 ▸ subFrameTurn)
    else if h1 : h = hT1a then some (hk0 ▸ h1 ▸ subFrameT1aNow)
    else if h2 : h = hT1aExt then some (hk0 ▸ h2 ▸ subFrameT1aExt)
    else none
  else none

def subCtxT1a : SubFirstCtx ℚ := ⟨subDecompBase, divJudge recipe2597 .strict hT1a, 8⟩

def dynCtxT1aNow : DynamicsCtx :=
  ⟨ruleS, analyseT1a, 0, 0, 0, hT1a, [], subSpecBase, bigSpecBase, .strict⟩

def dynCtxT1aExt : DynamicsCtx :=
  ⟨ruleS, analyseT1a, 0, 0, 0, hT1a, tailT1a, subSpecBase, bigSpecBase, .strict⟩

/-- 来源研究稿 `Research2597/CasesAndWitnesses.lean`（`eval_T1a_053_smallToBig_and_c1_flip`）。
在保留价格次序的构造输入 T1a（原末枢核 `[13, 14]`，反弹触边 `14`，回试收 `8` 位于核下且不创新低，非原图行情）上：
1. 本级 `firstPoint = false`，主干 `secondStrength? = none`；
2. 固定同一历史前缀 `hT1a`、分解 `dT1a`、分析器 `analyseT1a` 与切点 `10`，只更换未观测后缀（`[]` 与 `tailT1a`），
   `cfgC1a` 与 `cfgC1b` 均由 `none` 翻为 `some .intermediate`（否定其作为在线入口的前缀不变性）；
3. `cfgC2a`、`cfgC2aPos`、`cfgC2b`、`cfgC3`、`cfgC4a`、`cfgC4b`、`cfgC5a`、`cfgC5b`、`cfgC6`
   在空尾上均返回 `some .intermediate`（档位为构造输入上的函数求值结果）。 -/
theorem eval_T1a_053_smallToBig_and_c1_flip :
    let j := divJudge recipe2597 .strict hT1a
    let c := realConsolRetestJudge recipe2597 .strict hT1a
    firstPoint dT1a j .up 8 = false ∧
    secondStrength? dT1a j .up 10 = none ∧
    secondStrengthWith cfgC1a dT1a j c (some subCtxT1a) (some dynCtxT1aNow) .up 10 = none ∧
    secondStrengthWith cfgC1b dT1a j c (some subCtxT1a) (some dynCtxT1aNow) .up 10 = none ∧
    secondStrengthWith cfgC1a dT1a j c (some subCtxT1a) (some dynCtxT1aExt) .up 10 = some .intermediate ∧
    secondStrengthWith cfgC1b dT1a j c (some subCtxT1a) (some dynCtxT1aExt) .up 10 = some .intermediate ∧
    secondStrengthCore cfgC2a dT1a j c (some subCtxT1a) .up 10 = some .intermediate ∧
    secondStrengthCore cfgC2aPos dT1a j c (some subCtxT1a) .up 10 = some .intermediate ∧
    secondStrengthWith cfgC2b dT1a j c (some subCtxT1a) (some dynCtxT1aNow) .up 10 = some .intermediate ∧
    secondStrengthCore cfgC3 dT1a j c (some subCtxT1a) .up 10 = some .intermediate ∧
    secondStrengthCore cfgC4a dT1a j c (some subCtxT1a) .up 10 = some .intermediate ∧
    secondStrengthCore cfgC4b dT1a j c (some subCtxT1a) .up 10 = some .intermediate ∧
    secondStrengthCore cfgC5a dT1a j c (some subCtxT1a) .up 10 = some .intermediate ∧
    secondStrengthCore cfgC5b dT1a j c (some subCtxT1a) .up 10 = some .intermediate ∧
    secondStrengthCore cfgC6 dT1a j c (some subCtxT1a) .up 10 = some .intermediate := by
  decide +kernel

/-! #### 构造输入 T1b（无本级一买，反弹停留在末枢下方 10，回试收 8 不创新低） -/

def hT1b : List ℚ := hTurnBase ++ [10, 8]
def b8T1b : Seg ℚ := mkSegQ .up   4 10 4  10 15 16 (by decide) (by decide) (by decide) (by decide)
def b9T1b : Seg ℚ := mkSegQ .down 8 10 10 8  16 17 (by decide) (by decide) (by decide) (by decide)
def dT1b : Decomposition ℚ := mkBigDecomp10 b8T1b b9T1b 8 (by decide)
def subCtxT1b : SubFirstCtx ℚ := ⟨subDecompBase, divJudge recipe2597 .strict hT1b, 8⟩
def dynCtxT1b : DynamicsCtx :=
  ⟨ruleS, analyseT1a, 0, 0, 0, hT1b, [], subSpecBase, bigSpecBase, .strict⟩

/-- 来源研究稿 `Research2597/CasesAndWitnesses.lean`（`eval_T1b_below_center`）。
在构造输入 T1b（反弹仅至 `10`，未触及原末枢核 `[13, 14]`，回试收 `8` 与 T1a 同价且都在核下，非原图行情）上：
主干 `secondStrength?`、`cfgC4a`、`cfgC4b` 返回 `none`，
`cfgC2a`、`cfgC2aPos`、`cfgC2b`、`cfgC3`、`cfgC5a`、`cfgC5b`、`cfgC6` 返回 `some .intermediate`。
注：博文 `021:44` 讲一买后二买可在枢上、枢中或枢下，单引 `021:44` 不足以给 T1b 判买或淘汰回拉锚。 -/
theorem eval_T1b_below_center :
    let j := divJudge recipe2597 .strict hT1b
    let c := realConsolRetestJudge recipe2597 .strict hT1b
    secondStrength? dT1b j .up 10 = none ∧
    secondStrengthCore cfgC4a dT1b j c (some subCtxT1b) .up 10 = none ∧
    secondStrengthCore cfgC4b dT1b j c (some subCtxT1b) .up 10 = none ∧
    secondStrengthCore cfgC2a dT1b j c (some subCtxT1b) .up 10 = some .intermediate ∧
    secondStrengthCore cfgC2aPos dT1b j c (some subCtxT1b) .up 10 = some .intermediate ∧
    secondStrengthWith cfgC2b dT1b j c (some subCtxT1b) (some dynCtxT1b) .up 10 = some .intermediate ∧
    secondStrengthCore cfgC3 dT1b j c (some subCtxT1b) .up 10 = some .intermediate ∧
    secondStrengthCore cfgC5a dT1b j c (some subCtxT1b) .up 10 = some .intermediate ∧
    secondStrengthCore cfgC5b dT1b j c (some subCtxT1b) .up 10 = some .intermediate ∧
    secondStrengthCore cfgC6 dT1b j c (some subCtxT1b) .up 10 = some .intermediate := by
  decide +kernel

/-! #### 构造输入 T2（无本级一买，回试跌破锚低 3 < 4 且给定力度配方回调为真） -/

def hT2 : List ℚ := hTurnBase ++ [11, 3]
def b8T2 : Seg ℚ := mkSegQ .up   4 11 4  11 15 16 (by decide) (by decide) (by decide) (by decide)
def b9T2 : Seg ℚ := mkSegQ .down 3 11 11 3  16 17 (by decide) (by decide) (by decide) (by decide)
def dT2 : Decomposition ℚ := mkBigDecomp10 b8T2 b9T2 8 (by decide)
def subCtxT2 : SubFirstCtx ℚ := ⟨subDecompBase, divJudge recipe2597 .strict hT2, 8⟩
def dynCtxT2 : DynamicsCtx :=
  ⟨ruleS, analyseT1a, 0, 0, 0, hT2, [], subSpecBase, bigSpecBase, .strict⟩

/-- 来源研究稿 `Research2597/CasesAndWitnesses.lean`（`eval_T2_break_with_consolDiv`）。
在构造输入 T2（回试末价 `3 < 4` 突破锚低，反弹末价 `11` 未触原枢下沿 `13`，所选配方 `recipe2597` 下
`realConsolRetestJudge = true`，非原图行情）上：`secondStrength?`、`cfgC4a`、`cfgC4b` 返回 `none`，
`cfgC2a`、`cfgC2aPos`、`cfgC2b`、`cfgC3`、`cfgC5a`、`cfgC5b`、`cfgC6` 返回 `some .weak`。
本输入中力度配方、两窗与 `.weak` 档位均为构造设定；`cfgC4a` 拒绝突破锚端的一般性证明见
`Chan.Proofs.SecondPointCandidatesAgreement.c4aRejectsBreak`。 -/
theorem eval_T2_break_with_consolDiv :
    let j := divJudge recipe2597 .strict hT2
    let c := realConsolRetestJudge recipe2597 .strict hT2
    c dT2 .up 7 9 = true ∧
    secondStrength? dT2 j .up 10 = none ∧
    secondStrengthCore cfgC4a dT2 j c (some subCtxT2) .up 10 = none ∧
    secondStrengthCore cfgC4b dT2 j c (some subCtxT2) .up 10 = none ∧
    secondStrengthCore cfgC2a dT2 j c (some subCtxT2) .up 10 = some .weak ∧
    secondStrengthCore cfgC2aPos dT2 j c (some subCtxT2) .up 10 = some .weak ∧
    secondStrengthWith cfgC2b dT2 j c (some subCtxT2) (some dynCtxT2) .up 10 = some .weak ∧
    secondStrengthCore cfgC3 dT2 j c (some subCtxT2) .up 10 = some .weak ∧
    secondStrengthCore cfgC5a dT2 j c (some subCtxT2) .up 10 = some .weak ∧
    secondStrengthCore cfgC5b dT2 j c (some subCtxT2) .up 10 = some .weak ∧
    secondStrengthCore cfgC6 dT2 j c (some subCtxT2) .up 10 = some .weak := by
  decide +kernel

/-! #### 分歧见证 T5（无本级一买，回试跌破锚低且给定力度回调为假，非裁决判例） -/

def hT5 : List ℚ := hTurnBase ++ [11, 1]
def b8T5 : Seg ℚ := mkSegQ .up   4 11 4  11 15 16 (by decide) (by decide) (by decide) (by decide)
def b9T5 : Seg ℚ := mkSegQ .down 1 11 11 1  16 17 (by decide) (by decide) (by decide) (by decide)
def dT5 : Decomposition ℚ := mkBigDecomp10 b8T5 b9T5 8 (by decide)
def subCtxT5 : SubFirstCtx ℚ := ⟨subDecompBase, divJudge recipe2597 .strict hT5, 8⟩
def dynCtxT5 : DynamicsCtx :=
  ⟨ruleS, analyseT1a, 0, 0, 0, hT5, [], subSpecBase, bigSpecBase, .strict⟩

/-- 来源研究稿 `Research2597/CasesAndWitnesses.lean`（`eval_T5_break_without_consolDiv_split`）。
分歧见证 T5（非裁决判例，无本级一买）：回试末价 `1 < 4` 突破锚低且 `realConsolRetestJudge = false` 时，
`cfgC2a`、`cfgC2b`、`cfgC3`、`cfgC5a` 返回 `none`，`cfgC2aPos` 与 `cfgC6` 返回 `some .weak`。
原文未裁决无本级一类点且破锚低又无盘背时是否仍算二类点。 -/
theorem eval_T5_break_without_consolDiv_split :
    let j := divJudge recipe2597 .strict hT5
    let c := realConsolRetestJudge recipe2597 .strict hT5
    c dT5 .up 7 9 = false ∧
    secondStrengthCore cfgC2a dT5 j c (some subCtxT5) .up 10 = none ∧
    secondStrengthWith cfgC2b dT5 j c (some subCtxT5) (some dynCtxT5) .up 10 = none ∧
    secondStrengthCore cfgC3 dT5 j c (some subCtxT5) .up 10 = none ∧
    secondStrengthCore cfgC5a dT5 j c (some subCtxT5) .up 10 = none ∧
    secondStrengthCore cfgC2aPos dT5 j c (some subCtxT5) .up 10 = some .weak ∧
    secondStrengthCore cfgC6 dT5 j c (some subCtxT5) .up 10 = some .weak := by
  decide +kernel

/-! #### 构造输入 T6（同段表两本账：新账中阴报 `.strongest` 且 `thirdPoint = false`，旧账延伸枢报 `thirdPoint = true`） -/

def hT6 : List ℚ := hTurnBase ++ [20, 16]
def b8T6 : Seg ℚ := mkSegQ .up   4  20 4  20 15 16 (by decide) (by decide) (by decide) (by decide)
def b9T6 : Seg ℚ := mkSegQ .down 16 20 20 16 16 17 (by decide) (by decide) (by decide) (by decide)
def dT6New : Decomposition ℚ := mkBigDecomp10 b8T6 b9T6 8 (by decide)
def subCtxT6 : SubFirstCtx ℚ := ⟨subDecompBase, divJudge recipe2597 .strict hT6, 8⟩
def dynCtxT6 : DynamicsCtx :=
  ⟨ruleS, analyseT1a, 0, 0, 0, hT6, [], subSpecBase, bigSpecBase, .strict⟩

def bgZ2ExtT6 : Center ℚ := ⟨4, bg4, bg5, bg6, [bg7, b8T6], by decide, by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide⟩

def dT6OldSteps : List (Seg ℚ) := [bg0, bg1, bg2, bg3, bg4, bg5, bg6, bg7, b8T6, b9T6]

def dT6OldWithExt : Decomposition ℚ where
  depth := 1
  rule := ruleS
  steps := dT6OldSteps
  marks := [0]
  closingDir? := fun i => dT6OldSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg dT6OldSteps[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := [bgZ1, bgZ2ExtT6]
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
    origin := 0
    originBounded := by decide
  }

/-- 来源研究稿 `Research2597/CasesAndWitnesses.lean`（`eval_T6_strongest_and_third_relation`）。
在同段表两本账的构造输入 T6（非原图行情，亦无本级一买）上：
1. 在新账 `dT6New`（`marks = [0, 8]`、`origin = 8`）上，`cfgC2a`、`cfgC2b`、`cfgC3`、`cfgC4a`、`cfgC5a`、
   `cfgC6` 返回 `some .strongest`，且同一分解上 `thirdPoint dT6New .up 10 = false`；
2. 在旧账 `dT6OldWithExt`（`marks = [0]`、`origin = 0`、无完成块且末枢另含 `bg7`、`b8T6` 延伸）上，
   `thirdPoint dT6OldWithExt .up 10 = true`，且无阶段门的 `cfgC4b` 与 `cfgC5b` 返回 `some .strongest`。
跨账共点仅作函数行为见证，不作淘汰依据。 -/
theorem eval_T6_strongest_and_third_relation :
    let j := divJudge recipe2597 .strict hT6
    let c := realConsolRetestJudge recipe2597 .strict hT6
    secondStrengthCore cfgC2a dT6New j c (some subCtxT6) .up 10 = some .strongest ∧
    secondStrengthWith cfgC2b dT6New j c (some subCtxT6) (some dynCtxT6) .up 10 = some .strongest ∧
    secondStrengthCore cfgC3 dT6New j c (some subCtxT6) .up 10 = some .strongest ∧
    secondStrengthCore cfgC4a dT6New j c (some subCtxT6) .up 10 = some .strongest ∧
    secondStrengthCore cfgC5a dT6New j c (some subCtxT6) .up 10 = some .strongest ∧
    secondStrengthCore cfgC6 dT6New j c (some subCtxT6) .up 10 = some .strongest ∧
    thirdPoint dT6New .up 10 = false ∧
    thirdPoint dT6OldWithExt .up 10 = true ∧
    secondStrengthCore cfgC4b dT6OldWithExt j c (some subCtxT6) .up 10 = some .strongest ∧
    secondStrengthCore cfgC5b dT6OldWithExt j c (some subCtxT6) .up 10 = some .strongest := by
  decide +kernel

end SmallToBigFamily

end ChanTest.Fm2597SmallToBigWitnesses
