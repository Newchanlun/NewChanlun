import Research2597.Structure
import ChanTest.Fm2556SmallToBigWitnesses
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# #2597 研究：正文判例求值、非因果翻转见证、重合见证、并列分歧见证与 #2555 四规则可达见证

本文件仅位于仓外研究命名空间 `Research2597`，全部判例数字均为构造选择（只保留原文明说的大小关系，
不称为原文行情图的复算）。全部求值与见证均经 Lean 内核验证（零 `sorry`、零 `native_decide`、零自定义公理）。
-/

namespace Research2597

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
open Chan.Proofs.DirectionReadersDefs Chan.Proofs.DirectionReadersStructure
open Chan.Proofs.DirectionReadersReachability
open ChanTest.Fm2556SmallToBigWitnesses

/-- 局部段构造辅助。 -/
def mkSegQ (d : Dir) (lo hi en ex : ℚ) (f l : Nat)
    (hle : lo ≤ hi) (hfl : f ≤ l) (hen : lo ≤ en ∧ en ≤ hi) (hex : lo ≤ ex ∧ ex ≤ hi) : Seg ℚ :=
  Seg.ofBounds d ⟨lo, hi, hle⟩ ⟨f, l, hfl⟩ en ex hen hex

/-- 严格端点差力度配方（同 `Fm2556SmallToBigWitnesses.recipeS`）。 -/
def recipe2597 : ForceRecipe := ⟨⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

/-- 常假力度回调（纯形态学 / 无背驰场景）。 -/
def alwaysFalseJudge : StrengthJudge ℚ := fun _ _ _ _ => false

/-- 常假回试盘整背驰回调。 -/
def alwaysFalseConsol : RetestConsolJudge ℚ := fun _ _ _ _ => false

/-! ### 一、共享基础段与判例 T1a / T1b / T2 / T5 / T6（以小转大双枢下跌为骨架）

价格模型（构造选择，只保留原文明说的大小关系）：
- 前枢 `bgZ1` 核 `[20, 21]`（段 `0..2`，原始 `[0..3]`）；
- 连接段 `bg3`（`20 → 15`，幅 5，原始 `[3..4]`）；
- 末枢 `bgZ2` 核 `[13, 14]`（段 `4..6`，原始 `[4..7]`）；
- 离开段 `bg7`（`13 → 4`，幅 9，原始 `[7..15]`）：`9 > 5`，故本级 `divJudge = false`，`firstPoint = false`；
- 在原始 `[7..15]` 内，次级（深度 0）有 8 段双枢底背驰下跌（前枢 `[10, 11]`，连接段 `10 → 7` 幅 3，
  末枢 `[6, 7]`，离开段 `6 → 4` 幅 2 < 3），故次级 `firstPoint = true` 且 `DivOnline = true`（趋势底背驰）。
-/

section SmallToBigFamily

-- 公共前 16 个价格点（索引 `0..15`），止于 `4`（转折点 `turn = 15`）：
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

-- 次级（深度 0）在 `[7..15]` 上的 8 段双枢底背驰下跌（连接段 `[10, 11]` 幅 3，离开段 `[14, 15]` 幅 2 < 3）：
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

/-- 次级深度 0 八段完成分解：在切点 `8`（对应原始坐标 `15`）上 `firstPoint = true`（真实 `divJudge`）。 -/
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

/-- 次级深度 0 在 `hTurnBase` 上的在线帧（前 7 段完成 + 待开段始于 14，使 `TrendDiv = true`）。 -/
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

/-- 次级趋势底背驰规格（`[10, 11]` 幅 3 对比 `[14, 15]` 幅 2）。 -/
def subSpecBase : ForceSpec :=
  ⟨⟨⟨10, 11, by decide⟩, ⟨14, 15, by decide⟩, none, by decide⟩,
   ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

/-- 大级趋势背驰规格（`[3, 4]` 幅 5 对比 `[7, 15]` 幅 9）。 -/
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

/-! #### 判例 T1a（`053:28` 小转大无本级一买，回拉触及末枢、回试不创新低；含 C1a/C1b 非因果翻转） -/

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

-- 次级在延拓 `hT1aExt` 上：`sbZ2Ext` 核 `[6, 7]`，`b8T1a` 向上出核至 `14`，`b9T1a` 回试 `14 → 8 > 7` 构成次级三买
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

/-- T1a 双层分析器。 -/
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

/-- 判例 T1a 内核求值定理（`053:28` 小转大无本级一买，回拉触及末枢且回试不创新低）：
1. 本级 `firstPoint = false`，故 `C0`（`secondStrength?`）= `none`（淘汰「将现行冻结为完整二类定义」）；
2. 在同一当下前缀 `hT1a`（`cut = 10`）上，`C1a` 与 `C1b` 在空未来后缀 `[]` 下为 `none`、
   在追加未来后缀 `tailT1a` 后翻为 `some .intermediate`（证明其为事后描述而非在线判定）；
3. `C2a`、`C2aPos`、`C2b`、`C3`、`C4a`、`C4b`、`C5a`、`C5b`、`C6` 在当下空尾上均返回 `some .intermediate`。 -/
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

/-! #### 判例 T1b（`053:28` + `021:44` 小转大无本级一买，反弹停留在末枢下方、回试不创新低） -/

def hT1b : List ℚ := hTurnBase ++ [10, 8]
def b8T1b : Seg ℚ := mkSegQ .up   4 10 4  10 15 16 (by decide) (by decide) (by decide) (by decide)
def b9T1b : Seg ℚ := mkSegQ .down 8 10 10 8  16 17 (by decide) (by decide) (by decide) (by decide)
def dT1b : Decomposition ℚ := mkBigDecomp10 b8T1b b9T1b 8 (by decide)
def subCtxT1b : SubFirstCtx ℚ := ⟨subDecompBase, divJudge recipe2597 .strict hT1b, 8⟩
def dynCtxT1b : DynamicsCtx :=
  ⟨ruleS, analyseT1a, 0, 0, 0, hT1b, [], subSpecBase, bigSpecBase, .strict⟩

/-- 判例 T1b 内核求值定理（反弹未回拉至末枢 `bgZ2 = [13, 14]`，不创新低）：
分离 `C4a`/`C4b`（返回 `none`）与 `C2a`/`C2aPos`/`C2b`/`C3`/`C5a`/`C5b`/`C6`（均返回 `some .intermediate`）。 -/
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

/-! #### 判例 T2（`053:28` + `056:56` + `101:32` 无本级一买，回试跌破锚低但构成真实盘整底背驰） -/

-- `bg7` 幅 9（`13 → 4`）；`rebound` `4 → 11`；`test` `11 → 3`（`3 < 4` 创新低，幅 `8 < 9` 真实盘整底背驰）
def hT2 : List ℚ := hTurnBase ++ [11, 3]
def b8T2 : Seg ℚ := mkSegQ .up   4 11 4  11 15 16 (by decide) (by decide) (by decide) (by decide)
def b9T2 : Seg ℚ := mkSegQ .down 3 11 11 3  16 17 (by decide) (by decide) (by decide) (by decide)
def dT2 : Decomposition ℚ := mkBigDecomp10 b8T2 b9T2 8 (by decide)
def subCtxT2 : SubFirstCtx ℚ := ⟨subDecompBase, divJudge recipe2597 .strict hT2, 8⟩
def dynCtxT2 : DynamicsCtx :=
  ⟨ruleS, analyseT1a, 0, 0, 0, hT2, [], subSpecBase, bigSpecBase, .strict⟩

/-- 判例 T2 内核求值定理（回试跌破锚低 `3 < 4` 且真实 `realConsolRetestJudge = true`）：
`C0`、`C4a`、`C4b` 为 `none`（淘汰将 `noNewExtreme` 当作完整定义），
`C2a`、`C2aPos`、`C2b`、`C3`、`C5a`、`C5b`、`C6` 均返回 `some .weak`。 -/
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

/-! #### 分歧见证 T5（无本级一买，回试跌破锚低且无盘整背驰：分离 `noNewExtremeOrConsolDiv` 与 `positionOnly`） -/

def hT5 : List ℚ := hTurnBase ++ [11, 1]
def b8T5 : Seg ℚ := mkSegQ .up   4 11 4  11 15 16 (by decide) (by decide) (by decide) (by decide)
def b9T5 : Seg ℚ := mkSegQ .down 1 11 11 1  16 17 (by decide) (by decide) (by decide) (by decide)
def dT5 : Decomposition ℚ := mkBigDecomp10 b8T5 b9T5 8 (by decide)
def subCtxT5 : SubFirstCtx ℚ := ⟨subDecompBase, divJudge recipe2597 .strict hT5, 8⟩
def dynCtxT5 : DynamicsCtx :=
  ⟨ruleS, analyseT1a, 0, 0, 0, hT5, [], subSpecBase, bigSpecBase, .strict⟩

/-- 分歧见证 T5（回试跌破锚低且无盘整背驰）：
`noNewExtremeOrConsolDiv` 一派（`C2a`、`C2b`、`C3`、`C5a`）均返回 `none`，
`positionOnly` 一派（`C2aPos`、`C6`）返回 `some .weak`。 -/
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

/-! #### 判例 T6（`101:28` + `021:48` + `061:44-46` 二三合一最强情况 + 双视角对拍） -/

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

/-- 判例 T6 内核求值定理（二三合一与同分解互斥 / 跨视角重合）：
1. 在新中阴视角 `dT6New`（`origin = 8`）上，各在线候选均给出 `some .strongest`，且同分解上 `thirdPoint = false`；
2. 在同段表的原枢视角 `dT6OldWithExt`（`origin = 0`）上，`thirdPoint dT6OldWithExt .up 10 = true`，
   同时无阶段门的 `C4b` 与 `C5b` 在同一 `dT6OldWithExt` 上与 `thirdPoint` 重合为 `some .strongest`。 -/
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

/-! ### 二、判例 T3（`072:42` 纯形态学单枢无背驰，回拉末枢后不创新高） -/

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

/-- 无任何背驰的空分析器（模拟纯形态学环境）。 -/
def emptyAnalyse : DivAnalysis ruleS := fun _ _ => none

def dynCtxT3 : DynamicsCtx :=
  ⟨ruleS, emptyAnalyse, 0, 0, 0, [12, 15, 12, 15, 20, 13, 18], [], subSpecBase, bigSpecBase, .strict⟩

/-- 判例 T3 内核求值定理（`072:42` 纯形态学单枢无任何背驰）：
`C0`、`C1a`、`C1b`、`C2a`、`C2aPos`、`C2b`、`C3` 均为 `none`；
`C4a`、`C4b`、`C5a`、`C5b`、`C6` 均返回 `some .intermediate`。 -/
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

/-! ### 三、判例 T4（`101:42` 中阴结束处于中枢震荡：淘汰 `C4b`、`C5b`，证与 `oscillationPoint` 重合） -/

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

/-- 判例 T4 内核求值定理（`101:42` 中阴结束后的中枢震荡）：
`phaseAt dT4 6 = some .oscillation` 且 `oscillationPoint dT4 .up 6 = true`。
无阶段门的 `C4b` 与 `C5b` 误报 `some .intermediate`（与 `101:42` 直接冲突而淘汰，且与震荡点重合）；
所有带中阴门的候选均正确返回 `none`。 -/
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

/-! ### 四、判例 T7（`054:24` 深度 0 起手两段无前枢二卖）与最短 3 段 `C5a` vs `C6` 分歧见证 -/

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

/-- 判例 T7 内核求值定理（`054:24` 深度 0 起手两段无前枢二卖）：
`C5a` 与 `C6` 返回 `some .intermediate`，而依赖前枢、完成趋势或更小级别的其余候选均返回 `none`。 -/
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

/-- 3 段最短分歧见证：分离 `C5a`（`none`）与 `C6`（`some .weak`）。 -/
theorem wit_shortest_3seg_c5a_vs_c6 :
    secondStrengthCore cfgC5a dShortC5aVsC6 alwaysFalseJudge alwaysFalseConsol none .down 3 = none ∧
    secondStrengthCore cfgC6 dShortC5aVsC6 alwaysFalseJudge alwaysFalseConsol none .down 3 = some .weak := by
  decide +kernel

end BaseDepthCaseT7

/-! ### 五、#2555 四条恒假规则上的可达见证 -/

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

private theorem rsSteps_observed : ∀ i : Fin rsSteps.length,
    let s := rsSteps[i.val]
    s.source.last < hRuleTurn.length ∧
    bounds? hRuleTurn s.source = some (s.range.lo, s.range.hi) ∧
    hRuleTurn[s.source.first]? = some (DirectedEndpoints.fromSeg s).entry ∧
    hRuleTurn[s.source.last]? = some (DirectedEndpoints.fromSeg s).exit := by
  intro i; fin_cases i <;> decide +kernel

private theorem rsSteps_chronological :
    rsSteps.Pairwise (fun a b => a.source.last ≤ b.source.first) := by
  decide +kernel

def mkSubConsolFrame (r : BlockRule.{0}) : DivFrame r 0 hRuleTurn where
  stage := mkSubConsolStage r
  atRule := rfl
  atDepth := rfl
  observed := rsSteps_observed
  chronological := rsSteps_chronological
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

/-- #2555 四条恒假规则上的可达见证（`sameLevelRule 0`、`sameLevelSearchLeadRule 0`、
`sameLevelSearchLeadRule 1` 深度 1 与 `noCapRule` 深度 1）：
在这四条规则下，主干 `firstPoint`、`C0`、`C1a`、`C1b`、`C3` 全部恒空（已由 `Structure.lean` 一般性证明），
而 `C2b`（通过深度 0 单枢盘整背驰）、`C4a`、`C5a`、`C6` 在全部四条规则上均可达到 `some .intermediate`。 -/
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

/-- `sameLevelSearchLeadRule 1 ruleS` 深度 1 上的 `C2a` / `C2aPos` 同规则可达见证（层 1 本级一买恒假，
层 0 委托 `ruleS` 仍可产出双枢一买）。 -/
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

theorem wit_reach_sameLevelSearchLead1_c2a_sameRule :
    let subCtx : SubFirstCtx ℚ := ⟨dSL1Sub, divJudge recipe2597 .strict hT1a, 8⟩
    secondStrength? dSL1Big alwaysFalseJudge .up 10 = none ∧
    secondStrengthCore cfgC2a dSL1Big alwaysFalseJudge alwaysFalseConsol (some subCtx) .up 10 = some .intermediate ∧
    secondStrengthCore cfgC2aPos dSL1Big alwaysFalseJudge alwaysFalseConsol (some subCtx) .up 10 = some .intermediate := by
  decide +kernel

end FourRulesReachability

/-! ### 六、并列候选之间的补充两两分歧见证（`C2a` vs `C2b`、`C2a` vs `C3`、`C3` vs `C5a`） -/

section PairwiseDivergences

/-- 分歧见证：`C2b`（真）对 `C2a` / `C2aPos`（假），次级仅形成单枢盘整背驰（非双枢趋势一类点）。 -/
theorem wit_div_c2b_vs_c2a_single_center_sub :
    let d := mkRuleReachD1 ruleS
    let dyn := some (mkRuleDynCtx ruleS)
    secondStrengthWith cfgC2b d alwaysFalseJudge alwaysFalseConsol none dyn .down 6 = some .intermediate ∧
    secondStrengthCore cfgC2a d alwaysFalseJudge alwaysFalseConsol none .down 6 = none ∧
    secondStrengthCore cfgC2aPos d alwaysFalseJudge alwaysFalseConsol none .down 6 = none := by
  decide +kernel

/-- 分歧见证：`C3`（假）对 `C2a` / `C5a` / `C6`（真），复用 `dSL1Big`（层 1 无趋势完成块）。 -/
theorem wit_div_c3_vs_c2a_c5a :
    let subCtx : SubFirstCtx ℚ := ⟨dSL1Sub, divJudge recipe2597 .strict hT1a, 8⟩
    secondStrengthCore cfgC3 dSL1Big alwaysFalseJudge alwaysFalseConsol (some subCtx) .up 10 = none ∧
    secondStrengthCore cfgC2a dSL1Big alwaysFalseJudge alwaysFalseConsol (some subCtx) .up 10 = some .intermediate ∧
    secondStrengthCore cfgC5a dSL1Big alwaysFalseJudge alwaysFalseConsol (some subCtx) .up 10 = some .intermediate ∧
    secondStrengthCore cfgC6 dSL1Big alwaysFalseJudge alwaysFalseConsol (some subCtx) .up 10 = some .intermediate := by
  decide +kernel

/-- 分歧见证：`C3`（真）对 `C2a` / `C2b`（假），大级存在无背驰的完成趋势块 `dT1a`，但无次级背驰上下文。 -/
theorem wit_div_c3_vs_c2_no_sub :
    let j := divJudge recipe2597 .strict hT1a
    let c := realConsolRetestJudge recipe2597 .strict hT1a
    secondStrengthCore cfgC3 dT1a j c none .up 10 = some .intermediate ∧
    secondStrengthCore cfgC2a dT1a j c none .up 10 = none ∧
    secondStrengthWith cfgC2b dT1a j c none none .up 10 = none := by
  decide +kernel

/-- 组合入口见证：`secondStrengthCombined cfgC5a` 在无本级一买（T1a）时补出 `some .intermediate`。 -/
theorem wit_combined_c0_plus_c5a :
    let j := divJudge recipe2597 .strict hT1a
    let c := realConsolRetestJudge recipe2597 .strict hT1a
    secondStrength? dT1a j .up 10 = none ∧
    secondStrengthCombined cfgC5a.toFull dT1a j c (some subCtxT1a) (some dynCtxT1aNow) .up 10 = some .intermediate := by
  decide +kernel

end PairwiseDivergences

end Research2597
