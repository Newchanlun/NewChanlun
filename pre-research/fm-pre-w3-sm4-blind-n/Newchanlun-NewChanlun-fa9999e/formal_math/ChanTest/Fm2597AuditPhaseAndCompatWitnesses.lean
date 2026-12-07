module

public import Chan.Proofs.SecondPointCandidatesDefs
public import Chan.Proofs.CanonicalTowerBase
public import ChanTest.Fm2597SmallToBigWitnesses
public import ChanTest.Fm2597CasesAndReachWitnesses
public import ChanTest.Closeout2320Regressions

/-!
# #2597 独审合法塔阶段反例与既有主干 Int 回归对照（Refs #2604）

本模块收纳票 #2597 独审补证的 2 条回归与见证定理：

1. `extractedPhase`（来自 `Phase2597.lean`）：使用六段共端交替基底构成合法零行 `LevelTower`
   并提取深度 0 分解，证切点 `2` 为 `.transition`、切点 `3` 为 `.oscillation`、切点 `6` 处
   `oscillationPoint` 为真，而无中阴门配置 `cfgC4b` 与 `cfgC5b` 均报出 `some .intermediate`。
   这是给定枢账的合法塔级阶段反例（不是从原始 K 线生成行情的测试）。
2. `existingInputs`（来自 `Compatibility2597.lean`）：在主干既有三条 `Int` 价格二类点回归输入
   （`w17aDecomp`、`w17sellDecomp`、`w18Decomp`）上对比 `cfgC0`、`cfgC5a`、`cfgC6`，
   三者在所查布尔值与 `w18Decomp` 的 `.intermediate` 档位上一致。
   本回归仅覆盖这三个既有输入，不蕴含三者在全部输入上等价。
-/

@[expose] public section

namespace ChanTest.Fm2597AuditPhaseAndCompatWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Signal Chan.Defs.Level
open Chan.Proofs.CanonicalTower
open Chan.Proofs.SecondPointCandidatesDefs
open ChanTest.Fm2556SmallToBigWitnesses
open ChanTest.Fm2597SmallToBigWitnesses
open ChanTest.Fm2597CasesAndReachWitnesses
open ChanTest.Closeout2320Regressions

/-! ### 合法零行塔阶段反例（来自 `Phase2597.lean`） -/

/-- 共端交替的六段，前三段成核 `[10, 14]`，后三段从核下回入并触下沿。 -/
def p0 : Seg ℚ := mkSegQ .up 10 14 10 14 0 1 (by decide) (by decide) (by decide) (by decide)
def p1 : Seg ℚ := mkSegQ .down 10 14 14 10 1 2 (by decide) (by decide) (by decide) (by decide)
def p2 : Seg ℚ := mkSegQ .up 10 14 10 14 2 3 (by decide) (by decide) (by decide) (by decide)
def p3 : Seg ℚ := mkSegQ .down 8 14 14 8 3 4 (by decide) (by decide) (by decide) (by decide)

def phaseBase : AltSeq ℚ := ⟨[p0, p1, p2, p3, o4, o5], by decide⟩
def phaseCenter : Center ℚ := ⟨0, p0, p1, p2, [], by decide, by simp⟩

def phaseLedger : StageLedger ruleS 0 phaseBase.items [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg phaseBase.items[i.val]
  legal := by simp
  completed := []
  aligned := rfl
  centers := [phaseCenter]
  chronological := by decide
  actual := by intro t h; obtain rfl := List.mem_singleton.mp h; decide
  respectsCuts := by intro t ht j hj; obtain rfl := List.mem_singleton.mp ht; obtain rfl := List.mem_singleton.mp hj; decide
  accounts := by simp
  origin := 0
  originBounded := by decide

def phaseCertify (xs : List (Seg ℚ)) (ms : List Nat) : Option (StageLedger ruleS 0 xs ms) :=
  if h : xs = phaseBase.items then if m : ms = [0] then some (h ▸ m ▸ phaseLedger) else none else none

def phaseTower : LevelTower ruleS .firstSegment phaseBase :=
  emptyTower ruleS .firstSegment phaseBase

/-- 来源独审补证 `Phase2597.lean`（`extractedPhase`）。
在合法零行塔 `phaseTower` 提取出的深度 0 分解上，切点 `2` 为 `.transition`、切点 `3` 为 `.oscillation`、
切点 `6` 处 `oscillationPoint` 为真，且无中阴门配置 `cfgC4b` 与 `cfgC5b` 均报出 `some .intermediate`。 -/
theorem extractedPhase :
    ValidDecomp phaseTower = true ∧
    (Decomposition.ofTowerStage? phaseTower 0 phaseCertify).any (fun d =>
      phaseAt d 2 == some .transition && phaseAt d 3 == some .oscillation &&
      oscillationPoint d .up 6 &&
      secondStrengthCore cfgC4b d alwaysFalseJudge alwaysFalseConsol none .up 6 == some .intermediate &&
      secondStrengthCore cfgC5b d alwaysFalseJudge alwaysFalseConsol none .up 6 == some .intermediate) = true := by
  decide +kernel

/-! ### 主干既有三条 Int 回归对照（来自 `Compatibility2597.lean`） -/

/-- 在主干既有三条 `Int` 二类点回归分解上对指定纯序核配置求值。 -/
def oldTests (cfg : CoreSecondConfig) : List (Option SecondStrength) :=
  [secondStrengthCore cfg w17aDecomp alwaysTrueJudge (fun _ _ _ _ => false) none .up 10,
   secondStrengthCore cfg w17sellDecomp alwaysTrueJudge (fun _ _ _ _ => false) none .down 10,
   secondStrengthCore cfg w18Decomp alwaysTrueJudge (fun _ _ _ _ => false) none .up 10]

/-- 来源独审补证 `Compatibility2597.lean`（`existingInputs`）。
在主干既有三条 `Int` 回归输入上，`cfgC6`、`cfgC5a` 与 `cfgC0`（主干现行入口）的求值结果列表相等，
三项均为非空且第三项（`w18Decomp`）为 `some .intermediate`。
本定理仅针对这三个既有输入，不推出三者在一般输入上等价。 -/
theorem existingInputs :
    oldTests cfgC6 = oldTests cfgC0 ∧ oldTests cfgC5a = oldTests cfgC0 ∧
    (oldTests cfgC0).map Option.isSome = [true, true, true] ∧
    (oldTests cfgC0)[2]? = some (some .intermediate) := by
  decide +kernel

end ChanTest.Fm2597AuditPhaseAndCompatWitnesses
