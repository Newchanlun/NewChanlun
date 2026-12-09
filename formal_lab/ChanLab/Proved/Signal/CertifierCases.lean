module

public import ChanLab.Proved.Signal.Certifier
public import Chan.Proofs.CanonicalTowerExistence

/-!
# 信号认证器的口径分离见证与深度 0/1 内核判例

本模块以 `decide +kernel` 验证：
1. 两种块内中枢口径 `.maxExt` 与 `.minSeed` 在同一段列、同一规则 `R` 与同一观察起点 `origin = 0` 下：
   - 5 段折线 `[0, 3, 2, 3, 0, 1]` 切点 5 上分离 `isPseudoThirdSell`（`true` vs `false`）；
   - 7 段折线 `[0, 2, 0, 3, 2, 3, 0, 1]` 切点 7 上分离 `phaseAt`（`.oscillation` vs `.departure`）；
   - 7 段折线 `[0, 1, 0, 1, 0, 2, 1, 2]` 切点 6 上分离 `isConfirmedOscillationBuy`（`false` vs `true`）；
2. 13 段两层规范塔折线 `[2, 4, 3, 6, 5, 6, 3, 4, 3, 10, 9, 10, 7, 8]` 在深度 1 经
   `decompAtDepth1?`（对接主线 `Decomposition.ofTowerStage?`）成功求值并给出 `phaseAt` 与
   `isConfirmedOscillationSell` 判例。
-/

namespace ChanLab.Signal

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower

@[expose] public section

/-- 5 段口径分离见证（类三卖分离）：`[0, 3, 2, 3, 0, 1]`。 -/
def sepP3Seq : AltSeq Nat :=
  ⟨prices [0, 3, 2, 3, 0, 1], by decide +kernel⟩

/-- 7 段口径分离见证（阶段分离）：`[0, 2, 0, 3, 2, 3, 0, 1]`。 -/
def sepPhaseSeq : AltSeq Nat :=
  ⟨prices [0, 2, 0, 3, 2, 3, 0, 1], by decide +kernel⟩

/-- 7 段口径分离见证（确认震荡买点分离）：`[0, 1, 0, 1, 0, 2, 1, 2]`。 -/
def sepOscSeq : AltSeq Nat :=
  ⟨prices [0, 1, 0, 1, 0, 2, 1, 2], by decide +kernel⟩

/-- 13 段两层规范塔深度 1 信号判例折线：`[2, 4, 3, 6, 5, 6, 3, 4, 3, 10, 9, 10, 7, 8]`。 -/
def depth1SignalSeq : AltSeq Nat :=
  ⟨prices [2, 4, 3, 6, 5, 6, 3, 4, 3, 10, 9, 10, 7, 8], by decide +kernel⟩

end

public section

/-- 口径分离 1（类三卖）：5 段折线 `[0, 3, 2, 3, 0, 1]` 在 `R` 深度 0、`origin = 0`、切点 5 处，
`.maxExt` 口径下 `isPseudoThirdSell = true`，而 `.minSeed` 口径下为 `false`。 -/
theorem centerPolicy_separates_pseudoThird :
    let r := carryNineRule CarryNineParams.default
    (decompAtDepth0? .maxExt r 0 sepP3Seq.items).map (fun d => isPseudoThirdSell d 5) = some true ∧
    (decompAtDepth0? .minSeed r 0 sepP3Seq.items).map (fun d => isPseudoThirdSell d 5) = some false := by
  decide +kernel

/-- 口径分离 2（阶段）：7 段折线 `[0, 2, 0, 3, 2, 3, 0, 1]` 在 `R` 深度 0、`origin = 0`、切点 7 处，
`.maxExt` 口径下 `phaseAt = some .oscillation`，而 `.minSeed` 口径下为 `some .departure`。 -/
theorem centerPolicy_separates_phase :
    let r := carryNineRule CarryNineParams.default
    (decompAtDepth0? .maxExt r 0 sepPhaseSeq.items).map (fun d => phaseAt d 7) = some (some .oscillation) ∧
    (decompAtDepth0? .minSeed r 0 sepPhaseSeq.items).map (fun d => phaseAt d 7) = some (some .departure) := by
  decide +kernel

/-- 口径分离 3（确认震荡买点）：7 段折线 `[0, 1, 0, 1, 0, 2, 1, 2]` 在 `R` 深度 0、`origin = 0`、切点 6 处，
`.maxExt` 口径下 `isConfirmedOscillationBuy = false`，而 `.minSeed` 口径下为 `true`。 -/
theorem centerPolicy_separates_oscillation :
    let r := carryNineRule CarryNineParams.default
    (decompAtDepth0? .maxExt r 0 sepOscSeq.items).map (fun d => isConfirmedOscillationBuy d 6) = some false ∧
    (decompAtDepth0? .minSeed r 0 sepOscSeq.items).map (fun d => isConfirmedOscillationBuy d 6) = some true := by
  decide +kernel

/-- 深度 1 信号求值内核判例：13 段折线在默认九段规则下经 `decompAtDepth1?`（对接主线 `ofTowerStage?`）
提取出深度 1 分解，切点 3 处于 `.oscillation` 且触发确认震荡卖点，切点 4 处于 `.departure`。 -/
theorem depth1_signal_kernel_case :
    let r := carryNineRule CarryNineParams.default
    (decompAtDepth1? .maxExt r .firstSegment 0 depth1SignalSeq).map
      (fun d => (d.depth, d.marks, phaseAt d 3, isConfirmedOscillationSell d 3, phaseAt d 4)) =
      some (1, [0, 3], some .oscillation, true, some .departure) := by
  decide +kernel

end

end ChanLab.Signal
