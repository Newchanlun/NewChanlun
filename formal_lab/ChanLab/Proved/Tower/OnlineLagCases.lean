module

public import ChanLab.Proved.Tower.OnlineLagBound
public import Chan.Proofs.CanonicalTowerExistence

/-!
# 现行在线取法最大落后 `G = 11` 的内核紧性判例与改进对比（#2634 猜想 7）

22 段共端交替折线 `onlineLagElevenWitness22`：
- 块 0 `[0, 4)`：有前导段的 3 段脱核普通块（`seed = 1, stop = 4`），不在 `settledConfirmed` 中，
  从而阻断 `liveConfirmedRow`；
- 块 1 `[4, 11)`：7 段途径二升级块，`tFinal(11) = 11`（在长度 11 上即已 `R.confirmed = true`）；
- 块 2 `[11, 21)`：有前导段的 9 段升级块（`seed = 12, stop = 21`）。
在长度 `21` 上 `onlineRow = [4]`（仍不含 11），在长度 `22` 上首次出现 `onlineRow = [4, 11]`，
精确达到 `tOnline(11) - tFinal(11) = 22 - 11 = 11`；
而改进在线取法 `zigzagLiveConfirmedRow` 在长度 `11` 上即包含 `11`（滞后从 11 降至 0）。
-/

namespace ChanLab.Tower

open Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower

@[expose] public section

/-- 达到精确滞后 `G = 11` 的 22 段 `Zigzag Nat` 见证。 -/
def onlineLagElevenWitness22 : Zigzag Nat :=
  ⟨⟨prices [11, 12, 9, 10, 0, 7, 2, 4, 0, 1, 0, 5, 3, 7, 6, 8, 6, 8, 6, 8, 6, 8, 6],
    by decide +kernel⟩, by decide +kernel⟩

end

public section

/-- 内核紧性判例：切点 `11` 在长度 11 上已获原规则确认（`tFinal(11) = 11`），
现行在线取法 `onlineRow` 在长度 21 上仍不含 11、在长度 22 上首次包含 11（`G = 11`）；
改进在线取法 `zigzagLiveConfirmedRow` 在长度 11 上即输出 `[4, 11]`（滞后降为 0）。 -/
theorem onlineLagElevenWitness22_kernel :
    onlineLagElevenWitness22.toAltSeq.items.length = 22 ∧
    walkRow (carryNineRule CarryNineParams.default) 0
      (onlineLagElevenWitness22.toAltSeq.items.take 11) [] 0 = [4, 11] ∧
    (carryNineRule CarryNineParams.default).confirmed 0
      (onlineLagElevenWitness22.toAltSeq.items.take 11) [0] 4 11 = true ∧
    onlineRow (onlineLagElevenWitness22.toAltSeq.items.take 21) = [4] ∧
    onlineRow onlineLagElevenWitness22.toAltSeq.items = [4, 11] ∧
    zigzagLiveConfirmedRow 0 (onlineLagElevenWitness22.toAltSeq.items.take 11) = [4, 11] := by
  decide +kernel

end

end ChanLab.Tower
