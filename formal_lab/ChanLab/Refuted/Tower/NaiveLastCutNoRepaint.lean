module

public import ChanLab.Proved.Tower.BacktestNoRepaint

/-!
# 已否证：改用 `walkRow` 末切点下单时依据切点永不消失（#2634 猜想第三批己，S1 反面）

若不采用 `onlineConfirmedRow`，而是直接用 `walkRow R 0 xs [] 0` 的最后一个切点 `c`（即便该块同时满足
「向下脱核离开后的普通块尾」`isDownBreakBlock` 与「第三类离开已确立」`isThirdDepBlock`）下单，
则存在前缀 `xs <+: ys` 使得 `c` 在延长 `ys` 的规范行 `walkRow R 0 ys [] 0` 中彻底消失。

最短反例为 7 段共端交替折线 `[0, 3, 2, 3, 0, 1, 0, 1]` 及其 5 段前缀 `[0, 3, 2, 3, 0, 1]`：
- 5 段前缀上 `walkRow R 0 xs [] 0 = [4]`，末块 `(0, 4)` 既满足 `isDownBreakBlock = true`
  （第 4 段 `0 → 1` 向下脱核离开核心 `[2, 3]`），又满足 `isThirdDepBlock = true`（向下第三类离开确立于下标 3）；
- 延长 2 段至 7 段后，后枢 `[4, 7)` 形成并与前枢扩张相交，触发途径二升级，
  `walkRow R 0 ys [] 0 = [7]`，原下单依据切点 `4` 从规范行中彻底消失。
- 3 至 6 段全量序型穷举确认不存在更短反例，故 7 段为精确最短反例。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level
open Chan.Proofs.CanonicalTower

@[expose] public section

/-- 被否证陈述（S1 反面）：改用 `walkRow R 0 xs [] 0` 的末切点块 `(i, c)` 下单时，
只要该块满足 `isDownBreakBlock` 与 `isThirdDepBlock`（从而满足 `isS1OrderTrigger`），
在任意共端交替延长 `ys` 上切点 `c` 仍留在 `walkRow R 0 ys [] 0` 中。 -/
def NaiveLastCutPersists : Prop :=
  ∀ (xs ys : Zigzag Nat) (i c : Nat),
    xs.toAltSeq.items <+: ys.toAltSeq.items →
    (rowBlocks (walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0)).getLast? =
      some (i, c) →
    isDownBreakBlock xs.toAltSeq.items i c = true →
    isThirdDepBlock xs.toAltSeq.items i c = true →
    c ∈ walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0

end

public section

/-- 内核否定证明：以 5→7 段最短反例 `[0, 3, 2, 3, 0, 1, 0, 1]` 否证 `NaiveLastCutPersists`。 -/
theorem NaiveLastCutPersists_refuted : ¬ NaiveLastCutPersists := by
  intro h
  let naiveWit5 : Zigzag Nat :=
    ⟨⟨prices [0, 3, 2, 3, 0, 1], by decide +kernel⟩, by decide +kernel⟩
  let naiveWit7 : Zigzag Nat :=
    ⟨⟨prices [0, 3, 2, 3, 0, 1, 0, 1], by decide +kernel⟩, by decide +kernel⟩
  have hpre : naiveWit5.toAltSeq.items <+: naiveWit7.toAltSeq.items := by decide +kernel
  have hlast : (rowBlocks (walkRow (carryNineRule CarryNineParams.default) 0
      naiveWit5.toAltSeq.items [] 0)).getLast? = some (0, 4) := by decide +kernel
  have hdn : isDownBreakBlock naiveWit5.toAltSeq.items 0 4 = true := by decide +kernel
  have hth : isThirdDepBlock naiveWit5.toAltSeq.items 0 4 = true := by decide +kernel
  have hrow7 : walkRow (carryNineRule CarryNineParams.default) 0
      naiveWit7.toAltSeq.items [] 0 = [7] := by decide +kernel
  have hmem := h naiveWit5 naiveWit7 0 4 hpre hlast hdn hth
  rw [hrow7] at hmem
  simp at hmem

end

end ChanLab.Tower
