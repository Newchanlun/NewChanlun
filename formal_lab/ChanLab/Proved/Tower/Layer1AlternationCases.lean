module

public import ChanLab.Proved.Tower.Layer1AlternationSuff
public import Chan.Proofs.CanonicalTowerExistence

/-!
# 大一级买卖点交替反例的 8 段最短见证（#2634 猜想 9）

提供两则 8 段最短 `Zigzag Nat` 见证供 `ChanLab.Refuted.Tower.Layer1Alternation` 调用：
1. `layer1SameEndWitness8`（价位 `[0, 1, 0, 3, 2, 3, 0, 5, 4]`）：`walkRow = [3, 7]`，
   两相邻块 `[0, 3)` 与 `[3, 7)` 块尾收笔方向均为 `.up`；
2. `layer1SameStartWitness8`（价位 `[4, 5, 4, 5, 0, 1, 0, 3, 2]`）：`walkRow = [4, 7]`，
   两相邻块 `[0, 4)` 与 `[4, 7)` 粗化起笔方向均为 `.up`。
-/

namespace ChanLab.Tower

open Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower

@[expose] public section

/-- 8 段最短反例（块尾同向）：`walkRow = [3, 7]`，块 `[0, 3)` 与 `[3, 7)` 均以 `.up` 收尾。 -/
def layer1SameEndWitness8 : Zigzag Nat :=
  ⟨⟨prices [0, 1, 0, 3, 2, 3, 0, 5, 4], by decide +kernel⟩, by decide +kernel⟩

/-- 8 段最短反例（第 1 层起笔同向）：`walkRow = [4, 7]`，块 `[0, 4)` 与 `[4, 7)` 均以 `.up` 起笔。 -/
def layer1SameStartWitness8 : Zigzag Nat :=
  ⟨⟨prices [4, 5, 4, 5, 0, 1, 0, 3, 2], by decide +kernel⟩, by decide +kernel⟩

end

public section

/-- 内核核验两则 8 段最短反例的规范行、块尾方向与粗化起笔方向。 -/
theorem layer1Alternation_witnesses_kernel :
    walkRow (carryNineRule CarryNineParams.default) 0
      layer1SameEndWitness8.toAltSeq.items [] 0 = [3, 7] ∧
    closingDirBefore? layer1SameEndWitness8.toAltSeq 3 =
      closingDirBefore? layer1SameEndWitness8.toAltSeq 7 ∧
    walkRow (carryNineRule CarryNineParams.default) 0
      layer1SameStartWitness8.toAltSeq.items [] 0 = [4, 7] ∧
    (BlockRule.coarsen layer1SameStartWitness8.toAltSeq.items 0 4 .firstSegment).isSome = true ∧
    (BlockRule.coarsen layer1SameStartWitness8.toAltSeq.items 4 7 .firstSegment).isSome = true ∧
    (BlockRule.coarsen layer1SameStartWitness8.toAltSeq.items 0 4 .firstSegment).map Seg.dir =
      (BlockRule.coarsen layer1SameStartWitness8.toAltSeq.items 4 7 .firstSegment).map Seg.dir := by
  decide +kernel

end

end ChanLab.Tower
