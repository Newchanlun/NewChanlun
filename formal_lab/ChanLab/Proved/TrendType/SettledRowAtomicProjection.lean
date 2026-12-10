module

public import ChanLab.Proved.TrendType.SettledRowProjection

/-!
# TT1：共端交替折线的已确认行投影（#2634 走势类型层）

每个普通块投影为一个原子块，途径二的双枢块投影为相邻的两个原子块。原子块列首尾相接，
覆盖截至末切点的前缀，并按原次序保留各块的中枢。此接口取共端交替折线和第 0 层的非空已确认行。
-/

namespace ChanLab.TrendType

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open ChanLab.Tower ChanLab.Signal

@[expose] public section

/-- 规范已确认行的原子块投影接口。右端中枢列要求逐位等于原规范行各块 `.maxExt` 中枢列的拼接，
因此既不允许漏枢，也不允许用任意合法单枢块冒充来自规范行的投影。 -/
def SettledRowAtomicProjection : Prop :=
  ∀ (zz : Zigzag Nat),
    let xs := zz.toAltSeq.items
    let cuts := settledConfirmedRow 0 xs
    let n := cuts.getLastD 0
    cuts ≠ [] →
    ∃ abs : List (AtomicBlock (xs.take n)),
      abs ≠ [] ∧
      abs.head?.map AtomicBlock.first = some 0 ∧
      abs.getLast?.map AtomicBlock.stop = some n ∧
      abs.IsChain (fun a b => a.stop = b.first) ∧
      abs.map AtomicBlock.center =
        (boundsOfCuts cuts).flatMap fun (a, b) => greedyCenters .maxExt xs a b

/-- 两个名字的命题按定义相等，直接复用逐块投影证明。 -/
theorem SettledRowAtomicProjection_proved : SettledRowAtomicProjection :=
  SettledRowAtomicProjectionZigzag_proved

end

end ChanLab.TrendType
