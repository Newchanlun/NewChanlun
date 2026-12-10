module

public import ChanLab.Proved.TrendType.Upper

/-!
# TT1 未决接口：规范已确认行到原子块列的投影（#2634 走势类型层）

`mergeTrendTypes_isClassifiedChain` 已证明：任意覆盖整份段列的非空相邻原子块列都能唯一归并为
主线 `IsClassifiedChain`。`SettledRowAtomicProjection` 仅对共端交替折线 `Zigzag` 量化。
本条目只登记尚缺的实际塔接口：`settledConfirmedRow` 的每个普通块或途径二双枢块必须逐一投影为原子块，
且中枢列表、顺序和覆盖范围与原块逐位一致。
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

end

end ChanLab.TrendType
