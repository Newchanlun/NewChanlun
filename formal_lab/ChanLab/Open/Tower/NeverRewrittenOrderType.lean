module

public import ChanLab.Proved.Tower.RewriteDynamicsCases

/-!
# 未决：有限序型延长判据 `neverRewrittenOrderType` 与永不被改写的精确等价（#2634 猜想第一批甲）

`RewriteDynamics.neverRewritten_iff_bounded_ten` 已证明对任意线性序 `P` 与 `xs : Zigzag P`，
首块尾 `j` 永不被 `Zigzag P` 延长改写等价于在长度不超过 `j + 10` 的 `Zigzag P` 延长中不被改写。
本未决条目登记进一步的计算等价陈述：可计算函数 `neverRewrittenOrderType ps i`
（在至多 `j + 10 - len` 步的严格交替稠密序型延长树上穷举）返回 `true`，当且仅当对任意线性序 `Q`、
严格保序嵌入 `f : OrderEmb Nat Q` 与任意 `Zigzag Q` 延长 `ys`（以 `(prices ps).map (Seg.mapEmb f)` 为前缀），
首块尾仍保持为 `j`。
-/

namespace ChanLab.Tower

open Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Path Chan.Proofs.CanonicalTower

@[expose] public section

/-- 未决陈述：有限序型延长枚举判据 `neverRewrittenOrderType` 与保序嵌入下的永不改写精确等价。 -/
def NeverRewrittenOrderTypeExact : Prop :=
  ∀ (ps : List Nat) (i j : Nat),
    validZigzagPrices ps = true →
    (walkRow (carryNineRule CarryNineParams.default) 0 (prices ps) [] i).head? = some j →
    (neverRewrittenOrderType ps i = true ↔
      ∀ {Q : Type} [LinearOrder Q] (f : OrderEmb Nat Q) (ys : Zigzag Q),
        (prices ps).map (Seg.mapEmb f) <+: ys.toAltSeq.items →
        (walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] i).head? = some j)

end

end ChanLab.Tower
