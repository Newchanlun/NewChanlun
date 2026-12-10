module

public import ChanLab.Proved.Maximality.Defs

/-!
# 未决：规范塔第 1 层上候选 A 合法账本没有一类点（#2755 推断 A 的深度 ≥ 1 读法）

`ChanLab.Maximality.CanonRowAFirstPointFalse` 已证深度 0。本陈述取规范塔第 1 层的段表、切点行与收笔方向
（研究库 `decompAtDepth1?` 给出），账本换成任意满足候选 A（完成块读法）的中枢列。C 账本满足候选 A，
所以本陈述蕴含 `ChanLab.Maximality.LedgerCTowerDepth1NoFirstPoint`；后者的反例也否证本陈述。

卡点：深度 0 的证明用到三处共端折线性质，第 1 层都没有替代引理：
1. 末枢之后 `c` 恰两段（`ChanLab.Maximality.tail_buy_of_leave`，依赖 `zigzag_seed_or_next` 与收笔方向等于起笔方向）；
   第 1 层收笔方向由塔给出，不等于起笔方向。
2. 途径二块的离开定位 `k = z0.stop - 1`（`ChanLab.Tower.zigzag_departureIndex?_eq_stop_sub_one`）。
3. 首枢首段触前枢核的几何（用到共端折线的相邻段共端）。

搜索范围：随机游走折线 40、55、70 段各 60 条（种子 2755），第 1 层逐块枚举候选 A 合法中枢列，没有至少两枢且
末枢止于块尾之前的中枢列，证据弱。
-/

namespace ChanLab.Maximality

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal

@[expose] public section

/-- 规范塔第 1 层上候选 A 合法账本的一类点恒假。 -/
def CanonTowerDepth1AFirstPointFalse : Prop :=
  ∀ {P : Type} [LinearOrder P] (zz : Zigzag P) (d0 d : Decomposition P),
    ChanLab.Signal.decompAtDepth1? .maxExt carryR .firstSegment 0 zz.toAltSeq = some d0 →
    d.depth = d0.depth → d.rule = d0.rule → d.steps = d0.steps → d.marks = d0.marks →
    (∀ i, d.closingDir? i = d0.closingDir? i) → finMaximalA d = true →
    ∀ (judge : StrengthJudge P) (side : Dir) (cut : Nat), firstPoint d judge side cut = false

end

end ChanLab.Maximality
