module

public import ChanLab.Proved.Maximality.Defs

/-!
# 未决：规范塔第 1 层的 C 账本没有一类点（#2755 推断 C 的塔上读法）

`ChanLab.Maximality.LedgerCZigzagNoFirstPoint` 已证段表为共端折线时（任意层深、任意切点行）C 账本没有一类点。
规范塔第 1 层的段表是第 0 层完成块的凸包段，一般不共端，不在该定理的前提内。本陈述取研究库
`decompAtDepth1? .maxExt`（每块中枢取贪心最大延伸列，即 C 账本）给出的第 1 层分解。

卡点：深度 0 的证明依赖 `ChanLab.Signal.greedyCenters_maxExt_block_last_stop`（途径二块的贪心后枢延伸到块尾），
它的证明用到共端折线的离开定位 `ChanLab.Tower.zigzag_departureIndex?_eq_stop_sub_one` 与
「相邻两个位置至少一个可成核」（`ChanLab.Maximality.zigzag_seed_or_next`）。第 1 层缺这两条的替代引理：
需要先刻画塔产出的第 1 层段（第 0 层规范块的凸包与起笔方向）满足什么相邻关系。W5 手给的第 1 层段表
（`WF2VCandC.candC_depth1_firstPoint_true`）不交替、不共端，一买为真，但没有核过塔能否产出它；
`ChanLab.TrendType.CarryDepth1MaxExtNeverTrend`（#2752，未合入）的 58 段判例在第 1 层有上涨分类，
本工位求值它在各块尾没有一类点。

搜索范围：随机游走折线 40、55、70 段各 60 条（种子 2755），以及上述 58 段判例，第 1 层各块尾一类点均为假；
该范围内第 1 层完成块很少（每条约一块），证据弱。
-/

namespace ChanLab.Maximality

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal

@[expose] public section

/-- 规范塔第 1 层的 C 账本上一类点恒假。 -/
def LedgerCTowerDepth1NoFirstPoint : Prop :=
  ∀ {P : Type} [LinearOrder P] (zz : Zigzag P) (origin : Nat) (d : Decomposition P),
    ChanLab.Signal.decompAtDepth1? .maxExt carryR .firstSegment origin zz.toAltSeq = some d →
    ∀ (judge : StrengthJudge P) (side : Dir) (cut : Nat), firstPoint d judge side cut = false

end

end ChanLab.Maximality
