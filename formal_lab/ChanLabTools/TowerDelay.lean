module

public import ChanLab.Proved.Tower.MinConfirmDelay
public import ChanLab.Proved.Tower.OnlineLagBound
public import ChanLab.Proved.Tower.Layer1AlternationSuff
public import ChanLab.Proved.Tower.Layer1DelayCounterexample
public import ChanLabTools.SmallModel

/-!
# 确认延迟与第 1 层转折读数入口（#2634 猜想第二批乙）

提供直接基于 Lean 正本定义的单序列诊断函数：
- `onlineLagTrace ps`：输出给定价格序列上第 0 层规范行、`onlineRow`、`zigzagLiveConfirmedRow`
  以及每个切点首次进入 `onlineRow` 与 `zigzagLiveConfirmedRow` 的前缀长度；
- `layer1AlternationSummary ps`：统计给定价格序列规范行相邻块尾方向同向/反向与充分条件命中数；
- `layer1CounterexampleSummary K`：读出 `l1XsZigzag K` 与 `l1YsZigzag K` 的第 1 层切点与延迟。
-/

@[expose] public section

namespace ChanLabTools.TowerDelay

open Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower

/-- 默认九段规则。 -/
def carryDefault : BlockRule.{0} := carryNineRule CarryNineParams.default

/-- 计算某切点 `c` 首次落入在线行 `f` 时的最小前缀长度（若全序列均未包含则返回 `none`）。 -/
def firstOnlineHit (f : List (Seg Nat) → List Nat) (xs : List (Seg Nat)) (c : Nat) : Option Nat :=
  (List.range (xs.length + 1)).find? fun t => c ∈ f (xs.take t)

/-- 输出给定价格序列上各规范切点的现行与改进在线首次命中的前缀长度。 -/
def onlineLagTrace (ps : List Nat) : List (Nat × Option Nat × Option Nat) :=
  let xs := prices ps
  let row := walkRow carryDefault 0 xs [] 0
  row.map fun c =>
    (c, firstOnlineHit onlineRow xs c, firstOnlineHit (zigzagLiveConfirmedRow 0) xs c)

/-- 统计给定价格序列上相邻规范块的块尾交替情况：
返回 `(相邻块对数, 块尾同向数, 块尾交替数, 充分条件 oppositeOrdinaryBreaks 命中数)`。 -/
def layer1AlternationSummary (ps : List Nat) : Nat × Nat × Nat × Nat :=
  let xs := prices ps
  let row := walkRow carryDefault 0 xs [] 0
  let rec go (prevStart : Nat) : List Nat → Nat × Nat × Nat × Nat
    | c1 :: c2 :: rest =>
      let (p, same, alt, suff) := go c1 (c2 :: rest)
      let isAlt := match xs[c1 - 1]?, xs[c2 - 1]? with
        | some s1, some s2 => s1.dir != s2.dir
        | _, _ => false
      let isSuff := oppositeOrdinaryBreaks xs prevStart c1 c2
      (p + 1, same + (if isAlt then 0 else 1), alt + (if isAlt then 1 else 0),
        suff + (if isSuff then 1 else 0))
    | _ => (0, 0, 0, 0)
  go 0 row

/-- 读出参数反例 `K` 的前后缀长度与第 1 层 `canonicalCuts` 行。 -/
def layer1CounterexampleSummary (K : Nat) : Nat × Nat × List Nat × List Nat :=
  let xs := (l1XsZigzag K).toAltSeq
  let ys := (l1YsZigzag K).toAltSeq
  let ccx := (canonicalCuts carryDefault .firstSegment xs).getD 1 []
  let ccy := (canonicalCuts carryDefault .firstSegment ys).getD 1 []
  (xs.items.length, ys.items.length, ccx, ccy)

end ChanLabTools.TowerDelay
