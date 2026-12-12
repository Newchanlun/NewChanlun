# 从路径条码读折返与穿越

路径 `[3,0,3]` 先跌 3 再涨 3，总变差为 6，折返为 3。它的下水平集只长出一个分量，从不与别的分量合并，所以**没有正长有限条**。丢掉唯一的本质分量后，还要用两端较低值减全路最低值，才能读出这次折返。

在仓库根运行 `python3 -I formal_lab/tools/lab.py status --topic PathH0` 可列出这组定理。在 `formal_lab/` 的 Lean 环境中，导入下面一个模块就可以试算。路径用首点和余下的列表表示，首点不可省。

```lean
import ChanLab.Proved.PathH0.Barcode

open ChanLab.PathH0

example : (Tree.build (3 : Nat) [0,3]).bars = [] := by decide +kernel
example : (Tree.build (0 : Nat) [1,0]).bars = [(0,1)] := by decide +kernel

-- 在高度 1，左右两段已合并；死亡值等于 1 的条不再存活。
example : (Gap.inclusion (l := 1) (h := 1) (by decide)).occupied false [0,1,0] = 1 :=
  by decide +kernel

-- 同一条路径、同一带隙，改变上沿是否计等号。
example : Word.lhl ((gap (l := 0) (h := 1) (by decide) true true).word [0,1,0]) = 1 :=
  by decide +kernel
example : Word.lhl ((gap (l := 0) (h := 1) (by decide) true false).word [0,1,0]) = 0 :=
  by decide +kernel
```

## 先定口径，再数条

[下水平分量](Components.lean)按路径上的**相邻**顶点连通。顶点高度不超过 `h` 就出现，边在两端都出现时加入。如果 `l ≤ h`，问高度 `h` 处有多少个分量含有至少一个高度不超过 `l` 的点，[`Gap.h0`](Components.lean) 的答案是：

> 出生 `b ≤ l` 且死亡 `d > h` 的有限条数，加上全路最低值不超过 `l` 的指示量。

这也适用于 `l = h`。有限条按重数计，生灭同高不计。若外部数据把本质条封顶，须按其约定只去掉一份本质条，不能把所有同端点的有限条一起删掉。

[穿越](Recover.lean)问的是路径按顺序怎样经过一个带隙。取 `l < h`，下侧 `L` 为值不超过 `l` 的点，上侧 `H` 由参数指定。删掉两侧以外的点，把连续的相同字母缩成一个；`true` 表示 L，`false` 表示 H。[`oriented`](Recover.lean) 把完整 LHL 的次数化成条数，允许重叠，因而 LHLHL 算两次。

| 上侧 H | 参数 `closed` | 跨隙有限条 |
|---|---|---|
| 大于或等于 h | `true` | b ≤ l 且 d ≥ h |
| 严格大于 h | `false` | b ≤ l 且 d > h |

若分别数 LH 和 HL 再取较小者，只有字以 H 开头、以 H 结尾并且含 L 时，结果比 LHL 数多一。例如 `[3,0,3]` 取 `l=1, h=2`，得到 HLH，正好多一。

## 可以恢复重数，不能恢复次序

[树构造](Elder.lean)把路径沿相邻接缝分成两半，要求每个接缝的高度达到所在子路径最高值。两半合并时，出生较晚的分量死亡。`Tree.spans` 给出每条非空路径的有效树；`independent` 保证同路径改用另一棵有效树，有限条只可能改变排列。证明用到互不相交的下集与上集：[四种开闭组合](Recover.lean)的计数差给出每个正长条的重数，无须在相邻取值间再插入一个数。

反向恢复字会失败。[两条七点路径](Barcode.lean)的首末值、前两个点和全局最低、最高点的位置都相同，条码均为 `(1,6)、(2,5)`。取 `L: x ≤ 1, H: x ≥ 5`，`2061524` 的字是 LHLH，`2062514` 的字是 LHL。要再现具体次序，须另存来源路径或足以区分它们的信息。

## 实值路径的折返

[折返公式](Lifetime.lean)只在这里使用实数。设两端为 `a, z`，最低值为 `m`。总变差 `V` 是相邻绝对差的和。`foldback` 给出

```text
(V − |a − z|) / 2 = Σ有限条 (d − b) + min(a, z) − m
```

单点路径两侧都是零。上面的两条七点路径，有限寿命和为 8，端部修正为 2，折返都为 10。
