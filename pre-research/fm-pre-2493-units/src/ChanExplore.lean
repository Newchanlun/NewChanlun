module

public import ChanExplore.Search
public import ChanExplore.Examples

/-!
# ChanExplore：先找反例，再写证明

把待检断言写成可判定谓词。例如，搜索「两根 K 线都是单点」的首个反例。将下列程序保存为
包外的临时文件（例如 `/tmp/chanexplore-probe.lean`）；这些复跑脚本不进入审计的内容树。

```lean
import ChanExplore

def main : IO Unit := do
  let isPointPath (path : List (ChanExplore.Bar 3)) :=
    path.all (fun b => b.low == b.high) = true
  IO.println (repr (ChanExplore.findCounterexample 2 3 isPointPath))
  IO.println (repr (ChanExplore.randomCheck 2 3 2319 100 isPointPath))
```

在 `formal_math/` 下执行：

```sh
lake build --wfail ChanExplore
lake env lean --run /tmp/chanexplore-probe.lean
```

`findCounterexample n k P` 按低点、高点及路径位置的字典序遍历 `Fin k` 上的长度 `n` 路径；
`witness` 是首条使 `P` 为假的路径，`checked` 是实际判定条数，包含命中条目。若
`witness = none`，则该界内没有反例。长度为零时只检查空路径；若 `k = 0` 且长度为正，
则没有路径可查。

`randomCheck n k seed trials P` 从显式种子开启 Lean 的 `StdGen`，每根 K 线对两次取样的
价位排序，至多判定 `trials` 条路径。相同输入可重放，不读取系统时间；端点取模再排序，
区间抽样并非均匀分布。外层 `none` 代表空价格格无法生成正长度路径；结果里的
`witness = none` 只代表抽样未命中。

## 规模与实测

单点也算闭区间，每格有 `m = k(k+1)/2` 种区间，完整空间有 `m^n` 条路径。路径逐条
生成并在首个反例处停止，不一次存下笛卡尔积。最坏情况下判定 `m^n` 次，每条路径另有
`O(n)` 的构造开销。

| 反例 | `Fin 8` 首次命中：实际判定 / 完整空间，耗时 | 最小规模：实际判定 / 完整空间，耗时 |
| --- | --- | --- |
| 外包线吞掉最高价 | `n=3, k=8`：10,371 / 46,656，16.23 ms | `n=3, k=3`：111 / 216，0.18 ms |
| 外包线吞掉最高价，且仍有顶分型 | `n=4, k=8`：10,371 / 1,679,616，12.01 ms | `n=4, k=3`：111 / 1,296，0.15 ms |
| 三段首尾相接而公共部分为空 | `n=3, k=8`：1,421 / 46,656，0.87 ms | `n=3, k=4`：139 / 1,000，0.10 ms |

### 外包线：向下合并会吞掉唯一最高价

碰到包含时，看已处理序列最后两根：高低点都严格升高，两个端点分别取较大值；都严格降低，
则分别取较小值。合并后继续与新的左邻检查包含。若当时不足两根或高、低点无法判出同一严格
方向，`normalize` 返回 `none`，这条路径不计作反例。

不要求顶分型时，首个见证是 `[1,1], [0,0], [0,2]`。前两根定出向下，第三根外包第二根；
合并后是 `[1,1], [0,0]`，唯一最高价 2 消失。要求仍有顶分型时，首个见证是
`[0,0], [1,1], [0,0], [0,2]`，合并后顶价为 1。判方向至少要有两根已处理的 K 线；
若还要保留顶分型，则合并后至少剩三根。

向上对照完整枚举 `n=4, k=8` 的 1,679,616 条路径（3.37 s），未发现向上合并直接吞掉唯一
最高价。对照按发生合并的方向归因，不把后续向下合并造成的损失算给向上合并。

### 三段：首尾相接不保证公共部分非空

连续方向为下、上、下，端点序列是 `1 → 0 → 3 → 2`，区间是
`[0,1], [0,3], [2,3]`。首末区间分离，且各有两个不同端点，因此三个非平段至少使用四个价位。

## 复跑见证和计时

[Examples.lean](ChanExplore/Examples.lean) 的两个定理用内核 `decide` 锁定从 `Fin 8`
搜出的首个路径及其反例判据。[Bench.lean](ChanExplore/Bench.lean) 用内核定理锁定更小价格格
的三个见证、计数和反例判据，并检查方向、穷举和抽样的边界行为。单独复验 Bench：

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false ChanExplore/Bench.lean
```

上表和向上对照是原版在本机的单次搜索计时，不含导入和打印。要复跑计时、检查更短路径与
更小价格格，将下列程序保存为包外临时文件，再运行 `lake env lean --run <临时文件>`。
如用外置盘保存临时产物，可先设置 `TMPDIR=/Volumes/AgentStorage/fm/tmp`。

```lean
import ChanExplore

namespace ChanExplore

private def measure (label : String) (search : (n k : Nat) → SearchResult k)
    (n k : Nat) : IO Unit := do
  let start ← IO.monoNanosNow
  let result := search n k
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{label} n={n} k={k} 判定={result.checked} 耗时={elapsed} ns"
  IO.println (repr result.witness)

def runBench : IO Unit := do
  for n in [:4] do
    measure "外包线" outerSearch n 8
  for n in [:5] do
    measure "外包线且仍有顶" outerWithTopSearch n 8
  for k in [:4] do
    measure "外包线" outerSearch 3 k
    measure "外包线且仍有顶" outerWithTopSearch 4 k
  measure "向上对照" upwardSearch 4 8
  for n in [:4] do
    measure "三段" touchingSearch n 8
  for k in [:8] do
    measure "三段" touchingSearch 3 k

end ChanExplore

def main : IO Unit := ChanExplore.runBench
```

## 何时能用小模型结论

小模型定理证出之前，「界内无反例」只算启发式证据。将有界穷举的完备性推广到其他价格域，
只适用于已证明在跨价格域保序嵌入下保持判定结果的谓词，或只比较路径上已出现的端点、只量化
路径已有下标的谓词。长度界仍然有效；抽样不能替代穷举。

`ChanExplore` 是非可信探索库，包含处理和顶分型仅为草稿。可信库不得导入它；R21 的默认
构建目标包含 `ChanExplore`，但 `Chan` 不依赖它。
-/
