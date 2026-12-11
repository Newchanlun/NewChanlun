# 三档原始棒：现在有段吗？接同一后缀还会同答吗？

交替输入点棒 0、点棒 1，十个周期和十一个周期的**当前**段表都只有一行向下开放段。给两者都追加区间棒 [1,2]、点棒 0 后，十周期的段表变空，十一周期仍有原生段。这里查询整张段表是否为空，开放尾就是一行。

在已构建的 `formal_lab/` 下，把[示例行情](../../../../tools/ternary/example.json)交给原生段器：

```sh
lake env lean --run tools/ternary/Read.lean tools/ternary/example.json
```

示例把三档实际定为 **10、21/2、12**，没有把区间换成收盘价。它读出三处笔端（合并窗中心:原价）**1:21/2、6:10、19:12**，`empty=true`、`segments=[]`。在区间棒之前再添一个低带周期，笔端变为 **1:21/2、6:10、11:21/2、16:10、21:12**，得到一行向下开放段。

自己的 JSON 写两个字段：`levels` 是三个严格递增的价档；`bars` 是按时间顺序排列的 `[低价,高价]`，端点必须在这些档上，可同价、可为空窗。价格用整数或精确分数字符串。输出含每个保留笔端、每段的方向、原始拍跨度、笔范围及终结方式。默认包含初向上、旧笔取早、主线段规从第 0 笔起；在文件名前加 `--late` 可实际比较取晚的结果。

## 十二类只在低带轨道上精确

记 `period n` 为从空历史重复 n 次「点 0、点 1」所得的原始窗。两个前缀**右等价**，指追加任意相同后缀后段空位都相等。后缀可任意长，六种合法原始区间棒都可出现。

- **轨道内恰有 12 类。** `periods_iff` 给出充要条件：i、j 截到 11 后相等。0 至 10 各占一类；11 起对一切后缀都非空。`price_periods_iff` 用已有 Base 保序定理把这个结果送回任意三个严格有序的真实价档。
- **一根棒就能离开轨道。** `mixed = period 10 ++ [[1,2]]` 当下非空，追加点 0 后变空；每个 `period n` 对这两次查询却总是同答。`thirteen_distinct` 给出 13 个可达原始前缀到后缀应答函数的单射，所以全域至少 13 类。一般三档右商是否有限仍未判定。
- **10 与 11 周期的最短区分后缀长 2。** 空串和任一单棒都不分。在 36 个双棒后缀中，取早恰有四个可分：首棒为 [0,2] 或 [1,2]，次棒为 [0,0] 或 [0,1]。取晚时这 36 个均不分。把 [1,2] 误当点 2 会错过 10／11 的分界；点 2 接点 0 分的是 9／10。

```lean
import ChanLab.Proved.Base.TernaryResidual
open ChanLab.Base.TernaryResidual

example (i j : Nat) :
    (∀ z : List RawBar, observe (period i ++ z) = observe (period j ++ z)) ↔
      min i 11 = min j 11 := periods_iff i j

example (n : Nat) : ¬RightEq mixed (period n) := mixed_outside n
```

## 何时一次下降足以保证未来非空？

对给定包含初向，`sealedStep?` **先删去最后一根待定合并棒**，再返回指定分型的中心、折栈前高度和后高度。若从至少五帧下降，`sealedStep_sound` 给出已封事件，`sealed_nonempty` 便可用于该初向、任一破平、任意未来原始后缀。四帧降到三帧不够；预览里看到的下降也不能提前使用。

[公共入口的对照件](../../../../tools/ternary/Controls.lean)核验了这两个边界。点 1、0 循环 11 次再报点 2、0，预览已见中心 22 的 5→4，已封扫描却还没有下降；再报点 1 才封住。另一条窗中，中心 17 的 4→3 已封，而取早仍为空。11 个低带周期本身靠四帧入口保住首两端和后续底 0，不能解释成此前已从五帧下降。

`Drop.scanExact` 的三帧是**一次决策最多探查的帧数**，不是总存储界。24 个低带周期实有 10 帧，栈顶首选成员有 9 个前驱。核验对照与检索台账：

```sh
# formal_lab/ 下
lake env lean -DwarningAsError=true tools/ternary/Controls.lean
# 仓库根
python3 -I formal_lab/tools/lab.py status --topic Base --kind proved --json |
  jq '.[] | select(.name | startswith("ChanLab.Base.TernaryResidual."))'
```

[科研冻结及前件](https://github.com/Newchanlun/NewChanlun/tree/dd36d50c6b9efad03a42c11871a9f6e116942aef/pre-research/fm-pre-2756-r2-bar-pen/ternary-native-residuals) · [非作者科研独审与第十三类消费者](https://github.com/Newchanlun/NewChanlun/issues/2756#issuecomment-7624105973)
