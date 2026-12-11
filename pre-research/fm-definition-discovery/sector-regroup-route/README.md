# 同指数换分组：重放具名股票的两条路径

```sh
python3 -B read.py cases/swing.json
```

同一个 3→12 的根，直达 A 时倍率 4→6；若先进入 AC，倍率却是 4→7/2→6。[中文判据及证明](结果.md) 说明什么时候能提前排除这种分歧。

## 读自己的两拍报价

复制 [swing.json](cases/swing.json) 的格式。每条 `quotes` 依次是 **唯一叶名、固定有效数量、期初价、期末价**。三项数值均须为正，可用整数或 `"3/2"` 这样的精确有理数字符串。`target` 是已点名的叶。`trees` 可省略，用来实读指定编制：字符串是叶，列表是节点且至少有两个孩子；每棵树必须把每只原叶恰好包含一次。

`read.py` 分严格和不弱各答“每棵／存在”。若存在就给一棵通过的完整树；若非每棵就给一棵失败的完整树。接着对这些树以及指定树逐叶汇总两拍原价，重算根和沿途倍率，不用“打赢根”代替中间边。算法用 Python 标准库的精确分数；一般充要性在下面的 Lean 源码中独立证明。

## 内核复核

工具链为 Lean 4.36.0；只依赖该工具链匹配的 Mathlib 缓存（本次 mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`），无需项目特定 .olean、交易代码或联网。解开包到空目录：

```zsh
# 本机复用 run.zsh 中现有的只读缓存；其他机器可指定
# export LEAN_BIN=/path/to/lean-4.36.0/bin/lean
# export PACKAGES=/path/to/compatible/.lake/packages
./replay.zsh
```

| 所核问题 | 源码 |
|---|---|
| 真实两拍比价是否等价于组倍率比较？正除数在哪里约去？ | [Weighted.lean](Weighted.lean)：`Market.quoteEdge / divisor / edges`。一般证明对线性序域成立，正量正价。 |
| 是否真的量化全部合法树、每步只走唯一含 i 的孩子？ | [Tree.lean](Tree.lean)：`Split` 是全覆盖、两两不交的非空真子集分割；`branching / unique`。递归 `Tree` 只在单叶结束，`route` 逐边判断；`star / peelTree` 是实际合法树。 |
| 所有／存在／已知一棵分别何时成立？ | [Criterion.lean](Criterion.lean)：`fixed / allIff / counterTree / existsIff`。前提仅是已点名叶属于有限根；不是预设竞争叶条件再构造允许的树。 |
| 如何区分全否、随编制翻转与恒真？只许二叉呢？ | [Stability.lean](Stability.lean) 的 `neverIff / sensitiveIff`；[Binary.lean](Binary.lean) 的 `binaryAll / binaryExists`。 |
| 三股竞争、严格等号、不同期初金额是否确实改判？ | [Cases.lean](Cases.lean) 内核证明 `competing / universallyStrong / weakButNotStrict / one / fixedContrast`；[实际路径](evidence/swing.txt)、[等号](evidence/tie.txt) 及其余 JSON 读数。 |

[公理回执](evidence/axioms.log) 列出结论所依赖的 `propext`、`Classical.choice`、`Quot.sound`。均分树三种配对的数值由精确分数消费者重算；它和通用 Lean 二叉定理的树族不同。
