# 沿板块树找到一只同侧股票

在两个 111 拍的市场里，根、左板块、右板块的**整条行情**分别相同。逐股验票后，第一个市场只能沿右、左到丙，第二个只能沿右、右到丁。第一个市场的甲在端点也有根的两枢向上扩展，但到甲必经的左板块只有一枢。只比较根和个股，会多报甲。

在已构建的 `formal_lab/` 下运行：

```sh
lake env lean --run tools/descent/ReadTree.lean
lake env lean --run tools/descent/ReadTree.lean 四股报价.tsv
```

无参数重放两个市场、全叶同侧、根取等、重名和三叉不等权等对照。传文件时用固定树 `((A,B),(C,D))`，各层等权；表头为以制表符分隔的 `tick A B C D`，后接 0–110 共 111 拍。各股报正整数或精确正分数。成功先打印从零编号的子索引串和股名，再列各节点的原生段界、终止方式及全窗／去开放尾两本实账。拒签表示当前票不适用，不判结构一定不同。

## 自己的成分树只须验叶

```lean
import ChanLab.Proved.Fin.SectorDescent

open ChanLab.Fin.SectorDescent

example {m : Nat} {N : Type} (s : PassSpec m) (quotes : N → Tape (Fin m))
    (tree : Tree N) {out : List Nat × N} (ok : Tree.walk? s quotes tree = some out) :
    Tree.follows (fun u => s.nativeSig (u.quote quotes) = s.nativeSig (tree.quote quotes))
      tree out :=
  Tree.walk?_sound s quotes tree ok
```

1. `PassSpec.issue?` 取共同的时钟长度、包含策略、笔规、择同策略、段规、起笔，以及两拍 `x,y` 和三条参考点价带。它在严格低、相等和严格高三个样本上生成并检查价档。等和高两臂必须得到同一纯签名，三带必须过同一笔票及共同背景；失败不出票。
2. `Tree.leaf` 存股名，`Tree.node` 存非空子列、权重与严格正性。每个权重在所有拍固定，不必归一化，子树可不等深。叶的证书要保留真实问答的高／低侧、来源拍、次序、答案和精确停点，还须过价档背景。由 `PassSpec.closed` 和 `Tree.lifted` 推出节点过票，调用方不必先跑中间层。
3. `Tree.walk?` 验完叶后按两拍价差下钻。父差为各子差的加权和；父差非负时至少一子非负，父差负时至少一子负。每步取**首个同侧孩子**。返回的索引串定位一条具体路径，末尾另报股名。`Tree.namedBudget` 用兄弟的加权贡献判指定孩子；`Tree.namedRouteIff` 在两标签有别时区分“存在到这个名字的路”和“这条索引串成立”。这里的深度是成分归属，不是走势级别。

## 沿返回的那条路能读什么

- 只读段枢可导入纯结构入口 `ChanLab.Proved.Base.SegmentCut`。已持第 26 批验过的 `rankEmbedding?` 结果，可直接用 `ChanLab.Base.SegmentCut.rankedSignature` 读目标的段方向、源拍与笔界、终止类别，以及两窗实选枢的覆盖段和有序 Z 成员。单带读数不替代整棵树所需的共同叶票。
- 用既有 Xidx 设置（向上初始、旧笔、择早、主段规、起笔 0）时，`walk_xidxBooks` 在 `Tree.walk` 实际返回的每个节点上给出两窗实选身份，与根的**对应窗口**逐一相等。在第一个市场，后枢全窗是段号 [3,7)、源拍 61–109；去尾是 [3,6)、61–97。两窗的 Z 起拍都是 61、85。
- [命令行消费者](../../../../tools/descent/ReadTree.lean)逐边取真实孩子，再从既有 `Xidx.book`、`Xidx.branch` 读窗界、首末拍、Z 起拍、核与外缘及 [020:58](../../../../../docs/chanlun/text/blog/020-第20课.md#L52-L58) 分支。三叉对照根权 (2,2,3)、右子权 (1,2)，根差恰为 0，程序走 [2,1] 到丁；沿途首枢 ZD 分别为 1664、384、128。结构同一不等于核价相等。只把根第一权改为 3，根差变 −1，改走 [0] 到甲。

## 八叶证明与 84 个守卫怎么复验

[Twins](Twins.lean) 可单独导入。`twinWords` 核验两个市场的八叶都重放参考带的完整来源回执并返回同一批键；`twinGuards` 核验八叶都满足显式原子表。`enrolled` 的前提是实际出票成功且有序表相等。取第 89 拍与第 81 拍为分界，运行 `lake env lean --run tools/descent/ReadTree.lean --guards`，可导出制票器实际生成的 79 个严格比较和 5 个等式。两表在运行中逐项核对；没有把这一步记成闭项证明。甲第 89 拍从 531 改为 530，原笔票仍过，但 `p[66] < p[89]` 失败，整树拒签。

[科研冻结](https://github.com/Newchanlun/NewChanlun/tree/0c476a18f4b802947de8f36f96aa7e73f1ab33e5/pre-research/fm-pre-2762-r2-ratio/sector-tree-descent)及[非作者复算](https://github.com/Newchanlun/NewChanlun/issues/2634#issuecomment-7619717453)保留含原生分支的逐层结论，以及“同一上层行情不能点名同股”的原生否定见证。这些陈述经 `Xidx.branch` 取 `zZone`，按 v3.1 §5.2 待 #2732 与走势类型层 #2754 就绪再审。库内登记的是不读该定义的结构结论；上述两市场的分支继续由原程序实算。
