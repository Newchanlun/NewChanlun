# 同一张笔票，能不能并掉两笔？

两条已见报价带都验出相同的 27 个有向笔跨度。截取从第 18 笔开始的 5 笔，把游标放在切片内第 2 笔（均从零计）：目标甲保留全部五笔，目标乙把 ↑[81,85]、↓[85,89]、↑[89,93] 并成 ↑[81,93]。用已构建的研究库重读这次编辑：

```sh
cd formal_lab
lake env lean --run tools/segment/ReadEdit.lean
```

两条目标的第 89 拍价格都是 535。在甲上，第 81 拍是 536，第一笔的低端不包含第三笔的低端，查询到此停止。在乙上，两低端相等，接着检查第三笔的高端不高于第一笔的高端；极性与间距也合格，净删两笔。把未平移的等号带第 93 拍抬到 737（第 85 拍为 736），原笔票仍过，但高端失守，净删恢复为零。

## 接在自己的笔票后

导入 `ChanLab.Proved.Base.SegmentCertificate`，打开 `ChanLab.Base.QueryCertificate` 和 `ChanLab.Base.SegmentCertificate`。沿用[原笔入口](../QueryCertificate/README.md)的 `issuePens`、`Receipt xs.length`、初始方向和笔规。跨带使用时须逐拍对齐；`h : reference.length = target.length` 只负责下标类型的转换。

```lean
def checkOn {P : Type} [LinearOrder P] (p : InitIncludePolicy) (r : PenRule)
    (reference target : List (Bar P)) (h : reference.length = target.length)
    (off len cursor : Nat) := do
  let pen ← issuePens p r reference
  let word ← issueEdit p r reference pen off len cursor
  consumeEdit p r target (h ▸ pen) off len cursor (h ▸ word)
```

这里的 `Bar` 来自 `Chan.Defs.Order`，笔规和包含策略来自 `Chan.Defs.Base`。固定原笔切片 `(pens.drop off).take len`；`cursor` 相对切片起点计。成功返回编辑后各笔的**方向与原始拍闭跨度**和**净删数**。空切片可获签为空表、净删零；原笔票或局部词不符则返回 `none`。[consumeEdit_sound](LocalEdit.lean) 的比较对象是目标自己的 `parsePens` 与 `editConfirmOnce`。

局部词保留每项比较的左右端（高低侧、原拍号）、答案和停止位置。对点价来说，把高侧换成低侧可能让每个答案仍为真，程序却没问过这组问题。[运行示例](../../../../tools/segment/ReadEdit.lean) 同时检查这种错侧票、互换两带的词、漏掉最后一问，以及缺项的原笔票。这里的顺序属于证书查询程序。

## 要整张技术段表时，用有限价档

在参考带运行 `issueRanks p r reference pen`；在对齐目标上调用 `consumeTrace p r target (h ▸ pen) (h ▸ ranks) cfg start`。价档代表来自已验候选分型三根的实际高低端；目标须保持代表严格递增，每个候选还原出的分型须等于模型通过这些档位映出的分型。通过后只在模型笔上跑原生 `segmentTrace`，再映回目标价格。[consumeTrace_exact](../SegmentCertificate.lean) 给出**整张目标原生段表的相等式**，可直接读取段方向、原拍跨度、笔范围、价格和 `endedBy`；开放尾段保留 `none`。

示例中，平移前制的两张价档票分别在平移后的对应目标上签出七段和五段。高端溢出的第三条带虽然不收原等号局部词，按自己的价档却仍有五段。拒签表示这张票不适用，不能据此判段表或两枢分支改变。

[科研原审与复算](https://github.com/Newchanlun/NewChanlun/issues/2634#issuecomment-7618846410)另有两枢分界票：`cross_iff`、`xidx_out` 及向上扩展涉及冻结的 `zZone`，保留在原审。23 笔、24 笔、99 拍是指定两带的逐前缀实算，不是本入口的一般门槛。
