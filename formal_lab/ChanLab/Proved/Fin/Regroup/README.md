# 两拍比价：先点名，还是先看板块编制？

同一批五股，在树 `(((A,B),(C,D)),E)` 上，只有 A 的每一条子／父比价都严格走强。换成程序实际找到的树 `(((A,D),(B,C)),E)`，没有一只股票能逐边严格走强，不弱的却还有 A、C。两次用的是同一张[报价表](../../../../tools/regroup/example.json)，变的只有编制。

在已构建的 `formal_lab/` 下运行：

```sh
lake env lean --run tools/regroup/Read.lean named     tools/regroup/example.json
lake env lean --run tools/regroup/Read.lean select    tools/regroup/example.json
lake env lean --run tools/regroup/Read.lean guarantee tools/regroup/example.json
```

- **先点名**：`named` 读 `target`。对 `strict` 与 `weak` 分别给出指定树（`fixed`）、至少一种编制（`someTree`）、每种编制（`everyTree`）的答案。`edges` 保留从实际根到这个名字的**所有**父子对，即使中途失败也能看到是哪一边。
- **先给树**：`select` 返回每个模式的全部胜者、按输入行序选出的首名，以及它在该树上的节点和逐边比价。不取涨幅最高者。没有胜者时名字、路径和边表都为 `null`；单叶有名字，但边表为 `[]`，即使该股自身跌价也一样。
- **尚未给树**：`guarantee` 只用报价，回答“每种编制都能选出某只严格胜者吗”。它搜索非空不交子组 A、B，要求两组倍率**相等且不低于根**。无此组对才保证每棵树都有严格胜者；找到时给两组、各自倍率和完整二叉失败树。已有可疑组对，可用 `certify` 并在 JSON 加上 `"A"`、`"B"` 两个股名数组核验，不用重新搜索。搜索枚举子集对，适合小篮子。

**回放实际失败树**，不手写一棵形状类似的树：

```sh
lake env lean --run tools/regroup/Read.lean guarantee tools/regroup/example.json > /tmp/regroup-answer.json
jq --slurpfile ans /tmp/regroup-answer.json '.tree=$ans[0].actual.tree' tools/regroup/example.json > /tmp/regroup-replay.json
lake env lean --run tools/regroup/Read.lean select /tmp/regroup-replay.json
```

这个例子的根金额为 **33→158**。原树通往 A 的三条子／父比价依次是 **25/33→75/79、2/5→61/150、3/5→49/61**。失败树先把 ABCD 与 E 分开，再分 AD 和 BC，两组倍率均为 6，严格路径在这里断掉。若仅把 C 末价改成 29/3、D 末价改成 30，原树到 A 的三条比价连数值都不变，却不再有障碍组对。两张行情及失败树回投见 `python3 tools/regroup/check.py`。

## 输入与判据

`quotes` 的每行为 `[名字, 固定数量, 初价, 末价]`；若手里是**期初金额**，将字段改为 `amounts`，每行第二项给金额而不是数量。两种入口二选一。数量或金额及两价必须为正，使用整数或精确分数字符串（如 `"49/2"`）；组倍率是期末总额除以期初总额，权重是**数量乘初价**。树用股票名作叶、数组作分割；每个内节点至少两个孩子，不重不漏地覆盖父组。不要求等权、等深或等叶数。树深是成分嵌套深度，不是走势级别。

| 先点名 i | 严格（不弱模式把 < 换为 ≤） |
| --- | --- |
| 给定树 | 每次进入含 i 的子组时，全部兄弟合起来的倍率 < 当时的父倍率。 |
| 存在树 | 单叶直接通过；否则根倍率 < i 的倍率。 |
| 所有树 | 每一只其他股票的倍率 < 根倍率。 |

存在与所有的判据限制到**自由真二叉**仍成立；要求每次等分叶数会改变答案。先看树再选的量词也不同：末价倍率 (6,5,1)、期初等金额时，每棵树都能选到某个严格胜者，却没有哪一只股票可预先点名通吃。这里给的是具体两拍输入的数学读数，不设默认选股策略。

## 从公共 import 消费返回值

```lean
import ChanLab.Proved.Fin.Regroup

open ChanLab.Fin.Regroup

example {I : Type} [LinearOrder I] (m : Market I ℚ) {S : Finset I}
    (t : ChanLab.Fin.Regroup.Tree S) {i : I} {qs : List (EdgeQuotes I ℚ)}
    (h : readWinner? m (fun _ => 1) .strict t = some (i, qs)) :
    ∀ q ∈ qs, q.atStart < q.atFinish := by
  obtain ⟨_, _, _, _, edges⟩ := readWinner?_spec m _ (fun _ => by decide) .strict t h
  exact edges
```

`Market.ofAmounts` 由期初金额与原价还原数量。`readEdges_iff` 允许父、子各用自己的正除数，只须同一组两拍不换除数；命令行除数取一，故 `parentAmount`、`childAmount` 就是实际两拍金额。`namedBounds_spec` 分别解释存在与全称的两个返回值。`namedEvery` 把无障碍接到任意给定树上的**实际返回名字**；`failureOutput` 把障碍接到 `arb` **实际返回的树**及其严格空名、不弱具名路径。

台账从仓库根查询：
```sh
python3 -I formal_lab/tools/lab.py status --topic Fin --kind proved --json | jq '.[] | select(.name | startswith("ChanLab.Fin.Regroup."))'
```

科研来源：[定名路径](https://github.com/Newchanlun/NewChanlun/tree/3c48df58fa1f51e1616fb8574911d60dd3d1a331/pre-research/fm-definition-discovery/sector-regroup-route)及[原价独立复算](https://github.com/Newchanlun/NewChanlun/issues/2634#issuecomment-7622774493)；[见编制后再选](https://github.com/Newchanlun/NewChanlun/tree/8c73553b2bcd6555f85f61fa38a30740037b4180/pre-research/fm-definition-discovery/sector-select-winner)及[独立回投消费者](https://github.com/Newchanlun/NewChanlun/issues/2634#issuecomment-7623257449)。
