Refs #2622、#2623、#2624（map #2293 的 W4 批 1 的补充陈述）。三组证明分支改的是互不相交的新文件，合成一张 PR 送核验。本 PR 不关票。批 1 的第一张证明 PR 是 #2635（已合入，本 PR 的七个文件导入它带进主干的模块）。

## 内容

`git diff --numstat f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d 9a120fdc3f69ea4256afaa41f14f261ca90f85dc` 是七个新增文件，共 1526 行，没有删除行。不改已有文件。

下表的计数按行首匹配：`theorem`、`def`（含 `noncomputable def`）、`private theorem`、`private def`。七个文件里没有以 `abbrev`、`instance`、`structure`、`inductive`、`class`、`lemma`、`opaque`、`axiom` 开头的顶层声明，没有 `set_option`。

| 文件（`formal_math/` 下） | 行数 | 公开 `theorem` | 公开 `def` | `private theorem` | `private def` | 票 | 冻结文件 |
|---|---:|---:|---:|---:|---:|---|---|
| `Chan/Proofs/CenterBasicsDual.lean` | 36 | 2 | 0 | 1 | 0 | #2622 | `Fm20SuppFrozen.lean` |
| `Chan/Proofs/ProxyKernelMacd.lean` | 836 | 5 | 7 | 27 | 4 | #2624 | `Fm40aSuppFrozen.lean` |
| `ChanTest/ProxyKernelMacdWitnesses.lean` | 29 | 2 | 0 | 0 | 0 | #2624 | `Fm40aSuppWitnesses.lean` |
| `Chan/Proofs/KlineBasicsDelay.lean` | 281 | 4 | 4 | 4 | 0 | #2623 | `Fm30DelayFrozen.lean` |
| `ChanTest/KlineBasicsDelayWitnesses.lean` | 64 | 4 | 3 | 0 | 0 | #2623 | `Fm30DelayWitnesses.lean` |
| `Chan/Proofs/KlineBasicsSettled.lean` | 210 | 4 | 1 | 4 | 0 | #2623 | `Fm30SettledFrozen.lean` |
| `ChanTest/KlineBasicsSettledWitnesses.lean` | 70 | 4 | 6 | 0 | 0 | #2623 | `Fm30SettledWitnesses.lean` |

公开 `theorem` 合计 25 条：`Chan/Proofs/` 四个文件 15 条，`ChanTest/` 三个文件 10 条。每条定理的前提与结论以文件为准。

冻结文件在孤立分支 `pack/w4-stmts` 提交 `f81df3387696f5150830595359090e9ca9c735c9` 的 `pack/w4-stmts/`，同目录有 `SHA256SUMS`。

## 读结论时要带上的限定

- `ProxyKernelMacd.lean` 的两条同色柱组等价式分别对应平柱切组与平柱不切组两种口径，两条并列，没有选定其一；两条都带前提 `1 < p.signal`。
- 对任一初始方向和每个自然数 `k`，值域与整列根数在 `[Nontrivial P]` 下否定 `DelayedCausal … k`，来源跨度在 `[Nonempty P]` 下否定它。值域和跨度都按合并输出下标读取。零延迟成立的是按原始 K 线下标读取所属合并项的下标。
- `KlineBasicsSettled.lean` 的延迟 1 成立、延迟 0 不成立两条，读数是 `fm30SettledRangeAtEnd`：去掉合并输出的末项后，按原始下标查找来源末端恰为该下标的合并项的值域。延迟 0 不成立那条带前提 `[Nontrivial P]`。
- `ChanTest/` 三个文件是具体输入上的判例。

## 来源

- 陈述起草与反例先行都是 Mac 上的子工位，报告在分支 `wip/fm-pre-research-mirror`：#2622 与 #2624 的七条，起草 `pre-research/fm-pre-w4-supp-20-40a/`（提交 `cf33652de38b846fafd698e4da008345c3d4714a`），反例先行 `pre-research/fm-pre-w4-cex-supp-20-40a/`（提交 `ff64cf77b97a53c8d5b5e72a820caea863be4b15`）；#2623 的前四条，起草 `pre-research/fm-pre-w4-draft-fm30-delay/`（提交 `cc17460423be082d9fc2b5d3fe339341205ae327`），反例先行 `pre-research/fm-pre-w4-cex-fm30-delay/`（提交 `eaef956aa20d8ae80aba2ddb742bf93362c201ce`）；#2623 的后四条，起草 `pre-research/fm-pre-w4-draft-fm30-settled/`（提交 `ef4db5e22584c96565f69f522b1c54ce3a45c988`），反例先行 `pre-research/fm-pre-w4-cex-fm30-settled/`（提交 `a382efedb275ec7c57100ee4d2efd1b119b37183`）。三次反例先行的结论都是全部可冻结、须改 0 条、须删 0 条。
- 证明由 Mac 上的证明工位写出（请求的模型是 `gemini-4-neon`，`thought_level` 取 `high`；提供方回报实际运行的是 `gemini-4-neon-high`）。分支头：`proof/fm-w4-supp-20-40a` 为 `c65511dcd20a8f131a0fd85d49203961e0ad2902`，`proof/fm-w4-fm30-delay` 为 `9b1485cd636c019c196054e8e16142b9d6965c49`，`proof/fm-w4-fm30-settled` 为 `c6fd3fffc2c39f33c1ecba1bd6fa6e1d6df84c69`。三个 `ChanTest` 文件的证明体出自起草工位，随冻结件入库。
- 按证明工位的回报：15 条冻结陈述证出 15 条，其中第一轮 10 条、第二轮 5 条（第二轮的 5 条都在 `ProxyKernelMacd.lean`）；没有不可证报告。

## 本 PR 的文件与证明分支上的文件的差别

主控（Claude Fable 5.2）在开 PR 前派了一轮文字预审（`gpt-6.2-sol`，报告在 `wip/fm-pre-research-mirror` 提交 `211526d6145e771e0308fe2a6a89ebdddef93540` 的 `pre-research/fm-pre-w4-docprecheck-b1b/`），照它给的替换句改了 17 处文档串：`ProxyKernelMacd.lean` 7 处，`ProxyKernelMacdWitnesses.lean` 2 处，`KlineBasicsDelayWitnesses.lean` 2 处，`KlineBasicsSettled.lean` 3 处，`KlineBasicsSettledWitnesses.lean` 3 处。`CenterBasicsDual.lean` 与 `KlineBasicsDelay.lean` 同各自证明分支头上的文件逐字节相同。除这 17 处文档串外，七个文件与证明分支头上的文件没有别的差别；定理陈述与证明不动。文字预审核的是替换前的文件，替换后的文档串没有经第二人核过。

第一轮独审（https://github.com/Newchanlun/NewChanlun/pull/2643#issuecomment-7508701453 ）之后，上述 17 处里 `ProxyKernelMacd.lean` 的两处（`IsMaximalMacdColorRun` 与 `macdSeedBoundary` 的文档串）又照该评论给的替换句改过，提交 `75d2757babdb92235abba4a637e24f49744abb58`；本节与「读结论时要带上的限定」一节各有一句也照该评论改过。

三个 `ChanTest` 文件与各自冻结判例相比，除上述文档串外，只有两处导入改动：`KlineBasicsDelayWitnesses.lean` 第 3 行从 `public import Fm30DelayStmts` 改为 `public import Chan.Proofs.KlineBasicsDelay`，`KlineBasicsSettledWitnesses.lean` 第 3 行从 `public import Chan.Proofs.Fm30SettledStmts` 改为 `public import Chan.Proofs.KlineBasicsSettled`。四个证明文件保留冻结的公开陈述与辅助定义，另有证明实现所需的私有声明、导入或节结构调整。

## 已做的检查

主控在本机（Lean 4.36.0；本机副本里 #2635 带进主干的八个文件与 `f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d` 上的 blob 逐个核对相同，本 PR 的七个文件与头提交上的 blob 相同）做的：

- 七个模块一起 `lake build --wfail`，退出 0。
- 签名比对脚本逐条比较七个文件与各自冻结件的 `theorem` 签名和 `def` 全文（按空白规范化，不比注释）：七个文件声明零差异，没有冻结件以外的公开声明。
- 25 条公开定理逐条 `#print axioms`：只出现 `propext`、`Quot.sound`、`Classical.choice`。
- 七个文件里检索不到 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`、`#eval`、`set_option`，没有整包 `import Mathlib`。

没做的：主控没有在本机跑全包构建与七步闸门，以托管 CI 的 `formal-math-pr` 为准。

🤖 Generated with [Claude Code](https://claude.com/claude-code)

