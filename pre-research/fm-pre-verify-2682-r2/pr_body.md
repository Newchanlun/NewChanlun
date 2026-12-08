Refs #2667、#2668、#2669、#2670（map #2293 的 W4 批 3）。四张票的证明改的是互不相交的新文件，合成一张 PR 送核验。本 PR 不关票。

## 内容

`git diff --numstat 931fe91b72cac43d9a13d4e26d650a731cd3fc2f d8d2b49b7eb85da8a1d1b6c3446538e16c67bbd0` 是 9 个新增文件，共 10639 行，没有删除行。不改已有文件。

下表的计数按行首匹配：`theorem`；`def` 与 `abbrev`（含前缀 `@[expose] public`、`noncomputable`）；`private theorem`；`private def` 与 `private abbrev`。这些文件里没有 `set_option`。

| 文件（`formal_math/` 下） | 行数 | 公开 `theorem` | 公开 `def` | `private theorem` | `private def` | 票 | 冻结文件 |
|---|---:|---:|---:|---:|---:|---|---|
| `Chan/Proofs/CarryNineBasics.lean` | 1811 | 12 | 3 | 28 | 0 | #2667 | `Fm22Frozen.lean` |
| `ChanTest/CarryNineWitnesses.lean` | 163 | 8 | 9 | 0 | 0 | #2667 | `Fm22Witnesses.lean` |
| `ChanTest/CarryNineBoundaryWitnesses.lean` | 88 | 3 | 8 | 0 | 0 | #2667 | `Fm22BoundaryWitnesses.lean` |
| `Chan/Proofs/SameLevelNoCapBasics.lean` | 2298 | 25 | 5 | 37 | 4 | #2668 | `Fm23Frozen.lean` |
| `ChanTest/SameLevelNoCapWitnesses.lean` | 336 | 11 | 34 | 0 | 0 | #2668 | `Fm23Witnesses.lean` |
| `Chan/Proofs/LivenessBasics.lean` | 560 | 27 | 0 | 9 | 0 | #2669 | `Fm50Frozen.lean` |
| `ChanTest/LivenessWitnesses.lean` | 758 | 13 | 33 | 8 | 0 | #2669 | `Fm50Witnesses.lean` |
| `Chan/Proofs/PenBasics.lean` | 4044 | 38 | 22 | 68 | 9 | #2670 | `Fm32Frozen.lean` |
| `ChanTest/PenBasicsWitnesses.lean` | 581 | 17 | 28 | 6 | 0 | #2670 | `Fm32Witnesses.lean` |

公开 `theorem` 合计 154 条：`Chan/Proofs/` 四个文件 102 条，`ChanTest/` 五个文件 52 条。每条定理的前提与结论以文件为准。

冻结文件在孤立分支 `pack/w4-stmts` 的 `pack/w4-stmts/` 下，同目录有 `SHA256SUMS`；各票的冻结提交见下方「来源」一节所指的票上评论。

## 读结论时要带上的限定

- `ChanTest/` 五个文件是具体输入上的判例，输入、规则参数、读层器与时钟多为手给，各条文档串写明了哪些是手给的。
- `CarryNineBasics.lean`：`standardUp_not_upgrade`、`standardUp_zZone_separated_and_default_ordinary` 针对 `StandardUpPrices` 给出的首段向下的 7 段上涨折线；在手给的 8 段折线 `[0, 10, 6, 9, 7, 20, 16, 19, 17]`（前加一段向上的进入段）上，默认参数档把它判为升级，见 `ChanTest.CarryNineBoundaryWitnesses.standardUp8_with_up_entry_upgrades_under_default`。`firstBreakOrExpand_false_eq_true_of_zigzag` 带前提「段列是共端折线」，严格交替而不共端时两档可以不同（同文件 `altNonJoined_separates_false_vs_true`）。
- `SameLevelNoCapBasics.lean`：「永久震荡」各条以 `AllExtendInitialCore`（首三段成核、全部段延伸同一核）或 `oscAltSeq` 为前提，不覆盖带前导段的情形；三实例分块的下界按三种口径（一般交替段列、共端折线、三个实例都非空）各自陈述；塔的移位各条带的前提（目标参数平移、委托规则匹配、`k` 与目标的大小关系）以签名为准。
- `LivenessBasics.lean`：`decompExistsSpec_all_rules` 对一切规则成立，是因为 `DecompExistsSpec` 允许空塔或单块塔即满足，不是有内容的存在性结论。`three_pow_rows_le` 带前提 `MinThree rule`、`ValidDecomp t = true` 与切点行数至少为 1。
- `PenBasics.lean`：第 7 项各条「延迟无界」的读数在前缀上已有、在延拓后被 `parsePens` 撤销；`ChanTest.PenBasicsWitnesses.fm32_witness_erasure_not_forced_by_validPenDecomp` 在一条手给输入上说明延拓后声明式 `ValidPenDecomp` 仍允许保留前缀上的笔，撤销来自解析算法。延迟 1 的各条带「全相邻成笔」前提，这个前提约束整条历史（含后来的部分）。价格类型的前提（四个、六个严格递增的值）是充分条件。

## 来源

- 陈述起草、反例先行、复核合稿与证明都是子工位，各票的报告位置、冻结提交与 SHA-256、阶梯读数与证明后审计都记在票上：https://github.com/Newchanlun/NewChanlun/issues/2667 、https://github.com/Newchanlun/NewChanlun/issues/2668 、https://github.com/Newchanlun/NewChanlun/issues/2669 、https://github.com/Newchanlun/NewChanlun/issues/2670 。
- 模型：四票的陈述起草与证明都是 `gemini-4-neon`；反例先行与复核合稿时修订或追加的陈述与见证各出自哪个工位，见各票评论。反例先行：#2667、#2668、#2669 是另一个 `gemini-4-neon` 进程，#2670 是本机 Claude Opus 5.5。追加或修订陈述的复核合稿：#2669 是本机 Claude Opus 5.5，#2670 是 `gemini-4-neon`。
- 证明分支头：`proof/fm-w4-fm22` 为 `0ea1c74b5e0a2a1d342458cad709e995d244d78d`，`proof/fm-w4-fm23` 为 `ee6579dd3e64562c660df07f5156314722d34bf3`，`proof/fm-w4-fm50` 为 `f5a1dcc997bfe05f1681ba9feca6a61c9f817596`，`proof/fm-w4-fm32` 为 `aa36c1afe47d9aa81315b3fb8f581bdcf27ca685`。

## 本 PR 的文件与证明分支上的文件的差别

主控在开 PR 前对四票各派了一轮文字预审（`gemini-4-neon`），报告在分支 `wip/fm-pre-research-mirror` 的 `pre-research/` 下：`fm-pre-w4-text-fm22/`（提交 `801dc91f7145ca199cdb14d476e7217fa39b645b`）、`fm-pre-w4-text-fm23/`（提交 `365c97d45a14ae0e419746f62bfa8026edc8a827`）、`fm-pre-w4-text-fm50/`（提交 `9d7fb7ae1a77ff71fa497c123ad0c39a9f813dcc`）、`fm-pre-w4-text-fm32/`（提交 `5e2a40a2f2f2122a0d6b8037c3899e06dd59eeba`）。照它们给的替换句改了文档串、节标题与模块说明，各文件处数：`CarryNineBasics.lean` 22，`CarryNineWitnesses.lean` 18，`CarryNineBoundaryWitnesses.lean` 5，`SameLevelNoCapBasics.lean` 25，`SameLevelNoCapWitnesses.lean` 40，`LivenessBasics.lean` 13，`LivenessWitnesses.lean` 38，`PenBasics.lean` 41，`PenBasicsWitnesses.lean` 44。另在 `PenBasicsWitnesses.lean` 给原本没有文档串的 `rightWingExtendFull` 与 `fm32_witness_raw_full_pen_rewrites_at_right_wing` 补写了文档串。

九个文件去掉文档串、节标题与模块说明之后，与各自证明分支头上的文件逐字相同；定理陈述与证明不动。文字预审核的是替换前的文件，替换后的文字没有经第二人核过。

五个见证文件在各自证明分支头上与冻结件逐字节相同（导入行也未改），上面的文档串改动在此之后。四个 `Chan/Proofs/` 文件保留冻结的公开陈述与辅助定义，另有证明实现所需的私有声明、导入或节结构调整。

## 已做的检查

主控（Claude Opus 5.5）在本机（Lean 4.36.0，本机副本里本 PR 的文件与头提交上的 blob 相同）做的：

- 这些模块一起 `lake build --wfail`，退出 0。
- 签名比对脚本逐条比较四个 `Chan/Proofs/` 文件与各自冻结件的 `theorem` 签名和 `def` 全文（按空白规范化，不比注释）：声明零差异，没有冻结件以外的公开声明。
- 154 条公开定理逐条 `#print axioms`：只出现 `propext`、`Quot.sound`、`Classical.choice`。
- 这些文件里检索不到 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`、`#eval`、`set_option`，没有整包 `import Mathlib`。

没做的：主控没有在本机跑全包构建与七步闸门，以托管 CI 的 `formal-math-pr` 为准。

🤖 Generated with [Claude Code](https://claude.com/claude-code)


