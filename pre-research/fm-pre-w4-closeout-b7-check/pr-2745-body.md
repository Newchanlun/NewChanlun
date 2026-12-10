Refs #2730（map #2293 的 W4 批 7）。本 PR 不关票。

## 内容

`git diff --numstat e02dc5471b0c007ff81702f443f86fb82cfa2491 84795feb49a591923b3bd520870b926341936031` 是 2 个新增文件，共 2153 行，没有删除行。不改已有文件。

下表的计数按行首匹配：`theorem`；`def` 与 `abbrev`（含前缀 `@[expose] public`、`noncomputable`）；`private theorem`；`private def` 与 `private abbrev`。这些文件里没有 `set_option`。

| 文件（`formal_math/` 下） | 行数 | 公开 `theorem` | 公开 `def` | `private theorem` | `private def` | 票 | 冻结文件 |
|---|---:|---:|---:|---:|---:|---|---|
| `Chan/Proofs/HypothesesBasics.lean` | 1234 | 27 | 11 | 16 | 0 | #2730 | `Fm51Frozen.lean` |
| `ChanTest/HypothesesWitnesses.lean` | 919 | 22 | 21 | 3 | 0 | #2730 | `Fm51Witnesses.lean` |

公开 `theorem` 合计 49 条：`Chan/Proofs/` 27 条，`ChanTest/` 22 条。每条定理的前提与结论以文件为准。

冻结文件在孤立分支 `pack/w4-stmts` 的 `pack/w4-stmts/` 下，同目录有 `SHA256SUMS`；冻结提交见票上评论。

## 读结论时要带上的限定

- `ChanTest/HypothesesWitnesses.lean` 是具体输入上的判例：价格路径、市场、参数与读层器多为手给。
- 「两前提在轨迹层没有内容」：`exists_efficient_nonIdentical_market_for_path` 与 `exists_efficient_identical_market_for_path` 的估值固定为本文件定义的 `lastTradeValue`（读前缀末时刻的最后一笔成交价）；估值不固定、随市场选取时，任一市场都存在使价格有效性成立的估值函数，见 `efficientPriceMarket_exists_value`（先给市场再取估值；对固定估值不成立，例如 `wit_efficientPriceMarket_violated` 的恒零估值）。
- 三条惯性界只对 `MacdParams.firstValue 12 26 9`（三线首值播种）陈述，`a` 是 `InertiaHyp` 的 `cap`，「见顶」读作 `price (t + 1) ≤ price t`；第三条界的「峰值」按 DEA 读。
- 窗口各条：`crossing_in_*` 是有时间上界的窗口内越沿；`core_hit_in_*` 是落入闭核，另带两个前提：离开时刻价格严格在离开侧核外，窗口内每步涨跌不超过核宽；其中 `core_hit_in_window_of_step_le_width` 不带衰竭与回复前提，而以窗口内越沿为前提。主干 `ChanTest/Closeout2322Witnesses.lean` 的 `thm_returnUnderBudget_refuted_all_deadlines` 用的过冲模型步长大于核宽，不满足这一前提。

## 来源

- 陈述起草、反例先行、复核合稿、证明与文字预审都是子工位，报告位置、冻结提交与 SHA-256、阶梯读数与证明后审计记在票上：https://github.com/Newchanlun/NewChanlun/issues/2730 。文字预审的报告位置见下文。
- 模型：陈述起草、复核合稿、证明与文字预审都是 `gemini-4-neon`（提供方回报实际运行 `gemini-4-neon-high`）；反例先行是本机 Claude Opus 5.5，反例先行时修订与追加的陈述由另一个 `gemini-4-neon` 进程复核合稿。
- 证明分支头：`proof/fm-w4-fm51` 为 `948cc4d55fc424f51091623efa83a1d12dc5ea5c`。

## 本 PR 的文件与证明分支上的文件的差别

主控在开 PR 前派了一轮文字预审，报告在分支 `wip/fm-pre-research-mirror` 的 `pre-research/fm-pre-w4-text-fm51/`（提交 `e319a323b04b06a752eeacdefc4ae79090da5ce1`）。照它给的替换句改了文档串、节标题与模块说明，各文件处数：`HypothesesBasics.lean` 24，`HypothesesWitnesses.lean` 43。之后主控把两个文件的模块说明改为只列主题的短句。第一轮独审（https://github.com/Newchanlun/NewChanlun/pull/2745#issuecomment-7571885809 ）之后，主控照它给的替换句改了见证文件的模块说明。

2 个文件去掉文档串、节标题与模块说明之后，都与证明分支头上的文件逐字相同；没有改动、逐字节相同的文件：无。定理陈述与证明不动。文字预审核的是替换前的文件。

## 已做的检查

主控（Claude Opus 5.5）在本机（Lean 4.36.0，本机副本里本 PR 的文件与头提交上的 blob 相同）做的：

- 两个模块一起 `lake build --wfail`，退出 0。
- 签名比对脚本逐条比较 `Chan/Proofs/HypothesesBasics.lean` 与冻结件的 `theorem` 签名和 `def` 全文（按空白规范化，不比注释）：零差异，没有冻结件以外的公开声明。
- 49 条公开定理逐条 `#print axioms`：只出现 `propext`、`Classical.choice`、`Quot.sound`。
- 两个文件里检索不到 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`、`#eval`、`set_option`，没有整包 `import Mathlib`。

没做的：主控没有在本机跑全包构建与七步闸门，以托管 CI 的 `formal-math-pr` 为准。

🤖 Generated with [Claude Code](https://claude.com/claude-code)

