head 8eb020aa93b61554864f1bf0107e0cd1fa9e449e OPEN
Refs #2649、#2650、#2651（map #2293 的 W4 批 2）。三张票的证明改的是互不相交的新文件，合成一张 PR 送核验。本 PR 不关票。

## 内容

`git diff --numstat c0fee55a1bc7de5a157c81b8a39c31fadf63305e 4c6eaaad7b45a932b32c9ea74e8132770e7f47f3` 是七个新增文件，共 3629 行，没有删除行。不改已有文件。

下表的计数按行首匹配：`theorem`；`def` 与 `abbrev`（含前缀 `@[expose] public`、`noncomputable`）；`private theorem`；`private def` 与 `private abbrev`。七个文件里没有 `set_option`。

| 文件（`formal_math/` 下） | 行数 | 公开 `theorem` | 公开 `def` | `private theorem` | `private def` | 票 | 冻结文件 |
|---|---:|---:|---:|---:|---:|---|---|
| `Chan/Proofs/LevelTowerBasics.lean` | 1193 | 8 | 3 | 42 | 3 | #2649 | `Fm21Frozen.lean` |
| `ChanTest/LevelTowerWitnesses.lean` | 363 | 10 | 28 | 7 | 2 | #2649 | `Fm21Witnesses.lean` |
| `Chan/Proofs/FractalBasics.lean` | 851 | 18 | 14 | 16 | 0 | #2650 | `Fm31Frozen.lean` |
| `ChanTest/FractalBasicsWitnesses.lean` | 187 | 12 | 19 | 0 | 0 | #2650 | `Fm31Witnesses.lean` |
| `Chan/Proofs/ForceSpecBasics.lean` | 631 | 18 | 9 | 18 | 1 | #2651 | `Fm40cFrozen.lean` |
| `ChanTest/ForceSpecWitnesses.lean` | 334 | 36 | 15 | 1 | 0 | #2651 | `Fm40cWitnesses.lean` |
| `ChanTest/ForceSpecOnlineWitness.lean` | 70 | 2 | 5 | 0 | 0 | #2651 | `Fm40cOnlineWitness.lean`（草稿体例） |

公开 `theorem` 合计 104 条：`Chan/Proofs/` 三个文件 44 条，`ChanTest/` 四个文件 60 条。每条定理的前提与结论以文件为准。

冻结文件在孤立分支 `pack/w4-stmts` 提交 `ea20edf92a9d14edf411a027c41653b8a537ed86` 的 `pack/w4-stmts/`，同目录有 `SHA256SUMS`。

## 读结论时要带上的限定

- `ChanTest/` 四个文件是具体输入上的判例，输入、规则与帧多为手给，各条文档串写明了哪些是手给的。
- `LevelTowerBasics.lean`：`confirmed_present_cut_descends` 里的「确认」是 `Chan.Defs.Path.Confirmed`（切点已出现并在全部延拓中保持），不是规则的 `confirmed` 标志；规则 `confirmed` 标志上的一个手构判例是 `ChanTest.LevelTowerWitnesses.confirmed_flag_upper_before_lower`。`empty_canonical_iff_all_valid_empty` 里的「规范」是 `IsLocalCanonical`，「合法」是 `ValidDecomp`。`local_canonical_restart_cuts_iff` 带前提 `DepthShiftRank r restart k`。`DepthShiftAgreement` 只有定义，本 PR 没有定理用到它。
- `FractalBasics.lean`：延迟 1 的各条读数按合并下标（合并 K 线历史）或按中心合并项、右根的原始来源末端（原始 K 线历史）定位；合并 K 线历史是任意列表，不要求是规范化输出。`fm31_raw_output_unbounded` 的读数是按输出下标读完整分型对象，带前提 `[Nontrivial P]`。
- `ForceSpecBasics.lean`：`scheduledSpeed_*` 三条以外给的固定时刻表为前提，不涉及换价后重新分段；`price_shift_nonrest`、`price_posAffine_nonrest` 带前提 `e ≠ .fromRest`；从静止起算的各格反例在见证文件里。六条 `*_strictMono`、`*_mapEmb` 说的是固定结构上的读数，不涉及换价后重新分解。

## 来源

- 陈述起草、反例先行、复核合稿都是 Mac 上的子工位，报告在分支 `wip/fm-pre-research-mirror` 的 `pre-research/` 下：#2649 起草 `fm-pre-w4-draft-fm21/`（提交 `7a2ca5eed44e6b3be9a584812fb63d17e4e40208`）、反例先行 `fm-pre-w4-cex-fm21/`（提交 `9d2d8234ae176e61c8d47e4b4e1c7046bd396276`）、复核合稿 `fm-pre-w4-rev-fm21/`（提交 `c69e680065c55a116f3f97ed5a60385d985c9ee8`）；#2650 起草 `fm-pre-w4-draft-fm31/`（提交 `eda66454eb932fe6ed9e2b5459d24a81dff2e096`）、反例先行 `fm-pre-w4-cex-fm31/`（提交 `0f65d47beb24a29c94b6572ceaf0df3d89427613`）、复核合稿 `fm-pre-w4-rev-fm31/`（提交 `7773535cbc5ab9a2fbb5e06e478bce390f8918b8`）；#2651 起草 `fm-pre-w4-draft-fm40c/`（提交 `18942645bada1c297d120294480edc2b2f04853b`）、反例先行 `fm-pre-w4-cex-fm40c/`（提交 `3f519020ee2733c248684114c9a848cc33a12eef`）。
- 证明由 Mac 上的证明工位写出（请求的模型是 `gemini-4-neon`，`thought_level` 取 `high`；提供方回报实际运行的是 `gemini-4-neon-high`）。分支头：`proof/fm-w4-fm21` 为 `6ab9a63baeaefb14eb906e08dd6bd6d98b8c53fd`，`proof/fm-w4-fm31` 为 `c17f1d275d11d0b90abeb2df2aa7538770f9dfef`，`proof/fm-w4-fm40c` 为 `22a039becba402843be6024780800b88de194b3d`。`ChanTest` 文件的证明体出自起草、反例先行与合稿工位，随冻结件入库。
- 各票的阶梯读数与证明后审计记在票上：https://github.com/Newchanlun/NewChanlun/issues/2649#issuecomment-7514123061 、https://github.com/Newchanlun/NewChanlun/issues/2650#issuecomment-7513976030 、https://github.com/Newchanlun/NewChanlun/issues/2651#issuecomment-7513601846 。

## 本 PR 的文件与证明分支上的文件的差别

主控（Claude Fable 5.2）在开 PR 前对三票各派了一轮文字预审，报告在分支 `wip/fm-pre-research-mirror` 的 `pre-research/` 下：`fm-pre-w4-text-fm21/`（提交 `e2d4d8bea68a0b103585cbda89019c99a5384496`，`gemini-4-neon`）、`fm-pre-w4-text-fm31/`（提交 `fa385702cfe216217c79cb9ae7a6ae0297555b23`，`gpt-6.2-sol`）、`fm-pre-w4-text-fm40c/`（提交 `00096763b34a697b304341d32ce9214613a82be3`，`gpt-6.2-sol`）。照它们给的替换句改了文档串：`LevelTowerBasics.lean` 10 处，`LevelTowerWitnesses.lean` 10 处，`FractalBasics.lean` 29 处，`FractalBasicsWitnesses.lean` 12 处，`ForceSpecBasics.lean` 14 处，`ForceSpecWitnesses.lean` 37 处，`ForceSpecOnlineWitness.lean` 5 处。`LevelTowerBasics.lean` 的模块说明没有照预审给的替换段落改，由主控改成只列主题的两句。

前六个文件去掉文档串与模块说明之后，与各自证明分支头上的文件逐字相同；定理陈述与证明不动。文字预审核的是替换前的文件，替换后的文档串没有经第二人核过。

`ForceSpecOnlineWitness.lean` 不在任何证明分支上：它是 #2651 的反例先行工位（`gpt-6.2-sol`）写的闭见证，冻结件是草稿体例，主控改成 `module` 体例、换了命名空间（`ChanTest.ForceSpecOnlineWitness`）并加了文档串，声明的陈述与证明体未改。

`ChanTest` 文件与各自冻结件相比，除文档串外：`FractalBasicsWitnesses.lean` 第 3 行从 `public import Fm31Stmts` 改为 `public import Chan.Proofs.FractalBasics`；`ForceSpecWitnesses.lean` 第 3 行从 `public import Fm40cStmts` 改为 `public import Chan.Proofs.ForceSpecBasics`；`LevelTowerWitnesses.lean` 的文件头改成 `module` 体例，`firstFlag` 与 `restartFirstEnds` 两个定义由 `private def` 改为 `@[expose] public def`（它们出现在公开定理的类型里），定义体未改。三个 `Chan/Proofs/` 文件保留冻结的公开陈述与辅助定义，另有证明实现所需的私有声明、导入或节结构调整；`LevelTowerBasics.lean` 的冻结件是草稿体例，文件头改成了 `module` 体例。

## 已做的检查

主控（Claude Fable 5.2）在本机（Lean 4.36.0，本机副本里本 PR 的七个文件与头提交上的 blob 相同）做的：

- 七个模块一起 `lake build --wfail`，退出 0。
- 签名比对脚本逐条比较三个 `Chan/Proofs/` 文件与各自冻结件的 `theorem` 签名和 `def` 全文（按空白规范化，不比注释）：声明零差异，没有冻结件以外的公开声明。
- 104 条公开定理逐条 `#print axioms`：只出现 `propext`、`Quot.sound`、`Classical.choice`。
- 七个文件里检索不到 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`、`#eval`、`set_option`，没有整包 `import Mathlib`。

没做的：主控没有在本机跑全包构建与七步闸门，以托管 CI 的 `formal-math-pr` 为准。

🤖 Generated with [Claude Code](https://claude.com/claude-code)

