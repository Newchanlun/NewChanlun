Refs #2629、#2630、#2631（map #2293 的 W4 审计线，清单 B 的 B-15 至 B-46）。三张票的见证草稿合成一张 `audit` 角色的 PR 送核验。本 PR 不关票，不改台账：`formalization.yaml` 的 `audit_status` 由之后的 `decl` 收尾 PR 更新。审计线前三票（B-1 至 B-14）在 PR #2636。

## 内容

`git diff --numstat d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d e0b11622d5113a07ed7ac698a15b4511e9d2dd8d` 是 15 个新增文件，共 2522 行，没有删除行。全部落在 `formal_math/Chan/Audit/Math/`、`formal_math/Chan/Audit/Separation/`、`formal_math/Chan/Audit/Cases/`。不改已有文件，不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`、`Chan/Audit/Literal/`、声明锁与台账。

行首为 `theorem` 的声明共 49 条（#2629 的 7 个文件 19 条，#2630 的 7 个文件 24 条，#2631 的 1 个文件 6 条）。另有行首为 `abbrev` 的声明 3 个（`Fm83Return.lean` 2 个，`Fm84Pending.lean` 1 个）与 `private theorem` 15 条（`Fm83Return.lean` 2 条，`Fm84B37.lean` 1 条，`Fm84M14.lean` 12 条）。15 个文件里没有 `sorry`，没有 `set_option`。

| 文件（`formal_math/Chan/Audit/` 下） | 行数 | `theorem` | 票与组 |
|---|---:|---:|---|
| `Separation/Fm83Consol.lean` | 175 | 5 | #2629，B-15、B-16、B-17 |
| `Math/Fm83Return.lean` | 281 | 1 | #2629，B-17 |
| `Separation/Fm83Windows.lean` | 356 | 3 | #2629，B-18、B-19 |
| `Separation/Fm83Turn.lean` | 530 | 6 | #2629，B-18、B-21 |
| `Separation/Fm83Nest.lean` | 190 | 1 | #2629，B-20 |
| `Math/Fm83NestLiteral.lean` | 223 | 2 | #2629，B-20 |
| `Separation/Fm83TrendKind.lean` | 50 | 1 | #2629，B-22 |
| `Math/Fm84EmptyTower.lean` | 45 | 3 | #2630，B-24、B-32 |
| `Separation/Fm84TiedCuts.lean` | 72 | 3 | #2630，B-24 |
| `Math/Fm84M14.lean` | 220 | 3 | #2630，B-25 |
| `Separation/Fm84BasesAndRules.lean` | 56 | 3 | #2630，B-26、B-29、B-32 |
| `Separation/Fm84Pending.lean` | 61 | 3 | #2630，B-28 |
| `Math/Fm84B31.lean` | 64 | 3 | #2630，B-31 |
| `Math/Fm84B37.lean` | 92 | 6 | #2630，B-37 |
| `Cases/Fm85AuthorCases.lean` | 107 | 6 | #2631，B-41 |

各票评论里有逐组结论，这里不重述：#2629 见 https://github.com/Newchanlun/NewChanlun/issues/2629#issuecomment-7504078073 ，#2630 见 https://github.com/Newchanlun/NewChanlun/issues/2630#issuecomment-7504006801 。#2631 见 https://github.com/Newchanlun/NewChanlun/issues/2631#issuecomment-7504312631 。

## 这些见证没有说的事

下面是草稿阶段非作者核验给出的范围限定与留空项，读结论时要一并带上：

- B-17 留空。`Fm83Return.lean` 归档的是趋势背驰后始终不越沿的反模型，`Fm83Consol.lean` 的 `b17_crossingNeedNotTouch` 分离的是越沿与落核；两者都没有直接对照原文早期的强保证与晚期的回拉保证。
- B-22 留空。`Fm83TrendKind.lean` 只分离了不读力度的形成前景 `TrendFormingProspect` 与完成分类 `classifyTrend`，没有证成字面层的「非背驰类向上」。
- B-20 两种读法各有证书，没有选定其一：`Fm83Nest.lean` 分离主档 `NestedDivChain` 与严格档 `StrictNestedDivChain`；`Fm83NestLiteral.lean` 否证全称命题 `b20_everyValidNestChainHasAllSameLevelDivProposal`，它不否定另有逐层背驰的候选链，本 PR 也没有给正向的存在见证。
- B-18 的结论限现行分类器；B-21 的三例限合法构造帧，同源规范两层塔上没有另核。
- B-15、B-16 和 B-17 的跳核例共用手构单枢帧。B-16 对照的是在线信号与后验确认，未另算字面记录的后继是否转折。B-17 的趋势反模型有手构分解、读层器和只认指定前缀的分析器。B-18 两个正标签来自不同构造行情；三标签全假的例子在延拓账上定位转折。B-19 的两个完成块使用同一段表和切点，但手选不同首枢覆盖，两条切点行均不满足局部定尾。B-20 主档例手给层 2 和层 0 的帧；全称反例手给层 2、1、0 的帧并从行情求背驰与转折，不是从一座规范塔逐层抽取。B-21 手给前缀及延拓帧，W2 与 W3 的行情相同，低层前缀的开段状态不同。B-22 的两个完成块也是手选的。上述帧的类型核验账本与已列段的源坐标；它不保证规则满足全称接口律。`Fm83Consol.witnessRule`（含 W16）和 `Fm83Nest.rule` 实际不满足该律。
- `Fm84B31.lean`（B-31）：没有对台账里那条以自由布尔记录陈述的字面命题 `b31_localPairwiseArgumentUnforced` 交卷，给的是由同源行情经主干定义算出的局部几何反模型；文件里的回核谓词 `returned` 是模块内定义的，没有对接主干的 `DivCrossedCore`、`DivTouchedCore`。
- `Fm84B37.lean`（B-37）：机检的是字面窗口与无升级边界模型。「同级震荡未升级且实际终结时次级震荡中点越界」一层没有做，主干没有同级监控对象与实际终结次级震荡的读取器。
- `Fm84M14.lean`（B-25）：否证的是项目的逐点同号加强命题 `m14_pointwiseSignEquivStrengthenedProposal`，对全部满足其前件的参数；不涉及均线交易法的经验效果。
- `Fm84TiedCuts.lean`：用的是忽略历史参数的常值抽取器与手构规则 `tieRule`，规则与塔的合法性在文件里证了。`Fm84Pending.lean` 的 `exactExtensionImage` 是 `abbrev`，不是定理。
- B-24 的空塔是显式零行构造：总合法，局部规范当且仅当底层起点 0 没有候选。平局例手给切点 [[0,3]]，塔合法但不局部规范，尾 3、4 并列。B-26 手取线段基底空塔，并给分型基底一行 [0,9]；B-28 对向上延拓手给一行 [0,3,6,9]。后三座塔均已检查合法且局部规范，切点不是由分解算法输出的。
- `Fm85AuthorCases.lean`（B-41）：只重算了 `FM60A-026` 由正文可构造的局部折线，以及 `FM60A-031`、`FM60A-043` 各一处接口检查；026 保留 18.5 元起点和原文触边、不触核关系，其余分值及未定的端点次序由见证补全；两个三卖窗口均延至离开段，再读紧随的回试。031 保留 5386.39、5386.47，按前一个数是低点的条件构造两翼与高价；043 取 6124 起点及四段框架，其余价位是方向探针。它们都不是历史行情。其余部分未作原例回放：027、028 已有符号分解和对 g7 的作者陈述，未重建末段内部；真实交易日的图、分钟行情或 MACD 输入也不能由陈述还原。`case026_as6_geometry_yes_formal_no` 的直接对象是 `Center.thirdSellAt`，没有调用更高层的 `Signal.isThirdSell`。`case043_as5_both_orientations_seed` 是对成核接口的检查，不是历史行情重放。文件里手构的段列没有附带 `AltSeq`、`Zigzag` 合法性证明（草稿阶段核验方另行实测过它们合法）。
- B-27、B-30、B-33、B-34、B-35、B-39、B-40、B-43 至 B-46 判为性质上不适用，本 PR 没有对应文件。

## 草稿的来源与返修

起草都是 Mac 上的见证起草工位（请求的模型是 `gpt-6.2-sol`，`reasoningEffort` 取 `high`），草稿在分支 `wip/fm-pre-research-mirror`：

| 票 | 草稿提交与目录 | 草稿阶段的非作者核验（`gemini-4-neon`，提供方回报实际运行 `gemini-4-neon-high`） |
|---|---|---|
| #2629 | `ca37593bd1d3633a744fb38c7d7f611dbc8131b8`，`pre-research/fm-pre-w4-audit-draft-fm83/draft/` | `BLOCK`，报告在提交 `6bb2bb60626811f8c15a4ab345afd9743ee1f434` 的 `pre-research/fm-pre-w4-audit-verify-fm83/REPORT.md` |
| #2630 | `c16c5d9a2cd661aeec3c69fe44473f65f0206f37`，`pre-research/fm-pre-w4-audit-draft-fm84/draft/` | `PASS+NOTES`，报告在提交 `61d1ce7b8ab9fc525f74a17bddc8de52b3219fae` 的 `pre-research/fm-pre-w4-audit-verify-fm84/REPORT.md` |
| #2631 | `687e41e240c66c46b5c24e1af9b5a5cf4a26873c`，`pre-research/fm-pre-w4-audit-draft-fm85/draft/` | `PASS+NOTES`，报告在提交 `6ec13984ab77982801fb7c89014b05716ff4db75` 的 `pre-research/fm-pre-w4-audit-verify-fm85/REPORT.md` |

#2629 的 `BLOCK` 阻塞项都在核验清单第 1 条：5 个文件共 10 行局部 `set_option`，以及 `Fm83NestLiteral.lean` 里绑定了没用到的 `hk`（带 `--wfail` 编不过）。其余四条清单通过。

主控（Claude Fable 5.2）对 #2629 的返修：删掉这 10 行；把 `else if hk : k = 0` 改成 `else if k = 0`；按核验的 `NOTES` 改文档串，`Fm83Return.lean` 里 9 处把本文件的声明写成 `ChanTest.DynamicsCrossingWitnesses.*` 的前缀去掉、两处「见证 2」旧编号去掉，`Fm83Nest.lean` 的「保留原名」改成写出主干回归名。定理陈述与证明没有别的改动。`Fm83TrendKind.lean` 与 #2630、#2631 的 8 个文件同草稿逐字节相同。核验指出的未使用 Mathlib 导入（`Fm83Return.lean`、`Fm83TrendKind.lean`）没有动。草稿阶段的核验绑定的是返修前的文件，不能当作本 PR 头提交上的核验。

## 已做的检查

主控在本机（Lean 4.36.0，`formal_math/` 副本取自主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`；主干到 `d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d` 之间 `formal_math/` 没有变化）做的：

- 15 个模块一起 `lake build --wfail`，退出 0。
- 49 条定理逐条 `#print axioms`：47 条只出现 `propext`、`Quot.sound`、`Classical.choice`，2 条不依赖公理。
- 15 个文件里检索不到 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`、`#eval`、`set_option`，没有整包 `import Mathlib`。
- `Fm83Nest.lean` 文档串里新写的主干回归名 `ChanTest.Closeout2322Regressions.Paper.w17a_rejects_unobserved_lower_span` 用 `#check` 核过存在。

没做的：主控没有跑全包构建与七步闸门，也没有自己逐条核对每条定理说明的是否就是所称的分离，这一项依靠的是上表的草稿阶段核验与接下来的正式独审。闸门以托管 CI 的 `formal-math-pr` 为准。

## 留给核验的事

- 正式的非作者独立核验尚未做。托管 `ci-ok`、`DevSkim`、`formal-math-pr` 跑完后派出，结论须绑定 `head_sha`、`base_sha`、`base_branch` 与 `git patch-id --stable`。当前 `git diff d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d e0b11622d5113a07ed7ac698a15b4511e9d2dd8d | git patch-id --stable` 为 `9f5a8e59a80671f11395d0434eb46be3bcb40d0d`。
- 请核对主控改过的文档串（`Fm83Return.lean`、`Fm83Nest.lean`）与对应声明是否相符，以及上面「没有说的事」里每条限定在对应文件的文档串里是否如实写着，缺的列出来。

## 第一轮独审与返修

第一轮非作者独立核验（`gpt-6.2-astra`）绑定头 `e0b11622d5113a07ed7ac698a15b4511e9d2dd8d`、基线 `d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d`，结论 `BLOCK`，记录在 https://github.com/Newchanlun/NewChanlun/pull/2637#issuecomment-7505231173 。七步闸门全绿，15 个模块独立构建通过，49 条公开定理的陈述、输入与公理逐条核过，没有要改定理陈述或证明的阻断；B-20 两份证书各自成立，B-17、B-22、B-37 如正文所写没有完成整组目标。阻断在两项：七处源码文档串与实现或行情读数不符，PR 正文四处漏写或写错。主控照评论给的替换句与补句改：

- 源码：提交 `c254192782643cdd938e23afc22132d9a442b33b` 改 5 个文件共 7 处（`Fm83Turn.lean` 两处，`Fm83Windows.lean` 模块文档一处，`Fm83Return.lean` 两处，`Fm84B31.lean` 一处，`Fm85AuthorCases.lean` 模块文档一处），8 行新增、9 行删除，只动文档，定理陈述与证明不动。`Fm83Turn.lean` 因此由 530 行变为 529 行，15 个文件合计由 2522 行变为 2521 行；上文「内容」一节的表与「草稿的来源与返修」一节写的是返修前的数字。`Fm84B31.lean` 与 `Fm85AuthorCases.lean` 因此不再与草稿逐字节相同，各自的差别只有这一处文档。现在与草稿逐字节相同的是 7 个文件：`Fm83TrendKind.lean` 与 #2630 除 `Fm84B31.lean` 以外的 6 个。
- 正文：按评论第 8 条在文件表补了 B-32；「这些见证没有说的事」一节按第 9、10 条各补写一处，按第 11 条替换一处。
- 返修后主控在本机对本 PR 的 15 个模块一起运行 `lake build --wfail`，退出码为 0（本机的 15 个文件与头提交上的 blob 逐个核对相同）。

## 追平记录

第一轮独审发评前，主干已前进到 `6ee0c9cdf6ba31283d94883f2830aa833cde8109`（PR #2638，新增 `formal_lab/` 并改 `.github/devskim-reviewed-1488.json`，不碰 `formal_math/`）。主控用一个合并提交追平：新头 `05352f98e8ecba6f5c013ce3e626a69a597daea4`，基线 `6ee0c9cdf6ba31283d94883f2830aa833cde8109`；`git diff --numstat` 是 15 个新增文件 2521 行、没有删除行；`git diff 6ee0c9cdf6ba31283d94883f2830aa833cde8109 05352f98e8ecba6f5c013ce3e626a69a597daea4 | git patch-id --stable` 为 `2bbc9afae24d17fbce41234fae58a4bacefef619`。第二轮核验绑定这个头与这个基线。

🤖 Generated with [Claude Code](https://claude.com/claude-code)

