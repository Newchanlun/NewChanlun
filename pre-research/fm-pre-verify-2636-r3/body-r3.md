Refs #2626、#2627、#2628（map #2293 的 W4 审计线，清单 B 的 B-1 至 B-14）。三张票的见证草稿合成一张 `audit` 角色的 PR 送核验。本 PR 不关票，不改台账：`formalization.yaml` 的 `audit_status` 由之后的 `decl` 收尾 PR 更新。

## 内容

`git diff --numstat 37cb70ab3d02c490e6c244e5d694de530c5bad6b 8c2aa9ef804b29e2f3faebb4b04f3bb21a6cff8c` 是 19 个新增文件，共 1360 行，没有删除行。全部落在 `formal_math/Chan/Audit/Math/`、`formal_math/Chan/Audit/Separation/`、`formal_math/Chan/Audit/Cases/`；`Chan/Audit/Cases/` 是这个目录第一次有文件。不改已有文件，不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`、`Chan/Audit/Literal/`、声明锁与台账。

行首为 `theorem` 的声明共 50 条（#2626 的 7 个文件 11 条，#2627 的 5 个文件 20 条，#2628 的 7 个文件 19 条）。19 个文件里没有 `sorry`，没有 `set_option`。

| 文件（`formal_math/Chan/Audit/` 下） | 行数 | `theorem` | 票与组 |
|---|---:|---:|---|
| `Separation/Fm80LevelRules.lean` | 45 | 2 | #2626，B-1 |
| `Math/Fm80LevelLiteral.lean` | 25 | 2 | #2626，B-1 |
| `Separation/Fm80Decomp.lean` | 76 | 1 | #2626，B-4 |
| `Separation/Fm80Base.lean` | 39 | 1 | #2626，B-5 |
| `Separation/Fm80Centers.lean` | 65 | 2 | #2626，附录 1、2 |
| `Separation/Fm80UpperScan.lean` | 64 | 1 | #2626，附录 3 |
| `Math/Fm80FixedExpansion.lean` | 73 | 2 | #2626，附录 4 |
| `Math/SegmentBoundaryRefutation.lean` | 67 | 2 | #2627，B-6 |
| `Separation/SegmentRuleSeparation.lean` | 125 | 7 | #2627，B-6 与附录 |
| `Separation/PenRuleSeparation.lean` | 79 | 6 | #2627，B-7 |
| `Math/PrecisionRefutation.lean` | 72 | 4 | #2627，B-8 |
| `Cases/SegmentStandardizationCase.lean` | 30 | 1 | #2627，B-9 |
| `Separation/Fm82SecondBuy.lean` | 159 | 2 | #2628，B-10 |
| `Separation/Fm82ThirdPoints.lean` | 144 | 6 | #2628，B-11 |
| `Math/Fm82ThirdPointRefutation.lean` | 28 | 1 | #2628，B-11 |
| `Cases/Fm82Lesson54.lean` | 50 | 2 | #2628，B-11 |
| `Separation/Fm82WeakSafety.lean` | 77 | 3 | #2628，B-12 |
| `Separation/Fm82Oscillation.lean` | 67 | 1 | #2628，B-13 |
| `Cases/Fm82BottomThirdSell.lean` | 75 | 4 | #2628，B-14 |

各票评论里有逐组结论，这里不重述：#2626 见 https://github.com/Newchanlun/NewChanlun/issues/2626#issuecomment-7503367040 ，#2627 见 https://github.com/Newchanlun/NewChanlun/issues/2627#issuecomment-7503443681 。#2628 见 https://github.com/Newchanlun/NewChanlun/issues/2628#issuecomment-7503798659 。

## 这些见证没有说的事

下面是草稿阶段非作者核验给出的范围限定，读结论时要一并带上：

- `Fm80Decomp.lean`（B-4）：两座塔用的是三段成核对照档（`timing := .seeded`），不是默认档。构造例不顶替第 54 课同图双分解复算。判例库已有 026 至 028 的作者陈述、符号等式、两种分解及其对 g7 的不同判断；缺的是独立按原图重算的完整端点和末段内部走势，故这项仍未决。
- `Fm80Base.lean`（B-5）：证的是主干四个基底适配器在同源成交上首核两两不同，不等同于原文字面谓词；其中线段基底一侧的输出是空表。
- `Fm80Centers.lean`（附录 2）：两种筛法选出的 Z 段集合不同，但该样本上两者的区间凸包相同。
- `Fm80UpperScan.lean`、`Fm80FixedExpansion.lean`：用到的塔有的合法而不是局部规范。
- B-4 两座塔的切点由手工给定，塔顶账通过 `certifyTop` 认证；拆分塔合法但非局部规范，合并塔局部规范。附录 2 用含跳空的手构交替段表及给定切点建塔。附录 3 用构造的底层块和切点，塔合法但非局部规范；附录 4 的九段三分塔与七段整块塔也按给定切点建成，前者非局部规范，后者局部规范。
- `SegmentRuleSeparation.lean` 的 `plan_p1_1_containment_direction`：底层 5 笔列首笔向下，本身不是合法向上线段，文档串已声明不把它当已确认线段。`w9_start_changes_open_cut` 只在长度 6 的笔列上展示。
- `PrecisionRefutation.lean` 的 `precision_changes_pen_on_synthetic_quotes`：是合成行情上的成笔级分离，不是历史中枢回放。历史 0.08 点判例 `FM60A-031` 缺有来源的分钟行情，本 PR 不涉及。
- `SegmentStandardizationCase.lean`：判例的第二段是开放段。
- #2628 的 5 个文件（`Fm82ThirdPoints.lean`、`Fm82Lesson54.lean`、`Fm82SecondBuy.lean`、`Fm82WeakSafety.lean`、`Fm82BottomThirdSell.lean`）：这五个文件使用手构分解，账本义务由内核检查。ThirdPoints 和 Lesson54 同时用深度 1 的正式信号账、深度 0 的类三点账；SecondBuy 和 WeakSafety 使用 SecondBuy 定义的局部规则 sampleRule。BottomThirdSell 的两账同段表、同为深度 1，但旧视角用 noCapRule、切点 [0]、起点 0，新视角用 sampleRule、切点 [0,8]、起点 8。
- `Fm82WeakSafety.lean`：一买与成枢在同一路径的长度 9、12 两个前缀上核对；在指定的恒价 11 延续上，另证所有未来时刻都不严格获利。没有构造对任意路径取分解的 StageReader，也没有证明 WeakSafetySpec。
- B-11 的首选不顶替例用了末两段同向的段表；固定首对反例方向交替但不共端；第 54 课例只复现价序。B-12 的买点前后连续两段向下。B-13 则是手选切点并证为规范的塔：深度 1 分解由塔提取，登记哪个枢由手构账本给出并校验，不是由规范性唯一决定。
- B-10 的旧字面陈述 `Chan.Audit.Literal.b10_v1AndV4Separated` 要一个均线语境的布尔字段 `isFemaleFirstKiss`，主干没有从段表读它的接口。本 PR 给的是结构上的版本一与版本四分离（`Fm82SecondBuy.lean`），没有证那条字面陈述；它怎么处置留给 `decl`。
- B-6 的历史逆势跳空一条缺两种读法的共同输入定义，本 PR 不涉及。

## 草稿的来源与返修

起草都是 Mac 上的见证起草工位（请求的模型是 `gpt-6.2-sol`，`reasoningEffort` 取 `high`），草稿在分支 `wip/fm-pre-research-mirror`：

| 票 | 草稿提交与目录 | 草稿阶段的非作者核验（`gemini-4-neon`，提供方回报实际运行 `gemini-4-neon-high`） |
|---|---|---|
| #2626 | `d9fc2f635cec070c26258716b18c7093a7df091f`，`pre-research/fm-pre-w4-audit-draft-fm80/draft/` | `PASS+NOTES`，报告在提交 `b125fad9d82f44b1ef75c086fc9b718640ddc341` 的 `pre-research/fm-pre-w4-audit-verify-fm80/REPORT.md` |
| #2627 | `779ee5c3261570cc1d1286224e1334973bbbb214`，`pre-research/fm-pre-w4-audit-draft-fm81/draft/` | `BLOCK`，报告在提交 `f75dc79b7036840d76ad092742bf014e775ea65a` 的 `pre-research/fm-pre-w4-audit-verify-fm81/REPORT.md` |
| #2628 | `f166def29868cd2c2c5ff03d04868f6b3bfb1ec8`，`pre-research/fm-pre-w4-audit-draft-fm82/draft/` | `BLOCK`，报告在提交 `c16c5d9a2cd661aeec3c69fe44473f65f0206f37` 的 `pre-research/fm-pre-w4-audit-verify-fm82/REPORT.md` |

两个 `BLOCK` 的阻塞项都只有一类：文件里有局部 `set_option`（#2627 三个文件共 18 行 `set_option maxRecDepth … in` 与 `set_option maxHeartbeats … in`；#2628 的 `Fm82Oscillation.lean` 一行 `set_option maxRecDepth 32768`）。两份核验报告的其余四条清单（定理说明的是否就是所称的事、输入是否由主干定义算出、引文、模块分层）都通过，并各自实测过删掉这些行后能零警告编过。

主控（Claude Fable 5.2）的返修只是删掉这 19 行：`SegmentBoundaryRefutation.lean`、`SegmentRuleSeparation.lean`、`SegmentStandardizationCase.lean`、`Fm82Oscillation.lean` 四个文件与草稿的差别只有被删的行；其余 15 个文件与草稿逐字节相同。草稿阶段的核验绑定的是返修前的文件，不能当作本 PR 头提交上的核验。

## 已做的检查

主控在本机（Lean 4.36.0，主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 的 `formal_math/` 副本加这 19 个文件）做的：

- 19 个模块一起 `lake build --wfail`，退出 0。
- 50 条定理逐条 `#print axioms`：只出现 `propext`、`Quot.sound`、`Classical.choice`。
- 19 个文件里检索不到 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`、`#eval`、`set_option`，没有整包 `import Mathlib`。

没做的：主控没有跑全包构建与七步闸门，也没有自己逐条核对每条定理说明的是否就是所称的分离，这一项依靠的是上表的草稿阶段核验与接下来的正式独审。合并头上的闸门以托管 CI 的 `formal-math-pr` 为准。

## 留给核验的事

- 正式的非作者独立核验尚未做。托管 `ci-ok`、`DevSkim`、`formal-math-pr` 跑完后派出，结论须绑定 `head_sha`、`base_sha`、`base_branch` 与 `git patch-id --stable`。当前 `git diff 37cb70ab3d02c490e6c244e5d694de530c5bad6b 8c2aa9ef804b29e2f3faebb4b04f3bb21a6cff8c | git patch-id --stable` 为 `1f48f591f42de8588901ae0fa0f164028274d027`。
- 请核对上面「没有说的事」里每条限定在对应文件的文档串里是否如实写着，缺的列出来。

## 追平记录

开 PR 时主干已前进到 `d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d`（PR #2632，只改 `rust/` 与 `.github/prod-banned-literals.txt`，不碰 `formal_math/`），第一次 `formal-math-pr` 在预检处以 `NOT_ANCESTOR` 退出。主控用一个合并提交把分支追平：

- 头由 `8c2aa9ef804b29e2f3faebb4b04f3bb21a6cff8c` 变为 `3d41ce2a727127a7068b85c2ec1b55c929cd5c78`，基线由 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 变为 `d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d`。
- `git diff --raw -z --no-renames --no-abbrev 37cb70ab3d02c490e6c244e5d694de530c5bad6b 8c2aa9ef804b29e2f3faebb4b04f3bb21a6cff8c` 与 `git diff --raw -z --no-renames --no-abbrev d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d 3d41ce2a727127a7068b85c2ec1b55c929cd5c78` 逐字节相同；两个头上 `formal_math` 的树对象相同。
- `git diff d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d 3d41ce2a727127a7068b85c2ec1b55c929cd5c78 | git patch-id --stable` 仍为 `1f48f591f42de8588901ae0fa0f164028274d027`。
- 新头上托管检查：`formal-math-pr` 七步全绿（第 1 步 `role=audit`，第 7 步 3664 条锁行），`ci-ok` 与 `DevSkim` 通过。

上文各节里出现的头 `8c2aa9ef804b29e2f3faebb4b04f3bb21a6cff8c` 与基线 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 是追平前的那一组；核验绑定以本节的新头与新基线为准。

## 第一轮独审与返修

第一轮非作者独立核验（`gpt-6.2-astra`）绑定头 `3d41ce2a727127a7068b85c2ec1b55c929cd5c78`，结论 `BLOCK`，记录在 https://github.com/Newchanlun/NewChanlun/pull/2636#issuecomment-7504863176 。七步闸门全绿，50 条定理逐条核过都证明了各自所称的具体结论；阻断在两项：四处源码文档串与实现或行情读数不符，PR 正文五处写错或漏写了见证的深度、规则、手构范围与量化范围。主控照评论给的替换句与补句改：

- 源码：提交 `5fcbf7e0f791338c39fb43daa7b1d026b3334321` 改 `SegmentStandardizationCase.lean`、`SegmentBoundaryRefutation.lean`、`Fm80UpperScan.lean`、`Fm82SecondBuy.lean` 各一处文档串，共 4 行新增、5 行删除，定理陈述与证明不动。`SegmentBoundaryRefutation.lean` 因此由 67 行变为 66 行，19 个文件合计由 1360 行变为 1359 行；上文「内容」一节的表与「草稿的来源与返修」一节写的是返修前的数字。与三份草稿相比，`SegmentStandardizationCase.lean` 和 `SegmentBoundaryRefutation.lean` 各删了 2 行 `set_option`，并各改一处文档串；`Fm80UpperScan.lean` 和 `Fm82SecondBuy.lean` 只改了文档串；`SegmentRuleSeparation.lean` 和 `Fm82Oscillation.lean` 分别只删了 14 行和 1 行 `set_option`。其余 13 个文件与草稿逐字节相同。
- 正文：「这些见证没有说的事」一节按第一轮评论第 5、7、8 条各替换一处，按第 6、9 条各补写一处。
- 评论里对主控提的差额一问的答复：闸门第 7 步的 172 个模块是绑定基线的 153 个加本 PR 的 19 个；161 是另一张 PR（#2635）在同一基线上加 8 个模块的读数，不是基线。没有文件漏审。
- 新头 `5fcbf7e0f791338c39fb43daa7b1d026b3334321`，基线仍是 `d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d`，`git diff d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d 5fcbf7e0f791338c39fb43daa7b1d026b3334321 | git patch-id --stable` 为 `c1a62dbd8ad05348e9dd7ea086e6016152114eee`。主控在本机对改过的四个模块及三个导入方 `Fm82WeakSafety`、`Fm82BottomThirdSell`、`SegmentRuleSeparation` 运行 `lake build --wfail`，退出码为 0。另一个直接导入方 `Fm82Oscillation` 不在这次本机构建的目标或导入闭包内；本轮托管闸门已覆盖该模块。

## 第二次追平

返修期间主干前进到 `6ee0c9cdf6ba31283d94883f2830aa833cde8109`（PR #2638，新增 `formal_lab/` 并改 `.github/devskim-reviewed-1488.json`，不碰 `formal_math/`），返修头 `5fcbf7e0f791338c39fb43daa7b1d026b3334321` 上的 `formal-math-pr` 在预检处以 `NOT_ANCESTOR` 退出。主控再用一个合并提交追平：新头 `dc50ea726ed52eeab5741b63b15dc9564ddc0634`，基线 `6ee0c9cdf6ba31283d94883f2830aa833cde8109`；`git diff --raw -z --no-renames --no-abbrev` 在（`d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d`，`5fcbf7e0f791338c39fb43daa7b1d026b3334321`）与（`6ee0c9cdf6ba31283d94883f2830aa833cde8109`，`dc50ea726ed52eeab5741b63b15dc9564ddc0634`）两组上逐字节相同；`git diff 6ee0c9cdf6ba31283d94883f2830aa833cde8109 dc50ea726ed52eeab5741b63b15dc9564ddc0634 | git patch-id --stable` 仍为 `c1a62dbd8ad05348e9dd7ea086e6016152114eee`。第二轮核验绑定这个头与这个基线。

## 第二轮独审与正文订正

第二轮非作者独立核验（`gpt-6.2-astra`，窄核验）绑定头 `dc50ea726ed52eeab5741b63b15dc9564ddc0634`、基线 `6ee0c9cdf6ba31283d94883f2830aa833cde8109`，结论 `BLOCK`，记录在 https://github.com/Newchanlun/NewChanlun/pull/2636#issuecomment-7505753755 。它确认第一轮要求的四处源码替换与五处正文修改都已落实，四句源码说明经内核实算核符，定理陈述与证明未动，七步闸门全绿；阻断只有「第一轮独审与返修」一节里主控新写的三句与实际不符（与草稿逐字节相同的文件数写成 15 而实为 13；五处正文修改写成两替三补而实为三替两补；本机返修构建的范围漏说了一个没编到的导入方）。主控已照评论给的三句替换改了正文。这次只改正文，头提交、基线与 `patch-id` 都没有变。

🤖 Generated with [Claude Code](https://claude.com/claude-code)

