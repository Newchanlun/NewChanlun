**结论：BLOCK。** 第二轮仅阻断第 5、6 项，共三句 PR 正文。第一轮要求的十一处源码和七处正文均已替换。新头七步闸门全绿，不需要改 Lean 文件。

非作者核验者：`gpt-6.2-astra`，`xhigh`；角色 `proof`，分支 `proof/fm-w4-batch1`。

```text
head_sha    9b1e4a171d8c430438e5b320117855f481cb56a3
base_sha    6ee0c9cdf6ba31283d94883f2830aa833cde8109
base_branch main
patch-id    1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11
```

### 三句阻断及逐句替换

**正文第 65 行，第 6 项。** 冻结件与第一轮文件的 blob 都是 `1d5a21c49a5bdeeff7c7561bdd5e486cd73e9950`；本轮是 `4e396d7eb768de241c52ee9b92d131059e9bd4d6`。逐行比较只有 71、163、195 行不同。第 102 行给「已做的检查」中的旧说法补了时间限定，第 65 行在「证明的作者与阶梯读数」中，仍把整份文件写成逐字节相同。

原句：`StructImpulseWitnesses.lean` 与冻结件逐字节相同，它的证明体不是证明工位写的（见上）。

替换：返修前，`StructImpulseWitnesses.lean` 与冻结件逐字节相同；当前头只替换了三行注释，证明体仍与冻结件相同，不是证明工位写的。

**正文第 100 行，第 5 项。** 第一轮评论第 7 项点名 `PenStateMachine.normalized_free`、`RhythmBlindDraft.shapeOf` 和两处 `dualCenter_extendsWith` 为私有同题。基线中四处均用 `private theorem` 声明，本批对应证明没有直接引用它们。第一轮排除的是未引用的公开同陈述，不能转述为没有查到未引用的主干同题定理。

原句：八个模块构建通过，265 条公开定理在 Lean 里与冻结类型一致，公理未越出白名单，七步闸门全绿，没有查到未引用的主干同题定理；阻断在两项：十一处源码节标题或文档串说得比定理宽，PR 正文七处与实际不符。

替换：八个模块构建通过，265 条公开定理在 Lean 里与冻结类型一致，公理未越出白名单，七步闸门全绿。第一轮查到四个主干私有同题，但没有查到只改名字、未直接引用主干原定理的公开定理。阻断在十一处源码说明和七处 PR 正文。

**正文第 108 行，第 5 项。** GitHub 记载 2026 年 12 月 8 日（UTC）[#2638](https://github.com/Newchanlun/NewChanlun/pull/2638) 于 03:36:02 合入，第一轮阻断评论于 03:40:49 发布；返修提交时间为 03:43:25，追平提交为 03:43:27。第一轮评论发出前就已读到 `6ee0c9cd`。

原句：返修期间主干前进到 `6ee0c9cdf6ba31283d94883f2830aa833cde8109`（PR #2638，新增 `formal_lab/` 并改 `.github/devskim-reviewed-1488.json`，不碰 `formal_math/`）。

替换：第一轮独审发评前，主干已前进到 `6ee0c9cdf6ba31283d94883f2830aa833cde8109`（PR #2638，新增 `formal_lab/` 并改 `.github/devskim-reviewed-1488.json`，不碰 `formal_math/`）。

### 第 1 项：通过，取证于本轮托管作业

[运行 47981048803，作业 147190169606](https://github.com/Newchanlun/NewChanlun/actions/runs/47981048803/job/147190169606)。事件 `pull_request_target`。按本轮头查询的 `formal-math-pr` 由 app.id=15368 发出，状态为 `completed/success`，check-run 的 head_sha 等于上述绑定。独立检出执行 `git rev-parse 6ee0c9cdf6ba31283d94883f2830aa833cde8109:formal_math/verification/runner/run.py` 得 `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`。以下为取自作业日志的结果行：

```text
FM_CI PREFLIGHT_OK mode=pr base=6ee0c9cdf6ba31283d94883f2830aa833cde8109 head=9b1e4a171d8c430438e5b320117855f481cb56a3
FM MODE baseline trusted=6ee0c9cdf6ba31283d94883f2830aa833cde8109 base=6ee0c9cdf6ba31283d94883f2830aa833cde8109 head=9b1e4a171d8c430438e5b320117855f481cb56a3 受信代码取自基线
FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=6ee0c9cdf6ba31283d94883f2830aa833cde8109:formal_math/verification/runner/run.py
FM STEP 1 precheck GREEN 0.4s role=proof
FM STEP 2 fetch GREEN 1.7s 受信 840 个文件，内容 161 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 6.9s binary=/home/runner/work/_temp/fm-gate-oizS2T/run_workdir/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=31cabd2b4d027225877da915ed56dcadc2028ef4f9e4b5c75245220589a026d8
FM STEP 4 headers GREEN 0.1s 161 个文件头
FM STEP 5 shape GREEN 269.7s 161 个文件分 41 组库导入，6974 条命令，134 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 270.4s 161 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 9.2s 161 个模块，3664 条锁行
FM RESULT GREEN 七步全绿
FM_CI GREEN mode=pr base=6ee0c9cdf6ba31283d94883f2830aa833cde8109 head=9b1e4a171d8c430438e5b320117855f481cb56a3
```

### 第 2 项：通过，两次追平都未夹带改动

`25f7bebb53` 至 `25cb738581` 的全路径差分只含六个文件的十一行替换，每侧各十一行。逐条核过注释边界，没有一条定理陈述或证明体改动。本轮基线至头只有八个 `A`，全在 `formal_math/`，新增 4224 行、删除 0 行。对 `d5c0e1aec9..25cb738581` 与 `6ee0c9cdf6..9b1e4a171d` 分别跑 `git diff --raw -z --no-renames --no-abbrev`，两份输出各 1156 字节，逐字节相同。从本轮基线与头的实际补丁重算得到上述 stable patch-id。

### 第 3、4 项：十一句逐处核验

以下是当前句子，路径相对 `formal_math/`。第 3 项逐句与第一轮替换要求比，差别只有原节序号。第 4 项独立读声明和见证，使用 Orb 上的 Lean 4.36.0 编译本仓 43 个所需模块，外部依赖只加载预编译产物。`Audit.lean` 的定理类型检查和闭例内核计算退出 0。

1. `Chan/Proofs/KlineBasics.lean:536`：「二、相邻无包含时逐根保留；取值域后再规范化，值域不变」。第 3 项吻合，第 4 项通过。第 542 行在相邻无包含前提下输出逐项 `singleton`，第 551 行只比较值域。内核实算：包含的两根重做后值域相同，`rawCount` 从 2 变为 1。

2. `Chan/Proofs/KlineBasics.lean:687`：「五、追加一根：给定初始方向策略，可从已有输出续算」。第 3 项吻合，第 4 项通过。第 690、695、725 行的空列、有包含、无包含三个分支覆盖追加情形；所需的原长由第 605 行的 `rawCount` 总和恢复。同一根 `[5,10]` 的输出相同，但追加 `[6,9]` 后两种策略分别给 `[6,10]` 和 `[5,9]`。

3. `ChanTest/KlineBasicsWitnesses.lean:39`：「在 firstPairIncl 的两根输入上，初始方向改变输出」。第 3 项吻合，第 4 项通过。`firstPairIncl` 正是上述两根，内核得到两份不同的六字段输出；对照两根相同的 `[1,1]`，两策略输出相同。

4. `ChanTest/KlineBasicsWitnesses.lean:48`：「在 growBase 后追加 [4,7]，只改写原末项」。第 3 项吻合，第 4 项通过。内核实算第一项始终是 `[1,5,0,0,0,0]`，末项从 `[3,8,1,1,1,1]` 变成 `[4,8,1,2,2,1]`，长度仍为 2。

5. `ChanTest/KlineBasicsWitnesses.lean:58`：「三根区间的包含关系不传递；给出按所列次序规范化的结果」。第 3 项吻合，第 4 项通过。内核在 `[2,6]`、`[1,9]`、`[3,8]` 上算得前两对相邻区间有包含、首尾没有；按此顺序向上规范化的唯一项为 `[3,9,0,2,2,1]`。

6. `ChanTest/CenterBasicsWitnesses.lean:51`：「在 xsNonAlt 的这组三段上，zSegs 不等于覆盖列的偶数位」。第 3 项吻合，第 4 项通过。`xsNonAlt` 的方向为上、上、下。内核算出 `window? xsNonAlt 0 3` 中比较 `zSegs = evens cover` 得 `some false`；`evens` 从下标 0 开始隔一项取一项。

7. `Chan/Proofs/ProxyKernel.lean:1080`：「七、两条路径的粗收盘采样相同；当 α < 1 时，细周期 EMA 在时刻 3 不同」。第 3 项吻合，第 4 项通过。第 1082 行量化所有奇数点 `2*t+1`，第 1088 行对合法参数 `0 < α < 1` 比较时刻 3，差为 `(1-α)*α`。首值播种取 `α=1/2`，内核分别得 0、1/4。

8. `Chan/Proofs/StructImpulseBasics.lean:783`：「从零基速开始，把段速度分成先非降、后非升的两段；若窗内某段达到非负最大速度，则从静止起算的正变差等于该段速度。」。第 3 项吻合，第 4 项通过。第 784 行起要求 `0 :: up` 非降、`up.getLastD 0 :: down` 非升，并要求见证段在窗内、速度最大且非负。单段 C 速度 2、从零正变差 2；去掉零基速条件，裸序列 `[−1,2]` 峰为 2，正变差为 3。两例均经内核实算。

9. `ChanTest/StructImpulseWitnesses.lean:71`：「回吐量取 1/10 与 1/1000 时，三段窗的读数均不同于合并后的单段窗」。第 3 项吻合，第 4 项通过。内核对两组三段窗分别得 `(11/10,31/5)`、`(1001/1000,3001/500)`，合并后的单段窗为 `(2,2)`。原定理只有这两个回吐量。

10. `ChanTest/StructImpulseWitnesses.lean:163`：「端点三难的反例与补充判例，使用受锁读数、本批辅助定义及代理指标」。第 3 项吻合，第 4 项通过。第 170、176 行使用声明锁中的 `impulseIn`、`impulseZero`；第 175、197、217 行使用本批的 `sumSingles`、`compensated`、`speedIncrements`；第 245、249 行使用代理 `macdSeq`、`posSum`。后五个名不在声明锁内。

11. `ChanTest/StructImpulseWitnesses.lean:195`：「零基速作单段检查点时，单段 C 在来速 0、−1 下分别读 0、1；本例的切分满足 −4 = −5 + 1。一般可加性见 compensated_profile。」。第 3 项吻合，第 4 项通过。内核对 `F := compensated .up (fun _ => 0)` 算得 `F 0 C=0`、`F (−1) C=1`、`F 5 BC=−4`、`F 5 B=−5`；分到 C 的来速是 B 的末速 −1。第 690 行 `compensated_profile` 的第一合取项是一般的 `CutAdditive`。

### 第 5 项：七处已按要求替换，新章两句阻断

按第一轮评论逐句比 PR 正文，第 24 行为章节概述，第 27 行限定值域与初始策略，第 28 行限定奇数采样点和时刻 3 的 EMA，第 30 行区分 43 个闭判例与辅助定义 `dip`，第 34 行列明任意 test 的三项前提及 none 情形的两项，第 84 行把课行号定位为第 19、94 行节标题和第 22 行节说明，第 85 行把两条中枢与五条 MACD 补充证明记为已在补充分支证完。七处与第一轮评论相符。

「追平记录」的两组 raw 差分逐字节相同；两个旧头的 `formal_math` 树对象同为 `f3aa40629a3db710eb5b6d8b497c2ef46995d469`，旧 patch-id 均为 `7dda4b75a7b977b07fc206171da1387b6182479d`。#2632 合入早于开 PR，只改三个 Rust 文件和一份 `.github` 文本。旧预检原始行有 `NOT_ANCESTOR`；第一轮头上三项所列托管检查均成功。

「第一轮独审与返修」中的模型、绑定、两项阻断、十一行替换、文件分布与行数均对得上。八个文件返修前后的声明相同。「第二次追平」的两父提交为返修提交和本轮基线；#2638 的改动仅在 `formal_lab/` 和所列 DevSkim 文件。新头的模块数、锁行数及 patch-id 见上。第 100、108 行的反证及全文替换在前。

### 第 6 项：一处未随返修更新的正文

第 65 行的整文件同字节陈述在新头不成立，替换见前。第 68 行讲四条证明分支并入时的 blob：在当时的头上是 8/8 相同，在本轮头上是 2/8。第 74 行说的旧检查已由第 102 行标为返修前。八个文件的行数与正文表逐个相同，公开定理 222+43=265；源码替换没有增加课行号，原 `054:24` 的三个位置也没有移动。

**继承范围。** [第一轮评论 7505009624](https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505009624) 绑定头 `25f7bebb53895d491a4618eede89bb391db47676`、基线 `d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d`。继承未改动声明和证明的冻结类型、定义与公理核验，陈述与证明的来源核验，第 54 课引文与见证次序，以及公开同陈述的判据结果。本轮没有重做 265 次公理审计，闸门证据取自新头。

**观察。** 第 104 行是主控对本机重编八个模块、脚本复核五个文件的回报。经 Git 对照，六个改注释的文件均有对应冻结件；可证实的是这六个文件的声明均未因返修改变。没有取得该次本机调用的逐文件日志，不能从六个文件都有冻结件推断脚本实际扫过六个，也不把新头托管结果充作主控的本机运行记录。

发评前（2026-12-08T04:21:23Z）远端 main 为 `6ee0c9cdf6ba31283d94883f2830aa833cde8109`，PR 头与正文均未变。[本轮独立核验镜像 a8fd8972b659501c9b7931dfdc566afe6bca0a27](https://github.com/Newchanlun/NewChanlun/tree/a8fd8972b659501c9b7931dfdc566afe6bca0a27/pre-research/fm-pre-verify-2635-r2)。

