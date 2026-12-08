**结论：BLOCK。** 阻断第 4、5 项，即源码说明与 PR 正文。265 条定理与冻结类型一致，未发现需要改定理或重写证明的阻断。

核验者：非作者，`gpt-6.2-astra`，`xhigh`，第一轮。被审角色：`proof`。绑定如下：

```text
head_sha    25f7bebb53895d491a4618eede89bb391db47676
base_sha    d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d
base_branch main
patch-id    7dda4b75a7b977b07fc206171da1387b6182479d
```

**第 1 项：通过。** [托管运行 47972894422，作业 147163120977](https://github.com/Newchanlun/NewChanlun/actions/runs/47972894422/job/147163120977)。事件 `pull_request_target`，`formal-math-pr` 的 app.id=15368，当前头上为 completed/success。下列是日志正文，省去作业名与时间戳。FM RUNNER 与独立检出的基线 `git rev-parse <base>:formal_math/verification/runner/run.py` 相同。

```text
FM_CI PREFLIGHT_OK mode=pr base=d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d head=25f7bebb53895d491a4618eede89bb391db47676
FM MODE baseline trusted=d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d base=d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d head=25f7bebb53895d491a4618eede89bb391db47676 受信代码取自基线
FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d:formal_math/verification/runner/run.py
FM STEP 1 precheck GREEN 0.4s role=proof
FM STEP 2 fetch GREEN 2.3s 受信 840 个文件，内容 161 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 7.9s binary=/home/runner/work/_temp/fm-gate-OlXday/run_workdir/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=31cabd2b4d027225877da915ed56dcadc2028ef4f9e4b5c75245220589a026d8
FM STEP 4 headers GREEN 0.2s 161 个文件头
FM STEP 5 shape GREEN 343.9s 161 个文件分 41 组库导入，6974 条命令，134 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 304.0s 161 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 11.2s 161 个模块，3664 条锁行
FM RESULT GREEN 七步全绿
FM_CI GREEN mode=pr base=d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d head=25f7bebb53895d491a4618eede89bb391db47676
```

**第 2、3 项：通过。** 以 `d395dc1a1beaafa2acd56bb5c6edc16a023a3963` 的 SHA256SUMS 核八个冻结文件。Orb 原生盘上的 Lean 4.36.0 单独构建八个入库模块，2213 个作业，退出 0；未在 Mac 启动七步闸门。在同一 Lean 环境用新名字精化冻结声明，对齐宇宙参数后用 `isDefEq` 比入库类型。四个证明模块的定理数分别是 73、27、62、60，四个判例模块分别是 11、6、3、23。公开名字清单仅有任务书准许的 `evens` 去重。入库 56 个公开 def、1 个 abbrev；非递归定义另外用 `rfl` 比定义值，递归 `evens` 的三条方程与冻结件相同；StructImpulseWitnesses.lean与冻结件逐字节相同。扫八个源文件未命中十个禁项。仅对入库全名发出 265 次 `#print axioms`，唯一名字计数也是 265；公理并集为 `propext`、`Classical.choice`、`Quot.sound`。

**第 4、5 项：阻断。** 逐句清单在下方，源码路径相对于 `formal_math/`。另核了两项容易混淆的证据：

* **第 54 课：** 博文正本 `docs/chanlun/text/blog/054-第54课.md` 第 12 行署名缠中说禅，第 24 行在第 76 行正文分界之前，没有行首注或行内注。原句是「由于d1=g2，那么d2g2这段就属于[d1,g1]中枢的震荡。」反事实原句是「当然，如果前面d1>g2，那g2就是第三类卖点了。」原文给的是点位关系，12、18 是测试数据。入库第 19 行起的第一组把回试后移两段；第 94 行起的第二组保留原次序。第 117 至 121 行的 `(true,true,false)` 是 Lean 的局部事件、几何、正式判定；最后的 false 来自 `start + 3 ≤ k`，不是缠师对反事实的判断。按转折次序引用没有错；其余七个文件无课行号。
* **陈述和证明的来源：** 对 #2622 比初稿、反例报告和冻结件，73 条中仅 `destroyed_imp_back_leaves` 改型，判例 8 增为 11。#2623 的两件与初稿字节相同。#2624 陈述同字节，判例只改一处节标题。#2625 的 `fadc7fd5` 初稿 49 条；到 r1，46 条保留，原末三条被端价版取代，其中两条沿用原名，另增两条，共 51。到 r2，50 条保留，重写 `endpoint_trilemma`，新增九条，共 60。r3 的陈述与 r2 同字节，两份 r3 文件与冻结件相同。原稿 45 条保留、1 条三难改写、3 条替换、另增 11 条的归属算术成立。判例数 6、14、23；r2 到 r3 的判例只改导入与命名空间。#2625 冻结评论 7503034882 的增量复核记为阻断 0。
* **工位回报：** #2622、#2623、#2624 的评论 7502492093、7502530981、7502532111 分别记 67/6、27/0、54/8。#2625 的票评止于冻结派发；镜像提交 `bb69297f50f2d1f6b5dce99a0656a668c3db0d49` 中该工位 REPORT 的逐条表为 52/8。合计 200/22；四份工位报告均记各自分支全包构建 3858 作业、退出 0。第 20、40a 票的工位报告记复用草稿，第 30 票镜像的 `prepare_files.py` 实际读取前一工作树的证明。模型选择与实际服务标识是不同事实：票评记所请求的模型与档位，本轮没有提供方原始路由回执。

**第 6 项：通过。** 绑定差分是八个 A，4224 新增行、0 删除行。八个 blob 各自等于对应证明分支头的 blob；四个合并提交的第二父提交与正文列出的四个头相同。三份 Proxy 文件未动，SHA-256 与正文三值一致。新旧绑定的完整 raw 差分字节相同，两头的 formal_math 树均为 `f3aa40629a3db710eb5b6d8b497c2ef46995d469`，stable patch-id 相同。旧作业 147160069474 的预检确为 NOT_ANCESTOR。

**第 7 项：未发现阻断。** 从指定的三份报告取候选，并在基线源码查找另外的同题候选。以 `#check` 核对主干全名和类型后，`Chan.Proofs.PenStateMachine.normalized_free`、`Chan.Proofs.RhythmBlindDraft.shapeOf`、`Chan.Proofs.DirectionReadersStructure.dualCenter_extendsWith`、`Chan.Proofs.SecondPointCandidatesMirror.dualCenter_extendsWith` 是私有同题。两个公开方向特例 `thirdBuyAt_dual`、`thirdSellAt_dual` 的证明已直接调用 `Chan.Proofs.InterfaceLaws.thirdAt_dual`。公开的 `Chan.Audit.Separation.CenterChoice.geom_loc` 给 `k = stop - 1 ∨ k = stop`，本批给 `k + 1 = stop ∨ k = stop`，自然数截断减法须借 `stop > 0` 换写；不是仅改名字。`Chan.Proofs.DivergenceCloseout.maAvgForce_eq_abs_signed_of_sameSide` 要求同侧并给等式，本批在非空窗给不等式；`maSignedArea_eq_endpointDiff` 要求 EMA、非倒窗与端点条件，本批的 `maSignedArea_eq_signedSum` 是一般面积展开。

**端点三难裁定。** 第 36 至 39、531 至 556 行的定义和定理并列两种单零口径，未选定其一，也没有无条件恒零定理。在任意参数下需要三项前提；在 `none` 下删除的是局部性，不是切分可加性。正文应按下列第 5 项第 5 条写清。另作观察：正文第 35 行提到正变差的同号条件；实际应用还要两个非负权重、基速的线性关系及 `WindowPriceMix`。

### 第 4 项：源码中需要替换的文字

以下行号属于绑定的头提交。每项依次给出原句、替换句和依据。

1. `Chan/Proofs/KlineBasics.lean:536`：「无包含输入上是恒等；幂等」改为「相邻无包含时逐根保留；取值域后再规范化，值域不变」。第 542、551 行没有声称带来源字段的输出幂等。对 `[5,10]、[6,9]` 向上合并，再以值域重做，唯一输出的 `rawCount` 从 2 变为 1。
2. `Chan/Proofs/KlineBasics.lean:687`：「追加一根：只看输出就能续算」改为「追加一根：给定初始方向策略，可从已有输出续算」。单根 `[5,10]` 在两种策略下的输出相同，追加 `[6,9]` 后分别得到 `[6,10]` 和 `[5,9]`。两种输出的区别由 Lean 核验。
3. `ChanTest/KlineBasicsWitnesses.lean:39`：「初始方向在首对包含时改变输出」改为「在 firstPairIncl 的两根输入上，初始方向改变输出」。两根相同的 `[1,1]` 也有包含关系，两种策略的完整输出却相同；该反例已过内核。
4. `ChanTest/KlineBasicsWitnesses.lean:48`：「追加一根会改写末项，但不动更早的项」改为「在 growBase 后追加 [4,7]，只改写原末项」。第 52 至 55 行只算这次追加；追加不包含的新根时原末项也不动，例如 `[1,1]` 后接 `[2,2]`。
5. `ChanTest/KlineBasicsWitnesses.lean:58`：「包含不传递：顺序合并的结果依赖次序」改为「三根区间的包含关系不传递；给出按所列次序规范化的结果」。第 64 至 68 行只算一个排列，没有比较两个次序的输出。
6. `ChanTest/CenterBasicsWitnesses.lean:51`：「`zSegs` 与偶数位：方向不交替时不相等」改为「在 xsNonAlt 的这组三段上，zSegs 不等于覆盖列的偶数位」。第 56 至 58 行只断言 `window? xsNonAlt 0 3` 的结果。
7. `Chan/Proofs/ProxyKernel.lean:1080`：「细周期上调参数读不出粗周期的图」改为「两条路径的粗收盘采样相同；当 α < 1 时，细周期 EMA 在时刻 3 不同」。第 1082、1088 行固定两条价格路径、奇数采样点和 EMA；没有对任意指标、任意调参或整张粗周期图陈述定理。
8. `Chan/Proofs/StructImpulseBasics.lean:783`：「窗内确有非负峰值时，单峰正变差等于该段速度本身，不只是加零样本后的峰。」改为「从零基速开始，把段速度分成先非降、后非升的两段；若窗内某段达到非负最大速度，则从静止起算的正变差等于该段速度。」第 786 行要求把 0 接在上升段之前。裸序列 `[-1,2]` 虽非降且峰为 2，从零起算的正变差却是 3。
9. `ChanTest/StructImpulseWitnesses.lean:71`：「回吐趋于消失时读数不趋于并成一段后的读数」改为「回吐量取 1/10 与 1/1000 时，三段窗的读数均不同于合并后的单段窗」。第 89 至 92 行验证两个点与单段对照，没有极限量词。
10. `ChanTest/StructImpulseWitnesses.lean:163`：「三难的反侧见证：所有数值均由受锁读数求得」改为「端点三难的反例与补充判例，使用受锁读数、本批辅助定义及代理指标」。第 175、197、217 行分别用到 `sumSingles`、`compensated`、`speedIncrements`，第 245、249 行还调用 `macdSeq`、`posSum`；这些名字都不在基线声明锁里。
11. `ChanTest/StructImpulseWitnesses.lean:195`：「零基速作单段检查点时，扣除各单段贡献的函数仍可加且会读窗外。」改为「零基速作单段检查点时，单段 C 在来速 0、−1 下分别读 0、1；本例的切分满足 −4 = −5 + 1。一般可加性见 compensated_profile。」第 196 至 199 行只给四个数，一般命题在证明文件第 690 至 692 行。

### 第 5 项：PR 正文中需要替换的文字

1. 第 24 行：「下面照录各文件里的节标题，每条定理的前提与结论以文件为准。」改为「下面概述四个证明文件的主要章节，每条定理的前提与结论以文件为准。」例如证明文件第 472 行的标题后半句是「单段取零的量词决定是否有三个独立条件」，正文只写「端点三难」；辅助章节也未列出。
2. 第 27 行中的「无包含输入上是恒等、幂等」改为「相邻无包含时逐根保留，取值域后再规范化不改变值域」；同一行的「追加一根只看输出就能续算」改为「给定初始方向策略，追加一根可从已有输出续算」。依据是第 4 项的第 1、2 条。
3. 第 28 行中的「细周期上调参数读不出粗周期的图」改为「两条路径在粗收盘采样点相同，但 α < 1 的细周期 EMA 在时刻 3 将二者区分」。依据是第 4 项的第 7 条。
4. 第 30 行：「四个 `ChanTest` 文件是具体输入上的判例，用 `decide` 或 `decide +kernel` 证出；`StructImpulseWitnesses.lean` 里另有两条对任意正有理回吐量陈述的判例，证明用到 `linarith` 一类战术。」改为「四个 ChanTest 文件共有 43 条具体输入判例。StructImpulseWitnesses.lean 的 23 条也是闭判例；接受任意正有理回吐量的是辅助定义 dip，其中用 linarith 建立合法窗。修订稿 r1 的两条带参数定理没有入库。」`r1` 的 `readings_dip_formula`、`readings_uniform_gap_across_merge` 在 `r2` 被移出；入库第 225、229 行是 `dip_formula_closed`、`uniform_gap_closed`，都没有参数。
5. 第 34 行中的「`endpoint_trilemma` 对任意参数陈述；`cutAdditive_all_singles_zero` 说 `none` 口径下不用 `WindowLocal` 就推出恒零。」改为「对任意 test，endpoint_trilemma 都要求 WindowLocal F、CutAdditive side F 和 SingleZero test F 才推出恒零。取 none 时，后两项已经足够，可以去掉 WindowLocal F。」原句没交代仍须可加。Lean 反例：忽略来速，在单段上读 0、在多段上读 1，满足局部性和 `SingleZero none`，但在 `wBC` 上读 1。
6. 第 84 行中的「`CenterBasicsWitnesses.lean` 的节标题与文档串里出现课行号 `054:24`」改为「CenterBasicsWitnesses.lean 第 19、94 行的节标题及第 22 行的节说明出现课行号 054:24」。三次都在 `/-!` 节文档中，公开声明的 `/--` 文档串没有这一字样。
7. 第 85 行：「两票另有已冻结、尚在证明的补充陈述（#2622 两条中枢对偶律，#2624 五条 MACD 陈述），不在本 PR，另开一张。」改为「#2622 的两条中枢对偶律和 #2624 的五条 MACD 补充陈述已在补充分支证完，不在本 PR，另行送审。」补充分支头 `c65511dcd20a8f131a0fd85d49203961e0ad2902` 已含七个证明；镜像 `c470c9d83a96932b4e20c5af7c347166f72caf48` 于 02:38:01 UTC 记录 7/7，早于本轮正文所载的新头闸门终绿 03:12:21 UTC。

发评前远端 main（2026-12-08T03:40:46Z）：`6ee0c9cdf6ba31283d94883f2830aa833cde8109`。证据：[独立核验镜像 9f5ac0c78fa9c5a740eb4f2f4a2e6b1971b7e401](https://github.com/Newchanlun/NewChanlun/tree/9f5ac0c78fa9c5a740eb4f2f4a2e6b1971b7e401/pre-research/fm-pre-verify-2635-r1)。

