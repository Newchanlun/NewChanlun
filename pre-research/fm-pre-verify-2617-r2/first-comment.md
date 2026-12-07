## 绑定与结论

第一轮非作者独立核验：**BLOCK**。核验者：T3 Code / Codex，`gpt-6.2-astra`，`xhigh`。阻断在清单第 4 项和第 5 项，不要求重写证明。`dir_flip_flip` 私有化按第 7 项放行。

* head_sha：`7171ee197302ab0a101903ffd29b2ff4ec73a53e`
* base_sha：`47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295`
* base_branch：`main`
* 独立克隆重算的 `git diff base head | git patch-id --stable`：`6781555745278e90b69a33a53a9b61816fb789c9`
* 正文快照：按指定的 gh 命令含末尾换行共 15445 字节，SHA-256 为 `6384e0e3377fc3c2211fa735e92c8704c1bda28cf72157d1f02a553f908054d1`。下文正文行号据此。

## 第 1 项：托管七步通过

[运行 47904927085，作业 146926916092](https://github.com/Newchanlun/NewChanlun/actions/runs/47904927085/job/146926916092)。事件为 `pull_request_target`，应用 15368，check 为 `completed/success`。下列是指定作业的日志正文，去掉了每行的作业名与时间戳；RUNNER 的 blob 与独立克隆在绑定 base 上对 `formal_math/verification/runner/run.py` 的 `git rev-parse` 结果相同。

```text
FM_CI PREFLIGHT_OK mode=pr base=47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295 head=7171ee197302ab0a101903ffd29b2ff4ec73a53e
FM MODE baseline trusted=47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295 base=47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295 head=7171ee197302ab0a101903ffd29b2ff4ec73a53e 受信代码取自基线
FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295:formal_math/verification/runner/run.py
FM STEP 1 precheck GREEN 0.5s role=proof
FM STEP 2 fetch GREEN 2.4s 受信 840 个文件，内容 150 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 8.3s binary=/home/runner/work/_temp/fm-gate-hfXIvo/run_workdir/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=31cabd2b4d027225877da915ed56dcadc2028ef4f9e4b5c75245220589a026d8
FM STEP 4 headers GREEN 0.2s 150 个文件头
FM STEP 5 shape GREEN 318.1s 150 个文件分 38 组库导入，6308 条命令，134 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 301.0s 150 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 13.1s 150 个模块，3628 条锁行
FM RESULT GREEN 七步全绿
FM_CI GREEN mode=pr base=47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295 head=7171ee197302ab0a101903ffd29b2ff4ec73a53e
```

## 第 2、3、6、7 项

**第 2 项：82 个冻结定理类型、18 个公开定义通过。** 取 `9bd14c19b444ebd06f910451252eff7a74404a38` 的七个冻结原件。在独立克隆的八模块定向构建中，Ubuntu、Lean 4.36.0、只读绑定的金源缓存、`LEAN_NUM_THREADS=4`、`lake build --wfail` 返回 0，2061 个作业。把冻结签名与定义体换名放回各自命名空间，保留绑定元、宇宙、实例及所指的入库声明。复核程序对齐宇宙参数后，以 Lean `isDefEq` 比较完整常量类型，对定义另比定义体。冻结占位证明只用于生成待比的参考类型；公理检查用另一文件，只导入候选模块。

| 入库模块 | 核对的公开定理类型 | 核对的公开定义体 |
|---|---:|---:|
| AltBasics | 39 | 1 |
| SmallModelSegs | 3 | 4 |
| PenStateMachine | 14（首轮 10、二轮 4） | 2 |
| PenStateMachineWitnesses | 3 | 1 |
| PenTransitionCounterexamples | 6 | 8 |
| RhythmBasics | 17 | 2 |

六文件的公开声明名称与对应清单取指定例外后的名称集合相同；没有额外公开声明。`PenTransitionCounterexamples` 与冻结见证文件逐字节相同。

**第 3 项：93 条公开定理逐条 `#print axioms`。** 6 条无公理依赖，另 87 条的公理并集只有 `propext`、`Classical.choice`、`Quot.sound`。八个候选源文件无清单所列禁项。`RhythmWitnesses.lean:11` 是允许的 `set_option maxRecDepth 16384`，第 85、103、111 行是 `decide +kernel`。基线先例在 `CanonicalTowerHistory.lean:271`、`Closeout2322Witnesses.lean:47,54` 和 `Closeout2320Witnesses.lean:33,192`。

**第 6 项：八个 A，10160 行新增，0 行删除。** `git diff --name-status` 只有指定的八条路径；定义、锁、台账无差分。

**第 7 项：没有查到未引用的公开同题。** 用 93 个新声明的前提、结论在基线五个 Lean 库的公开签名中找同题；对定向构建已导入的主干定理与生成常量另做 Lean 类型表达式对比。公开同题 `Chan.Proofs.RealEndpoints.priceDir?_dualSeg` 经 `#check` 确认，`AltBasics.lean:79` 的证明直接引用。`#check` 显示主干 `Chan.Proofs.RealEndpoints.priceDir?_mapEmb.{u}` 的两个价格类型共用宇宙，而本 PR 的 `seg_mapEmb_priceDir?.{u,v}` 允许独立宇宙，因此不是同一陈述。`CleanSplitUpper.lean:281,284` 两条端点界引理均为私有。

**`dir_flip_flip` 的裁定：放行。** `#check Chan.Proofs.DirectionReadersStructure.dir_flip_flip` 返回 `(x : Chan.Defs.Alt.Dir) : x.flip.flip = x`。`AltBasics.lean:38` 是 `private theorem`，文件内仅第 179 行的 `simp` 引用。冻结评论建议复用主干，但封闭清单第 7 项只查公开定理；这次不要求增添导入。

## 第 4、5 项：逐句替换

下列替换只改文档串、模块说明和 PR 正文。第 4 项的位置在 `formal_math/Chan/Proofs/`，唯 `PenTransitionCounterexamples.lean` 在 `formal_math/ChanTest/`。第 5 项按 PR 正文行号标注。


**[AltBasics.lean:262](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/AltBasics.lean#L262)**

原句：折线上连续三段的公共交的两端，等于首末两段之交的两端。

替换：折线上连续三段值域下端点的最大值，等于首末两段下端点的最大值；三段值域上端点的最小值，等于首末两段上端点的最小值。这两个等式不要求三段有公共点。

依据：第 263 至 268 行只比较 max/min。Lean 验过折线 4→6→1→3：下端点的最大值为 4，上端点的最小值为 3，公共交为空。

**[PenStateMachine.lean:42](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/PenStateMachine.lean#L42)**

原句：构造阶段：尾端分型的中心不变，或者新尾端分型的中心恰是追加前的末根。

替换：构造阶段：追加前后都须有尾端保留分型；在此前提下，两者中心相同或新中心恰是追加前的末根时，条件为真。

依据：第 45 至 53 行先匹配两个 some。Lean 验过老笔、取早、点价 [2,1] 追加 2：新中心恰是旧末根，旧末分型为 none，传入构造态时 oneEvent091 仍为 false。

**[PenStateMachine.lean:278](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/PenStateMachine.lean#L278)**

原句：有状态之后再追加一根，状态不会消失。

替换：若追加后的整列无包含，且追加前的笔状态有值，则追加一根后仍有状态。

依据：第 279 至 282 行显式要求 IsInclusionFree (bars ++ [b])；结论是 isSome，不是状态值不变。证明未实质使用 hfree，也不改变公开签名。

**[PenStateMachine.lean:419](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/PenStateMachine.lean#L419)**

原句：带 `oneEvent091` 前提时，`(1,1)` 之后方向仍向上。

替换：若追加后的整列无包含，前状态为 `(1,1)`，后状态为 `some t`，且 `oneEvent091` 为真，则 `t.dir = .up`。

依据：第 420 至 424 行同时要求 hfree、hs、ht、hstep。

**[PenStateMachine.lean:429](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/PenStateMachine.lean#L429)**

原句：带 `oneEvent091` 前提时，`(-1,1)` 之后方向仍向下。

替换：若追加后的整列无包含，前状态为 `(-1,1)`，后状态为 `some t`，且 `oneEvent091` 为真，则 `t.dir = .down`。

依据：第 430 至 434 行有同样四个前提。

**[PenStateMachine.lean:8284 至 8285](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/PenStateMachine.lean#L8284-L8285)**

原句：第一轮冻结的四条不带额外前提的转移陈述，在任意 `MergedBar` 输入上为假：反例用的合并 K 线，其 `lowAt`、`highAt` 与来源跨度不是任何原始 K 线列规范化的结果。

替换：第一轮冻结的四个全称命题各有反例：反例整列的极值下标与来源跨度不可能来自任何原始 K 线列的规范化输出。

依据：反例否定全称，不是每个输入都违反转移禁格。第 8288 至 8362 行反而证明四个禁格在规范化输入上成立。

**[PenTransitionCounterexamples.lean:22](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/ChanTest/PenTransitionCounterexamples.lean#L22)**

原句：来源跨度都取 `[0,0]`，极值下标取数据里给的数；这样的合并 K 线不是任何原始 K 线列规范化的输出。

替换：来源跨度都取 `[0,0]`，极值下标取数据中的数。`formingData` 和 `extendingData` 均含非零极值下标，因此由这两份数据生成的整列不能是规范化输出。

依据：第 24 行的 xs 是任意列表。Lean 验过非空反例：mkBars false [(1,0)] 就是一根低高均为 1 的原始 K 线的规范化输出。

**[PenTransitionCounterexamples.lean:29](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/ChanTest/PenTransitionCounterexamples.lean#L29)**

原句：对任意无包含的合并 K 线列全称的转移禁格：前状态为 `s` 时，追加一根之后的状态不是 `t`。

替换：对自然数价格的任意合并 K 线列，若追加后的整列无包含，前状态为 `some s`，后状态为 `some u`，则 `u ≠ t`。

依据：第 31 行只量化 MergedBar Nat，而非任意价格类型。这一特例足以反驳原来的多态全称命题。

**[RhythmBasics.lean:172](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/RhythmBasics.lean#L172)**

原句：结局一旦不是「在构造中」，观察切点再往后（不超出段表）结局不变。

替换：若当前结局为 `some .completed` 或 `some .failed`，则同侧读数在其后直到段表末尾都不变。

依据：第 173 至 178 行要求读数为 some o 且 o ≠ .forming。仅仅不等于 some .forming 不够：buyDone 买侧在切点 7 为 none，在切点 8 为 some .forming，已用 Lean 核过。

**[RhythmBasics.lean:269](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/RhythmBasics.lean#L269)**

原句：结局为完成时，起点与观察切点之间有一个切点是同侧的第三类买卖点。

替换：结局为完成时，从起点到观察切点之间至少有一个切点满足同侧 `thirdOn`：正深度为第三类点，深度零为类第三类点。

依据：第 270 至 273 行的结论是 thirdOn = true。深度零的 buyDone 在 14 完成，类三买为真，所有切点的正式三买都为假；已用 Lean 核过。

**[RhythmBasics.lean:316](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/RhythmBasics.lean#L316)**

原句：结局为失败时，起点与观察切点之间有一个切点是反侧的第三类买卖点。

替换：结局为失败时，从起点到观察切点之间至少有一个切点满足反侧 `thirdOn`：正深度为第三类点，深度零为类第三类点。

依据：第 317 至 320 行用 side.flip。深度零的 buyFail 在 13 失败，类三卖为真，所有切点的正式三卖都为假；已用 Lean 核过。

**[RhythmBasics.lean:530](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/RhythmBasics.lean#L530)**

原句：三阶段的状态机：固定分解与力度判定，观察切点前进一格，阶段变化落在 `rhythmStep` 内。

替换：固定分解与力度判定，若相邻切点分别读出 `some a` 和 `some b`，则 `rhythmStep a b = true`。

依据：第 531 至 534 行要求两次均为 some。Lean 验过 buyDone 在 14 为 some .middle，15 为 none；这一步没有可传给 rhythmStep 的后阶段。

**[RhythmBlindDraft.lean:26](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/RhythmBlindDraft.lean#L26)**

原句：作为甲方稿内部辅助，主干采用 `Chan.Defs.Signal.constructionOutcome?` 中的同类筛选，两者经 `outcomeEq` 等价。

替换：甲方稿从整份中枢列表中取首个 `d.origin ≤ z.start` 的中枢；主干构造结局函数内联了相同筛选。

依据：第 27 至 28 行无观察切点参数。主干 Rhythm.lean:33 内联 filter/head?；outcomeEq 在第 217 至 218 行比较的是最终结局，不是两个筛选器。

**[RhythmBlindDraft.lean:30 至 31](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/RhythmBlindDraft.lean#L30-L31)**

原句：盲写对撞的甲方稿：所引发的中枢在给定切点走出指定侧的第三类买卖点。作为甲方稿内部辅助，主干采用 `Chan.Defs.Signal.constructionOutcome?` 中的按深度分派读法，两者经 `outcomeEq` 等价。

替换：甲方稿检查指定侧的第三类或类第三类点，并要求该切点的最近中枢就是首个满足 `d.origin ≤ z.start` 的中枢。主干在构造结局函数内按深度选读；`outcomeEq` 比较的是最终结局。

依据：第 33 至 36 行的两个判据同时生效；主干 Rhythm.lean:36 至 51 的 hasThird 与最近中枢判断是分开的，outcomeEq 的类型不含 inducedThird 的逐点等式。

**PR 正文:27**

原句：`RhythmBasics.lean`：PR #2607 入锁的 `Chan.Defs.Signal.constructionOutcome?`、`inConstruction`、`rhythmAt?` 上的 17 条定理：结局无值的充要条件、起点处的读数、结局确定后不变、在构造中向起点方向封闭、完成与失败各对应一个第三类买卖点、两侧不同时有值、三阶段与无值各自的充要条件、起点处读底或读顶的充要条件、有阶段之后直到段表末尾都有阶段、阶段沿切点前进一格时的变化落在 `rhythmStep` 内、进入中间之后直到段表末尾都是中间。

替换：`RhythmBasics.lean`：PR #2607 入锁的 `Chan.Defs.Signal.constructionOutcome?`、`inConstruction`、`rhythmAt?` 上的 17 条定理：结局无值的充要条件、起点处的读数、完成或失败后直到段表末尾不变、在构造中向起点方向封闭、完成与失败分别推出同侧与反侧的 `thirdOn` 见证（正深度为第三类点，深度零为类第三类点）、两侧不同时有值、三阶段与无值各自的充要条件、起点处读底或读顶的充要条件、有阶段之后直到段表末尾都有阶段、相邻切点均有阶段时其变化落在 `rhythmStep` 内、进入中间之后直到段表末尾都是中间。

依据：第 269、316、530 行所述类型和上述深度零、越界见证限定了这三个分句。

**PR 正文:28**

原句：`RhythmBlindDraft.lean`：盲写对撞里没有被取用的那份稿（甲方稿）的七个声明，四个在两套枚举之间来回的函数，以及七条定理：四条说来回互逆，三条说甲方稿的 `constructionOutcome?`、`inConstruction`、`rhythmAt?` 与主干入锁的三个函数逐点相等。

替换：`RhythmBlindDraft.lean`：保留甲方稿的七个声明、四个枚举转换函数和七条定理。四条证明转换来回互逆；另外三条中，`inConstruction` 的布尔结果直接逐点相等，`constructionOutcome?`、`rhythmAt?` 的结果分别经 `Option.map outF`、`Option.map rhF` 后才与主干逐点相等。

依据：第 217 至 218、244 至 245、253 至 254 行。两个 Option 的元素是不同归纳类型，只有 insideEq 两端可直接比较。

## 第 5 项的其余核对与观察

本轮独立复现的是合成头上八模块构建的退出码、2061 个作业、无 warning、预检结果及公理集合。SafeCode 当时的 bwrap 沙箱和证明工位的模型路由属于原运行环境，本轮未将本机复验当作对那些历史进程的观测。#2596 票正文「阶梯」明确列出三级模型与各级分工。

* 四个合并提交的第二父提交与正文四个证明分支头相符。各次合并的新增路径分别为 1、1、3、3 个，逐路径 blob 与相应分支头一致；从最后一个合并提交到本轮头，只在 AltBasics 第 38 行增、删各一行。逐文件行数和公开、私有声明数与正文表一致。
* 直接核算七个冻结文件的 SHA-256，均与正文相同。孤立提交的 `SHA256SUMS` 只列了本次使用的七份中的两份（首轮 Pen 及其见证）；其余五份按正文对应的冻结评论与原件核对。订正 `PenTransitionCounterexamples` 的文档串后，便不能再与指定旧件逐字节相同。下一轮须明确接受只改文档的例外，或绑定新的勘误冻结件；保留旧件并据实更新受影响的行数、哈希和正文说明。
* 从指定的两个镜像提交提取 `Collide.lean` 与 `Hands.lean`。排除注释、空白并按来源的 F、N、Collision 与入库命名空间对应后，前者的 2 个枚举、9 个定义体、7 条定理陈述一致；后者 13 个定义体、4 条定理陈述一致。`handBoundaries` 是四个样本的合取，不是样本与读数的笛卡尔积：只有 `buyFail` 买侧 13 检查了 `inConstruction`；`guards` 的 7 和 15 属于 `buyDone`，`fromZero` 只检查起点 0。
* 作者与阶梯按票上记录核对：#2593 评论 7487296377、7488097279 记 37 条草稿、一条替换、三条补充，40 条中一条带证明不计，余 39 条在第一级证出。#2592 评论 7493496177、7493691913 记 3 条与 4 个辅助定义出自设计评审，三条证明移植不计读数。#2596 评论 7483823169、7484765227、7485586502、7489350250 记首轮 13 条证出、4 条反例，二轮 4 条证出、6 条见证不计与 20 项私有声明移植的作者回报。评论 7485156251、7494184486 记节奏 17 条冻结、17 条在第一级证出，两份镜像移植不计。提供方所报模型和档位与这三票的工位记录相符。
* 预检在独立克隆的 Ubuntu 上原样返回 `PRECHECK GREEN OK 7171ee197302ab0a101903ffd29b2ff4ec73a53e role=proof`。七步闸门的证据只取托管作业。`PenStateMachine` 二轮签名使用 `hnorm`，不再另列由规范化可得的 `hfree`。其中「追加」是从合并前缀 `bars` 到 `bars ++ [b]`，不是把一根原始 K 线加进规范化器。
* 正文第 79 行的签名边界须取定理证明前最外层的 `:=`。`AltBasics.lean:459` 的 `let ys :=` 仍属于陈述，本次完整类型比对包括后面的来源次序等价式和 `SameDirRange` 合取项。


发评前复读 PR 头及正文，与上述绑定相同。远端 main：`47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295`。
[核验证据镜像](https://github.com/Newchanlun/NewChanlun/tree/38dbe72a07d6428a37401746ceeb065f59546063/pre-research/fm-pre-verify-2617-r1)，提交 `38dbe72a07d6428a37401746ceeb065f59546063`。

RESULT: BLOCK，head 7171ee197302ab0a101903ffd29b2ff4ec73a53e，base 47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295，patch-id 6781555745278e90b69a33a53a9b61816fb789c9

