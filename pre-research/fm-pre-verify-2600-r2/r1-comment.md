**结论：BLOCK。** 七步闸门全绿；133 条公开定理和 16 个公开辅助定义均与冻结原稿核同。阻断的是第 4 项的文档口径和第 5 项的陈述作者归属，修正不涉及冻结签名或证明体。

核验者：非作者独立进程，`gpt-6.2-astra`，`xhigh`。

| 绑定项 | 核验值 |
|---|---|
| head_sha | `916353180ee9fe04fc55eadd01e1ed82776edb21` |
| base_sha | `cf482eae3b411769f6e7de4813453fdbf59e94ec` |
| base_branch | `main` |
| 候选分支 | `proof/fm-w3-foundation-batch1` |
| 重算的稳定 patch-id | `b811ac34ccf7fd8f5be46d90a9f46fc2c21e22b3` |

**第 1 项：通过。** Apple Silicon Mac，Orb Ubuntu arm64，Lean 4.36.0。从独立完整对象克隆的绑定基线，以干净环境执行 `python3 -I` 和基线运行器。开工时 Mac 根卷与 Orb 的 `/var/tmp` 均只余 7.2 GiB，采用外置 APFS 独占依赖副本。首次运行中另一任务启动闸门，我停止自己的首轮；下表取对方退出后从第 1 步重跑的完整串行结果。该轮用 3 GiB 内存盘作工作目录，整组内存硬限 10 GiB，退出码 0。

| 步骤 | 结果 | 实测 |
|---|---|---|
| 1 预检 | GREEN | 0.5 秒，`role=proof` |
| 2 取料 | GREEN | 14.4 秒，132 个内容模块，9 个依赖，1519 棵 Git 树 |
| 3 构建审计器 | GREEN | 4.9 秒，受信审计器构建成功 |
| 4 文件头 | GREEN | 0.1 秒，132 个文件头 |
| 5 源码形状 | GREEN | 212.8 秒，35 组，5441 条命令，1764 个外部模块通过只读缓存核验 |
| 6 构建 | GREEN | 131.2 秒，132 个模块均有产物；`Build completed successfully (3812 jobs).` |
| 7 环境与声明锁 | GREEN | 7.8 秒，132 个模块，3564 条锁行 |

**第 2、3 项：通过。** 从冻结提交 `907fe04797fb00ff48ff659ed9ff2a50e3008b4b` 取五份原稿，仅给命名空间加前缀以便同场导入。用项目选项编译原稿，与第 6 步的候选产物在 Lean 中按名比较宇宙参数数目、参数重命名后的完整类型，以及辅助定义的定义体，149 项均通过 `isDefEq`。按 PR 文件表顺序，定理数为 51、5、27、32、18，辅助定义数为 1、4、0、8、3；无清单外公开声明。候选五份原文件中指定禁用项零命中。单独对全部 133 条入库定理执行 `#print axioms`，5 条不依赖公理，其余 128 条的公理并集为 `propext`、`Classical.choice`、`Quot.sound`。

**第 5 项的其他事实及第 6 项。** Git 差分仅有指定五条 `A`，行数为 545、60、364、466、669，共 2104 行。五个 SHA-256 均与冻结清单及 PR 正文相同，四条冻结评论的代码块与对应原稿一致。四个证明分支头、四次合并的父提交及新增文件内容相符。追平前后 `formal_math` 树均为 `8cb504d643abb5989561772b7e2a069fd53daef5`，稳定 patch-id 相同；两次预检均复现正文的 `PRECHECK GREEN OK` 输出。四张票的结果评论分别记载第一级证出 56、27、27、18 条；#2592 的另 5 条移植及其名称与正文一致。收尾时 PR 正文未变，PR 头与远端 `main` 仍是上表两提交。

**第 7 项：未发现只换定理名而未引用的重复陈述。** 导入基线 127 个内容模块，对 2081 个公开定理常量筛查，完全展开后有三对类型相等。逐对用 `#check` 看主干签名、用 `#print` 看新证明：`overlapsList_nil` 直接用了 `Chan.Defs.Order.Bar.ordered`；`overlapsList_singleton` 写的是单元素尾表，`Chan.Proofs.InterfaceLaws.dualBar_overlaps` 写的是两个对偶区间；`mapBarEmb_eq_mapBar` 的右端是预处理器接口，而 `Chan.Defs.Path.mapBarEmb.eq_1` 的右端是区间构造式。后两对是定义展开后相等，不是仅改名字。主干 `Chan.Proofs.SegLand.hullInterval_extrema` 一次给出四个合取项，也不是新增的单个端点取值命题。

### 第 4、5 项：逐句替换

已对照五个文件的 174 处模块文档、分节标题和声明文档串。下列切点、修订量、小模型的区分实例均以 Lean 编译通过。

**[CutChainBasics.lean:8 至 10](https://github.com/Newchanlun/NewChanlun/blob/916353180ee9fe04fc55eadd01e1ed82776edb21/formal_math/Chan/Proofs/CutChainBasics.lean#L8-L10)**

原句：本模块基于 `Chan.Defs.Alt.CutChain` 定义单行块列表 `blocksOf`、跨行块列表 `allBlocks`
与相邻行三倍覆盖谓词 `ThreeFold`，并给出切点行块长度与端点界、跨行层状性、
`MultiAddress` 索引刻画与单调性，以及三倍覆盖下的块数界与深度界证明。

替换：本模块定义单行块列表 `blocksOf`、跨行块列表 `allBlocks` 与相邻行三倍覆盖谓词 `ThreeFold`，证明单行块数与端点界、跨行层状性和 `MultiAddress` 的索引性质。相邻行三倍覆盖给出相邻行块数界；若首行每块另至少跨三个原始段，则有逐层块数界；若所考察行还有块，则有深度界。

依据：`n = 1`、唯一切点行为 `[0,1]` 时，相邻行条件真、该行有一块，但数量界成为 `1 ≤ 0`，深度界成为 `3 ≤ 1`。第 649、660 行的首行条件不能省。

**[CutChainBasics.lean:29](https://github.com/Newchanlun/NewChanlun/blob/916353180ee9fe04fc55eadd01e1ed82776edb21/formal_math/Chan/Proofs/CutChainBasics.lean#L29)**

原句：相邻两行里，上一行的每个块至少覆盖下一行的三个块。

替换：按 `cuts.rows` 的顺序，后一行（上一级）的每个块，至少包含前一行（下一级）的三个块。

依据：第 31 至 32 行对 `p.2` 的块逐个量化，在 `p.1` 中计数。依序取 `[0,1,2,3]`、`[0,3]`，后一行的一块包含前一行的三块，反向不成立。

**[HistoryBasics.lean:213](https://github.com/Newchanlun/NewChanlun/blob/916353180ee9fe04fc55eadd01e1ed82776edb21/formal_math/Chan/Proofs/HistoryBasics.lean#L213)**

原句：修订量随延拓无界的例子：每个地址读出当前历史长度，追加一项就改写所有旧地址。

替换：对任意 `n`，可取长度为 `n` 的历史和地址表 `List.range n`。每个旧地址原读数为 `n`，追加一个 `()` 后变为 `n + 1`，恰好改写 `n` 个地址。

依据：第 214 至 218 行固定追加一项，随 `n` 改变的是历史和地址表。固定地址表时，第 182 行的定理给出上界 `addresses.length`；读数函数在 `k ≥ x.length` 时返回 `none`。

**[SymmetryBasics.lean:447 至 448](https://github.com/Newchanlun/NewChanlun/blob/916353180ee9fe04fc55eadd01e1ed82776edb21/formal_math/Chan/Proofs/SymmetryBasics.lean#L447-L448)**

原句：小模型归约：原域判定 `Φ` 与 `Fin (2 * n + 1)` 上的判定 `φ` 在端点序型相同的表上真假相同，
且 `φ` 对长度为 `n` 的小表都成立时，`Φ` 对原域上长度为 `n` 的表都成立。

替换：固定 `n`。若对原域中每张长度为 `n` 的表 `xs` 和小格上每张同端点序型的表 `ys`，都有 `Φ xs ↔ φ ys`，且 `φ` 对 `Fin (2 * n + 1)` 上每张长度为 `n` 的表都成立，则 `Φ` 对原域中每张长度为 `n` 的表都成立。

依据：第 451 行的 `hΦ` 只约束 `xs.length = n` 的输入。取 `n = 0`、`Φ xs := xs.length = 0`、`φ _ := True`，签名前提成立，但在同一张单项表上两者真假不同。

**PR 正文第 19 行，陈述的来源**

原句：每条公开定理的陈述先由主控（Claude Fable 5.2）写成草稿，经非作者（`gpt-6.2-astra`）做反例先行后冻结，冻结文件在孤立分支 `pack/w3-stmts` 的提交 `907fe04797fb00ff48ff659ed9ff2a50e3008b4b`，目录 `pack/w3-stmts/`：

替换：主控（Claude Fable 5.2）先起草 125 条陈述。非作者（`gpt-6.2-astra`）做反例核验与小模型设计评审后，主控按冻结评论修订草稿，并补入核验者给出的 5 个区间见证和评审补出的 3 条小模型陈述。冻结的 133 条见孤立分支 `pack/w3-stmts` 的提交 `907fe04797fb00ff48ff659ed9ff2a50e3008b4b`，目录 `pack/w3-stmts/`：

依据：四份立项草稿分别有 51、27、29、18 条。[#2590 冻结评论](https://github.com/Newchanlun/NewChanlun/issues/2590#issuecomment-7483658084)记载 5 个见证由核验者给出；[#2592 冻结评论](https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7483955044)另外补入 `common_bar_model`、`bar_natural_invariant`、`nonnatural_witness`，并注明连带放宽的宇宙层没有逐条另验。

**PR 正文第 37 行，联动更正作者归属**

原句：主控是陈述的作者，不是证明的作者。

替换：主控起草立项陈述、整理评审补项并冻结清单，没有编写本 PR 的入库证明。

依据：五个补充见证和三条小模型补项不能一并归为主控原创；第 32 行对五份移植证明的说明与 [#2592 结果评论](https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7484654240)一致。

### 观察，不计阻断

区间模块总述可以作合读，也可能让读者误以为有单独的多区间缺口命题。可用下面一句区分两者。

**[OrderIntervals.lean:9 至 11](https://github.com/Newchanlun/NewChanlun/blob/916353180ee9fe04fc55eadd01e1ed82776edb21/formal_math/Chan/Proofs/OrderIntervals.lean#L9-L11)**

原句：本模块在线性序价格载体上证明 `Bar` 的包含与严格升降、`NonemptyInterval` 互转、两区间与多区间的重叠和缺口、
交区间 `interInterval`、包络区间 `hullInterval`、相对位置 `relPos` 与 `RelPos.Holds` 以及单调预处理映射
`Quantizer.mapBar` 的性质，并定义相对位置标签交换函数 `relPosSwap`。

替换：本模块在线性序价格载体上证明区间包含与严格升降、`Bar` 与 `NonemptyInterval` 互转、两个区间的重叠与缺口、区间表的公共交和非空区间表的包络、相对位置及单调预处理映射的性质，并定义标签交换函数 `relPosSwap`。

依据：第 123 至 133 行的缺口命题取两个区间；第 217 至 336 行关于区间表的命题判公共交及包络。基线的 `gapUp`、`gapDown` 均为二元谓词。

