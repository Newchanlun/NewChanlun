**结论：BLOCK。唯一阻断项是 PR 正文第 15 行把 `private abbrev` 写成了 `private def`。** 第一轮要求的五处文档串和两处正文均已逐字改正。本轮七步闸门全绿，149 项公开声明与冻结原稿核同。

核验者：非作者独立进程，`gpt-6.2-astra`，`xhigh`。

| 绑定项 | 核验值 |
|---|---|
| head_sha | `09315a3c1862ce5947233cebb954d99804fa5e6f` |
| base_sha | `cf482eae3b411769f6e7de4813453fdbf59e94ec` |
| base_branch | `main` |
| 候选分支 | `proof/fm-w3-foundation-batch1` |
| 重算的稳定 patch-id | `3a3d853a82e213ee043517163842a48082b2e613` |

**第 5 项，完整逐句替换清单：仅一句。**

原句：`SymmetryBasics.lean` 另有 1 个 `private def`。

替换：`SymmetryBasics.lean` 另有 1 个私有缩写 `rank`（`private abbrev`）。

依据：[SymmetryBasics.lean 第 232 行](https://github.com/Newchanlun/NewChanlun/blob/09315a3c1862ce5947233cebb954d99804fa5e6f/formal_math/Chan/Proofs/SymmetryBasics.lean#L232) 写的是 `private abbrev rank (l : List P) (a : P) := l.countP (fun p => decide (p < a))`。五个文件中，`private def` 为 0 处，`private abbrev` 为 1 处。第 15 行的下一句说公开定理共 133 条，计数正确，保留原句。此项只需改 PR 正文。

**第 1 项：七步闸门。** Apple Silicon Mac，Orb Ubuntu 25.10 aarch64，Lean 4.36.0。从独立完整克隆的绑定基线，以干净环境和 `python3 -I` 启动基线的 `run.py`。依赖为外置 APFS 独占克隆，工作目录为 3 GiB 内存盘，整组内存硬限 10 GiB。一次串行跑完，退出码 0。

| 步骤 | 结果 | 本轮实测 |
|---|---|---|
| 1 预检 | GREEN，0.6 秒 | `role=proof` |
| 2 取料 | GREEN，5.8 秒 | 840 个受信文件，132 个内容模块，9 个依赖，1519 棵 Git 树 |
| 3 构建审计器 | GREEN，4.9 秒 | 基线审计器构建成功 |
| 4 文件头 | GREEN，0.1 秒 | 132 个文件头 |
| 5 源码形状 | GREEN，179.6 秒 | 35 组，5441 条命令，1764 个外部模块通过只读缓存核验 |
| 6 构建 | GREEN，129.6 秒 | 132 个模块均有产物；`Build completed successfully (3812 jobs).` |
| 7 环境与声明锁 | GREEN，8.6 秒 | 132 个模块，3564 条锁行 |

**第 2、3 项：类型、定义体和公理。** 从冻结提交 `907fe04797fb00ff48ff659ed9ff2a50e3008b4b` 提取五份原稿，仅给命名空间加前缀以便同场导入。用项目的隐式参数选项编译原稿，与本轮第 6 步产物逐名比较：宇宙参数数目相同，参数重命名后用 Lean `isDefEq` 比完整类型，16 个辅助定义另比定义体。133 条定理、16 个辅助定义全部核同，无清单外公开声明。五个候选文件中，指定禁用项及 `set_option` 均零命中。逐条执行 133 次 `#print axioms`，5 条无公理，其余 128 条的公理并集是 `propext`、`Classical.choice`、`Quot.sound`。

**返修差分及第 4、6 项。** 绑定基线到新头只有正文表中五条新增路径，没有改已有文件。新头的唯一父提交是 `916353180ee9fe04fc55eadd01e1ed82776edb21`。从[第一轮实贴评论](https://github.com/Newchanlun/NewChanlun/pull/2600#issuecomment-7485286856)提取原句及替换句，在父提交上作五处替换，所得五个文件与新头逐字节相同。差分为四个文件增 5 行、删 10 行；签名、定义体、证明体及其余 169 处文档均未变。五处新句的核对结果如下：

| 新头位置 | 对应签名或定义体 |
|---|---|
| `CutChainBasics:8` | 第 637 至 660 行区分三层结论：相邻行块数界用 `ThreeFold`；逐层界另需首行每块至少跨三段；深度界再需所考察行非空。 |
| `CutChainBasics:27` | 第 28 至 30 行对后一行 `p.2` 的每块量化，在前一行 `p.1` 中数被它包含的块，要求至少三个。 |
| `HistoryBasics:213` | 第 214 至 231 行取 `List.replicate n ()` 和 `List.range n`；追加一个 `()` 后，这 `n` 个旧地址的读数都由 `n` 变为 `n + 1`。 |
| `SymmetryBasics:447` | 第 448 至 452 行的 `hΦ` 只约束长度为 `n` 的原表；`hsmall` 与结论也都固定该长度。 |
| `OrderIntervals:9` | 第 122 至 131 行的缺口命题取两个区间；第 216、287 行判区间表公共交，第 295 至 332 行的包络有首区间；第 397 行定义 `relPosSwap`。 |

**第 5 项其余事实。** 按正文表序，五个文件行数为 543、60、364、465、667，共 2099；公开定理为 51、5、27、32、18；公开辅助定义为 1、4、0、8、3；私有定理为 8、0、1、7、20。五份冻结文件重算的 SHA-256 与正文表及冻结清单一致，代码与对应冻结评论一致。正文第 19、37 行均逐字采用第一轮替换句。

四张票的立项草稿分别为 51、27、29、18 条，共 125 条。[#2590 冻结记录](https://github.com/Newchanlun/NewChanlun/issues/2590#issuecomment-7483658084)记载新增 5 个区间见证，[#2592 冻结记录](https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7483955044)记载新增 3 条小模型陈述。三级执行者与 [#2293 裁定](https://github.com/Newchanlun/NewChanlun/issues/2293#issuecomment-7483286679)一致。按 #2590、#2591、#2592、#2593 的结果评论，第一级分别证出 56、27、27、18 条，无升级；正文转述的请求模型、档位、提供方回报模型及 [#2592 的五个移植名与草稿出处](https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7484654240)均与票上记录一致。

四个证明分支头与正文一致；四次合并各自只引入该分支的新文件，内容与分支头相同。追平所并入的主干差分仅有 `.github/` 下三个文件。追平前后 `formal_math` 子树均为 `8cb504d643abb5989561772b7e2a069fd53daef5`，稳定 patch-id 均为 `b811ac34ccf7fd8f5be46d90a9f46fc2c21e22b3`；返修后子树为 `31018d4dbed59dc707102024d9937459c507774f`。三个提交 `65eb279c`、`91635318`、`09315a3c` 的完整预检输出均逐字复现。旧树的第一轮构建日志记录 3812 jobs。对新头另以断网、只读依赖重放正文列出的五目标 `lake build --wfail`，退出 0，1755 jobs。SafeCode 当时的本机操作与沙箱限制是主控自述，本轮复现运行在 Orb。

**第 7 项。** 基线相同，133 条定理的签名和证明体均未改，沿用第一轮对基线 127 个模块、2081 个公开定理常量的核对。完全展开后同型的三对中，`overlapsList_nil` 已引用 `Bar.ordered`；另两对分别是单元素尾表与对偶区间、预处理映射与区间构造式。未发现同一陈述漏引主干定理。

**观察。** 收尾时 PR 头和正文与开工快照相同。远端 `main` 已到 `5a6ab76810cb223acaecc37c12d44b7bb241a74c`，比绑定基线前进 1 个提交。主干前进不计入本轮阻断项。

