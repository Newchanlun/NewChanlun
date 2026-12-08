# FM-40a（#2624）证明阶梯第一级：任务书

你是票 #2624（FM-40a，仓库 `Newchanlun/NewChanlun`）的证明工位，做证明阶梯的第一级。用简体中文。本任务不需要问主控问题：有不确定的地方照任务书写的默认做法办并在回复里说明；需要等待的事自己轮询，不要发起提问后停下等待。票面：https://github.com/Newchanlun/NewChanlun/issues/2624 。

## 冻结件

孤立分支 `pack/w4-stmts` 提交 `2128f2267a8d7f89f070e3595f865651ce8cd38b`：

- `pack/w4-stmts/Fm40aFrozen.lean`：62 条 `theorem … := by sorry`，SHA-256 `811566176cfe6fca7b1d73b04f1bdb6c18ea05c806bc63cc7ccbebf4966ed793`。入库为 `formal_math/Chan/Proofs/ProxyKernel.lean`，命名空间照文件。
- `pack/w4-stmts/Fm40aWitnesses.lean`：3 条判例，SHA-256 `ad8f1cb616fd8a70e04f0be3cd3402cc8c6ccad11121ca7bd2114bd8bccb3337`。入库为 `formal_math/ChanTest/ProxyKernelWitnesses.lean`，命名空间照文件，证明体用 `decide` 或 `decide +kernel`。

取法：`gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/<文件>?ref=2128f2267a8d7f89f070e3595f865651ce8cd38b" -H "Accept: application/vnd.github.raw" > <文件>`；核对 SHA-256，对不上就停下报告。

反例先行的非作者报告在分支 `wip/fm-pre-research-mirror` 提交 `3467efa24f37c5776632586142e5e44d770cdb84` 的 `pre-research/fm-pre-w4-cex-fm40a/REPORT.md`，先读它：里面有逐条的前提实例、哪条能被哪个战术一步证完、以及与主干同题或可直接特化的定理清单（都 `#check` 过）。同题的直接引用主干定理来证，不另起炉灶；主干里是 `private` 的同题定理不能引用，照其思路重证。

两点补充。其一，`formal_math/Chan/Proxy/` 的三个文件不在声明锁里，本票照受锁模块对待：一个字节都不改，开工时核对它们在基线上的 SHA-256（`Ema.lean` `2b7a742c10651504540ed9a5230c26c6c9d914a94aa5a597deeaeed0a09bc1fd`，`MaArea.lean` `e4ed632a080a6b0cd51f8423a8df3c9d359c9ca692fde7ee5faeaef1f3d8e23f`，`Macd.lean` `b60ddb55cc8137b770580a564622eb34c6c4dfc57fdd1ed8932efb914c5d10ec`），交卷前再核一次并写进回复。其二，报告指出 `abs_dif_le_bound` 的 `atZero` 分支里 `0 < oldCount` 不能删（有内核反例），证明时照冻结签名用这个前提；主干同题的两条 `Chan.Proofs.DivergenceCloseout.maAvgForce_eq_abs_signed_of_sameSide`、`maSignedArea_eq_endpointDiff` 可直接引用。

## 铁规

1. 每条定理与判例的名字、绑定元（名字、次序、显隐）与类型须与冻结件逐条一致；辅助定义的定义体照抄。可以加 `private` 辅助引理；入库文件里不加冻结件以外的公开声明。文件头的 `module`、`public import`、`@[expose] public section` 与 `variable` 行照冻结件，按需增加 `import`（只导入用到的子模块，不写 `import Mathlib`）。辅助定义放 `@[expose] public section`，定理放 `public section`，写法照 `formal_math/Chan/Proofs/` 里现有文件。
2. 证不出不改陈述。每条至多认真试两轮；仍证不出就不放进入库文件（入库文件里不得有 `sorry`），在回复里按「不可证报告」写：定理名、卡住的子目标（贴 Lean 的目标状态）、试过的策略、是否怀疑陈述为假（给反例候选与它的 `decide` 结果）。
3. 禁用 `axiom`、`sorry`、`admit`、`native_decide`、`unsafe`、`extern`、`implemented_by`、`partial`、局部 `set_option linter`、`#eval`。Mathlib 名称先 `#check` 再用。
4. 只新增上面两个入库文件，并在需要时把它们登记进对应的聚合入口（照现有 `Chan/Proofs`、`ChanTest` 文件是怎么被 `formal_math/Chan.lean` 等入口导入的来做，先读入口再动）。不改 `formal_math/Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`、`Chan/Audit/`、`statement-lock.json`、`formalization.yaml`、`HISTORY.md`、`lakefile.toml`、`lake-manifest.json`、`lean-toolchain`，不改主干已有的证明与测试文件，不碰 `formal_math/` 以外的文件，严禁触碰旧目录 `formal/`。
5. 文档串：冻结件里已有的照抄；新写的只用一两句如实转述该声明的前提与结论。不写概括句，不写「全部」「均」「仅当」「最小」「主干已有」「本 PR」这类词，不新增课行号。充分条件不写成必要条件，带前提的不写成无条件。

## 检出与分支

- 你在 Mac（Apple Silicon）上，起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不要在里面做任何写操作。工作目录自己建：在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-l1-fm40a/` 里做无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），之后全部在这个克隆里做。不下载整仓压缩包。
- 上一轮同任务的工位开工约七分钟后被主控停掉，没有提交也没有推送。它的工作树还在 `/Users/silencehan/.t3/worktrees/NewChanlun/proof-fm-w4-fm40a-proxy-c4702b35f3ed8fcb`，里面可能有没提交的草稿（入库文件的半成品）。可以只读地看一眼，有用就把草稿内容抄到你自己的克隆里当起点，抄来的每条证明都要自己重新编过；不要在那个目录里做任何写操作，也不要在里面跑构建。没有可用内容就从头做。
- 只读且不得修改：主检出（也不得在其中 `git fetch` 或建工作树）、`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不跑 `cargo`、`rustc`。
- 从 `origin/main` 当时的头建分支 `proof/fm-w4-fm40a-proxy-kernel`；主干须含提交 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`（`git merge-base --is-ancestor` 核一下），把基线提交号记下来。
- 提交身份一律 `-c user.name="逢亮" -c user.email="221749430+xy7365527-lang@users.noreply.github.com"`。提交说明用中文，首行形如 `proof(formal_math): #2624 M16a 指数均线与 MACD 的核恒等式、定态与零轴回拉界`，末行写 `作者模型：gemini-4-neon。`。每证完一批就提交一次；任务可能被打断后续跑，续跑时先清点检出与任务目录里已有的东西再接着做。
- 完成后把分支推到 `origin`。不开 PR，不合入，不评论或改动任何 issue 与 PR。

## 编译

- 先 `df -h` 写进回复。在 OrbStack 的 Linux 里用 Lean 4.36.0。依赖照基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」办；空间不够拷独占副本时把只读金源以只读方式挂给本任务的 `formal_math/.lake/packages`，在回复里写明用的是哪一种，收尾卸载并清理。Lake 若要写依赖目录或开始编译 Mathlib，立刻中止并报告。严禁从源码编译 Mathlib。
- 外置盘 `/Volumes/AgentStorage` 只剩约 21 GiB：上面只放任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm40a`（报告、日志、脚本），构建产物放 Orb 原生盘。
- 开发时用 `lake build --wfail <目标模块>` 循环。交卷前在分支头上跑一次全包 `lake build --wfail`（内存紧就把 `LEAN_NUM_THREADS` 调到 4 或更低），退出码须为 0。本任务不跑七步闸门。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；后台任务没结束前不结束回合。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-l1-fm40a"` 并回报镜像提交。

## 回复

直接写在回复正文里（主控跨机读不到 Mac 的路径）：逐条表（定理名、结果、证明行数、第几轮）与统计（62 条里证出几条，3 条判例过了几条）；每条未证出项的不可证报告；分支名、头提交、基线提交、两个入库文件各自的行数、全包 `lake build --wfail` 的退出码、依赖方式、镜像提交。最后一行写 `RESULT: proof/fm-w4-fm40a-proxy-kernel，<头 SHA>，证出 <数>/62，判例 <数>/3，lake build --wfail 退出 <码>`。所有输出不用破折号，不用装饰性表情符号，不打印任何凭据。
