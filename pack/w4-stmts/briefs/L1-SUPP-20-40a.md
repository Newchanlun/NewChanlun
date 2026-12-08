# FM-20（#2622）与 FM-40a（#2624）补充陈述：证明阶梯第一级任务书

你是票 #2622（FM-20）与 #2624（FM-40a）补充陈述的证明工位，做证明阶梯的第一级。仓库 `Newchanlun/NewChanlun`。用简体中文。本任务不需要问主控问题：有不确定的地方照任务书写的默认做法办并在回复里说明；需要等待的事自己轮询，不要发起提问后停下等待。

## 冻结件

孤立分支 `pack/w4-stmts` 提交 `32f51f687f5b6de6646996296cf0defd99c5e0f3`：

- `pack/w4-stmts/Fm20SuppFrozen.lean`：2 条 `theorem … := by sorry`（`centerMapEmb_dual`、`centerMapEmb_undual_dual_dual`）加辅助定义，SHA-256 `af9603f736c4f8ccd3611ecb018d3a709d25ea48da24e48e7680134784177c2d`。入库为 `formal_math/Chan/Proofs/CenterBasicsDual.lean`，命名空间照文件（`Chan.Proofs.CenterBasics`）。
- `pack/w4-stmts/Fm40aSuppFrozen.lean`：5 条 `theorem … := by sorry`（两条同色柱组等价、二阶差分核式、标准核和为 56、首值播种匀速暂态）加辅助定义，SHA-256 `3b8784b85feaca80ce399436e47da61e8fb2b4cfd826abdfbf8de6474c9d0a79`。入库为 `formal_math/Chan/Proofs/ProxyKernelMacd.lean`，命名空间照文件（`Chan.Proofs.ProxyKernel`）。
- `pack/w4-stmts/Fm40aSuppWitnesses.lean`：2 条判例，证明体已写完，SHA-256 `db50b4c61433e663518bfb65a5d439ec067f2c23da9322dc3c5232eae4fdc144`。原样入库为 `formal_math/ChanTest/ProxyKernelMacdWitnesses.lean`，一个字都不改。

取法：`gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/<文件>?ref=32f51f687f5b6de6646996296cf0defd99c5e0f3" -H "Accept: application/vnd.github.raw" > <文件>`；核对 SHA-256，对不上就停下报告。

两份报告都在分支 `wip/fm-pre-research-mirror`，先读：起草报告 `pre-research/fm-pre-w4-supp-20-40a/REPORT.md`（提交 `cf33652de38b846fafd698e4da008345c3d4714a`，有每条的算例与推导来路）；非作者反例先行 `pre-research/fm-pre-w4-cex-supp-20-40a/REPORT.md`（提交 `ff64cf77b97a53c8d5b5e72a820caea863be4b15`，有退化处的核对、`1 < p.signal` 不能删的反例、二阶差分核在时刻 0、1、2 的下标对齐）。

提示。平柱切组与不切组两条等价式并列是有意的，两条都证。`macdSecondDiffKernel_hasSum_standard` 是实数上的 `HasSum`，核是有理数列转实数：先把核写成几条几何级数的线性组合再用 Mathlib 的几何级数求和，Mathlib 名称先 `#check`。证明分支里已有的 `emaSeq_kernel`、`emaSeq_linear_firstValue`、`macdSeq_dif`、`macdSeq_dea`、`macdSeq_hist`、`macdSeq_hist_pos_iff` 等可直接用。`formal_math/Chan/Proxy/` 三个文件一个字节都不改，交卷前核对它们的 SHA-256 与基线一致（`Ema.lean` `2b7a742c10651504540ed9a5230c26c6c9d914a94aa5a597deeaeed0a09bc1fd`，`MaArea.lean` `e4ed632a080a6b0cd51f8423a8df3c9d359c9ca692fde7ee5faeaef1f3d8e23f`，`Macd.lean` `b60ddb55cc8137b770580a564622eb34c6c4dfc57fdd1ed8932efb914c5d10ec`）。

## 铁规

1. 每条定理与判例的名字、绑定元（名字、次序、显隐）与类型须与冻结件逐条一致；辅助定义的定义体照抄。可以加 `private` 辅助引理；入库文件里不加冻结件以外的公开声明。文件头的 `module`、`public import`、`@[expose] public section` 与 `variable` 行照冻结件，按需增加 `import`（只导入用到的子模块，不写 `import Mathlib`）。辅助定义放 `@[expose] public section`，定理放 `public section`，写法照 `formal_math/Chan/Proofs/` 里现有文件。
2. 证不出不改陈述。每条至多认真试两轮；仍证不出就不放进入库文件（入库文件里不得有 `sorry`），在回复里按「不可证报告」写：定理名、卡住的子目标（贴 Lean 的目标状态）、试过的策略、是否怀疑陈述为假（给反例候选与它的 `decide` 结果）。
3. 禁用 `axiom`、`sorry`、`admit`、`native_decide`、`unsafe`、`extern`、`implemented_by`、`partial`、局部 `set_option linter`、`#eval`。Mathlib 名称先 `#check` 再用。
4. 只新增上面三个入库文件，并在需要时把它们登记进对应的聚合入口（照现有 `Chan/Proofs`、`ChanTest` 文件是怎么被 `formal_math/Chan.lean` 等入口导入的来做，先读入口再动）。不改 `formal_math/Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`、`Chan/Audit/`、`statement-lock.json`、`formalization.yaml`、`HISTORY.md`、`lakefile.toml`、`lake-manifest.json`、`lean-toolchain`，不改主干已有的证明与测试文件，不碰 `formal_math/` 以外的文件，严禁触碰旧目录 `formal/`。
5. 文档串：冻结件里已有的照抄；新写的只用一两句如实转述该声明的前提与结论。不写概括句，不写「全部」「均」「仅当」「最小」「主干已有」「本 PR」这类词，不新增课行号。充分条件不写成必要条件，带前提的不写成无条件。

## 检出与分支

- 你在 Mac（Apple Silicon）上，起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不要在里面做任何写操作。工作目录自己建：在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-l1-supp-20-40a/` 里做无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），之后全部在这个克隆里做。不下载整仓压缩包。
- 只读且不得修改：主检出（也不得在其中 `git fetch` 或建工作树）、`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不跑 `cargo`、`rustc`。
- 补充陈述导入的两个模块还没进主干，在两个证明分支上：`proof/fm-w4-fm20-center-basics` 头 `130bb38e6ed8d9d2e506a44f45c12b4ce156a8f5`，`proof/fm-w4-fm40a-proxy-kernel` 头 `745259cd300ec6a11c1107604278fb275f2c00fb`，基线都是主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`。从基线提交 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 建分支 `proof/fm-w4-supp-20-40a`，依次 `git merge --no-ff` 这两个证明分支头（它们各只新增两个文件，互不相交，不会冲突；合并提交也用下面的提交身份），再在上面做。你自己的改动放在合并之后的提交里，只新增三个入库文件，不改两个证明分支带来的四个文件。
- 提交身份一律 `-c user.name="逢亮" -c user.email="221749430+xy7365527-lang@users.noreply.github.com"`。提交说明用中文，首行形如 `proof(formal_math): #2622 #2624 中枢对偶与换价交换、MACD 同色柱组、二阶差分核与匀速暂态`，末行写 `作者模型：gemini-4-neon。`。每证完一批就提交一次；任务可能被打断后续跑，续跑时先清点检出与任务目录里已有的东西再接着做。
- 完成后把分支推到 `origin`。不开 PR，不合入，不评论或改动任何 issue 与 PR。

## 编译

- 先 `df -h` 写进回复。在 OrbStack 的 Linux 里用 Lean 4.36.0。依赖照基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」办；空间不够拷独占副本时把只读金源以只读方式挂给本任务的 `formal_math/.lake/packages`，在回复里写明用的是哪一种，收尾卸载并清理。Lake 若要写依赖目录或开始编译 Mathlib，立刻中止并报告。严禁从源码编译 Mathlib。
- 外置盘 `/Volumes/AgentStorage` 只剩约 21 GiB：上面只放任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-supp-20-40a`（报告、日志、脚本），构建产物放 Orb 原生盘。
- 开发时用 `lake build --wfail <目标模块>` 循环。交卷前在分支头上跑一次全包 `lake build --wfail`（内存紧就把 `LEAN_NUM_THREADS` 调到 4 或更低），退出码须为 0。本任务不跑七步闸门。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；后台任务没结束前不结束回合。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-l1-supp-20-40a"` 并回报镜像提交。

## 回复

直接写在回复正文里（主控跨机读不到 Mac 的路径）：逐条表（定理名、结果、证明行数、第几轮）与统计（7 条里证出几条，2 条判例过了几条）；每条未证出项的不可证报告；分支名、头提交、你自己那几个提交的 SHA、三个入库文件各自的行数、全包 `lake build --wfail` 的退出码、依赖方式、`Chan/Proxy/` 三文件的 SHA-256、镜像提交。最后一行写 `RESULT: proof/fm-w4-supp-20-40a，<头 SHA>，证出 <数>/7，判例 <数>/2，lake build --wfail 退出 <码>`。所有输出不用破折号，不用装饰性表情符号，不打印任何凭据。
