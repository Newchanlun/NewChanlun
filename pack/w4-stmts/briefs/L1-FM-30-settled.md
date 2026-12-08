# FM-30（#2623）已落定项的确认延迟：证明阶梯第一级任务书

你是票 #2623（FM-30）追加项「最小确认延迟」的证明工位，做证明阶梯的第一级。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2623 （追加项在评论 7502982497）。用简体中文。本任务不需要问主控问题：有不确定的地方照任务书写的默认做法办并在回复里说明；需要等待的事自己轮询，不要发起提问后停下等待。

## 冻结件

孤立分支 `pack/w4-stmts` 提交 `f81df3387696f5150830595359090e9ca9c735c9`：

- `pack/w4-stmts/Fm30SettledFrozen.lean`：4 条 `theorem … := by sorry`（`fm30SettledRangeAtEnd_causal_one`、`fm30SettledRangeAtEnd_not_causal_zero`、`fm30Settled_getElem_append`、`fm30Settled_getElem_end_window`）加读数定义 `fm30SettledRangeAtEnd`，SHA-256 `2ae6643bd40e403b815bd04c9b42ef6e6c437ec01ce58777b3a64f1e6f7a57dc`。入库为 `formal_math/Chan/Proofs/KlineBasicsSettled.lean`，命名空间照文件。
- `pack/w4-stmts/Fm30SettledWitnesses.lean`：4 条见证，证明体已写完，SHA-256 `b5451b9f87f3c39ed45abe186b9cc5a2fde988b419090c06d3cd6962b006e5de`。入库为 `formal_math/ChanTest/KlineBasicsSettledWitnesses.lean`；它导入的是草稿模块名 `Chan.Proofs.Fm30SettledStmts`，把那一行导入改成 `Chan.Proofs.KlineBasicsSettled`，其余一个字都不改，并在回复里写明改了哪一行。

取法：`gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/<文件>?ref=f81df3387696f5150830595359090e9ca9c735c9" -H "Accept: application/vnd.github.raw" > <文件>`；核对 SHA-256，对不上就停下报告。

两份报告都在分支 `wip/fm-pre-research-mirror`，先读：起草报告 `pre-research/fm-pre-w4-draft-fm30-settled/REPORT.md`（提交 `ef4db5e22584c96565f69f522b1c54ce3a45c988`，有每条的推导来路）；非作者反例先行 `pre-research/fm-pre-w4-cex-fm30-settled/REPORT.md`（提交 `a382efedb275ec7c57100ee4d2efd1b119b37183`，有读数无歧义的论证、两边有值且相等的参数化实例族，以及同目录 `CheckNecessity.lean` 里 `check_s3_direct`：第 3 条由 `klineNormalize_dropLast_prefix` 与 `klineNormalize_length_mono` 约 15 行推出的写法，可以照它的思路证）。

提示。读数 `fm30SettledRangeAtEnd` 用 `find?` 取去尾输出里来源末端等于 `i` 的项；这样的项至多一个，由 `klineNormalize_source_chain`（相邻项 `a.source.last + 1 = b.source.first`）与跨度有序推出来源末端严格增。一步因果那条用追加一根的续算定理 `klineNormalize_snoc_of_inclusion`、`klineNormalize_snoc_of_not_inclusion` 与 `klineNormalize_getLast_source`：互不包含时才新增落定项，旧末项的来源末端正是追加前长度减一。零步不成立那条从 `[Nontrivial P]` 取两个不同价位搭两根单点 K 线。

## 铁规

1. 每条定理与判例的名字、绑定元（名字、次序、显隐）与类型须与冻结件逐条一致；辅助定义的定义体照抄。可以加 `private` 辅助引理；入库文件里不加冻结件以外的公开声明。文件头的 `module`、`public import`、`@[expose] public section` 与 `variable` 行照冻结件，按需增加 `import`（只导入用到的子模块，不写 `import Mathlib`）。辅助定义放 `@[expose] public section`，定理放 `public section`，写法照 `formal_math/Chan/Proofs/` 里现有文件。
2. 证不出不改陈述。每条至多认真试两轮；仍证不出就不放进入库文件（入库文件里不得有 `sorry`），在回复里按「不可证报告」写：定理名、卡住的子目标（贴 Lean 的目标状态）、试过的策略、是否怀疑陈述为假（给反例候选与它的 `decide` 结果）。
3. 禁用 `axiom`、`sorry`、`admit`、`native_decide`、`unsafe`、`extern`、`implemented_by`、`partial`、局部 `set_option linter`、`#eval`。Mathlib 名称先 `#check` 再用。
4. 只新增上面两个入库文件，并在需要时把它们登记进对应的聚合入口（照现有 `Chan/Proofs`、`ChanTest` 文件是怎么被 `formal_math/Chan.lean` 等入口导入的来做，先读入口再动）。不改 `formal_math/Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`、`Chan/Audit/`、`statement-lock.json`、`formalization.yaml`、`HISTORY.md`、`lakefile.toml`、`lake-manifest.json`、`lean-toolchain`，不改主干已有的证明与测试文件，不碰 `formal_math/` 以外的文件，严禁触碰旧目录 `formal/`。
5. 文档串：冻结件里已有的照抄；新写的只用一两句如实转述该声明的前提与结论。不写概括句，不写「全部」「均」「仅当」「最小」「主干已有」「本 PR」这类词，不新增课行号。充分条件不写成必要条件，带前提的不写成无条件。

## 检出与分支

- 你在 Mac（Apple Silicon）上，起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不要在里面做任何写操作。工作目录自己建：在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-l1-fm30-settled/` 里做无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），之后全部在这个克隆里做。不下载整仓压缩包。
- 只读且不得修改：主检出（也不得在其中 `git fetch` 或建工作树）、`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不跑 `cargo`、`rustc`。
- 冻结陈述导入的 `Chan.Proofs.KlineBasics` 还没进主干，在分支 `proof/fm-w4-fm30-delay` 头 `9b1485cd636c019c196054e8e16142b9d6965c49` 上（它在 `proof/fm-w4-fm30-kline-basics` 之上又新增了 `KlineBasicsDelay.lean` 与 `KlineBasicsDelayWitnesses.lean`）。从这个提交建分支 `proof/fm-w4-fm30-settled`，在上面做。只新增两个入库文件，不改这条分支上已有的四个文件。
- 提交身份一律 `-c user.name="逢亮" -c user.email="221749430+xy7365527-lang@users.noreply.github.com"`。提交说明用中文，首行形如 `proof(formal_math): #2623 K 线包含规范化的确认延迟：已落定项的值域一步确认、零步不够`，末行写 `作者模型：gemini-4-neon。`。每证完一条就提交一次；任务可能被打断后续跑，续跑时先清点检出与任务目录里已有的东西再接着做。
- 完成后把分支推到 `origin`。不开 PR，不合入，不评论或改动任何 issue 与 PR。

## 编译

- 先 `df -h` 写进回复。在 OrbStack 的 Linux 里用 Lean 4.36.0。依赖照基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」办；空间不够拷独占副本时把只读金源以只读绑定挂载的方式挂给本任务的 `formal_math/.lake/packages`，在回复里写明用的是哪一种，收尾卸载并清理。Lake 若要写依赖目录或开始编译 Mathlib，立刻中止并报告。严禁从源码编译 Mathlib。
- 外置盘 `/Volumes/AgentStorage` 只剩约 21 GiB：上面只放任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm30-settled`（报告、日志、脚本），构建产物放 Orb 原生盘。
- 开发时用 `lake build --wfail <目标模块>` 循环。交卷前在分支头上跑一次全包 `lake build --wfail`（内存紧就把 `LEAN_NUM_THREADS` 调到 4 或更低），退出码须为 0。本任务不跑七步闸门。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；后台任务没结束前不结束回合。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-l1-fm30-settled"` 并回报镜像提交。

## 回复

直接写在回复正文里（主控跨机读不到 Mac 的路径）：逐条表（定理名、结果、证明行数、第几轮）与统计（4 条里证出几条，4 条见证过了几条）；每条未证出项的不可证报告；分支名、头提交、你自己那几个提交的 SHA、两个入库文件各自的行数、见证文件改了哪一行（没改就写没改）、全包 `lake build --wfail` 的退出码、依赖方式、镜像提交。最后一行写 `RESULT: proof/fm-w4-fm30-settled，<头 SHA>，证出 <数>/4，见证 <数>/4，lake build --wfail 退出 <码>`。所有输出不用破折号，不用装饰性表情符号，不打印任何凭据。
