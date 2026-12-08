# FM-30（#2623）最小确认延迟：证明阶梯第一级任务书

你是票 #2623（FM-30）追加项「最小确认延迟」的证明工位，做证明阶梯的第一级。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2623 （追加项在评论 7502982497）。用简体中文。本任务不需要问主控问题：有不确定的地方照任务书写的默认做法办并在回复里说明；需要等待的事自己轮询，不要发起提问后停下等待。

## 冻结件

孤立分支 `pack/w4-stmts` 提交 `52d11a5c4f5a09d74bf3814d62913ed932c5b9e0`：

- `pack/w4-stmts/Fm30DelayFrozen.lean`：4 条 `theorem … := by sorry`（`fm30DelayOwnerAt_causal_zero`、`fm30DelayRangeAt_unbounded`、`fm30DelaySpanAt_unbounded`、`fm30DelayOutputCount_unbounded`）加四个读数的辅助定义，SHA-256 `df3c838f6b95c91353d074db38aac66edfe1c4e6c8e69ed0f0cd7d3a0125febc`。入库为 `formal_math/Chan/Proofs/KlineBasicsDelay.lean`，命名空间照文件。
- `pack/w4-stmts/Fm30DelayWitnesses.lean`：4 条见证，证明体已写完，SHA-256 `cbb72769e487d2563d8196e92c953db28d6fb60b3889e0d1c257a59b2ec67c18`。入库为 `formal_math/ChanTest/KlineBasicsDelayWitnesses.lean`；它若导入的是草稿模块名，把那一行导入改成 `Chan.Proofs.KlineBasicsDelay`，其余一个字都不改，并在回复里写明改了哪一行。

取法：`gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/<文件>?ref=52d11a5c4f5a09d74bf3814d62913ed932c5b9e0" -H "Accept: application/vnd.github.raw" > <文件>`；核对 SHA-256，对不上就停下报告。

两份报告都在分支 `wip/fm-pre-research-mirror`，先读：起草报告 `pre-research/fm-pre-w4-draft-fm30-delay/REPORT.md`（提交 `cc17460423be082d9fc2b5d3fe339341205ae327`，有 `DelayedCausal` 的确切读法与三条否定陈述可随 `k` 拉长的见证历史族）；非作者反例先行 `pre-research/fm-pre-w4-cex-fm30-delay/REPORT.md`（提交 `eaef956aa20d8ae80aba2ddb742bf93362c201ce`，写明每条否定陈述被改写的是哪一根已有合并项）。

提示。三条「无界」陈述对任意 `k` 全称：按报告里的见证历史族对 `k` 构造具体历史（长度随 `k` 增长），再用 `KlineBasics.lean` 里追加一根的续算定理 `klineNormalize_snoc_of_inclusion`、`klineNormalize_snoc_of_not_inclusion` 等对长度归纳算出规范化结果，不要指望 `decide` 处理带参数 `k` 的历史。零延迟那条用前缀稳定与来源跨度的定理。`[Nontrivial P]`、`[Nonempty P]` 这两个前提照冻结签名用，从中取出两个不同的价格或一个价格来搭见证历史。

## 铁规

1. 每条定理与判例的名字、绑定元（名字、次序、显隐）与类型须与冻结件逐条一致；辅助定义的定义体照抄。可以加 `private` 辅助引理；入库文件里不加冻结件以外的公开声明。文件头的 `module`、`public import`、`@[expose] public section` 与 `variable` 行照冻结件，按需增加 `import`（只导入用到的子模块，不写 `import Mathlib`）。辅助定义放 `@[expose] public section`，定理放 `public section`，写法照 `formal_math/Chan/Proofs/` 里现有文件。
2. 证不出不改陈述。每条至多认真试两轮；仍证不出就不放进入库文件（入库文件里不得有 `sorry`），在回复里按「不可证报告」写：定理名、卡住的子目标（贴 Lean 的目标状态）、试过的策略、是否怀疑陈述为假（给反例候选与它的 `decide` 结果）。
3. 禁用 `axiom`、`sorry`、`admit`、`native_decide`、`unsafe`、`extern`、`implemented_by`、`partial`、局部 `set_option linter`、`#eval`。Mathlib 名称先 `#check` 再用。
4. 只新增上面两个入库文件，并在需要时把它们登记进对应的聚合入口（照现有 `Chan/Proofs`、`ChanTest` 文件是怎么被 `formal_math/Chan.lean` 等入口导入的来做，先读入口再动）。不改 `formal_math/Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`、`Chan/Audit/`、`statement-lock.json`、`formalization.yaml`、`HISTORY.md`、`lakefile.toml`、`lake-manifest.json`、`lean-toolchain`，不改主干已有的证明与测试文件，不碰 `formal_math/` 以外的文件，严禁触碰旧目录 `formal/`。
5. 文档串：冻结件里已有的照抄；新写的只用一两句如实转述该声明的前提与结论。不写概括句，不写「全部」「均」「仅当」「最小」「主干已有」「本 PR」这类词，不新增课行号。充分条件不写成必要条件，带前提的不写成无条件。

## 检出与分支

- 你在 Mac（Apple Silicon）上，起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不要在里面做任何写操作。工作目录自己建：在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-l1-fm30-delay/` 里做无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），之后全部在这个克隆里做。不下载整仓压缩包。
- 只读且不得修改：主检出（也不得在其中 `git fetch` 或建工作树）、`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不跑 `cargo`、`rustc`。
- 冻结陈述导入的 `Chan.Proofs.KlineBasics` 还没进主干，在分支 `proof/fm-w4-fm30-kline-basics` 头 `6f8fc4e49a3e7c6f7fbe2ec6d66be443786643f8` 上（基线是主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`，只新增两个文件）。从这个提交建分支 `proof/fm-w4-fm30-delay`，在上面做。只新增两个入库文件，不改 `KlineBasics.lean` 与 `KlineBasicsWitnesses.lean`。
- 提交身份一律 `-c user.name="逢亮" -c user.email="221749430+xy7365527-lang@users.noreply.github.com"`。提交说明用中文，首行形如 `proof(formal_math): #2623 K 线包含规范化的确认延迟：归属下标零延迟，值域、来源跨度与根数延迟无界`，末行写 `作者模型：gemini-4-neon。`。每证完一条就提交一次；任务可能被打断后续跑，续跑时先清点检出与任务目录里已有的东西再接着做。
- 完成后把分支推到 `origin`。不开 PR，不合入，不评论或改动任何 issue 与 PR。

## 编译

- 先 `df -h` 写进回复。在 OrbStack 的 Linux 里用 Lean 4.36.0。依赖照基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」办；空间不够拷独占副本时把只读金源以只读绑定挂载的方式挂给本任务的 `formal_math/.lake/packages`，在回复里写明用的是哪一种，收尾卸载并清理。Lake 若要写依赖目录或开始编译 Mathlib，立刻中止并报告。严禁从源码编译 Mathlib。
- 外置盘 `/Volumes/AgentStorage` 只剩约 21 GiB：上面只放任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm30-delay`（报告、日志、脚本），构建产物放 Orb 原生盘。
- 开发时用 `lake build --wfail <目标模块>` 循环。交卷前在分支头上跑一次全包 `lake build --wfail`（内存紧就把 `LEAN_NUM_THREADS` 调到 4 或更低），退出码须为 0。本任务不跑七步闸门。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；后台任务没结束前不结束回合。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-l1-fm30-delay"` 并回报镜像提交。

## 回复

直接写在回复正文里（主控跨机读不到 Mac 的路径）：逐条表（定理名、结果、证明行数、第几轮）与统计（4 条里证出几条，4 条见证过了几条）；每条未证出项的不可证报告；分支名、头提交、你自己那几个提交的 SHA、两个入库文件各自的行数、见证文件改了哪一行（没改就写没改）、全包 `lake build --wfail` 的退出码、依赖方式、镜像提交。最后一行写 `RESULT: proof/fm-w4-fm30-delay，<头 SHA>，证出 <数>/4，见证 <数>/4，lake build --wfail 退出 <码>`。所有输出不用破折号，不用装饰性表情符号，不打印任何凭据。
