# FM-40b（#2625）证明阶梯第一级：任务书

你是票 #2625（FM-40b，仓库 `Newchanlun/NewChanlun`）的证明工位，做证明阶梯的第一级。用简体中文。本任务不需要问主控问题：有不确定的地方照任务书写的默认做法办并在回复里说明；需要等待的事自己轮询，不要发起提问后停下等待。票面：https://github.com/Newchanlun/NewChanlun/issues/2625 。

## 冻结件

孤立分支 `pack/w4-stmts` 提交 `d395dc1a1beaafa2acd56bb5c6edc16a023a3963`：

- `pack/w4-stmts/Fm40bFrozen.lean`：60 条 `theorem … := by sorry`，SHA-256 `ac9c27fc5cbfc328e6c3e4ac70da259d5c348f229c32462c9d82ffd4da335a5b`。入库为 `formal_math/Chan/Proofs/StructImpulseBasics.lean`，命名空间照文件。
- `pack/w4-stmts/Fm40bWitnesses.lean`：23 条判例，证明体已经写完（`decide`、`decide +kernel` 与少量 `norm_num`、`linarith`），SHA-256 `3f086c158e0e5cbc79187f4330d9077a1db7ccacedf485dada8873be1901f7a4`。原样入库为 `formal_math/ChanTest/StructImpulseWitnesses.lean`，一个字都不改；它导入 `Chan.Proofs.StructImpulseBasics`，所以要等证明文件编过之后一起编。

取法：`gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/<文件>?ref=d395dc1a1beaafa2acd56bb5c6edc16a023a3963" -H "Accept: application/vnd.github.raw" > <文件>`；核对 SHA-256，对不上就停下报告。

陈述经过三轮非作者核验，报告都在分支 `wip/fm-pre-research-mirror`，先读：机械反例先行 `pre-research/fm-pre-w4-cex-fm40b/REPORT.md`（提交 `b3c50134120408a023eabc6e9b24696797198eb9`，里面有逐条的前提实例与哪条能被 `rfl` 一步证完）；端点三难的形状专审 `pre-research/fm-pre-w4-shape-fm40b/REPORT.md`（提交 `33fc458abce17f57b809ad3bb8acf904599732b0`，里面有三难一节每条定理的论证思路与各读数的归属表）；冻结前的增量核验 `pre-research/fm-pre-w4-delta-fm40b/REPORT.md`（提交 `3bcbefb46cd9aa61f28a132244864a7a8684e282`，里面有四条 `…_profile` 定理每个参数取值的违反实例，证否定分量时直接用）。

三点提示。其一，第五节「端点三难」的 `SingleZero` 带 `Option` 参数，两种口径并列是有意的：`none` 口径下 `cutAdditive_all_singles_zero` 不用局部性就推出恒零，`some s` 口径下要靠 `WindowLocal` 把指定点的零传到任意来速；`endpoint_trilemma` 对 `test` 分情形证。其二，四条 `…_profile` 定理对任意 `k`、`d`、`test` 或 `s` 全称，否定分量要对每个参数取值给出具体的违反窗，可以按参数分情形后用具体窗加 `decide` 收尾。其三，证明文件里辅助定义（`wLast`、`speeds`、`IsConcat`、`LegPriceMix`、`WindowPriceMix`、`speedIncrements`、`EndpointReading`、`WindowLocal`、`CutAdditive`、`SingleZero`、`sumSingles`、`compensated`）的定义体照抄，不改。

## 铁规

1. 每条定理与判例的名字、绑定元（名字、次序、显隐）与类型须与冻结件逐条一致；辅助定义的定义体照抄。可以加 `private` 辅助引理；入库文件里不加冻结件以外的公开声明。文件头的 `module`、`public import`、`@[expose] public section` 与 `variable` 行照冻结件，按需增加 `import`（只导入用到的子模块，不写 `import Mathlib`）。辅助定义放 `@[expose] public section`，定理放 `public section`，写法照 `formal_math/Chan/Proofs/` 里现有文件。
2. 证不出不改陈述。每条至多认真试两轮；仍证不出就不放进入库文件（入库文件里不得有 `sorry`），在回复里按「不可证报告」写：定理名、卡住的子目标（贴 Lean 的目标状态）、试过的策略、是否怀疑陈述为假（给反例候选与它的 `decide` 结果）。
3. 禁用 `axiom`、`sorry`、`admit`、`native_decide`、`unsafe`、`extern`、`implemented_by`、`partial`、局部 `set_option linter`、`#eval`。Mathlib 名称先 `#check` 再用。
4. 只新增上面两个入库文件，并在需要时把它们登记进对应的聚合入口（照现有 `Chan/Proofs`、`ChanTest` 文件是怎么被 `formal_math/Chan.lean` 等入口导入的来做，先读入口再动）。不改 `formal_math/Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`、`Chan/Audit/`、`statement-lock.json`、`formalization.yaml`、`HISTORY.md`、`lakefile.toml`、`lake-manifest.json`、`lean-toolchain`，不改主干已有的证明与测试文件，不碰 `formal_math/` 以外的文件，严禁触碰旧目录 `formal/`。
5. 文档串：冻结件里已有的照抄；新写的只用一两句如实转述该声明的前提与结论。不写概括句，不写「全部」「均」「仅当」「最小」「主干已有」「本 PR」这类词，不新增课行号。充分条件不写成必要条件，带前提的不写成无条件。

## 检出与分支

- 你在 Mac（Apple Silicon）上，起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不要在里面做任何写操作。工作目录自己建：在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-l1-fm40b/` 里做无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），之后全部在这个克隆里做。不下载整仓压缩包。
- 只读且不得修改：主检出（也不得在其中 `git fetch` 或建工作树）、`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不跑 `cargo`、`rustc`。
- 从 `origin/main` 当时的头建分支 `proof/fm-w4-fm40b-struct-impulse`；主干须含提交 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`（`git merge-base --is-ancestor` 核一下），把基线提交号记下来。
- 提交身份一律 `-c user.name="逢亮" -c user.email="221749430+xy7365527-lang@users.noreply.github.com"`。提交说明用中文，首行形如 `proof(formal_math): #2625 M16b 结构冲量的望远镜式、相邻可加、端点三难、端价线性与峰值界`，末行写 `作者模型：gemini-4-neon。`。每证完一批就提交一次；任务可能被打断后续跑，续跑时先清点检出与任务目录里已有的东西再接着做。
- 完成后把分支推到 `origin`。不开 PR，不合入，不评论或改动任何 issue 与 PR。

## 编译

- 先 `df -h` 写进回复。在 OrbStack 的 Linux 里用 Lean 4.36.0。依赖照基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」办；空间不够拷独占副本时把只读金源以只读方式挂给本任务的 `formal_math/.lake/packages`，在回复里写明用的是哪一种，收尾卸载并清理。Lake 若要写依赖目录或开始编译 Mathlib，立刻中止并报告。严禁从源码编译 Mathlib。
- 外置盘 `/Volumes/AgentStorage` 只剩约 21 GiB：上面只放任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm40b`（报告、日志、脚本），构建产物放 Orb 原生盘。
- 开发时用 `lake build --wfail <目标模块>` 循环。交卷前在分支头上跑一次全包 `lake build --wfail`（内存紧就把 `LEAN_NUM_THREADS` 调到 4 或更低），退出码须为 0。本任务不跑七步闸门。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；后台任务没结束前不结束回合。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-l1-fm40b"` 并回报镜像提交。

## 回复

直接写在回复正文里（主控跨机读不到 Mac 的路径）：逐条表（定理名、结果、证明行数、第几轮）与统计（60 条里证出几条，23 条判例随证明文件编过几条）；每条未证出项的不可证报告；分支名、头提交、基线提交、两个入库文件各自的行数、全包 `lake build --wfail` 的退出码、依赖方式、镜像提交。最后一行写 `RESULT: proof/fm-w4-fm40b-struct-impulse，<头 SHA>，证出 <数>/60，判例 <数>/23，lake build --wfail 退出 <码>`。所有输出不用破折号，不用装饰性表情符号，不打印任何凭据。
