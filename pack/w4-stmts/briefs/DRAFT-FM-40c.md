# FM-40c（#2651）陈述起草：任务书

你是票 #2651（FM-40c，M16c 三分量接口与不变性）的陈述起草工位。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2651 （读票面全文）。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 要做的两件事

1. **逐项对照主干。** 对票面「待证清单」的每一项（一项里有几句的拆开），读主干上的定义与已有定理，给出逐条表：已有（全限定名、文件与行号、它的陈述是否完全覆盖该项，覆盖不全的写差在哪）、缺、形状未定（写明缺什么）。定义在 `formal_math/Chan/Defs/Dynamics/ForceSpec.lean`、`Potential.lean`（相关的 `StructImpulse.lean`、`Divergence.lean` 与 `formal_math/Chan/Proxy/`）。可能有同题定理的文件：`formal_math/Chan/Proofs/StructImpulseBasics.lean`、`ProxyKernel.lean`、`ProxyKernelMacd.lean`、`DivergenceLimitsExtremeRef.lean`、`SecondPointCandidatesDefs.lean`、`DivergenceCloseout.lean`，以及 `formal_math/ChanTest/StructImpulseWitnesses.lean`、`ProxyKernelWitnesses.lean`、`Closeout2322Regressions.lean`。不限于这些，自己再检索一遍。主干基线 `10cd29857b1805699638177e05324c6cf152c2e5`。
2. **给缺的项写 Lean 陈述。** 一般陈述写成 `theorem … := by sorry`；反例、分离与「再少一步不行」写成具体见证并把证明写完。写陈述之前先在小模型上实算或穷举（脚本、`#eval` 草稿或 `decide`），陈述跟着结果走，不预设答案；某一项的结果与票面预期相反时照实写成反例。

## 本票特别要注意的

- 第 1 项的交付是一张逐配方的判定表。先读 `ForceSpec`、`ForceRecipe`、`ReadingKind`、`EndpointConv` 与 `Potential.lean`，把配方空间列出来（势函数取哪几个具体实例由你定，至少包含主干已有的结构冲量三种起算口径与恒等势；读法两种；端点约定全部取值），对三条谓词 `ReadingShiftInvariant`、`PositiveAffineEquiv`、`ReadingMirrorSymmetric` 逐格判定。每一格先用具体数值算出是否成立，成立的写成一般定理，不成立的写成内核见证。票面记的那个反例（势为恒等、从静止起算、端点差、单点窗，价格 1 得 1，平移到 2 得 2）先在现行声明上实算核一遍。
- 第 3 项：反例要在现行声明上构造：同一组价格在恒等坐标下判为背驰（或力度较弱），经一个严格保序但非仿射的变换后结论翻转。主干是有理数，对数取不了，用别的保序非仿射变换（例如分段线性或平方），写清用的是哪一个比较谓词。
- 第 4、5 项的陈述形状没有现成答案：先在报告里写明「形态谓词」「实例」各指现行声明里的哪些，能定的写成陈述，定不了的写明缺什么。
- 第 6 项两条是 FM-40b 留下的，背景读 https://github.com/Newchanlun/NewChanlun/issues/2625#issuecomment-7511565936 ；跨组合型不连续的一般陈述先在几组回吐量上实算找规律再写。

## 产出的形状

- `Fm40cStmts.lean`：命名空间 `Chan.Proofs.ForceSpecBasics`，一般陈述 `theorem … := by sorry`，需要的辅助定义放在同一文件；不得与主干已有公开声明重名。主干已有同题定理的项不重写陈述，只在报告的表里引用。
- `Fm40cWitnesses.lean`：命名空间 `ChanTest.ForceSpecWitnesses`，具体见证，证明体用 `decide`、`decide +kernel`、`rfl` 或 `simp` 写完，不留 `sorry`。
- 每条陈述自己先过的检查：在主干基线上过类型检查（`lake env lean` 单文件即可）；带前提的陈述给一个满足全部前提的实例；写之前的实算或穷举脚本与结果留在任务目录。
- 这些是目标的陈述，不是已证事实；写完之后另有非作者做反例先行，再冻结、再证明。陈述要能独立读懂：文档串一两句如实转述前提与结论，不说得比陈述宽，不新增课行号，不引缠论原文句子。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm40c/`：上面两个 Lean 文件、`REPORT.md`（逐项对照表；每条新陈述对应票面哪一项、完整签名、写之前的实算结果；形状未定的项各缺什么；观察；两份文件的 SHA-256）、脚本与日志。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-draft-fm40c"`，回复正文写：逐项对照表的摘要（每项一行）、新陈述与见证各多少条、形状未定的项、两份文件的 SHA-256 与镜像提交 SHA。最后一行写 `RESULT: DONE` 或 `RESULT: PARTIAL`（附缺哪些）。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-draft-fm40c/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `10cd29857b1805699638177e05324c6cf152c2e5`。不下载整仓压缩包。收尾清理自己建的目录。
- 依赖照基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」办；Orb 盘空间不够拷 7.3 G 独占副本时，把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。只编用得到的模块。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与两份 Lean 文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 交付的两份文件里禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`；`#eval` 只留在任务目录的草稿里。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`，删除前确认没有挂载点。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
