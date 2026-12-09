# FM-41（#2718）陈述起草：任务书

你是票 #2718（FM-41，M17 背驰与区间套）的陈述起草工位。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2718 （读票面全文）。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 要做的两件事

1. **逐项对照主干。** 主干上已有不少同题或相近的定理，对照要读陈述本身，不只看名字；FM-21（#2649）立项时按名字检索漏判过一处口径差。 对票面「待证清单」的每一项（一项里有几句的拆开），读主干上的定义与已有定理，给出逐条表：已有（全限定名、文件与行号、它的陈述是否完全覆盖该项，覆盖不全的写差在哪）、缺、形状未定（写明缺什么）。定义在 `formal_math/Chan/Defs/Dynamics/Divergence.lean`（上游 `Dynamics/ForceSpec.lean`、`Dynamics/Potential.lean`、`Chan/Defs/Center/`、`Chan/Defs/Level/`、`Chan/Defs/Signal/` 同目录文件）。可能有同题定理的文件：`formal_math/Chan/Proofs/DivergenceCloseout.lean`、`DivergenceLimits*.lean`（四个）、`ForceSpecBasics.lean`、`SecondPointCandidates*.lean`，`formal_math/ChanTest/Closeout2322*.lean`、`DynamicsCrossingWitnesses.lean`、`Fm2555*Witnesses.lean`、`Fm2556*Witnesses.lean`、`Fm2597*Witnesses.lean`、`ForceSpec*Witness*.lean`，审计线 `formal_math/Chan/Audit/Math/Fm83*.lean`、`formal_math/Chan/Audit/Separation/Fm83*.lean`、`Fm82Oscillation.lean`、`Fm82SecondBuy.lean`；FM-25 的入库文件 `formal_math/Chan/Proofs/SignalBasics.lean` 与 `formal_math/ChanTest/SignalWitnesses.lean`（账本夹具在后者）。不限于这些，自己再检索一遍。起草基线 `2c89ae26c469cf584fff8c918f937bbfa5173b59`（批 5 分支的提交，见下）。
2. **给缺的项写 Lean 陈述。** 一般陈述写成 `theorem … := by sorry`；反例、分离与「再少一步不行」写成具体见证并把证明写完。写陈述之前先在小模型上实算或穷举（脚本、`#eval` 草稿或 `decide`），陈述跟着结果走，不预设答案；某一项的结果与票面预期相反时照实写成反例。

## 本票特别要注意的

- 基线不是主干：本票起草以批 5 分支 `proof/fm-w4-batch5` 的提交为基线（它是主干加上 FM-25 尚未合入的两份入库文件），因为第 11 项要沿用 FM-25 的夹具。
- 第 1、2 项：先读 `DivOnline`、`DivConfirmed`、`DivGeometry.confirmedBy` 与 `DivJudgeCausal` 的定义体，定「前缀决定」怎么写（例如两条历史在某下标前逐项相同则谓词同真假，或谓词只依赖 `h.take n`），再查主干是否已有同题定理（`DivergenceCloseout.lean`、`ForceSpecBasics.lean`、`ForceSpecOnlineWitness.lean`）。第 2 项写成具体见证：同一 `h`、两个 `tail`，`DivConfirmed` 一真一假。
- 第 3、4 项的定理名来自计划附录，名字是目标不是已证事实：先读定义体，在小模型上核对方向；按现行定义不成立就照实写反例，不另起同名定理。
- 第 5、6 项：先读 `TrendDiv`、`ConsolDiv`、`TrendEndCase`、`DivGeometry.confirmedCase?`、`trendEndClassify` 的定义体，写出「作用域」「标签」各按哪个函数读；第 6 项要两部分：互斥的一般陈述，与一个三标签都不成立的具体见证（不穷尽）。
- 第 7 项：`DivGeometry.trendSide` 的输入是中枢列表，`classifyTrend`（在 `Chan/Defs/Level/TrendType.lean`）的输入要先读清；写出两者对齐的条件，条件写进前提，不成立的情形给反例。
- 第 8、9 项：先把 `DivergenceCloseout.lean`、`DivergenceLimits*.lean` 的公开定理与 `Fm83*.lean` 的判例逐条列进对照表，再判断 M17 卡片各条还缺什么；「两可延拓」「小转大」「区间套不必逐级背驰」三条先在主干上找。
- 第 10 项已由 #2296 处置为现行不改：不提议改 `MakesNewExtreme`，只核主干是否已有四种读法之间的分离见证，缺的补成见证。
- 第 11 项：先读 `ChanTest/SignalWitnesses.lean` 的夹具与 FM-25 反例先行报告记的缺口（票面已摘），再决定补哪些夹具；至少补一个卖侧（上涨趋势背驰）的 `DivFrame`，和一个原始价格序列不等于段端点、面积或斜率类力度不退化的 `DivFrame`。夹具写进见证文件。

## 产出的形状

- `Fm41Stmts.lean`：命名空间 `Chan.Proofs.DivergenceBasics`，一般陈述 `theorem … := by sorry`，需要的辅助定义放在同一文件；不得与基线上已有公开声明重名。基线上已有同题定理的项不重写陈述，只在报告的表里引用。
- `Fm41Witnesses.lean`：命名空间 `ChanTest.DivergenceWitnesses`，具体见证，证明体用 `decide`、`decide +kernel`、`rfl` 或 `simp` 写完，不留 `sorry`。
- 每条陈述自己先过的检查：在起草基线上过类型检查（`lake env lean` 单文件即可）；带前提的陈述给一个满足全部前提的实例；写之前的实算或穷举脚本与结果留在任务目录。
- 这些是目标的陈述，不是已证事实；写完之后另有非作者做反例先行，再冻结、再证明。陈述要能独立读懂：文档串一两句如实转述前提与结论，不说得比陈述宽，不新增课行号，不引缠论原文句子。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm41/`：上面两个 Lean 文件、`REPORT.md`（逐项对照表；每条新陈述对应票面哪一项、完整签名、写之前的实算结果；形状未定的项各缺什么；观察；两份文件的 SHA-256）、脚本与日志。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-draft-fm41"`，回复正文写：逐项对照表的摘要（每项一行）、新陈述与见证各多少条、形状未定的项、两份文件的 SHA-256 与镜像提交 SHA。最后一行写 `RESULT: DONE` 或 `RESULT: PARTIAL`（附缺哪些）。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-draft-fm41/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `2c89ae26c469cf584fff8c918f937bbfa5173b59`。不下载整仓压缩包。收尾清理自己建的目录。
- 依赖：Mac 上同时有另外一个证明工位，Orb 盘不宜各拷一份 7.3 G 的依赖副本。不拷副本，直接把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。只编用得到的模块。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与两份 Lean 文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 交付的两份文件里禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`；`#eval` 只留在任务目录的草稿里。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`，删除前确认没有挂载点。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
