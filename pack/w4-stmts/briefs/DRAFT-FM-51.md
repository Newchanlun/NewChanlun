# FM-51（#2730）陈述起草：任务书

你是票 #2730（FM-51，M19a 命名假设与条件定理）的陈述起草工位。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2730 （读票面全文）。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 要做的两件事

1. **逐项对照主干。** 主干上已有不少同题或相近的定理，对照要读陈述本身，不只看名字；FM-21（#2649）立项时按名字检索漏判过一处口径差。 对票面「待证清单」的每一项（一项里有几句的拆开），读主干上的定义与已有定理，给出逐条表：已有（全限定名、文件与行号、它的陈述是否完全覆盖该项，覆盖不全的写差在哪）、缺、形状未定（写明缺什么）。定义在 `formal_math/Chan/Hypotheses/Dynamics.lean`（上游 `Chan/Defs/Limits/`、`Chan/Defs/Dynamics/`、`Chan/Defs/Path/`、`Chan/Defs/Signal/`）。可能有同题定理的文件：`formal_math/Chan/Proofs/DynamicsCrossing.lean`、`DivergenceLimitsBoundedTerm.lean`、`DivergenceCloseout.lean`、`LivenessBasics.lean`、`DirectionReadersDefs.lean`，`formal_math/ChanTest/DynamicsCrossingWitnesses.lean`、`Closeout2322Witnesses.lean`、`Closeout2322Regressions.lean`、`Fm2555StructureWitnesses.lean`、`Fm2556NestedAndLimitsWitnesses.lean`、`LivenessWitnesses.lean`，`formal_math/ChanDyn/Well.lean`，审计线 `formal_math/Chan/Audit/Math/Fm83Return.lean`。不限于这些，自己再检索一遍。主干基线 `2663371682bef0190d9b2f47372d38bd724701f3`。
2. **给缺的项写 Lean 陈述。** 一般陈述写成 `theorem … := by sorry`；反例、分离与「再少一步不行」写成具体见证并把证明写完。写陈述之前先在小模型上实算或穷举（脚本、`#eval` 草稿或 `decide`），陈述跟着结果走，不预设答案；某一项的结果与票面预期相反时照实写成反例。

## 本票特别要注意的

- 第 1、7 项合起来做一张表：行是 `Chan/Hypotheses/Dynamics.lean` 里的每个命名假设（`LivenessHyp`、`InertiaHyp`、`ExhaustionHyp`、`PullbackHyp`、`LinearPullbackHyp`、`SymUnimodalBarGroupHyp`、`DivReturnsToCenterHyp`、`EfficientPriceMarket`、`NonIdenticalTrading`），列是门禁 14 的五项（不是 `axiom`；满足见证；违反见证；所在条件定理逐个去假设、去背驰前提的反例；依赖闭包不含登记为结论谓词的常量；正仿射等变引理）。每格写主干已有的全限定名、缺、或不适用（写理由）。缺的满足与违反见证写成具体见证；「依赖闭包」一格读 `formal_math/verification/` 下的机检与台账里登记的结论谓词，写清能机检到哪一步。
- 第 2 项：先读 `TaggedMarket`、`tradePrice`、`EfficientPriceMarket`、`NonIdenticalTrading` 的定义体，提出「在轨迹层没有内容」的陈述形状（例如任一价格轨迹都能由同时满足两前提的带标签市场给出，或两前提对价格轨迹不加任何约束），在小模型上实算后写签名。
- 第 3 项的常数 133 与 161 在本仓里先检索（`rg -n "133|161"` 限 `analysis/`、`docs/`、`.chanlun/` 与 #2322 的评论），找到原始表述再定陈述；找不到的照实写形状未定、缺什么，不自己编常数。
- 第 4 项：读 `DynamicsCrossing.lean` 各定理的陈述，判断哪一条就是附录说的 `crossing_of_pullback_exhaustion`，不另写同题陈述。
- 第 5、6 项：先把 `DynamicsCrossing.lean`、`DynamicsCrossingWitnesses.lean`、`ChanDyn/Well.lean` 的公开定理逐条列进对照表，再判断「去衰竭」「去回复」「去背驰前提」的反例和「有时间上界的窗口内回到最后中枢」「对抗延拓」还缺什么；写清越沿式、落核式、有时间上界的回到这三种命题各是哪一个，不混写。弱安全性读 #2669 的对账评论后引用。
- 第 8 项你不裁：读 #2484 的交付记录与 #2296 的冻结收尾结论，报告里写明附录的进入条件是否已满足、依据哪条评论。
- `ChanDyn/` 与 `Chan/Final` 的导入方向有门禁：入库文件只放 `Chan/Proofs/` 与 `ChanTest/`，不要导入 `ChanDyn`。

## 产出的形状

- `Fm51Stmts.lean`：命名空间 `Chan.Proofs.HypothesesBasics`，一般陈述 `theorem … := by sorry`，需要的辅助定义放在同一文件；不得与主干已有公开声明重名。主干已有同题定理的项不重写陈述，只在报告的表里引用。
- `Fm51Witnesses.lean`：命名空间 `ChanTest.HypothesesWitnesses`，具体见证，证明体用 `decide`、`decide +kernel`、`rfl` 或 `simp` 写完，不留 `sorry`。
- 每条陈述自己先过的检查：在主干基线上过类型检查（`lake env lean` 单文件即可）；带前提的陈述给一个满足全部前提的实例；写之前的实算或穷举脚本与结果留在任务目录。
- 这些是目标的陈述，不是已证事实；写完之后另有非作者做反例先行，再冻结、再证明。陈述要能独立读懂：文档串一两句如实转述前提与结论，不说得比陈述宽，不新增课行号，不引缠论原文句子。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm51/`：上面两个 Lean 文件、`REPORT.md`（逐项对照表；每条新陈述对应票面哪一项、完整签名、写之前的实算结果；形状未定的项各缺什么；观察；两份文件的 SHA-256）、脚本与日志。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-draft-fm51"`，回复正文写：逐项对照表的摘要（每项一行）、新陈述与见证各多少条、形状未定的项、两份文件的 SHA-256 与镜像提交 SHA。最后一行写 `RESULT: DONE` 或 `RESULT: PARTIAL`（附缺哪些）。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-draft-fm51/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `2663371682bef0190d9b2f47372d38bd724701f3`。不下载整仓压缩包。收尾清理自己建的目录。
- 依赖：Mac 上同时有别的工位，Orb 盘不宜各拷一份 7.3 G 的依赖副本。不拷副本，直接把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。只编用得到的模块。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与两份 Lean 文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 交付的两份文件里禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`；`#eval` 只留在任务目录的草稿里。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`，删除前确认没有挂载点。后台任务没结束前不结束回合。所有 git 命令带 `--no-pager` 或设 `GIT_PAGER=cat`、`PAGER=cat`，交互式分页器会让任务卡住。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
