# FM-22（#2667）陈述起草：任务书

你是票 #2667（FM-22，M7 默认九段进位规则）的陈述起草工位。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2667 （读票面全文）。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 要做的两件事

1. **逐项对照主干。** 主干上已有不少同题或相近的定理，对照要读陈述本身，不只看名字；FM-21（#2649）立项时按名字检索漏判过一处口径差。 对票面「待证清单」的每一项（一项里有几句的拆开），读主干上的定义与已有定理，给出逐条表：已有（全限定名、文件与行号、它的陈述是否完全覆盖该项，覆盖不全的写差在哪）、缺、形状未定（写明缺什么）。定义在 `formal_math/Chan/Defs/Level/CarryNine.lean`（接口在同目录 `Rule.lean`、`Tower.lean`、`Canonical.lean`）。可能有同题定理的文件：`formal_math/Chan/Proofs/InterfaceLaws.lean`、`CanonicalTowerBase.lean`、`CanonicalTowerExistence.lean`、`CanonicalTowerHistory.lean`、`TowerCloseout.lean`、`CenterBasics.lean`、`LevelTowerBasics.lean`，以及 `formal_math/Chan/Audit/Separation/Fm80UpperScan.lean`、`Fm80Centers.lean`、`formal_math/ChanTest/Fm2555*.lean`。不限于这些，自己再检索一遍。主干基线 `93e86d558563463f1765b880ae1eb91b454ee6b6`。
2. **给缺的项写 Lean 陈述。** 一般陈述写成 `theorem … := by sorry`；反例、分离与「再少一步不行」写成具体见证并把证明写完。写陈述之前先在小模型上实算或穷举（脚本、`#eval` 草稿或 `decide`），陈述跟着结果走，不预设答案；某一项的结果与票面预期相反时照实写成反例。

## 本票特别要注意的

- 第 3 项：先查清「扫描器」指主干哪个函数（`CarryNine.lean` 里的 `firstBreakOrExpand?`、`firstOnlineBreakOrExpand?` 是候选，也查 `Chan/Audit/Separation/Fm80UpperScan.lean`），以及它与 `Chan.Defs.Center.departureIndex?`（或同名声明）在什么输入上比较；附录说的 109,225 条对拍基准出自 #2296 一系的裁定书，在 #2293 的子票与评论里找出处，找不到就写明，用你自己的小模型穷举代替。
- 第 6 项：九段进位区间判例要有仓内出处的输入数据（`formal_math/sources/` 与 `docs/` 里找）；没有出处就登记为未决，不用手编数据顶替。
- 第 7 项：FM-21 已查明现式局部规范塔的切点唯一不需要唯一占优（主干 `Chan.Proofs.CanonicalTower.sameCuts_of_localCanonical`），存在性另需规则级确定性加三段下界（`localCanonical_exists_unique`）。本项要的是默认规则是否满足 `Chan.Defs.Level.DeterministicRule`：先在小模型上找有没有可达的并列胜者，找到就交歧义见证，找不到再写成陈述。
- 第 8 项：`Chan.Proofs.LevelTowerBasics.DepthShiftRank` 已在主干。陈述形如「对每个 `k`，`DepthShiftRank (carryNineRule p) (carryNineRule p) k`」，先读 `carryScore` 是否读深度参数，对每个参数档分别确认。

## 产出的形状

- `Fm22Stmts.lean`：命名空间 `Chan.Proofs.CarryNineBasics`，一般陈述 `theorem … := by sorry`，需要的辅助定义放在同一文件；不得与主干已有公开声明重名。主干已有同题定理的项不重写陈述，只在报告的表里引用。
- `Fm22Witnesses.lean`：命名空间 `ChanTest.CarryNineWitnesses`，具体见证，证明体用 `decide`、`decide +kernel`、`rfl` 或 `simp` 写完，不留 `sorry`。
- 每条陈述自己先过的检查：在主干基线上过类型检查（`lake env lean` 单文件即可）；带前提的陈述给一个满足全部前提的实例；写之前的实算或穷举脚本与结果留在任务目录。
- 这些是目标的陈述，不是已证事实；写完之后另有非作者做反例先行，再冻结、再证明。陈述要能独立读懂：文档串一两句如实转述前提与结论，不说得比陈述宽，不新增课行号，不引缠论原文句子。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm22/`：上面两个 Lean 文件、`REPORT.md`（逐项对照表；每条新陈述对应票面哪一项、完整签名、写之前的实算结果；形状未定的项各缺什么；观察；两份文件的 SHA-256）、脚本与日志。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-draft-fm22"`，回复正文写：逐项对照表的摘要（每项一行）、新陈述与见证各多少条、形状未定的项、两份文件的 SHA-256 与镜像提交 SHA。最后一行写 `RESULT: DONE` 或 `RESULT: PARTIAL`（附缺哪些）。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-draft-fm22/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `93e86d558563463f1765b880ae1eb91b454ee6b6`。不下载整仓压缩包。收尾清理自己建的目录。
- 依赖：Mac 上同时有另外三个起草工位，Orb 盘不宜各拷一份 7.3 G 的依赖副本。不拷副本，直接把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。只编用得到的模块。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与两份 Lean 文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 交付的两份文件里禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`；`#eval` 只留在任务目录的草稿里。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`，删除前确认没有挂载点。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
