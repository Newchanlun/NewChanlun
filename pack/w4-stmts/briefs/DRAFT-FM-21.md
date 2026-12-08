# FM-21（#2649）陈述起草：任务书

你是票 #2649（FM-21，M6 级别规则、级别塔、规范形）的陈述起草工位。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2649 （读票面全文）。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 要做的两件事

1. **逐项对照主干。** 对票面「待证清单」的每一项（一项里有几句的拆开），读主干上的定义与已有定理，给出逐条表：已有（全限定名、文件与行号、它的陈述是否完全覆盖该项，覆盖不全的写差在哪）、缺、形状未定（写明缺什么）。定义在 `formal_math/Chan/Defs/Level/Rule.lean`、`Tower.lean`、`Canonical.lean`（实例在同目录的 `CarryNine.lean`、`SameLevel.lean`、`NoCap.lean`、`CleanSplit.lean`、`SameLevelSearchLead.lean`）。可能有同题定理的文件：`formal_math/Chan/Proofs/CanonicalTowerBase.lean`、`CanonicalTowerExistence.lean`、`CanonicalTowerHistory.lean`、`InterfaceLaws.lean`、`TowerCloseout.lean`、`CleanSplit*.lean`、`SameLevelSearchLead.lean`，以及 `formal_math/Chan/Audit/Math/Fm84EmptyTower.lean`、`formal_math/Chan/Audit/Separation/Fm84TiedCuts.lean`、`Fm84BasesAndRules.lean`。不限于这些，自己再检索一遍。主干基线 `10cd29857b1805699638177e05324c6cf152c2e5`。
2. **给缺的项写 Lean 陈述。** 一般陈述写成 `theorem … := by sorry`；反例、分离与「再少一步不行」写成具体见证并把证明写完。写陈述之前先在小模型上实算或穷举（脚本、`#eval` 草稿或 `decide`），陈述跟着结果走，不预设答案；某一项的结果与票面预期相反时照实写成反例。

## 本票特别要注意的

- 主干上同题的定理很多（前三个文件合计 132 条），票面第 1、5、6 项很可能已有。对照时读陈述本身，不只看名字；写清票面的词（规范塔、唯一占优、成核律、衔接交替律、进位有界）各自对应现行声明里的哪一个（`IsLocalCanonical`、`IsCanonical`、`IsGlobalCanonical`、`IsGlobalCanonicalBy`、`DeterministicBlocks`、`DeterministicRule`、`InterfaceLaws`、`CarryBounded` 等），对应不上的照实写。
- 第 6 项：先把票面记的负面结果（`sameLevelRule 0 noCapRule` 在 5→6→0→2→1 上没有任何规范塔）在现行声明上实算一遍，说清它针对的是哪一个规范性谓词（主干 `CanonicalTowerHistory.lean` 里有旧式与现式的对照，`legacy_missing_sameLevel0_nocap` 等），现式下是否仍然成立。存在性的前提不要预设；有候选前提就先在小模型上穷举找反例，过了再写成陈述。
- 第 10 项（塔的移位）：「层深一致」没有现成定义。先在小模型上探：对三个规则实例，在长度不超过你算得动的界内的全部方向交替序列上，比较「塔的第 k 层以上」与「在第 k 层粗化序列上重新起塔」是否相同；据结果提出一到两个候选定义与候选陈述，写明各实例落在哪一类。探针结果比陈述重要，陈述定不下来就只交探针结果与候选。
- 第 7、8 项的陈述形状没有现成答案。能定的写成陈述，定不了的在报告里写明缺什么（缺哪个定义、哪种读法有歧义），不要硬凑。
- 这是全图最难的一张票，陈述宁缺毋滥：每条陈述要么你在小模型上穷举没找到反例，要么写明没有穷举的理由。

## 产出的形状

- `Fm21Stmts.lean`：命名空间 `Chan.Proofs.LevelTowerBasics`，一般陈述 `theorem … := by sorry`，需要的辅助定义放在同一文件；不得与主干已有公开声明重名。主干已有同题定理的项不重写陈述，只在报告的表里引用。
- `Fm21Witnesses.lean`：命名空间 `ChanTest.LevelTowerWitnesses`，具体见证，证明体用 `decide`、`decide +kernel`、`rfl` 或 `simp` 写完，不留 `sorry`。
- 每条陈述自己先过的检查：在主干基线上过类型检查（`lake env lean` 单文件即可）；带前提的陈述给一个满足全部前提的实例；写之前的实算或穷举脚本与结果留在任务目录。
- 这些是目标的陈述，不是已证事实；写完之后另有非作者做反例先行，再冻结、再证明。陈述要能独立读懂：文档串一两句如实转述前提与结论，不说得比陈述宽，不新增课行号，不引缠论原文句子。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm21/`：上面两个 Lean 文件、`REPORT.md`（逐项对照表；每条新陈述对应票面哪一项、完整签名、写之前的实算结果；形状未定的项各缺什么；观察；两份文件的 SHA-256）、脚本与日志。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-draft-fm21"`，回复正文写：逐项对照表的摘要（每项一行）、新陈述与见证各多少条、形状未定的项、两份文件的 SHA-256 与镜像提交 SHA。最后一行写 `RESULT: DONE` 或 `RESULT: PARTIAL`（附缺哪些）。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-draft-fm21/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `10cd29857b1805699638177e05324c6cf152c2e5`。不下载整仓压缩包。收尾清理自己建的目录。
- 依赖照基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」办；Orb 盘空间不够拷 7.3 G 独占副本时，把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。只编用得到的模块。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与两份 Lean 文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 交付的两份文件里禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`；`#eval` 只留在任务目录的草稿里。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`，删除前确认没有挂载点。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
