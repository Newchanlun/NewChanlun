# FM-23（#2668）陈述起草：任务书

你是票 #2668（FM-23，M8 同级别与不设上限对照实例）的陈述起草工位。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2668 （读票面全文）。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 要做的两件事

1. **逐项对照主干。** 主干上已有不少同题或相近的定理，对照要读陈述本身，不只看名字；FM-21（#2649）立项时按名字检索漏判过一处口径差。 对票面「待证清单」的每一项（一项里有几句的拆开），读主干上的定义与已有定理，给出逐条表：已有（全限定名、文件与行号、它的陈述是否完全覆盖该项，覆盖不全的写差在哪）、缺、形状未定（写明缺什么）。定义在 `formal_math/Chan/Defs/Level/SameLevel.lean`、`NoCap.lean`（接口在同目录 `Rule.lean`、`Tower.lean`、`Canonical.lean`，相关的 `SameLevelSearchLead.lean`）。可能有同题定理的文件：`formal_math/Chan/Proofs/InterfaceLaws.lean`、`CanonicalTowerBase.lean`、`CanonicalTowerExistence.lean`、`CanonicalTowerHistory.lean`、`SameLevelSearchLead.lean`、`LevelTowerBasics.lean`，以及 `formal_math/ChanTest/Fm2555StructureWitnesses.lean`（`shortest4_all_three_distinct`）、`formal_math/ChanTest/LevelTowerWitnesses.lean`。不限于这些，自己再检索一遍。主干基线 `93e86d558563463f1765b880ae1eb91b454ee6b6`。
2. **给缺的项写 Lean 陈述。** 一般陈述写成 `theorem … := by sorry`；反例、分离与「再少一步不行」写成具体见证并把证明写完。写陈述之前先在小模型上实算或穷举（脚本、`#eval` 草稿或 `decide`），陈述跟着结果走，不预设答案；某一项的结果与票面预期相反时照实写成反例。

## 本票特别要注意的

- 第 3 项：核主干 `Chan.Proofs.InterfaceLaws.nocap_interfaceLaws` 说的是全部接口律还是「除延伸界以外」；若它证的是全部接口律，票面这一项就要看「延伸界」指的是 `CarryBounded` 还是别的，写清不设上限规则对哪条成立、对哪条不成立（不成立的给见证，例如 `CarryBoundedProp noCapRule n` 对每个 `n` 都假）。
- 第 4 项「永久震荡」：先在现行声明上定形状（例如一族手给的方向交替输入，任意长度都只在深度 0 成块、不产生深度 1 的块），小模型上实算后再写。
- 第 6 项两条负面结果：第一条按 FM-21 的结论在现式下不成立（有空塔），本项把「旧式下无塔、现式下恰有空塔」两半各写清；第二条「四段突破输入上不闭块」先实算核它在现式下是否仍成立。
- 第 7 项：`Chan.Proofs.LevelTowerBasics.DepthShiftRank` 已在主干，`ChanTest.LevelTowerWitnesses.samelevel_unshifted_restart_changes_cuts` 是同级别规则保持绝对目标时的反例。不设上限规则写成「对每个 `k`，`DepthShiftRank noCapRule noCapRule k`」；同级别规则写成目标参数平移后的条件定理，委托规则也须匹配，先在小模型上定前提。

## 产出的形状

- `Fm23Stmts.lean`：命名空间 `Chan.Proofs.SameLevelNoCapBasics`，一般陈述 `theorem … := by sorry`，需要的辅助定义放在同一文件；不得与主干已有公开声明重名。主干已有同题定理的项不重写陈述，只在报告的表里引用。
- `Fm23Witnesses.lean`：命名空间 `ChanTest.SameLevelNoCapWitnesses`，具体见证，证明体用 `decide`、`decide +kernel`、`rfl` 或 `simp` 写完，不留 `sorry`。
- 每条陈述自己先过的检查：在主干基线上过类型检查（`lake env lean` 单文件即可）；带前提的陈述给一个满足全部前提的实例；写之前的实算或穷举脚本与结果留在任务目录。
- 这些是目标的陈述，不是已证事实；写完之后另有非作者做反例先行，再冻结、再证明。陈述要能独立读懂：文档串一两句如实转述前提与结论，不说得比陈述宽，不新增课行号，不引缠论原文句子。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm23/`：上面两个 Lean 文件、`REPORT.md`（逐项对照表；每条新陈述对应票面哪一项、完整签名、写之前的实算结果；形状未定的项各缺什么；观察；两份文件的 SHA-256）、脚本与日志。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-draft-fm23"`，回复正文写：逐项对照表的摘要（每项一行）、新陈述与见证各多少条、形状未定的项、两份文件的 SHA-256 与镜像提交 SHA。最后一行写 `RESULT: DONE` 或 `RESULT: PARTIAL`（附缺哪些）。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-draft-fm23/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `93e86d558563463f1765b880ae1eb91b454ee6b6`。不下载整仓压缩包。收尾清理自己建的目录。
- 依赖：Mac 上同时有另外三个起草工位，Orb 盘不宜各拷一份 7.3 G 的依赖副本。不拷副本，直接把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。只编用得到的模块。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与两份 Lean 文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 交付的两份文件里禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`；`#eval` 只留在任务目录的草稿里。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`，删除前确认没有挂载点。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
