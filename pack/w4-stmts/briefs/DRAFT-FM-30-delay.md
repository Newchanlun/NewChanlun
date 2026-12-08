# FM-30（#2623）追加项「最小确认延迟」的陈述起草：任务书

你是票 #2623（FM-30，M10 K 线包含规范化）追加待证项的起草工位。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2623 （读票面与全部评论，追加项在评论 7502982497）。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 要回答的问题

M10 的规范化 `Chan.Defs.Base.klineNormalize` 作为逐根到来的在线过程，它的输出要等多久才不再被后来的 K 线改写。用主干的 `Chan.Defs.Path.DelayedCausal`（`formal_math/Chan/Defs/Path/History.lean` 第 49 行，同文件还有 `DelayedCausalOn` 与可判定性实例）来表述，给出下面两种结论之一，并把它写成 Lean 陈述：

- **有最小延迟。** 某个读数函数 `f` 对延迟 `k` 满足 `DelayedCausal f k`，并且对 `k - 1` 不满足（给出具体的见证历史，过内核）。
- **延迟无界。** 对每个 `k` 都有见证历史使 `DelayedCausal f k` 不成立。

「读数函数」怎么取本身要你定，而且结论很可能随取法不同：例如按原始下标读「第 `i` 根原始 K 线落在哪一根合并 K 线里」、按输出下标读「第 `j` 根合并 K 线的值域」「第 `j` 根合并 K 线的来源跨度」、读「输出的根数」。先读 `History.lean` 弄清 `DelayedCausal` 对 `f : History A → Nat → B` 的确切要求（哪个下标、取哪段前缀），再至少对三种自然的读数各做一遍：先用小规模穷举（脚本或 `decide`）找出每种读数的实际延迟行为，再据此写陈述。不要预设答案；如果某种读数延迟为 0、某种无界，都如实写。

已证并可直接用的：分支 `proof/fm-w4-batch1` 头 `25f7bebb53895d491a4618eede89bb391db47676` 上的 `formal_math/Chan/Proofs/KlineBasics.lean`（27 条，含追加一根只看输出就能续算的 `klineNormalize_snoc_*`、前缀稳定 `klineNormalize_dropLast_prefix`、`klineNormalize_append_last_source_first`），以及主干 `Chan.Proofs.HistoryBasics`（`delayedCausal_succ` 等单调性）。初始方向策略 `InitIncludePolicy` 是输入的一部分，陈述里写清对哪种策略成立。

## 产出的形状

- `Fm30DelayStmts.lean`：一般陈述写成 `theorem … := by sorry`，命名空间 `Chan.Proofs.KlineBasics`，导入 `Chan.Proofs.KlineBasics` 与 `Chan.Proofs.HistoryBasics`，不得与已有公开声明重名。需要的读数函数作为辅助定义放在同一文件。
- `Fm30DelayWitnesses.lean`：「再少一步不行」或「对这个 `k` 不成立」的具体见证，命名空间 `ChanTest.KlineBasicsWitnesses`，证明体用 `decide` 或 `decide +kernel` 写完，不留 `sorry`。
- 每条陈述自己先过的检查：在证明分支头上过类型检查；写之前的穷举脚本与结果留在任务目录；带前提的陈述给一个满足全部前提的实例。
- 这是目标的陈述，不是已证事实；写完之后另有非作者做反例先行，再冻结、再证明。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm30-delay/`：上面两个 Lean 文件、`REPORT.md`（`DelayedCausal` 的确切读法；每种读数的穷举结果与界；选了哪些读数写成陈述、为什么；逐条表；观察；两份文件的 SHA-256）、脚本与日志。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-draft-fm30-delay"`，回复正文写出每种读数的延迟结论、每条陈述的完整签名、见证结果、两份文件的 SHA-256 与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-draft-fm30-delay/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `25f7bebb53895d491a4618eede89bb391db47676`（分支 `proof/fm-w4-batch1`）。不下载整仓压缩包。收尾清理自己建的目录。
- 依赖照基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」办；Orb 盘空间不够拷 7.3 G 独占副本时，把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 只读绑定挂载给本任务的 `formal_math/.lake/packages`，收尾卸载。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与两份 Lean 文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`；`#eval` 只留在任务目录的草稿里。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。文档串只用一两句如实转述前提与结论，不新增课行号。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
