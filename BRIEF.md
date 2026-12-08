# FM-40b（#2625）陈述草稿修订与反例先行：任务书

你是票 #2625（FM-40b，M16b 结构冲量族 `Chan/Defs/Dynamics/StructImpulse`）的子工位。主控不再手改草稿，这一轮由你把草稿修到可冻结的状态并做反例先行。票面：https://github.com/Newchanlun/NewChanlun/issues/2625 （先读「待证清单」与「主干现状」）。

## 输入（都在本分支 `pack/w4-fm40b`）

- `Fm40bStmts.lean`：49 条 `theorem … := by sorry` 加三个辅助定义，在基线上已过类型检查。目标落点 `Chan/Proofs/StructImpulseBasics`。
- `Fm40bWitnesses.lean`：6 条判例，目标落点 `ChanTest/StructImpulseWitnesses`。末条 `readings_jump_across_merge` 的 `decide +kernel` 没过，现在是 `sorry`。
- `PLAN-EXCERPT.md`：总计划与计划附录里与本票有关的节选。它是规划稿，里面的待证对象是目标，不是已证事实。
- 基线：主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 的 `formal_math/`（Lean 4.36.0，Mathlib v4.36.0）。

## 要做的事

1. **修判例。** 查清 `readings_jump_across_merge` 为什么过不了：是期望值写错、输入不合法，还是 `decide` 展不开。用 `#eval` 或逐分量 `decide +kernel` 定位，把它改成能过内核的真陈述；它要表达的意思是「跨组合型时读数不连续」（票面待证清单第 6 项），改完仍须是这个意思。其余 5 条判例各自重跑 `decide +kernel` 确认。
2. **逐条反例先行（49 条）。** 对每条 `theorem`：
   - 有界穷举找反例：小规模有理数价格与段数在界内枚举，检查可判定版本；穷举域要包含字段乱填但仍合法的输入。界与检查过的输入个数写进报告。
   - 平凡战术探针：依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，记录哪个一步证完。被一步证完不等于有问题，你要判断它是否空洞（前提不可满足、结论恒真、量词次序使其平凡）。
   - 读陈述：前提可满足的具体实例；是否漏前提；方向是否写反；对应票面待证清单第几项；与主干已有定理是否同题（同题的给全限定名并 `#check`）。
   - 阻断清单封闭：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给出完整替换签名并让替换后的文件重新过类型检查。
3. **端点三难那几条只做机械项。** 票面待证清单第 3 项（端点三难）的陈述形状另由高档位工位专审。你对这几条照做穷举、探针、可满足实例，但不要为了「更像三难」去重写它们的形状；在报告里单列这几条的定理名与你看到的疑点。
4. **覆盖对照。** 票面待证清单 6 项逐项列出由哪些陈述承担，指出没有陈述承担的项与多余的陈述。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm40b/`：修订后的 `Fm40bStmts.lean`、`Fm40bWitnesses.lean`（两份都要在基线上过类型检查，判例除证明体外零 `sorry`）、`REPORT.md`（逐条表、统计、替换签名、同题定理、三难单列、覆盖对照、观察、两个文件的 SHA-256）、脚本与日志。每查完一条就追加报告，不要攒到最后。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-cex-fm40b"` 同步到 `wip/fm-pre-research-mirror`，在回复正文写出新提交 SHA、统计与每条替换签名。

## 环境与纪律

- 你在 Mac（Apple Silicon）。先 `df -h` 写进报告。外置盘 `/Volumes/AgentStorage` 只剩约 21 GiB：任务目录里只放报告、脚本、日志与两份 Lean 文件；源码与构建产物放 OrbStack Linux 的 `/var/tmp/fm-pre-w4-cex-fm40b/`，用完删除。
- 取源码不要下载整仓压缩包。在 `/var/tmp` 里做无 blob 的稀疏浅检出：`git clone --filter=blob:none --no-checkout --depth 1 https://github.com/Newchanlun/NewChanlun.git`（鉴权用 `gh auth setup-git` 已配好的凭据），`git sparse-checkout set formal_math scripts`，`git fetch --depth 1 origin 37cb70ab3d02c490e6c244e5d694de530c5bad6b pack/w4-fm40b` 后检出基线提交；包文件用 `git show FETCH_HEAD:<文件>` 或再取一次分支读出。
- 依赖用只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`，只读挂给 `formal_math/.lake/packages`，不拷独占副本。Lake 若要写依赖目录或开始编译 Mathlib，立刻中止并报告。做法见基线 `formal_math/verification/runner/README.md` 讲 Mac 依赖副本的一节。不跑七步闸门。
- 只读且不得修改：Mac 主检出 `/Users/silencehan/Projects/NewChanlun`（也不得在其中 `git fetch` 或建工作树）、`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰仓库旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/` 的任何声明；发现受锁声明本身有问题只在报告登记。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是上面的镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。不向主控提问后等待，拿不准的照你的判断做并写进「观察」。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
