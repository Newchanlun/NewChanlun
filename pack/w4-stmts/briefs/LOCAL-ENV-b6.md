## 本机环境（覆盖任务书里「环境与纪律」一节的 Mac、OrbStack、镜像同步说法）

你在 SafeCode 本机（Linux），不在 Mac 上。任务书里关于 Mac、OrbStack、`/Volumes/AgentStorage`、金源挂载、镜像同步脚本的句子一律不适用，照下面做；其余纪律（禁用构造、不改 `Chan/Defs/` 等、不推业务分支、不评论 issue 与 PR、简体中文、不用破折号与装饰性表情符号、不打印凭据）照旧。

- 读任务书、草稿与报告：只用只读的 git 命令，在主控的工作树里读对象，例如 `git -C /home/workspace/.t3/worktrees/NewChanlun/t3-fm-w4-coordinator-de5420e83a790cd7 show <提交>:<路径>`。这个工作树属于主控：不得在里面写文件、检出、切分支、`fetch`、`stash` 或提交。读 issue 用 `gh issue view`（只读）。
- Lean 工作副本：`/home/workspace/fm/tmp-work/w4/rev-src/formal_math`。它的 `formal_math` 源码与提交 `2c89ae26c469cf584fff8c918f937bbfa5173b59`（批 5 分支 `proof/fm-w4-batch5` 的提交：主干加上 FM-25 的两份入库文件）逐文件相同（含已编好的 `.lake/build`），专给核验工位用。你的草稿 Lean 文件放 `rev-src/formal_math/Scratch/<票键>/` 下（例如 `Scratch/fm25/X.lean`），不改该副本里的任何既有文件。
- 跑 Lean 只走包装脚本，不直接调用 `lean`、`lake`：`cd /home/workspace/fm/tmp-work/w4 && LK_W=/home/workspace/fm/tmp-work/w4/rev-src ./lk.sh lake env lean Scratch/<票键>/X.lean`（单文件类型检查与 `decide` 实算）；需要把草稿当模块导入时，模块名写 `Scratch.<票键>.X` 并用 `LK_W=… ./lk.sh lake build --wfail Scratch.<票键>.X`。脚本断网、只读挂依赖、先取全机共享的 Lean 锁 `/home/workspace/fm/lean.lock`：别的会话也在用这把锁，排队等待是正常的，不要绕过锁，不要并行起多个 Lean 进程。`/home/workspace/fm/guard.sh` 在根分区余量低于 5 GiB 时会终止命令。
- 穷举脚本（Python 等）不需要锁，直接跑，放在报告目录里。
- 报告目录：`/home/workspace/fm/tmp-work/w4/cex-out/<票键>/`，放 `REPORT.md`、脚本、日志与修订后的 Lean 文件（有替换或追加时）。不做镜像同步，主控会自己把报告推到分支上。
- 不得改动：`/home/workspace/fm/tmp-work/w4/src/`（主控的副本）、`/home/workspace/fm/packages-v4.36.0`、`/home/workspace/fm/tmp-work/lab/` 下的任何东西、其他会话的目录。不从源码编译 Mathlib。不跑 `cargo`、`rustc`。
- 收尾：删掉你在 `rev-src/formal_math/Scratch/<票键>/` 下建的文件与它们在 `rev-src/formal_math/.lake/build` 里留下的产物（只删你自己的模块的产物），报告目录保留。回复正文照任务书「产出」一节写，把「镜像提交 SHA」换成报告目录里各文件的 SHA-256。
