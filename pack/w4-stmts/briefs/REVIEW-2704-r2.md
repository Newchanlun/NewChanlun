你是 PR #2704（仓库 `Newchanlun/NewChanlun`，https://github.com/Newchanlun/NewChanlun/pull/2704 ）的非作者独立核验工位（第二轮）。只做核验：不合入，不改 PR 的状态、标题或正文，不推任何业务分支，不改任何 issue。合入由主控做。用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。不向主控提问后等待。

## 绑定

- `head_sha`：`5a35e7b15311ee4fcaf672bd4eac33f9635abbaa`（分支 `infra/fm-readme-formal-lab`，角色 `infra`）
- `base_sha`：`a7d34a231e55075ebb8886ba50d5214f4a81d9f2`
- `base_branch`：`main`
- 期望的 `git diff "$base_sha" "$head_sha" | git patch-id --stable`：`77808617056be2c5fde6abb5946d9ef0e17e4563`（你自己重算并核对）

开工先核对 PR 当前的头是否还是上面的 `head_sha`。不是的话停下，回报实际的头，不要自行改绑。核验期间主干若又前进，照实写在记录里，不要因此改判。

## 被审对象

PR 的差分（只应有 `formal_math/README.md` 一个文件）与 PR 正文（发本任务时 `gh pr view 2704 --repo Newchanlun/NewChanlun --json body -q .body | sha256sum` 为 `8a08aaee4b3754fa4ad50464f1d65b620c62b6eebb46bac74392ab47e572b983`）。改动的来由：票 #2633（研究库 `formal_lab/`）的验收项要求把三处流程接点写进 `formal_math/README.md`；文字由研究库线主控起草、本 PR 作者改写。两位都是 Claude 家族，所以本轮由你（另一家族）核。第一轮核验（https://github.com/Newchanlun/NewChanlun/pull/2704#issuecomment-7544107175 ）给了 `BLOCK`：README 新增句把对撞找到的分离路径一概归为已否证形态，与 `formal_lab/README.md`「入库」一节的表不符，PR 正文的对应一句也随之不符。作者加了一个提交改写这一句与正文第 2 点，没有逐字采用第一轮给的替换句，并顺带把预研 Lean 件一项改成与入库表一致的「按以上三类落研究库，票上留台账条目与陈述摘要」。本轮对整个差分与正文重新核一遍，第 3 项特别核这一句的每个分句。

## 阻断清单（封闭）

只有下列情形给 `BLOCK`，把查到的阻断项一次列全：

1. 七步闸门在上面的 `base_sha`、`head_sha` 上没有全绿。取托管 CI 的证据，不要自己启动闸门（做法见下一节）。设施原因的失败不算，结论写 `INFRA`。
2. 差分里有 `formal_math/README.md` 以外的路径。
3. README 新增或改写的句子里有与仓库实际不符的事实陈述。逐句核，至少包括：`ChanDyn/`、`ChanChallenge/`、`ChanExplore/` 在 `base_sha` 上是否确有内容，「动力学模型、陈述镜像和可运行小模型」的归类是否与这些目录里的文件相符；`formal_lab/` 依赖本包、本包不导入它（核 `formal_lab/lakefile.toml` 与 `formal_math/` 下有无对 `ChanLab` 或 `formal_lab` 的导入）；「升格照旧走 `decl` 与 `proof` 角色 PR 和非作者独审」与 `formal_math/verification/precheck/precheck.py` 的角色表、`AGENTS.md` 的合入规则是否相符；三处接点（对撞的分离路径与反例先行的反例中，证明两条路径不同的定理落已证区、对具名陈述的否定证明落已否证区；不可证报告标为研究项的陈述落未决区；暂不升格的预研 Lean 件按这三类落研究库、票上留台账条目与陈述摘要）是否与 `formal_lab/README.md`「入库」一节的表及 #2633 票面验收项相符；相对链接 `../formal_lab/README.md` 从 `formal_math/README.md` 出发是否指向存在的文件。
4. PR 正文里有一句可核对的事实陈述与实际不符（提交号、路径、文件名列表、对改动的描述、对预检规则的描述）。

阻断清单之外的发现（措辞建议等）一律记为观察。必需检查 `ci-ok` 与 `DevSkim` 的状态由主控在合入时核对。

## 七步闸门：取托管 CI 的证据

托管作业：运行号 `48254729859`，作业号 `148133508847`。发本任务时它可能还在跑；先用 `gh run view 48254729859 --repo Newchanlun/NewChanlun --json status,conclusion` 看状态，没跑完就隔几分钟再看，直到 `completed`，期间先做其余各项。用 `gh api repos/Newchanlun/NewChanlun/commits/5a35e7b15311ee4fcaf672bd4eac33f9635abbaa/check-runs --paginate` 找名为 `formal-math-pr` 的 check-run，核对 `app.id` 为 `15368`、`completed/success`、`head_sha` 等于本轮的头；用 `gh run view 48254729859 --repo Newchanlun/NewChanlun --job 148133508847 --log` 取日志，自己找出 `FM_CI PREFLIGHT_OK`、`FM MODE`、`FM RUNNER`、`FM STEP 1` 至 `FM STEP 7`、`FM RESULT`、`FM_CI GREEN` 各行（某步若按设计对只改 README 的 PR 跳过或空跑，照实抄录该行），核对 `base`、`head` 与本轮绑定相同、第 1 步的 `role=infra`、结果为绿；`FM RUNNER blob=` 后的对象号等于 `git rev-parse a7d34a231e55075ebb8886ba50d5214f4a81d9f2:formal_math/verification/runner/run.py`（主控算得 `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`，你自己重算）；该运行的事件是 `pull_request_target`。

## 结论与记录

结论取 `PASS`、`PASS+NOTES`（有观察）、`BLOCK`、`INFRA` 之一。把核验记录作为一条评论贴到 PR #2704（`gh pr comment 2704 --repo Newchanlun/NewChanlun --body-file <文件>`），写明：核验者（写你实际运行的模型与档位）、结论、`head_sha`、`base_sha`、`base_branch`、你重算的 `patch-id`、闸门证据（运行与作业编号、你从日志取到的各行）、各阻断项的核对做法与结果、观察。给 `BLOCK` 时写出完整依据与可直接替换的句子。发评前再读一次 PR 的头与正文，确认与本轮绑定和上面的正文摘要相同。

## 环境（照做）

你在 Mac（Apple Silicon），起始目录是共享主检出 /Users/silencehan/Projects/NewChanlun，不得在里面做任何写操作，也不得在其中 git fetch 或建工作树。工作目录在 OrbStack Linux 的 /var/tmp/fm-pre-verify-2704-r2/：无 blob 克隆（git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git），只用 git show、git diff、git ls-tree 读对象，不必检出。本任务不需要 Lean。不触碰旧目录 formal/，不跑 cargo、rustc。Mac 上同时有别的工位在 /var/tmp/ 下工作，不碰它们。每条 shell 命令短而单一用途。收尾：发完评论后删掉 /var/tmp/fm-pre-verify-2704-r2/。

## 回复

回复正文写：结论、PR 评论的链接、发评时刻你看到的远端 `main` 提交号；给 `BLOCK` 时把阻断项全文写在回复里。最后一行写 `RESULT: <PASS|PASS+NOTES|BLOCK|INFRA>，head 5a35e7b15311ee4fcaf672bd4eac33f9635abbaa，base a7d34a231e55075ebb8886ba50d5214f4a81d9f2，patch-id <你重算的值>`。
