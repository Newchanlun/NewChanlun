你是 PR #2704（仓库 `Newchanlun/NewChanlun`，https://github.com/Newchanlun/NewChanlun/pull/2704 ）追平后的非作者窄重验工位。只做核验：不合入，不改 PR 的状态、标题或正文，不推任何业务分支，不改任何 issue。用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。不向主控提问后等待。

## 背景

第二轮独审（https://github.com/Newchanlun/NewChanlun/pull/2704#issuecomment-7545018751 ）对 `head_sha` `5a35e7b15311ee4fcaf672bd4eac33f9635abbaa`、`base_sha` `a7d34a231e55075ebb8886ba50d5214f4a81d9f2`、`patch-id` `77808617056be2c5fde6abb5946d9ef0e17e4563` 给了 `PASS+NOTES`。之后主干前进到 `481c72f77b2b3087662ddcb14560c54b0ef64092`，作者加了一个追平合并提交，新头 `86548c08933fae455608dbc3fcf32c6459479ba8`。追平段带进了 `formal_math/` 下的改动（PR #2703 合入的六个新文件）与 `.github/workflows/ci.yml` 等改动，命中 `.agents/playbooks/shipping.md` 方向 A 的排除清单，所以不能机械重绑定，由你做非作者窄重验。作者另把 PR 正文里 `git diff` 命令的基线与头改成了新的一对，其余正文不动；改前正文的 SHA-256 是 `8a08aaee4b3754fa4ad50464f1d65b620c62b6eebb46bac74392ab47e572b983`，改后应为 `995d06c1a99d70af90bda1be654d57db8f032e039496f21616531cead19d7a18`。

## 新绑定

- `head_sha`：`86548c08933fae455608dbc3fcf32c6459479ba8`（分支 `infra/fm-readme-formal-lab`，角色 `infra`）
- `base_sha`：`481c72f77b2b3087662ddcb14560c54b0ef64092`
- `base_branch`：`main`
- 期望的 `patch-id --stable`：`77808617056be2c5fde6abb5946d9ef0e17e4563`（自己重算）

## 阻断清单（封闭）

1. 新头的父提交不是「已审头 `5a35e7b1…` 与新基线 `481c72f7…`」这一对，或已审头不是新基线的祖先关系之外的东西（核 `git merge-base --is-ancestor` 三条：旧基线是新基线的祖先、已审头是新头的祖先、新基线是新头的祖先）。
2. `git diff <新基线> <新头>` 有 `formal_math/README.md` 以外的路径，或新头上 `formal_math/README.md` 的 blob 与已审头上的不同，或 `patch-id` 与已审的不同。
3. 追平段（`git diff a7d34a231e55075ebb8886ba50d5214f4a81d9f2 481c72f77b2b3087662ddcb14560c54b0ef64092`）的改动让 README 新增句或改写句里的某个事实陈述不再成立（逐句对照：`ChanDyn/`、`ChanChallenge/`、`ChanExplore/` 的内容，`formal_lab/` 的依赖方向，`formal_lab/README.md`「入库」一节的表，预检角色表），或改动了预检对 `infra` 角色只改 README 的判定（`formal_math/verification/precheck/precheck.py` 的角色表）。
4. PR 正文与改前相比，除 `git diff` 命令里的两个提交号之外还有别的改动；或改后的两个提交号不是新基线与新头。
5. 新头上 `ci-ok`、`DevSkim`、`formal-math-pr` 三项不是 `completed/success`、`app.id` 不是 `15368`；`formal-math-pr` 的日志（运行 `48262024427`，作业 `148158019402`，用 `gh run view 48262024427 --repo Newchanlun/NewChanlun --job 148158019402 --log` 取）里 `base`、`head` 与新绑定不同，第 1 步不是 `role=infra`，或结果不是绿。发本任务时这项可能还在跑；用 `gh run view 48262024427 --repo Newchanlun/NewChanlun --json status,conclusion` 看，没跑完就隔几分钟再看，期间先做其余各项。

第二轮已核且不受追平影响的各项沿用第二轮结论。其余发现记为观察。

## 结论与记录

结论取 `PASS`、`PASS+NOTES`、`BLOCK`、`INFRA` 之一。记录作为一条评论贴到 PR #2704（`gh pr comment 2704 --repo Newchanlun/NewChanlun --body-file <文件>`），写明：核验者（实际运行的模型与档位）、结论、新的 `head_sha`、`base_sha`、`base_branch`、你重算的 `patch-id`、各项核对做法与结果（含三条祖先关系、README blob、追平段路径清单的摘要、正文前后摘要与 diff、三项检查与日志里抄出的 `FM STEP 1`、`FM RESULT` 等行）、观察；结论成立时写明「本结论连同第二轮结论，绑定上述新 head、base 与 patch-id」。发评前再读一次 PR 头。

## 环境

你在 Mac（Apple Silicon），起始目录是共享主检出 /Users/silencehan/Projects/NewChanlun，不得在里面做任何写操作，也不得在其中 git fetch 或建工作树。工作目录在 OrbStack Linux 的 /var/tmp/fm-pre-verify-2704-rebind/：无 blob 克隆（git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git），只用 git show、git diff、git ls-tree、git merge-base 读对象。本任务不需要 Lean。不触碰旧目录 formal/，不跑 cargo、rustc。Mac 上同时有别的工位在 /var/tmp/ 下工作，不碰它们。每条 shell 命令短而单一用途。收尾：发完评论后删掉 /var/tmp/fm-pre-verify-2704-rebind/。

## 回复

回复正文写：结论、PR 评论的链接、发评时刻远端 `main` 提交号。最后一行写 `RESULT: <PASS|PASS+NOTES|BLOCK|INFRA>，head 86548c08933fae455608dbc3fcf32c6459479ba8，base 481c72f77b2b3087662ddcb14560c54b0ef64092，patch-id <你重算的值>`。
