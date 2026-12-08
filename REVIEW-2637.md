你是 PR #2637（仓库 `Newchanlun/NewChanlun`，https://github.com/Newchanlun/NewChanlun/pull/2637 ）的非作者独立核验工位（第一轮）。只做核验：不合入，不改 PR 的状态、标题或正文，不推任何业务分支，不改任何 issue。合入由主控做。用简体中文。

## 绑定

- `head_sha`：`e0b11622d5113a07ed7ac698a15b4511e9d2dd8d`（分支 `audit/fm-w4-wave2`，角色 `audit`）
- `base_sha`：`d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d`
- `base_branch`：`main`
- 期望的 `git diff "$base_sha" "$head_sha" | git patch-id --stable`：`9f5a8e59a80671f11395d0434eb46be3bcb40d0d`（你自己重算并核对）

开工先核对 PR 当前的头是否还是上面的 `head_sha`。不是的话停下，回报实际的头，不要自行改绑。核验期间或收尾时主干若又前进，照实写在记录里，不要因此把对上面这组绑定的裁定改成 `BLOCK`，也不要因此拖延发评。

## 被审对象

PR 的差分与 PR 正文（发本任务时正文的 `gh pr view 2637 --repo Newchanlun/NewChanlun --json body -q .body | sha256sum` 为 `9be2295e9f361412da59430026283eec8d330853bbf29612196a30eb6fdb1910`，`wc -c` 为 8881）。

差分是 `formal_math/Chan/Audit/Math/`、`Separation/`、`Cases/` 下 15 个新增文件，清单与各自的行数、定理数见 PR 正文的表。

这些文件没有冻结清单：它们是审计线的见证，证明体已经写完。草稿与草稿阶段的核验报告在分支 `wip/fm-pre-research-mirror`，提交号见 PR 正文「草稿的来源与返修」一节的表。草稿阶段的核验绑定的是返修前的文件，你可以读它们的报告当线索，但不能当证据：本轮的每一项都要你自己核。

## 阻断清单（封闭）

只有下列情形给 `BLOCK`，并且要把查到的阻断项一次列全，不要查到一项就停：

1. 七步闸门在上面的 `base_sha`、`head_sha` 上没有全绿。**取托管 CI 的证据，不要在 Mac 上启动闸门**（做法见下一节）。设施原因的失败不算，结论写 `INFRA`。
2. 某条定理说明的不是它对应的那一组或那个附录条目所称的分离或否定：结论被偷换成更弱的或另一件事（标题说「三规则两两不同」而结论只比了两条；说「同一输入」而两边实际用了不同输入；说否证了某条字面命题而否证的是另一条）。对照 `formal_math/formalization.yaml` 里该组的描述、`Chan/Audit/Literal/` 里对应的字面声明与三张票（#2629、#2630、#2631）的结论评论，49 条定理逐条写「是」或「不是，差在哪」。
3. 某个见证的输入不是由构造出的行情、K 线、笔或段表经主干定义算出，而是拿自由布尔、自由数值或手填的中间结构顶替了本该由主干函数算出的东西。手构的分解、塔、规则、分析器本身不算阻断，但要核：文件里是否证了它的合法性（或由类型保证），PR 正文「这些见证没有说的事」是否如实写了它是手构的。正文没写而实际是手构的，按第 6 项记。
4. 15 个文件里出现 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`extern`、`implemented_by`、`partial`、`set_option`、`#eval`，或某条定理的 `#print axioms` 出现 `propext`、`Classical.choice`、`Quot.sound` 以外的公理。
5. 15 个文件的模块文档、节标题或某条公开声明的文档串里有与该声明的签名、定义体或见证数据不符的句子（见证写得超出它的具体数据，把合成行情说成历史行情，把手构分解说成规范塔，等等）。逐句核，给出不符的那一句、它所在的文件与行、以及依据。文档串里出现的课行号到 `docs/chanlun/text/blog/` 的博文正本核对行号、逐字、作者归属与行内注，有误按本项记。
6. PR 正文里有一句可以核对的事实陈述与实际不符（提交号、路径、行数、条数、哈希、命令输出、对文件内容的描述、对草稿阶段核验结论的转述）。正文「这些见证没有说的事」一节的每一条限定，核它是否属实；该节漏掉了某个会让结论被读大的限定，也按本项记，并写出该补的那一句。正文说 9 个文件与草稿逐字节相同、#2629 的 6 个文件有返修（删 `set_option` 行、去掉一处未用绑定、改文档串）：请把 15 个文件与镜像里的草稿逐个比一下，核对返修是否只有正文说的那些。
7. 差分里有 `formal_math/Chan/Audit/Math/`、`Separation/`、`Cases/` 以外的路径，或改动了已有文件；某个模块的导入违反基线 `formal_math/verification/` 里预检与审计器的分层规则（例如 `Chan.Audit` 导入 `ChanTest`），或与主干已有声明重名。

阻断清单之外的发现一律记为观察，不影响结论。必需检查 `ci-ok` 与 `DevSkim` 在 `head_sha` 上的状态由主控在合入时核对，不在你的清单里。

## 请你裁定的三点

1. B-20：PR 给了两种读法各一份证书（`Fm83Nest.lean` 分离主档与严格档，`Fm83NestLiteral.lean` 否证全称字面命题），没有选定其一。请判这两份各自证的是否就是所称的事，正文与文档串有没有把「否证全称命题」写成「区间套不成立」之类更强的话。
2. B-17、B-22、B-37 三组正文写的是留空或只做了一层。请判对应文件的文档串有没有哪一句让人读成该组已经分离或否证完毕。
3. `Fm85AuthorCases.lean`：输入是按判例库的字面数值与相对序构造的合成序值。请对着基线 `formal_math/sources/cases/fm60a/author-statements/kernel-cases.jsonl` 核它用到的数值与相对序是否确实出自判例库，文档串有没有把合成序值说成历史行情或原图回归。

另提示一处已知的同类问题，照查：同批的 PR #2636 第一轮核验（评论 https://github.com/Newchanlun/NewChanlun/pull/2636#issuecomment-7504863176 ）查出的阻断全是文档串与正文把见证说大或说错（手构的塔与分解的深度、规则、切点、是否局部规范；辅助函数文档串与其实际行为不符）。本 PR 的起草工位与流程相同，请对每个手构的塔、分解、规则、分析器实算它的深度、合法性与是否局部规范，对照文档串与正文逐句核。

## 七步闸门：取托管 CI 的证据

托管作业已经跑完：运行号 `47976032479`，作业号 `147173495360`。用 `gh api repos/Newchanlun/NewChanlun/commits/e0b11622d5113a07ed7ac698a15b4511e9d2dd8d/check-runs --paginate` 找名为 `formal-math-pr` 的 check-run，核对 `app.id` 为 `15368`、`completed/success`、`head_sha` 等于本轮的头；用 `gh run view 47976032479 --repo Newchanlun/NewChanlun --job 147173495360 --log` 取日志，自己找出 `FM_CI PREFLIGHT_OK`、`FM MODE`、`FM RUNNER`、`FM STEP 1` 至 `FM STEP 7`、`FM RESULT`、`FM_CI GREEN` 各行，核对 `base`、`head`、`trusted` 与本轮绑定相同、七步各自 `GREEN`、第 1 步的 `role=audit`、第 7 步是 168 个模块与 3664 条锁行；`FM RUNNER blob=` 后的对象号等于 `git rev-parse d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d:formal_math/verification/runner/run.py`（主控算得 `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`，你自己重算）；该运行的事件是 `pull_request_target`。这个头上还有一次更早的失败运行属于追平之前的旧头（见正文「追平记录」），不要取错。日志与上面对不上的，贴出原始行，按第 1 项处理；设施原因就结论 `INFRA`。

## 结论与记录

结论取 `PASS`、`PASS+NOTES`（有观察）、`BLOCK`、`INFRA` 之一。把核验记录作为一条评论贴到 PR #2637 上（`gh pr comment 2637 --repo Newchanlun/NewChanlun --body-file <文件>`），记录里写明：核验者（模型与档位，写你实际运行的模型）、结论、`head_sha`、`base_sha`、`base_branch`、你重算的 `patch-id`、七步闸门的证据来源（托管运行与作业的编号、你自己从日志取到的各步结果行）、各阻断项的核对做法与结果、两点裁定、观察。给 `BLOCK` 时，每个阻断项都写出完整的依据；需要逐句替换的，把完整的逐句替换清单（原句与替换句）直接写在评论和回复正文里，不能只落盘在 Mac 路径。记录里只写你核过的事实，不写概括句。

发评之前再读一次 PR 的头与正文，确认与本轮绑定和上面的正文摘要相同；不同就停下，照实回报。

## 次序（照做）

1. 各项核对做完、评论草稿写好后，先运行一次镜像同步 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-verify-2637-r1"`，把证据同步上去，记下镜像提交。
2. 然后发 PR 评论。
3. 评论发出后清理你在 Orb 里建的工作目录，随即结束回合。

**不要向主控提问后等待。** 任何需要等的事都自己轮询；拿不准的地方按你的判断做，并把判断写进记录。

## 环境与纪律（照做）

- 你在 Mac（Apple Silicon）上，起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages` 与只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 不得写入、不得改权限。严禁从源码编译 Mathlib。严禁触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 任务目录（只放报告、脚本、日志）：`/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2637-r1`。外置盘只剩约 19 GiB，Mac 数据卷也紧：克隆与构建产物都放 OrbStack Linux 的 `/var/tmp/fm-pre-verify-2637-r1/`。先 `df -h`（Mac 与 Orb）写进记录。
- 检出：在 `/var/tmp/fm-pre-verify-2637-r1/` 做无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts docs/chanlun/text/blog`），取到 `head_sha` 与 `base_sha`。不下载整仓压缩包。
- 编译在 OrbStack 的 Ubuntu（Lean 4.36.0）里做，`lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。依赖：Orb 盘够放 7.3 G 就按基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」拷独占副本；不够就把只读金源用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到你自己克隆的 `formal_math/.lake/packages`，收尾卸载。`#print axioms` 与你自己的核对需要编译这 15 个模块：`LEAN_NUM_THREADS=4 lake build --wfail` 指定这 15 个模块即可，不必全包构建。
- 每条 shell 命令保持短、单一用途；多行脚本先写成文件再运行；命令里不写 `rm -rf` 指向你自己目录以外的路径，删除前先确认目录里没有挂载点。后台任务没有结束之前不结束回合。每完成一项核对就把结论追加进任务目录的 `REPORT.md`。任务若被打断后续跑，先清点已有的东西再接着做。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。

## 回复

回复正文写：结论、PR 评论的链接、镜像提交、发评时刻你看到的远端 `main` 提交号；给 `BLOCK` 时把阻断项与替换清单的全文也写在回复里。最后一行写 `RESULT: <PASS|PASS+NOTES|BLOCK|INFRA>，head e0b11622d5113a07ed7ac698a15b4511e9d2dd8d，base d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d，patch-id <你重算的值>`。
