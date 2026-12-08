你是 PR #2682（仓库 `Newchanlun/NewChanlun`，https://github.com/Newchanlun/NewChanlun/pull/2682 ）的非作者独立核验工位（第一轮）。只做核验：不合入，不改 PR 的状态、标题或正文，不推任何业务分支，不改任何 issue。合入由主控做。用简体中文。

## 绑定

- `head_sha`：`1cdc6a178abc99a9bc13b6998b367f272f526eef`（分支 `proof/fm-w4-batch3`，角色 `proof`）
- `base_sha`：`85116cdac6f24c2e9e1516e1834097f9758e5dbf`
- `base_branch`：`main`
- 期望的 `git diff "$base_sha" "$head_sha" | git patch-id --stable`：`bfd25f4e3e62749fe5080055567d74894f2e3931`（你自己重算并核对）

开工先核对 PR 当前的头是否还是上面的 `head_sha`。不是的话停下，回报实际的头，不要自行改绑。核验期间或收尾时主干若又前进，照实写在记录里，不要因此把对上面这组绑定的裁定改成 `BLOCK`，也不要因此拖延发评。

## 被审对象

PR 的差分与 PR 正文（发本任务时正文的 `gh pr view 2682 --repo Newchanlun/NewChanlun --json body -q .body | sha256sum` 为 `{c['bodysha']}`，`wc -c` 为 {c['bodylen']}）。

九个新增文件（都在 `formal_math/` 下）：`Chan/Proofs/CarryNineBasics.lean`、`ChanTest/CarryNineWitnesses.lean`、`ChanTest/CarryNineBoundaryWitnesses.lean`（#2667），`Chan/Proofs/SameLevelNoCapBasics.lean`、`ChanTest/SameLevelNoCapWitnesses.lean`（#2668），`Chan/Proofs/LivenessBasics.lean`、`ChanTest/LivenessWitnesses.lean`（#2669），`Chan/Proofs/PenBasics.lean`、`ChanTest/PenBasicsWitnesses.lean`（#2670）。

冻结陈述在孤立分支 `pack/w4-stmts`，目录 `pack/w4-stmts/`，同目录有 `SHA256SUMS`。各票的冻结提交：#2667 `19a8e0ebc4cf50d0b35d5f28e90d15f86a6b9a4d`（`Fm22Frozen.lean`、`Fm22Witnesses.lean`、`Fm22BoundaryWitnesses.lean`），#2668 `24c03e462bca4271d85e1e2ec58913c28a6e3388`（`Fm23Frozen.lean`、`Fm23Witnesses.lean`），#2669 `d2137442d7ad998fcd0f79b53a0c2780afd81396`（`Fm50Frozen.lean`、`Fm50Witnesses.lean`），#2670 `6f622bab05039aa1cc900f10e4304b3484fe9344`（`Fm32Frozen.lean`、`Fm32Witnesses.lean`）。入库文件与冻结文件的对应关系见 PR 正文「内容」一节的表。见证文件在各自证明分支头上与冻结件逐字节相同，此后只改了文档串、节标题与模块说明（正文「本 PR 的文件与证明分支上的文件的差别」一节写了各文件处数）；`Chan/Proofs/` 四个文件的冻结件里有两份是草稿体例，入库时改成了 `module` 体例。主控照四轮文字预审改过文档串，替换后的文字没有经第二人核过，本轮请逐句核。正文「内容」一节的 numstat 命令写的是开 PR 时的一组基线与头（`931fe91b72cac43d9a13d4e26d650a731cd3fc2f`、`d8d2b49b7eb85da8a1d1b6c3446538e16c67bbd0`），其后为追平主干又加了一个合并提交；那一段主干改动不碰 `formal_math/`，请核这一点，并核正文的数字对本轮绑定是否仍成立。

## 阻断清单（封闭）

只有下列情形给 `BLOCK`，并且要把查到的阻断项一次列全，不要查到一项就停：

1. 七步闸门在上面的 `base_sha`、`head_sha` 上没有全绿。**取托管 CI 的证据，不要自己启动闸门**（做法见下一节）。设施原因的失败不算，结论写 `INFRA`。
2. 某条公开定理的类型与冻结文件里同名陈述的类型不一致，或某个公开辅助定义的定义体与冻结文件不一致，或九个文件里出现冻结清单以外的公开声明。类型要在 Lean 里核（例如对每条冻结陈述写 `example : <冻结文件里的类型> := @<入库定理全限定名>` 并编译，或用元程序比较表达式），不能只做文本比对。见证文件对照冻结件核「除文档串、节标题与模块说明外逐字相同」。
3. 九个文件里出现 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`extern`、`implemented_by`、`partial`、`set_option`、`#eval`，或某条公开定理的 `#print axioms` 出现 `propext`、`Classical.choice`、`Quot.sound` 以外的公理。判例文件里的 `decide +kernel` 不在这一项里。
4. 九个文件的模块文档、节标题或某条公开声明的文档串（含辅助定义的）里有与该声明的签名、定义体或判例数据不符的句子（充分条件写成必要条件，带前提的写成无条件，判例写得超出它的具体数据，手给的输入没有写明是手给的而让人读成一般结论，辅助定义的文档串与它在边界输入上的实际行为不符，笔数、根数、下标、价位与陈述不一致，等等）。逐句核，能用内核实算的就实算，给出不符的那一句、它所在的文件与行、以及依据。`private` 声明的文档串不在这一项里。文中若出现课行号，到 `docs/chanlun/text/blog/` 的博文正本核对。
5. PR 正文里有一句可以核对的事实陈述与实际不符（提交号、路径、行数、条数、哈希、命令输出、对文件内容的描述、各文件文档串改动的处数、「九个文件去掉文档串、节标题与模块说明之后与各自证明分支头上的文件逐字相同」、对模型与工位的描述、对票上评论的指向）。「读结论时要带上的限定」一节每一条是否属实、有没有漏掉会让结论被读大的限定，也按本项核。
6. 差分里有上面九个文件以外的路径，或改动了已有文件。
7. 某条公开定理与主干（`base_sha`）已有的某条公开定理是同一个陈述（同一组前提、同一个结论，仅名字不同），而证明体没有直接引用主干那条。给出主干定理的全限定名并用 `#check` 核过。主干的 `private` 引理不算；本 PR 里的 `private` 引理也不算。四票各自的起草报告里有逐项对照主干的表（见票上评论），从那里查起。

阻断清单之外的发现一律记为观察，不影响结论。必需检查 `ci-ok` 与 `DevSkim` 在 `head_sha` 上的状态由主控在合入时核对，不在你的清单里。

## 请你裁定的三点

1. `LivenessBasics.lean` 的 `decompExistsSpec_all_rules` 与 `ChanTest.LivenessWitnesses` 里名字带 `carryNine` 的两条见证（用的是手给的抽象时钟读层器）：文档串与 PR 正文是否把「规格写得宽所以成立」「时钟是手给的」说清了，有没有哪一句让人读成有内容的结论。
2. `PenBasics.lean` 第 7 项的延迟无界各条与两条强形式陈述，以及 `ChanTest.PenBasicsWitnesses.fm32_witness_erasure_not_forced_by_validPenDecomp`：文档串与正文是否如实区分了「解析算法撤销」与「声明式语义强制」，笔数是否写对（前缀两笔）。
3. 同批前几张 PR 第一轮被打回的全是说明文字把结论说大或与实现不符。请照同样的严格程度逐句核第 4、5 两项。

## 七步闸门：取托管 CI 的证据

托管作业已经跑完：运行号 `48149241712`，作业号 `147771544762`。用 `gh api repos/Newchanlun/NewChanlun/commits/1cdc6a178abc99a9bc13b6998b367f272f526eef/check-runs --paginate` 找名为 `formal-math-pr` 的 check-run，核对 `app.id` 为 `15368`、`completed/success`、`head_sha` 等于本轮的头；用 `gh run view 48149241712 --repo Newchanlun/NewChanlun --job 147771544762 --log` 取日志，自己找出 `FM_CI PREFLIGHT_OK`、`FM MODE`、`FM RUNNER`、`FM STEP 1` 至 `FM STEP 7`、`FM RESULT`、`FM_CI GREEN` 各行，核对 `base`、`head`、`trusted` 与本轮绑定相同、七步各自 `GREEN`、第 1 步的 `role=proof`、第 7 步是 218 个模块与 3664 条锁行；`FM RUNNER blob=` 后的对象号等于 `git rev-parse 85116cdac6f24c2e9e1516e1834097f9758e5dbf:formal_math/verification/runner/run.py`（主控算得 `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`，你自己重算）；该运行的事件是 `pull_request_target`。日志与上面对不上的，贴出原始行，按第 1 项处理；设施原因就结论 `INFRA`。

## 结论与记录

结论取 `PASS`、`PASS+NOTES`（有观察）、`BLOCK`、`INFRA` 之一。把核验记录作为一条评论贴到 PR #2682 上（`gh pr comment 2682 --repo Newchanlun/NewChanlun --body-file <文件>`），记录里写明：核验者（模型与档位，写你实际运行的模型）、结论、`head_sha`、`base_sha`、`base_branch`、你重算的 `patch-id`、七步闸门的证据来源（托管运行与作业的编号、你自己从日志取到的各步结果行）、各阻断项的核对做法与结果、两点裁定、观察。给 `BLOCK` 时，每个阻断项都写出完整的依据；需要逐句替换的，把完整的逐句替换清单（原句与替换句）直接写在评论和回复正文里，不能只落盘在本机路径。记录里只写你核过的事实，不写概括句。

发评之前再读一次 PR 的头与正文，确认与本轮绑定和上面的正文摘要相同；不同就停下，照实回报。

## 次序（照做）

1. 各项核对做完、评论草稿写好后，发 PR 评论。
2. 评论发出后清理你在本机建的临时文件，随即结束回合。

**不要向主控提问后等待。** 任何需要等的事都自己轮询；拿不准的地方按你的判断做，并把判断写进记录。

## 环境与纪律（照做）

- 你在 SafeCode 本机（Linux）。读 git 对象只用只读命令，在主控的工作树里读，例如 `git -C /home/workspace/.t3/worktrees/NewChanlun/t3-fm-w4-coordinator-de5420e83a790cd7 show <提交>:<路径>`；那个工作树属于主控，不得在里面写文件、检出、切分支、`fetch`、`stash` 或提交（主控已把 PR 头、基线与四个冻结提交取到了本地）。读 PR 与 issue 用 `gh`（只读，除最后那条评论外不写）。
- Lean 工作副本 `/home/workspace/fm/tmp-work/w4/rev-src/formal_math`：它的源码与主干 `93e86d558563463f1765b880ae1eb91b454ee6b6` 逐文件相同，含已编好的 `.lake/build`；本 PR 的基线与它之间 `formal_math/` 下没有改动（你自己用 `git diff --name-only 93e86d558563463f1765b880ae1eb91b454ee6b6 85116cdac6f24c2e9e1516e1834097f9758e5dbf -- formal_math` 核一下）。把 PR 头上的九个文件用 `git show` 写进这个副本的对应路径（这九个路径在副本里原本不存在），核对用的草稿 Lean 文件放 `rev-src/formal_math/Scratch/r2682/`。跑 Lean 只走包装脚本：`cd /home/workspace/fm/tmp-work/w4 && LK_W=/home/workspace/fm/tmp-work/w4/rev-src ./lk.sh lake build --wfail <模块…>` 或 `… ./lk.sh lake env lean Scratch/r2682/X.lean`。脚本断网、只读挂依赖、先取全机共享的 Lean 锁 `/home/workspace/fm/lean.lock`：别的会话也在用，排队是正常的，不要绕过锁、不要并行起多个 Lean 进程，每次持锁尽量短。严禁从源码编译 Mathlib。
- 报告目录 `/home/workspace/fm/tmp-work/w4/cex-out/r2682/`：放 `REPORT.md`、脚本、日志。不得改动 `/home/workspace/fm/tmp-work/w4/src/`、`/home/workspace/fm/packages-v4.36.0`、`/home/workspace/fm/tmp-work/lab/` 与其他会话的目录。不触碰旧目录 `formal/`，不跑 `cargo`、`rustc`。
- 收尾：删掉你写进 `rev-src` 的九个文件、`Scratch/r2682/` 与它们在 `rev-src/formal_math/.lake/build` 里的产物（只删这些），报告目录保留。
- 每条 shell 命令保持短、单一用途；多行脚本先写成文件再运行；后台任务没有结束之前不结束回合。所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。

## 回复

回复正文写：结论、PR 评论的链接、报告目录里 `REPORT.md` 的 SHA-256、发评时刻你看到的远端 `main` 提交号；给 `BLOCK` 时把阻断项与替换清单的全文也写在回复里。最后一行写 `RESULT: <PASS|PASS+NOTES|BLOCK|INFRA>，head 1cdc6a178abc99a9bc13b6998b367f272f526eef，base 85116cdac6f24c2e9e1516e1834097f9758e5dbf，patch-id <你重算的值>`。
