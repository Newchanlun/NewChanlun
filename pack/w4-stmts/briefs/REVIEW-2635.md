你是 PR #2635（仓库 `Newchanlun/NewChanlun`，https://github.com/Newchanlun/NewChanlun/pull/2635 ）的非作者独立核验工位（第一轮）。只做核验：不合入，不改 PR 的状态、标题或正文，不推任何业务分支，不改任何 issue。合入由主控做。用简体中文。

## 绑定

- `head_sha`：`25f7bebb53895d491a4618eede89bb391db47676`（分支 `proof/fm-w4-batch1`，角色 `proof`）
- `base_sha`：`d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d`
- `base_branch`：`main`
- 期望的 `git diff "$base_sha" "$head_sha" | git patch-id --stable`：`7dda4b75a7b977b07fc206171da1387b6182479d`（你自己重算并核对）

开工先核对 PR 当前的头是否还是上面的 `head_sha`。不是的话停下，回报实际的头，不要自行改绑。核验期间或收尾时主干若又前进，照实写在记录里，不要因此把对上面这组绑定的裁定改成 `BLOCK`，也不要因此拖延发评。

## 被审对象

PR 的差分与 PR 正文（发本任务时正文的 `gh pr view 2635 --repo Newchanlun/NewChanlun --json body -q .body | sha256sum` 为 `b3ec50f8814af790294e6e7854fbfea3a386cc743d78eab226bec314dbafbb37`，`wc -c` 为 12102）。

- `formal_math/Chan/Proofs/CenterBasics.lean`、`formal_math/ChanTest/CenterBasicsWitnesses.lean`（#2622）
- `formal_math/Chan/Proofs/KlineBasics.lean`、`formal_math/ChanTest/KlineBasicsWitnesses.lean`（#2623）
- `formal_math/Chan/Proofs/ProxyKernel.lean`、`formal_math/ChanTest/ProxyKernelWitnesses.lean`（#2624）
- `formal_math/Chan/Proofs/StructImpulseBasics.lean`、`formal_math/ChanTest/StructImpulseWitnesses.lean`（#2625）

冻结陈述在孤立分支 `pack/w4-stmts`，目录 `pack/w4-stmts/`，同目录有 `SHA256SUMS`（取提交 `d395dc1a1beaafa2acd56bb5c6edc16a023a3963`，八个冻结文件都在）。对应关系：

| 入库文件 | 冻结文件 | 说明 |
|---|---|---|
| `CenterBasics.lean` | `Fm20Frozen.lean` | 73 条定理、1 个辅助定义。 |
| `CenterBasicsWitnesses.lean` | `Fm20Witnesses.lean` | 11 条判例。入库时按任务书删掉了重复的 `evens` 定义，改为导入并引用 `Chan.Proofs.CenterBasics.evens`；这一处差别是预期的，不算阻断，其余声明应一致。 |
| `KlineBasics.lean` | `Fm30Frozen.lean` | 27 条定理、2 个辅助定义。 |
| `KlineBasicsWitnesses.lean` | `Fm30Witnesses.lean` | 6 条判例。 |
| `ProxyKernel.lean` | `Fm40aFrozen.lean` | 62 条定理、4 个辅助定义。 |
| `ProxyKernelWitnesses.lean` | `Fm40aWitnesses.lean` | 3 条判例。 |
| `StructImpulseBasics.lean` | `Fm40bFrozen.lean` | 60 条定理、11 个 `def` 与 1 个 `abbrev`。 |
| `StructImpulseWitnesses.lean` | `Fm40bWitnesses.lean` | 23 条判例，应当逐字节相同。 |

## 阻断清单（封闭）

只有下列情形给 `BLOCK`，并且要把查到的阻断项一次列全，不要查到一项就停：

1. 七步闸门在上面的 `base_sha`、`head_sha` 上没有全绿。**取托管 CI 的证据，不要在 Mac 上启动闸门**（做法见下一节）。设施原因的失败不算，结论写 `INFRA`。
2. 某条公开定理的类型与冻结文件里同名陈述的类型不一致，或某个公开辅助定义的定义体与冻结文件不一致，或八个文件里出现冻结清单以外的公开声明。类型要在 Lean 里核（例如对每条冻结陈述写 `example : <冻结文件里的类型> := @<入库定理全限定名>` 并编译，或用元程序比较表达式），不能只做文本比对。上表说明栏写明的 `evens` 一处不算。
3. 八个文件里出现 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`extern`、`implemented_by`、`partial`、`set_option`、`#eval`，或某条公开定理的 `#print axioms` 出现 `propext`、`Classical.choice`、`Quot.sound` 以外的公理。判例文件里的 `decide +kernel` 不在这一项里。
4. 八个文件的模块文档、节标题或某条公开声明的文档串里有与该声明的签名或定义体不符的句子（充分条件写成必要条件，带前提的写成无条件，判例写得超出它的具体数据，等等）。逐句核，给出不符的那一句、它所在的文件与行、以及依据。`private` 声明的文档串不在这一项里。**课行号引文单独核**：`CenterBasicsWitnesses.lean` 的节标题与文档串里出现 `054:24`，到 `docs/chanlun/text/blog/` 的博文正本核对行号、是否逐字或如实转述、是否作者本人的话、有没有行内注；其余文件若出现课行号同样核。引文有误按本项记阻断。
5. PR 正文里有一句可以核对的事实陈述与实际不符（提交号、路径、行数、条数、哈希、命令输出、对文件内容的描述、每条陈述出自谁）。正文里明说是「按证明工位的回报」的句子，核它是否如实转述了票上的记录（#2622 至 #2625 的评论），不要求你重做那些运行。「陈述的来源」一节的条数算术（例如 #2625「原稿 45 条未改、1 条改写、3 条替换、新增 11 条」合计 60）请对着 `pack/w4-fm40b` 分支上的 `Fm40bStmts.lean`（初稿，提交 `fadc7fd54bc2f654317ed33c0dc14a1c7eaf51ac`）、`r1/`、`r2/`、`r3/` 各版与冻结件核一遍。
6. 差分里有上面八个文件以外的路径，或改动了已有文件，或动了 `formal_math/Chan/Proxy/` 三个文件。
7. 某条公开定理与主干（`base_sha`）已有的某条公开定理是同一个陈述（同一组前提、同一个结论，仅名字不同），而证明体没有直接引用主干那条。给出主干定理的全限定名并用 `#check` 核过。主干的 `private` 引理不算；本 PR 里的 `private` 引理也不算。反例先行的报告里列过一批「与主干同题或可直接特化」的候选（分支 `wip/fm-pre-research-mirror` 提交 `3467efa24f37c5776632586142e5e44d770cdb84` 的 `pre-research/fm-pre-w4-cex-fm20/REPORT.md`、`fm-pre-w4-cex-fm30/REPORT.md`、`fm-pre-w4-cex-fm40a/REPORT.md`），从那里查起。

阻断清单之外的发现一律记为观察，不影响结论。必需检查 `ci-ok` 与 `DevSkim` 在 `head_sha` 上的状态由主控在合入时核对，不在你的清单里。

## 请你裁定的两点

1. 端点三难一节（`StructImpulseBasics.lean` 第五节）把「单笔取零」的两种口径用 `SingleZero` 的 `Option` 参数并列，没有选定其一；正文与文档串是否把这一点说清了、有没有哪一句让人读成「三难已无条件成立」。说不清的按第 4 或第 5 项给出逐句替换。
2. 第 7 项若查到同题：可以放行并记为观察的情形只有「主干那条是 `private`」；其余请明确给阻断并写明要改成引用哪一条。

## 七步闸门：取托管 CI 的证据

托管作业已经跑完：运行号 `47972894422`，作业号 `147163120977`。用 `gh api repos/Newchanlun/NewChanlun/commits/25f7bebb53895d491a4618eede89bb391db47676/check-runs --paginate` 找名为 `formal-math-pr` 的 check-run，核对 `app.id` 为 `15368`、`completed/success`、`head_sha` 等于本轮的头；用 `gh run view 47972894422 --repo Newchanlun/NewChanlun --job 147163120977 --log` 取日志，自己找出 `FM_CI PREFLIGHT_OK`、`FM MODE`、`FM RUNNER`、`FM STEP 1` 至 `FM STEP 7`、`FM RESULT`、`FM_CI GREEN` 各行，核对 `base`、`head`、`trusted` 与本轮绑定相同、七步各自 `GREEN`、第 1 步的 `role=proof`、第 7 步是 161 个模块与 3664 条锁行；`FM RUNNER blob=` 后的对象号等于 `git rev-parse d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d:formal_math/verification/runner/run.py`（主控算得 `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`，你自己重算）；该运行的事件是 `pull_request_target`。这个头上还有一次更早的失败运行属于追平之前的旧头（见正文「追平记录」），不要取错。日志与上面对不上的，贴出原始行，按第 1 项处理；设施原因就结论 `INFRA`。

## 结论与记录

结论取 `PASS`、`PASS+NOTES`（有观察）、`BLOCK`、`INFRA` 之一。把核验记录作为一条评论贴到 PR #2635 上（`gh pr comment 2635 --repo Newchanlun/NewChanlun --body-file <文件>`），记录里写明：核验者（模型与档位，写你实际运行的模型）、结论、`head_sha`、`base_sha`、`base_branch`、你重算的 `patch-id`、七步闸门的证据来源（托管运行与作业的编号、你自己从日志取到的各步结果行）、各阻断项的核对做法与结果、两点裁定、观察。给 `BLOCK` 时，每个阻断项都写出完整的依据；需要逐句替换的，把完整的逐句替换清单（原句与替换句）直接写在评论和回复正文里，不能只落盘在 Mac 路径。记录里只写你核过的事实，不写概括句。

发评之前再读一次 PR 的头与正文，确认与本轮绑定和上面的正文摘要相同；不同就停下，照实回报。

## 次序（照做）

1. 各项核对做完、评论草稿写好后，先运行一次镜像同步 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-verify-2635-r1"`，把证据同步上去，记下镜像提交。
2. 然后发 PR 评论。
3. 评论发出后清理你在 Orb 里建的工作目录，随即结束回合。

**不要向主控提问后等待。** 任何需要等的事都自己轮询；拿不准的地方按你的判断做，并把判断写进记录。

## 环境与纪律（照做）

- 你在 Mac（Apple Silicon）上，起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages` 与只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 不得写入、不得改权限。严禁从源码编译 Mathlib。严禁触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 任务目录（只放报告、脚本、日志）：`/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2635-r1`。外置盘只剩约 19 GiB，Mac 数据卷也紧：克隆与构建产物都放 OrbStack Linux 的 `/var/tmp/fm-pre-verify-2635-r1/`。先 `df -h`（Mac 与 Orb）写进记录。
- 检出：在 `/var/tmp/fm-pre-verify-2635-r1/` 做无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts docs/chanlun/text/blog`），取到 `head_sha` 与 `base_sha`。不下载整仓压缩包。
- 编译在 OrbStack 的 Ubuntu（Lean 4.36.0）里做，`lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。依赖：Orb 盘够放 7.3 G 就按基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」拷独占副本；不够就把只读金源用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到你自己克隆的 `formal_math/.lake/packages`，收尾卸载。类型比对与 `#print axioms` 需要编译这八个模块：`LEAN_NUM_THREADS=4 lake build --wfail` 指定这八个模块即可（主控在另一台机器上实测 2213 个作业，约十几秒到一两分钟），不必全包构建。
- 每条 shell 命令保持短、单一用途；多行脚本先写成文件再运行；命令里不写 `rm -rf` 指向你自己目录以外的路径，删除前先确认目录里没有挂载点。后台任务没有结束之前不结束回合。每完成一项核对就把结论追加进任务目录的 `REPORT.md`。任务若被打断后续跑，先清点已有的东西再接着做。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。

## 回复

回复正文写：结论、PR 评论的链接、镜像提交、发评时刻你看到的远端 `main` 提交号；给 `BLOCK` 时把阻断项与替换清单的全文也写在回复里。最后一行写 `RESULT: <PASS|PASS+NOTES|BLOCK|INFRA>，head 25f7bebb53895d491a4618eede89bb391db47676，base d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d，patch-id <你重算的值>`。
