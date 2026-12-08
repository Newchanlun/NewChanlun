你是 PR #2655（仓库 `Newchanlun/NewChanlun`，https://github.com/Newchanlun/NewChanlun/pull/2655 ）的非作者独立核验工位（第一轮）。只做核验：不合入，不改 PR 的状态、标题或正文，不推任何业务分支，不改任何 issue。合入由主控做。用简体中文。

## 绑定

- `head_sha`：`4c6eaaad7b45a932b32c9ea74e8132770e7f47f3`（分支 `proof/fm-w4-batch2`，角色 `proof`）
- `base_sha`：`c0fee55a1bc7de5a157c81b8a39c31fadf63305e`
- `base_branch`：`main`
- 期望的 `git diff "$base_sha" "$head_sha" | git patch-id --stable`：`de820f6dcce99808df4923daaf38c89df5fb80cd`（你自己重算并核对）

开工先核对 PR 当前的头是否还是上面的 `head_sha`。不是的话停下，回报实际的头，不要自行改绑。核验期间或收尾时主干若又前进，照实写在记录里，不要因此把对上面这组绑定的裁定改成 `BLOCK`，也不要因此拖延发评。

## 被审对象

PR 的差分与 PR 正文（发本任务时正文的 `gh pr view 2655 --repo Newchanlun/NewChanlun --json body -q .body | sha256sum` 为 `{c['bodysha']}`，`wc -c` 为 {c['bodylen']}）。

七个新增文件（都在 `formal_math/` 下）：`Chan/Proofs/LevelTowerBasics.lean`、`ChanTest/LevelTowerWitnesses.lean`（#2649），`Chan/Proofs/FractalBasics.lean`、`ChanTest/FractalBasicsWitnesses.lean`（#2650），`Chan/Proofs/ForceSpecBasics.lean`、`ChanTest/ForceSpecWitnesses.lean`、`ChanTest/ForceSpecOnlineWitness.lean`（#2651）。

冻结陈述在孤立分支 `pack/w4-stmts` 提交 `ea20edf92a9d14edf411a027c41653b8a537ed86`，目录 `pack/w4-stmts/`，同目录有 `SHA256SUMS`。入库文件与冻结文件的对应关系见 PR 正文「内容」一节的表。`ChanTest` 文件的证明体随冻结件入库；它们相对冻结件的预期差别（两处导入行、`LevelTowerWitnesses.lean` 的文件头与两个定义的可见性、`ForceSpecOnlineWitness.lean` 由草稿体例改写）写在正文「本 PR 的文件与证明分支上的文件的差别」一节，这些差别本身不算阻断，但要核它们是否如正文所述、有没有别的差别。`LevelTowerBasics.lean` 的冻结件是草稿体例（普通 `import`），入库文件是 `module` 体例。主控在开 PR 前照三轮文字预审改过七个文件的文档串（各文件处数见正文），替换后的文档串没有经第二人核过，本轮请逐句核。

## 阻断清单（封闭）

只有下列情形给 `BLOCK`，并且要把查到的阻断项一次列全，不要查到一项就停：

1. 七步闸门在上面的 `base_sha`、`head_sha` 上没有全绿。**取托管 CI 的证据，不要在 Mac 上启动闸门**（做法见下一节）。设施原因的失败不算，结论写 `INFRA`。
2. 某条公开定理的类型与冻结文件里同名陈述的类型不一致，或某个公开辅助定义的定义体与冻结文件不一致，或七个文件里出现冻结清单以外的公开声明（正文写明的 `firstFlag`、`restartFirstEnds` 两处可见性改动除外）。类型要在 Lean 里核（例如对每条冻结陈述写 `example : <冻结文件里的类型> := @<入库定理全限定名>` 并编译，或用元程序比较表达式），不能只做文本比对。`ForceSpecOnlineWitness.lean` 对照 `pack/w4-stmts/Fm40cOnlineWitness.lean` 核 `observed_entry_can_flip_online` 的陈述与各辅助定义的定义体。
3. 七个文件里出现 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`extern`、`implemented_by`、`partial`、`set_option`、`#eval`，或某条公开定理的 `#print axioms` 出现 `propext`、`Classical.choice`、`Quot.sound` 以外的公理。判例文件里的 `decide +kernel` 不在这一项里。
4. 七个文件的模块文档、节标题或某条公开声明的文档串（含辅助定义的）里有与该声明的签名、定义体或判例数据不符的句子（充分条件写成必要条件，带前提的写成无条件，判例写得超出它的具体数据，手给的输入没有写明是手给的而让人读成一般结论，辅助定义的文档串与它在边界输入上的实际行为不符，等等）。逐句核，能用内核实算的就实算，给出不符的那一句、它所在的文件与行、以及依据。`private` 声明的文档串不在这一项里。文中若出现课行号，到 `docs/chanlun/text/blog/` 的博文正本核对。
5. PR 正文里有一句可以核对的事实陈述与实际不符（提交号、路径、行数、条数、哈希、命令输出、对文件内容的描述、各文件文档串改动的处数、「前六个文件去掉文档串与模块说明之后与各自证明分支头上的文件逐字相同」、导入行与可见性的改动、对各份报告与票上评论的指向）。「读结论时要带上的限定」一节每一条是否属实、有没有漏掉会让结论被读大的限定，也按本项核。正文「来源」一节指向票上的三条评论：核链接可达且确是各票的阶梯读数与证明后审计记录，不要求你重做那些运行。
6. 差分里有上面七个文件以外的路径，或改动了已有文件。
7. 某条公开定理与主干（`base_sha`）已有的某条公开定理是同一个陈述（同一组前提、同一个结论，仅名字不同），而证明体没有直接引用主干那条。给出主干定理的全限定名并用 `#check` 核过。主干的 `private` 引理不算；本 PR 里的 `private` 引理也不算。#2649 的起草与反例先行报告（正文「来源」一节）里有逐项对照主干的表，从那里查起。

阻断清单之外的发现一律记为观察，不影响结论。必需检查 `ci-ok` 与 `DevSkim` 在 `head_sha` 上的状态由主控在合入时核对，不在你的清单里。

## 请你裁定的三点

1. `LevelTowerBasics.lean` 的 `realized_stage_seam` 与主干 `Chan.Proofs.DirectionReadersStructure.tower_seam_alternates`：反例先行的结论是前者不需要账本、后者需要先成功提取带账本的分解，两者不是同一个陈述。请判它算不算第 7 项的同题，并核 `valid_tower_threefold_and_base_width` 与主干 `Chan.Proofs.CutChainBasics.threeFold_depth_bound`、`Chan.Proofs.CanonicalTower.min3_of_laws` 的关系是不是「桥」而不是换名。
2. `ChanTest.ForceSpecWitnesses.impulseIn_needs_common_branch` 与 `impulsePre_needs_initial_branch` 的名字比陈述宽（两条只证所列输入上的线性失败）。名字属于冻结内容不改；请判现在的文档串是否已把它们限定为具体输入上的反例，不够就按第 4 项给逐句替换。
3. 同批前几张 PR 第一轮被打回的全是说明文字把结论说大或与实现不符。请照同样的严格程度逐句核第 4、5 两项。

## 七步闸门：取托管 CI 的证据

托管作业已经跑完：运行号 `48043678180`，作业号 `147399202202`。用 `gh api repos/Newchanlun/NewChanlun/commits/4c6eaaad7b45a932b32c9ea74e8132770e7f47f3/check-runs --paginate` 找名为 `formal-math-pr` 的 check-run，核对 `app.id` 为 `15368`、`completed/success`、`head_sha` 等于本轮的头；用 `gh run view 48043678180 --repo Newchanlun/NewChanlun --job 147399202202 --log` 取日志，自己找出 `FM_CI PREFLIGHT_OK`、`FM MODE`、`FM RUNNER`、`FM STEP 1` 至 `FM STEP 7`、`FM RESULT`、`FM_CI GREEN` 各行，核对 `base`、`head`、`trusted` 与本轮绑定相同、七步各自 `GREEN`、第 1 步的 `role=proof`、第 7 步是 209 个模块与 3664 条锁行；`FM RUNNER blob=` 后的对象号等于 `git rev-parse c0fee55a1bc7de5a157c81b8a39c31fadf63305e:formal_math/verification/runner/run.py`（主控算得 `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`，你自己重算）；该运行的事件是 `pull_request_target`。日志与上面对不上的，贴出原始行，按第 1 项处理；设施原因就结论 `INFRA`。

## 结论与记录

结论取 `PASS`、`PASS+NOTES`（有观察）、`BLOCK`、`INFRA` 之一。把核验记录作为一条评论贴到 PR #2655 上（`gh pr comment 2655 --repo Newchanlun/NewChanlun --body-file <文件>`），记录里写明：核验者（模型与档位，写你实际运行的模型）、结论、`head_sha`、`base_sha`、`base_branch`、你重算的 `patch-id`、七步闸门的证据来源（托管运行与作业的编号、你自己从日志取到的各步结果行）、各阻断项的核对做法与结果、两点裁定、观察。给 `BLOCK` 时，每个阻断项都写出完整的依据；需要逐句替换的，把完整的逐句替换清单（原句与替换句）直接写在评论和回复正文里，不能只落盘在 Mac 路径。记录里只写你核过的事实，不写概括句。

发评之前再读一次 PR 的头与正文，确认与本轮绑定和上面的正文摘要相同；不同就停下，照实回报。

## 次序（照做）

1. 各项核对做完、评论草稿写好后，先运行一次镜像同步 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-verify-2655-r1"`，把证据同步上去，记下镜像提交。
2. 然后发 PR 评论。
3. 评论发出后清理你在 Orb 里建的工作目录，随即结束回合。

**不要向主控提问后等待。** 任何需要等的事都自己轮询；拿不准的地方按你的判断做，并把判断写进记录。

## 环境与纪律（照做）

- 你在 Mac（Apple Silicon）上，起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages` 与只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 不得写入、不得改权限。严禁从源码编译 Mathlib。严禁触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 任务目录（只放报告、脚本、日志）：`/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r1`。外置盘与 Mac 数据卷空间都紧：克隆与构建产物都放 OrbStack Linux 的 `/var/tmp/fm-pre-verify-2655-r1/`。先 `df -h`（Mac 与 Orb）写进记录。
- 检出：在 `/var/tmp/fm-pre-verify-2655-r1/` 做无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts docs/chanlun/text/blog`），取到 `head_sha` 与 `base_sha`。不下载整仓压缩包。
- 编译在 OrbStack 的 Ubuntu（Lean 4.36.0）里做，`lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。依赖：Orb 盘够放 7.3 G 就按基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」拷独占副本；不够就把只读金源用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到你自己克隆的 `formal_math/.lake/packages`，收尾卸载。类型比对与 `#print axioms` 需要编译这七个模块：`LEAN_NUM_THREADS=4 lake build --wfail` 指定这七个模块即可，不必全包构建。
- 每条 shell 命令保持短、单一用途；多行脚本先写成文件再运行；命令里不写 `rm -rf` 指向你自己目录以外的路径，删除前先确认目录里没有挂载点。后台任务没有结束之前不结束回合。每完成一项核对就把结论追加进任务目录的 `REPORT.md`。任务若被打断后续跑，先清点已有的东西再接着做。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。

## 回复

回复正文写：结论、PR 评论的链接、镜像提交、发评时刻你看到的远端 `main` 提交号；给 `BLOCK` 时把阻断项与替换清单的全文也写在回复里。最后一行写 `RESULT: <PASS|PASS+NOTES|BLOCK|INFRA>，head 4c6eaaad7b45a932b32c9ea74e8132770e7f47f3，base c0fee55a1bc7de5a157c81b8a39c31fadf63305e，patch-id <你重算的值>`。
