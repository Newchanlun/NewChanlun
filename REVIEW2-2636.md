你是 PR #2636（仓库 `Newchanlun/NewChanlun`，https://github.com/Newchanlun/NewChanlun/pull/2636 ）的非作者独立核验工位（第二轮，窄核验）。只做核验：不合入，不改 PR 的状态、标题或正文，不推任何业务分支，不改任何 issue。合入由主控做。用简体中文。

## 背景

第一轮核验（`gpt-6.2-astra`）绑定头 `3d41ce2a727127a7068b85c2ec1b55c929cd5c78`、基线 `d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d`，结论 `BLOCK`，记录在 https://github.com/Newchanlun/NewChanlun/pull/2636#issuecomment-7504863176 。它核过七步闸门、全部公开定理的陈述与公理、输入来源，阻断只在两项：源码里四处文档（节标题、模块文档或文档串）要逐句替换，PR 正文五（评论里的第 5 至 9 条）处要替换或补句。先把那条评论读全。

主控照评论给的替换句返修：返修提交 `5fcbf7e0f791338c39fb43daa7b1d026b3334321` 之后有两个追平合并提交（先到 `d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d` 之上的返修头，再追平到 `6ee0c9cdf6ba31283d94883f2830aa833cde8109`）。本轮只核返修有没有照做、有没有带进别的东西，以及新头上的闸门；第一轮已经核过且返修没有碰到的部分，继承第一轮结论，不重做。

## 绑定

- `head_sha`：`dc50ea726ed52eeab5741b63b15dc9564ddc0634`（分支 `audit/fm-w4-wave1`，角色 `audit`）
- `base_sha`：`6ee0c9cdf6ba31283d94883f2830aa833cde8109`
- `base_branch`：`main`
- 期望的 `git diff "$base_sha" "$head_sha" | git patch-id --stable`：`c1a62dbd8ad05348e9dd7ea086e6016152114eee`（你自己重算并核对）

开工先核对 PR 当前的头是否还是上面的 `head_sha`。不是的话停下，回报实际的头，不要自行改绑。核验期间主干若又前进，照实写在记录里，不要因此改判，也不要因此拖延发评。

PR 正文发本任务时的 `gh pr view 2636 --repo Newchanlun/NewChanlun --json body -q .body | sha256sum` 为 `353a613a483d09e54319a0f77a6e1d196b4f4a3ee4b953984c8fe26cf0ea73c7`，`wc -c` 为 13412。

## 阻断清单（封闭）

只有下列情形给 `BLOCK`，查到的阻断项一次列全：

1. 七步闸门在本轮的 `base_sha`、`head_sha` 上没有全绿。取托管 CI 的证据（见下一节），不要在 Mac 上启动闸门。设施原因的失败不算，结论写 `INFRA`。
2. 返修带进了第一轮评论要求之外的改动。做法：`git diff 3d41ce2a727127a7068b85c2ec1b55c929cd5c78 5fcbf7e0f791338c39fb43daa7b1d026b3334321 -- formal_math` 应当只含第一轮评论第5项列出的那四处，逐处对上；`git diff --raw -z --no-renames --no-abbrev d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d 5fcbf7e0f791338c39fb43daa7b1d026b3334321` 与 `git diff --raw -z --no-renames --no-abbrev 6ee0c9cdf6ba31283d94883f2830aa833cde8109 dc50ea726ed52eeab5741b63b15dc9564ddc0634` 应当逐字节相同（追平没有改本分支的文件）；差分里不应有 `formal_math/` 以外的路径，也不应改动已有文件。任何一条定理的陈述或证明体有改动，按本项记。
3. 第一轮评论要求的某处源码替换没有做，或做出来的句子与评论给的替换句有实质出入（标点、反引号、保留原有的序号前缀如「二、」「五、」这类不算；意思变了才算）。逐处贴出现在的句子并判。
4. 替换后的句子本身与它所标注的声明、定义体或见证数据不符。替换句出自第一轮核验者，你是另一个进程，请独立再核一遍这四句，不要因为出处就放行；能用内核实算的就实算。
5. 第一轮评论要求的某处 PR 正文替换或补句没有做，或有实质出入；或者正文里主控新写的章节（「第一轮独审与返修」「追平记录」或「第二次追平」）里有一句可以核对的事实陈述与实际不符（提交号、行数、条数、哈希、命令输出、对改动内容的描述、对第一轮结论的转述）。正文前面各节里凡写明「是返修前的情况」「追平前的那一组」的旧数字不算不符。
6. 返修后的改动使第一轮已放行的某一项不再成立（例如替换句引入了新的课行号引文而引文有误；文件行数变化使正文别处的数字在没有声明的情况下变得不符）。

阻断清单之外的发现一律记为观察，不影响结论。`ci-ok` 与 `DevSkim` 在 `head_sha` 上的状态由主控在合入时核对，不在你的清单里。

## 七步闸门：取托管 CI 的证据

托管作业已经跑完：运行号 `47980708045`，作业号 `147189055464`。用 `gh api repos/Newchanlun/NewChanlun/commits/dc50ea726ed52eeab5741b63b15dc9564ddc0634/check-runs --paginate` 找名为 `formal-math-pr` 的 check-run，核对 `app.id` 为 `15368`、`completed/success`、`head_sha` 等于本轮的头；用 `gh run view 47980708045 --repo Newchanlun/NewChanlun --job 147189055464 --log` 取日志，自己找出 `FM_CI PREFLIGHT_OK`、`FM MODE`、`FM RUNNER`、`FM STEP 1` 至 `FM STEP 7`、`FM RESULT`、`FM_CI GREEN` 各行，核对 `base`、`head`、`trusted` 与本轮绑定相同、七步各自 `GREEN`、第 1 步的 `role=audit`、第 7 步是 172 个模块与 3664 条锁行；`FM RUNNER blob=` 后的对象号等于 `git rev-parse 6ee0c9cdf6ba31283d94883f2830aa833cde8109:formal_math/verification/runner/run.py`（主控算得 `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`，你自己重算）；该运行的事件是 `pull_request_target`。这个 PR 上还有属于旧头的更早运行（含在预检处以 `NOT_ANCESTOR` 退出的），不要取错。日志与上面对不上的，贴出原始行，按第 1 项处理；设施原因就结论 `INFRA`。

## 结论与记录

结论取 `PASS`、`PASS+NOTES`（有观察）、`BLOCK`、`INFRA` 之一。把核验记录作为一条评论贴到 PR #2636 上（`gh pr comment 2636 --repo Newchanlun/NewChanlun --body-file <文件>`），记录里写明：核验者（模型与档位，写你实际运行的模型）、结论、`head_sha`、`base_sha`、`base_branch`、你重算的 `patch-id`、七步闸门的证据来源（运行与作业编号、你自己从日志取到的各步结果行）、六项各自的核对做法与结果（第 3、4 项逐处列出）、继承第一轮结论的范围（写明第一轮评论的链接与它绑定的头）、观察。给 `BLOCK` 时每个阻断项写出完整依据；需要逐句替换的，把原句与替换句全文直接写在评论和回复正文里。记录里只写你核过的事实，不写概括句。

发评之前再读一次 PR 的头与正文，确认与本轮绑定和上面的正文摘要相同；不同就停下，照实回报。

## 次序（照做）

1. 各项核对做完、评论草稿写好后，先运行一次镜像同步 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-verify-2636-r2"`，记下镜像提交。
2. 然后发 PR 评论。
3. 评论发出后清理你在 Orb 里建的工作目录，随即结束回合。

**不要向主控提问后等待。** 拿不准的地方按你的判断做，并把判断写进记录。

## 环境与纪律（照做）

- 你在 Mac（Apple Silicon）上，起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages` 与只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 不得写入、不得改权限。严禁从源码编译 Mathlib。严禁触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 任务目录（只放报告、脚本、日志）：`/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2636-r2`。克隆与构建产物都放 OrbStack Linux 的 `/var/tmp/fm-pre-verify-2636-r2/`。先 `df -h`（Mac 与 Orb）写进记录。
- 检出：在 `/var/tmp/fm-pre-verify-2636-r2/` 做无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts docs/chanlun/text/blog`），取到上面出现的各个提交。不下载整仓压缩包。
- 第 4 项要实算时才需要编译：在 OrbStack 的 Ubuntu（Lean 4.36.0）里做，`lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。依赖：Orb 盘够放 7.3 G 就按基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」拷独占副本；不够就把只读金源用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到你自己克隆的 `formal_math/.lake/packages`，收尾卸载。只编用得到的模块，不必全包构建。
- 每条 shell 命令保持短、单一用途；多行脚本先写成文件再运行；命令里不写 `rm -rf` 指向你自己目录以外的路径，删除前先确认目录里没有挂载点。后台任务没有结束之前不结束回合。每完成一项核对就把结论追加进任务目录的 `REPORT.md`。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。

## 回复

回复正文写：结论、PR 评论的链接、镜像提交、发评时刻你看到的远端 `main` 提交号；给 `BLOCK` 时把阻断项与替换清单的全文也写在回复里。最后一行写 `RESULT: <PASS|PASS+NOTES|BLOCK|INFRA>，head dc50ea726ed52eeab5741b63b15dc9564ddc0634，base 6ee0c9cdf6ba31283d94883f2830aa833cde8109，patch-id <你重算的值>`。
