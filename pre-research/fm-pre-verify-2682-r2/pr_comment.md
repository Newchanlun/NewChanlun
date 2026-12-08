## PR #2682 非作者独立核验记录（第二轮，窄核验）

- 核验者：Gemini 4 Neon (XHigh)；独立进程，只读核验，未改 PR、分支与票。
- 结论：**PASS+NOTES**（阻断清单四项全部通过，无阻断项，附非阻断观察）。
- 绑定：`head_sha` `ca93083bff4c2db9a551d4f55cb2f7623787e69c`（分支 `proof/fm-w4-batch3`），`base_sha` `85116cdac6f24c2e9e1516e1834097f9758e5dbf`，`base_branch` `main`。
- 重算 `git diff 85116cdac6f24c2e9e1516e1834097f9758e5dbf ca93083bff4c2db9a551d4f55cb2f7623787e69c | git patch-id --stable`：`a1bf3d8fc27e467b917dff6ce1281643e0c4a753`（与第一轮 `bfd25f4e3e62749fe5080055567d74894f2e3931` 不同；另交叉复核 `85116cd... 1cdc6a1...` 仍得 `bfd25f4e3e62749fe5080055567d74894f2e3931`）。
- 开工与发评前两次核对 PR：头均为 `ca93083bff4c2db9a551d4f55cb2f7623787e69c`，基线均为 `85116cdac6f24c2e9e1516e1834097f9758e5dbf`（`main`），正文 `gh pr view 2682 --repo Newchanlun/NewChanlun --json body -q .body` 的 SHA-256 两次均为 `251c557c18c4e487041b22c8fbc542890e2df0c46c10bb9cf98911278703bf69`（7485 字节）。开工与发评前远端 `main` 均为 `4feb7777268e30022817a5d7d4ed25eb58a380d8`（较发任务时的 `63598a946fa7ece940ca57d92cb6bf16bc9fa26e` 继续前进，照实记录，不影响结论）。

### 继承范围

本轮为窄核验，继承第一轮核验评论 https://github.com/Newchanlun/NewChanlun/pull/2682#issuecomment-7531019855 （核验者 Claude Opus 5.5，绑定头 `1cdc6a178abc99a9bc13b6998b367f272f526eef`，基线 `85116cdac6f24c2e9e1516e1834097f9758e5dbf`，patch-id `bfd25f4e3e62749fe5080055567d74894f2e3931`）中本次返修未触及部分的通过结论，不重做：冻结陈述一致性、禁用词与公理审计、其余文档串与节标题核对、PR 正文其余可核对陈述、九个新增文件的差分范围与主干重复陈述扫描。

### 第 1 项：新头上七步闸门（托管 CI 证据），通过

- 证据来源 1（check-run）：`gh api repos/Newchanlun/NewChanlun/commits/ca93083bff4c2db9a551d4f55cb2f7623787e69c/check-runs --paginate` 中 `formal-math-pr` 仅有 1 条记录，id `147809185344`，`app.id` `15368`（`github-actions`），`status` `completed`，`conclusion` `success`，`head_sha` `ca93083bff4c2db9a551d4f55cb2f7623787e69c`。
- 证据来源 2（工作流运行）：`gh api repos/Newchanlun/NewChanlun/actions/runs/48159865728`，事件为 `pull_request_target`，`status` `completed`，`conclusion` `success`，`head_sha` `ca93083bff4c2db9a551d4f55cb2f7623787e69c`。
- 证据来源 3（作业日志）：`gh run view 48159865728 --repo Newchanlun/NewChanlun --job 147809185344 --log`，我自己取到的关键结果行如下：
  - `FM_CI PREFLIGHT_OK mode=pr base=85116cdac6f24c2e9e1516e1834097f9758e5dbf head=ca93083bff4c2db9a551d4f55cb2f7623787e69c`
  - `FM MODE baseline trusted=85116cdac6f24c2e9e1516e1834097f9758e5dbf base=85116cdac6f24c2e9e1516e1834097f9758e5dbf head=ca93083bff4c2db9a551d4f55cb2f7623787e69c 受信代码取自基线`
  - `FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=85116cdac6f24c2e9e1516e1834097f9758e5dbf:formal_math/verification/runner/run.py`
  - `FM STEP 1 precheck GREEN 0.4s role=proof`
  - `FM STEP 2 fetch GREEN 2.6s 受信 840 个文件，内容 218 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树`
  - `FM STEP 3 auditor GREEN 8.0s binary=/home/runner/work/_temp/fm-gate-0ZQr3E/run_workdir/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=31cabd2b4d027225877da915ed56dcadc2028ef4f9e4b5c75245220589a026d8`
  - `FM STEP 4 headers GREEN 0.2s 218 个文件头`
  - `FM STEP 5 shape GREEN 404.1s 218 个文件分 48 组库导入，8713 条命令，134 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验`
  - `FM STEP 6 build GREEN 347.2s 218 个模块都有产物，.lake 全部目录项合乎形状表`
  - `FM STEP 7 env GREEN 12.9s 218 个模块，3664 条锁行`
  - `FM RESULT GREEN 七步全绿`
  - `FM_CI GREEN mode=pr base=85116cdac6f24c2e9e1516e1834097f9758e5dbf head=ca93083bff4c2db9a551d4f55cb2f7623787e69c`
- 核对结果：`base`、`head`、`trusted` 与本轮绑定一致；七步各自 `GREEN`；第 1 步 `role=proof`；第 7 步为 `218 个模块，3664 条锁行`；重算 `git rev-parse 85116cdac6f24c2e9e1516e1834097f9758e5dbf:formal_math/verification/runner/run.py` 得 `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`，与 `FM RUNNER blob=` 一致。

### 第 2 项：返修范围与差分，通过

- 做法：在 OrbStack Linux 独立稀疏克隆中检查提交谱系、`git diff 1cdc6a178abc99a9bc13b6998b367f272f526eef ca93083bff4c2db9a551d4f55cb2f7623787e69c`、`wc -l` 及 `base..head` 的 `numstat` 与 `name-status`。
- 结果：
  - `ca93083bff4c2db9a551d4f55cb2f7623787e69c` 的唯一父提交为 `1cdc6a178abc99a9bc13b6998b367f272f526eef`，未追平。
  - 差分仅有 1 处改动：`formal_math/ChanTest/SameLevelNoCapWitnesses.lean` 第 269 行（1 deletion，1 insertion），且仅修改 `gapBreak4Base` 的文档串，没有带进任何其他改动。
  - `SameLevelNoCapWitnesses.lean` 总行数维持 336 行，与 PR 正文表格一致；`base..head` 仍为 9 个新增文件、10639 行、0 删除。

### 第 3 项：替换句对照与 `gapBreak4Base` 定义体独立核验，通过

- 替换句对照：逐字节比较 `SameLevelNoCapWitnesses.lean` 第 269 行与第一轮评论所给替换句，结果完全一致（`exact_equal: True`，含标点在内无任何差异）。
- 定义体核验：独立阅读 `SameLevelNoCapWitnesses.lean` 中的 `mkSegNat` 与 `gapBreak4Base`，以及 `Chan/Defs/Alt/Basic.lean`、`Chan/Defs/Alt/Zigzag.lean` 中的 `Seg`、`Seg.ofBounds`、`Seg.priceDir?`、`Seg.zigStart`、`Seg.zigEnd`、`Zigzag` 定义。四段的数据如下：
  - 第 1 段（下标 0）：方向 `.up`（`priceDir? = some .up`），入口 `10`（`zigStart = 10`），出口 `20`（`zigEnd = 20`），值域 `[10, 20]`。
  - 第 2 段（下标 1）：方向 `.down`（`priceDir? = some .down`），入口 `20`（`zigStart = 20`），出口 `10`（`zigEnd = 10`），值域 `[10, 20]`。
  - 第 3 段（下标 2）：方向 `.up`（`priceDir? = some .up`），入口 `10`（`zigStart = 10`），出口 `20`（`zigEnd = 20`），值域 `[10, 20]`。
  - 第 4 段（下标 3）：方向 `.down`（`priceDir? = some .down`），入口 `35`（`zigStart = 35`），出口 `25`（`zigEnd = 25`），值域 `[25, 35]`。
- 逐分句判断：
  - 「第 4 段是向下段」：属实（`dir = .down` 且 `priceDir? = some .down`）。
  - 「值域 `[25, 35]` 整体高于 `[10, 20]`」：属实（第 4 段 `range = [25, 35]`，前 3 段每段均为 `[10, 20]`，且 `20 < 25`）。
  - 「（入口 35、出口 25）」：属实（`entry = zigStart = 35`，`exit = zigEnd = 25`）。
  - 「与第 3 段出口 20 之间向上跳空、不共端」：属实（第 3 段 `exit = zigEnd = 20`，`20 < 25`、`20 < 35` 且 `20 ≠ 35`；相邻三对的共端判断依次为 `true`、`true`、`false`，整体不满足 `Zigzag` 共端条件）。
- 内核实算：在 OrbStack Ubuntu（Lean 4.36.0，只读 bind 挂载金源 `golden-packages-v4.36.0`）执行 `lake build --offline --wfail ChanTest.SameLevelNoCapWitnesses`（退出 0，零 warning），并运行 `lake env lean VerifyGapBreak4.lean`，四条 `decide +kernel` 定理（`verify_gapBreak4Base_len_and_views`、`verify_gapBreak4Base_adjacent_and_nonjoined`、`verify_gapBreak4Base_seg3_seg4_clauses`、`verify_gapBreak4Base_first3_below_seg4`）全部通过，退出 0，`#print axioms` 均仅依赖 `[propext]`。

### 第 4 项：PR 正文删改核验，通过

- 做法：调用 GitHub GraphQL `userContentEdits` 获取全部编辑历史（共 2 条版本节点），与第一轮正文摘要及当前 `gh pr view` 输出逐字节比对；核查删改后句子与 #2667、#2668、#2669、#2670 票上评论的一致性；通读 PR 正文全文核查删改是否影响别处。
- 结果：
  - 编辑历史核对：初版（`2026-12-08T20:01:11Z`）加尾换行后为 7538 字节，SHA-256 为 `5dd8bfb40149614f53f5af7d4568f54088005843a67257b24d57c5195eb59134`（与第一轮评论一致）；新版（`2026-12-08T20:58:42Z`）加尾换行后为 7485 字节，SHA-256 为 `251c557c18c4e487041b22c8fbc542890e2df0c46c10bb9cf98911278703bf69`（与当前 `gh pr view` 逐字节一致）。
  - 逐字节差分：仅第 36 行删去 54 字节括号 `（提供方回报实际运行 `gemini-4-neon-high`）`，另在文末增加 1 个换行符（`7538 - 54 + 1 = 7485` 字节），正文其余内容逐字节未改。
  - 通顺性与属实性：删去后的第 36 行为「`- 模型：四票的陈述起草与证明都是 `gemini-4-neon`；反例先行与复核合稿时修订或追加的陈述与见证各出自哪个工位，见各票评论。...`」，语法通顺，无多余标点。核查四票评论：四票证明阶梯第一级以及 #2667、#2668、#2669 的起草均记载为 `gemini-4-neon`，反例先行与复核合稿模型均与票评论一致（#2670 起草模型票评论未单独写明但无反证，沿袭第一轮观察口径），句子仍然属实。
  - 对正文别处的影响：正文其他位置未引用被删去的括号或 `gemini-4-neon-high`，本次删改没有导致正文别处变得与实际不符。

### 观察（不影响结论）

- O1（文末多 1 个换行符）：PR 正文编辑在删去第 36 行 54 字节括号外，文件末尾多出 1 个换行符（`7538 - 54 + 1 = 7485` 字节），无内容与渲染影响。
- O2（正文既有静态叙述）：PR 正文「本 PR 的文件与证明分支上的文件的差别」第 41 行仍记 `SameLevelNoCapWitnesses.lean` 40 处文档串照文字预审替换句修改，本次返修覆盖了其中第 269 行这 1 处（总数仍为 40 处，该处现改自第一轮独审替换句）；第 43 行与「已做的检查」亦保留开 PR 时的静态叙述。上述均非本次正文删改引入，且返修仅改动 1 行文档串，托管 CI 已在新头重跑七步全绿。
- O3（远端 `main` 已前进）：本 PR 绑定基线为 `85116cdac6f24c2e9e1516e1834097f9758e5dbf`，发任务时远端 `main` 为 `63598a946fa7ece940ca57d92cb6bf16bc9fa26e`，本轮开工与发评前远端 `main` 均为 `4feb7777268e30022817a5d7d4ed25eb58a380d8`。追平由主控后续另行处理。
- O4（第一轮观察沿用）：继承第一轮评论所记观察 O1 至 O8，其中 O5 中关于 `gemini-4-neon-high` 括号无出处的记录已由本次正文删改消解。

### 核验产物

任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2682-r2/`（已同步至 `wip/fm-pre-research-mirror` 分支 `pre-research/fm-pre-verify-2682-r2/`）：`VerifyGapBreak4.lean`、`verify_gap.log`、`git_checks.log`、`fm_ci_lines.log`、`job_147809185344.log`、`check_runs.json`、`run_48159865728.json`、`pr_body.md`、`pr_edits.json`、`pr_edit_0.txt`、`pr_edit_1.txt`、`r1_comment.md`、`pr_comment.md`。
