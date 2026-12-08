# PR #2655 第二轮非作者独立核验记录（窄核验）

- 核验者：Gemini 4 Neon（XHigh 档），经 T3 Code / Antigravity 运行。
- 结论：**PASS+NOTES**（阻断清单 5 项均无阻断，附不影响结论的观察）
- `head_sha`：`8eb020aa93b61554864f1bf0107e0cd1fa9e449e`（分支 `proof/fm-w4-batch2`）
- `base_sha`：`45472a75a0f72140f85ebdad99d4d9bc54fa38c6`
- `base_branch`：`main`
- 重算 `git diff 45472a75a0f72140f85ebdad99d4d9bc54fa38c6 8eb020aa93b61554864f1bf0107e0cd1fa9e449e | git patch-id --stable`：`a6973f0c66f5bbca12ce4a3d49ac833be9edc16c`（与任务要求一致）
- PR 头与正文复读：开工与发评前复读 `headRefOid` 均为 `8eb020aa93b61554864f1bf0107e0cd1fa9e449e`，正文 `sha256sum` 为 `bd76c55aaca2b93d31f1ab6e7c1c792055ebe9c0d6ddd4b757efb36916af41e7`，`wc -c` 为 `7954`（与第一轮时一致）。
- 远端 `main`：开工时 `a06feb0796521f1967f36332409f061ce59fff92`，发评前 `a06feb0796521f1967f36332409f061ce59fff92`；核得 `45472a75a0..a06feb0796` 间 20 个变动路径均不触及 `formal_math/`。主干前进照实记录，不因此改判；由主控在合入前按机械重绑定条款处理。
- 环境：OrbStack Ubuntu `/var/tmp/fm-pre-verify-2655-r2/NewChanlun` 无 blob 稀疏克隆（`formal_math scripts`），Lean 4.36.0 经 `scripts/fm_env.sh` 解析，依赖由只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 通过 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂载到克隆内 `formal_math/.lake/packages`（收尾卸载，未写金源，未从源码编译 Mathlib）。

## 继承范围

本轮为第一轮 B1 返修与追平后的窄核验。第一轮非作者独立核验（Claude Opus 5.5，评论 https://github.com/Newchanlun/NewChanlun/pull/2655#issuecomment-7517188916 ，绑定 `head_sha` `4c6eaaad7b45a932b32c9ea74e8132770e7f47f3`、`base_sha` `c0fee55a1bc7de5a157c81b8a39c31fadf63305e`、`patch-id` `de820f6dcce99808df4923daaf38c89df5fb80cd`）已放行且返修未触及的部分（冻结陈述一致性、七文件禁用词与全量公理检查、其余 6 个文件与 `LevelTowerBasics.lean` 其余位置的文档串、PR 正文来源与限定事实、差分路径全集、与主干同题）继承第一轮结论。

## 第 1 项：新头七步闸门（托管 CI 证据），无阻断

- 核对做法：
  1. `gh api repos/Newchanlun/NewChanlun/commits/8eb020aa93b61554864f1bf0107e0cd1fa9e449e/check-runs --paginate` 查得唯一一条 `formal-math-pr` 记录：id `147462915700`，`app.id` `15368`，`completed/success`，`head_sha` `8eb020aa93b61554864f1bf0107e0cd1fa9e449e`。
  2. `gh run view 48062210482 --repo Newchanlun/NewChanlun` 查得工作流 `formal-math`，事件 `pull_request_target`，`completed/success`，作业 `147462915700`。
  3. 独立重算 `git rev-parse 45472a75a0f72140f85ebdad99d4d9bc54fa38c6:formal_math/verification/runner/run.py` 为 `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`，与日志 `FM RUNNER blob=` 一致。
- 核对结果：`base`、`head`、`trusted` 均与本轮绑定一致；七步各自 GREEN；第 1 步 `role=proof`；第 7 步 209 个模块与 3664 条锁行。
- 本人自取日志原始行（运行 `48062210482` 作业 `147462915700`）：

```
FM_CI PREFLIGHT_OK mode=pr base=45472a75a0f72140f85ebdad99d4d9bc54fa38c6 head=8eb020aa93b61554864f1bf0107e0cd1fa9e449e
FM_CI PACKAGES_OK count=9
FM MODE baseline trusted=45472a75a0f72140f85ebdad99d4d9bc54fa38c6 base=45472a75a0f72140f85ebdad99d4d9bc54fa38c6 head=8eb020aa93b61554864f1bf0107e0cd1fa9e449e 受信代码取自基线
FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=45472a75a0f72140f85ebdad99d4d9bc54fa38c6:formal_math/verification/runner/run.py
FM STEP 1 precheck GREEN 0.4s role=proof
FM STEP 2 fetch GREEN 2.6s 受信 840 个文件，内容 209 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 7.8s binary=/home/runner/work/_temp/fm-gate-zrB9lg/run_workdir/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=31cabd2b4d027225877da915ed56dcadc2028ef4f9e4b5c75245220589a026d8
FM STEP 4 headers GREEN 0.2s 209 个文件头
FM STEP 5 shape GREEN 401.7s 209 个文件分 48 组库导入，8112 条命令，134 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 319.5s 209 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 11.2s 209 个模块，3664 条锁行
FM RESULT GREEN 七步全绿
FM_CI GREEN mode=pr base=45472a75a0f72140f85ebdad99d4d9bc54fa38c6 head=8eb020aa93b61554864f1bf0107e0cd1fa9e449e
```

## 第 2 项：返修范围与追平纯度，无阻断

- 核对做法与结果：
  1. `git diff 4c6eaaad7b45a932b32c9ea74e8132770e7f47f3 43dc42ea1dcdefc17b0797dd9b1aa4af8d6680df` 只改动 `formal_math/Chan/Proofs/LevelTowerBasics.lean` 第 1046、1048 两行（`-2 +2`，`git diff --check` 无空白异常）；`43dc42ea1d` 唯一父提交为 `4c6eaaad7b`；其余 6 个文件 blob 与第一轮头逐字节一致。
  2. `8eb020aa93` 双父为 `43dc42ea1d` 与 `45472a75a0`，`git diff 43dc42ea1d 8eb020aa93 -- formal_math/` 为空。`git diff --raw -z --no-renames --no-abbrev c0fee55a1bc7de5a157c81b8a39c31fadf63305e 43dc42ea1dcdefc17b0797dd9b1aa4af8d6680df` 与 `git diff --raw -z --no-renames --no-abbrev 45472a75a0f72140f85ebdad99d4d9bc54fa38c6 8eb020aa93b61554864f1bf0107e0cd1fa9e449e` 经 `cmp` 与 SHA-256 比对逐字节相同（长度 1016 字节，SHA-256 均为 `ba796f9e6b3b6f79e5ae44845b8c6e785d0be441fc3818d5c55d87506540d70a`）。
  3. 祖先关系 `git merge-base --is-ancestor` 三项全真：`c0fee55a1b` 是 `4c6eaaad7b` 的祖先，`c0fee55a1b` 是 `45472a75a0` 的祖先，`45472a75a0` 是 `8eb020aa93` 的祖先。
  4. 主干 `c0fee55a1b..45472a75a0` 共改 5 个路径（`.github/scripts/s-native-delta-weights.tsv`、`.github/workflows/ci.yml`、`rust/src/bin/s_session_v3/aux_index.rs`、`rust/src/bin/s_session_v3/object_index.rs`、`rust/src/s_content/path.rs`），与本 PR 七个路径交集为空，且不含 `formal_math/` 下路径。

## 第 3 项：两句替换核对，无阻断

- `formal_math/Chan/Proofs/LevelTowerBasics.lean` 现行两行：
  - 第 1046 行：`/-- 对任意塔快照函数 snap、历史 h、原始切点 j 与切点行下标 lo ≤ hi（第 k 个切点行是 (snap h).cuts[k]?，按本模块口径对应层号 k + 1），`
  - 第 1048 行：`则第 lo 个切点行同样满足 cutPresent snap lo j h = true 且 Chan.Defs.Path.Confirmed (cutPresent snap lo j) h。`
- 判定：两句替换已落地，与第一轮评论（`issuecomment-7517188916`）B1 给出的替换句逐字符完全一致，无实质出入。

## 第 4 项：替换句语义与内核实算独立复核，无阻断

- 源码与口径核对：
  1. `cutPresent` 定义体（第 41 行）为 `((snap h).cuts[k]?).any (fun row => row.contains j)`，自身文档串（第 37 行）写「第 k 个切点行」；`confirmed_present_cut_descends`（第 1050 至 1055 行）以 `lo ≤ hi`、`cutPresent snap hi j h = true` 与 `Chan.Defs.Path.Confirmed (cutPresent snap hi j) h` 推出 `cutPresent snap lo j h = true ∧ Chan.Defs.Path.Confirmed (cutPresent snap lo j) h`。由此 `lo`、`hi` 确是切点行 `(snap h).cuts` 的下标，结论确针对第 `lo` 个切点行。
  2. `formal_math/Chan/Defs/Level/Tower.lean` 中 `Stage.bottom` 为底层（层号 0），`stages?` 将 `t.cuts[k]?` 对应到 `(levels.map Prod.fst ++ [top])[k + 1]?`，`closingDir?` 将 `depth = 0` 映射到底层、`depth = n + 1` 映射到 `t.cuts[n]?`；同文件 `realize_stage_raw_eq_cut`（第 705 行）、`realized_stage_alternates_iff_odd_nonlast`（第 806 行）与 `realized_stage_seam`（第 1000 行）均采用「切点行 `t.cuts[k]?` 对应层号 `k + 1`」的统一口径。替换句与陈述、定义体及本模块口径一致。
- Lean 4.36.0 内核实算：
  1. 在 OrbStack Ubuntu 执行 `LEAN_NUM_THREADS=4 lake --offline build --wfail Chan.Proofs.LevelTowerBasics ChanTest.LevelTowerWitnesses` 成功（1741 jobs，退出 0）。
  2. 以 `lake --offline env lean` 运行独立脚本 `check_b1.lean`（退出 0）：以 `rfl` 核 `cutPresent` 展开；以 `decide +kernel` 核 `confirmationTower.cuts = [[0, 3, 6, 9], [0, 9]]` 及 `stages?` 各层 `raw` 列表 `[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 3, 6, 9], [0, 9]]` 且第 `1/2/3` 项分别等于 `cuts[0]?`/`cuts[1]?`/`cuts[2]?`；重跑第一轮两条例子 `cutPresent snapC 0 1 [] = false` 与 `cutPresent snapC 0 3 [] = true` 均通过，并补核 `cutPresent snapC 1 3 [] = false`、`cutPresent snapC 1 9 [] = true`、`cutPresent snapC 0 9 [] = true`、`cutPresent snapC 2 0 [] = false` 均通过；在 `lo = 0, hi = 1, j = 9, h = []` 上直接实例化 `confirmed_present_cut_descends` 类型检查通过。

## 第 5 项：返修是否使第一轮已放行项失效，无阻断

- `git diff --numstat 45472a75..8eb020aa`：仍为七个新增文件，行数 `631/851/1193/70/334/187/363`，合计 `3629` 行，删除 `0` 行，不改已有文件。
- `LevelTowerBasics.lean` 返修为原位替换两行（`-2 +2`），新头上行数仍为 `1193`，行首计数仍为公开 `theorem` 8、公开 `def` 3、`private theorem` 42、`private def` 3，公开 `theorem` 合计仍为 `44 + 60 = 104`，与 PR 正文「内容」表格一致。
- 去掉 `/-- -/`、`/-! -/` 文档块与空行后，`LevelTowerBasics.lean` 仍与证明分支头 `proof/fm-w4-fm21`（`6ab9a63baeaefb14eb906e08dd6bd6d98b8c53fd`）逐字相同；相对 `6ab9a63b` 改动的文档块仍为 10 处声明文档串加 1 处模块说明；禁用词与整包 `import Mathlib` 检索零命中；其余 6 个文件 blob 未变；仅修改注释两行不影响冻结陈述一致性、公理、差分路径与主干同题结论。

## 观察（不影响结论）

1. PR 正文未随返修更新：正文「内容」首句给出的是第一轮的 `git diff --numstat c0fee55a..4c6eaaad` 命令（表内行数与计数在新头 `45472a75..8eb020aa` 上仍完全一致）；「差别」节称 `LevelTowerBasics.lean` 10 处文档串照文字预审替换且替换后未经第二人核过（其中 `confirmed_present_cut_descends` 第 1046、1048 两行已在 `43dc42ea1d` 按第一轮独审 B1 修订）；「已做的检查」节所说七个文件与头提交 blob 相同对应第一轮头 `4c6eaaad7b`（`LevelTowerBasics.lean` blob 已由 `4c71f862` 变为 `a68d499a`，仅两行文档串变动，其余 6 个文件 blob 不变）。均属保留第一轮正文的历史表述，不构成阻断。
2. 远端 `main` 在 `45472a75a0f72140f85ebdad99d4d9bc54fa38c6` 之后已前进（且不触及 `formal_math/`），合入前由主控按机械重绑定条款处理。
3. 第一轮评论所列 7 条非阻断观察在本轮返修中未触及，继续保留。

## 证据

镜像提交：`d588e16b991fc6c71bb0c11de3b1db007b88e2b6`（`pre-research/fm-pre-verify-2655-r2/`：REPORT.md、comment-draft.md、ci-lines.txt、job-147462915700.log、check-runs.json、run-meta.json、pr-body.md、round1-comment.md、verify_r2.py、verify_r2.log、check_b1.lean、check_b1.log）。

