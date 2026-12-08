# PR #2655 第二轮非作者独立核验报告（窄核验）

- 核验者：Gemini 4 Neon（XHigh 档），经 T3 Code / Antigravity 运行。
- 结论：**PASS+NOTES**（阻断清单 5 项均无阻断，附不影响结论的观察）
- 绑定：
  - `head_sha`：`8eb020aa93b61554864f1bf0107e0cd1fa9e449e`（分支 `proof/fm-w4-batch2`）
  - `base_sha`：`45472a75a0f72140f85ebdad99d4d9bc54fa38c6`
  - `base_branch`：`main`
  - 重算 `git diff 45472a75a0f72140f85ebdad99d4d9bc54fa38c6 8eb020aa93b61554864f1bf0107e0cd1fa9e449e | git patch-id --stable`：`a6973f0c66f5bbca12ce4a3d49ac833be9edc16c`（与任务绑定一致）
- PR 头与正文校验：
  - 开工时 `gh pr view 2655 --repo Newchanlun/NewChanlun` 读得 `headRefOid = 8eb020aa93b61554864f1bf0107e0cd1fa9e449e`，`baseRefOid = 45472a75a0f72140f85ebdad99d4d9bc54fa38c6`，`state = OPEN`。
  - 正文 `sha256sum` 为 `bd76c55aaca2b93d31f1ab6e7c1c792055ebe9c0d6ddd4b757efb36916af41e7`，`wc -c` 为 `7954`（与第一轮时一致）。
- 远端 `main` 状态：
  - 开工时远端 `main` 为 `a06feb0796521f1967f36332409f061ce59fff92`。
  - 核得 `45472a75a0f72140f85ebdad99d4d9bc54fa38c6..a06feb0796521f1967f36332409f061ce59fff92` 间共 20 个变动路径（分布于 `.sandcastle/`、`formal_lab/`、`rust/`、`scripts/`），不含任何 `formal_math/` 路径。按任务要求照实记录，不因此改判；合入前由主控按机械重绑定条款另行处理。
- 环境：
  - Mac `/` 可用 51Gi，`/Volumes/AgentStorage` 可用 26Gi（98%）；OrbStack Ubuntu `/var/tmp` 可用 49G。
  - Orb 内 `/var/tmp/fm-pre-verify-2655-r2/NewChanlun` 为无 blob 稀疏克隆（`formal_math scripts`），检出 `8eb020aa93b61554864f1bf0107e0cd1fa9e449e`。
  - Lean 4.36.0 经 `scripts/fm_env.sh` 解析，依赖由只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 通过 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂载到克隆内 `formal_math/.lake/packages`（`findmnt` 确认为 `ro,relatime`），未写金源、未从源码编译 Mathlib，未触碰共享主检出或旧目录 `formal/`。

## 继承范围

本轮为返修后的窄核验，仅重核返修提交、追平纯度、两句替换、替换句语义与内核实算、新头七步闸门以及返修对第一轮已放行项的回归影响。第一轮核验（Claude Opus 5.5，评论 https://github.com/Newchanlun/NewChanlun/pull/2655#issuecomment-7517188916 ，绑定 `head_sha` `4c6eaaad7b45a932b32c9ea74e8132770e7f47f3`、`base_sha` `c0fee55a1bc7de5a157c81b8a39c31fadf63305e`、`patch-id` `de820f6dcce99808df4923daaf38c89df5fb80cd`）已放行且返修未触及的部分（冻结陈述一致性、七文件禁用词与全量公理核验、其余 6 个文件与 `LevelTowerBasics.lean` 其余位置的文档串、PR 正文来源与限定事实、差分路径全集、与主干同题）继承第一轮结论。

## 五项核对结果

### 第 1 项：新头七步闸门（托管 CI 证据），无阻断

- 核对做法：
  1. `gh api repos/Newchanlun/NewChanlun/commits/8eb020aa93b61554864f1bf0107e0cd1fa9e449e/check-runs --paginate` 过滤 `formal-math-pr`：唯一一条记录，id `147462915700`，`app.id` `15368`（`github-actions`），`status = completed`，`conclusion = success`，`head_sha = 8eb020aa93b61554864f1bf0107e0cd1fa9e449e`。
  2. `gh run view 48062210482 --repo Newchanlun/NewChanlun` 确认工作流名 `formal-math`，事件 `pull_request_target`，`status = completed`，`conclusion = success`，`headSha = 8eb020aa93b61554864f1bf0107e0cd1fa9e449e`。
  3. `gh run view 48062210482 --repo Newchanlun/NewChanlun --job 147462915700 --log` 抽取闸门结果行，并独立重算 `git rev-parse 45472a75a0f72140f85ebdad99d4d9bc54fa38c6:formal_math/verification/runner/run.py` 得 `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`，与日志 `FM RUNNER blob=` 一致。
- 核对结果：`base`、`head`、`trusted` 与本轮绑定一致；七步全部 GREEN；第 1 步 `role=proof`；第 7 步 209 个模块与 3664 条锁行。
- 自取日志原始行（见 `ci-lines.txt`）：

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

### 第 2 项：返修范围与追平纯度，无阻断

- 核对做法（见 `verify_r2.py`、`verify_r2.log`）：
  1. 检查提交父子关系与返修差分 `git diff 4c6eaaad7b45a932b32c9ea74e8132770e7f47f3 43dc42ea1dcdefc17b0797dd9b1aa4af8d6680df` 与 `git diff --check`。
  2. 以 `cmp` 与 SHA-256 逐字节比对 `git diff --raw -z --no-renames --no-abbrev c0fee55a1bc7de5a157c81b8a39c31fadf63305e 43dc42ea1dcdefc17b0797dd9b1aa4af8d6680df` 与 `git diff --raw -z --no-renames --no-abbrev 45472a75a0f72140f85ebdad99d4d9bc54fa38c6 8eb020aa93b61554864f1bf0107e0cd1fa9e449e`。
  3. 以 `git merge-base --is-ancestor` 核验三组祖先关系，并核 `git diff --name-only c0fee55a1bc7de5a157c81b8a39c31fadf63305e 45472a75a0f72140f85ebdad99d4d9bc54fa38c6` 的路径集合。
- 核对结果：
  1. `43dc42ea1dcdefc17b0797dd9b1aa4af8d6680df` 唯一父提交为 `4c6eaaad7b45a932b32c9ea74e8132770e7f47f3`，差分只含 `formal_math/Chan/Proofs/LevelTowerBasics.lean` 第 1046、1048 两行（`-2 +2`，blob `4c71f8623fb3` 变为 `a68d499a5b26`，`git diff --check` 无空白告警）；其余 6 个文件 blob 与第一轮头完全相同。
  2. `8eb020aa93b61554864f1bf0107e0cd1fa9e449e` 双父为 `43dc42ea1d` 与 `45472a75a0`，`git diff 43dc42ea1d 8eb020aa93 -- formal_math/` 为空。两段 `--raw -z --no-renames --no-abbrev` 差分逐字节相同（均 1016 字节，SHA-256 均为 `ba796f9e6b3b6f79e5ae44845b8c6e785d0be441fc3818d5c55d87506540d70a`）。
  3. 祖先关系三项全真：`c0fee55a1b` 是 `4c6eaaad7b` 的祖先，`c0fee55a1b` 是 `45472a75a0` 的祖先，`45472a75a0` 是 `8eb020aa93` 的祖先。
  4. 主干 `c0fee55a1b..45472a75a0` 改动 5 个路径（`.github/scripts/s-native-delta-weights.tsv`、`.github/workflows/ci.yml`、`rust/src/bin/s_session_v3/aux_index.rs`、`rust/src/bin/s_session_v3/object_index.rs`、`rust/src/s_content/path.rs`），与本 PR 七个路径交集为空，不含 `formal_math/` 下路径。

### 第 3 项：两句替换核对，无阻断

- `formal_math/Chan/Proofs/LevelTowerBasics.lean` 在新头 `8eb020aa93` 的现行两行：
  - 第 1046 行：`/-- 对任意塔快照函数 snap、历史 h、原始切点 j 与切点行下标 lo ≤ hi（第 k 个切点行是 (snap h).cuts[k]?，按本模块口径对应层号 k + 1），`
  - 第 1048 行：`则第 lo 个切点行同样满足 cutPresent snap lo j h = true 且 Chan.Defs.Path.Confirmed (cutPresent snap lo j) h。`
- 判定：与第一轮评论（`issuecomment-7517188916`）B1 给出的两句替换句逐字符完全一致，无实质出入（连标点与空格均一致）。

### 第 4 项：替换句独立语义核对与 Lean 内核实算，无阻断

- 源码与口径独立核对：
  1. `cutPresent`（`formal_math/Chan/Proofs/LevelTowerBasics.lean` 第 38 至 41 行）定义为 `((snap h).cuts[k]?).any (fun row => row.contains j)`，自身文档串第 37 行写「第 k 个切点行」；`confirmed_present_cut_descends`（第 1050 至 1055 行）取 `lo ≤ hi`、`cutPresent snap hi j h = true` 与 `Chan.Defs.Path.Confirmed (cutPresent snap hi j) h`，结论为 `cutPresent snap lo j h = true ∧ Chan.Defs.Path.Confirmed (cutPresent snap lo j) h`。由此 `lo`、`hi` 确为切点行列表 `(snap h).cuts` 的下标，结论主体确为第 `lo` 个切点行。
  2. `formal_math/Chan/Defs/Level/Tower.lean` 中，`Stage.bottom base` 是底层（层号 0），`LevelTower.stages?` 通过 `realize dir (Stage.bottom base) t.cuts` 构造 `(levels, top)`，其中 `levels.map Prod.fst ++ [top]` 的 0 号位为底层、`k + 1` 号位由 `t.cuts[k]?` 升得；`LevelTower.closingDir? t depth i` 将深度 `0` 映射到底层、将深度 `n + 1` 映射到 `t.cuts[n]?`。同文件 `realize_stage_raw_eq_cut`（第 705 行）证得 `(levels.map Prod.fst ++ [top])[k + 1]? = some upper → rows[k]? = some upper.raw`；`realized_stage_alternates_iff_odd_nonlast`（第 806 行）与 `realized_stage_seam`（第 1000 行）的文档串均把切点行 `t.cuts[k]?` 对应到正深度层号 `k + 1`。替换句括号内口径与模块其余位置完全一致。
- Lean 4.36.0 内核实算（见 `check_b1.lean`、`check_b1.log`）：
  1. 在 OrbStack Ubuntu 内执行 `LEAN_NUM_THREADS=4 lake --offline build --wfail Chan.Proofs.LevelTowerBasics ChanTest.LevelTowerWitnesses`，构建成功（1741 jobs，退出 0）。
  2. 运行 `lake --offline env lean /Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r2/check_b1.lean`（退出 0）：
     - `rfl` 核 `cutPresent snapC k j h = ((snapC h).cuts[k]?).any (fun row => row.contains j)`。
     - `decide +kernel` 核 `confirmationTower.cuts = [[0, 3, 6, 9], [0, 9]]`，已实现层 `stageRaws? = some [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 3, 6, 9], [0, 9]]`，且层号 `1`、`2`、`3` 分别等于 `cuts[0]?`、`cuts[1]?`、`cuts[2]?`（后者为 `none`）。
     - 重跑第一轮两条 `decide +kernel` 例子：`cutPresent snapC 0 1 [] = false` 与 `cutPresent snapC 0 3 [] = true`，均通过；补充核对 `cutPresent snapC 1 3 [] = false`、`cutPresent snapC 1 9 [] = true`、`cutPresent snapC 0 9 [] = true`、`cutPresent snapC 2 0 [] = false`，均通过。
     - 直接以 `lo = 0`、`hi = 1`、`j = 9`、`h = []` 实例化 `confirmed_present_cut_descends snapC`，类型检查通过。

### 第 5 项：返修对第一轮已放行项的回归核对，无阻断

- `git diff --numstat 45472a75..8eb020aa`：仍为七个新增文件，行数依次为 `ForceSpecBasics.lean` 631、`FractalBasics.lean` 851、`LevelTowerBasics.lean` 1193、`ForceSpecOnlineWitness.lean` 70、`ForceSpecWitnesses.lean` 334、`FractalBasicsWitnesses.lean` 187、`LevelTowerWitnesses.lean` 363，合计 3629 行，删除 0 行，不改已有文件。
- `LevelTowerBasics.lean` 在新头 `8eb020aa93` 上行数仍为 1193（返修原位替换两行，`-2 +2`），按正文规则的行首计数仍为公开 `theorem` 8、公开 `def` 3、`private theorem` 42、`private def` 3，公开 `theorem` 合计仍为 `44 + 60 = 104`，与 PR 正文「内容」表格一致。
- 去掉 `/-- -/`、`/-! -/` 文档块与空行后，`LevelTowerBasics.lean` 与证明分支 `proof/fm-w4-fm21` 头提交 `6ab9a63baeaefb14eb906e08dd6bd6d98b8c53fd` 逐字相同；相对 `6ab9a63b` 改动的文档块仍为 11 块（10 处声明文档串加 1 处模块说明，本次返修仅修改已统计在内的第 10 块中的两行）。
- `LevelTowerBasics.lean` 禁用词与整包 `import Mathlib` 检索 0 命中；其余 6 个文件 blob 未变；仅修改注释两行不改变冻结陈述、公理、差分路径与主干同题结论。

## 观察（不影响结论）

1. PR 正文未随本轮返修修改：正文「内容」首句引用的是第一轮的 `git diff --numstat c0fee55a..4c6eaaad`（表内全部行数与计数在新头 `45472a75..8eb020aa` 上仍完全一致）；「差别」节写 `LevelTowerBasics.lean` 10 处文档串照文字预审替换且替换后未经第二人核过（其中 `confirmed_present_cut_descends` 两行已在 `43dc42ea1d` 依第一轮独审 B1 修订）；「已做的检查」节所说七个文件与头提交 blob 相同对应第一轮头 `4c6eaaad7b`（`LevelTowerBasics.lean` blob 已由 `4c71f862` 变为 `a68d499a`，仅两行文档串变动，其余 6 个文件 blob 未变）。上述均为保留第一轮正文未改带来的历史表述，未导致正文表格计数、陈述范围或限定与事实冲突，不构成阻断。
2. 远端 `main` 在本轮绑定基线 `45472a75a0f72140f85ebdad99d4d9bc54fa38c6` 之后已前进至 `a06feb0796521f1967f36332409f061ce59fff92`（期间 20 个变动路径均不在 `formal_math/` 下），合入前由主控按机械重绑定条款处理。
3. 第一轮评论所列 7 条非阻断观察在本轮返修中未作变动，保持记录。
