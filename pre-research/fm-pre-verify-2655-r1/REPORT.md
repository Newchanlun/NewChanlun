# PR #2655 第一轮非作者核验 工作记录

核验者：Claude Opus 5.5（High 档），经 T3 Code / Antigravity 运行。

## 任务书
- 取自 `ad9cb2e3addfe3a6e2cd545011792980bc5a5a71:pack/w4-stmts/briefs/REVIEW-2655.md`，SHA-256 `5d8fe8c2dad1d1ec67de80f43293500ecfa3b8e0be6bd5eb75c3e6955393faca`，与发令所给一致。
- 任务书第 14 行的正文摘要是未填充的模板占位符 `{c['bodysha']}` / `{c['bodylen']}`，没有可比对的期望值。开工时自取正文：`gh pr view 2655 ... -q .body | sha256sum` = `bd76c55aaca2b93d31f1ab6e7c1c792055ebe9c0d6ddd4b757efb36916af41e7`，`wc -c` = 7954。发评前以此为准复核。

## 绑定与环境
- PR 头 `4c6eaaad7b45a932b32c9ea74e8132770e7f47f3`（分支 `proof/fm-w4-batch2`），baseRefOid `c0fee55a1bc7de5a157c81b8a39c31fadf63305e`，base `main`，OPEN。
- 开工时远端 main：`45472a75a0f72140f85ebdad99d4d9bc54fa38c6`。
- Mac `df -h`：`/` 926Gi 可用 59Gi；`/Volumes/AgentStorage` 931Gi 可用 27Gi（98%）。
- Orb ubuntu `df -h /var/tmp`：115G 可用 57G。
- 任务目录与 `/var/tmp/fm-pre-verify-2655-r1/` 开工时均不存在（无残留，无挂载点）。

## patch-id 与差分
- `git diff c0fee55a.. 4c6eaaad | git patch-id --stable` = `de820f6dcce99808df4923daaf38c89df5fb80cd`，与任务书一致。
- `--name-status`：7 个 `A`，全部在 `formal_math/` 下，即任务书所列七个文件；numstat 631/851/1193/70/334/187/363，合计 3629，删除 0。第 6 项：无。
- 分支提交：三条 proof、三条 docs（#2649 20 处、#2650 41 处、#2651 56 处）、一条追平 main 的合并。

## 七步闸门（第 1 项）
- check-run `formal-math-pr` id 147399202202，app.id 15368，completed/success，head_sha 4c6eaaad...。
- 运行 48043678180 事件 `pull_request_target`，conclusion success。
- `git rev-parse c0fee55a:formal_math/verification/runner/run.py` = `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`，与日志 `FM RUNNER blob=` 一致。
- 日志原始行见 ci-lines.txt。七步 GREEN，第 1 步 role=proof，第 7 步 209 个模块 3664 条锁行。第 1 项：无阻断。

## 第 3 项（禁用词与公理）
- 七个文件 `grep -nwE 'sorry|admit|native_decide|axiom|unsafe|extern|implemented_by|partial|set_option|#eval'`：零命中（退出 1）。无整包 `import Mathlib`。
- 本地编译：Orb Ubuntu，Lean 4.36.0（`~/.elan/toolchains/leanprover--lean4---v4.36.0`，经 `scripts/fm_env.sh`），依赖为金源 `cp -a` 到本克隆 `formal_math/.lake/packages` 的独占副本（realpath 两处均落在本任务目录），`LEAN_NUM_THREADS=4 lake build --wfail` 七个模块，`Build completed successfully (2345 jobs)`，退出 0（build7.log）。
- 元程序 `v2655/Axioms.lean` 对七个模块全部公开、非内部常量调用 `Lean.collectAxioms`：公开定理 112 条（其中 104 条为文件里写出的定理，8 条为自动生成的 `congr_simp`/`eq_N`），公开定义 93 条；超出 `propext`、`Classical.choice`、`Quot.sound` 的条目 0。第 3 项：无阻断。

## 第 2 项（冻结陈述一致性，Lean 内核对比）
- 冻结目录 `ea20edf9:pack/w4-stmts/` 顶层 22 个文件 `sha256sum -c SHA256SUMS` 全部 OK。
- 做法：把 Fm21Frozen、Fm21Witnesses、Fm31Frozen、Fm31Witnesses、Fm40cFrozen、Fm40cWitnesses、Fm40cOnlineWitness 复制到本地克隆 `ChanExplore/V2655/`（不提交），仅把 `Fm31Stmts`/`Fm40cStmts` 导入改指向冻结副本，`lake build` 编译（冻结证明为 sorry）。元程序 `v2655/Dump.lean` 在两个独立进程里分别导出冻结侧与入库侧全部常量的类型（`Expr` 全限定打印）、定义体、可约性、宇宙参数、私有性，`v2655/cmp.py` 按全名逐条比较（只对自动生成的 `_proof_N` 编号与 `_private.<模块>.0.` 前缀做归一）。
- 结果：冻结侧全部用户声明在入库侧都有，类型、定义体、可约性、宇宙参数逐条结构相同。差异只有：`ChanTest.LevelTowerWitnesses.firstFlag`、`restartFirstEnds` 私有变公开（正文已写明）；自动生成的 `CutChain.mk.congr_simp`、`Span.mk.congr_simp` 所在模块不同。
- 入库侧冻结清单以外的公开常量：只有自动生成的 `Chan.Proofs.ForceSpecBasics.pricedLeg.congr_simp` 与若干 `eq_N`、`_sparseCasesOn_1.else_eq`、`spec._proof_N`，均非文件里写出的声明。第 2 项：无阻断。
- `ForceSpecOnlineWitness.lean` 对 `Fm40cOnlineWitness.lean`：`observed_entry_can_flip_online` 类型相同；`hinge`、`hinge_increasing`、`warped`、`warpedFrame`、`spec`、`both` 定义体在归一 `_proof_N` 后相同。

## 正文表格与计数（第 5 项部分）
- 按正文所述行首匹配重算：LevelTowerBasics 8/3/42/3、LevelTowerWitnesses 10/28/7/2、FractalBasics 18/14/16/0、FractalBasicsWitnesses 12/19/0/0、ForceSpecBasics 18/9/18/1、ForceSpecWitnesses 36/15/1/0、ForceSpecOnlineWitness 2/5/0/0；行数 1193/363/851/187/631/334/70。与表一致。公开定理 44+60=104。
- 文档串改动处数（按声明锚点比较证明分支头与 PR 头的文档串块）：LTB 10 处加模块说明 1 处、LTW 10、FB 29、FBW 12、FSB 14、FSW 37；ForceSpecOnlineWitness 对其首次入库提交 3e47cd87 改 5 处。与正文一致。
- 前六个文件去掉 `/-- -/`、`/-! -/` 块并去空行后与各自证明分支头（6ab9a63b、c17f1d27、22a039be）的文件相同（strip_cmp.py）。
- ChanTest 文件对冻结件（去文档串）：FBW 与 FSW 只差第 3 行导入；LTW 差文件头（`module`、四行 `public import`、`public section`）与两处 `private def` 改 `@[expose] public def`；与正文一致。ForceSpecOnlineWitness 对冻结件：文件头改 `module`/`public import`/`@[expose] public section`，命名空间 `IndependentOnline` 改 `ChanTest.ForceSpecOnlineWitness`，另删去了冻结件末尾的 `#print axioms observed_entry_can_flip_online` 一行（正文未提及，记为观察）。

## 第 7 项（与主干同题）
- 全库构建：`lake build Chan ChanTest` 与 ChanDyn、ChanChallenge、ChanExplore 其余模块，均成功。
- 元程序 `v2655/DupCheck2.lean`（导入 208 个模块）：本 PR 104 条公开定理对主干 2527 条公开定理（Chan、ChanTest、ChanDyn、ChanChallenge、ChanExplore，排除 private、内部名与 congr_simp）逐条比较：类型 alpha 等价 0 条；去前提后结论相同且前提集合相同 0 条；只有结论相同（全为 `False`，来自 24 条 `¬ ...` 判例对主干 129 条否定式定理）的 3096 对，前提均不同。
- 裁定点 1：`realized_stage_seam` 前提为 `t.stages? = some (levels, top)`、`(levels.map Prod.fst ++ [top])[k+1]? = some upper`、`i+1 < upper.items.length`，结论为 `t.closingDir? (k+1) i = (upper.items[i+1]?).map (·.dir.flip)`；`Chan.Proofs.DirectionReadersStructure.tower_seam_alternates`（DirectionReadersStructure.lean:1086）前提为 `Decomposition.ofTowerStage? t (n+1) cert = some d`、`i+1 < d.steps.length`，结论为 `readClose d i = (readOpen d (i+1)).map Dir.flip`。前提与结论都不同，不是第 7 项的同题。`valid_tower_threefold_and_base_width` 的结论恰是 `Chan.Proofs.CutChainBasics.threeFold_depth_bound`（CutChainBasics.lean:656）的两个前提 `h3`、`h0`，其前提 `MinThree r` 是 `Chan.Proofs.CanonicalTower.min3_of_laws`（CanonicalTowerBase.lean:225）逐规则给出的三段下界的全称形式；它是把 ValidDecomp 塔接到深度界的桥，不是换名。
- 第 7 项：无阻断。

## 第 4 项（文档串）进行中
- FM31（FractalBasics、FractalBasicsWitnesses）：子工位逐句核并实算边界，无阻断；本人复读 18 条定理与 14 个定义的文档串与签名，同意。
- FM21 阻断 B1：LevelTowerBasics.lean:1046 与 :1048。见下。本人以 `v2655/B1.lean` 复现：`confirmationTower.cuts = [[0,3,6,9],[0,9]]`，各层 raw 为 `[[0..9],[0,3,6,9]]` 与顶层 `[0,9]`；`cutPresent snapC 0 1 [] = false`、`cutPresent snapC 0 3 [] = true`（`decide +kernel` 通过）。同文件 :806 写「层号 k + 1，对应切点行 t.cuts[k]?」，:1000 同口径；:1046 把 cutPresent 的切点行下标 lo、hi 称作「层号」，:1048 说「第 lo 层」，按本文件口径差一。
- FM40c（ForceSpecBasics、ForceSpecWitnesses、ForceSpecOnlineWitness）：子工位无阻断；本人复读 FSB 全部文档串并对 `WindowPriceMix`、`LegPriceMix`、`speedIncrements`、`trendSide`、`matchesWindow` 定义体核过，同意。
- FM21 其余文档串本人复读，除 B1 外无阻断。
- 第 5 项：三份文字预审报告的替换句逐条原样出现在 PR 头（fm21 20、fm31 41、fm40c 56），唯一未照用的是 LTB 模块说明，与正文一致；镜像 11 个提交均在 wip/fm-pre-research-mirror 上并含所指目录；三条票上评论可达。无阻断。
- 裁定点 1、2 见 COMMENT.md。五个相关声明 `#check` 输出见 v2655/Check7.txt。

## 结论
BLOCK：仅第 4 项 B1（LevelTowerBasics.lean:1046、1048）。评论正文见 COMMENT.md。
