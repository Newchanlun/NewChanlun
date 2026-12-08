# PR #2655 第一轮非作者独立核验记录

- 核验者：Claude Opus 5.5（High 档），经 T3 Code / Antigravity 运行；文档串逐句审读另派三个同型子工位分票并行实算，结论由本人复核。
- 结论：**BLOCK**（阻断清单第 4 项，1 处，见下）
- `head_sha`：`4c6eaaad7b45a932b32c9ea74e8132770e7f47f3`
- `base_sha`：`c0fee55a1bc7de5a157c81b8a39c31fadf63305e`
- `base_branch`：`main`
- 重算 `git diff c0fee55a.. 4c6eaaad | git patch-id --stable`：`de820f6dcce99808df4923daaf38c89df5fb80cd`（与任务书一致）
- 任务书：`ad9cb2e3:pack/w4-stmts/briefs/REVIEW-2655.md`，SHA-256 `5d8fe8c2dad1d1ec67de80f43293500ecfa3b8e0be6bd5eb75c3e6955393faca`，一致。
- 任务书第 14 行的正文摘要是未填充的占位符（`{c['bodysha']}`、`{c['bodylen']}`）。开工时自取 `gh pr view 2655 --json body -q .body | sha256sum` 为 `bd76c55aaca2b93d31f1ab6e7c1c792055ebe9c0d6ddd4b757efb36916af41e7`，`wc -c` 为 7954；发评前复读，头与正文摘要均未变。
- 远端 `main`：开工时 `45472a75a0f72140f85ebdad99d4d9bc54fa38c6`，发评前 `45472a75a0f72140f85ebdad99d4d9bc54fa38c6`。主干前进照实记录，不影响对本组绑定的裁定。
- 环境：Mac `/` 可用 59Gi，`/Volumes/AgentStorage` 可用 27Gi（98%）；Orb `/var/tmp` 可用 57G。Orb 内 `/var/tmp/fm-pre-verify-2655-r1/` 无 blob 稀疏克隆（`formal_math scripts docs/chanlun/text/blog`），Lean 4.36.0 经 `scripts/fm_env.sh`，依赖为金源 `cp -a` 的独占副本（两处 realpath 落在本任务目录）。

## 阻断项

### B1（第 4 项）`formal_math/Chan/Proofs/LevelTowerBasics.lean` 第 1046、1048 行，`confirmed_present_cut_descends` 文档串把切点行下标称作「层号」，按本文件自己的口径差一

- 原句（第 1046 行）：`对任意塔快照函数 snap、历史 h、原始切点 j 与层号 lo ≤ hi，`
- 原句（第 1048 行）：`则第 lo 层同样满足 cutPresent snap lo j h = true 且 Chan.Defs.Path.Confirmed (cutPresent snap lo j) h。`
- 依据：
  1. `cutPresent` 的定义体（第 41 行）是 `((snap h).cuts[k]?).any (fun row => row.contains j)`，`lo`、`hi` 是切点行 `cuts` 的下标；其自身文档串（第 37 行）也写「第 k 个切点行」。
  2. 同一文件第 806 行 `realized_stage_alternates_iff_odd_nonlast` 的文档串写「正深度层 upper（层号 k + 1，对应切点行 t.cuts[k]? = some row）」，第 1000 行 `realized_stage_seam` 同口径（层号 k + 1 对应 `closingDir? (k+1)`），即本文件把切点行 `cuts[k]` 定为层号 `k + 1`，层号 0 是底层。照此口径，第 1048 行「第 lo 层」读的实际是层号 `lo + 1`。
  3. 内核实算（`ChanTest.LevelTowerWitnesses.confirmationTower`，`snapC := fun _ => confirmationTower`）：`confirmationTower.cuts = [[0,3,6,9],[0,9]]`；`stages?` 的各层 raw 为 `[[0,1,...,9],[0,3,6,9]]`，顶层 `[0,9]`。`example : cutPresent snapC 0 1 [] = false := by decide +kernel` 与 `example : cutPresent snapC 0 3 [] = true := by decide +kernel` 均通过：层号 0（底层，raw 含 1）上的原始切点 1 在 `lo = 0` 时读为假，`lo = 0` 读的是层号 1 的边界 `[0,3,6,9]`。
- 替换句：
  - 第 1046 行替换为：`对任意塔快照函数 snap、历史 h、原始切点 j 与切点行下标 lo ≤ hi（第 k 个切点行是 (snap h).cuts[k]?，按本模块口径对应层号 k + 1），`
  - 第 1048 行替换为：`则第 lo 个切点行同样满足 cutPresent snap lo j h = true 且 Chan.Defs.Path.Confirmed (cutPresent snap lo j) h。`
- 这两处改动只动文档串，不动陈述与证明。

## 七步闸门（第 1 项）：托管 CI 证据，无阻断

- check-run `formal-math-pr`：id `147399202202`，`app.id` 15368，`completed/success`，`head_sha` `4c6eaaad7b45a932b32c9ea74e8132770e7f47f3`。
- 运行 `48043678180`（工作流 `formal-math`，事件 `pull_request_target`，success），作业 `147399202202`。
- 本人重算 `git rev-parse c0fee55a1bc7de5a157c81b8a39c31fadf63305e:formal_math/verification/runner/run.py` = `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`，与日志一致。
- 自取日志原始行：

```
FM_CI PREFLIGHT_OK mode=pr base=c0fee55a1bc7de5a157c81b8a39c31fadf63305e head=4c6eaaad7b45a932b32c9ea74e8132770e7f47f3
FM MODE baseline trusted=c0fee55a1bc7de5a157c81b8a39c31fadf63305e base=c0fee55a1bc7de5a157c81b8a39c31fadf63305e head=4c6eaaad7b45a932b32c9ea74e8132770e7f47f3 受信代码取自基线
FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=c0fee55a1bc7de5a157c81b8a39c31fadf63305e:formal_math/verification/runner/run.py
FM STEP 1 precheck GREEN 0.6s role=proof
FM STEP 2 fetch GREEN 3.0s 受信 840 个文件，内容 209 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 10.4s binary=/home/runner/work/_temp/fm-gate-MuP8Iq/run_workdir/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=31cabd2b4d027225877da915ed56dcadc2028ef4f9e4b5c75245220589a026d8
FM STEP 4 headers GREEN 0.2s 209 个文件头
FM STEP 5 shape GREEN 513.3s 209 个文件分 48 组库导入，8112 条命令，134 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 472.4s 209 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 14.4s 209 个模块，3664 条锁行
FM RESULT GREEN 七步全绿
FM_CI GREEN mode=pr base=c0fee55a1bc7de5a157c81b8a39c31fadf63305e head=4c6eaaad7b45a932b32c9ea74e8132770e7f47f3
```

## 第 2 项：冻结陈述一致性（Lean 内核层面），无阻断

- 冻结目录 `ea20edf9:pack/w4-stmts/` 顶层 22 个文件 `sha256sum -c SHA256SUMS` 全部 OK。
- 做法：把 `Fm21Frozen`、`Fm21Witnesses`、`Fm31Frozen`、`Fm31Witnesses`、`Fm40cFrozen`、`Fm40cWitnesses`、`Fm40cOnlineWitness` 放进本地克隆 `ChanExplore/V2655/`（不提交），只把 `Fm31Stmts`、`Fm40cStmts` 导入改指冻结副本，`lake build` 编译。元程序在两个独立进程里分别导出冻结侧与入库侧全部常量的类型（`Expr` 全限定打印）、定义体、可约性、宇宙参数与私有性，按全名逐条比较；只对自动生成的 `_proof_N` 编号与 `_private.<模块>.0.` 前缀做归一。
- 结果：冻结侧全部用户声明（三个 `Chan/Proofs/` 文件 8+18+18 条定理与 3+14+9 个定义，四个见证文件的定理与定义）在入库侧都有，类型、定义体、可约性、宇宙参数逐条结构相同。差异只有：`ChanTest.LevelTowerWitnesses.firstFlag`、`restartFirstEnds` 由私有变公开（正文写明的例外）；自动生成的 `CutChain.mk.congr_simp`、`Span.mk.congr_simp` 所在模块不同。
- 入库侧冻结清单以外的公开常量只有自动生成的 `Chan.Proofs.ForceSpecBasics.pricedLeg.congr_simp`、若干 `eq_N`、`scheduledSpeedPotential._sparseCasesOn_1.else_eq`、`ChanTest.ForceSpecOnlineWitness.spec._proof_4/_6`，没有文件里写出的冻结外公开声明。
- `ForceSpecOnlineWitness.lean` 对 `Fm40cOnlineWitness.lean`：`observed_entry_can_flip_online` 类型相同，`hinge`、`hinge_increasing`、`warped`、`warpedFrame`、`spec`、`both` 定义体（归一 `_proof_N` 后）相同。

## 第 3 项：禁用词与公理，无阻断

- 七个文件 `grep -nwE 'sorry|admit|native_decide|axiom|unsafe|extern|implemented_by|partial|set_option|#eval'` 零命中；无整包 `import Mathlib`。
- Orb 内 `LEAN_NUM_THREADS=4 lake build --wfail` 七个模块，`Build completed successfully (2345 jobs)`，退出 0。
- 元程序对七个模块全部公开、非内部常量调用 `Lean.collectAxioms`：104 条文件内公开定理与另 8 条自动生成定理、93 个公开定义，超出 `propext`、`Classical.choice`、`Quot.sound` 的 0 条。

## 第 4 项：文档串逐句核

- `LevelTowerBasics.lean`：模块文档两句、3 个公开定义、8 条公开定理逐句对签名与定义体，除 B1 外相符。签名带 `.firstSegment` 的三条文档串都写了该策略（主干 `CoarseDirPolicy` 只有 `firstSegment` 一个构造子）；`IsLocalCanonical`、`DepthShiftRank`、`k ≤ t.cuts.length`、`ValidDecomp`、`MinThree`、`i < k` 等前提均写入。
- `LevelTowerWitnesses.lean`：10 条公开定理文档串均写明手给或手构的折线、规则与塔；切点表、价位、`firstFlag`（第 0/1/2 层为 `some false`、`some true`、`none`）、`rowLastBlock`、`restartFirstEnds`（深度 0、1 为 `some [(3,0)]`、`some []`）、`reads` 等数值经子工位 `#eval` 实算一致。
- `FractalBasics.lean`、`FractalBasicsWitnesses.lean`：18+12 条定理、14 个读数定义逐句核；`fm31MergedCenterAt`、`fm31MergedCountUpTo`、`fm31RawSettledCenterAtEnd`、`fm31RawSettledFractalAtRightEnd`、`fm31RawOutputAt`、`fm31RawSettledCountUpToEnd` 在空历史、下标 0、越界、长度 2、中心项跨两根原始 K 线等边界输入上实算，与文档串一致；`DelayedCausal f 1` 展开为 `i+1 < h.length → f (h.take (i+2)) i = f h i`，与「截至 i + 1 的前缀」相符；`fm31_raw_output_unbounded` 文档串对应 `[Nontrivial P]` 与 `¬ DelayedCausal` 展开。无阻断。
- `ForceSpecBasics.lean`、`ForceSpecWitnesses.lean`、`ForceSpecOnlineWitness.lean`：`scheduledSpeedPotential` 在 none、`i = j`、`i > j`、`j` 超过已到达长度、首样本上实算均为 0，`j` 恰为当前样本时按差商取值；`unitSpeedPotential` 实算与「首个样本取零，此后取一格价差」一致；`dip_*` 数值与签名一致（实算 `e = 1` 得 `⟨2, 8⟩`，`e = 1/2` 得 `⟨3/2, 7⟩`，合并窗 `⟨2, 2⟩`）；两条线性定理文档串写出非负权重、`WindowPriceMix`/`LegPriceMix` 的同方向同来源跨度、同支检查作用对象（窗内版从第二段起，带前驱版含前驱到窗首）；`trendSide`、`matchesWindow` 的附加说明与 `Divergence.lean:101`、`:193` 定义体相符。无阻断。
- 七个文件没有课号:行号引用。

## 第 5 项：PR 正文事实，无阻断

- `--numstat`：七个新增文件，631/851/1193/70/334/187/363，共 3629 行，无删除。表中按行首匹配的计数逐格重算一致（LTB 8/3/42/3，LTW 10/28/7/2，FB 18/14/16/0，FBW 12/19/0/0，FSB 18/9/18/1，FSW 36/15/1/0，Online 2/5/0/0），公开定理 44+60=104。
- 文档串改动处数：按声明锚点比较证明分支头与 PR 头的文档串块，LTB 10 处加模块说明 1 处、LTW 10、FB 29、FBW 12、FSB 14、FSW 37；Online 对其首次入库提交 `3e47cd87` 改 5 处。三条 docs 提交说明的 20、41、56 处与之相合。三份文字预审报告的「替换：」句逐条在 PR 头文件里原样找到（fm21 20 条、fm31 41 条、fm40c 56 条），唯一未照用的是 LTB 模块说明替换段，与正文所述一致。
- 「前六个文件去掉文档串与模块说明之后与各自证明分支头上的文件逐字相同」：去掉 `/-- -/`、`/-! -/` 块与空行后与 `6ab9a63b`、`c17f1d27`、`22a039be` 上的文件相同。三个证明分支当前头与正文所列一致。
- ChanTest 文件对冻结件（去文档串）：FBW、FSW 只差第 3 行导入，与正文一致；LTW 差文件头（`module`、四行 `public import`、`public section`）与 `firstFlag`、`restartFirstEnds` 两处 `private def` 改 `@[expose] public def`，与正文一致。
- 「来源」与「差别」两节的 11 个镜像提交都在 `wip/fm-pre-research-mirror` 上（compare `behind_by=0`），各含所指 `pre-research/<目录>/`；`fm-pre-w4-cex-fm40c` 下有 `IndependentOnline.lean`，报告第 64 行写了该闭见证。三条票上评论（#2649 `7514123061`、#2650 `7513976030`、#2651 `7513601846`）可达，内容是各票阶梯读数与证明后审计。
- 「读结论时要带上的限定」逐条核：`DepthShiftAgreement` 在七个文件中只有定义处；`local_canonical_restart_cuts_iff` 带 `DepthShiftRank`；`empty_canonical_iff_all_valid_empty` 用 `IsLocalCanonical` 与 `ValidDecomp`；`confirmed_flag_upper_before_lower` 存在；`price_shift_nonrest`、`price_posAffine_nonrest` 带 `e ≠ .fromRest`；六条 `*_strictMono`、`*_mapEmb` 计数为 6；`fm31_raw_output_unbounded` 带 `[Nontrivial P]`。没有找到漏掉后会把结论读大的限定（`.firstSegment` 不构成限定，主干策略类型只有这一个构造子）。
- 无法从产物核对、未计入的陈述：主控本机检查的过程、各工位实际运行的模型名。

## 第 6 项：差分路径，无阻断

`--name-status` 只有七个 `A`，都在任务书所列路径，不改已有文件。

## 第 7 项：与主干同题，无阻断

- 本地全库构建 `Chan`、`ChanTest`、`ChanDyn`、`ChanChallenge`、`ChanExplore`（不含本地冻结副本）后，元程序把本 PR 104 条公开定理对主干 2527 条公开定理（排除 private、内部名、`congr_simp`）逐条比较：类型 alpha 等价 0 对；结论相同且前提集合相同 0 对；仅结论相同的 3096 对全是 24 条 `¬ ...` 判例与主干 129 条否定式定理（结论 `False`），前提均不同。

## 两点裁定

1. `realized_stage_seam` 与 `Chan.Proofs.DirectionReadersStructure.tower_seam_alternates`（DirectionReadersStructure.lean:1086；五个相关声明均在 Lean 里 `#check` 过，见 v2655/Check7.txt）：前者前提是 `t.stages? = some (levels, top)`、`(levels.map Prod.fst ++ [top])[k+1]? = some upper`、`i+1 < upper.items.length`，结论是 `t.closingDir? (k+1) i = (upper.items[i+1]?).map (fun s => s.dir.flip)`；后者前提是 `Decomposition.ofTowerStage? t (n+1) cert = some d`、`i+1 < d.steps.length`，结论是 `readClose d i = (readOpen d (i+1)).map Dir.flip`。前提与结论都不同，不算第 7 项的同题。`valid_tower_threefold_and_base_width` 的两个结论恰是 `Chan.Proofs.CutChainBasics.threeFold_depth_bound`（CutChainBasics.lean:656）的前提 `h3 : ThreeFold cuts` 与 `h0`，它的前提 `MinThree r`（CanonicalTowerBase.lean:434）是 `Chan.Proofs.CanonicalTower.min3_of_laws`（CanonicalTowerBase.lean:225，由 `InterfaceLaws r` 对每次成功评分给出 `i + 3 ≤ j`）那条三段下界对全部载体、深度与输入的全称形式；它把 `ValidDecomp` 塔接到深度界，是桥，不是换名。
2. `impulseIn_needs_common_branch`（ForceSpecWitnesses.lean:300）与 `impulsePre_needs_initial_branch`（:312）：现有文档串分别以「在手给的窗上」「在手给的窗和相邻前驱上」开头，说的是所列输入上组合等式不成立，没有写「必要」「任何」「总是」。数据实算一致：窗内版增量 `[-1]` 与 `[2]` 不同支，读数 `[0,2,1]`，`1 ≠ 0 + 2`；带前驱版窗内增量同支、计入前驱后 `[-1,2]` 与 `[2,3]` 不同支，读数 `[2,5,6]`，`6 ≠ 2 + 5`。判已限定为具体输入上的反例，不需要替换。

## 观察（不影响结论）

1. `ForceSpecOnlineWitness.lean` 相对冻结件 `Fm40cOnlineWitness.lean` 还删去了末尾的 `#print axioms observed_entry_can_flip_online` 一行，正文「差别」一节没有提到（正文所述各项属实）。
2. 正文限定一节把 `Chan.Defs.Path.Confirmed` 释为「切点已出现并在全部延拓中保持」。`Confirmed f h` 本身是 `∀ tail, f (h ++ tail) = f h`，只说读数不随延拓改变；「已出现」来自定理里的 `cutPresent ... = true`。括号放在该定理语境下不算错，若想更准可写「与 cutPresent ... = true 合用时，即切点已出现且在全部有限延拓中保持出现」。
3. 可选补句：两条 `*_needs_*` 判例末尾可各加「此例只说明所列输入上不满足同支条件时等式不成立，不主张同支条件是线性成立的必要条件。」
4. `confirmed_flag_upper_before_lower` 文档串里「上层块 (0, 3)」是深度 1 的局部下标（对应原始区间 [0, 9)），「下层块 (6, 9)」是原始坐标，同句混用未标注；`reads` 的 `low` 分量在 `n ≤ 8` 时被 `lo.contains 9` 短路，定理不逐点给出裸标志，文档串的「首次为 true」在原始切点 9 存在（`n ≥ 9`）的范围内由数据支持。
5. `FractalBasics`、`FractalBasicsWitnesses`、`ForceSpecBasics`、`ForceSpecWitnesses`、`ForceSpecOnlineWitness`、`LevelTowerWitnesses` 没有模块文档；`pricedLeg`、`hinge_strictMono` 与见证文件的多数公开定义没有文档串。
6. 自动生成的公开常量（`pricedLeg.congr_simp`、若干 `eq_N` 等）随模块导出，不是文件里写出的声明。
7. `scheduledSpeed_shift` 文档串主语是「势」，严格说不受平移影响的是由该势算出的力度读数，与 `ReadingShiftInvariant` 的含义一致，措辞可再收紧。

## 证据

镜像提交：`8ced836c44dee5ff902369fbaf560d4ff79179a1`（`pre-research/fm-pre-verify-2655-r1/`：REPORT.md、ci-lines.txt、v2655/ 下的 Dump.lean、cmp.py、cmp.txt、Axioms.lean、axioms.txt、DupBody.lean、dup2.txt、B1.lean、Check7.lean、Check7.txt，三个子工位的 FINDINGS.md 与实算文件）。

