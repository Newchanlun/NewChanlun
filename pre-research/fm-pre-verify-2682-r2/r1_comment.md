## PR #2682 非作者独立核验记录（第一轮）

- 核验者：Claude Opus 5.5（`claude-opus-5-5`），会话默认档位，未单独设置 effort；独立进程，只读核验，未改 PR、分支与票。
- 结论：**BLOCK**（阻断清单第 4 项一处；其余六项核对通过）。
- 绑定：`head_sha` `1cdc6a178abc99a9bc13b6998b367f272f526eef`，`base_sha` `85116cdac6f24c2e9e1516e1834097f9758e5dbf`，`base_branch` `main`。
- 重算 `git diff 85116cd… 1cdc6a1… | git patch-id --stable`：`bfd25f4e3e62749fe5080055567d74894f2e3931`，与任务书一致。
- 开工与发评前各读一次 PR：头为 `1cdc6a178abc99a9bc13b6998b367f272f526eef`，基线 `85116cdac6f24c2e9e1516e1834097f9758e5dbf`，正文 `gh pr view 2682 --json body -q .body | sha256sum` 两次均为 `5dd8bfb40149614f53f5af7d4568f54088005843a67257b24d57c5195eb59134`（7538 字节）。发评时远端 `main` 为 `85116cdac6f24c2e9e1516e1834097f9758e5dbf`，核验期间未前进。
- 任务书核对：`a4eb531b…:pack/w4-stmts/briefs/REVIEW-2682.md` 的 SHA-256 为 `6f58ad618477f94d9cdc99bc02ff93b0648c9698c4adad96481bbab5fa8049f9`，与派发消息一致。任务书「被审对象」一节的正文摘要是未渲染的占位符 `{c['bodysha']}`、`{c['bodylen']}`，所以正文以开工时读到的上述摘要为准。

### 阻断项（1 项）

**B1（第 4 项：文档串与判例数据不符）** `formal_math/ChanTest/SameLevelNoCapWitnesses.lean` 第 269 行，`gapBreak4Base` 的文档串：

> 手给 4 段非共端交替段列（`AltSeq Nat`）：前 3 段在 `[10, 20]` 交替（向上、向下、向上），第 4 段向下跳空至 `[25, 35]`。

依据（内核实算，`lean/Gap.lean`，`decide +kernel` 通过）：四段的 `(dir, lo, hi, entry, exit)` 依次为 `(.up,10,20,10,20)`、`(.down,10,20,20,10)`、`(.up,10,20,10,20)`、`(.down,25,35,35,25)`；第 3 段 `zigEnd = 20`，第 4 段 `zigStart = 35`。第 4 段的值域 `[25, 35]` 整体高于前 3 段的 `[10, 20]`，价格从第 3 段出口 20 跳到第 4 段入口 35，是向上跳空，之后这一段向下走到 25。「向下跳空至 `[25, 35]`」按通常读法是向下跳空，与数据相反。同文件第 96 行 `sep5Items` 的「第 5 段向上跳空至 `[25, 30]`」段方向与跳空方向一致，没有这个问题。这句是文字预审替换后新写的（证明分支头上原文为「第 4 段跳空至 `[25, 35]`」），未经第二人核过。

替换清单（只此一句）：

原句（`SameLevelNoCapWitnesses.lean:269`）：

```text
/-- 手给 4 段非共端交替段列（`AltSeq Nat`）：前 3 段在 `[10, 20]` 交替（向上、向下、向上），第 4 段向下跳空至 `[25, 35]`。 -/
```

替换句：

```text
/-- 手给 4 段非共端交替段列（`AltSeq Nat`）：前 3 段在 `[10, 20]` 交替（向上、向下、向上），第 4 段是向下段，值域 `[25, 35]` 整体高于 `[10, 20]`（入口 35、出口 25），与第 3 段出口 20 之间向上跳空、不共端。 -/
```

### 七步闸门（第 1 项）：托管 CI 证据，通过

- check-run：`gh api repos/Newchanlun/NewChanlun/commits/1cdc6a1…/check-runs --paginate` 中 `formal-math-pr` 的 id `147771544762`，`app.id` `15368`，`completed`/`success`，`head_sha` `1cdc6a178abc99a9bc13b6998b367f272f526eef`。
- 运行 `48149241712`：事件 `pull_request_target`，`headSha` 为本轮的头，结论 `success`。
- 作业 `147771544762` 日志（`gh run view 48149241712 --job 147771544762 --log`）里我自己取到的各行：
  - `FM_CI PREFLIGHT_OK mode=pr base=85116cdac6f24c2e9e1516e1834097f9758e5dbf head=1cdc6a178abc99a9bc13b6998b367f272f526eef`
  - `FM MODE baseline trusted=85116cdac6f24c2e9e1516e1834097f9758e5dbf base=85116cdac6f24c2e9e1516e1834097f9758e5dbf head=1cdc6a178abc99a9bc13b6998b367f272f526eef 受信代码取自基线`
  - `FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=85116cdac6f24c2e9e1516e1834097f9758e5dbf:formal_math/verification/runner/run.py`（我重算 `git rev-parse 85116cd…:formal_math/verification/runner/run.py` 得 `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`，相同）
  - `FM STEP 1 precheck GREEN 0.4s role=proof`
  - `FM STEP 2 fetch GREEN 2.4s 受信 840 个文件，内容 218 个模块，…`
  - `FM STEP 3 auditor GREEN 8.2s …`
  - `FM STEP 4 headers GREEN 0.2s 218 个文件头`
  - `FM STEP 5 shape GREEN 404.5s 218 个文件分 48 组库导入，8713 条命令，…`
  - `FM STEP 6 build GREEN 350.9s 218 个模块都有产物，…`
  - `FM STEP 7 env GREEN 11.6s 218 个模块，3664 条锁行`
  - `FM RESULT GREEN 七步全绿`
  - `FM_CI GREEN mode=pr base=85116cdac6f24c2e9e1516e1834097f9758e5dbf head=1cdc6a178abc99a9bc13b6998b367f272f526eef`

### 第 2 项：冻结陈述对照，通过

- 冻结件：四个冻结提交上 `pack/w4-stmts/` 九份文件的 SHA-256 与同提交的 `SHA256SUMS` 逐份相同；`origin/pack/w4-stmts` 与 `origin/main` 无共同祖先（孤立分支），四个冻结提交都在该分支上。
- Lean 内核比较（`lean/Cmp{22,23,50,32}.lean`，经 `lk.sh lake env lean` 运行，退出 0）：把冻结件改名空间为 `R2682.F*` 后与入库模块一起加载，元程序逐个常量比较：类型做名字映射后结构相等（`Expr ==`），宇宙参数名相同，定义比较定义值与可约性；再枚举入库模块的全部非私有、非辅助常量，检查是否都在冻结件里。结果：
  - `CarryNineBasics`：12 条定理、3 个定义，差异 0，冻结件以外的公开声明 0。
  - `SameLevelNoCapBasics`：25 条定理、5 个定义，类型差异 0，冻结件以外的公开声明 0；`oscZigzag` 的定义值报出差异，打印后数据分量同为 `⟨oscAltSeq n, ⋯⟩`，源码逐字相同，差异只在证明分量的项（见观察 O2），不算定义体不一致。
  - `LivenessBasics`：27 条定理，差异 0，冻结件以外的公开声明 0。
  - `PenBasics`：38 条定理、22 个定义，差异 0，冻结件以外的公开声明 0。
  - 四个文件的公开定义都在 `@[expose] public section` 内。
- 见证文件：五份见证文件在各自证明分支头上与冻结件逐字节相同（`cmp`）；去掉 `/--`、`/-!` 块后，PR 头上的九个文件与各自证明分支头上的文件代码逐字相同（`strip.py`）。

### 第 3 项：禁用词与公理，通过

- 九个文件里 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`extern`、`implemented_by`、`partial`、`set_option`、`#eval` 都检索不到（含注释）；没有整包 `import Mathlib`；`decide +kernel` 共 83 处。
- `lean/Ax.lean` 对九个模块全部非私有定理做 `collectAxioms`：用户声明 154 条（四个 `Chan/Proofs/` 文件 12+25+27+38，五个见证文件 8+3+11+13+17），出现的公理只有 `propext`、`Classical.choice`、`Quot.sound`。`LivenessWitnesses` 另有 3 条 `simp` 自动生成的 `congr_simp` 引理（观察 O3），公理也只有这三个。
- 本机 `lake build --wfail` 九个模块，退出 0，日志无 warning（Lean 4.36.0，`rev-src` 副本；`git diff --name-only 93e86d55… 85116cd… -- formal_math` 为空）。

### 第 4 项：说明文字逐句核对

做法：逐句读九个文件的模块说明、节标题与全部公开声明文档串（含辅助定义），对照签名、定义体与判例数据；文档串里出现、但定理陈述本身没有钉死的数值，用 `decide +kernel` 实算（`lean/Num.lean`、`lean/Num2.lean`、`lean/Gap.lean`，均退出 0）：

- `erasurePref25` 在 `oldPenRule`、`.preferEarlier` 下 `parsePens` 的起终中心为 `[(1, 10), (10, 19)]`，`penPivots` 中心为 `[1, 10, 19]`；六种规则、两种破平下都是这两笔。
- `rightWingTightRaw` 首尾分型 `(a.right.range.hi, b.extreme, fractalEdge a) = (5, 5, 10)`。
- `edgeBypassRaw7`、`edgeBypassRaw8` 的分型中心为 `[1, 5]`、`[1, 6]`；`standAboveMonotone`、`standAboveThenBreak` 首分型中心为 1。
- `rightWingExtendFull` 在两种初始包含策略下归并长度与前缀相同（末根被包含并入），两种破平下第 2 笔终点中心相同而右翼原始末端不同，与「末笔右翼包含延拓」的说法一致。

文中没有课行号。查到的不符句只有 B1。其余对照要点：`StandardUpPrices` 的「`max p0 p2 < min p5 p7` 使前枢 zZone 上沿严格低于后枢 zZone 下沿」按 `Center.zZone`（核与 Z 段凸包）展开后正好成立；`CarryNineParams` 三轴取值共 8 组；`DecompExistsSpec` 文档串所说的「空塔或单行单块塔」与证明构造一致（空塔，或切点行 `[0, j]`）；各见证的段数、根数、下标、价位与陈述一致。

### 第 5 项：PR 正文可核对陈述，通过

- `git diff --numstat 931fe91… d8d2b49…`：9 个新增文件，10639 行，0 删除；`931fe91…` 是 `85116cd…` 的祖先，这一段主干只改了 `formal_lab/` 下 4 个文件，不碰 `formal_math/`；九个文件在 `d8d2b49…` 与 `1cdc6a1…` 上 blob 相同。对本轮绑定 `git diff --numstat 85116cd… 1cdc6a1…` 同为 9 个新增文件、10639 行、0 删除，差分里没有其他路径。
- 表格九行的行数与四类计数按正文给的行首匹配规则重算，逐格相同；公开定理合计 154（102+52）相同。
- 文字预审替换处数：按文档块逐块比较证明分支头与 PR 头，`CarryNineBasics` 22、`CarryNineWitnesses` 18、`CarryNineBoundaryWitnesses` 5、`SameLevelNoCapBasics` 25、`SameLevelNoCapWitnesses` 40、`LivenessBasics` 13、`LivenessWitnesses` 38、`PenBasics` 41、`PenBasicsWitnesses` 44，另新增两块，正是 `rightWingExtendFull` 与 `fm32_witness_raw_full_pen_rewrites_at_right_wing` 的文档串，与正文一致。四个预审提交都在 `origin/wip/fm-pre-research-mirror` 上，所指路径存在。
- 证明分支头四个 SHA 与 `git ls-remote` 一致；四票都是 `Part of #2293`；冻结提交、反例先行与复核合稿的工位和模型与票上评论一致。
- 「读结论时要带上的限定」各条逐条核实属实（含 `standardUp8_with_up_entry_upgrades_under_default` 的 `carryClass … = some 1`、`three_pow_rows_le` 的三个前提、延迟 1 各条的全相邻成笔前提）。没有发现漏掉、会让结论被读大的限定。
- 正文「已做的检查」各条与我的复现一致（`--wfail` 构建、签名比对、公理、禁用词）；Lean 版本 `v4.36.0` 与 `lean-toolchain` 一致。

### 第 6 项：差分范围，通过

`git diff --name-status 85116cd… 1cdc6a1…` 只有九个 `A` 行，都在任务书列出的路径上，没有改已有文件。

### 第 7 项：与主干重复的陈述，通过

- `lean/Dup.lean`：加载基线上 `Chan`、`ChanTest`、`ChanDyn`、`ChanChallenge`、`ChanExplore` 全部 207 个模块和九个 PR 模块；把每条定理的类型做宇宙参数统一、展开可约常量、beta 化简，拿 PR 的 154 条去和主干 2666 条非私有定理做结构相等比较，命中 0。
- `lean/Shape.lean`：再放宽，只比结论形状（剥掉全部前置量词，所有自由变量换成同一占位常量），命中 0。自检 `ShapeSelf.lean` 把 PR 定理也放进表里，得到 156 次命中（154 次自身，外加 `sameLevel_shifted_depthShiftRank` 与 `_of_lt` 之间互相 2 次，两条都在本 PR 里），说明扫描器有效。
- 从四份起草报告的对照表查起：「部分已有」各行引到的主干声明我用 `#check` 看过（`t1_implies_t2`、`t2_implies_t1_of_bounded_depth`、`t1_iff_forall_t3_const`、`ChanTest.Fm2556NestedAndLimitsWitnesses.wit_geometric_t2_true_t1_false` 等），陈述都与本 PR 的定理不同。

### 请我裁定的三点

1. **`decompExistsSpec_all_rules` 与 `wit_carryNine_*` 两条见证：说清了。** 定理文档串写明「该规格本身较宽，零点无合法块尾时取空塔、存在合法块尾时取单行单块塔即可满足，并非有内容的完整分解存在性」，证明正是这两种构造；节标题写「由空塔或单块塔无条件满足」；PR 正文写明「不是有内容的存在性结论」。两条 `wit_carryNine_*` 的文档串开头都写「虽名含 `carryNine`，但……仅在类型上绑定 `carryDefault`，并非由九段规则机制导出」，`carryGeomClock`、`carryClockOne` 的文档串写明是手给的抽象时钟，`3 ^ k` 阈值由时钟手给；PR 正文的 `ChanTest/` 一条也写了读层器与时钟多为手给。没有哪一句会让人读成有内容的结论。名字的问题见观察 O4。
2. **`PenBasics` 第 7 项与 `fm32_witness_erasure_not_forced_by_validPenDecomp`：如实区分，笔数写对。** 延迟无界各条与两条强形式陈述的文档串只陈述 `fm32*` 读数在前缀上与整列上的取值，这些读数的定义体都是 `parsePens`、`penPivots` 的输出，没有一句把撤销说成声明式语义强制。见证的节标题「解析器清空笔表时声明式合法分解仍可保留前缀笔」和 PR 正文「撤销来自解析算法」都做了区分。笔数：前缀 `erasurePref25` 在六种规则、两种破平下都是两笔 `(1→10)`、`(10→19)`，已实算；`keep` 中心 `[1, 10, 19, 25]` 共三笔，文档串「前缀保留端点 `[1, 10, 19]` 构成的两笔再续一笔至中心 `25`」属实。辅助定义文档串可以更明确，见观察 O6。
3. **第 4、5 项逐句核：** 第 5 项无不符；第 4 项一处不符，即 B1。

### 观察（不影响结论）

- O1：任务书正文摘要占位符未渲染，见上文。
- O2：`oscZigzag` 入库值与冻结件在证明分量的项上不同，源码文本相同，数据分量相同；按证明无关，定义相等。差异大概来自模块体系下辅助证明常量的命名。
- O3：`ChanTest.LivenessWitnesses` 编译时，`simp` 自动生成三条公开的 `congr_simp` 引理：`Chan.Defs.Alt.Seg.ofBounds.congr_simp`、`Chan.Defs.Signal.Decomposition.mk.congr_simp`、`Chan.Defs.Signal.StageLedger.mk.congr_simp`。它们不是源码声明，见证代码与冻结件逐字相同，不算冻结清单以外的公开声明。
- O4：`wit_carryNine_perLayer_true_uniform_false` 与主干 `ChanTest.Fm2556NestedAndLimitsWitnesses.wit_geometric_t2_true_t1_false` 用的是同一个几何时钟构造，只把规则参数换成 `carryDefault`（只在类型上绑定）。陈述不同，不触发第 7 项；但名字容易让人以为与九段规则机制有关，后续可考虑改名。
- O5：PR 正文「提供方回报实际运行 `gemini-4-neon-high`」在本批四票的评论和预审、起草报告里没有找到记录，同样的说法见于上一批 #2635 的正文存档；#2670 的起草模型、四份文字预审的模型，在票评论和报告里也没有写明。查不到反证，不判阻断。
- O6：`fm32MergedPenAt` 等辅助定义的文档串写「合并 K 线历史上的第 `j` 笔」，定义体是 `(parsePens r h tie)[j]?`，文档串没有点明 `parsePens`。后续可补「`parsePens` 输出的」，使第 7 项的读数口径在 `PenBasics.lean` 内自足。
- O7：PR 正文 `CarryNineBasics.lean` 一条里的「同文件 `altNonJoined_separates_false_vs_true`」指上一句所引的 `ChanTest.CarryNineBoundaryWitnesses`，不是 `CarryNineBasics.lean`；按句序可读通，但有歧义。
- O8：`firstBreakOrExpand_*`、`three_rules_*` 等定理只对 `Type 0` 价格载体成立，文档串写了「`Type 0`」或签名写了 `{A : Type}`，正文限定一节未提；不会把结论读大，记此备查。

### 产物

本机报告目录 `/home/workspace/fm/tmp-work/w4/cex-out/r2682/`：`ci-job.log`、`build.log`、`cmp*.log`、`axioms.log`、`dup.log`、`shape*.log`、`num*.log`、`gap.log`、`lean/`（全部核验用 Lean 草稿）、`strip.py`、`gen_cmp.py`、`docview.py`、`setup.sh`、`frozen/`、`pbh/`、`head/`、`issues/`、`drafts/`。

