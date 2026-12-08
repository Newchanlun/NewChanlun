# #2634 级别塔求值器实现与证明报告

## 1. 基线与环境

- 仓库：`Newchanlun/NewChanlun`
- 分支：`lab/tower-eval`
- 基线 SHA（`origin/main`）：`6caac070e20f01f12bf5598a932620b05bf3ef01`
- 头 SHA（`lab/tower-eval`）：`ee89089a82226022757f8e15f5126d13a5cef687`
- 工具链：`Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- 工作环境：OrbStack Linux（`ubuntu`，arm64）`/var/tmp/fm-pre-2634-tower/repo`，独占依赖副本位于 `/var/tmp/fm-pre-2634-tower/repo/formal_math/.lake/packages`（自金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 复制，未改动金源与共享主检出 `/Users/silencehan/Projects/NewChanlun`）。

### 磁盘余量（`df -h`）

Mac 宿主关键分区：

- `/System/Volumes/Data`：总计 926Gi，已用 823Gi，可用 59Gi（94%）
- `/Volumes/AgentStorage`：总计 931Gi，已用 906Gi，可用 25Gi（98%）
- `/Users/silencehan/OrbStack`：总计 114Gi，已用 58Gi，可用 56Gi（51%）

OrbStack Linux（`ubuntu`）关键分区：

- `/`（`/dev/vdb1`）：总计 114G，已用 58G，可用 56G（51%）
- `/tmp`（`tmpfs`）：总计 13G，已用 0，可用 13G（0%）

## 2. 定义与终止性做法

所有定义均落在 `formal_lab/ChanLab/Proved/Tower/` 的 `@[expose] public section` 中，不含 `partial`、`unsafe`、`implemented_by`、`native_decide`、`sorry` 或自定义 `axiom`。

1. 单层走法 `ChanLab.Tower.walkRow`（`formal_lab/ChanLab/Proved/Tower/Evaluator.lean`）：
   - 签名：`walkRow {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) (past : List Nat) (i : Nat) : List Nat`。
   - 行为：计算 `winners r k xs past i`。当结果恰为单元素 `[j]` 时输出 `j :: walkRow r k xs (i :: past) j`，否则返回 `[]`。
   - 终止性：使用 `termination_by xs.length - i`。由主线 `winner_mem` 与 `mem_ends` 证得 `i < j ∧ j ≤ xs.length`，从而 `xs.length - j < xs.length - i` 严格下降。

2. 整座塔的切点 `ChanLab.Tower.canonicalCutsGo` 与 `ChanLab.Tower.canonicalCuts`（`formal_lab/ChanLab/Proved/Tower/Evaluator.lean`）：
   - `canonicalCutsGo` 按层深燃料 `fuel : Nat` 结构递归。燃料为 `0` 时停止返回 `[]`；燃料为 `fuel + 1` 时计算 `walkRow r k s.items [] 0`，若为空返回 `[]`，若为 `j :: js` 则将 `0 :: j :: js` 经 `s.raw[idx]?.getD 0` 映射回底层原始坐标行 `raw`，再调用 `s.ascend dir raw` 粗化出上一层阶段 `up`，输出 `raw :: canonicalCutsGo r dir (k + 1) up fuel`。
   - `canonicalCuts r dir base` 从 `Stage.bottom base`、层深 `0` 起算，取层深燃料为 `base.items.length`。
   - 燃料无关性：`canonicalCutsGo_fuel_indep` 证明，在 `DeterministicRule r`、`MinThree r` 与良构阶段 `Good n s` 下，只要 `s.items.length ≤ fuel1` 且 `s.items.length ≤ fuel2`，两份求值结果相等（每完成一层，由于每块至少跨 3 段，上层段数至多为本层段数的三分之一且严格小于本层段数）。

3. 阶段变换辅助定义（`formal_lab/ChanLab/Proved/Tower/Invariance.lean`）：
   - `mapStageEmb f s`：逐段应用 `Seg.mapEmb f`，保持原始坐标表 `s.raw` 不变。
   - `dualStage s`：逐段应用 `dualSeg`，保持原始坐标表 `s.raw` 不变。

## 3. 逐条定理结果表

共入库 34 条已证定理（主题 `Tower`，全部位于 `formal_lab/ChanLab/Proved/Tower/`，无未决项，无否证项）：

| 模块 | 定理名 | 类别 | 状态 | 约行数 | 轮次 | 公理依赖 |
| :--- | :--- | :--- | :--- | ---: | ---: | :--- |
| `Evaluator.lean` | `ChanLab.Tower.walkRow_walk` | 辅助引理 | 已证 | 25 | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Evaluator.lean` | `ChanLab.Tower.walkRow_eq_of_walk` | 辅助引理 | 已证 | 26 | 2 | `Quot.sound`, `propext` |
| `Evaluator.lean` | `ChanLab.Tower.canonicalCutsGo_construct` | 辅助引理 | 已证 | 51 | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Evaluator.lean` | `ChanLab.Tower.canonicalCutsGo_fuel_indep` | 燃料无关性 | 已证 | 30 | 1 | `Classical.choice`, `Quot.sound`, `propext` |
| `Evaluator.lean` | `ChanLab.Tower.canonicalCuts_exists_localCanonical` | 正确性核心 | 已证 | 15 | 1 | `Classical.choice`, `Quot.sound`, `propext` |
| `Evaluator.lean` | `ChanLab.Tower.localCanonical_cuts_eq_canonicalCuts` | 正确性推论 | 已证 | 7 | 1 | `Classical.choice`, `Quot.sound`, `propext` |
| `Evaluator.lean` | `ChanLab.Tower.localCanonical_carry_default_cuts_eq` | 规则实例（九段） | 已证 | 6 | 1 | `Classical.choice`, `Quot.sound`, `propext` |
| `Evaluator.lean` | `ChanLab.Tower.localCanonical_nocap_cuts_eq` | 规则实例（无上限 `Type 0`） | 已证 | 5 | 1 | `Classical.choice`, `Quot.sound`, `propext` |
| `Evaluator.lean` | `ChanLab.Tower.localCanonical_sameLevel_zero_cuts_eq` | 规则实例（0 级同级别） | 已证 | 8 | 1 | `Classical.choice`, `Quot.sound`, `propext` |
| `Invariance.lean` | `ChanLab.Tower.mapM_option_map` | 辅助引理 | 已证 | 12 | 2 | `Quot.sound`, `propext` |
| `Invariance.lean` | `ChanLab.Tower.walkRow_map_invariant` | 辅助引理 | 已证 | 37 | 2 | `Quot.sound`, `propext` |
| `Invariance.lean` | `ChanLab.Tower.ascend_mapStageEmb` | 辅助引理 | 已证 | 21 | 1 | `Quot.sound`, `propext` |
| `Invariance.lean` | `ChanLab.Tower.ascend_dualStage` | 辅助引理 | 已证 | 21 | 1 | `Quot.sound`, `propext` |
| `Invariance.lean` | `ChanLab.Tower.canonicalCutsGo_mapStageEmb` | 辅助引理 | 已证 | 24 | 1 | `Quot.sound`, `propext` |
| `Invariance.lean` | `ChanLab.Tower.canonicalCuts_mapEmb_of_rank` | 保序不变（最弱前提） | 已证 | 12 | 1 | `Classical.choice`, `Quot.sound`, `propext` |
| `Invariance.lean` | `ChanLab.Tower.canonicalCuts_mapEmb` | 保序不变（接口律版） | 已证 | 10 | 1 | `Classical.choice`, `Quot.sound`, `propext` |
| `Invariance.lean` | `ChanLab.Tower.canonicalCuts_carry_default_mapEmb` | 保序不变（九段） | 已证 | 5 | 1 | `Classical.choice`, `Quot.sound`, `propext` |
| `Invariance.lean` | `ChanLab.Tower.canonicalCuts_nocap_mapEmb` | 保序不变（无上限 `Type 0`） | 已证 | 4 | 1 | `Classical.choice`, `Quot.sound`, `propext` |
| `Invariance.lean` | `ChanLab.Tower.canonicalCuts_sameLevel_zero_mapEmb` | 保序不变（0 级同级别） | 已证 | 6 | 1 | `Classical.choice`, `Quot.sound`, `propext` |
| `Invariance.lean` | `ChanLab.Tower.canonicalCutsGo_dualStage` | 辅助引理 | 已证 | 24 | 1 | `Quot.sound`, `propext` |
| `Invariance.lean` | `ChanLab.Tower.canonicalCuts_dual_of_rank` | 镜像不变（最弱前提） | 已证 | 12 | 1 | `Classical.choice`, `Quot.sound`, `propext` |
| `Invariance.lean` | `ChanLab.Tower.canonicalCuts_dual` | 镜像不变（接口律版） | 已证 | 10 | 1 | `Classical.choice`, `Quot.sound`, `propext` |
| `Invariance.lean` | `ChanLab.Tower.canonicalCuts_carry_default_dual` | 镜像不变（九段） | 已证 | 5 | 1 | `Classical.choice`, `Quot.sound`, `propext` |
| `Invariance.lean` | `ChanLab.Tower.canonicalCuts_nocap_dual` | 镜像不变（无上限 `Type 0`） | 已证 | 4 | 1 | `Classical.choice`, `Quot.sound`, `propext` |
| `Invariance.lean` | `ChanLab.Tower.canonicalCuts_sameLevel_zero_dual` | 镜像不变（0 级同级别） | 已证 | 6 | 1 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cases.lean` | `ChanLab.Tower.case_short2_carry` | 判例（短折线） | 已证 | 3 | 1 | `Quot.sound`, `propext` |
| `Cases.lean` | `ChanLab.Tower.case_short2_same0` | 判例（短折线） | 已证 | 4 | 1 | `Quot.sound`, `propext` |
| `Cases.lean` | `ChanLab.Tower.case_osc8_carry` | 判例（#2318 八段） | 已证 | 3 | 1 | `Quot.sound`, `propext` |
| `Cases.lean` | `ChanLab.Tower.case_osc8_nocap` | 判例（#2318 八段） | 已证 | 3 | 1 | `Quot.sound`, `propext` |
| `Cases.lean` | `ChanLab.Tower.case_osc8_same0` | 判例（#2318 八段） | 已证 | 4 | 1 | `Quot.sound`, `propext` |
| `Cases.lean` | `ChanLab.Tower.case_witness2476_carry` | 判例（#2476 九段） | 已证 | 4 | 1 | `Quot.sound`, `propext` |
| `Cases.lean` | `ChanLab.Tower.case_witness2476_nocap` | 判例（#2476 九段） | 已证 | 3 | 1 | `Quot.sound`, `propext` |
| `Cases.lean` | `ChanLab.Tower.case_witness2476_same0` | 判例（#2476 九段） | 已证 | 4 | 1 | `Quot.sound`, `propext` |
| `Cases.lean` | `ChanLab.Tower.case_twoLevel_carry` | 判例（两层塔） | 已证 | 4 | 1 | `Quot.sound`, `propext` |

### 保序与镜像不变性的最弱前提说明

`canonicalCuts` 在严格保序嵌入 `f : OrderEmb A B` 下的不变性仅依赖单条规则前提：`∀ k xs past i j, r.rank k (xs.map (Seg.mapEmb f)) past i j = r.rank k xs past i j`（见 `canonicalCuts_mapEmb_of_rank`），不需要 `DeterministicRule`、`MinThree`、`confirmed` 不变性或前缀稳定性。镜像不变性同理，仅依赖 `r.rank` 在 `xs.map dualSeg` 下不变（见 `canonicalCuts_dual_of_rank`）。主线 `InterfaceLaws.lean` 已对三条现行规则全部证出 `InterfaceLaws`，从而直接导出 `canonicalCuts_mapEmb` 与 `canonicalCuts_dual` 及其全部三条规则的实例推论。

## 4. 判例与 #2318、#2476 读数核对

9 条具体输入判例全部由 `decide +kernel` 在默认心跳预算内通过：

1. 短折线 `[0, 1, 0]`（2 段）：在默认九段规则和 0 级同级别规则下均得 `[]`，无一级块。
2. #2318 八段来回 `[0, 1, 0, 1, 0, 1, 0, 1, 0]`：
   - `carryNineRule CarryNineParams.default`：`[]`（零块，留 8 段尾部）。核对 #2318 结论评论问题 4 表中 `CARRY` 的「零块 |尾8」，完全一致。
   - `noCapRule`：`[]`（零块，留 8 段尾部）。核对 #2318 结论评论中 `NOCAP` 的「零块 |尾8」，完全一致。
   - `sameLevelRule 0 (carryNineRule CarryNineParams.default)`：`[[0, 3, 6]]`（切 3+3，留 2 段尾部）。核对 #2318 结论评论中 `SAME` 的「3+3|尾2」，完全一致。
3. #2476 九段同核见证 `[0, 2, 0, 2, 0, 3, 2, 3, 0, 1]`：
   - `carryNineRule CarryNineParams.default`：`[[0, 9]]`。九段同核且三组凸包有公共交，满足现行九段进位，记成上层 1 段 `[0, 9]`，与 #2476 结论中「现行的塔把九段升级块记成上一层的一个段，上一层没有中枢」完全一致。
   - `noCapRule`：`[]`。九段均触原核 `[0, 2]` 且无脱核闭合事件，故为空塔。
   - `sameLevelRule 0 (carryNineRule CarryNineParams.default)`：`[[0, 3, 6]]`。前两组 `[0, 3)`、`[3, 6)` 各自成核，第三组 `[6, 9)` 对应 `[2, 3]`、`[0, 3]`、`[0, 1]` 无三段公共交而不成核，与 #2318 及 #2476 中「只用四个价位的最小见证，第一二组各自成核、第三组不成核」完全一致。
4. 两层规范塔示例 `[2, 4, 3, 6, 5, 6, 3, 4, 3, 10, 9, 10, 7, 8]`（13 段）：
   - `carryNineRule CarryNineParams.default`：`[[0, 3, 6, 9, 12], [0, 9]]`。第 1 层切出 4 个三段脱核块（范围依次为 `[2, 6]`、`[3, 6]`、`[3, 10]`、`[7, 10]`），前 3 块在上层成核 `[3, 6]` 并被第 4 块 `[7, 10]` 脱核截断，形成第 2 层切点 `[0, 9]`。

## 5. `zigzag` 空间 3 到 9 段塔层数分布与耗时

使用原生编译后的单进程求值器（直接调用 `ChanLabTools.TowerEval.censusLength`，复用 `SmallModel.visitZigzag` 枚举稠密序型，不入库）在 OrbStack Linux（arm64）单核单进程跑完 3 至 9 段全部 2,269,374 个序型，三条现行规则（`carry = carryNineRule CarryNineParams.default`、`nocap = noCapRule`、`same0 = sameLevelRule 0 (carryNineRule CarryNineParams.default)`）均未出现 2 层及以上的塔，精确读数如下：

| 段数 | 序型总数 | 规则 | 0 层 | 1 层 | 2 层 | 3+ 层 | 单进程耗时 (ms) |
| ---: | ---: | :--- | ---: | ---: | ---: | ---: | ---: |
| 3 | 22 | `carry` | 22 | 0 | 0 | 0 | 0 |
| 3 | 22 | `nocap` | 22 | 0 | 0 | 0 | 0 |
| 3 | 22 | `same0` | 2 | 20 | 0 | 0 | 1 |
| 4 | 102 | `carry` | 96 | 6 | 0 | 0 | 0 |
| 4 | 102 | `nocap` | 102 | 0 | 0 | 0 | 1 |
| 4 | 102 | `same0` | 6 | 96 | 0 | 0 | 0 |
| 5 | 562 | `carry` | 466 | 96 | 0 | 0 | 10 |
| 5 | 562 | `nocap` | 486 | 76 | 0 | 0 | 5 |
| 5 | 562 | `same0` | 46 | 516 | 0 | 0 | 1 |
| 6 | 3,618 | `carry` | 2,742 | 876 | 0 | 0 | 111 |
| 6 | 3,618 | `nocap` | 2,910 | 708 | 0 | 0 | 51 |
| 6 | 3,618 | `same0` | 302 | 3,316 | 0 | 0 | 9 |
| 7 | 26,586 | `carry` | 17,752 | 8,834 | 0 | 0 | 1,574 |
| 7 | 26,586 | `nocap` | 19,000 | 7,586 | 0 | 0 | 618 |
| 7 | 26,586 | `same0` | 2,426 | 24,160 | 0 | 0 | 72 |
| 8 | 219,798 | `carry` | 132,690 | 87,108 | 0 | 0 | 22,576 |
| 8 | 219,798 | `nocap` | 143,894 | 75,904 | 0 | 0 | 7,301 |
| 8 | 219,798 | `same0` | 20,970 | 198,828 | 0 | 0 | 610 |
| 9 | 2,018,686 | `carry` | 114,706 | 1,903,980 | 0 | 0 | 577,984 |
| 9 | 2,018,686 | `nocap` | 1,186,494 | 832,192 | 0 | 0 | 84,330 |
| 9 | 2,018,686 | `same0` | 201,186 | 1,817,500 | 0 | 0 | 6,630 |

3 至 9 段合计（2,269,374 个序型）：

| 规则 | 0 层合计 | 1 层合计 | 2 层合计 | 单进程总耗时 |
| :--- | ---: | ---: | ---: | ---: |
| `carry` | 268,474 | 2,000,900 | 0 | 602,255 ms（602.26 s） |
| `nocap` | 1,352,908 | 916,466 | 0 | 92,306 ms（92.31 s） |
| `same0` | 224,938 | 2,044,436 | 0 | 7,323 ms（7.32 s） |
| 三规则总计 | 1,846,320 | 4,961,802 | 0 | 701,884 ms（11 分 42 秒） |

对比 Lean 解释器实测（3 至 7 段合计 30,890 个序型）：`len=7` 在解释器中耗时 `carry` 18,044 ms、`nocap` 4,958 ms、`same0` 890 ms，原生编译二进制分别快约 11.5 倍、8.0 倍与 12.4 倍。

## 6. 不可证报告

无未决项。任务书列出的核心正确性定理、燃料无关性、三条规则实例、保序不变性（含三条规则）、镜像不变性（含三条规则）及 9 条内核判例均已证出并通过 `lab.py admit --check`。

## 7. 自查命令与退出码

| 项 | 命令 | 退出码 | 关键输出 |
| :--- | :--- | ---: | :--- |
| 研究库入库 | `source scripts/fm_env.sh && LEAN_NUM_THREADS=4 python3 -I formal_lab/tools/lab.py admit` | 0 | `LAB GREEN OK 176` |
| 入库复核 | `source scripts/fm_env.sh && LEAN_NUM_THREADS=4 python3 -I formal_lab/tools/lab.py admit --check` | 0 | `LAB GREEN OK 176` |
| 台账零改旧行核对 | `git --no-pager diff --numstat formal_lab/ledger.jsonl` | 0 | `34 0 formal_lab/ledger.jsonl`（旧 142 行零改动） |
| 研究库夹具自测 | `source scripts/fm_env.sh && LEAN_NUM_THREADS=4 python3 -I formal_lab/tools/lab.py selftest` | 0 | `LAB SELFTEST GREEN 29/29` |
| 主线零重编检查 | `cd formal_math && LEAN_NUM_THREADS=4 lake build --wfail` | 0 | `Replayed Chan.Smoke`，`Build completed successfully (3952 jobs).`，无重编 |
| 静态预检 | `python3 -I formal_math/verification/precheck/precheck.py "$PWD" 6caac070e20f01f12bf5598a932620b05bf3ef01 ee89089a82226022757f8e15f5126d13a5cef687 lab/tower-eval` | 0 | `PRECHECK GREEN OK ee89089a82226022757f8e15f5126d13a5cef687 role=-` |
| 推送远端分支 | `git push -u origin lab/tower-eval` | 0 | `lab/tower-eval -> lab/tower-eval`（头 `ee89089a82226022757f8e15f5126d13a5cef687`） |

## 8. 观察

1. `walkRow` 使用 `termination_by xs.length - i`（良基递归）在 Lean 4.36.0 内核下可直接被 `decide +kernel` 归约，9 条判例（含 13 段两层规范塔）均在默认心跳下通过，无需额外编写结构递归桥接版本。
2. `formal_lab/ChanLabTools/TowerEval.lean` 为 `module` 库文件。Lean 4.36 的 `module` 机制下直接 `lake env lean --run` 该库文件会因元编程 IR 检查报 `IR of declaration 'Chan.Defs.Level.CarryNineParams.default' not available`，因此对外提供 `formatTower`、`printTower`、`evalPrices`、`censusLength` 与 `runMain`，经交互 `#eval` 或非 `module` 入口（如 `lake env lean --stdin` 导入 `ChanLabTools.TowerEval`）均可直接调用。
3. 3 至 9 段全部 2,269,374 个 `zigzag` 序型中，三条现行规则的 2 层塔数均为 0：
   - `same0` 在 `k = 1` 时恒返回 `none`，层数上界为 1；
   - `carry` 与 `nocap` 要求第 1 层至少产生 3 个完成块且第 2 层满足闭合条件（例如 `carry` 需 3 个完成块成核后再由第 4 块脱核，至少需要 13 段；见 `case_twoLevel_carry`），在 9 段内第 1 层至多 2 个脱核完成块（或 1 个九段进位块），不可能出现第 2 层。
   - 9 段时 `carry` 的 1 层占比由 8 段的 39.6% 跃升至 94.3%（1,903,980 / 2,018,686），源于九段进位集中生效。这对下一步出题对象模型有直接含义：在 3 至 9 段全枚举空间里只能挖到 0 层与 1 层（一级切点、块数、九段进位与尾部）规律；若要挖掘上层（2 层）成核规律，须抽样或构造长度不少于 13 段的折线，或配合 `sameLevelRule 1`（10 段起可出现 2 层）。
4. 耗时特征：`carry` 在 9 段全量 202 万序型上单进程需 578 秒（单条约 286 微秒），约为 `nocap` 的 6.9 倍、`same0` 的 87 倍，主要开销在 `carryScore` 对更早升级的 `List.range j` 二次扫描与 `earlyTimingPullback`。在出题工具里对 8 段以下（22 万条，22.6 秒）可直接全量原生扫，9 段以上建议做按需抽样、多核分片或基于已证等价的增量缓存。
