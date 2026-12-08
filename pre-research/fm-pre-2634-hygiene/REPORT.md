# #2634 研究库工具两处卫生修复报告

## 基本信息

- 仓库：`Newchanlun/NewChanlun`
- 分支：`infra/fm-lab-hygiene`（已推送至 `origin`，未开 PR）
- 基线 SHA（`origin/main`）：`9f439a13bfca355ea1bd48776ad2aab3b60550f5`
- 头提交 SHA：`2bdd00ca778a1e72f6830d267c550d9fefe8ea33`
- `git patch-id --stable`：`5b42affb9ce434f5e4b59e5af03455456f5ec6c1`
- 变更范围：仅修改 `formal_lab/tools/`、`formal_lab/README.md` 与 `formal_lab/ledger.jsonl`（其中台账仅现算字段变化），未改动 `formal_lab/ChanLab/`、`formal_math/`、`.github/`、`scripts/`。

### 开工前磁盘空间（`df -h`）

macOS 宿主：

- `/` 及 `/System/Volumes/Data`：总容量 926Gi，可用 59Gi（已用 94%）
- `/Volumes/AgentStorage`：总容量 931Gi，可用 26Gi（已用 98%）
- `/Users/silencehan/OrbStack`：总容量 114Gi，可用 56Gi（已用 51%）

OrbStack Linux：

- `/`（`/dev/vdb1`）：总容量 114G，可用 56G（已用 51%）
- `/tmp`（tmpfs）：总容量 13G，可用 13G

---

## 缺陷一：恒真文字被配成等价式

### 根因与前一版 `always.json` 核查

实测修复前对 `--len 3..8` 对象的挖掘结果发现：

1. 前一版 `always.json` 实际上**并未漏掉**那 10 个恒真文字（`!GapUp1+0..3`、`!GapDown1+0..3`、`!SeparatedUp+0`、`!SeparatedDown+0`），它们已全部列在 `always.json` 中。
2. 导致这 10 个文字仍被配成 9 条等价式的真正原因是 `formal_lab/tools/sm_mine.py` 的两处缺口：
   - `Reduction.equivalences` 直接遍历 `self.mine.names` 全部 156 个文字，没有剔除常值文字。10 个恒真文字在共同适用对象上两两互相无反例地成立且支持不少于 `--min-support`、覆盖多于 2 种段数，因此被聚成一个 10 成员等价类（代表 `!SeparatedDown+0`），生成 9 条恒真等价式进入 `classes.json` 与 `basis.jsonl`。
   - `Mining.qualify` 计算常值文字时未检验 `--min-support` 与覆盖至少两种段数，且枚举前件 `p` 时未排除常值文字（仅排除了常值文字作后件）。

### 修复做法

修改 `formal_lab/tools/sm_mine.py`：

1. 在 `Mining` 中新增 `constants(min_support)`，在求等价类与挖规则前统一求出全部合格常值文字：对每个文字调用 `evaluate((), y)`，要求无反例且总支持不少于 `min_support`、覆盖至少 2 种段数；恒真者入 `always_true` 并按原格式写入 `always.json`，其否定 `y ^ 1` 入 `always_false`（不重复列入 `always.json`）。
2. `Mining.qualify` 只在非恒常文字集合 `active` 上枚举前件和后件，同时保留适用域无反例的低频恒真文字防误判为非平凡后件。
3. `Reduction` 新增 `_load_constants(min_support)` 与 `_clean_rule(key, min_support)`：
   - `equivalences` 跳过全部常值文字，常值文字不参加等价类。
   - `reduce` 清洗 `qualified` 与输入 `rows`：常值文字不作等价成员与规则后件；前件若含恒假文字则整条规则空真并丢弃；前件若含恒真文字则删去恒真文字后重新度量，仅删后非空、无反例且满足 `min_support` 与双长度门槛时保留。
   - `register` 同步跳过包含常值文字的平移或对偶实例。

### 自测补充

在 `formal_lab/tools/sm.py` 新增 `constant_literals_selftest` 并并入 `mine_selftest`（由 `sm.py selftest` 执行）：

- 手造包含两个恒真文字（`T1`、`T2`）和一个恒假文字（`F1`，其否定 `!F1` 恒真）的对象表，核对：
  1. 仅 `T1`、`T2`、`!F1` 不重复列入 `always`；
  2. `T1`、`!T1`、`T2`、`!T2`、`F1`、`!F1` 均不出现在 `classes` 与 `basis` 中；
  3. 非平凡蕴含（`A -> B` 规范形）正常保留；
  4. 直接向 `Reduction.reduce` 注入含恒假前件（`(F1,) -> B`、`(F1, C) -> B`）与含恒真前件（`(T2, C) -> B`、`(T1, A) -> B`）的规则时，恒假前件规则被丢弃，恒真前件删去后重判（`C -> B` 有反例被丢弃，`A -> B` 保留）。
- 在真实 `3..5` 挖掘自测后，额外核对 `always.json` 中的恒真文字及其否定均未出现在 `classes.json` 与 `basis.jsonl`。

### `--len 3..8` 重跑读数与上一版对照

默认参数运行 `python3 -I formal_lab/tools/sm.py mine --len 3..8`：

| 指标 | 上一版 | 修复后 | 变化 |
| :--- | ---: | ---: | ---: |
| 基总条数（`basis`） | 87 | 78 | -9 |
| 等价式（`equivalence`） | 36 | 27 | -9 |
| 单前件蕴含（`implication_1`） | 24 | 24 | 0 |
| 双前件蕴含（`implication_2`） | 27 | 27 | 0 |
| 等价类数（`equivalence_classes`） | 33 | 32 | -1 |
| 恒真属性（`always.json`） | 10 | 10 | 0（逐字节一致） |

- 多出条目：0 条。
- 保留的 78 条规则核心字段（前件、结论、类型、支持数、合并数、偏移标记、背书、窗口、Lean 陈述）与上一版 0 差异。
- 少掉的 9 条等价式（均为 `!SeparatedDown+0` 所在恒真等价类产出的平凡等价式）：
  1. `sm_iff_nSeparatedDown_p0_to_nGapDown1_p0`
  2. `sm_iff_nSeparatedDown_p0_to_nGapDown1_p1`
  3. `sm_iff_nSeparatedDown_p0_to_nGapDown1_p2`
  4. `sm_iff_nSeparatedDown_p0_to_nGapDown1_p3`
  5. `sm_iff_nSeparatedDown_p0_to_nGapUp1_p0`
  6. `sm_iff_nSeparatedDown_p0_to_nGapUp1_p1`
  7. `sm_iff_nSeparatedDown_p0_to_nGapUp1_p2`
  8. `sm_iff_nSeparatedDown_p0_to_nGapUp1_p3`
  9. `sm_iff_nSeparatedDown_p0_to_nSeparatedUp_p0`
- 同步从 `classes.json` 移除的 1 个等价类：代表 `!SeparatedDown+0`（含 `!SeparatedDown+0`、`!SeparatedUp+0`、`!GapDown1+0..3`、`!GapUp1+0..3` 共 10 个恒真文字）。

---

## 缺陷二：台账引用分类把编译器生成的辅助常量算成局部定义

### 编译器辅助常量判定办法与展开做法

修改 `formal_lab/tools/Audit.lean`：

1. 在 `main` 的 `environment` 模式中调用 `Lean.enableInitializersExecution`，并将 `Lean.importModules` 改为传入 `(loadExts := true)`，确保 `.olean` 中的 `Match.Extension` 与 `matcherLikeExt` 等持久化环境扩展被加载，从而可从 Lean 环境元数据准确识别匹配器。
2. 新增 `isCompilerAux (env : Environment) (n : Name) : MetaM Bool`，按以下顺序判定：
   - 第一判据（环境匹配器信息）：若 `Meta.isMatcherCore env n || Meta.isMatcherLikeCore env n` 为真，直接判定为编译器辅助常量（不依赖名称后缀）。
   - 保护手写与结构投影：若 `env.isProjectionFn n || (env.getAuxParentProjectionInfo? n).isSome` 或 `(← findDeclarationRangesCore? n).isSome`，判定为非辅助常量（保证所有作者手写的公开或 `private` 局部定义、归纳类型、结构体、投影及 `deriving` 实例都不会被误判）。
   - 第二判据（无源码声明范围的内部辅助声明）：上述保护均未命中时，检查 `(privateToUserName n).isInternalDetail`。先经 `privateToUserName` 剥离 `_private.<Mod>.0.` 前缀防止误伤普通私有声明，再由 `Name.isInternalDetail` 识别 `_proof_*`、`_sparseCasesOn_*`、`_auxLemma*`、`.proof_*`、`match_*` 等编译器生成的内部辅助常量。
3. 新增 `collectRefs`，维护 `visited : NameSet` 防循环：
   - 命中 `statement-lock.json` 的常量记入 `refs_locked` 且不展开；
   - 研究库或 `Chan`/`ChanDyn` 中的常量若命中 `isCompilerAux` 且 `(env.find? n).bind (·.value? true)` 存在定义值 `val`，不把 `n` 本身计入任何类别，而是将 `val.getUsedConstants` 压入待处理栈递归分类；
   - 其余常量按原规则归入 `refs_local` 或 `refs_unlocked`。

### 自测补充

在 `formal_lab/tools/selftest/` 新增两个夹具并在 `formal_lab/tools/lab.py` 的 `selftest` 末尾（原 29 项之后）追加两项测试：

- `match_pure.lean.txt`（第 30 项 `refs/match_pure`）：陈述只用双判别式 `match xs[0]?, xs[1]?` 拆开受锁声明 `Chan.Defs.Alt.Seg`，核对 `pure == True`、`refs_local == []`、`refs_unlocked == []` 且 `Chan.Defs.Alt.Seg` 在 `refs_locked` 中。
- `local_impure.lean.txt`（第 31 项 `refs/local_impure`）：陈述既用 `match` 又调用研究库作者手写函数 `ChanLab.Selftest.localIdentity`，核对 `pure == False` 且 `refs_local == ["ChanLab.Selftest.localIdentity"]`。

### 台账重算读数与手填字段核对

运行 `python3 -I formal_lab/tools/lab.py admit` 重算全部 142 行后，由独立脚本逐行逐字节核对修复前后 `formal_lab/ledger.jsonl`：

- 总行数：修复前 142 行，修复后 142 行。
- 手填字段（`name`、`topic`、`source`、`search_bound`、`note`）逐字节差异：**0**（142 行共 710 个手填字段全部逐字节一致）。
- 现算字段变化汇总：共 73 行有现算字段变化（`refs_local` 变化 73 行、`pure` 变化 70 行、`base_commit` 变化 3 行，`refs_locked`、`refs_unlocked`、`statement_hash`、`axioms`、`kind`、`module`、`stale` 均 0 变化）。
- `pure` 为真的行数：
  - 修复前：**18 / 142**（`Mined2634` 3/73、`Seed` 2/2、`Units2493` 13/67）
  - 修复后：**88 / 142**（`Mined2634` **73/73**、`Seed` 2/2、`Units2493` 13/67），净增 70 行。
- 修复后 `refs_local` 残留的编译器辅助常量数：**0**。

#### 修复后 `refs_local` 仍不为空的全部 54 行及原因

以下 54 行全部属于 `Units2493` 主题（模块 `ChanLab.Proved.Units2493.Interface`），原因均为这些定理陈述本身直接引用了研究库作者手写的局部定义（如 `UnitKind`、`UnitEdge`、`UnitRule`、`DeterministicUnits`、`UnitChain`、`WalkUnit`、`coarsenUnit`、`noSeedInside`、`hasSeedInside`、`firstBreakLeave?`、`firstOnlineBreakLeave?`、`breaksWithLeaveConn`、`ascendUnits`、`realizeUnits`、`LocalCanonicalDecompD1/D2` 等，共计 51 个作者手写局部定义，其中 3 行还同时引用主线未受锁声明 `Chan.Proofs.CanonicalTower.Good`）：

1. `ChanExplore.Units2493.UnitFit.anch`：`ChanExplore.Units2493.UnitChain`、`ChanExplore.Units2493.UnitChain.anchoredZero`、`ChanExplore.Units2493.UnitFit`
2. `ChanExplore.Units2493.UnitFit.nest`：`ChanExplore.Units2493.UnitChain`、`ChanExplore.Units2493.UnitChain.marks`、`ChanExplore.Units2493.UnitFit`
3. `ChanExplore.Units2493.ascendUnits_info`：`ChanExplore.Units2493.UnitKind`、`ChanExplore.Units2493.ascendUnits`
4. `ChanExplore.Units2493.breaksWithLeaveConn_dual`：`ChanExplore.Units2493.breaksWithLeaveConn`
5. `ChanExplore.Units2493.breaksWithLeaveConn_mapEmb`：`ChanExplore.Units2493.breaksWithLeaveConn`
6. `ChanExplore.Units2493.breaksWithLeaveConn_prefix`：`ChanExplore.Units2493.breaksWithLeaveConn`
7. `ChanExplore.Units2493.coarsenUnit_singleton`：`ChanExplore.Units2493.UnitKind`、`ChanExplore.Units2493.coarsenUnit`
8. `ChanExplore.Units2493.d1_localCanonical_exists_unique`：`ChanExplore.Units2493.DeterministicUnitRule`、`ChanExplore.Units2493.LocalCanonicalDecompD1`、`ChanExplore.Units2493.UnitMinBounds`、`ChanExplore.Units2493.UnitRule`
9. `ChanExplore.Units2493.d2_localCanonical_exists_unique`：`ChanExplore.Units2493.DeterministicUnitRule`、`ChanExplore.Units2493.HasCenterIfNonEmpty`、`ChanExplore.Units2493.LocalCanonicalDecompD2`、`ChanExplore.Units2493.UnitMinBounds` 等 5 项
10. `ChanExplore.Units2493.det_at_unit`：`ChanExplore.Units2493.UnitEdge`、`ChanExplore.Units2493.UnitKind`、`ChanExplore.Units2493.UnitRule`、`ChanExplore.Units2493.UnitRule.ends` 等 5 项
11. `ChanExplore.Units2493.det_of_unique_rank`：`ChanExplore.Units2493.UnitEdge`、`ChanExplore.Units2493.UnitKind`、`ChanExplore.Units2493.UnitRule`、`ChanExplore.Units2493.UnitRule.ends` 等 6 项
12. `ChanExplore.Units2493.deterministicUnits_of_walk`：`ChanExplore.Units2493.DeterministicUnits`、`ChanExplore.Units2493.UnitEdge`、`ChanExplore.Units2493.UnitRule`、`ChanExplore.Units2493.WalkUnit` 等 6 项
13. `ChanExplore.Units2493.edgesOfMarksKinds_of_walk`：`ChanExplore.Units2493.UnitEdge`、`ChanExplore.Units2493.UnitRule`、`ChanExplore.Units2493.WalkUnit`、`ChanExplore.Units2493.edgesOfMarksKinds` 等 6 项
14. `ChanExplore.Units2493.ends_unit_nodup_key`：`ChanExplore.Units2493.UnitEdge`、`ChanExplore.Units2493.UnitKind`、`ChanExplore.Units2493.UnitRule`、`ChanExplore.Units2493.UnitRule.ends`
15. `ChanExplore.Units2493.execWalkUnit_of_walkUnit`：`ChanExplore.Units2493.UnitEdge`、`ChanExplore.Units2493.UnitRule`、`ChanExplore.Units2493.WalkUnit`、`ChanExplore.Units2493.execWalkUnit`
16. `ChanExplore.Units2493.firstBreakLeave?_bounds`：`ChanExplore.Units2493.firstBreakLeave?`
17. `ChanExplore.Units2493.firstBreakLeave?_dual`：`ChanExplore.Units2493.firstBreakLeave?`
18. `ChanExplore.Units2493.firstBreakLeave?_mapEmb`：`ChanExplore.Units2493.firstBreakLeave?`
19. `ChanExplore.Units2493.firstOnlineBreakLeave?_bounds`：`ChanExplore.Units2493.firstOnlineBreakLeave?`
20. `ChanExplore.Units2493.firstOnlineBreakLeave?_dual`：`ChanExplore.Units2493.firstOnlineBreakLeave?`
21. `ChanExplore.Units2493.firstOnlineBreakLeave?_mapEmb`：`ChanExplore.Units2493.firstOnlineBreakLeave?`
22. `ChanExplore.Units2493.firstOnlineBreakLeave?_prefix`：`ChanExplore.Units2493.firstOnlineBreakLeave?`
23. `ChanExplore.Units2493.hasSeedInside_of_start`：`ChanExplore.Units2493.hasSeedInside`
24. `ChanExplore.Units2493.initial_nonempty_unit`：`ChanExplore.Units2493.DeterministicUnits`、`ChanExplore.Units2493.UnitEdge`、`ChanExplore.Units2493.UnitKind`、`ChanExplore.Units2493.UnitRule` 等 6 项
25. `ChanExplore.Units2493.lift_unit_row`：`ChanExplore.Units2493.UnitChain`、`ChanExplore.Units2493.UnitChain.anchoredZero`、`ChanExplore.Units2493.UnitChain.kinds`、`ChanExplore.Units2493.UnitChain.marks` 等 11 项（另引用主线未受锁声明 `Chan.Proofs.CanonicalTower.Good`）
26. `ChanExplore.Units2493.mem_ends_unit`：`ChanExplore.Units2493.UnitEdge`、`ChanExplore.Units2493.UnitKind`、`ChanExplore.Units2493.UnitRule`、`ChanExplore.Units2493.UnitRule.ends` 等 5 项
27. `ChanExplore.Units2493.nestedUnitCuts_eq_of_rows`：`ChanExplore.Units2493.NestedUnitCuts`、`ChanExplore.Units2493.NestedUnitCuts.rows`、`ChanExplore.Units2493.UnitChain`、`ChanExplore.Units2493.UnitChain.kinds` 等 6 项
28. `ChanExplore.Units2493.noSeedInside_of_firstSeedFrom`：`ChanExplore.Units2493.noSeedInside`
29. `ChanExplore.Units2493.noSeedInside_of_len_lt3`：`ChanExplore.Units2493.noSeedInside`
30. `ChanExplore.Units2493.noSeedInside_of_three_false`：`ChanExplore.Units2493.noSeedInside`
31. `ChanExplore.Units2493.pref_info_unit`：`ChanExplore.Units2493.UnitEdge`、`ChanExplore.Units2493.UnitKind`、`ChanExplore.Units2493.UnitRule`、`ChanExplore.Units2493.UnitRule.ends` 等 6 项
32. `ChanExplore.Units2493.preferred_of_unique_rank`：`ChanExplore.Units2493.UnitEdge`、`ChanExplore.Units2493.UnitKind`、`ChanExplore.Units2493.UnitRule`、`ChanExplore.Units2493.UnitRule.preferred` 等 5 项
33. `ChanExplore.Units2493.rank_valid_unit`：`ChanExplore.Units2493.DeterministicUnits`、`ChanExplore.Units2493.UnitEdge`、`ChanExplore.Units2493.UnitEdge.kind`、`ChanExplore.Units2493.UnitEdge.start` 等 9 项
34. `ChanExplore.Units2493.ranked_mem_unit`：`ChanExplore.Units2493.UnitEdge`、`ChanExplore.Units2493.UnitKind`、`ChanExplore.Units2493.UnitRule`、`ChanExplore.Units2493.UnitRule.ends` 等 5 项
35. `ChanExplore.Units2493.runD1_unique`：`ChanExplore.Units2493.RunD1`、`ChanExplore.Units2493.UnitKind`、`ChanExplore.Units2493.UnitRule`
36. `ChanExplore.Units2493.runD2_unique`：`ChanExplore.Units2493.RunD2`、`ChanExplore.Units2493.UnitKind`、`ChanExplore.Units2493.UnitRule`
37. `ChanExplore.Units2493.sameUnits_of_localCanonicalD1`：`ChanExplore.Units2493.IsLocalCanonicalD1`、`ChanExplore.Units2493.UnitLevelTower`、`ChanExplore.Units2493.UnitLevelTower.sameUnits`、`ChanExplore.Units2493.UnitRule`
38. `ChanExplore.Units2493.sameUnits_of_localCanonicalD2`：`ChanExplore.Units2493.IsLocalCanonicalD2`、`ChanExplore.Units2493.UnitLevelTower`、`ChanExplore.Units2493.UnitLevelTower.sameUnits`、`ChanExplore.Units2493.UnitRule`
39. `ChanExplore.Units2493.unique_local_unit_row`：`ChanExplore.Units2493.DeterministicUnits`、`ChanExplore.Units2493.UnitKind`、`ChanExplore.Units2493.UnitRule`
40. `ChanExplore.Units2493.unitChain_eq_of_fields`：`ChanExplore.Units2493.UnitChain`、`ChanExplore.Units2493.UnitChain.kinds`、`ChanExplore.Units2493.UnitChain.marks`、`ChanExplore.Units2493.UnitKind`
41. `ChanExplore.Units2493.unitInterfaceLaws_of_clauses`：`ChanExplore.Units2493.ULawContracts`、`ChanExplore.Units2493.ULawKindValid`、`ChanExplore.Units2493.ULawMirrorInvariant`、`ChanExplore.Units2493.ULawOrderInvariant` 等 7 项
42. `ChanExplore.Units2493.unitMinBounds_of_kindValid`：`ChanExplore.Units2493.ULawKindValid`、`ChanExplore.Units2493.UnitMinBounds`、`ChanExplore.Units2493.UnitRule`
43. `ChanExplore.Units2493.unitTower_eq_of_sameUnits`：`ChanExplore.Units2493.UnitLevelTower`、`ChanExplore.Units2493.UnitLevelTower.sameUnits`、`ChanExplore.Units2493.UnitRule`
44. `ChanExplore.Units2493.walkUnit_exists`：`ChanExplore.Units2493.DeterministicUnitRule`、`ChanExplore.Units2493.UnitEdge`、`ChanExplore.Units2493.UnitRule`、`ChanExplore.Units2493.WalkUnit`
45. `ChanExplore.Units2493.walkUnit_geometry`：`ChanExplore.Units2493.UnitEdge`、`ChanExplore.Units2493.UnitKind`、`ChanExplore.Units2493.UnitRule`、`ChanExplore.Units2493.WalkUnit` 等 7 项
46. `ChanExplore.Units2493.walkUnit_of_execWalkUnit`：`ChanExplore.Units2493.UnitEdge`、`ChanExplore.Units2493.UnitRule`、`ChanExplore.Units2493.WalkUnit`、`ChanExplore.Units2493.execWalkUnit`
47. `ChanExplore.Units2493.walkUnit_size_center`：`ChanExplore.Units2493.UnitEdge`、`ChanExplore.Units2493.UnitEdge.kind`、`ChanExplore.Units2493.UnitKind`、`ChanExplore.Units2493.UnitKind.center` 等 8 项
48. `ChanExplore.Units2493.walkUnit_unique`：`ChanExplore.Units2493.UnitEdge`、`ChanExplore.Units2493.UnitRule`、`ChanExplore.Units2493.WalkUnit`
49. `ChanExplore.Units2493.walk_of_deterministicUnits`：`ChanExplore.Units2493.DeterministicUnits`、`ChanExplore.Units2493.UnitEdge`、`ChanExplore.Units2493.UnitKind`、`ChanExplore.Units2493.UnitRule` 等 8 项
50. `ChanExplore.Units2493.winner_mem_unit`：`ChanExplore.Units2493.UnitEdge`、`ChanExplore.Units2493.UnitKind`、`ChanExplore.Units2493.UnitRule`、`ChanExplore.Units2493.UnitRule.ends` 等 5 项
51. `_private.ChanLab.Proved.Units2493.Interface.0.ChanExplore.Units2493.construct_localCanonicalD1`：`ChanExplore.Units2493.DeterministicUnitRule`、`ChanExplore.Units2493.DeterministicUnits`、`ChanExplore.Units2493.UnitChain`、`ChanExplore.Units2493.UnitChain.kinds` 等 19 项（另引用主线未受锁声明 `Chan.Proofs.CanonicalTower.Good`）
52. `_private.ChanLab.Proved.Units2493.Interface.0.ChanExplore.Units2493.construct_localCanonicalD2`：`ChanExplore.Units2493.DeterministicUnitRule`、`ChanExplore.Units2493.DeterministicUnits`、`ChanExplore.Units2493.HasCenterIfNonEmpty`、`ChanExplore.Units2493.UnitChain` 等 18 项（另引用主线未受锁声明 `Chan.Proofs.CanonicalTower.Good`）
53. `_private.ChanLab.Proved.Units2493.Interface.0.ChanExplore.Units2493.runD1_of_realize`：`ChanExplore.Units2493.DeterministicUnits`、`ChanExplore.Units2493.RunD1`、`ChanExplore.Units2493.UnitKind`、`ChanExplore.Units2493.UnitKind.center` 等 8 项
54. `_private.ChanLab.Proved.Units2493.Interface.0.ChanExplore.Units2493.runD2_of_realize`：`ChanExplore.Units2493.DeterministicUnits`、`ChanExplore.Units2493.RunD2`、`ChanExplore.Units2493.UnitEdge`、`ChanExplore.Units2493.UnitKind` 等 7 项

---

## 文档更新

在 `formal_lab/README.md` 补充两句说明：

- 入库说明段：`refs_local` 不计编译器生成的辅助常量，按其定义值穿透分类。
- 小模型出题说明段：常值文字进 `always.json`（恒假项以否定恒真形式列入），不参加等价类与规则。

---

## 自查命令与结果

以下全部在 OrbStack Linux 独立克隆 `/var/tmp/fm-pre-2634-hygiene/repo` 中加载 `scripts/fm_env.sh` 与 `LEAN_NUM_THREADS=4` 后执行：

| 检查项 | 命令 | 退出码 | 结果摘要 |
| :--- | :--- | ---: | :--- |
| 审计程序类型检查 | `cd formal_lab && lake env lean -DwarningAsError=true tools/Audit.lean` | 0 | 零警告通过 |
| 台账重算 | `python3 -I formal_lab/tools/lab.py admit` | 0 | `LAB GREEN OK 142` |
| 台账只读校验 | `python3 -I formal_lab/tools/lab.py admit --check` | 0 | `LAB GREEN OK 142` |
| 研究库自测 | `python3 -I formal_lab/tools/lab.py selftest` | 0 | `LAB SELFTEST GREEN 31/31`（原有 29 项 + 新增 2 项） |
| 小模型自测 | `python3 -I formal_lab/tools/sm.py selftest` | 0 | `{"selftest":"通过"}`（含新增常值文字与恒假前件用例） |
| 6 段真值表回归 | `python3 -I formal_lab/tools/sm.py table --space zigzag --len 6 --out /var/tmp/fm-pre-2634-hygiene/scratch/table6.jsonl` | 0 | `row_count: 3618`，`evidence: "有限穷举"` |
| 3..8 正式出题 | `python3 -I formal_lab/tools/sm.py mine --len 3..8 --out /var/tmp/fm-pre-2634-hygiene/scratch/fixed-3-8` | 0 | `basis: 78`（27/24/27），`always: 10`，`equivalence_classes: 32` |
| 预检门 | `python3 -I formal_math/verification/precheck/precheck.py "$PWD" 9f439a13bfca355ea1bd48776ad2aab3b60550f5 2bdd00ca778a1e72f6830d267c550d9fefe8ea33 infra/fm-lab-hygiene` | 0 | `PRECHECK GREEN OK 2bdd00ca778a1e72f6830d267c550d9fefe8ea33 role=infra` |
| 主线零重编检查 | `cd formal_math && lake build --wfail` | 0 | `Build completed successfully (3952 jobs).`，无模块重编 |
| 手填字段核对 | `python3 -I /var/tmp/fm-pre-2634-hygiene/scratch/verify_ledger_diff.py` | 0 | `Manual field diffs (byte-level): 0` |

## 归档产物清单

任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-2634-hygiene/`：

- `REPORT.md`（本报告）
- `summary.json`（766 B）
- `always.json`（1,342 B）
- `classes.json`（6,034 B）
- `basis.txt`（65,595 B，由 `basis.jsonl` 改扩展名为 `.txt`）

---

## 观察

1. **`importModules` 默认不加载扩展**：Lean 4.36.0 的 `Lean.importModules` 默认 `loadExts := false`，未传 `(loadExts := true)` 并调用 `Lean.enableInitializersExecution` 时，`Meta.isMatcherCore` 会对所有从 `.olean` 导入的匹配器返回 `false`。开启后，`Match.Extension` 正常加载，`isMatcherCore` 准确命中全部匹配器。
2. **匹配器内部嵌套稀疏分支辅助常量**：对双判别式 `match xs[i]?, xs[i+2]?` 展开 `.match_1` 的定义值后，会进一步出现编译器生成的 `._sparseCasesOn_1`。借助 `isCompilerAux` 的递归展开与 `visited` 访问集，两层辅助常量均可一次穿透且不引入假局部引用。
3. **`Units2493` 中 3 行的 `base_commit` 更新**：`ChanExplore.Units2493.rank_valid_unit`、`construct_localCanonicalD1`、`construct_localCanonicalD2` 原先在 `refs_local` 中也混入了 `ChanExplore.Units2493.DeterministicUnits.match_1`。本次修复将其从 `refs_local` 剔除后，按 `lab.py admit` 现行规则，这 3 行的 `base_commit` 随现算字段变化更新到当前 `formal_math` 提交；三者因仍引用作者手写的局部类型与函数，`pure` 仍保持 `false`。
4. **前一版 `always.json` 实际未漏收这 10 个恒真文字**：对比修复前后的 `--len 3..8` 产物，`always.json` 逐字节一致（均为 10 条）。此前 9 条恒真等价式入库的原因是 `Reduction.equivalences` 漏排常值文字，而非 `always.json` 遗漏。
5. **推送路径**：OrbStack Linux 内未配置 GitHub HTTPS 凭据助手，最终通过宿主 Mac 侧对同一克隆目录执行 `git push -u origin infra/fm-lab-hygiene` 完成推送，全程未触碰共享主检出。

---

## 补项：初始化执行

### 问题与合入更新

- 已将最新 `origin/main`（`b39a675e24bd9bbc53292fc1e1b5f6d895dc138f`）并入分支 `infra/fm-lab-hygiene`。
- 新头提交 SHA：`abd37938ac4bacb891064538b7d23e32096a4a06`
- 相对最新 `origin/main` 的 `git patch-id --stable`：`b1f8dabecc7e907503501886a93bf5dc05d71e17`
- 原分支为读取匹配器扩展信息启用了 `Lean.enableInitializersExecution` 与 `importModules (loadExts := true)`，会执行被导入模块的初始化代码，导致潜在的伪造标准输出或改写工作树风险。

### 根治与三层加固做法

1. **审计进程零初始化执行（彻底关掉 `loadExts := true`）**：
   - 经查 Lean 4.36.0 `Lean/Environment.lean`，`importModules (loadExts := false)` 仍会经由 `setImportedEntries` 与 `setImportedIREntries` 装载每个模块的 `.olean` 与 `.ir` 持久化扩展表条目，只是不执行 `finalizePersistentExtensions` 与 `runInitAttrs`。
   - 移除 `formal_lab/tools/Audit.lean` 中的 `Lean.enableInitializersExecution` 与 `(loadExts := true)`，改由 `collectMatchers` 直接读取 `Meta.Match.Extension.extension.getModuleEntries` 与 `Meta.matcherLikeExt.getModuleEntries` 汇总匹配器集合。被导入模块在审计进程内不再执行任何初始化代码。
2. **双层禁止 `ChanLab/` 初始化声明**：
   - 文本层（`formal_lab/tools/lab.py` 的 `text_issues`）：在 `lake build` 之前拦截 `initialize` 与 `builtin_initialize`，报 `TEXT_INITIALIZE`。
   - 环境层（`formal_lab/tools/Audit.lean` 的 `collectInitDecls`）：按 Lean 环境元数据扫描全部 `ChanLab` 模块在 `regularInitAttr.ext` 与 `builtinInitAttr.ext` 下的 `.olean`（`getModuleEntries`）及 `.ir`（`getModuleIREntries`）条目（覆盖 `initialize`、`meta initialize`、`builtin_initialize`、`@[init]`、`@[init fn]`、`@[builtin_init]`、`@[builtin_init fn]` 及宏展开产物），一律报 `ENV_INIT`。
3. **输出通道隔离**：
   - `lab.py` 每次调用 `Audit.lean` 前用 `secrets.token_hex(16)` 生成一次性随机前缀 `LABREC:<32位hex>:`，经由子进程 `stdin` 传递（不暴露在命令行参数或环境变量中）。
   - `Audit.lean` 在 `importModules` 完成后才从 `stdin` 读取该前缀，并为每条输出记录加上该前缀；`lab.py` 只解析带该随机前缀的行，忽略其他任意标准输出，防止任何未认证输出混入审计记录。

### 新增自测

在 `formal_lab/tools/lab.py` 原有 31 项后追加 2 项必红测试（总计 33 项）：

- 第 32 项 `initialize`（`formal_lab/tools/selftest/initialize.lean.txt`）：含 `initialize` 块，块内向标准输出打印伪造 `entry` 记录并试图改写 `ledger.jsonl`；核对 `admit --check` 必含 `TEXT_INITIALIZE`、无伪造记录混入、台账逐字节不变。
- 第 33 项 `init_attr`（`formal_lab/tools/selftest/init_attr.lean.txt`）：绕过 `initialize` 关键字直接写 `@[init]` 属性声明（函数体内同样打印伪造 `entry` 并试图改写 `ledger.jsonl`），经 `lake build --wfail` 编译后进入 `Audit.lean`；核对 `admit --check` 必含 `ENV_INIT`、无伪造记录混入、初始化函数未执行且台账逐字节不变。

### 补项重跑自查命令与结果

| 检查项 | 命令 | 退出码 | 结果摘要 |
| :--- | :--- | ---: | :--- |
| 审计程序类型检查 | `cd formal_lab && lake env lean -DwarningAsError=true tools/Audit.lean` | 0 | 零警告通过 |
| 台账只读校验 | `python3 -I formal_lab/tools/lab.py admit --check` | 0 | `LAB GREEN OK 142` |
| 研究库自测 | `python3 -I formal_lab/tools/lab.py selftest` | 0 | `LAB SELFTEST GREEN 33/33`（原有 31 项 + 新增 2 项） |
| 小模型自测 | `python3 -I formal_lab/tools/sm.py selftest` | 0 | `{"selftest":"通过"}` |
| 6 段真值表回归 | `python3 -I formal_lab/tools/sm.py table --space zigzag --len 6 --out /var/tmp/fm-pre-2634-hygiene/scratch/table6.jsonl` | 0 | `row_count: 3618`，`evidence: "有限穷举"` |
| 预检门 | `python3 -I formal_math/verification/precheck/precheck.py "$PWD" b39a675e24bd9bbc53292fc1e1b5f6d895dc138f abd37938ac4bacb891064538b7d23e32096a4a06 infra/fm-lab-hygiene` | 0 | `PRECHECK GREEN OK abd37938ac4bacb891064538b7d23e32096a4a06 role=infra` |
| 主线零重编检查 | `cd formal_math && lake build --wfail` | 0 | `Build completed successfully (3952 jobs).`，无模块重编 |
