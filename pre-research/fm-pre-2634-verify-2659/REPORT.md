# PR #2659 非作者独立验收报告

- 结论：`独立验收：PASS+NOTES`
- `verifier`：`gemini-4-neon / high，Mac 独立进程，非作者，与实现者不同家族`
- 仓库：`Newchanlun/NewChanlun`
- PR：`https://github.com/Newchanlun/NewChanlun/pull/2659`（验收起止 `headRefOid` 均为 `4b7fa655af790415da8eafb02ffc65201f24a783`，未发生变动）
- `base_branch`：`main`
- `base_sha`：`45472a75a0f72140f85ebdad99d4d9bc54fa38c6`
- `head_sha`：`4b7fa655af790415da8eafb02ffc65201f24a783`
- `patch_id`：`793cfd825543a5383fdb46bac77a2d5b3d698fd5`（由 `git diff 45472a75a0f72140f85ebdad99d4d9bc54fa38c6 4b7fa655af790415da8eafb02ffc65201f24a783 | git patch-id --stable` 独立算得，与作者侧一致）

## 1. 环境与磁盘预检

验收全部在 OrbStack Linux（`ubuntu`，`arm64`）独立稀疏克隆 `/var/tmp/fm-pre-2634-verify-2659/repo` 内完成，未触碰共享主检出 `/Users/silencehan/Projects/NewChanlun`，未改动金源与历史缓存，未触碰 `formal/`。独占依赖副本由 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`（7.2G）`cp -a` 复制到 OrbStack 原生文件系统 `/var/tmp/fm-pre-2634-verify-2659/repo/formal_math/.lake/packages`，经 `realpath` 核验完全落于任务目录且无外指符号链接。构建过程设置 `LEAN_NUM_THREADS=4`、`MATHLIB_NO_CACHE_ON_UPDATE=1`，未重编任何 Mathlib 模块。

### macOS `df -h`

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    52Gi    23%    459k  546M    0%   /
/dev/disk3s5         926Gi   829Gi    52Gi    95%     16M  546M    3%   /System/Volumes/Data
/dev/disk7s1         931Gi   904Gi    27Gi    98%     13M  284M    0%   /Volumes/AgentStorage
OrbStack:/OrbStack   114Gi    65Gi    49Gi    57%       0     0     -   /Users/silencehan/OrbStack
```

### OrbStack Linux `df -h`

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       115G   65G   50G  57% /
tmpfs            13G     0   13G   0% /tmp
mac             927G  875G   53G  95% /mnt/mac
```

工具链经 `source scripts/fm_env.sh` 定位：`/home/silencehan/.elan/toolchains/leanprover--lean4---v4.36.0/bin/{lean,lake}`，版本 `Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`。

## 2. 八项阻断清单逐项核验

### 阻断项 1：越界（通过）

命令：`git --no-pager diff --name-status 45472a75a0f72140f85ebdad99d4d9bc54fa38c6 4b7fa655af790415da8eafb02ffc65201f24a783`（退出码 0）。共 7 个文件，全部位于 `formal_lab/` 下，未触及 `formal_lab/ledger.jsonl` 或 `formal_lab/ChanLab/`：

- `A formal_lab/ChanLabTools/MineProbe.lean`
- `M formal_lab/ChanLabTools/SmallModel.lean`
- `M formal_lab/README.md`
- `M formal_lab/tools/sm.py`
- `A formal_lab/tools/sm_mine.py`
- `A formal_lab/tools/smallmodel/local.json`
- `M formal_lab/tools/smallmodel/vocab.json`

### 阻断项 2：自查不过（通过）

在 `head_sha` 上串行执行三条命令，全部退出 0 且输出精确匹配：

1. `python3 -I formal_lab/tools/lab.py admit --check`：退出 0，输出 `LAB GREEN OK 69`（日志：`item2_lab_admit.log`）。
2. `python3 -I formal_lab/tools/lab.py selftest`：退出 0，输出 `LAB SELFTEST GREEN 29/29`（日志：`item2_lab_selftest.log`）。
3. `python3 -I formal_lab/tools/sm.py selftest`：退出 0，38 项通过，末行 `{"selftest":"通过"}`（日志：`item2_sm_selftest.log`）。

### 阻断项 3：属性不是主线定义（通过）

逐条阅读并通过独立脚本 `check_item3_item4.py`（退出码 0，日志：`item3_item4.log`）检查 `formal_lab/tools/smallmodel/local.json` 全部 78 项的 `lean` 表达式，归类为 21 个模式：

- `Triple+0..+3`（4 项）：`overlapsList? (((xs.drop (i+K)).take 3).map Seg.range)`，调用 `Chan.Defs.Order.overlapsList?` 与 `Chan.Defs.Alt.Seg.range`。
- `Seed+0..+3`（4 项）：`Center.CanSeedCenter xs (i+K) = true`，调用 `Chan.Defs.Center.CanSeedCenter`。
- `Window3+0..+3`（4 项）：`(Center.window? xs (i+K) (i+K+3)).isSome = true`，调用 `Chan.Defs.Center.window?`。
- `EndOverlap+0..+3`（4 项）：`overlaps a.range b.range`，调用 `Chan.Defs.Order.overlaps`。
- `GapUp1+0..+3`、`GapUp2+0..+3`（8 项）：`gapUp a.range b.range`，调用 `Chan.Defs.Order.gapUp`。
- `GapDown1+0..+3`、`GapDown2+0..+3`（8 项）：`gapDown a.range b.range`，调用 `Chan.Defs.Order.gapDown`。
- `Contains1+0..+3`、`Contains2+0..+3`（8 项）：`a.range.contains b.range`，调用 `Chan.Defs.Order.Bar.contains`。
- `ExtRunGe3..9+0`、`ExtRunGe3..4+1..+3`（13 项）：`M ≤ extRun xs (i+K)`，调用 `Chan.Defs.Level.extRun` 并与常量阈值比较。
- `ExtendsWith+0..+3`、`LeavesUp+0..+3`、`LeavesDown+0..+3`（12 项）：拆 `Center.window?` 后分别调用 `Center.extendsWith`、`Center.leavesUp`、`Center.leavesDown`。
- `Nine+0..+3`（4 项）：`nineAt xs (i+K) = true`，调用 `Chan.Defs.Level.nineAt`。
- `Up+0..+3`（4 项）：`s.dir = .up`，读取主线 `Seg.dir` 字段。
- `SeparatedUp+0`、`SeparatedDown+0`、`ExpansionUp+0`、`ExpansionDown+0`、`CoresOverlap+0`（5 项）：拆两处 `Center.window?` 后调用 `Chan.Defs.Order.relPos a.zZone b.zZone` 与主线枚举构造子比对。

全部 78 项仅做取下标、拆 `Option` 与阈值或枚举构造子比对，无任何一项自行比较价位或区间端点（可疑项计数 = 0）。

### 阻断项 4：背书不实（通过）

通过独立脚本 `check_item3_item4.py` 生成只读 Lean 探针 `probe_backed_by.lean`，经 `lake env lean` 查询 `local.json`（78 项中 50 项非空 `backed_by`，28 项为空）与 `vocab.json`（95 项全部非空 `backed_by`）去重后的全部 13 条背书定理（详细 JSON 见 `item4_backed_by_check.json`）。全部 13 条均存在于主线环境且类别为 `theorem`，并逐条核对类型陈述与对应求值定义的保序不变性相符：

| 定理全名 | 模块 | 主线陈述摘要 | 引用项（`local.json` / `vocab.json`） | 核对结论 |
| :--- | :--- | :--- | :--- | :--- |
| `Chan.Proofs.CenterBasics.extendsWith_mapEmb` | `Chan.Proofs.CenterBasics` | `(centerMapEmb f z).extendsWith (s.mapEmb f) ↔ z.extendsWith s` | `ExtendsWith+0..+3` (4) / `extendsWith@0:3..6:9` (7) | 存在且匹配 |
| `Chan.Proofs.CenterBasics.leavesDown_mapEmb` | `Chan.Proofs.CenterBasics` | `(centerMapEmb f z).leavesDown (s.mapEmb f) ↔ z.leavesDown s` | `LeavesDown+0..+3` (4) / `leavesDown@0:3..6:9` (7) | 存在且匹配 |
| `Chan.Proofs.CenterBasics.leavesUp_mapEmb` | `Chan.Proofs.CenterBasics` | `(centerMapEmb f z).leavesUp (s.mapEmb f) ↔ z.leavesUp s` | `LeavesUp+0..+3` (4) / `leavesUp@0:3..6:9` (7) | 存在且匹配 |
| `Chan.Proofs.CleanSplit.canSeedCenter_mapEmb` | `Chan.Proofs.CleanSplitBase` | `CanSeedCenter (xs.map (Seg.mapEmb f)) k = CanSeedCenter xs k` | `Seed+0..+3` (4) / `CanSeedCenter@0..7`, `SeedCount` (9) | 存在且匹配 |
| `Chan.Proofs.InterfaceLaws.extRun_mapEmb` | `Chan.Proofs.InterfaceLaws` | `extRun (xs.map (Seg.mapEmb f)) start = extRun xs start` | `ExtRunGe3..9+0`, `ExtRunGe3..4+1..+3` (13) / `extRun@0..7` (8) | 存在且匹配 |
| `Chan.Proofs.InterfaceLaws.firstSeedFrom_mapEmb` | `Chan.Proofs.InterfaceLaws` | `firstSeedFrom (xs.map (Seg.mapEmb f)) start = firstSeedFrom xs start` | 无 (0) / `firstSeedFrom@0..7`, `AnySeed` (9) | 存在且匹配 |
| `Chan.Proofs.InterfaceLaws.mapBarEmb_overlaps` | `Chan.Proofs.InterfaceLaws` | `overlaps (mapBarEmb f a) (mapBarEmb f b) ↔ overlaps a b` | `EndOverlap+0..+3` (4) / 无 (0) | 存在且匹配 |
| `Chan.Proofs.InterfaceLaws.mapBarEmb_overlapsList` | `Chan.Proofs.InterfaceLaws` | `overlapsList (mapBarEmb f a) (bs.map (mapBarEmb f)) ↔ overlapsList a bs` | `Triple+0..+3` (4) / 无 (0) | 存在且匹配（注 1） |
| `Chan.Proofs.InterfaceLaws.nineAt_mapEmb` | `Chan.Proofs.InterfaceLaws` | `nineAt (xs.map (Seg.mapEmb f)) i = nineAt xs i` | `Nine+0..+3` (4) / `nineAt@0..1` (2) | 存在且匹配 |
| `Chan.Proofs.InterfaceLaws.relPos_mapEmb` | `Chan.Proofs.InterfaceLaws` | `relPos (centerMapEmb f z1).zZone (centerMapEmb f z2).zZone = relPos z1.zZone z2.zZone` | `SeparatedUp+0` 等 5 项 (5) / `relPos@0:3..4:7` (5) | 存在且匹配 |
| `Chan.Proofs.InterfaceLaws.thirdAt_mapEmb` | `Chan.Proofs.InterfaceLaws` | `(centerMapEmb f z).thirdAt d (xs.map (Seg.mapEmb f)) k = z.thirdAt d xs k` | 无 (0) / `thirdBuyAt@...`, `thirdSellAt@...` (18) | 存在且匹配 |
| `Chan.Proofs.InterfaceLaws.window?_mapEmb` | `Chan.Proofs.InterfaceLaws` | `window? (xs.map (Seg.mapEmb f)) i j = (window? xs i j).map (centerMapEmb f)` | `Window3+0..+3` (4) / `window?@0:3..7:10` (15) | 存在且匹配 |
| `Chan.Proofs.SymmetryBasics.sameOrderType_overlapsList?` | `Chan.Proofs.SymmetryBasics` | `SameOrderType xs ys → (overlapsList? xs ↔ overlapsList? ys)` | 无 (0) / `TripleOverlap@0..7` (8) | 存在且匹配（注 1） |

注 1：`overlapsList?` 在 `Chan/Defs/Order/IntervalAlg.lean:73-75` 中定义为 `| [] => False | a :: bs => overlapsList a bs` 的 `abbrev`，在非空三段切片上与 `overlapsList` 定义等价。

### 阻断项 5：挖掘结果有假（通过）

命令：`python3 -I formal_lab/tools/sm.py mine --len 3..5 --out /var/tmp/fm-pre-2634-verify-2659/mine-3-5`（退出码 0，日志：`item5_mine_3_5.log`）。汇总：对象数 3,284（3 段 66、4 段 408、5 段 2,810；序型数 22、102、562），候选 510，等价类 13，规范形 68，基 28（等价式 16、单前件 9、双前件 3），探针 `exact?` 命中主线定理 2 条。

`objects.tsv` 格式说明（核自 `SmallModel.lean:158-169` 与 `sm.py:868-894`）：
- 第 1 行：JSON 布尔数组，长度 78，依次对应 `local.json` 各属性的 `backed_by` 在环境里是否为 `thmInfo`。
- 第 2 行起：每行三列以 `\t` 分隔，依次为段数 `n`、稠密序型价位数组 `key`（JSON 格式，长度 `n+1`）、空格分隔的 `n` 个非负整数 `masks`（依次对应位置 `i = 0, ..., n-1`）。
- 每个整数 `mask` 为 78 位位图，最高位 `1 << (77 - k)` 对应 `local.json` 第 `k` 项（0 基）。仅当 `i + span[1] <= n` 时属性 `k` 在 `(key, i)` 上适用；不适用时位图位写入 0，读表端必须以 `i + span[1] <= n` 过滤适用对象。

独立脚本 `check_item5_6_7.py`（不导入仓库代码，直接展开全部 3,284 个对象逐条重算，退出码 0，日志：`item5_6_7.log`，详表：`item5_6_7_report.json`）对 `basis.jsonl` 全部 28 条规则按方向检查共 44 个方向（12 条蕴含各 1 方向 + 16 条等价式各 2 方向），在全部适用对象上反例数 = 0。

### 阻断项 6：约简丢了东西（通过）

在同一次 `mine --len 3..5` 产出的 `candidates.jsonl`（510 条）中，去掉直接与 `basis.jsonl` 同写的 14 条，其余未进基规则共 496 条。独立脚本 `check_item5_6_7.py` 仅从 `basis.jsonl` 与 `classes.json`（含 `direction_alternation`）出发，在对象表上实例化全部无反例且有支持的平移、对偶、逆否规则后做受窗口约束（`need <= guard`）的前向推理。

- 全量结果：全部 496 条未进基规则均可推出，失败数 = 0。
- 更严复测：在禁止 `basis.jsonl` 等价式跨偏移平移的约束下（实例化出 158 条规则），对全部 510 条候选规则做前向推理，失败数仍为 0。
- 固定间隔抽样 10 条取法：在 496 条未进基规则列表中，按行序取下标 `floor(k * 496 / 10)`（`k = 0..9`），即列表下标 `[0, 49, 99, 148, 198, 248, 297, 347, 396, 446]`，对应 `candidates.jsonl` 第 `[2, 59, 110, 160, 210, 260, 309, 360, 409, 461]` 行：

| 抽样号 | `candidates.jsonl` 行号 | 候选规则 ID | 独立核对 | 推导所用基规则或规范形匹配 |
| ---: | ---: | :--- | :--- | :--- |
| 1 | 2 | `sm_implies_nGapDown2_p0_and_nGapUp2_p0_to_pTriple_p0` | 可推出 | `sm_iff_pSeed_p0_to_pTriple_p0`, `sm_implies_nGapDown2_p0_and_nGapUp2_p0_to_pSeed_p0` |
| 2 | 59 | `sm_implies_pEndOverlap_p0_and_pExtRunGe3_p1_to_pExtendsWith_p0` | 可推出 | `sm_iff_pSeed_p0_to_pEndOverlap_p0`, `sm_iff_pSeed_p0_to_pExtRunGe3_p0`, `sm_implies_nExtendsWith_p0_and_pSeed_p0_to_nSeed_p1` |
| 3 | 110 | `sm_implies_pExtendsWith_p0_to_nLeavesUp_p0` | 可推出 | `sm_iff_pLeavesDown_p0_to_pGapDown2_p1`, `sm_implies_nSeed_p1_to_nExtendsWith_p0`, `sm_implies_pGapDown2_p0_to_nSeed_p0` |
| 4 | 160 | `sm_implies_pContains1_p1_and_pExtRunGe3_p0_to_pExtRunGe4_p0` | 可推出 | `sm_iff_pExtendsWith_p0_to_pExtRunGe4_p0`, `sm_iff_pSeed_p0_to_pExtRunGe3_p0`, `sm_implies_nExtendsWith_p0_and_pSeed_p0_to_nSeed_p1`, `sm_implies_nSeed_p0_to_nContains1_p0` |
| 5 | 210 | `sm_implies_pContains2_p1_to_pContains1_p1` | 可推出且规范形同基 | 规范形同 `sm_implies_nContains1_p0_to_nContains2_p0` |
| 6 | 260 | `sm_implies_nEndOverlap_p0_to_pWindow3_p1` | 可推出 | `sm_iff_pSeed_p0_to_pEndOverlap_p0`, `sm_iff_pSeed_p0_to_pWindow3_p0`, `sm_implies_nContains1_p1_to_pSeed_p0`, `sm_implies_nSeed_p0_to_nContains1_p0` |
| 7 | 309 | `sm_implies_nGapUp2_p0_and_nWindow3_p0_to_nUp_p1` | 可推出 | `direction_alternation`, `sm_iff_pSeed_p0_to_pWindow3_p0`, `sm_implies_nGapDown2_p0_and_nGapUp2_p0_to_pSeed_p0`, `sm_implies_nUp_p0_to_nGapDown2_p0` |
| 8 | 360 | `sm_implies_nExtRunGe3_p1_and_nLeavesDown_p0_to_nUp_p1` | 可推出 | `sm_iff_pLeavesDown_p0_to_pGapDown2_p1`, `sm_iff_pSeed_p0_to_pExtRunGe3_p0`, `sm_implies_nGapDown2_p0_and_nGapUp2_p0_to_pSeed_p0`, `sm_implies_nUp_p0_to_nGapDown2_p0` |
| 9 | 409 | `sm_implies_nLeavesUp_p0_and_nTriple_p1_to_nUp_p2` | 可推出 | `direction_alternation`, `sm_iff_pLeavesDown_p0_to_pGapDown2_p1`, `sm_iff_pSeed_p0_to_pTriple_p0`, `sm_implies_nGapDown2_p0_and_nGapUp2_p0_to_pSeed_p0`, `sm_implies_nUp_p0_to_nGapDown2_p0` |
| 10 | 461 | `sm_implies_pGapUp2_p1_to_pTriple_p0` | 可推出 | `sm_iff_pSeed_p0_to_pTriple_p0`, `sm_implies_nContains1_p1_to_pSeed_p0`, `sm_implies_nSeed_p0_to_nContains1_p0`, `sm_implies_pGapDown2_p0_to_nSeed_p0` |

### 阻断项 7：校准找不回（通过）

由独立脚本 `check_item5_6_7.py` 与 `lake env lean` 核验：

1. 「三段公共交当且仅当首末两段重叠」：`Triple+0` 与 `EndOverlap+0` 同属 `classes.json` 首等价类 `["Seed+0","Window3+0","Triple+0","EndOverlap+0","ExtRunGe3+0"]`（且各自经 `Seed+0` 的等价式写入 `basis.jsonl` 第 2、3 行）。
2. 「三段窗口成枢当且仅当该位置成核」：`Window3+0` 与 `Seed+0` 同属上述等价类，并作为 `sm_iff_pSeed_p0_to_pWindow3_p0` 直接位于 `basis.jsonl` 第 1 行（探针 `exact?` 命中 `Chan.Proofs.CenterBasics.canSeedCenter_iff_window3`）。
3. 「位置 i 不成核则位置 i+1 成核」：`!Seed+0 -> Seed+1` 由 `basis.jsonl` 中 `sm_implies_nContains1_p1_to_pSeed_p0`（逆否 `!Seed+0 -> Contains1+1`）与 `sm_implies_nSeed_p0_to_nContains1_p0`（平移 +1 并逆否得 `Contains1+1 -> Seed+1`）两步前向推出。
4. `cd formal_lab && lake env lean /var/tmp/fm-pre-2634-verify-2659/mine-3-5/Candidates.lean`：退出码 0，无报错与警告（日志：`item7_candidates_lean.log`）。

### 阻断项 8：弄坏旧功能或连累主线（通过）

1. 在 `head_sha` 运行 `python3 -I formal_lab/tools/sm.py table --space zigzag --len 6 --out .../table-head.jsonl`：退出码 0，输出 `row_count: 3618`、`evidence: "有限穷举"`（文件总 3,619 行，含表头 1 行与数据行 3,618 行；日志：`item8_table_head.log`）。
2. 在 `base_sha` 运行同一命令输出 `table-base.jsonl`：退出码 0，`row_count: 3618`、`evidence: "启发式"`（日志：`item8_table_base.log`）。
3. 独立比对脚本 `check_item8.py`（退出码 0，日志：`item8_table_diff.log`）：两表全部 3,618 条数据行逐字节完全一致（差异数 = 0）；表头仅 `vocab_sha256`、`evidence` 及 21 列的 `backed`/`backed_by`（补齐 `extendsWith_mapEmb`、`leavesUp_mapEmb`、`leavesDown_mapEmb`）变化，其余表头字段完全相同。
4. `formal_math` 构建稳定性：完成首次 `lake build --wfail` 并跑完全部 `formal_lab` 工具后，连续执行两次 `cd formal_math && lake build --wfail`（日志：`item8_formal_math_build2.log`、`item8_formal_math_build3.log`），均退出 0 且仅回放 `Chan.Smoke`，没有任何 `Chan` 模块被重编；`git status --porcelain -- formal_math` 输出为空。

## 3. 观察（不阻断）

1. **基中等价式保留偏移与对偶副本**：在 `--len 3..5` 的 `basis.jsonl`（28 条）中，等价式在偏移 `+0` 与 `+1` 上各保留一份（如 `Seed+0` 簇 4 条与 `Seed+1` 簇 4 条，作者已在 PR 正文注明）；此外上下对偶等价式 `sm_iff_pLeavesDown_p0_to_pGapDown2_p1` 与 `sm_iff_pLeavesUp_p0_to_pGapUp2_p1` 也在基中并存。后续交证明前需一并去重。
2. **恒真文字进入等价类导致基中出现 5 条恒真等价式**：`always.json` 已检出共端折线相邻两段永不跳空的 8 个恒真文字 `!GapUp1+0..+3` 与 `!GapDown1+0..+3`，但 `Reduction.equivalences()` 遍历全部 `mine.names` 时未跳过 `always` 恒真文字，致使其中前 6 个聚成一个等价类，在 `basis.jsonl` 第 12 至 16 行产出 5 条「恒真 ↔ 恒真」等价式（`sm_iff_nGapDown1_p0_to_nGapUp1_p0` 等），对证明研究价值较低。
3. **`overlapsList` 与 `overlapsList?` 的背书交叉引用**：`local.json` 中 `Triple+0..+3` 求值表达式调用 `overlapsList?` 而 `backed_by` 指向 `Chan.Proofs.InterfaceLaws.mapBarEmb_overlapsList`（陈述针对 `overlapsList`），`vocab.json` 中 `TripleOverlap@0..7` 经 `tripleOverlap` 调用 `overlapsList` 而 `backed_by` 指向 `Chan.Proofs.SymmetryBasics.sameOrderType_overlapsList?`（陈述针对 `overlapsList?`）。因 `overlapsList?` 为 `abbrev` 且三段切片非空，语义等价且均属主线保序不变性定理，但后续可顺手统一对应关系。
4. **`MineProbe.classify` 与 `classifyTimed` 的 `exact?` 战术不一致**：`ChanLabTools/MineProbe.lean:51` 中供 `--raw` 路径使用的 `classify` 对 `exact?` 未先执行 `intro P _ z i h; try dsimp only [Nat.add_zero]`（而 `classifyTimed` 在第 111 行做了该步骤），可能导致 `--raw` 模式下 `exact?` 命中率低于默认模式。

## 4. 任务目录产出清单

目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2634-verify-2659/`

- `REPORT.md`：本报告
- `pr_comment.md`：PR #2659 评论正文
- `check_item3_item4.py`、`probe_backed_by.lean`、`item3_item4.log`、`item4_backed_by_check.json`：阻断项 3 与 4 核对脚本、结果与日志
- `check_item5_6_7.py`、`item5_mine_3_5.log`、`item5_6_7.log`、`item5_6_7_report.json`、`item7_candidates_lean.log`：阻断项 5、6、7 核对脚本、结果与日志
- `check_item8.py`、`item8_table_head.log`、`item8_table_base.log`、`item8_table_diff.log`、`formal_math_build1.log`、`item8_formal_math_build2.log`、`item8_formal_math_build3.log`：阻断项 8 核对脚本与日志
- `formal_lab_build.log`、`item2_lab_admit.log`、`item2_lab_selftest.log`、`item2_sm_selftest.log`：构建与阻断项 2 自查日志
- `mine-3-5-artifacts/{summary.json,classes.json,always.json,Candidates.lean}`：`sm.py mine --len 3..5` 关键文本产出归档
