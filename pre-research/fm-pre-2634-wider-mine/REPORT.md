# 票 #2634 更宽确认条件接进出题工具实现报告

## 1. 基线、分支与磁盘状态

- 仓库：`Newchanlun/NewChanlun`
- 基线提交：`adc6be8d8dfab8aeb031241f66b9a53e3ee05165`（`origin/main`）
- 交付分支：`lab/tower-wider-mine`
- 交付头提交：`95f7a20748b29230124f8f7465a7abad230bf4e3`（已推送至 `origin`，未开 PR，未改动任何 issue/PR）
- 改动文件（共 6 个，均在允许范围内）：
  - 新增 `formal_lab/ChanLab/Proved/Tower/WiderInvariance.lean`
  - 新增 `formal_lab/tools/smallmodel/tower_wider.json`
  - 修改 `formal_lab/ledger.jsonl`（按 `name` 排序仅新增 5 行）
  - 修改 `formal_lab/tools/sm_mine.py`
  - 修改 `formal_lab/tools/sm.py`
  - 修改 `formal_lab/README.md`

### 磁盘余量（`df -h`）

开工前记录：

```text
Mac 宿主机：
/                         57Gi 可用（/System/Volumes/Data 使用率 94%）
/Volumes/AgentStorage     21Gi 可用（使用率 98%）
/Users/silencehan/OrbStack 54Gi 可用（使用率 52%）

OrbStack Linux：
/dev/vdb1 (/)             55G 可用（使用率 52%）
金源缓存 /Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0 体积 7.3G
```

出题与构建收尾前复查：

```text
Mac 宿主机：
/dev/disk3s1s1       926Gi    15Gi    48Gi    25%  /
/dev/disk7s1         931Gi   910Gi    21Gi    98%  /Volumes/AgentStorage
OrbStack:/OrbStack   112Gi    66Gi    46Gi    60%  /Users/silencehan/OrbStack

OrbStack Linux：
/dev/vdb1            113G     67G     46G    60%  /
```

依赖副本独占放在 OrbStack 原生文件系统 `/var/tmp/fm-pre-2634-wider-mine/packages`，由 `formal_math/.lake/packages` 软链指向；未写金源缓存，未从源码重编 Mathlib。

## 2. 总体做法

1. **保序不变背书与入账**：新建 `formal_lab/ChanLab/Proved/Tower/WiderInvariance.lean`，复用 `RowInvariance.lean` 与 `Invariance.lean` 的严格保序嵌入工具（`Seg.mapEmb`、`Center.window?_mapEmb`、`winners_mapEmb`、`confirmed_mapEmb`），依次证明 5 条无前提定理并按 `name` 排序入 `formal_lab/ledger.jsonl`（`topic: "Tower"`，`source: "#2634 更宽确认出题"`）：
   - `ChanLab.Tower.isShortThreeBreak_mapEmb`
   - `ChanLab.Tower.widerConfirmed_mapEmb`
   - `ChanLab.Tower.widerConfirmedWalk_mapEmb`
   - `ChanLab.Tower.widerConfirmedRow_mapEmb`
   - `ChanLab.Tower.widerConfirmedRow_and_confirmedRow_mapEmb`（用于跨首元合取属性 `WiderOnlyW7+0`、`WiderOnlyW8+0`）
2. **塔首元白名单与 `memo` 等价注释**：在 `formal_lab/tools/sm_mine.py` 中扩展 `TOWER_HEAD`，纳入 `(ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take w)).head?` 形态并保持单一捕获组 `(\d+)` 与 `re.ASCII`；同步收紧 `MEMO_REST` 为 `re.ASCII` 并拦截含空字节的 `memo` 命题；改写 `TOWER_HEAD` 与 `MEMO_REST` 上方的三条等价前提注释，明确新首元的稠密序型不变性由 `ChanLab.Tower.widerConfirmedRow_mapEmb` 保证。其余 `memo` 校验（白名单、窗口不超过 `span[1]`、窗口不超过 14）全部保持不放松。
3. **新增更宽确认属性表**：新建 `formal_lab/tools/smallmodel/tower_wider.json`（7 个属性，不改动 `tower.json` 与 `local.json`），全部镜像不变、标 `"memo": true`、`w ≤ 8`，背书全部指向第 1 步定理。
4. **修复分片报错覆盖**：先复现长度 7 分片报错被 `io.UnsupportedOperation: read` 覆盖的问题，再将 `formal_lab/tools/sm.py` 中 `run_shard` 打开分片输出文件的模式由 `"wb"` 改为 `"w+b"`，与不分片路径一致。
5. **全量联合出题**：在 `--len 3..9` 上联合 `local.json`、`tower.json`、`tower_wider.json` 跑通完整 `mine`（未退回 `3..8`），并对生成的 `Candidates.lean` 完成独立类型检查（退出码 0）。
6. **扩展自测**：在 `formal_lab/tools/sm.py` 的 `tower_selftest` 中新增 `widerConfirmedRow` 长度 6 与长度 7 上 `memo` 与非 `memo` 对象表逐字节一致、违规 `memo` 拦截、手算折线 `[0,2,1,4,3]` / `[0,1,0,1,0]` 与 `#eval` 一致、长度 7 分片失败暴露 Lean 原始诊断等全部自测项。
7. **文档补充**：在 `formal_lab/README.md`「就级别出题」一节补充 `tower_wider.json` 逐项含义、可直接照抄运行的命令行，以及窗口起点与前缀延长边界两条阅读注意。

## 3. 属性表 `tower_wider.json` 逐项说明与预算理由

| 属性 ID | 窗口 `w` | `span` | `priority` | `dual` | `memo` | `backed_by` | 语义 |
| --- | ---: | --- | ---: | --- | --- | --- | --- |
| `WiderConfW4+0` | 4 | `[0, 4]` | 9 | 自身 | `true` | `ChanLab.Tower.widerConfirmedRow_mapEmb` | 位置 `i` 起 4 段窗口上 `widerConfirmedRow` 首元非空（即第一块经更宽条件确认） |
| `WiderConfW5+0` | 5 | `[0, 5]` | 9 | 自身 | `true` | `ChanLab.Tower.widerConfirmedRow_mapEmb` | 位置 `i` 起 5 段窗口上第一块经更宽条件确认 |
| `WiderConfW6+0` | 6 | `[0, 6]` | 9 | 自身 | `true` | `ChanLab.Tower.widerConfirmedRow_mapEmb` | 位置 `i` 起 6 段窗口上第一块经更宽条件确认 |
| `WiderConfW7+0` | 7 | `[0, 7]` | 9 | 自身 | `true` | `ChanLab.Tower.widerConfirmedRow_mapEmb` | 位置 `i` 起 7 段窗口上第一块经更宽条件确认 |
| `WiderConfW8+0` | 8 | `[0, 8]` | 9 | 自身 | `true` | `ChanLab.Tower.widerConfirmedRow_mapEmb` | 位置 `i` 起 8 段窗口上第一块经更宽条件确认 |
| `WiderOnlyW7+0` | 7 | `[0, 7]` | 14 | 自身 | `true` | `ChanLab.Tower.widerConfirmedRow_and_confirmedRow_mapEmb` | 位置 `i` 起 7 段窗口上经更宽条件确认但原 `confirmedRow` 不确认 |
| `WiderOnlyW8+0` | 8 | `[0, 8]` | 14 | 自身 | `true` | `ChanLab.Tower.widerConfirmedRow_and_confirmedRow_mapEmb` | 位置 `i` 起 8 段窗口上经更宽条件确认但原 `confirmedRow` 不确认 |

### 窗口与条目预算理由

- 总额控制在 7 个（不超过 8 个上限），最大窗口 `w = 8`（不超过 `span = [0, 8]`，从而在 `--len 3..9` 上全部满足默认两长度门槛）。
- 窗口 4 至 7 一一对齐 `tower.json` 的 `CarryStableW4+0` 至 `CarryStableW7+0`，用于直接复现 `widerConfirmedRow_stable` 在各窗口的实例；窗口 7 与 8 一一对齐 `CarryConfW7+0` 与 `CarryConfW8+0`，用于复现 `confirmedRow_prefix_widerConfirmedRow` 并对比原确认与更宽确认的覆盖差。
- 窗口 4 至 6 上原 `confirmedRow` 恒为空（最早的原确认出现在 7 段），因此只为窗口 7 与 8 设 `WiderOnlyW7+0` 与 `WiderOnlyW8+0`，不再为 4 至 6 重复设置明显与 `WiderConfW4..6+0` 重合的差集属性；且 `WiderOnlyW7/W8` 复用了已缓存在 `memo` 里的 `widerConfirmedRow` 与 `confirmedRow` 首元，不增加额外塔求值开销。

## 4. 分片报错的复现与修复

### 复现（修复前）

在长度 7 上构造只含未定义标识符 `noSuchShardDiagIdent` 的临时属性文件，调用 `sm.object_table(..., {7: order_type_count(7)}, ...)` 触发分片路径。`run_shard` 原代码以 `shard_path.open("wb")` 打开输出文件交给 `lean.lean(..., output=sink)`；当 Lean 编译失败返回非零退出码时，`Lean.run` 尝试对 `output` 执行 `output.seek(...)` 和 `output.read()` 读取 stdout 诊断，立刻抛出：

```text
EXCEPTION_TYPE=UnsupportedOperation
EXCEPTION_MSG=read
```

原始的 Lean 编译报错被完全掩盖，主控无法定位哪条属性或哪个分片失败。

### 修复与验证

将 `formal_lab/tools/sm.py` 第 999 行 `run_shard` 中的 `with shard_path.open("wb") as sink:` 改为 `with shard_path.open("w+b") as sink:`，与不分片路径第 963 行 `with path.open("w+b") as output:` 保持完全一致。

修复后重跑同一复现脚本，抛出 `ValueError` 并直接返回 Lean 原始诊断：

```text
EXCEPTION_TYPE=ValueError
EXCEPTION_MSG=lake 退出 1：
.../SM....lean:...: error(lean.unknownIdentifier): Unknown identifier `noSuchShardDiagIdent`
```

成功路径的合并逻辑（按分片顺序 `shard_path.open("rb")` 读取首行背书并 `shutil.copyfileobj` 拼回）未做任何改动，且已由 `sm.py selftest` 的长度 6 与长度 7 `memo` 对拍验证逐字节一致。

## 5. 联合出题读数（`--len 3..9`）

运行命令：

```sh
python3 -I formal_lab/tools/sm.py mine \
  --len 3..9 \
  --local formal_lab/tools/smallmodel/local.json \
  --local formal_lab/tools/smallmodel/tower.json \
  --local formal_lab/tools/smallmodel/tower_wider.json \
  --import ChanLab.Proved.Tower.RowInvariance \
  --import ChanLab.Proved.Tower.WiderInvariance \
  --out /var/tmp/fm-pre-2634-wider-mine/mine39
```

`--len 3..9` 完整跑通，无需退回 `3..8`。生成文件大小均远小于 1 MiB（`summary.json` 823 B，`always.json` 2.3 KiB，`classes.json` 7.0 KiB，`basis.txt` 280 KiB，`Candidates.lean` 145 KiB），已全部完整复制到任务目录与镜像，无需裁切。`Candidates.lean` 经 `(cd formal_lab && lake env lean /var/tmp/fm-pre-2634-wider-mine/mine39/Candidates.lean)` 类型检查退出码为 0。

### 5.1 总体统计、耗时与 #2687 基线对照

| 指标 | 本次（含 `tower_wider.json`，3..9） | #2687 基线（`local` + `tower`，3..9） | 变化 |
| --- | ---: | ---: | ---: |
| 属性总数 / 有背书属性数 | 117 / 89 | 110 / 82 | +7 / +7 |
| 对象表体积（bytes） | 737,187,396（703 MiB） | 708,354,672（676 MiB） | +28.8 MiB |
| 对象表耗时（`object_seconds`） | 3432.758 s（57m13s） | 2325.041 s（38m45s） | +1107.7 s |
| 挖掘与约简耗时（`mining_seconds`） | 12.061 s | 8.707 s | +3.4 s |
| 探针耗时（`probe_seconds`） | 182.730 s（3m03s） | 173.443 s（2m53s） | +9.3 s |
| 总墙钟耗时 | 1h00m28s | 约 42m | +18m |
| `always.json` 条数（全为 `qualified: true`） | 14 | 14 | 0 |
| 候选规则数（蕴含 / 等价） | 18,698（18,558 / 140） | 15,786 | +2,912 |
| 等价类数 | 34 | 34 | 0 |
| **基总条数** | **308** | **278** | **+30** |
| 基分类：等价式（`equivalence`） | 54 | 44 | +10 |
| 基分类：单前件蕴含（`implication_1`） | 140 | 128 | +12 |
| 基分类：双前件蕴含（`implication_2`） | 114 | 106 | +8 |
| 探针命中（`exact?` / `intro_simp_all`） | 5（4 / 1） | 5（4 / 1） | 0 |

说明：

- 本次基中含有新属性（7 个 `Wider*` 之一）的规则共 **42 条**（等价 16 条、单前件 12 条、双前件 14 条）。
- 含新属性规则数（42）大于基净增数（+30）的原因是：`WiderConfW4+0` 的 `priority` 为 9，高于原 `CarryHasW4+0` 的 10，因此 `WiderConfW4+0` 取代 `CarryHasW4+0` 成为 `!Seed+1` 正向等价类的代表元，接管了原有 12 条等价式与蕴含式的表述；其余 30 条为新增关系（主要是 `WiderConfW4/5/6`、`WiderOnlyW7/8` 并入 `!Seed+1` 等价类的新等价边，以及 `WiderConfW7+0`、`WiderConfW8+0` 独立形成的新蕴含边）。
- 对象表耗时比 #2687 略高（57m vs 39m），主要因新增了 5 个窗口长度（4..8）的 `widerConfirmedRow` 首元缓存与求值，且机器同时有并行工位在运行。

### 5.2 新属性的等价类塌缩与定义还原

从 `classes.json` 与 `basis.jsonl` 读出两条清晰结构：

1. **5 个新属性精确塌缩入 `!Seed+1` 等价类**：
   `WiderConfW4+0`、`WiderConfW5+0`、`WiderConfW6+0`、`WiderOnlyW7+0`、`WiderOnlyW8+0` 全部与 `CarryHasW4+0`、`CarryLen3W6+0`、`CarryLen3W7+0`、`!Seed+1` 同属一个等价类。原因在于：
   - 在折线上，首三段成核且第 4 段脱核（`isShortThreeBreak xs 0 3`）恰等价于第 1 至 3 段不成核（`!Seed+1`）；
   - 在 4 至 6 段窗口上，原 `confirmedRow` 恒为空，因此 `widerConfirmedRow` 非空当且仅当 `isShortThreeBreak`；
   - 在 7 至 8 段窗口上，原 `confirmed` 要求 `carryScore = some 2` 或 9 段封顶，与 `j = 3` 的普通块（`carryScore = some 0`）互斥，因此 `WiderOnlyW7/8` 也精确等价于 `isShortThreeBreak`，即 `!Seed+1`。
2. **`WiderConfW7+0` 与 `WiderConfW8+0` 独立存在，基自动还原出析取定义**：
   对 `w = 7`，基中同时包含三条规则：`!Seed+1 → WiderConfW7+0`、`!WiderConfW7+0 → !CarryConfW7+0`（逆否即 `CarryConfW7+0 → WiderConfW7+0`）、`!CarryConfW7+0 ∧ Seed+1 → !WiderConfW7+0`（逆否即 `WiderConfW7+0 → CarryConfW7+0 ∨ !Seed+1`），三者合起来在代数上精确还原了 `WiderConfW7+0 ↔ CarryConfW7+0 ∨ !Seed+1`；`w = 8` 上同样出现完全对应的三条基规则。

### 5.3 已知定理复现核对

全部 6 条目标实例均未因常值进入 `always.json`，且全部在 3..9 穷举中被精确复现（部分直接以逆否规范形落在基中，其余被约简工具沿等价类与传递链导出）：

| 目标实例 | 对应定理 | 状态 | 规范形 / 推出规则（来自 `basis.jsonl` 与 `candidates.jsonl`） | 支持数（3..9） | 段数覆盖 |
| --- | --- | --- | --- | ---: | --- |
| `WiderConfW4+0 → CarryStableW4+0` | `widerConfirmedRow_stable`（`w=4`） | 被约简掉（由等价类与基中逆否导出） | 经 `sm_iff_pSeed_p1_to_nWiderConfW4_p0`（`Seed+1 ↔ !WiderConfW4+0`）与基规则 `sm_implies_nCarryStableW4_p0_to_pSeed_p1`（`!CarryStableW4+0 → Seed+1`）推出 | 624,274 | 5..9 |
| `WiderConfW5+0 → CarryStableW5+0` | `widerConfirmedRow_stable`（`w=5`） | 被约简掉 | 经 `sm_iff_pSeed_p1_to_nWiderConfW5_p0`（`Seed+1 ↔ !WiderConfW5+0`）、`sm_implies_nCarryStableW5_p0_to_pExtendsWith_p1`（`!CarryStableW5+0 → ExtendsWith+1`）与 `sm_implies_nSeed_p0_to_nExtendsWith_p0`（平移至 `+1`：`!Seed+1 → !ExtendsWith+1`）推出 | 511,104 | 6..9 |
| `WiderConfW6+0 → CarryStableW6+0` | `widerConfirmedRow_stable`（`w=6`） | 被约简掉 | 经 `sm_iff_pSeed_p1_to_nWiderConfW6_p0`、`sm_implies_nCarryStableW6_p0_to_pNoCapHasW7_p0`、`sm_implies_nCarryEqNoCapW6_p0_to_nNoCapHasW7_p0`、`sm_implies_nSeed_p1_to_nCarryEqNoCapW6_p0` 推出 | 368,624 | 7..9 |
| `WiderConfW7+0 → CarryStableW7+0` | `widerConfirmedRow_stable`（`w=7`） | **直接留在基里（逆否规范形）** | `sm_implies_nCarryStableW7_p0_to_nWiderConfW7_p0`（`!CarryStableW7+0 → !WiderConfW7+0`） | 607,174 | 8..9 |
| `CarryConfW7+0 → WiderConfW7+0` | `confirmedRow_prefix_widerConfirmedRow`（`w=7`） | **直接留在基里（逆否规范形）** | `sm_implies_nWiderConfW7_p0_to_nCarryConfW7_p0`（`!WiderConfW7+0 → !CarryConfW7+0`） | 554,164 | 7..9 |
| `CarryConfW8+0 → WiderConfW8+0` | `confirmedRow_prefix_widerConfirmedRow`（`w=8`） | **直接留在基里（逆否规范形）** | `sm_implies_nWiderConfW8_p0_to_nCarryConfW8_p0`（`!WiderConfW8+0 → !CarryConfW8+0`） | 729,620 | 8..9 |
| 附：`CarryConfW7+0 → CarryStableW7+0` | 原 `confirmedRow` 稳定（`w=7`） | 被约简掉 | 经 `sm_implies_pCarryConfW7_p0_to_nCarryStableW6_p0`（`CarryConfW7+0 → !CarryStableW6+0`）与 `sm_implies_nCarryStableW6_p0_to_pCarryStableW7_p0`（`!CarryStableW6+0 → CarryStableW7+0`）推出 | 367,612 | 8..9 |
| 附：`WiderOnlyW7+0 → CarryStableW7+0` | 3 段脱核独立稳定（`w=7`） | 被约简掉 | 经 `sm_iff_pSeed_p1_to_nWiderOnlyW7_p0` 与 `sm_implies_nCarryStableW7_p0_to_pSeed_p1` 推出 | 239,562 | 8..9 |

### 5.4 更宽稳定条件候选全表与缠论解读

检索 `basis.jsonl` 中所有后件为正的「加长不变」（`CarryStableW4+0`、`CarryStableW5+0`、`CarryStableW6+0`、`CarryStableW7+0`，含通过等价类 `!CarryLen5W6+0 ↔ CarryStableW5+0` 以及逆否形式 `!CarryStableW*+0` 位于前件的规则），并排除前件含原确认（`CarryConfW7/8+0`）或更宽确认（`WiderConfW4..8+0`、`WiderOnlyW7/8+0` 及同等价类文字 `!Seed+1` 等）的规则，共得到 **67 条唯一基规则（74 条定向读法，其中 7 条同时含两个 `CarryStableW*` 文字而给出两个定向读法）**。

为区分「真稳定」与「空块平庸稳定 / 单步窗口效应」，我们在 8 段全量对象表上逐条统计了「窗口 `w` 确实已有第一块（非 `none = none`）且尚未被 `WiderConfW{w}+0` 覆盖」的见证数，并对全部有实块见证的规则抽样延长至 9 至 11 段用 Lean 求值器实测是否被后续段改写，结果自然分为三层：

- **第一层（表序号 1 至 7，共 7 条定向读法 / 7 条基规则）：真正超出 `widerConfirmed` 且延长至 11 段仍无一例破块的稳定条件，全部对应「带 1 段进入段的 3 段极短脱核块（`seed = 1`）」**。
- **第二层（表序号 8 至 43，共 36 条定向读法 / 33 条基规则）：在 `w → w+1` 上成立的 1 步窗口稳定，对 `Seed+0` 普通块在延长到 9 至 11 段后均可构造反例破块**。
- **第三层（表序号 44 至 74，共 31 条定向读法 / 27 条基规则）：空块平庸稳定（`none = none`）或实块全部落入 `WiderConf` 内部**。

#### 完整候选清单（全部 74 条定向读法 / 67 条唯一基规则）

| 序号 | 形态 | 稳定形式（前件 -> 后件） | 基规则 ID | 支持数（3..9） | 段数覆盖 | 8 段实块分类 |
| --- | --- | --- | --- | ---: | --- | --- |
| 1 | 逆否 | `!Break4Down+0 ∧ LeavesDown+1 → CarryStableW7+0` | `sm_implies_nBreak4Down_p0_and_nCarryStableW7_p0_to_nLeavesDown_p1` | 699470 | 8..9 | 实块超出WiderConf(仅seed=1, 8段299例, 11段无破) |
| 2 | 直接 | `!CarryEqNoCapW6+0 → CarryStableW7+0` | `sm_implies_nCarryEqNoCapW6_p0_to_pCarryStableW7_p0` | 248692 | 8..9 | 实块超出WiderConf(仅seed=1, 8段598例, 11段无破) |
| 3 | 逆否 | `!NoCapHasW7+0 → CarryStableW6+0` | `sm_implies_nCarryStableW6_p0_to_pNoCapHasW7_p0` | 1095404 | 7..9 | 实块超出WiderConf(仅seed=1, 8段598例, 11段无破) |
| 4 | 逆否 | `!Break4Down+0 ∧ LeavesDown+1 → CarryStableW6+0` | `sm_implies_nBreak4Down_p0_and_nCarryStableW6_p0_to_nLeavesDown_p1` | 818322 | 7..9 | 实块超出WiderConf(仅seed=1, 8段299例, 11段无破) |
| 5 | 逆否 | `!NoCapHasW6+0 → CarryStableW5+0` | `sm_implies_nCarryStableW5_p0_to_pNoCapHasW6_p0` | 7170116 | 6..9 | 实块超出WiderConf(仅seed=1, 8段598例, 11段无破) |
| 6 | 逆否 | `!NoCapHasW7+0 → CarryStableW5+0` | `sm_implies_nCarryStableW5_p0_to_pNoCapHasW7_p0` | 4844056 | 7..9 | 实块超出WiderConf(仅seed=1, 8段598例, 11段无破) |
| 7 | 逆否(等价) | `!LeavesDown+2 ∧ GapUp2+0 → CarryStableW5+0` | `sm_implies_nLeavesDown_p2_and_pCarryLen5W6_p0_to_nGapUp2_p0` | 562412 | 6..9 | 实块超出WiderConf(仅seed=1, 8段299例, 11段无破) |
| 8 | 逆否 | `!NoCapStableW6+0 → CarryStableW7+0` | `sm_implies_nCarryStableW7_p0_to_pNoCapStableW6_p0` | 703702 | 8..9 | 实块超出WiderConf(8段14038例: seed0=13426/seed1=612, 延长可破) |
| 9 | 逆否 | `!Break4Down+0 ∧ LeavesDown+3 → CarryStableW7+0` | `sm_implies_nBreak4Down_p0_and_nCarryStableW7_p0_to_nLeavesDown_p3` | 699470 | 8..9 | 实块超出WiderConf(8段2318例: seed0=2137/seed1=181, 延长可破) |
| 10 | 逆否 | `!LeavesDown+3 ∧ Break4Down+0 → CarryStableW7+0` | `sm_implies_nCarryStableW7_p0_and_nLeavesDown_p3_to_nBreak4Down_p0` | 699470 | 8..9 | 实块超出WiderConf(8段480例: seed0=480/seed1=0, 延长可破) |
| 11 | 直接 | `!CarryStableW6+0 → CarryStableW7+0` | `sm_implies_nCarryStableW6_p0_to_pCarryStableW7_p0` | 652178 | 8..9 | 实块超出WiderConf(8段14038例: seed0=13426/seed1=612, 延长可破) |
| 12 | 逆否 | `ExtendsWith+3 ∧ NoCapHasW5+0 → CarryStableW7+0` | `sm_implies_nCarryStableW7_p0_and_pExtendsWith_p3_to_nNoCapHasW5_p0` | 384676 | 8..9 | 实块超出WiderConf(8段960例: seed0=960/seed1=0, 延长可破) |
| 13 | 逆否 | `!Contains1+0 ∧ LeavesDown+1 → CarryStableW7+0` | `sm_implies_nCarryStableW7_p0_and_nContains1_p0_to_nLeavesDown_p1` | 357650 | 8..9 | 实块超出WiderConf(8段503例: seed0=204/seed1=299, 延长可破) |
| 14 | 逆否 | `!WiderConfW8+0 ∧ CarryLen5W6+0 → CarryStableW7+0` | `sm_implies_nCarryStableW7_p0_and_nWiderConfW8_p0_to_nCarryLen5W6_p0` | 353544 | 8..9 | 实块超出WiderConf(8段908例: seed0=602/seed1=306, 延长可破) |
| 15 | 逆否 | `!CarryConfW8+0 ∧ Break4Down+0 → CarryStableW7+0` | `sm_implies_nCarryConfW8_p0_and_nCarryStableW7_p0_to_nBreak4Down_p0` | 341694 | 8..9 | 实块超出WiderConf(8段510例: seed0=510/seed1=0, 延长可破) |
| 16 | 逆否 | `!Seed+2 ∧ !WiderConfW8+0 → CarryStableW7+0` | `sm_implies_nCarryStableW7_p0_and_nSeed_p2_to_pWiderConfW8_p0` | 341694 | 8..9 | 实块超出WiderConf(8段1618例: seed0=1020/seed1=598, 延长可破) |
| 17 | 逆否 | `CarryEqSame0W6+0 ∧ CarryHasW7+0 → CarryStableW7+0` | `sm_implies_nCarryStableW7_p0_and_pCarryEqSame0W6_p0_to_nCarryHasW7_p0` | 250594 | 8..9 | 实块超出WiderConf(8段612例: seed0=0/seed1=612, 延长可破) |
| 18 | 逆否 | `!ExtendsWith+3 ∧ !WiderConfW8+0 → CarryStableW7+0` | `sm_implies_nCarryStableW7_p0_and_nExtendsWith_p3_to_pWiderConfW8_p0` | 248504 | 8..9 | 实块超出WiderConf(8段5348例: seed0=4680/seed1=668, 延长可破) |
| 19 | 逆否 | `!ExtendsWith+2 ∧ Contains2+3 → CarryStableW7+0` | `sm_implies_nCarryStableW7_p0_and_nExtendsWith_p2_to_nContains2_p3` | 244376 | 8..9 | 实块超出WiderConf(8段936例: seed0=560/seed1=376, 延长可破) |
| 20 | 逆否 | `!ExtendsWith+2 ∧ ExtendsWith+3 → CarryStableW7+0` | `sm_implies_nCarryStableW7_p0_and_nExtendsWith_p2_to_nExtendsWith_p3` | 244376 | 8..9 | 实块超出WiderConf(8段1552例: seed0=960/seed1=592, 延长可破) |
| 21 | 逆否 | `CarryStableW4+0 ∧ NoCapStableW6+0 → CarryStableW6+0` | `sm_implies_nCarryStableW6_p0_and_pCarryStableW4_p0_to_nNoCapStableW6_p0` | 5364104 | 7..9 | 实块超出WiderConf(8段18232例: seed0=14158/seed1=4074, 延长可破) |
| 22 | 直接 | `!CarryStableW5+0 → CarryStableW6+0` | `sm_implies_nCarryStableW5_p0_to_pCarryStableW6_p0` | 1095404 | 7..9 | 实块超出WiderConf(8段18232例: seed0=14158/seed1=4074, 延长可破) |
| 23 | 逆否 | `!Seed+3 → CarryStableW6+0` | `sm_implies_nCarryStableW6_p0_to_pSeed_p3` | 1095404 | 7..9 | 实块超出WiderConf(8段12728例: seed0=8654/seed1=4074, 延长可破) |
| 24 | 逆否 | `!CarryEqSame0W6+0 ∧ GapDown2+0 → CarryStableW6+0` | `sm_implies_nCarryEqSame0W6_p0_and_nCarryStableW6_p0_to_nGapDown2_p0` | 1075756 | 7..9 | 实块超出WiderConf(8段2336例: seed0=0/seed1=2336, 延长可破) |
| 25 | 逆否 | `!Break4Down+0 ∧ ExpansionDown+0 → CarryStableW6+0` | `sm_implies_nBreak4Down_p0_and_nCarryStableW6_p0_to_nExpansionDown_p0` | 818322 | 7..9 | 实块超出WiderConf(8段2752例: seed0=2752/seed1=0, 延长可破) |
| 26 | 逆否 | `!CarryStableW7+0 → CarryStableW6+0` | `sm_implies_nCarryStableW6_p0_to_pCarryStableW7_p0` | 652178 | 8..9 | 实块超出WiderConf(8段17716例: seed0=13948/seed1=3768, 延长可破) |
| 27 | 逆否 | `!CarryStableW4+0 ∧ LeavesDown+3 → CarryStableW6+0` | `sm_implies_nCarryStableW4_p0_and_nCarryStableW6_p0_to_nLeavesDown_p3` | 554164 | 7..9 | 实块超出WiderConf(8段229例: seed0=226/seed1=3, 延长可破) |
| 28 | 逆否 | `!CarryStableW4+0 ∧ !ExtendsWith+3 → CarryStableW6+0` | `sm_implies_nCarryStableW4_p0_and_nCarryStableW6_p0_to_pExtendsWith_p3` | 554164 | 7..9 | 实块超出WiderConf(8段458例: seed0=452/seed1=6, 延长可破) |
| 29 | 逆否 | `!CarryStableW4+0 ∧ !WiderConfW7+0 → CarryStableW6+0` | `sm_implies_nCarryStableW4_p0_and_nCarryStableW6_p0_to_pWiderConfW7_p0` | 554164 | 7..9 | 实块超出WiderConf(8段2010例: seed0=1412/seed1=598, 延长可破) |
| 30 | 逆否 | `GapDown2+0 ∧ NoCapStableW6+0 → CarryStableW6+0` | `sm_implies_nCarryStableW6_p0_and_pGapDown2_p0_to_nNoCapStableW6_p0` | 222248 | 7..9 | 实块超出WiderConf(8段2336例: seed0=0/seed1=2336, 延长可破) |
| 31 | 逆否 | `LeavesDown+3 ∧ NoCapStableW6+0 → CarryStableW6+0` | `sm_implies_nCarryStableW6_p0_and_pLeavesDown_p3_to_nNoCapStableW6_p0` | 128476 | 7..9 | 实块超出WiderConf(8段229例: seed0=226/seed1=3, 延长可破) |
| 32 | 逆否 | `Contains1+1 ∧ Seed+3 → CarryStableW5+0` | `sm_implies_nCarryStableW5_p0_and_pContains1_p1_to_nSeed_p3` | 4474816 | 6..9 | 实块超出WiderConf(8段15248例: seed0=14650/seed1=598, 延长可破) |
| 33 | 逆否 | `!CarryStableW6+0 → CarryStableW5+0` | `sm_implies_nCarryStableW5_p0_to_pCarryStableW6_p0` | 1095404 | 7..9 | 实块超出WiderConf(8段20392例: seed0=20392/seed1=0, 延长可破) |
| 34 | 逆否 | `!ExtendsWith+1 → CarryStableW5+0` | `sm_implies_nCarryStableW5_p0_to_pExtendsWith_p1` | 1022208 | 6..9 | 实块超出WiderConf(8段12962例: seed0=12364/seed1=598, 延长可破) |
| 35 | 直接(等价) | `!CarryStableW4+0 → CarryStableW5+0` | `sm_implies_nCarryStableW4_p0_to_nCarryLen5W6_p0` | 851608 | 6..9 | 实块超出WiderConf(8段22402例: seed0=21804/seed1=598, 延长可破) |
| 36 | 逆否 | `!Contains1+1 ∧ !ExtRunGe5+0 → CarryStableW5+0` | `sm_implies_nCarryStableW5_p0_and_nContains1_p1_to_pExtRunGe5_p0` | 788196 | 6..9 | 实块超出WiderConf(8段7154例: seed0=7154/seed1=0, 延长可破) |
| 37 | 逆否(等价) | `!Contains2+3 ∧ Contains1+3 → CarryStableW5+0` | `sm_implies_nContains2_p3_and_pCarryLen5W6_p0_to_nContains1_p3` | 715000 | 6..9 | 实块超出WiderConf(8段9186例: seed0=8964/seed1=222, 延长可破) |
| 38 | 逆否 | `!Up+0 ∧ BreakW7Up+0 → CarryStableW5+0` | `sm_implies_nCarryStableW5_p0_and_nUp_p0_to_nBreakW7Up_p0` | 562896 | 7..9 | 实块超出WiderConf(8段10902例: seed0=10902/seed1=0, 延长可破) |
| 39 | 逆否(等价) | `LeavesDown+3 → CarryStableW5+0` | `sm_implies_pCarryLen5W6_p0_to_nLeavesDown_p3` | 532744 | 7..9 | 实块超出WiderConf(8段229例: seed0=226/seed1=3, 延长可破) |
| 40 | 逆否(等价) | `!Break5Down+0 ∧ ExpansionDown+0 → CarryStableW5+0` | `sm_implies_nBreak5Down_p0_and_pCarryLen5W6_p0_to_nExpansionDown_p0` | 494358 | 6..9 | 实块超出WiderConf(8段10902例: seed0=10902/seed1=0, 延长可破) |
| 41 | 逆否(等价) | `!ExtendsWith+3 ∧ ExpansionDown+0 → CarryStableW5+0` | `sm_implies_nExtendsWith_p3_and_pCarryLen5W6_p0_to_nExpansionDown_p0` | 360552 | 7..9 | 实块超出WiderConf(8段226例: seed0=226/seed1=0, 延长可破) |
| 42 | 逆否(等价) | `!ExtendsWith+3 ∧ ExtendsWith+2 → CarryStableW5+0` | `sm_implies_nExtendsWith_p3_and_pCarryLen5W6_p0_to_nExtendsWith_p2` | 360552 | 7..9 | 实块超出WiderConf(8段224例: seed0=224/seed1=0, 延长可破) |
| 43 | 直接(等价) | `!Break5Down+0 ∧ BreakW7Down+0 → CarryStableW5+0` | `sm_implies_nBreak5Down_p0_and_pBreakW7Down_p0_to_nCarryLen5W6_p0` | 313956 | 7..9 | 实块超出WiderConf(8段10902例: seed0=10902/seed1=0, 延长可破) |
| 44 | 逆否 | `ExtRunGe8+0 → CarryStableW7+0` | `sm_implies_nCarryStableW7_p0_to_nExtRunGe8_p0` | 2432042 | 8..9 | 空块平庸稳定(none=none) |
| 45 | 直接 | `!CarryHasW7+0 → CarryStableW6+0` | `sm_implies_nCarryHasW7_p0_to_pCarryStableW6_p0` | 4462736 | 7..9 | 空块平庸稳定(none=none) |
| 46 | 逆否 | `ExtRunGe7+0 → CarryStableW6+0` | `sm_implies_nCarryStableW6_p0_to_nExtRunGe7_p0` | 4126104 | 7..9 | 空块平庸稳定(none=none) |
| 47 | 逆否 | `ExtRunGe8+0 → CarryStableW6+0` | `sm_implies_nCarryStableW6_p0_to_nExtRunGe8_p0` | 2432042 | 8..9 | 空块平庸稳定(none=none) |
| 48 | 直接 | `!CarryHasW6+0 → CarryStableW5+0` | `sm_implies_nCarryHasW6_p0_to_pCarryStableW5_p0` | 6643896 | 6..9 | 空块平庸稳定(none=none) |
| 49 | 逆否 | `CoresOverlap+0 → CarryStableW5+0` | `sm_implies_nCarryStableW5_p0_to_nCoresOverlap_p0` | 6202612 | 6..9 | 空块平庸稳定(none=none) |
| 50 | 直接 | `!CarryHasW7+0 → CarryStableW5+0` | `sm_implies_nCarryHasW7_p0_to_pCarryStableW5_p0` | 4462736 | 7..9 | 空块平庸稳定(none=none) |
| 51 | 逆否 | `ExtRunGe7+0 → CarryStableW5+0` | `sm_implies_nCarryStableW5_p0_to_nExtRunGe7_p0` | 4126104 | 7..9 | 空块平庸稳定(none=none) |
| 52 | 逆否 | `ExtRunGe8+0 → CarryStableW5+0` | `sm_implies_nCarryStableW5_p0_to_nExtRunGe8_p0` | 2432042 | 8..9 | 空块平庸稳定(none=none) |
| 53 | 逆否 | `CarryEqSame0W6+0 → CarryStableW5+0` | `sm_implies_nCarryStableW5_p0_to_nCarryEqSame0W6_p0` | 952388 | 6..9 | 实块均落入WiderConf |
| 54 | 直接(等价) | `!CarryStableW7+0 ∧ !WiderConfW8+0 → CarryStableW5+0` | `sm_implies_nCarryStableW7_p0_and_nWiderConfW8_p0_to_nCarryLen5W6_p0` | 353544 | 8..9 | 空块平庸稳定(none=none) |
| 55 | 逆否 | `ExtRunGe5+0 → CarryStableW4+0` | `sm_implies_nCarryStableW4_p0_to_nExtRunGe5_p0` | 8611726 | 5..9 | 空块平庸稳定(none=none) |
| 56 | 直接 | `!CarryHasW6+0 → CarryStableW4+0` | `sm_implies_nCarryHasW6_p0_to_pCarryStableW4_p0` | 6643896 | 6..9 | 空块平庸稳定(none=none) |
| 57 | 逆否 | `CoresOverlap+0 → CarryStableW4+0` | `sm_implies_nCarryStableW4_p0_to_nCoresOverlap_p0` | 6202612 | 6..9 | 空块平庸稳定(none=none) |
| 58 | 逆否 | `Contains1+0 ∧ Seed+2 → CarryStableW4+0` | `sm_implies_nCarryStableW4_p0_and_pContains1_p0_to_nSeed_p2` | 5463888 | 5..9 | 实块均落入WiderConf |
| 59 | 直接 | `!CarryHasW7+0 → CarryStableW4+0` | `sm_implies_nCarryHasW7_p0_to_pCarryStableW4_p0` | 4462736 | 7..9 | 空块平庸稳定(none=none) |
| 60 | 逆否 | `ExtRunGe7+0 → CarryStableW4+0` | `sm_implies_nCarryStableW4_p0_to_nExtRunGe7_p0` | 4126104 | 7..9 | 空块平庸稳定(none=none) |
| 61 | 逆否 | `ExtRunGe8+0 → CarryStableW4+0` | `sm_implies_nCarryStableW4_p0_to_nExtRunGe8_p0` | 2432042 | 8..9 | 空块平庸稳定(none=none) |
| 62 | 逆否 | `!Contains1+3 → CarryStableW4+0` | `sm_implies_nCarryStableW4_p0_to_pContains1_p3` | 1110306 | 5..9 | 实块均落入WiderConf |
| 63 | 逆否 | `CarryEqSame0W6+0 → CarryStableW4+0` | `sm_implies_nCarryStableW4_p0_to_nCarryEqSame0W6_p0` | 952388 | 6..9 | 实块均落入WiderConf |
| 64 | 逆否 | `CarryLen5W6+0 → CarryStableW4+0` | `sm_implies_nCarryStableW4_p0_to_nCarryLen5W6_p0` | 851608 | 6..9 | 空块平庸稳定(none=none) |
| 65 | 逆否 | `!LeavesDown+1 ∧ GapDown2+0 → CarryStableW4+0` | `sm_implies_nCarryStableW4_p0_and_nLeavesDown_p1_to_nGapDown2_p0` | 742289 | 5..9 | 空块平庸稳定(none=none) |
| 66 | 逆否 | `!CarryStableW6+0 ∧ LeavesDown+3 → CarryStableW4+0` | `sm_implies_nCarryStableW4_p0_and_nCarryStableW6_p0_to_nLeavesDown_p3` | 554164 | 7..9 | 空块平庸稳定(none=none) |
| 67 | 逆否 | `!CarryStableW6+0 ∧ !ExtendsWith+3 → CarryStableW4+0` | `sm_implies_nCarryStableW4_p0_and_nCarryStableW6_p0_to_pExtendsWith_p3` | 554164 | 7..9 | 空块平庸稳定(none=none) |
| 68 | 逆否 | `!CarryStableW6+0 ∧ !WiderConfW7+0 → CarryStableW4+0` | `sm_implies_nCarryStableW4_p0_and_nCarryStableW6_p0_to_pWiderConfW7_p0` | 554164 | 7..9 | 空块平庸稳定(none=none) |
| 69 | 逆否 | `!Break4Down+0 ∧ ExpansionDown+0 → CarryStableW4+0` | `sm_implies_nBreak4Down_p0_and_nCarryStableW4_p0_to_nExpansionDown_p0` | 399718 | 6..9 | 实块均落入WiderConf |
| 70 | 逆否 | `CarryEqNoCapW6+0 ∧ GapDown2+0 → CarryStableW4+0` | `sm_implies_nCarryStableW4_p0_and_pCarryEqNoCapW6_p0_to_nGapDown2_p0` | 289196 | 6..9 | 空块平庸稳定(none=none) |
| 71 | 逆否 | `!CarryConfW8+0 ∧ Contains1+2 → CarryStableW4+0` | `sm_implies_nCarryConfW8_p0_and_nCarryStableW4_p0_to_nContains1_p2` | 27398 | 8..9 | 实块均落入WiderConf |
| 72 | 逆否 | `!CarryConfW8+0 ∧ ExtendsWith+1 → CarryStableW4+0` | `sm_implies_nCarryConfW8_p0_and_nCarryStableW4_p0_to_nExtendsWith_p1` | 27398 | 8..9 | 空块平庸稳定(none=none) |
| 73 | 逆否 | `!ExtendsWith+0 ∧ Contains1+2 → CarryStableW4+0` | `sm_implies_nCarryStableW4_p0_and_nExtendsWith_p0_to_nContains1_p2` | 22162 | 5..9 | 实块均落入WiderConf |
| 74 | 逆否 | `!ExtendsWith+0 ∧ ExtendsWith+1 → CarryStableW4+0` | `sm_implies_nCarryStableW4_p0_and_nExtendsWith_p0_to_nExtendsWith_p1` | 22162 | 5..9 | 空块平庸稳定(none=none) |

#### 最有内容的几条候选的缠论与机理分析

1. **真正发现的更宽无条件稳定候选（序号 1 至 7）：带进入段的 3 段极短脱核块（`seed = firstSeedFrom xs i = i + 1`）**
   - 代表规则：
     - `!CarryEqNoCapW6+0 → CarryStableW7+0`（直接进基，支持数 248,692，覆盖 8..9 段；8 段超出 `WiderConf` 的 598 例全部为 `!Seed+0` 且 `seed = 1`）；
     - `!NoCapHasW6+0 → CarryStableW5+0`（支持数 7,170,116，覆盖 6..9 段）与 `!NoCapHasW7+0 → CarryStableW5/6+0`（支持数 4,844,056 / 1,095,404，覆盖 7..9 段）；
     - `!Break4Down+0 ∧ LeavesDown+1 → CarryStableW6/7+0`（支持数 818,322 / 699,470，8 段 299 例纯向下 `seed = 1` 脱核）与 `!LeavesDown+2 ∧ GapUp2+0 → CarryStableW5+0`（支持数 562,412，8 段 299 例纯向上 `seed = 1` 脱核）。
   - **缠论与规则机理**：默认九段规则 `carryNineRule` 开启了 `searchLead = true`，允许首段作进入段、从 `seed = firstSeedFrom xs i` 起寻找第一中枢；而 `noCapRule` 关闭了 `searchLead`（只从 `i` 起成核）。因此 `!CarryEqNoCapW6+0` 与 `!NoCapHasW6/7+0` 在超出 `WiderConf` 的实块上精确筛出了「第 0 段为进入段（`!Seed+0`），第 1 至 3 段成核（`Seed+1`），第 4 段即离开该核（`!ExtendsWith+1`）」的 4 段块（`j = seed + 3 = 4`，例如 `[1, 0, 3, 2, 5, 4, 5, 0, 1]` 与 `[4, 5, 2, 3, 0, 1, 0, 1, 0]`）。
   - **为什么它应当无条件稳定**：现行 `WiderConfirm.lean` 中的 `isShortThreeBreak` 把起点写死在 `i`（`j == i + 3` 且检查 `Center.window? xs i (i + 3)`），没有覆盖 `seed = firstSeedFrom xs i > i` 的情形。但只要 `xs[seed..seed+2]` 成核且 `xs[seed+3]` 立即脱核（同时满足第 `seed+2` 与 `seed+3` 段共端交替），`WiderConfirm.lean` 中的论证原样适用：一切 `extra ≥ 1` 窗口均为空，且 `extra = 0` 的 3 段枢仍被时序门与 `firstShapeIndex?` 拦截，途径二恒为 `false`，九段封顶恒不成立，块尾 `j = seed + 3` 对任意前缀延长无条件稳定。这是本次出题直接挖出的一条可推广进 `widerConfirmed` 的真定理候选。

2. **单步窗口效应代表（序号 8 至 20 等）的缠论解释与 9 至 11 段反例**
   - **`!CarryStableW6+0 → CarryStableW7+0`（序号 11，支持数 652,178）与 `!NoCapStableW6+0 → CarryStableW7+0`（序号 8，支持数 703,702）**：当 6 段窗口无块、7 段窗口刚切出 `some 6`（6 段普通中枢块）时，8 段窗口上块尾 6 之后只剩 2 段，根本凑不够 3 段后枢，因此途径二不可能在 8 段触发，于是 7 → 8 步必然不变；但延长到 9 段后，后枢 `xs[6..8]` 成形并回拉扩展，即可把 `some 6` 改写为 `some 9`（Lean 实测反例 `[0, 12, 8, 12, 0, 8, 0, 4, 0, 1]`，`w=7` 时 `some 6`，`w=9` 时变为 `some 9`）。同理 `!CarryStableW4+0 → CarryStableW5+0` 与 `!CarryStableW5+0 → CarryStableW6+0` 也是「刚切出 `j` 段块后 1 步凑不够 3 段后枢」的几何滞后效应。
   - **`!CarryConfW8+0 ∧ Break4Down+0 → CarryStableW7+0`（序号 15，支持数 341,694）与 `!LeavesDown+3 ∧ Break4Down+0 → CarryStableW7+0`（序号 10，支持数 699,470）**：4 段中枢在第 5 段被向下破坏（`some 4`），若 8 段内尚未触发途径二确认（`!CarryConfW8+0`），则 7 → 8 步保持 `some 4`；但若后枢仍在继续延伸，继续延长到 11 段时后枢回拉触及前枢波动区间，就会触发途径二升级改写为 `some 11`（Lean 实测反例 `[8, 12, 8, 12, 0, 4, 0, 4, 0, 1, 0, 8]`：`xs[0..3]` 为 `[8,12]` 四段枢，后枢 `xs[4..6]` 为 `[0,4]`，第 8 段 `4→0` 未停延，第 11 段 `0→8` 向上回拉与前枢区间重叠，`walkRow` 从 `some 4` 改写为 `some 11`）。

3. **与并行工位（「后枢已停延的普通块稳定」）的交叉核对与窗口下界估计**
   - 在本轮 `w ≤ 8`、`local.json` 位移只含 `+0..+3` 的词汇下，没有出现覆盖 `Seed+0` 普通块且任意延长不破的规则，原因恰好对应「后枢已停延」的最小段数下界：
     - 对不在 `widerConfirmed` 内的最短 `seed = 0` 普通块（4 段块 `j = 4`，`xs[0..3]` 成核延伸、`xs[4]` 脱核），根据 `Center.departureIndex?`（检查 `[z.stop - 1, z.stop]`）：
       - 当 `k = z.stop - 1 = 3`（`extra = 1`）时，后枢最早起于 `n = k + 1 = 4`（占 `xs[4..6]`，到第 7 段结束），要观察到后枢「已停延」需要第 8 段离开后枢核（`!ExtendsWith+4`，跨度 `span = [0, 8]`，超出现行 `local.json` 的 `+0..+3` 位移范围）；要将其作为前件与「加长一段不变」对照，需 `CarryStableW8`（`span = [0, 9]`），满足两长度门槛需要 `--len 3..10`。
       - 当 `k = z.stop = 4`（或 5 段普通块 `j = 5`、或带 1 段进入段的 4 段普通块）时，后枢最早起于 `n = 5`（占 `xs[5..7]`，到第 8 段结束），后枢停延需要第 9 段（`!ExtendsWith+5`，`w = 9`），测单步稳定需 `CarryStableW9`（`span = [0, 10]`），两长度门槛需要 `--len 3..11`。
   - 另一方面，上面 11 段反例 `[8, 12, 8, 12, 0, 4, 0, 4, 0, 1, 0, 8]`（`some 4 → some 11`）恰是「4 段普通块在 8 段时后枢尚未停延、随后被途径二改写」的直接反面见证，从反方向印证了并行工位中「后枢已停延」这一条件的必要性。

## 6. 推送前自查命令与退出码

| 检查项 | 命令 | 退出码 | 结果摘要 |
| --- | --- | ---: | --- |
| 研究库与工具严格构建 | `cd formal_lab && MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail ChanLab ChanLabTools` | 0 | `Build completed successfully (1942 jobs).` |
| 台账核验（不改文件） | `python3 -I formal_lab/tools/lab.py admit --check` | 0 | `LAB GREEN OK 329`（新增 5 条，原 324 条） |
| 研究库自测 | `python3 -I formal_lab/tools/lab.py selftest` | 0 | `LAB SELFTEST GREEN 45/45` |
| 小模型工具自测（含新增项） | `python3 -I formal_lab/tools/sm.py selftest` | 0 | 全部 58 项通过，末行 `{"selftest":"通过"}` |
| 主线形式化零重编构建 | `cd formal_math && MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail` | 0 | `Build completed successfully (3984 jobs).`，零重编 |
| 新入账定理公理检查 | `cd formal_lab && lake env lean check_axioms.lean` | 0 | 仅含 `propext`、`Classical.choice`、`Quot.sound`（详见下文） |
| 生成 `Candidates.lean` 类型检查 | `cd formal_lab && lake env lean /var/tmp/fm-pre-2634-wider-mine/mine39/Candidates.lean` | 0 | 零报错零警告 |
| 推送前预检 | `python3 -I formal_math/verification/precheck/precheck.py "$PWD" adc6be8d8dfab8aeb031241f66b9a53e3ee05165 95f7a20748b29230124f8f7465a7abad230bf4e3 lab/tower-wider-mine` | 0 | `PRECHECK GREEN OK 95f7a20748b29230124f8f7465a7abad230bf4e3 role=-` |

新入账 5 条定理 `#print axioms` 原文输出：

```text
'ChanLab.Tower.isShortThreeBreak_mapEmb' depends on axioms: [propext, Quot.sound]
'ChanLab.Tower.widerConfirmed_mapEmb' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChanLab.Tower.widerConfirmedWalk_mapEmb' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChanLab.Tower.widerConfirmedRow_mapEmb' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChanLab.Tower.widerConfirmedRow_and_confirmedRow_mapEmb' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 7. 观察

1. **意外高价值发现（`seed = firstSeedFrom xs i` 推广）**：原本预期 3..9 上可能看不到「后枢已停延的普通块」之外的更宽稳定条件，但联合出题实际挖出了 7 条纯 `seed = 1` 的无条件稳定规则，直接暴露出 `WiderConfirm.lean` 中 `isShortThreeBreak` 只覆盖 `seed = i` 而未覆盖带进入段 `seed = firstSeedFrom xs i` 的缺口；后续如在 `WiderConfirm` 中把 `isShortThreeBreak` 推广到 `firstSeedFrom xs i`，即可一次性把这批 8 段 598 例（长度 9 上更多）纳入已证明的更宽确认条件。
2. **等价类代表元优先级**：`tower_wider.json` 给 `WiderConfW4..8+0` 设定 `priority = 9`（与 `tower.json` 的 `CarryConfW7/8+0` 相同，高于 `CarryHasW4+0` 的 10），使 `WiderConfW4+0` 取代 `CarryHasW4+0` 成为 `!Seed+1` 正向等价类的代表元，导致基中有 12 条既有规则改以 `WiderConfW4+0` 呈现，这是预期行为且在读数中已与净增 +30 条区分清楚。
3. **`TOWER_HEAD` 捕获组与空白兼容**：将 `widerConfirmedRow` 纳入 `TOWER_HEAD` 时，保持了窗口宽度作为唯一捕获组 `(\d+)`，与 `sm_mine.py` 和 `sm.py` 两处的既有解析接口完全兼容；同时对 `TOWER_HEAD` 和 `MEMO_REST` 加上 `re.ASCII` 并在 `load_local` 中显式拒绝 `memo` 命题含 `\x00`，堵住了非 ASCII 数字或内嵌空字节绕过白名单的边缘情形。
4. **推送路径说明**：OrbStack Linux 内部直连 GitHub 推送时遇到 GnuTLS 握手中断，改在 Mac 宿主机侧通过 OrbStack 挂载路径 `/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-2634-wider-mine/repo` 执行 `git push -u origin lab/tower-wider-mine` 一次成功，全程未触碰共享主检出 `/Users/silencehan/Projects/NewChanlun`。
5. **待续项与并行工位衔接**：无未解决阻塞项。若后续要在小模型上直接观测并行工位的「后枢已停延的普通块稳定」，建议在独立属性表中增加 `ExtendsWith+4` / `ExtendsWith+5`（或直接把「后枢已停延」写成单谓词并接入白名单或非 `memo` 属性），并在 `--len 3..10`（覆盖 `k=3, n=4`）或 `--len 3..11`（覆盖 `k=4, n=5`）上做定向验证。
