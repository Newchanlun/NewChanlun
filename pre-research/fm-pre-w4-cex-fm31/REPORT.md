# FM-31（#2650，M11 分型）陈述草稿反例先行核验报告

结论摘要：可冻结 7 条，须改 6 条，须删 0 条，建议追加 4 条。

本报告为票 #2650（仓库 `Newchanlun/NewChanlun`，FM-31，M11 分型）的非作者「反例先行」独立核验结果。基线主干提交为 `10cd29857b1805699638177e05324c6cf152c2e5`；任务书取自孤立分支 `pack/w4-stmts` 提交 `7f28d1fcf85f20355d3c71fc3e14ad79777c8774` 的 `pack/w4-stmts/briefs/CEX-FM-31.md`（SHA-256 `79118a69d52524d658b11aa1cf5b873e4e995d2674b426d012022a5b75dfac81`，核对一致）；未审草稿取自分支 `pack/w4-stmts` 提交 `321449b5d75e8ef9f8ff8d3aa1b494371d6b0e8f` 的 `Fm31Stmts.lean`（SHA-256 `8e018f10e550f3263ce87b7db1886ea254055c016ed07c4879d7d142ccf9fcc8`，核对一致）与 `Fm31Witnesses.lean`（SHA-256 `773424703239ae01061bc4e471b24310ca01ac62f43b83b661a123a4042db730`，核对一致）；另参考了起草报告 `pre-research/fm-pre-w4-draft-fm31/REPORT.md`（提交 `eda66454eb932fe6ed9e2b5459d24a81dff2e096`），但所有穷举与内核审计均独立重做。

## 1. 环境与磁盘快照

初始 `df -h` 检查（核验开始前）：

- Mac 宿主数据卷 `/System/Volumes/Data`：总计 926 GiB，已用 832 GiB，可用 49 GiB（使用率 95%）。
- 外置盘 `/Volumes/AgentStorage`：总计 931 GiB，已用 904 GiB，可用 27 GiB（使用率 98%）。
- OrbStack Linux 原生盘 `/`（`/dev/vdb1`）：总计 115 GiB，已用 69 GiB，可用 47 GiB（清理前随后可用 51 GiB）。
- 只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 大小 7.3 GiB；按 `formal_math/verification/runner/README.md` 普通构建规范在 OrbStack 原生文件系统 `/var/tmp/fm-pre-w4-cex-fm31/packages` 制作独占副本，并通过两项 `realpath` 校验，未改动金源，未编译 Mathlib，仅编译 7 个主干 `Chan.Defs.*` 模块（见 `logs/build-base.log`）。
- 工具链按基线 `scripts/fm_env.sh` 定位为 `Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`。共享主检出 `/Users/silencehan/Projects/NewChanlun` 全程未做任何写操作、未执行 `git fetch` 或建工作树。

## 2. 十三条陈述逐条核验总表

| 编号 | 陈述名 | 票面项 | 核验判定 | 阻断类别 | 实算与核查摘要 | 替换或处理 |
|---|---|---|---|---|---|---|
| A1 | `fm31_classifyTriple_eq_some_iff_shape` | 1a | 可冻结 | 无 | `Fin 1..5` 全部 4,619 个三元组零失配、零重叠；6 战术均未一步证完 | 保留原签名 |
| A2 | `fm31_classifyTriple_adjacent_unique_shape` | 1a-1c | 可冻结 | 无 | 相邻无包含口径精确且严弱于两两口径；`Fin 1..5` 两口径均零缺类、零重类；6 战术均未一步证完 | 保留原签名 |
| B1 | `fm31_localFractal_extreme_in_range` | 2a-2b | 可冻结 | 无 | `Fin 1..4` 共 594 个含乱填元数据的合法 `LocalFractal` 全通过；非空洞；6 战术均未一步证完 | 保留原签名 |
| C1 | `fm31_merged_hasCenter_causal_one` | 3a | 可冻结 | 无 | `Fin 2` 长至 7（干净与乱填各 3,280 历史，18,045 次比较）及 `Fin 3` 长至 6（乱填 55,987 历史，268,740 次比较）在 `k=1` 零违例，`k=0` 有 1,094 / 27,580 违例 | 保留原签名 |
| C2 | `fm31_merged_kind_causal_one` | 3b | 可冻结 | 无 | 同 C1，`k=1` 零违例，`k=0` 有 1,094 / 27,580 违例；`Empty` 与 `Fin 1` 均成立 | 保留原签名 |
| C3 | `fm31_merged_extreme_causal_one` | 3c | 可冻结 | 无 | 同 C1，`k=1` 零违例，`k=0` 有 1,094 / 27,580 违例；`Empty` 与 `Fin 1` 均成立 | 保留原签名 |
| C4 | `fm31_merged_output_unbounded` | 3d | 须改（阻断） | 与票面意思不符 | 只能靠假象成立：`scanLocalFractals xs <+: scanLocalFractals (xs ++ ys)`，已报出分型 0 改写、0 删除，所有违例 100% 是 `none -> some` | 替换为 `fm31_merged_output_append` |
| C5 | `fm31_merged_count_unbounded` | 3e | 须改（阻断） | 与票面意思不符 | 只能靠假象成立：忽略参数 `i`，统计全表长度，计数只单调增长（`dec = 0`） | 替换为 `fm31_merged_countUpTo_causal_one` |
| C6 | `fm31_raw_hasCenter_unbounded` | 3f | 须改（阻断） | 与票面意思不符 | 只能靠假象成立：合并下标与原始时间轴错位，`true -> false` 为 0，`i+1 < L.length` 后 `false -> true` 也为 0；100% 违例是合并右根尚未生成 | 替换为 `fm31_raw_settled_hasCenter_causal_one` |
| C7 | `fm31_raw_kind_unbounded` | 3g | 须改（阻断） | 与票面意思不符 | 只能靠假象成立：已报出分型的种类永不改变（`some -> none = 0`，`some -> diff = 0`）；100% 违例是 `none -> some` | 替换为 `fm31_raw_settled_kind_causal_one` |
| C8 | `fm31_raw_extreme_unbounded` | 3h | 须改（阻断） | 与票面意思不符 | 只能靠假象成立：已报出分型的极值永不改变（`some -> none = 0`，`some -> diff = 0`）；100% 违例是 `none -> some` | 替换为 `fm31_raw_settled_extreme_causal_one` |
| C9 | `fm31_raw_output_unbounded` | 3i | 可冻结 | 无 | 非仅靠假象：对任意 `k >= 2`，已报出的第 0 个 `LocalFractal` 对象（`some f_old`）因未落定右根继续包含归并被真实改写为 `some f_new`（`Fin 2` 改 `right.source`，`Fin 3` 改 `right.range`、`f.range` 与 `fractalEdge`），由单调性推出对全部 `k` 无界 | 保留原签名（建议将见证升级为真实改写族） |
| C10 | `fm31_raw_count_unbounded` | 3j | 须改（阻断） | 与票面意思不符 | 只能靠假象成立：忽略参数 `i`，统计全表分型总数，计数只单调增长（`dec = 0`） | 替换为 `fm31_raw_settled_countUpToEnd_causal_one` |

## 3. 分项核验详情

### 3.1 第 1 项：`classifyTriple` 互斥与穷尽（A1、A2）

`Chan.Defs.Base.classifyTriple`（`formal_math/Chan/Defs/Base/Fractal.lean:20`）按两步严格方向 `Bar.strictUp` 与 `Bar.strictDown`（`Bar.lean:23,27`）分支返回 `Option TripleKind`，任一步存在包含（`hasInclusion`，`Kline.lean:35`）时返回 `none`。

无包含三元组的两种读法：

1. 相邻口径（与 `IsInclusionFree` 一致）：`¬ hasInclusion a b ∧ ¬ hasInclusion b c`。
2. 两两口径：`¬ hasInclusion a b ∧ ¬ hasInclusion b c ∧ ¬ hasInclusion a c`。

独立脚本 `scripts/cex_verify.py` 对 `Fin 1` 至 `Fin 5` 的全部三元组穷举结果（完整数据见 `logs/cex_verify.json`）：

| 价格域 | 合法 Bar 数 | 全部三元组 | `iff` 失配 | 形状重叠 | 相邻无包含数（升/降/顶/底） | 相邻缺类 | 两两无包含数（升/降/顶/底） | 两两缺类 | 相邻非两两例数 |
|---|---:|---:|---:|---:|---|---:|---|---:|---:|
| `Fin 1` | 1 | 1 | 0 | 0 | 0 (0/0/0/0) | 0 | 0 (0/0/0/0) | 0 | 0 |
| `Fin 2` | 3 | 27 | 0 | 0 | 2 (0/0/1/1) | 0 | 0 (0/0/0/0) | 0 | 2 |
| `Fin 3` | 6 | 216 | 0 | 0 | 30 (1/1/14/14) | 0 | 6 (1/1/2/2) | 0 | 24 |
| `Fin 4` | 10 | 1,000 | 0 | 0 | 188 (10/10/84/84) | 0 | 60 (10/10/20/20) | 0 | 128 |
| `Fin 5` | 15 | 3,375 | 0 | 0 | 760 (50/50/330/330) | 0 | 300 (50/50/100/100) | 0 | 460 |

核对结论：

- `tripleShape` 的四种形状在全部三元组上互斥，且 `classifyTriple a b c = some kind ↔ tripleShape a b c kind` 逐例成立。
- A1 与 A2 合起来完整刻画了票面第 1 项「无包含三元组上，`classifyTriple` 的分类互斥且穷尽」：A2 在相邻无包含前提下给出唯一形状，再经 A1 对应到唯一的 `classifyTriple` 返回值；而在 `hasInclusion a b ∨ hasInclusion b c` 时 A1 保证返回 `none`。
- 前提恰好：相邻口径是 `classifyTriple a b c ≠ none` 的充要条件，且严弱于两两口径（故自动蕴含两两口径下的互斥与穷尽）。
- 起草报告中「相邻口径允许首尾相等」的见证在 `Fin 2` 上取 `low = [0,0]`、`high = [1,1]` 的三元组 `(low, high, low)`：`¬ hasInclusion low high`、`¬ hasInclusion high low`、`hasInclusion low low`、`classifyTriple low high low = some .top`，完全成立且不影响任何结论。

### 3.2 第 2 项：分型极值落在值域内（B1）

- 值域声明：`LocalFractal.range`（`Fractal.lean:51`），定义为 `hullInterval f.middle.range [f.left.range, f.right.range]`，其下界为三根低点最小值、上界为三根高点最大值。
- 极值声明：`LocalFractal.extreme`（`Fractal.lean:60`），顶分型取 `f.middle.range.hi`，底分型取 `f.middle.range.lo`（价格值，而非 `extremeAt` 的原始下标）。
- 适用范围：B1 对任意 `f : LocalFractal P` 成立，因而自动覆盖 `scanLocalFractals` 的每个输出元素。
- 字段约束与非空洞性：`LocalFractal` 仅约束三根区间的 `Bar.ordered`、各自跨度的 `Span.ordered` 以及 `shape : classifyTriple left.range middle.range right.range = some (.top / .bottom)`；对 `first`、`source`、`lowAt`、`highAt` 与跨度衔接没有任何强制约束。只要 `Nontrivial P`，`LocalFractal P` 非空（例如 `Fm31Witnesses.lean` 中的 `looseTop`、`looseBottom`），故 B1 非空洞；在 `Fin 1` 或空类型上 `LocalFractal P` 无实例。
- 穷举结果：在 `Fin 1..4` 上为全部合法转向三元组构造多种乱填元数据（如 `first = 19`、乱序不衔接的 `source = ⟨100,105⟩ / ⟨88,91⟩ / ⟨0,1⟩`、越界的 `lowAt = 7, highAt = 999`），共测 594 个裸 `LocalFractal` 实例（`Fin 1`: 0，`Fin 2`: 6，`Fin 3`: 84，`Fin 4`: 504），`f.range.lo ≤ f.extreme ≤ f.range.hi` 失败 0 例，且更强的端点等式（顶取 `range.hi`、底取 `range.lo`）同样失败 0 例。

### 3.3 第 3 项：`DelayedCausal` 的确切读法与十个读数函数（核心审查）

#### `DelayedCausal` 的确切含义

`Chan.Defs.Path.DelayedCausal`（`formal_math/Chan/Defs/Path/History.lean:49`）定义为：

```lean
def DelayedCausal (f : History A → Nat → B) (k : Nat) : Prop :=
  ∀ h i, i + k < h.length → f (h.take (i+k+1)) i = f h i
```

该定义把第二个参数 `i : Nat` 视为输入历史 `h` 的零起算时间步下标：当输入历史至少推进到第 `i + k` 步（即 `i + k < h.length`，前缀 `h.take (i + k + 1)` 已包含前 `i + k + 1` 条输入）时，读数 `f _ i` 必须与完整历史 `h` 上的读数完全一致。

#### 十个读数函数的越界/缺省行为与 `k` 族判定

| 函数 | 参数 `i`/`j` 语义 | 越界或尚未形成时返回值 | 判定结论 |
|---|---|---|---|
| `fm31MergedHasCenterAt h i` | 合并 K 线中心下标（与 `h` 同轴） | `false` | 延迟 1 成立，延迟 0 不成立（可冻结） |
| `fm31MergedKindAt h i` | 合并 K 线中心下标（与 `h` 同轴） | `none` | 延迟 1 成立，延迟 0 不成立（可冻结） |
| `fm31MergedExtremeAt h i` | 合并 K 线中心下标（与 `h` 同轴） | `none` | 延迟 1 成立，延迟 0 不成立（可冻结） |
| `fm31MergedOutputAt h j` | 分型输出序号（与 `h` 不同轴） | `none` | 只能靠 `none -> some` 假象成立（阻断，须改） |
| `fm31MergedCount h _` | 忽略参数，读全历史分型总数 | 空/无分型为 `0` | 只能靠计数随历史增长假象成立（阻断，须改） |
| `fm31RawHasCenterAt p h i` | 合并中心下标（与原始 `h` 错轴） | `false` | 只能靠合并右根未到导致 `false -> true` 假象成立（阻断，须改） |
| `fm31RawKindAt p h i` | 合并中心下标（与原始 `h` 错轴） | `none` | 只能靠合并右根未到导致 `none -> some` 假象成立（阻断，须改） |
| `fm31RawExtremeAt p h i` | 合并中心下标（与原始 `h` 错轴） | `none` | 只能靠合并右根未到导致 `none -> some` 假象成立（阻断，须改） |
| `fm31RawOutputAt p h j` | 分型输出序号（与原始 `h` 不同轴） | `none` | 对任意 `k >= 2` 存在已报出对象被真实改写（可冻结） |
| `fm31RawCount p h _` | 忽略参数，读全历史分型总数 | 空/无分型为 `0` | 只能靠计数随历史增长假象成立（阻断，须改） |

#### 关键结构事实（决定 C4 至 C10 谁是真实改写、谁是定义假象）

1. **合并历史上，分型扫描严格前缀保序**：对任意 `xs ys : History (MergedBar P)`，由于 `scanFractalsFrom` 仅依赖连续三根窗口，恒有 `scanLocalFractals xs <+: scanLocalFractals (xs ++ ys)`。因此任何已经报出的分型在延拓后其输出序号与全部字段永不改写、永不删除，分型总数永不减少。
2. **原始历史上，中心一旦连同右根出现，中心的存在性、种类、极值永不改写**：设 `L1 = klineNormalize p xs`、`L2 = klineNormalize p (xs ++ ys)`。由 `KlineBasicsSettled.lean` 知 `L1.dropLast <+: L2.dropLast`，故合并历史中除末根 `L1[m-1]` 以外的所有合并 K 线完全冻结。若中心 `c >= 1` 的三根窗口 `(L1[c-1], L1[c], L1[c+1])` 已在 `L1` 中形成：
   - 若 `c + 1 < m - 1`，三根全在 `L1.dropLast` 中，整个分型（含 `right`）永不改变。
   - 若 `c + 1 = m - 1`（右根恰是未落定的末根），则 `L1[c-1]` 与 `L1[c]` 已落定不变；且在进入 `L1[c+1]` 时归并方向 `dir` 已按 `L1[c].range` 与 `L1[c+1].range` 的严格升降方向固定：若 `L1[c].strictUp L1[c+1]` 则 `dir = .up`，后续与 `L1[c+1]` 的包含归并只取 `max`，保持 `L1[c].strictUp L2[c+1]`；若 `L1[c].strictDown L1[c+1]` 则 `dir = .down`，后续包含归并只取 `min`，保持 `L1[c].strictDown L2[c+1]`。
   - 因而一旦合并右根 `L1[c+1]` 出现，三元组分类结果 `classifyTriple`、中心存在性、分型种类及极值（仅读已落定的 `L1[c].range`）立即永久冻结，永不改写。唯一仍可被后续原始 K 线无限改写的，是未落定右根 `L1[c+1]` 本身（其 `source`、`lowAt`/`highAt`，以及当 `|P| >= 3` 时其 `range`、分型整体包络 `f.range` 与 `fractalEdge`）。

#### 七条「无界」否定陈述的逐条诊断与见证族

穷举统计来自 `scripts/cex_verify.py`（`Fin 2` 长 0..7 共 3,280 历史、`Fin 3` 长 0..6 共 55,987 历史，原始历史两种初始方向分别运行）：

1. **C4 `fm31_merged_output_unbounded`（阻断：只能靠假象成立）**
   - 穷举分类：`Fin 2` 长至 7（干净与乱填各跑一次）及 `Fin 3` 长至 6（乱填）上，在所有 `k = 0..5` 中，`some -> none = 0`、`some -> diff = 0`，100% 违例为 `none -> some`（例如 `Fin 3` 在 `k=0..4` 分别为 27,580 / 27,580 / 16,368 / 9,462 / 3,310 例，全部是 `none -> some`）。
   - 对任意 `k` 的见证族：取 `a < b`，`m0 = singleton [a,a] 0`、`m1 = singleton [b,b] 1`，`h_k = List.replicate (k + 1) m0 ++ [m1, m0]`，取 `j = 0`（满足 `0 + k < k + 3`）。
   - 变化对象与前后值：第 0 个输出分型在前缀 `h_k.take (k + 1)` 中尚未产生（`none`），在完整历史 `h_k` 中首次出现（`some topAt(k)`）。没有任何已报出分型被改写。
   - 判定：与票面意思不符（阻断），替换为已报出分型前缀永不改写定理 `fm31_merged_output_append`。

2. **C5 `fm31_merged_count_unbounded`（阻断：只能靠假象成立）**
   - 穷举分类：`Fin 2` 长至 7 与 `Fin 3` 长至 6 上，所有 `k` 中计数减少 `dec = 0`，100% 违例是随历史变长单调增加 `inc`（`Fin 3` 在 `k=0..4` 为 71,196 / 51,750 / 32,304 / 16,920 / 6,048 例）。且读数函数完全忽略参数 `i`。
   - 对任意 `k` 的见证族：同 C4 的 `h_k = List.replicate (k + 1) m0 ++ [m1, m0]`，取 `i = 0`。
   - 变化对象与前后值：全历史分型总数从 `0` 增为 `1`；只是追加新根后出现新分型，没有任何已报出分型或既有统计被改写。
   - 判定：与票面意思不符（阻断），替换为按 `i` 截断的累计计数延迟 1 定理 `fm31_merged_countUpTo_causal_one`。

3. **C6 `fm31_raw_hasCenter_unbounded`（阻断：只能靠假象成立）**
   - 穷举分类：`Fin 2` 长至 7 与 `Fin 3` 长至 6（`up` 与 `down` 两策略数值完全对称）上，所有 `k` 中 `true -> false = 0`，且当 `i + 1 < (klineNormalize p pref).length`（右根已形成）时 `false -> true = 0`；100% 违例是右根尚未形成时的 `false -> true`（`Fin 3` 每策略在 `k=0..3` 为 48,172 / 36,386 / 19,938 / 6,154 例）。
   - 对任意 `k` 与任意 `p : InitIncludePolicy` 的见证族：取 `a < b`，`low = [a,a]`、`high = [b,b]`，`h_k = List.replicate (k + 2) low ++ [high, low]`，取 `i = 1`（满足 `1 + k < k + 4`）。
   - 变化对象与前后值：前缀 `h_k.take (k + 2)` 归并后仅得 1 根合并 K 线，合并中心下标 1 及其右根 2 根本尚未存在，故返回缺省值 `false`；完整历史归并出 3 根后才出现顶分型，变为 `true`。这是把合并序号 `i` 错放到原始步长截断位 `i + k + 1` 导致的「尚未出现」假象。
   - 判定：与票面意思不符（阻断），替换为对齐原始时间轴的 `fm31_raw_settled_hasCenter_causal_one`（延迟 1 成立、0 不成立）。

4. **C7 `fm31_raw_kind_unbounded`（阻断：只能靠假象成立）**
   - 穷举分类：`Fin 2` 与 `Fin 3` 两策略上 `some -> none = 0`、`some -> diff = 0`，100% 违例是 `none -> some`（计数同 C6）。
   - 对任意 `k` 与 `p` 的见证族：同 C6 的 `h_k = List.replicate (k + 2) low ++ [high, low]`，取 `i = 1`。
   - 变化对象与前后值：中心 1 处分型种类从尚未形成时的 `none` 变为首次出现时的 `some .top`；已报出的种类永不改写。
   - 判定：与票面意思不符（阻断），替换为 `fm31_raw_settled_kind_causal_one`（延迟 1 成立、0 不成立）。

5. **C8 `fm31_raw_extreme_unbounded`（阻断：只能靠假象成立）**
   - 穷举分类：`Fin 2` 与 `Fin 3` 两策略上 `some -> none = 0`、`some -> diff = 0`，100% 违例是 `none -> some`（计数同 C6）。
   - 对任意 `k` 与 `p` 的见证族：同 C6 的 `h_k = List.replicate (k + 2) low ++ [high, low]`，取 `i = 1`。
   - 变化对象与前后值：中心 1 处极值价格从尚未形成时的 `none` 变为首次出现时的 `some b`；已报出的极值永不改写。
   - 判定：与票面意思不符（阻断），替换为 `fm31_raw_settled_extreme_causal_one`（延迟 1 成立、0 不成立）。

6. **C9 `fm31_raw_output_unbounded`（可冻结：存在真实改写，非仅靠假象）**
   - 穷举分类：在 `Fin 3` 长至 6（每策略）上，当 `k = 2, 3, 4` 时分别观察到 6,338 / 11,126 / 8,364 例**已报出对象的真实改写**（`some f_old -> some f_new`，`f_old ≠ f_new`），其中不仅改写元数据（4,334 / 8,204 / 6,658 例），还改写 `right.range`（1,712 / 2,546 / 1,494 例）乃至整个分型价格包络 `f.range` 与 `fractalEdge`（292 / 376 / 212 例）；同时 `some -> none = 0` 且核心字段 `(first, left, middle, kind)` 改写为 0。在 `Fin 2` 长至 7（每策略）上，`k = 2, 3, 4, 5` 分别有 232 / 480 / 564 / 356 例真实改写（均为 `right.source` 等元数据改写）。在 `k = 0, 1` 时因 `j + k + 1 ≤ j + 2` 尚不足以容纳 `j + 1` 个分型，仅出现 `none -> some`，但由 `DelayedCausal` 单调性，对任意 `k >= 2` 的真实改写已直接否定了全部 `k : Nat` 的有限延迟。
   - 对任意 `k >= 2` 与任意 `p` 的真实改写见证族（仅需 `[Nontrivial P]`，取 `a < b`，`low = [a,a]`、`high = [b,b]`）：
     - `h_k = [low, high] ++ List.replicate k low`（长度 `k + 2`），取 `j = 0`（满足 `0 + k < k + 2`）。
     - 前缀 `h_k.take (k + 1) = [low, high] ++ List.replicate (k - 1) low`（长度 `k + 1 >= 3`）归并出 3 根，已报出 `some f_old`（顶分型，`f_old.right.source = ⟨2, k⟩`）；完整历史 `h_k` 将第 `k + 1` 根 `low` 包含归并入末右根，报出 `some f_new`（顶分型，`f_new.right.source = ⟨2, k + 1⟩`），故 `some f_old ≠ some f_new`（`k = 0, 1` 由 `delayedCausal_of_le` 从 `k = 2` 导出，或用 `lateRaw k` 直接在 `0, 1` 处给出 `none -> some`）。
     - 当 `P` 有三个不同值（如 `Fin 3` 取 `0 < 1 < 2`）时，取 `h'_k = [[1,1], [2,2]] ++ List.replicate (k - 1) [1,1] ++ [[0,1]]`（`k >= 2`，`j = 0`）：前缀 `take (k + 1)` 已报出顶分型，`right.range = [1,1]`、`f.range = [1,2]`、`fractalEdge = 1`；完整历史把 `[0,1]` 按向下方向归并入末右根后，`right.range` 改写为 `[0,1]`、`f.range` 改写为 `[0,2]`、`fractalEdge` 改写为 `0`。已在脚本中实算验证 `k = 2..32` 两种策略全成立。
   - 判定：陈述本身与 FM-30 的 `fm30DelayRangeAt_unbounded` / `fm30DelaySpanAt_unbounded` 同构，且确实捕获了未落定右根导致的真实无界改写，**可冻结**（但草稿见证文件 `Fm31Witnesses.lean` 用了假象族 `lateRaw k`，建议在入库见证中改用上述真实改写族）。

7. **C10 `fm31_raw_count_unbounded`（阻断：只能靠假象成立）**
   - 穷举分类：`Fin 2` 长至 7 与 `Fin 3` 长至 6 两策略上，计数减少 `dec = 0`，100% 违例是随历史变长单调增加 `inc`（`Fin 3` 每策略在 `k=0..4` 为 131,476 / 100,028 / 68,580 / 39,000 / 14,494 例）。且读数忽略参数 `i`。
   - 对任意 `k` 与 `p` 的见证族：同 C6 的 `h_k = List.replicate (k + 2) low ++ [high, low]`，取 `i = 0`。
   - 变化对象与前后值：全历史分型总数从 `0` 增为 `1`，纯属新分型产生，没有任何已报出分型被删除或改写。
   - 判定：与票面意思不符（阻断），替换为按中心来源末端 `i` 截断的累计计数延迟 1 定理 `fm31_raw_settled_countUpToEnd_causal_one`。

### 3.4 第 4 项：「已稳定」式读数穷举探索与建议追加签名

在 `Fin 2`（长 0..7，3,280 历史，两策略）与 `Fin 3`（长 0..6，55,987 历史，两策略）上，独立穷举测试了多种「已稳定」读数（全部数据见 `logs/cex_verify.json` 与 `logs/verify_replacements.json`）：

| 候选读数 | 定义概要 | `Fin 2` 违例（`k=0 / 1 / 2 / 3`） | `Fin 3` 违例（`k=0 / 1 / 2 / 3`） | 延迟结论 |
|---|---|---:|---:|---|
| S1 原始中心末端：存在性 | `scanLocalFractals (klineNormalize p h)` 按 `f.middle.source.last == i` 查 `isSome` | 2,250 / **0** / 0 / 0 | 48,172 / **0** / 0 / 0 | **延迟 1 成立，0 不成立**（替换 C6） |
| S2 原始中心末端：种类 | 同 S1，映射 `.kind` | 2,250 / **0** / 0 / 0 | 48,172 / **0** / 0 / 0 | **延迟 1 成立，0 不成立**（替换 C7） |
| S3 原始中心末端：极值价格 | 同 S1，映射 `.extreme` | 2,250 / **0** / 0 / 0 | 48,172 / **0** / 0 / 0 | **延迟 1 成立，0 不成立**（替换 C8） |
| S4 原始中心末端：极值下标 | 同 S1，映射 `.extremeAt` | 2,250 / **0** / 0 / 0 | 48,172 / **0** / 0 / 0 | **延迟 1 成立，0 不成立** |
| S5 原始中心末端：完整对象 | 同 S1，返回整个 `Option (LocalFractal P)` | 2,250 / 1,032 / 424 / 144 | 48,172 / 18,642 / 5,950 / 1,236 | **无界**（对任意 `k >= 1` 存在 `f.right` 真实改写） |
| S6 去末项后按中心末端：存在性 | `scanLocalFractals (klineNormalize p h).dropLast` 按 `f.middle.source.last == i` 查 `isSome` | 816 / 816 / 300 / 88 | 17,660 / 17,660 / 5,018 / 888 | **无界**（右根可无限延长包含，推迟进入 `dropLast`） |
| S7 去末项后按右根末端：完整对象 | `scanLocalFractals (klineNormalize p h).dropLast` 按 `f.right.source.last == i` 查完整 `Option (LocalFractal P)` | 816 / **0** / 0 / 0 | 17,660 / **0** / 0 / 0 | **延迟 1 成立，0 不成立**（建议追加） |
| S8 去末项后按右根末端：种类 | 同 S7，映射 `.kind` | 816 / **0** / 0 / 0 | 17,660 / **0** / 0 / 0 | **延迟 1 成立，0 不成立**（由 S7 直接导出） |
| S9 去末项后按右根末端：极值 | 同 S7，映射 `.extreme` | 816 / **0** / 0 / 0 | 17,660 / **0** / 0 / 0 | **延迟 1 成立，0 不成立**（由 S7 直接导出） |
| S10 原始按极值下标：存在性 | `scanLocalFractals (klineNormalize p h)` 按 `f.extremeAt == i` 查 `isSome` | 2,250 / 1,032 / 424 / 144 | 48,172 / 17,714 / 5,340 / 1,042 | **无界**（中心自身在极值之后仍可无限包含合并） |
| M-Full 合并中心：完整对象 | `fm31MergedCenterAt h i`（完整 `Option (LocalFractal P)`） | 1,094 / **0** / 0 / 0 | 27,580 / **0** / 0 / 0 | **延迟 1 成立，0 不成立**（建议追加） |
| M-Cnt 合并累计计数 | `fm31MergedCountUpTo h i`（`f.center <= i` 计数） | 1,094 / **0** / 0 / 0 | 27,580 / **0** / 0 / 0 | **延迟 1 成立，0 不成立**（替换 C5） |
| R-Cnt 原始中心末端累计计数 | `fm31RawSettledCountUpToEnd p h i`（`f.middle.source.last <= i` 计数） | 2,250 / **0** / 0 / 0 | 48,172 / **0** / 0 / 0 | **延迟 1 成立，0 不成立**（替换 C10） |
| R-RCnt 原始去末项右根末端累计计数 | `scanLocalFractals (klineNormalize p h).dropLast` 按 `f.right.source.last <= i` 计数 | 816 / **0** / 0 / 0 | 17,660 / **0** / 0 / 0 | **延迟 1 成立，0 不成立** |

前缀单调只增不改（对应任务书「前 `j` 个分型组成的前缀是否只增不改」）：

- 合并历史：`Fin 2` 长至 7（24,604 个前缀对）与 `Fin 3` 长至 6（380,713 个前缀对，含乱填元数据）上，`scanLocalFractals xs <+: scanLocalFractals (xs ++ ys)` 失败 **0** 例。故对任意 `j <= (scanLocalFractals xs).length`，前 `j` 个分型组成的前缀严格只增不改。
- 原始历史去末项：`Fin 2` 长至 7（每策略 24,604 个前缀对）与 `Fin 3` 长至 6（每策略 380,713 个前缀对）上，`scanLocalFractals (klineNormalize p xs).dropLast <+: scanLocalFractals (klineNormalize p (xs ++ ys)).dropLast` 失败 **0** 例；而未去末项时，所有已报出分型的 `(first, left, middle, kind)` 四项核心字段在全部前缀对上改写失败同样为 **0** 例。

区分原始历史上「不是最后一根合并 K 线」的两种精确含义：

- **中心不是末根**（S1 至 S4，`f.middle` 必在 `dropLast` 中，而 `f.right` 允许仍是末根）：按 `f.middle.source.last == i` 读取 `hasCenter`、`kind`、`extreme`、`extremeAt` 全部满足 **延迟 1 成立、延迟 0 不成立**（`k=0` 反例：`[low, high, low]` 在 `i = 1`）。但若同时读取完整 `LocalFractal`（S5），因 `f.right` 未落定，仍对任意 `k >= 1` 存在真实改写。
- **右根也不是末根**（S7，先对合并序列 `dropLast` 再扫描）：按 `f.middle.source.last == i` 查（S6）无有限延迟（右根迟迟不落定）；改按 `f.right.source.last == i` 查（S7）则连**完整 `LocalFractal P` 对象**（含 `right`、`range`、`source`、`fractalEdge`）都满足 **延迟 1 成立、延迟 0 不成立**（`k=0` 反例：`[low, high, low, high]` 在 `i = 2`）。

建议追加的四条陈述签名（已通过 Lean 4.36.0 类型检查，独立存放于 `Fm31Stmts.additions.lean`）：

```lean
/-- 去掉当前归并输出的末项再扫描，按右根合并项的原始来源末端 `i` 读取完整局部分型。 -/
def fm31RawSettledFractalAtRightEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option (LocalFractal P) :=
  (scanLocalFractals (klineNormalize p h).dropLast).find? fun f => f.right.source.last == i

/-- 合并历史到达位置 `i` 的后一根后，以 `i` 为中心的完整分型对象与完整历史相同。 -/
theorem fm31_merged_center_causal_one :
    DelayedCausal (fm31MergedCenterAt (P := P)) 1 := by sorry

/-- 合并 K 线历史上，已有分型列表是任意延拓后分型列表的前缀。 -/
theorem fm31_merged_scan_append_prefix (xs ys : History (MergedBar P)) :
    scanLocalFractals xs <+: scanLocalFractals (xs ++ ys) := by sorry

/-- 任一初始方向下，右根来源末端 `i` 后已有一根时，已落定完整分型对象与全历史相同。 -/
theorem fm31_raw_settled_fractal_at_rightEnd_causal_one (p : InitIncludePolicy) :
    DelayedCausal (fm31RawSettledFractalAtRightEnd (P := P) p) 1 := by sorry

/-- 任一初始方向下，去掉未落定末项后扫描得到的已落定分型列表在任意延拓中作为前缀保持不变。 -/
theorem fm31_raw_settled_scan_append_prefix (p : InitIncludePolicy)
    (xs ys : History (Bar P)) :
    scanLocalFractals (klineNormalize p xs).dropLast <+:
      scanLocalFractals (klineNormalize p (xs ++ ys)).dropLast := by sorry
```

### 3.5 第 5 项：三条延迟 1 肯定结论的穷举复核（C1、C2、C3）

对任意 `History (MergedBar P)`（包含相邻有包含、相邻等值、来源跨度乱填且不递增、极值下标越界）做完整穷举：

| 穷举域 | 历史总数 | `k = 0` 比较数 / 违例数 | `k = 1` 比较数 / 违例数 | 涵盖陈述 |
|---|---:|---:|---:|---|
| `Fin 1`，长度 0..6（干净） | 7 | 21 / 0 | 15 / 0 | C1、C2、C3、M-Full |
| `Fin 2`，长度 0..7（干净） | 3,280 | 21,324 / 1,094 | 18,045 / 0 | C1、C2、C3、M-Full |
| `Fin 2`，长度 0..7（乱填跨度与下标） | 3,280 | 21,324 / 1,094 | 18,045 / 0 | C1、C2、C3、M-Full |
| `Fin 3`，长度 0..6（乱填跨度与下标） | 55,987 | 324,726 / 27,580 | 268,740 / 0 | C1、C2、C3、M-Full |

三条延迟 1 定理（及合并中心完整对象读数 M-Full）在全部任意合并历史上均零违例。

### 3.6 第 6 项：价格域前提核查

- `Nontrivial P` 必要性：在单点价格域 `Fin 1` 上，任意两根 `Bar (Fin 1)` 均为 `[0, 0]`，既不 `strictUp` 也不 `strictDown`，因此 `scanLocalFractals` 恒返回 `[]`，全部十个读数函数恒为常函数（`false`、`none` 或 `0`），从而对每个 `k` 均满足 `DelayedCausal f k`（已在 `Fin 1` 长至 6 上实算确认全为 0 违例）。在空价格域 `Empty` 上，`Bar Empty` 无居民，仅存在空历史 `[]`，`i + k < 0` 恒假，`DelayedCausal f k` 空真。因此无界否定陈述（包括保留的 C9）必须带 `[Nontrivial P]`，前提恰好。
- 无额外前提的延迟 1 陈述（C1、C2、C3，以及修订和追加中的全部延迟 1 与前缀保序陈述）：在空价格域与单点价格域上均自然成立，无需 `[Nonempty P]` 或 `[Nontrivial P]`。

### 3.7 第 7 项：初始包含策略参数核查

`InitIncludePolicy` 仅有 `⟨.up⟩` 与 `⟨.down⟩` 两种取值。穷举脚本对所有原始历史测试（`Fin 1` 长至 6、`Fin 2` 长至 7、`Fin 3` 长至 6）与参数见证族（`k = 2..32`）均分别独立运行了 `.up` 与 `.down` 两种策略：

- 全部统计在 `.up` 与 `.down` 之间逐项对称相等（源于价格域反转对偶），两策略下无差异或遗漏。
- C9 的真实改写见证族 `[low, high] ++ replicate k low` 首对 `[low, high]` 已无包含，因此归并第一步立即将方向重置为 `.up`，第二步 `[high, low]` 重置为 `.down`，后续归并方向完全不依赖 `p.initial`，故对两种策略同时成立。

### 3.8 第 8 项：平凡战术探针

在 OrbStack Lean 4.36.0 上，对草稿的 13 条陈述逐条单独试跑 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop` 共 78 次（`Aesop` 在当前导入下可用，`TestAesop.lean` 通过），并额外对修订与追加的新增 10 条陈述逐条试跑上述 6 战术共 60 次（日志见 `logs/tactic-probes.log` 与 `logs/tactic-probes-new.log`）：

- 草稿 13 条 × 6 战术 = 78 组：一步证完 **0** 组（78 组均报错退出且其余 12 条保持 `sorry` 计数准确）。
- 修订/追加新增 10 条 × 6 战术 = 60 组：一步证完 **0** 组。
- 结论：所有原陈述及修订/追加陈述均非一步平凡可证，无因签名写错导致的空洞退化。

### 3.9 第 9 项：见证文件内核审计（`Fm31Witnesses.lean`）

在 OrbStack Lean 4.36.0 下重跑 `Fm31Stmts.lean` 与 `Fm31Witnesses.lean` 编译及 `#print axioms`（日志见 `logs/typecheck-stmts.log`、`logs/typecheck-witnesses.log`、`logs/witness-axioms.log`）：

- 全部 7 条公开见证定理通过内核检查，依赖公理均为 `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`，无禁用构造。
- 逐条核对名称、文档串与陈述内容：
  1. `fm31_four_shapes_pairwise_examples`：准确无误。
  2. `fm31_adjacent_not_pairwise`：准确无误。
  3. `fm31_loose_fractal_extreme_examples`：准确无误（实际证了端点等式，强于 B1 的闭区间不等式）。
  4. `fm31_merged_center_zero_counterexample`：准确无误，直接见证 C1 至 C3 在 `k = 0` 不成立。
  5. `fm31_merged_output_count_counterexamples`：**文档串比实际略宽且对应被阻断陈述**。文档串称「同一个合法合并历史」，但 `lateMerged k = replicate (k + 1) mlow ++ [mhigh, mlow]` 在 `k >= 1` 时含相邻等值项（违反 `IsInclusionFree`）且重复使用 `source = ⟨0, 0⟩`，仅是类型合法的裸 `History (MergedBar (Fin 2))`，并非 `klineNormalize` 可达的合法合并历史（事实上 `Fin 2` 上不存在长于 2 且前 `k+1` 根无分型的 `IsInclusionFree` 合并历史）。此外它只见证了 `none -> some` 与 `0 -> 1` 假象。
  6. `fm31_raw_counterexamples`：陈述与字面文档串一致，但语义上对 C6 至 C10 全部只展示了 `lateRaw k` 的「尚未形成 -> 首次出现」假象，即使对可冻结的 C9 也未给出 `some -> some'` 的无界真实改写族。
  7. `fm31_raw_output_rewrites_while_projections_stay`：字面成立，但仅覆盖单步固定历史，且在 `[p0, p2, p0] ++ [[0, 1]]` 中 `right.range` 仍为 `[0, 0]` 未变，仅改写了 `right.source`（`⟨2, 2⟩ -> ⟨2, 3⟩`）。若改用 `[[1,1], [2,2], [1,1]] ++ [[0,1]]` 则可同时改写 `right.range`、`f.range` 与 `fractalEdge`。

## 4. 阻断清单与完整替换签名

按封闭阻断清单（有反例、前提不可满足、与票面对应项意思不符、类型检查不过），本次共识别 **6 处阻断**，全部属于「与票面对应项意思不符（只能靠定义假象成立）」：

1. 阻断 C4 `fm31_merged_output_unbounded` -> 替换为 `fm31_merged_output_append`：

```lean
/-- 合并 K 线历史上，已产出的第 `j` 个局部分型在任意延拓中保持同一输出下标与全部字段。 -/
theorem fm31_merged_output_append (xs ys : History (MergedBar P))
    (j : Nat) (f : LocalFractal P)
    (_hf : (scanLocalFractals xs)[j]? = some f) :
    (scanLocalFractals (xs ++ ys))[j]? = some f := by sorry
```

2. 阻断 C5 `fm31_merged_count_unbounded` -> 替换为 `fm31_merged_countUpTo_causal_one`：

```lean
/-- 统计合并中心下标不晚于 `i` 的局部分型总数。 -/
def fm31MergedCountUpTo (h : History (MergedBar P)) (i : Nat) : Nat :=
  ((scanLocalFractals h).filter fun f => decide (f.center ≤ i)).length

/-- 合并历史到达位置 `i` 的后一根后，中心不晚于 `i` 的累计分型数与完整历史相同。 -/
theorem fm31_merged_countUpTo_causal_one :
    DelayedCausal (fm31MergedCountUpTo (P := P)) 1 := by sorry
```

3. 阻断 C6 `fm31_raw_hasCenter_unbounded` -> 替换为 `fm31_raw_settled_hasCenter_causal_one`：

```lean
/-- 输入是原始 K 线，归并并扫描后按中心合并项的原始来源末端 `i` 查找局部分型。 -/
def fm31RawSettledCenterAtEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option (LocalFractal P) :=
  (scanLocalFractals (klineNormalize p h)).find? fun f => f.middle.source.last == i

/-- 原始 K 线历史上，是否存在中心合并项恰在原始下标 `i` 结束的局部分型。 -/
def fm31RawSettledHasCenterAtEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) : Bool :=
  (fm31RawSettledCenterAtEnd p h i).isSome

/-- 任一初始方向下，原始下标 `i` 后已有一根时，中心恰在 `i` 结束的分型是否存在与全历史相同。 -/
theorem fm31_raw_settled_hasCenter_causal_one (p : InitIncludePolicy) :
    DelayedCausal (fm31RawSettledHasCenterAtEnd (P := P) p) 1 := by sorry
```

4. 阻断 C7 `fm31_raw_kind_unbounded` -> 替换为 `fm31_raw_settled_kind_causal_one`：

```lean
/-- 原始 K 线历史上，中心合并项恰在原始下标 `i` 结束的局部分型种类。 -/
def fm31RawSettledKindAtEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option FractalKind :=
  (fm31RawSettledCenterAtEnd p h i).map LocalFractal.kind

/-- 任一初始方向下，原始下标 `i` 后已有一根时，中心恰在 `i` 结束的分型种类与全历史相同。 -/
theorem fm31_raw_settled_kind_causal_one (p : InitIncludePolicy) :
    DelayedCausal (fm31RawSettledKindAtEnd (P := P) p) 1 := by sorry
```

5. 阻断 C8 `fm31_raw_extreme_unbounded` -> 替换为 `fm31_raw_settled_extreme_causal_one`：

```lean
/-- 原始 K 线历史上，中心合并项恰在原始下标 `i` 结束的局部分型极值价格。 -/
def fm31RawSettledExtremeAtEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option P :=
  (fm31RawSettledCenterAtEnd p h i).map LocalFractal.extreme

/-- 任一初始方向下，原始下标 `i` 后已有一根时，中心恰在 `i` 结束的分型极值价格与全历史相同。 -/
theorem fm31_raw_settled_extreme_causal_one (p : InitIncludePolicy) :
    DelayedCausal (fm31RawSettledExtremeAtEnd (P := P) p) 1 := by sorry
```

6. 阻断 C10 `fm31_raw_count_unbounded` -> 替换为 `fm31_raw_settled_countUpToEnd_causal_one`：

```lean
/-- 原始 K 线历史上，统计中心合并项原始来源末端不晚于 `i` 的局部分型总数。 -/
def fm31RawSettledCountUpToEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) : Nat :=
  ((scanLocalFractals (klineNormalize p h)).filter fun f =>
    decide (f.middle.source.last ≤ i)).length

/-- 任一初始方向下，原始下标 `i` 后已有一根时，中心来源末端不晚于 `i` 的累计分型数与全历史相同。 -/
theorem fm31_raw_settled_countUpToEnd_causal_one (p : InitIncludePolicy) :
    DelayedCausal (fm31RawSettledCountUpToEnd (P := P) p) 1 := by sorry
```

## 5. 观察

1. **B1 未实质使用 `f.shape`**：`fm31_localFractal_extreme_in_range` 仅依赖 `f.middle.range.ordered` 与 `hullInterval` 的单调扩展性即成立，哪怕没有 `f.shape` 也为真。这完全符合票面第 2 项字面（「分型极值落在值域内」），不构成阻断；若后续下游需要用到「顶分型极值恰为包络上界、底分型极值恰为包络下界」（该性质真正依赖 `f.shape`），可在证明文件里作为引理一并公开或单独追加。
2. **C5 与 C10 的取舍弹性**：本报告将 C5、C10 改为「截到 `i` 的累计计数」并取得精确延迟 1；若主控认为票面第 3 项只关注单分型读数、不需要累计计数类定理，也可直接删去 C5 与 C10（此时变为须改 4 条、须删 2 条）。
3. **C9 的两面性与见证升级**：C9（`fm31_raw_output_unbounded`）在 `k >= 2` 上有真实改写，故按「只能靠假象成立才阻断」的口径归为可冻结。但若希望所有原始历史读数都严格对齐原始时间轴（避免 `k = 0, 1` 处只能出现 `none -> some`），主控也可以考虑改用 S5（`fm31RawSettledCenterAtEnd` 返回完整 `Option (LocalFractal P)`），它在**全部 `k >= 1`** 上都直接具有 `some -> some'` 真实改写（`k = 0` 为 `none -> some`），且与替换后的 C6 至 C8、C10 共用同一原始时间轴。无论保留 C9 还是改用 S5，都建议将 `Fm31Witnesses.lean` 中对应的无界见证更新为真实的 `some -> some'` 改写族，并为新替换的延迟 1 陈述补齐 `k = 0` 反例见证（合并累计计数与原始中心末端读数均用 `[low, high, low]` 在 `i = 1`；S7 右根末端完整对象用 `[low, high, low, high]` 在 `i = 2`）。
4. **参数前导下划线**：原草稿 `fm31_classifyTriple_adjacent_unique_shape` 中 `_hab`、`_hbc` 及修订稿 `fm31_merged_output_append` 中 `_hf` 带下划线仅为压制 `sorry` 阶段的未使用变量告警，不影响 Lean 定理类型签名。

## 6. 交付产物与 SHA-256

所有产物位于 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/`：

| 文件 | 说明 | SHA-256 |
|---|---|---|
| `Fm31Stmts.revised.lean` | 7 条可冻结 + 6 条替换陈述（共 13 条，已通过 Lean 4.36.0 类型检查） | `23cb2cc69074671a9ce245b765f08df4184f09e0fed07f0b931156367fab0f57` |
| `Fm31Stmts.additions.lean` | 第 4 项建议追加的 4 条陈述（已通过 Lean 4.36.0 类型检查） | `091cf0d7a2ebbe7fff76b406b6e6199ec828745390057acb55975e2805d53590` |
| `REPORT.md` | 本核验报告 | 见目录文件 |
| `scripts/cex_verify.py` | 独立穷举与参数族验证脚本 | 见目录文件 |
| `scripts/verify_replacements.py` | 替换与追加读数穷举验证脚本 | 见目录文件 |
| `scripts/run_tactic_probes.py` | 原 13 条 78 组平凡战术探针脚本 | 见目录文件 |
| `scripts/probe_new_stmts.py` | 新增 10 条 60 组平凡战术探针脚本 | 见目录文件 |
| `logs/` | 构建、类型检查、公理审计、探针及穷举 JSON 日志 | 见目录文件 |
