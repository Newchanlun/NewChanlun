# FM-30（#2623）追加项「最小确认延迟」补充陈述反例先行报告

结论摘要：可冻结 4 条，须改 0 条，须删 0 条。四条补充陈述均通过类型检查，独立有界穷举与专门边界构造零反例，平凡战术探针全部非空洞失败；四条内核见证全部通过 `decide +kernel` 且仅依赖标准公理，无 `sorryAx`。无阻断项，未修改原始草稿文件。

## 1. 环境与输入核对

- 宿主与容器：macOS（Apple Silicon）+ OrbStack Linux（ubuntu questing arm64）。未对共享主检出 `/Users/silencehan/Projects/NewChanlun` 做任何写操作、fetch 或建工作树。
- 开工磁盘空间（详见 `space-mac.log`、`space-orb.log`）：Mac 数据卷可用 32 GiB，外置卷 `/Volumes/AgentStorage` 可用 19 GiB，Orb 原生卷 `/dev/vdb1` 可用 30 G。
- 工作区与基线：在 OrbStack 原生文件系统 `/var/tmp/fm-pre-w4-cex-fm30-settled/repo` 做无 blob 稀疏克隆（仅 `formal_math` 与 `scripts`），检出 `proof/fm-w4-fm30-kline-basics` 提交 `6f8fc4e49a3e7c6f7fbe2ec6d66be443786643f8`。
- 工具链：按基线 `scripts/fm_env.sh` 解析，为 `Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` 与 `Lake version 5.0.0-src+611c117 (Lean version 4.36.0)`。
- 依赖副本：从只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`（7.2G）用 `cp -a` 拷贝至 Orb 原生路径 `/var/tmp/fm-pre-w4-cex-fm30-settled/packages`，并将 `formal_math/.lake/packages` 链接至该独占副本。经 `realpath` 核对，`packages` 与 `packages/mathlib` 均解析到本任务独占目录，副本内唯一符号链接 `batteries/docs/README.md -> ../README.md` 未离开副本。未触碰金源与旧缓存，未编译 Mathlib（仅编译 24 个仓内依赖模块，见 `compile.log`）。
- 输入文件 SHA-256 核对（取自孤立分支 `pack/w4-stmts` 提交 `7ac48036de4ae5f3262e9aa9b381e7537b5c6ace`）：
  - `Fm30SettledStmts.lean`（置于 `formal_math/Chan/Proofs/Fm30SettledStmts.lean`）：`2ae6643bd40e403b815bd04c9b42ef6e6c437ec01ce58777b3a64f1e6f7a57dc`（与任务书一致）
  - `Fm30SettledWitnesses.lean`（置于 `formal_math/ChanTest/Fm30SettledWitnesses.lean`）：`b5451b9f87f3c39ed45abe186b9cc5a2fde988b419090c06d3cd6962b006e5de`（与任务书一致）
- 参照基线定义：已直接阅读 `formal_math/Chan/Defs/Path/History.lean` 第 49 行 `DelayedCausal`、`formal_math/Chan/Defs/Base/Kline.lean`、`formal_math/Chan/Proofs/KlineBasics.lean` 与 `formal_math/Chan/Proofs/HistoryBasics.lean`。
  - `DelayedCausal (f : History A → Nat → B) (k : Nat) : Prop` 确切定义为：`∀ h i, i + k < h.length → f (h.take (i+k+1)) i = f h i`。即对任意有限历史 `h` 与观察下标 `i`，只要 `i + k < h.length`（前缀 `h.take (i + k + 1)` 覆盖下标 `0` 到 `i + k`），前缀读数就必须等于完整历史读数。

## 2. 逐条核验总表

| 名字 | 穷举（界与实例数，单策略计数，双策略一致） | 平凡战术探针 | 判断 | 一句说明 |
| :--- | :--- | :--- | :--- | :--- |
| `fm30SettledRangeAtEnd_causal_one` | 无反例（`Fin 0..3` 长度不超 7、`Fin 4` 长度不超 6；单策略总计 7,398,522 次一步比较，双策略 14,797,044 次；Lean 原生交叉对拍零误差） | `rfl`/`decide`/`simp`/`omega`/`grind`/`aesop` 均失败 | 可冻结 | 读数定义无歧义，存在大量严格前缀下两边有值且相等的非空洞实例，前缀与全史有值无值交叉类为零。 |
| `fm30SettledRangeAtEnd_not_causal_zero` | 无反例（在 `Fin 2..4` 上单策略分别检出 4,626、728,154、2,359,498 个零步不等见证；在 `Fin 0`、`Fin 1` 上零步成立，已内核证出） | `rfl`/`decide`/`simp`/`omega`/`grind`/`aesop` 均失败 | 可冻结 | `[Nontrivial P]` 必要且充分；任意两不同价位即可在两根历史上构造零步反例。 |
| `fm30Settled_getElem_append` | 无反例（对全部切分 `(xs, ys)` 枚举：`Fin 2..3` 总长不超 7、`Fin 4` 总长不超 6；单策略共 10,299,163 对切分、9,214,174 次落定项检验） | `rfl`/`decide`/`simp`/`omega`/`grind`/`aesop` 均失败 | 可冻结 | 在任意延拓下保持输出下标与全部字段；系 `klineNormalize_dropLast_prefix` 与 `klineNormalize_length_mono` 的直接组合推论。 |
| `fm30Settled_getElem_end_window` | 无反例（`Fin 2..3` 长度不超 7、`Fin 4` 长度不超 6；单策略 3,092,278 次落定项检验，三个合取支失败数均为 0） | `rfl`/`decide`/`simp`/`omega`/`grind`/`aesop` 均失败 | 可冻结 | 准确刻画已落定项在 `source.last + 1` 未落定、在 `source.last + 2` 恰落定为同一整项的时间窗。 |

## 3. 分项核验结果

### 3.1 核验项 (1)：读数定义与非空洞性

1. **`find?` 唯一性**：在 `Chan.Defs.Base.klineNormalize` 的输出中，已证定理 `klineNormalize_source_chain` 保证相邻两项满足 `a.source.last + 1 = b.source.first`，配合 `Span.ordered`（`first ≤ last`）推出 `a.source.last < b.source.first ≤ b.source.last`。因此各项来源跨度两两严格不交，且 `source.last` 严格递增。在去尾列 `(klineNormalize policy h).dropLast` 中，满足 `a.source.last == i` 的项至多一个，`find?` 无歧义。独立穷举对全部 2,900,646 条历史（双策略合计）实测来源跨度不交与末端唯一违例数为 0。
2. **`dropLast` 与「已落定」语义**：按 `klineNormalize.loop` 的定义，状态机将已落定项逆序存于 `doneRev`，待定末项存于 `a`，终止返回 `(a :: doneRev).reverse = doneRev.reverse ++ [a]`，其 `dropLast` 恰好等于 `doneRev.reverse`。遇到包含步时仅更新末项 `a` 而 `doneRev` 不变；遇到互不包含步时将旧末项压入 `doneRev`，此后任何延拓均不再改写或删除该项。相反，末项只要遇到与其存在包含关系的下一根（例如等值 K 线），就会改写来源末端乃至高低价。故 `dropLast` 精确对应已落定项集合。
3. **越界与无值处理**：当 `h = []` 或合并结果只有一项时，`dropLast = []`，对任意 `i` 返回 `none`。由 `klineNormalize_getLast_source` 知非空历史末项的 `source.last = h.length - 1`，结合 `source.last` 严格递增，所有已落定项均满足 `a.source.last < h.length - 1`。因此当 `i ≥ h.length - 1`（包含末项下标与所有越界下标 `i ≥ h.length`）或 `i` 落在某合并项内部而非末端时，`find?` 返回 `none`；仅当 `i` 恰是某已落定合并项的 `source.last` 时返回 `some (a.range.lo, a.range.hi)`。
4. **第 1 条非空洞核验与四类拆分统计**：
   独立脚本 `enumerate_independent.py`（日志 `enumerate_independent.log`、数据 `enumerate_independent.json`）对每个满足 `i + 1 < h.length` 的 `(h, i)` 比较 `lhs = fm30SettledRangeAtEnd policy (h.take (i + 2)) i` 与 `rhs = fm30SettledRangeAtEnd policy h i`，按值域有无与前缀是否严格短于全史（`i + 2 < h.length`）统计如下（单策略计数，`.up` 与 `.down` 两种策略完全一致）：

| 价格域与长度界 | 历史数 | 一步比较总数 | 两边有值且相等 | 其中严格前缀 | 两边均无值 | 其中严格前缀 | 前缀有值全史无值 | 前缀无值全史有值 | 两边有值不等 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Fin 0` (len ≤ 7) | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Fin 1` (len ≤ 7) | 8 | 21 | 0 | 0 | 21 | 15 | 0 | 0 | 0 |
| `Fin 2` (len ≤ 7) | 3,280 | 18,045 | 4,626 (25.64%) | 3,654 | 13,419 | 11,115 | 0 | 0 | 0 |
| `Fin 3` (len ≤ 7) | 335,923 | 1,948,356 | 728,154 (37.37%) | 591,144 | 1,220,202 | 1,021,296 | 0 | 0 | 0 |
| `Fin 4` (len ≤ 6) | 1,111,111 | 5,432,100 | 2,359,498 (43.44%) | 1,844,980 | 3,072,602 | 2,476,020 | 0 | 0 | 0 |

   - 「前缀有值而全史无值」与「前缀无值而全史有值」在全部 14,797,044 次一步比较（双策略）中均为 0，从未出现。
   - 「两边都有值且相等」在 `Fin 4` 上占全部比较的 43.44%，在严格前缀比较（4,321,000 次）中占 42.70%（1,844,980 次），并非靠两边均无值而空洞成立。
   - 参数化非空洞实例族：任取 `a < b`、自然数 `n ≥ 0`、`m ≥ 2`，构造历史 `h = List.replicate (n + 1) ⟨a, a⟩ ++ List.replicate m ⟨b, b⟩`，观察下标 `i = n`。此时 `i + 2 = n + 2 < n + 1 + m = h.length`（前缀严格短于全史），且对任意策略均有 `fm30SettledRangeAtEnd policy (h.take (i + 2)) i = some (a, a) = fm30SettledRangeAtEnd policy h i`。在更复杂的含反向包含吸收情形下（见 `CheckNecessity.lean` 中的 `targeted_new_item_reabsorbed_up`），`h = [[0,1], [1,3], [2,3], [0,2], [1,2], [2,3]]` 在 `i = 0`（值 `some (0, 1)`）与 `i = 2`（值 `some (2, 3)`）处均通过 `decide +kernel` 验证严格前缀与全史同为有值且相等。

### 3.2 核验项 (2)：有界穷举、Lean 原生对拍与专门边界构造

1. **有界穷举汇总（每种策略计数，`.up` 与 `.down` 一致）**：

| 价格域与长度界 | 历史数 | 第 1 条比较 / 反例 | 第 2 条比较 / 零步不等数 | 第 3 条切分对 / 落定检验 / 反例 | 第 4 条落定检验 / 三支失败 |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `Fin 0` (len ≤ 7) | 1 | 0 / 0 | 0 / 0 | 1 / 0 / 0 | 0 / (0, 0, 0) |
| `Fin 1` (len ≤ 7) | 8 | 21 / 0 | 28 / 0 | 36 / 0 / 0 | 0 / (0, 0, 0) |
| `Fin 2` (len ≤ 7) | 3,280 | 18,045 / 0 | 21,324 / 4,626 | 24,604 / 14,526 / 0 | 4,626 / (0, 0, 0) |
| `Fin 3` (len ≤ 7) | 335,923 | 1,948,356 / 0 | 2,284,278 / 728,154 | 2,620,201 / 2,401,170 / 0 | 728,154 / (0, 0, 0) |
| `Fin 4` (len ≤ 6) | 1,111,111 | 5,432,100 / 0 | 6,543,210 / 2,359,498 | 7,654,321 / 6,798,478 / 0 | 2,359,498 / (0, 0, 0) |

2. **Lean 原生实现交叉对拍**：使用 `EnumerateLean.lean` 直接调用仓内 `Chan.Defs.Base.klineNormalize` 与草稿 `fm30SettledRangeAtEnd` 运行 `Fin 0..1`（len ≤ 5）、`Fin 2`（len ≤ 6）、`Fin 3`（len ≤ 5）、`Fin 4`（len ≤ 4）各两种策略共 10 组配置（日志 `enumerate-lean.log`），再用 `cross_check.py` 与独立 Python 实现逐项比对（日志 `cross-check.log`），10 组所有计数逐位一致，差异数为 0。
3. **专门边界构造**：在 `enumerate_independent.py` 中手工构造 13 类边界历史，对 `.up` 与 `.down` 共运行 26 组测试，涵盖空历史、单根、首对即包含（内包与外包、后接上涨与下跌）、长包含链后才出新项（上破与下破）、等值 K 线链及等值后跳变、新项出现并落定前项后自身又被后续 K 线包含并入（合并方向由更早的已落定项决定，包括先上后下与先下后上方向翻转）、外包线吞掉最高价后再延拓等全部情形。26 组测试对第 1、3、4 条全部零失败。新项出现后被后续 K 线并入且受更早项方向支配的关键情形同时在 `CheckNecessity.lean` 中通过 `decide +kernel` 内核验证（`targeted_new_item_reabsorbed_up`）：已落定项在后续合并中保持完全不变，被并入的是新的待定末项，待该末项再遇到下一根互不包含 K 线时才在其新 `source.last` 处落定。

### 3.3 核验项 (3)：前提精确性与合取支独立性

1. **第 2 条的 `[Nontrivial P]`**：必要且充分。在 `CheckNecessity.lean` 中已用 Lean 内核证出 `fin0_causal_zero`（空价格域 `Fin 0` 上 `DelayedCausal ... 0` 空洞成立）与 `fin1_causal_zero`（单点价格域 `Fin 1` 上任意非空历史规范化长度恒为 1，`dropLast` 恒为空，故 `DelayedCausal ... 0` 亦成立）。因此不能删去 `[Nontrivial P]`，也不能削弱为 `[Nonempty P]`。
2. **第 1、3、4 条的通用性**：在任意 `[LinearOrder P]`（含空与单点价格域）及任意 `InitIncludePolicy` 下均成立。空或单点价格域上第 1 条两边恒为 `none` 成立，第 3、4 条因 `dropLast = []` 前提空洞成立，无需额外前提。
3. **第 4 条三个合取支的独立性**：
   - 满足前提 `ha : (klineNormalize policy h).dropLast[j]? = some a` 时，三个合取支均恒成立，不会单独失败。
   - 若撤去前提中的 `.dropLast`（改为允许 `a` 是整列末项），则在两根历史 `[[0,0], [1,1]]` 的第 1 项上，支 1（`a.source.last + 1 < h.length`）与支 3（`h.take (a.source.last + 2)` 去尾第 1 项为 `some a`）均失败，已在 `CheckNecessity.lean` 中由 `s4_without_dropLast_fails` 经 `decide +kernel` 核证。
   - 支 2（`h.take (a.source.last + 1)` 处为 `none`）与支 3（`h.take (a.source.last + 2)` 处为 `some a`）互不蕴含，共同夹紧确切落定时点。
   - 逻辑上支 3 可推出支 1（因 `h.take (a.source.last + 2)` 存在落定项 `a`，其长度必严格大于 `a.source.last + 1`，进而 `h.length > a.source.last + 1`），显式写出支 1 能直接表明 `a.source.last + 2 ≤ h.length` 未越界截平，写法合理。

### 3.4 核验项 (4)：平凡战术探针

使用 `run_probes.py` 对 4 条定理分别单独测试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`（共 24 次独立 `lake env lean` 调用，汇总见 `probes-summary.log`，详细报错见 `probes-detail.log`）：

| 定理 | `rfl` | `decide` | `simp` | `omega` | `grind` | `aesop` | 空洞判断 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `fm30SettledRangeAtEnd_causal_one` | FAIL | FAIL | FAIL | FAIL | FAIL | FAIL | 非空洞 |
| `fm30SettledRangeAtEnd_not_causal_zero` | FAIL | FAIL | FAIL | FAIL | FAIL | FAIL | 非空洞 |
| `fm30Settled_getElem_append` | FAIL | FAIL | FAIL | FAIL | FAIL | FAIL | 非空洞 |
| `fm30Settled_getElem_end_window` | FAIL | FAIL | FAIL | FAIL | FAIL | FAIL | 非空洞 |

所有 24 次失败均为目标无法由该单步战术关闭，未出现环境或导入报错。

### 3.5 核验项 (5)：与已证定理的关系

- 起草报告称第 3 条 `fm30Settled_getElem_append` 是 `klineNormalize_dropLast_prefix`（`KlineBasics.lean:751`）与 `klineNormalize_length_mono`（`KlineBasics.lean:766`）的直接推论。核验结果：**该说法属实**。已在独立核验文件 `CheckNecessity.lean` 的 `check_s3_direct` 中仅凭这两条已证定理与标准 `List` 索引引理直接推出第 3 条（约 15 行，`#print axioms` 仅 `[propext, Quot.sound]`）。
- 第 3 条是否与某条已证定理是同一个陈述的换写：
  - 它**不是**单条 `klineNormalize_dropLast_prefix` 的单纯换写。`klineNormalize_dropLast_prefix` 的结论是 `(klineNormalize policy xs).dropLast <+: klineNormalize policy (xs ++ ys)`，右侧为整列而不带 `.dropLast`，单凭它不能直接说明原落定项在延拓后仍处于已落定区（非末项）；第 3 条右侧明确落在 `.dropLast[j]?`，需要与 `klineNormalize_length_mono` 结合才能得出。
  - 但从数学内容看，第 3 条完全等价于由上述两条已证定理直接组合得到的 `(klineNormalize policy xs).dropLast <+: (klineNormalize policy (xs ++ ys)).dropLast` 的逐下标写法，没有引入新的算法结构信息，属于下游使用友好的组合推论。是否作为公开定理冻结入库由主控权衡，不构成阻断。

### 3.6 核验项 (6)：四条内核见证

`lake build ChanTest.Fm30SettledWitnesses` 退出 0（见 `compile.log`），经 `CheckAxioms.lean` 查 `#print axioms`（见 `axioms-and-necessity.log`），四条见证均仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`：

1. `fm30Settled_end_delay_witness`：历史 `[[0,0],[0,0],[1,1],[1,1]]`、`i = 1`，验证 `i + 1 < h.length` 且两种策略下零步 `none`、一步 `some (0, 0)`、全史 `some (0, 0)`。名实完全相符。
2. `fm30Settled_index_window_witness`：同一历史在输出下标 `0`，验证截断长度 2 为 `none`、长度 3 与全史均为同一完整 `MergedBar`（含 `range`、`source = [0,1]`、`lowAt = 0`、`highAt = 0`）。名实完全相符。
3. `fm30Settled_pending_rewrite_witness`：从 `[0,1]` 分别在 `.up` 下追加 `[1,1]`、在 `.down` 下追加 `[0,0]`，验证输出仍仅有一项且值域端点与 `source.last` 均被改写。名实完全相符。
4. `fm30Settled_other_index_one_counterexample`：历史 `[[0,0],[0,0],[1,1]]`、`i = 0`，验证 `i + 1 < h.length` 且按归属（`fm30SettledByOwner`）与按输出下标（`fm30SettledByOutput`）读已落定值域时，一步前缀均为 `none` 而全史均为 `some (0, 0)`。名实完全相符。

### 3.7 核验项 (7)：与已冻结四条合并对票面问题的回答

已冻结四条（`pack/w4-stmts/Fm30DelayFrozen.lean`，提交 `52d11a5c4f5a09d74bf3814d62913ed932c5b9e0`）已给出：
- 归属下标 `fm30DelayOwnerAt` 满足 `DelayedCausal ... 0`（最小延迟为 0）；
- 未去尾的输出值域 `fm30DelayRangeAt`、来源跨度 `fm30DelaySpanAt` 与整列根数 `fm30DelayOutputCount` 对任意 `k` 均不满足 `DelayedCausal`（延迟无界）。

本轮四条补充陈述与上述四条合起来，完整回答了票 #2623 追加项「使 `DelayedCausal` 成立的最小延迟与再少一步不行的见证，或延迟无界的见证」：既说明了哪些整列与替代落定读数延迟无界、哪个读数零延迟，又给出了使已落定值域具有有限最小 `DelayedCausal` 延迟（精确为 1 根）的自然读数及其再少一步（0 根）不行的否定定理与见证。

供主控写结论照用的边界表述：
- 「最小确认延迟是 1 根」仅在按原始下标读取「恰在该下标结束的已落定合并项值域」（`fm30SettledRangeAtEnd`，且价格域至少有两个不同值）的 `DelayedCausal` 语义下成立，以及在按输出下标从已落定项自身来源末端 `source.last` 起算落定时间窗的语义下成立。
- 「最小确认延迟是 1 根」在读取未去尾的整列输出（值域、来源跨度、整列根数均延迟无界）、读取原始 K 线归属合并项下标（最小延迟为 0 根），以及按归属下标或输出下标无条件读取已落定项值域（因连续包含链可任意延长待定期，延迟无界）下均不成立。

## 4. 阻断与替换签名

无阻断项。四条陈述均可按原签名冻结，未修改原草稿文件。

## 5. 观察

1. **第 3 条与已有定理的重叠度**：如第 3.5 节所述，`fm30Settled_getElem_append` 与 `klineNormalize_dropLast_prefix` + `klineNormalize_length_mono` 组合后的前缀陈述等价，证明仅需十余行标准列表操作。它虽不属阻断项，且作为「已落定项逐下标稳定」的直接接口可供第 1、4 条复用，但若主控希望控制冻结定理数量，也可以将其视为引理而不单列核心结论。
2. **第 4 条支 1 的角色**：`a.source.last + 1 < h.length` 逻辑上可由支 3 反推，但在陈述里显式列出支 1 可以直观保证 `h.take (a.source.last + 2)` 不触发越界截平，阅读体验更好，建议保留。
3. **两类替代落定读数的无界性**：`fm30Settled_other_index_one_counterexample` 只演示了 `k = 1` 的反例，但把其中的前两根 `[0,0]` 替换为 `k + 1` 根 `[0,0]` 再接一根 `[1,1]`，可见 `fm30SettledByOwner` 与 `fm30SettledByOutput` 实际上对任意 `k` 都延迟无界。这正是为何「延迟为 1」必须绑定到「来源末端下标」而非「归属下标」或「输出下标」。
4. **计数对偶对称性**：全部有限价格域（`Fin 0` 至 `Fin 4`）上，`.up` 与 `.down` 两种初始策略的每一项统计数字均完全相同，这与仓内已证的镜像对偶定理 `klineNormalize_dual` 高度一致。

## 6. 任务目录产物清单

- `REPORT.md`：本报告
- `Fm30SettledStmts.orig.lean`、`Fm30SettledWitnesses.orig.lean`：核对过 SHA-256 的原始草稿副本
- `enumerate_independent.py`、`enumerate_independent.log`、`enumerate_independent.json`：独立 Python 有界穷举与 26 组专门边界构造脚本与结果
- `EnumerateLean.lean`、`enumerate-lean.log`：Lean 原生定义直接执行穷举脚本与日志
- `cross_check.py`、`cross-check.log`：Python 与 Lean 原生计数逐位对拍脚本与日志（10/10 零差异）
- `CheckAxioms.lean`、`CheckNecessity.lean`、`axioms-and-necessity.log`：见证公理核查、`Fin 0`/`Fin 1` 零延迟反证、第 3 条直接推论验证与边界构造内核见证
- `run_probes.py`、`probes-run.log`、`probes-summary.log`、`probes-detail.log`：24 项平凡战术探针脚本与完整日志
- `compile.log`、`space-mac.log`、`space-orb.log`、`cleanup.log`：编译、磁盘空间与环境清理日志
