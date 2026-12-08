# FM-50（#2669）M18 无限走势与可观测性陈述草稿反例先行报告

结论摘要：可冻结 23 条，须改 2 条，须删 0 条，建议追加 1 条。

## 一、任务信息、输入校验与环境快照

* 仓库：`Newchanlun/NewChanlun`
* 票号：#2669（FM-50，M18 `Chan/Defs/Limits/Liveness`）
* 主干基线：`93e86d558563463f1765b880ae1eb91b454ee6b6`
* 工具链：`Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`，`Lake version 5.0.0-src+611c117`，在 OrbStack `ubuntu` arm64 通过 `scripts/fm_env.sh` 加载，只读挂载金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`，未写金源且未编译 Mathlib。
* 输入核验（全部 SHA-256 与任务书一致）：
  * 任务书 `pack/w4-stmts/briefs/CEX-FM-50.md`（提交 `88844506f6db8ecba97c217b91641c78574c11ef`）：`c40d374bd9fbc396702186219878b3354c6086b0923dcc1a2b2c2d856dbd2b75`
  * 待核陈述 `pack/w4-stmts/draft/Fm50Stmts.lean`（提交 `71d887fd413ec160980edbc898dc7cf59bb67b6a`，25 条 `sorry`）：`471885c7748ec95c202bd2d360e9806054bd822a179f5a1ed51332ee855a13fd`
  * 待核见证 `pack/w4-stmts/draft/Fm50Witnesses.lean`（同提交，12 条内核见证）：`6184a763653a6260c2044726c84ab01d77afbb82e62a9035491dd50e4646fd67`
  * 起草报告 `pre-research/fm-pre-w4-draft-fm50/REPORT.md`（提交 `eb557ae63a4532358c6127526d826593745b541e`）：`7e4094ba0b578fd0f76a4b5699120d0030f137281d8a63b2c535030391d965e5`
* 清理记录：旧工位残留的任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm50/` 与 Orb 挂载点 `mac on /var/tmp/fm-pre-w4-cex-fm50/repo/formal_math/.lake/packages` 已先卸载并完整删除重建，未采用任何残留产物。

### 环境盘容快照（`df -h`）

macOS 宿主（日志 `df-mac.log`）：

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    58Gi    22%    459k  609M    0%   /
/dev/disk3s5         926Gi   823Gi    58Gi    94%     16M  609M    3%   /System/Volumes/Data
/dev/disk7s1         931Gi   906Gi    26Gi    98%     13M  269M    5%   /Volumes/AgentStorage
OrbStack:/OrbStack   113Gi    58Gi    55Gi    52%       0     0     -   /Users/silencehan/OrbStack
```

OrbStack Linux `ubuntu`（日志 `df-orb.log`）：

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       114G   58G   56G  52% /
tmpfs            13G  4.0K   13G   1% /tmp
mac             927G  869G   59G  94% /mnt/mac
```

## 二、「主干已有」各行核对（要核第 1 项）

逐条读取主干基线 `93e86d558563463f1765b880ae1eb91b454ee6b6` 的实际声明签名，核查是否存在多余前提、类型收缩或口径偏差：

| 项 | 起草方宣称「主干已有」的声明 | 实际签名与前提核对 | 结论 |
|---|---|---|---|
| 3a | `Chan.Proofs.DivergenceCloseout.weakSafety_imp_unbounded`（`DivergenceCloseout.lean:187-192`） | `{P : Type u} [LinearOrder P] (r : BlockRule.{u}) (rs : StageReader P r) (b : Decomposition P → Prop) : WeakSafetySpec r rs b → UnboundedWeakSafetySpec r rs b`。完全宇宙多态，无多余前提。 | 属实（完整覆盖） |
| 3b | `Chan.Proofs.DivergenceCloseout.weakSafety_exit_in_third_leg`（`DivergenceCloseout.lean:200-210`） | `{P : Type u} [LinearOrder P] (x : ℕ → P) (z : Center P) (buy : Nat) (b : x buy = z.a.range.lo) (before : buy < z.c.source.first) (realized : ∃ t, z.c.source.first ≤ t ∧ t ≤ z.c.source.last ∧ x t = z.c.range.hi) : ∃ t, buy < t ∧ z.c.source.first ≤ t ∧ t ≤ z.c.source.last ∧ x buy ≤ x t`。宇宙多态，三项前提均是几何引理成立所必需，与票面点名项一致。伴随定理 `third_leg_of_observed`（`:217-233`）限于 `ℚ`，起草报告已如实标注。 | 属实（完整覆盖） |
| 4a | `Chan.Proofs.DivergenceLimitsBoundedTerm.{BoundedTerminationUniform, BoundedTerminationPerLayer, BoundedTerminationAtDepth, t1_eq_main, t1_implies_t2, t2_iff_forall_t3, t1_iff_forall_t3_const, t1_t2_t3_equiv_on_single_depth, t2_implies_t1_of_bounded_depth}`（`DivergenceLimitsBoundedTerm.lean:58-209`） | 六条关系定理全部宇宙多态 `{P : Type u} [LinearOrder P] {Id : Type*}`，无多余前提，确实覆盖两读法及基本蕴含（同文件 `:290-322` 带 `StepsMonotone`/`CarryCapBridge` 且限于 `ℚ` 的两条未列入覆盖）。 | 属实（大部分覆盖） |
| 5a | `Chan.Audit.Math.Fm84B37.{seedCore, countBoundary, withinNineWindow, refuteNoUpgradeBoundary, endingGeometryDoesNotSupplyMonitor, midpointExitWithoutThird}`（`Fm84B37.lean:35-90`） | 核对 #2630 结论对账评论（`issuecomment-7513078608`）与 `Fm84B37.lean` 全文：六条均为无额外前提的具体证书，完整覆盖 B-37 字面窗口与无升级边界否证层。 | 属实（完整覆盖） |

汇总：起草方宣称「主干已有」的各行全部属实，无「主干已有不属实」而需按缺陈述补列的项目。

## 三、25 条陈述逐条核验表与探针结果

说明：
* **裸探针**（日志 `tactic_probes.log`）：在原草稿 imports 下（`aesop` 额外测试了 `import Aesop` 与原 imports 两种环境，实测原 imports 已内置 `aesop`）对 25 条陈述依次单独尝试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop` 共 150 次，全部失败（记为 `6/6 FAIL`），原因是目标主定义（`prefixOf`、`PrefixObservable`、`EventuallyStable`、`DecompExistsSpec`、`BoundedTerminationSpec` 等）均未标 `@[simp]`/`@[grind]`/`@[aesop]`。
* **展开探针**（日志 `tactic_probes_unfolded.log`）：为排除未展开定义掩盖空洞性的可能，补充测试了展开主定义后的 `simp [defs]`、`dsimp [defs] at *; grind`、`dsimp [defs] at *; aesop`，结果记于「展开探针」列，并逐一判断是否空洞。
* **独立穷举**（脚本 `scripts/exhaustive_cex_fm50.py`，日志 `exhaustive_cex.log`）：含空输入、单元素输入、边界下标（`0`、`1`、`m = n`）、字段乱填但合法的 `AltSeq`/`Center`/`Decomposition`/`StageReader`、带最小元的 `Fin 1`/`Fin 2`/`Fin 3` 与截断 `Int`、以及越界缺省读数。

| # | 项 | 定理名 | 穷举界与实例数 | 裸探针 | 展开探针通过 | 前提与空洞性核查 | 定性 |
|---|---|---|---|---|---|---|---|
| 1 | 1a | `prefixOf_length` | `Fin 2` 256 路径 + `Fin 3` 243 路径，`n ≤ 6`；3007 例，0 反例 | 6/6 FAIL | `simp`/`grind`/`aesop` | 无前提；长度基本恒等式，非空洞 | 可冻结 |
| 2 | 1a | `prefixOf_eq_iff` | 同上 64×64 对 × `n ≤ 6`（含 `n=0`）；49152 例，0 反例 | 6/6 FAIL | 全 FAIL | 无前提；语义完整，非空洞 | 可冻结 |
| 3 | 1a | `prefixOf_isPrefix_of_le` | `0 ≤ m ≤ n ≤ 6`（含 `m=0, m=n`）；10813 例，0 反例 | 6/6 FAIL | 全 FAIL | `m ≤ n` 可满足且必要，非空洞 | 可冻结 |
| 4 | 1a | `prefixOf_eq_of_le` | 64×64 对 × `0 ≤ m ≤ n ≤ 6`；62936 例，0 反例 | 6/6 FAIL | 全 FAIL | 两前提可满足且必要，非空洞 | 可冻结 |
| 5 | 1a | `prefixObservable_true` | `{0,1}^4` 柱集空间全集；0 反例 | 6/6 FAIL | `simp`/`grind`/`aesop` | 无前提；拓扑全集开性基础引理，非空洞 | 可冻结 |
| 6 | 1a | `prefixObservable_false` | `{0,1}^4` 柱集空间空集；0 反例 | 6/6 FAIL | `simp`/`grind`/`aesop` | 无前提；拓扑空集开性基础引理，非空洞 | 可冻结 |
| 7 | 1a | `prefixObservable_and` | 64×64 开集对（含空集、全集、单柱集）；4096 例，0 反例 | 6/6 FAIL | 全 FAIL | 前提可满足且必要，非空洞 | 可冻结 |
| 8 | 1a | `prefixObservable_or` | 同上 64×64 开集对；4096 例，0 反例 | 6/6 FAIL | 全 FAIL | 前提可满足且必要，非空洞 | 可冻结 |
| 9 | 1a | `prefixObservable_iExists` | 177 组指标族（含空族、单族、至多 9 元族）；0 反例 | 6/6 FAIL | 全 FAIL | 任意指标 `ι : Type*` 无需可数性，量词次序恰当 | 可冻结 |
| 10 | 1a | `prefixObservable_exists_prefixPred` | 200 组随机有限历史谓词（含空历史）；0 反例 | 6/6 FAIL | 全 FAIL | 无前提；非空洞 | 可冻结 |
| 11 | 1a | `prefixObservable_iff_exists_prefixPred` | 全部 256 个长度 3 柱集谓词双向还原；256 例，0 反例 | 6/6 FAIL | 全 FAIL | 无前提；`P` 为空类型时亦严格成立 | 可冻结 |
| 12 | 1a | `prefixObservable_confirmed_value` | 6 种读数器（含越界默认 99）× 4 目标值；24 例，0 反例 | 6/6 FAIL | 全 FAIL | 无前提；系第 10 条在 `Confirmed` 上的语义桥接实例，非空洞 | 可冻结 |
| 13 | 1b | `eventuallyStable_iff_exists_tail` | 36 条最终周期路径 × 17 读数器（窗 30）；612 例，0 反例 | 6/6 FAIL | 全 FAIL | 无前提；`V` 无需 `Nonempty`（`x` 已提供 `readout (prefixOf x 0)`） | 可冻结 |
| 14 | 1b | `eventuallyStable_iff_limitStable` | 同上 612 例，0 反例 | 6/6 FAIL | 全 FAIL | 非主干同题：桥接 `Filter.EventuallyConst` 与 `History.LimitStable` | 可冻结 |
| 15 | 1b | `eventuallyStable_of_confirmed_prefix` | 36 路径 × 6 类可确认读数器；216 例，0 反例 | 6/6 FAIL | 全 FAIL | `Confirmed` 前提可满足且必要 | 可冻结 |
| 16 | 1b | `eventuallyStable_of_delayedCausal` | 36 路径 × `k ∈ {0,1,2}` × `i ∈ {0..3}`；432 例，0 反例 | 6/6 FAIL | 全 FAIL | `DelayedCausal` 可满足且必要，稳定于 `n = i + k + 1` | 可冻结 |
| 17 | 1b | `eventuallyStable_comp` | 36 路径 × 稳定读数器 × 3 后复合函数；1674 例，0 反例 | 6/6 FAIL | 全 FAIL | 前提可满足且必要 | 可冻结 |
| 18 | 1b | `eventuallyStable_const` | 36 路径常值读数；36 例，0 反例 | 6/6 FAIL | `simp`/`aesop` | 无前提；常值读数基本性质，非空洞 | 可冻结 |
| 19 | 2 | `decompExistsSpec_all_rules` | 6 类特型规则 + 1000 组随机/越界规则 × `L ∈ 0..6`；1042 例，0 反例 | 6/6 FAIL | 全 FAIL | 规格本身宽导致无条件成立，但与票面第 2 项原意完全相符 | 可冻结 |
| 20 | 3c | `weakSafety_of_unbounded_of_immediate_registration` | `Fin 1`/`Fin 2`/`Fin 3`/`Int` 截断，共 112 模型（1199 路径）；无 `hnoBot` 亦 0 反例 | 6/6 FAIL | 全 FAIL | **阻断（多余前提扭曲语义）**：`hnoBot` 完全多余，误排除 `Nat`/`Fin k` 等带最小元合法价序（内核铁证已证零选择公理去掉 `hnoBot` 成立） | **须改** |
| 21 | 4a | `boundedTerminationSpec_mono_bound` | 200 随机模型（含空 `live`/`pending`）× `b₁ ≤ b₂ ≤ 5`；1254 例，0 反例 | 6/6 FAIL | `grind` | 两前提可满足且必要；标准单调性引理，非空洞 | 可冻结 |
| 22 | 4a | `boundedTerminationPerLayer_mono_bound` | 200 模型随机 `f ≤ g`；23 有效例，0 反例 | 6/6 FAIL | `grind` | 两前提可满足且必要；标准单调性引理，非空洞 | 可冻结 |
| 23 | 4a | `exists_uniform_iff_exists_bounded_perLayer` | 200 模型双向核验；200 例，0 反例 | 6/6 FAIL | 全 FAIL | 无前提；精准补全主干 T1 与有界 T2 充要刻画 | 可冻结 |
| 24 | 4a | `not_boundedTerminationSpec_zero` | 200 模型（193 非空例否定 0 界，7 空例 0 界空真）；0 反例 | 6/6 FAIL | `grind`/`aesop` | `hinh` 恰好充要，不依赖缺省值，非空洞 | 可冻结 |
| 25 | 4b | `not_uniform_boundedTermination_of_minThree_tower` | 4 类任意塔高函数 × `B ∈ 0..14` + 内核证明；无 `hmin`/`hlen`/`hvalid` 亦恒成立 | 6/6 FAIL | 全 FAIL | **阻断（死前提致空洞/与宣称不符）**：`hpend` 固定同一 `x` 于 `prefixOf x 0 = []`，有限集合 `{1..B}` 自动有最大塔高 `M`，`hmin`/`hlen`/`hvalid`/`blocksOf ≠ []` 全部是死前提 | **须改** |

## 四、专项核查详述（要核第 2 至 6 项）

### 1. 第 1 项特别核查（要核第 2 项）

* **`prefixObservable_iExists` 的量词次序与可数性**：`PrefixObservable` 刻画的是离散 `P` 的乘积拓扑 `Nat → P` 中的开集。拓扑开集对任意指标集 `ι : Type*`（含空、有限、可数、不可数）的并均封闭，无需可数性前提，亦无需选择公理；量词 `∀ x, (∃ i, Q i x) → ∃ n, ...` 次序正确。
* **`eventuallyStable_iff_limitStable` 与主干 `HistoryBasics`**：核查 `Chan/Proofs/HistoryBasics.lean` 全文（364 行），该文件仅导入 `Chan.Defs.Path.History`，未导入 `Chan.Defs.Limits.Liveness`，且仅包含 4 条关于固定极限值 `LimitStableTo` 的定理（`:297-362`），未为存在量词版 `LimitStable` 建桥。`EventuallyStable` 由 Mathlib `Filter.EventuallyConst ... Filter.atTop` 定义，`LimitStable` 由显式 `∃ v n, ∀ m ≥ n, ...` 定义，二者不是直接换名，亦非与主干同题。
* **补集与可数交不封闭反例重跑**：Python 穷举对 `n = 0..20` 均构造出共享前 `n` 项的延拓反例；`Fm50Witnesses.lean` 中 `wit_prefixObservable_open_and_complement_fails` 与 `wit_prefixObservable_countable_inter_fails` 内核重跑通过，仅依赖 `[propext, Quot.sound]`。
* **读数函数越界与缺省值检查**：`prefixOf x 0 = []`、越界索引返回 `none` 或默认常值时，第 1 至 18 条均对一般 `readout : History P → V` 与 `pred : History P → Prop` 成立，结论不依赖特定缺省值。

### 2. 第 2 项 `DecompExistsSpec` 平凡性剖析与候选更强陈述（要核第 3 项）

* **确切定义**（`Chan/Defs/Limits/Liveness.lean:41-46`）：对任意历史 `h`，存在合法塔 `t : LevelTower rule dir (extractBase h)` 满足 `ValidDecomp t = true`，且当 `rule.ends 0 (extractBase h).items [] 0 ≠ []` 时首层切点表以 `0 :: j :: rest` 起首且 `(rule.rank 0 (extractBase h).items [] 0 j).isSome = true`。
* **无条件成立且确属规格过宽导致的平凡**：
  1. 无首块候选时，0 行空塔 `emptyTower` 满足 `ValidDecomp = true` 且进展前件为假；
  2. 有首块候选 `(j, sc) ∈ rule.ends 0 b.items [] 0` 时，由 `BlockRule.ends` 的范围过滤自动保证 `0 < j ≤ b.items.length` 且 `rule.rank 0 b.items [] 0 j = some sc`，单行单块 `[0, j]` 塔即可无条件通过 `CutChain`、`Stage.ascend`、`BlockRule.coarsen` 与 `ValidDecomp`；
  3. 平凡根源在于 `DecompExistsSpec` 只约束第 0 层首个块 `(0, j)`，不要求第 0 层尾部穷尽、不要求局部占优、不要求向上粗化或塔顶穷尽，也不依赖 `InterfaceLaws`、`DeterministicRule` 或 `MinThree`。
* **票面预期判断**：票面第 2 项原文即「新式 `DecompExistsSpec` 对一切规则成立（附录第四节）」，本身即预期该结论对一切规则成立以标定新式存在规格的能力边界。因此第 19 条 `decompExistsSpec_all_rules` 与票面相符，属可冻结陈述。
* **更有内容的候选陈述在小模型（`L ∈ 0..9`）上的实算真假表**（日志 `exhaustive_cex.log`）：
  * **候选 A（要求塔非空：`∀ h, ∃ t, ValidDecomp t = true ∧ t.cuts ≠ []`）**：对所测全部 5 类规则均**为假**（在空基底 `L = 0` 上任何规则都不存在非空塔；`silentRule` 在任意 `L` 上均无非空塔；`clean3Rule`/`tieRule` 在 `L < 3` 上无非空塔）。
  * **候选 B（要求合法且逐层尾部穷尽与塔顶起点 0 穷尽：`∀ h, ∃ t, ValidDecomp t = true ∧ LayerExhaustive t`，不要求确定性）**：在 `silentRule`、`twoSegRule`、`tieRule`、`clean3Rule` 上为**真**（含存在平局的 `tieRule`），但在 1 段成块的 `badNoLawsRule` 上对所有 `L ≥ 1` 为**假**（每升一层段数不减，有限塔顶恒可继续成块）。已在独立内核脚本 `scripts/cex_kernel_proofs.lean` 中证出定理 `CexAuditFm50.badNoLaws_no_topZeroExhaust`（零 `sorry`），证明对 `badNoLawsRule` 在 1 段基底 `oneSegBase` 上任意 `LevelTower` 均不满足 `TopZeroExhaust`。
  * **候选 C（要求存在局部规范塔：`∀ h, ∃ t : LocalCanonicalDecomp rule dir (extractBase h), True`）**：在 `silentRule`、`twoSegRule`、`clean3Rule` 上为**真**，而在 `badNoLawsRule`（`L ≥ 1`，无限上升）与 `tieRule`（`L ≥ 4`，首块 3 与 4 平局无唯一占优）上均为**假**。

### 3. 第 3 项反方向阻断剖析与规格级分离核实（要核第 4 项）

* **前提可满足性与是否恰好**：
  * 两前提在 `Int` + `immediateWsReader` 上确实同时可满足（`wit_immediate_registration_premises` 内核通过）。
  * **但两前提并不恰好**：
    1. **即时登记 `hreg` 严格必要**：去掉 `hreg` 后，即使在 `Int`（满足 `hnoBot`）或 `Fin 2`、`Fin 3` 上，延迟登记模型 `delayedWsReader` 均给出 `UnboundedWeakSafetySpec ∧ ¬ WeakSafetySpec` 的全路径反例。
    2. **价序无最小元 `hnoBot` 完全多余**：对任意 `[LinearOrder P]`（含 `Nat`、`Fin 1`、`Fin 2` 等带最小元价序），在 `m = z.c.source.last` 处只需对 `x buy ≤ x m` 与 `x m < x buy` 二分：前者直接取 `exitTime = m` 立即得证；后者直接以 `x m` 本身作为严格低于买价的尾价构造截断路径 `y i := if i ≤ m then x i else x m`，经 `hreg` 与 `UnboundedWeakSafetySpec` 迫使 `exitTime ≤ m`。已在 `scripts/cex_kernel_proofs.lean` 中完成内核证明 `CexAuditFm50.weakSafety_of_unbounded_of_immediate_registration_noBot`（依赖公理仅为 `[propext, Quot.sound]`，甚至无需 `Classical.choice`）。
  * **阻断定性**：保留 `hnoBot` 会把 `Nat` 及全部有限/非负价序错误排除出「两读法等价条件」，与票面第 3 项针对任意 `[LinearOrder P]` 刻画两读法关系的语义不符，判为**须改**。
* **分离见证 `wit_unboundedWeakSafety_without_weakSafety` 重跑与核实**：
  * 内核重跑通过，无 `sorryAx`；其类型为 `UnboundedWeakSafetySpec carryDefault delayedWsReader wsBuyNow ∧ ¬ WeakSafetySpec carryDefault delayedWsReader wsBuyNow`，其中 `UnboundedWeakSafetySpec` 全称量化全部路径 `x : InfPath Int`，确属**全路径规格级分离**（而非单路径断言）。
  * 但须注意：`delayedWsReader` 系手给常量开关读层器（仅当 `h[0] ≤ h[4]` 时输出手给常量 `formedWsDecomp`），仅在类型标签上绑定 `carryDefault`，并未由 `carryDefault` 规则动态算得。

### 4. 第 4 项量词次序、第 25 条死前提阻断与定量下界修正（要核第 5 项）

* **两读法确切量词次序**：
  * 跨层共用界 `BoundedTerminationSpec`（`Liveness.lean:65-71`，同 `BoundedTerminationUniform`）：常数 `bound : Nat` 位于最外层，即存在形式为 `∃ bound, ∀ x, live x → ∀ n depth id, pending id (readStage depth (prefixOf x n)).val → ∃ m, n < m ∧ m ≤ n + bound ∧ (complete ... ∨ ∃ higher > depth, promoted ...)`。
  * 按层变界 `BoundedTerminationPerLayer`（`DivergenceLimitsBoundedTerm.lean:68-75`）：界函数 `boundFn : Nat → Nat` 随层深变化，即 `∀ x, live x → ∀ n depth id, ... → ∃ m, n < m ∧ m ≤ n + boundFn depth ∧ ...`。
* **第 21 至 24 条**：穷举与探针均验证无反例、前提恰当、语义清晰，全部可冻结。
* **第 25 条 `not_uniform_boundedTermination_of_minThree_tower` 的致命死前提阻断**：
  * 原陈述以 `hpend : ∃ x, live x ∧ ∀ k, ∃ depth id, k ≤ depth ∧ pending id (readStage depth (prefixOf x 0)).val` 为前提，宣称靠 `MinThree`、`hlen`、`hvalid` 与 `ThreeFold` 指数深度界否定任意跨层共用界 `B`。
  * 实际上，对固定的路径 `x` 与常数 `B`，`BoundedTerminationSpec ... B` 在 `n = 0` 起步时仅能落在有限前缀集合 `{prefixOf x 1, ..., prefixOf x B}` 中；每个前缀对应的 `LevelTower` 只有有限行，取其最大行数 `M = maxRowLen towerOf x B`，再由 `hpend` 取 `depth ≥ M + 1` 即直接与 `rows[depth - 1]? = some row` 矛盾！
  * **核验铁证**：已在 `scripts/cex_kernel_proofs.lean` 中零 `sorry` 证出 `CexAuditFm50.not_uniform_boundedTermination_without_minThree_hlen_hvalid`（依赖公理 `[propext, Quot.sound]`）：完全删去 `hmin : MinThree rule`、`hlen`、`hvalid : ValidDecomp (towerOf h) = true` 以及 `blocksOf row ≠ []` 后，原结论依然无条件成立。此外，即便把 `∃ x` 移入 `∀ k` 内但仍保持 `prefixOf x 0`，因为 `prefixOf x 0 = []` 与 `x` 无关，任取一个 `live x₀` 仍退化为同一固定路径，死前提依然存在。
  * **另核 `blocksOf row ≠ []` 冗余**：`scripts/cex_kernel_extra.lean` 中的 `levelTower_row_blocksOf_ne_nil`（`[propext, Quot.sound]`）证明由 `LevelTower.realized` 经 `Stage.ascend` 的 `raw.length < 2` 检查自动推出每行 `blocksOf row ≠ []`。
  * **两项见证核查**：
    1. 几何时钟 `3 ^ k` 见证 `wit_carryNine_perLayer_true_uniform_false`：未构造 `towerOf`，不套用第 25 条前提，仅以手给抽象时钟 `carryGeomClock` 直接证按层界 `3 ^ k` 成立而共用界 `B` 失败。
    2. 非空单行塔见证 `wit_minThree_tower_premises`：确实满足原第 25 条六项前提并推出 `∀ B, ¬ BoundedTerminationSpec ... B`，但因 `towerBPosOrEmpty h` 的最大塔高恒 ≤ 1，`towerBackedReader` 在 `depth ≥ 2` 上永不完成且 `promoted` 恒假（连 `BoundedTerminationPerLayer` 也不成立），其推出结论恰恰只用到塔高恒 ≤ 1，并未体现 `3 ^ depth` 增长。
  * **修正与追加方案（均已在 `scripts/cex_kernel_extra.lean` 内核证通）**：
    1. **替换第 25 条**：将 `hpend` 改为首项非空前缀上的多路径无界层深待决 `∀ k, ∃ x depth id, live x ∧ k ≤ depth ∧ pending id (readStage depth (prefixOf x 1)).val`，并移除 `hcomp`/`hprom` 中冗余的 `blocksOf row ≠ []`。经内核定理 `CexAuditFm50Extra.cex_revised_25_without_minThree`（零 `sorry`）证明：在 `badNoLawsRule`（`¬ MinThree`）与 `Nat` 上满足修订版第 25 条除 `hmin` 外的其余全部前提时，**`BoundedTerminationSpec ... 1` 成立**！由此证明 `hmin`（以及 `hlen`、`hvalid`）在修订版中全部成为实质必要前提。
    2. **建议追加第 26 条 `three_pow_le_add_perLayer_of_minThree_tower`**：直接对任意起始时刻 `n` 与正层深 `depth` 证明定量逐层指数下界 `3 ^ depth ≤ n + boundFn depth`。即使在单元素载体或 `n = 0` 下，去掉 `hmin`、`hlen`、`hvalid` 中任一条均有内核反例（见 `CexAuditFm50.cex_three_pow_without_minThree`，`boundFn 1 = 1 < 3 ^ 1`），且该定理一步推得修订版第 25 条。

### 5. 第 5 项（b）与第 6 项未决理由核查（要核第 6 项）

扫描基线 `93e86d55` 的全部 31 个 `Chan/Defs/` 文件及整个 `Chan/` 目录（日志 `inspect_defs.log`）：
* **第 5 项（b）**：`Chan/Defs/` 仅定义了 `Center.thirdAt`/`thirdBuyAt`/`thirdSellAt`（`Center.lean:138-156`）、`phaseAt`（`Phase.lean:144`）与 `oscillationPoint` 系列（`Points.lean:223-274`）；`B37MonitorPhase`、`b37_classifyOscillationCount`、`SubOscillation`、`b37_validSubOscillation`、`b37_midpointExitsBand` 仅存在于自包含字面审计模块 `Chan/Audit/Literal/DynamicsAndAudit.lean:342-402`，未接入 `Center`、`Decomposition` 或 `StageReader`。缺「同级监控对象」与「实际终结次级震荡读取器」属实。
* **第 6 项**：`Chan/Defs/` 全目录未导入 `Mathlib.Topology.*` 或 `PiNat`（全仓仅 `Chan/Proofs/ProxyKernelMacd.lean:4` 导入 `InfiniteSum.Real`、`Chan/Smoke.lean:10,26` 检查 `@PiNat.cylinder`），确无 `InfPath P` 上的拓扑、稠密性定义或待证目标子集谓词。登记未决属实。

## 五、见证文件 `Fm50Witnesses.lean` 核查（要核第 9 项）

内核重跑结果（日志 `typecheck_witnesses.log`、`witness_axioms.log`）：
* 类型检查零错误零警告（`-D autoImplicit=false -D relaxedAutoImplicit=false -D linter.unusedVariables=true`）。
* 禁用构造扫描（`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`set_option`）：全部为 0 命中。
* `#print axioms`：全部 12 条公开见证均无 `sorryAx`，仅使用标准公理子集（1 条零公理，1 条 `[propext]`，6 条 `[propext, Quot.sound]`，4 条 `[propext, Classical.choice, Quot.sound]`）。

文档串、命名与手给输入核查发现的问题：

1. **事实性文档错误 2 处（须在后续修见证时更正）**：
   * `Fm50Witnesses.lean:558`：`bPosCarryRow` 文档串称「在 `bPos`（长度 5）上」，实际 `bPos.items.length = 6`（与第 566、661 行自身代码矛盾）。
   * `Fm50Witnesses.lean:611`：`bPosNatDecomp` 文档串称「自然数价位上的单段分解（以 `bPos.items` 作段表）」，实际是 6 段分解而非单段。
2. **文档串表述偏宽或未明写手给输入**：
   * `wit_unboundedWeakSafety_without_weakSafety`（`:320`）与 `wit_immediate_registration_premises`（`:400`）写「在真实主干规则 `carryDefault` 与……读层器上」，但 `delayedWsReader`/`immediateWsReader` 仅类型绑定 `carryDefault`，其段表与中枢均为手给常量 `wsSteps`/`wsCenter`，并非由 `carryDefault` 动态切分算得，且未明写「手给」。
   * `wit_carryNine_perLayer_true_uniform_false`（`:518`）与 `wit_carryNine_uniform_bound_one`（`:545`）的 `carryGeomClock`/`carryClockOne` 均为手给抽象时钟读层器，并非由九段规则机制导出 `3 ^ k`（主干 `Fm2556NestedAndLimitsWitnesses.wit_geometric_t2_true_t1_false` 已明确自陈「此为抽象读数器规格见证，并非由九段规则导出」，此处应保持同等诚实口径）。
   * `wit_prefixOf_basic`（`:42`）、`wit_decompExistsSpec_badNoLawsRule`（`:186`）、`wit_wsCenter_props`（`:212`）等使用的具体路径、基底、切点行与塔均为手给输入，文档串未显式标明「手给」。
3. **语义联动**：`wit_minThree_tower_premises`（`:647`）对应原第 25 条（且在 `depth ≥ 2` 恒不完成），按修订版第 25 条与建议追加第 26 条冻结后，应补充 `prefixOf x 1` 与真实满足 `BoundedTerminationPerLayer`（如 `depth = 1`、`boundFn = fun _ => 6`）的前提非空见证；`wit_immediate_registration_premises` 亦可在无 `hnoBot` 后补充 `Nat` 带最小元实例。

## 六、阻断项完整替换签名与建议追加签名

### 阻断 1（原第 20 条，须改）：`weakSafety_of_unbounded_of_immediate_registration`

* **阻断原因**：`hnoBot : ∀ p : P, ∃ q : P, q < p` 为多余前提，错误排除 `Nat`、`Fin k` 等带最小元的合法价序，歪曲第 3 项两读法在一般 `[LinearOrder P]` 上的等价条件（已在 `CexAuditFm50.weakSafety_of_unbounded_of_immediate_registration_noBot` 无 `hnoBot` 且零选择公理证完）。
* **完整替换签名**：

```lean
/-- 对任意价格线序（允许有最小元），若读层器保证任一在时刻 `t` 账本中出现且成枢末时刻不晚于 `t` 的中枢在成枢前缀 `z.c.source.last + 1` 上即已入账，则无期限弱安全 `UnboundedWeakSafetySpec` 推出有期限弱安全 `WeakSafetySpec`。 -/
theorem weakSafety_of_unbounded_of_immediate_registration {P : Type u} [LinearOrder P]
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (buyNow : Decomposition P → Prop)
    (hreg : ∀ (x : InfPath P) (depth t : Nat) (z : Center P),
      z ∈ (readStage depth (prefixOf x (t + 1))).val.ledger.centers →
      z.c.source.last ≤ t →
      z ∈ (readStage depth (prefixOf x (z.c.source.last + 1))).val.ledger.centers) :
    UnboundedWeakSafetySpec rule readStage buyNow →
    WeakSafetySpec rule readStage buyNow := by
  sorry
```

### 阻断 2（原第 25 条，须改）：`not_uniform_boundedTermination_of_minThree_tower`

* **阻断原因**：原 `hpend` 固定路径 `x` 且起始于空前缀 `prefixOf x 0 = []`，有限前缀 `{1..B}` 自动有最大塔高 `maxRowLen`，使 `hmin : MinThree rule`、`hlen`、`hvalid` 与 `blocksOf row ≠ []` 全部成为死前提（已在 `CexAuditFm50.not_uniform_boundedTermination_without_minThree_hlen_hvalid` 证完），构成空洞陈述且与宣称「接入 `MinThree` 与 `ThreeFold` 指数深度界」不符。
* **完整替换签名**：改用首项非空前缀 `prefixOf x 1` 的多路径量词 `∀ k, ∃ x depth id, ...` 并移除冗余的 `blocksOf row ≠ []`（已在 `CexAuditFm50Extra.not_uniform_boundedTermination_of_minThree_tower_n1` 证通，且在 `cex_revised_25_without_minThree` 证出删去 `hmin` 确有 `BoundedTerminationSpec ... 1` 反例）：

```lean
/-- 若规则满足三段下界 `MinThree`，基底抽取段数不超过历史长度，合法塔族为读层器正层深的完成与升级提供对应行支撑，
且对任意深度阈值 `k` 存在活性路径在首项非空前缀 `prefixOf x 1` 上于某层深 `depth ≥ k` 具有待决对象，
则任意跨层共用常数界 `B` 的 `BoundedTerminationSpec` 均不成立。 -/
theorem not_uniform_boundedTermination_of_minThree_tower {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P)
    (towerOf : (h : History P) → LevelTower rule dir (extractBase h))
    (readStage : StageReader P rule)
    (live : InfPath P → Prop)
    (pending complete promoted : Id → Decomposition P → Prop)
    (hmin : MinThree rule)
    (hlen : ∀ h, (extractBase h).items.length ≤ h.length)
    (hvalid : ∀ h, ValidDecomp (towerOf h) = true)
    (hcomp : ∀ h depth id, 0 < depth →
      complete id (readStage depth h).val →
      ∃ row, (towerOf h).partition.rows[depth - 1]? = some row)
    (hprom : ∀ h depth id, 0 < depth →
      promoted id (readStage depth h).val →
      ∃ row, (towerOf h).partition.rows[depth - 1]? = some row)
    (hpend : ∀ k, ∃ x depth id, live x ∧ k ≤ depth ∧
      pending id (readStage depth (prefixOf x 1)).val) :
    ∀ B : Nat, ¬ BoundedTerminationSpec rule readStage live B pending complete promoted := by
  sorry
```

### 建议追加（第 26 条）：`three_pow_le_add_perLayer_of_minThree_tower`

* **追加理由**：直接刻画 FM-21 `MinThree` + `ThreeFold` 指数深度界对有界终结按层步数界 `boundFn` 的定量下界约束 `3 ^ depth ≤ n + boundFn depth`。即使在单元素载体或 `n = 0` 上，`hmin`、`hlen`、`hvalid` 均严格必要（缺任一即有反例），且一步推出上述第 25 条。
* **完整签名**：

```lean
/-- 建议追加（定量逐层指数下界）：若规则满足三段下界 `MinThree`，基底抽取段数不超过历史长度，
合法塔族为读层器正层深的完成与升级提供对应行支撑，且按层界 `boundFn` 满足 `BoundedTerminationPerLayer`，
则对任意起始前缀长度 `n` 与存在待决对象的正层深 `depth`，必有 `3 ^ depth ≤ n + boundFn depth`。 -/
theorem three_pow_le_add_perLayer_of_minThree_tower {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P)
    (towerOf : (h : History P) → LevelTower rule dir (extractBase h))
    (readStage : StageReader P rule)
    (live : InfPath P → Prop)
    (boundFn : Nat → Nat)
    (pending complete promoted : Id → Decomposition P → Prop)
    (hmin : MinThree rule)
    (hlen : ∀ h, (extractBase h).items.length ≤ h.length)
    (hvalid : ∀ h, ValidDecomp (towerOf h) = true)
    (hcomp : ∀ h depth id, 0 < depth →
      complete id (readStage depth h).val →
      ∃ row, (towerOf h).partition.rows[depth - 1]? = some row)
    (hprom : ∀ h depth id, 0 < depth →
      promoted id (readStage depth h).val →
      ∃ row, (towerOf h).partition.rows[depth - 1]? = some row)
    (hbt : BoundedTerminationPerLayer rule readStage live boundFn pending complete promoted)
    {n depth : Nat} (hdep : 0 < depth)
    (hpend : ∃ x id, live x ∧ pending id (readStage depth (prefixOf x n)).val) :
    3 ^ depth ≤ n + boundFn depth := by
  sorry
```

## 七、修订文件校验与交付清单

* 修订后的陈述文件：`/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm50/Fm50Stmts.lean`（26 条 `theorem … := by sorry`，基线 `93e86d55` 上以 `-D autoImplicit=false -D relaxedAutoImplicit=false -D linter.unusedVariables=true` 通过类型检查，仅报预期的 26 条 `sorry` 警告，无禁用构造，新增与修订的 3 条在 6 个裸探针上均全 FAIL）。
  * SHA-256：`6e27ef176c7d39dfc886e562a044145b0e6b9603e6ee747fcb2b6bf6448709f6`
* 未修改的见证原件：`/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm50/inputs/Fm50Witnesses.lean`（内核复核通过，存在上述文档串与语义联动意见，留待入库前修正）。
* 核验脚本与日志（均在任务目录内，核验内核文件仅作反例先行佐证，非入库证明）：
  * `scripts/exhaustive_cex_fm50.py` 与 `exhaustive_cex.log`（独立有界穷举）
  * `scripts/run_tactic_probes.py` 与 `tactic_probes.log`（原 25 条 × 6 裸探针）
  * `scripts/run_unfolded_probes.py` 与 `tactic_probes_unfolded.log`（展开定义后增强探针）
  * `scripts/probe_revised.py` 与 `tactic_probes_revised.log`（修订与追加 3 条 × 6 裸探针）
  * `scripts/cex_kernel_proofs.lean` 与 `cex_kernel_proofs.log`（零 `sorry` 内核铁证：`hnoBot` 多余、第 25 条死前提、定量下界、缺 `hmin` 反例、`badNoLaws` 无 `TopZeroExhaust`）
  * `scripts/cex_kernel_extra.lean` 与 `cex_kernel_extra.log`（零 `sorry` 内核铁证：`levelTower_row_blocksOf_ne_nil`、修订版第 25 条、建议追加第 26 条、修订版第 25 条缺 `hmin` 时 `BoundedTerminationSpec ... 1` 反例）
  * `typecheck_stmts.log`、`typecheck_witnesses.log`、`witness_axioms.log`、`typecheck_stmts_revised.log`、`df-mac.log`、`df-orb.log`、`build.log`、`inspect_defs.log`、`grep_yaml.log`

## 八、观察

1. **原第 25 条的「空前缀陷阱」极具隐蔽性**：草稿虽通过类型检查且在 `wit_minThree_tower_premises` 中构造了满足全部六项前提的实例，但因为 `hpend` 固定了路径 `x`（且即使不固定路径，在 `prefixOf x 0 = []` 处读数也与 `x` 无关），任意常数界 `B` 的考察域自动坍缩为有限前缀集合 `{1..B}`，把 `MinThree`、`hlen`、`hvalid` 三条核心数学前提完全架空。只有移至非空前缀 `prefixOf x 1` 并改为多路径量词（或改证任意起点 `n` 的定量逐层下界 `3 ^ depth ≤ n + boundFn depth`），三段下界与 `ThreeFold` 指数深度界才真正起决定作用。
2. **原第 20 条的「构造习惯泄漏到前提」**：证明思路里顺手假设「价格无最小元 `hnoBot`」以构造严格低于买价的截断尾价，却忽略了在 `[LinearOrder P]` 上若 `x buy ≤ x m` 则 `exitTime = m` 已直接满足结论，若 `x m < x buy` 则 `x m` 本身即可充当截断尾价；去掉 `hnoBot` 后反方向等价无损覆盖 `Nat` 及所有有限价格类型，且免去选择公理。
3. **见证文件应严格区分「类型标签绑定规则」与「由规则动态导出」**：`delayedWsReader`、`immediateWsReader`、`carryGeomClock`、`carryClockOne` 均为手给开关读层器，仅在类型层面绑定 `carryDefault`；入库时建议沿用主干 `ChanTest.Fm2556NestedAndLimitsWitnesses` 的显式免责文档写法，并修正 `Fm50Witnesses.lean` 第 558 行与第 611 行的两处长度/段数笔误。
4. **第 12 条 `prefixObservable_confirmed_value` 的定位**：该条实为第 10 条 `prefixObservable_exists_prefixPred` 的直接实例化，证明不需展开 `Confirmed` 的语义定义；因其在语义上与 `EventuallyStable` 构成正面对照，判定为可冻结而非空洞。
