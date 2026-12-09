# FM-33（#2696）修订与追加陈述的非作者复核与合稿报告

修订与追加：可冻结 4 条，须改 1 条，须删 0 条；合稿共 36 条陈述、20 条见证。

## 0. 身份、输入校验与环境

- 复核与合稿工位：Gemini 家族独立进程（非作者；反例先行与修订件作者为本机 Claude Opus 5.5）。未沿用其结论，独立在 Lean 4 内核与 `#eval` 中另写穷举与反例检查。
- 对应票号：#2696（仓库 `Newchanlun/NewChanlun`，模块 `Chan/Defs/Base/Segment.lean`），主干基线 `df15b54b2ff28dc41614e80c141cd0f662aa8b10`。
- 任务书：`pack/w4-stmts/briefs/REV-FM-33.md`（提交 `c2456214ea7ddc5cd485f14488b73c06b8ddf157`），实测 SHA-256 `fbe0bff65aadbe878cbac7b9cf905bab5160433600e6c8c9c2f67677c6e39582`（核对一致）。
- 输入文件校验：
  - 修订陈述 `pack/w4-stmts/draft/Fm33Stmts.revised.lean`（提交 `562cdcb9944a54c9abb6af1c0d931f04e3a842d2`）：SHA-256 `5a51d53d114ac4ab0671081f0152efe81518cd0332951b6086b453a2d15630aa`（核对一致，36 条陈述）。
  - 闭见证 `pack/w4-stmts/draft/Fm33CexWitnesses.lean`（提交 `562cdcb9944a54c9abb6af1c0d931f04e3a842d2`）：SHA-256 `7d54b5280b9c652629a37d6fff0578a949ab2a504cfcd6464b88bd0deec37be1`（核对一致，5 条闭见证）。
  - 反例先行报告 `pack/w4-stmts/cex-local/fm33/REPORT.md`（提交 `562cdcb9944a54c9abb6af1c0d931f04e3a842d2`）：SHA-256 `c77cf13535a155c2daf01c1739b30785efa28c0594131dd16c8d908162686856`。
  - 原起草陈述 `pack/w4-stmts/draft/Fm33Stmts.lean`（提交 `009b46f7567674b31be6ea598712550e87623483`）：SHA-256 `877eeadd52014db803e93be02de80086a6d3bc39ea52eb3e6ba7d8d661cfe699`（35 条陈述）。
  - 原起草见证 `pack/w4-stmts/draft/Fm33Witnesses.lean`（提交 `009b46f7567674b31be6ea598712550e87623483`）：SHA-256 `c04e29ceab06f72de71e5a9d155b64a29074e376db4ae22f5b47802068761c30`（15 条见证）。
  - 起草报告 `pre-research/fm-pre-w4-draft-fm33/REPORT.md`（提交 `978dc94c4dd5f8c3677c28830b0d9d5d050a05ad`）：SHA-256 `cba0733b943d6ddcc08dbb5e7fa1e73753e0ce46db31c2ab1794271bb8642f96`。
- 隔离环境：在 OrbStack Linux（`ubuntu`，arm64）的 `/var/tmp/fm-pre-w4-rev-fm33/repo` 建立无 blob 稀疏克隆（`formal_math`、`scripts`），检出 `df15b54b2ff28dc41614e80c141cd0f662aa8b10`；将只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 经 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂载至 `formal_math/.lake/packages`；工具链由 `scripts/fm_env.sh` 解析为 `Lean (version 4.36.0, aarch64-unknown-linux-gnu, Release)`。仅构建依赖链上的 6 个主干目标模块（耗时 25 秒，未触发 Mathlib 编译，未写金源，未修改共享主检出 `/Users/silencehan/Projects/NewChanlun`）。

### 磁盘状态（`df -h`）

宿主机 macOS：

```text
Filesystem            Size    Used   Avail Capacity Mounted on
/dev/disk3s5         926Gi   824Gi    58Gi    94%   /System/Volumes/Data
/dev/disk7s1         931Gi   910Gi    21Gi    98%   /Volumes/AgentStorage
OrbStack:/OrbStack   112Gi    58Gi    55Gi    52%   /Users/silencehan/OrbStack
```

OrbStack Linux（`ubuntu`）：

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       113G   58G   55G  52% /
mac             932G  910G   22G  98% /Volumes
```

## 1. 第一件：非作者核验

### 1.1 修订与追加对象逐条表

说明：表中 5 条陈述（1 条替换、4 条追加）均经独立穷举与 6 个单步平凡战术探针（`rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`）检验，30 次探针加替换版追加 B 的 6 次探针共 36 次全部失败（0 条可由平凡战术一步证完，见 `logs/probes_summary.log`、`logs/probes_detail.log`）。

| 序号 | 类别 | 名称 | 结论 | 探针（6 项） | 核验依据 |
|---|---|---|---|---|---|
| 1 | 第 16 条替换 | `fm33_segmentTrace_nonmain_confirmed_iff_has_successor` | 可冻结 | 全败（0/6） | 内核证否原陈述（`orig_thm16_false`）；加 `hpos` 后 57,520 条严格正宽链、851,824 个四配置实例双向 0 失败；内核证明 `parsePens_pos_width` 自动满足 `hpos` |
| 2 | 追加 A | `fm33_segmentBreak_no_revive` | 可冻结 | 全败（0/6） | 17,216 条非严格链产生 158,120 个前提命中实例（含 `pre = []` 73,448、真入无缺口观察器 1,480、真入第二种观察器 1,120）加 1,324 个非共端任意笔实例，0 失败；去任一前提均有内核反例（`addA_premises_necessary`） |
| 3 | 追加 B | `fm33_fin_case2_pending_secondStack_unbounded` | **须改**（阻断） | 全败（0/6） | 属封闭阻断清单「与票面对应项意思不符」：缺少入场守卫与正宽约束，允许向下段 `before` 配向上首笔 `f` 与下跳缺口 `gapDown` 在 `segmentBreak` 首行即因 `f.dir = .up` 被拒收，从未进入第二种情况，却满足原版全部合取项（内核证明 `claude_additionB_degenerate_cheat_N5`）；已给替换签名并经内核核验可满足（`replaced_addB_satisfiable_N9`） |
| 4 | 追加 C | `fm33_pen_confirmedEndingAt_latency_unbounded` | 可冻结 | 全败（0/6） | 14,428 条严格正宽链（1,694 个已确认命中）上零撤销、长度恒不超 1、跨度精准对齐；`latencyVerts`（`j = 0..12`）13/13 全通过且零前缀撤销；在 `take 4` 上段 `[0, 3)` 已作为开放段存在，确属无撤销真实等待（前提 `fm33HasInfiniteAsc` 偏强，记入观察） |
| 5 | 追加 D | `fm33_pen_confirmedEndingAt_unbounded` | 可冻结 | 全败（0/6） | 为追加 C 的直接推论，读数以段半开末端笔下标 `i` 为真实时间轴，不同于被删的序号/总计数假象（前提偏强记入观察） |
| 辅 | 辅助定义 | `fm33PenConfirmedEndingAt` | 可冻结 | 不适用 | 按 `s.endedBy.isSome && s.firstPen + 3 + s.more.length == i` 过滤，与全文件切点记法一致，合法链上输出长至多 1 且前缀单调无撤销 |
| 删 | 删除 3 条 | `fm33_merged_confirmedNth_unbounded`、`fm33_merged_confirmedCount_unbounded`、`fm33_raw_baseSegAt_unbounded` | 确认删除 | 不适用 | 内核证实无任何撤销的 `compactConfirmedRaw27` 在全 4 配置下 `k = 0` 即否证这 3 条（`deleted_three_fail_without_revocation_all_cfgs`）；删后第 7 项信息由第 27、28 条强形式与第 29、30、33、34 条时钟版完整承载 |
| 文 | 第 10 条文档串 | `fm33_case2_pending_secondStack_bounded_fin` | 如实 | 不适用 | 签名逐字未变；新文档串将原「始终未形成分型（仍处于未决状态）」改窄为「不含方向 `d.flip` 分型」，明确只管第二特征列尚未成分型的未决并指向追加 B，与陈述及追加 B 完全一致不矛盾 |

### 1.2 独立穷举的界与实例数

所有实算全部在 Lean 4 中直接调用主干定义，未使用外部语言转写算法。

| 脚本 | 检验对象 | 域与界 | 链数 / 样本数 | 检验实例数 | 失败数 | 日志 |
|---|---|---|---:|---:|---:|---|
| `verify_item1_5b.lean` | 第 16 条原陈述（非严格） | 价位 `0..3`，长 6..7 笔，双起向，含零长笔，起点 `0..1`，四配置 | 15,802 链 | 126,416 | 主 0，`tpf-ext` 0，两种 `anyThreePens` 各 504 | `logs/verify_item1_5b.log` |
| `verify_item1_5b.lean` | 第 16 条替换（严格正宽全量） | 价位 `0..3` 长 0..9 笔（起点 `0..3`）、`0..4` 长 0..7 笔（起点 `0..3`）、`0..5` 长 0..6 笔（起点 `0..2`），双起向，四配置 | 55,520 链 | 795,824 | 四配置全 0 | `logs/verify_item1_5b.log` |
| `verify_item1_5b.lean` | 第 16 条替换（严格正宽长链随机） | 价位 `0..7`，长 10..24 笔，双起向，起点 `0..4` 及越界起点 `len`、`len+1`，四配置 | 2,000 链 | 56,000 | 四配置全 0 | `logs/verify_item1_5b.log` |
| `verify_item2_deleted.lean` | 删除 3 条的无撤销验证 | `compactConfirmedRaw27` 全 27 步前缀逐一核对笔与四配置已确认段单调性，四配置 `i = 0, k = 0` | 1 序列 × 27 前缀 | 4 配置 × 3 读数 | 撤销 0；三读数在 `k = 0` 全否证 | `logs/verify_item2_deleted.log` |
| `verify_item3_additions.lean` | 追加 A（一般不复活） | 非严格链价位 `0..3` 长 5..7 笔（分界 `3, 5`，双观察向，全切分 `pre/p/ext`，四配置）加非共端任意笔三元组 | 17,216 链 + 池枚举 | 158,120 + 1,324 | 0 | `logs/verify_item3_additions.log` |
| `verify_item3_additions.lean` | 追加 B（退化解与加强版） | `cheatFin8Pens r`（`r = 1..6`）栈长 3..13 且 `r = 3` 内核证满原陈述；`latticeFin8Pens j`（`j = 0..10`）核加强版全合取项与底分型存在、`sameSide` 长度恒 1；`Fin 5` 族 `j = 1..5` | 6 + 11 + 5 序列 | 22 序列全配置 | 加强版 0 失败；`Fin 5` 5/5 通过 | `logs/verify_item3_additions.log` |
| `verify_item3_additions.lean` | 追加 C/D 与 `fm33PenConfirmedEndingAt` | 严格正宽链价位 `0..3` 长 0..9 笔全前缀与全下标；`latencyVerts j`（`j = 0..12`）；3 价族 `j = 0..10`；2 价严格正宽长 0..10 笔 | 14,428 链 + 13 + 11 + 2 价全量 | 1,694 已确认命中；13/13；11/11 | 长度超 1 为 0；撤销 0；跨度错 0；2 价已确认段 0 | `logs/verify_item3_additions.log` |
| `verify_fin3_latency.lean` | 追加 C 的 3 价极小内核见证 | `Fin 3` 上 `[0, 1, 0, 2] ++ [1, 2]^j ++ [1, 2, 0]`，`j = 0, 1, 3, 6` | 4 序列 | 内核 `decide +kernel` | 0（无 `sorryAx`） | `logs/verify_fin3_latency.log` |
| `verify_item4_cex_witnesses.lean` | 5 条闭见证内核复跑 | `Fm33CexWitnesses.lean` 全部 5 条 | 5 定理 | `#print axioms` | 0（全无 `sorryAx`） | `logs/verify_item4_cex_witnesses.log` |
| `run_probes.py` | 替换与追加 5 条（含替换版 B）平凡战术探针 | 6 战术 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop` 逐一单独测试 | 6 陈述 × 6 战术 | 36 | 36 败（0 平凡） | `logs/probes_summary.log` |

### 1.3 第 1 至 3 点的专门判断

1. **第 16 条替换**：原陈述确为假，在 `zeroLenPens` 上由内核定理 `RevItem1.orig_thm16_false`（公理仅 `propext`、`Classical.choice`、`Quot.sound`）严格证否，且在 `0..3` 长 6..7 笔非严格域中两种 `anyThreePens` 配置各有 504 例反例，主配置与 `thirdPenBreaksFirst` 为 0。替换签名只加 `hpos : ∀ p ∈ pens, p.range.lo < p.range.hi`，经 57,520 条严格正宽链、851,824 个四配置实例核验双向充要 0 失败。代数原因清晰：非主配置在 `segmentBreak` 返回 `some` 时，由 `observeBreak` 首个越界检查或 `anyThreePens` 守卫保证第二笔 `s` 终价不越过 `tip`，再由 `hpos` 与双向 `penGeometry` 推出第三笔 `t` 严格向反方向推进，从而前三笔 `[f, s, t]` 恒满足 `Segment.forward` 并必然产出后继段。`hpos` 恰好：对 `anyThreePens` 去掉即有零长笔反例，而对主干 `parsePens` 输出由 `RevItem1.parsePens_pos_width`（由 `PenBridge.parsePens_advances` 直接证出）自动满足。
2. **删除的三条（#31、#32、#35）**：在 `compactConfirmedRaw27` 上已于内核证明（`RevItem2.deleted_three_fail_without_revocation_all_cfgs`）全 27 步前缀上 `parsePens` 与四配置 `segmentTrace` 的已确认段均严格前缀单调、零撤销；但 `fm33MergedConfirmedCount`（忽略观察下标）、`fm33MergedConfirmedNth`（以段序号充当时间下标）与 `fm33RawBaseSegAt`（同上且可读开放段）在全部 4 种配置下、于 `i = 0, k = 0` 处均由 `0 → 1` 或 `none → some` 否证 `DelayedCausal`，完全依赖票面第 7 项明文要求排除的「读数起初不存在、计数只增、下标错轴」假象。删去后，真实延迟撤销在全四种配置下仍由强形式第 27、28 条（含 `segmentBase` 清空）承载，在主配置下同时由按确认时钟下标读的第 29、30、33、34 条承载，未丢失第 7 项实质信息。
3. **4 条追加、1 个辅助定义与第 10 条文档串**：
   - `fm33_segmentBreak_no_revive`：无反例（158,120 + 1,324 实例 0 失败，且逐分支可手证：无论 `pre = []`、`[s]` 还是 `s :: t :: pre'`，全 4 配置与双模式均在 `p` 处截断返回 `none`）；前提可满足且非空真（覆盖 `.noGap` 与 `.secondFractal` 真实入场），去 `hnone` 或去 `hadv` 均失效（`RevItem3.addA_premises_necessary`），前提恰好。
   - `fm33_fin_case2_pending_secondStack_unbounded`：**发现阻断缺陷**（详情见 1.4 节），原版漏写后侧三笔与左邻推进等入场守卫，允许完全不进入第二种情况的反方向退化笔列满足全部合取项。替换后与第 10 条（`fm33_case2_pending_secondStack_bounded_fin`）完全不矛盾：第 10 条只约束「第二特征标准栈不含 `d.flip` 分型」，而替换版见证族 `latticeFin8Pens j`（`j ≥ 1`）的第二特征标准栈从 `j = 1` 起即含底分型（`[3, 7], [1, 5], [3, 7]`），不受 `2M - 1 = 13` 限制，同时首特征标准栈持续被合并保持长度为 1、永不成转折，因此四种配置均未确认。第 10 条新文档串如实收窄了适用范围。
   - `fm33PenConfirmedEndingAt` 与两条 `fm33_pen_confirmedEndingAt_*`：该辅助定义按段半开末端笔下标 `firstPen + 3 + more.length`（与全文件切点下标一致）读已确认段，自然且合法链上输出长度至多为 1、前缀单调零撤销（14,428 链 1,694 命中全核实）。在 `fm33_pen_confirmedEndingAt_latency_unbounded` 中，`fm33PenConfirmedEndingAt 0 h 3 ≠ []` 迫使 `firstPen = 0` 且 `more = []`，故在 `h.take (3 + k + 1)`（长至少 4）中段 `[0, 3)` 的全部 3 笔与后续首笔 `h[3]` 均已到达且 `[0, 3)` 已作为开放段存在，区别纯粹来自无撤销的真实确认等待（不是读数起初不存在）。其前提 `fm33HasInfiniteAsc P` 可满足但不极小（见第 3 节观察 1）。

### 1.4 阻断与完整替换签名

- **阻断项**：追加 B `fm33_fin_case2_pending_secondStack_unbounded`（归属封闭阻断清单第 3 条「与票面对应项意思不符」）。
- **阻断证据**：原修订件仅要求 `before.length = 3`、`(segmentOfPens 0 none before).isSome = true`、`after = f :: rest` 与 `hasFeatureGap l ⟨f.range, ...⟩`，未限制 `before` 为向上段，也未检查 `segmentBreak` 的后侧三笔、三笔共交与左邻推进守卫。由此，取 `before` 为向下三笔段 `7 → 6 → 7 → 4`（`l = [6, 7]`）、`after` 为向上首笔 `f = 4 → 5` 接 `(1 → 3 → 2 → 4)^r`（`cheatFin8Pens r`），满足原陈述全部合取项（`hasFeatureGap` 借 `gapDown` 成立，`fm33Case2SecondStack .up after` 长度为 `2r + 1` 可任意大），但 `segmentBreak cfg .up before after = none` 是在 `Segment.lean:184` 的首个方向守卫 `f.dir = .up` 即被拒收，根本不是向上段的第二种情况未决候选。已在内核无 `sorry` 证完 `RevItem3.claude_additionB_degenerate_cheat_N5`（`N = 5`、`r = 3`），同时 `N ≤ 1` 时单笔 `after = [f]` 亦可绕开三笔入口；此外原版未要求 `p.range.lo < p.range.hi`，未能钉住与第 10 条相同的严格正宽域。
- **完整替换签名**（对齐同文件紧邻的 `fm33_rat_case2_pending_unbounded` 入口守卫并补严格正宽；加入 `advances .up l.range.hi f.start.pivot.extreme = true` 后，由 3 笔 `before` 几何性质自动排除向下段，保证必然进入 `.secondFractal` 观察器；已在 `RevReplacedAddBKernel.replaced_addB_satisfiable_N9` 内核证完可满足，且 6 项平凡战术探针全败）：

```lean
/-- 有限格 `Fin 8` 上第二种情况候选整体未决的反例族：对任意 `N`，存在共端、双向几何且每笔严格正宽的笔列，
前三笔构成向上段，后侧至少三笔且满足三笔共交、左邻推进与特征缺口（真正进入第二种情况观察器）、
后侧无笔越过转折点、四种配置均未确认，而第二特征标准栈长度不小于 `N`
（栈内已有底分型，首特征列始终未成转折）。 -/
theorem fm33_fin_case2_pending_secondStack_unbounded (N : Nat) :
    ∃ (before after : List (Pen (Fin 8))),
      (before ++ after).IsChain penLinks ∧
      (∀ d', penGeometry d' (before ++ after)) ∧
      (∀ p ∈ before ++ after, p.range.lo < p.range.hi) ∧
      before.length = 3 ∧
      (segmentOfPens 0 none before).isSome = true ∧
      (∃ l f s t rest,
        (stdFeatureSeq .up (featureSeq .up before)).getLast? = some l ∧
        after = f :: s :: t :: rest ∧
        overlapsList f.range [s.range, t.range] ∧
        advances .up l.range.hi f.start.pivot.extreme = true ∧
        hasFeatureGap l ⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩ ∧
        (∀ p ∈ s :: t :: rest, advances .up f.start.pivot.extreme p.stop.pivot.extreme = false)) ∧
      (∀ cfg : SegRuleConfig, segmentBreak cfg .up before after = none) ∧
      N ≤ (fm33Case2SecondStack .up after).length := by
  sorry
```

### 1.5 5 条闭见证内核核验

`Fm33CexWitnesses.lean` 全部 5 条闭见证在基线 `df15b54b2ff28dc41614e80c141cd0f662aa8b10` 上重新通过 Lean 内核验证，`#print axioms` 均只含标准公理、无 `sorryAx`（见 `logs/verify_item4_cex_witnesses.log`）：

| 闭见证 | 公理集 | 陈述是否说明名字所称之事 |
|---|---|---|
| `cex_5b_nonmain_last_confirmed` | `propext`, `Classical.choice`, `Quot.sound` | 是：核验 `zeroLenPens` 共端与双向几何，两种 `anyThreePens` 末段已确认（故无后继）而主配置末段未确认 |
| `cex_item3_lattice_pending_stack_grows` | `propext`, `Classical.choice`, `Quot.sound` | 是：核验 `j = 1, 4, 8` 价位落 `[0, 7]`、有特征缺口、无越界、四配置 `segmentBreak = none` 且第二特征标准栈长为 3、9、17（文档串略宽细节记入观察 3） |
| `cex_item7_ordinal_and_count_artifacts` | `propext`, `Quot.sound` | 是：核验无撤销序列 `compactConfirmedRaw27` 在 `k = 0` 上三条被删读数分别由 `0 → 1` 与 `none → some` 失效 |
| `cex_item7_end_indexed_latency` | `propext`, `Classical.choice`, `Quot.sound` | 是：核验 `latencyVerts` 在 `j = 0, 1, 3, 6` 处全严格正宽、终点 3 的已确认段在 `take (len - 1)` 为 0 而整列为 1、时钟依次为 5、7、11、17（细节记入观察 3） |
| `cex_item4a_other_start_pairs` | `propext`, `Classical.choice`, `Quot.sound` | 是：核验 8 周期波上起点 `(0, 4)` 在切点 15 相遇并从此重合，`(0, 2)` 与 `(0, 6)` 永不相交 |

## 2. 第二件：合稿清单与核验

### 2.1 合稿产出摘要

| 交付文件 | 命名空间 | 定理数 | 辅助定义数 | 相对原草稿改动 | SHA-256 |
|---|---|---:|---:|---|---|
| `Fm33Stmts.lean` | `Chan.Proofs.SegmentBasics` | 36（均为 `theorem … := by sorry`） | 19（原 18 + 新增 1） | 保留 31 条原陈述、18 个原辅助定义及它们的文档串逐字未改；第 10 条仅收窄文档串；第 16 条加 `hpos`；删原第 31、32、35 条；增 `fm33PenConfirmedEndingAt` 与 4 条追加（其中追加 B 用 1.4 节替换签名） | `4a6bcce26264d8047ae9e468f01a7b2c2d8193bcfcad0a6ab4eb07594b9ad52c` |
| `Fm33Witnesses.lean` | `ChanTest.SegmentBasicsWitnesses` | 20（原 15 + 并入 5，零 `sorry`） | 28（原 25 + 并入 3） | 原 15 条见证均非只为被删三条服务，全部逐字保留；并入 `Fm33CexWitnesses.lean` 3 个辅助定义（`zeroLenPens`、`latticeVerts`、`latencyVerts`）与 5 条闭见证（无重名，无需加后缀；陈述与文档串均未改动） | `9478dc0b65b9d79a44a2a49f3d596aa464afdd8b76bc994cafc95731a1ab11e0` |

### 2.2 合稿内核检查与禁用项扫描

- 将两份合稿文件分别置于基线 `formal_math/Chan/Proofs/SegmentBasics.lean` 与 `formal_math/ChanTest/SegmentBasicsWitnesses.lean` 后，执行 `lake build` 与 `lake env lean`（`logs/verify_merged.log`）：
  - `Fm33Stmts.lean`：零错误，恰有 36 条 `declaration uses 'sorry'` 警告。
  - `Fm33Witnesses.lean`：零错误，零警告，零 `sorry`。
- 对 `Fm33Witnesses.lean` 全部 20 条见证执行 `#print axioms`（`scripts/check_merged_axioms.lean`，结果在 `logs/verify_merged.log`）：20/20 仅依赖标准公理（`propext`、`Classical.choice`、`Quot.sound` 之子集），零 `sorryAx`。
- 静态扫描两份交付文件：`native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`、`#eval` 全部零命中；`Fm33Witnesses.lean` 中 `sorry` 零命中。

## 3. 观察

1. **追加 C/D 的价格序前提偏强（不属阻断）**：`fm33_pen_confirmedEndingAt_latency_unbounded` 与 `fm33_pen_confirmedEndingAt_unbounded` 现取 `hinf : fm33HasInfiniteAsc P`。实算与内核见证 `RevFin3Latency.fin3_latency_witnesses`（`scripts/verify_fin3_latency.lean`）表明，只需 3 个严格递增价位（`fm33HasThreeOrdered P`，具体族 `[0, 1, 0, 2] ++ [1, 2]^j ++ [1, 2, 0]` 落在 `Fin 3` 上）即可对任意 `k` 成立，而 2 个价位 `Fin 2` 在长 0..10 笔严格正宽链上产出的已确认段为 0。因此 `fm33HasThreeOrdered P` 才是必要且充分的精确前提；`fm33HasInfiniteAsc P` 可满足且与同节其他定理一致，按封闭阻断清单不判阻断，记录供主控后续决定是否放宽。
2. **追加 B 的有限格尺寸可进一步压小**：`fm33_fin_case2_pending_secondStack_unbounded` 取 `Fin 8`（`M = 7`），但实算显示 5 价 `Fin 5` 上 `[0, 1, 0, 4, 2] ++ [4, 1, 3, 2]^j ++ [4, 1]` 同样在四配置下永不确认且第二特征标准栈长为 `2j + 1`（`j = 1..5` 全通过）。`Fin 8` 与已入合稿的 `cex_item3_lattice_pending_stack_grows`（`latticeVerts`）直接对齐，保持 `Fin 8` 合理。
3. **5 条并入闭见证的文档串与陈述体对照（留待文字预审）**：按任务书合稿要求未改见证文档串。以下两处实测属实（已在 `scripts/verify_item4_extras.lean` 中内核核验），但文档串描述比定理陈述体略宽，供文字预审参考：
   - `cex_item3_lattice_pending_stack_grows` 文档串写明「栈内含底分型，首特征列始终未成转折」，定理陈述体本身未显式断言底分型存在、首栈长度或入口三笔共交与左邻推进（但 `latticeVerts 1/4/8` 实际全部满足）。
   - `cex_item7_end_indexed_latency` 文档串写「合法笔链」并提及 `fm33PenConfirmedEndingAt`，定理陈述体直接内联过滤式且未显式断言 `IsChain penLinks` 与 `penGeometry`（但 `latencyVerts 0/1/3/6` 实际全部满足，且结果与 `fm33PenConfirmedEndingAt 0` 逐项一致）。
4. **`Fm33CexWitnesses.lean` 原文件导入缺口**：输入文件 `Fm33CexWitnesses.lean` 只写了 `public import Chan.Proofs.SegmentBasics` 而未 `import ChanTest.SegmentBasicsWitnesses`，却打开并调用了后者的辅助函数；并入 `Fm33Witnesses.lean` 同一命名空间后该缺口自然消除。
5. **删除 3 条后的配置覆盖边界**：原第 31、32、35 条量化于全部 `cfg : SegRuleConfig`，删去后强形式第 27、28 条仍量化于全部 `cfg`（含非主配置与 `segmentBase` 清空），而按确认时钟读的 `¬ DelayedCausal`（第 29、30、33、34 条）仅针对主配置（因 `fm33ConfirmedWithClock` 沿 `walkMain` 定义）。非主配置在笔列级本就存在改写（见 `fm33_witness_item7_pen_level_and_nonmain_rewrite`），现有覆盖已完整承接票面第 7 项要求。

## 4. 脚本与日志清单

- `Fm33Stmts.lean`：合稿陈述文件（36 条陈述、19 个辅助定义）
- `Fm33Witnesses.lean`：合稿见证文件（20 条闭见证、28 个辅助定义）
- `scripts/fetch_inputs.sh`：拉取并校验输入文件与 SHA-256
- `scripts/setup_orb_repo.sh`：建立 OrbStack 无 blob 稀疏克隆并只读挂载金源
- `scripts/build_deps.sh`、`logs/build_deps.log`：仅构建 6 个必需基线模块
- `scripts/build_revised_base.sh`、`logs/build_revised_base.log`：构建输入修订件与原见证基线
- `scripts/run_lean.sh`：单文件 `lake env lean` 运行封装
- `scripts/verify_item1_5b.lean`、`logs/verify_item1_5b.log`：第 16 条原陈述内核证否、`parsePens_pos_width` 证明与 57,520 链（851,824 实例）穷举
- `scripts/verify_item2_deleted.lean`、`logs/verify_item2_deleted.log`：删除 3 条的无撤销逐前缀核验与四配置 `k = 0` 内核证明
- `scripts/verify_item3_additions.lean`、`logs/verify_item3_additions.log`：追加 A/B/C/D 独立穷举、追加 B 退化解内核证明 `claude_additionB_degenerate_cheat_N5` 与加强版核验
- `scripts/verify_fin3_latency.lean`、`logs/verify_fin3_latency.log`：`Fin 3` 上 3 价确认等待内核见证
- `scripts/verify_item4_cex_witnesses.lean`、`logs/verify_item4_cex_witnesses.log`：5 条闭见证内核重跑与公理检查
- `scripts/verify_item4_extras.lean`、`logs/verify_item4_extras.log`：5 条闭见证文档串额外性质内核核验
- `scripts/run_probes.py`、`logs/probes_summary.log`、`logs/probes_detail.log`：36 次单步平凡战术探针
- `scripts/build_merged.py`：确定性合稿脚本
- `scripts/check_merged_axioms.lean`、`scripts/verify_replaced_addB_kernel.lean`、`scripts/verify_merged.sh`、`logs/verify_merged.log`：合稿后两份文件完整构建、类型检查、20/20 公理检查与替换版追加 B 内核可满足性证明
