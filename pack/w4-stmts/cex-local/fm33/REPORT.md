# FM-33（#2696）陈述草稿反例先行核验报告

可冻结 31 条，须改 1 条，须删 3 条，建议追加 4 条（另加 1 个辅助定义）。

## 0. 身份、输入与环境

- 核验工位：Claude 家族独立进程（非作者；起草方 `gemini-4-neon`）。未参考起草方结论，穷举与实算另写。
- 任务书 `pack/w4-stmts/briefs/CEX-FM-33.md`（提交 `298999084fcf85530192932394134837b731d4db`）SHA-256 `dc3df2ceea2f2ec57acfe7a884438417bb6bdf0b91c8aadd00b1d2265f4b0591`，核对一致。
- 草稿：提交 `009b46f7567674b31be6ea598712550e87623483`。`Fm33Stmts.lean` SHA-256 `877eeadd52014db803e93be02de80086a6d3bc39ea52eb3e6ba7d8d661cfe699`，`Fm33Witnesses.lean` SHA-256 `c04e29ceab06f72de71e5a9d155b64a29074e376db4ae22f5b47802068761c30`，均一致。起草报告（提交 `978dc94c…`）SHA-256 `cba0733b…642f96`。
- 环境：按 `LOCAL-ENV.md`，本机 Linux，Lean 副本 `rev-src`（与主干 `df15b54b2f` 逐文件相同），一律经 `lk.sh` 取锁运行。副本缺 `Chan.Proofs.PenBasics` 的编译产物，我用 `lake build Chan.Proofs.PenBasics` 补编了这一个主干模块（24 秒，没有触发 Mathlib 编译）。它属于主干模块而非我的草稿模块，所以留在 `.lake/build` 中。我的草稿文件只在 `Scratch/fm33/` 下用 `lake env lean` 单文件检查，没有生成 Scratch 模块产物，收尾已删空 `Scratch/fm33/`。
- `df -h /`（收尾时）：`/dev/sda3 479G 442G 38G 93% /`。
- 票面与计划：#2696 全文；`/home/workspace/fm/FM-MASTER-PLAN-v2.md`（SHA-256 `051c25e6…`，M13 卡片第 489 至 494 行）；`/home/workspace/fm/w2-2296-plan-appendix.md`（SHA-256 `881a1cc7…`，第五节 FM-33 行）；原文 065:50（线段分解定理）。

## 1. 类型检查与见证内核复核

- 草稿 35 条陈述加 15 条见证合并成单文件（`scripts/Fm33Combined.lean`）后过 `lake env lean`：零错误，35 条 `sorry` 警告。15 条见证的 `#print axioms` 只含 `propext`、`Classical.choice`、`Quot.sound`，没有 `sorryAx`（`logs/combined.log`）。合并文件与起草方「以模块导入」的做法等价，因为见证只引用陈述文件里的辅助定义。
- 修订后的陈述（`revised/Fm33Stmts.lean`，36 条）加原 15 条见证，再加我补的 5 条见证（`revised/Fm33CexWitnesses.lean`）一并检查：零错误；我补的 5 条见证都没有 `sorryAx`（`logs/revised-combined.log`）。

## 2. 穷举域与规模

全部实算都用 Lean `#eval!` 直接跑主干定义，没有另写 Python 复刻算法，所以不存在转写误差。只有第 3 项的纯组合界另用 Python 独立实现。

| 运行 | 域 | 规模 | 检查的性质 | 失败 |
|---|---|---|---|---|
| `Explore1` 全量 | 交替顶点表，价位 0..3，8 顶点（7 笔），两种起向，非严格几何（含零长笔与并列） | 11,728 链 × 起点 0..2 | 5b（四配置）、7 笔列级延迟 0（两读数、全部 i）、`map_fst_eq`、5a 非主燃料、5c 两条、2a 前缀不复活（全部 before 长度、两方向、全部切分、四配置） | 5b：412；其余 0 |
| `Explore1` 随机 | 价位 0..5，12 至 20 顶点 | 1,500 链 × 起点 0..3 | 5b、7、`map_fst_eq`、5c | 5b：69；其余 0 |
| `Explore1` 随机 | 价位 0..7，14 至 22 顶点 | 1,000 链 × 起点 0..3 | 同上 | 5b：37；其余 0 |
| `Explore5` 分配置 | 价位 0..3，8 顶点，非严格 | 11,728 链 × 起点 0..2 | 5b 按配置计数 | 主 0，`thirdPenBreaksFirst/extremeVertex` 0，两种 `anyThreePens` 各 412 |
| `Explore5` 严格正宽 | 价位 0..4 与 0..5，8 至 9 顶点，严格几何 | 11,728 + 204,182 链 × 起点 0..2 | 5b 四配置 | 0 |
| `Explore4` | 价位 0..3 与 0..4，7 顶点，非严格 | 4,074 + 16,544 链，共 940,880 个满足前提的实例 | 建议追加的一般不复活 | 0 |
| `Explore3` | 随机折线点价列（每腿 4 至 7 步，步长 1 至 3），`oldPenRule` | 500 条历史（全部满足 `fm32AllAdjValid`），243 个非空读数 | 合并级与原始归并去末级延迟 1（两读数、全部 i） | 0 |
| `Explore2`、`Explore2b` | 第 4a 周期族 r = 1..20；第 4b、6 项 K 线管线（5 种规则、2 种破平、2 种包含策略、步长 5、8、24，含 `⟨9,9,true⟩`、`⟨12,0,false⟩`、`⟨3,20,true⟩`） | 见第 3 节 | 见第 3 节 | 0 |
| `item3_bound.py` | `Fin (M+1)`，M = 0..8，两种禁用分型，零宽允许与严格正宽 | 精确 DP | 最大长度 | 与 `2M+1`、`2M-1` 全等且取到 |

穷举域已经覆盖：空输入（`segmentTrace` 在 0 笔、1 笔、2 笔上）、单元素、边界下标（起点 0..3 含越过链尾的起点）、零长笔、端价并列，以及合法但被乱填的字段（零长笔和并列端价都满足 `penLinks` 与双向 `penGeometry`）。`RetainedFractal.separated` 保证相邻分型异类且间距至少 3，所以笔方向乱填、分型间距过近都不是合法输入，不在穷举域内。

## 3. 逐条表

记号：「可冻结」表示穷举无反例、前提可满足、与票面相符；「须改」「须删」见第 4 节。探针一栏是 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop` 各自单独一步的结果。210 次全部失败，35 条没有一条被单个平凡战术一步证完（`logs/probes-summary.txt`、`logs/Probes0..3.log`）。

| # | 陈述 | 票项 | 结论 | 依据 |
|---|---|---|---|---|
| 1 | `fm33_segment_pen_count_odd` | 1b | 可冻结 | 由 `evenTail` 与 `penSpan` 定义直接成立，内容平凡但真且相符 |
| 2 | `fm33_segmentTrace_pen_count_odd` | 1b | 可冻结 | 第 1 条的推论 |
| 3 | `fm33_observeBreak_no_revive_after_advance` | 2a | 可冻结 | 展开 `observeBreak` 首个 `if` 即得；只覆盖越界笔是首笔的情形，一般前缀见追加 A |
| 4 | `fm33_observeBreakMain_noGap_no_revive_after_advance` | 2a | 可冻结 | 同上 |
| 5 | `fm33_observeBreakMain_secondFractal_no_revive_after_advance` | 2a | 可冻结 | `hnot` 排除同笔先确认，随后越界分支给 `none`；前提是主配置「同笔先判分型」所需，不多余 |
| 6 | `fm33_segmentBreak_noGap_prefix_no_revive` | 2a | 可冻结 | 2a 枚举 0 失败；`hshort` 只是因为 `hpre` 用观察器而不用 `segmentBreak` 来写才需要，追加 A 是更干净的上位陈述 |
| 7 | `fm33_segmentBreak_all_cfg_noGap_tie_positive_control` | 2b | 可冻结 | 逐配置手推：主配置在 t 处由「起价并列且破 base」确认；`thirdPenBreaksFirst` 在 t 处由 `turned ∨ 起价并列` 确认；`anyThreePens` 只看 s、t 不越 tip。原见证给出可满足实例 |
| 8 | `fm33_no_turn_inclusionFree_fin_len_le` | 3a | 可冻结 | DP 在 M = 0..8 上最大长度恰为 `2M+1` |
| 9 | `fm33_no_turn_strict_bar_fin_len_le` | 3a | 可冻结 | DP 恰为 `2M-1`；`hM` 对真值多余（M = 0 时两边都是 0），但无害 |
| 10 | `fm33_case2_pending_secondStack_bounded_fin` | 3a | 可冻结（文档串须改） | 由第 9 条加三点推出：`pushFeature` 保持相邻无包含，`mergePair` 保持严格正宽，`hgeom` 只约束会入栈的同向笔。原文档串把「栈中无分型」等同于「未决」，比陈述宽，见第 5 节观察 2 |
| 11 | `fm33_rat_case2_pending_unbounded` | 3b | 可冻结 | 原见证 N = 1..4 成立；手算该族在 `9/16` 处首特征列已成转折，第二列严格递减不成底分型，正是第二列未决 |
| 12 | `fm33_different_starts_never_align` | 4a | 可冻结 | 见第 3.1 节 |
| 13 | `fm33_standardizeSegment_not_polyline` | 4b | 可冻结 | 见第 3.2 节 |
| 14 | `fm33_segmentTrace_nonmain_deterministic` | 5a | 可冻结 | 燃料 `len`、`len+1`、`len+4` 全量 0 失败 |
| 15 | `fm33_segmentTrace_main_confirmed_iff_has_successor` | 5b | 可冻结 | 主配置在非严格域（含零长笔）与随机长链上 0 失败 |
| 16 | `fm33_segmentTrace_nonmain_confirmed_iff_has_successor` | 5b | **须改** | 有反例，见第 4.1 节 |
| 17 | `fm33_pen_triple_overlaps_iff` | 5c | 可冻结 | 0 失败；`hab`、`hbc` 经 `RetainedFractal.separated` 蕴含方向交替，正向与反向都成立 |
| 18 | `fm33_pen_triple_overlaps_of_no_break_start` | 5c | 可冻结 | 0 失败 |
| 19 | `fm33_exists_confirmed_segment_strict_internal_extreme` | 6 | 可冻结 | 管线实算在全部测试的规则、破平、包含策略组合上成立（第 3.2 节） |
| 20 | `fm33_confirmedWithClock_map_fst_eq` | 7 | 可冻结 | 0 失败 |
| 21 | `fm33_pen_confirmedAtClock_causal_zero` | 7 | 可冻结 | 0 失败（含零长笔、长链、多米诺同刻确认）；读数是否自然见第 5 节观察 3 |
| 22 | `fm33_pen_confirmedCountUpToClock_causal_zero` | 7 | 可冻结 | 同上 |
| 23 | `fm33_merged_allAdj_confirmedAtClock_causal_one` | 7 | 可冻结 | 500 条全相邻历史 0 失败；原见证给出延迟 0 失败（再少一步不行） |
| 24 | `fm33_merged_allAdj_confirmedCountUpToClock_causal_one` | 7 | 可冻结 | 同上 |
| 25 | `fm33_raw_allAdj_settledConfirmedAtRightEnd_causal_one` | 7 | 可冻结 | 同上 |
| 26 | `fm33_raw_allAdj_settledConfirmedCountUpToRightEnd_causal_one` | 7 | 可冻结 | 同上 |
| 27 | `fm33_merged_confirmed_seg_erased_after_delay` | 7 | 可冻结 | 强形式写成「存在 `d` 且 `k ≤ d`」，没有写死截断点；前缀确认、整列笔表清空，是真实撤销 |
| 28 | `fm33_raw_confirmed_seg_erased_after_delay` | 7 | 可冻结 | 同上 |
| 29 | `fm33_merged_confirmedAtClock_unbounded` | 7 | 可冻结 | 按时钟下标读，可由第 27 条的真实撤销推出 |
| 30 | `fm33_merged_confirmedCountUpToClock_unbounded` | 7 | 可冻结 | 计数由 1 降到 0，是撤销而不是只增 |
| 31 | `fm33_merged_confirmedNth_unbounded` | 7 | **须删** | 见第 4.2 节 |
| 32 | `fm33_merged_confirmedCount_unbounded` | 7 | **须删** | 见第 4.2 节 |
| 33 | `fm33_raw_confirmedAtClockEnd_unbounded` | 7 | 可冻结 | 同第 29 条 |
| 34 | `fm33_raw_confirmedCountUpToClockEnd_unbounded` | 7 | 可冻结 | 同第 30 条 |
| 35 | `fm33_raw_baseSegAt_unbounded` | 7 | **须删** | 见第 4.2 节 |

### 3.1 第 4a 项（不同起点永不合流）

- 周期波 `[0, 1, 0, 2, 1, 2]` 重复 r 次，r = 1..20 全部核对：起点 0 的切点模 12 恒为 `{3, 8}`，起点 6 的切点模 12 恒为 `{9, 2}`，各长度下两组切点都不相交。已确认段数分别为 `r - 1 + r mod 2` 与 `r - 2 + (r - 1) mod 2`（r ≥ 2；例如 r = 20 时为 19 与 19），随 r 线性增长，所以对任意 K 都能取到 r。这是一族陈述，量词 `∀ K ∃ pens` 写法正确；`K ≥ 1` 时迫使 `s₁ ≠ s₂`。
- 其他起点对（r = 8）：偶数起点 0..12 两两之间，相差为 4 的倍数（4、8、12）的一对会相遇，相遇后切点从此重合，例如 `(0,4)` 在 15 相遇，`(2,6)` 在 9 相遇；相差 2、6、10 的一对从不相遇。奇数起点 1..11 两两之间规律相同，例如 `(1,5)` 在 12 相遇，`(1,3)`、`(1,7)` 从不相遇。补充见证 `cex_item4a_other_start_pairs` 内核核对了 `(0,4)` 相遇重合、`(0,2)` 与 `(0,6)` 不相遇。
- 自然读法：「对任意输入与起点，有限个线段之后划分重合」的有限版就是「存在一致的 K」，草稿否证的正是这一种，而且用的是更强的形式（同向起点、切点完全不相交）。只看已确认段也合适，因为开放末段必然随输入长度改变。价格只用 3 个值时，每个分型的翼点都能取在这三个值里，所以前提 `fm33HasThreeOrdered` 可满足。

### 3.2 第 4b 项与第 6 项（标准化断链、端点非极值）

- 16 笔链 `confirmedInternalExtVerts`：主配置输出 `[0,3)`、`[3,8)`、`[8,13)` 三段已确认，`[13,16)` 开放。相邻两段 `[3,8)`（向上，`4 → 11`，段内高点 12 出现在首笔终点）与 `[8,13)`（向下，`11 → 2`，段内低点 1）都已确认，真实端价在笔下标 8（价 11）处相接。标准化取 `Segment.lean:279` 的 `standardizeSegment`（主干唯一定义，不是字面层的 `b9_standardizeSegLiteral`），得 `(4,12)` 与 `(11,1)`，断链发生在前段把段内高点 12 移到终点。
- 与字面六笔链 `0 → 15 → 10 → 16 | 16 → 8 → 20 → 6` 是独立的。字面链靠后段的段内高点 20 断链，各段 3 笔；本链靠前段的段内高点断链，各段 5 笔，形态不同构。
- K 线管线实算（`wingedBarsInt` 放大）：步长 5、8 下 `oldPenRule`、`newPenRule`、`sixBarPenRule`、两种 `disjointFractalPenRule`，以及两种破平、两种包含策略，全部满足 4b 与 6 的结论；`⟨9,9,true⟩`、`⟨12,0,false⟩`、`⟨3,20,true⟩` 在步长 24 下同样成立。这支持「任意 `PenRule` 存在放大输入」的写法。一般证明需要按规则跨度选步长，这是证明阶段的工作量，不是陈述问题。

## 4. 阻断与替换签名

### 4.1 须改：第 16 条 `fm33_segmentTrace_nonmain_confirmed_iff_has_successor`（有反例）

反例（`cex_5b_nonmain_last_confirmed`，内核核验）：笔表 `pensFromVertsInt .down [3, 3, 3, 2, 3, 2, 2, 2]` 满足 `IsChain penLinks` 与双向 `penGeometry`。在 `⟨.anyThreePens, .eachTurningPoint⟩` 与 `⟨.anyThreePens, .extremeVertex⟩` 下，末段 `endedBy.isSome = true`，却没有后继段，于是正向不成立。原因是 `anyThreePens` 无缺口只查 s、t 不越过 tip；t 为零长笔时，后继三笔的 `forward` 严格推进不成立，构不成段。非严格域里两种 `anyThreePens` 配置各有 412 例失败，主配置与 `thirdPenBreaksFirst` 为 0；改到严格正宽域后，四配置在 215,910 链上全部 0 失败。

替换签名（已在 `revised/Fm33Stmts.lean` 中过类型检查）：

```lean
theorem fm33_segmentTrace_nonmain_confirmed_iff_has_successor (cfg : SegRuleConfig) (hnm : cfg ≠ .main)
    (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens)
    (hpos : ∀ p ∈ pens, p.range.lo < p.range.hi)
    (j : Nat) (s : Segment P)
    (hs : (segmentTrace cfg pens start)[j]? = some s) :
    s.endedBy.isSome = true ↔
      ∃ s' : Segment P,
        (segmentTrace cfg pens start)[j + 1]? = some s' ∧
        s.firstPen + 3 + s.more.length = s'.firstPen ∧
        s.a.dir ≠ s'.a.dir
```

`hpos` 对 `parsePens` 的输出自动成立，因为成笔要求顶严格高于底。

### 4.2 须删：第 31、32、35 条（与票面意思不符，靠读数假象成立）

票面第 7 项要求「凡得出延迟无界的，先排除读数起初不存在、计数只增、下标错轴」。这三条的读数都能被这几类假象直接否证延迟律，陈述本身没有排除它们：

- `fm33MergedConfirmedCount` 不看观察下标；`fm33MergedConfirmedNth` 与 `fm33RawBaseSegAt` 用段序号 j 充当 `DelayedCausal` 里的时间下标 i，属于下标错轴。`fm33RawBaseSegAt` 还会读到开放段。
- 补充见证 `cex_item7_ordinal_and_count_artifacts`（内核核验）用无撤销的 `compactConfirmedRaw27`：在 `i = 0`、`k = 0` 处，`take 1` 上计数为 0、序号读数为 `none`、`segmentBase` 序号读数为 `none`，整列上分别为 1、`some`、`some`。所以 `k ≤ 25` 的各个实例只凭「起初不存在、计数只增」就成立，与撤销无关。
- 真实撤销的内容已由第 27、28 条（强形式）与第 29、30、33、34 条（按时钟下标读）承载，删去这三条不丢失信息。

主干 FM-32 留有同型陈述（`fm32MergedPenAt`、`fm32MergedPenCount` 等的无界定理，`PenBasics.lean:3802`、`3876`）。本票票面明文要求排除这类假象，所以这里仍判须删；先例差异写进观察，供主控裁量。

## 5. 观察

1. **主干已有两行的核对（任务第 1 点）。** 两行都属实，没有「缺陈述」要单列。
   - 1a 输出方向交替：主配置是 `segmentTrace_main_alternates`（`SegLandMain.lean:679`），带 `IsChain penLinks` 与 `∀ d', penGeometry d'` 两个前提；三种非主配置是 `segmentTrace_nonmain_alternates`（`SegLandMain.lean:819`），无前提；管线是 `parsePens_main_wellformed_and_parseSegments_eq`（`SegLandPipeline.lean:84`）与 `pipeline_main_wellformed_and_m4_exact`（`:155`），无笔表前提。但起草报告把「`parseSegments` 返回 `AltSeq P`（全配置无前提）」也算作覆盖，这一句不成立：`parseSegments.go` 用 `{ x with dir := d }` 把方向强行重贴成交替。主干自己的 `witness_unlinked_counterexample_trace_and_parse`（`SegLandWitnesses.lean:89`）就是 trace 两段同向、经 `parseSegments` 重贴成下、上的例子。类型上的交替不能说明算法输出交替，只能引用上面那组定理。
   - 5a 主配置燃料无关确定性：`segmentTrace_main_deterministic`（`SegLandMain.lean:556`）只针对主配置，且无前提；`parsePens_main_deterministic`（`SegLandPipeline.lean:101`）与 `pipeline_main_deterministic`（`:170`）为管线版本。非主配置由草稿第 14 条补齐。
2. **第 3 项对象。** 草稿所界的是「第二特征标准栈尚未成分型」这一种未决，这与 M13 卡片「离散格有界、稠密序上有反例」的配对一致，第 11 条的 ℚ 族正属这一种。但第二种情况候选的整体未决还有另一种形态：第二列已成底分型，首特征列却始终没有转折。这种形态在有限格上可以任意长。补充见证 `cex_item3_lattice_pending_stack_grows` 在价位 0..7（M = 7，`2M - 1 = 13`）上给出四配置都未确认、无笔越过 tip、栈长 3、9、17 的实例。原文档串「始终未形成分型（仍处于未决状态）」把两者混同了，已在修订文件里改写，并建议追加一般陈述（追加 B），以免冻结后被读宽。
3. **第 7 项累积确认时钟的自然性。** `max prevCum (pos (n + k))` 记的是「该段确认状态最早可知的笔下标」：后段在前段确认之前就满足条件时，要等前段确认后才能释放，取 max 是必要的。它不是为得结论而硬造的，但按这个时钟读，笔列级延迟 0 几乎由定义决定，它测不出「从段终点到确认要等多久」。按段终点为轴读（追加 C 的 `fm33PenConfirmedEndingAt`）时，严格正宽的合法笔链上确认等待没有上界，而且笔列级主配置没有撤销（`segmentTrace_main_confirmed_stable_append`），差别全部来自等待。补充见证 `cex_item7_end_indexed_latency` 中，终点下标为 3 的段，时钟依次为 5、7、11、17。这一读数的「前缀上尚无」来自真实等待（终点笔已在前缀内），不是序号越界那类「起初不存在」。这一条是否算作本票第 7 项的正式结论，请主控裁定；我建议与时钟版并列入库。
4. 非主配置在笔列级会改写已确认段：原见证 `fm33_witness_item7_pen_level_and_nonmain_rewrite` 中，`⟨.anyThreePens, .eachTurningPoint⟩` 前 10 笔确认的 `(0, 7)` 延拓后改写为 `(0, 3)`、`(3, 10)`。草稿第 7 项的延迟有限各条只写主配置，这是对的；非主配置的延迟读数草稿没有陈述，可作为后续工作。
5. **见证文档串核对（任务第 9 点）。** 15 条见证都在内核证完，说明的事与名字一致。以下几处文档串比陈述宽，冻结前宜收窄：
   - `fm33_witness_item7_confirmed_seg_erased` 的文档串列出 `sixBarPenRule`，但 `rules` 实际只有 `oldPenRule`、`newPenRule`、`disjointFractalPenRule oldPenRule`；文档串写「`endedBy = some .noGap`」，陈述只查 `isSome`。
   - `fm33_witness_item1_and_5a_nonvacuous` 写了「首段已确认、末段开放」，陈述没有检查。
   - `fm33_witness_item3_fin4_pending_bounded` 写了「分界处有特征缺口、后续无笔越过 3」，陈述没有检查。
   - `fm33_witness_item3_raw_pens_unbounded_with_inclusion` 写了「未撤回、进入第二种情况」，陈述没有检查。
   - `fm33_witness_item5c_triple_overlap_and_drop_premise` 写了「共端双向几何」，陈述没有检查。

   各见证的输入都是手给的顶点表或点价列，但文档串没有写明「手给」二字。
6. 第 2b 项「正控」：草稿取的是无缺口起价并列的边界情形，作为「不复活」的对照合适。有缺口的正控只有见证、没有一般陈述，我认为可以不补。
7. 本机运行时长：`Explore1` 12 分钟，其余各次在 6 分钟以内。Lean 锁排队期间没有绕锁。

## 6. 建议追加的签名（均已在 `revised/Fm33Stmts.lean` 中过类型检查）

A. 一般不复活（全配置、两种情况；940,880 例 0 失败；可取代第 6 条的 `hpre`、`hshort` 写法，但第 6 条本身无误）：

```lean
theorem fm33_segmentBreak_no_revive (cfg : SegRuleConfig) (d : Dir)
    (before : List (Pen P)) (f : Pen P) (pre : List (Pen P)) (p : Pen P) (ext : List (Pen P))
    (hnone : segmentBreak cfg d before (f :: (pre ++ [p])) = none)
    (hadv : advances d f.start.pivot.extreme p.stop.pivot.extreme = true) :
    segmentBreak cfg d before (f :: (pre ++ p :: ext)) = none
```

B. 有限格上第二种情况候选整体未决可任意长（实例见 `cex_item3_lattice_pending_stack_grows`；一般证明按 `latticeVerts j` 对 j 归纳）：

```lean
theorem fm33_fin_case2_pending_secondStack_unbounded (N : Nat) :
    ∃ (before after : List (Pen (Fin 8))),
      (before ++ after).IsChain penLinks ∧
      (∀ d', penGeometry d' (before ++ after)) ∧
      before.length = 3 ∧
      (segmentOfPens 0 none before).isSome = true ∧
      (∃ l f rest,
        (stdFeatureSeq .up (featureSeq .up before)).getLast? = some l ∧
        after = f :: rest ∧
        hasFeatureGap l ⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩ ∧
        (∀ p ∈ rest, advances .up f.start.pivot.extreme p.stop.pivot.extreme = false)) ∧
      (∀ cfg : SegRuleConfig, segmentBreak cfg .up before after = none) ∧
      N ≤ (fm33Case2SecondStack .up after).length
```

C、D. 以段终点为轴的确认等待无界（辅助定义一个，陈述两条；实例见 `cex_item7_end_indexed_latency`）：

```lean
def fm33PenConfirmedEndingAt (start : Nat) (h : History (Pen P)) (i : Nat) : List (Segment P) :=
  (segmentTrace .main h start).filter fun s =>
    s.endedBy.isSome && s.firstPen + 3 + s.more.length == i

theorem fm33_pen_confirmedEndingAt_latency_unbounded (hinf : fm33HasInfiniteAsc P) (k : Nat) :
    ∃ h : History (Pen P),
      h.IsChain penLinks ∧ (∀ d', penGeometry d' h) ∧
      (∀ p ∈ h, p.range.lo < p.range.hi) ∧
      3 + k < h.length ∧
      fm33PenConfirmedEndingAt 0 (h.take (3 + k + 1)) 3 = [] ∧
      fm33PenConfirmedEndingAt 0 h 3 ≠ []

theorem fm33_pen_confirmedEndingAt_unbounded (hinf : fm33HasInfiniteAsc P) (k : Nat) :
    ¬ DelayedCausal (fm33PenConfirmedEndingAt (P := P) 0) k
```

## 7. 文件清单

见回复正文所附 SHA-256。`scripts/` 下是 Lean 实算与探针脚本、`item3_bound.py`、`gen_probes.py`；`logs/` 下是全部运行日志；`revised/` 下是修订后的陈述文件与补充见证；`input/` 下是从 git 对象取出的草稿与起草报告原件。

日志说明：`logs/Probes.log` 是首次整体探针，因 `maxErrors` 截断，只作留档，有效结果见 `Probes0..3.log`；`logs/Explore2.log` 中 (d)(e) 两段因漏带见证定义而报错，已由 `Explore2b.log` 重跑；`logs/Explore5.log` 中逐配置展示函数因与关键字 `show` 重名未能编译，计数部分（`count5b`）有效；这三处的 `queue.log` 非零退出码都来自上述原因。
