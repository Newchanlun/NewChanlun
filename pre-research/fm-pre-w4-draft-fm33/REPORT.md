# FM-33（#2696）M13 线段陈述起草报告

## 1. 任务与环境

- 对应票号：#2696（仓库 `Newchanlun/NewChanlun`，模块 `Chan/Defs/Base/Segment.lean`）
- 主干基线：`df15b54b2ff28dc41614e80c141cd0f662aa8b10`
- 任务书路径与校验：`pack/w4-stmts/briefs/DRAFT-FM-33.md`（提交 `bcd91a4876a79a6547525e3696e88068ac0fe766`，SHA-256 `5b651c1d49c47c3178ece61c1cd3ab0320d0bbe57011956064f1ab414d58ce2f`，核对一致）
- 隔离环境：在 OrbStack Linux（`ubuntu`，arm64）的 `/var/tmp/fm-pre-w4-draft-fm33/repo` 建立无 blob 稀疏克隆（`formal_math`、`scripts`），以只读 `mount --bind` 加 `remount,ro,bind` 挂载只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 至 `formal_math/.lake/packages`，全程未修改共享主检出 `/Users/silencehan/Projects/NewChanlun`，未写金源，未重编 Mathlib，未改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。工具链由 `scripts/fm_env.sh` 解析为 `Lean (version 4.36.0, aarch64-unknown-linux-gnu)`。

### 磁盘状态（`df -h`）

宿主机 macOS：

```text
Filesystem            Size    Used   Avail Capacity Mounted on
/dev/disk3s5         926Gi   824Gi    57Gi    94%   /System/Volumes/Data
/dev/disk7s1         931Gi   909Gi    22Gi    98%   /Volumes/AgentStorage
OrbStack:/OrbStack   112Gi    58Gi    54Gi    52%   /Users/silencehan/OrbStack
```

OrbStack Linux（`ubuntu`）：

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       112G   60G   53G  54% /
mac             927G  873G   54G  95% /mnt/mac
```

## 2. 两份产出文件与校验摘要

| 文件 | 命名空间 | 定理数 | 辅助定义数 | SHA-256 |
|---|---|---:|---:|---|
| `Fm33Stmts.lean` | `Chan.Proofs.SegmentBasics` | 35（均为 `theorem … := by sorry`） | 18 | `877eeadd52014db803e93be02de80086a6d3bc39ea52eb3e6ba7d8d661cfe699` |
| `Fm33Witnesses.lean` | `ChanTest.SegmentBasicsWitnesses` | 15（全部内核证完，零 `sorry`） | 25 | `c04e29ceab06f72de71e5a9d155b64a29074e376db4ae22f5b47802068761c30` |

说明：`Fm33Witnesses.lean` 通过 `public import Chan.Proofs.SegmentBasics` 引用 `Fm33Stmts.lean` 中的辅助定义（不依赖任何带 `sorry` 的定理）。在基线 `df15b54b2ff28dc41614e80c141cd0f662aa8b10` 上将 `Fm33Stmts.lean` 置于 `formal_math/Chan/Proofs/SegmentBasics.lean` 编译后，两份文件均零错误通过 `lake env lean` 检查；`Fm33Witnesses.lean` 15 条定理经 `#print axioms` 核验仅依赖标准公理（`propext`、`Classical.choice`、`Quot.sound`），零 `sorryAx`，零禁用构造，零局部配置项。

## 3. 逐项对照表（主干基线 `df15b54b2f`）

| 项 | 票面待证子项 | 状态 | 主干已有定理（全限定名、文件与行号、覆盖配置与前提） | 覆盖缺口与本轮处理 |
|---|---|---|---|---|
| 1a | 输出方向交替 | 已有（完全覆盖） | `Chan.Defs.Base.parseSegments` 返回 `AltSeq P`（`Segment.lean:495`，全配置无前提）；`Chan.Proofs.SegLand.segmentTrace_main_alternates`（`SegLandMain.lean:679`，`.main` 带 `penLinks` 与双向 `penGeometry`）；`Chan.Proofs.SegLand.segmentTrace_nonmain_alternates`（`SegLandMain.lean:819`，三种非主配置无前提）；`Chan.Proofs.SegLand.parsePens_main_wellformed_and_parseSegments_eq`（`SegLandPipeline.lean:84`）与 `pipeline_main_wellformed_and_m4_exact`（`SegLandPipeline.lean:155`，管线无笔表前提）；不共端反例 `ChanTest.SegLandWitnesses.witness_unlinked_counterexample_trace_and_parse`（`SegLandWitnesses.lean:89`） | 完全覆盖，不重写陈述 |
| 1b | 每段笔数为奇数 | 部分已有 | `Segment.evenTail : more.length % 2 = 0`（`Segment.lean:216`）；`Chan.Proofs.SegLand.segmentTrace_main_rawValid`（`SegLandMain.lean:376`，仅 `.main` 带 `penLinks` 与 `penGeometry`）与 `parsePens_main_rawValid_and_extrema`（`SegLandPipeline.lean:52`，仅 `.main` 管线）含 `s.more.length % 2 = 0` | 缺任意配置无前提与显式总笔数奇数 `(s.a :: s.b :: s.c :: s.more).length % 2 = 1`；补 `fm33_segment_pen_count_odd`、`fm33_segmentTrace_pen_count_odd` |
| 2a | 先越过转折点的候选不复活 | 部分已有 | 审计线单点见证 `Chan.Audit.Separation.SegmentRuleSeparation.plan_no_gap_third_pen_does_not_revive_mainline`（`SegmentRuleSeparation.lean:93`，无缺口）与 `rollback_priority_on_same_pen`（`SegmentRuleSeparation.lean:68`，有缺口同笔） | 主干缺一般全称不复活定理及「有缺口未成双分型即越界后追加分型仍不复活」见证；补 4 条一般陈述与 2 条见证 |
| 2b | 正控（未越过转折点含并列时可确认） | 部分已有 | 同上无缺口同价单点见证 `plan_no_gap_third_pen_does_not_revive_mainline`（`SegmentRuleSeparation.lean:93`） | 缺全配置一般并列正控定理与有缺口非越界正控见证；补 `fm33_segmentBreak_all_cfg_noGap_tie_positive_control` 与配对见证 |
| 3a | 离散价格格上第二种情况的未决链长度有界 | 缺 | 主干无同题定义与定理 | 补 `fm33_no_turn_inclusionFree_fin_len_le`、`fm33_no_turn_strict_bar_fin_len_le`、`fm33_case2_pending_secondStack_bounded_fin`，并补离散格紧性与原地包含分离见证 |
| 3b | 稠密序上未决链的反例 | 缺 | 主干无同题定理或反例 | 补 `fm33_rat_case2_pending_unbounded`（`[0, 1] ⊂ ℚ` 上任意 `N ≥ 1`）与 `fm33_witness_item3_rat_dense_pending` |
| 4a | 不同起点的划分在有限个线段后重合 | 缺（证否） | 主干仅有开放段单点读数 `Chan.Audit.Separation.SegmentRuleSeparation.w9_start_changes_open_cut`（`SegmentRuleSeparation.lean:53`） | 实算证否（周期 6 波同向起点永不重合）；补反例族陈述 `fm33_different_starts_never_align` 与见证 `fm33_witness_item4a_different_starts_disjoint_cuts` |
| 4b | 端点标准化之后仍是折线 | 部分已有（证否） | 审计线 `Chan.Audit.Cases.SegmentStandardizationCase.mainline_actual_joint_not_standardized_joint`（`SegmentStandardizationCase.lean:21`，8 笔，1 已确认加 1 开放段）；字面层 `Chan.Audit.Math.LiteralRefutations.refute_b9_standardizedStrokeSegsAlwaysConnectedLiteral`（`LiteralRefutations.lean:171`，六笔链） | 缺主干定义下「两段相邻且均已确认」的一般否证与测试见证（不借字面六笔链）；补 `fm33_standardizeSegment_not_polyline` 与 `fm33_witness_item4b_confirmed_standardize_not_polyline` |
| 5a | 终止且输出唯一 | 部分已有 | 全函数结构递归内核保证终止与唯一；主配置燃料无关确定性已有 `Chan.Proofs.SegLand.segmentTrace_main_deterministic`（`SegLandMain.lean:556`）、`parsePens_main_deterministic`（`SegLandPipeline.lean:101`）、`pipeline_main_deterministic`（`SegLandPipeline.lean:170`） | 缺非主配置 `cfg ≠ .main` 的 `segmentTrace.walk` 燃料无关确定性；补 `fm33_segmentTrace_nonmain_deterministic` |
| 5b | 线段被破坏当且仅当被另一线段破坏 | 缺 | `Chan.Proofs.SegLand.segmentTrace_main_wellformed`（`SegLandMain.lean:436`）仅含非末段已确认单向 `∀ s ∈ ss.dropLast, s.endedBy.isSome = true` | 补主配置与非主配置在 `segmentTrace` 输出上的精确充要定理（`fm33_segmentTrace_main_confirmed_iff_has_successor`、`fm33_segmentTrace_nonmain_confirmed_iff_has_successor`），并补局部逆向反例见证 `fm33_witness_item5b_local_converse_counterexample` |
| 5c | 「三笔必有重叠」作为带前提的引理 | 部分已有 | 抽象折线段层已有 `Chan.Proofs.AltBasics.zigzag_triple_overlaps_iff`、`zigzag_triple_overlaps_iff_up`、`zigzag_triple_overlaps_iff_down`（`AltBasics.lean:291-337`）；字面层否定了无前提版本（`LiteralRefutations.lean:59-114`） | 缺 `Pen P` 笔层带前提引理与去前提笔见证；补 `fm33_pen_triple_overlaps_iff`、`fm33_pen_triple_overlaps_of_no_break_start` 与 `fm33_witness_item5c_triple_overlap_and_drop_premise` |
| 6 | 最高点不在端点的线段 | 部分已有 | `Segment.lean:228` `segment_ends_inside` 仅证端点在包络内；审计线 `SegmentStandardizationCase.lean:21` 仅给出开放向下段高点不在端点；`SegLandCases.lean` 的第 79 课上图未显式断言包络极值严格大于端点 | 补已确认向上段与已确认向下段严格内部极值陈述 `fm33_exists_confirmed_segment_strict_internal_extreme` 与见证 `fm33_witness_item6_confirmed_internal_extrema` |
| 7 | 最小确认延迟读数（`DelayedCausal`） | 缺 | 主干已有笔前缀稳定 `segmentTrace_main_confirmed_stable_append`（`SegLandMain.lean:601`）、`pipeline_main_confirmed_stable_pen_prefix`（`SegLandPipeline.lean:181`）与带笔前缀前提的 `pipeline_main_confirmed_stable_kline_of_pen_prefix`（`SegLandPipeline.lean:191`）；笔级延迟无界与全相邻延迟 1 见 `PenBasics.lean` | 补累积确认时钟读数、笔列级合法笔链延迟 0、合并与原始全相邻成笔子类延迟 1、一般历史强形式延迟后撤销见证族及 7 条 `¬ DelayedCausal` 定理（共 16 条陈述）与 3 条内核见证 |

## 4. 新陈述清单、完整签名与实算依据（`Fm33Stmts.lean`）

以下 35 条陈述均位于命名空间 `Chan.Proofs.SegmentBasics`（类型为目标陈述 `:= by sorry`）。

### 第 1 项补齐（2 条）

1. `fm33_segment_pen_count_odd`（对应 1b）
   ```lean
   theorem fm33_segment_pen_count_odd (s : Segment P) :
       (s.a :: s.b :: s.c :: s.more).length % 2 = 1 ∧
       3 ≤ (s.a :: s.b :: s.c :: s.more).length ∧
       (s.penSpan.last + 1 - s.penSpan.first) % 2 = 1
   ```
   实算依据：由 `Segment.evenTail` 与 `Segment.penSpan` 定义直接保证，已在 `fm33_witness_item1_and_5a_nonvacuous` 核验。
2. `fm33_segmentTrace_pen_count_odd`（对应 1b）
   ```lean
   theorem fm33_segmentTrace_pen_count_odd (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat) :
       ∀ s ∈ segmentTrace cfg pens start,
         (s.a :: s.b :: s.c :: s.more).length % 2 = 1 ∧
         3 ≤ (s.a :: s.b :: s.c :: s.more).length
   ```
   实算依据：全四种配置无笔表前提均返回 `List (Segment P)`，见 `fm33_witness_item1_and_5a_nonvacuous`。

### 第 2 项（5 条）

3. `fm33_observeBreak_no_revive_after_advance`（对应 2a）
   ```lean
   theorem fm33_observeBreak_no_revive_after_advance (d : Dir) (kind : SegTermKind) (tip base : P)
       (i : Nat) (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool)
       (p : Pen P) (ps : List (Pen P))
       (hadv : advances d tip p.stop.pivot.extreme = true) :
       observeBreak d kind tip base i sameSide second firstTurn secondTurn (p :: ps) = none
   ```
4. `fm33_observeBreakMain_noGap_no_revive_after_advance`（对应 2a）
   ```lean
   theorem fm33_observeBreakMain_noGap_no_revive_after_advance (d : Dir) (tip base : P)
       (i : Nat) (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool)
       (p : Pen P) (ps : List (Pen P))
       (hadv : advances d tip p.stop.pivot.extreme = true) :
       observeBreakMain d .noGap tip base i sameSide second firstTurn secondTurn (p :: ps) = none
   ```
5. `fm33_observeBreakMain_secondFractal_no_revive_after_advance`（对应 2a）
   ```lean
   theorem fm33_observeBreakMain_secondFractal_no_revive_after_advance (d : Dir) (tip base : P)
       (i : Nat) (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool)
       (p : Pen P) (ps : List (Pen P))
       (hnot : observeBreakMain d .secondFractal tip base i sameSide second firstTurn secondTurn [p] = none)
       (hadv : advances d tip p.stop.pivot.extreme = true) :
       observeBreakMain d .secondFractal tip base i sameSide second firstTurn secondTurn (p :: ps) = none
   ```
6. `fm33_segmentBreak_noGap_prefix_no_revive`（对应 2a）
   ```lean
   theorem fm33_segmentBreak_noGap_prefix_no_revive (cfg : SegRuleConfig) (d : Dir)
       (before : List (Pen P)) (f : Pen P) (l : FeatureElem P)
       (hlast : (stdFeatureSeq d (featureSeq d before)).getLast? = some l)
       (hnoGap : ¬ hasFeatureGap l ⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩)
       (pre : List (Pen P)) (p : Pen P) (ext : List (Pen P))
       (hpre : if cfg = .main then
           observeBreakMain d .noGap f.start.pivot.extreme f.stop.pivot.extreme
             (before.length + 1) [⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩] [] false false pre = none
         else
           observeBreak d .noGap f.start.pivot.extreme f.stop.pivot.extreme
             (before.length + 1) [⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩] [] false false pre = none)
       (hadv : advances d f.start.pivot.extreme p.stop.pivot.extreme = true)
       (hshort : cfg ≠ .main → cfg.breakConfirm = .anyThreePens → pre.length ≤ 1) :
       segmentBreak cfg d before (f :: (pre ++ p :: ext)) = none
   ```
7. `fm33_segmentBreak_all_cfg_noGap_tie_positive_control`（对应 2b）
   ```lean
   theorem fm33_segmentBreak_all_cfg_noGap_tie_positive_control (cfg : SegRuleConfig) (d : Dir)
       (before : List (Pen P)) (l : FeatureElem P) (f s t : Pen P) (rest : List (Pen P))
       (hlast : (stdFeatureSeq d (featureSeq d before)).getLast? = some l)
       (hfdir : f.dir ≠ d) (hsdir : s.dir = d) (htdir : t.dir ≠ d)
       (hov : overlapsList f.range [s.range, t.range])
       (hleft : advances d (if d = .up then l.range.hi else l.range.lo) f.start.pivot.extreme = true)
       (hnoGap : ¬ hasFeatureGap l ⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩)
       (hstie : s.stop.pivot.extreme = f.start.pivot.extreme)
       (htstart : t.start.pivot.extreme = f.start.pivot.extreme)
       (htnotadv : advances d f.start.pivot.extreme t.stop.pivot.extreme = false)
       (htbreak : advances d.flip f.stop.pivot.extreme t.stop.pivot.extreme = true) :
       segmentBreak cfg d before (f :: s :: t :: rest) = some .noGap
   ```
   实算依据：对无缺口越界加延拓、并列正控与有缺口越界加底分型均在四种配置上由 `fm33_witness_item2_noGap_revocation_and_positive_control` 与 `fm33_witness_item2_secondFractal_revocation_and_positive_control` 经 `decide +kernel` 验证。

### 第 3 项（4 条）

8. `fm33_no_turn_inclusionFree_fin_len_le`（对应 3a）
   ```lean
   theorem fm33_no_turn_inclusionFree_fin_len_le (M : Nat) (d : Dir) (bs : List (Bar (Fin (M + 1))))
       (hfree : fm33InclusionFreeBars bs) (hnoturn : fm33NoTurnInBars d bs) :
       bs.length ≤ 2 * M + 1
   ```
9. `fm33_no_turn_strict_bar_fin_len_le`（对应 3a）
   ```lean
   theorem fm33_no_turn_strict_bar_fin_len_le (M : Nat) (hM : 1 ≤ M) (d : Dir)
       (bs : List (Bar (Fin (M + 1))))
       (hfree : fm33InclusionFreeBars bs) (hnoturn : fm33NoTurnInBars d bs)
       (hstrict : ∀ b ∈ bs, b.lo < b.hi) :
       bs.length ≤ 2 * M - 1
   ```
10. `fm33_case2_pending_secondStack_bounded_fin`（对应 3a）
    ```lean
    theorem fm33_case2_pending_secondStack_bounded_fin (M : Nat) (hM : 1 ≤ M) (d : Dir)
        (ps : List (Pen (Fin (M + 1))))
        (hgeom : ∀ p ∈ ps, p.dir = d → p.range.lo < p.range.hi)
        (hnoturn : fm33NoTurnInBars d.flip ((fm33Case2SecondStack d ps).map FeatureElem.range)) :
        (fm33Case2SecondStack d ps).length ≤ 2 * M - 1
    ```
    实算依据：`explore_item3_exact.py` 在离散格 `0..M`（`M = 1..8`）上动态规划精确求得无包含单峰区间列最大长度恒等于 `2M + 1`（允许零宽）与 `2M - 1`（严格正宽），且真实交替笔单峰链在 `M = 6` 上已达长度 7（超过 `M` 但恒满足 `≤ 2M - 1`）；`fm33_witness_item3_fin4_pending_bounded` 与 `fm33_witness_item3_raw_pens_unbounded_with_inclusion` 在 Lean 内核中核验了离散格非空真实例与原地包含震荡分离。
11. `fm33_rat_case2_pending_unbounded`（对应 3b）
    ```lean
    theorem fm33_rat_case2_pending_unbounded (N : Nat) (hN : 1 ≤ N) :
        ∃ (before after : List (Pen Rat)),
          (before ++ after).IsChain penLinks ∧
          (∀ d', penGeometry d' (before ++ after)) ∧
          (∀ p ∈ before ++ after, (0 : Rat) ≤ p.range.lo ∧ p.range.hi ≤ 1) ∧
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
          (fm33Case2SecondStack .up after).length = N
    ```
    实算依据：`eval_check.lean` 与 `fm33_witness_item3_rat_dense_pending` 用 `[0, 1/4, 0, 1, 3/4]` 接 `1/2 + 2^(-(k+1))` 递减流在 `N = 1..5` 上核验全四种配置均未确认且栈长逐一等于 `N`。

### 第 4 项（2 条）

12. `fm33_different_starts_never_align`（对应 4a，证否）
    ```lean
    theorem fm33_different_starts_never_align (h3 : fm33HasThreeOrdered P) (K : Nat) :
        ∃ (pens : List (Pen P)) (s₁ s₂ : Nat),
          pens.IsChain penLinks ∧
          (∀ d', penGeometry d' pens) ∧
          (∃ p₁ p₂, pens[s₁]? = some p₁ ∧ pens[s₂]? = some p₂ ∧ p₁.dir = p₂.dir) ∧
          K ≤ ((segmentTrace .main pens s₁).filter fun s => s.endedBy.isSome).length ∧
          K ≤ ((segmentTrace .main pens s₂).filter fun s => s.endedBy.isSome).length ∧
          ∀ a ∈ (segmentTrace .main pens s₁).filter (fun s => s.endedBy.isSome),
            ∀ b ∈ (segmentTrace .main pens s₂).filter (fun s => s.endedBy.isSome),
              a.firstPen + 3 + a.more.length ≠ b.firstPen + 3 + b.more.length
    ```
    实算依据：`explore_deep.py` 与 `eval_check.lean` 在 3 价周期 6 波 `[0, 1, 0, 2, 1, 2]` 上验证 `start = 0`（切点模 12 恒落 `{3, 8}`）与同向 `start = 6`（切点模 12 恒落 `{9, 2}`）在 6 至 20 周期上切点集合完全不相交；`fm33_witness_item4a_different_starts_disjoint_cuts` 在 24 笔上经内核核验。
13. `fm33_standardizeSegment_not_polyline`（对应 4b，证否）
    ```lean
    theorem fm33_standardizeSegment_not_polyline (hinf : fm33HasInfiniteAsc P)
        (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) :
        ∃ (xs : List (Bar P)) (i : Nat) (s₁ s₂ : Segment P),
          let ss := segmentTrace .main (parsePens r (klineNormalize policy xs) tie) 0
          ss[i]? = some s₁ ∧ ss[i + 1]? = some s₂ ∧
          s₁.endedBy.isSome = true ∧ s₂.endedBy.isSome = true ∧
          s₁.toSeg.exit = s₂.toSeg.entry ∧
          (standardizeSegment s₁).2 ≠ (standardizeSegment s₂).1
    ```
    实算依据：`eval_check.lean` 与 `fm33_witness_item4b_confirmed_standardize_not_polyline` 在 16 笔非字面链上核验相邻均已确认段 `[3, 8)` 与 `[8, 13)` 真实端价 `11 = 11`（放大 5 倍 K 线管线中为 `55 = 55`），标准化后分别为 `(4, 12)` 与 `(11, 1)`（放大后 `(20, 60)` 与 `(55, 5)`），不再首尾相连。

### 第 5 项补齐（5 条）

14. `fm33_segmentTrace_nonmain_deterministic`（对应 5a）
    ```lean
    theorem fm33_segmentTrace_nonmain_deterministic (cfg : SegRuleConfig) (hnm : cfg ≠ .main)
        (pens : List (Pen P)) (start : Nat) :
        ∀ fuel ≥ (pens.drop start).length,
          segmentTrace.walk cfg start (pens.drop start) fuel = segmentTrace cfg pens start
    ```
15. `fm33_segmentTrace_main_confirmed_iff_has_successor`（对应 5b）
    ```lean
    theorem fm33_segmentTrace_main_confirmed_iff_has_successor (pens : List (Pen P)) (start : Nat)
        (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens)
        (j : Nat) (s : Segment P)
        (hs : (segmentTrace .main pens start)[j]? = some s) :
        s.endedBy.isSome = true ↔
          ∃ s' : Segment P,
            (segmentTrace .main pens start)[j + 1]? = some s' ∧
            s.firstPen + 3 + s.more.length = s'.firstPen ∧
            s.a.dir ≠ s'.a.dir
    ```
16. `fm33_segmentTrace_nonmain_confirmed_iff_has_successor`（对应 5b）
    ```lean
    theorem fm33_segmentTrace_nonmain_confirmed_iff_has_successor (cfg : SegRuleConfig) (hnm : cfg ≠ .main)
        (pens : List (Pen P)) (start : Nat)
        (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens)
        (j : Nat) (s : Segment P)
        (hs : (segmentTrace cfg pens start)[j]? = some s) :
        s.endedBy.isSome = true ↔
          ∃ s' : Segment P,
            (segmentTrace cfg pens start)[j + 1]? = some s' ∧
            s.firstPen + 3 + s.more.length = s'.firstPen ∧
            s.a.dir ≠ s'.a.dir
    ```
    实算依据：`explore_fm33.py` 在四种配置上各检验 626,508 条链（价位 0..4 长 6..11 全量加随机长 6..20），末段已确认计数均为 `0`；局部逆向不成立见 `fm33_witness_item5b_local_converse_counterexample`。
17. `fm33_pen_triple_overlaps_iff`（对应 5c）
    ```lean
    theorem fm33_pen_triple_overlaps_iff (a b c : Pen P)
        (hab : penLinks a b) (hbc : penLinks b c)
        (hg : ∀ d', penGeometry d' [a, b, c]) :
        overlapsList a.range [b.range, c.range] ↔
          (if a.dir = .up then a.start.pivot.extreme ≤ c.stop.pivot.extreme
           else c.stop.pivot.extreme ≤ a.start.pivot.extreme)
    ```
18. `fm33_pen_triple_overlaps_of_no_break_start`（对应 5c）
    ```lean
    theorem fm33_pen_triple_overlaps_of_no_break_start (a b c : Pen P)
        (hab : penLinks a b) (hbc : penLinks b c)
        (hg : ∀ d', penGeometry d' [a, b, c])
        (hnb : if a.dir = .up then a.start.pivot.extreme ≤ b.stop.pivot.extreme
               else b.stop.pivot.extreme ≤ a.start.pivot.extreme) :
        overlapsList a.range [b.range, c.range]
    ```
    实算依据：正例、去不破起点前提的反例以及主干 7 笔段内第 3 与第 5 笔不重叠均由 `fm33_witness_item5c_triple_overlap_and_drop_premise` 核验。

### 第 6 项（1 条）

19. `fm33_exists_confirmed_segment_strict_internal_extreme`（对应 6）
    ```lean
    theorem fm33_exists_confirmed_segment_strict_internal_extreme (hinf : fm33HasInfiniteAsc P)
        (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) :
        ∃ (xs : List (Bar P)) (sUp sDn : Segment P),
          let ss := segmentTrace .main (parsePens r (klineNormalize policy xs) tie) 0
          sUp ∈ ss ∧ sUp.a.dir = .up ∧ sUp.endedBy.isSome = true ∧
          sUp.toSeg.entry < sUp.toSeg.range.hi ∧ sUp.toSeg.exit < sUp.toSeg.range.hi ∧
          sDn ∈ ss ∧ sDn.a.dir = .down ∧ sDn.endedBy.isSome = true ∧
          sDn.toSeg.range.lo < sDn.toSeg.entry ∧ sDn.toSeg.range.lo < sDn.toSeg.exit
    ```
    实算依据：由 `eval_check.lean` 与 `fm33_witness_item6_confirmed_internal_extrema` 核验。

### 第 7 项（16 条）

20. `fm33_confirmedWithClock_map_fst_eq`
    ```lean
    theorem fm33_confirmedWithClock_map_fst_eq (pens : List (Pen P)) (start : Nat)
        (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens) :
        (fm33ConfirmedWithClock pens start).map Prod.fst =
          (segmentTrace .main pens start).filter fun s => s.endedBy.isSome
    ```
21. `fm33_pen_confirmedAtClock_causal_zero`
    ```lean
    theorem fm33_pen_confirmedAtClock_causal_zero (start : Nat) (h : History (Pen P)) (i : Nat)
        (ch : h.IsChain penLinks) (hg : ∀ d', penGeometry d' h) (hi : i < h.length) :
        fm33PenConfirmedAtClock start (h.take (i + 1)) i = fm33PenConfirmedAtClock start h i
    ```
22. `fm33_pen_confirmedCountUpToClock_causal_zero`
    ```lean
    theorem fm33_pen_confirmedCountUpToClock_causal_zero (start : Nat) (h : History (Pen P)) (i : Nat)
        (ch : h.IsChain penLinks) (hg : ∀ d', penGeometry d' h) (hi : i < h.length) :
        fm33PenConfirmedCountUpToClock start (h.take (i + 1)) i =
          fm33PenConfirmedCountUpToClock start h i
    ```
23. `fm33_merged_allAdj_confirmedAtClock_causal_one`
    ```lean
    theorem fm33_merged_allAdj_confirmedAtClock_causal_one (r : PenRule) (tie : PenTiePolicy)
        (start : Nat) (h : History (MergedBar P)) (i : Nat)
        (hvalid : fm32AllAdjValid r h) (hi : i + 1 < h.length) :
        fm33MergedConfirmedAtClock r tie start (h.take (i + 1 + 1)) i =
          fm33MergedConfirmedAtClock r tie start h i
    ```
24. `fm33_merged_allAdj_confirmedCountUpToClock_causal_one`
    ```lean
    theorem fm33_merged_allAdj_confirmedCountUpToClock_causal_one (r : PenRule) (tie : PenTiePolicy)
        (start : Nat) (h : History (MergedBar P)) (i : Nat)
        (hvalid : fm32AllAdjValid r h) (hi : i + 1 < h.length) :
        fm33MergedConfirmedCountUpToClock r tie start (h.take (i + 1 + 1)) i =
          fm33MergedConfirmedCountUpToClock r tie start h i
    ```
25. `fm33_raw_allAdj_settledConfirmedAtRightEnd_causal_one`
    ```lean
    theorem fm33_raw_allAdj_settledConfirmedAtRightEnd_causal_one (policy : InitIncludePolicy)
        (r : PenRule) (tie : PenTiePolicy) (start : Nat) (h : History (Bar P)) (i : Nat)
        (hvalid : fm32RawSettledAllAdjValid policy r h) (hi : i + 1 < h.length) :
        fm33RawSettledConfirmedAtRightEnd policy r tie start (h.take (i + 1 + 1)) i =
          fm33RawSettledConfirmedAtRightEnd policy r tie start h i
    ```
26. `fm33_raw_allAdj_settledConfirmedCountUpToRightEnd_causal_one`
    ```lean
    theorem fm33_raw_allAdj_settledConfirmedCountUpToRightEnd_causal_one (policy : InitIncludePolicy)
        (r : PenRule) (tie : PenTiePolicy) (start : Nat) (h : History (Bar P)) (i : Nat)
        (hvalid : fm32RawSettledAllAdjValid policy r h) (hi : i + 1 < h.length) :
        fm33RawSettledConfirmedCountUpToRightEnd policy r tie start (h.take (i + 1 + 1)) i =
          fm33RawSettledConfirmedCountUpToRightEnd policy r tie start h i
    ```
27. `fm33_merged_confirmed_seg_erased_after_delay`
    ```lean
    theorem fm33_merged_confirmed_seg_erased_after_delay (hinf : fm33HasInfiniteAsc P)
        (cfg : SegRuleConfig) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
        ∃ (h : History (MergedBar P)) (i d : Nat),
          IsInclusionFree h ∧ k ≤ d ∧ i + d < h.length ∧
          (fm33MergedConfirmedNth cfg r tie 0 (h.take (i + d + 1)) 0).isSome = true ∧
          (fm33MergedConfirmedAtClock r tie 0 (h.take (i + d + 1)) i ≠ []) ∧
          parsePens r h tie = [] ∧
          segmentTrace cfg (parsePens r h tie) 0 = []
    ```
28. `fm33_raw_confirmed_seg_erased_after_delay`
    ```lean
    theorem fm33_raw_confirmed_seg_erased_after_delay (hinf : fm33HasInfiniteAsc P)
        (cfg : SegRuleConfig) (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
        ∃ (h : History (Bar P)) (i d : Nat),
          k ≤ d ∧ i + d < h.length ∧
          (fm33RawConfirmedNth cfg policy r tie 0 (h.take (i + d + 1)) 0).isSome = true ∧
          (fm33RawConfirmedAtClockEnd policy r tie 0 (h.take (i + d + 1)) i ≠ []) ∧
          parsePens r (klineNormalize policy h) tie = [] ∧
          segmentTrace cfg (parsePens r (klineNormalize policy h) tie) 0 = [] ∧
          (segmentBase policy r 0 cfg).build h = ⟨⟨[], .nil⟩⟩
    ```
29. `fm33_merged_confirmedAtClock_unbounded`
    ```lean
    theorem fm33_merged_confirmedAtClock_unbounded (hinf : fm33HasInfiniteAsc P)
        (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
        ¬ DelayedCausal (fm33MergedConfirmedAtClock (P := P) r tie 0) k
    ```
30. `fm33_merged_confirmedCountUpToClock_unbounded`
    ```lean
    theorem fm33_merged_confirmedCountUpToClock_unbounded (hinf : fm33HasInfiniteAsc P)
        (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
        ¬ DelayedCausal (fm33MergedConfirmedCountUpToClock (P := P) r tie 0) k
    ```
31. `fm33_merged_confirmedNth_unbounded`
    ```lean
    theorem fm33_merged_confirmedNth_unbounded (hinf : fm33HasInfiniteAsc P)
        (cfg : SegRuleConfig) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
        ¬ DelayedCausal (fm33MergedConfirmedNth (P := P) cfg r tie 0) k
    ```
32. `fm33_merged_confirmedCount_unbounded`
    ```lean
    theorem fm33_merged_confirmedCount_unbounded (hinf : fm33HasInfiniteAsc P)
        (cfg : SegRuleConfig) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
        ¬ DelayedCausal (fm33MergedConfirmedCount (P := P) cfg r tie 0) k
    ```
33. `fm33_raw_confirmedAtClockEnd_unbounded`
    ```lean
    theorem fm33_raw_confirmedAtClockEnd_unbounded (hinf : fm33HasInfiniteAsc P)
        (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
        ¬ DelayedCausal (fm33RawConfirmedAtClockEnd (P := P) policy r tie 0) k
    ```
34. `fm33_raw_confirmedCountUpToClockEnd_unbounded`
    ```lean
    theorem fm33_raw_confirmedCountUpToClockEnd_unbounded (hinf : fm33HasInfiniteAsc P)
        (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
        ¬ DelayedCausal (fm33RawConfirmedCountUpToClockEnd (P := P) policy r tie 0) k
    ```
35. `fm33_raw_baseSegAt_unbounded`
    ```lean
    theorem fm33_raw_baseSegAt_unbounded (hinf : fm33HasInfiniteAsc P)
        (policy : InitIncludePolicy) (r : PenRule) (cfg : SegRuleConfig) (k : Nat) :
        ¬ DelayedCausal (fm33RawBaseSegAt (P := P) policy r 0 cfg) k
    ```
    实算依据：`cumConfirmIdx` 经 641,611 次穷举与随机测试加 27,923 次 14 至 24 笔长链压力测试零失败；延拓撤销见证族在 `eval_check.lean` 对 `N = 0..3` 共 64 组组合全通过，并由 `fm33_witness_item7_confirmed_seg_erased`、`fm33_witness_item7_allAdj_delay_zero_counterexample` 与 `fm33_witness_item7_pen_level_and_nonmain_rewrite` 在内核核验。

## 5. 形状未定的项

无。票面 7 项及其子项经实算后均已确定精确陈述形状并过类型检查。

## 6. 观察

1. **第 2 项的「正控」与有缺口同笔冲突**：主干审计线 `SegmentRuleSeparation.lean:93` 已以「第二笔恰好到达与转折点等高但不越过、第三笔跌破首笔终点」作为无缺口正控。针对第二种情况（有缺口），主配置 `observeBreakMain` 在同笔内先更新两栈判分型、未确认才因越界撤回，与非主 `observeBreak` 先撤回不同；因此在起草不复活陈述时特意将 `.secondFractal` 的主配置陈述显式附加「截至该笔仍未确认」前提，避免与第 81 课 g 图的同笔确认冲突。
2. **第 3 项的两种结构区分**：在现行 `Segment.lean` 中，第二种情况用双栈并行而非递归调用 `segmentBreak` 判定。实算与代数推导显示，在要求每个候选后侧至少三笔的完整入口下，现行定义甚至难以形成深度达到 3 的「多级交替嵌套第二种情况未决链」（40,000 次长链搜索零命中），原因是第三级候选为满足左邻推进必须拉出严格反抽从而自动触发第一级的第二特征底分型。真正呈现「离散格有界、稠密序无界」的现行对象是单候选第二种情况未决时的标准第二特征栈 `fm33Case2SecondStack`：无包含且不含反分型迫使该栈呈单峰形态，在 `Fin (M + 1)` 上紧界为 `2M + 1`（严格正宽几何笔为 `2M - 1`），而在 `[0, 1] ⊂ ℚ` 上可构造任意长 `N` 的严格单调递减链。同时若不经标准栈合并而直接数原始笔数，则原地包含震荡在 `Fin 4` 上即可任意拉长，已以 `fm33_witness_item3_raw_pens_unbounded_with_inclusion` 单列分离。
3. **第 4a 项周期倍增机制**：仅用 3 个价位构造周期 6 笔振荡波 `[0, 1, 0, 2, 1, 2]`，主配置 `segmentTrace .main` 输出周期为 12 笔（切点模 12 恒落于 `{3, 8}`）。将起点平移一个输入周期至 `start = 6`（起笔方向、起价与局部形态与 `start = 0` 完全一致），切点模 12 恒落于 `{9, 2}`，任意多段后永不重合。
4. **第 5b 项的精确化**：在合法笔链上全量 626,508 次枚举（全部四种配置）均无「末段为已确认段」情形，故在 `segmentTrace` 输出序列上「某段被确认破坏」与「存在紧邻后继反向线段」构成精确充要条件；但若脱离 `segmentTrace` 仅看局部，后方存在合法三笔反向 `Segment` 不足以触发 `segmentBreak`（无缺口未破 `base` 与有缺口缺第二分型两例均已给出反例见证）。
5. **第 7 项累积确认时钟的关键修正**：初版测试直接以局部确认笔下标 `pos (n + k)` 作为笔列级时钟时，在 641,657 次枚举中抓出 27 次延迟 0 失败（如 16 笔链 `[0, 5, 4, 7, 6, 7, 4, 7, 1, 6, 0, 3, 0, 6, 4, 5, 4]`）：第一段以第二种情况在第 14 笔才确认，随即释放第二段，而第二段的局部确认笔早在第 12 笔。改为累积确认时钟 `max prevCum (pos (n + k))` 后，在总计 669,534 次全量加长链压力测试中（含 440 处多米诺同刻确认）全部零失败。在一般历史（去掉全相邻成笔前提）上，借助 `parsePens` 全局极值退栈，前缀已确认的线段可在任意延迟 `d ≥ k` 后被彻底清空，从而排除「起初不存在」「计数只增」「下标错轴」与「仅改写开放段」四类定义假象。
6. **后续衔接提示**：`Fm33Stmts.lean` 第 7 项撤销族与第 4b、6 项全管线陈述使用 `fm33HasInfiniteAsc P`（严格递增无穷序列，对 `Nat`、`Int`、`Rat` 均成立）以统一覆盖任意 `PenRule`（无论 `minMergedSpan` 与 `minRawSpan` 多大）。若后续冻结阶段希望在固定 `oldPenRule` 上把价格前提压至有限序链，可在反例先行阶段评估增补特化版。

## 7. 任务目录脚本与日志清单

- `Fm33Stmts.lean`：35 条目标陈述与 18 个辅助定义
- `Fm33Witnesses.lean`：15 条内核验证见证（零 `sorry`）
- `scripts/explore_fm33.py` 与 `explore_fm33.log`：第 3、4a、5b 项穷举脚本与日志
- `scripts/explore_deep.py` 与 `explore_deep.log`：第 3、4a、4b、6 项深入实算脚本与日志
- `scripts/explore_item3_exact.py` 与 `explore_item3_exact.log`：第 3 项离散格紧界 DP 与嵌套深度搜索日志
- `scripts/verify_item7_delay.py`、`scripts/inspect_cidx.py` 与 `verify_item7_delay.log`：第 7 项确认时钟穷举与非主改写搜索日志
- `scripts/eval_check.lean` 与 `eval_check.log`：Lean `#eval` 交叉复核草稿与日志
- `scripts/check_axioms.lean` 与 `check_axioms.log`：15 条见证的公理核验脚本与日志
- `check_stmts.log`、`check_witnesses.log`：单文件 `lake env lean` 类型检查日志
