module

public import Chan.Defs.Base.Instance
public import Chan.Defs.Path.History
public import Chan.Proofs.PenBasics
public import Chan.Proofs.PenBridge
public import Chan.Proofs.SegLandMain
public import Chan.Proofs.SegLandPipeline
public import Mathlib.Data.Rat.Init

/-!
# M13 线段基础性质陈述草案（FM-33，#2696）

本文件为票 #2696 待证清单中主干尚未完全覆盖的各项起草目标陈述（均为 `theorem … := by sorry`，非已证事实），
与主干已有同题定理不重复立项（已有项见任务报告对照表）。
-/

@[expose] public section

namespace Chan.Proofs.SegmentBasics

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenBridge Chan.Proofs.PenBasics Chan.Proofs.SegLand

universe u
variable {P : Type u} [LinearOrder P]

/-! ## 辅助定义：价格序前提、特征栈与延迟读数 -/

/-- 价格类型中存在三个严格递增的值，作为不同起点永不重合周期族的充分前提。 -/
def fm33HasThreeOrdered (P : Type u) [LinearOrder P] : Prop :=
  ∃ p₀ p₁ p₂ : P, p₀ < p₁ ∧ p₁ < p₂

/-- 价格类型中存在严格递增的无穷序列，作为任意笔规则下全管线见证族的充分前提。 -/
def fm33HasInfiniteAsc (P : Type u) [LinearOrder P] : Prop :=
  ∃ f : Nat → P, StrictMono f

/-- 区间列表中任意相邻两项均无包含关系。 -/
def fm33InclusionFreeBars (bs : List (Bar P)) : Prop :=
  bs.IsChain fun a b => ¬ hasInclusion a b

/-- 区间列表中不存在相邻三项构成指定方向 `d` 的分型（向上对应顶分型，向下对应底分型）。 -/
def fm33NoTurnInBars (d : Dir) (bs : List (Bar P)) : Prop :=
  ∀ i (h : i + 2 < bs.length),
    classifyTriple bs[i] bs[i + 1] bs[i + 2] ≠ some (if d = .up then .top else .bottom)

/-- 将一列笔中与段方向 `d` 相同的笔依次按反方向 `d.flip` 压入第二特征标准栈，返回从旧到新排列的标准列。 -/
def fm33Case2SecondStack (d : Dir) (ps : List (Pen P)) : List (FeatureElem P) :=
  (ps.foldl (fun (st : List (FeatureElem P)) (p : Pen P) =>
    if p.dir = d then pushFeature d.flip ⟨p.range, ⟨0, 0, Nat.le_refl _⟩⟩ st else st) []).reverse

/-- 笔列级主配置追踪：沿 `segmentTrace.walkMain` 的相同步进递归，仅保留已确认段并附带累积确认笔全局下标
（在原笔列中的零基下标，取前段累积确认下标与本段首次确认前缀末笔全局下标的较大值）。 -/
def fm33ConfirmedWithClock (orig : List (Pen P)) (start : Nat) : List (Segment P × Nat) :=
  let remaining := orig.drop start
  go orig (start + ·) remaining remaining.length 0
where
  go (orig : List (Pen P)) (pos : Nat → Nat) (rest : List (Pen P)) :
      Nat → Nat → List (Segment P × Nat)
    | 0, _ => []
    | fuel + 1, prevCum =>
      match rest.inits.findSome? atTimeMain with
      | none => []
      | some (n, r, k, head, extra) =>
        let s0 := pos 0
        let e0 := pos n
        let cIdx := max prevCum (pos (n + k))
        let tail := head :: (rest.drop (n + 1)).drop extra
        let (qs, h) := if r = .noGap then editConfirmOnce (k - extra) tail else (tail, 0)
        let pos' := fun v =>
          pos (n + v + (if 0 < v then extra else 0) + (if k - extra < v then h else 0))
        let next := go orig pos' qs fuel cIdx
        match segmentOfPens s0 (some r) ((orig.drop s0).take (e0 - s0)) with
        | some s => (s, cIdx) :: next
        | none => next

/-- 笔列级主配置读数：返回累积确认笔全局下标恰为 `i` 的已确认段列表。 -/
def fm33PenConfirmedAtClock (start : Nat) (h : History (Pen P)) (i : Nat) : List (Segment P) :=
  ((fm33ConfirmedWithClock h start).filter fun p => p.2 == i).map Prod.fst

/-- 笔列级主配置读数：统计累积确认笔全局下标不大于 `i` 的已确认段数。 -/
def fm33PenConfirmedCountUpToClock (start : Nat) (h : History (Pen P)) (i : Nat) : Nat :=
  ((fm33ConfirmedWithClock h start).filter fun p => decide (p.2 ≤ i)).length

/-- 合并 K 线级主配置读数：返回累积确认笔的终点中心合并下标恰为 `i` 的已确认段列表。 -/
def fm33MergedConfirmedAtClock (r : PenRule) (tie : PenTiePolicy) (start : Nat)
    (h : History (MergedBar P)) (i : Nat) : List (Segment P) :=
  let pens := parsePens r h tie
  ((fm33ConfirmedWithClock pens start).filter fun (_, cIdx) =>
    match pens[cIdx]? with
    | some q => q.stop.pivot.center == i
    | none => false).map Prod.fst

/-- 合并 K 线级主配置读数：统计累积确认笔的终点中心合并下标不大于 `i` 的已确认段数。 -/
def fm33MergedConfirmedCountUpToClock (r : PenRule) (tie : PenTiePolicy) (start : Nat)
    (h : History (MergedBar P)) (i : Nat) : Nat :=
  let pens := parsePens r h tie
  ((fm33ConfirmedWithClock pens start).filter fun (_, cIdx) =>
    match pens[cIdx]? with
    | some q => decide (q.stop.pivot.center ≤ i)
    | none => false).length

/-- 合并 K 线级通用配置读数：按序号读取第 `j` 条已确认段，越界返回 `none`。 -/
def fm33MergedConfirmedNth (cfg : SegRuleConfig) (r : PenRule) (tie : PenTiePolicy) (start : Nat)
    (h : History (MergedBar P)) (j : Nat) : Option (Segment P) :=
  ((segmentTrace cfg (parsePens r h tie) start).filter fun s => s.endedBy.isSome)[j]?

/-- 合并 K 线级通用配置读数：读取已确认段总数，观察下标不参与计数。 -/
def fm33MergedConfirmedCount (cfg : SegRuleConfig) (r : PenRule) (tie : PenTiePolicy) (start : Nat)
    (h : History (MergedBar P)) (_i : Nat) : Nat :=
  ((segmentTrace cfg (parsePens r h tie) start).filter fun s => s.endedBy.isSome).length

/-- 原始 K 线级主配置读数：归并取笔后，返回累积确认笔终点中心合并项原始来源末端恰为 `i` 的已确认段列表。 -/
def fm33RawConfirmedAtClockEnd (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (start : Nat) (h : History (Bar P)) (i : Nat) : List (Segment P) :=
  let pens := parsePens r (klineNormalize policy h) tie
  ((fm33ConfirmedWithClock pens start).filter fun (_, cIdx) =>
    match pens[cIdx]? with
    | some q => q.stop.pivot.middle.source.last == i
    | none => false).map Prod.fst

/-- 原始 K 线级主配置读数：归并取笔后，统计累积确认笔终点中心合并项原始来源末端不大于 `i` 的已确认段数。 -/
def fm33RawConfirmedCountUpToClockEnd (policy : InitIncludePolicy) (r : PenRule)
    (tie : PenTiePolicy) (start : Nat) (h : History (Bar P)) (i : Nat) : Nat :=
  let pens := parsePens r (klineNormalize policy h) tie
  ((fm33ConfirmedWithClock pens start).filter fun (_, cIdx) =>
    match pens[cIdx]? with
    | some q => decide (q.stop.pivot.middle.source.last ≤ i)
    | none => false).length

/-- 原始 K 线级通用配置读数：归并取笔后，按序号读取第 `j` 条已确认段，越界返回 `none`。 -/
def fm33RawConfirmedNth (cfg : SegRuleConfig) (policy : InitIncludePolicy) (r : PenRule)
    (tie : PenTiePolicy) (start : Nat) (h : History (Bar P)) (j : Nat) : Option (Segment P) :=
  fm33MergedConfirmedNth cfg r tie start (klineNormalize policy h) j

/-- 原始 K 线级 `segmentBase` 读数：按序号读取第 `j` 条输出段，越界返回 `none`。 -/
def fm33RawBaseSegAt (policy : InitIncludePolicy) (r : PenRule) (start : Nat)
    (cfg : SegRuleConfig) (h : History (Bar P)) (j : Nat) : Option (Seg P) :=
  ((segmentBase policy r start cfg).build h).seq.items[j]?

/-- 原始 K 线级归并去末项主配置读数：先对 `klineNormalize policy h` 去掉末项再取笔，
返回累积确认笔终点右翼合并项原始来源末端恰为 `i` 的已确认段列表。 -/
def fm33RawSettledConfirmedAtRightEnd (policy : InitIncludePolicy) (r : PenRule)
    (tie : PenTiePolicy) (start : Nat) (h : History (Bar P)) (i : Nat) : List (Segment P) :=
  let pens := parsePens r (klineNormalize policy h).dropLast tie
  ((fm33ConfirmedWithClock pens start).filter fun (_, cIdx) =>
    match pens[cIdx]? with
    | some q => q.stop.pivot.right.source.last == i
    | none => false).map Prod.fst

/-- 原始 K 线级归并去末项主配置读数：先对 `klineNormalize policy h` 去掉末项再取笔，
统计累积确认笔终点右翼合并项原始来源末端不大于 `i` 的已确认段数。 -/
def fm33RawSettledConfirmedCountUpToRightEnd (policy : InitIncludePolicy) (r : PenRule)
    (tie : PenTiePolicy) (start : Nat) (h : History (Bar P)) (i : Nat) : Nat :=
  let pens := parsePens r (klineNormalize policy h).dropLast tie
  ((fm33ConfirmedWithClock pens start).filter fun (_, cIdx) =>
    match pens[cIdx]? with
    | some q => decide (q.stop.pivot.right.source.last ≤ i)
    | none => false).length

/-- 笔列级主配置读数：返回终点笔下标（`firstPen + 3 + more.length`）恰为 `i` 的已确认段列表。 -/
def fm33PenConfirmedEndingAt (start : Nat) (h : History (Pen P)) (i : Nat) : List (Segment P) :=
  (segmentTrace .main h start).filter fun s =>
    s.endedBy.isSome && s.firstPen + 3 + s.more.length == i

/-! ## 第 1 项补齐：全配置无前提的每段笔数为奇数 -/

/-- 任意合法 `Segment P` 包含的笔数为至少为 3 的奇数，且笔跨度闭区间长度亦为奇数。 -/
theorem fm33_segment_pen_count_odd (s : Segment P) :
    (s.a :: s.b :: s.c :: s.more).length % 2 = 1 ∧
    3 ≤ (s.a :: s.b :: s.c :: s.more).length ∧
    (s.penSpan.last + 1 - s.penSpan.first) % 2 = 1 := by
  sorry

/-- 对任意线段规则配置 `cfg`、任意笔列 `pens` 与任意起点 `start`，
`segmentTrace cfg pens start` 输出的每一段均含至少 3 笔且笔数为奇数，无需笔表前提。 -/
theorem fm33_segmentTrace_pen_count_odd (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat) :
    ∀ s ∈ segmentTrace cfg pens start,
      (s.a :: s.b :: s.c :: s.more).length % 2 = 1 ∧
      3 ≤ (s.a :: s.b :: s.c :: s.more).length := by
  sorry

/-! ## 第 2 项：先越过转折点的候选不复活，以及正控 -/

/-- 非主观察器 `observeBreak` 在任意终结模式 `kind` 下，若首笔 `p` 的终点严格沿原段方向 `d` 越过转折点 `tip`，
则无论后续追加任意笔列 `ps`，均返回 `none`（候选撤回且不复活）。 -/
theorem fm33_observeBreak_no_revive_after_advance (d : Dir) (kind : SegTermKind) (tip base : P)
    (i : Nat) (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool)
    (p : Pen P) (ps : List (Pen P))
    (hadv : advances d tip p.stop.pivot.extreme = true) :
    observeBreak d kind tip base i sameSide second firstTurn secondTurn (p :: ps) = none := by
  sorry

/-- 主配置无缺口观察器 `observeBreakMain d .noGap` 在首笔 `p` 的终点严格沿原段方向 `d` 越过转折点 `tip` 时，
无论后续追加任意笔列 `ps`，均返回 `none`（候选撤回且不复活）。 -/
theorem fm33_observeBreakMain_noGap_no_revive_after_advance (d : Dir) (tip base : P)
    (i : Nat) (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool)
    (p : Pen P) (ps : List (Pen P))
    (hadv : advances d tip p.stop.pivot.extreme = true) :
    observeBreakMain d .noGap tip base i sameSide second firstTurn secondTurn (p :: ps) = none := by
  sorry

/-- 主配置有缺口观察器 `observeBreakMain d .secondFractal` 在单步内先更新两栈；
若截至该笔 `p` 仍未同时满足两列分型信号且 `p` 的终点严格沿原段方向 `d` 越过 `tip`，
则无论后续追加任意笔列 `ps`，均返回 `none`（候选撤回且不复活）。 -/
theorem fm33_observeBreakMain_secondFractal_no_revive_after_advance (d : Dir) (tip base : P)
    (i : Nat) (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool)
    (p : Pen P) (ps : List (Pen P))
    (hnot : observeBreakMain d .secondFractal tip base i sameSide second firstTurn secondTurn [p] = none)
    (hadv : advances d tip p.stop.pivot.extreme = true) :
    observeBreakMain d .secondFractal tip base i sameSide second firstTurn secondTurn (p :: ps) = none := by
  sorry

/-- 在任意配置 `cfg` 与满足无缺口入口条件的候选分界上，若后侧前缀 `f :: pre` 尚未确认，
且紧接一笔 `p` 满足 `advances d f.start.pivot.extreme p.stop.pivot.extreme = true`，
则在 `p` 之后追加任意笔列 `ext` 后，`segmentBreak cfg d before (f :: (pre ++ p :: ext))` 仍返回 `none`。 -/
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
    segmentBreak cfg d before (f :: (pre ++ p :: ext)) = none := by
  sorry

/-- 第 2 项一般不复活（全配置、两种情况）：在候选分界 `before | f` 上，若后侧前缀 `f :: (pre ++ [p])`
仍未确认，且 `p` 的终点沿原段方向 `d` 严格越过转折点 `f.start.pivot.extreme`，则其后追加任意笔列 `ext`，
`segmentBreak` 仍返回 `none`。 -/
theorem fm33_segmentBreak_no_revive (cfg : SegRuleConfig) (d : Dir)
    (before : List (Pen P)) (f : Pen P) (pre : List (Pen P)) (p : Pen P) (ext : List (Pen P))
    (hnone : segmentBreak cfg d before (f :: (pre ++ [p])) = none)
    (hadv : advances d f.start.pivot.extreme p.stop.pivot.extreme = true) :
    segmentBreak cfg d before (f :: (pre ++ p :: ext)) = none := by
  sorry

/-- 第 2 项无缺口并列正控（全配置）：在满足无缺口入口条件的三笔后侧 `f :: s :: t :: rest` 上，
若第二笔 `s` 终点恰好与转折点 `tip` 并列（不严格越过 `tip`）、第三笔 `t` 共端起于 `tip`、
不沿 `d` 越过 `tip` 且沿反方向 `d.flip` 严格突破原始首笔终点 `base`，
则全部四种配置上 `segmentBreak cfg d before (f :: s :: t :: rest) = some .noGap`。 -/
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
    segmentBreak cfg d before (f :: s :: t :: rest) = some .noGap := by
  sorry

/-! ## 第 3 项：离散价格格上第二种情况未决链长度有界，以及稠密序反例 -/

/-- 在有限离散价格格 `Fin (M + 1)` 上，任意无相邻包含且不含方向 `d` 分型的区间列（单峰区间列），
其长度不超过 `2 * M + 1`。 -/
theorem fm33_no_turn_inclusionFree_fin_len_le (M : Nat) (d : Dir) (bs : List (Bar (Fin (M + 1))))
    (hfree : fm33InclusionFreeBars bs) (hnoturn : fm33NoTurnInBars d bs) :
    bs.length ≤ 2 * M + 1 := by
  sorry

/-- 在有限离散价格格 `Fin (M + 1)`（`1 ≤ M`）上，若无相邻包含且不含方向 `d` 分型的区间列中每项均为严格正宽区间（`b.lo < b.hi`），
则其长度不超过 `2 * M - 1`。 -/
theorem fm33_no_turn_strict_bar_fin_len_le (M : Nat) (hM : 1 ≤ M) (d : Dir)
    (bs : List (Bar (Fin (M + 1))))
    (hfree : fm33InclusionFreeBars bs) (hnoturn : fm33NoTurnInBars d bs)
    (hstrict : ∀ b ∈ bs, b.lo < b.hi) :
    bs.length ≤ 2 * M - 1 := by
  sorry

/-- 在有限离散价格格 `Fin (M + 1)`（`1 ≤ M`）上，对任意满足双向几何的笔列 `ps`，
若第二特征标准栈 `fm33Case2SecondStack d ps` 不含方向 `d.flip` 分型，则该栈长度不超过 `2 * M - 1`。
本条只约束「第二特征列尚未成分型」这一种未决；第二种情况候选整体未决（例如第二列已成分型而首特征列始终未成转折）
在有限格上可任意长，见 `fm33_fin_case2_pending_secondStack_unbounded`。 -/
theorem fm33_case2_pending_secondStack_bounded_fin (M : Nat) (hM : 1 ≤ M) (d : Dir)
    (ps : List (Pen (Fin (M + 1))))
    (hgeom : ∀ p ∈ ps, p.dir = d → p.range.lo < p.range.hi)
    (hnoturn : fm33NoTurnInBars d.flip ((fm33Case2SecondStack d ps).map FeatureElem.range)) :
    (fm33Case2SecondStack d ps).length ≤ 2 * M - 1 := by
  sorry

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

/-- 稠密线性序 `ℚ` 上的第二种情况未决链无界反例：对任意满足 `1 ≤ N` 的自然数 `N`，
存在全部端点与区间严格落在有界闭区间 `[0, 1] ⊂ ℚ` 内的共端双向几何笔列 `before ++ after`，
其中 `before` 为三笔向上段，后侧 `after` 至少三笔且满足三笔共交、左邻推进与特征缺口（真正进入第二种情况观察器），
`after` 中无笔沿 `.up` 越过转折点（未撤回），全部四种配置上 `segmentBreak cfg .up before after = none`（未确认），
且第二特征标准栈长度恰为 `N`。 -/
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
      (fm33Case2SecondStack .up after).length = N := by
  sorry

/-! ## 第 4 项：两条可真可假命题的否证陈述 -/

/-- 第 4a 项否证（不同起点的划分不在有限个线段后重合）：
若价格类型存在三个严格递增的值，则对任意自然数 `K`，存在共端且满足双向几何的笔列 `pens` 及两个起笔方向相同的起点 `s₁` 与 `s₂`，
使 `segmentTrace .main pens s₁` 与 `segmentTrace .main pens s₂` 各自至少产生 `K` 条已确认线段，
且两者全部已确认线段的切点下标集合（`s.firstPen + 3 + s.more.length`）完全不相交。 -/
theorem fm33_different_starts_never_align (h3 : fm33HasThreeOrdered P) (K : Nat) :
    ∃ (pens : List (Pen P)) (s₁ s₂ : Nat),
      pens.IsChain penLinks ∧
      (∀ d', penGeometry d' pens) ∧
      (∃ p₁ p₂, pens[s₁]? = some p₁ ∧ pens[s₂]? = some p₂ ∧ p₁.dir = p₂.dir) ∧
      K ≤ ((segmentTrace .main pens s₁).filter fun s => s.endedBy.isSome).length ∧
      K ≤ ((segmentTrace .main pens s₂).filter fun s => s.endedBy.isSome).length ∧
      ∀ a ∈ (segmentTrace .main pens s₁).filter (fun s => s.endedBy.isSome),
        ∀ b ∈ (segmentTrace .main pens s₂).filter (fun s => s.endedBy.isSome),
          a.firstPen + 3 + a.more.length ≠ b.firstPen + 3 + b.more.length := by
  sorry

/-- 第 4b 项否证（端点标准化之后不恒为首尾相连折线）：
若价格类型存在严格递增的无穷序列，则对任意初始包含策略 `policy`、笔规则 `r` 与破平策略 `tie`，
存在原始 K 线列 `xs`，经 `klineNormalize policy xs` 与 `parsePens r _ tie` 后，
`segmentTrace .main` 输出中存在两条相邻且均已确认的线段 `s₁`、`s₂`，
二者真实端价相接（`s₁.toSeg.exit = s₂.toSeg.entry`），
而经 `standardizeSegment` 标准化后前段末值不等于后段初值（`(standardizeSegment s₁).2 ≠ (standardizeSegment s₂).1`）。 -/
theorem fm33_standardizeSegment_not_polyline (hinf : fm33HasInfiniteAsc P)
    (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) :
    ∃ (xs : List (Bar P)) (i : Nat) (s₁ s₂ : Segment P),
      let ss := segmentTrace .main (parsePens r (klineNormalize policy xs) tie) 0
      ss[i]? = some s₁ ∧ ss[i + 1]? = some s₂ ∧
      s₁.endedBy.isSome = true ∧ s₂.endedBy.isSome = true ∧
      s₁.toSeg.exit = s₂.toSeg.entry ∧
      (standardizeSegment s₁).2 ≠ (standardizeSegment s₂).1 := by
  sorry

/-! ## 第 5 项补齐：非主配置燃料无关确定性、破坏与后继线段充要关系、带前提三笔重叠引理 -/

/-- 第 5a 项补齐（非主配置燃料无关确定性）：对任意满足 `cfg ≠ .main` 的配置、任意笔列 `pens`、
任意起点 `start` 与任意满足 `fuel ≥ (pens.drop start).length` 的燃料，
`segmentTrace.walk cfg start (pens.drop start) fuel = segmentTrace cfg pens start`。 -/
theorem fm33_segmentTrace_nonmain_deterministic (cfg : SegRuleConfig) (hnm : cfg ≠ .main)
    (pens : List (Pen P)) (start : Nat) :
    ∀ fuel ≥ (pens.drop start).length,
      segmentTrace.walk cfg start (pens.drop start) fuel = segmentTrace cfg pens start := by
  sorry

/-- 第 5b 项（主配置线段破坏当且仅当被后继反向线段接续）：
在共端链与双向几何前提下，对 `ss := segmentTrace .main pens start` 中任意第 `j` 段 `s`，
`s` 被确认破坏（`s.endedBy.isSome = true`）当且仅当 `j + 1 < ss.length`（即 `ss` 中存在紧随其后的下一段 `s'`，
且由 `segmentTrace_main_wellformed` 该后继段方向与 `s` 相反、原笔切片首尾相接）。 -/
theorem fm33_segmentTrace_main_confirmed_iff_has_successor (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens)
    (j : Nat) (s : Segment P)
    (hs : (segmentTrace .main pens start)[j]? = some s) :
    s.endedBy.isSome = true ↔
      ∃ s' : Segment P,
        (segmentTrace .main pens start)[j + 1]? = some s' ∧
        s.firstPen + 3 + s.more.length = s'.firstPen ∧
        s.a.dir ≠ s'.a.dir := by
  sorry

/-- 第 5b 项（非主配置线段破坏当且仅当被后继反向线段接续）：
在共端链、双向几何与每笔严格正宽（`hpos`，排除零长笔；`parsePens` 的输出满足）前提下，对任意满足 `cfg ≠ .main` 的配置与 `ss := segmentTrace cfg pens start` 中任意第 `j` 段 `s`，
`s` 被确认破坏（`s.endedBy.isSome = true`）当且仅当 `ss` 中存在紧随其后的下一段 `s'`（原笔切片首尾相接且方向相反）。 -/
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
        s.a.dir ≠ s'.a.dir := by
  sorry

/-- 第 5c 项（笔层三笔重叠充要引理）：
对共端交替且满足双向几何的连续三笔 `a`、`b`、`c`，三笔区间有公共交（`overlapsList a.range [b.range, c.range]`）
当且仅当首末两笔区间重叠（`overlaps a.range c.range`），
等价于：向上起头时 `a.start.pivot.extreme ≤ c.stop.pivot.extreme`，向下起头时 `c.stop.pivot.extreme ≤ a.start.pivot.extreme`。 -/
theorem fm33_pen_triple_overlaps_iff (a b c : Pen P)
    (hab : penLinks a b) (hbc : penLinks b c)
    (hg : ∀ d', penGeometry d' [a, b, c]) :
    overlapsList a.range [b.range, c.range] ↔
      (if a.dir = .up then a.start.pivot.extreme ≤ c.stop.pivot.extreme
       else c.stop.pivot.extreme ≤ a.start.pivot.extreme) := by
  sorry

/-- 第 5c 项（「三笔必有重叠」带前提充分引理）：
对共端交替且满足双向几何的连续三笔 `a`、`b`、`c`，若第二笔终点不越过第一笔起点
（即向上起头时 `a.start.pivot.extreme ≤ b.stop.pivot.extreme`，向下起头时 `b.stop.pivot.extreme ≤ a.start.pivot.extreme`），
则三笔区间必有公共交 `overlapsList a.range [b.range, c.range]`。 -/
theorem fm33_pen_triple_overlaps_of_no_break_start (a b c : Pen P)
    (hab : penLinks a b) (hbc : penLinks b c)
    (hg : ∀ d', penGeometry d' [a, b, c])
    (hnb : if a.dir = .up then a.start.pivot.extreme ≤ b.stop.pivot.extreme
           else b.stop.pivot.extreme ≤ a.start.pivot.extreme) :
    overlapsList a.range [b.range, c.range] := by
  sorry

/-! ## 第 6 项：最高点不在端点的已确认线段 -/

/-- 第 6 项（最高点或最低点严格不在端点的已确认线段）：
若价格类型存在严格递增的无穷序列，则对任意初始包含策略 `policy`、笔规则 `r` 与破平策略 `tie`，
存在原始 K 线列 `xs`，经 `klineNormalize policy xs` 与 `parsePens r _ tie` 后，
`segmentTrace .main` 输出中同时存在已确认向上段 `sUp`（实际高点严格大于首尾两端点）
与已确认向下段 `sDn`（实际低点严格小于首尾两端点）。 -/
theorem fm33_exists_confirmed_segment_strict_internal_extreme (hinf : fm33HasInfiniteAsc P)
    (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) :
    ∃ (xs : List (Bar P)) (sUp sDn : Segment P),
      let ss := segmentTrace .main (parsePens r (klineNormalize policy xs) tie) 0
      sUp ∈ ss ∧ sUp.a.dir = .up ∧ sUp.endedBy.isSome = true ∧
      sUp.toSeg.entry < sUp.toSeg.range.hi ∧ sUp.toSeg.exit < sUp.toSeg.range.hi ∧
      sDn ∈ ss ∧ sDn.a.dir = .down ∧ sDn.endedBy.isSome = true ∧
      sDn.toSeg.range.lo < sDn.toSeg.entry ∧ sDn.toSeg.range.lo < sDn.toSeg.exit := by
  sorry

/-! ## 第 7 项：最小确认延迟读数（一般历史无界与子类有限延迟） -/

/-- 辅助桥陈述：在共端链与双向几何前提下，`fm33ConfirmedWithClock pens start` 去掉确认时钟下标后，
逐项等于 `(segmentTrace .main pens start).filter (fun s => s.endedBy.isSome)`。 -/
theorem fm33_confirmedWithClock_map_fst_eq (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens) :
    (fm33ConfirmedWithClock pens start).map Prod.fst =
      (segmentTrace .main pens start).filter fun s => s.endedBy.isSome := by
  sorry

/-- 笔列级有限延迟 0（合法笔链子类，主配置按累积确认时钟读已确认段）：
若笔列 `h` 满足共端链与双向几何，则对任意起点 `start` 与下标 `i < h.length`，
按累积确认笔全局下标 `i` 读取已确认段的 `fm33PenConfirmedAtClock start` 在前缀 `h.take (i + 1)` 与整列 `h` 上相等。 -/
theorem fm33_pen_confirmedAtClock_causal_zero (start : Nat) (h : History (Pen P)) (i : Nat)
    (ch : h.IsChain penLinks) (hg : ∀ d', penGeometry d' h) (hi : i < h.length) :
    fm33PenConfirmedAtClock start (h.take (i + 1)) i = fm33PenConfirmedAtClock start h i := by
  sorry

/-- 笔列级有限延迟 0（合法笔链子类，主配置按累积确认时钟统计已确认段数）：
若笔列 `h` 满足共端链与双向几何，则对任意起点 `start` 与下标 `i < h.length`，
`fm33PenConfirmedCountUpToClock start` 在前缀 `h.take (i + 1)` 与整列 `h` 上相等。 -/
theorem fm33_pen_confirmedCountUpToClock_causal_zero (start : Nat) (h : History (Pen P)) (i : Nat)
    (ch : h.IsChain penLinks) (hg : ∀ d', penGeometry d' h) (hi : i < h.length) :
    fm33PenConfirmedCountUpToClock start (h.take (i + 1)) i =
      fm33PenConfirmedCountUpToClock start h i := by
  sorry

/-- 合并 K 线级有限延迟 1（全相邻成笔子类，主配置按确认笔终点中心合并下标读已确认段）：
对任意笔规则 `r`、破平策略 `tie` 与起点 `start`，若合并 K 线历史 `h` 满足 `fm32AllAdjValid r h` 且 `i + 1 < h.length`，
则 `fm33MergedConfirmedAtClock r tie start` 在前缀 `h.take (i + 1 + 1)` 与整列 `h` 上相等。 -/
theorem fm33_merged_allAdj_confirmedAtClock_causal_one (r : PenRule) (tie : PenTiePolicy)
    (start : Nat) (h : History (MergedBar P)) (i : Nat)
    (hvalid : fm32AllAdjValid r h) (hi : i + 1 < h.length) :
    fm33MergedConfirmedAtClock r tie start (h.take (i + 1 + 1)) i =
      fm33MergedConfirmedAtClock r tie start h i := by
  sorry

/-- 合并 K 线级有限延迟 1（全相邻成笔子类，主配置按确认笔终点中心合并下标统计已确认段数）：
对任意笔规则 `r`、破平策略 `tie` 与起点 `start`，若 `h` 满足 `fm32AllAdjValid r h` 且 `i + 1 < h.length`，
则 `fm33MergedConfirmedCountUpToClock r tie start` 在前缀 `h.take (i + 1 + 1)` 与整列 `h` 上相等。 -/
theorem fm33_merged_allAdj_confirmedCountUpToClock_causal_one (r : PenRule) (tie : PenTiePolicy)
    (start : Nat) (h : History (MergedBar P)) (i : Nat)
    (hvalid : fm32AllAdjValid r h) (hi : i + 1 < h.length) :
    fm33MergedConfirmedCountUpToClock r tie start (h.take (i + 1 + 1)) i =
      fm33MergedConfirmedCountUpToClock r tie start h i := by
  sorry

/-- 原始 K 线级有限延迟 1（归并去末项全相邻成笔子类，主配置按确认笔终点右翼原始来源末端读已确认段）：
对任意 `policy`、`r`、`tie` 与 `start`，若原始 K 线历史 `h` 满足 `fm32RawSettledAllAdjValid policy r h` 且 `i + 1 < h.length`，
则 `fm33RawSettledConfirmedAtRightEnd policy r tie start` 在前缀 `h.take (i + 1 + 1)` 与整列 `h` 上相等。 -/
theorem fm33_raw_allAdj_settledConfirmedAtRightEnd_causal_one (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (start : Nat) (h : History (Bar P)) (i : Nat)
    (hvalid : fm32RawSettledAllAdjValid policy r h) (hi : i + 1 < h.length) :
    fm33RawSettledConfirmedAtRightEnd policy r tie start (h.take (i + 1 + 1)) i =
      fm33RawSettledConfirmedAtRightEnd policy r tie start h i := by
  sorry

/-- 原始 K 线级有限延迟 1（归并去末项全相邻成笔子类，主配置按确认笔终点右翼原始来源末端统计已确认段数）：
对任意 `policy`、`r`、`tie` 与 `start`，若 `h` 满足 `fm32RawSettledAllAdjValid policy r h` 且 `i + 1 < h.length`，
则 `fm33RawSettledConfirmedCountUpToRightEnd policy r tie start` 在前缀 `h.take (i + 1 + 1)` 与整列 `h` 上相等。 -/
theorem fm33_raw_allAdj_settledConfirmedCountUpToRightEnd_causal_one (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (start : Nat) (h : History (Bar P)) (i : Nat)
    (hvalid : fm32RawSettledAllAdjValid policy r h) (hi : i + 1 < h.length) :
    fm33RawSettledConfirmedCountUpToRightEnd policy r tie start (h.take (i + 1 + 1)) i =
      fm33RawSettledConfirmedCountUpToRightEnd policy r tie start h i := by
  sorry

/-- 合并 K 线级强形式延迟后撤销见证族：若价格类型存在严格递增的无穷序列，
则对任意笔规则 `r`、破平策略 `tie`、线段配置 `cfg` 与自然数 `k`，
存在无包含合并 K 线历史 `h`、合并下标 `i` 与满足 `k ≤ d` 且 `i + d < h.length` 的延迟 `d`，
使前缀 `h.take (i + d + 1)` 上已存在由 `segmentTrace cfg` 产出的已确认线段（在主配置下 `fm33MergedConfirmedAtClock r tie 0 _ i` 亦非空），
而整列 `h` 上 `parsePens r h tie = []` 且 `segmentTrace cfg (parsePens r h tie) 0 = []`。 -/
theorem fm33_merged_confirmed_seg_erased_after_delay (hinf : fm33HasInfiniteAsc P)
    (cfg : SegRuleConfig) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ∃ (h : History (MergedBar P)) (i d : Nat),
      IsInclusionFree h ∧ k ≤ d ∧ i + d < h.length ∧
      (fm33MergedConfirmedNth cfg r tie 0 (h.take (i + d + 1)) 0).isSome = true ∧
      (fm33MergedConfirmedAtClock r tie 0 (h.take (i + d + 1)) i ≠ []) ∧
      parsePens r h tie = [] ∧
      segmentTrace cfg (parsePens r h tie) 0 = [] := by
  sorry

/-- 原始 K 线级强形式延迟后撤销见证族：若价格类型存在严格递增的无穷序列，
则对任意初始包含策略 `policy`、笔规则 `r`、破平策略 `tie`、线段配置 `cfg` 与自然数 `k`，
存在原始 K 线历史 `h`、原始下标 `i` 与满足 `k ≤ d` 且 `i + d < h.length` 的延迟 `d`，
使前缀 `h.take (i + d + 1)` 上已存在由 `segmentTrace cfg` 产出的已确认线段（在主配置下 `fm33RawConfirmedAtClockEnd policy r tie 0 _ i` 亦非空），
而整列 `h` 上 `parsePens r (klineNormalize policy h) tie = []`、`segmentTrace cfg _ 0 = []`
且 `(segmentBase policy r 0 cfg).build h = ⟨⟨[], .nil⟩⟩`。 -/
theorem fm33_raw_confirmed_seg_erased_after_delay (hinf : fm33HasInfiniteAsc P)
    (cfg : SegRuleConfig) (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ∃ (h : History (Bar P)) (i d : Nat),
      k ≤ d ∧ i + d < h.length ∧
      (fm33RawConfirmedNth cfg policy r tie 0 (h.take (i + d + 1)) 0).isSome = true ∧
      (fm33RawConfirmedAtClockEnd policy r tie 0 (h.take (i + d + 1)) i ≠ []) ∧
      parsePens r (klineNormalize policy h) tie = [] ∧
      segmentTrace cfg (parsePens r (klineNormalize policy h) tie) 0 = [] ∧
      (segmentBase policy r 0 cfg).build h = ⟨⟨[], .nil⟩⟩ := by
  sorry

/-- 一般合并 K 线历史上，按确认笔终点中心下标读取已确认段的 `fm33MergedConfirmedAtClock r tie 0` 不满足任意延迟 `k` 的 `DelayedCausal`。 -/
theorem fm33_merged_confirmedAtClock_unbounded (hinf : fm33HasInfiniteAsc P)
    (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm33MergedConfirmedAtClock (P := P) r tie 0) k := by
  sorry

/-- 一般合并 K 线历史上，按确认笔终点中心下标统计已确认段数的 `fm33MergedConfirmedCountUpToClock r tie 0` 不满足任意延迟 `k` 的 `DelayedCausal`。 -/
theorem fm33_merged_confirmedCountUpToClock_unbounded (hinf : fm33HasInfiniteAsc P)
    (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm33MergedConfirmedCountUpToClock (P := P) r tie 0) k := by
  sorry

/-- 一般原始 K 线历史上，按确认笔终点中心原始来源末端读取已确认段的 `fm33RawConfirmedAtClockEnd policy r tie 0` 不满足任意延迟 `k` 的 `DelayedCausal`。 -/
theorem fm33_raw_confirmedAtClockEnd_unbounded (hinf : fm33HasInfiniteAsc P)
    (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm33RawConfirmedAtClockEnd (P := P) policy r tie 0) k := by
  sorry

/-- 一般原始 K 线历史上，按确认笔终点中心原始来源末端统计已确认段数的 `fm33RawConfirmedCountUpToClockEnd policy r tie 0` 不满足任意延迟 `k` 的 `DelayedCausal`。 -/
theorem fm33_raw_confirmedCountUpToClockEnd_unbounded (hinf : fm33HasInfiniteAsc P)
    (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm33RawConfirmedCountUpToClockEnd (P := P) policy r tie 0) k := by
  sorry

/-- 以段终点为轴的确认等待无界（强形式）：对任意 `k`，存在每笔严格正宽的合法笔链 `h`，
终点下标为 3 的已确认段在前缀 `h.take (3 + k + 1)` 上尚不存在，在整列上存在；笔列级不发生撤销，差别只来自确认等待。 -/
theorem fm33_pen_confirmedEndingAt_latency_unbounded (hinf : fm33HasInfiniteAsc P) (k : Nat) :
    ∃ h : History (Pen P),
      h.IsChain penLinks ∧ (∀ d', penGeometry d' h) ∧
      (∀ p ∈ h, p.range.lo < p.range.hi) ∧
      3 + k < h.length ∧
      fm33PenConfirmedEndingAt 0 (h.take (3 + k + 1)) 3 = [] ∧
      fm33PenConfirmedEndingAt 0 h 3 ≠ [] := by
  sorry

/-- 以段终点为轴读已确认段的 `fm33PenConfirmedEndingAt 0` 不满足任意延迟 `k` 的 `DelayedCausal`。 -/
theorem fm33_pen_confirmedEndingAt_unbounded (hinf : fm33HasInfiniteAsc P) (k : Nat) :
    ¬ DelayedCausal (fm33PenConfirmedEndingAt (P := P) 0) k := by
  sorry

end Chan.Proofs.SegmentBasics
