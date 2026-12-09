module

public import Chan.Defs.Base.Instance
public import Chan.Defs.Path.History
public import Chan.Proofs.PenBasics
public import Chan.Proofs.PenBridge
public import Chan.Proofs.SegLandMain
public import Chan.Proofs.SegLandPipeline
public import Mathlib.Data.Rat.Init

/-!
# M13 线段基础性质（FM-33，#2696）

本文件证明票 #2696 清单中的线段基础性质定理：
- 第 1 项补齐：任意合法 `Segment` 与 `segmentTrace` 输出的奇数笔计数；
- 第 2 项：先越过转折点的候选不复活，以及无缺口起价并列正控；
- 第 3 项：离散价格格 `Fin (M + 1)` 上无反分型标准特征栈有界、`Fin 8` 整体未决无界与稠密序 `ℚ` 反例族；
- 第 4 项：不同起点永不重合否证族与端点标准化不恒为折线否证；
- 第 5 项补齐：非主配置燃料无关确定性、破坏与后继线段充要关系、笔层三笔重叠引理；
- 第 6 项：最高点或最低点严格不在端点的已确认线段；
- 第 7 项：累积确认时钟与笔级延迟 0、全相邻成笔子类延迟 1、一般历史强形式延迟撤销与无界定理。
-/

namespace Chan.Proofs.SegmentBasics

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenBridge Chan.Proofs.PenBasics Chan.Proofs.SegLand

universe u
variable {P : Type u} [LinearOrder P]

@[expose] public section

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

end

/-! ## 第 1 项补齐：全配置无前提的每段笔数为奇数 -/

public section

/-- 任意合法 `Segment P` 包含的笔数为至少为 3 的奇数，且笔跨度闭区间长度亦为奇数。 -/
theorem fm33_segment_pen_count_odd (s : Segment P) :
    (s.a :: s.b :: s.c :: s.more).length % 2 = 1 ∧
    3 ≤ (s.a :: s.b :: s.c :: s.more).length ∧
    (s.penSpan.last + 1 - s.penSpan.first) % 2 = 1 := by
  have heven : s.more.length % 2 = 0 := s.evenTail
  simp only [List.length_cons, Segment.penSpan]
  omega

/-- 对任意线段规则配置 `cfg`、任意笔列 `pens` 与任意起点 `start`，
`segmentTrace cfg pens start` 输出的每一段均含至少 3 笔且笔数为奇数，无需笔表前提。 -/
theorem fm33_segmentTrace_pen_count_odd (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat) :
    ∀ s ∈ segmentTrace cfg pens start,
      (s.a :: s.b :: s.c :: s.more).length % 2 = 1 ∧
      3 ≤ (s.a :: s.b :: s.c :: s.more).length := by
  intro s _
  have h := fm33_segment_pen_count_odd s
  exact ⟨h.1, h.2.1⟩

end

/-! ## 第 2 项：先越过转折点的候选不复活，以及正控 -/

public section

/-- 非主观察器 `observeBreak` 在任意终结模式 `kind` 下，若首笔 `p` 的终点严格沿原段方向 `d` 越过转折点 `tip`，
则无论后续追加任意笔列 `ps`，均返回 `none`（候选撤回且不复活）。 -/
theorem fm33_observeBreak_no_revive_after_advance (d : Dir) (kind : SegTermKind) (tip base : P)
    (i : Nat) (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool)
    (p : Pen P) (ps : List (Pen P))
    (hadv : advances d tip p.stop.pivot.extreme = true) :
    observeBreak d kind tip base i sameSide second firstTurn secondTurn (p :: ps) = none := by
  simp [observeBreak, hadv]

/-- 主配置无缺口观察器 `observeBreakMain d .noGap` 在首笔 `p` 的终点严格沿原段方向 `d` 越过转折点 `tip` 时，
无论后续追加任意笔列 `ps`，均返回 `none`（候选撤回且不复活）。 -/
theorem fm33_observeBreakMain_noGap_no_revive_after_advance (d : Dir) (tip base : P)
    (i : Nat) (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool)
    (p : Pen P) (ps : List (Pen P))
    (hadv : advances d tip p.stop.pivot.extreme = true) :
    observeBreakMain d .noGap tip base i sameSide second firstTurn secondTurn (p :: ps) = none := by
  simp [observeBreakMain, hadv]

/-- 主配置有缺口观察器 `observeBreakMain d .secondFractal` 在单步内先更新两栈；
若截至该笔 `p` 仍未同时满足两列分型信号且 `p` 的终点严格沿原段方向 `d` 越过 `tip`，
则无论后续追加任意笔列 `ps`，均返回 `none`（候选撤回且不复活）。 -/
theorem fm33_observeBreakMain_secondFractal_no_revive_after_advance (d : Dir) (tip base : P)
    (i : Nat) (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool)
    (p : Pen P) (ps : List (Pen P))
    (hnot : observeBreakMain d .secondFractal tip base i sameSide second firstTurn secondTurn [p] = none)
    (hadv : advances d tip p.stop.pivot.extreme = true) :
    observeBreakMain d .secondFractal tip base i sameSide second firstTurn secondTurn (p :: ps) = none := by
  simpa [observeBreakMain, hadv] using hnot

end

private theorem ite_some_eq_none_imp {α : Type _} {b : Bool} {a : α} {x y : Option α}
    (h1 : (if b = true then some a else x) = none) (hxy : x = none → y = none) :
    (if b = true then some a else y) = none := by
  cases b
  · exact hxy (by simpa using h1)
  · simp at h1

private theorem observeBreak_noGap_append_none_of_advance (d : Dir) (tip base : P)
    (i : Nat) (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool)
    (pre : List (Pen P)) (p : Pen P) (ext : List (Pen P))
    (hpre : observeBreak d .noGap tip base i sameSide second firstTurn secondTurn pre = none)
    (hadv : advances d tip p.stop.pivot.extreme = true) :
    observeBreak d .noGap tip base i sameSide second firstTurn secondTurn (pre ++ p :: ext) = none := by
  induction pre generalizing i sameSide second firstTurn secondTurn with
  | nil =>
    exact fm33_observeBreak_no_revive_after_advance d .noGap tip base i sameSide second
      firstTurn secondTurn p ext hadv
  | cons q qs ih =>
    simp only [List.cons_append]
    unfold observeBreak at hpre ⊢
    dsimp only at hpre ⊢
    by_cases hq : advances d tip q.stop.pivot.extreme = true
    · rw [ite_eq_left hq]
    · rw [ite_eq_right hq] at hpre ⊢
      exact ite_some_eq_none_imp hpre fun hrec => ih (i + 1) _ _ _ _ hrec

private theorem observeBreakMain_noGap_append_none_of_advance (d : Dir) (tip base : P)
    (i : Nat) (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool)
    (pre : List (Pen P)) (p : Pen P) (ext : List (Pen P))
    (hpre : observeBreakMain d .noGap tip base i sameSide second firstTurn secondTurn pre = none)
    (hadv : advances d tip p.stop.pivot.extreme = true) :
    observeBreakMain d .noGap tip base i sameSide second firstTurn secondTurn (pre ++ p :: ext) = none := by
  induction pre generalizing i sameSide second firstTurn secondTurn with
  | nil =>
    exact fm33_observeBreakMain_noGap_no_revive_after_advance d tip base i sameSide second
      firstTurn secondTurn p ext hadv
  | cons q qs ih =>
    simp only [List.cons_append]
    unfold observeBreakMain at hpre ⊢
    dsimp only at hpre ⊢
    simp only [decide_true, Bool.true_and] at hpre ⊢
    by_cases hq : advances d tip q.stop.pivot.extreme = true
    · rw [ite_eq_left hq]
    · rw [ite_eq_right hq] at hpre ⊢
      exact ite_some_eq_none_imp hpre fun hrec => ih (i + 1) _ _ _ _ hrec

private theorem observeBreak_append_snoc_none_of_advance (d : Dir) (kind : SegTermKind) (tip base : P)
    (i : Nat) (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool)
    (pre : List (Pen P)) (p : Pen P) (ext : List (Pen P))
    (hnone : observeBreak d kind tip base i sameSide second firstTurn secondTurn (pre ++ [p]) = none)
    (hadv : advances d tip p.stop.pivot.extreme = true) :
    observeBreak d kind tip base i sameSide second firstTurn secondTurn (pre ++ p :: ext) = none := by
  induction pre generalizing i sameSide second firstTurn secondTurn with
  | nil =>
    exact fm33_observeBreak_no_revive_after_advance d kind tip base i sameSide second
      firstTurn secondTurn p ext hadv
  | cons q qs ih =>
    simp only [List.cons_append] at hnone ⊢
    unfold observeBreak at hnone ⊢
    dsimp only at hnone ⊢
    by_cases hq : advances d tip q.stop.pivot.extreme = true
    · rw [ite_eq_left hq]
    · rw [ite_eq_right hq] at hnone ⊢
      cases kind with
      | noGap =>
        dsimp only at hnone ⊢
        exact ite_some_eq_none_imp hnone fun hrec => ih (i + 1) _ _ _ _ hrec
      | secondFractal =>
        dsimp only at hnone ⊢
        exact ite_some_eq_none_imp hnone fun hrec => ih (i + 1) _ _ _ _ hrec

private theorem observeBreakMain_append_snoc_none_of_advance (d : Dir) (kind : SegTermKind) (tip base : P)
    (i : Nat) (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool)
    (pre : List (Pen P)) (p : Pen P) (ext : List (Pen P))
    (hnone : observeBreakMain d kind tip base i sameSide second firstTurn secondTurn (pre ++ [p]) = none)
    (hadv : advances d tip p.stop.pivot.extreme = true) :
    observeBreakMain d kind tip base i sameSide second firstTurn secondTurn (pre ++ p :: ext) = none := by
  induction pre generalizing i sameSide second firstTurn secondTurn with
  | nil =>
    cases kind with
    | noGap =>
      exact fm33_observeBreakMain_noGap_no_revive_after_advance d tip base i sameSide second
        firstTurn secondTurn p ext hadv
    | secondFractal =>
      exact fm33_observeBreakMain_secondFractal_no_revive_after_advance d tip base i sameSide second
        firstTurn secondTurn p ext hnone hadv
  | cons q qs ih =>
    simp only [List.cons_append] at hnone ⊢
    unfold observeBreakMain at hnone ⊢
    dsimp only at hnone ⊢
    by_cases hq : (decide (kind = .noGap) && advances d tip q.stop.pivot.extreme) = true
    · rw [ite_eq_left hq]
    · rw [ite_eq_right hq] at hnone ⊢
      cases kind with
      | noGap =>
        dsimp only at hnone ⊢
        exact ite_some_eq_none_imp hnone fun hrec => ih (i + 1) _ _ _ _ hrec
      | secondFractal =>
        dsimp only at hnone ⊢
        refine ite_some_eq_none_imp hnone fun hrec => ?_
        by_cases hq2 : advances d tip q.stop.pivot.extreme = true
        · rw [ite_eq_left hq2]
        · rw [ite_eq_right hq2] at hrec ⊢
          exact ih (i + 1) _ _ _ _ hrec

private theorem observeBreakMain_secondFractal_init_singleton_none (d : Dir) (tip base : P)
    (i : Nat) (m : FeatureElem P) (p : Pen P) :
    observeBreakMain d .secondFractal tip base i [m] [] false false [p] = none := by
  simp only [observeBreakMain, reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true,
    ite_false]
  have hcnt : (false || recentFeatureTurn d.flip
      (if p.dir = d then pushFeature d.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ [] else [])) = false := by
    by_cases hpd : p.dir = d <;> simp [hpd, pushFeature, recentFeatureTurn]
  simp only [hcnt, Bool.and_false, Bool.false_eq_true, ite_false]
  by_cases ha : advances d tip p.stop.pivot.extreme = true <;> simp [ha]

public section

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
  unfold segmentBreak
  rw [hlast]
  cases htail : pre ++ p :: ext with
  | nil => simp at htail
  | cons s r1 =>
    cases r1 with
    | nil => rfl
    | cons t r2 =>
      dsimp only
      by_cases hg1 : (decide (f.dir = d) || decide (s.dir ≠ d) || decide (t.dir = d) ||
          !decide (overlapsList f.range [s.range, t.range])) = true
      · rw [ite_eq_left hg1]
      · rw [ite_eq_right hg1]
        by_cases hg2 : (!advances d (if d = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
        · rw [ite_eq_left hg2]
        · rw [ite_eq_right hg2]
          simp only [ite_eq_right hnoGap]
          by_cases hmain : cfg = .main
          · rw [ite_eq_left hmain] at hpre ⊢
            rw [← htail]
            exact observeBreakMain_noGap_append_none_of_advance d f.start.pivot.extreme
              f.stop.pivot.extreme (before.length + 1)
              [⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩] [] false false pre p ext hpre hadv
          · rw [ite_eq_right hmain] at hpre ⊢
            by_cases hany : cfg.breakConfirm = .anyThreePens
            · simp only [hany, Bool.and_true, decide_true, ite_true]
              have hlen : pre.length ≤ 1 := hshort hmain hany
              cases pre with
              | nil =>
                simp only [List.nil_append, List.cons.injEq] at htail
                rcases htail with ⟨rfl, _⟩
                simp [hadv]
              | cons q qs =>
                cases qs with
                | nil =>
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at htail
                  rcases htail with ⟨rfl, rfl, _⟩
                  simp [hadv]
                | cons _ _ =>
                  simp at hlen
            · simp only [hany, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
              rw [← htail]
              exact observeBreak_noGap_append_none_of_advance d f.start.pivot.extreme
                f.stop.pivot.extreme (before.length + 1)
                [⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩] [] false false pre p ext hpre hadv

/-- 第 2 项一般不复活（全配置、两种情况）：在候选分界 `before | f` 上，若后侧前缀 `f :: (pre ++ [p])`
仍未确认，且 `p` 的终点沿原段方向 `d` 严格越过转折点 `f.start.pivot.extreme`，则其后追加任意笔列 `ext`，
`segmentBreak` 仍返回 `none`。 -/
theorem fm33_segmentBreak_no_revive (cfg : SegRuleConfig) (d : Dir)
    (before : List (Pen P)) (f : Pen P) (pre : List (Pen P)) (p : Pen P) (ext : List (Pen P))
    (hnone : segmentBreak cfg d before (f :: (pre ++ [p])) = none)
    (hadv : advances d f.start.pivot.extreme p.stop.pivot.extreme = true) :
    segmentBreak cfg d before (f :: (pre ++ p :: ext)) = none := by
  cases pre with
  | nil =>
    cases ext with
    | nil => simpa using hnone
    | cons t rest =>
      simp only [List.nil_append]
      unfold segmentBreak
      cases (stdFeatureSeq d (featureSeq d before)).getLast? with
      | none => rfl
      | some l =>
        dsimp only
        by_cases hg1 : (decide (f.dir = d) || decide (p.dir ≠ d) || decide (t.dir = d) ||
            !decide (overlapsList f.range [p.range, t.range])) = true
        · rw [ite_eq_left hg1]
        · rw [ite_eq_right hg1]
          by_cases hg2 : (!advances d (if d = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
          · rw [ite_eq_left hg2]
          · rw [ite_eq_right hg2]
            by_cases hmain : cfg = .main
            · rw [ite_eq_left hmain]
              by_cases hgap : hasFeatureGap l ⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩
              · rw [ite_eq_left hgap]
                exact fm33_observeBreakMain_secondFractal_no_revive_after_advance d
                  f.start.pivot.extreme f.stop.pivot.extreme (before.length + 1)
                  [⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩] [] false false p (t :: rest)
                  (observeBreakMain_secondFractal_init_singleton_none d f.start.pivot.extreme
                    f.stop.pivot.extreme (before.length + 1) _ p) hadv
              · rw [ite_eq_right hgap]
                exact fm33_observeBreakMain_noGap_no_revive_after_advance d
                  f.start.pivot.extreme f.stop.pivot.extreme (before.length + 1)
                  [⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩] [] false false p (t :: rest) hadv
            · rw [ite_eq_right hmain]
              set mode := if hasFeatureGap l ⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩
                then SegTermKind.secondFractal else SegTermKind.noGap
              by_cases hcond : (decide (mode = .noGap) && decide (cfg.breakConfirm = .anyThreePens)) = true
              · rw [ite_eq_left hcond]; simp [hadv]
              · rw [ite_eq_right hcond]
                exact fm33_observeBreak_no_revive_after_advance d mode
                  f.start.pivot.extreme f.stop.pivot.extreme (before.length + 1)
                  [⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩] [] false false p (t :: rest) hadv
  | cons s pre1 =>
    cases pre1 with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hnone ⊢
      unfold segmentBreak at hnone ⊢
      cases hlast : (stdFeatureSeq d (featureSeq d before)).getLast? with
      | none => rfl
      | some l =>
        rw [hlast] at hnone
        dsimp only at hnone ⊢
        by_cases hg1 : (decide (f.dir = d) || decide (s.dir ≠ d) || decide (p.dir = d) ||
            !decide (overlapsList f.range [s.range, p.range])) = true
        · rw [ite_eq_left hg1]
        · rw [ite_eq_right hg1] at hnone ⊢
          by_cases hg2 : (!advances d (if d = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
          · rw [ite_eq_left hg2]
          · rw [ite_eq_right hg2] at hnone ⊢
            set mode := if hasFeatureGap l ⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩
              then SegTermKind.secondFractal else SegTermKind.noGap
            by_cases hmain : cfg = .main
            · rw [ite_eq_left hmain] at hnone ⊢
              exact observeBreakMain_append_snoc_none_of_advance d mode f.start.pivot.extreme
                f.stop.pivot.extreme (before.length + 1)
                [⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩] [] false false [s] p ext hnone hadv
            · rw [ite_eq_right hmain] at hnone ⊢
              by_cases hcond : (decide (mode = .noGap) && decide (cfg.breakConfirm = .anyThreePens)) = true
              · rw [ite_eq_left hcond]; simp [hadv]
              · rw [ite_eq_right hcond] at hnone ⊢
                exact observeBreak_append_snoc_none_of_advance d mode f.start.pivot.extreme
                  f.stop.pivot.extreme (before.length + 1)
                  [⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩] [] false false [s] p ext hnone hadv
    | cons t pre2 =>
      simp only [List.cons_append] at hnone ⊢
      unfold segmentBreak at hnone ⊢
      cases hlast : (stdFeatureSeq d (featureSeq d before)).getLast? with
      | none => rfl
      | some l =>
        rw [hlast] at hnone
        dsimp only at hnone ⊢
        by_cases hg1 : (decide (f.dir = d) || decide (s.dir ≠ d) || decide (t.dir = d) ||
            !decide (overlapsList f.range [s.range, t.range])) = true
        · rw [ite_eq_left hg1]
        · rw [ite_eq_right hg1] at hnone ⊢
          by_cases hg2 : (!advances d (if d = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
          · rw [ite_eq_left hg2]
          · rw [ite_eq_right hg2] at hnone ⊢
            set mode := if hasFeatureGap l ⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩
              then SegTermKind.secondFractal else SegTermKind.noGap
            by_cases hmain : cfg = .main
            · rw [ite_eq_left hmain] at hnone ⊢
              have h1 := observeBreakMain_append_snoc_none_of_advance d mode f.start.pivot.extreme
                f.stop.pivot.extreme (before.length + 1)
                [⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩] [] false false
                (s :: t :: pre2) p ext hnone hadv
              simpa only [List.cons_append] using h1
            · rw [ite_eq_right hmain] at hnone ⊢
              by_cases hcond : (decide (mode = .noGap) && decide (cfg.breakConfirm = .anyThreePens)) = true
              · rw [ite_eq_left hcond] at hnone ⊢
                exact hnone
              · rw [ite_eq_right hcond] at hnone ⊢
                have h1 := observeBreak_append_snoc_none_of_advance d mode f.start.pivot.extreme
                  f.stop.pivot.extreme (before.length + 1)
                  [⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩] [] false false
                  (s :: t :: pre2) p ext hnone hadv
                simpa only [List.cons_append] using h1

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
  have hsnotadv : advances d f.start.pivot.extreme s.stop.pivot.extreme = false := by
    rw [hstie]
    cases d <;> simp [advances]
  unfold segmentBreak
  rw [hlast]
  simp only [hfdir, hsdir, htdir, hov, hleft, hnoGap, decide_false, decide_true, Bool.false_or,
    Bool.not_true, Bool.false_eq_true, ite_false]
  by_cases hmain : cfg = .main
  · simp only [hmain, ite_true]
    simp [observeBreakMain, hsnotadv, hsdir, htnotadv, htdir, htstart, htbreak]
  · simp only [hmain, ite_false]
    by_cases hany : cfg.breakConfirm = .anyThreePens
    · simp [hany, hsnotadv, htnotadv]
    · simp [hany, observeBreak, hsnotadv, hsdir, htnotadv, htdir, htstart, htbreak]

end

/-! ## 第 5 项补齐：非主配置燃料无关确定性、带前提三笔重叠引理 -/

private theorem walk_nonmain_fuel_eq (cfg : SegRuleConfig) :
    ∀ (n : Nat) (rest : List (Pen P)), rest.length = n →
      ∀ (i fuel₁ fuel₂ : Nat),
        rest.length ≤ fuel₁ → rest.length ≤ fuel₂ →
        segmentTrace.walk cfg i rest fuel₁ = segmentTrace.walk cfg i rest fuel₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro rest hlen i fuel₁ fuel₂ hf₁ hf₂
    cases rest with
    | nil =>
      cases fuel₁ <;> cases fuel₂ <;> simp [segmentTrace.walk, nextSegment]
    | cons p ps =>
      cases fuel₁ with
      | zero => simp at hf₁
      | succ f₁ =>
        cases fuel₂ with
        | zero => simp at hf₂
        | succ f₂ =>
          unfold segmentTrace.walk
          cases hns : nextSegment cfg i (p :: ps) with
          | none => rfl
          | some s =>
            dsimp only
            split
            · congr 1
              have hdrop_lt : ((p :: ps).drop (3 + s.more.length)).length < n := by
                simp only [List.length_drop, List.length_cons] at hlen ⊢
                omega
              have hf₁' : ((p :: ps).drop (3 + s.more.length)).length ≤ f₁ := by
                simp only [List.length_drop, List.length_cons] at hf₁ ⊢
                omega
              have hf₂' : ((p :: ps).drop (3 + s.more.length)).length ≤ f₂ := by
                simp only [List.length_drop, List.length_cons] at hf₂ ⊢
                omega
              exact ih _ hdrop_lt _ rfl _ _ _ hf₁' hf₂'
            · rfl

public section

/-- 第 5a 项补齐（非主配置燃料无关确定性）：对任意满足 `cfg ≠ .main` 的配置、任意笔列 `pens`、
任意起点 `start` 与任意满足 `fuel ≥ (pens.drop start).length` 的燃料，
`segmentTrace.walk cfg start (pens.drop start) fuel = segmentTrace cfg pens start`。 -/
theorem fm33_segmentTrace_nonmain_deterministic (cfg : SegRuleConfig) (hnm : cfg ≠ .main)
    (pens : List (Pen P)) (start : Nat) :
    ∀ fuel ≥ (pens.drop start).length,
      segmentTrace.walk cfg start (pens.drop start) fuel = segmentTrace cfg pens start := by
  intro fuel hfuel
  unfold segmentTrace
  simp only [hnm, ite_false]
  exact walk_nonmain_fuel_eq cfg (pens.drop start).length (pens.drop start) rfl start
    fuel (pens.drop start).length hfuel (Nat.le_refl _)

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
  have hab_dir : a.dir ≠ b.dir := pen_dir_ne_of_link hab
  have hbc_dir : b.dir ≠ c.dir := pen_dir_ne_of_link hbc
  have hac_dir : a.dir = c.dir := by
    cases ha : a.dir <;> cases hb : b.dir <;> cases hc : c.dir <;> simp_all
  have hab_pt : a.stop.pivot.extreme = b.start.pivot.extreme := congrArg LocalFractal.extreme hab
  have hbc_pt : b.stop.pivot.extreme = c.start.pivot.extreme := congrArg LocalFractal.extreme hbc
  cases ha : a.dir
  · have hb : b.dir = .down := by cases hb' : b.dir <;> simp_all
    have hc : c.dir = .up := hac_dir.symm.trans ha
    have hfa := hg .down a (by simp) (by simp [ha])
    have hfb := hg .up b (by simp) (by simp [hb])
    have hfc := hg .down c (by simp) (by simp [hc])
    simp only [penFits, penNear, penFar, reduceCtorEq, ite_false, ite_true] at hfa hfb hfc
    have ha_ord := a.range.ordered
    have hb_ord := b.range.ordered
    have hc_ord := c.range.ordered
    simp only [overlapsList, List.foldl_cons, List.foldl_nil, ite_true]
    constructor
    · intro hov
      have h1 : a.range.lo ≤ c.range.hi :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans hov (min_le_right _ _))
      rwa [hfa.1, hfc.2] at h1
    · intro hle
      rw [← hfa.1, ← hfc.2] at hle
      have h1 : a.range.hi = b.range.hi := by rw [hfa.2, hfb.1, hab_pt]
      have h2 : b.range.lo = c.range.lo := by rw [hfb.2, hfc.1, hbc_pt]
      grind
  · have hb : b.dir = .up := by cases hb' : b.dir <;> simp_all
    have hc : c.dir = .down := hac_dir.symm.trans ha
    have hfa := hg .up a (by simp) (by simp [ha])
    have hfb := hg .down b (by simp) (by simp [hb])
    have hfc := hg .up c (by simp) (by simp [hc])
    simp only [penFits, penNear, penFar, reduceCtorEq, ite_false, ite_true] at hfa hfb hfc
    have ha_ord := a.range.ordered
    have hb_ord := b.range.ordered
    have hc_ord := c.range.ordered
    simp only [overlapsList, List.foldl_cons, List.foldl_nil, reduceCtorEq, ite_false]
    constructor
    · intro hov
      have h1 : c.range.lo ≤ a.range.hi :=
        le_trans (le_max_right _ _) (le_trans hov (le_trans (min_le_left _ _) (min_le_left _ _)))
      rwa [hfc.2, hfa.1] at h1
    · intro hle
      rw [← hfc.2, ← hfa.1] at hle
      have h1 : a.range.lo = b.range.lo := by rw [hfa.2, hfb.1, hab_pt]
      have h2 : b.range.hi = c.range.hi := by rw [hfb.2, hfc.1, hbc_pt]
      grind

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
  rw [fm33_pen_triple_overlaps_iff a b c hab hbc hg]
  have hab_dir : a.dir ≠ b.dir := pen_dir_ne_of_link hab
  have hbc_dir : b.dir ≠ c.dir := pen_dir_ne_of_link hbc
  have hac_dir : a.dir = c.dir := by
    cases ha : a.dir <;> cases hb : b.dir <;> cases hc : c.dir <;> simp_all
  have hbc_pt : b.stop.pivot.extreme = c.start.pivot.extreme := congrArg LocalFractal.extreme hbc
  cases ha : a.dir
  · have hc : c.dir = .up := hac_dir.symm.trans ha
    have hfc := hg .down c (by simp) (by simp [hc])
    simp only [penFits, penNear, penFar, reduceCtorEq, ite_false] at hfc
    simp only [ha, ite_true] at hnb ⊢
    have hord : c.start.pivot.extreme ≤ c.stop.pivot.extreme := by
      rw [← hfc.1, ← hfc.2]; exact c.range.ordered
    exact le_trans hnb (hbc_pt ▸ hord)
  · have hc : c.dir = .down := hac_dir.symm.trans ha
    have hfc := hg .up c (by simp) (by simp [hc])
    simp only [penFits, penNear, penFar, ite_true] at hfc
    simp only [ha, reduceCtorEq, ite_false] at hnb ⊢
    have hord : c.stop.pivot.extreme ≤ c.start.pivot.extreme := by
      rw [← hfc.1, ← hfc.2]; exact c.range.ordered
    exact le_trans (hbc_pt ▸ hord) hnb

end

end Chan.Proofs.SegmentBasics
