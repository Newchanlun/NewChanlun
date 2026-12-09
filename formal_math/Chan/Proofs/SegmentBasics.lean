module

public import Chan.Defs.Base.Instance
public import Chan.Defs.Path.History
public import Chan.Proofs.PenBasics
public import Chan.Proofs.PenBridge
public import Chan.Proofs.SegLandMain
public import Chan.Proofs.SegLandPipeline
public import Mathlib.Data.Rat.Init
import Chan.Proofs.FractalBasics
import Chan.Proofs.KlineBasics
import Chan.Proofs.PenInvariantsBase
import Chan.Proofs.PenInvariantsDecomp
import Chan.Proofs.PenInvariantsUniqueness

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

/-! ## 第 3 项：离散价格格上第二种情况未决链长度有界 -/

private theorem strictUp_or_strictDown_of_not_inclusion {a b : Bar P} (h : ¬ hasInclusion a b) :
    a.strictUp b ∨ a.strictDown b := by
  simp only [hasInclusion, Bar.contains, not_or, not_and_or, not_le] at h
  have ha := a.ordered
  have hb := b.ordered
  grind

private theorem noTurn_tail {d : Dir} {a : Bar P} {bs : List (Bar P)}
    (h : fm33NoTurnInBars d (a :: bs)) : fm33NoTurnInBars d bs := by
  intro i hi
  have h1 := h (i + 1) (by simp; omega)
  simpa using h1

private theorem inclusionFree_tail {a : Bar P} {bs : List (Bar P)}
    (h : fm33InclusionFreeBars (a :: bs)) : fm33InclusionFreeBars bs := by
  cases bs with
  | nil => exact .nil
  | cons b cs => exact (List.isChain_cons_cons.mp h).2

private theorem strictUp_chain_of_head_strictUp_noTop {a b : Bar P} {rest : List (Bar P)}
    (hfree : fm33InclusionFreeBars (a :: b :: rest))
    (hnoturn : fm33NoTurnInBars .up (a :: b :: rest))
    (hab : a.strictUp b) :
    (a :: b :: rest).IsChain Bar.strictUp := by
  induction rest generalizing a b with
  | nil => exact List.isChain_cons_cons.mpr ⟨hab, List.isChain_singleton b⟩
  | cons c cs ih =>
    have hbc_ni : ¬ hasInclusion b c := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hfree).2).1
    have hbc : b.strictUp c := by
      rcases strictUp_or_strictDown_of_not_inclusion hbc_ni with hup | hdn
      · exact hup
      · exfalso
        have h0 := hnoturn 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, ite_true] at h0
        have hnot_up : ¬ b.strictUp c := by
          simp only [Bar.strictUp, Bar.strictDown] at hdn ⊢
          grind
        have hcls : classifyTriple a b c = some .top := by
          unfold classifyTriple
          rw [ite_eq_left hab, ite_eq_right hnot_up, ite_eq_left hdn]
        exact h0 hcls
    exact List.isChain_cons_cons.mpr
      ⟨hab, ih (inclusionFree_tail hfree) (noTurn_tail hnoturn) hbc⟩

private theorem strictDown_chain_of_head_strictDown_noBottom {a b : Bar P} {rest : List (Bar P)}
    (hfree : fm33InclusionFreeBars (a :: b :: rest))
    (hnoturn : fm33NoTurnInBars .down (a :: b :: rest))
    (hab : a.strictDown b) :
    (a :: b :: rest).IsChain Bar.strictDown := by
  induction rest generalizing a b with
  | nil => exact List.isChain_cons_cons.mpr ⟨hab, List.isChain_singleton b⟩
  | cons c cs ih =>
    have hbc_ni : ¬ hasInclusion b c := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hfree).2).1
    have hbc : b.strictDown c := by
      rcases strictUp_or_strictDown_of_not_inclusion hbc_ni with hup | hdn
      · exfalso
        have h0 := hnoturn 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, reduceCtorEq, ite_false] at h0
        have hnot_up : ¬ a.strictUp b := by
          simp only [Bar.strictUp, Bar.strictDown] at hab ⊢
          grind
        have hnot_dn : ¬ b.strictDown c := by
          simp only [Bar.strictUp, Bar.strictDown] at hup ⊢
          grind
        have hcls : classifyTriple a b c = some .bottom := by
          unfold classifyTriple
          rw [ite_eq_right hnot_up, ite_eq_left hab, ite_eq_right hnot_dn, ite_eq_left hup]
        exact h0 hcls
      · exact hdn
    exact List.isChain_cons_cons.mpr
      ⟨hab, ih (inclusionFree_tail hfree) (noTurn_tail hnoturn) hbc⟩

private theorem strictUp_fin_len_le (M : Nat) (bs : List (Bar (Fin (M + 1))))
    (hch : bs.IsChain Bar.strictUp) :
    ∀ b ∈ bs.head?, bs.length ≤ M + 1 - b.lo.val := by
  induction bs with
  | nil => simp
  | cons a rest ih =>
    intro b hb
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    cases rest with
    | nil =>
      have hlt : a.lo.val < M + 1 := a.lo.isLt
      simp only [List.length_singleton]
      omega
    | cons c cs =>
      obtain ⟨hac, htail⟩ := List.isChain_cons_cons.mp hch
      have hrec := ih htail c (by simp)
      have hlo : a.lo.val < c.lo.val := hac.1
      have hlt : c.lo.val < M + 1 := c.lo.isLt
      simp only [List.length_cons] at hrec ⊢
      omega

private theorem strictUp_fin_strict_len_le (M : Nat) (bs : List (Bar (Fin (M + 1))))
    (hch : bs.IsChain Bar.strictUp) (hstrict : ∀ b ∈ bs, b.lo < b.hi) :
    ∀ b ∈ bs.head?, bs.length ≤ M - b.lo.val := by
  induction bs with
  | nil => simp
  | cons a rest ih =>
    intro b hb
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    have ha_lt : a.lo.val < a.hi.val := hstrict a (by simp)
    have ha_hi : a.hi.val < M + 1 := a.hi.isLt
    cases rest with
    | nil =>
      simp only [List.length_singleton]
      omega
    | cons c cs =>
      obtain ⟨hac, htail⟩ := List.isChain_cons_cons.mp hch
      have hrec := ih htail (fun x hx => hstrict x (List.mem_cons_of_mem _ hx)) c (by simp)
      have hlo : a.lo.val < c.lo.val := hac.1
      have hc_lt : c.lo.val < c.hi.val := hstrict c (by simp)
      have hc_hi : c.hi.val < M + 1 := c.hi.isLt
      simp only [List.length_cons] at hrec ⊢
      omega

private theorem strictDown_fin_len_le (M : Nat) (bs : List (Bar (Fin (M + 1))))
    (hch : bs.IsChain Bar.strictDown) :
    ∀ b ∈ bs.head?, bs.length ≤ b.lo.val + 1 := by
  induction bs with
  | nil => simp
  | cons a rest ih =>
    intro b hb
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    cases rest with
    | nil => simp
    | cons c cs =>
      obtain ⟨hac, htail⟩ := List.isChain_cons_cons.mp hch
      have hrec := ih htail c (by simp)
      have hlo : c.lo.val < a.lo.val := hac.1
      simp only [List.length_cons] at hrec ⊢
      omega

private theorem noTop_fin_len_pot (M : Nat) (bs : List (Bar (Fin (M + 1))))
    (hfree : fm33InclusionFreeBars bs) (hnoturn : fm33NoTurnInBars .up bs) :
    ∀ b ∈ bs.head?, bs.length ≤ b.lo.val + M + 1 := by
  induction bs with
  | nil => simp
  | cons a rest ih =>
    intro b hb
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    cases rest with
    | nil => simp
    | cons c cs =>
      have hac_ni : ¬ hasInclusion a c := (List.isChain_cons_cons.mp hfree).1
      rcases strictUp_or_strictDown_of_not_inclusion hac_ni with hup | hdn
      · have hch := strictUp_chain_of_head_strictUp_noTop hfree hnoturn hup
        have hlen := strictUp_fin_len_le M (a :: c :: cs) hch a (by simp)
        omega
      · have hrec := ih (inclusionFree_tail hfree) (noTurn_tail hnoturn) c (by simp)
        have hlo : c.lo.val < a.lo.val := hdn.1
        simp only [List.length_cons] at hrec ⊢
        omega

private theorem noBottom_fin_len_pot (M : Nat) (bs : List (Bar (Fin (M + 1))))
    (hfree : fm33InclusionFreeBars bs) (hnoturn : fm33NoTurnInBars .down bs) :
    ∀ b ∈ bs.head?, bs.length ≤ (M - b.lo.val) + M + 1 := by
  induction bs with
  | nil => simp
  | cons a rest ih =>
    intro b hb
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    have ha_lt : a.lo.val < M + 1 := a.lo.isLt
    cases rest with
    | nil => simp
    | cons c cs =>
      have hac_ni : ¬ hasInclusion a c := (List.isChain_cons_cons.mp hfree).1
      rcases strictUp_or_strictDown_of_not_inclusion hac_ni with hup | hdn
      · have hrec := ih (inclusionFree_tail hfree) (noTurn_tail hnoturn) c (by simp)
        have hlo : a.lo.val < c.lo.val := hup.1
        have hc_lt : c.lo.val < M + 1 := c.lo.isLt
        simp only [List.length_cons] at hrec ⊢
        omega
      · have hch := strictDown_chain_of_head_strictDown_noBottom hfree hnoturn hdn
        have hlen := strictDown_fin_len_le M (a :: c :: cs) hch a (by simp)
        omega

private theorem noTop_fin_strict_len_pot (M : Nat) (bs : List (Bar (Fin (M + 1))))
    (hfree : fm33InclusionFreeBars bs) (hnoturn : fm33NoTurnInBars .up bs)
    (hstrict : ∀ b ∈ bs, b.lo < b.hi) :
    ∀ b ∈ bs.head?, bs.length ≤ b.lo.val + M := by
  induction bs with
  | nil => simp
  | cons a rest ih =>
    intro b hb
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    have ha_lt : a.lo.val < a.hi.val := hstrict a (by simp)
    have ha_hi : a.hi.val < M + 1 := a.hi.isLt
    cases rest with
    | nil =>
      simp only [List.length_singleton]
      omega
    | cons c cs =>
      have hac_ni : ¬ hasInclusion a c := (List.isChain_cons_cons.mp hfree).1
      rcases strictUp_or_strictDown_of_not_inclusion hac_ni with hup | hdn
      · have hch := strictUp_chain_of_head_strictUp_noTop hfree hnoturn hup
        have hlen := strictUp_fin_strict_len_le M (a :: c :: cs) hch hstrict a (by simp)
        omega
      · have hrec := ih (inclusionFree_tail hfree) (noTurn_tail hnoturn)
          (fun x hx => hstrict x (List.mem_cons_of_mem _ hx)) c (by simp)
        have hlo : c.lo.val < a.lo.val := hdn.1
        simp only [List.length_cons] at hrec ⊢
        omega

private theorem noBottom_fin_strict_len_pot (M : Nat) (bs : List (Bar (Fin (M + 1))))
    (hfree : fm33InclusionFreeBars bs) (hnoturn : fm33NoTurnInBars .down bs)
    (hstrict : ∀ b ∈ bs, b.lo < b.hi) :
    ∀ b ∈ bs.head?, bs.length ≤ (M - 1 - b.lo.val) + M := by
  induction bs with
  | nil => simp
  | cons a rest ih =>
    intro b hb
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    have ha_lt : a.lo.val < a.hi.val := hstrict a (by simp)
    have ha_hi : a.hi.val < M + 1 := a.hi.isLt
    cases rest with
    | nil =>
      simp only [List.length_singleton]
      omega
    | cons c cs =>
      have hac_ni : ¬ hasInclusion a c := (List.isChain_cons_cons.mp hfree).1
      rcases strictUp_or_strictDown_of_not_inclusion hac_ni with hup | hdn
      · have hrec := ih (inclusionFree_tail hfree) (noTurn_tail hnoturn)
          (fun x hx => hstrict x (List.mem_cons_of_mem _ hx)) c (by simp)
        have hlo : a.lo.val < c.lo.val := hup.1
        have hc_lt : c.lo.val < c.hi.val := hstrict c (by simp)
        have hc_hi : c.hi.val < M + 1 := c.hi.isLt
        simp only [List.length_cons] at hrec ⊢
        omega
      · have hch := strictDown_chain_of_head_strictDown_noBottom hfree hnoturn hdn
        have hlen := strictDown_fin_len_le M (a :: c :: cs) hch a (by simp)
        omega

private theorem hasInclusion_symm {a b : Bar P} (h : hasInclusion a b) : hasInclusion b a := by
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

private theorem pushFeature_inclusionFree (d : Dir) (e : FeatureElem P) (st : List (FeatureElem P))
    (hst : fm33InclusionFreeBars (st.map FeatureElem.range)) :
    fm33InclusionFreeBars ((pushFeature d e st).map FeatureElem.range) := by
  induction st generalizing e with
  | nil => simp [pushFeature, fm33InclusionFreeBars]
  | cons a rest ih =>
    simp only [pushFeature]
    by_cases hinc : hasInclusion a.range e.range
    · rw [ite_eq_left hinc]
      exact ih _ (inclusionFree_tail (by simpa [fm33InclusionFreeBars] using hst))
    · rw [ite_eq_right hinc]
      simp only [fm33InclusionFreeBars, List.map_cons] at hst ⊢
      exact List.isChain_cons_cons.mpr ⟨fun h => hinc (hasInclusion_symm h), hst⟩

private theorem pushFeature_strict (d : Dir) (e : FeatureElem P) (st : List (FeatureElem P))
    (he : e.range.lo < e.range.hi) (hst : ∀ x ∈ st, x.range.lo < x.range.hi) :
    ∀ x ∈ pushFeature d e st, x.range.lo < x.range.hi := by
  induction st generalizing e with
  | nil =>
    intro x hx
    simp only [pushFeature, List.mem_singleton] at hx
    subst hx
    exact he
  | cons a rest ih =>
    simp only [pushFeature]
    by_cases hinc : hasInclusion a.range e.range
    · rw [ite_eq_left hinc]
      have ha : a.range.lo < a.range.hi := hst a (by simp)
      have hm : (mergePair d ⟨a.range, a.penSpan, a.penSpan.first, a.penSpan.first⟩
          ⟨e.range, e.penSpan, e.penSpan.first, e.penSpan.first⟩).range.lo <
          (mergePair d ⟨a.range, a.penSpan, a.penSpan.first, a.penSpan.first⟩
          ⟨e.range, e.penSpan, e.penSpan.first, e.penSpan.first⟩).range.hi := by
        cases d <;> simp only [mergePair] <;> grind
      exact ih _ hm (fun x hx => hst x (List.mem_cons_of_mem _ hx))
    · rw [ite_eq_right hinc]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact he
      · exact hst x hmem

private theorem isChain_reverse_of_symm {α : Type _} {R : α → α → Prop}
    (hsym : ∀ x y, R x y → R y x) {l : List α} (h : l.IsChain R) : l.reverse.IsChain R := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  simp only [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have hj : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by omega
  have hstep := h (l.length - 1 - (i + 1)) (by omega)
  simp only [hj] at hstep
  exact hsym _ _ hstep

public section

/-- 在有限离散价格格 `Fin (M + 1)` 上，任意无相邻包含且不含方向 `d` 分型的区间列（单峰区间列），
其长度不超过 `2 * M + 1`。 -/
theorem fm33_no_turn_inclusionFree_fin_len_le (M : Nat) (d : Dir) (bs : List (Bar (Fin (M + 1))))
    (hfree : fm33InclusionFreeBars bs) (hnoturn : fm33NoTurnInBars d bs) :
    bs.length ≤ 2 * M + 1 := by
  cases bs with
  | nil => simp
  | cons a rest =>
    have ha : a.lo.val < M + 1 := a.lo.isLt
    cases d with
    | up =>
      have h := noTop_fin_len_pot M (a :: rest) hfree hnoturn a (by simp)
      omega
    | down =>
      have h := noBottom_fin_len_pot M (a :: rest) hfree hnoturn a (by simp)
      omega

/-- 在有限离散价格格 `Fin (M + 1)`（`1 ≤ M`）上，若无相邻包含且不含方向 `d` 分型的区间列中每项均为严格正宽区间（`b.lo < b.hi`），
则其长度不超过 `2 * M - 1`。 -/
theorem fm33_no_turn_strict_bar_fin_len_le (M : Nat) (hM : 1 ≤ M) (d : Dir)
    (bs : List (Bar (Fin (M + 1))))
    (hfree : fm33InclusionFreeBars bs) (hnoturn : fm33NoTurnInBars d bs)
    (hstrict : ∀ b ∈ bs, b.lo < b.hi) :
    bs.length ≤ 2 * M - 1 := by
  cases bs with
  | nil => simp
  | cons a rest =>
    have ha_lt : a.lo.val < a.hi.val := hstrict a (by simp)
    have ha_hi : a.hi.val < M + 1 := a.hi.isLt
    cases d with
    | up =>
      have h := noTop_fin_strict_len_pot M (a :: rest) hfree hnoturn hstrict a (by simp)
      omega
    | down =>
      have h := noBottom_fin_strict_len_pot M (a :: rest) hfree hnoturn hstrict a (by simp)
      omega

/-- 在有限离散价格格 `Fin (M + 1)`（`1 ≤ M`）上，对任意满足双向几何的笔列 `ps`，
若第二特征标准栈 `fm33Case2SecondStack d ps` 不含方向 `d.flip` 分型，则该栈长度不超过 `2 * M - 1`。
本条只约束「第二特征列尚未成分型」这一种未决；第二种情况候选整体未决（例如第二列已成分型而首特征列始终未成转折）
在有限格上可任意长，见 `fm33_fin_case2_pending_secondStack_unbounded`。 -/
theorem fm33_case2_pending_secondStack_bounded_fin (M : Nat) (hM : 1 ≤ M) (d : Dir)
    (ps : List (Pen (Fin (M + 1))))
    (hgeom : ∀ p ∈ ps, p.dir = d → p.range.lo < p.range.hi)
    (hnoturn : fm33NoTurnInBars d.flip ((fm33Case2SecondStack d ps).map FeatureElem.range)) :
    (fm33Case2SecondStack d ps).length ≤ 2 * M - 1 := by
  have hfold : ∀ (qs : List (Pen (Fin (M + 1)))) (st : List (FeatureElem (Fin (M + 1)))),
      (∀ p ∈ qs, p.dir = d → p.range.lo < p.range.hi) →
      fm33InclusionFreeBars (st.map FeatureElem.range) →
      (∀ x ∈ st, x.range.lo < x.range.hi) →
      let res := qs.foldl (fun (st : List (FeatureElem (Fin (M + 1)))) (p : Pen (Fin (M + 1))) =>
        if p.dir = d then pushFeature d.flip ⟨p.range, ⟨0, 0, Nat.le_refl _⟩⟩ st else st) st
      fm33InclusionFreeBars (res.map FeatureElem.range) ∧ (∀ x ∈ res, x.range.lo < x.range.hi) := by
    intro qs
    induction qs with
    | nil =>
      intro st _ h1 h2
      exact ⟨h1, h2⟩
    | cons p qs ih =>
      intro st hq h1 h2
      simp only [List.foldl_cons]
      have hq' : ∀ x ∈ qs, x.dir = d → x.range.lo < x.range.hi :=
        fun x hx => hq x (List.mem_cons_of_mem _ hx)
      by_cases hpd : p.dir = d
      · rw [ite_eq_left hpd]
        exact ih _ hq' (pushFeature_inclusionFree d.flip _ st h1)
          (pushFeature_strict d.flip _ st (hq p (by simp) hpd) h2)
      · rw [ite_eq_right hpd]
        exact ih st hq' h1 h2
  obtain ⟨hfree_rev, hstr_rev⟩ := hfold ps [] hgeom (by simp [fm33InclusionFreeBars]) (by simp)
  have hfree : fm33InclusionFreeBars ((fm33Case2SecondStack d ps).map FeatureElem.range) := by
    unfold fm33Case2SecondStack
    rw [List.map_reverse]
    exact isChain_reverse_of_symm (fun _ _ h h' => h (hasInclusion_symm h')) hfree_rev
  have hstr : ∀ b ∈ (fm33Case2SecondStack d ps).map FeatureElem.range, b.lo < b.hi := by
    intro b hb
    rw [List.mem_map] at hb
    obtain ⟨x, hx, rfl⟩ := hb
    unfold fm33Case2SecondStack at hx
    rw [List.mem_reverse] at hx
    exact hstr_rev x hx
  have hbound := fm33_no_turn_strict_bar_fin_len_le M hM d.flip
    ((fm33Case2SecondStack d ps).map FeatureElem.range) hfree hnoturn hstr
  simpa using hbound

end

/-! ### 第 3 项补齐：`Fin 8` 整体未决无界族与 `ℚ` 稠密序未决族 -/

private def mkMergedPt {α : Type u} [LinearOrder α] (x : α) (n : Nat) : MergedBar α :=
  MergedBar.singleton ⟨x, x, le_rfl⟩ n

private def mkVertex {α : Type u} [LinearOrder α] (d : Dir) (x wing : α) (i : Nat)
    (hw : if d = .up then x < wing else wing < x) : LocalFractal α :=
  match d with
  | .up =>
    ⟨i, mkMergedPt wing i, mkMergedPt x (i + 1), mkMergedPt wing (i + 2), .bottom, by
      have h1 : x < wing := by simpa using hw
      have h2 : ¬ (wing < x) := not_lt_of_gt h1
      simp [mkMergedPt, MergedBar.singleton, classifyTriple, Bar.strictUp, Bar.strictDown, h1, h2]⟩
  | .down =>
    ⟨i, mkMergedPt wing i, mkMergedPt x (i + 1), mkMergedPt wing (i + 2), .top, by
      have h1 : wing < x := by simpa using hw
      have h2 : ¬ (x < wing) := not_lt_of_gt h1
      simp [mkMergedPt, MergedBar.singleton, classifyTriple, Bar.strictUp, Bar.strictDown, h1, h2]⟩

private theorem mkVertex_extreme {α : Type u} [LinearOrder α] (d : Dir) (x wing : α) (i : Nat)
    (hw : if d = .up then x < wing else wing < x) :
    (mkVertex d x wing i hw).extreme = x := by
  cases d <;> rfl

private theorem mkVertex_kind {α : Type u} [LinearOrder α] (d : Dir) (x wing : α) (i : Nat)
    (hw : if d = .up then x < wing else wing < x) :
    (mkVertex d x wing i hw).kind = if d = .up then .bottom else .top := by
  cases d <;> rfl

private theorem mkVertex_first {α : Type u} [LinearOrder α] (d : Dir) (x wing : α) (i : Nat)
    (hw : if d = .up then x < wing else wing < x) :
    (mkVertex d x wing i hw).first = i := by
  cases d <;> rfl

private def fin8Bot (x : Fin 8) (hx : x < 7) (i : Nat) : LocalFractal (Fin 8) :=
  mkVertex .up x 7 i (by simpa using hx)

private def fin8Top (x : Fin 8) (hx : 0 < x) (i : Nat) : LocalFractal (Fin 8) :=
  mkVertex .down x 0 i (by simpa using hx)

private def fin8LoopFracs (i : Nat) : Nat → List (LocalFractal (Fin 8))
  | 0 => [fin8Top 7 (by decide) i, fin8Bot 1 (by decide) (i + 4)]
  | j + 1 =>
    fin8Top 7 (by decide) i ::
    fin8Bot 1 (by decide) (i + 4) ::
    fin8Top 5 (by decide) (i + 8) ::
    fin8Bot 3 (by decide) (i + 12) ::
    fin8LoopFracs (i + 16) j

private def fin8BeforeFracs : List (LocalFractal (Fin 8)) :=
  [fin8Bot 0 (by decide) 0, fin8Top 2 (by decide) 4, fin8Bot 1 (by decide) 8, fin8Top 7 (by decide) 12]

private def fin8AllFracs (j : Nat) : List (LocalFractal (Fin 8)) :=
  fin8BeforeFracs ++ [fin8Bot 3 (by decide) 16] ++ fin8LoopFracs 20 j

private def penFromPair {α : Type u} [LinearOrder α] (a : RetainedFractal α) (b : LocalFractal α)
    (hsep : a.pivot.kind ≠ b.kind ∧ a.pivot.first + 3 ≤ b.first) : Pen α :=
  ⟨a, ⟨b, some a.pivot, by simpa using hsep⟩, rfl⟩

private theorem connectPivots_cons_of_sep {α : Type u} [LinearOrder α]
    (a : RetainedFractal α) (b : LocalFractal α) (bs : List (LocalFractal α))
    (hsep : a.pivot.kind ≠ b.kind ∧ a.pivot.first + 3 ≤ b.first) :
    connectPivots a (b :: bs) =
      ⟨a, ⟨b, some a.pivot, by simpa using hsep⟩, rfl⟩ ::
        connectPivots ⟨b, some a.pivot, by simpa using hsep⟩ bs := by
  simp [connectPivots, dite_eq_left hsep]

private theorem fin8_loop_props (j i : Nat) (prev : RetainedFractal (Fin 8))
    (hpk : prev.pivot.kind = .bottom) (hpx : prev.pivot.extreme = 3)
    (hpf : prev.pivot.first + 4 = i) :
    let ps := connectPivots prev (fin8LoopFracs i j)
    (∀ d', penGeometry d' ps) ∧
    (∀ p ∈ ps, p.range.lo < p.range.hi) ∧
    (∀ p ∈ ps, p.dir ≠ .up → p.range = ⟨1, 7, by decide⟩ ∨ p.range = ⟨3, 5, by decide⟩) ∧
    (ps.filter (fun p => p.dir == .up)).map Pen.range =
      (List.replicate j [(⟨3, 7, by decide⟩ : Bar (Fin 8)), ⟨1, 5, by decide⟩]).flatten ++ [⟨3, 7, by decide⟩] ∧
    ∃ s t rest, ps = s :: t :: rest ∧ s.dir = .up ∧ t.dir = .down ∧
      s.range = ⟨3, 7, by decide⟩ ∧ t.range = ⟨1, 7, by decide⟩ := by
  induction j generalizing i prev with
  | zero =>
    have hsep1 : prev.pivot.kind ≠ (fin8Top 7 (by decide) i).kind ∧
        prev.pivot.first + 3 ≤ (fin8Top 7 (by decide) i).first := by
      refine ⟨?_, ?_⟩
      · rw [hpk]; simp [fin8Top, mkVertex_kind]
      · simp only [fin8Top, mkVertex_first]; omega
    have hsep2 : (fin8Top 7 (by decide) i).kind ≠ (fin8Bot 1 (by decide) (i + 4)).kind ∧
        (fin8Top 7 (by decide) i).first + 3 ≤ (fin8Bot 1 (by decide) (i + 4)).first := by
      refine ⟨by simp [fin8Top, fin8Bot, mkVertex_kind], ?_⟩
      simp only [fin8Top, fin8Bot, mkVertex_first]; omega
    let r1 : RetainedFractal (Fin 8) := ⟨fin8Top 7 (by decide) i, some prev.pivot, by simpa using hsep1⟩
    let r2 : RetainedFractal (Fin 8) := ⟨fin8Bot 1 (by decide) (i + 4), some r1.pivot, by simpa using hsep2⟩
    let p1 : Pen (Fin 8) := ⟨prev, r1, rfl⟩
    let p2 : Pen (Fin 8) := ⟨r1, r2, rfl⟩
    have hps : connectPivots prev (fin8LoopFracs i 0) = [p1, p2] := by
      simp only [fin8LoopFracs]
      rw [connectPivots_cons_of_sep prev _ _ hsep1, connectPivots_cons_of_sep r1 _ _ hsep2]
      rfl
    have hp1_dir : p1.dir = .up := by simp [p1, Pen.dir, hpk]
    have hp2_dir : p2.dir = .down := by simp [p2, r1, Pen.dir, fin8Top, mkVertex_kind]
    have hp1_st : p1.start.pivot.extreme = 3 := hpx
    have hp1_sp : p1.stop.pivot.extreme = 7 := rfl
    have hp2_st : p2.start.pivot.extreme = 7 := rfl
    have hp2_sp : p2.stop.pivot.extreme = 1 := rfl
    have hp1_rng : p1.range = ⟨3, 7, by decide⟩ := by
      simp [Pen.range, hp1_st, hp1_sp]
    have hp2_rng : p2.range = ⟨1, 7, by decide⟩ := by
      simp [Pen.range, hp2_st, hp2_sp]
    rw [hps]
    refine ⟨?_, ?_, ?_, ?_, p1, p2, [], rfl, hp1_dir, hp2_dir, hp1_rng, hp2_rng⟩
    · intro d' p hp hd
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact penFits_of_advances d' p1 hd (by simp [advances, hp1_dir, hp1_st, hp1_sp])
      · rcases List.mem_singleton.mp hp' with rfl
        exact penFits_of_advances d' p2 hd (by simp [advances, hp2_dir, hp2_st, hp2_sp])
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · rw [hp1_rng]; decide
      · rcases List.mem_singleton.mp hp' with rfl; rw [hp2_rng]; decide
    · intro p hp hne
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact absurd hp1_dir hne
      · rcases List.mem_singleton.mp hp' with rfl; exact Or.inl hp2_rng
    · simp [hp1_dir, hp2_dir, hp1_rng]
  | succ j ih =>
    have hsep1 : prev.pivot.kind ≠ (fin8Top 7 (by decide) i).kind ∧
        prev.pivot.first + 3 ≤ (fin8Top 7 (by decide) i).first := by
      refine ⟨by rw [hpk]; simp [fin8Top, mkVertex_kind], ?_⟩
      simp only [fin8Top, mkVertex_first]; omega
    have hsep2 : (fin8Top 7 (by decide) i).kind ≠ (fin8Bot 1 (by decide) (i + 4)).kind ∧
        (fin8Top 7 (by decide) i).first + 3 ≤ (fin8Bot 1 (by decide) (i + 4)).first := by
      refine ⟨by simp [fin8Top, fin8Bot, mkVertex_kind], ?_⟩
      simp only [fin8Top, fin8Bot, mkVertex_first]; omega
    have hsep3 : (fin8Bot 1 (by decide) (i + 4)).kind ≠ (fin8Top 5 (by decide) (i + 8)).kind ∧
        (fin8Bot 1 (by decide) (i + 4)).first + 3 ≤ (fin8Top 5 (by decide) (i + 8)).first := by
      refine ⟨by simp [fin8Top, fin8Bot, mkVertex_kind], ?_⟩
      simp only [fin8Top, fin8Bot, mkVertex_first]; omega
    have hsep4 : (fin8Top 5 (by decide) (i + 8)).kind ≠ (fin8Bot 3 (by decide) (i + 12)).kind ∧
        (fin8Top 5 (by decide) (i + 8)).first + 3 ≤ (fin8Bot 3 (by decide) (i + 12)).first := by
      refine ⟨by simp [fin8Top, fin8Bot, mkVertex_kind], ?_⟩
      simp only [fin8Top, fin8Bot, mkVertex_first]; omega
    let r1 : RetainedFractal (Fin 8) := ⟨fin8Top 7 (by decide) i, some prev.pivot, by simpa using hsep1⟩
    let r2 : RetainedFractal (Fin 8) := ⟨fin8Bot 1 (by decide) (i + 4), some r1.pivot, by simpa using hsep2⟩
    let r3 : RetainedFractal (Fin 8) := ⟨fin8Top 5 (by decide) (i + 8), some r2.pivot, by simpa using hsep3⟩
    let r4 : RetainedFractal (Fin 8) := ⟨fin8Bot 3 (by decide) (i + 12), some r3.pivot, by simpa using hsep4⟩
    let p1 : Pen (Fin 8) := ⟨prev, r1, rfl⟩
    let p2 : Pen (Fin 8) := ⟨r1, r2, rfl⟩
    let p3 : Pen (Fin 8) := ⟨r2, r3, rfl⟩
    let p4 : Pen (Fin 8) := ⟨r3, r4, rfl⟩
    have hps : connectPivots prev (fin8LoopFracs i (j + 1)) =
        p1 :: p2 :: p3 :: p4 :: connectPivots r4 (fin8LoopFracs (i + 16) j) := by
      simp only [fin8LoopFracs]
      rw [connectPivots_cons_of_sep prev _ _ hsep1,
          connectPivots_cons_of_sep r1 _ _ hsep2,
          connectPivots_cons_of_sep r2 _ _ hsep3,
          connectPivots_cons_of_sep r3 _ _ hsep4]
    have hp1_dir : p1.dir = .up := by simp [p1, Pen.dir, hpk]
    have hp2_dir : p2.dir = .down := by simp [p2, r1, Pen.dir, fin8Top, mkVertex_kind]
    have hp3_dir : p3.dir = .up := by simp [p3, r2, Pen.dir, fin8Bot, mkVertex_kind]
    have hp4_dir : p4.dir = .down := by simp [p4, r3, Pen.dir, fin8Top, mkVertex_kind]
    have hp1_st : p1.start.pivot.extreme = 3 := hpx
    have hp1_sp : p1.stop.pivot.extreme = 7 := rfl
    have hp2_st : p2.start.pivot.extreme = 7 := rfl
    have hp2_sp : p2.stop.pivot.extreme = 1 := rfl
    have hp3_st : p3.start.pivot.extreme = 1 := rfl
    have hp3_sp : p3.stop.pivot.extreme = 5 := rfl
    have hp4_st : p4.start.pivot.extreme = 5 := rfl
    have hp4_sp : p4.stop.pivot.extreme = 3 := rfl
    have hp1_rng : p1.range = ⟨3, 7, by decide⟩ := by simp [Pen.range, hp1_st, hp1_sp]
    have hp2_rng : p2.range = ⟨1, 7, by decide⟩ := by simp [Pen.range, hp2_st, hp2_sp]
    have hp3_rng : p3.range = ⟨1, 5, by decide⟩ := by simp [Pen.range, hp3_st, hp3_sp]
    have hp4_rng : p4.range = ⟨3, 5, by decide⟩ := by simp [Pen.range, hp4_st, hp4_sp]
    obtain ⟨ih_hg, ih_pos, ih_dn, ih_up, _⟩ :=
      ih (i + 16) r4 (by simp [r4, fin8Bot, mkVertex_kind]) rfl (by simp [r4, fin8Bot, mkVertex_first])
    rw [hps]
    refine ⟨?_, ?_, ?_, ?_, p1, p2, p3 :: p4 :: connectPivots r4 (fin8LoopFracs (i + 16) j), rfl,
      hp1_dir, hp2_dir, hp1_rng, hp2_rng⟩
    · intro d' p hp hd
      simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | rfl | hmem
      · exact penFits_of_advances d' p1 hd (by simp [advances, hp1_dir, hp1_st, hp1_sp])
      · exact penFits_of_advances d' p2 hd (by simp [advances, hp2_dir, hp2_st, hp2_sp])
      · exact penFits_of_advances d' p3 hd (by simp [advances, hp3_dir, hp3_st, hp3_sp])
      · exact penFits_of_advances d' p4 hd (by simp [advances, hp4_dir, hp4_st, hp4_sp])
      · exact ih_hg d' p hmem hd
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | rfl | hmem
      · rw [hp1_rng]; decide
      · rw [hp2_rng]; decide
      · rw [hp3_rng]; decide
      · rw [hp4_rng]; decide
      · exact ih_pos p hmem
    · intro p hp hne
      simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | rfl | hmem
      · exact absurd hp1_dir hne
      · exact Or.inl hp2_rng
      · exact absurd hp3_dir hne
      · exact Or.inr hp4_rng
      · exact ih_dn p hmem hne
    · simp only [List.filter_cons, hp1_dir, hp2_dir, hp3_dir, hp4_dir, beq_self_eq_true,
        reduceCtorEq, beq_iff_eq, ite_true, ite_false, List.map_cons, hp1_rng, hp3_rng, ih_up,
        List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]

private theorem fin8_observe_none_singleton (base : Fin 8) (i : Nat)
    (e0 : FeatureElem (Fin 8)) (he0 : e0.range = ⟨3, 7, by decide⟩)
    (second : List (FeatureElem (Fin 8))) (secondTurn : Bool)
    (ps : List (Pen (Fin 8)))
    (hdn : ∀ p ∈ ps, p.dir ≠ .up → p.range = ⟨1, 7, by decide⟩ ∨ p.range = ⟨3, 5, by decide⟩) :
    observeBreakMain .up .secondFractal 7 base i [e0] second false secondTurn ps = none ∧
    observeBreak .up .secondFractal 7 base i [e0] second false secondTurn ps = none := by
  induction ps generalizing i e0 second secondTurn with
  | nil => simp [observeBreakMain, observeBreak]
  | cons p rest ih =>
    have hnotadv : advances .up (7 : Fin 8) p.stop.pivot.extreme = false := by
      simp only [advances, ite_true, decide_eq_false_iff_not, not_lt]
      exact Fin.le_last _
    have hpush : ∀ (e : FeatureElem (Fin 8)),
        (e.range = ⟨1, 7, by decide⟩ ∨ e.range = ⟨3, 5, by decide⟩) →
        ∃ e1, pushFeature .up e [e0] = [e1] ∧ e1.range = ⟨3, 7, by decide⟩ := by
      intro e he
      let m := mergePair .up ⟨e0.range, e0.penSpan, e0.penSpan.first, e0.penSpan.first⟩
        ⟨e.range, e.penSpan, e.penSpan.first, e.penSpan.first⟩
      rcases he with h17 | h35
      · have hinc : hasInclusion e0.range e.range := by
          rw [he0, h17]; right; exact ⟨by decide, by decide⟩
        refine ⟨⟨m.range, m.source⟩, ?_, ?_⟩
        · simp [pushFeature, hinc, m]
        · simp [m, mergePair, he0, h17]
      · have hinc : hasInclusion e0.range e.range := by
          rw [he0, h35]; left; exact ⟨by decide, by decide⟩
        refine ⟨⟨m.range, m.source⟩, ?_, ?_⟩
        · simp [pushFeature, hinc, m]
        · simp [m, mergePair, he0, h35]
    have hu : ∃ e1, (if p.dir ≠ .up then pushFeature .up ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ [e0] else [e0]) = [e1] ∧
        e1.range = ⟨3, 7, by decide⟩ := by
      by_cases hpd : p.dir ≠ .up
      · rw [ite_eq_left hpd]
        exact hpush _ (hdn p (by simp) hpd)
      · rw [ite_eq_right hpd]
        exact ⟨e0, rfl, he0⟩
    obtain ⟨e1, hu_eq, he1⟩ := hu
    have hih := ih (i + 1) e1 he1
      (if p.dir = .up then pushFeature Dir.up.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ second else second)
      (secondTurn || recentFeatureTurn Dir.up.flip
        (if p.dir = .up then pushFeature Dir.up.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ second else second))
      (fun q hq => hdn q (List.mem_cons_of_mem _ hq))
    constructor
    · unfold observeBreakMain
      dsimp only
      rw [hu_eq]
      simpa [hnotadv] using hih.1
    · unfold observeBreak
      dsimp only
      rw [hu_eq]
      simpa [hnotadv] using hih.2

private theorem foldl_pushFeature_map_range (d : Dir) (ps : List (Pen P)) (st : List (FeatureElem P)) :
    (ps.foldl (fun (st : List (FeatureElem P)) (p : Pen P) =>
      if p.dir = d then pushFeature d.flip ⟨p.range, ⟨0, 0, Nat.le_refl _⟩⟩ st else st) st) =
    ((ps.filter (fun p => p.dir == d)).map Pen.range).foldl
      (fun st r => pushFeature d.flip ⟨r, ⟨0, 0, Nat.le_refl _⟩⟩ st) st := by
  induction ps generalizing st with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons, List.filter_cons]
    by_cases hpd : p.dir = d
    · simp [hpd, ih]
    · simp [hpd, ih]

private theorem fin8_secondStack_fold (j : Nat) (st : List (FeatureElem (Fin 8)))
    (hst : st = [] ∨ ∃ e rest, st = e :: rest ∧ e.range = ⟨1, 5, by decide⟩) :
    (((List.replicate j [(⟨3, 7, by decide⟩ : Bar (Fin 8)), ⟨1, 5, by decide⟩]).flatten ++
        [(⟨3, 7, by decide⟩ : Bar (Fin 8))]).foldl
      (fun (st : List (FeatureElem (Fin 8))) (r : Bar (Fin 8)) =>
        pushFeature Dir.up.flip ⟨r, ⟨0, 0, Nat.le_refl _⟩⟩ st) st).length =
      st.length + 2 * j + 1 := by
  have hni1 : ¬ hasInclusion (⟨1, 5, by decide⟩ : Bar (Fin 8)) ⟨3, 7, by decide⟩ := by decide
  have hni2 : ¬ hasInclusion (⟨3, 7, by decide⟩ : Bar (Fin 8)) ⟨1, 5, by decide⟩ := by decide
  induction j generalizing st with
  | zero =>
    simp only [List.replicate_zero, List.flatten_nil, List.nil_append, List.foldl_cons, List.foldl_nil]
    rcases hst with rfl | ⟨e, rest, rfl, he⟩
    · simp [pushFeature]
    · simp [pushFeature, he, hni1]
  | succ j ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append, List.foldl_cons]
    have hstep1 : pushFeature Dir.up.flip ⟨⟨3, 7, by decide⟩, ⟨0, 0, Nat.le_refl _⟩⟩ st =
        ⟨⟨3, 7, by decide⟩, ⟨0, 0, Nat.le_refl _⟩⟩ :: st := by
      rcases hst with rfl | ⟨e, rest, rfl, he⟩
      · rfl
      · simp [pushFeature, he, hni1]
    rw [hstep1]
    have hstep2 : pushFeature Dir.up.flip ⟨⟨1, 5, by decide⟩, ⟨0, 0, Nat.le_refl _⟩⟩
        (⟨⟨3, 7, by decide⟩, ⟨0, 0, Nat.le_refl _⟩⟩ :: st) =
        ⟨⟨1, 5, by decide⟩, ⟨0, 0, Nat.le_refl _⟩⟩ ::
        ⟨⟨3, 7, by decide⟩, ⟨0, 0, Nat.le_refl _⟩⟩ :: st := by
      simp [pushFeature, hni2]
    rw [hstep2]
    have hrec := ih (⟨⟨1, 5, by decide⟩, ⟨0, 0, Nat.le_refl _⟩⟩ ::
        ⟨⟨3, 7, by decide⟩, ⟨0, 0, Nat.le_refl _⟩⟩ :: st) (Or.inr ⟨_, _, rfl, rfl⟩)
    simp only [List.length_cons] at hrec
    omega

public section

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
  let f0 := fin8Bot 0 (by decide) 0
  let f1 := fin8Top 2 (by decide) 4
  let f2 := fin8Bot 1 (by decide) 8
  let f3 := fin8Top 7 (by decide) 12
  let f4 := fin8Bot 3 (by decide) 16
  let r0 : RetainedFractal (Fin 8) := ⟨f0, none, by simp⟩
  let r1 : RetainedFractal (Fin 8) := ⟨f1, some f0, by simp [f0, f1, fin8Bot, fin8Top, mkVertex_kind, mkVertex_first]⟩
  let r2 : RetainedFractal (Fin 8) := ⟨f2, some f1, by simp [f1, f2, fin8Bot, fin8Top, mkVertex_kind, mkVertex_first]⟩
  let r3 : RetainedFractal (Fin 8) := ⟨f3, some f2, by simp [f2, f3, fin8Bot, fin8Top, mkVertex_kind, mkVertex_first]⟩
  let r4 : RetainedFractal (Fin 8) := ⟨f4, some f3, by simp [f3, f4, fin8Bot, fin8Top, mkVertex_kind, mkVertex_first]⟩
  let b0 : Pen (Fin 8) := ⟨r0, r1, rfl⟩
  let b1 : Pen (Fin 8) := ⟨r1, r2, rfl⟩
  let b2 : Pen (Fin 8) := ⟨r2, r3, rfl⟩
  let pf : Pen (Fin 8) := ⟨r3, r4, rfl⟩
  let before : List (Pen (Fin 8)) := [b0, b1, b2]
  let tail := connectPivots r4 (fin8LoopFracs 20 N)
  let after : List (Pen (Fin 8)) := pf :: tail
  have hfull : connectPivots r0 (f1 :: f2 :: f3 :: f4 :: fin8LoopFracs 20 N) = before ++ after := by
    rw [connectPivots_cons_of_sep r0 f1 _ (by decide),
        connectPivots_cons_of_sep r1 f2 _ (by decide),
        connectPivots_cons_of_sep r2 f3 _ (by decide),
        connectPivots_cons_of_sep r3 f4 _ (by decide)]
    rfl
  obtain ⟨ht_hg, ht_pos, ht_dn, ht_up, s, t, rest, ht_eq, hs_dir, ht_dir, hs_rng, ht_rng⟩ :=
    fin8_loop_props N 20 r4 rfl rfl rfl
  have hch : (before ++ after).IsChain penLinks := by
    rw [← hfull]; exact connectPivots_isChain_links r0 _
  have hpre_ok : (∀ d', penGeometry d' [b0, b1, b2, pf]) ∧ (∀ p ∈ [b0, b1, b2, pf], p.range.lo < p.range.hi) := by
    refine ⟨?_, by decide⟩
    intro d'
    unfold penGeometry penFits penNear penFar
    cases d' <;> decide
  have hhg : ∀ d', penGeometry d' (before ++ after) := by
    intro d' p hp hd
    change p ∈ [b0, b1, b2] ++ pf :: tail at hp
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | rfl | hmem
    · exact hpre_ok.1 d' b0 (by simp) hd
    · exact hpre_ok.1 d' b1 (by simp) hd
    · exact hpre_ok.1 d' b2 (by simp) hd
    · exact hpre_ok.1 d' pf (by simp) hd
    · exact ht_hg d' p hmem hd
  have hpos : ∀ p ∈ before ++ after, p.range.lo < p.range.hi := by
    intro p hp
    change p ∈ [b0, b1, b2] ++ pf :: tail at hp
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | rfl | hmem
    · exact hpre_ok.2 b0 (by simp)
    · exact hpre_ok.2 b1 (by simp)
    · exact hpre_ok.2 b2 (by simp)
    · exact hpre_ok.2 pf (by simp)
    · exact ht_pos p hmem
  have hseg : (segmentOfPens 0 none before).isSome = true := by decide
  let l : FeatureElem (Fin 8) := ⟨b1.range, ⟨1, 1, Nat.le_refl _⟩⟩
  have hlast : (stdFeatureSeq .up (featureSeq .up before)).getLast? = some l := by decide
  have hpf_rng : pf.range = ⟨3, 7, by decide⟩ := by decide
  have hpf_st : pf.start.pivot.extreme = 7 := rfl
  have hpf_dir : pf.dir = .down := rfl
  have hov : overlapsList pf.range [s.range, t.range] := by
    rw [hpf_rng, hs_rng, ht_rng]; decide
  have hleft : advances .up l.range.hi pf.start.pivot.extreme = true := by decide
  have hgap : hasFeatureGap l ⟨pf.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩ := by decide
  have hnotadv : ∀ p ∈ s :: t :: rest, advances .up pf.start.pivot.extreme p.stop.pivot.extreme = false := by
    intro p _
    rw [hpf_st]
    simp only [advances, ite_true, decide_eq_false_iff_not, not_lt]
    exact Fin.le_last _
  have hafter : after = pf :: s :: t :: rest := congrArg (pf :: ·) ht_eq
  have hbrk : ∀ cfg : SegRuleConfig, segmentBreak cfg .up before after = none := by
    intro cfg
    rw [hafter]
    unfold segmentBreak
    rw [hlast]
    dsimp only
    have hg1 : (decide (pf.dir = .up) || decide (s.dir ≠ .up) || decide (t.dir = .up) ||
        !decide (overlapsList pf.range [s.range, t.range])) = false := by
      simp only [hpf_dir, hs_dir, ht_dir, decide_eq_true hov]
      decide
    have hg2 : (!advances .up l.range.hi pf.start.pivot.extreme) = false := by simp [hleft]
    simp only [hg1, hg2, Bool.false_eq_true, ite_false, ite_true, hgap]
    have hobs := fin8_observe_none_singleton pf.stop.pivot.extreme (before.length + 1)
      ⟨pf.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩ hpf_rng [] false (s :: t :: rest)
      (by rw [← ht_eq]; exact ht_dn)
    by_cases hmain : cfg = .main
    · rw [ite_eq_left hmain, hpf_st]; exact hobs.1
    · rw [ite_eq_right hmain, hpf_st]
      simp only [reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
      exact hobs.2
  have hstack : N ≤ (fm33Case2SecondStack .up after).length := by
    unfold fm33Case2SecondStack
    rw [List.length_reverse, foldl_pushFeature_map_range]
    have hfilt : (after.filter (fun p => p.dir == .up)).map Pen.range =
        (List.replicate N [(⟨3, 7, by decide⟩ : Bar (Fin 8)), ⟨1, 5, by decide⟩]).flatten ++
          [(⟨3, 7, by decide⟩ : Bar (Fin 8))] := by
      show ((pf :: tail).filter (fun p => p.dir == .up)).map Pen.range = _
      simp only [List.filter_cons, hpf_dir, reduceCtorEq, beq_iff_eq, ite_false]
      exact ht_up
    rw [hfilt]
    have hlen := fin8_secondStack_fold N [] (Or.inl rfl)
    simp only [List.length_nil] at hlen
    omega
  exact ⟨before, after, hch, hhg, hpos, rfl, hseg,
    ⟨l, pf, s, t, rest, hlast, hafter, hov, hleft, hgap, hnotadv⟩,
    hbrk, hstack⟩

end

/-! ### 第 3 项补齐：`ℚ` 稠密序未决族 -/

private def pow2InvQ : Nat → Rat
  | 0 => 1
  | n + 1 => pow2InvQ n / 2

private theorem pow2InvQ_pos (n : Nat) : (0 : Rat) < pow2InvQ n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    simp only [pow2InvQ]
    exact div_pos ih (by decide +kernel)

private theorem pow2InvQ_succ_lt (n : Nat) : pow2InvQ (n + 1) < pow2InvQ n := by
  simp only [pow2InvQ]
  rw [div_lt_iff₀ (by decide +kernel : (0 : Rat) < 2), mul_two]
  exact lt_add_of_pos_right _ (pow2InvQ_pos n)

private theorem pow2InvQ_le_one (n : Nat) : pow2InvQ n ≤ 1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact le_trans (le_of_lt (pow2InvQ_succ_lt n)) ih

private theorem pow2InvQ_succ_le_half (n : Nat) : pow2InvQ (n + 1) ≤ 1 / 2 := by
  simp only [pow2InvQ]
  exact div_le_div_of_nonneg_right (pow2InvQ_le_one n) (by decide +kernel)

private theorem pow2InvQ_add2_lt (n : Nat) : pow2InvQ (n + 2) < pow2InvQ n :=
  lt_trans (pow2InvQ_succ_lt (n + 1)) (pow2InvQ_succ_lt n)

private def ratBot (x : Rat) (i : Nat) : LocalFractal Rat :=
  mkVertex .up x (x + 1) i (by simp)

private def ratTop (x : Rat) (i : Nat) : LocalFractal Rat :=
  mkVertex .down x (x - 1) i (by simp)

private theorem ratBot_extreme (x : Rat) (i : Nat) : (ratBot x i).extreme = x :=
  mkVertex_extreme .up x (x + 1) i _

private theorem ratTop_extreme (x : Rat) (i : Nat) : (ratTop x i).extreme = x :=
  mkVertex_extreme .down x (x - 1) i _

private theorem ratBot_kind (x : Rat) (i : Nat) : (ratBot x i).kind = .bottom :=
  mkVertex_kind .up x (x + 1) i _

private theorem ratTop_kind (x : Rat) (i : Nat) : (ratTop x i).kind = .top :=
  mkVertex_kind .down x (x - 1) i _

private theorem ratBot_first (x : Rat) (i : Nat) : (ratBot x i).first = i :=
  mkVertex_first .up x (x + 1) i _

private theorem ratTop_first (x : Rat) (i : Nat) : (ratTop x i).first = i :=
  mkVertex_first .down x (x - 1) i _

private def ratSeqFracs (top bot : Nat → Rat) (i k : Nat) : Nat → List (LocalFractal Rat)
  | 0 => []
  | m + 1 =>
    ratTop (top k) i ::
    ratBot (bot (k + 1)) (i + 4) ::
    ratSeqFracs top bot (i + 8) (k + 1) m

private theorem ratSeq_props (top bot : Nat → Rat)
    (hbt : ∀ k, bot k < top k)
    (hbt1 : ∀ k, bot (k + 1) < top k)
    (h0 : ∀ k, (0 : Rat) ≤ bot k)
    (h1 : ∀ k, top k ≤ 1)
    (m i k : Nat) (prev : RetainedFractal Rat)
    (hpk : prev.pivot.kind = .bottom)
    (hpx : prev.pivot.extreme = bot k)
    (hpf : prev.pivot.first + 4 = i) :
    let ps := connectPivots prev (ratSeqFracs top bot i k m)
    (∀ d', penGeometry d' ps) ∧
    (∀ p ∈ ps, (0 : Rat) ≤ p.range.lo ∧ p.range.hi ≤ 1) ∧
    (∀ p ∈ ps, advances .up (1 : Rat) p.stop.pivot.extreme = false) ∧
    (ps.filter (fun p => p.dir == .up)).map Pen.range =
      (List.range m).map (fun j => ⟨bot (k + j), top (k + j), le_of_lt (hbt (k + j))⟩) := by
  induction m generalizing i k prev with
  | zero => simp [ratSeqFracs, connectPivots, penGeometry]
  | succ m ih =>
    have hsep1 : prev.pivot.kind ≠ (ratTop (top k) i).kind ∧
        prev.pivot.first + 3 ≤ (ratTop (top k) i).first := by
      refine ⟨by rw [hpk, ratTop_kind]; decide, by rw [ratTop_first]; omega⟩
    have hsep2 : (ratTop (top k) i).kind ≠ (ratBot (bot (k + 1)) (i + 4)).kind ∧
        (ratTop (top k) i).first + 3 ≤ (ratBot (bot (k + 1)) (i + 4)).first := by
      refine ⟨by rw [ratTop_kind, ratBot_kind]; decide, by rw [ratTop_first, ratBot_first]; omega⟩
    let r1 : RetainedFractal Rat := ⟨ratTop (top k) i, some prev.pivot, by simpa using hsep1⟩
    let r2 : RetainedFractal Rat := ⟨ratBot (bot (k + 1)) (i + 4), some r1.pivot, by simpa using hsep2⟩
    let p1 : Pen Rat := ⟨prev, r1, rfl⟩
    let p2 : Pen Rat := ⟨r1, r2, rfl⟩
    have hps : connectPivots prev (ratSeqFracs top bot i k (m + 1)) =
        p1 :: p2 :: connectPivots r2 (ratSeqFracs top bot (i + 8) (k + 1) m) := by
      simp only [ratSeqFracs]
      rw [connectPivots_cons_of_sep prev _ _ hsep1, connectPivots_cons_of_sep r1 _ _ hsep2]
    have hp1_dir : p1.dir = .up := by simp [p1, Pen.dir, hpk]
    have hp2_dir : p2.dir = .down := by
      have : r1.pivot.kind = .top := ratTop_kind _ _
      simp [p2, Pen.dir, this]
    have hp1_st : p1.start.pivot.extreme = bot k := hpx
    have hp1_sp : p1.stop.pivot.extreme = top k := ratTop_extreme _ _
    have hp2_st : p2.start.pivot.extreme = top k := ratTop_extreme _ _
    have hp2_sp : p2.stop.pivot.extreme = bot (k + 1) := ratBot_extreme _ _
    have hlt1 : bot k < top k := hbt k
    have hlt2 : bot (k + 1) < top k := hbt1 k
    have hle1 : top k ≤ 1 := h1 k
    have hle2 : bot (k + 1) ≤ 1 := le_trans (le_of_lt hlt2) hle1
    have hp1_rng : p1.range = ⟨bot k, top k, le_of_lt hlt1⟩ := by
      simp [Pen.range, hp1_st, hp1_sp, min_eq_left (le_of_lt hlt1), max_eq_right (le_of_lt hlt1)]
    have hp2_rng : p2.range = ⟨bot (k + 1), top k, le_of_lt hlt2⟩ := by
      simp [Pen.range, hp2_st, hp2_sp, min_eq_right (le_of_lt hlt2), max_eq_left (le_of_lt hlt2)]
    have hr2_f : r2.pivot.first + 4 = i + 8 := by
      have : r2.pivot.first = i + 4 := ratBot_first _ _
      omega
    obtain ⟨ih_hg, ih_bd, ih_na, ih_up⟩ :=
      ih (i + 8) (k + 1) r2 (ratBot_kind _ _) (ratBot_extreme _ _) hr2_f
    rw [hps]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro d' p hp hd
      simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hmem
      · exact penFits_of_advances d' p1 hd (by simp [advances, hp1_dir, hp1_st, hp1_sp, hlt1])
      · exact penFits_of_advances d' p2 hd (by simp [advances, hp2_dir, hp2_st, hp2_sp, hlt2])
      · exact ih_hg d' p hmem hd
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hmem
      · rw [hp1_rng]; exact ⟨h0 k, hle1⟩
      · rw [hp2_rng]; exact ⟨h0 (k + 1), hle1⟩
      · exact ih_bd p hmem
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hmem
      · simp [advances, hp1_sp, not_lt.mpr hle1]
      · simp [advances, hp2_sp, not_lt.mpr hle2]
      · exact ih_na p hmem
    · simp only [List.filter_cons, hp1_dir, hp2_dir, beq_self_eq_true, reduceCtorEq, beq_iff_eq,
        ite_true, ite_false, List.map_cons, hp1_rng, ih_up, List.range_succ_eq_map]
      simp only [List.map_map, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply]
      have hidx : k + 1 + j = k + (j + 1) := by omega
      simp only [hidx]

private theorem observe_secondFractal_strictDown_none (tip base : P) (i : Nat)
    (sameSide second : List (FeatureElem P)) (firstTurn : Bool)
    (ps : List (Pen P))
    (hst : second.IsChain (fun a b => b.range.strictDown a.range))
    (hnext : ∀ p ∈ ps, p.dir = .up → ∀ top ∈ second.head?, top.range.strictDown p.range)
    (hup_chain : ((ps.filter (fun p => p.dir == .up)).map Pen.range).IsChain Bar.strictDown) :
    observeBreakMain .up .secondFractal tip base i sameSide second firstTurn false ps = none ∧
    observeBreak .up .secondFractal tip base i sameSide second firstTurn false ps = none := by
  induction ps generalizing i sameSide second firstTurn with
  | nil => simp [observeBreakMain, observeBreak]
  | cons p rest ih =>
    have hnext_rest : ∀ q ∈ rest, q.dir = .up →
        ∀ top ∈ (if p.dir = .up then pushFeature Dir.up.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ second else second).head?,
          top.range.strictDown q.range := by
      intro q hq hqd top htop
      by_cases hpd : p.dir = .up
      · rw [ite_eq_left hpd] at htop
        have hstep : pushFeature Dir.up.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ second =
            ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ :: second := by
          cases second with
          | nil => rfl
          | cons a as =>
            have ha := hnext p (by simp) hpd a (by simp)
            have hni : ¬ hasInclusion a.range p.range := by
              simp only [hasInclusion, Bar.contains, Bar.strictDown, Bar.strictUp] at ha ⊢
              grind
            simp [pushFeature, hni]
        rw [hstep] at htop
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at htop
        subst htop
        have hfilt : ((p :: rest).filter (fun x => x.dir == .up)).map Pen.range =
            p.range :: ((rest.filter (fun x => x.dir == .up)).map Pen.range) := by
          simp [hpd]
        rw [hfilt] at hup_chain
        have hq_mem : q.range ∈ (rest.filter (fun x => x.dir == .up)).map Pen.range :=
          List.mem_map_of_mem (List.mem_filter.mpr ⟨hq, by simp [hqd]⟩)
        have htrans : ∀ (a : Bar P) (ls : List (Bar P)), (a :: ls).IsChain Bar.strictDown →
            ∀ x ∈ ls, a.strictDown x := by
          intro a ls
          induction ls generalizing a with
          | nil => simp
          | cons b bs ih2 =>
            intro hch x hx
            obtain ⟨hab, htl⟩ := List.isChain_cons_cons.mp hch
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hab
            · have hbx := ih2 b htl x hx'
              simp only [Bar.strictDown, Bar.strictUp] at hab hbx ⊢
              exact ⟨lt_trans hbx.1 hab.1, lt_trans hbx.2 hab.2⟩
        exact htrans p.range _ hup_chain q.range hq_mem
      · rw [ite_eq_right hpd] at htop
        exact hnext q (List.mem_cons_of_mem _ hq) hqd top htop
    have hv_chain : (if p.dir = .up then pushFeature Dir.up.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ second else second).IsChain
        (fun a b => b.range.strictDown a.range) := by
      by_cases hpd : p.dir = .up
      · rw [ite_eq_left hpd]
        cases second with
        | nil => simp [pushFeature]
        | cons a as =>
          have ha := hnext p (by simp) hpd a (by simp)
          have hni : ¬ hasInclusion a.range p.range := by
            simp only [hasInclusion, Bar.contains, Bar.strictDown, Bar.strictUp] at ha ⊢
            grind
          simp only [pushFeature, ite_eq_right hni]
          exact List.isChain_cons_cons.mpr ⟨ha, hst⟩
      · rw [ite_eq_right hpd]; exact hst
    have hcnt : recentFeatureTurn Dir.up.flip
        (if p.dir = .up then pushFeature Dir.up.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ second else second) = false := by
      cases hv : (if p.dir = .up then pushFeature Dir.up.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ second else second) with
      | nil => rfl
      | cons c r1 =>
        cases r1 with
        | nil => rfl
        | cons b r2 =>
          cases r2 with
          | nil => rfl
          | cons a r3 =>
            rw [hv] at hv_chain
            obtain ⟨hbc, hch1⟩ := List.isChain_cons_cons.mp hv_chain
            obtain ⟨hab, _⟩ := List.isChain_cons_cons.mp hch1
            have hnot_up1 : ¬ a.range.strictUp b.range := by
              simp only [Bar.strictDown, Bar.strictUp] at hab ⊢; grind
            have hcls : classifyTriple a.range b.range c.range = some .falling := by
              unfold classifyTriple
              rw [ite_eq_right hnot_up1, ite_eq_left hab, ite_eq_left hbc]
            simp [recentFeatureTurn, Dir.flip, hcls]
    have hup_rest : ((rest.filter (fun q => q.dir == .up)).map Pen.range).IsChain Bar.strictDown := by
      by_cases hpd : p.dir = .up
      · simp only [List.filter_cons, hpd, beq_self_eq_true, ite_true, List.map_cons] at hup_chain
        cases hrest : (rest.filter (fun q => q.dir == .up)).map Pen.range with
        | nil => exact .nil
        | cons x xs =>
          rw [hrest] at hup_chain
          exact (List.isChain_cons_cons.mp hup_chain).2
      · simpa [List.filter_cons, hpd] using hup_chain
    have hih := ih (i + 1)
      (if p.dir ≠ .up then pushFeature .up ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ sameSide else sameSide)
      (if p.dir = .up then pushFeature Dir.up.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ second else second)
      (firstTurn || (match (if p.dir ≠ .up then pushFeature .up ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ sameSide else sameSide).reverse with
        | m :: r :: _ => decide (m.range.strictDown r.range)
        | _ => false))
      hv_chain hnext_rest hup_rest
    constructor
    · unfold observeBreakMain
      dsimp only
      simp only [reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true, ite_false,
        Bool.false_or, hcnt, Bool.and_false]
      by_cases ha : advances .up tip p.stop.pivot.extreme = true
      · rw [ite_eq_left ha]
      · rw [ite_eq_right ha]; exact hih.1
    · unfold observeBreak
      dsimp only
      by_cases ha : advances .up tip p.stop.pivot.extreme = true
      · rw [ite_eq_left ha]
      · rw [ite_eq_right ha]
        simp only [Bool.false_or, hcnt, Bool.and_false, Bool.false_eq_true, ite_false]
        exact hih.2

private theorem strictDown_foldl_pushFeature_len (bs : List (Bar P)) (st : List (FeatureElem P))
    (hch : bs.IsChain Bar.strictDown)
    (hhead : ∀ b ∈ bs.head?, ∀ top ∈ st.head?, top.range.strictDown b) :
    (bs.foldl (fun (st : List (FeatureElem P)) (r : Bar P) =>
      pushFeature Dir.up.flip ⟨r, ⟨0, 0, Nat.le_refl _⟩⟩ st) st).length =
      st.length + bs.length := by
  induction bs generalizing st with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons]
    have hpush : pushFeature Dir.up.flip ⟨b, ⟨0, 0, Nat.le_refl _⟩⟩ st =
        ⟨b, ⟨0, 0, Nat.le_refl _⟩⟩ :: st := by
      cases st with
      | nil => rfl
      | cons a as =>
        have ha := hhead b (by simp) a (by simp)
        have hni : ¬ hasInclusion a.range b := by
          simp only [hasInclusion, Bar.contains, Bar.strictDown, Bar.strictUp] at ha ⊢; grind
        simp [pushFeature, hni]
    rw [hpush]
    have hrec := ih (⟨b, ⟨0, 0, Nat.le_refl _⟩⟩ :: st)
      (by cases rest with | nil => exact .nil | cons c cs => exact (List.isChain_cons_cons.mp hch).2)
      (by
        intro c hc top htop
        cases rest with
        | nil => simp at hc
        | cons d ds =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc htop
          subst hc; subst htop
          exact (List.isChain_cons_cons.mp hch).1)
    simp only [List.length_cons] at hrec ⊢
    omega

private def ratTopSeq (k : Nat) : Rat := pow2InvQ (k + 1) + 1 / 2
private def ratBotSeq (k : Nat) : Rat := pow2InvQ (k + 2) + 1 / 2

public section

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
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hbt : ∀ k, ratBotSeq k < ratTopSeq k := fun k => by
    simp only [ratBotSeq, ratTopSeq]
    exact add_lt_add_left (pow2InvQ_succ_lt (k + 1)) (1 / 2)
  have hbt1 : ∀ k, ratBotSeq (k + 1) < ratTopSeq k := fun k => by
    simp only [ratBotSeq, ratTopSeq]
    exact add_lt_add_left (pow2InvQ_add2_lt (k + 1)) (1 / 2)
  have h0 : ∀ k, (0 : Rat) ≤ ratBotSeq k := fun k => by
    simp only [ratBotSeq]
    exact le_of_lt (add_pos (pow2InvQ_pos (k + 2)) (by decide +kernel))
  have h1 : ∀ k, ratTopSeq k ≤ 1 := fun k => by
    simp only [ratTopSeq]
    have h := add_le_add_left (pow2InvQ_succ_le_half k) (1 / 2 : Rat)
    have hhalf : (1 / 2 : Rat) + 1 / 2 = 1 := by decide +kernel
    rwa [hhalf] at h
  have htop_dec : ∀ k, ratTopSeq (k + 1) < ratTopSeq k := fun k => by
    simp only [ratTopSeq]
    exact add_lt_add_left (pow2InvQ_succ_lt (k + 1)) (1 / 2)
  have hbot_dec : ∀ k, ratBotSeq (k + 1) < ratBotSeq k := fun k => by
    simp only [ratBotSeq]
    exact add_lt_add_left (pow2InvQ_succ_lt (k + 2)) (1 / 2)
  let f0 := ratBot 0 0
  let f1 := ratTop (1 / 4) 4
  let f2 := ratBot 0 8
  let f3 := ratTop 1 12
  let f4 := ratBot (ratBotSeq 0) 16
  have hsep01 : f0.kind ≠ f1.kind ∧ f0.first + 3 ≤ f1.first :=
    ⟨by rw [ratBot_kind, ratTop_kind]; decide, by rw [ratBot_first, ratTop_first]; omega⟩
  have hsep12 : f1.kind ≠ f2.kind ∧ f1.first + 3 ≤ f2.first :=
    ⟨by rw [ratTop_kind, ratBot_kind]; decide, by rw [ratTop_first, ratBot_first]; omega⟩
  have hsep23 : f2.kind ≠ f3.kind ∧ f2.first + 3 ≤ f3.first :=
    ⟨by rw [ratBot_kind, ratTop_kind]; decide, by rw [ratBot_first, ratTop_first]; omega⟩
  have hsep34 : f3.kind ≠ f4.kind ∧ f3.first + 3 ≤ f4.first :=
    ⟨by rw [ratTop_kind, ratBot_kind]; decide, by rw [ratTop_first, ratBot_first]; omega⟩
  let r0 : RetainedFractal Rat := ⟨f0, none, by simp⟩
  let r1 : RetainedFractal Rat := ⟨f1, some f0, by simpa using hsep01⟩
  let r2 : RetainedFractal Rat := ⟨f2, some f1, by simpa using hsep12⟩
  let r3 : RetainedFractal Rat := ⟨f3, some f2, by simpa using hsep23⟩
  let r4 : RetainedFractal Rat := ⟨f4, some f3, by simpa using hsep34⟩
  let b0 : Pen Rat := ⟨r0, r1, rfl⟩
  let b1 : Pen Rat := ⟨r1, r2, rfl⟩
  let b2 : Pen Rat := ⟨r2, r3, rfl⟩
  let pf : Pen Rat := ⟨r3, r4, rfl⟩
  let before : List (Pen Rat) := [b0, b1, b2]
  let tail := connectPivots r4 (ratSeqFracs ratTopSeq ratBotSeq 20 0 (M + 1))
  let after : List (Pen Rat) := pf :: tail
  have hfull : connectPivots r0 (f1 :: f2 :: f3 :: f4 :: ratSeqFracs ratTopSeq ratBotSeq 20 0 (M + 1)) = before ++ after := by
    rw [connectPivots_cons_of_sep r0 f1 _ hsep01,
        connectPivots_cons_of_sep r1 f2 _ hsep12,
        connectPivots_cons_of_sep r2 f3 _ hsep23,
        connectPivots_cons_of_sep r3 f4 _ hsep34]
    rfl
  have hr4_f : r4.pivot.first + 4 = 20 := by
    have : r4.pivot.first = 16 := ratBot_first _ _
    omega
  obtain ⟨ht_hg, ht_bd, ht_na, ht_up⟩ :=
    ratSeq_props ratTopSeq ratBotSeq hbt hbt1 h0 h1 (M + 1) 20 0 r4 (ratBot_kind _ _) (ratBot_extreme _ _) hr4_f
  have hsep_s : r4.pivot.kind ≠ (ratTop (ratTopSeq 0) 20).kind ∧
      r4.pivot.first + 3 ≤ (ratTop (ratTopSeq 0) 20).first := by
    have hk : r4.pivot.kind = .bottom := ratBot_kind _ _
    have hf : r4.pivot.first = 16 := ratBot_first _ _
    refine ⟨by rw [hk, ratTop_kind]; decide, by rw [hf, ratTop_first]; omega⟩
  have hsep_t : (ratTop (ratTopSeq 0) 20).kind ≠ (ratBot (ratBotSeq 1) 24).kind ∧
      (ratTop (ratTopSeq 0) 20).first + 3 ≤ (ratBot (ratBotSeq 1) 24).first := by
    refine ⟨by rw [ratTop_kind, ratBot_kind]; decide, by rw [ratTop_first, ratBot_first]; omega⟩
  let rs : RetainedFractal Rat := ⟨ratTop (ratTopSeq 0) 20, some r4.pivot, by simpa using hsep_s⟩
  let rt : RetainedFractal Rat := ⟨ratBot (ratBotSeq 1) 24, some rs.pivot, by simpa using hsep_t⟩
  let s : Pen Rat := ⟨r4, rs, rfl⟩
  let t : Pen Rat := ⟨rs, rt, rfl⟩
  let rest := connectPivots rt (ratSeqFracs ratTopSeq ratBotSeq 28 1 M)
  have ht_eq : tail = s :: t :: rest := by
    simp only [tail, ratSeqFracs]
    rw [connectPivots_cons_of_sep r4 _ _ hsep_s, connectPivots_cons_of_sep rs _ _ hsep_t]
  have hb0_dir : b0.dir = .up := by
    have : r0.pivot.kind = .bottom := ratBot_kind _ _; simp [b0, Pen.dir, this]
  have hb1_dir : b1.dir = .down := by
    have : r1.pivot.kind = .top := ratTop_kind _ _; simp [b1, Pen.dir, this]
  have hb2_dir : b2.dir = .up := by
    have : r2.pivot.kind = .bottom := ratBot_kind _ _; simp [b2, Pen.dir, this]
  have hpf_dir : pf.dir = .down := by
    have : r3.pivot.kind = .top := ratTop_kind _ _; simp [pf, Pen.dir, this]
  have hs_dir : s.dir = .up := by
    have : r4.pivot.kind = .bottom := ratBot_kind _ _; simp [s, Pen.dir, this]
  have ht_dir : t.dir = .down := by
    have : rs.pivot.kind = .top := ratTop_kind _ _; simp [t, Pen.dir, this]
  have hbot0 : ratBotSeq 0 = 3 / 4 := by decide +kernel
  have htop0 : ratTopSeq 0 = 1 := by decide +kernel
  have hbot1 : ratBotSeq 1 = 5 / 8 := by decide +kernel
  have hb0_st : b0.start.pivot.extreme = 0 := ratBot_extreme _ _
  have hb0_sp : b0.stop.pivot.extreme = 1 / 4 := ratTop_extreme _ _
  have hb1_st : b1.start.pivot.extreme = 1 / 4 := ratTop_extreme _ _
  have hb1_sp : b1.stop.pivot.extreme = 0 := ratBot_extreme _ _
  have hb2_st : b2.start.pivot.extreme = 0 := ratBot_extreme _ _
  have hb2_sp : b2.stop.pivot.extreme = 1 := ratTop_extreme _ _
  have hpf_st : pf.start.pivot.extreme = 1 := ratTop_extreme _ _
  have hpf_sp : pf.stop.pivot.extreme = 3 / 4 := by rw [← hbot0]; exact ratBot_extreme _ _
  have hs_st : s.start.pivot.extreme = 3 / 4 := by rw [← hbot0]; exact ratBot_extreme _ _
  have hs_sp : s.stop.pivot.extreme = 1 := by rw [← htop0]; exact ratTop_extreme _ _
  have ht_st : t.start.pivot.extreme = 1 := by rw [← htop0]; exact ratTop_extreme _ _
  have ht_sp : t.stop.pivot.extreme = 5 / 8 := by rw [← hbot1]; exact ratBot_extreme _ _
  have h0_14 : (0 : Rat) ≤ 1 / 4 := by decide +kernel
  have h0_1 : (0 : Rat) ≤ 1 := by decide +kernel
  have h34_1 : (3 / 4 : Rat) ≤ 1 := by decide +kernel
  have h58_1 : (5 / 8 : Rat) ≤ 1 := by decide +kernel
  have hb0_rng : b0.range = ⟨0, 1 / 4, by decide +kernel⟩ := by
    simp only [Pen.range, hb0_st, hb0_sp, min_eq_left h0_14, max_eq_right h0_14]
  have hb1_rng : b1.range = ⟨0, 1 / 4, by decide +kernel⟩ := by
    simp only [Pen.range, hb1_st, hb1_sp, min_eq_right h0_14, max_eq_left h0_14]
  have hb2_rng : b2.range = ⟨0, 1, by decide +kernel⟩ := by
    simp only [Pen.range, hb2_st, hb2_sp, min_eq_left h0_1, max_eq_right h0_1]
  have hpf_rng : pf.range = ⟨3 / 4, 1, by decide +kernel⟩ := by
    simp only [Pen.range, hpf_st, hpf_sp, min_eq_right h34_1, max_eq_left h34_1]
  have hs_rng : s.range = ⟨3 / 4, 1, by decide +kernel⟩ := by
    simp only [Pen.range, hs_st, hs_sp, min_eq_left h34_1, max_eq_right h34_1]
  have ht_rng : t.range = ⟨5 / 8, 1, by decide +kernel⟩ := by
    simp only [Pen.range, ht_st, ht_sp, min_eq_right h58_1, max_eq_left h58_1]
  have hch : (before ++ after).IsChain penLinks := by
    rw [← hfull]; exact connectPivots_isChain_links r0 _
  have hhg : ∀ d', penGeometry d' (before ++ after) := by
    intro d' p hp hd
    change p ∈ [b0, b1, b2] ++ pf :: tail at hp
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | rfl | hmem
    · exact penFits_of_advances d' b0 hd (by simp [advances, hb0_dir, hb0_st, hb0_sp])
    · exact penFits_of_advances d' b1 hd (by simp [advances, hb1_dir, hb1_st, hb1_sp])
    · exact penFits_of_advances d' b2 hd (by simp [advances, hb2_dir, hb2_st, hb2_sp])
    · exact penFits_of_advances d' pf hd (by simp [advances, hpf_dir, hpf_st, hpf_sp, (by decide +kernel : (3 / 4 : Rat) < 1)])
    · exact ht_hg d' p hmem hd
  have hbd : ∀ p ∈ before ++ after, (0 : Rat) ≤ p.range.lo ∧ p.range.hi ≤ 1 := by
    intro p hp
    change p ∈ [b0, b1, b2] ++ pf :: tail at hp
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | rfl | hmem
    · rw [hb0_rng]; exact ⟨le_rfl, by decide +kernel⟩
    · rw [hb1_rng]; exact ⟨le_rfl, by decide +kernel⟩
    · rw [hb2_rng]; exact ⟨le_rfl, le_rfl⟩
    · rw [hpf_rng]; exact ⟨by decide +kernel, le_rfl⟩
    · exact ht_bd p hmem
  have hseg : (segmentOfPens 0 none before).isSome = true := by
    have hov0 : overlapsList b0.range [b1.range, b2.range] := by
      rw [hb0_rng, hb1_rng, hb2_rng]; decide +kernel
    have hch0 : [b0, b1, b2].IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) :=
      List.isChain_cons_cons.mpr ⟨⟨by rw [hb0_dir, hb1_dir]; decide, rfl⟩,
        List.isChain_cons_cons.mpr ⟨⟨by rw [hb1_dir, hb2_dir]; decide, rfl⟩, List.isChain_singleton b2⟩⟩
    have hfwd0 : advances b0.dir b0.start.pivot.extreme b2.stop.pivot.extreme = true := by
      simp [advances, hb0_dir, hb0_st, hb2_sp]
    dsimp only [before, segmentOfPens]
    rw [dite_eq_left ⟨hov0, rfl, hch0, hfwd0⟩]
    rfl
  let l : FeatureElem Rat := ⟨b1.range, ⟨1, 1, Nat.le_refl _⟩⟩
  have hlast : (stdFeatureSeq .up (featureSeq .up before)).getLast? = some l := by
    simp [before, featureSeq, stdFeatureSeq, pushFeature, hb0_dir, hb1_dir, hb2_dir, l]
  have hov : overlapsList pf.range [s.range, t.range] := by
    rw [hpf_rng, hs_rng, ht_rng]; decide +kernel
  have hleft : advances .up l.range.hi pf.start.pivot.extreme = true := by
    simp only [l, hb1_rng, hpf_st, advances, ite_true, decide_eq_true_eq]
    decide +kernel
  have hgap : hasFeatureGap l ⟨pf.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩ := by
    left
    simp only [l, hb1_rng, hpf_rng, gapUp]
    decide +kernel
  have hnotadv : ∀ p ∈ s :: t :: rest, advances .up pf.start.pivot.extreme p.stop.pivot.extreme = false := by
    intro p hp
    rw [← ht_eq] at hp
    rw [hpf_st]
    exact ht_na p hp
  have hup_sd : ((tail.filter (fun p => p.dir == .up)).map Pen.range).IsChain Bar.strictDown := by
    rw [ht_up]
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, Bar.strictDown, Bar.strictUp]
    exact ⟨hbot_dec (0 + i), htop_dec (0 + i)⟩
  have hafter : after = pf :: s :: t :: rest := congrArg (pf :: ·) ht_eq
  have hbrk : ∀ cfg : SegRuleConfig, segmentBreak cfg .up before after = none := by
    intro cfg
    rw [hafter]
    unfold segmentBreak
    rw [hlast]
    dsimp only
    have hg1 : (decide (pf.dir = .up) || decide (s.dir ≠ .up) || decide (t.dir = .up) ||
        !decide (overlapsList pf.range [s.range, t.range])) = false := by
      simp only [hpf_dir, hs_dir, ht_dir, decide_eq_true hov]
      decide
    have hg2 : (!advances .up l.range.hi pf.start.pivot.extreme) = false := by simp [hleft]
    simp only [hg1, hg2, Bool.false_eq_true, ite_false, ite_true, hgap]
    have hobs := observe_secondFractal_strictDown_none pf.start.pivot.extreme pf.stop.pivot.extreme
      (before.length + 1) [⟨pf.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩] [] false
      (s :: t :: rest) (by simp) (by simp) (by rw [← ht_eq]; exact hup_sd)
    by_cases hmain : cfg = .main
    · rw [ite_eq_left hmain]; exact hobs.1
    · rw [ite_eq_right hmain]
      simp only [reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
      exact hobs.2
  have hstack : (fm33Case2SecondStack .up after).length = M + 1 := by
    unfold fm33Case2SecondStack
    rw [List.length_reverse, foldl_pushFeature_map_range]
    have hfilt : (after.filter (fun p => p.dir == .up)).map Pen.range =
        (tail.filter (fun p => p.dir == .up)).map Pen.range := by
      show ((pf :: tail).filter (fun p => p.dir == .up)).map Pen.range = _
      simp [hpf_dir]
    rw [hfilt]
    have hlen := strictDown_foldl_pushFeature_len _ [] hup_sd (by simp)
    rw [hlen, ht_up]
    simp
  exact ⟨before, after, hch, hhg, hbd, rfl, hseg,
    ⟨l, pf, s, t, rest, hlast, hafter, hov, hleft, hgap, hnotadv⟩,
    hbrk, hstack⟩

end

/-! ## 第 5 项补齐：非主配置燃料无关确定性、破坏与后继线段充要关系、带前提三笔重叠引理 -/

private theorem segmentBreak_nonmain_some_props {cfg : SegRuleConfig} (hnm : cfg ≠ .main)
    {d : Dir} {before after : List (Pen P)} {k : SegTermKind}
    (h : segmentBreak cfg d before after = some k) :
    ∃ f s t rest,
      after = f :: s :: t :: rest ∧
      f.dir ≠ d ∧ s.dir = d ∧ t.dir ≠ d ∧
      overlapsList f.range [s.range, t.range] ∧
      advances d f.start.pivot.extreme s.stop.pivot.extreme = false := by
  unfold segmentBreak at h
  cases hlast : (stdFeatureSeq d (featureSeq d before)).getLast? with
  | none => simp [hlast] at h
  | some l =>
    rw [hlast] at h
    cases after with
    | nil => simp at h
    | cons f r1 =>
      cases r1 with
      | nil => simp at h
      | cons s r2 =>
        cases r2 with
        | nil => simp at h
        | cons t rest =>
          dsimp only at h
          by_cases hg1 : (decide (f.dir = d) || decide (s.dir ≠ d) || decide (t.dir = d) ||
              !decide (overlapsList f.range [s.range, t.range])) = true
          · rw [ite_eq_left hg1] at h; contradiction
          rw [ite_eq_right hg1] at h
          by_cases hg2 : (!advances d (if d = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
          · rw [ite_eq_left hg2] at h; contradiction
          rw [ite_eq_right hg2, ite_eq_right hnm] at h
          have hfdir : f.dir ≠ d := by intro heq; apply hg1; simp [heq]
          have hsdir : s.dir = d := by by_contra hne; apply hg1; simp [hne]
          have htdir : t.dir ≠ d := by intro heq; apply hg1; simp [heq]
          have hov : overlapsList f.range [s.range, t.range] := by
            by_contra hno; apply hg1; simp only [decide_eq_false hno, Bool.not_false, Bool.or_true]
          have hs_not : advances d f.start.pivot.extreme s.stop.pivot.extreme = false := by
            by_contra htrue
            have hadv : advances d f.start.pivot.extreme s.stop.pivot.extreme = true := by
              cases h1 : advances d f.start.pivot.extreme s.stop.pivot.extreme <;> simp_all
            set mode := if hasFeatureGap l ⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩
              then SegTermKind.secondFractal else SegTermKind.noGap
            by_cases hc : (decide (mode = .noGap) && decide (cfg.breakConfirm = .anyThreePens)) = true
            · rw [ite_eq_left hc] at h
              simp [hadv] at h
            · rw [ite_eq_right hc] at h
              rw [fm33_observeBreak_no_revive_after_advance d mode f.start.pivot.extreme
                f.stop.pivot.extreme (before.length + 1) _ _ _ _ s (t :: rest) hadv] at h
              contradiction
          exact ⟨f, s, t, rest, rfl, hfdir, hsdir, htdir, hov, hs_not⟩

private theorem nextSegment_nonmain_spec_full {cfg : SegRuleConfig} (hnm : cfg ≠ .main)
    {i : Nat} {l : List (Pen P)} {s : Segment P} (h : nextSegment cfg i l = some s) :
    s.firstPen = i ∧ l.head? = some s.a ∧
    (s.endedBy.isSome = true →
      ∃ f s0 t0 rest,
        l.drop (3 + s.more.length) = f :: s0 :: t0 :: rest ∧
        f.dir ≠ s.a.dir ∧ s0.dir = s.a.dir ∧ t0.dir ≠ s.a.dir ∧
        overlapsList f.range [s0.range, t0.range] ∧
        advances s.a.dir f.start.pivot.extreme s0.stop.pivot.extreme = false) := by
  cases l with
  | nil => simp [nextSegment] at h
  | cons p ps =>
    unfold nextSegment at h
    dsimp only at h
    rw [ite_eq_right hnm] at h
    generalize e : List.findSome? _ _ = ans at h
    cases ans with
    | none =>
      simp only [Option.orElse_none] at h
      obtain ⟨n, _, hn⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨hc, hfp, hr⟩ := segmentOfPens_spec hn
      have hp : p = s.a := by
        cases n with
        | zero => simp at hc
        | succ n => simpa using (congrArg List.head? hc)
      exact ⟨hfp, by simp [hp], by simp [hr]⟩
    | some y =>
      change some y = some s at h
      cases h
      obtain ⟨n, _, hn⟩ := List.exists_of_findSome?_eq_some e
      by_cases hext : (decide (cfg.pivot = .extremeVertex) && !isExtremeVertex p.dir ((p :: ps).take n)) = true
      · rw [ite_eq_left hext] at hn; contradiction
      rw [ite_eq_right hext] at hn
      cases hk : segmentBreak cfg p.dir ((p :: ps).take n) ((p :: ps).drop n) with
      | none => rw [hk] at hn; contradiction
      | some rk =>
        rw [hk] at hn
        obtain ⟨hc, hfp, _⟩ := segmentOfPens_spec hn
        obtain ⟨f, s0, t0, rest, hd, hfdir, hsdir, htdir, hov, hs_not⟩ :=
          segmentBreak_nonmain_some_props hnm hk
        have hp : p = s.a := by
          cases n with
          | zero => simp at hc
          | succ n => simpa using (congrArg List.head? hc)
        have hlen := congrArg List.length hc
        simp only [List.length_take, List.length_cons] at hlen
        have hlt : n < (p :: ps).length := by
          by_contra hge
          have hge' : (p :: ps).length ≤ n := Nat.le_of_not_lt hge
          rw [List.drop_eq_nil_iff.mpr hge'] at hd
          contradiction
        have hneq : n = 3 + s.more.length := by
          simp only [List.length_cons] at hlt
          omega
        refine ⟨hfp, by simp [hp], fun _ => ⟨f, s0, t0, rest, by simpa [hneq] using hd,
          hp ▸ hfdir, hp ▸ hsdir, hp ▸ htdir, hov, hp ▸ hs_not⟩⟩

private theorem nextSegment_nonmain_isSome_of_triple (cfg : SegRuleConfig) (hnm : cfg ≠ .main)
    (i : Nat) (f s0 t0 : Pen P) (rest : List (Pen P))
    (ch : (f :: s0 :: t0 :: rest).IsChain penLinks)
    (hg : ∀ d', penGeometry d' (f :: s0 :: t0 :: rest))
    (hpos : ∀ p ∈ f :: s0 :: t0 :: rest, p.range.lo < p.range.hi)
    (hov : overlapsList f.range [s0.range, t0.range])
    (hnot : advances f.dir.flip f.start.pivot.extreme s0.stop.pivot.extreme = false) :
    (nextSegment cfg i (f :: s0 :: t0 :: rest)).isSome = true := by
  have hfs := (List.isChain_cons_cons.mp ch).1
  have hst := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp ch).2).1
  have hfd_ne : f.dir ≠ s0.dir := pen_dir_ne_of_link hfs
  have hst_ne : s0.dir ≠ t0.dir := pen_dir_ne_of_link hst
  have hft_dir : t0.dir = f.dir := by
    cases hf : f.dir <;> cases hs : s0.dir <;> cases ht : t0.dir <;> simp_all
  have hst_pt : s0.stop.pivot.extreme = t0.start.pivot.extreme := congrArg LocalFractal.extreme hst
  have ht_pos : t0.range.lo < t0.range.hi := hpos t0 (by simp)
  have hfwd : advances f.dir f.start.pivot.extreme t0.stop.pivot.extreme = true := by
    cases hf : f.dir with
    | up =>
      have ht_up : t0.dir = .up := hft_dir.trans hf
      have hfit := hg .down t0 (by simp) (by simp [ht_up])
      simp only [penFits, penNear, penFar, reduceCtorEq, ite_false] at hfit
      simp only [hf, Dir.flip, advances, reduceCtorEq, ite_false, decide_eq_false_iff_not, not_lt] at hnot
      simp only [advances, ite_true, decide_eq_true_eq]
      rw [hfit.1, hfit.2] at ht_pos
      exact lt_of_le_of_lt (hst_pt ▸ hnot) ht_pos
    | down =>
      have ht_dn : t0.dir = .down := hft_dir.trans hf
      have hfit := hg .up t0 (by simp) (by simp [ht_dn])
      simp only [penFits, penNear, penFar, ite_true] at hfit
      simp only [hf, Dir.flip, advances, ite_true, decide_eq_false_iff_not, not_lt] at hnot
      simp only [advances, reduceCtorEq, ite_false, decide_eq_true_eq]
      rw [hfit.1, hfit.2] at ht_pos
      exact lt_of_lt_of_le ht_pos (hst_pt ▸ hnot)
  have hseg3 : (segmentOfPens i none [f, s0, t0]).isSome = true := by
    have hch3 : [f, s0, t0].IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) :=
      List.isChain_cons_cons.mpr ⟨⟨hfd_ne, hfs⟩,
        List.isChain_cons_cons.mpr ⟨⟨hst_ne, hst⟩, List.isChain_singleton t0⟩⟩
    dsimp only [segmentOfPens]
    rw [dite_eq_left ⟨hov, rfl, hch3, hfwd⟩]
    rfl
  unfold nextSegment
  dsimp only
  rw [ite_eq_right hnm]
  cases hconf : List.findSome? _ _ with
  | some s => simp
  | none =>
    simp only [Option.orElse_none]
    cases h2 : (((List.range (((f :: s0 :: t0 :: rest).length - 1) / 2)).map (fun n => 3 + 2 * n)).reverse.findSome?
        (fun n => segmentOfPens i none ((f :: s0 :: t0 :: rest).take n))) with
    | some _ => rfl
    | none =>
      exfalso
      have hmem3 : 3 ∈ ((List.range (((f :: s0 :: t0 :: rest).length - 1) / 2)).map (fun n => 3 + 2 * n)).reverse := by
        rw [List.mem_reverse, List.mem_map]
        refine ⟨0, List.mem_range.mpr ?_, by omega⟩
        simp only [List.length_cons]
        omega
      have h3none := List.findSome?_eq_none_iff.mp h2 3 hmem3
      have htk3 : (f :: s0 :: t0 :: rest).take 3 = [f, s0, t0] := rfl
      rw [htk3] at h3none
      simp [h3none] at hseg3

private theorem walk_nonmain_confirmed_iff_succ (cfg : SegRuleConfig) (hnm : cfg ≠ .main) :
    ∀ (fuel i : Nat) (rest : List (Pen P)),
      rest.length ≤ fuel →
      rest.IsChain penLinks →
      (∀ d', penGeometry d' rest) →
      (∀ p ∈ rest, p.range.lo < p.range.hi) →
      let ss := segmentTrace.walk cfg i rest fuel
      (∀ s ∈ ss.head?, s.firstPen = i ∧ rest.head? = some s.a) ∧
      ∀ (j : Nat) (s : Segment P), ss[j]? = some s →
        (s.endedBy.isSome = true ↔
          ∃ s' : Segment P,
            ss[j + 1]? = some s' ∧
            s.firstPen + 3 + s.more.length = s'.firstPen ∧
            s.a.dir ≠ s'.a.dir) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i rest hfuel _ _ _
    simp [segmentTrace.walk]
  | succ f ih =>
    intro i rest hfuel ch hg hpos
    unfold segmentTrace.walk
    cases hns : nextSegment cfg i rest with
    | none => simp
    | some s0 =>
      obtain ⟨hfp0, hhd0, hconf0⟩ := nextSegment_nonmain_spec_full hnm hns
      dsimp only
      by_cases hend0 : s0.endedBy.isSome = true
      · rw [ite_eq_left hend0]
        obtain ⟨fp, sp, tp, tl, hdrop, hfdir, hsdir, htdir, hov, hs_not⟩ := hconf0 hend0
        have hdrop_ch : (rest.drop (3 + s0.more.length)).IsChain penLinks := ch.drop _
        have hdrop_hg : ∀ d', penGeometry d' (rest.drop (3 + s0.more.length)) :=
          fun d' p hp => hg d' p (List.mem_of_mem_drop hp)
        have hdrop_pos : ∀ p ∈ rest.drop (3 + s0.more.length), p.range.lo < p.range.hi :=
          fun p hp => hpos p (List.mem_of_mem_drop hp)
        have hdrop_len : (rest.drop (3 + s0.more.length)).length ≤ f := by
          simp only [List.length_drop]
          omega
        obtain ⟨hrec_hd, hrec_iff⟩ := ih (i + (3 + s0.more.length)) (rest.drop (3 + s0.more.length))
          hdrop_len hdrop_ch hdrop_hg hdrop_pos
        have hf_flip : fp.dir.flip = s0.a.dir := by
          cases h1 : fp.dir <;> cases h2 : s0.a.dir <;> simp_all [Dir.flip]
        have hnext_some : (nextSegment cfg (i + (3 + s0.more.length)) (rest.drop (3 + s0.more.length))).isSome = true := by
          rw [hdrop]
          exact nextSegment_nonmain_isSome_of_triple cfg hnm _ fp sp tp tl
            (hdrop ▸ hdrop_ch) (hdrop ▸ hdrop_hg) (hdrop ▸ hdrop_pos) hov (by rwa [hf_flip])
        have hf_pos : 1 ≤ f := by
          have : (rest.drop (3 + s0.more.length)).length = tl.length + 3 := by rw [hdrop]; simp
          omega
        have hrec_ne : segmentTrace.walk cfg (i + (3 + s0.more.length)) (rest.drop (3 + s0.more.length)) f ≠ [] := by
          cases hf' : f with
          | zero => omega
          | succ f' =>
            unfold segmentTrace.walk
            cases hn2 : nextSegment cfg (i + (3 + s0.more.length)) (rest.drop (3 + s0.more.length)) with
            | none => simp [hn2] at hnext_some
            | some s1 =>
              dsimp only
              split <;> simp
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
          subst hx
          exact ⟨hfp0, hhd0⟩
        · intro j s hs
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
            subst hs
            constructor
            · intro _
              cases htl : segmentTrace.walk cfg (i + (3 + s0.more.length)) (rest.drop (3 + s0.more.length)) f with
              | nil => exact absurd htl hrec_ne
              | cons s1 ss1 =>
                rw [htl] at hrec_hd
                obtain ⟨hfp1, hhd1⟩ := hrec_hd s1 (by simp)
                rw [hdrop] at hhd1
                have hfa1 : fp = s1.a := Option.some.inj (by simpa using hhd1)
                exact ⟨s1, by simp, by omega, by rw [← hfa1]; exact hfdir.symm⟩
            · intro _; exact hend0
          | succ j' =>
            simp only [List.getElem?_cons_succ] at hs ⊢
            exact hrec_iff j' s hs
      · rw [ite_eq_right hend0]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
          subst hx
          exact ⟨hfp0, hhd0⟩
        · intro j s hs
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
            subst hs
            simp [hend0]
          | succ j' =>
            simp at hs

public section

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
  have htr : segmentTrace cfg pens start =
      segmentTrace.walk cfg start (pens.drop start) (pens.drop start).length := by
    simp [segmentTrace, hnm]
  rw [htr] at hs ⊢
  exact (walk_nonmain_confirmed_iff_succ cfg hnm (pens.drop start).length start (pens.drop start)
    (Nat.le_refl _) (ch.drop start) (fun d' p hp => hg d' p (List.mem_of_mem_drop hp))
    (fun p hp => hpos p (List.mem_of_mem_drop hp))).2 j s hs

end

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

/-! ## 第 7 项：累积确认时钟与有限延迟读数 -/

private theorem segmentOfPens_endedBy_eq (firstPen : Nat) (endedBy : Option SegTermKind)
    (ps : List (Pen P)) (s : Segment P)
    (h : segmentOfPens firstPen endedBy ps = some s) :
    s.endedBy = endedBy := by
  cases ps with
  | nil => simp [segmentOfPens] at h
  | cons a r1 =>
    cases r1 with
    | nil => simp [segmentOfPens] at h
    | cons b r2 =>
      cases r2 with
      | nil => simp [segmentOfPens] at h
      | cons c more =>
        simp only [segmentOfPens] at h
        split_ifs at h with hc
        simp only [Option.some.injEq] at h
        rw [← h]

private theorem fm33ConfirmedWithClock_go_map_fst_eq (orig : List (Pen P)) :
    ∀ (fuel : Nat) (pos : Nat → Nat) (rest : List (Pen P)) (prevCum : Nat),
      (fm33ConfirmedWithClock.go orig pos rest fuel prevCum).map Prod.fst =
        (segmentTrace.walkMain orig pos rest fuel).filter fun s => s.endedBy.isSome
  | 0, _, _, _ => rfl
  | fuel + 1, pos, rest, prevCum => by
    unfold fm33ConfirmedWithClock.go segmentTrace.walkMain
    cases hw : rest.inits.findSome? atTimeMain with
    | none =>
      dsimp only
      cases (List.map (fun n => 3 + 2 * n) (List.range ((rest.length - 1) / 2))).reverse.findSome? (fun n =>
          match segmentOfPens 0 none (rest.take n) with
          | some _ => some n
          | none => none) with
      | none => rfl
      | some n =>
        dsimp only
        cases hs : segmentOfPens (pos 0) none ((orig.drop (pos 0)).take (pos n - pos 0)) with
        | none => rfl
        | some s =>
          have hend := segmentOfPens_endedBy_eq _ none _ s hs
          simp [hend]
    | some tup =>
      rcases tup with ⟨n, r, k, head, extra⟩
      dsimp only
      set tail := head :: (rest.drop (n + 1)).drop extra
      set res := if r = .noGap then editConfirmOnce (k - extra) tail else (tail, 0)
      set pos' := fun v =>
        pos (n + v + (if 0 < v then extra else 0) + (if k - extra < v then res.2 else 0))
      have hih := fm33ConfirmedWithClock_go_map_fst_eq orig fuel pos' res.1 (max prevCum (pos (n + k)))
      cases hs : segmentOfPens (pos 0) (some r) ((orig.drop (pos 0)).take (pos n - pos 0)) with
      | none => exact hih
      | some s =>
        have hend := segmentOfPens_endedBy_eq _ (some r) _ s hs
        simp only [List.map_cons, List.filter_cons, hend, Option.isSome_some, ite_true]
        exact congrArg (s :: ·) hih

private def fm33WinKey (w : WorkWin P) : Nat × SegTermKind × Nat × Pen P × Nat :=
  (w.size, w.row.seg.endedBy.getD .noGap, w.row.confirmIdx.getD 0, w.cut.head, w.cut.extra)

private theorem findSome?_map_comm' {α β γ : Type _} (f : α → Option β) (g : β → γ) (l : List α) :
    l.findSome? (fun x => (f x).map g) = (l.findSome? f).map g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.findSome?_cons]
    cases f a with
    | none => exact ih
    | some b => rfl

private theorem atTimeMain_eq_map_modelAtTime' (ps : List (Pen P)) :
    atTimeMain ps = (modelAtTime 0 0 ps).map fm33WinKey := by
  unfold atTimeMain modelAtTime
  cases ps with
  | nil => rfl
  | cons a rest =>
    dsimp only
    rw [← findSome?_map_comm']
    congr 1
    funext n
    cases segmentBreak .main a.dir ((a :: rest).take n) ((a :: rest).drop n) with
    | none => rfl
    | some r =>
      dsimp only
      cases hs : segmentOfPens 0 (some r) ((a :: rest).take n) with
      | none => rfl
      | some s =>
        have hend : s.endedBy = some r := segmentOfPens_endedBy_eq 0 (some r) _ s hs
        cases (a :: rest).drop n with
        | nil => rfl
        | cons f tl =>
          dsimp only
          by_cases hr : r = .noGap
          · rw [ite_eq_left hr, ite_eq_left hr]
            unfold modelCutAt
            dsimp only
            by_cases hj : markFirstAbsorb a.dir f.start.pivot.extreme f.stop.pivot.extreme
                f.stop.pivot.extreme 1 0 (tl.take tl.length) = 0
            · rw [ite_eq_left hj, ite_eq_left hj]
              dsimp only [Option.map, fm33WinKey]; rw [hend]; rfl
            · rw [ite_eq_right hj, ite_eq_right hj]
              cases (f :: tl)[markFirstAbsorb a.dir f.start.pivot.extreme f.stop.pivot.extreme
                  f.stop.pivot.extreme 1 0 (tl.take tl.length)]? with
              | none => rfl
              | some p =>
                dsimp only
                cases splicePen? f p with
                | none => rfl
                | some g => dsimp only [Option.map, fm33WinKey]; rw [hend]; rfl
          · rw [ite_eq_right hr, ite_eq_right hr]
            dsimp only [Option.map, fm33WinKey]; rw [hend]; rfl

private theorem winnerMain_eq_map_modelWinner' (ps : List (Pen P)) :
    ps.inits.findSome? atTimeMain = (modelWinner 0 0 ps).map fm33WinKey := by
  unfold modelWinner
  have hfun : (atTimeMain : List (Pen P) → _) = fun x => (modelAtTime 0 0 x).map fm33WinKey :=
    funext atTimeMain_eq_map_modelAtTime'
  rw [hfun]
  exact findSome?_map_comm' _ _ _

private theorem go_clock_ge (orig : List (Pen P)) :
    ∀ (fuel : Nat) (pos : Nat → Nat) (rest : List (Pen P)) (prevCum : Nat),
      ∀ p ∈ fm33ConfirmedWithClock.go orig pos rest fuel prevCum, prevCum ≤ p.2
  | 0, _, _, _, _, hp => by simp [fm33ConfirmedWithClock.go] at hp
  | fuel + 1, pos, rest, prevCum, p, hp => by
    unfold fm33ConfirmedWithClock.go at hp
    cases hw : rest.inits.findSome? atTimeMain with
    | none => rw [hw] at hp; simp at hp
    | some tup =>
      rcases tup with ⟨n, r, k, head, extra⟩
      rw [hw] at hp
      dsimp only at hp
      set cIdx := max prevCum (pos (n + k))
      set tail := head :: (rest.drop (n + 1)).drop extra
      set res := if r = .noGap then editConfirmOnce (k - extra) tail else (tail, 0)
      set pos' := fun v =>
        pos (n + v + (if 0 < v then extra else 0) + (if k - extra < v then res.2 else 0))
      have hge : prevCum ≤ cIdx := Nat.le_max_left _ _
      cases hs : segmentOfPens (pos 0) (some r) ((orig.drop (pos 0)).take (pos n - pos 0)) with
      | none =>
        rw [hs] at hp
        exact Nat.le_trans hge (go_clock_ge orig fuel pos' res.1 cIdx p hp)
      | some s =>
        rw [hs] at hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hge
        · exact Nat.le_trans hge (go_clock_ge orig fuel pos' res.1 cIdx p hp')

private theorem go_filter_eq_nil_of_gt (orig : List (Pen P)) (pos : Nat → Nat) (rest : List (Pen P))
    (fuel prevCum i : Nat) (hgt : i < prevCum) :
    (fm33ConfirmedWithClock.go orig pos rest fuel prevCum).filter (fun p => decide (p.2 ≤ i)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp hle
  have hge := go_clock_ge orig fuel pos rest prevCum p hp
  have hle' : p.2 ≤ i := of_decide_eq_true hle
  omega

private theorem go_filter_eq_nil_of_pos_gt (orig : List (Pen P)) (pos : Nat → Nat) (rest : List (Pen P))
    (fuel prevCum i : Nat)
    (hwin : ∀ w, modelWinner 0 0 rest = some w → i < pos (w.size + w.row.confirmIdx.getD 0)) :
    (fm33ConfirmedWithClock.go orig pos rest fuel prevCum).filter (fun p => decide (p.2 ≤ i)) = [] := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    unfold fm33ConfirmedWithClock.go
    rw [winnerMain_eq_map_modelWinner']
    cases hw : modelWinner 0 0 rest with
    | none => rfl
    | some w =>
      dsimp only [Option.map_some, fm33WinKey]
      have hgt_pos : i < pos (w.size + w.row.confirmIdx.getD 0) := hwin w hw
      have hgt_c : i < max prevCum (pos (w.size + w.row.confirmIdx.getD 0)) :=
        Nat.lt_of_lt_of_le hgt_pos (Nat.le_max_right _ _)
      cases segmentOfPens (pos 0) (some (w.row.seg.endedBy.getD .noGap))
          ((orig.drop (pos 0)).take (pos w.size - pos 0)) with
      | none => exact go_filter_eq_nil_of_gt orig _ _ fuel _ i hgt_c
      | some s =>
        simp only [List.filter_cons, decide_eq_false_iff_not.mpr (Nat.not_le_of_lt hgt_c),
          Bool.false_eq_true, ite_false]
        exact go_filter_eq_nil_of_gt orig _ _ fuel _ i hgt_c

private theorem modelWinner_size_add_k_ge_of_prefix_none {xs ys : List (Pen P)} {w : WorkWin P}
    (hp : xs <+: ys) (hnone : modelWinner 0 0 xs = none) (hy : modelWinner 0 0 ys = some w) :
    xs.length ≤ w.size + w.row.confirmIdx.getD 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, r, k, t, ht_le, ht_eq, hat, _, _, _, _, hci, _⟩ :=
    modelWinner_base_props ys w hy
  rw [hci, Option.getD_some]
  by_contra hlt
  push Not at hlt
  have ht_le_xs : t ≤ xs.length := by omega
  obtain ⟨z, rfl⟩ := hp
  have htake : (xs ++ z).take t = xs.take t := List.take_append_of_le_length ht_le_xs
  rw [htake] at hat
  have hmem : xs.take t ∈ xs.inits := (List.mem_inits _ _).mpr (List.take_prefix t xs)
  have hnone' := (List.findSome?_eq_none_iff.mp hnone) (xs.take t) hmem
  rw [hat] at hnone'
  contradiction

private theorem sweep1_dichotomy_exact (a : Pen P) (xs z : List (Pen P)) :
    modelSweep1 a (xs ++ z) = modelSweep1 a xs ∨
      xs = [] ∨
      ∃ x y z' g, xs = [x] ∧ z = y :: z' ∧
        a.range.contains y.range ∧ splicePen? a y = some g ∧
        modelSweep1 a (xs ++ z) = ⟨g, 2⟩ := by
  cases xs with
  | nil => exact Or.inr (Or.inl rfl)
  | cons x rs =>
    cases rs with
    | cons b bs => exact Or.inl rfl
    | nil =>
      cases z with
      | nil => exact Or.inl rfl
      | cons y zs =>
        simp only [List.cons_append, List.nil_append, modelSweep1]
        by_cases hinc : a.range.contains y.range
        · rw [ite_eq_left hinc]
          cases hsp : splicePen? a y with
          | none => exact Or.inl rfl
          | some g => exact Or.inr (Or.inr ⟨x, y, zs, g, rfl, rfl, hinc, hsp, by simp⟩)
        · rw [ite_eq_right hinc]; exact Or.inl rfl

private theorem go_take_eq_filter (origX origY : List (Pen P)) (i : Nat)
    (horig : ∀ s0 e0, e0 ≤ i → (origX.drop s0).take (e0 - s0) = (origY.drop s0).take (e0 - s0)) :
    ∀ (fuelX fuelY : Nat) (pos : Nat → Nat) (xs ys : List (Pen P)) (prevCum : Nat),
      xs <+: ys →
      fuelX ≤ fuelY →
      xs.length ≤ fuelX →
      prevCum ≤ i →
      ys.IsChain penLinks →
      (∀ d', penGeometry d' ys) →
      (∀ v < xs.length, pos v ≤ i) →
      (∀ v, xs.length ≤ v → i < pos v) →
      fm33ConfirmedWithClock.go origX pos xs fuelX prevCum =
        (fm33ConfirmedWithClock.go origY pos ys fuelY prevCum).filter (fun p => decide (p.2 ≤ i))
  | 0, fuelY, pos, xs, ys, prevCum, _, _, hlenX, _, _, _, _, hpos_gt => by
    have hxs_nil : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlenX)
    subst hxs_nil
    symm
    exact go_filter_eq_nil_of_pos_gt origY pos ys fuelY prevCum i fun w _ => hpos_gt _ (Nat.zero_le _)
  | fuelX + 1, fuelY, pos, xs, ys, prevCum, hp, hf, hlenX, hprev, chY, hgY, hpos_le, hpos_gt => by
    cases fuelY with
    | zero => omega
    | succ fuelY =>
      cases hwx : modelWinner 0 0 xs with
      | none =>
        have hlhs : fm33ConfirmedWithClock.go origX pos xs (fuelX + 1) prevCum = [] := by
          unfold fm33ConfirmedWithClock.go
          rw [winnerMain_eq_map_modelWinner', hwx]; rfl
        rw [hlhs]
        symm
        exact go_filter_eq_nil_of_pos_gt origY pos ys (fuelY + 1) prevCum i fun w hwy =>
          hpos_gt _ (modelWinner_size_add_k_ge_of_prefix_none hp hwx hwy)
      | some w =>
        unfold fm33ConfirmedWithClock.go
        rw [winnerMain_eq_map_modelWinner', winnerMain_eq_map_modelWinner', hwx]
        have hip : xs.inits <+: ys.inits := by obtain ⟨z, rfl⟩ := hp; simp
        have hwy : modelWinner 0 0 ys = some w := hip.findSome?_eq_some hwx
        rw [hwy]
        dsimp only [Option.map_some, fm33WinKey]
        have chX : xs.IsChain penLinks := by obtain ⟨z, rfl⟩ := hp; exact (List.isChain_append.mp chY).1
        have hgX : ∀ d', penGeometry d' xs := fun d' q hq => hgY d' q (hp.mem hq)
        obtain ⟨h3, _, hn3, _, _, _, a, f, s0, t0, rest, r, k, t,
          ht_le, ht_eq, _, _, _, _, hend, hci, hdrop_ps, hf_dir, _, hk_ge, hkle, hcase⟩ :=
          modelWinner_extract xs w chX hgX hwx
        have hex_le_k : w.cut.extra ≤ k := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, k', _, _, _, _, _, _, _, _, hci', _, _, _, _, _, hex, _⟩ :=
            modelWinner_base_props xs w hwx
          rw [hci] at hci'
          have : k = k' := Option.some.inj hci'
          omega
        simp only [hend, hci, Option.getD_some]
        have hnk_lt : w.size + k < xs.length := by omega
        have hn_lt : w.size < xs.length := by omega
        have hpos_nk : pos (w.size + k) ≤ i := hpos_le _ hnk_lt
        have hpos_n : pos w.size ≤ i := hpos_le _ hn_lt
        have hc_le : max prevCum (pos (w.size + k)) ≤ i := Nat.max_le.mpr ⟨hprev, hpos_nk⟩
        have hslice_eq : (origX.drop (pos 0)).take (pos w.size - pos 0) =
            (origY.drop (pos 0)).take (pos w.size - pos 0) := horig (pos 0) (pos w.size) hpos_n
        have htail_eq :
            fm33ConfirmedWithClock.go origX
              (fun v => pos (w.size + v + (if 0 < v then w.cut.extra else 0) +
                (if k - w.cut.extra < v then
                  (if r = .noGap then editConfirmOnce (k - w.cut.extra) (w.cut.head :: (xs.drop (w.size + 1)).drop w.cut.extra)
                   else (w.cut.head :: (xs.drop (w.size + 1)).drop w.cut.extra, 0)).2
                else 0)))
              (if r = .noGap then editConfirmOnce (k - w.cut.extra) (w.cut.head :: (xs.drop (w.size + 1)).drop w.cut.extra)
               else (w.cut.head :: (xs.drop (w.size + 1)).drop w.cut.extra, 0)).1
              fuelX (max prevCum (pos (w.size + k))) =
            (fm33ConfirmedWithClock.go origY
              (fun v => pos (w.size + v + (if 0 < v then w.cut.extra else 0) +
                (if k - w.cut.extra < v then
                  (if r = .noGap then editConfirmOnce (k - w.cut.extra) (w.cut.head :: (ys.drop (w.size + 1)).drop w.cut.extra)
                   else (w.cut.head :: (ys.drop (w.size + 1)).drop w.cut.extra, 0)).2
                else 0)))
              (if r = .noGap then editConfirmOnce (k - w.cut.extra) (w.cut.head :: (ys.drop (w.size + 1)).drop w.cut.extra)
               else (w.cut.head :: (ys.drop (w.size + 1)).drop w.cut.extra, 0)).1
              fuelY (max prevCum (pos (w.size + k)))).filter (fun p => decide (p.2 ≤ i)) := by
          obtain ⟨zY, hzY⟩ := hp
          have hdrop_nX : xs.drop w.size = f :: xs.drop (w.size + 1) := by
            have htl := congrArg List.tail hdrop_ps
            simp only [List.tail_drop, List.tail_cons] at htl
            rw [hdrop_ps, htl]
          have hrawY_eq : ys.drop (w.size + 1) = xs.drop (w.size + 1) ++ zY := by
            rw [← hzY]; exact List.drop_append_of_le_length (by omega)
          have hdrop_nY : ys.drop w.size = f :: ys.drop (w.size + 1) := by
            have h1 : ys.drop w.size = xs.drop w.size ++ zY := by
              rw [← hzY, List.drop_append_of_le_length (by omega)]
            rw [h1, hdrop_nX, List.cons_append, hrawY_eq]
          have ch_fullY : (f :: ys.drop (w.size + 1)).IsChain penLinks := hdrop_nY ▸ chY.drop w.size
          have hg_fullY : ∀ d', penGeometry d' (f :: ys.drop (w.size + 1)) := fun d' q hq =>
            hgY d' q (List.mem_of_mem_drop (hdrop_nY.symm ▸ hq))
          rcases hcase with ⟨rfl, hcek, hcut_X, hland_X, mid', sL, tL, tailX, happly_X, hj_eq, _,
              hskL, hs_not, hs_dir, ht_dir, hs_stop, hch_redX, hhg_redX⟩ | ⟨hne, hceq⟩
          · simp only [ite_true]
            have hland_Y : landIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1
                (ys.drop (w.size + 1)) = some k := by
              rw [hrawY_eq]; exact landIdx_append a.dir _ _ _ 1 k _ _ hland_X
            have hcut_Y : modelCutAt a.dir f (ys.drop (w.size + 1)) k = some w.cut := by
              have htake_eq : (ys.drop (w.size + 1)).take k = (xs.drop (w.size + 1)).take k := by
                rw [hrawY_eq, List.take_append_of_le_length (by simp [List.length_drop]; omega)]
              have hcut_tk : modelCutAt a.dir f ((xs.drop (w.size + 1)).take k) k = some w.cut := by
                have hdrop_t : modelCutAt a.dir f (xs.drop (w.size + 1)) k = some w.cut := hcut_X
                have hlen_x : (xs.drop (w.size + 1)).length ≥ k := by simp [List.length_drop]; omega
                unfold modelCutAt at hdrop_t ⊢
                simp only [List.take_take, Nat.min_self]
                set j := markFirstAbsorb a.dir f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0
                    ((xs.drop (w.size + 1)).take k)
                by_cases hj0 : j = 0
                · rw [ite_eq_left hj0] at hdrop_t ⊢; exact hdrop_t
                · rw [ite_eq_right hj0] at hdrop_t ⊢
                  have hj_le : j ≤ k := by
                    have := markFirstAbsorb_le a.dir f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0
                      ((xs.drop (w.size + 1)).take k) (by omega) (by omega)
                    simp only [List.length_take] at this; omega
                  have hget_eq : (f :: (xs.drop (w.size + 1)).take k)[j]? = (f :: xs.drop (w.size + 1))[j]? := by
                    cases hj' : j with
                    | zero => exact absurd hj' hj0
                    | succ j' =>
                      simp only [List.getElem?_cons_succ, List.getElem?_take]
                      rw [ite_eq_left (by omega)]
                  rw [hget_eq]; exact hdrop_t
              exact modelCutAt_take_eq a.dir f (ys.drop (w.size + 1)) k w.cut (htake_eq ▸ hcut_tk)
            obtain ⟨hch_redY, hhg_redY⟩ := modelCutAt_apply_good a.dir f (ys.drop (w.size + 1)) k w.cut
              ch_fullY hg_fullY hf_dir hland_Y hcut_Y
            have hex_le_X : w.cut.extra ≤ (xs.drop (w.size + 1)).length :=
              (modelCutAt_bounds a.dir f (xs.drop (w.size + 1)) k w.cut hcut_X).2.1
            have happ_X : w.cut.apply (xs.drop (w.size + 1)) = (w.cut.head :: mid' ++ [sL]) ++ tL :: tailX := by
              simpa [List.cons_append, List.append_assoc] using happly_X
            have happ_Y : w.cut.apply (ys.drop (w.size + 1)) = (w.cut.head :: mid' ++ [sL]) ++ tL :: (tailX ++ zY) := by
              have h1 : w.cut.apply (ys.drop (w.size + 1)) = w.cut.apply (xs.drop (w.size + 1)) ++ zY := by
                simp only [WorkCut.apply, hrawY_eq, List.drop_append_of_le_length hex_le_X, List.cons_append]
              rw [h1, happ_X]; simp [List.append_assoc]
            have hpref_len : (w.cut.head :: mid' ++ [sL]).length = k - w.cut.extra := by simp; omega
            have hxs_len_eq : xs.length = w.size + k + 1 + tailX.length := by
              have hlen1 := congrArg List.length happ_X
              simp only [WorkCut.apply, List.length_cons, List.length_drop, List.length_append, hpref_len] at hlen1
              omega
            have hed_X : editConfirmOnce (k - w.cut.extra) (w.cut.head :: (xs.drop (w.size + 1)).drop w.cut.extra) =
                ((w.cut.head :: mid' ++ [sL]) ++ (modelSweep1 tL tailX).apply tailX, (modelSweep1 tL tailX).extra) := by
              change editConfirmOnce (k - w.cut.extra) (w.cut.apply (xs.drop (w.size + 1))) = _
              rw [happ_X, ← hpref_len]; exact editConfirmOnce_append (w.cut.head :: mid' ++ [sL]) tL tailX
            have hed_Y : editConfirmOnce (k - w.cut.extra) (w.cut.head :: (ys.drop (w.size + 1)).drop w.cut.extra) =
                ((w.cut.head :: mid' ++ [sL]) ++ (modelSweep1 tL (tailX ++ zY)).apply (tailX ++ zY), (modelSweep1 tL (tailX ++ zY)).extra) := by
              change editConfirmOnce (k - w.cut.extra) (w.cut.apply (ys.drop (w.size + 1))) = _
              rw [happ_Y, ← hpref_len]; exact editConfirmOnce_append (w.cut.head :: mid' ++ [sL]) tL (tailX ++ zY)
            have hqsY_ch : (editConfirmOnce (k - w.cut.extra) (w.cut.apply (ys.drop (w.size + 1)))).1.IsChain penLinks :=
              (editConfirmOnce_good .up (k - w.cut.extra) _ hch_redY (hhg_redY .up)).1
            have hqsY_hg : ∀ d', penGeometry d' (editConfirmOnce (k - w.cut.extra) (w.cut.apply (ys.drop (w.size + 1)))).1 := fun d' =>
              (editConfirmOnce_good d' (k - w.cut.extra) _ hch_redY (hhg_redY d')).2.1
            have hswX_bd : (modelSweep1 tL tailX).extra ≤ tailX.length := by
              rcases modelSweep1_cases tL tailX with h0 | ⟨_, _, _, _, htl_eq, _, _, h2⟩
              · rw [h0]; exact Nat.zero_le _
              · rw [h2, htl_eq]; simp
            rcases sweep1_dichotomy_exact tL tailX zY with hsame | hnil | ⟨x, y, z', g, htx_eq, hz_eq, hinc, hsp, hswY_eq⟩
            · have hqs_pref : (editConfirmOnce (k - w.cut.extra) (w.cut.head :: (xs.drop (w.size + 1)).drop w.cut.extra)).1 <+:
                  (editConfirmOnce (k - w.cut.extra) (w.cut.head :: (ys.drop (w.size + 1)).drop w.cut.extra)).1 := by
                rw [hed_X, hed_Y, hsame]
                dsimp only [WorkCut.apply]
                rw [List.drop_append_of_le_length hswX_bd]
                exact ⟨zY, by simp [List.append_assoc]⟩
              have hh_eq : (editConfirmOnce (k - w.cut.extra) (w.cut.head :: (xs.drop (w.size + 1)).drop w.cut.extra)).2 =
                  (editConfirmOnce (k - w.cut.extra) (w.cut.head :: (ys.drop (w.size + 1)).drop w.cut.extra)).2 := by
                rw [hed_X, hed_Y, hsame]
              have hqsX_len : (editConfirmOnce (k - w.cut.extra) (w.cut.head :: (xs.drop (w.size + 1)).drop w.cut.extra)).1.length =
                  k - w.cut.extra + 1 + (tailX.length - (modelSweep1 tL tailX).extra) := by
                rw [hed_X]
                have hpl : mid'.length + 2 = k - w.cut.extra := by
                  simp only [List.length_cons, List.length_append, List.length_nil] at hpref_len
                  omega
                simp [WorkCut.apply]
                omega
              have hX_eq : (editConfirmOnce (k - w.cut.extra) (w.cut.head :: (xs.drop (w.size + 1)).drop w.cut.extra)).2 =
                  (modelSweep1 tL tailX).extra := by rw [hed_X]
              rw [← hh_eq]
              refine go_take_eq_filter origX origY i horig fuelX fuelY _ _ _ _
                hqs_pref (by omega) (by omega) hc_le hqsY_ch hqsY_hg ?_ ?_
              · intro v hv
                rw [hX_eq]
                apply hpos_le
                split_ifs <;> omega
              · intro v hv
                rw [hX_eq]
                apply hpos_gt
                split_ifs <;> omega
            · -- tailX = []
              have hc_dir : w.cut.head.dir ≠ a.dir := by
                have := (modelCutAt_bounds a.dir f (xs.drop (w.size + 1)) k w.cut hcut_X).2.2.2
                rwa [this]
              have hqsX_none : modelWinner 0 0
                  (editConfirmOnce (k - w.cut.extra) (w.cut.head :: (xs.drop (w.size + 1)).drop w.cut.extra)).1 = none := by
                rw [hed_X, hnil]
                have hqsX_eq : (w.cut.head :: mid' ++ [sL]) ++ (modelSweep1 tL []).apply [] =
                    w.cut.head :: (mid' ++ sL :: tL :: []) := by simp [modelSweep1, WorkCut.apply, List.append_assoc]
                rw [hqsX_eq]
                have hch_q : (w.cut.head :: (mid' ++ sL :: tL :: [])).IsChain penLinks := by
                  have := (editConfirmOnce_good .up (k - w.cut.extra) _ hch_redX (hhg_redX .up)).1
                  dsimp only [WorkCut.apply] at this
                  rw [hed_X, hnil] at this
                  simpa [modelSweep1, WorkCut.apply, List.append_assoc] using this
                have hhg_q : ∀ d', penGeometry d' (w.cut.head :: (mid' ++ sL :: tL :: [])) := fun d' => by
                  have := (editConfirmOnce_good d' (k - w.cut.extra) _ hch_redX (hhg_redX d')).2.1
                  dsimp only [WorkCut.apply] at this
                  rw [hed_X, hnil] at this
                  simpa [modelSweep1, WorkCut.apply, List.append_assoc] using this
                exact rewrite_tail_no_winner a.dir f.start.pivot.extreme w.cut.head mid' sL tL []
                  hc_dir hs_dir ht_dir hs_stop hs_not hskL (Or.inl rfl) hch_q hhg_q
              have hlhs_nil : fm33ConfirmedWithClock.go origX
                  (fun v => pos (w.size + v + (if 0 < v then w.cut.extra else 0) +
                    (if k - w.cut.extra < v then (editConfirmOnce (k - w.cut.extra) (w.cut.head :: (xs.drop (w.size + 1)).drop w.cut.extra)).2 else 0)))
                  (editConfirmOnce (k - w.cut.extra) (w.cut.head :: (xs.drop (w.size + 1)).drop w.cut.extra)).1
                  fuelX (max prevCum (pos (w.size + k))) = [] := by
                cases fuelX with
                | zero => rfl
                | succ fuelX =>
                  unfold fm33ConfirmedWithClock.go
                  rw [winnerMain_eq_map_modelWinner', hqsX_none]; rfl
              rw [hlhs_nil]
              symm
              set swY := modelSweep1 tL (tailX ++ zY)
              set prefY := w.cut.head :: (mid' ++ sL :: swY.head :: [])
              have hprefY_pref : prefY <+:
                  (editConfirmOnce (k - w.cut.extra) (w.cut.head :: (ys.drop (w.size + 1)).drop w.cut.extra)).1 := by
                rw [hed_Y]
                refine ⟨(tailX ++ zY).drop swY.extra, ?_⟩
                simp [prefY, WorkCut.apply, List.append_assoc]
              have hprefY_ch : prefY.IsChain penLinks := by
                obtain ⟨z', hz'⟩ := hprefY_pref
                dsimp only [WorkCut.apply] at hqsY_ch
                rw [← hz'] at hqsY_ch
                exact (List.isChain_append.mp hqsY_ch).1
              have hprefY_hg : ∀ d', penGeometry d' prefY := fun d' q hq => hqsY_hg d' q (hprefY_pref.mem hq)
              have hswY_start : swY.head.start = tL.start := modelSweep1_start tL (tailX ++ zY)
              have hswY_dir : swY.head.dir ≠ a.dir := by simpa only [Pen.dir, hswY_start] using ht_dir
              have hs_swY_stop : sL.stop.pivot = swY.head.start.pivot := by rw [hswY_start]; exact hs_stop
              have hprefY_none : modelWinner 0 0 prefY = none :=
                rewrite_tail_no_winner a.dir f.start.pivot.extreme w.cut.head mid' sL swY.head []
                  hc_dir hs_dir hswY_dir hs_swY_stop hs_not hskL (Or.inl rfl) hprefY_ch hprefY_hg
              have hprefY_len : prefY.length = k - w.cut.extra + 1 := by
                simp only [prefY, List.length_cons, List.length_append, List.length_nil]
                simp only [List.length_cons, List.length_append, List.length_nil] at hpref_len
                omega
              exact go_filter_eq_nil_of_pos_gt origY _ _ fuelY _ i fun w' hw' => by
                have hge := modelWinner_size_add_k_ge_of_prefix_none hprefY_pref hprefY_none hw'
                rw [hprefY_len] at hge
                apply hpos_gt
                rw [hxs_len_eq, hnil]
                simp only [List.length_nil]
                split_ifs <;> omega
            · -- tailX = [x], zY = y :: z', swY = ⟨g, 2⟩
              have hc_dir : w.cut.head.dir ≠ a.dir := by
                have := (modelCutAt_bounds a.dir f (xs.drop (w.size + 1)) k w.cut hcut_X).2.2.2
                rwa [this]
              have hch_tY : (tL :: (tailX ++ zY)).IsChain penLinks := by
                rw [happ_Y] at hch_redY
                exact (List.isChain_append.mp hch_redY).2.1
              have hhg_tY : penGeometry a.dir (tL :: (tailX ++ zY)) := by
                intro q hq rev
                rw [happ_Y] at hhg_redY
                exact hhg_redY a.dir q (List.mem_append_right _ hq) rev
              have hch_xyz : (tL :: x :: y :: z').IsChain penLinks := by
                simpa [htx_eq, hz_eq] using hch_tY
              have hhg_xyz : penGeometry a.dir (tL :: x :: y :: z') := by
                simpa [htx_eq, hz_eq] using hhg_tY
              obtain ⟨htx_l, hxy_z⟩ := List.isChain_cons_cons.mp hch_xyz
              obtain ⟨hxy_l, _⟩ := List.isChain_cons_cons.mp hxy_z
              have hx_dir : x.dir = a.dir := by
                have hne := pen_dir_ne_of_link htx_l
                cases hxd : x.dir <;> cases had : a.dir <;> cases htd : tL.dir <;> simp_all
              have hy_opp : y.dir ≠ a.dir := by
                have hne := pen_dir_ne_of_link hxy_l
                rw [hx_dir] at hne; exact hne.symm
              have hx_not : advances a.dir tL.start.pivot.extreme x.stop.pivot.extreme = false := by
                have hfit_t := hhg_xyz tL List.mem_cons_self ht_dir
                have hfit_y := hhg_xyz y (by simp) hy_opp
                change x.stop.pivot = y.start.pivot at hxy_l
                have hnt := hfit_t.1
                have hny := hfit_y.1
                rw [← hxy_l] at hny
                cases hd : a.dir <;>
                  (simp only [hd, penNear, advances, Bar.contains, ite_true, ite_false, reduceCtorEq] at hnt hny hinc ⊢; grind)
              have hqsX_none : modelWinner 0 0
                  (editConfirmOnce (k - w.cut.extra) (w.cut.head :: (xs.drop (w.size + 1)).drop w.cut.extra)).1 = none := by
                rw [hed_X, htx_eq]
                have hqsX_eq : (w.cut.head :: mid' ++ [sL]) ++ (modelSweep1 tL [x]).apply [x] =
                    w.cut.head :: (mid' ++ sL :: tL :: [x]) := by simp [modelSweep1, WorkCut.apply, List.append_assoc]
                rw [hqsX_eq]
                have hch_q : (w.cut.head :: (mid' ++ sL :: tL :: [x])).IsChain penLinks := by
                  have := (editConfirmOnce_good .up (k - w.cut.extra) _ hch_redX (hhg_redX .up)).1
                  dsimp only [WorkCut.apply] at this
                  rw [hed_X, htx_eq] at this
                  simpa [modelSweep1, WorkCut.apply, List.append_assoc] using this
                have hhg_q : ∀ d', penGeometry d' (w.cut.head :: (mid' ++ sL :: tL :: [x])) := fun d' => by
                  have := (editConfirmOnce_good d' (k - w.cut.extra) _ hch_redX (hhg_redX d')).2.1
                  dsimp only [WorkCut.apply] at this
                  rw [hed_X, htx_eq] at this
                  simpa [modelSweep1, WorkCut.apply, List.append_assoc] using this
                exact rewrite_tail_no_winner a.dir f.start.pivot.extreme w.cut.head mid' sL tL [x]
                  hc_dir hs_dir ht_dir hs_stop hs_not hskL (Or.inr ⟨x, rfl, hx_dir, hx_not⟩) hch_q hhg_q
              have hlhs_nil : fm33ConfirmedWithClock.go origX
                  (fun v => pos (w.size + v + (if 0 < v then w.cut.extra else 0) +
                    (if k - w.cut.extra < v then (editConfirmOnce (k - w.cut.extra) (w.cut.head :: (xs.drop (w.size + 1)).drop w.cut.extra)).2 else 0)))
                  (editConfirmOnce (k - w.cut.extra) (w.cut.head :: (xs.drop (w.size + 1)).drop w.cut.extra)).1
                  fuelX (max prevCum (pos (w.size + k))) = [] := by
                cases fuelX with
                | zero => rfl
                | succ fuelX =>
                  unfold fm33ConfirmedWithClock.go
                  rw [winnerMain_eq_map_modelWinner', hqsX_none]; rfl
              rw [hlhs_nil]
              symm
              set swY := modelSweep1 tL (tailX ++ zY)
              set prefY := w.cut.head :: (mid' ++ sL :: swY.head :: [])
              have hprefY_pref : prefY <+:
                  (editConfirmOnce (k - w.cut.extra) (w.cut.head :: (ys.drop (w.size + 1)).drop w.cut.extra)).1 := by
                rw [hed_Y]
                refine ⟨(tailX ++ zY).drop swY.extra, ?_⟩
                simp [prefY, WorkCut.apply, List.append_assoc]
              have hprefY_ch : prefY.IsChain penLinks := by
                obtain ⟨z'', hz''⟩ := hprefY_pref
                dsimp only [WorkCut.apply] at hqsY_ch
                rw [← hz''] at hqsY_ch
                exact (List.isChain_append.mp hqsY_ch).1
              have hprefY_hg : ∀ d', penGeometry d' prefY := fun d' q hq => hqsY_hg d' q (hprefY_pref.mem hq)
              have hswY_start : swY.head.start = tL.start := modelSweep1_start tL (tailX ++ zY)
              have hswY_dir : swY.head.dir ≠ a.dir := by simpa only [Pen.dir, hswY_start] using ht_dir
              have hs_swY_stop : sL.stop.pivot = swY.head.start.pivot := by rw [hswY_start]; exact hs_stop
              have hprefY_none : modelWinner 0 0 prefY = none :=
                rewrite_tail_no_winner a.dir f.start.pivot.extreme w.cut.head mid' sL swY.head []
                  hc_dir hs_dir hswY_dir hs_swY_stop hs_not hskL (Or.inl rfl) hprefY_ch hprefY_hg
              have hprefY_len : prefY.length = k - w.cut.extra + 1 := by
                simp only [prefY, List.length_cons, List.length_append, List.length_nil]
                simp only [List.length_cons, List.length_append, List.length_nil] at hpref_len
                omega
              have hhY_eq : (editConfirmOnce (k - w.cut.extra) (w.cut.head :: (ys.drop (w.size + 1)).drop w.cut.extra)).2 = 2 := by
                rw [hed_Y, hswY_eq]
              exact go_filter_eq_nil_of_pos_gt origY _ _ fuelY _ i fun w' hw' => by
                have hge := modelWinner_size_add_k_ge_of_prefix_none hprefY_pref hprefY_none hw'
                rw [hprefY_len] at hge
                rw [hhY_eq]
                apply hpos_gt
                rw [hxs_len_eq, htx_eq]
                simp only [List.length_singleton]
                split_ifs <;> omega
          · -- r ≠ .noGap
            rw [ite_eq_right hne, ite_eq_right hne]
            have hex0 : w.cut.extra = 0 := by rw [hceq]
            have hhead_eq : w.cut.head = f := by rw [hceq]
            simp only [hex0, hhead_eq, List.drop_zero, Nat.sub_zero]
            have hqs_pref : f :: xs.drop (w.size + 1) <+: f :: ys.drop (w.size + 1) :=
              ⟨zY, by simp [hrawY_eq]⟩
            refine go_take_eq_filter origX origY i horig fuelX fuelY _ _ _ _
              hqs_pref (by omega) (by simp; omega) hc_le ch_fullY hg_fullY ?_ ?_
            · intro v hv
              simp only [List.length_cons, List.length_drop] at hv
              apply hpos_le
              split_ifs <;> omega
            · intro v hv
              simp only [List.length_cons, List.length_drop] at hv
              apply hpos_gt
              split_ifs <;> omega
        rw [hslice_eq]
        cases segmentOfPens (pos 0) (some r) ((origY.drop (pos 0)).take (pos w.size - pos 0)) with
        | none => exact htail_eq
        | some s =>
          simp only [List.filter_cons, decide_eq_true hc_le, ite_true]
          exact congrArg ((s, max prevCum (pos (w.size + k))) :: ·) htail_eq

private theorem fm33ConfirmedWithClock_take_eq_filter (h : List (Pen P)) (start i : Nat)
    (ch : h.IsChain penLinks) (hg : ∀ d', penGeometry d' h) (hi : i < h.length) :
    fm33ConfirmedWithClock (h.take (i + 1)) start =
      (fm33ConfirmedWithClock h start).filter (fun p => decide (p.2 ≤ i)) := by
  unfold fm33ConfirmedWithClock
  have hxs_pref : (h.take (i + 1)).drop start <+: h.drop start := by
    refine ⟨h.drop (max start (i + 1)), ?_⟩
    by_cases hs : start ≤ i + 1
    · have hm : max start (i + 1) = i + 1 := Nat.max_eq_right hs
      rw [hm, List.drop_take]
      have h1 : (h.drop start).take (i + 1 - start) ++ (h.drop start).drop (i + 1 - start) = h.drop start :=
        List.take_append_drop _ _
      rw [List.drop_drop, Nat.add_sub_of_le hs] at h1
      exact h1
    · have hm : max start (i + 1) = start := Nat.max_eq_left (by omega)
      have hnil : (h.take (i + 1)).drop start = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; omega
      rw [hm, hnil, List.nil_append]
  have hlen_le : ((h.take (i + 1)).drop start).length ≤ (h.drop start).length :=
    hxs_pref.length_le
  have horig : ∀ s0 e0, e0 ≤ i → ((h.take (i + 1)).drop s0).take (e0 - s0) = (h.drop s0).take (e0 - s0) := by
    intro s0 e0 he0
    rw [List.drop_take, List.take_take]
    congr 1
    omega
  exact go_take_eq_filter (h.take (i + 1)) h i horig _ _ (start + ·) _ _ 0
    hxs_pref hlen_le (Nat.le_refl _) (Nat.zero_le _) (ch.drop start)
    (fun d' q hq => hg d' q (List.mem_of_mem_drop hq))
    (by
      intro v hv
      simp only [List.length_drop, List.length_take] at hv
      omega)
    (by
      intro v hv
      simp only [List.length_drop, List.length_take] at hv
      omega)

private theorem fm33_confirmed_causal_of_pen_decomp
    (metric : Pen P → Nat) (pens_pre pens_full pTail : List (Pen P)) (start i : Nat)
    (hfull : pens_full = pens_pre ++ pTail)
    (ch : pens_full.IsChain penLinks) (hg : ∀ d', penGeometry d' pens_full)
    (htail : ∀ q ∈ pTail, i < metric q) :
    ((fm33ConfirmedWithClock pens_pre start).filter fun (_, cIdx) =>
      match pens_pre[cIdx]? with | some q => metric q == i | none => false) =
    ((fm33ConfirmedWithClock pens_full start).filter fun (_, cIdx) =>
      match pens_full[cIdx]? with | some q => metric q == i | none => false) ∧
    ((fm33ConfirmedWithClock pens_pre start).filter fun (_, cIdx) =>
      match pens_pre[cIdx]? with | some q => decide (metric q ≤ i) | none => false) =
    ((fm33ConfirmedWithClock pens_full start).filter fun (_, cIdx) =>
      match pens_full[cIdx]? with | some q => decide (metric q ≤ i) | none => false) := by
  cases hm : pens_pre.length with
  | zero =>
    have hpre_nil : pens_pre = [] := List.eq_nil_of_length_eq_zero hm
    subst hpre_nil
    simp only [List.nil_append] at hfull
    subst hfull
    have hclk_nil : fm33ConfirmedWithClock ([] : List (Pen P)) start = [] := by
      simp [fm33ConfirmedWithClock, fm33ConfirmedWithClock.go]
    rw [hclk_nil]
    constructor
    · simp only [List.filter_nil]
      symm; rw [List.filter_eq_nil_iff]
      intro p _ hpred
      cases hget : pens_full[p.2]? with
      | none => simp [hget] at hpred
      | some q =>
        have hgt := htail q (List.mem_of_getElem? hget)
        simp only [hget, beq_iff_eq] at hpred
        omega
    · simp only [List.filter_nil]
      symm; rw [List.filter_eq_nil_iff]
      intro p _ hpred
      cases hget : pens_full[p.2]? with
      | none => simp [hget] at hpred
      | some q =>
        have hgt := htail q (List.mem_of_getElem? hget)
        simp only [hget, decide_eq_true_eq] at hpred
        omega
  | succ m =>
    have hm_lt : m < pens_full.length := by rw [hfull, List.length_append, hm]; omega
    have htake_eq : pens_full.take (m + 1) = pens_pre := by
      rw [hfull, ← hm, List.take_left]
    have hclk := fm33ConfirmedWithClock_take_eq_filter pens_full start m ch hg hm_lt
    rw [htake_eq] at hclk
    rw [hclk, List.filter_filter, List.filter_filter]
    constructor
    · apply List.filter_congr
      intro p _
      by_cases hle : p.2 ≤ m
      · have hlt : p.2 < pens_pre.length := by omega
        have hget : pens_full[p.2]? = pens_pre[p.2]? := by
          rw [hfull, List.getElem?_append_left hlt]
        simp [hle, hget]
      · have hge : pens_pre.length ≤ p.2 := by omega
        have hget : pens_full[p.2]? = pTail[p.2 - pens_pre.length]? := by
          rw [hfull, List.getElem?_append_right hge]
        simp only [decide_eq_false_iff_not.mpr hle, Bool.and_false, hget]
        cases hq : pTail[p.2 - pens_pre.length]? with
        | none => rfl
        | some q =>
          have hgt := htail q (List.mem_of_getElem? hq)
          symm
          exact beq_eq_false_iff_ne.mpr (by omega)
    · apply List.filter_congr
      intro p _
      by_cases hle : p.2 ≤ m
      · have hlt : p.2 < pens_pre.length := by omega
        have hget : pens_full[p.2]? = pens_pre[p.2]? := by
          rw [hfull, List.getElem?_append_left hlt]
        simp [hle, hget]
      · have hge : pens_pre.length ≤ p.2 := by omega
        have hget : pens_full[p.2]? = pTail[p.2 - pens_pre.length]? := by
          rw [hfull, List.getElem?_append_right hge]
        simp only [decide_eq_false_iff_not.mpr hle, Bool.and_false, hget]
        cases hq : pTail[p.2 - pens_pre.length]? with
        | none => rfl
        | some q =>
          have hgt := htail q (List.mem_of_getElem? hq)
          symm
          exact decide_eq_false_iff_not.mpr (by omega)

private theorem source_last_strict_of_chain {ms : List (MergedBar P)}
    (hch : ms.IsChain fun a b => a.source.last + 1 = b.source.first)
    {j₁ j₂ : Nat} (hlt : j₁ < j₂) {m₁ m₂ : MergedBar P}
    (h1 : ms[j₁]? = some m₁) (h2 : ms[j₂]? = some m₂) :
    m₁.source.last < m₂.source.last := by
  have hstrict : ms.IsChain fun a b => a.source.last < b.source.last := by
    refine hch.imp ?_
    intro a b hab
    have hord := b.source.ordered
    omega
  have h1' : j₁ < ms.length := (List.getElem?_eq_some_iff.mp h1).1
  have h2' : j₂ < ms.length := (List.getElem?_eq_some_iff.mp h2).1
  have hm1 : ms[j₁] = m₁ := (List.getElem?_eq_some_iff.mp h1).2
  have hm2 : ms[j₂] = m₂ := (List.getElem?_eq_some_iff.mp h2).2
  rw [← hm1, ← hm2]
  have hrel : ∀ k (hk : j₁ + k + 1 < ms.length), ms[j₁].source.last < ms[j₁ + k + 1].source.last := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact (List.isChain_iff_getElem.mp hstrict) j₁ hk
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hstep := (List.isChain_iff_getElem.mp hstrict) (j₁ + k + 1) hk
      exact Nat.lt_trans hprev hstep
  obtain ⟨k, hk⟩ : ∃ k, j₂ = j₁ + k + 1 := ⟨j₂ - j₁ - 1, by omega⟩
  subst hk
  exact hrel k h2'

private theorem pen_stop_first_strict_of_chain {ps : List (Pen P)}
    (hch : ps.IsChain penLinks)
    {j₁ j₂ : Nat} (hlt : j₁ < j₂) {p₁ p₂ : Pen P}
    (h1 : ps[j₁]? = some p₁) (h2 : ps[j₂]? = some p₂) :
    p₁.stop.pivot.first < p₂.stop.pivot.first := by
  have hstrict : ps.IsChain fun a b => a.stop.pivot.first < b.stop.pivot.first := by
    refine hch.imp ?_
    intro a b hab
    have hsep := b.stop.separated
    simp only [b.linked] at hsep
    change a.stop.pivot = b.start.pivot at hab
    rw [hab]
    have hsep2 := (hsep b.start.pivot rfl).2
    omega
  have h2' : j₂ < ps.length := (List.getElem?_eq_some_iff.mp h2).1
  have hm1 : ps[j₁] = p₁ := (List.getElem?_eq_some_iff.mp h1).2
  have hm2 : ps[j₂] = p₂ := (List.getElem?_eq_some_iff.mp h2).2
  rw [← hm1, ← hm2]
  have hrel : ∀ k (hk : j₁ + k + 1 < ps.length), ps[j₁].stop.pivot.first < ps[j₁ + k + 1].stop.pivot.first := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact (List.isChain_iff_getElem.mp hstrict) j₁ hk
    | succ k ih =>
      intro hk
      exact Nat.lt_trans (ih (by omega)) ((List.isChain_iff_getElem.mp hstrict) (j₁ + k + 1) hk)
  obtain ⟨k, hk⟩ : ∃ k, j₂ = j₁ + k + 1 := ⟨j₂ - j₁ - 1, by omega⟩
  subst hk
  exact hrel k h2'

private theorem connectPivots_stop_mem_scan (r : PenRule) (bars : List (MergedBar P)) (tie : PenTiePolicy)
    {q : Pen P} (hq : q ∈ parsePens r bars tie) :
    q.stop.pivot ∈ scanLocalFractals bars := by
  have hmap : ∀ (prev : RetainedFractal P) (fs : List (LocalFractal P)),
      ∀ p ∈ connectPivots prev fs, p.stop.pivot ∈ fs := by
    intro prev fs
    induction fs generalizing prev with
    | nil => intro p hp; simp [connectPivots] at hp
    | cons f rest ih =>
      intro p hp
      unfold connectPivots at hp
      split_ifs at hp with hsep
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem f (ih _ p hp')
      · simp at hp
  unfold parsePens at hq
  cases hpp : penPivots r bars tie with
  | nil => rw [hpp] at hq; simp at hq
  | cons f fs =>
    rw [hpp] at hq
    have hmem_fs : q.stop.pivot ∈ fs := hmap _ fs q hq
    have hsub := (Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecomp r bars tie).1
    rw [hpp] at hsub
    exact hsub.subset (List.mem_cons_of_mem f hmem_fs)

private theorem raw_settled_allAdj_decomp_gt (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (h : History (Bar P)) (i : Nat)
    (hvalid : fm32RawSettledAllAdjValid policy r h) (hi : i + 1 < h.length) :
    ∃ pTail,
      parsePens r (klineNormalize policy h).dropLast tie =
        parsePens r (klineNormalize policy (h.take (i + 1 + 1))).dropLast tie ++ pTail ∧
      ∀ q ∈ pTail, i < q.stop.pivot.right.source.last := by
  have hpref := fm32_raw_settled_allAdj_append_prefix policy r tie
    (h.take (i + 1 + 1)) (h.drop (i + 1 + 1)) (by rwa [List.take_append_drop])
  rw [List.take_append_drop] at hpref
  obtain ⟨pTail, hpTail⟩ := hpref
  refine ⟨pTail, hpTail.symm, ?_⟩
  intro q hq
  by_contra hle
  push Not at hle
  set j := q.stop.pivot.right.source.last
  have hj_lt : j + 1 < h.length := by omega
  have hc := fm32_raw_allAdj_settledPenAtRightEnd_causal_one policy r tie h j hvalid hj_lt
  unfold fm32RawSettledPenAtRightEnd at hc
  have hfull_some : ∃ q', (parsePens r (klineNormalize policy h).dropLast tie).find?
      (fun p => p.stop.pivot.right.source.last == j) = some q' := by
    have hq_mem : q ∈ parsePens r (klineNormalize policy h).dropLast tie := by
      rw [← hpTail]; exact List.mem_append_right _ hq
    cases hf : (parsePens r (klineNormalize policy h).dropLast tie).find?
        (fun p => p.stop.pivot.right.source.last == j) with
    | some q' => exact ⟨q', rfl⟩
    | none =>
      have := (List.find?_eq_none.mp hf) q hq_mem
      simp [j] at this
  obtain ⟨q', hq'_full⟩ := hfull_some
  rw [hq'_full] at hc
  have hq'_in_j : q' ∈ parsePens r (klineNormalize policy (h.take (j + 1 + 1))).dropLast tie :=
    List.mem_of_find?_eq_some hc
  have hq'_eq_j : q'.stop.pivot.right.source.last = j := by
    have := List.find?_some hc
    simpa only [beq_iff_eq] using this
  have htake_j_pref : h.take (j + 1 + 1) <+: h.take (i + 1 + 1) := by
    refine ⟨(h.take (i + 1 + 1)).drop (j + 1 + 1), ?_⟩
    have h1 : (h.take (i + 1 + 1)).take (j + 1 + 1) ++ (h.take (i + 1 + 1)).drop (j + 1 + 1) = h.take (i + 1 + 1) :=
      List.take_append_drop _ _
    rw [List.take_take, Nat.min_eq_left (by omega)] at h1
    exact h1
  have hvalid_i : fm32RawSettledAllAdjValid policy r (h.take (i + 1 + 1)) := by
    set L1 := (klineNormalize policy (h.take (i + 1 + 1))).dropLast
    set L2 := (klineNormalize policy h).dropLast
    have hLpref : L1 <+: L2 := by
      have hpref_full := Chan.Proofs.KlineBasics.klineNormalize_dropLast_prefix policy (h.take (i + 1 + 1)) (h.drop (i + 1 + 1))
      rw [List.take_append_drop] at hpref_full
      obtain ⟨s, hs⟩ := hpref_full
      have hne_take : h.take (i + 1 + 1) ≠ [] := by
        intro h0
        have := congrArg List.length h0
        simp only [List.length_take, List.length_nil] at this
        omega
      have hkn_ne : klineNormalize policy (h.take (i + 1 + 1)) ≠ [] := by
        intro h0; exact hne_take ((Chan.Proofs.KlineBasics.klineNormalize_eq_nil_iff policy _).mp h0)
      have hlt_len : L1.length < (klineNormalize policy (h.take (i + 1 + 1))).length := by
        simp only [L1, List.length_dropLast]
        have : 0 < (klineNormalize policy (h.take (i + 1 + 1))).length := List.length_pos_iff.mpr hkn_ne
        omega
      have hmono := Chan.Proofs.KlineBasics.klineNormalize_length_mono policy (h.take (i + 1 + 1)) (h.drop (i + 1 + 1))
      rw [List.take_append_drop] at hmono
      have hs_ne : s ≠ [] := by
        intro hsn
        rw [hsn, List.append_nil] at hs
        have hlen_eq : L1.length = (klineNormalize policy h).length := congrArg List.length hs
        omega
      refine ⟨s.dropLast, ?_⟩
      have hdl := congrArg List.dropLast hs
      rw [List.dropLast_append_of_ne_nil hs_ne] at hdl
      exact hdl
    obtain ⟨mTail, hmTail⟩ := hLpref
    have hsp := Chan.Proofs.FractalBasics.fm31_merged_scan_append_prefix L1 mTail
    rw [hmTail] at hsp
    obtain ⟨fTail, hfTail⟩ := hsp
    have hvalid_scan : (scanLocalFractals L1 ++ fTail).IsChain (ValidPenPair r L2) := by
      rw [hfTail]; exact hvalid
    have hch1 : (scanLocalFractals L1).IsChain (ValidPenPair r L2) := (List.isChain_append.mp hvalid_scan).1
    refine List.isChain_iff_getElem.mpr fun k hk => ?_
    have hv := (List.isChain_iff_getElem.mp hch1) k hk
    have hb_mem : (scanLocalFractals L1)[k + 1] ∈ scanLocalFractals L1 := List.getElem_mem _
    have hb_get := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? L1 hb_mem).2.1
    have hb_lt : (scanLocalFractals L1)[k + 1].center < L1.length := (List.getElem?_eq_some_iff.mp hb_get).1
    rcases hv with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
    have hwin_eq : (L1.drop (scanLocalFractals L1)[k].center).take
          ((scanLocalFractals L1)[k + 1].center - (scanLocalFractals L1)[k].center + 1) =
        (L2.drop (scanLocalFractals L1)[k].center).take
          ((scanLocalFractals L1)[k + 1].center - (scanLocalFractals L1)[k].center + 1) := by
      have hcle : (scanLocalFractals L1)[k].center ≤ L1.length := by
        simp only [LocalFractal.center] at hb_lt h2 ⊢; omega
      have hlen_le : (scanLocalFractals L1)[k + 1].center - (scanLocalFractals L1)[k].center + 1 ≤
          (L1.drop (scanLocalFractals L1)[k].center).length := by
        simp only [List.length_drop, LocalFractal.center] at hb_lt h2 ⊢; omega
      rw [← hmTail, List.drop_append_of_le_length hcle, List.take_append_of_le_length hlen_le]
    rwa [hwin_eq]
  obtain ⟨zji, hzji⟩ := htake_j_pref
  have hpref_ji := fm32_raw_settled_allAdj_append_prefix policy r tie
    (h.take (j + 1 + 1)) zji (by rwa [hzji])
  rw [hzji] at hpref_ji
  have hq'_in_pre : q' ∈ parsePens r (klineNormalize policy (h.take (i + 1 + 1))).dropLast tie :=
    hpref_ji.mem hq'_in_j
  obtain ⟨idx1, hidx1_lt, hidx1_eq⟩ := List.getElem_of_mem hq'_in_pre
  obtain ⟨idx2, hidx2_lt, hidx2_eq⟩ := List.getElem_of_mem hq
  set pens_pre := parsePens r (klineNormalize policy (h.take (i + 1 + 1))).dropLast tie
  set pens_full := parsePens r (klineNormalize policy h).dropLast tie
  have hget1 : pens_full[idx1]? = some q' := by
    rw [← hpTail, List.getElem?_append_left hidx1_lt, List.getElem?_eq_getElem hidx1_lt, hidx1_eq]
  have hget2 : pens_full[pens_pre.length + idx2]? = some q := by
    rw [← hpTail, List.getElem?_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hidx2_lt, hidx2_eq]
  have hfirst_lt : q'.stop.pivot.first < q.stop.pivot.first :=
    pen_stop_first_strict_of_chain (parsePens_isChain_links r _ tie) (by omega) hget1 hget2
  have hq'_scan : q'.stop.pivot ∈ scanLocalFractals (klineNormalize policy h).dropLast :=
    connectPivots_stop_mem_scan r _ tie (by change q' ∈ pens_full; rw [← hpTail]; exact List.mem_append_left _ hq'_in_pre)
  have hq_scan : q.stop.pivot ∈ scanLocalFractals (klineNormalize policy h).dropLast :=
    connectPivots_stop_mem_scan r _ tie (by change q ∈ pens_full; rw [← hpTail]; exact List.mem_append_right _ hq)
  have hr1 := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? _ hq'_scan).2.2
  have hr2 := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? _ hq_scan).2.2
  have hsrc_ch : (klineNormalize policy h).dropLast.IsChain fun a b => a.source.last + 1 = b.source.first := by
    obtain ⟨t, ht⟩ := List.dropLast_prefix (klineNormalize policy h)
    have hfull_ch := Chan.Proofs.KlineBasics.klineNormalize_source_chain policy h
    rw [← ht] at hfull_ch
    exact (List.isChain_append.mp hfull_ch).1
  have hlast_lt : q'.stop.pivot.right.source.last < q.stop.pivot.right.source.last :=
    source_last_strict_of_chain hsrc_ch (by omega) hr1 hr2
  omega

public section

/-- 辅助桥陈述：在共端链与双向几何前提下，`fm33ConfirmedWithClock pens start` 去掉确认时钟下标后，
逐项等于 `(segmentTrace .main pens start).filter (fun s => s.endedBy.isSome)`。 -/
theorem fm33_confirmedWithClock_map_fst_eq (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens) :
    (fm33ConfirmedWithClock pens start).map Prod.fst =
      (segmentTrace .main pens start).filter fun s => s.endedBy.isSome := by
  let _ := ch; let _ := hg
  unfold fm33ConfirmedWithClock segmentTrace
  simp only [ite_true]
  exact fm33ConfirmedWithClock_go_map_fst_eq pens _ _ _ 0

/-- 笔列级有限延迟 0（合法笔链子类，主配置按累积确认时钟读已确认段）：
若笔列 `h` 满足共端链与双向几何，则对任意起点 `start` 与下标 `i < h.length`，
按累积确认笔全局下标 `i` 读取已确认段的 `fm33PenConfirmedAtClock start` 在前缀 `h.take (i + 1)` 与整列 `h` 上相等。 -/
theorem fm33_pen_confirmedAtClock_causal_zero (start : Nat) (h : History (Pen P)) (i : Nat)
    (ch : h.IsChain penLinks) (hg : ∀ d', penGeometry d' h) (hi : i < h.length) :
    fm33PenConfirmedAtClock start (h.take (i + 1)) i = fm33PenConfirmedAtClock start h i := by
  unfold fm33PenConfirmedAtClock
  rw [fm33ConfirmedWithClock_take_eq_filter h start i ch hg hi, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro p _
  by_cases hEq : p.2 = i
  · simp [hEq]
  · simp [hEq]

/-- 笔列级有限延迟 0（合法笔链子类，主配置按累积确认时钟统计已确认段数）：
若笔列 `h` 满足共端链与双向几何，则对任意起点 `start` 与下标 `i < h.length`，
`fm33PenConfirmedCountUpToClock start` 在前缀 `h.take (i + 1)` 与整列 `h` 上相等。 -/
theorem fm33_pen_confirmedCountUpToClock_causal_zero (start : Nat) (h : History (Pen P)) (i : Nat)
    (ch : h.IsChain penLinks) (hg : ∀ d', penGeometry d' h) (hi : i < h.length) :
    fm33PenConfirmedCountUpToClock start (h.take (i + 1)) i =
      fm33PenConfirmedCountUpToClock start h i := by
  unfold fm33PenConfirmedCountUpToClock
  rw [fm33ConfirmedWithClock_take_eq_filter h start i ch hg hi, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro p _
  simp

/-- 合并 K 线级有限延迟 1（全相邻成笔子类，主配置按确认笔终点中心合并下标读已确认段）：
对任意笔规则 `r`、破平策略 `tie` 与起点 `start`，若合并 K 线历史 `h` 满足 `fm32AllAdjValid r h` 且 `i + 1 < h.length`，
则 `fm33MergedConfirmedAtClock r tie start` 在前缀 `h.take (i + 1 + 1)` 与整列 `h` 上相等。 -/
theorem fm33_merged_allAdj_confirmedAtClock_causal_one (r : PenRule) (tie : PenTiePolicy)
    (start : Nat) (h : History (MergedBar P)) (i : Nat)
    (hvalid : fm32AllAdjValid r h) (hi : i + 1 < h.length) :
    fm33MergedConfirmedAtClock r tie start (h.take (i + 1 + 1)) i =
      fm33MergedConfirmedAtClock r tie start h i := by
  have hpref := (fm32_merged_allAdj_append_prefix r tie (h.take (i + 1 + 1)) (h.drop (i + 1 + 1))
    (by rwa [List.take_append_drop])).2
  rw [List.take_append_drop] at hpref
  obtain ⟨pTail, hpTail⟩ := hpref
  have hcnt := fm32_merged_allAdj_penCountUpTo_causal_one r tie h i hvalid hi
  unfold fm32MergedPenCountUpTo at hcnt
  rw [← hpTail, List.filter_append, List.length_append] at hcnt
  have htail_nil : pTail.filter (fun q => decide (q.stop.pivot.center ≤ i)) = [] :=
    List.eq_nil_of_length_eq_zero (by omega)
  have htail_gt : ∀ q ∈ pTail, i < q.stop.pivot.center := by
    intro q hq
    have hnot := (List.filter_eq_nil_iff.mp htail_nil) q hq
    simp only [decide_eq_true_eq] at hnot
    omega
  have hres := (fm33_confirmed_causal_of_pen_decomp (fun q => q.stop.pivot.center)
    (parsePens r (h.take (i + 1 + 1)) tie) (parsePens r h tie) pTail start i hpTail.symm
    (parsePens_isChain_links r h tie) (fun d' => parsePens_penGeometry r h tie d') htail_gt).1
  unfold fm33MergedConfirmedAtClock
  exact congrArg (List.map Prod.fst) hres

/-- 合并 K 线级有限延迟 1（全相邻成笔子类，主配置按确认笔终点中心合并下标统计已确认段数）：
对任意笔规则 `r`、破平策略 `tie` 与起点 `start`，若 `h` 满足 `fm32AllAdjValid r h` 且 `i + 1 < h.length`，
则 `fm33MergedConfirmedCountUpToClock r tie start` 在前缀 `h.take (i + 1 + 1)` 与整列 `h` 上相等。 -/
theorem fm33_merged_allAdj_confirmedCountUpToClock_causal_one (r : PenRule) (tie : PenTiePolicy)
    (start : Nat) (h : History (MergedBar P)) (i : Nat)
    (hvalid : fm32AllAdjValid r h) (hi : i + 1 < h.length) :
    fm33MergedConfirmedCountUpToClock r tie start (h.take (i + 1 + 1)) i =
      fm33MergedConfirmedCountUpToClock r tie start h i := by
  have hpref := (fm32_merged_allAdj_append_prefix r tie (h.take (i + 1 + 1)) (h.drop (i + 1 + 1))
    (by rwa [List.take_append_drop])).2
  rw [List.take_append_drop] at hpref
  obtain ⟨pTail, hpTail⟩ := hpref
  have hcnt := fm32_merged_allAdj_penCountUpTo_causal_one r tie h i hvalid hi
  unfold fm32MergedPenCountUpTo at hcnt
  rw [← hpTail, List.filter_append, List.length_append] at hcnt
  have htail_nil : pTail.filter (fun q => decide (q.stop.pivot.center ≤ i)) = [] :=
    List.eq_nil_of_length_eq_zero (by omega)
  have htail_gt : ∀ q ∈ pTail, i < q.stop.pivot.center := by
    intro q hq
    have hnot := (List.filter_eq_nil_iff.mp htail_nil) q hq
    simp only [decide_eq_true_eq] at hnot
    omega
  have hres := (fm33_confirmed_causal_of_pen_decomp (fun q => q.stop.pivot.center)
    (parsePens r (h.take (i + 1 + 1)) tie) (parsePens r h tie) pTail start i hpTail.symm
    (parsePens_isChain_links r h tie) (fun d' => parsePens_penGeometry r h tie d') htail_gt).2
  unfold fm33MergedConfirmedCountUpToClock
  exact congrArg List.length hres

/-- 原始 K 线级有限延迟 1（归并去末项全相邻成笔子类，主配置按确认笔终点右翼原始来源末端读已确认段）：
对任意 `policy`、`r`、`tie` 与 `start`，若原始 K 线历史 `h` 满足 `fm32RawSettledAllAdjValid policy r h` 且 `i + 1 < h.length`，
则 `fm33RawSettledConfirmedAtRightEnd policy r tie start` 在前缀 `h.take (i + 1 + 1)` 与整列 `h` 上相等。 -/
theorem fm33_raw_allAdj_settledConfirmedAtRightEnd_causal_one (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (start : Nat) (h : History (Bar P)) (i : Nat)
    (hvalid : fm32RawSettledAllAdjValid policy r h) (hi : i + 1 < h.length) :
    fm33RawSettledConfirmedAtRightEnd policy r tie start (h.take (i + 1 + 1)) i =
      fm33RawSettledConfirmedAtRightEnd policy r tie start h i := by
  obtain ⟨pTail, hpTail, htail_gt⟩ := raw_settled_allAdj_decomp_gt policy r tie h i hvalid hi
  have hres := (fm33_confirmed_causal_of_pen_decomp (fun q => q.stop.pivot.right.source.last)
    (parsePens r (klineNormalize policy (h.take (i + 1 + 1))).dropLast tie)
    (parsePens r (klineNormalize policy h).dropLast tie)
    pTail start i hpTail
    (parsePens_isChain_links r _ tie) (fun d' => parsePens_penGeometry r _ tie d') htail_gt).1
  unfold fm33RawSettledConfirmedAtRightEnd
  exact congrArg (List.map Prod.fst) hres

/-- 原始 K 线级有限延迟 1（归并去末项全相邻成笔子类，主配置按确认笔终点右翼原始来源末端统计已确认段数）：
对任意 `policy`、`r`、`tie` 与 `start`，若 `h` 满足 `fm32RawSettledAllAdjValid policy r h` 且 `i + 1 < h.length`，
则 `fm33RawSettledConfirmedCountUpToRightEnd policy r tie start` 在前缀 `h.take (i + 1 + 1)` 与整列 `h` 上相等。 -/
theorem fm33_raw_allAdj_settledConfirmedCountUpToRightEnd_causal_one (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (start : Nat) (h : History (Bar P)) (i : Nat)
    (hvalid : fm32RawSettledAllAdjValid policy r h) (hi : i + 1 < h.length) :
    fm33RawSettledConfirmedCountUpToRightEnd policy r tie start (h.take (i + 1 + 1)) i =
      fm33RawSettledConfirmedCountUpToRightEnd policy r tie start h i := by
  obtain ⟨pTail, hpTail, htail_gt⟩ := raw_settled_allAdj_decomp_gt policy r tie h i hvalid hi
  have hres := (fm33_confirmed_causal_of_pen_decomp (fun q => q.stop.pivot.right.source.last)
    (parsePens r (klineNormalize policy (h.take (i + 1 + 1))).dropLast tie)
    (parsePens r (klineNormalize policy h).dropLast tie)
    pTail start i hpTail
    (parsePens_isChain_links r _ tie) (fun d' => parsePens_penGeometry r _ tie d') htail_gt).2
  unfold fm33RawSettledConfirmedCountUpToRightEnd
  exact congrArg List.length hres

end

end Chan.Proofs.SegmentBasics
